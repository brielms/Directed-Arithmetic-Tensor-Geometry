/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import DATG.Core.CutFlow
import DATG.Core.HoleRotation
import DATG.Core.LucchesiYounger

/-!
# DATG.Core.PlanarDuality — Combinatorial Maps, Euler's Formula, Discharging & Planar Cut–Cycle Duality

Pure, maximum-generality finite combinatorial-map, Euler–Poincaré genus, discharging, and exact
`90°`-CW planar cut–cycle duality engine for Directed Arithmetic Tensor Geometry (DATG) — zero
conjecture-specific specialization:

1. **Permutation Orbits, Transposition Surgery & Single-Element Splicing (`Section 1`):**
   - `orbitSetoid`, `numOrbits`, `orbitSize`, conjugation invariance, and fiberwise handshaking.
   - `numOrbits_mul_swap`: multiplying a permutation by a transposition `Equiv.swap a b` (`a ≠ b`)
     splits its cycle (`+1` orbit) if `a, b` share a cycle and merges their cycles (`-1` orbit)
     otherwise.
   - `spliceOut` and `spliceOutPair`: deleting one or two elements from a permutation, exact
     `SameCycle` preservation, inverse commutation, and exact orbit-count drop.
2. **Finite Combinatorial Maps / Rotation Systems (`Section 2`):**
   - `CombMap D`: fixed-point-free involution `α` and vertex rotation `σ`, face permutation
     `φ := σ⁻¹ * α`, vertices, edges, faces, connected components, vertex/face degrees, and both
     handshaking lemmas (`sum_vertex_deg_eq_two_edges`, `sum_face_deg_eq_two_edges`).
   - Exact edge-deletion surgery `deleteEdge`, iterated edge deletion `deleteEdgeSet`, and
     component restriction `restrictSub`.
3. **Euler–Poincaré Genus Theorem, Euler's Formula, Discharging & 6-Colorability (`Section 3`):**
   - `eulerChar_le_two_comps` and `euler_genus_even` by pure algebraic induction on `Fintype.card D`,
     yielding canonical `genus M : ℕ` with `V - E + F = 2 * C - 2 * g`.
   - Heredity of planarity under `deleteEdge`, `deleteEdgeSet`, and `restrictSub`, plus the planar
     bridge–face criterion.
   - `euler_formula_connected`, `edge_bound_of_face_deg_ge`, `planar_edge_bound_of_face_deg_ge`,
     `simple_planar_edge_bound`, `triangleFree_planar_edge_bound`, `planar_exists_vertex_deg_le_five`,
     `triangleFree_planar_exists_vertex_deg_le_three`, `euler_discharging_six`,
     `euler_discharging_four`, and `planar_six_colorable`.
4. **Exact `90°`-CW Planar Dual Map (`Section 4`):**
   - `dualMap M` with `α* := α` and `σ* := φ`, giving `φ* = α * σ * α`.
   - Exact invariant swap (`V* = F`, `F* = V`, `E* = E`, `C* = C`), preservation of `eulerChar`,
     `genus`, and `IsPlanarMap`, and canonical bidual isomorphism `dualMap_dualMap_iso` via `α`.
5. **Oriented Combinatorial Maps, Exact `90°`-CW Cut–Cycle Duality & Planar Younger's Theorem
   (`Section 5`):**
   - `OrientedCombMap D`, `dualOrientedMap M`, dual dicuts / dijoins, primal directed circulations
     and simple directed cycles, and bridge `dualMultiDigraph` to `DATG.Core.LucchesiYounger`.
   - `dual_dicut_is_dicycle`: every dual dicut is a primal directed circulation.
   - `exists_dual_dicut_of_simple_dicycle`: in every connected planar oriented map, every simple
     primal directed cycle equals a dual dicut.
   - `planar_dicycle_iff_dual_dicut`, `planar_isFAS_iff_dual_isDijoin`,
     `planar_acyclic_iff_dual_no_dicut`, `planar_disjoint_fas_iff_dual_disjoint_dijoins`,
     capacitated occupancy primal–dual bijections (`planar_capacitated_fas_iff_dual_dijoins`,
     `planarCapacitatedFASDualDijoinEquiv`, `planarCapacitatedDicycleMinDualDicutEquiv`).
   - `planar_min_fas_eq_max_disjoint_dicycles`, weighted version
     `planar_min_fas_eq_max_disjoint_dicycles_weighted`, and quadruple fractional–integral minimax
     `planar_younger_integrality`.
6. **General Planar Map Primitives & Bridges (`Section 6`):**
   - `CombMap.toSimpleGraph`, `CombMap.compSub_vertOf_eq_iff`, `CombMap.isSimpleMap_compSub`,
     `CombMap.simple_planar_numEdges_le_three_mul`, `CombMap.deleteEdgeSet_planar_submap`,
     `CombMap.planar_k33_free`, `CombMap.triangleFree_planar_three_degenerate`.
   - `OrientedCombMap.orientedToMultiDigraph`, `OrientedCombMap.triangleFree_planar_three_degenerate`,
     `OrientedCombMap.toDigraph`, `OrientedCombMap.toDigraph_isOriented`,
     `OrientedCombMap.compSubOriented`.
7. **Kempe Chains & Algebraic Zero-Topology Heawood Planar 5-Color Theorem (`Section 7`):**
   - `KempeAdj`, `KempeReach`, `kempeSwap`, `kempeSwap_proper`, `PlanarKempeGraph`,
     `kempe_five_color`.
   - Purely algebraic zero-topology discharging of `PlanarKempeGraph` directly on every simple
     planar combinatorial map via `exists_dual_dicut_of_simple_dicycle` and `faceOf_α_σ`
     (`CombMap.planarKempeGraph`), upgrading 6-colorability to unconditional Planar 5-Colorability
     (`CombMap.planar_five_colorable`).
8. **Odd Global Mincut Laminarity, Total Unimodularity & Simple Planar Directed 3-Cycle Laminar
   Nesting (`Section 8`):**
   - Exact undirected cut submodularity, posimodularity, and disjoint-union identities on arbitrary
     finite multigraphs (`undirCutCard_submodular_eq`, `undirCutCard_posimodular_eq`,
     `undirCutCard_disjoint_union_eq`).
   - Odd global mincut non-crossing, cross-freeness, rooted laminarity, signed-cut TU, dicut TU,
     and directed-cut unsigned TU (`odd_mincut_not_crosses`, `odd_mincut_isCrossFree`,
     `odd_mincut_rooted_isLaminar`, `odd_mincut_signedCut_isTotallyUnimodular`,
     `odd_mincut_dicut_isTotallyUnimodular`, `odd_mincut_directed_isTotallyUnimodular`), plus
     block-diagonal closure of equitable row signing and TU (`blockDiag_isTotallyUnimodular`).
   - Universal dual-cut lower bound `≥ 3` for all connected simple combinatorial maps at all genera
     (`OrientedCombMap.simple_dual_cut_card_ge_three`, `CombMap.simple_dual_edge_cut_card_ge_three`).
   - Algebraic zero-topology total unimodularity and 7-axiom laminar nesting of simple directed
     3-cycles on every finite simple planar oriented combinatorial map, connected or disconnected
     (`OrientedCombMap.simple_planar_dicycle3_isTotallyUnimodular`,
     `OrientedCombMap.simple_planar_dicycle3_laminar_nesting`).
-/

namespace DATG.Core.PlanarDuality

open scoped BigOperators Classical Matrix
open DATG.Core.CutFlow DATG.Core.LucchesiYounger

/-! ## Section 1: Permutation Orbits, Transposition Surgery & Single-Element Splicing -/

section PermOrbits

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The orbit equivalence relation of a permutation `π : Equiv.Perm D`. -/
def orbitSetoid (π : Equiv.Perm D) : Setoid D where
  r := π.SameCycle
  iseqv := ⟨fun x => Equiv.Perm.SameCycle.refl π x,
            fun h => h.symm,
            fun h₁ h₂ => h₁.trans h₂⟩

/-- The finite quotient type of orbits of `π`. -/
abbrev Orbit (π : Equiv.Perm D) : Type _ := Quotient (orbitSetoid π)

/-- Canonical projection from an element to its `π`-orbit. -/
def orbitOf (π : Equiv.Perm D) (d : D) : Orbit π :=
  Quotient.mk (orbitSetoid π) d

/-- Number of orbits of a permutation `π : Equiv.Perm D`. -/
noncomputable def numOrbits (π : Equiv.Perm D) : ℕ :=
  Fintype.card (Orbit π)

/-- Size of a given orbit `q` of `π`. -/
noncomputable def orbitSize (π : Equiv.Perm D) (q : Orbit π) : ℕ :=
  (Finset.univ.filter fun d => orbitOf π d = q).card

omit [Fintype D] [DecidableEq D] in
lemma orbitOf_eq_iff {π : Equiv.Perm D} {x y : D} :
    orbitOf π x = orbitOf π y ↔ π.SameCycle x y :=
  Quotient.eq'

omit [Fintype D] [DecidableEq D] in
lemma sameCycle_apply (π : Equiv.Perm D) (x : D) : π.SameCycle x (π x) :=
  ⟨1, by simp⟩

omit [Fintype D] [DecidableEq D] in
lemma sameCycle_inv_apply (π : Equiv.Perm D) (x : D) : π.SameCycle x (π⁻¹ x) :=
  ⟨-1, by simp⟩

omit [Fintype D] [DecidableEq D] in
lemma orbitOf_apply (π : Equiv.Perm D) (d : D) :
    orbitOf π (π d) = orbitOf π d :=
  orbitOf_eq_iff.mpr (sameCycle_apply π d).symm

omit [Fintype D] [DecidableEq D] in
lemma orbitOf_symm_apply (π : Equiv.Perm D) (d : D) :
    orbitOf π (π⁻¹ d) = orbitOf π d :=
  orbitOf_eq_iff.mpr (sameCycle_inv_apply π d).symm

omit [Fintype D] [DecidableEq D] in
lemma orbitOf_surjective (π : Equiv.Perm D) : Function.Surjective (orbitOf π) :=
  fun q => Quotient.inductionOn q fun d => ⟨d, rfl⟩

omit [DecidableEq D] in
lemma sum_orbitSize_eq_card (π : Equiv.Perm D) :
    ∑ q : Orbit π, orbitSize π q = Fintype.card D := by
  unfold orbitSize
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset D))
    (t := (Finset.univ : Finset (Orbit π))) (f := orbitOf π) (fun _ _ => Finset.mem_univ _)
  simpa using h.symm

omit [DecidableEq D] in
lemma orbitSize_pos (π : Equiv.Perm D) (q : Orbit π) : 0 < orbitSize π q := by
  obtain ⟨d, rfl⟩ := orbitOf_surjective π q
  exact Finset.card_pos.mpr ⟨d, by simp⟩

omit [Fintype D] [DecidableEq D] in
lemma sameCycle_inv_iff (π : Equiv.Perm D) (x y : D) :
    π⁻¹.SameCycle x y ↔ π.SameCycle x y := by
  constructor <;> rintro ⟨k, hk⟩
  · exact ⟨-k, by simpa [zpow_neg] using hk⟩
  · exact ⟨-k, by simpa [zpow_neg] using hk⟩

omit [DecidableEq D] in
/-- Inverting a permutation preserves the number of orbits. -/
theorem numOrbits_inv (π : Equiv.Perm D) : numOrbits π⁻¹ = numOrbits π := by
  unfold numOrbits
  refine Fintype.card_congr ?_
  refine
    { toFun := Quotient.lift (orbitOf π) fun x y h =>
        orbitOf_eq_iff.mpr ((sameCycle_inv_iff π x y).mp h)
      invFun := Quotient.lift (orbitOf π⁻¹) fun x y h =>
        orbitOf_eq_iff.mpr ((sameCycle_inv_iff π x y).mpr h)
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun q => Quotient.inductionOn q fun _ => rfl }

/-- Transporting a permutation along an equivalence `e : D₁ ≃ D₂` preserves `numOrbits`. -/
theorem numOrbits_conj_equiv {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂] (e : D₁ ≃ D₂) (π : Equiv.Perm D₁) :
    numOrbits (e.symm.trans (π.trans e)) = numOrbits π := by
  let π' : Equiv.Perm D₂ := e.symm.trans (π.trans e)
  have hpow : ∀ (k : ℤ) (x : D₁), (π' ^ k) (e x) = e ((π ^ k) x) := by
    intro k x
    induction k using Int.induction_on generalizing x with
    | zero => simp
    | succ n ih =>
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply,
        show π' (e x) = e (π x) from by simp [π'], ih (π x)]
      simp [zpow_add, Equiv.Perm.mul_apply]
    | pred n ih =>
      have hinv : ∀ y : D₁, π'⁻¹ (e y) = e (π⁻¹ y) := by
        intro y
        apply π'.injective
        simp [π']
      simp only [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
      rw [hinv, show (π' ^ (-(n : ℤ))) (e (π⁻¹ x)) = e ((π ^ (-(n : ℤ))) (π⁻¹ x)) from ih (π⁻¹ x)]
  have hsc : ∀ x y : D₁, π'.SameCycle (e x) (e y) ↔ π.SameCycle x y := by
    intro x y
    constructor <;> rintro ⟨k, hk⟩
    · refine ⟨k, e.injective ?_⟩
      rw [← hpow k x, hk]
    · exact ⟨k, by rw [hpow k x, hk]⟩
  unfold numOrbits
  refine Fintype.card_congr ?_
  refine
    { toFun := Quotient.lift (fun y => orbitOf π (e.symm y)) fun y₁ y₂ h => by
        apply orbitOf_eq_iff.mpr
        rw [← hsc (e.symm y₁) (e.symm y₂)]
        have h' : π'.SameCycle y₁ y₂ := h
        simpa using h'
      invFun := Quotient.lift (fun x => orbitOf π' (e x)) fun x₁ x₂ h =>
        orbitOf_eq_iff.mpr ((hsc x₁ x₂).mpr h)
      left_inv := fun q => Quotient.inductionOn q fun y => by
        change orbitOf π' (e (e.symm y)) = orbitOf π' y
        simp
      right_inv := fun q => Quotient.inductionOn q fun x => by
        change orbitOf π (e.symm (e x)) = orbitOf π x
        simp }

/-- Conjugating a permutation preserves the number of orbits. -/
theorem numOrbits_conj (p π : Equiv.Perm D) : numOrbits (p * π * p⁻¹) = numOrbits π := by
  have heq : p * π * p⁻¹ = p.symm.trans (π.trans p) := by
    ext x; simp [Equiv.Perm.mul_apply]
  rw [heq]
  exact numOrbits_conj_equiv p π

omit [DecidableEq D] in
/-- On a finite type, `π.SameCycle x y` holds iff some natural iterate `(π ^ n) x = y`. -/
lemma sameCycle_iff_exists_nat_pow (π : Equiv.Perm D) (x y : D) :
    π.SameCycle x y ↔ ∃ n : ℕ, (π ^ n) x = y := by
  constructor
  · rintro ⟨k, hk⟩
    -- Find a positive period `p` of `x` under `π`.
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => (π ^ m) x)
    have hper_ex : ∃ p : ℕ, 0 < p ∧ (π ^ p) x = x := by
      by_cases hlt : i < j
      · refine ⟨j - i, by omega, (π ^ i).injective ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact heq.symm
      · refine ⟨i - j, by omega, (π ^ j).injective ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (by omega)]; exact heq
    obtain ⟨p, hp_pos, hp⟩ := hper_ex
    have hzper : ∀ q : ℤ, (π ^ (q * (p : ℤ))) x = x := by
      intro q
      induction q using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [add_mul, one_mul, zpow_add, Equiv.Perm.mul_apply, zpow_natCast, hp, ih]
      | pred m ih =>
        have hpinv : (π ^ (-(p : ℤ))) x = x := by
          apply (π ^ p).injective
          have h1 : (π ^ p) ((π ^ (-(p : ℤ))) x) = x := by
            rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero]; rfl
          rw [h1, hp]
        rw [sub_mul, one_mul, zpow_sub, Equiv.Perm.mul_apply,
          show (π ^ (p : ℤ))⁻¹ = π ^ (-(p : ℤ)) from (zpow_neg π (p : ℤ)).symm, hpinv, ih]
    let r : ℤ := k % (p : ℤ)
    have hr_nn : 0 ≤ r := Int.emod_nonneg k (by exact_mod_cast Nat.ne_of_gt hp_pos)
    refine ⟨r.toNat, ?_⟩
    rw [← zpow_natCast, Int.toNat_of_nonneg hr_nn]
    have hdiv : (p : ℤ) * (k / (p : ℤ)) + r = k := Int.mul_ediv_add_emod k (p : ℤ)
    rw [← hk, ← hdiv, add_comm, zpow_add, Equiv.Perm.mul_apply, mul_comm (p : ℤ), hzper]
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa using hn⟩

/-- If `π.SameCycle a b` with `a ≠ b`, then `π * swap a b` separates `a` and `b` into distinct
cycles. -/
lemma not_sameCycle_mul_swap_of_sameCycle (π : Equiv.Perm D) {a b : D}
    (hab : a ≠ b) (h : π.SameCycle a b) :
    ¬ (π * Equiv.swap a b).SameCycle a b := by
  let P : ℕ → Prop := fun m => 0 < m ∧ (π ^ m) a = b
  have hPex : ∃ m, P m := by
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow π a b).mp h
    by_cases hn0 : n = 0
    · subst hn0; exact False.elim (hab (by simpa using hn))
    · exact ⟨n, Nat.pos_of_ne_zero hn0, hn⟩
  let m := Nat.find hPex
  have hm : P m := Nat.find_spec hPex
  have hmin : ∀ j, 0 < j → j < m → (π ^ j) a ≠ b := fun j hj hjm hjb =>
    Nat.find_min hPex hjm ⟨hj, hjb⟩
  have hno_a : ∀ j, 0 < j → j < m → (π ^ j) a ≠ a := by
    intro j hj hjm hja
    have hsub : (π ^ (m - j)) a = b := by
      have h1 : (π ^ (m - j)) ((π ^ j) a) = (π ^ m) a := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hjm)]
      rw [hja] at h1
      exact h1.trans hm.2
    exact hmin (m - j) (by omega) (by omega) hsub
  let A : Finset D := (Finset.Icc 1 m).image fun j => (π ^ j) a
  let π' : Equiv.Perm D := π * Equiv.swap a b
  have hbA : b ∈ A := Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm.1, le_rfl⟩, hm.2⟩
  have haA : a ∉ A := by
    intro ha
    rcases Finset.mem_image.mp ha with ⟨j, hj, hja⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    by_cases hjeq : j = m
    · subst hjeq; exact hab (hja.symm.trans hm.2)
    · exact hno_a j (by omega) (by omega) hja
  have hclosed : ∀ x ∈ A, π' x ∈ A := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjm⟩
    by_cases hjeq : j = m
    · subst hjeq
      rw [hm.2]
      have h1 : π' b = π a := by simp [π', Equiv.Perm.mul_apply]
      rw [h1]
      exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hm.1⟩, by simp⟩
    · have hne_a : (π ^ j) a ≠ a := hno_a j (by omega) (by omega)
      have hne_b : (π ^ j) a ≠ b := hmin j (by omega) (by omega)
      have h1 : π' ((π ^ j) a) = (π ^ (j + 1)) a := by
        simp only [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_a hne_b,
          pow_succ']
      rw [h1]
      exact Finset.mem_image.mpr ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hpow_closed : ∀ n : ℕ, ∀ x ∈ A, (π' ^ n) x ∈ A := by
    intro n
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n ih =>
      intro x hx
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hclosed _ (ih x hx)
  intro hsc
  obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow π' b a).mp hsc.symm
  exact haA (hn ▸ hpow_closed n b hbA)

/-- If `¬ π.SameCycle a b` with `a ≠ b`, then `π * swap a b` merges their two orbits and reduces
`numOrbits` by `1`. -/
lemma numOrbits_mul_swap_of_not_sameCycle (π : Equiv.Perm D) {a b : D}
    (_hab : a ≠ b) (hnot : ¬ π.SameCycle a b) :
    numOrbits (π * Equiv.swap a b) + 1 = numOrbits π := by
  let π' : Equiv.Perm D := π * Equiv.swap a b
  have hπ'_ne : ∀ x, x ≠ a → x ≠ b → π' x = π x := fun x hxa hxb => by
    simp [π', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hπ'_a : π' a = π b := by simp [π', Equiv.Perm.mul_apply]
  have hπ'_b : π' b = π a := by simp [π', Equiv.Perm.mul_apply]
  have hfollow : ∀ x y : D, π.SameCycle x y →
      (∀ z : D, π.SameCycle x z → z ≠ a ∧ z ≠ b) → π'.SameCycle x y := by
    intro x y hxy havoid
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow π x y).mp hxy
    have hagree : ∀ k : ℕ, (π' ^ k) x = (π ^ k) x := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        have ⟨ha', hb'⟩ := havoid ((π ^ k) x) ((sameCycle_iff_exists_nat_pow π x _).mpr ⟨k, rfl⟩)
        exact hπ'_ne _ ha' hb'
    exact (sameCycle_iff_exists_nat_pow π' x y).mpr ⟨n, (hagree n).trans hn⟩
  have hreach_side : ∀ (u v : D), ¬ π.SameCycle u v →
      π' v = π u → (∀ z, z ≠ u → z ≠ v → π' z = π z) →
      ∀ x : D, π.SameCycle u x → π'.SameCycle v x := by
    intro u v hnuv hvu hother x hux
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow π u x).mp hux
    have hind : ∀ k : ℕ, (∀ j, 0 < j → j < k → (π ^ j) u ≠ u) →
        0 < k → (π' ^ k) v = (π ^ k) u := by
      intro k
      induction k with
      | zero => intro _ h0; omega
      | succ k ih =>
        intro hno _
        by_cases hk0 : k = 0
        · subst hk0; simpa using hvu
        · have hkpos : 0 < k := Nat.pos_of_ne_zero hk0
          rw [pow_succ', Equiv.Perm.mul_apply, ih (fun j hj hjk => hno j hj (by omega)) hkpos,
            pow_succ', Equiv.Perm.mul_apply]
          exact hother _ (hno k hkpos (by omega))
            (fun heq => hnuv ((sameCycle_iff_exists_nat_pow π u v).mpr ⟨k, heq⟩))
    by_cases hxu : x = u
    · rw [hxu]
      let Per : ℕ → Prop := fun p => 0 < p ∧ (π ^ p) u = u
      have hPer : ∃ p, Per p := by
        obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (π ^ k) u)
        wlog hlt : i < j generalizing i j
        · exact this j i hij.symm heq.symm (by omega)
        refine ⟨j - i, by omega, (π ^ i).injective ?_⟩
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact heq.symm
      let p := Nat.find hPer
      have hp : Per p := Nat.find_spec hPer
      have hpmin : ∀ j, 0 < j → j < p → (π ^ j) u ≠ u := fun j hj hjp hju =>
        Nat.find_min hPer hjp ⟨hj, hju⟩
      exact (sameCycle_iff_exists_nat_pow π' v u).mpr ⟨p, (hind p hpmin hp.1).trans hp.2⟩
    · let Q : ℕ → Prop := fun m => (π ^ m) u = x
      have hQex : ∃ m, Q m := ⟨n, hn⟩
      let m := Nat.find hQex
      have hm : (π ^ m) u = x := Nat.find_spec hQex
      have hmpos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0] at hm
        exact hxu (by simpa using hm.symm)
      have hno : ∀ j, 0 < j → j < m → (π ^ j) u ≠ u := by
        intro j hj hjm hju
        have hsub : (π ^ (m - j)) u = x := by
          have h1 : (π ^ (m - j)) ((π ^ j) u) = (π ^ m) u := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hjm)]
          rw [hju] at h1
          exact h1.trans hm
        exact Nat.find_min hQex (by omega : m - j < m) hsub
      exact (sameCycle_iff_exists_nat_pow π' v x).mpr ⟨m, (hind m hno hmpos).trans hm⟩
  have hreach_a : ∀ x : D, π.SameCycle a x → π'.SameCycle b x :=
    hreach_side a b hnot hπ'_b hπ'_ne
  have hreach_b : ∀ x : D, π.SameCycle b x → π'.SameCycle a x :=
    hreach_side b a (fun h => hnot h.symm) hπ'_a (fun z hzb hza => hπ'_ne z hza hzb)
  have hmerge : π'.SameCycle a b := hreach_b b (Equiv.Perm.SameCycle.refl π b)
  let f : Orbit π → Orbit π' :=
    Quotient.lift (orbitOf π') fun x y hxy => by
      apply orbitOf_eq_iff.mpr
      by_cases hxa : π.SameCycle a x
      · exact (hreach_a x hxa).symm.trans (hreach_a y (hxa.trans hxy))
      · by_cases hxb : π.SameCycle b x
        · exact (hreach_b x hxb).symm.trans (hreach_b y (hxb.trans hxy))
        · exact hfollow x y hxy fun z hxz =>
            ⟨fun hza => hxa (hza ▸ hxz).symm, fun hzb => hxb (hzb ▸ hxz).symm⟩
  have hf_surj : Function.Surjective f := fun q =>
    Quotient.inductionOn q fun d => ⟨orbitOf π d, rfl⟩
  have hrel : ∀ x y : D, π'.SameCycle x y →
      π.SameCycle x y ∨ ((π.SameCycle a x ∨ π.SameCycle b x) ∧ (π.SameCycle a y ∨ π.SameCycle b y)) := by
    let R : D → Prop := fun z => π.SameCycle a z ∨ π.SameCycle b z
    have hstep : ∀ z : D, π.SameCycle z (π' z) ∨ (R z ∧ R (π' z)) := by
      intro z
      by_cases hza : z = a
      · rw [hza]
        refine Or.inr ⟨Or.inl (Equiv.Perm.SameCycle.refl π a), Or.inr ?_⟩
        rw [hπ'_a]; exact sameCycle_apply π b
      · by_cases hzb : z = b
        · rw [hzb]
          refine Or.inr ⟨Or.inr (Equiv.Perm.SameCycle.refl π b), Or.inl ?_⟩
          rw [hπ'_b]; exact sameCycle_apply π a
        · left; rw [hπ'_ne z hza hzb]; exact sameCycle_apply π z
    intro x y hxy
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow π' x y).mp hxy
    rw [← hn]
    clear hn hxy y
    induction n with
    | zero => left; simpa using Equiv.Perm.SameCycle.refl π x
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      rcases ih with h1 | ⟨hxR, hnR⟩
      · rcases hstep ((π' ^ n) x) with h2 | ⟨hnR, hsR⟩
        · exact Or.inl (h1.trans h2)
        · refine Or.inr ⟨?_, hsR⟩
          rcases hnR with ha | hb
          · exact Or.inl (ha.trans h1.symm)
          · exact Or.inr (hb.trans h1.symm)
      · rcases hstep ((π' ^ n) x) with h2 | ⟨_, hsR⟩
        · refine Or.inr ⟨hxR, ?_⟩
          rcases hnR with ha | hb
          · exact Or.inl (ha.trans h2)
          · exact Or.inr (hb.trans h2)
        · exact Or.inr ⟨hxR, hsR⟩
  have hqa_ne_qb : orbitOf π a ≠ orbitOf π b := fun h => hnot (orbitOf_eq_iff.mp h)
  have hf_eq : f (orbitOf π a) = f (orbitOf π b) := orbitOf_eq_iff.mpr hmerge
  let S := {q : Orbit π // q ≠ orbitOf π b}
  have hbij : Function.Bijective (fun q : S => f q.1) := by
    constructor
    · intro q₁ q₂ h
      obtain ⟨x, hx⟩ := orbitOf_surjective π q₁.1
      obtain ⟨y, hy⟩ := orbitOf_surjective π q₂.1
      change f q₁.1 = f q₂.1 at h
      rw [← hx, ← hy] at h
      have hxy : π'.SameCycle x y := orbitOf_eq_iff.mp h
      apply Subtype.ext
      rw [← hx, ← hy]
      rcases hrel x y hxy with hsame | ⟨hxR, hyR⟩
      · exact orbitOf_eq_iff.mpr hsame
      · rcases hxR with hxa | hxb <;> rcases hyR with hya | hyb
        · exact orbitOf_eq_iff.mpr (hxa.symm.trans hya)
        · exact False.elim (q₂.2 (hy ▸ orbitOf_eq_iff.mpr hyb.symm))
        · exact False.elim (q₁.2 (hx ▸ orbitOf_eq_iff.mpr hxb.symm))
        · exact orbitOf_eq_iff.mpr (hxb.symm.trans hyb)
    · intro r
      obtain ⟨q, rfl⟩ := hf_surj r
      by_cases hqb : q = orbitOf π b
      · subst hqb; exact ⟨⟨orbitOf π a, hqa_ne_qb⟩, hf_eq⟩
      · exact ⟨⟨q, hqb⟩, rfl⟩
  have hcardS : Fintype.card S = numOrbits π' := Fintype.card_congr (Equiv.ofBijective _ hbij)
  have hcard_split : Fintype.card S + 1 = Fintype.card (Orbit π) := by
    have hcomp := Fintype.card_subtype_compl (p := fun q : Orbit π => q = orbitOf π b)
    have h1 : Fintype.card {q : Orbit π // q = orbitOf π b} = 1 := Fintype.card_unique
    change Fintype.card {q : Orbit π // ¬ q = orbitOf π b} + 1 = Fintype.card (Orbit π)
    have hle : Fintype.card {q : Orbit π // q = orbitOf π b} ≤ Fintype.card (Orbit π) :=
      Fintype.card_subtype_le _
    omega
  change numOrbits π' + 1 = numOrbits π
  rw [← hcardS]
  exact hcard_split

/-- **Transposition Orbit Lemma:**
Multiplying `π` on the right by `Equiv.swap a b` (`a ≠ b`) adds `1` orbit if `a, b` lie in the
same `π`-cycle, and removes `1` orbit if they lie in distinct `π`-cycles. -/
theorem numOrbits_mul_swap (π : Equiv.Perm D) {a b : D} (hab : a ≠ b) :
    (numOrbits (π * Equiv.swap a b) : ℤ) =
      (numOrbits π : ℤ) + if π.SameCycle a b then 1 else -1 := by
  by_cases h : π.SameCycle a b
  · have hnot : ¬ (π * Equiv.swap a b).SameCycle a b :=
      not_sameCycle_mul_swap_of_sameCycle π hab h
    have hmerge := numOrbits_mul_swap_of_not_sameCycle (π * Equiv.swap a b) hab hnot
    have hback : π * Equiv.swap a b * Equiv.swap a b = π := by
      ext x; simp
    rw [hback] at hmerge
    simp only [h, ite_true]
    omega
  · have hmerge := numOrbits_mul_swap_of_not_sameCycle π hab h
    simp only [h, ite_false]
    omega

/-- Delete a single element `a : D` from a permutation `π : Equiv.Perm D` by splicing over `a`. -/
def spliceOut (π : Equiv.Perm D) (a : D) : Equiv.Perm {x : D // x ≠ a} where
  toFun x :=
    if h : π x.1 = a then
      ⟨π a, fun heq => x.2 (π.injective (h.trans heq.symm))⟩
    else
      ⟨π x.1, h⟩
  invFun y :=
    if h : π⁻¹ y.1 = a then
      ⟨π⁻¹ a, fun heq => y.2 (π⁻¹.injective (h.trans heq.symm))⟩
    else
      ⟨π⁻¹ y.1, h⟩
  left_inv x := by
    ext
    dsimp only
    by_cases h : π x.1 = a
    · simp only [h, ↓reduceDIte]
      have h1 : π⁻¹ (π a) = a := by simp
      simp only [h1, ↓reduceDIte]
      exact π.injective (by simpa using h.symm)
    · simp only [h, ↓reduceDIte]
      have h1 : π⁻¹ (π x.1) ≠ a := by simpa using x.2
      simp only [h1, ↓reduceDIte]
      simp
  right_inv y := by
    ext
    dsimp only
    by_cases h : π⁻¹ y.1 = a
    · simp only [h, ↓reduceDIte]
      have h1 : π (π⁻¹ a) = a := by simp
      simp only [h1, ↓reduceDIte]
      exact π⁻¹.injective (by simpa using h.symm)
    · simp only [h, ↓reduceDIte]
      have h1 : π (π⁻¹ y.1) ≠ a := by simpa using y.2
      simp only [h1, ↓reduceDIte]
      simp

omit [Fintype D] in
@[simp]
lemma spliceOut_apply_val (π : Equiv.Perm D) (a : D) (x : {x : D // x ≠ a}) :
    (spliceOut π a x).1 = if π x.1 = a then π a else π x.1 := by
  unfold spliceOut
  change (if h : π x.1 = a then (⟨π a, _⟩ : {x : D // x ≠ a}) else ⟨π x.1, h⟩).1 = _
  by_cases h : π x.1 = a
  · rw [dite_eq_left h, ite_eq_left h]
  · rw [dite_eq_right h, ite_eq_right h]

omit [Fintype D] in
lemma spliceOut_inv (π : Equiv.Perm D) (a : D) :
    (spliceOut π a)⁻¹ = spliceOut π⁻¹ a := by
  ext y
  have hL : ((spliceOut π a)⁻¹ y).1 = if π⁻¹ y.1 = a then π⁻¹ a else π⁻¹ y.1 := by
    change (if h : π⁻¹ y.1 = a then (⟨π⁻¹ a, _⟩ : {x : D // x ≠ a}) else ⟨π⁻¹ y.1, h⟩).1 = _
    by_cases h : π⁻¹ y.1 = a
    · rw [dite_eq_left h, ite_eq_left h]
    · rw [dite_eq_right h, ite_eq_right h]
  rw [hL, spliceOut_apply_val]

lemma spliceOut_sameCycle_iff (π : Equiv.Perm D) (a : D) (x y : {x : D // x ≠ a}) :
    (spliceOut π a).SameCycle x y ↔ π.SameCycle x.1 y.1 := by
  let ρ := spliceOut π a
  constructor
  · intro h
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow ρ x y).mp h
    rw [← hn]
    clear hn h y
    induction n with
    | zero => simpa using Equiv.Perm.SameCycle.refl π x.1
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hstep : π.SameCycle ((ρ ^ n) x).1 (ρ ((ρ ^ n) x)).1 := by
        rw [spliceOut_apply_val]
        split_ifs with h
        · have h1 : π.SameCycle ((ρ ^ n) x).1 a := by
            have := sameCycle_apply π ((ρ ^ n) x).1; rwa [h] at this
          exact h1.trans (sameCycle_apply π a)
        · exact sameCycle_apply π ((ρ ^ n) x).1
      exact ih.trans hstep
  · intro h
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow π x.1 y.1).mp h
    have hstep_from : ∀ (k : ℕ) (z : {x : D // x ≠ a}),
        (hkne : (π ^ k) z.1 ≠ a) → ρ.SameCycle z ⟨(π ^ k) z.1, hkne⟩ := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro z hne
        match k with
        | 0 => exact Equiv.Perm.SameCycle.refl ρ z
        | k + 1 =>
          by_cases hk : (π ^ k) z.1 = a
          · match k with
            | 0 => exact False.elim (z.2 (by simpa using hk))
            | j + 1 =>
              have hjne : (π ^ j) z.1 ≠ a := by
                intro hprev
                have h1 : π a = a := by
                  have := congrArg π hprev
                  rw [← Equiv.Perm.mul_apply, ← pow_succ'] at this
                  exact this.symm.trans hk
                have h2 : (π ^ (j + 2)) z.1 = a := by
                  rw [pow_succ', Equiv.Perm.mul_apply, hk, h1]
                exact hne h2
              have hprev := ih j (by omega) z hjne
              have hρ : ρ ⟨(π ^ j) z.1, hjne⟩ = ⟨(π ^ (j + 2)) z.1, hne⟩ := by
                ext
                rw [spliceOut_apply_val]
                have hnext : π ((π ^ j) z.1) = a := by
                  rw [← Equiv.Perm.mul_apply, ← pow_succ']; exact hk
                have hpa : π a = (π ^ (j + 2)) z.1 := by
                  rw [pow_succ', Equiv.Perm.mul_apply, hk]
                simp [hnext, hpa]
              have hstep := sameCycle_apply ρ ⟨(π ^ j) z.1, hjne⟩
              rw [hρ] at hstep
              exact hprev.trans hstep
          · have hprev := ih k (by omega) z hk
            have hρ : ρ ⟨(π ^ k) z.1, hk⟩ = ⟨(π ^ (k + 1)) z.1, hne⟩ := by
              ext
              rw [spliceOut_apply_val]
              have hnext : π ((π ^ k) z.1) = (π ^ (k + 1)) z.1 := by
                rw [pow_succ', Equiv.Perm.mul_apply]
              simp [hnext, hne]
            have hstep := sameCycle_apply ρ ⟨(π ^ k) z.1, hk⟩
            rw [hρ] at hstep
            exact hprev.trans hstep
    have hh := hstep_from n x (by rw [hn]; exact y.2)
    have hyeq : (⟨(π ^ n) x.1, by rw [hn]; exact y.2⟩ : {x : D // x ≠ a}) = y := Subtype.ext hn
    rwa [hyeq] at hh

/-- Exact orbit-count change under `spliceOut`: drops `1` orbit iff `a` is a fixed point of `π`. -/
theorem numOrbits_spliceOut (π : Equiv.Perm D) (a : D) :
    (numOrbits (spliceOut π a) : ℤ) =
      (numOrbits π : ℤ) - if π a = a then 1 else 0 := by
  let ρ := spliceOut π a
  let f : Orbit ρ → Orbit π :=
    Quotient.lift (fun x => orbitOf π x.1) fun x y h =>
      orbitOf_eq_iff.mpr ((spliceOut_sameCycle_iff π a x y).mp h)
  have hf_inj : Function.Injective f := by
    intro q₁ q₂ h
    obtain ⟨x, rfl⟩ := orbitOf_surjective ρ q₁
    obtain ⟨y, rfl⟩ := orbitOf_surjective ρ q₂
    exact orbitOf_eq_iff.mpr ((spliceOut_sameCycle_iff π a x y).mpr (orbitOf_eq_iff.mp h))
  by_cases hfix : π a = a
  · have hbij : Function.Bijective (fun q : Orbit ρ =>
        (⟨f q, by
          obtain ⟨x, rfl⟩ := orbitOf_surjective ρ q
          intro heq
          have hsc : π.SameCycle a x.1 := (orbitOf_eq_iff.mp heq).symm
          obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow π a x.1).mp hsc
          have hpow : ∀ k : ℕ, (π ^ k) a = a := fun k => by
            induction k with
            | zero => simp
            | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
          exact x.2 (hn.symm.trans (hpow n))⟩ : {q : Orbit π // q ≠ orbitOf π a})) := by
      constructor
      · intro q₁ q₂ h; exact hf_inj (congrArg Subtype.val h)
      · rintro ⟨q, hne⟩
        obtain ⟨d, rfl⟩ := orbitOf_surjective π q
        have hda : d ≠ a := fun h => hne (by rw [h])
        exact ⟨orbitOf ρ ⟨d, hda⟩, Subtype.ext rfl⟩
    have hcard := Fintype.card_congr (Equiv.ofBijective _ hbij)
    have hsplit : Fintype.card {q : Orbit π // q ≠ orbitOf π a} + 1 = Fintype.card (Orbit π) := by
      have hcomp := Fintype.card_subtype_compl (p := fun q : Orbit π => q = orbitOf π a)
      have h1 : Fintype.card {q : Orbit π // q = orbitOf π a} = 1 := Fintype.card_unique
      have hle : Fintype.card {q : Orbit π // q = orbitOf π a} ≤ Fintype.card (Orbit π) :=
        Fintype.card_subtype_le _
      change Fintype.card {q : Orbit π // ¬ q = orbitOf π a} + 1 = Fintype.card (Orbit π)
      omega
    simp only [hfix, ite_true]
    change (Fintype.card (Orbit ρ) : ℤ) = (Fintype.card (Orbit π) : ℤ) - 1
    rw [hcard]; omega
  · have hsurj : Function.Surjective f := by
      intro q
      obtain ⟨d, rfl⟩ := orbitOf_surjective π q
      by_cases hda : d = a
      · rw [hda]
        exact ⟨orbitOf ρ ⟨π a, hfix⟩, orbitOf_apply π a⟩
      · exact ⟨orbitOf ρ ⟨d, hda⟩, rfl⟩
    have hcard := Fintype.card_congr (Equiv.ofBijective f ⟨hf_inj, hsurj⟩)
    simp only [hfix, ite_false]
    change (Fintype.card (Orbit ρ) : ℤ) = (Fintype.card (Orbit π) : ℤ) - 0
    rw [hcard]; omega

/-- Transport `spliceOut (spliceOut π a) b` to `{x : D // x ≠ a ∧ x ≠ b}`. -/
def spliceOutPair (π : Equiv.Perm D) {a b : D} (hab : a ≠ b) :
    Equiv.Perm {x : D // x ≠ a ∧ x ≠ b} :=
  let e : {x : {x : D // x ≠ a} // x ≠ ⟨b, hab.symm⟩} ≃ {x : D // x ≠ a ∧ x ≠ b} :=
    { toFun := fun x => ⟨x.1.1, x.1.2, fun h => x.2 (Subtype.ext h)⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  e.symm.trans ((spliceOut (spliceOut π a) ⟨b, hab.symm⟩).trans e)

lemma spliceOutPair_sameCycle_iff (π : Equiv.Perm D) {a b : D} (hab : a ≠ b)
    (x y : {x : D // x ≠ a ∧ x ≠ b}) :
    (spliceOutPair π hab).SameCycle x y ↔ π.SameCycle x.1 y.1 := by
  let e : {z : {z : D // z ≠ a} // z ≠ ⟨b, hab.symm⟩} ≃ {z : D // z ≠ a ∧ z ≠ b} :=
    { toFun := fun z => ⟨z.1.1, z.1.2, fun h => z.2 (Subtype.ext h)⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, fun h => z.2.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let ρ := spliceOut (spliceOut π a) ⟨b, hab.symm⟩
  have hpow : ∀ (k : ℤ) (z : {z : {z : D // z ≠ a} // z ≠ ⟨b, hab.symm⟩}),
      ((spliceOutPair π hab) ^ k) (e z) = e ((ρ ^ k) z) := by
    intro k z
    induction k using Int.induction_on generalizing z with
    | zero => simp
    | succ n ih =>
      rw [zpow_add, zpow_one, Equiv.Perm.mul_apply,
        show spliceOutPair π hab (e z) = e (ρ z) from by simp [spliceOutPair, ρ, e], ih (ρ z)]
      simp [zpow_add, Equiv.Perm.mul_apply]
    | pred n ih =>
      have hinv : ∀ w, (spliceOutPair π hab)⁻¹ (e w) = e (ρ⁻¹ w) := fun w =>
        (spliceOutPair π hab).injective (by simp [spliceOutPair, ρ, e])
      simp only [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
      rw [hinv, ih (ρ⁻¹ z)]
  let x' := e.symm x
  let y' := e.symm y
  have h1 : (spliceOutPair π hab).SameCycle x y ↔ ρ.SameCycle x' y' := by
    constructor <;> rintro ⟨k, hk⟩
    · refine ⟨k, e.injective ?_⟩
      rw [← hpow k x']; simpa [x', y'] using hk
    · refine ⟨k, ?_⟩
      have := hpow k x'; simpa [x', y', hk] using this
  rw [h1, spliceOut_sameCycle_iff, spliceOut_sameCycle_iff]
  simp [x', y', e]

omit [Fintype D] in
lemma spliceOutPair_inv (π : Equiv.Perm D) {a b : D} (hab : a ≠ b) :
    (spliceOutPair π hab)⁻¹ = spliceOutPair π⁻¹ hab := by
  ext x
  change ((spliceOut (spliceOut π a) ⟨b, hab.symm⟩)⁻¹ ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩).1.1 =
    (spliceOut (spliceOut π⁻¹ a) ⟨b, hab.symm⟩ ⟨⟨x.1, x.2.1⟩, fun h => x.2.2 (congrArg Subtype.val h)⟩).1.1
  rw [spliceOut_inv, spliceOut_inv]

omit [Fintype D] in
/-- Explicit value of `spliceOutPair π hab` on any `x ≠ a, b`. -/
lemma spliceOutPair_apply_val (π : Equiv.Perm D) {a b : D} (hab : a ≠ b)
    (x : {x : D // x ≠ a ∧ x ≠ b}) :
    (spliceOutPair π hab x).1 =
      if π x.1 = a then
        if π a = b then π b else π a
      else if π x.1 = b then
        if π b = a then π a else π b
      else π x.1 := by
  unfold spliceOutPair
  dsimp only [Equiv.trans_apply, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
  rw [spliceOut_apply_val]
  by_cases h1 : π x.1 = a
  · have hρx : (spliceOut π a ⟨x.1, x.2.1⟩).1 = π a := by simp [spliceOut_apply_val, h1]
    have hρb : (spliceOut π a ⟨b, hab.symm⟩).1 = if π b = a then π a else π b :=
      spliceOut_apply_val π a ⟨b, hab.symm⟩
    by_cases h2 : π a = b
    · have heq : spliceOut π a ⟨x.1, x.2.1⟩ = ⟨b, hab.symm⟩ := Subtype.ext (hρx.trans h2)
      have hba : π b ≠ a := fun hba => x.2.2 (π.injective (h1.trans hba.symm))
      simp [h1, h2, heq, hρb, hba]
    · have hne : spliceOut π a ⟨x.1, x.2.1⟩ ≠ ⟨b, hab.symm⟩ :=
        fun h => h2 (hρx.symm.trans (congrArg Subtype.val h))
      simp [h1, h2, hne, hρx]
  · have hρx : (spliceOut π a ⟨x.1, x.2.1⟩).1 = π x.1 := by simp [spliceOut_apply_val, h1]
    by_cases h2 : π x.1 = b
    · have heq : spliceOut π a ⟨x.1, x.2.1⟩ = ⟨b, hab.symm⟩ := Subtype.ext (hρx.trans h2)
      have hρb : (spliceOut π a ⟨b, hab.symm⟩).1 = if π b = a then π a else π b :=
        spliceOut_apply_val π a ⟨b, hab.symm⟩
      rw [ite_eq_right h1, ite_eq_left h2, heq, ite_eq_left rfl]
      exact hρb
    · have hne : spliceOut π a ⟨x.1, x.2.1⟩ ≠ ⟨b, hab.symm⟩ :=
        fun h => h2 (hρx.symm.trans (congrArg Subtype.val h))
      simp [h1, h2, hne, hρx]

/-- Exact orbit-count drop of `spliceOutPair π hab`: equals `2` for two fixed points, `1` for
one fixed point or a 2-cycle `{a, b}`, and `0` otherwise. -/
theorem numOrbits_spliceOutPair (π : Equiv.Perm D) {a b : D} (hab : a ≠ b) :
    (numOrbits π : ℤ) - (numOrbits (spliceOutPair π hab) : ℤ) =
      if π a = a ∧ π b = b then 2
      else if (π a = a ∧ π b ≠ b) ∨ (π a ≠ a ∧ π b = b) ∨ (π a = b ∧ π b = a) then 1
      else 0 := by
  have h1 : numOrbits (spliceOutPair π hab) =
      numOrbits (spliceOut (spliceOut π a) ⟨b, hab.symm⟩) :=
    numOrbits_conj_equiv _ _
  rw [h1, numOrbits_spliceOut, numOrbits_spliceOut]
  have hbfix : spliceOut π a ⟨b, hab.symm⟩ = ⟨b, hab.symm⟩ ↔ (π b = b ∨ (π b = a ∧ π a = b)) := by
    rw [Subtype.ext_iff, spliceOut_apply_val]
    by_cases hba : π b = a
    · simp only [hba, ite_true, true_and]
      exact ⟨fun h => Or.inr h, fun h => h.elim (fun hb => False.elim (hab hb)) id⟩
    · simp only [hba, ite_false, false_and, or_false]
  by_cases ha : π a = a <;> by_cases hb : π b = b
  · have hfix : spliceOut π a ⟨b, hab.symm⟩ = ⟨b, hab.symm⟩ := hbfix.mpr (Or.inl hb)
    simp only [ha, hb, hfix, and_self, ite_true]
    omega
  · have hnot : ¬ (π b = a ∧ π a = b) := fun ⟨_, h⟩ => hab (ha.symm.trans h)
    have hnfix : spliceOut π a ⟨b, hab.symm⟩ ≠ ⟨b, hab.symm⟩ := mt hbfix.mp (by tauto)
    rw [ite_eq_left ha, ite_eq_right hnfix, ite_eq_right (by tauto : ¬ (π a = a ∧ π b = b)),
        ite_eq_left (Or.inl ⟨ha, hb⟩)]
    omega
  · have hfix : spliceOut π a ⟨b, hab.symm⟩ = ⟨b, hab.symm⟩ := hbfix.mpr (Or.inl hb)
    rw [ite_eq_right ha, ite_eq_left hfix, ite_eq_right (by tauto : ¬ (π a = a ∧ π b = b)),
        ite_eq_left (Or.inr (Or.inl ⟨ha, hb⟩))]
    omega
  · by_cases h2 : π a = b ∧ π b = a
    · have hfix : spliceOut π a ⟨b, hab.symm⟩ = ⟨b, hab.symm⟩ := hbfix.mpr (Or.inr ⟨h2.2, h2.1⟩)
      rw [ite_eq_right ha, ite_eq_left hfix, ite_eq_right (by tauto : ¬ (π a = a ∧ π b = b)),
          ite_eq_left (Or.inr (Or.inr h2))]
      omega
    · have hnfix : spliceOut π a ⟨b, hab.symm⟩ ≠ ⟨b, hab.symm⟩ := mt hbfix.mp (by tauto)
      rw [ite_eq_right ha, ite_eq_right hnfix, ite_eq_right (by tauto : ¬ (π a = a ∧ π b = b)),
          ite_eq_right (by tauto : ¬ ((π a = a ∧ π b ≠ b) ∨ (π a ≠ a ∧ π b = b) ∨ (π a = b ∧ π b = a)))]
      omega

end PermOrbits

/-! ## Section 2: Finite Combinatorial Maps / Rotation Systems & Edge-Deletion Surgery -/

/-- A finite combinatorial map (rotation system) on a finite dart set `D`:
`α` is a fixed-point-free involution pairing opposite darts of each edge, and `σ` is the vertex
rotation permutation. -/
structure CombMap (D : Type*) [Fintype D] [DecidableEq D] where
  /-- Edge-reversal fixed-point-free involution. -/
  α : Equiv.Perm D
  /-- Vertex cyclic rotation permutation. -/
  σ : Equiv.Perm D
  /-- `α` is an involution (`α (α d) = d`). -/
  α_invol : ∀ d : D, α (α d) = d
  /-- `α` has no fixed points. -/
  α_ne : ∀ d : D, α d ≠ d

namespace CombMap

variable {D : Type*} [Fintype D] [DecidableEq D]

lemma α_inv (M : CombMap D) : M.α⁻¹ = M.α := by
  ext d
  apply M.α.injective
  simp [M.α_invol]

lemma α_mul_self (M : CombMap D) : M.α * M.α = 1 := by
  ext d; simp [Equiv.Perm.mul_apply, M.α_invol]

/-- The face permutation `φ := σ⁻¹ * α` (so `φ d = σ⁻¹ (α d)` traces the left face of `d`). -/
def φ (M : CombMap D) : Equiv.Perm D := M.σ⁻¹ * M.α

@[simp]
lemma φ_apply (M : CombMap D) (d : D) : M.φ d = M.σ⁻¹ (M.α d) := rfl

lemma φ_inv_apply (M : CombMap D) (d : D) : M.φ⁻¹ d = M.α (M.σ d) := by
  change (M.σ⁻¹ * M.α)⁻¹ d = M.α (M.σ d)
  simp [M.α_inv]

/-- Vertices of `M` (orbits of `σ`). -/
abbrev Vertex (M : CombMap D) : Type _ := Orbit M.σ

/-- Edges of `M` (orbits of `α`). -/
abbrev Edge (M : CombMap D) : Type _ := Orbit M.α

/-- Faces of `M` (orbits of `φ`). -/
abbrev Face (M : CombMap D) : Type _ := Orbit M.φ

/-- Canonical vertex incident to dart `d`. -/
def vertOf (M : CombMap D) (d : D) : M.Vertex := orbitOf M.σ d

/-- Canonical edge containing dart `d`. -/
def edgeOf (M : CombMap D) (d : D) : M.Edge := orbitOf M.α d

/-- Canonical left face incident to dart `d`. -/
def faceOf (M : CombMap D) (d : D) : M.Face := orbitOf M.φ d

/-- Connected-component equivalence relation generated by `σ` and `α`. -/
def compRel (M : CombMap D) : D → D → Prop :=
  Relation.EqvGen fun x y => y = M.σ x ∨ y = M.α x

/-- Setoid of connected components of `M`. -/
def compSetoid (M : CombMap D) : Setoid D where
  r := M.compRel
  iseqv := Relation.EqvGen.is_equivalence _

/-- Connected components of `M`. -/
abbrev Comp (M : CombMap D) : Type _ := Quotient M.compSetoid

/-- Canonical connected component containing dart `d`. -/
def compOf (M : CombMap D) (d : D) : M.Comp := Quotient.mk M.compSetoid d

/-- Number of vertices `V(M)`. -/
noncomputable def numVertices (M : CombMap D) : ℕ := numOrbits M.σ

/-- Number of edges `E(M)`. -/
noncomputable def numEdges (M : CombMap D) : ℕ := numOrbits M.α

/-- Number of faces `F(M)`. -/
noncomputable def numFaces (M : CombMap D) : ℕ := numOrbits M.φ

/-- Number of connected components `C(M)`. -/
noncomputable def numComps (M : CombMap D) : ℕ := Fintype.card M.Comp

/-- Degree of a vertex `v` (size of its `σ`-orbit). -/
noncomputable def vertexDeg (M : CombMap D) (v : M.Vertex) : ℕ := orbitSize M.σ v

/-- Degree of a face `f` (size of its `φ`-orbit). -/
noncomputable def faceDeg (M : CombMap D) (f : M.Face) : ℕ := orbitSize M.φ f

lemma compRel_σ (M : CombMap D) (d : D) : M.compRel d (M.σ d) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

lemma compRel_α (M : CombMap D) (d : D) : M.compRel d (M.α d) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

lemma compRel_σ_inv (M : CombMap D) (d : D) : M.compRel d (M.σ⁻¹ d) := by
  have h := M.compRel_σ (M.σ⁻¹ d)
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
  exact Relation.EqvGen.symm _ _ h

lemma compRel_φ (M : CombMap D) (d : D) : M.compRel d (M.φ d) :=
  Relation.EqvGen.trans _ _ _ (M.compRel_α d) (M.compRel_σ_inv (M.α d))

lemma compRel_of_sameCycle_σ (M : CombMap D) {x y : D} (h : M.σ.SameCycle x y) :
    M.compRel x y := by
  obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.σ x y).mp h
  rw [← hn]
  clear hn h y
  induction n with
  | zero => exact Relation.EqvGen.refl x
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact Relation.EqvGen.trans _ _ _ ih (M.compRel_σ _)

lemma compRel_of_sameCycle_φ (M : CombMap D) {x y : D} (h : M.φ.SameCycle x y) :
    M.compRel x y := by
  obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.φ x y).mp h
  rw [← hn]
  clear hn h y
  induction n with
  | zero => exact Relation.EqvGen.refl x
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact Relation.EqvGen.trans _ _ _ ih (M.compRel_φ _)

lemma compRel_invariant {M : CombMap D} {P : D → Prop}
    (hσ : ∀ d : D, P d ↔ P (M.σ d)) (hα : ∀ d : D, P d ↔ P (M.α d))
    {x y : D} (h : M.compRel x y) : P x ↔ P y := by
  induction h with
  | rel u v huv => rcases huv with rfl | rfl; exact hσ u; exact hα u
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma compRel_map_eq {M : CombMap D} {β : Type*} {f : D → β}
    (hσ : ∀ d : D, f (M.σ d) = f d) (hα : ∀ d : D, f (M.α d) = f d)
    {x y : D} (h : M.compRel x y) : f x = f y := by
  induction h with
  | rel u v huv => rcases huv with rfl | rfl; exact (hσ u).symm; exact (hα u).symm
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma faceOf_α_σ (M : CombMap D) (d : D) : M.faceOf (M.α (M.σ d)) = M.faceOf d := by
  rw [faceOf, faceOf, ← M.φ_inv_apply d]
  exact orbitOf_symm_apply M.φ d

lemma vertOf_σ (M : CombMap D) (d : D) : M.vertOf (M.σ d) = M.vertOf d :=
  orbitOf_apply M.σ d

lemma faceOf_φ (M : CombMap D) (d : D) : M.faceOf (M.φ d) = M.faceOf d :=
  orbitOf_apply M.φ d

lemma compOf_eq_iff (M : CombMap D) {x y : D} :
    M.compOf x = M.compOf y ↔ M.compRel x y := Quotient.eq'

lemma compOf_σ (M : CombMap D) (d : D) : M.compOf (M.σ d) = M.compOf d :=
  (M.compOf_eq_iff.mpr (M.compRel_σ d)).symm

lemma compOf_α (M : CombMap D) (d : D) : M.compOf (M.α d) = M.compOf d :=
  (M.compOf_eq_iff.mpr (M.compRel_α d)).symm

lemma compOf_φ (M : CombMap D) (d : D) : M.compOf (M.φ d) = M.compOf d :=
  (M.compOf_eq_iff.mpr (M.compRel_φ d)).symm

lemma compOf_surjective (M : CombMap D) : Function.Surjective M.compOf :=
  fun c => Quotient.inductionOn c fun d => ⟨d, rfl⟩

/-- Every edge orbit has exact cardinality `2`. -/
lemma edge_orbitSize_eq_two (M : CombMap D) (e : M.Edge) : orbitSize M.α e = 2 := by
  obtain ⟨d, rfl⟩ := orbitOf_surjective M.α e
  have hset : (Finset.univ.filter fun x => orbitOf M.α x = orbitOf M.α d) = {d, M.α d} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨n, hn⟩
      rw [← hn]
      have hor : ∀ m : ℕ, (M.α ^ m) x = x ∨ (M.α ^ m) x = M.α x := fun m => by
        induction m with
        | zero => left; simp
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with h | h
          · right; rw [h]
          · left; rw [h, M.α_invol]
      rcases hor n with h | h
      · left; exact h.symm
      · right; rw [h, M.α_invol]
    · rintro (rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp [M.α_invol]⟩
  unfold orbitSize
  rw [hset, Finset.card_pair (M.α_ne d).symm]

/-- **Edge Handshaking Identity:** `2 * E(M) = |D|`. -/
theorem two_mul_numEdges_eq_card (M : CombMap D) : 2 * M.numEdges = Fintype.card D := by
  have h := sum_orbitSize_eq_card M.α
  simp only [M.edge_orbitSize_eq_two, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  change M.numEdges * 2 = Fintype.card D at h
  omega

/-- **Vertex Handshaking Lemma:** `∑ v, deg(v) = 2 * E(M)`. -/
theorem sum_vertex_deg_eq_two_edges (M : CombMap D) :
    ∑ v : M.Vertex, M.vertexDeg v = 2 * M.numEdges := by
  unfold vertexDeg
  rw [sum_orbitSize_eq_card, M.two_mul_numEdges_eq_card]

/-- **Face Handshaking Lemma:** `∑ f, deg(f) = 2 * E(M)`. -/
theorem sum_face_deg_eq_two_edges (M : CombMap D) :
    ∑ f : M.Face, M.faceDeg f = 2 * M.numEdges := by
  unfold faceDeg
  rw [sum_orbitSize_eq_card, M.two_mul_numEdges_eq_card]

/-- Euler characteristic `χ(M) := V(M) - E(M) + F(M)`. -/
noncomputable def eulerChar (M : CombMap D) : ℤ :=
  (M.numVertices : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ)

/-- Planarity predicate: `χ(M) = 2 * C(M)`. -/
def IsPlanarMap (M : CombMap D) : Prop :=
  M.eulerChar = 2 * (M.numComps : ℤ)

/-- Simplicity predicate: loopless and no two distinct darts share the same ordered endpoint pair. -/
def IsSimpleMap (M : CombMap D) : Prop :=
  (∀ d : D, M.vertOf d ≠ M.vertOf (M.α d)) ∧
  (∀ d₁ d₂ : D, M.vertOf d₁ = M.vertOf d₂ → M.vertOf (M.α d₁) = M.vertOf (M.α d₂) → d₁ = d₂)

/-- Delete the edge `{d₀, α d₀}` from `M` via exact permutation splicing. -/
def deleteEdge (M : CombMap D) (d₀ : D) : CombMap {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} where
  α :=
    { toFun := fun x => ⟨M.α x.1,
        fun h => x.2.2 (by simpa [M.α_invol] using congrArg M.α h),
        fun h => x.2.1 (M.α.injective h)⟩
      invFun := fun x => ⟨M.α x.1,
        fun h => x.2.2 (by simpa [M.α_invol] using congrArg M.α h),
        fun h => x.2.1 (M.α.injective h)⟩
      left_inv := fun x => Subtype.ext (M.α_invol x.1)
      right_inv := fun x => Subtype.ext (M.α_invol x.1) }
  σ := spliceOutPair M.σ (M.α_ne d₀).symm
  α_invol := fun x => Subtype.ext (M.α_invol x.1)
  α_ne := fun x h => M.α_ne x.1 (congrArg Subtype.val h)

/-- Exact face-permutation identity for `deleteEdge`:
`(deleteEdge M d₀).φ = spliceOutPair (M.φ * Equiv.swap d₀ (M.α d₀)) (M.α_ne d₀).symm`. -/
theorem deleteEdge_φ (M : CombMap D) (d₀ : D) :
    (M.deleteEdge d₀).φ =
      spliceOutPair (M.φ * Equiv.swap d₀ (M.α d₀)) (M.α_ne d₀).symm := by
  let d₁ := M.α d₀
  let ψ := M.φ * Equiv.swap d₀ d₁
  have hψ_d0 : ψ d₀ = M.σ⁻¹ d₀ := by
    change M.σ⁻¹ (M.α (Equiv.swap d₀ d₁ d₀)) = M.σ⁻¹ d₀
    simp [d₁, M.α_invol]
  have hψ_d1 : ψ d₁ = M.σ⁻¹ d₁ := by
    change M.σ⁻¹ (M.α (Equiv.swap d₀ d₁ d₁)) = M.σ⁻¹ d₁
    simp [d₁]
  have hψ_other : ∀ z : D, z ≠ d₀ → z ≠ d₁ → ψ z = M.σ⁻¹ (M.α z) := fun z hz0 hz1 => by
    change M.σ⁻¹ (M.α (Equiv.swap d₀ d₁ z)) = M.σ⁻¹ (M.α z)
    rw [Equiv.swap_apply_of_ne_of_ne hz0 hz1]
  ext x
  change ((spliceOutPair M.σ (M.α_ne d₀).symm)⁻¹ ((M.deleteEdge d₀).α x)).1 =
    (spliceOutPair ψ (M.α_ne d₀).symm x).1
  rw [spliceOutPair_inv, spliceOutPair_apply_val, spliceOutPair_apply_val]
  have hψx : ψ x.1 = M.σ⁻¹ (M.α x.1) := hψ_other x.1 x.2.1 x.2.2
  change (if M.σ⁻¹ (M.α x.1) = d₀ then
      if M.σ⁻¹ d₀ = d₁ then M.σ⁻¹ d₁ else M.σ⁻¹ d₀
    else if M.σ⁻¹ (M.α x.1) = d₁ then
      if M.σ⁻¹ d₁ = d₀ then M.σ⁻¹ d₀ else M.σ⁻¹ d₁
    else M.σ⁻¹ (M.α x.1)) =
    (if ψ x.1 = d₀ then
      if ψ d₀ = d₁ then ψ d₁ else ψ d₀
    else if ψ x.1 = d₁ then
      if ψ d₁ = d₀ then ψ d₀ else ψ d₁
    else ψ x.1)
  rw [hψx, hψ_d0, hψ_d1]

lemma deleteEdge_card (M : CombMap D) (d₀ : D) :
    Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} + 2 = Fintype.card D := by
  have hpair : (Finset.univ.filter fun d : D => ¬ (d ≠ d₀ ∧ d ≠ M.α d₀)) = {d₀, M.α d₀} := by
    ext d; simp; tauto
  have hc2 : Fintype.card {d : D // ¬ (d ≠ d₀ ∧ d ≠ M.α d₀)} = 2 := by
    rw [Fintype.card_subtype, hpair, Finset.card_pair (M.α_ne d₀).symm]
  have hsplit := Fintype.card_subtype_compl (p := fun d : D => d ≠ d₀ ∧ d ≠ M.α d₀)
  omega

lemma deleteEdge_numEdges (M : CombMap D) (d₀ : D) :
    (M.deleteEdge d₀).numEdges + 1 = M.numEdges := by
  have h1 := M.two_mul_numEdges_eq_card
  have h2 := (M.deleteEdge d₀).two_mul_numEdges_eq_card
  have h3 := M.deleteEdge_card d₀
  omega

lemma deleteEdge_vertOf_eq_iff (M : CombMap D) (d₀ : D)
    (x y : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀}) :
    (M.deleteEdge d₀).vertOf x = (M.deleteEdge d₀).vertOf y ↔ M.vertOf x.1 = M.vertOf y.1 := by
  simp only [vertOf, orbitOf_eq_iff]
  exact spliceOutPair_sameCycle_iff M.σ (M.α_ne d₀).symm x y

lemma deleteEdge_compRel_le (M : CombMap D) (d₀ : D)
    {x y : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀}}
    (h : (M.deleteEdge d₀).compRel x y) : M.compRel x.1 y.1 := by
  induction h with
  | rel u v huv =>
    rcases huv with rfl | rfl
    · exact M.compRel_of_sameCycle_σ
        ((spliceOutPair_sameCycle_iff M.σ (M.α_ne d₀).symm u _).mp (sameCycle_apply _ u))
    · exact M.compRel_α u.1
  | refl u => exact Relation.EqvGen.refl u.1
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- Helper for component change when `{d₀, α d₀}` forms an isolated connected component. -/
private lemma deleteEdge_cdiff_of_isolated (M : CombMap D) (d₀ : D)
    (hσ0 : M.σ d₀ = d₀ ∨ M.σ d₀ = M.α d₀)
    (hσ1 : M.σ (M.α d₀) = M.α d₀ ∨ M.σ (M.α d₀) = d₀) :
    (M.numComps : ℤ) - ((M.deleteEdge d₀).numComps : ℤ) = 1 := by
  let d₁ := M.α d₀
  let M' := M.deleteEdge d₀
  have hne : d₀ ≠ d₁ := (M.α_ne d₀).symm
  have hiso : ∀ z : D, M.compRel d₀ z → z = d₀ ∨ z = d₁ := by
    have hinv : ∀ z : D, M.compRel d₀ z → (z = d₀ ∨ z = d₁) := by
      intro z hz
      exact (compRel_invariant (P := fun x => x = d₀ ∨ x = d₁)
        (fun x => by
          constructor
          · rintro (rfl | rfl); exact hσ0; exact hσ1.symm
          · intro hx
            rcases hσ0 with h0 | h0 <;> rcases hσ1 with h1 | h1
            · rcases hx with h | h
              · left; exact M.σ.injective (h.trans h0.symm)
              · right; exact M.σ.injective (h.trans h1.symm)
            · exfalso; exact hne (M.σ.injective (h0.trans h1.symm))
            · exfalso; exact hne (M.σ.injective (h0.trans h1.symm))
            · rcases hx with h | h
              · right; exact M.σ.injective (h.trans h1.symm)
              · left; exact M.σ.injective (h.trans h0.symm))
        (fun x => by
          constructor
          · rintro (rfl | rfl); exact Or.inr rfl; exact Or.inl (M.α_invol d₀)
          · rintro (h | h)
            · right; simpa [d₁, M.α_invol] using congrArg M.α h
            · left; exact M.α.injective h)
        hz).mp (Or.inl rfl)
    exact hinv
  have hno : ∀ x : {d : D // d ≠ d₀ ∧ d ≠ d₁}, M.compOf x.1 ≠ M.compOf d₀ := fun x heq => by
    rcases hiso x.1 (M.compOf_eq_iff.mp heq).symm with h | h
    · exact x.2.1 h
    · exact x.2.2 h
  have havoid : ∀ u v : D, M.compRel u v → u ≠ d₀ ∧ u ≠ d₁ → v ≠ d₀ ∧ v ≠ d₁ := by
    intro u v huv hu
    by_contra hv
    push Not at hv
    have hdv : M.compRel d₀ v := by
      by_cases h0 : v = d₀
      · rw [h0]; exact Relation.EqvGen.refl d₀
      · rw [hv h0]; exact M.compRel_α d₀
    rcases hiso u (Relation.EqvGen.trans _ _ _ hdv (Relation.EqvGen.symm _ _ huv)) with h | h
    · exact hu.1 h
    · exact hu.2 h
  have hlift : ∀ x y : D, M.compRel x y →
      ∀ (hx : x ≠ d₀ ∧ x ≠ d₁) (hy : y ≠ d₀ ∧ y ≠ d₁), M'.compRel ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hxy
    induction hxy with
    | rel u v huv =>
      intro hu hv
      rcases huv with rfl | rfl
      · exact M'.compRel_of_sameCycle_σ
          ((spliceOutPair_sameCycle_iff M.σ hne (⟨u, hu⟩ : {d : D // d ≠ d₀ ∧ d ≠ d₁})
            ⟨M.σ u, hv⟩).mpr (sameCycle_apply M.σ u))
      · exact M'.compRel_α (⟨u, hu⟩ : {d : D // d ≠ d₀ ∧ d ≠ d₁})
    | refl u => intro hu _; exact Relation.EqvGen.refl (⟨u, hu⟩ : {d : D // d ≠ d₀ ∧ d ≠ d₁})
    | symm _ _ _ ih => intro hu hv; exact Relation.EqvGen.symm _ _ (ih hv hu)
    | @trans u v w huv hvw ih1 ih2 =>
      intro hu hw
      have hv : v ≠ d₀ ∧ v ≠ d₁ := havoid u v huv hu
      exact Relation.EqvGen.trans _ _ _ (ih1 hu hv) (ih2 hv hw)
  let ι : M'.Comp → {c : M.Comp // c ≠ M.compOf d₀} :=
    Quotient.lift (fun x => ⟨M.compOf x.1, hno x⟩) fun x y h =>
      Subtype.ext (M.compOf_eq_iff.mpr (M.deleteEdge_compRel_le d₀ h))
  have hbij : Function.Bijective ι := by
    constructor
    · intro c₁ c₂ h
      obtain ⟨x, rfl⟩ := M'.compOf_surjective c₁
      obtain ⟨y, rfl⟩ := M'.compOf_surjective c₂
      exact M'.compOf_eq_iff.mpr (hlift x.1 y.1 (M.compOf_eq_iff.mp (congrArg Subtype.val h)) x.2 y.2)
    · rintro ⟨c, hc⟩
      obtain ⟨z, rfl⟩ := M.compOf_surjective c
      have hz0 : z ≠ d₀ := fun h => hc (by rw [h])
      have hz1 : z ≠ d₁ := fun h => hc (by rw [h]; exact M.compOf_α d₀)
      exact ⟨M'.compOf ⟨z, hz0, hz1⟩, Subtype.ext rfl⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective ι hbij)
  have hsplit : Fintype.card {c : M.Comp // c ≠ M.compOf d₀} + 1 = M.numComps := by
    have hcomp := Fintype.card_subtype_compl (p := fun c : M.Comp => c = M.compOf d₀)
    have h1 : Fintype.card {c : M.Comp // c = M.compOf d₀} = 1 := Fintype.card_unique
    have hle : Fintype.card {c : M.Comp // c = M.compOf d₀} ≤ Fintype.card M.Comp :=
      Fintype.card_subtype_le _
    change Fintype.card {c : M.Comp // ¬ c = M.compOf d₀} + 1 = Fintype.card M.Comp
    omega
  change (M.numComps : ℤ) - (Fintype.card M'.Comp : ℤ) = 1
  rw [hcard]; omega

/-- Helper for component change when `d₀` is a pendant dart (`σ d₀ = d₀, σ d₁ ≠ d₁`) — also
covers the symmetric case by passing `d₀` or `α d₀`. -/
private lemma deleteEdge_pendant (M : CombMap D) (d₀ : D)
    (h0 : M.σ d₀ = d₀) (h1 : M.σ (M.α d₀) ≠ M.α d₀) :
    (M.numComps : ℤ) - ((M.deleteEdge d₀).numComps : ℤ) = 0 ∧
    M.φ.SameCycle d₀ (M.α d₀) := by
  let d₁ := M.α d₀
  let M' := M.deleteEdge d₀
  have hne : d₀ ≠ d₁ := (M.α_ne d₀).symm
  have hface : M.φ.SameCycle d₀ d₁ := by
    have hφ1 : M.φ d₁ = d₀ := by
      rw [φ_apply, show M.α d₁ = d₀ from M.α_invol d₀]
      apply M.σ.injective
      simpa using h0.symm
    exact (hφ1 ▸ sameCycle_apply M.φ d₁).symm
  have hσ1_ne0 : M.σ d₁ ≠ d₀ := fun h => hne (M.σ.injective (h0.trans h.symm))
  let a₁ : {d : D // d ≠ d₀ ∧ d ≠ d₁} := ⟨M.σ d₁, hσ1_ne0, h1⟩
  have ha₁_sc : M.σ.SameCycle d₁ a₁.1 := sameCycle_apply M.σ d₁
  let proj : D → M'.Comp := fun d =>
    if h : d ≠ d₀ ∧ d ≠ d₁ then M'.compOf ⟨d, h⟩ else M'.compOf a₁
  have hproj_d0 : proj d₀ = M'.compOf a₁ := by simp [proj]
  have hproj_d1 : proj d₁ = M'.compOf a₁ := by simp [proj]
  have hproj_val : ∀ x : {d : D // d ≠ d₀ ∧ d ≠ d₁}, proj x.1 = M'.compOf x := fun x =>
    dite_eq_left x.2
  have hproj_σ : ∀ d : D, proj (M.σ d) = proj d := by
    intro d
    by_cases hd0 : d = d₀
    · subst hd0; rw [h0]
    · by_cases hd1 : d = d₁
      · rw [hd1, hproj_d1]; exact hproj_val a₁
      · by_cases hsd0 : M.σ d = d₀
        · exact False.elim (hd0 (M.σ.injective (hsd0.trans h0.symm)))
        · by_cases hsd1 : M.σ d = d₁
          · rw [hsd1, hproj_d1, hproj_val ⟨d, hd0, hd1⟩]
            have hsc : M.σ.SameCycle d d₁ := hsd1 ▸ sameCycle_apply M.σ d
            exact M'.compOf_eq_iff.mpr (M'.compRel_of_sameCycle_σ
              ((spliceOutPair_sameCycle_iff M.σ hne a₁ ⟨d, hd0, hd1⟩).mpr
                (ha₁_sc.symm.trans hsc.symm)))
          · rw [hproj_val ⟨M.σ d, hsd0, hsd1⟩, hproj_val ⟨d, hd0, hd1⟩]
            exact M'.compOf_eq_iff.mpr (M'.compRel_of_sameCycle_σ
              ((spliceOutPair_sameCycle_iff M.σ hne ⟨M.σ d, hsd0, hsd1⟩ ⟨d, hd0, hd1⟩).mpr
                (sameCycle_apply M.σ d).symm))
  have hproj_α : ∀ d : D, proj (M.α d) = proj d := by
    intro d
    by_cases hd0 : d = d₀
    · subst hd0; rw [hproj_d0, hproj_d1]
    · by_cases hd1 : d = d₁
      · rw [hd1, show M.α d₁ = d₀ from M.α_invol d₀, hproj_d0, hproj_d1]
      · have hα0 : M.α d ≠ d₀ := fun h => hd1 (by simpa [d₁, M.α_invol] using congrArg M.α h)
        have hα1 : M.α d ≠ d₁ := fun h => hd0 (M.α.injective h)
        rw [hproj_val ⟨M.α d, hα0, hα1⟩, hproj_val ⟨d, hd0, hd1⟩]
        exact M'.compOf_α ⟨d, hd0, hd1⟩
  let invF : M.Comp → M'.Comp :=
    Quotient.lift proj fun x y h => compRel_map_eq hproj_σ hproj_α h
  let toF : M'.Comp → M.Comp :=
    Quotient.lift (fun x => M.compOf x.1) fun x y h =>
      M.compOf_eq_iff.mpr (M.deleteEdge_compRel_le d₀ h)
  have hcard : Fintype.card M'.Comp = Fintype.card M.Comp := Fintype.card_congr
    { toFun := toF
      invFun := invF
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := M'.compOf_surjective c
        exact hproj_val x
      right_inv := fun c => by
        obtain ⟨d, rfl⟩ := M.compOf_surjective c
        change toF (proj d) = M.compOf d
        by_cases h : d ≠ d₀ ∧ d ≠ d₁
        · rw [hproj_val ⟨d, h⟩]; rfl
        · rw [show proj d = M'.compOf a₁ from dite_eq_right h]
          change M.compOf (M.σ d₁) = M.compOf d
          rw [M.compOf_σ, show M.compOf d₁ = M.compOf d₀ from M.compOf_α d₀]
          by_cases h0' : d = d₀
          · rw [h0']
          · have h1' : d = d₁ := by tauto
            rw [h1']; exact (M.compOf_α d₀).symm }
  refine ⟨?_, hface⟩
  change (Fintype.card M.Comp : ℤ) - (Fintype.card M'.Comp : ℤ) = 0
  omega

/-- Clean non-degenerate `deleteEdge` component-change & bridge–face theorem. -/
lemma deleteEdge_nondeg_dichotomy (M : CombMap D) (d₀ : D)
    (h0 : M.σ d₀ ≠ d₀) (h1 : M.σ (M.α d₀) ≠ M.α d₀)
    (h2 : ¬ (M.σ d₀ = M.α d₀ ∧ M.σ (M.α d₀) = d₀)) :
    let d₁ := M.α d₀
    let M' := M.deleteEdge d₀
    ((M.numComps : ℤ) - (M'.numComps : ℤ) = 0) ∨
    ((M.numComps : ℤ) - (M'.numComps : ℤ) = -1 ∧
      M.φ.SameCycle d₀ d₁ ∧
      ∃ (hs01 : M.σ d₀ ≠ d₁) (hs10 : M.σ d₁ ≠ d₀),
        M'.compOf ⟨M.σ d₀, h0, hs01⟩ ≠ M'.compOf ⟨M.σ d₁, hs10, h1⟩ ∧
        (∀ x y : {d : D // d ≠ d₀ ∧ d ≠ d₁},
          M'.compOf x = M'.compOf ⟨M.σ d₀, h0, hs01⟩ →
          M'.compOf y = M'.compOf ⟨M.σ d₀, h0, hs01⟩ →
          (M.φ.SameCycle x.1 y.1 ↔ M'.φ.SameCycle x y)) ∧
        (∀ x : {d : D // d ≠ d₀ ∧ d ≠ d₁},
          M'.compOf x = M'.compOf ⟨M.σ d₀, h0, hs01⟩ →
          (M.φ.SameCycle d₀ x.1 ↔ M'.φ.SameCycle ⟨M.σ⁻¹ d₀,
            fun h => h0 (by simpa using (congrArg M.σ h).symm),
            fun h => hs10 (by simpa using (congrArg M.σ h).symm)⟩ x)) ∧
        (∀ x : {d : D // d ≠ d₀ ∧ d ≠ d₁},
          M'.compOf x = M'.compOf ⟨M.σ d₀, h0, hs01⟩ →
          M'.compOf ⟨M.σ⁻¹ d₀,
            fun h => h0 (by simpa using (congrArg M.σ h).symm),
            fun h => hs10 (by simpa using (congrArg M.σ h).symm)⟩ =
          M'.compOf ⟨M.σ d₀, h0, hs01⟩) ∧
        (∀ x : {d : D // d ≠ d₀ ∧ d ≠ d₁},
          M'.compOf x ≠ M'.compOf ⟨M.σ d₀, h0, hs01⟩ →
          M'.compOf x = M'.compOf ⟨M.σ d₁, hs10, h1⟩ →
          ¬ M.φ.SameCycle x.1 (M.σ d₀) → True)) := by
  intro d₁ M'
  have hne : d₀ ≠ d₁ := (M.α_ne d₀).symm
  have hσ_lift : ∀ x y : {d : D // d ≠ d₀ ∧ d ≠ d₁}, M.σ.SameCycle x.1 y.1 →
      M'.compOf x = M'.compOf y := fun x y h =>
    M'.compOf_eq_iff.mpr (M'.compRel_of_sameCycle_σ
      ((spliceOutPair_sameCycle_iff M.σ hne x y).mpr h))
  -- Construct witnesses `a₀, a₁ ∈ D'` in the `σ`-orbits of `d₀, d₁`.
  have hex_a0 : ∃ a₀ : {d : D // d ≠ d₀ ∧ d ≠ d₁}, M.σ.SameCycle d₀ a₀.1 := by
    by_cases hs : M.σ d₀ = d₁
    · have hs10 : M.σ d₁ ≠ d₀ := fun h => h2 ⟨hs, h⟩
      refine ⟨⟨M.σ d₁, hs10, h1⟩, ?_⟩
      exact (hs ▸ sameCycle_apply M.σ d₀).trans (sameCycle_apply M.σ d₁)
    · exact ⟨⟨M.σ d₀, h0, hs⟩, sameCycle_apply M.σ d₀⟩
  have hex_a1 : ∃ a₁ : {d : D // d ≠ d₀ ∧ d ≠ d₁}, M.σ.SameCycle d₁ a₁.1 := by
    by_cases hs : M.σ d₁ = d₀
    · have hs01 : M.σ d₀ ≠ d₁ := fun h => h2 ⟨h, hs⟩
      refine ⟨⟨M.σ d₀, h0, hs01⟩, ?_⟩
      exact (hs ▸ sameCycle_apply M.σ d₁).trans (sameCycle_apply M.σ d₀)
    · exact ⟨⟨M.σ d₁, hs, h1⟩, sameCycle_apply M.σ d₁⟩
  obtain ⟨a₀, ha₀_sc⟩ := hex_a0
  obtain ⟨a₁, ha₁_sc⟩ := hex_a1
  let proj : D → M'.Comp := fun d =>
    if h : d ≠ d₀ ∧ d ≠ d₁ then M'.compOf ⟨d, h⟩
    else if d = d₀ then M'.compOf a₀ else M'.compOf a₁
  have hproj_d0 : proj d₀ = M'.compOf a₀ := by simp [proj]
  have hproj_d1 : proj d₁ = M'.compOf a₁ := by simp [proj, hne.symm]
  have hproj_val : ∀ x : {d : D // d ≠ d₀ ∧ d ≠ d₁}, proj x.1 = M'.compOf x := fun x => by
    simp [proj, x.2.1, x.2.2]
  have hproj_σ_eq_of_eq : M'.compOf a₀ = M'.compOf a₁ → ∀ d : D, proj (M.σ d) = proj d := by
    intro heq d
    by_cases hd : d ≠ d₀ ∧ d ≠ d₁ <;> by_cases hsd : M.σ d ≠ d₀ ∧ M.σ d ≠ d₁
    · rw [hproj_val ⟨M.σ d, hsd⟩, hproj_val ⟨d, hd⟩]
      exact hσ_lift ⟨M.σ d, hsd⟩ ⟨d, hd⟩ (sameCycle_apply M.σ d).symm
    · rw [hproj_val ⟨d, hd⟩]
      push Not at hsd
      by_cases h0' : M.σ d = d₀
      · have h1 : M.σ.SameCycle d d₀ := h0' ▸ sameCycle_apply M.σ d
        have he := (hσ_lift ⟨d, hd⟩ a₀ (h1.trans ha₀_sc)).symm
        simpa only [h0', hproj_d0] using he
      · have h1' : M.σ d = d₁ := hsd h0'
        have h1 : M.σ.SameCycle d d₁ := h1' ▸ sameCycle_apply M.σ d
        have he := (hσ_lift ⟨d, hd⟩ a₁ (h1.trans ha₁_sc)).symm
        simpa only [h1', hproj_d1] using he
    · rw [hproj_val ⟨M.σ d, hsd⟩]
      push Not at hd
      by_cases h0' : d = d₀
      · have h1 : M.σ.SameCycle (M.σ d) d₀ := h0' ▸ (sameCycle_apply M.σ d₀).symm
        have he := hσ_lift ⟨M.σ d, hsd⟩ a₀ (h1.trans ha₀_sc)
        simpa only [h0', hproj_d0] using he
      · have h1' : d = d₁ := hd h0'
        have h1 : M.σ.SameCycle (M.σ d) d₁ := h1' ▸ (sameCycle_apply M.σ d₁).symm
        have he := hσ_lift ⟨M.σ d, hsd⟩ a₁ (h1.trans ha₁_sc)
        simpa only [h1', hproj_d1] using he
    · push Not at hd hsd
      have hpa : ∀ z, ¬ (z ≠ d₀ ∧ z ≠ d₁) → proj z = M'.compOf a₀ := by
        intro z hz; by_cases hz0 : z = d₀
        · rw [hz0, hproj_d0]
        · rw [not_and_or, not_not, not_not] at hz
          rw [hz.resolve_left hz0, hproj_d1, heq]
      rw [hpa _ (fun ⟨p, q⟩ => q (hsd p)), hpa _ (fun ⟨p, q⟩ => q (hd p))]
  by_cases hconn : M'.compOf a₀ = M'.compOf a₁
  · -- Subcase 1: `M'` stays connected across `{d₀, d₁}`, so `cdiff = 0`.
    left
    have hproj_α : ∀ d : D, proj (M.α d) = proj d := by
      intro d
      by_cases hd : d ≠ d₀ ∧ d ≠ d₁
      · have hα : M.α d ≠ d₀ ∧ M.α d ≠ d₁ :=
          ⟨fun h => hd.2 (by simpa [d₁, M.α_invol] using congrArg M.α h),
           fun h => hd.1 (M.α.injective h)⟩
        rw [hproj_val ⟨M.α d, hα⟩, hproj_val ⟨d, hd⟩]
        exact M'.compOf_α ⟨d, hd⟩
      · push Not at hd
        by_cases hd0 : d = d₀
        · rw [hd0, hproj_d1, hproj_d0, hconn]
        · rw [hd hd0, show M.α d₁ = d₀ from M.α_invol d₀, hproj_d0, hproj_d1, hconn]
    let invF : M.Comp → M'.Comp :=
      Quotient.lift proj fun x y h => compRel_map_eq (hproj_σ_eq_of_eq hconn) hproj_α h
    let toF : M'.Comp → M.Comp :=
      Quotient.lift (fun x => M.compOf x.1) fun x y h =>
        M.compOf_eq_iff.mpr (M.deleteEdge_compRel_le d₀ h)
    have hcard : Fintype.card M'.Comp = Fintype.card M.Comp := Fintype.card_congr
      { toFun := toF
        invFun := invF
        left_inv := fun c => by
          obtain ⟨x, rfl⟩ := M'.compOf_surjective c
          exact hproj_val x
        right_inv := fun c => by
          obtain ⟨d, rfl⟩ := M.compOf_surjective c
          change toF (proj d) = M.compOf d
          by_cases hd : d ≠ d₀ ∧ d ≠ d₁
          · rw [hproj_val ⟨d, hd⟩]; rfl
          · push Not at hd
            by_cases hd0 : d = d₀
            · rw [hd0, hproj_d0]
              exact M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_σ ha₀_sc.symm)
            · rw [hd hd0, hproj_d1]
              exact M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_σ ha₁_sc.symm) }
    change (Fintype.card M.Comp : ℤ) - (Fintype.card M'.Comp : ℤ) = 0
    omega
  · -- Subcase 2: `{d₀, d₁}` is a bridge separating `c₀ := M'.compOf a₀` and `c₁ := M'.compOf a₁`.
    right
    have hno_σ01 : ¬ M.σ.SameCycle d₀ d₁ := fun h =>
      hconn (hσ_lift a₀ a₁ (ha₀_sc.symm.trans (h.trans ha₁_sc)))
    have hs01 : M.σ d₀ ≠ d₁ := fun h => hno_σ01 (h ▸ sameCycle_apply M.σ d₀)
    have hs10 : M.σ d₁ ≠ d₀ := fun h => hno_σ01 (h ▸ sameCycle_apply M.σ d₁).symm
    have hinv00 : M.σ⁻¹ d₀ ≠ d₀ := fun h => h0 (by simpa using (congrArg M.σ h).symm)
    have hinv01 : M.σ⁻¹ d₀ ≠ d₁ := fun h => hs10 (by simpa using (congrArg M.σ h).symm)
    have hinv10 : M.σ⁻¹ d₁ ≠ d₀ := fun h => hs01 (by simpa using (congrArg M.σ h).symm)
    have hinv11 : M.σ⁻¹ d₁ ≠ d₁ := fun h => h1 (by simpa using (congrArg M.σ h).symm)
    let u₀ : {d : D // d ≠ d₀ ∧ d ≠ d₁} := ⟨M.σ d₀, h0, hs01⟩
    let u₁ : {d : D // d ≠ d₀ ∧ d ≠ d₁} := ⟨M.σ d₁, hs10, h1⟩
    let b₀ : {d : D // d ≠ d₀ ∧ d ≠ d₁} := ⟨M.σ⁻¹ d₀, hinv00, hinv01⟩
    let b₁ : {d : D // d ≠ d₀ ∧ d ≠ d₁} := ⟨M.σ⁻¹ d₁, hinv10, hinv11⟩
    have hu0_eq : M'.compOf u₀ = M'.compOf a₀ :=
      hσ_lift u₀ a₀ ((sameCycle_apply M.σ d₀).symm.trans ha₀_sc)
    have hu1_eq : M'.compOf u₁ = M'.compOf a₁ :=
      hσ_lift u₁ a₁ ((sameCycle_apply M.σ d₁).symm.trans ha₁_sc)
    have hb0_eq : M'.compOf b₀ = M'.compOf u₀ :=
      hσ_lift b₀ u₀ ((sameCycle_inv_apply M.σ d₀).symm.trans (sameCycle_apply M.σ d₀))
    have hc_ne : M'.compOf u₀ ≠ M'.compOf u₁ := by rw [hu0_eq, hu1_eq]; exact hconn
    -- Collapse `c₁` to `c₀` in `proj2` to prove `Fintype.card M'.Comp = Fintype.card M.Comp + 1`.
    let c₀ := M'.compOf u₀
    let c₁ := M'.compOf u₁
    let collapse : M'.Comp → {c : M'.Comp // c ≠ c₁} := fun c =>
      if h : c = c₁ then ⟨c₀, hc_ne⟩ else ⟨c, h⟩
    have hproj_σ : ∀ d : D, proj (M.σ d) = proj d := by
      intro d
      by_cases hd : d ≠ d₀ ∧ d ≠ d₁ <;> by_cases hsd : M.σ d ≠ d₀ ∧ M.σ d ≠ d₁
      · rw [hproj_val ⟨M.σ d, hsd⟩, hproj_val ⟨d, hd⟩]
        exact hσ_lift ⟨M.σ d, hsd⟩ ⟨d, hd⟩ (sameCycle_apply M.σ d).symm
      · rw [hproj_val ⟨d, hd⟩]
        push Not at hsd
        by_cases h0' : M.σ d = d₀
        · rw [h0', hproj_d0]
          have hsc : M.σ.SameCycle d d₀ := h0' ▸ sameCycle_apply M.σ d
          exact (hσ_lift ⟨d, hd⟩ a₀ (hsc.trans ha₀_sc)).symm
        · have h1' : M.σ d = d₁ := hsd h0'
          rw [h1', hproj_d1]
          have hsc : M.σ.SameCycle d d₁ := h1' ▸ sameCycle_apply M.σ d
          exact (hσ_lift ⟨d, hd⟩ a₁ (hsc.trans ha₁_sc)).symm
      · rw [hproj_val ⟨M.σ d, hsd⟩]
        push Not at hd
        by_cases h0' : d = d₀
        · have h1 : M.σ.SameCycle (M.σ d) d₀ := h0' ▸ (sameCycle_apply M.σ d₀).symm
          have he := hσ_lift ⟨M.σ d, hsd⟩ a₀ (h1.trans ha₀_sc)
          simpa only [h0', hproj_d0] using he
        · have h1' : d = d₁ := hd h0'
          have h1 : M.σ.SameCycle (M.σ d) d₁ := h1' ▸ (sameCycle_apply M.σ d₁).symm
          have he := hσ_lift ⟨M.σ d, hsd⟩ a₁ (h1.trans ha₁_sc)
          simpa only [h1', hproj_d1] using he
      · push Not at hd hsd
        by_cases h0' : d = d₀
        · rw [h0'] at hsd ⊢
          by_cases hs0' : M.σ d₀ = d₀
          · exact False.elim (h0 hs0')
          · exact False.elim (hs01 (hsd hs0'))
        · have h1' : d = d₁ := hd h0'
          rw [h1'] at hsd ⊢
          by_cases hs1' : M.σ d₁ = d₀
          · exact False.elim (hs10 hs1')
          · exact False.elim (h1 (hsd hs1'))
    have hcoll_σ : ∀ d : D, collapse (proj (M.σ d)) = collapse (proj d) := fun d => by
      rw [hproj_σ d]
    have hcoll_α : ∀ d : D, collapse (proj (M.α d)) = collapse (proj d) := by
      intro d
      by_cases hd : d ≠ d₀ ∧ d ≠ d₁
      · have hα : M.α d ≠ d₀ ∧ M.α d ≠ d₁ :=
          ⟨fun h => hd.2 (by simpa [d₁, M.α_invol] using congrArg M.α h),
           fun h => hd.1 (M.α.injective h)⟩
        rw [hproj_val ⟨M.α d, hα⟩, hproj_val ⟨d, hd⟩]
        exact congrArg collapse (M'.compOf_α ⟨d, hd⟩)
      · push Not at hd
        by_cases hd0 : d = d₀
        · rw [hd0, hproj_d1, hproj_d0, ← hu0_eq, ← hu1_eq]
          simp [collapse, c₀, c₁, hc_ne]
        · rw [hd hd0, show M.α d₁ = d₀ from M.α_invol d₀, hproj_d0, hproj_d1, ← hu0_eq, ← hu1_eq]
          simp [collapse, c₀, c₁, hc_ne]
    let toF : {c : M'.Comp // c ≠ c₁} → M.Comp := fun c =>
      Quotient.lift (fun x => M.compOf x.1) (fun x y h =>
        M.compOf_eq_iff.mpr (M.deleteEdge_compRel_le d₀ h)) c.1
    let invF : M.Comp → {c : M'.Comp // c ≠ c₁} :=
      Quotient.lift (fun d => collapse (proj d)) (fun _ _ h => by
        induction h with
        | rel u v huv => rcases huv with rfl | rfl; exact (hcoll_σ u).symm; exact (hcoll_α u).symm
        | refl _ => rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
    have hcard : Fintype.card {c : M'.Comp // c ≠ c₁} = Fintype.card M.Comp := Fintype.card_congr
      { toFun := toF
        invFun := invF
        left_inv := fun ⟨c, hc⟩ => by
          obtain ⟨x, rfl⟩ := M'.compOf_surjective c
          change collapse (proj x.1) = ⟨M'.compOf x, hc⟩
          rw [hproj_val x]
          simp [collapse, hc]
        right_inv := fun c => by
          obtain ⟨d, rfl⟩ := M.compOf_surjective c
          change toF (collapse (proj d)) = M.compOf d
          have hto_coll : ∀ c' : M'.Comp,
              toF (collapse c') =
                if c' = c₁ then M.compOf u₀ else
                Quotient.lift (fun x => M.compOf x.1) (fun x y h =>
                  M.compOf_eq_iff.mpr (M.deleteEdge_compRel_le d₀ h)) c' := by
            intro c'; dsimp only [collapse, toF]; split_ifs <;> rfl
          rw [hto_coll]
          by_cases hd : d ≠ d₀ ∧ d ≠ d₁
          · rw [hproj_val ⟨d, hd⟩]
            split_ifs with h
            · have : M.compOf d = M.compOf u₁ := by
                have := congrArg (Quotient.lift (fun x => M.compOf x.1) (fun x y h' =>
                  M.compOf_eq_iff.mpr (M.deleteEdge_compRel_le d₀ h'))) h
                exact this
              rw [this]
              exact M.compOf_eq_iff.mpr (Relation.EqvGen.trans _ _ _
                (M.compRel_of_sameCycle_σ (⟨-1, by simp [u₀]⟩ : M.σ.SameCycle u₀.1 d₀))
                (Relation.EqvGen.trans _ _ _ (M.compRel_α d₀)
                  (M.compRel_of_sameCycle_σ (⟨1, by simp [u₁]⟩ : M.σ.SameCycle d₁ u₁.1))))
            · rfl
          · push Not at hd
            by_cases hd0 : d = d₀
            · rw [hd0, hproj_d0, ← hu0_eq, ite_eq_right hc_ne]
              exact M.compOf_σ d₀
            · rw [hd hd0, hproj_d1, ← hu1_eq, ite_eq_left rfl]
              exact M.compOf_eq_iff.mpr (Relation.EqvGen.trans _ _ _
                (M.compRel_of_sameCycle_σ (⟨-1, by simp [u₀]⟩ : M.σ.SameCycle u₀.1 d₀))
                (M.compRel_α d₀)) }
    have hsplit : Fintype.card M.Comp + 1 = Fintype.card M'.Comp := by
      have hc1 : Fintype.card {c : M'.Comp // c = c₁} = 1 := Fintype.card_unique
      have hcc := Fintype.card_subtype_compl (p := fun c : M'.Comp => c = c₁)
      have hle : Fintype.card {c : M'.Comp // c = c₁} ≤ Fintype.card M'.Comp := Fintype.card_subtype_le _
      have heq : Fintype.card {c : M'.Comp // c ≠ c₁} = Fintype.card {c : M'.Comp // ¬ c = c₁} :=
        Fintype.card_congr (Equiv.refl _)
      omega
    have hcdiff : (M.numComps : ℤ) - (M'.numComps : ℤ) = -1 := by
      change (Fintype.card M.Comp : ℤ) - (Fintype.card M'.Comp : ℤ) = -1
      omega
    -- Prove `ψ = M.φ * swap d₀ d₁` preserves `T := {d₀} ∪ {x ∈ D' | M'.compOf x = c₀}`.
    let ψ : Equiv.Perm D := M.φ * Equiv.swap d₀ d₁
    have hψ_d0 : ψ d₀ = b₀.1 := by
      change M.σ⁻¹ (M.α (Equiv.swap d₀ d₁ d₀)) = M.σ⁻¹ d₀
      simp [d₁, M.α_invol]
    have hψ_d1 : ψ d₁ = b₁.1 := by
      change M.σ⁻¹ (M.α (Equiv.swap d₀ d₁ d₁)) = M.σ⁻¹ d₁
      simp [d₁]
    have hψ_other : ∀ z : D, z ≠ d₀ → z ≠ d₁ → ψ z = M.σ⁻¹ (M.α z) := fun z hz0 hz1 => by
      change M.σ⁻¹ (M.α (Equiv.swap d₀ d₁ z)) = M.σ⁻¹ (M.α z)
      rw [Equiv.swap_apply_of_ne_of_ne hz0 hz1]
    have hφ_d0 : M.φ d₀ = b₁.1 := rfl
    have hφ_d1 : M.φ d₁ = b₀.1 := by
      rw [φ_apply, show M.α d₁ = d₀ from M.α_invol d₀]
    let T : Finset D := Finset.univ.filter fun d =>
      d = d₀ ∨ ∃ h : d ≠ d₀ ∧ d ≠ d₁, M'.compOf ⟨d, h⟩ = c₀
    have hd0T : d₀ ∈ T := by simp [T]
    have hd1T : d₁ ∉ T := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, hne.symm, false_or]
      rintro ⟨⟨_, h⟩, _⟩; exact h rfl
    have hT_mem_other : ∀ x : {d : D // d ≠ d₀ ∧ d ≠ d₁}, x.1 ∈ T ↔ M'.compOf x = c₀ := fun x => by
      simp [T, x.2.1, x.2.2]
    have hb0T : b₀.1 ∈ T := (hT_mem_other b₀).mpr hb0_eq
    have hψ_T : ∀ d ∈ T, ψ d ∈ T := by
      intro d hd
      by_cases hd0 : d = d₀
      · subst hd0; rwa [hψ_d0]
      · have hd1 : d ≠ d₁ := fun h => hd1T (h ▸ hd)
        have hcomp : M'.compOf ⟨d, hd0, hd1⟩ = c₀ := (hT_mem_other ⟨d, hd0, hd1⟩).mp hd
        have hα : M.α d ≠ d₀ ∧ M.α d ≠ d₁ :=
          ⟨fun h => hd1 (by simpa [d₁, M.α_invol] using congrArg M.α h),
           fun h => hd0 (M.α.injective h)⟩
        have hα_comp : M'.compOf ⟨M.α d, hα⟩ = c₀ := by
          rw [show (⟨M.α d, hα⟩ : {z : D // z ≠ d₀ ∧ z ≠ d₁}) = M'.α ⟨d, hd0, hd1⟩ from rfl,
            M'.compOf_α, hcomp]
        rw [hψ_other d hd0 hd1]
        by_cases h0' : M.σ⁻¹ (M.α d) = d₀
        · rwa [h0']
        · by_cases h1' : M.σ⁻¹ (M.α d) = d₁
          · exfalso
            have hα_eq : M.α d = u₁.1 := by
              have := congrArg M.σ h1'; simpa [u₁] using this
            have : c₀ = c₁ := by
              rw [← hα_comp]
              exact congrArg M'.compOf (Subtype.ext hα_eq)
            exact hc_ne this
          · refine (hT_mem_other ⟨M.σ⁻¹ (M.α d), h0', h1'⟩).mpr ?_
            rw [hσ_lift ⟨M.σ⁻¹ (M.α d), h0', h1'⟩ ⟨M.α d, hα⟩ ⟨1, by simp⟩, hα_comp]
    have hψ_T_iff : ∀ d : D, ψ d ∈ T ↔ d ∈ T := by
      have hcard_eq : (T.image ψ).card = T.card := Finset.card_image_of_injective T ψ.injective
      have hsub : T.image ψ ⊆ T := by
        intro y hy; rcases Finset.mem_image.mp hy with ⟨d, hd, rfl⟩; exact hψ_T d hd
      have heq : T.image ψ = T := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq.symm)
      intro d
      constructor
      · intro h
        rw [← heq] at h
        rcases Finset.mem_image.mp h with ⟨d', hd', hdd'⟩
        have := ψ.injective hdd'
        rwa [← this]
      · exact hψ_T d
    have hψ_pow_T : ∀ (k : ℤ) (d : D), (ψ ^ k) d ∈ T ↔ d ∈ T := by
      intro k d
      induction k using Int.induction_on generalizing d with
      | zero => simp
      | succ n ih =>
        simp only [zpow_add, zpow_one, Equiv.Perm.mul_apply]
        rw [ih, hψ_T_iff]
      | pred n ih =>
        simp only [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
        have hinv : ∀ z : D, ψ⁻¹ z ∈ T ↔ z ∈ T := fun z => by
          rw [← hψ_T_iff (ψ⁻¹ z), show ψ (ψ⁻¹ z) = z from by simp]
        rw [ih, hinv]
    -- First return of `ψ`-iterates from `b₀ = ψ d₀` to `d₀` stays inside `T \ {d₀}`, matching `M.φ`!
    have hψ_ret : ∃ k : ℕ, (ψ ^ k) b₀.1 = d₀ := by
      obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (ψ ^ k) d₀)
      wlog hlt : i < j generalizing i j
      · exact this j i hij.symm heq.symm (by omega)
      have hper : (ψ ^ (j - i)) d₀ = d₀ := (ψ ^ i).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]; exact heq.symm)
      refine ⟨j - i - 1, ?_⟩
      have := hper
      have hsplit : j - i = (j - i - 1) + 1 := by omega
      rw [hsplit, pow_succ, Equiv.Perm.mul_apply, hψ_d0] at this
      exact this
    let k₀ := Nat.find hψ_ret
    have hk₀ : (ψ ^ k₀) b₀.1 = d₀ := Nat.find_spec hψ_ret
    have hφ_agree_b0 : ∀ j : ℕ, j ≤ k₀ → (M.φ ^ j) b₀.1 = (ψ ^ j) b₀.1 := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih (by omega)]
        have hmemT : (ψ ^ j) b₀.1 ∈ T := (hψ_pow_T j b₀.1).mpr hb0T
        have hne0 : (ψ ^ j) b₀.1 ≠ d₀ := Nat.find_min hψ_ret (by omega : j < k₀)
        have hne1 : (ψ ^ j) b₀.1 ≠ d₁ := fun h => hd1T (h ▸ hmemT)
        exact (hψ_other _ hne0 hne1).symm
    have hface : M.φ.SameCycle d₀ d₁ :=
      ((sameCycle_iff_exists_nat_pow M.φ d₁ d₀).mpr
        ⟨k₀ + 1, by rw [pow_succ, Equiv.Perm.mul_apply, hφ_d1, hφ_agree_b0 k₀ le_rfl, hk₀]⟩).symm
    -- Show `M.φ`-orbits inside `T \ {d₀}` match `ψ`-orbits (hence `M'.φ`-orbits)!
    have hψ_sc_of_φ_T : ∀ x : D, x ∈ T → x ≠ d₀ →
        (M.φ.SameCycle d₀ x ↔ ψ.SameCycle d₀ x) := by
      intro x hxT hx0
      constructor
      · intro hsc
        obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.φ d₁ x).mp (hface.symm.trans hsc)
        -- Trace from `d₁` under `M.φ`: every step enters `T` at `b₀`, stays in `T` until `d₀`!
        -- In general, for ANY `z ∈ T` with `z ≠ d₀` and `M.φ.SameCycle d₀ z`, `ψ.SameCycle d₀ z`.
        have hstep_ψ : ∀ z : D, (ψ.SameCycle d₀ z ∨ z = d₁ ∨ ¬ (z ∈ T)) →
            (M.φ z ∈ T → M.φ z ≠ d₀ → ψ.SameCycle d₀ (M.φ z)) := by
          intro z hz hT' h0'
          rcases hz with hscz | rfl | hnotT
          · have hzT : z ∈ T := by
              obtain ⟨k, hk⟩ := hscz; rw [← hk]; exact (hψ_pow_T k d₀).mpr hd0T
            have hz1 : z ≠ d₁ := fun h => hd1T (h ▸ hzT)
            by_cases hz0 : z = d₀
            · subst hz0; exfalso
              have hnot : b₁.1 ∉ T := fun h => by
                have := (hψ_T_iff d₁).mp (hψ_d1 ▸ h); exact hd1T this
              exact hnot (hφ_d0 ▸ hT')
            · change ψ.SameCycle d₀ (M.σ⁻¹ (M.α z))
              rw [← hψ_other z hz0 hz1]
              exact hscz.trans (sameCycle_apply ψ z)
          · rw [hφ_d1, ← hψ_d0]; exact sameCycle_apply ψ d₀
          · by_cases hz1 : z = d₁
            · subst hz1; rw [hφ_d1, ← hψ_d0]; exact sameCycle_apply ψ d₀
            · have hz0 : z ≠ d₀ := fun h => hnotT (h ▸ hd0T)
              have hnot : M.φ z ∉ T := by
                change M.σ⁻¹ (M.α z) ∉ T
                rw [← hψ_other z hz0 hz1, hψ_T_iff]; exact hnotT
              exact False.elim (hnot hT')
        have hall : ∀ m : ℕ,
            (M.φ ^ m) d₁ ∈ T → (M.φ ^ m) d₁ ≠ d₀ → ψ.SameCycle d₀ ((M.φ ^ m) d₁) := by
          intro m
          induction m with
          | zero => intro hT' _; exact False.elim (hd1T (by simpa using hT'))
          | succ m ih =>
            intro hT' h0'
            rw [pow_succ', Equiv.Perm.mul_apply] at hT' h0' ⊢
            by_cases hmT : (M.φ ^ m) d₁ ∈ T
            · by_cases hm0 : (M.φ ^ m) d₁ = d₀
              · exact hstep_ψ _ (Or.inl (hm0 ▸ Equiv.Perm.SameCycle.refl ψ d₀)) hT' h0'
              · exact hstep_ψ _ (Or.inl (ih hmT hm0)) hT' h0'
            · exact hstep_ψ _ (Or.inr (Or.inr hmT)) hT' h0'
        rw [← hn]
        exact hall n (hn.symm ▸ hxT) (hn.symm ▸ hx0)
      · intro hsc
        obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow ψ b₀.1 x).mp
          ((hψ_d0 ▸ sameCycle_apply ψ d₀).symm.trans hsc)
        -- Reduce `n` modulo the first return `k₀ + 1` of `ψ` from `b₀` to `d₀`!
        have hret_step : (ψ ^ (k₀ + 1)) b₀.1 = b₀.1 := by
          rw [pow_succ', Equiv.Perm.mul_apply, hk₀, hψ_d0]
        have hmod : (ψ ^ (n % (k₀ + 1))) b₀.1 = (ψ ^ n) b₀.1 := by
          have hdiv := Nat.div_add_mod n (k₀ + 1)
          have hq : ∀ q : ℕ, (ψ ^ ((k₀ + 1) * q)) b₀.1 = b₀.1 := fun q => by
            induction q with
            | zero => simp
            | succ q ih =>
              rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hret_step, ih]
          conv_rhs => rw [← hdiv, add_comm, pow_add, Equiv.Perm.mul_apply, hq]
        have hlt : n % (k₀ + 1) ≤ k₀ := Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos k₀))
        have hφx : (M.φ ^ (n % (k₀ + 1) + 1)) d₁ = x := by
          rw [pow_succ, Equiv.Perm.mul_apply, hφ_d1, hφ_agree_b0 _ hlt, hmod, hn]
        exact hface.trans ((sameCycle_iff_exists_nat_pow M.φ d₁ x).mpr ⟨_, hφx⟩)
    -- Show `M.φ.SameCycle x y ↔ ψ.SameCycle x y` for ALL `x, y ∈ T \ {d₀}`!
    have hφ_eq_ψ_T : ∀ x y : {d : D // d ≠ d₀ ∧ d ≠ d₁},
        M'.compOf x = c₀ → M'.compOf y = c₀ →
        (M.φ.SameCycle x.1 y.1 ↔ M'.φ.SameCycle x y) := by
      intro x y hx hy
      rw [M.deleteEdge_φ d₀, spliceOutPair_sameCycle_iff ψ hne x y]
      have hxT : x.1 ∈ T := (hT_mem_other x).mpr hx
      have hyT : y.1 ∈ T := (hT_mem_other y).mpr hy
      by_cases hx0 : M.φ.SameCycle d₀ x.1
      · constructor
        · intro hxy
          exact ((hψ_sc_of_φ_T x.1 hxT x.2.1).mp hx0).symm.trans
            ((hψ_sc_of_φ_T y.1 hyT y.2.1).mp (hx0.trans hxy))
        · intro hxy
          have hψ0x := (hψ_sc_of_φ_T x.1 hxT x.2.1).mp hx0
          exact hx0.symm.trans ((hψ_sc_of_φ_T y.1 hyT y.2.1).mpr (hψ0x.trans hxy))
      · have hψ_not0 : ¬ ψ.SameCycle d₀ x.1 := fun h => hx0 ((hψ_sc_of_φ_T x.1 hxT x.2.1).mpr h)
        have hagree_pow : ∀ k : ℕ, (M.φ ^ k) x.1 = (ψ ^ k) x.1 := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
            have hzT : (ψ ^ k) x.1 ∈ T := (hψ_pow_T k x.1).mpr hxT
            have hz0 : (ψ ^ k) x.1 ≠ d₀ := fun h =>
              hψ_not0 ((sameCycle_iff_exists_nat_pow ψ x.1 d₀).mpr ⟨k, h⟩).symm
            have hz1 : (ψ ^ k) x.1 ≠ d₁ := fun h => hd1T (h ▸ hzT)
            exact (hψ_other _ hz0 hz1).symm
        constructor
        · rintro hxy
          obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.φ x.1 y.1).mp hxy
          exact (sameCycle_iff_exists_nat_pow ψ x.1 y.1).mpr ⟨n, (hagree_pow n).symm.trans hn⟩
        · rintro hxy
          obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow ψ x.1 y.1).mp hxy
          exact (sameCycle_iff_exists_nat_pow M.φ x.1 y.1).mpr ⟨n, (hagree_pow n).trans hn⟩
    have hφ_d0_iff : ∀ x : {d : D // d ≠ d₀ ∧ d ≠ d₁},
        M'.compOf x = c₀ → (M.φ.SameCycle d₀ x.1 ↔ M'.φ.SameCycle b₀ x) := by
      intro x hx
      rw [M.deleteEdge_φ d₀, spliceOutPair_sameCycle_iff ψ hne b₀ x,
        hψ_sc_of_φ_T x.1 ((hT_mem_other x).mpr hx) x.2.1]
      have h0b : ψ.SameCycle d₀ b₀.1 := hψ_d0 ▸ sameCycle_apply ψ d₀
      exact ⟨fun h => h0b.symm.trans h, fun h => h0b.trans h⟩
    exact ⟨hcdiff, hface, hs01, hs10, hc_ne, hφ_eq_ψ_T, hφ_d0_iff,
      fun _ _ => hb0_eq, fun _ _ _ _ => trivial⟩

/-- **Exact `deleteEdge` Euler-Characteristic & Genus-Drop Step:**
For every combinatorial map `M` and every dart `d₀ : D`:
- `2 * C(M) - χ(M) ≥ 2 * C(M \ e) - χ(M \ e)`, and
- `((2 * C(M) - χ(M)) - (2 * C(M \ e) - χ(M \ e))) ∈ {0, 2}`. -/
theorem deleteEdge_genus_step (M : CombMap D) (d₀ : D) :
    let M' := M.deleteEdge d₀
    let g2 := 2 * (M.numComps : ℤ) - M.eulerChar
    let g2' := 2 * (M'.numComps : ℤ) - M'.eulerChar
    g2 = g2' ∨ g2 = g2' + 2 := by
  intro M' g2 g2'
  let d₁ := M.α d₀
  have hne : d₀ ≠ d₁ := (M.α_ne d₀).symm
  let ψ := M.φ * Equiv.swap d₀ d₁
  have hψ_d0 : ψ d₀ = M.σ⁻¹ d₀ := by
    change M.σ⁻¹ (M.α (Equiv.swap d₀ d₁ d₀)) = M.σ⁻¹ d₀
    simp [d₁, M.α_invol]
  have hψ_d1 : ψ d₁ = M.σ⁻¹ d₁ := by
    change M.σ⁻¹ (M.α (Equiv.swap d₀ d₁ d₁)) = M.σ⁻¹ d₁
    simp [d₁]
  have hvdrop : (M.numVertices : ℤ) - (M'.numVertices : ℤ) =
      if M.σ d₀ = d₀ ∧ M.σ d₁ = d₁ then 2
      else if (M.σ d₀ = d₀ ∧ M.σ d₁ ≠ d₁) ∨ (M.σ d₀ ≠ d₀ ∧ M.σ d₁ = d₁) ∨
              (M.σ d₀ = d₁ ∧ M.σ d₁ = d₀) then 1
      else 0 := numOrbits_spliceOutPair M.σ hne
  have hfdrop : (numOrbits ψ : ℤ) - (M'.numFaces : ℤ) =
      if M.σ d₀ = d₀ ∧ M.σ d₁ = d₁ then 2
      else if (M.σ d₀ = d₀ ∧ M.σ d₁ ≠ d₁) ∨ (M.σ d₀ ≠ d₀ ∧ M.σ d₁ = d₁) ∨
              (M.σ d₀ = d₁ ∧ M.σ d₁ = d₀) then 1
      else 0 := by
    have h1 : M'.numFaces = numOrbits (spliceOutPair ψ hne) := by
      unfold numFaces; rw [M.deleteEdge_φ d₀]
    rw [h1, numOrbits_spliceOutPair ψ hne]
    have ha : ψ d₀ = d₀ ↔ M.σ d₀ = d₀ := by
      rw [hψ_d0]; constructor <;> intro h
      · have := congrArg M.σ h; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this; exact this.symm
      · exact M.σ.injective (by simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]; exact h.symm)
    have hb : ψ d₁ = d₁ ↔ M.σ d₁ = d₁ := by
      rw [hψ_d1]; constructor <;> intro h
      · have := congrArg M.σ h; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at this; exact this.symm
      · exact M.σ.injective (by simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]; exact h.symm)
    have h2 : (ψ d₀ = d₁ ∧ ψ d₁ = d₀) ↔ (M.σ d₀ = d₁ ∧ M.σ d₁ = d₀) := by
      rw [hψ_d0, hψ_d1]
      constructor <;> rintro ⟨p, q⟩
      · exact ⟨(congrArg M.σ q).symm.trans (by simp),
               (congrArg M.σ p).symm.trans (by simp)⟩
      · exact ⟨M.σ.injective (by simpa [Equiv.Perm.inv_def] using q.symm),
               M.σ.injective (by simpa [Equiv.Perm.inv_def] using p.symm)⟩
    simp only [ne_eq, ha, hb, h2]
  have hfswap : (numOrbits ψ : ℤ) = (M.numFaces : ℤ) + if M.φ.SameCycle d₀ d₁ then 1 else -1 :=
    numOrbits_mul_swap M.φ hne
  have hed : (M.numEdges : ℤ) - (M'.numEdges : ℤ) = 1 := by
    have h := M.deleteEdge_numEdges d₀
    change (M'.numEdges) + 1 = M.numEdges at h
    omega
  have hdiff : g2 - g2' =
      2 * ((M.numComps : ℤ) - (M'.numComps : ℤ)) -
      ((M.numVertices : ℤ) - (M'.numVertices : ℤ)) +
      ((M.numEdges : ℤ) - (M'.numEdges : ℤ)) -
      ((M.numFaces : ℤ) - (M'.numFaces : ℤ)) := by
    dsimp only [g2, g2', eulerChar]; ring
  have hfdiff : (M.numFaces : ℤ) - (M'.numFaces : ℤ) =
      ((M.numVertices : ℤ) - (M'.numVertices : ℤ)) -
      (if M.φ.SameCycle d₀ d₁ then 1 else -1) := by
    omega
  rw [hfdiff, hed] at hdiff
  by_cases ha : M.σ d₀ = d₀ <;> by_cases hb : M.σ d₁ = d₁
  · have hc : (M.numComps : ℤ) - (M'.numComps : ℤ) = 1 :=
      M.deleteEdge_cdiff_of_isolated d₀ (Or.inl ha) (Or.inl hb)
    have hφ : M.φ.SameCycle d₀ d₁ := by
      have hφ0 : M.φ d₀ = d₁ := by
        rw [φ_apply]; apply M.σ.injective; simpa [d₁] using hb.symm
      exact hφ0 ▸ sameCycle_apply M.φ d₀
    have hv2 : (M.numVertices : ℤ) - (M'.numVertices : ℤ) = 2 := by
      simpa [ha, hb] using hvdrop
    have hc' : (M.numComps : ℤ) - (M'.numComps : ℤ) = 1 := hc
    rw [ite_eq_left hφ, hv2, hc'] at hdiff
    left; omega
  · have ⟨hc, hφ⟩ : (M.numComps : ℤ) - (M'.numComps : ℤ) = 0 ∧ M.φ.SameCycle d₀ d₁ :=
      M.deleteEdge_pendant d₀ ha hb
    have hv1 : (M.numVertices : ℤ) - (M'.numVertices : ℤ) = 1 := by
      simpa [ha, hb] using hvdrop
    rw [ite_eq_left hφ, hv1, hc] at hdiff
    left; omega
  · -- Pendant at `d₁`
    have ⟨hc, hφ⟩ := M.deleteEdge_pendant d₁ (by simpa [d₁] using hb)
      (by simpa [d₁, M.α_invol] using ha)
    have hφ' : M.φ.SameCycle d₀ d₁ := by simpa [d₁, M.α_invol] using hφ.symm
    have hce : M.numComps = (M.deleteEdge d₁).numComps := by omega
    have hsame_e : (M.deleteEdge d₁).numComps = M'.numComps := by
      let e : {d : D // d ≠ d₁ ∧ d ≠ M.α d₁} ≃ {d : D // d ≠ d₀ ∧ d ≠ d₁} :=
        { toFun := fun x => ⟨x.1, by simpa [d₁, M.α_invol] using x.2.2, x.2.1⟩
          invFun := fun x => ⟨x.1, x.2.2, by simpa [d₁, M.α_invol] using x.2.1⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hσ_eq : ∀ x, e ((M.deleteEdge d₁).σ x) = M'.σ (e x) := fun x => by
        apply Subtype.ext
        change (spliceOutPair M.σ (M.α_ne d₁).symm x).1 = (spliceOutPair M.σ hne (e x)).1
        rw [spliceOutPair_apply_val, spliceOutPair_apply_val]
        have h1d : M.α d₁ = d₀ := M.α_invol d₀
        simp only [h1d, e, Equiv.coe_fn_mk]
        by_cases p0 : M.σ x.1 = d₀
        · simp only [p0, hne, ite_true, ite_false]
        · by_cases p1 : M.σ x.1 = d₁
          · simp only [p1, hne.symm, ite_true, ite_false]
          · simp only [p0, p1, ite_false]
      have hα_eq : ∀ x, e ((M.deleteEdge d₁).α x) = M'.α (e x) := fun _ => rfl
      refine Fintype.card_congr ?_
      refine
        { toFun := Quotient.lift (fun x => M'.compOf (e x)) fun x y h =>
            M'.compOf_eq_iff.mpr (by
              induction h with
              | rel u v huv =>
                rcases huv with rfl | rfl
                · rw [hσ_eq u]; exact M'.compRel_σ (e u)
                · rw [hα_eq u]; exact M'.compRel_α (e u)
              | refl u => exact Relation.EqvGen.refl (e u)
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          invFun := Quotient.lift (fun x => (M.deleteEdge d₁).compOf (e.symm x)) fun x y h =>
            (M.deleteEdge d₁).compOf_eq_iff.mpr (by
              induction h with
              | rel u v huv =>
                rcases huv with rfl | rfl
                · have h' : (M.deleteEdge d₁).σ (e.symm u) = e.symm (M'.σ u) :=
                    e.injective (by rw [hσ_eq]; simp)
                  rw [← h']; exact (M.deleteEdge d₁).compRel_σ _
                · have h' : (M.deleteEdge d₁).α (e.symm u) = e.symm (M'.α u) :=
                    e.injective (by rw [hα_eq]; simp)
                  rw [← h']; exact (M.deleteEdge d₁).compRel_α _
              | refl u => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          left_inv := fun c => by obtain ⟨x, rfl⟩ := (M.deleteEdge d₁).compOf_surjective c; simp [compOf]
          right_inv := fun c => by obtain ⟨x, rfl⟩ := M'.compOf_surjective c; simp [compOf] }
    have hv1 : (M.numVertices : ℤ) - (M'.numVertices : ℤ) = 1 := by
      simpa [ha, hb] using hvdrop
    have hc0 : (M.numComps : ℤ) - (M'.numComps : ℤ) = 0 := by omega
    rw [ite_eq_left hφ', hv1, hc0] at hdiff
    left; omega
  · by_cases h2 : M.σ d₀ = d₁ ∧ M.σ d₁ = d₀
    · -- Isolated loop
      have hc : (M.numComps : ℤ) - (M'.numComps : ℤ) = 1 :=
        M.deleteEdge_cdiff_of_isolated d₀ (Or.inr h2.1) (Or.inr h2.2)
      have hnotφ : ¬ M.φ.SameCycle d₀ d₁ := by
        have hφ0 : M.φ d₀ = d₀ := by
          rw [φ_apply]; apply M.σ.injective
          have h1 : M.σ (M.σ⁻¹ (M.α d₀)) = M.α d₀ := by simp
          rw [h1]; exact h2.1.symm
        intro hsc
        obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.φ d₀ d₁).mp hsc
        have hpow : ∀ k : ℕ, (M.φ ^ k) d₀ = d₀ := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hφ0]
        exact hne (hpow n ▸ hn)
      have hv1 : (M.numVertices : ℤ) - (M'.numVertices : ℤ) = 1 := by
        simpa [ha, hb, h2, hne, hne.symm] using hvdrop
      have hc' : (M.numComps : ℤ) - (M'.numComps : ℤ) = 1 := hc
      rw [ite_eq_right hnotφ, hv1, hc'] at hdiff
      left; omega
    · -- Non-degenerate case
      have hv0 : (M.numVertices : ℤ) - (M'.numVertices : ℤ) = 0 := by
        simpa [ha, hb, h2] using hvdrop
      have hnd := M.deleteEdge_nondeg_dichotomy d₀ ha hb h2
      rcases hnd with hc0 | ⟨hcm1, hφ, _⟩
      · have hc0' : (M.numComps : ℤ) - (M'.numComps : ℤ) = 0 := hc0
        rw [hc0', hv0] at hdiff
        by_cases hsc : M.φ.SameCycle d₀ d₁
        · rw [ite_eq_left hsc] at hdiff; right; omega
        · rw [ite_eq_right hsc] at hdiff; left; omega
      · have hcm1' : (M.numComps : ℤ) - (M'.numComps : ℤ) = -1 := hcm1
        rw [hcm1', hv0, ite_eq_left hφ] at hdiff
        left; omega

/-- Restrict a combinatorial map `M` to a subset of darts closed under `α`, `σ`, and `σ⁻¹`. -/
def restrictSub (M : CombMap D) (P : D → Prop)
    (hα : ∀ d : D, P d → P (M.α d))
    (hσ : ∀ d : D, P d → P (M.σ d))
    (hσ_inv : ∀ d : D, P d → P (M.σ⁻¹ d)) : CombMap {d : D // P d} where
  α :=
    { toFun := fun x => ⟨M.α x.1, hα x.1 x.2⟩
      invFun := fun x => ⟨M.α x.1, hα x.1 x.2⟩
      left_inv := fun x => Subtype.ext (M.α_invol x.1)
      right_inv := fun x => Subtype.ext (M.α_invol x.1) }
  σ :=
    { toFun := fun x => ⟨M.σ x.1, hσ x.1 x.2⟩
      invFun := fun x => ⟨M.σ⁻¹ x.1, hσ_inv x.1 x.2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp) }
  α_invol := fun x => Subtype.ext (M.α_invol x.1)
  α_ne := fun x h => M.α_ne x.1 (congrArg Subtype.val h)

lemma restrictSub_φ_val (M : CombMap D) (P : D → Prop)
    (hα : ∀ d, P d → P (M.α d)) (hσ : ∀ d, P d → P (M.σ d)) (hσ_inv : ∀ d, P d → P (M.σ⁻¹ d))
    (x : {d : D // P d}) :
    ((M.restrictSub P hα hσ hσ_inv).φ x).1 = M.φ x.1 := rfl

omit [DecidableEq D] in
lemma restrictSub_sameCycle_iff
    {P : D → Prop} [Fintype {d : D // P d}]
    (π : Equiv.Perm D) (ρ : Equiv.Perm {d : D // P d})
    (hval : ∀ x, (ρ x).1 = π x.1)
    (x y : {d : D // P d}) :
    ρ.SameCycle x y ↔ π.SameCycle x.1 y.1 := by
  have hpow : ∀ (n : ℕ) (z : {d : D // P d}), ((ρ ^ n) z).1 = (π ^ n) z.1 := by
    intro n z
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hval, ih]
  rw [sameCycle_iff_exists_nat_pow, sameCycle_iff_exists_nat_pow]
  constructor <;> rintro ⟨n, hn⟩
  · exact ⟨n, by rw [← hpow n x, hn]⟩
  · exact ⟨n, Subtype.ext (by rw [hpow n x, hn])⟩

/-- The submap of `M` induced by a single connected component `c : M.Comp`. -/
def compSub (M : CombMap D) (c : M.Comp) : CombMap {d : D // M.compOf d = c} where
  α :=
    { toFun := fun x => ⟨M.α x.1, by rw [M.compOf_α, x.2]⟩
      invFun := fun x => ⟨M.α x.1, by rw [M.compOf_α, x.2]⟩
      left_inv := fun x => Subtype.ext (M.α_invol x.1)
      right_inv := fun x => Subtype.ext (M.α_invol x.1) }
  σ :=
    { toFun := fun x => ⟨M.σ x.1, by rw [M.compOf_σ, x.2]⟩
      invFun := fun x => ⟨M.σ⁻¹ x.1, by
        have h := M.compOf_σ (M.σ⁻¹ x.1)
        rw [show M.σ (M.σ⁻¹ x.1) = x.1 from by simp] at h
        rw [← h, x.2]⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun x => Subtype.ext (by simp) }
  α_invol := fun x => Subtype.ext (M.α_invol x.1)
  α_ne := fun x h => M.α_ne x.1 (congrArg Subtype.val h)

lemma compSub_numComps (M : CombMap D) (c : M.Comp) : (M.compSub c).numComps = 1 := by
  obtain ⟨d₀, rfl⟩ := M.compOf_surjective c
  let x₀ : {d : D // M.compOf d = M.compOf d₀} := ⟨d₀, rfl⟩
  have hrel_lift : ∀ x y : D, M.compRel x y →
      ∀ (hx : M.compOf x = M.compOf d₀) (hy : M.compOf y = M.compOf d₀),
      (M.compSub (M.compOf d₀)).compRel ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hxy
    induction hxy with
    | rel u v huv =>
      intro hu hv
      rcases huv with rfl | rfl
      · exact (M.compSub (M.compOf d₀)).compRel_σ (⟨u, hu⟩ : {d : D // M.compOf d = M.compOf d₀})
      · exact (M.compSub (M.compOf d₀)).compRel_α (⟨u, hu⟩ : {d : D // M.compOf d = M.compOf d₀})
    | refl u => intro hu _; exact Relation.EqvGen.refl (⟨u, hu⟩ : {d : D // M.compOf d = M.compOf d₀})
    | symm _ _ _ ih => intro hu hv; exact Relation.EqvGen.symm _ _ (ih hv hu)
    | @trans u v w huv _ ih1 ih2 =>
      intro hu hw
      have hv : M.compOf v = M.compOf d₀ := (M.compOf_eq_iff.mpr huv).symm.trans hu
      exact Relation.EqvGen.trans _ _ _ (ih1 hu hv) (ih2 hv hw)
  have hsub : Subsingleton (M.compSub (M.compOf d₀)).Comp := ⟨fun c₁ c₂ => by
    obtain ⟨x, rfl⟩ := (M.compSub _).compOf_surjective c₁
    obtain ⟨y, rfl⟩ := (M.compSub _).compOf_surjective c₂
    exact (M.compSub _).compOf_eq_iff.mpr (hrel_lift x.1 y.1
      (M.compOf_eq_iff.mp (x.2.trans y.2.symm)) x.2 y.2)⟩
  let : Unique (M.compSub (M.compOf d₀)).Comp :=
    ⟨⟨(M.compSub (M.compOf d₀)).compOf x₀⟩, fun _ => hsub.elim _ _⟩
  exact Fintype.card_unique

lemma sum_compSub_numOrbits (M : CombMap D) (π : Equiv.Perm D)
    (ρ : ∀ c : M.Comp, Equiv.Perm {d : D // M.compOf d = c})
    (hval : ∀ c x, (ρ c x).1 = π x.1)
    (hcomp : ∀ d : D, M.compOf (π d) = M.compOf d) :
    ∑ c : M.Comp, numOrbits (ρ c) = numOrbits π := by
  have hcomp_pow : ∀ (k : ℕ) (d : D), M.compOf ((π ^ k) d) = M.compOf d := fun k d => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hcomp, ih]
  have hsame_comp : ∀ x y : D, π.SameCycle x y → M.compOf x = M.compOf y := by
    intro x y h
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow π x y).mp h
    rw [← hn, hcomp_pow]
  let f : (Σ c : M.Comp, Orbit (ρ c)) → Orbit π := fun ⟨c, q⟩ =>
    Quotient.lift (fun x => orbitOf π x.1) (fun x y h =>
      orbitOf_eq_iff.mpr ((restrictSub_sameCycle_iff π (ρ c) (hval c) x y).mp h)) q
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨c₁, q₁⟩ ⟨c₂, q₂⟩ h
      obtain ⟨x, rfl⟩ := orbitOf_surjective (ρ c₁) q₁
      obtain ⟨y, rfl⟩ := orbitOf_surjective (ρ c₂) q₂
      have hsc : π.SameCycle x.1 y.1 := orbitOf_eq_iff.mp h
      have hceq : c₁ = c₂ := x.2.symm.trans ((hsame_comp x.1 y.1 hsc).trans y.2)
      subst hceq
      have hsc' : (ρ c₁).SameCycle x y :=
        (restrictSub_sameCycle_iff π (ρ c₁) (hval c₁) x y).mpr hsc
      exact Sigma.ext rfl (heq_of_eq (orbitOf_eq_iff.mpr hsc'))
    · intro q
      obtain ⟨d, rfl⟩ := orbitOf_surjective π q
      exact ⟨⟨M.compOf d, orbitOf (ρ (M.compOf d)) ⟨d, rfl⟩⟩, rfl⟩
  have hcard := Fintype.card_congr (Equiv.ofBijective f hbij)
  simpa [numOrbits, Fintype.card_sigma] using hcard

lemma eulerChar_eq_sum_compSub (M : CombMap D) :
    M.eulerChar = ∑ c : M.Comp, (M.compSub c).eulerChar := by
  have hV : ∑ c : M.Comp, (M.compSub c).numVertices = M.numVertices :=
    M.sum_compSub_numOrbits M.σ (fun c => (M.compSub c).σ) (fun _ _ => rfl) M.compOf_σ
  have hE : ∑ c : M.Comp, (M.compSub c).numEdges = M.numEdges :=
    M.sum_compSub_numOrbits M.α (fun c => (M.compSub c).α) (fun _ _ => rfl) M.compOf_α
  have hF : ∑ c : M.Comp, (M.compSub c).numFaces = M.numFaces :=
    M.sum_compSub_numOrbits M.φ (fun c => (M.compSub c).φ) (fun _ _ => rfl) M.compOf_φ
  simp only [eulerChar, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Nat.cast_sum, hV, hE, hF]

/-! ## Section 3: Euler–Poincaré Genus Theorem, Euler's Formula, Discharging & 6-Colorability -/

/-- **Euler–Poincaré Inequality & Genus Parity Theorem (simultaneous induction on `|D|`):**
For EVERY finite combinatorial map `M`, `χ(M) ≤ 2 * C(M)` and `2 ∣ (2 * C(M) - χ(M))`. -/
theorem euler_poincare_bound_and_even :
    ∀ {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.eulerChar ≤ 2 * (M.numComps : ℤ) ∧
      (2 : ℤ) ∣ (2 * (M.numComps : ℤ) - M.eulerChar) := by
  suffices h : ∀ (n : ℕ) {D : Type _} [Fintype D] [DecidableEq D] (M : CombMap D),
      Fintype.card D = n →
      M.eulerChar ≤ 2 * (M.numComps : ℤ) ∧
      (2 : ℤ) ∣ (2 * (M.numComps : ℤ) - M.eulerChar) from
    fun {D} _ _ M => h (Fintype.card D) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ M hn
    by_cases hemp : IsEmpty D
    · have hV : M.numVertices = 0 := by unfold numVertices numOrbits; exact Fintype.card_eq_zero
      have hE : M.numEdges = 0 := by unfold numEdges numOrbits; exact Fintype.card_eq_zero
      have hF : M.numFaces = 0 := by unfold numFaces numOrbits; exact Fintype.card_eq_zero
      have hC : M.numComps = 0 := by unfold numComps; exact Fintype.card_eq_zero
      simp [eulerChar, hV, hE, hF, hC]
    · rw [not_isEmpty_iff] at hemp
      obtain ⟨d₀⟩ := hemp
      let M' := M.deleteEdge d₀
      have hlt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} < n := by
        have := M.deleteEdge_card d₀; omega
      obtain ⟨hle', hdvd'⟩ := ih _ hlt M' rfl
      rcases M.deleteEdge_genus_step d₀ with heq | hplus
      · change 2 * (M.numComps : ℤ) - M.eulerChar = 2 * (M'.numComps : ℤ) - M'.eulerChar at heq
        exact ⟨by omega, by rwa [heq]⟩
      · change 2 * (M.numComps : ℤ) - M.eulerChar = 2 * (M'.numComps : ℤ) - M'.eulerChar + 2 at hplus
        refine ⟨by omega, ?_⟩
        rcases hdvd' with ⟨k, hk⟩
        exact ⟨k + 1, by omega⟩

/-- For every finite combinatorial map `M`, `χ(M) ≤ 2 * C(M)`. -/
theorem eulerChar_le_two_comps (M : CombMap D) :
    M.eulerChar ≤ 2 * (M.numComps : ℤ) :=
  (euler_poincare_bound_and_even M).1

/-- For every finite combinatorial map `M`, `2 ∣ (2 * C(M) - χ(M))`. -/
theorem euler_genus_even (M : CombMap D) :
    (2 : ℤ) ∣ (2 * (M.numComps : ℤ) - M.eulerChar) :=
  (euler_poincare_bound_and_even M).2

/-- The canonical orientable genus `g(M) := (2 * C(M) - χ(M)) / 2 : ℕ`. -/
noncomputable def genus (M : CombMap D) : ℕ :=
  ((2 * (M.numComps : ℤ) - M.eulerChar) / 2).toNat

/-- **Euler–Poincaré Formula:** `V(M) - E(M) + F(M) = 2 * C(M) - 2 * g(M)`. -/
theorem euler_poincare_formula (M : CombMap D) :
    M.eulerChar = 2 * (M.numComps : ℤ) - 2 * (M.genus : ℤ) := by
  have hle := M.eulerChar_le_two_comps
  obtain ⟨k, hk⟩ := M.euler_genus_even
  have hk_nn : 0 ≤ k := by omega
  have hg : (M.genus : ℤ) = k := by
    unfold genus
    rw [hk, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
    exact Int.toNat_of_nonneg hk_nn
  omega

lemma isPlanarMap_iff_genus_zero (M : CombMap D) : M.IsPlanarMap ↔ M.genus = 0 := by
  have h := M.euler_poincare_formula
  unfold IsPlanarMap
  omega

/-- **Planarity Heredity under Edge Deletion:** deleting any edge of a planar map yields a planar
map. -/
theorem isPlanarMap_deleteEdge {M : CombMap D} (hP : M.IsPlanarMap) (d₀ : D) :
    (M.deleteEdge d₀).IsPlanarMap := by
  have hle := (M.deleteEdge d₀).eulerChar_le_two_comps
  have hg0 : 2 * (M.numComps : ℤ) - M.eulerChar = 0 := by unfold IsPlanarMap at hP; omega
  rcases M.deleteEdge_genus_step d₀ with heq | hplus
  · unfold IsPlanarMap; omega
  · omega

/-- **Planarity Heredity under Connected Components:** every connected component of a planar map
is planar. -/
theorem isPlanarMap_compSub {M : CombMap D} (hP : M.IsPlanarMap) (c : M.Comp) :
    (M.compSub c).IsPlanarMap := by
  have hsum := M.eulerChar_eq_sum_compSub
  have hle_all : ∀ c' : M.Comp, (M.compSub c').eulerChar ≤ 2 := fun c' => by
    have := (M.compSub c').eulerChar_le_two_comps
    rw [M.compSub_numComps c'] at this
    simpa using this
  have hsum_eq : ∑ c' : M.Comp, (M.compSub c').eulerChar = ∑ _c' : M.Comp, (2 : ℤ) := by
    rw [← hsum, hP]
    simp [numComps, mul_comm]
  have hall := (Finset.sum_eq_sum_iff_of_le (fun c' _ => hle_all c')).mp hsum_eq c (Finset.mem_univ c)
  rw [IsPlanarMap, M.compSub_numComps c]
  simpa using hall

/-- **Euler's Formula (Connected Planar Maps):** `V(M) - E(M) + F(M) = 2`. -/
theorem euler_formula_connected {M : CombMap D} (hconn : M.numComps = 1) (hP : M.IsPlanarMap) :
    (M.numVertices : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) = 2 := by
  rw [IsPlanarMap, hconn, eulerChar] at hP
  simpa using hP

/-- **Universal Signed Face-Degree Edge Inequality (All Genera & All `g : ℕ`):**
In ANY finite combinatorial map `M` (arbitrary genus and component count) and ANY `g : ℕ` with
every face of degree `≥ g`,
`(g - 2) * E(M) ≤ g * (V(M) - 2 * C(M) + 2 * genus(M))` in `ℤ`. -/
theorem edge_bound_of_face_deg_ge {M : CombMap D} {g : ℕ}
    (hface : ∀ f : M.Face, g ≤ M.faceDeg f) :
    ((g : ℤ) - 2) * (M.numEdges : ℤ) ≤
      (g : ℤ) * ((M.numVertices : ℤ) - 2 * (M.numComps : ℤ) + 2 * (M.genus : ℤ)) := by
  have heul := M.euler_poincare_formula
  have hsum := M.sum_face_deg_eq_two_edges
  have hlb : g * M.numFaces ≤ 2 * M.numEdges := by
    calc g * M.numFaces = ∑ _f : M.Face, g := by
            simp [numFaces, numOrbits, mul_comm]
      _ ≤ ∑ f : M.Face, M.faceDeg f := Finset.sum_le_sum fun f _ => hface f
      _ = 2 * M.numEdges := hsum
  have hlbZ : (g : ℤ) * (M.numFaces : ℤ) ≤ 2 * (M.numEdges : ℤ) := by exact_mod_cast hlb
  have hF : (M.numFaces : ℤ) =
      2 * (M.numComps : ℤ) - 2 * (M.genus : ℤ) + (M.numEdges : ℤ) - (M.numVertices : ℤ) := by
    unfold eulerChar at heul
    omega
  rw [hF] at hlbZ
  linarith

/-- **General Planar Face-Degree Edge Inequality (Arbitrary Components & Arbitrary `g : ℕ`):**
In any planar combinatorial map `M` (not necessarily connected) with every face of degree `≥ g`,
`(g - 2) * E(M) ≤ g * (V(M) - 2 * C(M))` in `ℤ`. -/
theorem planar_edge_bound_of_face_deg_ge_general {M : CombMap D}
    (hP : M.IsPlanarMap) {g : ℕ} (hface : ∀ f : M.Face, g ≤ M.faceDeg f) :
    ((g : ℤ) - 2) * (M.numEdges : ℤ) ≤
      (g : ℤ) * ((M.numVertices : ℤ) - 2 * (M.numComps : ℤ)) := by
  have h := M.edge_bound_of_face_deg_ge hface
  have hg0 : M.genus = 0 := (M.isPlanarMap_iff_genus_zero).mp hP
  simpa [hg0] using h

/-- **General Girth-`g` Planar Edge Bound:** in any connected planar map with every face of degree
`≥ g ≥ 3`, `(g - 2) * E ≤ g * (V - 2)`. -/
theorem planar_edge_bound_of_face_deg_ge {M : CombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) {g : ℕ} (_hg : 3 ≤ g)
    (hface : ∀ f : M.Face, g ≤ M.faceDeg f) :
    ((g : ℤ) - 2) * (M.numEdges : ℤ) ≤ (g : ℤ) * ((M.numVertices : ℤ) - 2) := by
  have h := M.planar_edge_bound_of_face_deg_ge_general hP hface
  simpa [hconn] using h

/-- **Classical Simple Planar Edge Bound:** `E ≤ 3V - 6` (all faces of degree `≥ 3`). -/
theorem simple_planar_edge_bound {M : CombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hface : ∀ f : M.Face, 3 ≤ M.faceDeg f) :
    (M.numEdges : ℤ) ≤ 3 * (M.numVertices : ℤ) - 6 := by
  have h := M.planar_edge_bound_of_face_deg_ge hconn hP (g := 3) le_rfl hface
  norm_num at h
  linarith

/-- **Triangle-Free Planar Edge Bound:** `E ≤ 2V - 4` (all faces of degree `≥ 4`). -/
theorem triangleFree_planar_edge_bound {M : CombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (hface : ∀ f : M.Face, 4 ≤ M.faceDeg f) :
    (M.numEdges : ℤ) ≤ 2 * (M.numVertices : ℤ) - 4 := by
  have h := M.planar_edge_bound_of_face_deg_ge hconn hP (g := 4) (by omega) hface
  norm_num at h
  linarith

/-- Every nonempty planar map with all face degrees `≥ 3` has a vertex of degree `≤ 5`. -/
theorem planar_exists_vertex_deg_le_five {M : CombMap D}
    (hne : Nonempty D) (hP : M.IsPlanarMap)
    (hface : ∀ f : M.Face, 3 ≤ M.faceDeg f) :
    ∃ v : M.Vertex, M.vertexDeg v ≤ 5 := by
  obtain ⟨d₀⟩ := hne
  have hC : 1 ≤ M.numComps := Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
  have heul : (M.numVertices : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) = 2 * (M.numComps : ℤ) :=
    hP
  have hF : 3 * M.numFaces ≤ 2 * M.numEdges := by
    calc 3 * M.numFaces = ∑ _f : M.Face, 3 := by simp [numFaces, numOrbits, mul_comm]
      _ ≤ ∑ f : M.Face, M.faceDeg f := Finset.sum_le_sum fun f _ => hface f
      _ = 2 * M.numEdges := M.sum_face_deg_eq_two_edges
  have hVsum : ∑ v : M.Vertex, M.vertexDeg v < ∑ _v : M.Vertex, 6 := by
    rw [M.sum_vertex_deg_eq_two_edges]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    change 2 * M.numEdges < M.numVertices * 6
    omega
  by_contra hall
  push Not at hall
  have hge : ∑ _v : M.Vertex, 6 ≤ ∑ v : M.Vertex, M.vertexDeg v :=
    Finset.sum_le_sum fun v _ => hall v
  omega

/-- Every nonempty planar map with all face degrees `≥ 4` has a vertex of degree `≤ 3`. -/
theorem triangleFree_planar_exists_vertex_deg_le_three {M : CombMap D}
    (hne : Nonempty D) (hP : M.IsPlanarMap)
    (hface : ∀ f : M.Face, 4 ≤ M.faceDeg f) :
    ∃ v : M.Vertex, M.vertexDeg v ≤ 3 := by
  obtain ⟨d₀⟩ := hne
  have hC : 1 ≤ M.numComps := Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
  have heul : (M.numVertices : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) = 2 * (M.numComps : ℤ) :=
    hP
  have hF : 4 * M.numFaces ≤ 2 * M.numEdges := by
    calc 4 * M.numFaces = ∑ _f : M.Face, 4 := by simp [numFaces, numOrbits, mul_comm]
      _ ≤ ∑ f : M.Face, M.faceDeg f := Finset.sum_le_sum fun f _ => hface f
      _ = 2 * M.numEdges := M.sum_face_deg_eq_two_edges
  have hVsum : ∑ v : M.Vertex, M.vertexDeg v < ∑ _v : M.Vertex, 4 := by
    rw [M.sum_vertex_deg_eq_two_edges]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    change 2 * M.numEdges < M.numVertices * 4
    omega
  by_contra hall
  push Not at hall
  have hge : ∑ _v : M.Vertex, 4 ≤ ∑ v : M.Vertex, M.vertexDeg v :=
    Finset.sum_le_sum fun v _ => hall v
  omega

/-- **Universal Euler Discharging Ledger (6-Charge Form):**
`∑ v, (6 - deg(v)) + ∑ f, (6 - 2 * deg(f)) = 12`. -/
theorem euler_discharging_six {M : CombMap D} (hconn : M.numComps = 1) (hP : M.IsPlanarMap) :
    (∑ v : M.Vertex, (6 - (M.vertexDeg v : ℤ))) +
    (∑ f : M.Face, (6 - 2 * (M.faceDeg f : ℤ))) = 12 := by
  have heul := M.euler_formula_connected hconn hP
  have hV : ∑ v : M.Vertex, (M.vertexDeg v : ℤ) = 2 * (M.numEdges : ℤ) := by
    exact_mod_cast M.sum_vertex_deg_eq_two_edges
  have hF : ∑ f : M.Face, (M.faceDeg f : ℤ) = 2 * (M.numEdges : ℤ) := by
    exact_mod_cast M.sum_face_deg_eq_two_edges
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, hV, hF]
  change (M.numVertices : ℤ) * 6 - 2 * (M.numEdges : ℤ) +
    ((M.numFaces : ℤ) * 6 - 2 * (2 * (M.numEdges : ℤ))) = 12
  linarith

/-- **Universal Euler Discharging Ledger (4-Charge Form):**
`∑ v, (4 - deg(v)) + ∑ f, (4 - deg(f)) = 8`. -/
theorem euler_discharging_four {M : CombMap D} (hconn : M.numComps = 1) (hP : M.IsPlanarMap) :
    (∑ v : M.Vertex, (4 - (M.vertexDeg v : ℤ))) +
    (∑ f : M.Face, (4 - (M.faceDeg f : ℤ))) = 8 := by
  have heul := M.euler_formula_connected hconn hP
  have hV : ∑ v : M.Vertex, (M.vertexDeg v : ℤ) = 2 * (M.numEdges : ℤ) := by
    exact_mod_cast M.sum_vertex_deg_eq_two_edges
  have hF : ∑ f : M.Face, (M.faceDeg f : ℤ) = 2 * (M.numEdges : ℤ) := by
    exact_mod_cast M.sum_face_deg_eq_two_edges
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hV, hF]
  change (M.numVertices : ℤ) * 4 - 2 * (M.numEdges : ℤ) +
    ((M.numFaces : ℤ) * 4 - 2 * (M.numEdges : ℤ)) = 8
  linarith

/-- Every simple planar map with minimum vertex degree `≥ 2` has all face degrees `≥ 3`. -/
lemma simple_faceDeg_ge_three {M : CombMap D} (hS : M.IsSimpleMap)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (f : M.Face) : 3 ≤ M.faceDeg f := by
  obtain ⟨d, rfl⟩ := orbitOf_surjective M.φ f
  have hne1 : M.φ d ≠ d := by
    intro h
    have hα : M.α d = M.σ d := by
      have := congrArg M.σ h; simpa [φ_apply] using this
    exact hS.1 d (by rw [hα, M.vertOf_σ])
  have hne2 : M.φ (M.φ d) ≠ d := by
    intro h
    let d' := M.φ d
    have htail : M.vertOf d' = M.vertOf (M.α d) := by
      rw [vertOf, vertOf, orbitOf_eq_iff]
      exact ⟨1, by simp [d', φ_apply]⟩
    have hhead : M.vertOf (M.α d') = M.vertOf d := by
      have hα' : M.α d' = M.σ d := by
        have := congrArg M.σ h; simpa [φ_apply, d'] using this
      rw [hα', M.vertOf_σ]
    have heq : d' = M.α d := hS.2 d' (M.α d) htail (by simpa [M.α_invol] using hhead)
    have hfix : M.σ (M.α d) = M.α d := by
      have := congrArg M.σ heq
      have hφ' : M.σ d' = M.α d := by simp [d', φ_apply]
      rw [hφ'] at this; exact this.symm
    have hset : (Finset.univ.filter fun x => orbitOf M.σ x = M.vertOf (M.α d)) = {M.α d} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, vertOf,
        orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
      constructor
      · rintro ⟨n, hn⟩
        have hpow : ∀ k : ℕ, (M.σ ^ k) (M.α d) = M.α d := fun k => by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
        have hsc' : M.σ.SameCycle (M.α d) x := ((sameCycle_iff_exists_nat_pow M.σ x (M.α d)).mpr ⟨n, hn⟩).symm
        obtain ⟨m, hm⟩ := (sameCycle_iff_exists_nat_pow M.σ (M.α d) x).mp hsc'
        exact hm.symm.trans (hpow m)
      · rintro rfl; exact ⟨0, by simp⟩
    have hd1 : M.vertexDeg (M.vertOf (M.α d)) = 1 := by
      unfold vertexDeg orbitSize; rw [hset]; simp
    have := hmin (M.vertOf (M.α d))
    omega
  have hsub : ({d, M.φ d, M.φ (M.φ d)} : Finset D) ⊆
      Finset.univ.filter fun x => orbitOf M.φ x = M.faceOf d := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · rfl
    · exact orbitOf_apply M.φ d
    · exact (orbitOf_apply M.φ (M.φ d)).trans (orbitOf_apply M.φ d)
  have hne12 : d ≠ M.φ d := hne1.symm
  have hne13 : d ≠ M.φ (M.φ d) := hne2.symm
  have hne23 : M.φ d ≠ M.φ (M.φ d) := fun h => hne1 (M.φ.injective h).symm
  have hcard3 : ({d, M.φ d, M.φ (M.φ d)} : Finset D).card = 3 := by
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne12, hne13⟩), Finset.card_pair hne23]
  unfold faceDeg orbitSize
  calc 3 = ({d, M.φ d, M.φ (M.φ d)} : Finset D).card := hcard3.symm
    _ ≤ _ := Finset.card_le_card hsub

/-- **Planar Hereditary 5-Degeneracy:** every nonempty simple planar map has a vertex of degree
`≤ 5`. -/
theorem simple_planar_exists_vertex_deg_le_five {M : CombMap D}
    (hne : Nonempty D) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap) :
    ∃ v : M.Vertex, M.vertexDeg v ≤ 5 := by
  by_cases hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v
  · exact M.planar_exists_vertex_deg_le_five hne hP (M.simple_faceDeg_ge_three hS hmin)
  · push Not at hmin
    obtain ⟨v, hv⟩ := hmin
    exact ⟨v, by omega⟩

lemma isSimpleMap_deleteEdge {M : CombMap D} (hS : M.IsSimpleMap) (d₀ : D) :
    (M.deleteEdge d₀).IsSimpleMap := by
  refine ⟨fun x h => hS.1 x.1 ((M.deleteEdge_vertOf_eq_iff d₀ x ((M.deleteEdge d₀).α x)).mp h),
    fun x y h1 h2 => Subtype.ext (hS.2 x.1 y.1
      ((M.deleteEdge_vertOf_eq_iff d₀ x y).mp h1)
      ((M.deleteEdge_vertOf_eq_iff d₀ ((M.deleteEdge d₀).α x) ((M.deleteEdge d₀).α y)).mp h2))⟩

/-- Helper: delete a finite `α`-invariant dart set from a simple planar map, preserving
planarity, simplicity, and vertex-orbit equivalence on surviving darts. -/
private lemma deleteEdgeSet_exists :
    ∀ (k : ℕ) {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D)
      (S : Finset D), S.card = k → (∀ d ∈ S, M.α d ∈ S) →
      M.IsPlanarMap → M.IsSimpleMap →
      ∃ M' : CombMap {d : D // d ∉ S},
        M'.IsPlanarMap ∧ M'.IsSimpleMap ∧
        (∀ x y : {d : D // d ∉ S}, M'.vertOf x = M'.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1) ∧
        (∀ x : {d : D // d ∉ S}, (M'.α x).1 = M.α x.1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro D _ _ M S hcard hSα hP hS
    by_cases hemp : S = ∅
    · subst hemp
      let e : D ≃ {d : D // d ∉ (∅ : Finset D)} :=
        { toFun := fun d => ⟨d, Finset.notMem_empty d⟩
          invFun := fun x => x.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let M' : CombMap {d : D // d ∉ (∅ : Finset D)} :=
        { α := e.symm.trans (M.α.trans e)
          σ := e.symm.trans (M.σ.trans e)
          α_invol := fun z => Subtype.ext (M.α_invol z.1)
          α_ne := fun z h => M.α_ne z.1 (congrArg Subtype.val h) }
      have hVeq : ∀ x y : {d : D // d ∉ (∅ : Finset D)},
          M'.vertOf x = M'.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1 := by
        intro x y
        simp only [vertOf, orbitOf_eq_iff]
        exact restrictSub_sameCycle_iff M.σ M'.σ (fun _ => rfl) x y
      have hφeq : M'.φ = e.symm.trans (M.φ.trans e) := by
        ext z
        change (M'.σ⁻¹ (M'.α z)).1 = M.σ⁻¹ (M.α z.1)
        have hinv : (M'.σ⁻¹ (M'.α z)).1 = M.σ⁻¹ (M.α z.1) := by
          apply M.σ.injective
          have := congrArg Subtype.val (show M'.σ (M'.σ⁻¹ (M'.α z)) = M'.α z from by simp)
          simp [M', e]
        exact hinv
      have hVcard : M'.numVertices = M.numVertices := numOrbits_conj_equiv e M.σ
      have hEcard : M'.numEdges = M.numEdges := numOrbits_conj_equiv e M.α
      have hFcard : M'.numFaces = M.numFaces := by
        unfold numFaces; rw [hφeq]; exact numOrbits_conj_equiv e M.φ
      have hCcard : M'.numComps = M.numComps := Fintype.card_congr
        { toFun := Quotient.lift (fun x => M.compOf x.1) fun x y h =>
            M.compOf_eq_iff.mpr (by
              induction h with
              | rel u v huv => rcases huv with rfl | rfl; exact M.compRel_σ u.1; exact M.compRel_α u.1
              | refl u => exact Relation.EqvGen.refl u.1
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          invFun := Quotient.lift (fun d => M'.compOf (e d)) fun x y h =>
            M'.compOf_eq_iff.mpr (by
              induction h with
              | rel u v huv =>
                rcases huv with rfl | rfl
                · exact M'.compRel_σ (e u)
                · exact M'.compRel_α (e u)
              | refl u => exact Relation.EqvGen.refl (e u)
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          left_inv := fun c => by obtain ⟨x, rfl⟩ := M'.compOf_surjective c; rfl
          right_inv := fun c => by obtain ⟨d, rfl⟩ := M.compOf_surjective c; rfl }
      refine ⟨M', ?_, ?_, hVeq, fun _ => rfl⟩
      · rw [IsPlanarMap, eulerChar, hVcard, hEcard, hFcard, hCcard]; exact hP
      · exact ⟨fun x h => hS.1 x.1 ((hVeq x (M'.α x)).mp h),
          fun x y h1 h2 => Subtype.ext (hS.2 x.1 y.1 ((hVeq x y).mp h1)
            ((hVeq (M'.α x) (M'.α y)).mp h2))⟩
    · obtain ⟨d₀, hd₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hd₁ : M.α d₀ ∈ S := hSα d₀ hd₀
      let M1 := M.deleteEdge d₀
      have hP1 : M1.IsPlanarMap := isPlanarMap_deleteEdge hP d₀
      have hS1 : M1.IsSimpleMap := isSimpleMap_deleteEdge hS d₀
      let S1 : Finset {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} := Finset.univ.filter fun x => x.1 ∈ S
      have hS1_lt : S1.card < k := by
        have hinj : (S1.image Subtype.val) ⊆ S.erase d₀ := by
          intro d hd
          rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
          exact Finset.mem_erase.mpr ⟨x.2.1, (Finset.mem_filter.mp hx).2⟩
        calc S1.card = (S1.image Subtype.val).card := (Finset.card_image_of_injective S1 Subtype.val_injective).symm
          _ ≤ (S.erase d₀).card := Finset.card_le_card hinj
          _ < S.card := Finset.card_erase_lt_of_mem hd₀
          _ = k := hcard
      have hS1α : ∀ x ∈ S1, M1.α x ∈ S1 := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSα x.1 (Finset.mem_filter.mp hx).2⟩
      obtain ⟨M2, hP2, hS2, hV2, hα2⟩ := ih S1.card hS1_lt M1 S1 rfl hS1α hP1 hS1
      let e : {x : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} // x ∉ S1} ≃ {d : D // d ∉ S} :=
        { toFun := fun z => ⟨z.1.1, fun h => z.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
          invFun := fun z => ⟨⟨z.1, fun h => z.2 (h ▸ hd₀), fun h => z.2 (h ▸ hd₁)⟩,
            fun h => z.2 (Finset.mem_filter.mp h).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let M' : CombMap {d : D // d ∉ S} :=
        { α := e.symm.trans (M2.α.trans e)
          σ := e.symm.trans (M2.σ.trans e)
          α_invol := fun z => by
            change e (M2.α (e.symm (e (M2.α (e.symm z))))) = z
            simp [M2.α_invol]
          α_ne := fun z h => by
            have := congrArg e.symm h
            simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at this
            exact M2.α_ne (e.symm z) this }
      have hVeq : ∀ x y : {d : D // d ∉ S}, M'.vertOf x = M'.vertOf y ↔ M2.vertOf (e.symm x) = M2.vertOf (e.symm y) := by
        intro x y
        have hpow : ∀ (m : ℕ) (z : {d : D // d ∉ S}),
            (M'.σ ^ m) z = e ((M2.σ ^ m) (e.symm z)) := by
          intro m z; induction m with
          | zero => simp
          | succ m ih =>
            rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
            simp [M']
        simp only [vertOf, orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
        constructor <;> rintro ⟨m, hm⟩
        · refine ⟨m, e.injective ?_⟩; rw [← hpow m x, hm, Equiv.apply_symm_apply]
        · exact ⟨m, by rw [hpow m x, hm, Equiv.apply_symm_apply]⟩
      have hφeq : M'.φ = e.symm.trans (M2.φ.trans e) := by
        ext z
        have hinv : M'.σ⁻¹ = e.symm.trans (M2.σ⁻¹.trans e) := by
          have : M'.σ * (e.symm.trans (M2.σ⁻¹.trans e)) = 1 := by ext w; simp [M']
          exact eq_inv_of_mul_eq_one_right this |>.symm
        change (M'.σ⁻¹ (M'.α z)).1 = (e (M2.σ⁻¹ (M2.α (e.symm z)))).1
        rw [hinv]; simp [M']
      have hVcard : M'.numVertices = M2.numVertices := numOrbits_conj_equiv e M2.σ
      have hEcard : M'.numEdges = M2.numEdges := numOrbits_conj_equiv e M2.α
      have hFcard : M'.numFaces = M2.numFaces := by
        unfold numFaces; rw [hφeq]; exact numOrbits_conj_equiv e M2.φ
      have hCcard : M'.numComps = M2.numComps := Fintype.card_congr
        { toFun := Quotient.lift (fun x => M2.compOf (e.symm x)) fun x y h =>
            M2.compOf_eq_iff.mpr (by
              induction h with
              | rel u v huv =>
                rcases huv with rfl | rfl
                · have : e.symm (M'.σ u) = M2.σ (e.symm u) := by simp [M']
                  rw [this]; exact M2.compRel_σ _
                · have : e.symm (M'.α u) = M2.α (e.symm u) := by simp [M']
                  rw [this]; exact M2.compRel_α _
              | refl u => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          invFun := Quotient.lift (fun x => M'.compOf (e x)) fun x y h =>
            M'.compOf_eq_iff.mpr (by
              induction h with
              | rel u v huv =>
                rcases huv with rfl | rfl
                · have : e (M2.σ u) = M'.σ (e u) := by simp [M']
                  rw [this]; exact M'.compRel_σ _
                · have : e (M2.α u) = M'.α (e u) := by simp [M']
                  rw [this]; exact M'.compRel_α _
              | refl u => exact Relation.EqvGen.refl _
              | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          left_inv := fun c => by obtain ⟨x, rfl⟩ := M'.compOf_surjective c; change M'.compOf (e (e.symm x)) = M'.compOf x; simp
          right_inv := fun c => by obtain ⟨x, rfl⟩ := M2.compOf_surjective c; change M2.compOf (e.symm (e x)) = M2.compOf x; simp }
      refine ⟨M', ?_, ?_, ?_, fun x => congrArg Subtype.val (hα2 (e.symm x))⟩
      · rw [IsPlanarMap, eulerChar, hVcard, hEcard, hFcard, hCcard]; exact hP2
      · constructor
        · intro x h
          have h2 := (hVeq x (M'.α x)).mp h
          have hα' : e.symm (M'.α x) = M2.α (e.symm x) := by simp [M']
          rw [hα'] at h2; exact hS2.1 (e.symm x) h2
        · intro x y h1 h2
          have h1' := (hVeq x y).mp h1
          have h2' := (hVeq (M'.α x) (M'.α y)).mp h2
          have hαx : e.symm (M'.α x) = M2.α (e.symm x) := by simp [M']
          have hαy : e.symm (M'.α y) = M2.α (e.symm y) := by simp [M']
          rw [hαx, hαy] at h2'
          exact e.symm.injective (hS2.2 (e.symm x) (e.symm y) h1' h2')
      · intro x y
        rw [hVeq x y, hV2 (e.symm x) (e.symm y), M.deleteEdge_vertOf_eq_iff d₀]
        rfl

/-- **Planar 6-Colorability Theorem:** every simple planar combinatorial map admits a proper
`6`-coloring of its vertices. -/
theorem planar_six_colorable :
    ∀ {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.IsPlanarMap → M.IsSimpleMap →
      ∃ c : M.Vertex → Fin 6, ∀ d : D, c (M.vertOf d) ≠ c (M.vertOf (M.α d)) := by
  suffices h : ∀ (n : ℕ) {D : Type _} [Fintype D] [DecidableEq D] (M : CombMap D),
      Fintype.card D = n → M.IsPlanarMap → M.IsSimpleMap →
      ∃ c : M.Vertex → Fin 6, ∀ d : D, c (M.vertOf d) ≠ c (M.vertOf (M.α d)) from
    fun {D} _ _ M => h (Fintype.card D) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ M hn hP hS
    by_cases hemp : IsEmpty D
    · exact ⟨fun _ => 0, fun d => hemp.elim d⟩
    · rw [not_isEmpty_iff] at hemp
      obtain ⟨v, hv_deg⟩ := M.simple_planar_exists_vertex_deg_le_five hemp hP hS
      let S : Finset D := Finset.univ.filter fun d => M.vertOf d = v ∨ M.vertOf (M.α d) = v
      have hSα : ∀ d ∈ S, M.α d ∈ S := fun d hd => by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, M.α_invol] at hd ⊢
        exact hd.symm
      have hS_ne : S.Nonempty := by
        obtain ⟨d, rfl⟩ := orbitOf_surjective M.σ v
        exact ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, Or.inl rfl⟩⟩
      obtain ⟨M', hP', hS', hV', hα'⟩ := deleteEdgeSet_exists S.card M S rfl hSα hP hS
      have hlt : Fintype.card {d : D // d ∉ S} < n := by
        obtain ⟨d₀, hd₀⟩ := hS_ne
        have h1 : Fintype.card {d : D // d ∉ S} < Fintype.card D := by
          have hc := Fintype.card_subtype_compl (p := fun d : D => d ∈ S)
          have hle : Fintype.card {d : D // d ∈ S} ≤ Fintype.card D := Fintype.card_subtype_le _
          have hpos : 0 < Fintype.card {d : D // d ∈ S} := Fintype.card_pos_iff.mpr ⟨⟨d₀, hd₀⟩⟩
          omega
        omega
      obtain ⟨c', hc'⟩ := ih _ hlt M' rfl hP' hS'
      -- Forbidden colors for `v`: colors assigned by `c'` to surviving neighbors of `v`.
      let incDarts : Finset D := Finset.univ.filter fun d => M.vertOf d = v
      let f' : Finset (Fin 6) :=
        incDarts.biUnion fun d' =>
          if h : ∃ x : {z : D // z ∉ S}, M.vertOf x.1 = M.vertOf (M.α d') then
            {c' (M'.vertOf h.choose)}
          else ∅
      have hf'_card : f'.card ≤ 5 := by
        calc f'.card ≤ ∑ d' ∈ incDarts,
              (if h : ∃ x : {z : D // z ∉ S}, M.vertOf x.1 = M.vertOf (M.α d') then
                ({c' (M'.vertOf h.choose)} : Finset (Fin 6)) else ∅).card := Finset.card_biUnion_le
          _ ≤ ∑ _d' ∈ incDarts, 1 := Finset.sum_le_sum fun d' _ => by split_ifs <;> simp
          _ = incDarts.card := by simp
          _ = M.vertexDeg v := rfl
          _ ≤ 5 := hv_deg
      have hf_ex : ∃ col : Fin 6, col ∉ f' := by
        by_contra hall; push Not at hall
        have := Finset.card_le_card (s := Finset.univ) (t := f') (fun col _ => hall col)
        simp only [Finset.card_univ, Fintype.card_fin] at this; omega
      obtain ⟨cv', hcv'_not⟩ := hf_ex
      refine ⟨fun u =>
        if u = v then cv'
        else if h : ∃ x : {z : D // z ∉ S}, M.vertOf x.1 = u then c' (M'.vertOf h.choose)
        else cv' + 1, ?_⟩
      intro d
      change (if M.vertOf d = v then cv'
          else if h : ∃ x : {z : D // z ∉ S}, M.vertOf x.1 = M.vertOf d then c' (M'.vertOf h.choose)
          else cv' + 1) ≠
        (if M.vertOf (M.α d) = v then cv'
          else if h : ∃ x : {z : D // z ∉ S}, M.vertOf x.1 = M.vertOf (M.α d) then c' (M'.vertOf h.choose)
          else cv' + 1)
      by_cases h1 : M.vertOf d = v
      · have h2 : M.vertOf (M.α d) ≠ v := fun h => hS.1 d (h1.trans h.symm)
        simp only [h1, ite_true, h2, ite_false]
        split_ifs with hx
        · intro heq; apply hcv'_not
          refine Finset.mem_biUnion.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ d, h1⟩, ?_⟩
          simp [hx, heq]
        · intro heq
          have h01 : (0 : Fin 6) = 1 := add_left_cancel (a := cv') (by simpa only [add_zero] using heq)
          exact absurd h01 (by decide)
      · by_cases h2 : M.vertOf (M.α d) = v
        · simp only [h1, ite_false, h2, ite_true]
          split_ifs with hx
          · intro heq; apply hcv'_not
            have hd_inc : M.α d ∈ incDarts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
            have hx' : ∃ x : {z : D // z ∉ S}, M.vertOf x.1 = M.vertOf (M.α (M.α d)) := by
              simpa [M.α_invol] using hx
            refine Finset.mem_biUnion.mpr ⟨M.α d, hd_inc, ?_⟩
            simp only [hx', ↓reduceDIte, Finset.mem_singleton]
            have hsame := (hV' hx'.choose hx.choose).mpr (by rw [hx'.choose_spec, hx.choose_spec, M.α_invol])
            rw [hsame]; exact heq.symm
          · intro heq
            have h01 : (0 : Fin 6) = 1 := add_left_cancel (a := cv') (by simpa using heq.symm)
            exact absurd h01 (by decide)
        · have hd_surv : d ∉ S := fun h => by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h
            exact h.elim h1 h2
          have hα_surv : M.α d ∉ S := fun h => hd_surv (by simpa [M.α_invol] using hSα (M.α d) h)
          have hx1 : ∃ x : {z : D // z ∉ S}, M.vertOf x.1 = M.vertOf d := ⟨⟨d, hd_surv⟩, rfl⟩
          have hx2 : ∃ x : {z : D // z ∉ S}, M.vertOf x.1 = M.vertOf (M.α d) := ⟨⟨M.α d, hα_surv⟩, rfl⟩
          simp only [h1, h2, ite_false, hx1, hx2, ↓reduceDIte]
          rw [(hV' hx1.choose ⟨d, hd_surv⟩).mpr hx1.choose_spec,
              (hV' hx2.choose ⟨M.α d, hα_surv⟩).mpr hx2.choose_spec]
          have hαeq : (⟨M.α d, hα_surv⟩ : {z : D // z ∉ S}) = M'.α ⟨d, hd_surv⟩ :=
            Subtype.ext (hα' ⟨d, hd_surv⟩).symm
          rw [hαeq]
          exact hc' ⟨d, hd_surv⟩

/-! ## Section 4: Exact `90°`-CW Planar Dual Map (`dualMap`) -/

/-- The exact `90°`-CW dual combinatorial map: same involution `α`, dual vertex rotation
`σ* := φ = σ⁻¹ * α` (so every dart leaves its primal left face and enters its primal right face). -/
def dualMap (M : CombMap D) : CombMap D where
  α := M.α
  σ := M.φ
  α_invol := M.α_invol
  α_ne := M.α_ne

/-- Dual face permutation is the exact `α`-conjugate of `σ`: `φ* = α * σ * α`. -/
theorem dualMap_φ (M : CombMap D) : M.dualMap.φ = M.α * M.σ * M.α := by
  change M.φ⁻¹ * M.α = M.α * M.σ * M.α
  rw [φ, mul_inv_rev, inv_inv, M.α_inv]

/-- `V(M*) = F(M)`. -/
theorem dualMap_numVertices_eq_numFaces (M : CombMap D) :
    M.dualMap.numVertices = M.numFaces := rfl

/-- `F(M*) = V(M)`. -/
theorem dualMap_numFaces_eq_numVertices (M : CombMap D) :
    M.dualMap.numFaces = M.numVertices := by
  unfold numFaces numVertices
  rw [M.dualMap_φ]
  have heq : M.α * M.σ * M.α = M.α * M.σ * M.α⁻¹ := by rw [M.α_inv]
  rw [heq]
  exact numOrbits_conj M.α M.σ

/-- `E(M*) = E(M)`. -/
theorem dualMap_numEdges_eq (M : CombMap D) :
    M.dualMap.numEdges = M.numEdges := rfl

lemma dualMap_compRel_iff (M : CombMap D) (x y : D) :
    M.dualMap.compRel x y ↔ M.compRel x y := by
  constructor
  · intro h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact M.compRel_φ u
      · exact M.compRel_α u
    | refl u => exact Relation.EqvGen.refl u
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · intro h
    induction h with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · have h1 : M.dualMap.compRel u (M.α u) := M.dualMap.compRel_α u
        have h2 : M.dualMap.compRel (M.α u) (M.dualMap.φ (M.α u)) := M.dualMap.compRel_φ (M.α u)
        have h3 : M.dualMap.φ (M.α u) = M.α (M.σ u) := by
          rw [M.dualMap_φ]; simp [Equiv.Perm.mul_apply, M.α_invol]
        rw [h3] at h2
        have h4 : M.dualMap.compRel (M.α (M.σ u)) (M.σ u) := by
          have := M.dualMap.compRel_α (M.α (M.σ u))
          simpa [dualMap, M.α_invol] using this
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 h2) h4
      · exact M.dualMap.compRel_α u
    | refl u => exact Relation.EqvGen.refl u
    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- `C(M*) = C(M)`. -/
theorem dualMap_numComps_eq (M : CombMap D) :
    M.dualMap.numComps = M.numComps := by
  unfold numComps
  refine Fintype.card_congr
    { toFun := Quotient.lift M.compOf fun x y h =>
        M.compOf_eq_iff.mpr ((M.dualMap_compRel_iff x y).mp h)
      invFun := Quotient.lift M.dualMap.compOf fun x y h =>
        M.dualMap.compOf_eq_iff.mpr ((M.dualMap_compRel_iff x y).mpr h)
      left_inv := fun c => Quotient.inductionOn c fun _ => rfl
      right_inv := fun c => Quotient.inductionOn c fun _ => rfl }

/-- Duality preserves Euler characteristic: `χ(M*) = χ(M)`. -/
theorem dualMap_eulerChar_eq (M : CombMap D) :
    M.dualMap.eulerChar = M.eulerChar := by
  simp only [eulerChar, M.dualMap_numVertices_eq_numFaces, M.dualMap_numFaces_eq_numVertices,
    M.dualMap_numEdges_eq]
  ring

/-- Duality preserves orientable genus: `g(M*) = g(M)`. -/
theorem dualMap_genus_eq (M : CombMap D) :
    M.dualMap.genus = M.genus := by
  simp only [genus, M.dualMap_numComps_eq, M.dualMap_eulerChar_eq]

/-- Duality preserves planarity: `M*` is planar iff `M` is planar. -/
theorem dualMap_isPlanar_iff (M : CombMap D) :
    M.dualMap.IsPlanarMap ↔ M.IsPlanarMap := by
  simp only [IsPlanarMap, M.dualMap_eulerChar_eq, M.dualMap_numComps_eq]

/-- **Exact Bidual Isomorphism:** `M.α : D ≃ D` is a canonical combinatorial-map isomorphism from
`M` to `M** = dualMap (dualMap M)`, intertwining `α`, `σ`, and `φ`. -/
theorem dualMap_dualMap_iso (M : CombMap D) :
    (∀ d : D, M.α (M.α d) = M.dualMap.dualMap.α (M.α d)) ∧
    (∀ d : D, M.α (M.σ d) = M.dualMap.dualMap.σ (M.α d)) ∧
    (∀ d : D, M.α (M.φ d) = M.dualMap.dualMap.φ (M.α d)) := by
  refine ⟨fun d => rfl, ?_, ?_⟩
  · intro d
    change M.α (M.σ d) = M.dualMap.φ (M.α d)
    rw [M.dualMap_φ]
    simp [Equiv.Perm.mul_apply, M.α_invol]
  · intro d
    have hdd : M.dualMap.dualMap.φ = M.α * M.dualMap.σ * M.α := by
      rw [M.dualMap.dualMap_φ]; rfl
    rw [hdd]
    change M.α (M.σ⁻¹ (M.α d)) = (M.α * (M.σ⁻¹ * M.α) * M.α) (M.α d)
    simp [Equiv.Perm.mul_apply, M.α_invol]

end CombMap

/-! ## Section 5: Oriented Combinatorial Maps, Exact `90°`-CW Cut–Cycle Duality & Planar Younger -/

/-- An oriented combinatorial map: a `CombMap D` together with an edge orientation `dir : D → Bool`
assigning exactly one forward dart (`dir d = true`) and one reverse dart (`dir (α d) = false`) to
each edge. -/
structure OrientedCombMap (D : Type*) [Fintype D] [DecidableEq D] extends CombMap D where
  /-- Edge orientation (`true` for the forward dart, `false` for the reverse dart). -/
  dir : D → Bool
  /-- Opposite darts carry opposite orientations. -/
  dir_α : ∀ d : D, dir (α d) = !dir d

namespace OrientedCombMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The forward darts (one per edge) of an oriented combinatorial map. -/
abbrev FwdDarts (M : OrientedCombMap D) : Type _ := {d : D // M.dir d = true}

/-- The exact `90°`-CW dual oriented map: same `dir` on `dualMap M`, sending each primal forward
dart `d` from its left face `faceOf d` to its right face `faceOf (α d)`. -/
def dualOrientedMap (M : OrientedCombMap D) : OrientedCombMap D where
  toCombMap := M.toCombMap.dualMap
  dir := M.dir
  dir_α := M.dir_α

/-- Tail vertex of a forward dart `e`. -/
def src (M : OrientedCombMap D) (e : M.FwdDarts) : M.Vertex := M.vertOf e.1

/-- Head vertex of a forward dart `e`. -/
def tgt (M : OrientedCombMap D) (e : M.FwdDarts) : M.Vertex := M.vertOf (M.α e.1)

/-- Dual dicut outgoing arcs `δ*⁺(U)` of a face subset `U`. -/
noncomputable def dualOutDarts (M : OrientedCombMap D) (U : Finset M.Face) : Finset M.FwdDarts :=
  Finset.univ.filter fun e => M.faceOf e.1 ∈ U ∧ M.faceOf (M.α e.1) ∉ U

/-- Dual dicut incoming arcs `δ*⁻(U)` of a face subset `U`. -/
noncomputable def dualInDarts (M : OrientedCombMap D) (U : Finset M.Face) : Finset M.FwdDarts :=
  Finset.univ.filter fun e => M.faceOf e.1 ∉ U ∧ M.faceOf (M.α e.1) ∈ U

/-- Proper nonempty dual dicut shore `U ⊆ F(M)` with `δ*⁻(U) = ∅`. -/
def IsDualDicutShore (M : OrientedCombMap D) (U : Finset M.Face) : Prop :=
  U.Nonempty ∧ U ≠ Finset.univ ∧ M.dualInDarts U = ∅

/-- Dual dijoin: edge subset meeting every dual dicut. -/
def IsDualDijoin (M : OrientedCombMap D) (J : Finset M.FwdDarts) : Prop :=
  ∀ U : Finset M.Face, M.IsDualDicutShore U → (J ∩ M.dualOutDarts U).Nonempty

/-- Out-degree of vertex `v` in an edge subset `C`. -/
noncomputable def outDegC (M : OrientedCombMap D) (C : Finset M.FwdDarts) (v : M.Vertex) : ℕ :=
  (C.filter fun e => M.src e = v).card

/-- In-degree of vertex `v` in an edge subset `C`. -/
noncomputable def inDegC (M : OrientedCombMap D) (C : Finset M.FwdDarts) (v : M.Vertex) : ℕ :=
  (C.filter fun e => M.tgt e = v).card

/-- A nonempty primal directed circulation (Eulerian directed subgraph). -/
def IsDicycle (M : OrientedCombMap D) (C : Finset M.FwdDarts) : Prop :=
  C.Nonempty ∧ ∀ v : M.Vertex, M.outDegC C v = M.inDegC C v

/-- A simple primal directed cycle: inclusion-minimal nonempty directed circulation. -/
def IsSimpleDicycle (M : OrientedCombMap D) (C : Finset M.FwdDarts) : Prop :=
  M.IsDicycle C ∧
  (∀ v : M.Vertex, M.outDegC C v ≤ 1) ∧
  (∀ C' : Finset M.FwdDarts, C' ⊆ C → M.IsDicycle C' → C' = C)

/-- Feedback arc set: hits every simple directed cycle of `M`. -/
def IsFeedbackArcSet (M : OrientedCombMap D) (F : Finset M.FwdDarts) : Prop :=
  ∀ C : Finset M.FwdDarts, M.IsSimpleDicycle C → (F ∩ C).Nonempty

/-- Inclusion-minimal dual dicut predicate. -/
def IsMinDualDicut (M : OrientedCombMap D) (C : Finset M.FwdDarts) : Prop :=
  (∃ U : Finset M.Face, M.IsDualDicutShore U ∧ M.dualOutDarts U = C) ∧
  ∀ U' : Finset M.Face, M.IsDualDicutShore U' → M.dualOutDarts U' ⊆ C → M.dualOutDarts U' = C

/-- Non-bridge forward darts (non-loop arcs of `dualOrientedMap M`). -/
abbrev NonBridgeDarts (M : OrientedCombMap D) : Type _ :=
  {e : M.FwdDarts // M.faceOf e.1 ≠ M.faceOf (M.α e.1)}

/-- Canonical loopless dual `MultiDigraph` bridging directly to `DATG.Core.LucchesiYounger`. -/
def dualMultiDigraph (M : OrientedCombMap D) :
    MultiDigraph M.Face M.NonBridgeDarts where
  src e := M.faceOf e.1.1
  tgt e := M.faceOf (M.α e.1.1)
  loopless e h := e.2 h

lemma card_fwdDarts_eq_numEdges (M : OrientedCombMap D) :
    Fintype.card M.FwdDarts = M.numEdges := by
  let f : M.FwdDarts → M.Edge := fun e => M.edgeOf e.1
  have hbij : Function.Bijective f := by
    constructor
    · intro e₁ e₂ h
      have hsc : M.α.SameCycle e₁.1 e₂.1 := orbitOf_eq_iff.mp h
      obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.α e₁.1 e₂.1).mp hsc
      have hor : e₂.1 = e₁.1 ∨ e₂.1 = M.α e₁.1 := by
        rw [← hn]
        have hall : ∀ m : ℕ, (M.α ^ m) e₁.1 = e₁.1 ∨ (M.α ^ m) e₁.1 = M.α e₁.1 := fun m => by
          induction m with
          | zero => left; simp
          | succ m ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            rcases ih with h' | h'
            · right; rw [h']
            · left; rw [h', M.α_invol]
        exact hall n
      rcases hor with heq | heq
      · exact Subtype.ext heq.symm
      · exfalso
        have := M.dir_α e₁.1
        rw [← heq, e₂.2, e₁.2] at this
        simp at this
    · intro q
      obtain ⟨d, rfl⟩ := orbitOf_surjective M.α q
      cases hd : M.dir d
      · refine ⟨⟨M.α d, by rw [M.dir_α, hd]; rfl⟩, ?_⟩
        exact orbitOf_apply M.α d
      · exact ⟨⟨d, hd⟩, rfl⟩
  exact Fintype.card_congr (Equiv.ofBijective f hbij)

/-- **Dual Dicut Nonemptiness on Connected Maps:** every dual dicut shore of a connected oriented
map has nonempty `dualOutDarts`. -/
lemma dualOutDarts_nonempty {M : OrientedCombMap D} (hconn : M.numComps = 1)
    {U : Finset M.Face} (hU : M.IsDualDicutShore U) :
    (M.dualOutDarts U).Nonempty := by
  obtain ⟨f₁, hf₁⟩ := hU.1
  obtain ⟨f₂, hf₂⟩ := exists_not_mem_of_ne_univ hU.2.1
  obtain ⟨d₁, hd₁⟩ := orbitOf_surjective M.φ f₁
  obtain ⟨d₂, hd₂⟩ := orbitOf_surjective M.φ f₂
  have hcomp : M.compRel d₁ d₂ := by
    have : Subsingleton M.Comp := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hconn)
    exact M.compOf_eq_iff.mp (Subsingleton.elim (M.compOf d₁) (M.compOf d₂))
  have hdual_rel : M.dualMap.compRel d₁ d₂ := (M.dualMap_compRel_iff d₁ d₂).mpr hcomp
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hα_in : ∀ d : D, M.faceOf d ∈ U ↔ M.faceOf (M.α d) ∈ U := by
    intro d
    cases hd : M.dir d
    · have hf : M.dir (M.α d) = true := by rw [M.dir_α, hd]; rfl
      have hno_out : (⟨M.α d, hf⟩ : M.FwdDarts) ∉ M.dualOutDarts U := by rw [hemp]; simp
      have hno_in : (⟨M.α d, hf⟩ : M.FwdDarts) ∉ M.dualInDarts U := by rw [hU.2.2]; simp
      simp only [dualOutDarts, dualInDarts, Finset.mem_filter, Finset.mem_univ, true_and,
        M.α_invol] at hno_out hno_in
      tauto
    · have hno_out : (⟨d, hd⟩ : M.FwdDarts) ∉ M.dualOutDarts U := by rw [hemp]; simp
      have hno_in : (⟨d, hd⟩ : M.FwdDarts) ∉ M.dualInDarts U := by rw [hU.2.2]; simp
      simp only [dualOutDarts, dualInDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hno_out hno_in
      tauto
  have hinv : M.faceOf d₁ ∈ U ↔ M.faceOf d₂ ∈ U :=
    CombMap.compRel_invariant (M := M.dualMap) (P := fun d => M.faceOf d ∈ U)
      (fun d => by change M.faceOf d ∈ U ↔ M.faceOf (M.φ d) ∈ U; rw [M.faceOf_φ d]) hα_in hdual_rel
  have : f₂ ∈ U := by
    rw [← hd₂]; exact hinv.mp (show orbitOf M.φ d₁ ∈ U by rw [hd₁]; exact hf₁)
  exact hf₂ this

/-- **Dual Dicut → Primal Directed Circulation (Universal, All Genera!):**
For every dual dicut shore `U` on a connected oriented map `M`, `dualOutDarts M U` is a nonempty
primal directed circulation (`outDeg = inDeg` at every vertex). -/
theorem dual_dicut_is_dicycle {M : OrientedCombMap D} (hconn : M.numComps = 1)
    {U : Finset M.Face} (hU : M.IsDualDicutShore U) :
    M.IsDicycle (M.dualOutDarts U) := by
  refine ⟨M.dualOutDarts_nonempty hconn hU, fun v => ?_⟩
  let S : Finset D := Finset.univ.filter fun d => M.vertOf d = v
  let χ : D → ℤ := fun d => if M.faceOf d ∈ U then 1 else 0
  have hσ_mem : ∀ d ∈ S, M.σ d ∈ S := fun d hd => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    rw [M.vertOf_σ, hd]
  have htele : ∑ d ∈ S, (χ (M.σ d) - χ (M.α (M.σ d))) = 0 := by
    have hbij : ∑ d ∈ S, χ (M.σ d) = ∑ d ∈ S, χ d :=
      Finset.sum_bij (fun d _ => M.σ d) hσ_mem (fun _ _ _ _ h => M.σ.injective h)
        (fun d hd => ⟨M.σ⁻¹ d, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
          have hinv : M.σ (M.σ⁻¹ d) = d := by simp
          have := M.vertOf_σ (M.σ⁻¹ d)
          rw [hinv] at this
          rw [← this, hd], by simp⟩)
        (fun _ _ => rfl)
    rw [Finset.sum_sub_distrib]
    have hασ : ∑ d ∈ S, χ (M.α (M.σ d)) = ∑ d ∈ S, χ d :=
      Finset.sum_congr rfl fun d _ => by simp only [χ, M.faceOf_α_σ]
    rw [hbij, hασ, sub_self]
  have hrew : ∑ d ∈ S, (χ (M.σ d) - χ (M.α (M.σ d))) = ∑ e ∈ S, (χ e - χ (M.α e)) :=
    Finset.sum_bij (fun d _ => M.σ d) hσ_mem (fun _ _ _ _ h => M.σ.injective h)
      (fun e he => ⟨M.σ⁻¹ e, by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
        have hinv : M.σ (M.σ⁻¹ e) = e := by simp
        have := M.vertOf_σ (M.σ⁻¹ e)
        rw [hinv] at this
        rw [← this, he], by simp⟩)
      (fun _ _ => rfl)
  rw [hrew] at htele
  -- Split `S` into forward darts (`dir = true`) and reverse darts (`dir = false`).
  have hval : ∑ e ∈ S, (χ e - χ (M.α e)) =
      (M.outDegC (M.dualOutDarts U) v : ℤ) - (M.inDegC (M.dualOutDarts U) v : ℤ) := by
    have hterm : ∀ e : D, χ e - χ (M.α e) =
        (if M.dir e = true ∧ M.faceOf e ∈ U ∧ M.faceOf (M.α e) ∉ U then (1 : ℤ) else 0) -
        (if M.dir (M.α e) = true ∧ M.faceOf (M.α e) ∈ U ∧ M.faceOf e ∉ U then (1 : ℤ) else 0) := by
      intro e
      cases hd : M.dir e
      · have hαd : M.dir (M.α e) = true := by rw [M.dir_α, hd]; rfl
        have hno_in : (⟨M.α e, hαd⟩ : M.FwdDarts) ∉ M.dualInDarts U := by rw [hU.2.2]; simp
        simp only [dualInDarts, Finset.mem_filter, Finset.mem_univ, true_and, M.α_invol] at hno_in
        by_cases h1 : M.faceOf e ∈ U <;> by_cases h2 : M.faceOf (M.α e) ∈ U <;>
          simp_all [χ]
      · have hαd : M.dir (M.α e) = false := by rw [M.dir_α, hd]; rfl
        have hno_in : (⟨e, hd⟩ : M.FwdDarts) ∉ M.dualInDarts U := by rw [hU.2.2]; simp
        simp only [dualInDarts, Finset.mem_filter, Finset.mem_univ, true_and] at hno_in
        by_cases h1 : M.faceOf e ∈ U <;> by_cases h2 : M.faceOf (M.α e) ∈ U <;>
          simp_all [χ]
    rw [Finset.sum_congr rfl fun e _ => hterm e, Finset.sum_sub_distrib]
    congr 1
    · have h1 : (∑ e ∈ S, if M.dir e = true ∧ M.faceOf e ∈ U ∧ M.faceOf (M.α e) ∉ U then (1 : ℤ) else 0) =
          ((S.filter fun e => M.dir e = true ∧ M.faceOf e ∈ U ∧ M.faceOf (M.α e) ∉ U).card : ℤ) := by
        simp [Finset.sum_boole]
      rw [h1]; congr 1
      refine Finset.card_bij (fun e he => (⟨e, (Finset.mem_filter.mp he).2.1⟩ : M.FwdDarts))
        (fun e he => ?_) (fun _ _ _ _ h => congrArg Subtype.val h) (fun e he => ?_)
      · rcases Finset.mem_filter.mp he with ⟨heS, _, hU1, hU2⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU1, hU2⟩,
          (Finset.mem_filter.mp heS).2⟩
      · rcases Finset.mem_filter.mp he with ⟨heO, heV⟩
        rcases Finset.mem_filter.mp heO with ⟨_, hU1, hU2⟩
        exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heV⟩,
          e.2, hU1, hU2⟩, Subtype.ext rfl⟩
    · have h1 : (∑ e ∈ S, if M.dir (M.α e) = true ∧ M.faceOf (M.α e) ∈ U ∧ M.faceOf e ∉ U then (1 : ℤ) else 0) =
          ((S.filter fun e => M.dir (M.α e) = true ∧ M.faceOf (M.α e) ∈ U ∧ M.faceOf e ∉ U).card : ℤ) := by
        simp [Finset.sum_boole]
      rw [h1]; congr 1
      refine Finset.card_bij (fun e he => (⟨M.α e, (Finset.mem_filter.mp he).2.1⟩ : M.FwdDarts))
        (fun e he => ?_) (fun _ _ _ _ h => M.α.injective (congrArg Subtype.val h)) (fun e he => ?_)
      · rcases Finset.mem_filter.mp he with ⟨heS, _, hU1, hU2⟩
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU1, by simpa [M.α_invol] using hU2⟩, ?_⟩
        simpa [tgt, M.α_invol] using (Finset.mem_filter.mp heS).2
      · rcases Finset.mem_filter.mp he with ⟨heO, heV⟩
        rcases Finset.mem_filter.mp heO with ⟨_, hU1, hU2⟩
        refine ⟨M.α e.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heV⟩,
          ?_, ?_, hU2⟩, Subtype.ext (M.α_invol e.1)⟩
        · simpa [M.α_invol] using e.2
        · simpa [M.α_invol] using hU1
  omega

/-- Every nonempty directed circulation `C` contains a simple directed cycle `C' ⊆ C`. -/
theorem exists_simple_dicycle_subset (M : OrientedCombMap D)
    {C : Finset M.FwdDarts} (hC : M.IsDicycle C) :
    ∃ C' : Finset M.FwdDarts, C' ⊆ C ∧ M.IsSimpleDicycle C' := by
  let Good : Finset (Finset M.FwdDarts) := C.powerset.filter M.IsDicycle
  have hCmem : C ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl C), hC⟩
  obtain ⟨C', hC'mem, hC'min⟩ := Good.exists_min_image Finset.card ⟨C, hCmem⟩
  rcases Finset.mem_filter.mp hC'mem with ⟨hC'pow, hC'dc⟩
  have hC'sub : C' ⊆ C := Finset.mem_powerset.mp hC'pow
  have hmin : ∀ C'' : Finset M.FwdDarts, C'' ⊆ C' → M.IsDicycle C'' → C'' = C' := by
    intro C'' hsub hdc
    have hmem : C'' ∈ Good := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub.trans hC'sub), hdc⟩
    exact Finset.eq_of_subset_of_card_le hsub (hC'min C'' hmem)
  -- Walk forward along `C'` from an arbitrary arc until repeating a vertex to extract a simple
  -- cycle `C'' ⊆ C'` with `outDegC ≤ 1` at every vertex!
  have hdeg_le1 : ∀ v : M.Vertex, M.outDegC C' v ≤ 1 := by
    obtain ⟨e₀, he₀⟩ := hC'dc.1
    have hnext : ∀ v : M.Vertex, (∃ e ∈ C', M.tgt e = v) → ∃ e ∈ C', M.src e = v := by
      rintro v ⟨e, he, ht⟩
      have hin : 0 < M.inDegC C' v := Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, ht⟩⟩
      have hout : 0 < M.outDegC C' v := by rw [hC'dc.2 v]; exact hin
      obtain ⟨e', he'⟩ := Finset.card_pos.mp hout
      exact ⟨e', (Finset.mem_filter.mp he').1, (Finset.mem_filter.mp he').2⟩
    let step : M.Vertex → M.FwdDarts := fun v =>
      if h : ∃ e ∈ C', M.src e = v then h.choose else e₀
    have hstep_spec : ∀ v : M.Vertex, (∃ e ∈ C', M.src e = v) →
        step v ∈ C' ∧ M.src (step v) = v := fun v h => by
      simp only [step, h, ↓reduceDIte]; exact h.choose_spec
    let seq : ℕ → M.FwdDarts := fun k =>
      Nat.rec e₀ (fun _ prev => step (M.tgt prev)) k
    have hseq_mem : ∀ k : ℕ, seq k ∈ C' := by
      intro k; induction k with
      | zero => exact he₀
      | succ k ih => exact (hstep_spec _ (hnext _ ⟨seq k, ih, rfl⟩)).1
    have hseq_chain : ∀ k : ℕ, M.src (seq (k + 1)) = M.tgt (seq k) := fun k =>
      (hstep_spec _ (hnext _ ⟨seq k, hseq_mem k, rfl⟩)).2
    have hrep : ∃ i j : ℕ, i < j ∧ M.src (seq i) = M.src (seq j) := by
      obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k => M.src (seq k))
      by_cases hlt : i < j
      · exact ⟨i, j, hlt, heq⟩
      · exact ⟨j, i, by omega, heq.symm⟩
    -- Take a pair `(i, j)` with minimal `j` so `src (seq k)` are pairwise distinct on `[i, j)`.
    have hj_ex : ∃ j : ℕ, ∃ i < j, M.src (seq i) = M.src (seq j) := by
      obtain ⟨i, j, hlt, heq⟩ := hrep; exact ⟨j, i, hlt, heq⟩
    let j₀ := Nat.find hj_ex
    obtain ⟨i₀, hi₀_lt, hi₀_eq⟩ := Nat.find_spec hj_ex
    have hnodup : ∀ a b : ℕ, i₀ ≤ a → a < j₀ → i₀ ≤ b → b < j₀ →
        M.src (seq a) = M.src (seq b) → a = b := by
      intro a b ha1 ha2 hb1 hb2 hab
      by_contra hne
      by_cases hlt : a < b
      · exact Nat.find_min hj_ex hb2 ⟨a, hlt, hab⟩
      · exact Nat.find_min hj_ex ha2 ⟨b, by omega, hab.symm⟩
    let idxs : Finset ℕ := Finset.Ico i₀ j₀
    let C'' : Finset M.FwdDarts := idxs.image seq
    have hC''_sub : C'' ⊆ C' := by
      intro e he; rcases Finset.mem_image.mp he with ⟨k, _, rfl⟩; exact hseq_mem k
    have hC''_ne : C''.Nonempty := ⟨seq i₀, Finset.mem_image.mpr ⟨i₀, Finset.mem_Ico.mpr ⟨le_rfl, hi₀_lt⟩, rfl⟩⟩
    have hsrc_inj : Set.InjOn (fun k => M.src (seq k)) (idxs : Set ℕ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
      exact hnodup a b ha.1 ha.2 hb.1 hb.2 hab
    have hseq_inj : Set.InjOn seq (idxs : Set ℕ) := fun a ha b hb hab =>
      hsrc_inj ha hb (congrArg M.src hab)
    have hcard_out : ∀ v : M.Vertex,
        M.outDegC C'' v = if ∃ k ∈ idxs, M.src (seq k) = v then 1 else 0 := by
      intro v
      by_cases hex : ∃ k ∈ idxs, M.src (seq k) = v
      · obtain ⟨k₀, hk₀, hvk₀⟩ := hex
        have hset : C''.filter (fun e => M.src e = v) = {seq k₀} := by
          ext e
          simp only [C'', Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨k, hk, rfl⟩, hvk⟩
            rw [hsrc_inj hk hk₀ (hvk.trans hvk₀.symm)]
          · rintro rfl; exact ⟨⟨k₀, hk₀, rfl⟩, hvk₀⟩
        rw [outDegC, hset, Finset.card_singleton, ite_eq_left ⟨k₀, hk₀, hvk₀⟩]
      · have hset : C''.filter (fun e => M.src e = v) = ∅ := by
          ext e; simp only [C'', Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false]
          rintro ⟨⟨k, hk, rfl⟩, hvk⟩; exact hex ⟨k, hk, hvk⟩
        rw [outDegC, hset, Finset.card_empty, ite_eq_right hex]
    have htgt_iff : ∀ v : M.Vertex,
        (∃ k ∈ idxs, M.tgt (seq k) = v) ↔ (∃ k ∈ idxs, M.src (seq k) = v) := by
      intro v
      constructor
      · rintro ⟨k, hk, rfl⟩
        rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
        by_cases hlast : k + 1 = j₀
        · refine ⟨i₀, Finset.mem_Ico.mpr ⟨le_rfl, hi₀_lt⟩, ?_⟩
          have h1 : M.src (seq (k + 1)) = M.tgt (seq k) := hseq_chain k
          rw [hlast] at h1
          exact hi₀_eq.trans h1
        · exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hseq_chain k⟩
      · rintro ⟨k, hk, rfl⟩
        rcases Finset.mem_Ico.mp hk with ⟨hk1, hk2⟩
        by_cases hfirst : k = i₀
        · refine ⟨j₀ - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          have h1 : M.src (seq j₀) = M.tgt (seq (j₀ - 1)) := by
            have := hseq_chain (j₀ - 1); rwa [Nat.sub_add_cancel (by omega : 1 ≤ j₀)] at this
          rw [hfirst]; exact h1.symm.trans hi₀_eq.symm
        · refine ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩
          have h1 := hseq_chain (k - 1)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h1
          exact h1.symm
    have htgt_inj : Set.InjOn (fun k => M.tgt (seq k)) (idxs : Set ℕ) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_Ico] at ha hb
      have hsucc : ∀ k : ℕ, i₀ ≤ k → k < j₀ →
          ∃ k' ∈ idxs, M.src (seq k') = M.tgt (seq k) ∧ (k' = k + 1 ∨ (k + 1 = j₀ ∧ k' = i₀)) := by
        intro k hk1 hk2
        by_cases hlast : k + 1 = j₀
        · have h1 : M.src (seq (k + 1)) = M.tgt (seq k) := hseq_chain k
          rw [hlast] at h1
          exact ⟨i₀, Finset.mem_Ico.mpr ⟨le_rfl, hi₀_lt⟩, hi₀_eq.trans h1, Or.inr ⟨hlast, rfl⟩⟩
        · exact ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hseq_chain k, Or.inl rfl⟩
      obtain ⟨a', ha', hsa', hca⟩ := hsucc a ha.1 ha.2
      obtain ⟨b', hb', hsb', hcb⟩ := hsucc b hb.1 hb.2
      have hab' : a' = b' := hsrc_inj ha' hb' (hsa'.trans (hab.trans hsb'.symm))
      rcases hca with rfl | ⟨h1, rfl⟩ <;> rcases hcb with rfl | ⟨h2, rfl⟩ <;> omega
    have hcard_in : ∀ v : M.Vertex,
        M.inDegC C'' v = if ∃ k ∈ idxs, M.src (seq k) = v then 1 else 0 := by
      intro v
      by_cases hex : ∃ k ∈ idxs, M.tgt (seq k) = v
      · obtain ⟨k₀, hk₀, hvk₀⟩ := hex
        have hset : C''.filter (fun e => M.tgt e = v) = {seq k₀} := by
          ext e
          simp only [C'', Finset.mem_filter, Finset.mem_image, Finset.mem_singleton]
          constructor
          · rintro ⟨⟨k, hk, rfl⟩, hvk⟩
            rw [htgt_inj hk hk₀ (hvk.trans hvk₀.symm)]
          · rintro rfl; exact ⟨⟨k₀, hk₀, rfl⟩, hvk₀⟩
        rw [inDegC, hset, Finset.card_singleton, ite_eq_left ((htgt_iff v).mp ⟨k₀, hk₀, hvk₀⟩)]
      · have hset : C''.filter (fun e => M.tgt e = v) = ∅ := by
          ext e; simp only [C'', Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false]
          rintro ⟨⟨k, hk, rfl⟩, hvk⟩; exact hex ⟨k, hk, hvk⟩
        rw [inDegC, hset, Finset.card_empty, ite_eq_right (mt (htgt_iff v).mpr hex)]
    have hC''_dc : M.IsDicycle C'' := ⟨hC''_ne, fun v => by rw [hcard_out v, hcard_in v]⟩
    have hC''_eq : C'' = C' := hmin C'' hC''_sub hC''_dc
    intro v; rw [← hC''_eq, hcard_out v]; split_ifs <;> omega
  exact ⟨C', hC'sub, hC'dc, hdeg_le1, hmin⟩

/-- Delete the edge `{d₀, α d₀}` from an `OrientedCombMap`. -/
def deleteEdge (M : OrientedCombMap D) (d₀ : D) :
    OrientedCombMap {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} where
  toCombMap := M.toCombMap.deleteEdge d₀
  dir x := M.dir x.1
  dir_α x := M.dir_α x.1

/-- **Exact Genus-0 Primal Simple Directed Cycle → Dual Dicut Theorem:**
In EVERY connected planar oriented combinatorial map `M`, every simple primal directed cycle `C`
is identically equal to a dual dicut `dualOutDarts M U` for some proper nonempty dual dicut shore
`U ⊆ F(M)`. -/
theorem exists_dual_dicut_of_simple_dicycle :
    ∀ {D : Type*} [Fintype D] [DecidableEq D] (M : OrientedCombMap D),
      M.numComps = 1 → M.IsPlanarMap →
      ∀ {C : Finset M.FwdDarts}, M.IsSimpleDicycle C →
        ∃ U : Finset M.Face, M.IsDualDicutShore U ∧ M.dualOutDarts U = C := by
  suffices h : ∀ (n : ℕ) {D : Type _} [Fintype D] [DecidableEq D] (M : OrientedCombMap D),
      Fintype.card D = n → M.numComps = 1 → M.IsPlanarMap →
      ∀ {C : Finset M.FwdDarts}, M.IsSimpleDicycle C →
        ∃ U : Finset M.Face, M.IsDualDicutShore U ∧ M.dualOutDarts U = C from
    fun {D} _ _ M => h (Fintype.card D) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ M hn hconn hP C hC
    by_cases hfull : C = Finset.univ
    · -- **Base case:** every edge belongs to `C`, so every vertex has exact degree `2`
      -- (one outgoing dart and one incoming dart). Hence `M.dir` is `M.φ`-invariant!
      have hdeg2 : ∀ d : D, M.σ d ≠ d ∧ M.dir (M.σ d) = !M.dir d := by
        intro d
        let v := M.vertOf d
        have hout_le : M.outDegC Finset.univ v ≤ 1 := hfull ▸ hC.2.1 v
        have hin_le : M.inDegC Finset.univ v ≤ 1 := by
          have heq : M.outDegC Finset.univ v = M.inDegC Finset.univ v := hfull ▸ hC.1.2 v
          omega
        have hpart_out : (Finset.univ.filter fun x : D => M.vertOf x = v ∧ M.dir x = true).card ≤ 1 := by
          calc _ = M.outDegC Finset.univ v :=
                Finset.card_bij (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2.2⟩ : M.FwdDarts))
                  (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)
                  (fun _ _ _ _ h => congrArg Subtype.val h)
                  (fun e he => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2, e.2⟩,
                    Subtype.ext rfl⟩)
            _ ≤ 1 := hout_le
        have hpart_in : (Finset.univ.filter fun x : D => M.vertOf x = v ∧ M.dir x = false).card ≤ 1 := by
          calc _ = M.inDegC Finset.univ v :=
                Finset.card_bij (fun x hx => (⟨M.α x, by rw [M.dir_α, (Finset.mem_filter.mp hx).2.2]; rfl⟩ : M.FwdDarts))
                  (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simpa [tgt, M.α_invol] using (Finset.mem_filter.mp hx).2.1⟩)
                  (fun _ _ _ _ h => M.α.injective (congrArg Subtype.val h))
                  (fun e he => ⟨M.α e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                    (Finset.mem_filter.mp he).2, by rw [M.dir_α, e.2]; rfl⟩, Subtype.ext (M.α_invol e.1)⟩)
            _ ≤ 1 := hin_le
        have hpos_out : 1 ≤ (Finset.univ.filter fun x : D => M.vertOf x = v ∧ M.dir x = true).card := by
          have : (Finset.univ.filter fun x : D => M.vertOf x = v ∧ M.dir x = true).card =
              (Finset.univ.filter fun x : D => M.vertOf x = v ∧ M.dir x = false).card := by
            have heq := hfull ▸ hC.1.2 v
            have h1 : (Finset.univ.filter fun x : D => M.vertOf x = v ∧ M.dir x = true).card =
                M.outDegC Finset.univ v := Finset.card_bij
              (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2.2⟩ : M.FwdDarts))
              (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)
              (fun _ _ _ _ h => congrArg Subtype.val h)
              (fun e he => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2, e.2⟩,
                Subtype.ext rfl⟩)
            have h2 : (Finset.univ.filter fun x : D => M.vertOf x = v ∧ M.dir x = false).card =
                M.inDegC Finset.univ v := Finset.card_bij
              (fun x hx => (⟨M.α x, by rw [M.dir_α, (Finset.mem_filter.mp hx).2.2]; rfl⟩ : M.FwdDarts))
              (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                simpa [tgt, M.α_invol] using (Finset.mem_filter.mp hx).2.1⟩)
              (fun _ _ _ _ h => M.α.injective (congrArg Subtype.val h))
              (fun e he => ⟨M.α e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                (Finset.mem_filter.mp he).2, by rw [M.dir_α, e.2]; rfl⟩, Subtype.ext (M.α_invol e.1)⟩)
            omega
          cases hd : M.dir d
          · have : 0 < (Finset.univ.filter fun x : D => M.vertOf x = v ∧ M.dir x = false).card :=
              Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hd⟩⟩
            omega
          · exact Finset.card_pos.mpr ⟨d, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hd⟩⟩
        have hpos_in : 1 ≤ (Finset.univ.filter fun x : D => M.vertOf x = v ∧ M.dir x = false).card := by
          have := hfull ▸ hC.1.2 v
          have h1 : (Finset.univ.filter fun x : D => M.vertOf x = v ∧ M.dir x = true).card =
              M.outDegC Finset.univ v := Finset.card_bij
            (fun x hx => (⟨x, (Finset.mem_filter.mp hx).2.2⟩ : M.FwdDarts))
            (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.1⟩)
            (fun _ _ _ _ h => congrArg Subtype.val h)
            (fun e he => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).2, e.2⟩,
              Subtype.ext rfl⟩)
          have h2 : (Finset.univ.filter fun x : D => M.vertOf x = v ∧ M.dir x = false).card =
              M.inDegC Finset.univ v := Finset.card_bij
            (fun x hx => (⟨M.α x, by rw [M.dir_α, (Finset.mem_filter.mp hx).2.2]; rfl⟩ : M.FwdDarts))
            (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              simpa [tgt, M.α_invol] using (Finset.mem_filter.mp hx).2.1⟩)
            (fun _ _ _ _ h => M.α.injective (congrArg Subtype.val h))
            (fun e he => ⟨M.α e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp he).2, by rw [M.dir_α, e.2]; rfl⟩, Subtype.ext (M.α_invol e.1)⟩)
          omega
        have huniq_same : ∀ x y : D, M.vertOf x = v → M.vertOf y = v → M.dir x = M.dir y → x = y := by
          intro x y hx hy hd
          cases hx_d : M.dir x
          · have hy_d : M.dir y = false := hd.symm.trans hx_d
            have hle := Finset.card_le_one.mp hpart_in
            exact hle x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hx_d⟩)
              y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hy_d⟩)
          · have hy_d : M.dir y = true := hd.symm.trans hx_d
            have hle := Finset.card_le_one.mp hpart_out
            exact hle x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hx_d⟩)
              y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy, hy_d⟩)
        have hne_fix : M.σ d ≠ d := by
          intro hfix
          -- If `σ d = d`, the whole `σ`-orbit of `d` is `{d}`, contradicting both parts nonempty!
          have hsub : ∀ x : D, M.vertOf x = v → x = d := by
            intro x hx
            have hsc : M.σ.SameCycle d x := (orbitOf_eq_iff.mp hx).symm
            obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow M.σ d x).mp hsc
            have hpow : ∀ m : ℕ, (M.σ ^ m) d = d := fun m => by
              induction m with
              | zero => simp
              | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hfix]
            exact hk.symm.trans (hpow k)
          obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos_out)
          obtain ⟨b, hb⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one hpos_in)
          rcases Finset.mem_filter.mp ha with ⟨_, hav, had⟩
          rcases Finset.mem_filter.mp hb with ⟨_, hbv, hbd⟩
          have : a = b := (hsub a hav).trans (hsub b hbv).symm
          rw [this, hbd] at had; simp at had
        refine ⟨hne_fix, ?_⟩
        by_contra hsame
        have heq_dir : M.dir (M.σ d) = M.dir d := by
          cases h1 : M.dir (M.σ d) <;> cases h2 : M.dir d <;> simp_all
        exact hne_fix (huniq_same (M.σ d) d (M.vertOf_σ d) rfl heq_dir)
      have hdir_σ_inv : ∀ d : D, M.dir (M.σ⁻¹ d) = !M.dir d := fun d => by
        have h := (hdeg2 (M.σ⁻¹ d)).2
        simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h
        cases h1 : M.dir (M.σ⁻¹ d) <;> cases h2 : M.dir d <;> simp_all
      have hdir_φ : ∀ d : D, M.dir (M.φ d) = M.dir d := fun d => by
        rw [CombMap.φ_apply, hdir_σ_inv, M.dir_α]; cases M.dir d <;> rfl
      have hdir_same : ∀ x y : D, M.φ.SameCycle x y → M.dir x = M.dir y := by
        intro x y h
        obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow M.φ x y).mp h
        have hpow : ∀ r : ℕ, M.dir ((M.φ ^ r) x) = M.dir x := fun r => by
          induction r with
          | zero => simp
          | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply, hdir_φ, ih]
        rw [← hk, hpow k]
      let U : Finset M.Face := Finset.univ.filter fun f =>
        ∃ d : D, M.faceOf d = f ∧ M.dir d = true
      have hmemU : ∀ d : D, M.faceOf d ∈ U ↔ M.dir d = true := fun d => by
        simp only [U, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨d', hd', ht⟩
          rw [← hdir_same d' d (orbitOf_eq_iff.mp hd')]; exact ht
        · intro ht; exact ⟨d, rfl, ht⟩
      obtain ⟨e₀, _⟩ := hC.1.1
      refine ⟨U, ⟨⟨M.faceOf e₀.1, (hmemU e₀.1).mpr e₀.2⟩, ?_, ?_⟩, ?_⟩
      · intro hu
        have h1 : M.faceOf (M.α e₀.1) ∈ U := hu ▸ Finset.mem_univ _
        rw [hmemU, M.dir_α, e₀.2] at h1; simp at h1
      · ext e; simp only [dualInDarts, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, hmemU, e.2, not_true_eq_false, false_and]
      · rw [hfull]; ext e
        simp only [dualOutDarts, Finset.mem_filter, Finset.mem_univ, hmemU, e.2,
          M.dir_α, Bool.not_true, Bool.false_eq_true, not_false_eq_true, and_self]
    · -- **Inductive step:** pick an edge `e₀ ∉ C` and delete it!
      have hex_not : ∃ e₀ : M.FwdDarts, e₀ ∉ C := by
        by_contra hall; push Not at hall
        exact hfull (Finset.eq_univ_iff_forall.mpr hall)
      obtain ⟨e₀, he₀⟩ := hex_not
      let d₀ : D := e₀.1
      let d₁ : D := M.α d₀
      have hne : d₀ ≠ d₁ := (M.α_ne d₀).symm
      let M' : OrientedCombMap {d : D // d ≠ d₀ ∧ d ≠ d₁} := M.deleteEdge d₀
      have hlt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ d₁} < n := by
        have := M.toCombMap.deleteEdge_card d₀
        change Fintype.card {d : D // d ≠ d₀ ∧ d ≠ d₁} + 2 = Fintype.card D at this
        omega
      have hP' : M'.IsPlanarMap := CombMap.isPlanarMap_deleteEdge hP d₀
      -- Every arc of `C` survives in `M'`.
      have hC_ne0 : ∀ e ∈ C, e.1 ≠ d₀ := fun e he h => he₀ (Subtype.ext h ▸ he)
      have hC_ne1 : ∀ e ∈ C, e.1 ≠ d₁ := fun e he h => by
        dsimp only [d₁] at h
        have := M.dir_α d₀; rw [← h, e.2, e₀.2] at this; simp at this
      let liftC : M'.FwdDarts → M.FwdDarts := fun e => ⟨e.1.1, e.2⟩
      let C' : Finset M'.FwdDarts :=
        Finset.univ.filter fun e => liftC e ∈ C
      have hC'_img : C'.image liftC = C := by
        ext e; simp only [Finset.mem_image, C', Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨e', he', rfl⟩; exact he'
        · intro he; exact ⟨⟨⟨e.1, hC_ne0 e he, hC_ne1 e he⟩, e.2⟩, he, rfl⟩
      have hC'_dc : M'.IsDicycle C' := by
        obtain ⟨e₁, he₁⟩ := hC.1.1
        refine ⟨⟨⟨⟨e₁.1, hC_ne0 e₁ he₁, hC_ne1 e₁ he₁⟩, e₁.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩⟩, fun v' => ?_⟩
        obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ v'
        have h1 : M'.outDegC C' (M'.vertOf x) = M.outDegC C (M.vertOf x.1) :=
          Finset.card_bij (fun e _ => liftC e)
            (fun e he => by
              rcases Finset.mem_filter.mp he with ⟨heC, hsrc⟩
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heC).2, ?_⟩
              exact (M.toCombMap.deleteEdge_vertOf_eq_iff d₀ e.1 x).mp hsrc)
            (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h)))
            (fun e he => by
              rcases Finset.mem_filter.mp he with ⟨heC, hsrc⟩
              refine ⟨⟨⟨e.1, hC_ne0 e heC, hC_ne1 e heC⟩, e.2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC⟩,
                  (M.toCombMap.deleteEdge_vertOf_eq_iff d₀ _ x).mpr hsrc⟩, rfl⟩)
        have h2 : M'.inDegC C' (M'.vertOf x) = M.inDegC C (M.vertOf x.1) :=
          Finset.card_bij (fun e _ => liftC e)
            (fun e he => by
              rcases Finset.mem_filter.mp he with ⟨heC, htgt⟩
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heC).2, ?_⟩
              exact (M.toCombMap.deleteEdge_vertOf_eq_iff d₀ (M'.α e.1) x).mp htgt)
            (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h)))
            (fun e he => by
              rcases Finset.mem_filter.mp he with ⟨heC, htgt⟩
              refine ⟨⟨⟨e.1, hC_ne0 e heC, hC_ne1 e heC⟩, e.2⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC⟩,
                  (M.toCombMap.deleteEdge_vertOf_eq_iff d₀ _ x).mpr htgt⟩, rfl⟩)
        change M'.outDegC C' (M'.vertOf x) = M'.inDegC C' (M'.vertOf x)
        rw [h1, h2, hC.1.2]
      have hC'_simple : M'.IsSimpleDicycle C' := by
        refine ⟨hC'_dc, fun v' => ?_, fun C'' hsub hdc'' => ?_⟩
        · obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ v'
          have h1 : M'.outDegC C' (M'.vertOf x) = M.outDegC C (M.vertOf x.1) :=
            Finset.card_bij (fun e _ => liftC e)
              (fun e he => by
                rcases Finset.mem_filter.mp he with ⟨heC, hsrc⟩
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heC).2,
                  (M.toCombMap.deleteEdge_vertOf_eq_iff d₀ e.1 x).mp hsrc⟩)
              (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h)))
              (fun e he => by
                rcases Finset.mem_filter.mp he with ⟨heC, hsrc⟩
                exact ⟨⟨⟨e.1, hC_ne0 e heC, hC_ne1 e heC⟩, e.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC⟩,
                    (M.toCombMap.deleteEdge_vertOf_eq_iff d₀ _ x).mpr hsrc⟩, rfl⟩)
          change M'.outDegC C' (M'.vertOf x) ≤ 1
          rw [h1]; exact hC.2.1 _
        · have hpush_sub : C''.image liftC ⊆ C := by
            intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
            exact (Finset.mem_filter.mp (hsub he')).2
          have hpush_dc : M.IsDicycle (C''.image liftC) := by
            refine ⟨hdc''.1.image liftC, fun v => ?_⟩
            by_cases hex : ∃ x : {d : D // d ≠ d₀ ∧ d ≠ d₁}, M.vertOf x.1 = v
            · obtain ⟨x, rfl⟩ := hex
              have h1 : M.outDegC (C''.image liftC) (M.vertOf x.1) = M'.outDegC C'' (M'.vertOf x) :=
                Finset.card_bij (fun e he =>
                  ⟨⟨e.1, hC_ne0 e (hpush_sub (Finset.mem_filter.mp he).1),
                         hC_ne1 e (hpush_sub (Finset.mem_filter.mp he).1)⟩, e.2⟩)
                  (fun e he => by
                    rcases Finset.mem_filter.mp he with ⟨heI, hsrc⟩
                    rcases Finset.mem_image.mp heI with ⟨e', he', rfl⟩
                    exact Finset.mem_filter.mpr ⟨he', (M.toCombMap.deleteEdge_vertOf_eq_iff d₀ e'.1 x).mpr hsrc⟩)
                  (fun _ _ _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h))
                  (fun e' he' => by
                    rcases Finset.mem_filter.mp he' with ⟨he'', hsrc⟩
                    exact ⟨liftC e', Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e', he'', rfl⟩,
                      (M.toCombMap.deleteEdge_vertOf_eq_iff d₀ e'.1 x).mp hsrc⟩, rfl⟩)
              have h2 : M.inDegC (C''.image liftC) (M.vertOf x.1) = M'.inDegC C'' (M'.vertOf x) :=
                Finset.card_bij (fun e he =>
                  ⟨⟨e.1, hC_ne0 e (hpush_sub (Finset.mem_filter.mp he).1),
                         hC_ne1 e (hpush_sub (Finset.mem_filter.mp he).1)⟩, e.2⟩)
                  (fun e he => by
                    rcases Finset.mem_filter.mp he with ⟨heI, htgt⟩
                    rcases Finset.mem_image.mp heI with ⟨e', he', rfl⟩
                    exact Finset.mem_filter.mpr ⟨he', (M.toCombMap.deleteEdge_vertOf_eq_iff d₀ (M'.α e'.1) x).mpr htgt⟩)
                  (fun _ _ _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h))
                  (fun e' he' => by
                    rcases Finset.mem_filter.mp he' with ⟨he'', htgt⟩
                    exact ⟨liftC e', Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e', he'', rfl⟩,
                      (M.toCombMap.deleteEdge_vertOf_eq_iff d₀ (M'.α e'.1) x).mp htgt⟩, rfl⟩)
              rw [h1, h2, hdc''.2]
            · have h0o : M.outDegC (C''.image liftC) v = 0 := by
                rw [outDegC, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                rintro e heI hsrc
                rcases Finset.mem_image.mp heI with ⟨e', _, rfl⟩
                exact hex ⟨e'.1, hsrc⟩
              have h0i : M.inDegC (C''.image liftC) v = 0 := by
                rw [inDegC, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                rintro e heI htgt
                rcases Finset.mem_image.mp heI with ⟨e', _, rfl⟩
                exact hex ⟨M'.α e'.1, htgt⟩
              rw [h0o, h0i]
          have hpush_eq : C''.image liftC = C := hC.2.2 _ hpush_sub hpush_dc
          ext e'
          constructor
          · exact fun h => hsub h
          · intro he'
            have hmem : liftC e' ∈ C''.image liftC := hpush_eq.symm ▸ (Finset.mem_filter.mp he').2
            rcases Finset.mem_image.mp hmem with ⟨e'', he'', heq⟩
            have : e'' = e' := Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) heq))
            rwa [← this]
      -- Helper: lift a dual dicut shore from a connected `M'` when `¬ M.φ.SameCycle d₀ d₁`.
      have hlift_merge : M'.numComps = 1 → ¬ M.φ.SameCycle d₀ d₁ →
          ∃ U : Finset M.Face, M.IsDualDicutShore U ∧ M.dualOutDarts U = C := by
        intro hconn' hnotφ
        obtain ⟨U', hU', hU'out⟩ := ih _ hlt M' rfl hconn' hP' hC'_simple
        let ψ := M.φ * Equiv.swap d₀ d₁
        have hψ_sc : ∀ x y : {d : D // d ≠ d₀ ∧ d ≠ d₁},
            M'.φ.SameCycle x y ↔ ψ.SameCycle x.1 y.1 := fun x y => by
          change (M.toCombMap.deleteEdge d₀).φ.SameCycle x y ↔ _
          rw [M.toCombMap.deleteEdge_φ d₀, spliceOutPair_sameCycle_iff ψ hne]
        -- Since `¬ M.φ.SameCycle d₀ d₁`, multiplying by `swap d₀ d₁` merges `face(d₀)` and `face(d₁)`
        -- and preserves all other `M.φ`-orbits!
        have hψ_map : ∀ x y : D, M.φ.SameCycle x y → ψ.SameCycle x y := by
          -- Wait: verify `¬ M.φ.SameCycle d₀ d₁` ⇒ `M.φ.SameCycle x y → ψ.SameCycle x y`!
          have hstep : ∀ z : D, ψ.SameCycle z (M.φ z) := by
            have hmerge_d : ψ.SameCycle d₀ d₁ := by
              -- Use `numOrbits_mul_swap`? Better: prove directly from `M.φ.SameCycle d₀ d₁` false!
              have hnot_swap : ¬ ψ.SameCycle d₀ d₁ → False := fun hns => by
                have h1 : (numOrbits ψ : ℤ) = (numOrbits M.φ : ℤ) + if M.φ.SameCycle d₀ d₁ then 1 else -1 :=
                  numOrbits_mul_swap M.φ hne
                have h2 : (numOrbits (ψ * Equiv.swap d₀ d₁) : ℤ) = (numOrbits ψ : ℤ) + if ψ.SameCycle d₀ d₁ then 1 else -1 :=
                  numOrbits_mul_swap ψ hne
                have hback : ψ * Equiv.swap d₀ d₁ = M.φ := by ext z; simp [ψ]
                rw [hback] at h2
                rw [ite_eq_right hnotφ] at h1
                rw [ite_eq_right hns] at h2
                omega
              exact not_not.mp hnot_swap
            have hψ_d0 : ψ d₀ = M.φ d₁ := by simp [ψ, Equiv.Perm.mul_apply]
            have hψ_d1 : ψ d₁ = M.φ d₀ := by simp [ψ, Equiv.Perm.mul_apply]
            intro z
            by_cases hz0 : z = d₀
            · rw [hz0]
              exact hmerge_d.trans (hψ_d1 ▸ sameCycle_apply ψ d₁)
            · by_cases hz1 : z = d₁
              · rw [hz1]
                exact hmerge_d.symm.trans (hψ_d0 ▸ sameCycle_apply ψ d₀)
              · have heq : ψ z = M.φ z := by
                  simp [ψ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hz0 hz1]
                rw [← heq]; exact sameCycle_apply ψ z
          intro x y hxy
          obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow M.φ x y).mp hxy
          have hpow : ∀ r : ℕ, ψ.SameCycle x ((M.φ ^ r) x) := fun r => by
            induction r with
            | zero => exact Equiv.Perm.SameCycle.refl ψ x
            | succ r ihr => rw [pow_succ', Equiv.Perm.mul_apply]; exact ihr.trans (hstep _)
          rw [← hk]; exact hpow k
        -- Map `M.Face → M'.Face` via `ψ`-orbits (wait: `d₀, d₁` cannot both be isolated in `ψ` since `C'` is nonempty and `M` is connected!).
        have hlift_face_ex : ∀ f : M.Face, ∃ x : {d : D // d ≠ d₀ ∧ d ≠ d₁},
            ∃ d : D, M.faceOf d = f ∧ ψ.SameCycle d x.1 := by
          intro f
          obtain ⟨d, rfl⟩ := orbitOf_surjective M.φ f
          by_cases hd : d ≠ d₀ ∧ d ≠ d₁
          · exact ⟨⟨d, hd⟩, d, rfl, Equiv.Perm.SameCycle.refl ψ d⟩
          · -- `d ∈ {d₀, d₁}`, so `ψ d ∈ {M.σ⁻¹ d₀, M.σ⁻¹ d₁}`. Since `M` is connected and `C' ≠ ∅`,
            -- `M.σ` cannot trap `{d₀, d₁}`!
            have hnot_iso : ¬ ((M.σ d₀ = d₀ ∨ M.σ d₀ = d₁) ∧ (M.σ d₁ = d₀ ∨ M.σ d₁ = d₁)) := by
              rintro ⟨hσ0, hσ1⟩
              obtain ⟨e₁, _⟩ := hC'_dc.1
              have hcomp : M.compRel d₀ e₁.1.1 := by
                have : Subsingleton M.Comp := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hconn)
                exact M.compOf_eq_iff.mp (Subsingleton.elim _ _)
              have hinv : (e₁.1.1 = d₀ ∨ e₁.1.1 = d₁) :=
                (CombMap.compRel_invariant (M := M.toCombMap) (P := fun z => z = d₀ ∨ z = d₁)
                  (fun z => by
                    constructor
                    · rintro (rfl | rfl); exact hσ0; exact hσ1
                    · intro hz
                      rcases hσ0 with p0 | p0 <;> rcases hσ1 with p1 | p1
                      · exact False.elim (hne (M.σ.injective (p0.trans p1.symm)))
                      · rcases hz with h | h; exact Or.inl (M.σ.injective (h.trans p0.symm))
                        exact Or.inr (M.σ.injective (h.trans p1.symm))
                      · rcases hz with h | h; exact Or.inr (M.σ.injective (h.trans p1.symm))
                        exact Or.inl (M.σ.injective (h.trans p0.symm))
                      · exact False.elim (hne (M.σ.injective (p0.trans p1.symm))))
                  (fun z => by
                    constructor
                    · rintro (rfl | rfl); exact Or.inr rfl; exact Or.inl (M.α_invol d₀)
                    · rintro (h | h); exact Or.inr (by simpa [d₁, M.α_invol] using congrArg M.α h)
                      exact Or.inl (M.α.injective h))
                  hcomp).mp (Or.inl rfl)
              exact hinv.elim e₁.1.2.1 e₁.1.2.2
            have hσ_escape : ∀ z : D, (z = d₀ ∨ z = d₁) →
                ∃ x : {d : D // d ≠ d₀ ∧ d ≠ d₁}, ψ.SameCycle z x.1 := by
              intro z hz
              have hψ0 : ψ d₀ = M.σ⁻¹ d₀ := by
                change M.σ⁻¹ (M.α (Equiv.swap d₀ d₁ d₀)) = M.σ⁻¹ d₀; simp [d₁, M.α_invol]
              have hψ1 : ψ d₁ = M.σ⁻¹ d₁ := by
                change M.σ⁻¹ (M.α (Equiv.swap d₀ d₁ d₁)) = M.σ⁻¹ d₁; simp [d₁]
              have hmerge_d : ψ.SameCycle d₀ d₁ := by
                have hnot_swap : ¬ ψ.SameCycle d₀ d₁ → False := fun hns => by
                  have h1 : (numOrbits ψ : ℤ) = (numOrbits M.φ : ℤ) + if M.φ.SameCycle d₀ d₁ then 1 else -1 :=
                    numOrbits_mul_swap M.φ hne
                  have h2 : (numOrbits (ψ * Equiv.swap d₀ d₁) : ℤ) = (numOrbits ψ : ℤ) + if ψ.SameCycle d₀ d₁ then 1 else -1 :=
                    numOrbits_mul_swap ψ hne
                  have hback : ψ * Equiv.swap d₀ d₁ = M.φ := by ext w; simp [ψ]
                  rw [hback] at h2
                  rw [ite_eq_right hnotφ] at h1
                  rw [ite_eq_right hns] at h2
                  omega
                exact not_not.mp hnot_swap
              by_cases h0 : M.σ⁻¹ d₀ ≠ d₀ ∧ M.σ⁻¹ d₀ ≠ d₁
              · refine ⟨⟨M.σ⁻¹ d₀, h0⟩, ?_⟩
                have h0x : ψ.SameCycle d₀ (M.σ⁻¹ d₀) := hψ0 ▸ sameCycle_apply ψ d₀
                rcases hz with rfl | rfl; exact h0x; exact hmerge_d.symm.trans h0x
              · by_cases h1 : M.σ⁻¹ d₁ ≠ d₀ ∧ M.σ⁻¹ d₁ ≠ d₁
                · refine ⟨⟨M.σ⁻¹ d₁, h1⟩, ?_⟩
                  have h1x : ψ.SameCycle d₁ (M.σ⁻¹ d₁) := hψ1 ▸ sameCycle_apply ψ d₁
                  rcases hz with rfl | rfl; exact hmerge_d.trans h1x; exact h1x
                · exfalso; apply hnot_iso
                  push Not at h0 h1
                  have hm0 : M.σ⁻¹ d₀ = d₀ ∨ M.σ⁻¹ d₀ = d₁ := by
                    by_cases p : M.σ⁻¹ d₀ = d₀; exact Or.inl p; exact Or.inr (h0 p)
                  have hm1 : M.σ⁻¹ d₁ = d₀ ∨ M.σ⁻¹ d₁ = d₁ := by
                    by_cases p : M.σ⁻¹ d₁ = d₀; exact Or.inl p; exact Or.inr (h1 p)
                  rcases hm0 with p | p <;> rcases hm1 with q | q
                  · exact False.elim (hne (M.σ⁻¹.injective (p.trans q.symm)))
                  · exact ⟨Or.inl (by have hs := congrArg M.σ p; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs; exact hs.symm),
                           Or.inr (by have hs := congrArg M.σ q; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs; exact hs.symm)⟩
                  · exact ⟨Or.inr (by have hs := congrArg M.σ q; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs; exact hs.symm),
                           Or.inl (by have hs := congrArg M.σ p; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs; exact hs.symm)⟩
                  · exact False.elim (hne (M.σ⁻¹.injective (p.trans q.symm)))
            have hdz : d = d₀ ∨ d = d₁ := by tauto
            obtain ⟨x, hx⟩ := hσ_escape d hdz
            exact ⟨x, d, rfl, hx⟩
        let fmap : M.Face → M'.Face := fun f => M'.faceOf (hlift_face_ex f).choose
        have hfmap_val : ∀ x : {d : D // d ≠ d₀ ∧ d ≠ d₁},
            fmap (M.faceOf x.1) = M'.faceOf x := fun x => by
          obtain ⟨d', hd', hsc⟩ := (hlift_face_ex (M.faceOf x.1)).choose_spec
          apply orbitOf_eq_iff.mpr
          rw [hψ_sc]
          exact hsc.symm.trans (hψ_map d' x.1 (orbitOf_eq_iff.mp hd'))
        have hfmap_d0_eq_d1 : fmap (M.faceOf d₀) = fmap (M.faceOf d₁) := by
          obtain ⟨d0', hd0', hsc0⟩ := (hlift_face_ex (M.faceOf d₀)).choose_spec
          obtain ⟨d1', hd1', hsc1⟩ := (hlift_face_ex (M.faceOf d₁)).choose_spec
          have hmerge_d : ψ.SameCycle d₀ d₁ := by
            have hnot_swap : ¬ ψ.SameCycle d₀ d₁ → False := fun hns => by
              have h1 : (numOrbits ψ : ℤ) = (numOrbits M.φ : ℤ) + if M.φ.SameCycle d₀ d₁ then 1 else -1 :=
                numOrbits_mul_swap M.φ hne
              have h2 : (numOrbits (ψ * Equiv.swap d₀ d₁) : ℤ) = (numOrbits ψ : ℤ) + if ψ.SameCycle d₀ d₁ then 1 else -1 :=
                numOrbits_mul_swap ψ hne
              have hback : ψ * Equiv.swap d₀ d₁ = M.φ := by ext w; simp [ψ]
              rw [hback] at h2
              rw [ite_eq_right hnotφ] at h1
              rw [ite_eq_right hns] at h2
              omega
            exact not_not.mp hnot_swap
          apply orbitOf_eq_iff.mpr
          rw [hψ_sc]
          exact hsc0.symm.trans ((hψ_map d0' d₀ (orbitOf_eq_iff.mp hd0')).trans
            (hmerge_d.trans ((hψ_map d₁ d1' (orbitOf_eq_iff.mp hd1').symm).trans hsc1)))
        let U : Finset M.Face := Finset.univ.filter fun f => fmap f ∈ U'
        have hmemU_x : ∀ x : {d : D // d ≠ d₀ ∧ d ≠ d₁},
            M.faceOf x.1 ∈ U ↔ M'.faceOf x ∈ U' := fun x => by
          simp [U, hfmap_val x]
        refine ⟨U, ⟨?_, ?_, ?_⟩, ?_⟩
        · obtain ⟨f', hf'⟩ := hU'.1
          obtain ⟨x, rfl⟩ := orbitOf_surjective M'.φ f'
          exact ⟨M.faceOf x.1, (hmemU_x x).mpr hf'⟩
        · intro hu
          obtain ⟨f', hf'⟩ := exists_not_mem_of_ne_univ hU'.2.1
          obtain ⟨x, rfl⟩ := orbitOf_surjective M'.φ f'
          exact hf' ((hmemU_x x).mp (hu ▸ Finset.mem_univ _))
        · ext e; simp only [dualInDarts, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]
          rintro ⟨h1, h2⟩
          by_cases he : e = e₀
          · subst he; simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact h1 (hfmap_d0_eq_d1 ▸ h2)
          · have hne0 : e.1 ≠ d₀ := fun h => he (Subtype.ext h)
            have hne1 : e.1 ≠ d₁ := fun h => by
              dsimp only [d₁] at h
              have := M.dir_α d₀; rw [← h, e.2, e₀.2] at this; simp at this
            let e' : M'.FwdDarts := ⟨⟨e.1, hne0, hne1⟩, e.2⟩
            have h1' : M'.faceOf e'.1 ∉ U' := mt (hmemU_x e'.1).mpr h1
            have h2' : M'.faceOf (M'.α e'.1) ∈ U' := (hmemU_x (M'.α e'.1)).mp h2
            have : e' ∈ M'.dualInDarts U' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1', h2'⟩
            rw [hU'.2.2] at this; exact Finset.notMem_empty _ this
        · ext e; simp only [dualOutDarts, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases he : e = e₀
          · subst he
            constructor
            · rintro ⟨h1, h2⟩
              simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
              exact False.elim (h2 (hfmap_d0_eq_d1 ▸ h1))
            · intro h; exact False.elim (he₀ h)
          · have hne0 : e.1 ≠ d₀ := fun h => he (Subtype.ext h)
            have hne1 : e.1 ≠ d₁ := fun h => by
              dsimp only [d₁] at h
              have := M.dir_α d₀; rw [← h, e.2, e₀.2] at this; simp at this
            let e' : M'.FwdDarts := ⟨⟨e.1, hne0, hne1⟩, e.2⟩
            change M.faceOf e'.1.1 ∈ U ∧ M.faceOf (M'.α e'.1).1 ∉ U ↔ e ∈ C
            rw [hmemU_x e'.1, hmemU_x (M'.α e'.1)]
            have hiff : e' ∈ M'.dualOutDarts U' ↔ e' ∈ C' := by rw [hU'out]
            simp only [dualOutDarts, Finset.mem_filter, Finset.mem_univ, true_and, C', liftC] at hiff
            exact hiff
      -- Case-split on `σ` behavior at `{d₀, d₁}`.
      have hnot_iso : ¬ ((M.σ d₀ = d₀ ∨ M.σ d₀ = d₁) ∧ (M.σ d₁ = d₀ ∨ M.σ d₁ = d₁)) := by
        rintro ⟨hσ0, hσ1⟩
        obtain ⟨e₁, _⟩ := hC'_dc.1
        have hcomp : M.compRel d₀ e₁.1.1 := by
          have : Subsingleton M.Comp := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hconn)
          exact M.compOf_eq_iff.mp (Subsingleton.elim _ _)
        have hinv : (e₁.1.1 = d₀ ∨ e₁.1.1 = d₁) :=
          (CombMap.compRel_invariant (M := M.toCombMap) (P := fun z => z = d₀ ∨ z = d₁)
            (fun z => by
              constructor
              · rintro (rfl | rfl); exact hσ0; exact hσ1
              · intro hz
                rcases hσ0 with p0 | p0 <;> rcases hσ1 with p1 | p1
                · exact False.elim (hne (M.σ.injective (p0.trans p1.symm)))
                · rcases hz with h | h; exact Or.inl (M.σ.injective (h.trans p0.symm))
                  exact Or.inr (M.σ.injective (h.trans p1.symm))
                · rcases hz with h | h; exact Or.inr (M.σ.injective (h.trans p1.symm))
                  exact Or.inl (M.σ.injective (h.trans p0.symm))
                · exact False.elim (hne (M.σ.injective (p0.trans p1.symm))))
            (fun z => by
              constructor
              · rintro (rfl | rfl); exact Or.inr rfl; exact Or.inl (M.α_invol d₀)
              · rintro (h | h); exact Or.inr (by simpa [d₁, M.α_invol] using congrArg M.α h)
                exact Or.inl (M.α.injective h))
            hcomp).mp (Or.inl rfl)
        exact hinv.elim e₁.1.2.1 e₁.1.2.2
      -- Helper for pendant edge lifting (`σ p = p, σ (α p) ≠ α p`).
      have hlift_pendant : ∀ (p : D), (p = d₀ ∨ p = d₁) → M.σ p = p → M.σ (M.α p) ≠ M.α p →
          ∃ U : Finset M.Face, M.IsDualDicutShore U ∧ M.dualOutDarts U = C := by
        intro p hp hσp hσq
        let q := M.α p
        have hne_pq : p ≠ q := (M.α_ne p).symm
        have hcd_p := M.toCombMap.deleteEdge_pendant p hσp hσq
        have hconn_p : (M.toCombMap.deleteEdge p).numComps = 1 := by omega
        have hP_p : (M.toCombMap.deleteEdge p).IsPlanarMap := CombMap.isPlanarMap_deleteEdge hP p
        let Mp : OrientedCombMap {d : D // d ≠ p ∧ d ≠ q} := M.deleteEdge p
        have hp_not_C : ∀ e ∈ C, e.1 ≠ p := fun e he h => by
          rcases hp with rfl | rfl
          · exact hC_ne0 e he h
          · exact hC_ne1 e he h
        have hq_not_C : ∀ e ∈ C, e.1 ≠ q := fun e he h => by
          rcases hp with rfl | rfl
          · exact hC_ne1 e he h
          · exact hC_ne0 e he (by simpa [q, d₁, M.α_invol] using h)
        have hlt_p : Fintype.card {d : D // d ≠ p ∧ d ≠ q} < n := by
          have := M.toCombMap.deleteEdge_card p
          change Fintype.card {d : D // d ≠ p ∧ d ≠ q} + 2 = Fintype.card D at this
          omega
        let liftP : Mp.FwdDarts → M.FwdDarts := fun e => ⟨e.1.1, e.2⟩
        let Cp : Finset Mp.FwdDarts := Finset.univ.filter fun e => liftP e ∈ C
        have hCp_simple : Mp.IsSimpleDicycle Cp := by
          obtain ⟨e₁, he₁⟩ := hC.1.1
          refine ⟨⟨⟨⟨⟨e₁.1, hp_not_C e₁ he₁, hq_not_C e₁ he₁⟩, e₁.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩⟩, fun v' => ?_⟩, fun v' => ?_, fun C'' hsub hdc'' => ?_⟩
          · obtain ⟨x, rfl⟩ := orbitOf_surjective Mp.σ v'
            have h1 : Mp.outDegC Cp (Mp.vertOf x) = M.outDegC C (M.vertOf x.1) :=
              Finset.card_bij (fun e _ => liftP e)
                (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2,
                  (M.toCombMap.deleteEdge_vertOf_eq_iff p e.1 x).mp (Finset.mem_filter.mp he).2⟩)
                (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h)))
                (fun e he => ⟨⟨⟨e.1, hp_not_C e (Finset.mem_filter.mp he).1,
                  hq_not_C e (Finset.mem_filter.mp he).1⟩, e.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).1⟩,
                    (M.toCombMap.deleteEdge_vertOf_eq_iff p _ x).mpr (Finset.mem_filter.mp he).2⟩, rfl⟩)
            have h2 : Mp.inDegC Cp (Mp.vertOf x) = M.inDegC C (M.vertOf x.1) :=
              Finset.card_bij (fun e _ => liftP e)
                (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2,
                  (M.toCombMap.deleteEdge_vertOf_eq_iff p (Mp.α e.1) x).mp (Finset.mem_filter.mp he).2⟩)
                (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h)))
                (fun e he => ⟨⟨⟨e.1, hp_not_C e (Finset.mem_filter.mp he).1,
                  hq_not_C e (Finset.mem_filter.mp he).1⟩, e.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).1⟩,
                    (M.toCombMap.deleteEdge_vertOf_eq_iff p _ x).mpr (Finset.mem_filter.mp he).2⟩, rfl⟩)
            change Mp.outDegC Cp (Mp.vertOf x) = Mp.inDegC Cp (Mp.vertOf x)
            rw [h1, h2, hC.1.2]
          · obtain ⟨x, rfl⟩ := orbitOf_surjective Mp.σ v'
            have h1 : Mp.outDegC Cp (Mp.vertOf x) = M.outDegC C (M.vertOf x.1) :=
              Finset.card_bij (fun e _ => liftP e)
                (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2,
                  (M.toCombMap.deleteEdge_vertOf_eq_iff p e.1 x).mp (Finset.mem_filter.mp he).2⟩)
                (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h)))
                (fun e he => ⟨⟨⟨e.1, hp_not_C e (Finset.mem_filter.mp he).1,
                  hq_not_C e (Finset.mem_filter.mp he).1⟩, e.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp he).1⟩,
                    (M.toCombMap.deleteEdge_vertOf_eq_iff p _ x).mpr (Finset.mem_filter.mp he).2⟩, rfl⟩)
            change Mp.outDegC Cp (Mp.vertOf x) ≤ 1
            rw [h1]; exact hC.2.1 _
          · have hpush_sub : C''.image liftP ⊆ C := by
              intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
              exact (Finset.mem_filter.mp (hsub he')).2
            have hpush_dc : M.IsDicycle (C''.image liftP) := by
              refine ⟨hdc''.1.image liftP, fun v => ?_⟩
              by_cases hex : ∃ x : {d : D // d ≠ p ∧ d ≠ q}, M.vertOf x.1 = v
              · obtain ⟨x, rfl⟩ := hex
                have h1 : M.outDegC (C''.image liftP) (M.vertOf x.1) = Mp.outDegC C'' (Mp.vertOf x) :=
                  Finset.card_bij (fun e he => ⟨⟨e.1, hp_not_C e (hpush_sub (Finset.mem_filter.mp he).1),
                    hq_not_C e (hpush_sub (Finset.mem_filter.mp he).1)⟩, e.2⟩)
                    (fun e he => by
                      rcases Finset.mem_filter.mp he with ⟨heI, hsrc⟩
                      rcases Finset.mem_image.mp heI with ⟨e', he', rfl⟩
                      exact Finset.mem_filter.mpr ⟨he', (M.toCombMap.deleteEdge_vertOf_eq_iff p e'.1 x).mpr hsrc⟩)
                    (fun _ _ _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h))
                    (fun e' he' => by
                      rcases Finset.mem_filter.mp he' with ⟨he'', hsrc⟩
                      exact ⟨liftP e', Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e', he'', rfl⟩,
                        (M.toCombMap.deleteEdge_vertOf_eq_iff p e'.1 x).mp hsrc⟩, rfl⟩)
                have h2 : M.inDegC (C''.image liftP) (M.vertOf x.1) = Mp.inDegC C'' (Mp.vertOf x) :=
                  Finset.card_bij (fun e he => ⟨⟨e.1, hp_not_C e (hpush_sub (Finset.mem_filter.mp he).1),
                    hq_not_C e (hpush_sub (Finset.mem_filter.mp he).1)⟩, e.2⟩)
                    (fun e he => by
                      rcases Finset.mem_filter.mp he with ⟨heI, htgt⟩
                      rcases Finset.mem_image.mp heI with ⟨e', he', rfl⟩
                      exact Finset.mem_filter.mpr ⟨he', (M.toCombMap.deleteEdge_vertOf_eq_iff p (Mp.α e'.1) x).mpr htgt⟩)
                    (fun _ _ _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h))
                    (fun e' he' => by
                      rcases Finset.mem_filter.mp he' with ⟨he'', htgt⟩
                      exact ⟨liftP e', Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e', he'', rfl⟩,
                        (M.toCombMap.deleteEdge_vertOf_eq_iff p (Mp.α e'.1) x).mp htgt⟩, rfl⟩)
                rw [h1, h2, hdc''.2]
              · have h0o : M.outDegC (C''.image liftP) v = 0 := by
                  rw [outDegC, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  rintro e heI hsrc; rcases Finset.mem_image.mp heI with ⟨e', _, rfl⟩
                  exact hex ⟨e'.1, hsrc⟩
                have h0i : M.inDegC (C''.image liftP) v = 0 := by
                  rw [inDegC, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  rintro e heI htgt; rcases Finset.mem_image.mp heI with ⟨e', _, rfl⟩
                  exact hex ⟨Mp.α e'.1, htgt⟩
                rw [h0o, h0i]
            have hpush_eq : C''.image liftP = C := hC.2.2 _ hpush_sub hpush_dc
            ext e'; constructor
            · exact fun h => hsub h
            · intro he'
              rcases Finset.mem_image.mp (hpush_eq.symm ▸ (Finset.mem_filter.mp he').2) with ⟨e'', he'', heq⟩
              have : e'' = e' := Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) heq))
              rwa [← this]
        obtain ⟨Up, hUp, hUp_out⟩ := ih _ hlt_p Mp rfl hconn_p hP_p hCp_simple
        -- Exact bijection between `M.Face` and `Mp.Face` since `ψp` splits off singleton `{p}`!
        let ψp := M.φ * Equiv.swap p q
        have hψp_p : ψp p = p := by
          change M.σ⁻¹ (M.α (Equiv.swap p q p)) = p
          simp only [Equiv.swap_apply_left, show M.α q = p from M.α_invol p]
          apply M.σ.injective; simpa using hσp.symm
        have hψp_q : ψp q = M.σ⁻¹ q := by
          change M.σ⁻¹ (M.α (Equiv.swap p q q)) = M.σ⁻¹ q; simp [q]
        have hψp_other : ∀ z : D, z ≠ p → z ≠ q → ψp z = M.φ z := fun z hzp hzq => by
          change M.σ⁻¹ (M.α (Equiv.swap p q z)) = M.σ⁻¹ (M.α z)
          rw [Equiv.swap_apply_of_ne_of_ne hzp hzq]
        have hφq_p : M.φ q = p := by
          rw [CombMap.φ_apply, show M.α q = p from M.α_invol p]
          apply M.σ.injective; simpa using hσp.symm
        have hφp_q : M.φ p = M.σ⁻¹ q := rfl
        have hsc_iff_p : ∀ x y : {d : D // d ≠ p ∧ d ≠ q},
            Mp.φ.SameCycle x y ↔ M.φ.SameCycle x.1 y.1 := by
          intro x y
          change (M.toCombMap.deleteEdge p).φ.SameCycle x y ↔ _
          rw [M.toCombMap.deleteEdge_φ p, spliceOutPair_sameCycle_iff ψp hne_pq]
          have hrel : ∀ z : D, M.φ z = if z = q then p else if z = p then ψp q else ψp z := by
            intro z; by_cases hzq : z = q
            · rw [hzq, ite_eq_left rfl, hφq_p]
            · by_cases hzp : z = p
              · rw [hzp, ite_eq_right hne_pq, ite_eq_left rfl, hψp_q, hφp_q]
              · rw [ite_eq_right hzq, ite_eq_right hzp, hψp_other z hzp hzq]
          have hq_ne_p : M.σ⁻¹ q ≠ p := fun h => by
            have hs := congrArg M.σ h; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs
            exact hne_pq (hs.trans hσp).symm
          have hq_ne_q : M.σ⁻¹ q ≠ q := fun h => by
            have hs := congrArg M.σ h; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs
            exact hσq hs.symm
          -- Under `M.φ`, `q ↦ p ↦ M.σ⁻¹ q = ψp q`, so `M.φ` merely inserts `p` between `q` and `ψp q`!
          constructor
          · intro h
            obtain ⟨m, hm⟩ := (sameCycle_iff_exists_nat_pow ψp x.1 y.1).mp h
            have hstep : ∀ z : D, z ≠ p → M.φ.SameCycle z (ψp z) := by
              intro z hzp
              by_cases hzq : z = q
              · rw [hzq]
                have h1 : M.φ.SameCycle q p := hφq_p ▸ sameCycle_apply M.φ q
                have h2 : M.φ.SameCycle p (ψp q) := by
                  rw [hψp_q, ← hφp_q]; exact sameCycle_apply M.φ p
                exact h1.trans h2
              · rw [hψp_other z hzp hzq]; exact sameCycle_apply M.φ z
            have hne_p_pow : ∀ k : ℕ, (ψp ^ k) x.1 ≠ p := by
              intro k hk
              have hsc' : ψp.SameCycle p x.1 := ((sameCycle_iff_exists_nat_pow ψp x.1 p).mpr ⟨k, hk⟩).symm
              obtain ⟨j, hj⟩ := (sameCycle_iff_exists_nat_pow ψp p x.1).mp hsc'
              have hpow : ∀ r : ℕ, (ψp ^ r) p = p := fun r => by
                induction r with
                | zero => simp
                | succ r ihr => rw [pow_succ', Equiv.Perm.mul_apply, ihr, hψp_p]
              exact x.2.1 (hj.symm.trans (hpow j))
            have hpow : ∀ r : ℕ, M.φ.SameCycle x.1 ((ψp ^ r) x.1) := fun r => by
              induction r with
              | zero => simpa using Equiv.Perm.SameCycle.refl M.φ x.1
              | succ r ihr =>
                rw [pow_succ', Equiv.Perm.mul_apply]
                exact ihr.trans (hstep _ (hne_p_pow r))
            rw [← hm]; exact hpow m
          · intro h
            obtain ⟨m, hm⟩ := (sameCycle_iff_exists_nat_pow M.φ x.1 y.1).mp h
            have hind' : ∀ (k : ℕ), (M.φ ^ k) x.1 ≠ p → ψp.SameCycle x.1 ((M.φ ^ k) x.1) := by
              intro k
              induction k using Nat.strong_induction_on with
              | h k ihk =>
                intro hne_p
                match k with
                | 0 => simpa using Equiv.Perm.SameCycle.refl ψp x.1
                | k + 1 =>
                  rw [pow_succ', Equiv.Perm.mul_apply] at hne_p ⊢
                  by_cases hk : (M.φ ^ k) x.1 = p
                  · match k with
                    | 0 => exact False.elim (x.2.1 (by simpa using hk))
                    | j + 1 =>
                      have hjq : (M.φ ^ j) x.1 = q := by
                        apply M.φ.injective
                        rw [← Equiv.Perm.mul_apply, ← pow_succ', hk, hφq_p]
                      have hjp : (M.φ ^ j) x.1 ≠ p := by rw [hjq]; exact hne_pq.symm
                      have h1 := ihk j (by omega) hjp
                      rw [hjq] at h1
                      rw [hk, hφp_q, ← hψp_q]
                      exact h1.trans (sameCycle_apply ψp q)
                  · have h1 := ihk k (by omega) hk
                    have hne_q : (M.φ ^ k) x.1 ≠ q := fun hq => hne_p (by rw [hq, hφq_p])
                    rw [← hψp_other _ hk hne_q]
                    exact h1.trans (sameCycle_apply ψp _)
            rw [← hm]; exact hind' m (by rw [hm]; exact y.2.1)
        -- Map `M.Face → Mp.Face`: send `faceOf p` (= `faceOf q`) to `faceOf (σ⁻¹ q)`, others directly!
        have hq_ne_p : M.σ⁻¹ q ≠ p := fun h => by
          have hs := congrArg M.σ h; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs
          exact hne_pq (hs.trans hσp).symm
        have hq_ne_q : M.σ⁻¹ q ≠ q := fun h => by
          have hs := congrArg M.σ h; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs
          exact hσq hs.symm
        let r0 : {d : D // d ≠ p ∧ d ≠ q} := ⟨M.σ⁻¹ q, hq_ne_p, hq_ne_q⟩
        have hf_ex : ∀ f : M.Face, ∃ x : {d : D // d ≠ p ∧ d ≠ q}, M.faceOf x.1 = f := fun f => by
          obtain ⟨d, rfl⟩ := orbitOf_surjective M.φ f
          by_cases hdp : d = p
          · rw [hdp]; exact ⟨r0, orbitOf_apply M.φ p⟩
          · by_cases hdq : d = q
            · rw [hdq]; exact ⟨r0, (orbitOf_apply M.φ p).trans (by rw [← hφq_p]; exact orbitOf_apply M.φ q)⟩
            · exact ⟨⟨d, hdp, hdq⟩, rfl⟩
        let fmap : M.Face → Mp.Face := fun f => Mp.faceOf (hf_ex f).choose
        have hfmap_x : ∀ x : {d : D // d ≠ p ∧ d ≠ q}, fmap (M.faceOf x.1) = Mp.faceOf x := fun x =>
          orbitOf_eq_iff.mpr ((hsc_iff_p _ x).mpr (orbitOf_eq_iff.mp (hf_ex (M.faceOf x.1)).choose_spec))
        have hp_eq_q : M.faceOf p = M.faceOf q := by rw [← hφq_p]; exact orbitOf_apply M.φ q
        let U : Finset M.Face := Finset.univ.filter fun f => fmap f ∈ Up
        have hmemU_x : ∀ x : {d : D // d ≠ p ∧ d ≠ q}, M.faceOf x.1 ∈ U ↔ Mp.faceOf x ∈ Up := fun x => by
          simp [U, hfmap_x x]
        refine ⟨U, ⟨?_, ?_, ?_⟩, ?_⟩
        · obtain ⟨f', hf'⟩ := hUp.1; obtain ⟨x, rfl⟩ := orbitOf_surjective Mp.φ f'
          exact ⟨M.faceOf x.1, (hmemU_x x).mpr hf'⟩
        · intro hu; obtain ⟨f', hf'⟩ := exists_not_mem_of_ne_univ hUp.2.1
          obtain ⟨x, rfl⟩ := orbitOf_surjective Mp.φ f'
          exact hf' ((hmemU_x x).mp (hu ▸ Finset.mem_univ _))
        · ext e; simp only [dualInDarts, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false]; rintro ⟨h1, h2⟩
          by_cases hep : e.1 = p ∨ e.1 = q
          · rcases hep with h | h <;> rw [h] at h1 h2
            · exact h1 (hp_eq_q.symm ▸ h2)
            · rw [show M.α q = p from M.α_invol p] at h2; exact h1 (hp_eq_q ▸ h2)
          · push Not at hep
            let e' : Mp.FwdDarts := ⟨⟨e.1, hep.1, hep.2⟩, e.2⟩
            have : e' ∈ Mp.dualInDarts Up := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              mt (hmemU_x e'.1).mpr h1, (hmemU_x (Mp.α e'.1)).mp h2⟩
            rw [hUp.2.2] at this; exact Finset.notMem_empty _ this
        · ext e; simp only [dualOutDarts, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases hep : e.1 = p ∨ e.1 = q
          · constructor
            · rintro ⟨h1, h2⟩; exfalso
              rcases hep with h | h <;> rw [h] at h1 h2
              · exact h2 (hp_eq_q ▸ h1)
              · rw [show M.α q = p from M.α_invol p] at h2; exact h2 (hp_eq_q.symm ▸ h1)
            · intro hCmem; exfalso; exact hep.elim (hp_not_C e hCmem) (hq_not_C e hCmem)
          · push Not at hep
            let e' : Mp.FwdDarts := ⟨⟨e.1, hep.1, hep.2⟩, e.2⟩
            change M.faceOf e'.1.1 ∈ U ∧ M.faceOf (Mp.α e'.1).1 ∉ U ↔ e ∈ C
            rw [hmemU_x e'.1, hmemU_x (Mp.α e'.1)]
            have hiff : e' ∈ Mp.dualOutDarts Up ↔ e' ∈ Cp := by rw [hUp_out]
            simp only [dualOutDarts, Finset.mem_filter, Finset.mem_univ, true_and, Cp, liftP] at hiff
            exact hiff
      by_cases ha : M.σ d₀ = d₀
      · have hb : M.σ d₁ ≠ d₁ := fun hb => hnot_iso ⟨Or.inl ha, Or.inr hb⟩
        exact hlift_pendant d₀ (Or.inl rfl) ha hb
      · by_cases hb : M.σ d₁ = d₁
        · have ha' : M.σ (M.α d₁) ≠ M.α d₁ := by simpa [d₁, M.α_invol] using ha
          exact hlift_pendant d₁ (Or.inr rfl) hb ha'
        · have h2 : ¬ (M.σ d₀ = d₁ ∧ M.σ d₁ = d₀) := fun h => hnot_iso ⟨Or.inr h.1, Or.inl h.2⟩
          rcases M.toCombMap.deleteEdge_nondeg_dichotomy d₀ ha hb h2 with hc0 |
            ⟨hcm1, hface_d, hs01, hs10, hc_ne, hφ_eq_T, hφ_d0_iff, hb0_eq, _⟩
          · -- `M'` is connected (`numComps = 1`) and planar, so `¬ M.φ.SameCycle d₀ d₁`!
            have hconn' : M'.numComps = 1 := by
              change (M.toCombMap.deleteEdge d₀).numComps = 1; omega
            have hnotφ : ¬ M.φ.SameCycle d₀ d₁ := by
              intro hsc
              let ψ := M.φ * Equiv.swap d₀ d₁
              have hψ_d0 : ψ d₀ = M.σ⁻¹ d₀ := by
                change M.σ⁻¹ (M.α (Equiv.swap d₀ d₁ d₀)) = M.σ⁻¹ d₀; simp [d₁, M.α_invol]
              have hψ_d1 : ψ d₁ = M.σ⁻¹ d₁ := by
                change M.σ⁻¹ (M.α (Equiv.swap d₀ d₁ d₁)) = M.σ⁻¹ d₁; simp [d₁]
              have hfdrop : (numOrbits ψ : ℤ) - (M'.numFaces : ℤ) = 0 := by
                have h1 : M'.numFaces = numOrbits (spliceOutPair ψ hne) := by
                  unfold CombMap.numFaces; change numOrbits (M.toCombMap.deleteEdge d₀).φ = _
                  rw [M.toCombMap.deleteEdge_φ d₀]
                rw [h1, numOrbits_spliceOutPair ψ hne]
                have hp0 : ψ d₀ ≠ d₀ := by
                  rw [hψ_d0]; intro h; apply ha
                  have hs := congrArg M.σ h; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs
                  exact hs.symm
                have hp1 : ψ d₁ ≠ d₁ := by
                  rw [hψ_d1]; intro h; apply hb
                  have hs := congrArg M.σ h; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs
                  exact hs.symm
                have hp2 : ¬ (ψ d₀ = d₁ ∧ ψ d₁ = d₀) := by
                  rintro ⟨p, q⟩; apply h2
                  exact ⟨by have hs := congrArg M.σ (hψ_d1 ▸ q); simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs; exact hs.symm,
                         by have hs := congrArg M.σ (hψ_d0 ▸ p); simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs; exact hs.symm⟩
                simp [hp0, hp1, hp2]
              have hvdrop : (M.numVertices : ℤ) - (M'.numVertices : ℤ) = 0 := by
                change (numOrbits M.σ : ℤ) - (numOrbits (spliceOutPair M.σ hne) : ℤ) = 0
                rw [numOrbits_spliceOutPair M.σ hne]
                simp [ha, hb, h2]
              have hfswap : (numOrbits ψ : ℤ) = (M.numFaces : ℤ) + if M.φ.SameCycle d₀ d₁ then 1 else -1 :=
                numOrbits_mul_swap M.φ hne
              rw [ite_eq_left hsc] at hfswap
              have hed : (M'.numEdges : ℤ) + 1 = (M.numEdges : ℤ) := by
                exact_mod_cast M.toCombMap.deleteEdge_numEdges d₀
              have he1 := M.euler_formula_connected hconn hP
              have he2 := M'.euler_formula_connected hconn' hP'
              change (M.numVertices : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ) = 2 at he1
              change (M'.numVertices : ℤ) - (M'.numEdges : ℤ) + (M'.numFaces : ℤ) = 2 at he2
              omega
            exact hlift_merge hconn' hnotφ
          · -- **Non-pendant bridge case:** `M'` has `2` components `c₀, c₁`; `C'` lies completely
            -- in ONE of them (WLOG `c₀`, by swapping `d₀, d₁` if needed!).
            have hbridge_lift : ∀ (p : D), (p = d₀ ∨ p = d₁) →
                ∀ (hp0 : M.σ p ≠ p) (hp1 : M.σ (M.α p) ≠ M.α p)
                  (hp01 : M.σ p ≠ M.α p) (hp10 : M.σ (M.α p) ≠ p)
                  (hcomp_ne : (M.toCombMap.deleteEdge p).compOf ⟨M.σ p, hp0, hp01⟩ ≠
                    (M.toCombMap.deleteEdge p).compOf ⟨M.σ (M.α p), hp10, hp1⟩)
                  (hface_p : M.φ.SameCycle p (M.α p))
                  (hφ_eq_p : ∀ x y : {d : D // d ≠ p ∧ d ≠ M.α p},
                    (M.toCombMap.deleteEdge p).compOf x = (M.toCombMap.deleteEdge p).compOf ⟨M.σ p, hp0, hp01⟩ →
                    (M.toCombMap.deleteEdge p).compOf y = (M.toCombMap.deleteEdge p).compOf ⟨M.σ p, hp0, hp01⟩ →
                    (M.φ.SameCycle x.1 y.1 ↔ (M.toCombMap.deleteEdge p).φ.SameCycle x y))
                  (hφ_p_iff : ∀ x : {d : D // d ≠ p ∧ d ≠ M.α p},
                    (M.toCombMap.deleteEdge p).compOf x = (M.toCombMap.deleteEdge p).compOf ⟨M.σ p, hp0, hp01⟩ →
                    (M.φ.SameCycle p x.1 ↔ (M.toCombMap.deleteEdge p).φ.SameCycle
                      ⟨M.σ⁻¹ p, fun h => by have hs := congrArg M.σ h; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs; exact hp0 hs.symm,
                                fun h => by have hs := congrArg M.σ h; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs; exact hp10 hs.symm⟩ x))
                  (hb_comp : (M.toCombMap.deleteEdge p).compOf
                    ⟨M.σ⁻¹ p, fun h => by have hs := congrArg M.σ h; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs; exact hp0 hs.symm,
                              fun h => by have hs := congrArg M.σ h; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs; exact hp10 hs.symm⟩ =
                    (M.toCombMap.deleteEdge p).compOf ⟨M.σ p, hp0, hp01⟩)
                  (hC_in : ∀ e ∈ C, ∃ hx : e.1 ≠ p ∧ e.1 ≠ M.α p,
                    (M.toCombMap.deleteEdge p).compOf ⟨e.1, hx⟩ =
                    (M.toCombMap.deleteEdge p).compOf ⟨M.σ p, hp0, hp01⟩),
                ∃ U : Finset M.Face, M.IsDualDicutShore U ∧ M.dualOutDarts U = C := by
              intro p hp hp0 hp1 hp01 hp10 hcomp_ne hface_p hφ_eq_p hφ_p_iff hb_comp hC_in
              let Mp := M.toCombMap.deleteEdge p
              let c₀ : Mp.Comp := Mp.compOf ⟨M.σ p, hp0, hp01⟩
              let b₀ : {d : D // d ≠ p ∧ d ≠ M.α p} :=
                ⟨M.σ⁻¹ p, fun h => by have hs := congrArg M.σ h; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs; exact hp0 hs.symm,
                          fun h => by have hs := congrArg M.σ h; simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at hs; exact hp10 hs.symm⟩
              let P₁ : D → Prop := fun d => ∃ hx : d ≠ p ∧ d ≠ M.α p, Mp.compOf ⟨d, hx⟩ = c₀
              have hP1_comp : ∀ d : D, P₁ d → ∀ (hx : d ≠ p ∧ d ≠ M.α p), Mp.compOf ⟨d, hx⟩ = c₀ :=
                fun _ ⟨_, h⟩ _ => h
              have hP1_α : ∀ d : D, P₁ d → P₁ (M.α d) := fun d ⟨hx, hc⟩ => by
                have hαx : M.α d ≠ p ∧ M.α d ≠ M.α p :=
                  ⟨fun h => hx.2 (by simpa [M.α_invol] using congrArg M.α h),
                   fun h => hx.1 (M.α.injective h)⟩
                exact ⟨hαx, (Mp.compOf_α ⟨d, hx⟩).trans hc⟩
              -- Wait: `M.σ` maps `b₀` to `p` and `p` to `σ p`! So `P₁` is NOT closed under `M.σ` directly —
              -- instead use `M₁ := (M.deleteEdge p).compSub c₀`, which IS closed under `Mp.σ` and `Mp.α`!
              let M1_raw := Mp.compSub c₀
              let M1 : OrientedCombMap {x : {d : D // d ≠ p ∧ d ≠ M.α p} // Mp.compOf x = c₀} :=
                { toCombMap := M1_raw
                  dir := fun z => M.dir z.1.1
                  dir_α := fun z => M.dir_α z.1.1 }
              have hconn1 : M1.numComps = 1 := Mp.compSub_numComps c₀
              have hP1_planar : M1.IsPlanarMap :=
                CombMap.isPlanarMap_compSub (CombMap.isPlanarMap_deleteEdge hP p) c₀
              have hlt1 : Fintype.card {x : {d : D // d ≠ p ∧ d ≠ M.α p} // Mp.compOf x = c₀} < n := by
                have h1 : Fintype.card {x : {d : D // d ≠ p ∧ d ≠ M.α p} // Mp.compOf x = c₀} ≤
                    Fintype.card {d : D // d ≠ p ∧ d ≠ M.α p} := Fintype.card_subtype_le _
                have h2 := M.toCombMap.deleteEdge_card p
                omega
              let lift1 : M1.FwdDarts → M.FwdDarts := fun e => ⟨e.1.1.1, e.2⟩
              let C1 : Finset M1.FwdDarts := Finset.univ.filter fun e => lift1 e ∈ C
              have hvert1_iff : ∀ x y : {x : {d : D // d ≠ p ∧ d ≠ M.α p} // Mp.compOf x = c₀},
                  M1.vertOf x = M1.vertOf y ↔ M.vertOf x.1.1 = M.vertOf y.1.1 := by
                intro x y
                simp only [CombMap.vertOf, orbitOf_eq_iff]
                rw [CombMap.restrictSub_sameCycle_iff Mp.σ M1_raw.σ (fun _ => rfl) x y]
                exact spliceOutPair_sameCycle_iff M.σ (M.α_ne p).symm x.1 y.1
              have hface1_iff : ∀ x y : {x : {d : D // d ≠ p ∧ d ≠ M.α p} // Mp.compOf x = c₀},
                  M1.faceOf x = M1.faceOf y ↔ M.faceOf x.1.1 = M.faceOf y.1.1 := by
                intro x y
                simp only [CombMap.faceOf, orbitOf_eq_iff]
                rw [CombMap.restrictSub_sameCycle_iff Mp.φ M1_raw.φ (fun _ => rfl) x y]
                exact (hφ_eq_p x.1 y.1 x.2 y.2).symm
              have hC1_simple : M1.IsSimpleDicycle C1 := by
                obtain ⟨e₁, he₁⟩ := hC.1.1
                obtain ⟨hx₁, hc₁⟩ := hC_in e₁ he₁
                refine ⟨⟨⟨⟨⟨⟨e₁.1, hx₁⟩, hc₁⟩, e₁.2⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₁⟩⟩, fun v' => ?_⟩, fun v' => ?_,
                  fun C'' hsub hdc'' => ?_⟩
                · obtain ⟨x, rfl⟩ := orbitOf_surjective M1.σ v'
                  have h1 : M1.outDegC C1 (M1.vertOf x) = M.outDegC C (M.vertOf x.1.1) :=
                    Finset.card_bij (fun e _ => lift1 e)
                      (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2,
                        (hvert1_iff e.1 x).mp (Finset.mem_filter.mp he).2⟩)
                      (fun _ _ _ _ h => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h))))
                      (fun e he => by
                        rcases Finset.mem_filter.mp he with ⟨heC, hsrc⟩
                        obtain ⟨hx, hc⟩ := hC_in e heC
                        exact ⟨⟨⟨⟨e.1, hx⟩, hc⟩, e.2⟩,
                          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC⟩,
                            (hvert1_iff _ x).mpr hsrc⟩, rfl⟩)
                  have h2 : M1.inDegC C1 (M1.vertOf x) = M.inDegC C (M.vertOf x.1.1) :=
                    Finset.card_bij (fun e _ => lift1 e)
                      (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2,
                        (hvert1_iff (M1.α e.1) x).mp (Finset.mem_filter.mp he).2⟩)
                      (fun _ _ _ _ h => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h))))
                      (fun e he => by
                        rcases Finset.mem_filter.mp he with ⟨heC, htgt⟩
                        obtain ⟨hx, hc⟩ := hC_in e heC
                        exact ⟨⟨⟨⟨e.1, hx⟩, hc⟩, e.2⟩,
                          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC⟩,
                            (hvert1_iff _ x).mpr htgt⟩, rfl⟩)
                  change M1.outDegC C1 (M1.vertOf x) = M1.inDegC C1 (M1.vertOf x)
                  rw [h1, h2, hC.1.2]
                · obtain ⟨x, rfl⟩ := orbitOf_surjective M1.σ v'
                  have h1 : M1.outDegC C1 (M1.vertOf x) = M.outDegC C (M.vertOf x.1.1) :=
                    Finset.card_bij (fun e _ => lift1 e)
                      (fun e he => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2,
                        (hvert1_iff e.1 x).mp (Finset.mem_filter.mp he).2⟩)
                      (fun _ _ _ _ h => Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h))))
                      (fun e he => by
                        rcases Finset.mem_filter.mp he with ⟨heC, hsrc⟩
                        obtain ⟨hx, hc⟩ := hC_in e heC
                        exact ⟨⟨⟨⟨e.1, hx⟩, hc⟩, e.2⟩,
                          Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC⟩,
                            (hvert1_iff _ x).mpr hsrc⟩, rfl⟩)
                  change M1.outDegC C1 (M1.vertOf x) ≤ 1
                  rw [h1]; exact hC.2.1 _
                · have hpush_sub : C''.image lift1 ⊆ C := by
                    intro e he; rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
                    exact (Finset.mem_filter.mp (hsub he')).2
                  have hpush_dc : M.IsDicycle (C''.image lift1) := by
                    refine ⟨hdc''.1.image lift1, fun v => ?_⟩
                    by_cases hex : ∃ x : {x : {d : D // d ≠ p ∧ d ≠ M.α p} // Mp.compOf x = c₀}, M.vertOf x.1.1 = v
                    · obtain ⟨x, rfl⟩ := hex
                      have h1 : M.outDegC (C''.image lift1) (M.vertOf x.1.1) = M1.outDegC C'' (M1.vertOf x) :=
                        Finset.card_bij (fun e he =>
                          ⟨⟨⟨e.1, (hC_in e (hpush_sub (Finset.mem_filter.mp he).1)).choose⟩,
                            (hC_in e (hpush_sub (Finset.mem_filter.mp he).1)).choose_spec⟩, e.2⟩)
                          (fun e he => by
                            rcases Finset.mem_filter.mp he with ⟨heI, hsrc⟩
                            rcases Finset.mem_image.mp heI with ⟨e', he', rfl⟩
                            exact Finset.mem_filter.mpr ⟨he', (hvert1_iff e'.1 x).mpr hsrc⟩)
                          (fun _ _ _ _ h => Subtype.ext (congrArg (fun z => z.1.1.1) h))
                          (fun e' he' => by
                            rcases Finset.mem_filter.mp he' with ⟨he'', hsrc⟩
                            exact ⟨lift1 e', Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e', he'', rfl⟩,
                              (hvert1_iff e'.1 x).mp hsrc⟩, rfl⟩)
                      have h2 : M.inDegC (C''.image lift1) (M.vertOf x.1.1) = M1.inDegC C'' (M1.vertOf x) :=
                        Finset.card_bij (fun e he =>
                          ⟨⟨⟨e.1, (hC_in e (hpush_sub (Finset.mem_filter.mp he).1)).choose⟩,
                            (hC_in e (hpush_sub (Finset.mem_filter.mp he).1)).choose_spec⟩, e.2⟩)
                          (fun e he => by
                            rcases Finset.mem_filter.mp he with ⟨heI, htgt⟩
                            rcases Finset.mem_image.mp heI with ⟨e', he', rfl⟩
                            exact Finset.mem_filter.mpr ⟨he', (hvert1_iff (M1.α e'.1) x).mpr htgt⟩)
                          (fun _ _ _ _ h => Subtype.ext (congrArg (fun z => z.1.1.1) h))
                          (fun e' he' => by
                            rcases Finset.mem_filter.mp he' with ⟨he'', htgt⟩
                            exact ⟨lift1 e', Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e', he'', rfl⟩,
                              (hvert1_iff (M1.α e'.1) x).mp htgt⟩, rfl⟩)
                      rw [h1, h2, hdc''.2]
                    · have h0o : M.outDegC (C''.image lift1) v = 0 := by
                        rw [outDegC, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                        rintro e heI hsrc; rcases Finset.mem_image.mp heI with ⟨e', _, rfl⟩
                        exact hex ⟨e'.1, hsrc⟩
                      have h0i : M.inDegC (C''.image lift1) v = 0 := by
                        rw [inDegC, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                        rintro e heI htgt; rcases Finset.mem_image.mp heI with ⟨e', _, rfl⟩
                        exact hex ⟨M1.α e'.1, htgt⟩
                      rw [h0o, h0i]
                  have hpush_eq : C''.image lift1 = C := hC.2.2 _ hpush_sub hpush_dc
                  ext e'; constructor
                  · exact fun h => hsub h
                  · intro he'
                    rcases Finset.mem_image.mp (hpush_eq.symm ▸ (Finset.mem_filter.mp he').2) with ⟨e'', he'', heq⟩
                    have : e'' = e' := Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) heq)))
                    rwa [← this]
              obtain ⟨U1, hU1, hU1_out⟩ := ih _ hlt1 M1 rfl hconn1 hP1_planar hC1_simple
              let f1 : M1.Face := M1.faceOf ⟨b₀, hb_comp⟩
              let proj : M.Face → M1.Face := fun f =>
                if h : ∃ x : {x : {d : D // d ≠ p ∧ d ≠ M.α p} // Mp.compOf x = c₀}, M.faceOf x.1.1 = f then
                  M1.faceOf h.choose
                else f1
              have hproj_x : ∀ x : {x : {d : D // d ≠ p ∧ d ≠ M.α p} // Mp.compOf x = c₀},
                  proj (M.faceOf x.1.1) = M1.faceOf x := fun x => by
                have hex : ∃ y : {x : {d : D // d ≠ p ∧ d ≠ M.α p} // Mp.compOf x = c₀}, M.faceOf y.1.1 = M.faceOf x.1.1 := ⟨x, rfl⟩
                simp only [proj, hex, ↓reduceDIte]
                exact (hface1_iff hex.choose x).mpr hex.choose_spec
              have hproj_p : proj (M.faceOf p) = f1 := by
                have hex : ∃ x : {x : {d : D // d ≠ p ∧ d ≠ M.α p} // Mp.compOf x = c₀}, M.faceOf x.1.1 = M.faceOf p :=
                  ⟨⟨b₀, hb_comp⟩, orbitOf_eq_iff.mpr ((hφ_p_iff b₀ hb_comp).mpr (Equiv.Perm.SameCycle.refl _ _)).symm⟩
                simp only [proj, hex, ↓reduceDIte]
                apply orbitOf_eq_iff.mpr
                rw [CombMap.restrictSub_sameCycle_iff Mp.φ M1_raw.φ (fun _ => rfl)]
                exact ((hφ_p_iff hex.choose.1 hex.choose.2).mp (orbitOf_eq_iff.mp hex.choose_spec).symm).symm
              have hproj_αp : proj (M.faceOf (M.α p)) = f1 := by
                have heq : M.faceOf (M.α p) = M.faceOf p := orbitOf_eq_iff.mpr hface_p.symm
                rw [heq, hproj_p]
              have hproj_other : ∀ x : {d : D // d ≠ p ∧ d ≠ M.α p}, Mp.compOf x ≠ c₀ →
                  proj (M.faceOf x.1) = f1 := fun x hxc => by
                by_cases hex : ∃ y : {y : {d : D // d ≠ p ∧ d ≠ M.α p} // Mp.compOf y = c₀}, M.faceOf y.1.1 = M.faceOf x.1
                · simp only [proj, hex, ↓reduceDIte]
                  -- `x` (in component `c₁`) shares a face with `y` (in component `c₀`), so that face MUST be `faceOf p`!
                  have hface_px : M.faceOf x.1 = M.faceOf p := by
                    by_contra hne_p
                    have hT_closed : ∀ z : D, M.φ.SameCycle x.1 z →
                        ∃ hz : z ≠ p ∧ z ≠ M.α p, Mp.compOf ⟨z, hz⟩ ≠ c₀ := by
                      intro z hsc
                      obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow M.φ x.1 z).mp hsc
                      have hpow : ∀ r : ℕ, ∃ hz : (M.φ ^ r) x.1 ≠ p ∧ (M.φ ^ r) x.1 ≠ M.α p,
                          Mp.compOf ⟨(M.φ ^ r) x.1, hz⟩ ≠ c₀ := fun r => by
                        induction r with
                        | zero => exact ⟨x.2, hxc⟩
                        | succ r ihr =>
                          obtain ⟨hz, hzc⟩ := ihr
                          rw [pow_succ', Equiv.Perm.mul_apply]
                          have hαz : M.α ((M.φ ^ r) x.1) ≠ p ∧ M.α ((M.φ ^ r) x.1) ≠ M.α p :=
                            ⟨fun h => hz.2 (by simpa [M.α_invol] using congrArg M.α h),
                             fun h => hz.1 (M.α.injective h)⟩
                          have hαc : Mp.compOf ⟨M.α ((M.φ ^ r) x.1), hαz⟩ ≠ c₀ := by
                            rwa [show (⟨M.α ((M.φ ^ r) x.1), hαz⟩ : {d : D // d ≠ p ∧ d ≠ M.α p}) = Mp.α ⟨_, hz⟩ from rfl,
                              Mp.compOf_α]
                          have h0' : M.σ⁻¹ (M.α ((M.φ ^ r) x.1)) ≠ p := fun h => by
                            apply hne_p
                            have hstep : M.φ ((M.φ ^ r) x.1) = p := h
                            exact orbitOf_eq_iff.mpr ((sameCycle_iff_exists_nat_pow M.φ x.1 p).mpr
                              ⟨r + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hstep]⟩)
                          have h1' : M.σ⁻¹ (M.α ((M.φ ^ r) x.1)) ≠ M.α p := fun h => by
                            apply hne_p
                            have hstep : M.φ ((M.φ ^ r) x.1) = M.α p := h
                            have hsc1 : M.φ.SameCycle x.1 (M.α p) :=
                              (sameCycle_iff_exists_nat_pow M.φ x.1 _).mpr ⟨r + 1, by rw [pow_succ', Equiv.Perm.mul_apply, hstep]⟩
                            exact orbitOf_eq_iff.mpr (hsc1.trans hface_p.symm)
                          refine ⟨⟨h0', h1'⟩, ?_⟩
                          have hsc_σ : Mp.σ.SameCycle ⟨M.σ⁻¹ (M.α ((M.φ ^ r) x.1)), h0', h1'⟩ ⟨M.α ((M.φ ^ r) x.1), hαz⟩ :=
                            (spliceOutPair_sameCycle_iff M.σ (M.α_ne p).symm _ _).mpr ⟨1, by simp⟩
                          have hceq := Mp.compOf_eq_iff.mpr (Mp.compRel_of_sameCycle_σ hsc_σ)
                          change Mp.compOf ⟨M.σ⁻¹ (M.α ((M.φ ^ r) x.1)), h0', h1'⟩ ≠ c₀
                          rwa [hceq]
                      rw [← hk]; exact hpow k
                    obtain ⟨hy_ne, hy_nc⟩ := hT_closed hex.choose.1.1 (orbitOf_eq_iff.mp hex.choose_spec).symm
                    exact hy_nc hex.choose.2
                  have : M.faceOf hex.choose.1.1 = M.faceOf p := hex.choose_spec.trans hface_px
                  exact (hface1_iff hex.choose ⟨b₀, hb_comp⟩).mpr (this.trans
                    (orbitOf_eq_iff.mpr ((hφ_p_iff b₀ hb_comp).mpr (Equiv.Perm.SameCycle.refl _ _))))
                · simp only [proj, hex, ↓reduceDIte]
              let U : Finset M.Face := Finset.univ.filter fun f => proj f ∈ U1
              have hmemU_1 : ∀ x : {x : {d : D // d ≠ p ∧ d ≠ M.α p} // Mp.compOf x = c₀},
                  M.faceOf x.1.1 ∈ U ↔ M1.faceOf x ∈ U1 := fun x => by simp [U, hproj_x x]
              refine ⟨U, ⟨?_, ?_, ?_⟩, ?_⟩
              · obtain ⟨f', hf'⟩ := hU1.1; obtain ⟨x, rfl⟩ := orbitOf_surjective M1.φ f'
                exact ⟨M.faceOf x.1.1, (hmemU_1 x).mpr hf'⟩
              · intro hu; obtain ⟨f', hf'⟩ := exists_not_mem_of_ne_univ hU1.2.1
                obtain ⟨x, rfl⟩ := orbitOf_surjective M1.φ f'
                exact hf' ((hmemU_1 x).mp (hu ▸ Finset.mem_univ _))
              · ext e; simp only [dualInDarts, Finset.mem_filter, Finset.mem_univ, true_and,
                  Finset.notMem_empty, iff_false]; rintro ⟨h1, h2⟩
                by_cases hep : e.1 = p ∨ e.1 = M.α p
                · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                  rcases hep with h | h <;> rw [h] at h1 h2
                  · exact h1 (by rw [hproj_p, ← hproj_αp]; exact h2)
                  · exact h1 (by simpa [M.α_invol, hproj_p, hproj_αp] using h2)
                · push Not at hep
                  by_cases hc : Mp.compOf ⟨e.1, hep⟩ = c₀
                  · let e' : M1.FwdDarts := ⟨⟨⟨e.1, hep⟩, hc⟩, e.2⟩
                    have : e' ∈ M1.dualInDarts U1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                      mt (hmemU_1 e'.1).mpr h1, (hmemU_1 (M1.α e'.1)).mp h2⟩
                    rw [hU1.2.2] at this; exact Finset.notMem_empty _ this
                  · simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                    have hαne : M.α e.1 ≠ p ∧ M.α e.1 ≠ M.α p :=
                      ⟨fun h => hep.2 (by simpa [M.α_invol] using congrArg M.α h),
                       fun h => hep.1 (M.α.injective h)⟩
                    have hαnc : Mp.compOf ⟨M.α e.1, hαne⟩ ≠ c₀ := by
                      rwa [show (⟨M.α e.1, hαne⟩ : {d : D // d ≠ p ∧ d ≠ M.α p}) = Mp.α ⟨e.1, hep⟩ from rfl,
                        Mp.compOf_α]
                    rw [hproj_other ⟨e.1, hep⟩ hc] at h1
                    rw [hproj_other ⟨M.α e.1, hαne⟩ hαnc] at h2
                    exact h1 h2
              · ext e; simp only [dualOutDarts, Finset.mem_filter, Finset.mem_univ, true_and]
                by_cases hep : e.1 = p ∨ e.1 = M.α p
                · constructor
                  · rintro ⟨h1, h2⟩; exfalso
                    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                    rcases hep with h | h <;> rw [h] at h1 h2
                    · rw [hproj_p] at h1; rw [hproj_αp] at h2; exact h2 h1
                    · rw [hproj_αp] at h1; rw [show M.α (M.α p) = p from M.α_invol p, hproj_p] at h2; exact h2 h1
                  · intro hCmem; exfalso
                    obtain ⟨hx, _⟩ := hC_in e hCmem
                    exact hep.elim hx.1 hx.2
                · push Not at hep
                  by_cases hc : Mp.compOf ⟨e.1, hep⟩ = c₀
                  · let e' : M1.FwdDarts := ⟨⟨⟨e.1, hep⟩, hc⟩, e.2⟩
                    change M.faceOf e'.1.1.1 ∈ U ∧ M.faceOf (M1.α e'.1).1.1 ∉ U ↔ e ∈ C
                    rw [hmemU_1 e'.1, hmemU_1 (M1.α e'.1)]
                    have hiff : e' ∈ M1.dualOutDarts U1 ↔ e' ∈ C1 := by rw [hU1_out]
                    simp only [dualOutDarts, Finset.mem_filter, Finset.mem_univ, true_and, C1, lift1] at hiff
                    exact hiff
                  · constructor
                    · rintro ⟨h1, h2⟩; exfalso
                      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
                      have hαne : M.α e.1 ≠ p ∧ M.α e.1 ≠ M.α p :=
                        ⟨fun h => hep.2 (by simpa [M.α_invol] using congrArg M.α h),
                         fun h => hep.1 (M.α.injective h)⟩
                      have hαnc : Mp.compOf ⟨M.α e.1, hαne⟩ ≠ c₀ := by
                        rwa [show (⟨M.α e.1, hαne⟩ : {d : D // d ≠ p ∧ d ≠ M.α p}) = Mp.α ⟨e.1, hep⟩ from rfl,
                          Mp.compOf_α]
                      rw [hproj_other ⟨e.1, hep⟩ hc] at h1
                      rw [hproj_other ⟨M.α e.1, hαne⟩ hαnc] at h2
                      exact h2 h1
                    · intro hCmem; exfalso
                      obtain ⟨_, hce⟩ := hC_in e hCmem
                      exact hc hce
            -- Check which component of `M'` contains `C'`!
            -- Since `C'` is a minimal dicycle of `M'`, it lies entirely in a single component of `M'`.
            let c₀ := M'.compOf ⟨M.σ d₀, ha, hs01⟩
            let c₁ := M'.compOf ⟨M.σ d₁, hs10, hb⟩
            -- Every dart in `M'` lies in `c₀` or `c₁` (since `M` is connected!).
            have htwo_comps : ∀ x : {d : D // d ≠ d₀ ∧ d ≠ d₁},
                M'.compOf x = c₀ ∨ M'.compOf x = c₁ := by
              intro x
              have hcard2 : Fintype.card M'.Comp = 2 := by
                change (Fintype.card M.Comp : ℤ) - (Fintype.card M'.Comp : ℤ) = -1 at hcm1
                change Fintype.card M.Comp = 1 at hconn; omega
              have huniv : ({c₀, c₁} : Finset M'.Comp) = Finset.univ :=
                Finset.eq_univ_of_card _ (by rw [Finset.card_pair (show c₀ ≠ c₁ from hc_ne), hcard2])
              have hmem : M'.compOf x ∈ ({c₀, c₁} : Finset M'.Comp) := huniv ▸ Finset.mem_univ _
              simpa using hmem
            -- By minimality of `C'`, either `C' ⊆ c₀` or `C' ⊆ c₁`!
            have hC_split : (∀ e ∈ C, ∃ hx : e.1 ≠ d₀ ∧ e.1 ≠ d₁, M'.compOf ⟨e.1, hx⟩ = c₀) ∨
                            (∀ e ∈ C, ∃ hx : e.1 ≠ d₀ ∧ e.1 ≠ d₁, M'.compOf ⟨e.1, hx⟩ = c₁) := by
              let C₀ : Finset M'.FwdDarts := C'.filter fun e => M'.compOf e.1 = c₀
              have hC0_bal : ∀ v' : M'.Vertex, M'.outDegC C₀ v' = M'.inDegC C₀ v' := by
                intro v'
                obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ v'
                by_cases hx0 : M'.compOf x = c₀
                · have h1 : M'.outDegC C₀ (M'.vertOf x) = M'.outDegC C' (M'.vertOf x) := by
                    unfold outDegC; congr 1; ext e; simp only [Finset.mem_filter]
                    refine ⟨fun h => ⟨(Finset.mem_filter.mp h.1).1, h.2⟩, fun h => ⟨Finset.mem_filter.mpr ⟨h.1, ?_⟩, h.2⟩⟩
                    have := M'.compOf_eq_iff.mpr (M'.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp h.2))
                    rwa [this]
                  have h2 : M'.inDegC C₀ (M'.vertOf x) = M'.inDegC C' (M'.vertOf x) := by
                    unfold inDegC; congr 1; ext e; simp only [Finset.mem_filter]
                    refine ⟨fun h => ⟨(Finset.mem_filter.mp h.1).1, h.2⟩, fun h => ⟨Finset.mem_filter.mpr ⟨h.1, ?_⟩, h.2⟩⟩
                    have := M'.compOf_eq_iff.mpr (M'.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp h.2))
                    rw [← M'.compOf_α e.1, this, hx0]
                  change M'.outDegC C₀ (M'.vertOf x) = M'.inDegC C₀ (M'.vertOf x)
                  rw [h1, h2, hC'_dc.2]
                · have h0o : M'.outDegC C₀ (M'.vertOf x) = 0 := by
                    rw [outDegC, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    intro e he hsrc
                    have hce : M'.compOf e.1 = c₀ := (Finset.mem_filter.mp he).2
                    have := M'.compOf_eq_iff.mpr (M'.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp hsrc))
                    exact hx0 (this.symm.trans hce)
                  have h0i : M'.inDegC C₀ (M'.vertOf x) = 0 := by
                    rw [inDegC, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    intro e he htgt
                    have hce : M'.compOf e.1 = c₀ := (Finset.mem_filter.mp he).2
                    have := M'.compOf_eq_iff.mpr (M'.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp htgt))
                    exact hx0 (this.symm.trans ((M'.compOf_α e.1).trans hce))
                  change M'.outDegC C₀ (M'.vertOf x) = M'.inDegC C₀ (M'.vertOf x)
                  rw [h0o, h0i]
              by_cases hne0 : C₀.Nonempty
              · have heq : C₀ = C' := hC'_simple.2.2 C₀ (Finset.filter_subset _ _) ⟨hne0, hC0_bal⟩
                left; intro e he
                have he' : (⟨⟨e.1, hC_ne0 e he, hC_ne1 e he⟩, e.2⟩ : M'.FwdDarts) ∈ C₀ :=
                  heq.symm ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩
                exact ⟨⟨hC_ne0 e he, hC_ne1 e he⟩, (Finset.mem_filter.mp he').2⟩
              · right; intro e he
                have hnot0 : M'.compOf ⟨e.1, hC_ne0 e he, hC_ne1 e he⟩ ≠ c₀ := fun hc =>
                  hne0 ⟨⟨⟨e.1, hC_ne0 e he, hC_ne1 e he⟩, e.2⟩,
                    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, hc⟩⟩
                exact ⟨⟨hC_ne0 e he, hC_ne1 e he⟩, (htwo_comps ⟨e.1, hC_ne0 e he, hC_ne1 e he⟩).resolve_left hnot0⟩
            rcases hC_split with hC0 | hC1
            · exact hbridge_lift d₀ (Or.inl rfl) ha hb hs01 hs10 hc_ne hface_d hφ_eq_T hφ_d0_iff (hb0_eq ⟨M.σ d₀, ha, hs01⟩ rfl) hC0
            · -- Symmetric case: invoke `deleteEdge_nondeg_dichotomy` on `d₁`!
              have hb' : M.σ d₁ ≠ d₁ := hb
              have ha' : M.σ (M.α d₁) ≠ M.α d₁ := by simpa [d₁, M.α_invol] using ha
              have h2' : ¬ (M.σ d₁ = M.α d₁ ∧ M.σ (M.α d₁) = d₁) := by
                simpa [d₁, M.α_invol, and_comm] using h2
              rcases M.toCombMap.deleteEdge_nondeg_dichotomy d₁ hb' ha' h2' with hc0' |
                ⟨_, hface_d', hs01', hs10', hc_ne', hφ_eq_T', hφ_d0_iff', hb0_eq', _⟩
              · exfalso
                have heq_c : (M.toCombMap.deleteEdge d₁).numComps = M'.numComps := by
                  let e : {d : D // d ≠ d₁ ∧ d ≠ M.α d₁} ≃ {d : D // d ≠ d₀ ∧ d ≠ d₁} :=
                    { toFun := fun x => ⟨x.1, by simpa [d₁, M.α_invol] using x.2.2, x.2.1⟩
                      invFun := fun x => ⟨x.1, x.2.2, by simpa [d₁, M.α_invol] using x.2.1⟩
                      left_inv := fun _ => rfl
                      right_inv := fun _ => rfl }
                  have hσ_eq : ∀ x, e ((M.toCombMap.deleteEdge d₁).σ x) = M'.σ (e x) := fun x => by
                    apply Subtype.ext
                    change (spliceOutPair M.σ (M.α_ne d₁).symm x).1 = (spliceOutPair M.σ hne (e x)).1
                    rw [spliceOutPair_apply_val, spliceOutPair_apply_val]
                    have h1d : M.α d₁ = d₀ := M.α_invol d₀
                    simp only [h1d, e, Equiv.coe_fn_mk]
                    by_cases p0 : M.σ x.1 = d₀
                    · simp only [p0, hne, ite_true, ite_false]
                    · by_cases p1 : M.σ x.1 = d₁
                      · simp only [p1, hne.symm, ite_true, ite_false]
                      · simp only [p0, p1, ite_false]
                  refine Fintype.card_congr
                    { toFun := Quotient.lift (fun x => M'.compOf (e x)) fun x y h =>
                        M'.compOf_eq_iff.mpr (by
                          induction h with
                          | rel u v huv => rcases huv with rfl | rfl; rw [hσ_eq]; exact M'.compRel_σ _; exact M'.compRel_α _
                          | refl u => exact Relation.EqvGen.refl _
                          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
                      invFun := Quotient.lift (fun x => (M.toCombMap.deleteEdge d₁).compOf (e.symm x)) fun x y h =>
                        (M.toCombMap.deleteEdge d₁).compOf_eq_iff.mpr (by
                          induction h with
                          | rel u v huv =>
                            rcases huv with rfl | rfl
                            · rw [show e.symm (M'.σ u) = (M.toCombMap.deleteEdge d₁).σ (e.symm u) from e.injective (by rw [hσ_eq]; simp)]
                              exact (M.toCombMap.deleteEdge d₁).compRel_σ _
                            · rw [show e.symm (M'.α u) = (M.toCombMap.deleteEdge d₁).α (e.symm u) from rfl]
                              exact (M.toCombMap.deleteEdge d₁).compRel_α _
                          | refl u => exact Relation.EqvGen.refl _
                          | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                          | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
                      left_inv := fun c => by obtain ⟨x, rfl⟩ := (M.toCombMap.deleteEdge d₁).compOf_surjective c; simp [CombMap.compOf]
                      right_inv := fun c => by obtain ⟨x, rfl⟩ := M'.compOf_surjective c; simp [CombMap.compOf] }
                change (M.numComps : ℤ) - (M'.numComps : ℤ) = -1 at hcm1
                omega
              · have hC1' : ∀ e ∈ C, ∃ hx : e.1 ≠ d₁ ∧ e.1 ≠ M.α d₁,
                    (M.toCombMap.deleteEdge d₁).compOf ⟨e.1, hx⟩ =
                    (M.toCombMap.deleteEdge d₁).compOf ⟨M.σ d₁, hb', hs01'⟩ := by
                  intro e he
                  obtain ⟨hx, hc⟩ := hC1 e he
                  refine ⟨⟨hx.2, by simpa [d₁, M.α_invol] using hx.1⟩, ?_⟩
                  have hσ_eq : ∀ z : {d : D // d ≠ d₁ ∧ d ≠ M.α d₁},
                      (⟨((M.toCombMap.deleteEdge d₁).σ z).1,
                        by simpa [d₁, M.α_invol] using ((M.toCombMap.deleteEdge d₁).σ z).2.2,
                        ((M.toCombMap.deleteEdge d₁).σ z).2.1⟩ : {d : D // d ≠ d₀ ∧ d ≠ d₁}) =
                      M'.σ ⟨z.1, by simpa [d₁, M.α_invol] using z.2.2, z.2.1⟩ := fun z => by
                    apply Subtype.ext
                    change (spliceOutPair M.σ (M.α_ne d₁).symm z).1 = (spliceOutPair M.σ hne _).1
                    rw [spliceOutPair_apply_val, spliceOutPair_apply_val]
                    have h1d : M.α d₁ = d₀ := M.α_invol d₀
                    simp only [h1d]
                    by_cases p0 : M.σ z.1 = d₀
                    · simp only [p0, hne, ite_true, ite_false]
                    · by_cases p1 : M.σ z.1 = d₁
                      · simp only [p1, hne.symm, ite_true, ite_false]
                      · simp only [p0, p1, ite_false]
                  have hlift : ∀ x y : {d : D // d ≠ d₀ ∧ d ≠ d₁},
                      M'.compRel x y →
                      (M.toCombMap.deleteEdge d₁).compRel
                        ⟨x.1, x.2.2, by simpa [d₁, M.α_invol] using x.2.1⟩
                        ⟨y.1, y.2.2, by simpa [d₁, M.α_invol] using y.2.1⟩ := by
                    intro x y hxy
                    induction hxy with
                    | rel u v huv =>
                      rcases huv with rfl | rfl
                      · have := hσ_eq ⟨u.1, u.2.2, by simpa [d₁, M.α_invol] using u.2.1⟩
                        have heq' : (M.toCombMap.deleteEdge d₁).σ ⟨u.1, u.2.2, by simpa [d₁, M.α_invol] using u.2.1⟩ =
                            ⟨(M'.σ u).1, (M'.σ u).2.2, by simpa [d₁, M.α_invol] using (M'.σ u).2.1⟩ :=
                          Subtype.ext (congrArg (fun w : {d : D // d ≠ d₀ ∧ d ≠ d₁} => w.1) this)
                        rw [← heq']; exact (M.toCombMap.deleteEdge d₁).compRel_σ _
                      · exact (M.toCombMap.deleteEdge d₁).compRel_α _
                    | refl u => exact Relation.EqvGen.refl _
                    | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
                    | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
                  exact (M.toCombMap.deleteEdge d₁).compOf_eq_iff.mpr (hlift ⟨e.1, hx⟩ ⟨M.σ d₁, hs10, hb⟩
                    (M'.compOf_eq_iff.mp hc))
                exact hbridge_lift d₁ (Or.inr rfl) hb' ha' hs01' hs10' hc_ne' hface_d' hφ_eq_T' hφ_d0_iff' (hb0_eq' ⟨M.σ d₁, hb', hs01'⟩ rfl) hC1'

/-- **Exact Genus-0 Dicycle ↔ Minimal Dual Dicut Bijection:**
In a connected planar oriented combinatorial map `M`, an edge subset `C` is a simple primal
directed cycle iff it is an inclusion-minimal dual dicut. -/
theorem planar_dicycle_iff_dual_dicut {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (C : Finset M.FwdDarts) :
    M.IsSimpleDicycle C ↔ M.IsMinDualDicut C := by
  constructor
  · intro hC
    obtain ⟨U, hU, hUout⟩ := exists_dual_dicut_of_simple_dicycle M hconn hP hC
    refine ⟨⟨U, hU, hUout⟩, fun U' hU' hsub => ?_⟩
    exact hC.2.2 (M.dualOutDarts U') hsub (M.dual_dicut_is_dicycle hconn hU')
  · rintro ⟨⟨U, hU, hUout⟩, hmin⟩
    have hdc : M.IsDicycle C := hUout ▸ M.dual_dicut_is_dicycle hconn hU
    obtain ⟨C', hC'sub, hC'simple⟩ := M.exists_simple_dicycle_subset hdc
    obtain ⟨U', hU', hU'out⟩ := exists_dual_dicut_of_simple_dicycle M hconn hP hC'simple
    have heq : C' = C := hU'out ▸ hmin U' hU' (hU'out.symm ▸ hC'sub)
    rwa [← heq]

/-- **Exact Primal Feedback Arc Set ↔ Dual Dijoin Equivalence:**
In a connected planar oriented combinatorial map `M`, `F` hits every simple directed cycle of `M`
iff `F` hits every dual dicut of `dualOrientedMap M`. -/
theorem planar_isFAS_iff_dual_isDijoin {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (F : Finset M.FwdDarts) :
    M.IsFeedbackArcSet F ↔ M.IsDualDijoin F := by
  constructor
  · intro hF U hU
    obtain ⟨C, hCsub, hCsimple⟩ := M.exists_simple_dicycle_subset (M.dual_dicut_is_dicycle hconn hU)
    obtain ⟨e, he⟩ := hF C hCsimple
    exact ⟨e, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp he).1, hCsub (Finset.mem_inter.mp he).2⟩⟩
  · intro hJ C hC
    obtain ⟨U, hU, hUout⟩ := exists_dual_dicut_of_simple_dicycle M hconn hP hC
    rw [← hUout]
    exact hJ U hU

/-- **Exact Acyclicity ↔ No-Dual-Dicut Duality:**
In a connected planar oriented map `M`, deleting `F` leaves no directed cycle iff no dual dicut is
disjoint from `F`. -/
theorem planar_acyclic_iff_dual_no_dicut {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (F : Finset M.FwdDarts) :
    (∀ C : Finset M.FwdDarts, M.IsSimpleDicycle C → ¬ Disjoint F C) ↔
    (∀ U : Finset M.Face, M.IsDualDicutShore U → ¬ Disjoint F (M.dualOutDarts U)) := by
  have h := M.planar_isFAS_iff_dual_isDijoin hconn hP F
  simpa only [IsFeedbackArcSet, IsDualDijoin, Finset.not_disjoint_iff_nonempty_inter] using h

/-- **Exact Disjoint FAS Packing ↔ Dual Disjoint Dijoin Packing Equivalence:**
For every `k : ℕ`, `M` has `k` pairwise edge-disjoint feedback arc sets iff `dualOrientedMap M`
has `k` pairwise edge-disjoint dijoins. -/
theorem planar_disjoint_fas_iff_dual_disjoint_dijoins {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (k : ℕ) :
    (∃ F : Fin k → Finset M.FwdDarts,
      (∀ i, M.IsFeedbackArcSet (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j))) ↔
    (∃ J : Fin k → Finset M.FwdDarts,
      (∀ i, M.IsDualDijoin (J i)) ∧
      (∀ i j, i ≠ j → Disjoint (J i) (J j))) := by
  simp only [M.planar_isFAS_iff_dual_isDijoin hconn hP]

/-- Existence of a `w`-capacitated packing of `k` feedback arc sets in `M`
(per-dart occupancy bound `∑ i, 1[e ∈ F i] ≤ w e`). -/
def HasFASPacking (M : OrientedCombMap D) (w : M.FwdDarts → ℕ) (k : ℕ) : Prop :=
  ∃ F : Fin k → Finset M.FwdDarts,
    (∀ i, M.IsFeedbackArcSet (F i)) ∧
    ∀ e : M.FwdDarts, (∑ i : Fin k, if e ∈ F i then 1 else 0) ≤ w e

/-- Existence of a `w`-capacitated packing of `k` dual dijoins in `M`
(per-dart occupancy bound `∑ i, 1[e ∈ J i] ≤ w e`). -/
def HasDualDijoinPacking (M : OrientedCombMap D) (w : M.FwdDarts → ℕ) (k : ℕ) : Prop :=
  ∃ J : Fin k → Finset M.FwdDarts,
    (∀ i, M.IsDualDijoin (J i)) ∧
    ∀ e : M.FwdDarts, (∑ i : Fin k, if e ∈ J i then 1 else 0) ≤ w e

/-- Existence of a `w`-capacitated packing of `k` inclusion-minimal dual dicuts in `M`. -/
def HasMinDualDicutPacking (M : OrientedCombMap D) (w : M.FwdDarts → ℕ) (k : ℕ) : Prop :=
  ∃ C : Fin k → Finset M.FwdDarts,
    (∀ i, M.IsMinDualDicut (C i)) ∧
    ∀ e : M.FwdDarts, (∑ i : Fin k, if e ∈ C i then 1 else 0) ≤ w e

/-- **Exact Capacitated Occupancy Primal–Dual Equivalence (FAS ↔ Dual Dijoin):**
For EVERY connected planar oriented combinatorial map `M`, EVERY per-dart capacity vector
`w : M.FwdDarts → ℕ`, and EVERY `k : ℕ`, `M` admits a `w`-capacitated packing of `k` feedback
arc sets iff `dualOrientedMap M` admits a `w`-capacitated packing of `k` dual dijoins. -/
theorem planar_capacitated_fas_iff_dual_dijoins {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (w : M.FwdDarts → ℕ) (k : ℕ) :
    M.HasFASPacking w k ↔ M.HasDualDijoinPacking w k := by
  simp only [HasFASPacking, HasDualDijoinPacking, M.planar_isFAS_iff_dual_isDijoin hconn hP]

/-- **Canonical Capacitated Occupancy Primal–Dual Bijection (FAS ≃ Dual Dijoin):**
Type-level bijection intertwining `w`-capacitated `k`-packings of primal feedback arc sets with
`w`-capacitated `k`-packings of dual dijoins. -/
def planarCapacitatedFASDualDijoinEquiv {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (w : M.FwdDarts → ℕ) (k : ℕ) :
    {F : Fin k → Finset M.FwdDarts //
      (∀ i, M.IsFeedbackArcSet (F i)) ∧
      ∀ e : M.FwdDarts, (∑ i : Fin k, if e ∈ F i then 1 else 0) ≤ w e} ≃
    {J : Fin k → Finset M.FwdDarts //
      (∀ i, M.IsDualDijoin (J i)) ∧
      ∀ e : M.FwdDarts, (∑ i : Fin k, if e ∈ J i then 1 else 0) ≤ w e} where
  toFun F := ⟨F.1, fun i => (M.planar_isFAS_iff_dual_isDijoin hconn hP (F.1 i)).mp (F.2.1 i), F.2.2⟩
  invFun J := ⟨J.1, fun i => (M.planar_isFAS_iff_dual_isDijoin hconn hP (J.1 i)).mpr (J.2.1 i), J.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Exact Capacitated Occupancy Primal–Dual Equivalence (Simple Dicycle ↔ Minimal Dual Dicut):** -/
theorem planar_capacitated_dicycle_iff_min_dual_dicut {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (w : M.FwdDarts → ℕ) (k : ℕ) :
    (∃ C : Fin k → Finset M.FwdDarts,
      (∀ i, M.IsSimpleDicycle (C i)) ∧
      ∀ e : M.FwdDarts, (∑ i : Fin k, if e ∈ C i then 1 else 0) ≤ w e) ↔
    M.HasMinDualDicutPacking w k := by
  simp only [HasMinDualDicutPacking, M.planar_dicycle_iff_dual_dicut hconn hP]

/-- **Canonical Capacitated Occupancy Primal–Dual Bijection (Simple Dicycle ≃ Minimal Dual Dicut):** -/
def planarCapacitatedDicycleMinDualDicutEquiv {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (w : M.FwdDarts → ℕ) (k : ℕ) :
    {C : Fin k → Finset M.FwdDarts //
      (∀ i, M.IsSimpleDicycle (C i)) ∧
      ∀ e : M.FwdDarts, (∑ i : Fin k, if e ∈ C i then 1 else 0) ≤ w e} ≃
    {C : Fin k → Finset M.FwdDarts //
      (∀ i, M.IsMinDualDicut (C i)) ∧
      ∀ e : M.FwdDarts, (∑ i : Fin k, if e ∈ C i then 1 else 0) ≤ w e} where
  toFun C := ⟨C.1, fun i => (M.planar_dicycle_iff_dual_dicut hconn hP (C.1 i)).mp (C.2.1 i), C.2.2⟩
  invFun C := ⟨C.1, fun i => (M.planar_dicycle_iff_dual_dicut hconn hP (C.1 i)).mpr (C.2.1 i), C.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! #### Bridge to `DATG.Core.LucchesiYounger` & Planar Younger's Theorem -/

lemma dualMultiDigraph_weaklyConnected {M : OrientedCombMap D} (hconn : M.numComps = 1) :
    WeaklyConnected M.dualMultiDigraph := by
  intro U hU hproper
  obtain ⟨f₁, hf₁⟩ := hU
  obtain ⟨f₂, hf₂⟩ := exists_not_mem_of_ne_univ hproper
  obtain ⟨d₁, hd₁⟩ := orbitOf_surjective M.φ f₁
  obtain ⟨d₂, hd₂⟩ := orbitOf_surjective M.φ f₂
  have hcomp : M.compRel d₁ d₂ := by
    have : Subsingleton M.Comp := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hconn)
    exact M.compOf_eq_iff.mp (Subsingleton.elim _ _)
  have hdual : M.dualMap.compRel d₁ d₂ := (M.dualMap_compRel_iff d₁ d₂).mpr hcomp
  by_contra hneither
  push Not at hneither
  have hα_in : ∀ d : D, M.faceOf d ∈ U ↔ M.faceOf (M.α d) ∈ U := by
    intro d
    by_cases hloop : M.faceOf d = M.faceOf (M.α d)
    · rw [hloop]
    · cases hd : M.dir d
      · have hf : M.dir (M.α d) = true := by rw [M.dir_α, hd]; rfl
        let a : M.NonBridgeDarts := ⟨⟨M.α d, hf⟩, by simpa [M.α_invol] using Ne.symm hloop⟩
        have hno_o : a ∉ outArcs M.dualMultiDigraph U := by rw [hneither.1]; simp
        have hno_i : a ∉ inArcs M.dualMultiDigraph U := by rw [hneither.2]; simp
        simp only [mem_outArcs, mem_inArcs, dualMultiDigraph, a, M.α_invol] at hno_o hno_i
        tauto
      · let a : M.NonBridgeDarts := ⟨⟨d, hd⟩, hloop⟩
        have hno_o : a ∉ outArcs M.dualMultiDigraph U := by rw [hneither.1]; simp
        have hno_i : a ∉ inArcs M.dualMultiDigraph U := by rw [hneither.2]; simp
        simp only [mem_outArcs, mem_inArcs, dualMultiDigraph, a] at hno_o hno_i
        tauto
  have hinv := CombMap.compRel_invariant (M := M.dualMap) (P := fun d => M.faceOf d ∈ U)
    (fun d => by change M.faceOf d ∈ U ↔ M.faceOf (M.φ d) ∈ U; rw [M.faceOf_φ d]) hα_in hdual
  exact hf₂ (hd₂ ▸ hinv.mp (show orbitOf M.φ d₁ ∈ U by rw [hd₁]; exact hf₁))

lemma isDicutShore_dualMultiDigraph_iff (M : OrientedCombMap D) (U : Finset M.Face) :
    IsDicutShore M.dualMultiDigraph U ↔ M.IsDualDicutShore U := by
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [Finset.eq_empty_iff_forall_notMem, mem_inArcs, dualInDarts, Finset.mem_filter,
    Finset.mem_univ, true_and, dualMultiDigraph]
  constructor
  · intro h e ⟨h1, h2⟩
    exact h ⟨e, fun heq => h1 (heq ▸ h2)⟩ ⟨h1, h2⟩
  · intro h a ha; exact h a.1 ha

lemma map_dicut_dualMultiDigraph (M : OrientedCombMap D) (U : Finset M.Face) :
    (dicut M.dualMultiDigraph U).map ⟨Subtype.val, Subtype.val_injective⟩ = M.dualOutDarts U := by
  ext e
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, mem_outArcs, dualOutDarts,
    Finset.mem_filter, Finset.mem_univ, true_and, dualMultiDigraph]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ha
  · intro ⟨h1, h2⟩; exact ⟨⟨e, fun heq => h2 (heq ▸ h1)⟩, ⟨h1, h2⟩, rfl⟩

/-- Minimum `w`-weight of a feedback arc set of `M`. -/
noncomputable def tauFAS (M : OrientedCombMap D) (w : M.FwdDarts → ℕ) : ℕ :=
  sInf {v : ℕ | ∃ F : Finset M.FwdDarts, M.IsFeedbackArcSet F ∧ ∑ e ∈ F, w e = v}

/-- Existence of a `w`-capacitated packing of `k` simple directed cycles in `M`. -/
def HasDicyclePacking (M : OrientedCombMap D) (w : M.FwdDarts → ℕ) (k : ℕ) : Prop :=
  ∃ C : Fin k → Finset M.FwdDarts,
    (∀ i, M.IsSimpleDicycle (C i)) ∧
    ∀ e : M.FwdDarts, (∑ i : Fin k, if e ∈ C i then 1 else 0) ≤ w e

/-- Maximum size of a `w`-capacitated packing of simple directed cycles in `M`. -/
noncomputable def nuDicycle (M : OrientedCombMap D) (w : M.FwdDarts → ℕ) : ℕ :=
  sSup {k : ℕ | M.HasDicyclePacking w k}

/-- Finite family of all simple directed cycles of `M`. -/
noncomputable def simpleDicycles (M : OrientedCombMap D) : Finset (Finset M.FwdDarts) :=
  Finset.univ.filter M.IsSimpleDicycle

/-- Simple directed-cycle–arc incidence matrix of `M`. -/
noncomputable def dicycleMatrix (M : OrientedCombMap D) :
    Matrix {C : Finset M.FwdDarts // C ∈ M.simpleDicycles} M.FwdDarts ℤ :=
  fun C e => if e ∈ C.1 then 1 else 0

/-- Fractional minimum `w`-weight of a feedback arc set (`τ*_fas(M, w)`). -/
noncomputable def tauStarFAS (M : OrientedCombMap D) (w : M.FwdDarts → ℕ) : ℝ :=
  TotalUnimodularity.tauStar M.dicycleMatrix w (fun _ => 1)

/-- Fractional maximum `w`-capacitated packing of simple directed cycles (`ν*_dc(M, w)`). -/
noncomputable def nuStarDicycle (M : OrientedCombMap D) (w : M.FwdDarts → ℕ) : ℝ :=
  TotalUnimodularity.nuStar M.dicycleMatrix w (fun _ => 1)

/-- Weak duality for weighted feedback arc sets vs. capacitated simple directed-cycle packings. -/
lemma dicyclePacking_le_fas (M : OrientedCombMap D) (w : M.FwdDarts → ℕ)
    {F : Finset M.FwdDarts} (hF : M.IsFeedbackArcSet F) {k : ℕ}
    (hpack : M.HasDicyclePacking w k) : k ≤ ∑ e ∈ F, w e := by
  obtain ⟨C, hC, hcap⟩ := hpack
  calc k = ∑ _i : Fin k, (1 : ℕ) := by simp
    _ ≤ ∑ i : Fin k, ∑ e ∈ F, if e ∈ C i then 1 else 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        obtain ⟨e, he⟩ := hF (C i) (hC i)
        rcases Finset.mem_inter.mp he with ⟨heF, heC⟩
        calc (1 : ℕ) = if e ∈ C i then 1 else 0 := by simp [heC]
          _ ≤ ∑ e' ∈ F, if e' ∈ C i then 1 else 0 :=
              Finset.single_le_sum (f := fun e' => if e' ∈ C i then 1 else 0)
                (fun _ _ => Nat.zero_le _) heF
    _ = ∑ e ∈ F, ∑ i : Fin k, if e ∈ C i then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ e ∈ F, w e := Finset.sum_le_sum fun e _ => hcap e

/-- **Planar Younger's Theorem — Weighted Quadruple Minimax (Integral = Fractional):**
In EVERY connected planar oriented combinatorial map `M` (allowing loops, parallel arcs, and
bridges!) and EVERY nonnegative integer edge weight `w : M.FwdDarts → ℕ`:
`τ_fas(M, w) = τ*_fas(M, w) = ν*_dicycle(M, w) = ν_dicycle(M, w)`, attained simultaneously by an
optimal integral feedback arc set `F` and an optimal `w`-capacitated packing of simple directed
cycles. -/
theorem planar_younger_integrality {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (w : M.FwdDarts → ℕ) :
    (M.tauFAS w : ℝ) = M.tauStarFAS w ∧
    M.tauStarFAS w = M.nuStarDicycle w ∧
    M.nuStarDicycle w = (M.nuDicycle w : ℝ) ∧
    ∃ (F : Finset M.FwdDarts) (C : Fin (M.tauFAS w) → Finset M.FwdDarts),
      M.IsFeedbackArcSet F ∧
      ∑ e ∈ F, w e = M.tauFAS w ∧
      (∀ i, M.IsSimpleDicycle (C i)) ∧
      (∀ e : M.FwdDarts, (∑ i : Fin (M.tauFAS w), if e ∈ C i then 1 else 0) ≤ w e) := by
  let Dstar := M.dualMultiDigraph
  let w' : M.NonBridgeDarts → ℕ := fun a => w a.1
  have hW : WeaklyConnected Dstar := M.dualMultiDigraph_weaklyConnected hconn
  have hne : ∀ U : Finset M.Face, IsDicutShore Dstar U → (dicut Dstar U).Nonempty :=
    fun _ hU => dicut_nonempty_of_weaklyConnected hW hU
  obtain ⟨⟨J, y, hJ, hy, _, hsum_eq⟩, hq1, hq2, hq3⟩ := dicut_packing_integrality Dstar w' hne
  let F : Finset M.FwdDarts := J.map ⟨Subtype.val, Subtype.val_injective⟩
  have hF_fas : M.IsFeedbackArcSet F := by
    rw [M.planar_isFAS_iff_dual_isDijoin hconn hP]
    intro U hU
    obtain ⟨a, ha⟩ := hJ U ((M.isDicutShore_dualMultiDigraph_iff U).mpr hU)
    rcases Finset.mem_inter.mp ha with ⟨haJ, haC⟩
    refine ⟨a.1, Finset.mem_inter.mpr ⟨Finset.mem_map.mpr ⟨a, haJ, rfl⟩, ?_⟩⟩
    rw [← M.map_dicut_dualMultiDigraph U]
    exact Finset.mem_map.mpr ⟨a, haC, rfl⟩
  have hF_wt : ∑ e ∈ F, w e = ∑ a ∈ J, w' a := by
    simp [F, w', Finset.sum_map]
  -- Extract `k := ∑ U ∈ dicutShores Dstar, y U` simple directed cycles from the dual dicut packing `y`.
  let k := ∑ U ∈ dicutShores Dstar, y U
  obtain ⟨sh, hsh_mem, hsh_mult⟩ := exists_fn_of_sum_card (dicutShores Dstar) y
  have hpick : ∀ i : Fin k, ∃ C : Finset M.FwdDarts,
      C ⊆ M.dualOutDarts (sh i) ∧ M.IsSimpleDicycle C := fun i =>
    M.exists_simple_dicycle_subset (M.dual_dicut_is_dicycle hconn
      ((M.isDicutShore_dualMultiDigraph_iff (sh i)).mp (mem_dicutShores.mp (hsh_mem i))))
  let Cfam : Fin k → Finset M.FwdDarts := fun i => (hpick i).choose
  have hCfam_sub : ∀ i, Cfam i ⊆ M.dualOutDarts (sh i) := fun i => (hpick i).choose_spec.1
  have hCfam_simple : ∀ i, M.IsSimpleDicycle (Cfam i) := fun i => (hpick i).choose_spec.2
  have hCfam_cap : ∀ e : M.FwdDarts, (∑ i : Fin k, if e ∈ Cfam i then 1 else 0) ≤ w e := by
    intro e
    by_cases hbr : M.faceOf e.1 = M.faceOf (M.α e.1)
    · have hzero : ∀ i : Fin k, e ∉ Cfam i := fun i he => by
        have := hCfam_sub i he
        simp only [dualOutDarts, Finset.mem_filter, Finset.mem_univ, true_and, hbr] at this
        exact this.2 this.1
      simp [hzero]
    · let a : M.NonBridgeDarts := ⟨e, hbr⟩
      calc (∑ i : Fin k, if e ∈ Cfam i then 1 else 0)
          ≤ ∑ i : Fin k, if e ∈ M.dualOutDarts (sh i) then 1 else 0 :=
            Finset.sum_le_sum fun i _ => by
              split_ifs with h1 h2
              · exact le_rfl
              · exact False.elim (h2 (hCfam_sub i h1))
              · exact Nat.zero_le _
              · exact le_rfl
        _ = ∑ i : Fin k, if a ∈ dicut Dstar (sh i) then 1 else 0 :=
            Finset.sum_congr rfl fun i _ => by
              simp [dualOutDarts, mem_outArcs, Dstar, dualMultiDigraph, a]
        _ = ∑ U ∈ dicutShores Dstar, ∑ i ∈ Finset.univ.filter (fun i : Fin k => sh i = U),
              if a ∈ dicut Dstar U then 1 else 0 := by
            rw [← Finset.sum_fiberwise_of_maps_to (g := sh) (fun i _ => hsh_mem i)]
            refine Finset.sum_congr rfl fun U _ => Finset.sum_congr rfl fun i hi => by
              rw [(Finset.mem_filter.mp hi).2]
        _ = ∑ U ∈ dicutShores Dstar, if a ∈ dicut Dstar U then y U else 0 :=
            Finset.sum_congr rfl fun U hU => by
              split_ifs with haU
              · simp only [Finset.sum_const, smul_eq_mul, mul_one]; exact hsh_mult U hU
              · simp
        _ ≤ w' a := hy.2 a
  have hpack_k : M.HasDicyclePacking w k := ⟨Cfam, hCfam_simple, hCfam_cap⟩
  have htau_eq_k : M.tauFAS w = k := by
    apply le_antisymm
    · calc M.tauFAS w ≤ ∑ e ∈ F, w e := Nat.sInf_le ⟨F, hF_fas, rfl⟩
        _ = ∑ a ∈ J, w' a := hF_wt
        _ = k := hsum_eq
    · refine le_csInf ⟨_, F, hF_fas, rfl⟩ ?_
      rintro _ ⟨F', hF', rfl⟩
      exact M.dicyclePacking_le_fas w hF' hpack_k
  have hnu_eq_k : M.nuDicycle w = k := by
    have hbdd : BddAbove {m : ℕ | M.HasDicyclePacking w m} :=
      ⟨∑ e ∈ F, w e, fun _ hm => M.dicyclePacking_le_fas w hF_fas hm⟩
    apply le_antisymm
    · refine csSup_le ⟨k, hpack_k⟩ ?_
      rintro m hm
      calc m ≤ ∑ e ∈ F, w e := M.dicyclePacking_le_fas w hF_fas hm
        _ = k := hF_wt.trans hsum_eq
    · exact le_csSup hbdd hpack_k
  -- LP duality for `dicycleMatrix`.
  have hM_nn : ∀ C e, 0 ≤ M.dicycleMatrix C e := fun C e => by
    dsimp only [dicycleMatrix]; split_ifs <;> norm_num
  have hM_feas : ∀ C : {C : Finset M.FwdDarts // C ∈ M.simpleDicycles},
      0 < (1 : ℕ) → ∃ e : M.FwdDarts, 1 ≤ M.dicycleMatrix C e := by
    intro C _
    obtain ⟨e, he⟩ := (Finset.mem_filter.mp C.2).2.1.1
    exact ⟨e, by simp [dicycleMatrix, he]⟩
  have hLP : M.tauStarFAS w = M.nuStarDicycle w :=
    TotalUnimodularity.lp_packing_covering_duality hM_nn w (fun _ => 1) hM_feas
  -- Bound `tauStarFAS w ≤ tauFAS w` (indicator of `F`) and `nuDicycle w ≤ nuStarDicycle w` (packing `Cfam`).
  have hcov_F : TotalUnimodularity.IsFracCover M.dicycleMatrix (fun _ => 1) (fun e => if e ∈ F then (1 : ℝ) else 0) := by
    refine ⟨fun e => by dsimp only; split_ifs <;> norm_num, fun C => ?_⟩
    obtain ⟨e, he⟩ := hF_fas C.1 (Finset.mem_filter.mp C.2).2
    rcases Finset.mem_inter.mp he with ⟨heF, heC⟩
    have h1 : (M.dicycleMatrix C e : ℝ) * (if e ∈ F then (1 : ℝ) else 0) = 1 := by
      simp [dicycleMatrix, heF, heC]
    rw [Nat.cast_one]
    calc (1 : ℝ) = (M.dicycleMatrix C e : ℝ) * (if e ∈ F then (1 : ℝ) else 0) := h1.symm
      _ ≤ ∑ e' : M.FwdDarts, (M.dicycleMatrix C e' : ℝ) * (if e' ∈ F then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun e' => (M.dicycleMatrix C e' : ℝ) * (if e' ∈ F then (1 : ℝ) else 0))
            (fun e' _ => mul_nonneg (by exact_mod_cast hM_nn C e') (by split_ifs <;> norm_num))
            (Finset.mem_univ e)
  have htauStar_le : M.tauStarFAS w ≤ (k : ℝ) := by
    have hbdd : BddBelow {v : ℝ | ∃ x : M.FwdDarts → ℝ,
        TotalUnimodularity.IsFracCover M.dicycleMatrix (fun _ => 1) x ∧ ∑ e, (w e : ℝ) * x e = v} :=
      ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact Finset.sum_nonneg fun e _ =>
        mul_nonneg (Nat.cast_nonneg _) (hx.1 e)⟩
    have hcost : ∑ e : M.FwdDarts, (w e : ℝ) * (if e ∈ F then (1 : ℝ) else 0) = (k : ℝ) := by
      calc ∑ e : M.FwdDarts, (w e : ℝ) * (if e ∈ F then (1 : ℝ) else 0)
          = ∑ e ∈ F, (w e : ℝ) := by simp [mul_ite]
        _ = ((∑ e ∈ F, w e : ℕ) : ℝ) := by simp
        _ = (k : ℝ) := by exact_mod_cast hF_wt.trans hsum_eq
    exact hcost ▸ csInf_le hbdd ⟨_, hcov_F, rfl⟩
  let zC : {C : Finset M.FwdDarts // C ∈ M.simpleDicycles} → ℝ := fun C =>
    ((Finset.univ.filter fun i : Fin k => Cfam i = C.1).card : ℝ)
  have hzC_pack : TotalUnimodularity.IsFracPacking M.dicycleMatrix w zC := by
    refine ⟨fun _ => Nat.cast_nonneg _, fun e => ?_⟩
    have hsum_nat : (∑ C : {C : Finset M.FwdDarts // C ∈ M.simpleDicycles},
        (if e ∈ C.1 then 1 else 0) * (Finset.univ.filter fun i : Fin k => Cfam i = C.1).card) =
        ∑ i : Fin k, if e ∈ Cfam i then 1 else 0 := by
      have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin k)),
          (⟨Cfam i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCfam_simple i⟩⟩ :
            {C : Finset M.FwdDarts // C ∈ M.simpleDicycles}) ∈ Finset.univ := fun _ _ => Finset.mem_univ _
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun C _ => ?_
      have hfilt : (Finset.univ.filter fun i : Fin k =>
            (⟨Cfam i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCfam_simple i⟩⟩ :
              {C : Finset M.FwdDarts // C ∈ M.simpleDicycles}) = C) =
          Finset.univ.filter fun i : Fin k => Cfam i = C.1 := by
        ext i; simp [Subtype.ext_iff]
      rw [hfilt]
      split_ifs with heC
      · calc 1 * (Finset.univ.filter fun i : Fin k => Cfam i = C.1).card
            = (Finset.univ.filter fun i : Fin k => Cfam i = C.1).card := one_mul _
          _ = ∑ i ∈ Finset.univ.filter (fun i : Fin k => Cfam i = C.1), 1 := by simp
          _ = ∑ i ∈ Finset.univ.filter (fun i : Fin k => Cfam i = C.1), if e ∈ Cfam i then 1 else 0 :=
              Finset.sum_congr rfl fun i hi => by simp [(Finset.mem_filter.mp hi).2, heC]
      · simp only [zero_mul]
        exact (Finset.sum_eq_zero fun i hi => by simp [(Finset.mem_filter.mp hi).2, heC]).symm
    have hL : ∑ C, (M.dicycleMatrix C e : ℝ) * zC C =
        ((∑ C : {C : Finset M.FwdDarts // C ∈ M.simpleDicycles},
          (if e ∈ C.1 then 1 else 0) * (Finset.univ.filter fun i : Fin k => Cfam i = C.1).card : ℕ) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun C _ => by simp [dicycleMatrix, zC]
    rw [hL, hsum_nat]
    exact_mod_cast hCfam_cap e
  have hle_nuStar : (k : ℝ) ≤ M.nuStarDicycle w := by
    have hbdd : BddAbove {v : ℝ | ∃ y' : {C : Finset M.FwdDarts // C ∈ M.simpleDicycles} → ℝ,
        TotalUnimodularity.IsFracPacking M.dicycleMatrix w y' ∧ ∑ C, ((1 : ℕ) : ℝ) * y' C = v} :=
      ⟨∑ e : M.FwdDarts, (w e : ℝ), by
        rintro _ ⟨y', hy', rfl⟩
        have hw := TotalUnimodularity.weak_packing_covering_le (x := fun _ => (1 : ℝ))
          ⟨fun _ => zero_le_one, fun C => by
            obtain ⟨e, he⟩ := hM_feas C Nat.zero_lt_one
            calc ((1 : ℕ) : ℝ) ≤ (M.dicycleMatrix C e : ℝ) * 1 := by
                  rw [Nat.cast_one, mul_one]; exact_mod_cast he
              _ ≤ ∑ e', (M.dicycleMatrix C e' : ℝ) * 1 :=
                  Finset.single_le_sum (f := fun e' => (M.dicycleMatrix C e' : ℝ) * 1)
                    (fun e' _ => mul_nonneg (by exact_mod_cast hM_nn C e') zero_le_one)
                    (Finset.mem_univ e)⟩ hy'
        simpa using hw⟩
    have hval : ∑ C : {C : Finset M.FwdDarts // C ∈ M.simpleDicycles}, ((1 : ℕ) : ℝ) * zC C = (k : ℝ) := by
      have htot : ∑ C : {C : Finset M.FwdDarts // C ∈ M.simpleDicycles},
          (Finset.univ.filter fun i : Fin k => Cfam i = C.1).card = k := by
        have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin k)),
            (⟨Cfam i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCfam_simple i⟩⟩ :
              {C : Finset M.FwdDarts // C ∈ M.simpleDicycles}) ∈ Finset.univ := fun _ _ => Finset.mem_univ _
        have h := Finset.card_eq_sum_card_fiberwise hmaps
        simp only [Finset.card_univ, Fintype.card_fin] at h
        calc ∑ C : {C : Finset M.FwdDarts // C ∈ M.simpleDicycles},
              (Finset.univ.filter fun i : Fin k => Cfam i = C.1).card
            = ∑ b : {C : Finset M.FwdDarts // C ∈ M.simpleDicycles},
              (Finset.univ.filter fun a : Fin k =>
                (⟨Cfam a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCfam_simple a⟩⟩ :
                  {C : Finset M.FwdDarts // C ∈ M.simpleDicycles}) = b).card :=
              Finset.sum_congr rfl fun C _ => congrArg Finset.card (by ext i; simp [Subtype.ext_iff])
          _ = k := h.symm
      simp only [Nat.cast_one, one_mul, zC]
      exact_mod_cast htot
    exact hval ▸ le_csSup hbdd ⟨zC, hzC_pack, rfl⟩
  have h1 : (M.tauFAS w : ℝ) = M.tauStarFAS w := by rw [htau_eq_k]; linarith
  have h3 : M.nuStarDicycle w = (M.nuDicycle w : ℝ) := by rw [hnu_eq_k]; linarith
  refine ⟨h1, hLP, h3, F, fun i => Cfam (i.cast htau_eq_k), hF_fas, hF_wt.trans (hsum_eq.trans htau_eq_k.symm),
    fun i => hCfam_simple _, fun e => ?_⟩
  calc (∑ i : Fin (M.tauFAS w), if e ∈ Cfam (i.cast htau_eq_k) then 1 else 0)
      = ∑ i : Fin k, if e ∈ Cfam i then 1 else 0 :=
        Equiv.sum_comp (finCongr htau_eq_k) (fun i => if e ∈ Cfam i then 1 else 0)
    _ ≤ w e := hCfam_cap e

/-- **Planar Younger's Theorem (Weighted):** `τ_fas(M, w) = ν_dicycle(M, w)` for every connected
planar oriented combinatorial map `M` and every capacity `w : M.FwdDarts → ℕ`. -/
theorem planar_min_fas_eq_max_disjoint_dicycles_weighted {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (w : M.FwdDarts → ℕ) :
    M.tauFAS w = M.nuDicycle w ∧
    ∃ (F : Finset M.FwdDarts) (C : Fin (M.tauFAS w) → Finset M.FwdDarts),
      M.IsFeedbackArcSet F ∧
      ∑ e ∈ F, w e = M.tauFAS w ∧
      (∀ i, M.IsSimpleDicycle (C i)) ∧
      (∀ e : M.FwdDarts, (∑ i : Fin (M.tauFAS w), if e ∈ C i then 1 else 0) ≤ w e) := by
  obtain ⟨h1, h2, h3, F, C, hF, hFw, hC, hcap⟩ := M.planar_younger_integrality hconn hP w
  have heq : M.tauFAS w = M.nuDicycle w := by
    exact_mod_cast (show (M.tauFAS w : ℝ) = (M.nuDicycle w : ℝ) by linarith)
  exact ⟨heq, F, C, hF, hFw, hC, hcap⟩

/-- **CROWN JEWEL — Planar Younger's Theorem (Unweighted, Exact Witness Form):**
In EVERY connected planar oriented combinatorial map `M` (allowing loops, parallel arcs, and
bridges!), the **minimum cardinality of a feedback arc set equals the maximum number of pairwise
edge-disjoint simple directed cycles**, witnessed simultaneously by a minimum feedback arc set `F`
and `|F|` pairwise edge-disjoint simple directed cycles! -/
theorem planar_min_fas_eq_max_disjoint_dicycles {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) :
    M.tauFAS (fun _ => 1) = M.nuDicycle (fun _ => 1) ∧
    ∃ (F : Finset M.FwdDarts) (C : Fin F.card → Finset M.FwdDarts),
      M.IsFeedbackArcSet F ∧
      F.card = M.tauFAS (fun _ => 1) ∧
      (∀ i, M.IsSimpleDicycle (C i)) ∧
      (∀ i j, i ≠ j → Disjoint (C i) (C j)) := by
  obtain ⟨h1, h2, h3, F, C, hF, hFw, hC, hcap⟩ :=
    M.planar_younger_integrality hconn hP (fun _ => 1)
  have heq : M.tauFAS (fun _ => 1) = M.nuDicycle (fun _ => 1) := by
    exact_mod_cast (show (M.tauFAS (fun _ => 1) : ℝ) = (M.nuDicycle (fun _ => 1) : ℝ) by linarith)
  have hcard : F.card = M.tauFAS (fun _ => 1) := by simpa using hFw
  refine ⟨heq, F, fun i => C (i.cast hcard), hF, hcard, fun i => hC _, fun i j hij => ?_⟩
  rw [Finset.disjoint_left]
  intro e hei hej
  have hi' : i.cast hcard ≠ j.cast hcard := fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
  have h2le : 2 ≤ ∑ t : Fin (M.tauFAS (fun _ => 1)), if e ∈ C t then 1 else 0 := by
    calc 2 = (if e ∈ C (i.cast hcard) then 1 else 0) + (if e ∈ C (j.cast hcard) then 1 else 0) := by
            simp [hei, hej]
      _ = ∑ t ∈ ({i.cast hcard, j.cast hcard} : Finset (Fin (M.tauFAS (fun _ => 1)))),
            if e ∈ C t then 1 else 0 :=
          (Finset.sum_pair (f := fun t => if e ∈ C t then 1 else 0) hi').symm
      _ ≤ ∑ t : Fin (M.tauFAS (fun _ => 1)), if e ∈ C t then 1 else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hle1 := hcap e
  omega

end OrientedCombMap

/-! ## Section 6: General Planar Map Primitives & Digraph Bridges -/

namespace CombMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- The underlying simple graph on the vertices of a combinatorial map `M`. -/
def toSimpleGraph (M : CombMap D) : SimpleGraph M.Vertex where
  Adj u v := u ≠ v ∧ ∃ d : D, M.vertOf d = u ∧ M.vertOf (M.α d) = v
  symm := ⟨fun _ _ ⟨hne, d, h1, h2⟩ => ⟨hne.symm, M.α d, h2, by rwa [M.α_invol]⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

lemma toSimpleGraph_adj_iff_of_simple (M : CombMap D) (hS : M.IsSimpleMap) {u v : M.Vertex} :
    M.toSimpleGraph.Adj u v ↔ ∃ d : D, M.vertOf d = u ∧ M.vertOf (M.α d) = v := by
  constructor
  · exact fun h => h.2
  · rintro ⟨d, h1, h2⟩
    refine ⟨fun heq => hS.1 d (h1.trans (heq.trans h2.symm)), d, h1, h2⟩

/-- Component restriction preserves `vertOf` equality. -/
lemma compSub_vertOf_eq_iff (M : CombMap D) (c : M.Comp)
    (x y : {d : D // M.compOf d = c}) :
    (M.compSub c).vertOf x = (M.compSub c).vertOf y ↔ M.vertOf x.1 = M.vertOf y.1 := by
  simp only [CombMap.vertOf, orbitOf_eq_iff]
  exact CombMap.restrictSub_sameCycle_iff M.σ (M.compSub c).σ (fun _ => rfl) x y

/-- Component restriction preserves simplicity. -/
lemma isSimpleMap_compSub (M : CombMap D) (hS : M.IsSimpleMap) (c : M.Comp) :
    (M.compSub c).IsSimpleMap := by
  refine ⟨fun x h => hS.1 x.1 ((M.compSub_vertOf_eq_iff c x ((M.compSub c).α x)).mp h),
    fun x y h1 h2 => Subtype.ext (hS.2 x.1 y.1
      ((M.compSub_vertOf_eq_iff c x y).mp h1)
      ((M.compSub_vertOf_eq_iff c ((M.compSub c).α x) ((M.compSub c).α y)).mp h2))⟩

private lemma σ_fix_of_vertexDeg_le_one {M : CombMap D} {v : M.Vertex}
    (hv : M.vertexDeg v ≤ 1) {d : D} (hd : M.vertOf d = v) : M.σ d = d := by
  have hmem1 : d ∈ Finset.univ.filter fun x => orbitOf M.σ x = v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ d, hd⟩
  have hmem2 : M.σ d ∈ Finset.univ.filter fun x => orbitOf M.σ x = v :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (orbitOf_apply M.σ d).trans hd⟩
  exact Finset.card_le_one.mp hv _ hmem2 _ hmem1

/-- **Global Simple Planar Edge Bound (`E ≤ 3 * V`):**
Every finite simple planar combinatorial map (connected or disconnected, allowing degree-`1`
vertices) satisfies `M.numEdges ≤ 3 * M.numVertices`. -/
theorem simple_planar_numEdges_le_three_mul.{u} :
    ∀ {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      M.IsPlanarMap → M.IsSimpleMap → M.numEdges ≤ 3 * M.numVertices := by
  suffices h : ∀ (n : ℕ) {D : Type u} [Fintype D] [DecidableEq D] (M : CombMap D),
      Fintype.card D = n → M.IsPlanarMap → M.IsSimpleMap → M.numEdges ≤ 3 * M.numVertices from
    fun {D} _ _ M => h (Fintype.card D) M rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D _ _ M hn hP hS
    by_cases hE : IsEmpty D
    · have h0 : M.numEdges = 0 := by
        have := M.two_mul_numEdges_eq_card
        have hc : Fintype.card D = 0 := Fintype.card_eq_zero
        omega
      omega
    · rw [not_isEmpty_iff] at hE
      by_cases hconn : M.numComps = 1
      · by_cases hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v
        · have hb := M.simple_planar_edge_bound hconn hP (M.simple_faceDeg_ge_three hS hmin)
          omega
        · push Not at hmin
          obtain ⟨v, hv⟩ := hmin
          obtain ⟨d₀, hd₀⟩ := orbitOf_surjective M.σ v
          have hσ0 : M.σ d₀ = d₀ := σ_fix_of_vertexDeg_le_one (by omega : M.vertexDeg v ≤ 1) hd₀
          have hne_d0 : d₀ ≠ M.α d₀ := (M.α_ne d₀).symm
          let M' := M.deleteEdge d₀
          have hcard_lt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} < n := by
            have := M.deleteEdge_card d₀; omega
          have hih := ih _ hcard_lt M' rfl (M.isPlanarMap_deleteEdge hP d₀)
            (M.isSimpleMap_deleteEdge hS d₀)
          have hE' : M'.numEdges + 1 = M.numEdges := M.deleteEdge_numEdges d₀
          have hdrop := numOrbits_spliceOutPair M.σ hne_d0
          have hVdrop : M'.numVertices + 1 ≤ M.numVertices := by
            have hdrop' : (M.numVertices : ℤ) - (M'.numVertices : ℤ) =
                if M.σ d₀ = d₀ ∧ M.σ (M.α d₀) = M.α d₀ then 2
                else if (M.σ d₀ = d₀ ∧ M.σ (M.α d₀) ≠ M.α d₀) ∨
                        (M.σ d₀ ≠ d₀ ∧ M.σ (M.α d₀) = M.α d₀) ∨
                        (M.σ d₀ = M.α d₀ ∧ M.σ (M.α d₀) = d₀) then 1
                else 0 := hdrop
            by_cases hfix1 : M.σ (M.α d₀) = M.α d₀
            · rw [ite_eq_left ⟨hσ0, hfix1⟩] at hdrop'; omega
            · rw [ite_eq_right (fun h => hfix1 h.2), ite_eq_left (Or.inl ⟨hσ0, hfix1⟩)] at hdrop'; omega
          omega
      · have hpos_c : 1 ≤ M.numComps := by
          obtain ⟨d₀⟩ := hE
          exact Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
        have hVsum : ∑ c : M.Comp, (M.compSub c).numVertices = M.numVertices :=
          M.sum_compSub_numOrbits M.σ (fun c => (M.compSub c).σ) (fun _ _ => rfl) M.compOf_σ
        have hEsum : ∑ c : M.Comp, (M.compSub c).numEdges = M.numEdges :=
          M.sum_compSub_numOrbits M.α (fun c => (M.compSub c).α) (fun _ _ => rfl) M.compOf_α
        rw [← hEsum, ← hVsum, Finset.mul_sum]
        refine Finset.sum_le_sum fun c _ => ?_
        have hother : ∃ c' : M.Comp, c' ≠ c := by
          by_contra hall; push Not at hall
          have hsub : Subsingleton M.Comp := ⟨fun a b => (hall a).trans (hall b).symm⟩
          have : M.numComps ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
          omega
        obtain ⟨c', hc'ne⟩ := hother
        obtain ⟨d', hd'⟩ := M.compOf_surjective c'
        have hlt : Fintype.card {d : D // M.compOf d = c} < n := by
          rw [← hn]
          exact Fintype.card_lt_of_injective_of_notMem (f := Subtype.val) Subtype.val_injective (b := d')
            fun ⟨x, hx⟩ => hc'ne (hd'.symm.trans ((congrArg M.compOf hx).symm.trans x.2))
        exact ih _ hlt (M.compSub c) rfl (M.isPlanarMap_compSub hP c) (M.isSimpleMap_compSub hS c)

/-- Delete any `α`-invariant dart subset from a planar combinatorial map (not necessarily simple),
preserving planarity, vertex-orbit equivalence on surviving darts, and `α`. -/
lemma deleteEdgeSet_planar_submap :
    ∀ (k : ℕ) {D₀ : Type*} [Fintype D₀] [DecidableEq D₀] (M : CombMap D₀)
      (S : Finset D₀), S.card = k → (∀ d ∈ S, M.α d ∈ S) →
      M.IsPlanarMap →
      ∃ M' : CombMap {d : D₀ // d ∉ S},
        M'.IsPlanarMap ∧
        (∀ x y : {d : D₀ // d ∉ S}, M'.vertOf x = M'.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1) ∧
        (∀ x : {d : D₀ // d ∉ S}, (M'.α x).1 = M.α x.1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro D₀ _ _ M S hcard hSα hP
    by_cases hemp : S = ∅
    · subst hemp
      let e : D₀ ≃ {d : D₀ // d ∉ (∅ : Finset D₀)} :=
        { toFun := fun d => ⟨d, Finset.notMem_empty d⟩
          invFun := fun x => x.1
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let M' : CombMap {d : D₀ // d ∉ (∅ : Finset D₀)} :=
        { α := e.symm.trans (M.α.trans e)
          σ := e.symm.trans (M.σ.trans e)
          α_invol := fun z => Subtype.ext (M.α_invol z.1)
          α_ne := fun z h => M.α_ne z.1 (congrArg Subtype.val h) }
      have hVeq : ∀ x y : {d : D₀ // d ∉ (∅ : Finset D₀)},
          M'.vertOf x = M'.vertOf y ↔ M.vertOf x.1 = M.vertOf y.1 := fun x y => by
        simp only [CombMap.vertOf, orbitOf_eq_iff]
        exact CombMap.restrictSub_sameCycle_iff M.σ M'.σ (fun _ => rfl) x y
      have hφeq : M'.φ = e.symm.trans (M.φ.trans e) := by
        ext z
        have hinv : M'.σ⁻¹ = e.symm.trans (M.σ⁻¹.trans e) :=
          (eq_inv_of_mul_eq_one_right (by ext w; simp [M'])).symm
        change (M'.σ⁻¹ (M'.α z)).1 = M.σ⁻¹ (M.α z.1)
        rw [hinv]; simp [M', e]
      have hV : M'.numVertices = M.numVertices := numOrbits_conj_equiv e M.σ
      have hE : M'.numEdges = M.numEdges := numOrbits_conj_equiv e M.α
      have hF : M'.numFaces = M.numFaces := by
        unfold CombMap.numFaces; rw [hφeq]; exact numOrbits_conj_equiv e M.φ
      have hC : M'.numComps = M.numComps := Fintype.card_congr
        { toFun := Quotient.lift (fun x => M.compOf x.1) fun x y h =>
            M.compOf_eq_iff.mpr (by
              induction h with
              | rel u v huv => rcases huv with rfl | rfl; exact M.compRel_σ u.1; exact M.compRel_α u.1
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih1 => exact Relation.EqvGen.symm _ _ ih1
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          invFun := Quotient.lift (fun d => M'.compOf (e d)) fun x y h =>
            M'.compOf_eq_iff.mpr (by
              induction h with
              | rel u v huv => rcases huv with rfl | rfl; exact M'.compRel_σ (e u); exact M'.compRel_α (e u)
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih1 => exact Relation.EqvGen.symm _ _ ih1
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          left_inv := fun c => by obtain ⟨x, rfl⟩ := M'.compOf_surjective c; rfl
          right_inv := fun c => by obtain ⟨d, rfl⟩ := M.compOf_surjective c; rfl }
      refine ⟨M', ?_, hVeq, fun _ => rfl⟩
      rw [CombMap.IsPlanarMap, CombMap.eulerChar, hV, hE, hF, hC]; exact hP
    · obtain ⟨d₀, hd₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hd₁ : M.α d₀ ∈ S := hSα d₀ hd₀
      let M1 := M.deleteEdge d₀
      have hP1 : M1.IsPlanarMap := CombMap.isPlanarMap_deleteEdge hP d₀
      let S1 : Finset {d : D₀ // d ≠ d₀ ∧ d ≠ M.α d₀} := Finset.univ.filter fun x => x.1 ∈ S
      have hS1_lt : S1.card < k := by
        have hsub : S1.image Subtype.val ⊆ S.erase d₀ := fun d hd => by
          rcases Finset.mem_image.mp hd with ⟨x, hx, rfl⟩
          exact Finset.mem_erase.mpr ⟨x.2.1, (Finset.mem_filter.mp hx).2⟩
        calc S1.card = (S1.image Subtype.val).card := (Finset.card_image_of_injective S1 Subtype.val_injective).symm
          _ ≤ (S.erase d₀).card := Finset.card_le_card hsub
          _ < S.card := Finset.card_erase_lt_of_mem hd₀
          _ = k := hcard
      have hS1α : ∀ x ∈ S1, M1.α x ∈ S1 := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSα x.1 (Finset.mem_filter.mp hx).2⟩
      obtain ⟨M2, hP2, hV2, hα2⟩ := ih S1.card hS1_lt M1 S1 rfl hS1α hP1
      let e : {x : {d : D₀ // d ≠ d₀ ∧ d ≠ M.α d₀} // x ∉ S1} ≃ {d : D₀ // d ∉ S} :=
        { toFun := fun z => ⟨z.1.1, fun h => z.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩
          invFun := fun z => ⟨⟨z.1, fun h => z.2 (h ▸ hd₀), fun h => z.2 (h ▸ hd₁)⟩,
            fun h => z.2 (Finset.mem_filter.mp h).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let M' : CombMap {d : D₀ // d ∉ S} :=
        { α := e.symm.trans (M2.α.trans e)
          σ := e.symm.trans (M2.σ.trans e)
          α_invol := fun z => by
            change e (M2.α (e.symm (e (M2.α (e.symm z))))) = z; simp [M2.α_invol]
          α_ne := fun z h => by
            have := congrArg e.symm h
            simp only [Equiv.trans_apply, Equiv.symm_apply_apply] at this
            exact M2.α_ne (e.symm z) this }
      have hVeq : ∀ x y : {d : D₀ // d ∉ S},
          M'.vertOf x = M'.vertOf y ↔ M2.vertOf (e.symm x) = M2.vertOf (e.symm y) := fun x y => by
        have hpow : ∀ (m : ℕ) (z : {d : D₀ // d ∉ S}),
            (M'.σ ^ m) z = e ((M2.σ ^ m) (e.symm z)) := fun m z => by
          induction m with
          | zero => simp
          | succ m ihm => rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ihm]; simp [M']
        simp only [CombMap.vertOf, orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
        constructor <;> rintro ⟨m, hm⟩
        · exact ⟨m, e.injective (by rw [← hpow m x, hm, Equiv.apply_symm_apply])⟩
        · exact ⟨m, by rw [hpow m x, hm, Equiv.apply_symm_apply]⟩
      have hφeq : M'.φ = e.symm.trans (M2.φ.trans e) := by
        ext z
        have hinv : M'.σ⁻¹ = e.symm.trans (M2.σ⁻¹.trans e) :=
          (eq_inv_of_mul_eq_one_right (by ext w; simp [M'])).symm
        change (M'.σ⁻¹ (M'.α z)).1 = (e (M2.σ⁻¹ (M2.α (e.symm z)))).1
        rw [hinv]; simp [M']
      have hV : M'.numVertices = M2.numVertices := numOrbits_conj_equiv e M2.σ
      have hE : M'.numEdges = M2.numEdges := numOrbits_conj_equiv e M2.α
      have hF : M'.numFaces = M2.numFaces := by
        unfold CombMap.numFaces; rw [hφeq]; exact numOrbits_conj_equiv e M2.φ
      have hC : M'.numComps = M2.numComps := Fintype.card_congr
        { toFun := Quotient.lift (fun x => M2.compOf (e.symm x)) fun x y h =>
            M2.compOf_eq_iff.mpr (by
              induction h with
              | rel u v huv =>
                rcases huv with rfl | rfl
                · rw [show e.symm (M'.σ u) = M2.σ (e.symm u) from by simp [M']]; exact M2.compRel_σ _
                · rw [show e.symm (M'.α u) = M2.α (e.symm u) from by simp [M']]; exact M2.compRel_α _
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih1 => exact Relation.EqvGen.symm _ _ ih1
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          invFun := Quotient.lift (fun x => M'.compOf (e x)) fun x y h =>
            M'.compOf_eq_iff.mpr (by
              induction h with
              | rel u v huv =>
                rcases huv with rfl | rfl
                · rw [show e (M2.σ u) = M'.σ (e u) from by simp [M']]; exact M'.compRel_σ _
                · rw [show e (M2.α u) = M'.α (e u) from by simp [M']]; exact M'.compRel_α _
              | refl _ => exact Relation.EqvGen.refl _
              | symm _ _ _ ih1 => exact Relation.EqvGen.symm _ _ ih1
              | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
          left_inv := fun c => by obtain ⟨x, rfl⟩ := M'.compOf_surjective c; change M'.compOf (e (e.symm x)) = M'.compOf x; simp
          right_inv := fun c => by obtain ⟨x, rfl⟩ := M2.compOf_surjective c; change M2.compOf (e.symm (e x)) = M2.compOf x; simp }
      refine ⟨M', ?_, fun x y => ?_, fun x => congrArg Subtype.val (hα2 (e.symm x))⟩
      · rw [CombMap.IsPlanarMap, CombMap.eulerChar, hV, hE, hF, hC]; exact hP2
      · rw [hVeq x y, hV2 (e.symm x) (e.symm y), M.deleteEdge_vertOf_eq_iff d₀]; rfl

/-- Every face in a simple, triangle-free combinatorial map with minimum vertex degree `≥ 2` has
degree `≥ 4`. -/
lemma triangleFree_faceDeg_ge_four {D₀ : Type*} [Fintype D₀] [DecidableEq D₀]
    (M : CombMap D₀) (hS : M.IsSimpleMap)
    (htf : ∀ d₁ d₂ d₃ : D₀,
      M.vertOf (M.α d₁) = M.vertOf d₂ →
      M.vertOf (M.α d₂) = M.vertOf d₃ →
      M.vertOf (M.α d₃) ≠ M.vertOf d₁)
    (hmin : ∀ v : M.Vertex, 2 ≤ M.vertexDeg v) (f : M.Face) : 4 ≤ M.faceDeg f := by
  have hge3 := M.simple_faceDeg_ge_three hS hmin f
  by_contra hlt4
  have h3 : M.faceDeg f = 3 := by omega
  obtain ⟨d, rfl⟩ := orbitOf_surjective M.φ f
  let d1 := M.φ d
  let d2 := M.φ d1
  have hv12 : M.vertOf (M.α d) = M.vertOf d1 := by
    have hα : M.α d = M.σ d1 := by simp [d1, CombMap.φ_apply]
    rw [hα, M.vertOf_σ]
  have hv23 : M.vertOf (M.α d1) = M.vertOf d2 := by
    have hα : M.α d1 = M.σ d2 := by simp [d2, CombMap.φ_apply]
    rw [hα, M.vertOf_σ]
  have hne01 : d ≠ d1 := by
    intro h; have hα : M.α d = M.σ d := by have := congrArg M.σ h; simpa [d1, CombMap.φ_apply] using this.symm
    exact hS.1 d (by rw [hα, M.vertOf_σ])
  have hne02 : d ≠ d2 := by
    intro h
    have hα' : M.α d1 = M.σ d := by have := congrArg M.σ h; simpa [d2, CombMap.φ_apply] using this.symm
    have hhead : M.vertOf (M.α d1) = M.vertOf d := by rw [hα', M.vertOf_σ]
    have heq : d1 = M.α d := hS.2 d1 (M.α d) hv12.symm (by simpa [M.α_invol] using hhead)
    have hfix : M.σ (M.α d) = M.α d := by
      have := congrArg M.σ heq; have hφ' : M.σ d1 = M.α d := by simp [d1, CombMap.φ_apply]
      rw [hφ'] at this; exact this.symm
    have hset : (Finset.univ.filter fun x => orbitOf M.σ x = M.vertOf (M.α d)) = {M.α d} := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        CombMap.vertOf, orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
      constructor
      · rintro ⟨m, hm⟩
        have hpow : ∀ k : ℕ, (M.σ ^ k) (M.α d) = M.α d := fun k => by
          induction k with | zero => simp | succ k ihk => rw [pow_succ', Equiv.Perm.mul_apply, ihk, hfix]
        obtain ⟨r, hr⟩ := (sameCycle_iff_exists_nat_pow M.σ (M.α d) x).mp
          (((sameCycle_iff_exists_nat_pow M.σ x (M.α d)).mpr ⟨m, hm⟩).symm)
        exact hr.symm.trans (hpow r)
      · rintro rfl; exact ⟨0, by simp⟩
    have hd1 : M.vertexDeg (M.vertOf (M.α d)) = 1 := by
      unfold CombMap.vertexDeg orbitSize; rw [hset]; simp
    have := hmin (M.vertOf (M.α d)); omega
  have hne12 : d1 ≠ d2 := fun h => hne01 (M.φ.injective h)
  have htri : ({d, d1, d2} : Finset D₀) ⊆
      Finset.univ.filter fun x => orbitOf M.φ x = M.faceOf d := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hx with rfl | rfl | rfl
    · rfl
    · exact orbitOf_apply M.φ d
    · exact (orbitOf_apply M.φ d1).trans (orbitOf_apply M.φ d)
  have hcard3 : ({d, d1, d2} : Finset D₀).card = 3 := by
    rw [Finset.card_insert_of_notMem (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02⟩),
      Finset.card_pair hne12]
  have hEq : ({d, d1, d2} : Finset D₀) = Finset.univ.filter fun x => orbitOf M.φ x = M.faceOf d :=
    Finset.eq_of_subset_of_card_le htri (by
      have hfd : M.faceDeg (M.faceOf d) = 3 := h3
      show M.faceDeg (M.faceOf d) ≤ ({d, d1, d2} : Finset D₀).card
      rw [hcard3, hfd])
  have hφd2_mem : M.φ d2 ∈ ({d, d1, d2} : Finset D₀) := by
    rw [hEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (orbitOf_apply M.φ d2).trans ((orbitOf_apply M.φ d1).trans (orbitOf_apply M.φ d))⟩
  have hφd2_eq : M.φ d2 = d := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hφd2_mem
    rcases hφd2_mem with h | h | h
    · exact h
    · exact absurd (M.φ.injective h) hne02.symm
    · exact absurd (M.φ.injective h) hne12.symm
  have hv31 : M.vertOf (M.α d2) = M.vertOf d := by
    have hα2 : M.α d2 = M.σ d := by have := congrArg M.σ hφd2_eq; simpa [CombMap.φ_apply] using this
    rw [hα2, M.vertOf_σ]
  exact htf d d1 d2 hv12 hv23 hv31

/-- **Nonplanarity of `K_{3,3}`:**
No planar combinatorial map contains 3 vertices on side `A` and 3 distinct vertices on side `B`
with an edge joining every `a ∈ A` to every `b ∈ B`. -/
theorem planar_k33_free {M : CombMap D} (hP : M.IsPlanarMap)
    (a b : Fin 3 → M.Vertex)
    (ha_inj : Function.Injective a) (hb_inj : Function.Injective b)
    (hdisj : ∀ i j : Fin 3, a i ≠ b j)
    (hedge : ∀ i j : Fin 3, ∃ d : D, M.vertOf d = a i ∧ M.vertOf (M.α d) = b j) : False := by
  let rep : Fin 3 × Fin 3 → D := fun p => (hedge p.1 p.2).choose
  have hrep_s : ∀ p, M.vertOf (rep p) = a p.1 := fun p => (hedge p.1 p.2).choose_spec.1
  have hrep_t : ∀ p, M.vertOf (M.α (rep p)) = b p.2 := fun p => (hedge p.1 p.2).choose_spec.2
  let kept : Finset D := (Finset.univ.image rep) ∪ (Finset.univ.image fun p => M.α (rep p))
  have hkept_α : ∀ d ∈ kept, M.α d ∈ kept := by
    intro d hd; rcases Finset.mem_union.mp hd with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨p, _, rfl⟩
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
    · rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩
      rw [M.α_invol]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩)
  let delSet : Finset D := Finset.univ \ kept
  have hdel_α : ∀ d ∈ delSet, M.α d ∈ delSet := fun d hd => by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hk => ?_⟩
    exact (Finset.mem_sdiff.mp hd).2 (by simpa [M.α_invol] using hkept_α (M.α d) hk)
  obtain ⟨M', hP', hV', hα'⟩ := deleteEdgeSet_planar_submap delSet.card M delSet rfl hdel_α hP
  have hmem_kept : ∀ d : D, d ∉ delSet ↔ d ∈ kept := fun d => by simp [delSet]
  have hdisj_img : Disjoint (Finset.univ.image rep) (Finset.univ.image fun p => M.α (rep p)) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    rcases Finset.mem_image.mp h1 with ⟨p, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨q, _, heq⟩
    have hv1 : M.vertOf (rep p) = a p.1 := hrep_s p
    have hv2 : M.vertOf (M.α (rep q)) = b q.2 := hrep_t q
    rw [heq] at hv2; exact hdisj p.1 q.2 (hv1.symm.trans hv2)
  have hrep_inj : Function.Injective rep := fun p q h => by
    have h1 : a p.1 = a q.1 := by rw [← hrep_s p, h, hrep_s q]
    have h2 : b p.2 = b q.2 := by rw [← hrep_t p, h, hrep_t q]
    exact Prod.ext (ha_inj h1) (hb_inj h2)
  have hkept_card : kept.card = 18 := by
    have hinj2 : Function.Injective (fun p : Fin 3 × Fin 3 => M.α (rep p)) :=
      fun p q h => hrep_inj (M.α.injective h)
    rw [Finset.card_union_of_disjoint hdisj_img,
      Finset.card_image_of_injective _ hrep_inj,
      Finset.card_image_of_injective _ hinj2]
    simp
  have hD'_card : Fintype.card {d : D // d ∉ delSet} = 18 := by
    have hfilt : (Finset.univ.filter fun d : D => d ∉ delSet) = kept := by ext d; simp [hmem_kept]
    calc Fintype.card {d : D // d ∉ delSet}
        = (Finset.univ.filter fun d : D => d ∉ delSet).card := Fintype.card_subtype _
      _ = kept.card := congrArg Finset.card hfilt
      _ = 18 := hkept_card
  have hE' : M'.numEdges = 9 := by
    have hh := M'.sum_vertex_deg_eq_two_edges
    have hsum : ∑ v : M'.Vertex, M'.vertexDeg v = Fintype.card {d : D // d ∉ delSet} :=
      sum_orbitSize_eq_card M'.σ
    omega
  let dA : Fin 3 → {d : D // d ∉ delSet} := fun i =>
    ⟨rep (i, 0), (hmem_kept _).mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, 0), Finset.mem_univ _, rfl⟩))⟩
  let dB : Fin 3 → {d : D // d ∉ delSet} := fun j =>
    ⟨M.α (rep (0, j)), (hmem_kept _).mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(0, j), Finset.mem_univ _, rfl⟩))⟩
  let vmap : Fin 3 ⊕ Fin 3 → M'.Vertex
    | Sum.inl i => M'.vertOf (dA i)
    | Sum.inr j => M'.vertOf (dB j)
  have hvmap_bij : Function.Bijective vmap := by
    refine ⟨fun x y hxy => ?_, fun v => ?_⟩
    · rcases x with i | i <;> rcases y with j | j
      · have := (hV' (dA i) (dA j)).mp hxy; simp only [dA, hrep_s] at this; exact congrArg Sum.inl (ha_inj this)
      · have := (hV' (dA i) (dB j)).mp hxy; simp only [dA, dB, hrep_s, hrep_t] at this; exact absurd this (hdisj i j)
      · have := (hV' (dB i) (dA j)).mp hxy; simp only [dA, dB, hrep_s, hrep_t] at this; exact absurd this.symm (hdisj j i)
      · have := (hV' (dB i) (dB j)).mp hxy; simp only [dB, hrep_t] at this; exact congrArg Sum.inr (hb_inj this)
    · obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ v
      rcases Finset.mem_union.mp ((hmem_kept x.1).mp x.2) with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨p, _, hp⟩
        refine ⟨Sum.inl p.1, (hV' (dA p.1) x).mpr ?_⟩
        simp only [dA, ← hp, hrep_s]
      · rcases Finset.mem_image.mp h2 with ⟨p, _, hp⟩
        refine ⟨Sum.inr p.2, (hV' (dB p.2) x).mpr ?_⟩
        simp only [dB, ← hp, hrep_t]
  have hV'_card : M'.numVertices = 6 := by
    have := Fintype.card_congr (Equiv.ofBijective vmap hvmap_bij)
    simpa [CombMap.numVertices, numOrbits] using this.symm
  have hM'_simple : M'.IsSimpleMap := by
    have hloop' : ∀ x : {d : D // d ∉ delSet}, M.vertOf x.1 ≠ M.vertOf (M.α x.1) := fun x => by
      rcases Finset.mem_union.mp ((hmem_kept x.1).mp x.2) with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨p, _, hp⟩
        rw [← hp, hrep_s, hrep_t]; exact hdisj p.1 p.2
      · rcases Finset.mem_image.mp h2 with ⟨p, _, hp⟩
        rw [← hp, M.α_invol, hrep_t, hrep_s]; exact (hdisj p.1 p.2).symm
    refine ⟨fun x h => hloop' x (by rw [← hα' x]; exact (hV' x (M'.α x)).mp h),
      fun x y h1 h2 => Subtype.ext ?_⟩
    have hv1 : M.vertOf x.1 = M.vertOf y.1 := (hV' x y).mp h1
    have hv2 : M.vertOf (M.α x.1) = M.vertOf (M.α y.1) := by
      have := (hV' (M'.α x) (M'.α y)).mp h2; rwa [hα' x, hα' y] at this
    rcases Finset.mem_union.mp ((hmem_kept x.1).mp x.2) with hx1 | hx2 <;>
    rcases Finset.mem_union.mp ((hmem_kept y.1).mp y.2) with hy1 | hy2
    · rcases Finset.mem_image.mp hx1 with ⟨p, _, hp⟩
      rcases Finset.mem_image.mp hy1 with ⟨q, _, hq⟩
      rw [← hp, ← hq, hrep_s, hrep_s] at hv1
      rw [← hp, ← hq, hrep_t, hrep_t] at hv2
      rw [← hp, ← hq, Prod.ext (ha_inj hv1) (hb_inj hv2)]
    · rcases Finset.mem_image.mp hx1 with ⟨p, _, hp⟩
      rcases Finset.mem_image.mp hy2 with ⟨q, _, hq⟩
      rw [← hp, ← hq, hrep_s, hrep_t] at hv1; exact absurd hv1 (hdisj p.1 q.2)
    · rcases Finset.mem_image.mp hx2 with ⟨p, _, hp⟩
      rcases Finset.mem_image.mp hy1 with ⟨q, _, hq⟩
      rw [← hp, ← hq, hrep_t, hrep_s] at hv1; exact absurd hv1.symm (hdisj q.1 p.2)
    · rcases Finset.mem_image.mp hx2 with ⟨p, _, hp⟩
      rcases Finset.mem_image.mp hy2 with ⟨q, _, hq⟩
      rw [← hp, ← hq, hrep_t, hrep_t] at hv1
      rw [← hp, ← hq, M.α_invol, M.α_invol, hrep_s, hrep_s] at hv2
      rw [← hp, ← hq, Prod.ext (ha_inj hv2) (hb_inj hv1)]
  let isA : {d : D // d ∉ delSet} → Prop := fun x => x.1 ∈ Finset.univ.image rep
  have hbip : ∀ x : {d : D // d ∉ delSet}, isA (M'.α x) ↔ ¬ isA x := fun x => by
    constructor
    · intro h1 h2
      have hα_in : M.α x.1 ∈ Finset.univ.image rep := by simpa [isA, hα' x] using h1
      exact Finset.disjoint_left.mp hdisj_img hα_in
        (by rcases Finset.mem_image.mp h2 with ⟨p, _, hp⟩
            exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, by rw [hp]⟩)
    · intro hnot
      rcases Finset.mem_union.mp ((hmem_kept x.1).mp x.2) with h1 | h2
      · exact absurd h1 hnot
      · rcases Finset.mem_image.mp h2 with ⟨p, _, hp⟩
        simp only [isA, hα' x, ← hp, M.α_invol]
        exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩
  have hM'_tf : ∀ d₁ d₂ d₃ : {d : D // d ∉ delSet},
      M'.vertOf (M'.α d₁) = M'.vertOf d₂ →
      M'.vertOf (M'.α d₂) = M'.vertOf d₃ →
      M'.vertOf (M'.α d₃) ≠ M'.vertOf d₁ := by
    intro d₁ d₂ d₃ h12 h23 h31
    have hc : ∀ x y, M'.vertOf x = M'.vertOf y → (isA x ↔ isA y) := fun x y hv => by
      have hvM := (hV' x y).mp hv
      rcases Finset.mem_union.mp ((hmem_kept x.1).mp x.2) with hx1 | hx2 <;>
      rcases Finset.mem_union.mp ((hmem_kept y.1).mp y.2) with hy1 | hy2
      · exact ⟨fun _ => hy1, fun _ => hx1⟩
      · rcases Finset.mem_image.mp hx1 with ⟨p, _, hp⟩; rcases Finset.mem_image.mp hy2 with ⟨q, _, hq⟩
        rw [← hp, ← hq, hrep_s, hrep_t] at hvM; exact absurd hvM (hdisj p.1 q.2)
      · rcases Finset.mem_image.mp hx2 with ⟨p, _, hp⟩; rcases Finset.mem_image.mp hy1 with ⟨q, _, hq⟩
        rw [← hp, ← hq, hrep_t, hrep_s] at hvM; exact absurd hvM.symm (hdisj q.1 p.2)
      · exact ⟨fun hx => absurd hx fun h => Finset.disjoint_left.mp hdisj_img h hx2,
               fun hy => absurd hy fun h => Finset.disjoint_left.mp hdisj_img h hy2⟩
    have s1 := (hbip d₁).symm.trans (hc (M'.α d₁) d₂ h12)
    have s2 := (hbip d₂).symm.trans (hc (M'.α d₂) d₃ h23)
    have s3 := (hbip d₃).symm.trans (hc (M'.α d₃) d₁ h31)
    exact (by
      intro P Q R h1 h2 h3
      by_cases hP : P <;> by_cases hQ : Q <;> by_cases hR : R <;> simp_all
      : ∀ P Q R : Prop, (¬P ↔ Q) → (¬Q ↔ R) → (¬R ↔ P) → False) _ _ _ s1 s2 s3
  have hmin2 : ∀ v : M'.Vertex, 2 ≤ M'.vertexDeg v := by
    intro v
    obtain ⟨x, rfl⟩ := hvmap_bij.2 v
    rcases x with i | j
    · let y0 : {d : D // d ∉ delSet} := ⟨rep (i, 0), (hmem_kept _).mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, 0), Finset.mem_univ _, rfl⟩))⟩
      let y1 : {d : D // d ∉ delSet} := ⟨rep (i, 1), (hmem_kept _).mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, 1), Finset.mem_univ _, rfl⟩))⟩
      have hne : y0 ≠ y1 := fun h => by
        have := congrArg (fun z : {d : D // d ∉ delSet} => M.vertOf (M.α z.1)) h
        simp only [y0, y1, hrep_t] at this; exact absurd (hb_inj this) (by decide)
      have hsub : ({y0, y1} : Finset {d : D // d ∉ delSet}) ⊆
          Finset.univ.filter fun w => orbitOf M'.σ w = vmap (Sum.inl i) := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | h
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hV' y0 (dA i)).mpr (by simp [y0, dA, hrep_s])⟩
        · rw [Finset.mem_singleton.mp h]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hV' y1 (dA i)).mpr (by simp [y1, dA, hrep_s])⟩
      calc 2 = ({y0, y1} : Finset _).card := (Finset.card_pair hne).symm
        _ ≤ M'.vertexDeg (vmap (Sum.inl i)) := Finset.card_le_card hsub
    · let y0 : {d : D // d ∉ delSet} := ⟨M.α (rep (0, j)), (hmem_kept _).mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(0, j), Finset.mem_univ _, rfl⟩))⟩
      let y1 : {d : D // d ∉ delSet} := ⟨M.α (rep (1, j)), (hmem_kept _).mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(1, j), Finset.mem_univ _, rfl⟩))⟩
      have hne : y0 ≠ y1 := fun h => by
        have := congrArg (fun z : {d : D // d ∉ delSet} => M.vertOf (M.α z.1)) h
        simp only [y0, y1, M.α_invol, hrep_s] at this; exact absurd (ha_inj this) (by decide)
      have hsub : ({y0, y1} : Finset {d : D // d ∉ delSet}) ⊆
          Finset.univ.filter fun w => orbitOf M'.σ w = vmap (Sum.inr j) := by
        intro w hw; rcases Finset.mem_insert.mp hw with rfl | h
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hV' y0 (dB j)).mpr (by simp [y0, dB, hrep_t])⟩
        · rw [Finset.mem_singleton.mp h]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hV' y1 (dB j)).mpr (by simp [y1, dB, hrep_t])⟩
      calc 2 = ({y0, y1} : Finset _).card := (Finset.card_pair hne).symm
        _ ≤ M'.vertexDeg (vmap (Sum.inr j)) := Finset.card_le_card hsub
  have hconn' : M'.numComps = 1 := by
    have hcomp_v : ∀ x y : {d : D // d ∉ delSet}, M'.vertOf x = M'.vertOf y → M'.compRel x y :=
      fun x y h => M'.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp h)
    have hsub : Subsingleton M'.Comp := ⟨fun c1 c2 => by
      obtain ⟨x1, rfl⟩ := M'.compOf_surjective c1
      obtain ⟨x2, rfl⟩ := M'.compOf_surjective c2
      have hto0 : ∀ x : {d : D // d ∉ delSet}, M'.compRel x (dA 0) := fun x => by
        obtain ⟨s, hs⟩ := hvmap_bij.2 (M'.vertOf x)
        have h1 : M'.compRel x (match s with | Sum.inl i => dA i | Sum.inr j => dB j) := by
          cases s <;> exact hcomp_v _ _ hs.symm
        refine Relation.EqvGen.trans _ _ _ h1 ?_
        cases s with
        | inl i =>
          let e1 : {d : D // d ∉ delSet} := ⟨rep (i, 0), (hmem_kept _).mpr (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, 0), Finset.mem_univ _, rfl⟩))⟩
          let e2 : {d : D // d ∉ delSet} := ⟨M.α (rep (0, 0)), (hmem_kept _).mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(0, 0), Finset.mem_univ _, rfl⟩))⟩
          exact Relation.EqvGen.trans _ _ _ (hcomp_v (dA i) e1 ((hV' _ _).mpr (by simp [dA, e1, hrep_s])))
            (Relation.EqvGen.trans _ _ _ (M'.compRel_α e1)
              (Relation.EqvGen.trans _ _ _ (hcomp_v (M'.α e1) e2 ((hV' _ _).mpr (by simp [hα', e1, e2, hrep_t])))
                (Relation.EqvGen.trans _ _ _ (M'.compRel_α e2)
                  (hcomp_v (M'.α e2) (dA 0) ((hV' _ _).mpr (by simp [hα', e2, dA, M.α_invol, hrep_s]))))))
        | inr j =>
          let e1 : {d : D // d ∉ delSet} := ⟨M.α (rep (0, j)), (hmem_kept _).mpr (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(0, j), Finset.mem_univ _, rfl⟩))⟩
          exact Relation.EqvGen.trans _ _ _ (hcomp_v (dB j) e1 ((hV' _ _).mpr (by simp [dB, e1, hrep_t])))
            (Relation.EqvGen.trans _ _ _ (M'.compRel_α e1)
              (hcomp_v (M'.α e1) (dA 0) ((hV' _ _).mpr (by simp [hα', e1, dA, M.α_invol, hrep_s]))))
      exact M'.compOf_eq_iff.mpr (Relation.EqvGen.trans _ _ _ (hto0 x1) (Relation.EqvGen.symm _ _ (hto0 x2)))⟩
    have : Unique M'.Comp := ⟨⟨M'.compOf (dA 0)⟩, fun _ => hsub.elim _ _⟩
    exact Fintype.card_unique
  have hbound := M'.triangleFree_planar_edge_bound hconn' hP'
    (triangleFree_faceDeg_ge_four M' hM'_simple hM'_tf hmin2)
  rw [hE', hV'_card] at hbound
  omega

/-- **Triangle-Free Planar 3-Degeneracy:**
Every planar combinatorial map (allowing parallel edges and loops!) whose underlying simple graph
is triangle-free is 3-degenerate: every nonempty vertex subset `S` contains a vertex with at most
3 neighbors in `S`. -/
theorem triangleFree_planar_three_degenerate {M : CombMap D} (hP : M.IsPlanarMap)
    (htf : ∀ u v w : M.Vertex,
      M.toSimpleGraph.Adj u v → M.toSimpleGraph.Adj v w → ¬M.toSimpleGraph.Adj u w) :
    ∀ S : Finset M.Vertex, S.Nonempty →
      ∃ v ∈ S, (S.filter (M.toSimpleGraph.Adj v)).card ≤ 3 := by
  intro S hS
  let G := M.toSimpleGraph
  by_cases hno_edge : ∀ v ∈ S, ∀ w ∈ S, ¬G.Adj v w
  · obtain ⟨v, hv⟩ := hS
    refine ⟨v, hv, ?_⟩
    have hemp : S.filter (G.Adj v) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
        hno_edge v hv w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2
    rw [hemp]; simp
  · push Not at hno_edge
    let edgeKey : D → Sym2 M.Vertex := fun d => s(M.vertOf d, M.vertOf (M.α d))
    let inS : D → Prop := fun d =>
      M.vertOf d ∈ S ∧ M.vertOf (M.α d) ∈ S ∧ M.vertOf d ≠ M.vertOf (M.α d)
    let repOf : Sym2 M.Vertex → Option D := fun e =>
      if h : ∃ d : D, inS d ∧ edgeKey d = e then some h.choose else none
    have hrep_some : ∀ {e : Sym2 M.Vertex} {d₀ : D}, repOf e = some d₀ →
        inS d₀ ∧ edgeKey d₀ = e := fun {e d₀} hr => by
      dsimp only [repOf] at hr
      split_ifs at hr with h
      · exact (Option.some.inj hr) ▸ h.choose_spec
    have hrep_exists : ∀ {e : Sym2 M.Vertex}, (∃ d : D, inS d ∧ edgeKey d = e) →
        ∃ d₀ : D, repOf e = some d₀ ∧ inS d₀ ∧ edgeKey d₀ = e := fun h => by
      refine ⟨h.choose, ?_, h.choose_spec⟩
      dsimp only [repOf]; rw [dite_eq_left h]
    let keep : D → Prop := fun d =>
      ∃ d₀ : D, repOf (edgeKey d) = some d₀ ∧ (d = d₀ ∨ d = M.α d₀)
    have hkeep_inS : ∀ {d : D}, keep d → inS d := fun {d} ⟨d₀, hr, hor⟩ => by
      have hspec := (hrep_some hr).1
      rcases hor with rfl | rfl
      · exact hspec
      · exact ⟨hspec.2.1, by rw [M.α_invol]; exact hspec.1,
          by rw [M.α_invol]; exact hspec.2.2.symm⟩
    have hkeep_α : ∀ d : D, keep d → keep (M.α d) := fun d ⟨d₀, hr, hor⟩ => by
      have hkey : edgeKey (M.α d) = edgeKey d := by simp [edgeKey, M.α_invol, Sym2.eq_swap]
      refine ⟨d₀, hkey ▸ hr, ?_⟩
      rcases hor with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (M.α_invol d₀)
    let delSet : Finset D := Finset.univ.filter fun d => ¬keep d
    have hdel_α : ∀ d ∈ delSet, M.α d ∈ delSet := fun d hd => by
      simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      intro hk; exact hd (by simpa [M.α_invol] using hkeep_α (M.α d) hk)
    obtain ⟨M', hP', hV', hα'⟩ := deleteEdgeSet_planar_submap delSet.card M delSet rfl hdel_α hP
    have hkeep_iff : ∀ d : D, d ∉ delSet ↔ keep d := fun d => by simp [delSet]
    have hM'_loop : ∀ x : {d : D // d ∉ delSet}, M.vertOf x.1 ≠ M.vertOf (M.α x.1) :=
      fun x => (hkeep_inS ((hkeep_iff x.1).mp x.2)).2.2
    have hM'_simple : M'.IsSimpleMap := by
      refine ⟨fun x h => hM'_loop x (by rw [← hα' x]; exact (hV' x (M'.α x)).mp h),
        fun x y h1 h2 => ?_⟩
      have hv1 : M.vertOf x.1 = M.vertOf y.1 := (hV' x y).mp h1
      have hv2 : M.vertOf (M.α x.1) = M.vertOf (M.α y.1) := by
        have := (hV' (M'.α x) (M'.α y)).mp h2; rwa [hα' x, hα' y] at this
      have hkey : edgeKey x.1 = edgeKey y.1 := by simp [edgeKey, hv1, hv2]
      obtain ⟨d₁, hr₁, hxor⟩ := (hkeep_iff x.1).mp x.2
      obtain ⟨d₂, hr₂, hyor⟩ := (hkeep_iff y.1).mp y.2
      have hd_eq : d₁ = d₂ := Option.some.inj (hr₁.symm.trans (hkey ▸ hr₂))
      subst hd_eq
      rcases hxor with hx0 | hx0 <;> rcases hyor with hy0 | hy0
      · exact Subtype.ext (hx0.trans hy0.symm)
      · exfalso
        have hbad : M.vertOf (M.α y.1) = M.vertOf y.1 := by
          have : M.α y.1 = x.1 := by rw [hy0, M.α_invol, hx0]
          rw [this, hv1]
        exact hM'_loop y hbad.symm
      · exfalso
        have hbad : M.vertOf (M.α x.1) = M.vertOf x.1 := by
          have : M.α x.1 = y.1 := by rw [hx0, M.α_invol, hy0]
          rw [this, hv1.symm]
        exact hM'_loop x hbad.symm
      · exact Subtype.ext (hx0.trans hy0.symm)
    have hD'_adj : ∀ d : {d : D // d ∉ delSet}, G.Adj (M.vertOf d.1) (M.vertOf (M.α d.1)) :=
      fun d => ⟨hM'_loop d, d.1, rfl, rfl⟩
    have hM'_tf : ∀ d₁ d₂ d₃ : {d : D // d ∉ delSet},
        M'.vertOf (M'.α d₁) = M'.vertOf d₂ →
        M'.vertOf (M'.α d₂) = M'.vertOf d₃ →
        M'.vertOf (M'.α d₃) ≠ M'.vertOf d₁ := by
      intro d₁ d₂ d₃ h12 h23 h31
      have a12 := hD'_adj d₁
      have a23 := hD'_adj d₂
      have a31 := hD'_adj d₃
      have e12 : M.vertOf (M.α d₁.1) = M.vertOf d₂.1 := by simpa [hα'] using (hV' (M'.α d₁) d₂).mp h12
      have e23 : M.vertOf (M.α d₂.1) = M.vertOf d₃.1 := by simpa [hα'] using (hV' (M'.α d₂) d₃).mp h23
      have e31 : M.vertOf (M.α d₃.1) = M.vertOf d₁.1 := by simpa [hα'] using (hV' (M'.α d₃) d₁).mp h31
      rw [e12] at a12; rw [e23] at a23; rw [e31] at a31
      exact htf _ _ _ a12 a23 a31.symm
    have hex_kept_edge : ∀ {u w : M.Vertex}, u ∈ S → w ∈ S → G.Adj u w →
        ∃ d₀ : D, keep d₀ ∧ edgeKey d₀ = s(u, w) := by
      rintro u w hu hw ⟨hne, d, h1, h2⟩
      obtain ⟨d₀, hr, _, hk0⟩ := hrep_exists (e := s(u, w))
        ⟨d, ⟨h1.symm ▸ hu, h2.symm ▸ hw, h1.symm ▸ h2.symm ▸ hne⟩, by simp [edgeKey, h1, h2]⟩
      exact ⟨d₀, ⟨d₀, hk0.symm ▸ hr, Or.inl rfl⟩, hk0⟩
    by_cases hiso : ∃ v ∈ S, ∀ x : {d : D // d ∉ delSet}, M.vertOf x.1 ≠ v
    · obtain ⟨v, hvS, hvno⟩ := hiso
      refine ⟨v, hvS, ?_⟩
      have hemp : S.filter (G.Adj v) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
        obtain ⟨d₀, hd0_keep, hd0_key⟩ := hex_kept_edge hvS hwS hadj
        have hv_mem : v ∈ s(M.vertOf d₀, M.vertOf (M.α d₀)) := by
          change v ∈ edgeKey d₀; rw [hd0_key]; exact Sym2.mem_mk_left v w
        rcases Sym2.mem_iff.mp hv_mem with hv1 | hv2
        · exact hvno ⟨d₀, (hkeep_iff d₀).mpr hd0_keep⟩ hv1.symm
        · exact hvno ⟨M.α d₀, (hkeep_iff (M.α d₀)).mpr (hkeep_α d₀ hd0_keep)⟩ hv2.symm
      rw [hemp]; simp
    · push Not at hiso
      obtain ⟨v₀, hv₀S, _, _, _⟩ := hno_edge
      obtain ⟨x₀, _⟩ := hiso v₀ hv₀S
      have hne' : Nonempty {d : D // d ∉ delSet} := ⟨x₀⟩
      have hex_le3 : ∃ v' : M'.Vertex, M'.vertexDeg v' ≤ 3 := by
        by_cases hmin2 : ∀ v' : M'.Vertex, 2 ≤ M'.vertexDeg v'
        · exact M'.triangleFree_planar_exists_vertex_deg_le_three hne' hP'
            (triangleFree_faceDeg_ge_four M' hM'_simple hM'_tf hmin2)
        · push Not at hmin2; obtain ⟨v', hv'⟩ := hmin2; exact ⟨v', by omega⟩
      obtain ⟨v', hv'_deg⟩ := hex_le3
      obtain ⟨xv, hxv⟩ := orbitOf_surjective M'.σ v'
      have hvS : M.vertOf xv.1 ∈ S := (hkeep_inS ((hkeep_iff xv.1).mp xv.2)).1
      refine ⟨M.vertOf xv.1, hvS, ?_⟩
      have hle : (S.filter (G.Adj (M.vertOf xv.1))).card ≤ M'.vertexDeg v' := by
        have hinj : ∀ w ∈ S.filter (G.Adj (M.vertOf xv.1)),
            ∃ y : {d : D // d ∉ delSet}, M'.vertOf y = v' ∧ M.vertOf (M.α y.1) = w := by
          intro w hw
          rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
          obtain ⟨d₀, hd0_keep, hd0_key⟩ := hex_kept_edge hvS hwS hadj
          have heq_sym : s(M.vertOf d₀, M.vertOf (M.α d₀)) = s(M.vertOf xv.1, w) := hd0_key
          rcases Sym2.eq_iff.mp heq_sym with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨⟨d₀, (hkeep_iff d₀).mpr hd0_keep⟩, ((hV' _ xv).mpr h1).trans hxv, h2⟩
          · exact ⟨⟨M.α d₀, (hkeep_iff (M.α d₀)).mpr (hkeep_α d₀ hd0_keep)⟩,
              ((hV' _ xv).mpr h2).trans hxv, by rwa [M.α_invol]⟩
        let f : M.Vertex → {d : D // d ∉ delSet} := fun w =>
          if h : w ∈ S.filter (G.Adj (M.vertOf xv.1)) then (hinj w h).choose else xv
        calc (S.filter (G.Adj (M.vertOf xv.1))).card
            ≤ (Finset.univ.filter fun y : {d : D // d ∉ delSet} => M'.vertOf y = v').card := by
              refine Finset.card_le_card_of_injOn f (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ hfeq => ?_)
              · have hw' : w ∈ S.filter (G.Adj (M.vertOf xv.1)) := hw
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                dsimp only [f]; rw [dite_eq_left hw']
                exact (hinj w hw').choose_spec.1
              · have hw₁' : w₁ ∈ S.filter (G.Adj (M.vertOf xv.1)) := hw₁
                have hw₂' : w₂ ∈ S.filter (G.Adj (M.vertOf xv.1)) := hw₂
                dsimp only [f] at hfeq; rw [dite_eq_left hw₁', dite_eq_left hw₂'] at hfeq
                have h1 := (hinj w₁ hw₁').choose_spec.2
                have h2 := (hinj w₂ hw₂').choose_spec.2
                rw [hfeq] at h1; exact h1.symm.trans h2
          _ = M'.vertexDeg v' := rfl
      exact hle.trans hv'_deg

end CombMap

namespace OrientedCombMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Convert a loopless oriented combinatorial map into a `DATG.Core.CutFlow.MultiDigraph`. -/
def orientedToMultiDigraph (M : OrientedCombMap D) (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e) :
    MultiDigraph M.Vertex M.FwdDarts where
  src := M.src
  tgt := M.tgt
  loopless := hloop

/-- The finite simple oriented digraph induced by a simple oriented combinatorial map `M`. -/
def toDigraph (M : OrientedCombMap D) (hS : M.IsSimpleMap) :
    DATG.Core.HoleRotation.Digraph M.Vertex where
  adj u v := ∃ e : M.FwdDarts, M.src e = u ∧ M.tgt e = v
  loopless v h := by
    obtain ⟨e, hs, ht⟩ := h
    exact hS.1 e.1 (hs.trans ht.symm)

/-- Every simple oriented combinatorial map induces an oriented (digon-free) digraph. -/
lemma toDigraph_isOriented (M : OrientedCombMap D) (hS : M.IsSimpleMap) :
    (M.toDigraph hS).IsOriented := by
  intro u v ⟨e₁, hs₁, ht₁⟩ ⟨e₂, hs₂, ht₂⟩
  have h1 : M.vertOf e₁.1 = M.vertOf (M.α e₂.1) := hs₁.trans ht₂.symm
  have h2 : M.vertOf (M.α e₁.1) = M.vertOf (M.α (M.α e₂.1)) := by
    rw [M.α_invol]; exact ht₁.trans hs₂.symm
  have heq : e₁.1 = M.α e₂.1 := hS.2 e₁.1 (M.α e₂.1) h1 h2
  have hd : M.dir e₁.1 = !M.dir e₂.1 := by rw [heq, M.dir_α]
  rw [e₁.2, e₂.2] at hd
  exact Bool.noConfusion hd

/-- Component restriction of an `OrientedCombMap`. -/
def compSubOriented (M : OrientedCombMap D) (c : M.Comp) :
    OrientedCombMap {d : D // M.compOf d = c} where
  toCombMap := M.toCombMap.compSub c
  dir x := M.dir x.1
  dir_α x := M.dir_α x.1

/-- Triangle-free planar 3-degeneracy for oriented combinatorial maps. -/
theorem triangleFree_planar_three_degenerate (M : OrientedCombMap D) (hP : M.IsPlanarMap)
    (htf : ∀ u v w : M.Vertex,
      M.toSimpleGraph.Adj u v → M.toSimpleGraph.Adj v w → ¬M.toSimpleGraph.Adj u w) :
    ∀ S : Finset M.Vertex, S.Nonempty →
      ∃ v ∈ S, (S.filter (M.toSimpleGraph.Adj v)).card ≤ 3 :=
  M.toCombMap.triangleFree_planar_three_degenerate hP htf

end OrientedCombMap

/-! ## Section 7: Kempe 5-Coloring & Algebraic Zero-Topology Heawood Planar 5-Color Theorem -/

section KempeFiveColoring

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

/-- Combinatorial axiomatization of the two planar properties used in Heawood's 5-Color Theorem:
1. Every nonempty induced subgraph has a vertex of degree `≤ 5`.
2. Around any degree-5 vertex `v`, its 5 neighbors have a cyclic ordering
   `(u 0, u 1, u 2, u 3, u 4)` satisfying Kempe separation: if all 5 carry distinct colors in a
   proper 5-coloring of `S \ {v}`, then either `(u 0, u 2)` are Kempe-disconnected or `(u 1, u 3)`
   are Kempe-disconnected. -/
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

/-- **Kempe–Heawood 5-Color Theorem:**
Every `PlanarKempeGraph` admits a proper vertex 5-coloring `χ : V → Fin 5`. -/
theorem kempe_five_color {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hG : PlanarKempeGraph G) :
    ∃ χ : V → Fin 5, ∀ x y : V, G.Adj x y → χ x ≠ χ y := by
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

end KempeFiveColoring

namespace CombMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Extract a vertex-simple (`Nodup`) chain from a reflexive-transitive reachability witness. -/
private lemma exists_simple_chain_of_reflTransGen {V : Type*} [DecidableEq V] {R : V → V → Prop}
    {u v : V} (h : Relation.ReflTransGen R u v) :
    ∃ L : List V, L.Nodup ∧ L.head? = some u ∧ L.getLast? = some v ∧ L.IsChain R := by
  induction h with
  | refl =>
    exact ⟨[u], List.nodup_singleton u, rfl, rfl, List.isChain_singleton u⟩
  | @tail w z _ hwz ih =>
    obtain ⟨L, hnd, hhead, hlast, hch⟩ := ih
    by_cases hz : z ∈ L
    · obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hz
      refine ⟨L₁ ++ [z], ?_, ?_, List.getLast?_concat, ?_⟩
      · have hsub : List.Sublist (L₁ ++ [z]) (L₁ ++ z :: L₂) := by
          rw [show L₁ ++ z :: L₂ = (L₁ ++ [z]) ++ L₂ by simp [List.append_assoc]]
          exact List.sublist_append_left (L₁ ++ [z]) L₂
        exact hnd.sublist hsub
      · cases L₁ with
        | nil => simpa using hhead
        | cons a t => simpa using hhead
      · have hch' : ((L₁ ++ [z]) ++ L₂).IsChain R := by simpa [List.append_assoc] using hch
        exact (List.isChain_append.mp hch').1
    · refine ⟨L ++ [z], ?_, ?_, List.getLast?_concat, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton z, fun x hx y hy heq => ?_⟩
        rw [List.mem_singleton.mp hy] at heq
        exact hz (heq ▸ hx)
      · cases L with
        | nil => simp at hhead
        | cons a t => simpa using hhead
      · rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton z, fun a ha b hb => ?_⟩
        have ha' : a = w := Option.some.inj (ha.symm.trans hlast)
        have hb' : b = z := Option.some.inj (hb.symm.trans rfl)
        rw [ha', hb']
        exact hwz

/-- Cyclic enumeration of a permutation orbit by powers `0, 1, ..., orbitSize - 1`. -/
private lemma orbit_pow_bijection {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (x : α) :
    let k := orbitSize π (orbitOf π x)
    Function.Injective (fun i : Fin k => (π ^ i.1) x) ∧
    (π ^ k) x = x ∧
    ∀ y : α, orbitOf π y = orbitOf π x ↔ ∃ i : Fin k, (π ^ i.1) x = y := by
  obtain ⟨a, b, hab, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun m : ℕ => (π ^ m) x)
  have hper_ex : ∃ m : ℕ, 0 < m ∧ (π ^ m) x = x := by
    by_cases hlt : a < b
    · refine ⟨b - a, by omega, (π ^ a).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      exact heq.symm
    · refine ⟨a - b, by omega, (π ^ b).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (by omega)]
      exact heq
  let p : ℕ := Nat.find hper_ex
  have hp_spec : 0 < p ∧ (π ^ p) x = x := Nat.find_spec hper_ex
  have hp_min : ∀ m : ℕ, 0 < m → m < p → (π ^ m) x ≠ x := fun m hm hlt => by
    have hnot := Nat.find_min hper_ex hlt
    exact fun h => hnot ⟨hm, h⟩
  have hpow_mul : ∀ q : ℕ, (π ^ (p * q)) x = x := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hp_spec.2, ih]
  have hpow_mod : ∀ n : ℕ, (π ^ n) x = (π ^ (n % p)) x := fun n => by
    have hdiv : n = n % p + p * (n / p) := (Nat.mod_add_div n p).symm
    conv_lhs => rw [hdiv]
    rw [pow_add, Equiv.Perm.mul_apply, hpow_mul]
  have hinj_p : Function.Injective (fun i : Fin p => (π ^ i.1) x) := by
    intro i j hij
    by_contra hne
    have hval_ne : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    by_cases hlt : i.1 < j.1
    · apply hp_min (j.1 - i.1) (by omega) (by omega)
      apply (π ^ i.1).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      exact hij.symm
    · apply hp_min (i.1 - j.1) (by omega) (by omega)
      apply (π ^ j.1).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (by omega)]
      exact hij
  have hmem_orb : ∀ i : Fin p, orbitOf π ((π ^ i.1) x) = orbitOf π x := fun i =>
    orbitOf_eq_iff.mpr ((sameCycle_iff_exists_nat_pow π x ((π ^ i.1) x)).mpr ⟨i.1, rfl⟩).symm
  have hsurj_p : ∀ y : α, orbitOf π y = orbitOf π x ↔ ∃ i : Fin p, (π ^ i.1) x = y := by
    intro y
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow π x y).mp (orbitOf_eq_iff.mp hy.symm)
      refine ⟨⟨n % p, Nat.mod_lt n hp_spec.1⟩, ?_⟩
      rw [← hpow_mod n, hn]
    · rintro ⟨i, rfl⟩
      exact hmem_orb i
  have hset : Finset.univ.image (fun i : Fin p => (π ^ i.1) x) =
      Finset.univ.filter (fun y => orbitOf π y = orbitOf π x) := by
    ext y
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact (hsurj_p y).symm
  have hp_eq : p = orbitSize π (orbitOf π x) := by
    unfold orbitSize
    rw [← hset, Finset.card_image_of_injective _ hinj_p, Finset.card_univ, Fintype.card_fin]
  dsimp only
  rw [← hp_eq]
  exact ⟨hinj_p, hp_spec.2, hsurj_p⟩

/-- **Algebraic Zero-Topology Planar Kempe Separation (`CombMap → PlanarKempeGraph`):**
Every simple planar combinatorial map `M` satisfies `PlanarKempeGraph M.toSimpleGraph` purely
algebraically, using `deleteEdgeSet_exists`, `simple_planar_exists_vertex_deg_le_five`,
`exists_dual_dicut_of_simple_dicycle`, and `faceOf_α_σ` — zero topology or Jordan curve axioms. -/
theorem planarKempeGraph {M : CombMap D} (hP : M.IsPlanarMap) (hS : M.IsSimpleMap) :
    PlanarKempeGraph M.toSimpleGraph := by
  let G := M.toSimpleGraph
  have hadj_iff : ∀ u v : M.Vertex, G.Adj u v ↔ ∃ d : D, M.vertOf d = u ∧ M.vertOf (M.α d) = v :=
    fun _ _ => M.toSimpleGraph_adj_iff_of_simple hS
  refine ⟨?_, ?_⟩
  · -- Part 1: Every nonempty induced subgraph on `S` has a vertex of degree `≤ 5`.
    intro S hSne
    by_cases hiso : ∃ v ∈ S, ∀ w ∈ S, ¬G.Adj v w
    · obtain ⟨v, hvS, hvno⟩ := hiso
      refine ⟨v, hvS, ?_⟩
      have hemp : S.filter (G.Adj v) = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun w hw =>
          hvno w (Finset.mem_filter.mp hw).1 (Finset.mem_filter.mp hw).2
      rw [hemp]; simp
    · push Not at hiso
      let delSet : Finset D :=
        Finset.univ.filter fun d => ¬(M.vertOf d ∈ S ∧ M.vertOf (M.α d) ∈ S)
      have hdel_α : ∀ d ∈ delSet, M.α d ∈ delSet := fun d hd => by
        simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and, M.α_invol] at hd ⊢
        exact fun ⟨h1, h2⟩ => hd ⟨h2, h1⟩
      obtain ⟨M_S, hPS, hSS, hVS, hαS⟩ :=
        deleteEdgeSet_exists delSet.card M delSet rfl hdel_α hP hS
      obtain ⟨v₀, hv₀S⟩ := hSne
      obtain ⟨w₀, hw₀S, hvw₀⟩ := hiso v₀ hv₀S
      obtain ⟨d₀, hd0_s, hd0_t⟩ := (hadj_iff v₀ w₀).mp hvw₀
      have hd₀_keep : d₀ ∉ delSet := by
        simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        exact ⟨hd0_s.symm ▸ hv₀S, hd0_t.symm ▸ hw₀S⟩
      obtain ⟨v', hv'_deg⟩ :=
        M_S.simple_planar_exists_vertex_deg_le_five ⟨⟨d₀, hd₀_keep⟩⟩ hPS hSS
      obtain ⟨xv, hxv⟩ := orbitOf_surjective M_S.σ v'
      have hxv_in : M.vertOf xv.1 ∈ S ∧ M.vertOf (M.α xv.1) ∈ S := by
        have hx := xv.2
        simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hx
        exact hx
      refine ⟨M.vertOf xv.1, hxv_in.1, ?_⟩
      have hinj : ∀ w ∈ S.filter (G.Adj (M.vertOf xv.1)),
          ∃ y : {d : D // d ∉ delSet}, M_S.vertOf y = v' ∧ M.vertOf (M.α y.1) = w := by
        intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
        obtain ⟨d, hd_s, hd_t⟩ := (hadj_iff _ w).mp hadj
        have hd_keep : d ∉ delSet := by
          simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
          exact ⟨hd_s.symm ▸ hxv_in.1, hd_t.symm ▸ hwS⟩
        exact ⟨⟨d, hd_keep⟩, ((hVS ⟨d, hd_keep⟩ xv).mpr hd_s).trans hxv, hd_t⟩
      let f : M.Vertex → {d : D // d ∉ delSet} := fun w =>
        if h : w ∈ S.filter (G.Adj (M.vertOf xv.1)) then (hinj w h).choose else xv
      have hle : (S.filter (G.Adj (M.vertOf xv.1))).card ≤ M_S.vertexDeg v' := by
        calc (S.filter (G.Adj (M.vertOf xv.1))).card
            ≤ (Finset.univ.filter fun y : {d : D // d ∉ delSet} => M_S.vertOf y = v').card := by
              refine Finset.card_le_card_of_injOn f (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ hfeq => ?_)
              · have hw' : w ∈ S.filter (G.Adj (M.vertOf xv.1)) := hw
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
                dsimp only [f]; rw [dite_eq_left hw']
                exact (hinj w hw').choose_spec.1
              · have hw₁' : w₁ ∈ S.filter (G.Adj (M.vertOf xv.1)) := hw₁
                have hw₂' : w₂ ∈ S.filter (G.Adj (M.vertOf xv.1)) := hw₂
                dsimp only [f] at hfeq; rw [dite_eq_left hw₁', dite_eq_left hw₂'] at hfeq
                have h1 := (hinj w₁ hw₁').choose_spec.2
                have h2 := (hinj w₂ hw₂').choose_spec.2
                rw [hfeq] at h1; exact h1.symm.trans h2
          _ = M_S.vertexDeg v' := rfl
      exact hle.trans hv'_deg
  · -- Part 2: Purely algebraic dual-dicut Kempe separation around any degree-5 vertex `v`.
    intro S v hvS hv5
    let delSet : Finset D :=
      Finset.univ.filter fun d => ¬(M.vertOf d ∈ S ∧ M.vertOf (M.α d) ∈ S)
    have hdel_α : ∀ d ∈ delSet, M.α d ∈ delSet := fun d hd => by
      simp only [delSet, Finset.mem_filter, Finset.mem_univ, true_and, M.α_invol] at hd ⊢
      exact fun ⟨h1, h2⟩ => hd ⟨h2, h1⟩
    obtain ⟨M_S, hPS, hSS, hVS, hαS⟩ :=
      deleteEdgeSet_exists delSet.card M delSet rfl hdel_α hP hS
    have hnot_del : ∀ d : D, d ∉ delSet ↔ M.vertOf d ∈ S ∧ M.vertOf (M.α d) ∈ S := fun d => by
      simp [delSet]
    -- Pick a dart at `v` surviving in `M_S`, and restrict to its connected component `M_c`.
    have hN_ne : (S.filter (G.Adj v)).Nonempty :=
      Finset.card_pos.mp (by change (S.filter (G.Adj v)).card = 5 at hv5; omega)
    obtain ⟨w₀, hw₀⟩ := hN_ne
    obtain ⟨hw₀S, hvw₀⟩ := Finset.mem_filter.mp hw₀
    obtain ⟨d₀_raw, hd0_s, hd0_t⟩ := (hadj_iff v w₀).mp hvw₀
    let D_S := {d : D // d ∉ delSet}
    let d₀_S : D_S := ⟨d₀_raw, (hnot_del d₀_raw).mpr ⟨hd0_s.symm ▸ hvS, hd0_t.symm ▸ hw₀S⟩⟩
    let comp : M_S.Comp := M_S.compOf d₀_S
    let D_c := {x : D_S // M_S.compOf x = comp}
    let M_c : CombMap D_c := M_S.compSub comp
    have hPc : M_c.IsPlanarMap := M_S.isPlanarMap_compSub hPS comp
    have hSc : M_c.IsSimpleMap := M_S.isSimpleMap_compSub hSS comp
    have hconn : M_c.numComps = 1 := M_S.compSub_numComps comp
    have hVc : ∀ x y : D_c, M_c.vertOf x = M_c.vertOf y ↔ M.vertOf x.1.1 = M.vertOf y.1.1 :=
      fun x y => (M_S.compSub_vertOf_eq_iff comp x y).trans (hVS x.1 y.1)
    have hαc : ∀ x : D_c, (M_c.α x).1.1 = M.α x.1.1 := fun x => hαS x.1
    let d₀ : D_c := ⟨d₀_S, rfl⟩
    let vc : M_c.Vertex := M_c.vertOf d₀
    -- Bijection between darts of `M_c` incident to `vc` and `S.filter (G.Adj v)`.
    have hvc_deg : M_c.vertexDeg vc = 5 := by
      rw [← hv5]
      unfold vertexDeg orbitSize
      refine Finset.card_bij (fun (x : D_c) _ => M.vertOf (M.α x.1.1)) ?_ ?_ ?_
      · intro x hx
        have hxv : M.vertOf x.1.1 = v := ((hVc x d₀).mp (Finset.mem_filter.mp hx).2).trans hd0_s
        have hαS_mem : M.vertOf (M.α x.1.1) ∈ S := ((hnot_del x.1.1).mp x.1.2).2
        exact Finset.mem_filter.mpr ⟨hαS_mem, (hadj_iff v _).mpr ⟨x.1.1, hxv, rfl⟩⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        have hv1 : M.vertOf x₁.1.1 = M.vertOf x₂.1.1 :=
          (hVc x₁ x₂).mp ((Finset.mem_filter.mp hx₁).2.trans (Finset.mem_filter.mp hx₂).2.symm)
        exact Subtype.ext (Subtype.ext (hS.2 x₁.1.1 x₂.1.1 hv1 heq))
      · intro w hw
        rcases Finset.mem_filter.mp hw with ⟨hwS, hadj⟩
        obtain ⟨d, hd_s, hd_t⟩ := (hadj_iff v w).mp hadj
        let x_S : D_S := ⟨d, (hnot_del d).mpr ⟨hd_s.symm ▸ hvS, hd_t.symm ▸ hwS⟩⟩
        have hx_vert : M_S.vertOf x_S = M_S.vertOf d₀_S := (hVS x_S d₀_S).mpr (hd_s.trans hd0_s.symm)
        have hx_comp : M_S.compOf x_S = comp :=
          M_S.compOf_eq_iff.mpr (M_S.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp hx_vert))
        let x : D_c := ⟨x_S, hx_comp⟩
        refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, ?_⟩, hd_t⟩
        exact (hVc x d₀).mpr (hd_s.trans hd0_s.symm)
    -- Enumerate the 5 cyclic darts `d : Fin 5 → D_c` around `vc` and neighbors `u : Fin 5 → M.Vertex`.
    have horb := orbit_pow_bijection M_c.σ d₀
    have hdeg_eq : orbitSize M_c.σ (orbitOf M_c.σ d₀) = 5 := hvc_deg
    let d : Fin 5 → D_c := fun i => (M_c.σ ^ i.1) d₀
    let u : Fin 5 → M.Vertex := fun i => M.vertOf (M.α (d i).1.1)
    have hd_vert : ∀ i : Fin 5, M_c.vertOf (d i) = vc := fun i =>
      (horb.2.2 (d i)).mpr ⟨⟨i.1, hdeg_eq.symm ▸ i.2⟩, rfl⟩
    have hd_vertM : ∀ i : Fin 5, M.vertOf (d i).1.1 = v := fun i =>
      ((hVc (d i) d₀).mp (hd_vert i)).trans hd0_s
    have hd_inj : Function.Injective d := fun i j hij => by
      have h := horb.1 (a₁ := ⟨i.1, hdeg_eq.symm ▸ i.2⟩) (a₂ := ⟨j.1, hdeg_eq.symm ▸ j.2⟩) hij
      exact Fin.ext (by simpa using congrArg Fin.val h)
    have hd_step01 : M_c.σ (d 0) = d 1 := by simp [d]
    have hd_step23 : M_c.σ (d 2) = d 3 := by
      change M_c.σ ((M_c.σ ^ 2) d₀) = (M_c.σ ^ 3) d₀
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hu_mem : ∀ i : Fin 5, u i ∈ S.erase v ∧ G.Adj v (u i) := fun i => by
      have hadj : G.Adj v (u i) := (hadj_iff v (u i)).mpr ⟨(d i).1.1, hd_vertM i, rfl⟩
      have huS : u i ∈ S := ((hnot_del (d i).1.1).mp (d i).1.2).2
      exact ⟨Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, huS⟩, hadj⟩
    have hu_inj : Function.Injective u := fun i j hij => by
      apply hd_inj
      exact Subtype.ext (Subtype.ext (hS.2 (d i).1.1 (d j).1.1
        ((hd_vertM i).trans (hd_vertM j).symm) hij))
    refine ⟨u, hu_mem, hu_inj, ?_⟩
    -- Assume both Kempe chains `(u 0, u 2)` and `(u 1, u 3)` exist and derive a contradiction.
    intro c _ hcu_inj
    by_contra hboth
    push Not at hboth
    obtain ⟨h02, h13⟩ := hboth
    obtain ⟨P, hP_nd, hP_head, hP_last, hP_chain⟩ := exists_simple_chain_of_reflTransGen h02
    have hP_ne_nil : P ≠ [] := by intro h; rw [h] at hP_head; simp at hP_head
    have hu0_ne_u2 : u 0 ≠ u 2 := fun h => absurd (hu_inj h) (by decide)
    have hP_len_ge2 : 2 ≤ P.length := by
      by_contra hlt
      have h1 : P.length = 1 := by
        have hpos : 0 < P.length := List.length_pos_of_ne_nil hP_ne_nil
        omega
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
      simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hP_head hP_last
      exact hu0_ne_u2 (hP_head.symm.trans hP_last)
    -- Every vertex of `P` belongs to `S.erase v` and carries color `c (u 0)` or `c (u 2)`.
    have hP_prop : ∀ w ∈ P, w ∈ S.erase v ∧ (c w = c (u 0) ∨ c w = c (u 2)) := by
      intro w hw
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hw
      by_cases h0 : idx = 0
      · subst h0
        have hstep := (List.isChain_iff_getElem.mp hP_chain) 0 (by omega)
        exact ⟨hstep.1, hstep.2.2.2.1⟩
      · have hstep := (List.isChain_iff_getElem.mp hP_chain) (idx - 1) (by omega)
        have heq_el : P[idx - 1 + 1]'(by omega) = P[idx]'hidx := by congr 1; omega
        rw [← heq_el]
        exact ⟨hstep.2.1, hstep.2.2.2.2⟩
    let Cverts : List M.Vertex := v :: P
    let m : ℕ := Cverts.length
    have hm_ge3 : 3 ≤ m := by dsimp only [m, Cverts]; simp; omega
    have hCv_nd : Cverts.Nodup :=
      List.nodup_cons.mpr ⟨fun hvP => (Finset.mem_erase.mp (hP_prop v hvP).1).1 rfl, hP_nd⟩
    have hCv_zero : Cverts[0]'(by omega) = v := rfl
    have hCv_one : Cverts[1]'(by omega) = u 0 := by
      obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hP_head
      change P[0]'(by omega) = u 0
      simp [ht]
    have hCv_last : Cverts[m - 1]'(by omega) = u 2 := by
      have hmP : m - 1 = P.length := by dsimp only [m, Cverts]; simp
      have hgl : P.getLast hP_ne_nil = u 2 := by
        rw [List.getLast?_eq_some_getLast hP_ne_nil] at hP_last
        exact Option.some.inj hP_last
      calc Cverts[m - 1]'(by omega) = P[P.length - 1]'(by omega) := by
              have hidx : m - 1 = (P.length - 1) + 1 := by omega
              simp only [Cverts, hidx, List.getElem_cons_succ]
        _ = P.getLast hP_ne_nil := (List.getLast_eq_getElem hP_ne_nil).symm
        _ = u 2 := hgl
    -- Construct the `m` cycle darts in `D_S` and lift them into component `D_c`.
    have hraw_ex : ∀ (k : ℕ) (hk : k < m),
        ∃ x : D_S, M.vertOf x.1 = Cverts[k]'hk ∧
          M.vertOf (M.α x.1) = Cverts[(k + 1) % m]'(Nat.mod_lt _ (by omega)) ∧
          (k = 0 → x = (d 0).1) ∧ (k = m - 1 → x = (M_c.α (d 2)).1) := by
      intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        refine ⟨(d 0).1, ?_, ?_, fun _ => rfl, fun h => by omega⟩
        · exact (hd_vertM 0).trans hCv_zero.symm
        · have hmod1 : (0 + 1) % m = 1 := Nat.mod_eq_of_lt (by omega)
          simp only [hmod1, hCv_one]; rfl
      · by_cases hkl : k = m - 1
        · subst hkl
          refine ⟨(M_c.α (d 2)).1, ?_, ?_, fun h => by omega, fun _ => rfl⟩
          · rw [hαc (d 2), hCv_last]
          · have hmod0 : (m - 1 + 1) % m = 0 := by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
            simp only [hmod0, hCv_zero, hαc (d 2), M.α_invol]
            exact hd_vertM 2
        · have hk_mid : 0 < k ∧ k + 1 < m := by omega
          have hmod_eq : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hk_mid.2
          have hstep := (List.isChain_iff_getElem.mp hP_chain) (k - 1) (by
            dsimp only [m, Cverts] at hk_mid; simp at hk_mid; omega)
          have hCvk : Cverts[k]'hk = P[k - 1]'(by dsimp only [m, Cverts] at hk_mid; simp at hk_mid; omega) := by
            calc Cverts[k]'hk = Cverts[(k - 1) + 1]'(by omega) := by congr 1; omega
              _ = P[k - 1]'(by dsimp only [m, Cverts] at hk_mid; simp at hk_mid; omega) := rfl
          have hCvk1 : Cverts[(k + 1) % m]'(Nat.mod_lt _ (by omega)) =
              P[k - 1 + 1]'(by dsimp only [m, Cverts] at hk_mid; simp at hk_mid; omega) := by
            calc Cverts[(k + 1) % m]'(Nat.mod_lt _ (by omega))
                = Cverts[(k - 1 + 1) + 1]'(by omega) := by congr 1; rw [hmod_eq]; omega
              _ = P[k - 1 + 1]'(by dsimp only [m, Cverts] at hk_mid; simp at hk_mid; omega) := rfl
          obtain ⟨e_raw, he_s, he_t⟩ := (hadj_iff _ _).mp hstep.2.2.1
          have he_keep : e_raw ∉ delSet := (hnot_del e_raw).mpr
            ⟨he_s.symm ▸ Finset.mem_of_mem_erase hstep.1,
             he_t.symm ▸ Finset.mem_of_mem_erase hstep.2.1⟩
          refine ⟨⟨e_raw, he_keep⟩, he_s.trans hCvk.symm, he_t.trans hCvk1.symm,
            fun h => absurd h hk0, fun h => absurd h hkl⟩
    let rawDart : ∀ (k : ℕ) (hk : k < m), D_S := fun k hk => (hraw_ex k hk).choose
    have hraw_s : ∀ (k : ℕ) (hk : k < m), M.vertOf (rawDart k hk).1 = Cverts[k]'hk :=
      fun k hk => (hraw_ex k hk).choose_spec.1
    have hraw_t : ∀ (k : ℕ) (hk : k < m),
        M.vertOf (M.α (rawDart k hk).1) = Cverts[(k + 1) % m]'(Nat.mod_lt _ (by omega)) :=
      fun k hk => (hraw_ex k hk).choose_spec.2.1
    have hraw_0 : rawDart 0 (by omega) = (d 0).1 := (hraw_ex 0 (by omega)).choose_spec.2.2.1 rfl
    have hraw_last : rawDart (m - 1) (by omega) = (M_c.α (d 2)).1 :=
      (hraw_ex (m - 1) (by omega)).choose_spec.2.2.2 rfl
    have hraw_comp : ∀ (k : ℕ) (hk : k < m), M_S.compOf (rawDart k hk) = comp := by
      intro k
      induction k with
      | zero => intro hk; rw [hraw_0]; exact (d 0).2
      | succ k ihk =>
        intro hk
        have hprev := ihk (by omega)
        have hα_comp : M_S.compOf (M_S.α (rawDart k (by omega))) = comp := by
          rw [M_S.compOf_α, hprev]
        have hmod : (k + 1) % m = k + 1 := Nat.mod_eq_of_lt hk
        have hv_eq : M_S.vertOf (rawDart (k + 1) hk) = M_S.vertOf (M_S.α (rawDart k (by omega))) := by
          rw [hVS, hαS, hraw_s (k + 1) hk, hraw_t k (by omega)]
          simp only [hmod]
        exact (M_S.compOf_eq_iff.mpr (M_S.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp hv_eq))).trans hα_comp
    let cycDart : Fin m → D_c := fun k => ⟨rawDart k.1 k.2, hraw_comp k.1 k.2⟩
    have hcyc_s : ∀ k : Fin m, M.vertOf (cycDart k).1.1 = Cverts[k.1]'k.2 :=
      fun k => hraw_s k.1 k.2
    have hcyc_t : ∀ k : Fin m, M.vertOf (M.α (cycDart k).1.1) = Cverts[(k.1 + 1) % m]'(Nat.mod_lt _ (by omega)) :=
      fun k => hraw_t k.1 k.2
    have hcyc_0 : cycDart ⟨0, by omega⟩ = d 0 := Subtype.ext hraw_0
    have hcyc_last : cycDart ⟨m - 1, by omega⟩ = M_c.α (d 2) := Subtype.ext hraw_last
    have hCv_inj : ∀ i j : Fin m, Cverts[i.1]'i.2 = Cverts[j.1]'j.2 → i = j :=
      List.nodup_iff_injective_getElem.mp hCv_nd
    have hcyc_inj : Function.Injective cycDart := fun i j hij =>
      hCv_inj i j ((hcyc_s i).symm.trans ((congrArg (fun x : D_c => M.vertOf x.1.1) hij).trans (hcyc_s j)))
    let C_raw : Finset D_c := Finset.univ.image cycDart
    have hC_no_opp : ∀ x ∈ C_raw, M_c.α x ∉ C_raw := by
      intro x hx hαx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hαx
      have hs : Cverts[j.1]'j.2 = Cverts[(i.1 + 1) % m]'(Nat.mod_lt _ (by omega)) := by
        rw [← hcyc_s j, heq, hαc, hcyc_t i]
      have ht : Cverts[(j.1 + 1) % m]'(Nat.mod_lt _ (by omega)) = Cverts[i.1]'i.2 := by
        rw [← hcyc_t j, heq, hαc, M.α_invol, hcyc_s i]
      have hji : j.1 = (i.1 + 1) % m := congrArg Fin.val (hCv_inj j ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ hs)
      have hij : (j.1 + 1) % m = i.1 := congrArg Fin.val (hCv_inj ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ i ht)
      have hi2 : (i.1 + 2) % m = i.1 := by
        rw [show i.1 + 2 = (i.1 + 1) + 1 by omega, ← Nat.mod_add_mod, ← hji, hij]
      have hi_lt := i.2
      by_cases h1 : i.1 + 2 < m
      · rw [Nat.mod_eq_of_lt h1] at hi2; omega
      · have h2 : (i.1 + 2) % m = i.1 + 2 - m := by
          have : i.1 + 2 = m + (i.1 + 2 - m) := by omega
          conv_lhs => rw [this]
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [h2] at hi2; omega
    -- Orient `M_c` so `C_raw` consists of forward darts, making `C` a `SimpleDicycle`.
    let dirFn : D_c → Bool := fun x =>
      if x ∈ C_raw then true
      else if M_c.α x ∈ C_raw then false
      else decide ((Fintype.equivFin D_c x).1 < (Fintype.equivFin D_c (M_c.α x)).1)
    have hdir_α : ∀ x : D_c, dirFn (M_c.α x) = !dirFn x := by
      intro x
      dsimp only [dirFn]
      by_cases hx : x ∈ C_raw
      · have hαx : M_c.α x ∉ C_raw := hC_no_opp x hx
        simp [hx, hαx, M_c.α_invol]
      · by_cases hαx : M_c.α x ∈ C_raw
        · simp [hx, hαx]
        · simp only [hx, hαx, M_c.α_invol, ite_false]
          have hne : (Fintype.equivFin D_c x).1 ≠ (Fintype.equivFin D_c (M_c.α x)).1 := fun h =>
            M_c.α_ne x ((Fintype.equivFin D_c).injective (Fin.ext h)).symm
          by_cases hlt : (Fintype.equivFin D_c x).1 < (Fintype.equivFin D_c (M_c.α x)).1
          · have hnot : ¬(Fintype.equivFin D_c (M_c.α x)).1 < (Fintype.equivFin D_c x).1 := by omega
            simp [hlt, hnot]
          · have hgt : (Fintype.equivFin D_c (M_c.α x)).1 < (Fintype.equivFin D_c x).1 := by omega
            simp [hlt, hgt]
    let M_or : OrientedCombMap D_c :=
      { toCombMap := M_c
        dir := dirFn
        dir_α := hdir_α }
    have hcyc_dir : ∀ k : Fin m, M_or.dir (cycDart k) = true := fun k => by
      change dirFn (cycDart k) = true
      have hk : cycDart k ∈ C_raw := Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
      simp [dirFn, hk]
    let cycFwd : Fin m → M_or.FwdDarts := fun k => ⟨cycDart k, hcyc_dir k⟩
    let C : Finset M_or.FwdDarts := Finset.univ.image cycFwd
    have hC_ne : C.Nonempty := ⟨cycFwd ⟨0, by omega⟩, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
    -- Direct computation of `outDegC` and `inDegC` on `C`.
    have hout_eq_one : ∀ k : Fin m,
        C.filter (fun e => M_or.src e = M_or.src (cycFwd k)) = {cycFwd k} := by
      intro k
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton, C, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hsrc⟩
        have hjk : j = k := hCv_inj j k
          ((hcyc_s j).symm.trans (((hVc (cycDart j) (cycDart k)).mp hsrc).trans (hcyc_s k)))
        subst hjk; rfl
      · rintro rfl; exact ⟨⟨k, rfl⟩, rfl⟩
    have hprev_tgt : ∀ k : Fin m,
        M_or.tgt (cycFwd ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩) = M_or.src (cycFwd k) := by
      intro k
      apply (hVc _ _).mpr
      rw [hαc, hcyc_t, hcyc_s]
      have hmod : ((k.1 + m - 1) % m + 1) % m = k.1 := by
        rw [Nat.mod_add_mod, show k.1 + m - 1 + 1 = k.1 + m by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt k.2]
      simp only [hmod]
    have hin_eq_one : ∀ k : Fin m,
        C.filter (fun e => M_or.tgt e = M_or.src (cycFwd k)) =
          {cycFwd ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩} := by
      intro k
      let kp : Fin m := ⟨(k.1 + m - 1) % m, Nat.mod_lt _ (by omega)⟩
      ext e
      simp only [Finset.mem_filter, Finset.mem_singleton, C, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, htgt⟩
        have hM : Cverts[(j.1 + 1) % m]'(Nat.mod_lt _ (by omega)) = Cverts[k.1]'k.2 := by
          rw [← hcyc_t j, ← hαc, ← hcyc_s k]
          exact (hVc (M_c.α (cycDart j)) (cycDart k)).mp htgt
        have hjk : (j.1 + 1) % m = k.1 := congrArg Fin.val (hCv_inj ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ k hM)
        have hj_eq : j = kp := by
          apply Fin.ext
          dsimp only [kp]
          have hj_lt := j.2
          by_cases h1 : j.1 + 1 < m
          · rw [Nat.mod_eq_of_lt h1] at hjk
            rw [← hjk, show j.1 + 1 + m - 1 = j.1 + m by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
          · have hj' : j.1 = m - 1 := by omega
            rw [hj', show m - 1 + 1 = m by omega, Nat.mod_self] at hjk
            rw [← hjk, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            exact hj'
        subst hj_eq; rfl
      · rintro rfl
        exact ⟨⟨kp, rfl⟩, hprev_tgt k⟩
    have hC_dicyc : M_or.IsDicycle C := by
      refine ⟨hC_ne, fun w => ?_⟩
      by_cases hw : ∃ k : Fin m, M_or.src (cycFwd k) = w
      · obtain ⟨k, rfl⟩ := hw
        unfold OrientedCombMap.outDegC OrientedCombMap.inDegC
        rw [hout_eq_one k, hin_eq_one k, Finset.card_singleton, Finset.card_singleton]
      · push Not at hw
        have ho : C.filter (fun e => M_or.src e = w) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          obtain ⟨heC, hsw⟩ := Finset.mem_filter.mp he
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp heC
          exact hw k hsw
        have hi : C.filter (fun e => M_or.tgt e = w) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          obtain ⟨heC, htw⟩ := Finset.mem_filter.mp he
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp heC
          let kn : Fin m := ⟨(k.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
          have heq_src : M_or.src (cycFwd kn) = M_or.tgt (cycFwd k) :=
            (hVc _ _).mpr (by rw [hcyc_s kn, hαc, hcyc_t k])
          exact hw kn (heq_src.trans htw)
        unfold OrientedCombMap.outDegC OrientedCombMap.inDegC
        rw [ho, hi]
    have hC_out1 : ∀ w : M_or.Vertex, M_or.outDegC C w ≤ 1 := by
      intro w
      by_cases hw : ∃ k : Fin m, M_or.src (cycFwd k) = w
      · obtain ⟨k, rfl⟩ := hw
        unfold OrientedCombMap.outDegC
        rw [hout_eq_one k, Finset.card_singleton]
      · push Not at hw
        have ho : C.filter (fun e => M_or.src e = w) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          obtain ⟨heC, hsw⟩ := Finset.mem_filter.mp he
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp heC
          exact hw k hsw
        unfold OrientedCombMap.outDegC; rw [ho]; simp
    have hC_min : ∀ C' : Finset M_or.FwdDarts, C' ⊆ C → M_or.IsDicycle C' → C' = C := by
      intro C' hsub hC'
      obtain ⟨e₀, he₀⟩ := hC'.1
      obtain ⟨k₀, _, rfl⟩ := Finset.mem_image.mp (hsub he₀)
      have hreach_k : ∀ r : ℕ, cycFwd ⟨(k₀.1 + r) % m, Nat.mod_lt _ (by omega)⟩ ∈ C' := by
        intro r
        induction r with
        | zero =>
          have h0 : (⟨(k₀.1 + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k₀ :=
            Fin.ext (by simp [Nat.mod_eq_of_lt k₀.2])
          rwa [h0]
        | succ r ihr =>
          let kr : Fin m := ⟨(k₀.1 + r) % m, Nat.mod_lt _ (by omega)⟩
          let kn : Fin m := ⟨(k₀.1 + (r + 1)) % m, Nat.mod_lt _ (by omega)⟩
          have htgt_eq : M_or.tgt (cycFwd kr) = M_or.src (cycFwd kn) := by
            apply (hVc _ _).mpr
            rw [hαc, hcyc_t kr, hcyc_s kn]
            have hmod : ((k₀.1 + r) % m + 1) % m = (k₀.1 + (r + 1)) % m := by
              rw [Nat.mod_add_mod, Nat.add_assoc]
            simp only [kr, kn, hmod]
          have hin_pos : 0 < M_or.inDegC C' (M_or.src (cycFwd kn)) :=
            Finset.card_pos.mpr ⟨cycFwd kr, Finset.mem_filter.mpr ⟨ihr, htgt_eq⟩⟩
          have hout_pos : 0 < M_or.outDegC C' (M_or.src (cycFwd kn)) := by
            rw [hC'.2]; exact hin_pos
          obtain ⟨e', he'⟩ := Finset.card_pos.mp hout_pos
          obtain ⟨he'C', he'src⟩ := Finset.mem_filter.mp he'
          have he'_in : e' ∈ C.filter (fun e => M_or.src e = M_or.src (cycFwd kn)) :=
            Finset.mem_filter.mpr ⟨hsub he'C', he'src⟩
          rw [hout_eq_one kn, Finset.mem_singleton] at he'_in
          rwa [← he'_in]
      refine Finset.Subset.antisymm hsub fun e he => ?_
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
      have hr := hreach_k ((j.1 + m - k₀.1) % m)
      have hj_eq : (⟨(k₀.1 + (j.1 + m - k₀.1) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
        apply Fin.ext
        dsimp only
        have hk0_lt := k₀.2
        have hj_lt := j.2
        rw [Nat.add_mod_mod, show k₀.1 + (j.1 + m - k₀.1) = j.1 + m by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]
      rwa [hj_eq] at hr
    have hC_simple : M_or.IsSimpleDicycle C := ⟨hC_dicyc, hC_out1, hC_min⟩
    -- Apply genus-0 cut–cycle duality to obtain a dual dicut shore `U` with `dualOutDarts U = C`.
    obtain ⟨U, hU_shore, hU_out⟩ := M_or.exists_dual_dicut_of_simple_dicycle hconn hPc hC_simple
    -- Dual dicut places `faceOf (α (d 1))` INSIDE `U` and `faceOf (α (d 3))` OUTSIDE `U`!
    have h1_in : M_or.faceOf (M_or.α (d 1)) ∈ U := by
      have he0_mem : cycFwd ⟨0, by omega⟩ ∈ M_or.dualOutDarts U := by
        rw [hU_out]; exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      have hf0 : M_or.faceOf (d 0) ∈ U := by
        rw [← hcyc_0]
        exact (Finset.mem_filter.mp he0_mem).2.1
      rw [← hd_step01, M_or.faceOf_α_σ (d 0)]
      exact hf0
    have h3_out : M_or.faceOf (M_or.α (d 3)) ∉ U := by
      have hel_mem : cycFwd ⟨m - 1, by omega⟩ ∈ M_or.dualOutDarts U := by
        rw [hU_out]; exact Finset.mem_image.mpr ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, rfl⟩
      have hf2 : M_or.faceOf (d 2) ∉ U := by
        have h := (Finset.mem_filter.mp hel_mem).2.2
        change M_or.faceOf (M_c.α (cycDart ⟨m - 1, by omega⟩)) ∉ U at h
        rwa [hcyc_last, M_c.α_invol] at h
      rw [← hd_step23, M_or.faceOf_α_σ (d 2)]
      exact hf2
    -- Any non-cycle edge cannot cross the dual dicut wall `U`.
    have hwall : ∀ x : D_c, x ∉ C_raw → M_c.α x ∉ C_raw →
        (M_or.faceOf x ∈ U ↔ M_or.faceOf (M_or.α x) ∈ U) := by
      intro x hx hαx
      have hfwd_wall : ∀ e : M_or.FwdDarts, e.1 ∉ C_raw →
          (M_or.faceOf e.1 ∈ U ↔ M_or.faceOf (M_or.α e.1) ∈ U) := by
        intro e he_not
        have hnot_out : e ∉ M_or.dualOutDarts U := by
          rw [hU_out]; intro hmem
          obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hmem
          exact he_not (by rw [← hk]; exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩)
        have hnot_in : e ∉ M_or.dualInDarts U := by
          rw [hU_shore.2.2]; exact Finset.notMem_empty e
        simp only [OrientedCombMap.dualOutDarts, OrientedCombMap.dualInDarts,
          Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hnot_out hnot_in
        exact ⟨hnot_out, fun hα => by by_contra hxU; exact hnot_in hxU hα⟩
      cases hd : M_or.dir x
      · have hα_dir : M_or.dir (M_or.α x) = true := by rw [M_or.dir_α, hd]; rfl
        have h := hfwd_wall ⟨M_or.α x, hα_dir⟩ hαx
        simpa [M_or.α_invol] using h.symm
      · exact hfwd_wall ⟨x, hd⟩ hx
    -- Any dart at a vertex `w ∉ Cverts` is disjoint from `C_raw ∪ α''C_raw`.
    have hnot_C_of_vert : ∀ x : D_c, M.vertOf x.1.1 ∉ Cverts → x ∉ C_raw ∧ M_c.α x ∉ C_raw := by
      intro x hnot
      constructor
      · intro hx
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hx
        apply hnot
        rw [← hk, hcyc_s k]
        exact List.getElem_mem k.2
      · intro hαx
        obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hαx
        apply hnot
        have h1 : M.vertOf x.1.1 = M.vertOf (M.α (cycDart k).1.1) := by
          rw [hk, hαc, M.α_invol]
        rw [h1, hcyc_t k]
        exact List.getElem_mem (Nat.mod_lt _ (by omega))
    -- Around any vertex `w ∉ Cverts`, `faceOf · ∈ U` is invariant across all incident darts.
    have hrot_inv : ∀ x y : D_c, M.vertOf x.1.1 ∉ Cverts →
        M_c.vertOf x = M_c.vertOf y → (M_or.faceOf x ∈ U ↔ M_or.faceOf y ∈ U) := by
      intro x y hxnot hxy
      obtain ⟨r, hr⟩ := (sameCycle_iff_exists_nat_pow M_c.σ x y).mp (orbitOf_eq_iff.mp hxy)
      subst hr
      clear hxy
      induction r with
      | zero => simp
      | succ r ihr =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        let z := (M_c.σ ^ r) x
        have hz_vert : M.vertOf z.1.1 = M.vertOf x.1.1 :=
          (hVc z x).mp (orbitOf_eq_iff.mpr ((sameCycle_iff_exists_nat_pow M_c.σ x z).mpr ⟨r, rfl⟩).symm)
        have hzσ_vert : M.vertOf (M_c.σ z).1.1 = M.vertOf x.1.1 :=
          (hVc (M_c.σ z) x).mp ((M_c.vertOf_σ z).trans ((hVc z x).mpr hz_vert))
        have hnot_zσ := hnot_C_of_vert (M_c.σ z) (hzσ_vert.symm ▸ hxnot)
        have hstep : M_or.faceOf (M_or.σ z) ∈ U ↔ M_or.faceOf z ∈ U := by
          rw [hwall (M_c.σ z) hnot_zσ.1 hnot_zσ.2, M_or.faceOf_α_σ z]
        exact ihr.trans hstep.symm
    -- Every vertex of color `c (u 1)` or `c (u 3)` in `S.erase v` lies strictly outside `Cverts`.
    have hnot_Cverts_of_col : ∀ w : M.Vertex, w ∈ S.erase v →
        (c w = c (u 1) ∨ c w = c (u 3)) → w ∉ Cverts := by
      intro w hwS hcol hwC
      rcases List.mem_cons.mp hwC with rfl | hwP
      · exact (Finset.mem_erase.mp hwS).1 rfl
      · rcases (hP_prop w hwP).2 with h0 | h2 <;> rcases hcol with h1 | h3
        · exact absurd (hcu_inj (h0.symm.trans h1)) (by decide)
        · exact absurd (hcu_inj (h0.symm.trans h3)) (by decide)
        · exact absurd (hcu_inj (h2.symm.trans h1)) (by decide)
        · exact absurd (hcu_inj (h2.symm.trans h3)) (by decide)
    -- Propagate `faceOf x ∈ U` along the `(c (u 1), c (u 3))`-Kempe path from `u 1` to `u 3`.
    have hreach_U : ∀ w : M.Vertex,
        KempeReach G (S.erase v) c (c (u 1)) (c (u 3)) (u 1) w →
        ∃ x : D_c, M.vertOf x.1.1 = w ∧ M_or.faceOf x ∈ U := by
      intro w hw
      induction hw with
      | refl =>
        exact ⟨M_c.α (d 1), by rw [hαc], h1_in⟩
      | @tail a b _ hab ih =>
        obtain ⟨x, hx_vert, hxU⟩ := ih
        have ha_not : a ∉ Cverts := hnot_Cverts_of_col a hab.1 hab.2.2.2.1
        obtain ⟨e_raw, he_s, he_t⟩ := (hadj_iff a b).mp hab.2.2.1
        have he_keep : e_raw ∉ delSet := (hnot_del e_raw).mpr
          ⟨he_s.symm ▸ Finset.mem_of_mem_erase hab.1,
           he_t.symm ▸ Finset.mem_of_mem_erase hab.2.1⟩
        let y_S : D_S := ⟨e_raw, he_keep⟩
        have hy_vertS : M_S.vertOf y_S = M_S.vertOf x.1 := (hVS y_S x.1).mpr (he_s.trans hx_vert.symm)
        have hy_comp : M_S.compOf y_S = comp :=
          (M_S.compOf_eq_iff.mpr (M_S.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp hy_vertS))).trans x.2
        let y : D_c := ⟨y_S, hy_comp⟩
        have hyU : M_or.faceOf y ∈ U :=
          (hrot_inv x y (hx_vert.symm ▸ ha_not) ((hVc x y).mpr (hx_vert.trans he_s.symm))).mp hxU
        have hnot_y := hnot_C_of_vert y (he_s.symm ▸ ha_not)
        have hαyU : M_or.faceOf (M_or.α y) ∈ U := (hwall y hnot_y.1 hnot_y.2).mp hyU
        exact ⟨M_c.α y, by rw [hαc]; exact he_t, hαyU⟩
    obtain ⟨x3, hx3_vert, hx3U⟩ := hreach_U (u 3) h13
    have hu3_not : u 3 ∉ Cverts := hnot_Cverts_of_col (u 3) (hu_mem 3).1 (Or.inr rfl)
    have h3_in : M_or.faceOf (M_or.α (d 3)) ∈ U :=
      (hrot_inv x3 (M_c.α (d 3)) (hx3_vert.symm ▸ hu3_not)
        ((hVc x3 (M_c.α (d 3))).mpr (hx3_vert.trans (by rw [hαc])))).mp hx3U
    exact h3_out h3_in

/-- **FLAGSHIP — Algebraic Zero-Topology Heawood Planar 5-Color Theorem:**
Every simple planar combinatorial map admits a proper vertex `5`-coloring
`c : M.Vertex → Fin 5` (`∀ d : D, c (M.vertOf d) ≠ c (M.vertOf (M.α d))`), proved purely
algebraically via genus-0 cut–cycle duality with zero topology or Jordan curve axioms. -/
theorem planar_five_colorable {M : CombMap D} (hP : M.IsPlanarMap) (hS : M.IsSimpleMap) :
    ∃ c : M.Vertex → Fin 5, ∀ d : D, c (M.vertOf d) ≠ c (M.vertOf (M.α d)) := by
  obtain ⟨c, hc⟩ := kempe_five_color (M.planarKempeGraph hP hS)
  exact ⟨c, fun d => hc (M.vertOf d) (M.vertOf (M.α d)) ⟨hS.1 d, d, rfl, rfl⟩⟩

end CombMap

/-! ## Section 8: Odd Global Mincut Laminarity, Total Unimodularity & Simple Planar Directed 3-Cycle TU -/

section OddGlobalMincutTU

/-- Undirected edge-cut `δ(U)` of a vertex subset `U` in a multigraph `(V, A, arc)`. -/
def undirCut {V A : Type*} [DecidableEq V] [Fintype A] (arc : A → V × V) (U : Finset V) :
    Finset A :=
  Finset.univ.filter fun a =>
    ((arc a).1 ∈ U ∧ (arc a).2 ∉ U) ∨ ((arc a).1 ∉ U ∧ (arc a).2 ∈ U)

/-- Undirected cut cardinality `|δ(U)|`. -/
def undirCutCard {V A : Type*} [DecidableEq V] [Fintype A] (arc : A → V × V) (U : Finset V) : ℕ :=
  (undirCut arc U).card

/-- Undirected edges with one endpoint in `X` and the other in `Y`. -/
def betweenArcs {V A : Type*} [DecidableEq V] [Fintype A] (arc : A → V × V)
    (X Y : Finset V) : Finset A :=
  Finset.univ.filter fun a =>
    ((arc a).1 ∈ X ∧ (arc a).2 ∈ Y) ∨ ((arc a).1 ∈ Y ∧ (arc a).2 ∈ X)

@[simp]
lemma mem_undirCut {V A : Type*} [DecidableEq V] [Fintype A] {arc : A → V × V}
    {U : Finset V} {a : A} :
    a ∈ undirCut arc U ↔ ((arc a).1 ∈ U ∧ (arc a).2 ∉ U) ∨ ((arc a).1 ∉ U ∧ (arc a).2 ∈ U) := by
  simp [undirCut]

lemma undirCut_compl {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    (arc : A → V × V) (U : Finset V) :
    undirCut arc (Finset.univ \ U) = undirCut arc U := by
  ext a
  simp only [mem_undirCut, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
  tauto

lemma undirCutCard_compl {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    (arc : A → V × V) (U : Finset V) :
    undirCutCard arc (Finset.univ \ U) = undirCutCard arc U := by
  simp [undirCutCard, undirCut_compl]

/-- Exact submodular identity for undirected cut sizes:
`|δ(U ∩ W)| + |δ(U ∪ W)| + 2 * |E(U \ W, W \ U)| = |δ(U)| + |δ(W)|`. -/
theorem undirCutCard_submodular_eq {V A : Type*} [DecidableEq V] [Fintype A]
    (arc : A → V × V) (U W : Finset V) :
    undirCutCard arc (U ∩ W) + undirCutCard arc (U ∪ W) +
      2 * (betweenArcs arc (U \ W) (W \ U)).card =
      undirCutCard arc U + undirCutCard arc W := by
  simp only [undirCutCard, undirCut, betweenArcs, Finset.card_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h1 : (arc a).1 ∈ U <;> by_cases h2 : (arc a).1 ∈ W <;>
    by_cases h3 : (arc a).2 ∈ U <;> by_cases h4 : (arc a).2 ∈ W <;>
    simp [h1, h2, h3, h4]

/-- Exact posimodular identity for undirected cut sizes:
`|δ(U \ W)| + |δ(W \ U)| + 2 * |E(U ∩ W, V \ (U ∪ W))| = |δ(U)| + |δ(W)|`. -/
theorem undirCutCard_posimodular_eq {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    (arc : A → V × V) (U W : Finset V) :
    undirCutCard arc (U \ W) + undirCutCard arc (W \ U) +
      2 * (betweenArcs arc (U ∩ W) (Finset.univ \ (U ∪ W))).card =
      undirCutCard arc U + undirCutCard arc W := by
  simp only [undirCutCard, undirCut, betweenArcs, Finset.card_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h1 : (arc a).1 ∈ U <;> by_cases h2 : (arc a).1 ∈ W <;>
    by_cases h3 : (arc a).2 ∈ U <;> by_cases h4 : (arc a).2 ∈ W <;>
    simp [h1, h2, h3, h4]

/-- Exact disjoint-union identity for undirected cut sizes:
for disjoint `X, Y`, `|δ(X ∪ Y)| + 2 * |E(X, Y)| = |δ(X)| + |δ(Y)|`. -/
theorem undirCutCard_disjoint_union_eq {V A : Type*} [DecidableEq V] [Fintype A]
    (arc : A → V × V) {X Y : Finset V} (hdisj : Disjoint X Y) :
    undirCutCard arc (X ∪ Y) + 2 * (betweenArcs arc X Y).card =
      undirCutCard arc X + undirCutCard arc Y := by
  simp only [undirCutCard, undirCut, betweenArcs, Finset.card_filter, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hd1 : ¬ ((arc a).1 ∈ X ∧ (arc a).1 ∈ Y) := fun h => Finset.disjoint_left.mp hdisj h.1 h.2
  have hd2 : ¬ ((arc a).2 ∈ X ∧ (arc a).2 ∈ Y) := fun h => Finset.disjoint_left.mp hdisj h.1 h.2
  by_cases h1 : (arc a).1 ∈ X <;> by_cases h2 : (arc a).1 ∈ Y <;>
    by_cases h3 : (arc a).2 ∈ X <;> by_cases h4 : (arc a).2 ∈ Y <;>
    simp_all

/-- **Odd Global Mincut Non-Crossing Theorem:**
In ANY finite multigraph whose global minimum cut size `lam` is odd, no two minimum-cut shores
`U, W` can cross (`¬ Crosses U W`). -/
theorem odd_mincut_not_crosses {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    (arc : A → V × V) {lam : ℕ} (hodd : Odd lam)
    (hmin : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → lam ≤ undirCutCard arc X)
    {U W : Finset V} (hU : undirCutCard arc U = lam) (hW : undirCutCard arc W = lam) :
    ¬ Crosses U W := by
  intro hcross
  have hI_ne : (U ∩ W).Nonempty := hcross.1
  have hI_prop : U ∩ W ≠ Finset.univ := by
    intro hu
    obtain ⟨x, hx⟩ := Finset.sdiff_nonempty.mpr hcross.2.2.1
    have hmem : x ∈ U ∩ W := hu ▸ Finset.mem_univ x
    exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mp hmem).2
  have hUcup_ne : (U ∪ W).Nonempty := hI_ne.mono (Finset.inter_subset_left.trans Finset.subset_union_left)
  have hUcup_prop : U ∪ W ≠ Finset.univ := hcross.2.1
  have hUW_ne : (U \ W).Nonempty := Finset.sdiff_nonempty.mpr hcross.2.2.1
  have hUW_prop : U \ W ≠ Finset.univ := by
    intro hu
    obtain ⟨x, hx⟩ := hI_ne
    have hmem : x ∈ U \ W := hu ▸ Finset.mem_univ x
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_inter.mp hx).2
  have hWU_ne : (W \ U).Nonempty := Finset.sdiff_nonempty.mpr hcross.2.2.2
  have hWU_prop : W \ U ≠ Finset.univ := by
    intro hu
    obtain ⟨x, hx⟩ := hI_ne
    have hmem : x ∈ W \ U := hu ▸ Finset.mem_univ x
    exact (Finset.mem_sdiff.mp hmem).2 (Finset.mem_inter.mp hx).1
  have h1 : lam ≤ undirCutCard arc (U ∩ W) := hmin (U ∩ W) hI_ne hI_prop
  have h2 : lam ≤ undirCutCard arc (U ∪ W) := hmin (U ∪ W) hUcup_ne hUcup_prop
  have h3 : lam ≤ undirCutCard arc (U \ W) := hmin (U \ W) hUW_ne hUW_prop
  have h4 : lam ≤ undirCutCard arc (W \ U) := hmin (W \ U) hWU_ne hWU_prop
  have hsub := undirCutCard_submodular_eq arc U W
  have hpos := undirCutCard_posimodular_eq arc U W
  have hI_eq : undirCutCard arc (U ∩ W) = lam := by omega
  have hUW_eq : undirCutCard arc (U \ W) = lam := by omega
  have hdisj : Disjoint (U ∩ W) (U \ W) := Finset.disjoint_left.mpr fun x hx1 hx2 =>
    (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
  have hunion : (U ∩ W) ∪ (U \ W) = U := by
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    by_cases h : x ∈ W <;> simp [h]
  have hdu := undirCutCard_disjoint_union_eq arc hdisj
  rw [hunion, hU, hI_eq, hUW_eq] at hdu
  rcases hodd with ⟨k, rfl⟩
  omega

/-- **Odd Global Mincut Cross-Freeness Theorem:**
In any finite multigraph with odd edge-connectivity lower bound `lam`, the family of all proper
nonempty minimum-cut shores of size `lam` is cross-free. -/
theorem odd_mincut_isCrossFree {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    (arc : A → V × V) {lam : ℕ} (hodd : Odd lam)
    (hmin : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → lam ≤ undirCutCard arc X) :
    TotalUnimodularity.IsCrossFree
      (Finset.univ.filter fun U : Finset V =>
        U.Nonempty ∧ U ≠ Finset.univ ∧ undirCutCard arc U = lam) := by
  rw [isCrossFree_iff_no_crossing]
  intro U hU W hW
  exact odd_mincut_not_crosses arc hodd hmin
    (Finset.mem_filter.mp hU).2.2.2 (Finset.mem_filter.mp hW).2.2.2

/-- **Rooted Odd Global Mincut Laminarity Theorem:**
Rooting away from any vertex `v₀`, all minimum cuts of size `lam` (with `Odd lam`) form a laminar
family. -/
theorem odd_mincut_rooted_isLaminar {V A : Type*} [Fintype V] [DecidableEq V] [Fintype A]
    (arc : A → V × V) (v₀ : V) {lam : ℕ} (hodd : Odd lam)
    (hmin : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → lam ≤ undirCutCard arc X) :
    TotalUnimodularity.IsLaminar
      (Finset.univ.filter fun U : Finset V =>
        U.Nonempty ∧ U ≠ Finset.univ ∧ v₀ ∉ U ∧ undirCutCard arc U = lam) := by
  intro U hU W hW
  have hnc := odd_mincut_not_crosses arc hodd hmin
    (Finset.mem_filter.mp hU).2.2.2.2 (Finset.mem_filter.mp hW).2.2.2.2
  rw [not_crosses_iff] at hnc
  rcases hnc with h1 | h2 | h3 | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr h3)
  · exfalso
    have hv : v₀ ∈ U ∪ W := h4 ▸ Finset.mem_univ v₀
    rcases Finset.mem_union.mp hv with hvU | hvW
    · exact (Finset.mem_filter.mp hU).2.2.2.1 hvU
    · exact (Finset.mem_filter.mp hW).2.2.2.1 hvW

/-- **Odd Global Mincut Signed-Cut TU Theorem:**
For any subfamily `ℱ` of minimum cuts of odd size `lam`, the signed cut matrix
`signedCutMatrix ℱ arc` is totally unimodular. -/
theorem odd_mincut_signedCut_isTotallyUnimodular {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A] [DecidableEq A]
    (arc : A → V × V) {lam : ℕ} (hodd : Odd lam)
    (hmin : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → lam ≤ undirCutCard arc X)
    (ℱ : Finset (Finset V))
    (hℱ : ∀ U ∈ ℱ, U.Nonempty ∧ U ≠ Finset.univ ∧ undirCutCard arc U = lam) :
    TotalUnimodularity.IsTotallyUnimodular (signedCutMatrix ℱ arc) := by
  have hcf : TotalUnimodularity.IsCrossFree ℱ := by
    rw [isCrossFree_iff_no_crossing]
    intro U hU W hW
    exact odd_mincut_not_crosses arc hodd hmin (hℱ U hU).2.2 (hℱ W hW).2.2
  exact crossFree_signedCut_isTotallyUnimodular ℱ hcf arc

/-- **Odd Global Mincut Dicut Equitable Row Signing & TU Theorem:**
For any subfamily `ℱ` of outgoing minimum dicuts (`δ⁻(U) = ∅`, `|δ(U)| = lam`, `Odd lam`), the
`{0, 1}` dicut–arc incidence matrix `dicutMatrix ℱ arc` satisfies Ghouila-Houri's equitable row
signing and is totally unimodular. -/
theorem odd_mincut_dicut_equitableRowSigning {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A]
    (arc : A → V × V) {lam : ℕ} (hodd : Odd lam)
    (hmin : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → lam ≤ undirCutCard arc X)
    (ℱ : Finset (Finset V))
    (hℱ : ∀ U ∈ ℱ, U.Nonempty ∧ U ≠ Finset.univ ∧ undirCutCard arc U = lam)
    (hdicut : ∀ U ∈ ℱ, ∀ a : A, ¬ ((arc a).1 ∉ U ∧ (arc a).2 ∈ U)) :
    TotalUnimodularity.HasEquitableRowSigning (TotalUnimodularity.dicutMatrix ℱ arc) := by
  have hcf : TotalUnimodularity.IsCrossFree ℱ := by
    rw [isCrossFree_iff_no_crossing]
    intro U hU W hW
    exact odd_mincut_not_crosses arc hodd hmin (hℱ U hU).2.2 (hℱ W hW).2.2
  exact TotalUnimodularity.crossFree_dicut_equitableRowSigning ℱ hcf arc hdicut

theorem odd_mincut_dicut_isTotallyUnimodular {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A]
    (arc : A → V × V) {lam : ℕ} (hodd : Odd lam)
    (hmin : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → lam ≤ undirCutCard arc X)
    (ℱ : Finset (Finset V))
    (hℱ : ∀ U ∈ ℱ, U.Nonempty ∧ U ≠ Finset.univ ∧ undirCutCard arc U = lam)
    (hdicut : ∀ U ∈ ℱ, ∀ a : A, ¬ ((arc a).1 ∉ U ∧ (arc a).2 ∈ U)) :
    TotalUnimodularity.IsTotallyUnimodular (TotalUnimodularity.dicutMatrix ℱ arc) :=
  TotalUnimodularity.isTotallyUnimodular_of_equitableRowSigning
    (odd_mincut_dicut_equitableRowSigning arc hodd hmin ℱ hℱ hdicut)

/-- **Odd Global Mincut Directed-Cut Unsigned TU Theorem (Both Orientations Allowed):**
For ANY subfamily `ℱ` of minimum cuts of odd size `lam` that are directed in EITHER direction
(`δ⁻(U) = ∅ ∨ δ⁺(U) = ∅`), the unsigned `{0, 1}` cut-edge incidence matrix
`M U a = 1[a ∈ undirCut arc U]` is totally unimodular! -/
theorem odd_mincut_directed_isTotallyUnimodular {V A : Type*} [Fintype V] [DecidableEq V]
    [Fintype A]
    (arc : A → V × V) {lam : ℕ} (hodd : Odd lam)
    (hmin : ∀ X : Finset V, X.Nonempty → X ≠ Finset.univ → lam ≤ undirCutCard arc X)
    (ℱ : Finset (Finset V))
    (hℱ : ∀ U ∈ ℱ, U.Nonempty ∧ U ≠ Finset.univ ∧ undirCutCard arc U = lam)
    (hdir : ∀ U ∈ ℱ,
      (∀ a : A, ¬ ((arc a).1 ∉ U ∧ (arc a).2 ∈ U)) ∨
      (∀ a : A, ¬ ((arc a).1 ∈ U ∧ (arc a).2 ∉ U))) :
    TotalUnimodularity.IsTotallyUnimodular
      (fun (U : {U : Finset V // U ∈ ℱ}) (a : A) =>
        if a ∈ undirCut arc U.1 then (1 : ℤ) else 0) := by
  let flip : Finset V → Finset V := fun U =>
    if ∀ a : A, ¬ ((arc a).1 ∉ U ∧ (arc a).2 ∈ U) then U else Finset.univ \ U
  let ℱ' : Finset (Finset V) := ℱ.image flip
  have hℱ' : ∀ W ∈ ℱ', W.Nonempty ∧ W ≠ Finset.univ ∧ undirCutCard arc W = lam := by
    intro W hW
    rcases Finset.mem_image.mp hW with ⟨U, hU, rfl⟩
    obtain ⟨hUne, hUprop, hUcard⟩ := hℱ U hU
    dsimp only [flip]
    split_ifs
    · exact ⟨hUne, hUprop, hUcard⟩
    · refine ⟨?_, ?_, by rw [undirCutCard_compl]; exact hUcard⟩
      · obtain ⟨v, hv⟩ := exists_not_mem_of_ne_univ hUprop
        exact ⟨v, Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩⟩
      · intro hu
        obtain ⟨v, hv⟩ := hUne
        have hmem : v ∈ Finset.univ \ U := by rw [hu]; exact Finset.mem_univ v
        exact (Finset.mem_sdiff.mp hmem).2 hv
  have hdicut' : ∀ W ∈ ℱ', ∀ a : A, ¬ ((arc a).1 ∉ W ∧ (arc a).2 ∈ W) := by
    intro W hW a
    rcases Finset.mem_image.mp hW with ⟨U, hU, rfl⟩
    dsimp only [flip]
    split_ifs with h
    · exact h a
    · have h2 : ∀ b : A, ¬ ((arc b).1 ∈ U ∧ (arc b).2 ∉ U) := (hdir U hU).resolve_left h
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
      exact h2 a
  have hTU' := odd_mincut_dicut_isTotallyUnimodular arc hodd hmin ℱ' hℱ' hdicut'
  have hsub_eq : (fun (U : {U : Finset V // U ∈ ℱ}) (a : A) =>
      if a ∈ undirCut arc U.1 then (1 : ℤ) else 0) =
      (TotalUnimodularity.dicutMatrix ℱ' arc).submatrix
        (fun U : {U : Finset V // U ∈ ℱ} => ⟨flip U.1, Finset.mem_image_of_mem flip U.2⟩) id := by
    ext U a
    simp only [Matrix.submatrix_apply, id_eq, TotalUnimodularity.dicutMatrix, mem_undirCut]
    have hiff : ((arc a).1 ∈ U.1 ∧ (arc a).2 ∉ U.1 ∨ (arc a).1 ∉ U.1 ∧ (arc a).2 ∈ U.1) ↔
        ((arc a).1 ∈ flip U.1 ∧ (arc a).2 ∉ flip U.1) := by
      dsimp only [flip]
      by_cases hfl : ∀ b : A, ¬ ((arc b).1 ∉ U.1 ∧ (arc b).2 ∈ U.1)
      · rw [ite_eq_left hfl]
        constructor
        · rintro (h | h)
          · exact h
          · exact False.elim (hfl a h)
        · exact Or.inl
      · rw [ite_eq_right hfl]
        have hno : ¬ ((arc a).1 ∈ U.1 ∧ (arc a).2 ∉ U.1) := (hdir U.1 U.2).resolve_left hfl a
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]
        constructor
        · rintro (h | h)
          · exact False.elim (hno h)
          · exact h
        · exact Or.inr
    by_cases h : (arc a).1 ∈ U.1 ∧ (arc a).2 ∉ U.1 ∨ (arc a).1 ∉ U.1 ∧ (arc a).2 ∈ U.1
    · simp [h, hiff.mp h]
    · simp [h, mt hiff.mpr h]
  rw [hsub_eq]
  exact hTU'.submatrix _ _

/-- **Block-Diagonal Closure of Ghouila-Houri Equitable Row Signing:**
If a matrix `M : Matrix R C ℤ` is block-diagonal with respect to `rowComp : R → K` and
`colComp : C → K`, and every block satisfies `HasEquitableRowSigning`, then `M` satisfies
`HasEquitableRowSigning`. -/
theorem blockDiag_hasEquitableRowSigning {R C K : Type*} [DecidableEq K]
    (M : Matrix R C ℤ) (rowComp : R → K) (colComp : C → K)
    (hblock : ∀ r c, rowComp r ≠ colComp c → M r c = 0)
    (hsign : ∀ k : K, TotalUnimodularity.HasEquitableRowSigning
      (M.submatrix (Subtype.val : {r : R // rowComp r = k} → R)
                   (Subtype.val : {c : C // colComp c = k} → C))) :
    TotalUnimodularity.HasEquitableRowSigning M := by
  intro S _
  let Sk (k : K) : Finset {r : R // rowComp r = k} :=
    (S.filter fun r => rowComp r = k).attach.map
      ⟨fun x : {r : R // r ∈ S.filter fun r => rowComp r = k} => ⟨x.1, (Finset.mem_filter.mp x.2).2⟩,
       fun x y h => Subtype.ext (congrArg (fun z : {r : R // rowComp r = k} => z.1) h)⟩
  have hεk : ∀ k : K, ∃ εk : {r : R // rowComp r = k} → ℤ,
      (∀ r ∈ Sk k, εk r = 1 ∨ εk r = -1) ∧
      ∀ c : {c : C // colComp c = k},
        (∑ r ∈ Sk k, εk r * M r.1 c.1) ∈ ({-1, 0, 1} : Set ℤ) := by
    intro k
    by_cases hne : (Sk k).Nonempty
    · exact hsign k (Sk k) hne
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine ⟨fun _ => 1, fun _ _ => Or.inl rfl, fun c => by simp [hne]⟩
  choose εk hεk_pm hεk_sum using hεk
  let ε : R → ℤ := fun r => εk (rowComp r) ⟨r, rfl⟩
  refine ⟨ε, fun r hr => ?_, fun c => ?_⟩
  · refine hεk_pm (rowComp r) ⟨r, rfl⟩ ?_
    have hr' : r ∈ S.filter fun x => rowComp x = rowComp r :=
      Finset.mem_filter.mpr ⟨hr, rfl⟩
    exact Finset.mem_map.mpr ⟨⟨r, hr'⟩, Finset.mem_attach _ _, rfl⟩
  · let k := colComp c
    have hsum_eq : ∑ r ∈ S, ε r * M r c =
        ∑ r ∈ Sk k, εk k r * M r.1 c := by
      have h1 : ∑ r ∈ S, ε r * M r c =
          ∑ r ∈ S.filter (fun r => rowComp r = k), ε r * M r c := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot => ?_
        have hne : rowComp r ≠ k := fun heq => hnot (Finset.mem_filter.mpr ⟨hr, heq⟩)
        rw [hblock r c hne, mul_zero]
      rw [h1]
      dsimp only [Sk]
      rw [Finset.sum_map, ← Finset.sum_attach (S.filter fun r => rowComp r = k)]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hε_eq : ∀ (r : R) (k' : K) (hr : rowComp r = k'), ε r = εk k' ⟨r, hr⟩ :=
        fun r _ hr => by cases hr; rfl
      rw [hε_eq x.1 k (Finset.mem_filter.mp x.2).2]
      rfl
    rw [hsum_eq]
    exact hεk_sum k ⟨c, rfl⟩

/-- **Block-Diagonal Closure of Total Unimodularity:** -/
theorem blockDiag_isTotallyUnimodular {R C K : Type*} [DecidableEq K]
    (M : Matrix R C ℤ) (rowComp : R → K) (colComp : C → K)
    (hblock : ∀ r c, rowComp r ≠ colComp c → M r c = 0)
    (hsign : ∀ k : K, TotalUnimodularity.HasEquitableRowSigning
      (M.submatrix (Subtype.val : {r : R // rowComp r = k} → R)
                   (Subtype.val : {c : C // colComp c = k} → C))) :
    TotalUnimodularity.IsTotallyUnimodular M :=
  TotalUnimodularity.isTotallyUnimodular_of_equitableRowSigning
    (blockDiag_hasEquitableRowSigning M rowComp colComp hblock hsign)

end OddGlobalMincutTU

namespace CombMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Component restriction preserves `faceOf` equality. -/
lemma compSub_faceOf_eq_iff (M : CombMap D) (c : M.Comp)
    (x y : {d : D // M.compOf d = c}) :
    (M.compSub c).faceOf x = (M.compSub c).faceOf y ↔ M.faceOf x.1 = M.faceOf y.1 := by
  simp only [CombMap.faceOf, orbitOf_eq_iff]
  exact CombMap.restrictSub_sameCycle_iff M.φ (M.compSub c).φ (fun _ => rfl) x y

/-- Canonical face embedding from a connected component `M.compSub c` into `M`. -/
noncomputable def compSub_faceLift (M : CombMap D) (c : M.Comp) : (M.compSub c).Face → M.Face :=
  Quotient.lift (fun x => M.faceOf x.1) fun x y h =>
    (M.compSub_faceOf_eq_iff c x y).mp (orbitOf_eq_iff.mpr h)

lemma compSub_faceLift_faceOf (M : CombMap D) (c : M.Comp) (x : {d : D // M.compOf d = c}) :
    M.compSub_faceLift c ((M.compSub c).faceOf x) = M.faceOf x.1 := rfl

lemma compSub_faceLift_injective (M : CombMap D) (c : M.Comp) :
    Function.Injective (M.compSub_faceLift c) := by
  intro f₁ f₂ h
  obtain ⟨x, rfl⟩ := orbitOf_surjective (M.compSub c).φ f₁
  obtain ⟨y, rfl⟩ := orbitOf_surjective (M.compSub c).φ f₂
  exact (M.compSub_faceOf_eq_iff c x y).mpr h

lemma compSub_faceLift_disjoint (M : CombMap D) {c₁ c₂ : M.Comp} (hne : c₁ ≠ c₂)
    (f₁ : (M.compSub c₁).Face) (f₂ : (M.compSub c₂).Face) :
    M.compSub_faceLift c₁ f₁ ≠ M.compSub_faceLift c₂ f₂ := by
  obtain ⟨x, rfl⟩ := orbitOf_surjective (M.compSub c₁).φ f₁
  obtain ⟨y, rfl⟩ := orbitOf_surjective (M.compSub c₂).φ f₂
  intro heq
  have hsc : M.φ.SameCycle x.1 y.1 := orbitOf_eq_iff.mp heq
  have hrel : M.compRel x.1 y.1 := M.compRel_of_sameCycle_φ hsc
  exact hne (x.2.symm.trans ((M.compOf_eq_iff.mpr hrel).trans y.2))

end CombMap

namespace OrientedCombMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Simple Connected Map Dual-Cut Lower Bound (`≥ 3`, All Genera!):**
In ANY connected simple oriented combinatorial map `M`, EVERY nontrivial undirected dual cut
separating a proper nonempty face set `U` from `Uᶜ` contains at least `3` edges! -/
theorem simple_dual_cut_card_ge_three {M : OrientedCombMap D}
    (hconn : M.numComps = 1) (hS : M.IsSimpleMap)
    {U : Finset M.Face} (hUne : U.Nonempty) (hUprop : U ≠ Finset.univ) :
    3 ≤ undirCutCard (fun e : M.FwdDarts => (M.faceOf e.1, M.faceOf (M.α e.1))) U := by
  -- Reorient `M` so every edge crossing `U` points OUT of `U`, making `U` a dual dicut shore!
  let ord : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let dirU : D → Bool := fun d =>
    if M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∉ U then true
    else if M.faceOf d ∉ U ∧ M.faceOf (M.α d) ∈ U then false
    else decide (ord d < ord (M.α d))
  have hdirU_α : ∀ d : D, dirU (M.α d) = !dirU d := by
    intro d
    dsimp only [dirU]
    rw [M.α_invol]
    by_cases h1 : M.faceOf d ∈ U <;> by_cases h2 : M.faceOf (M.α d) ∈ U
    · simp only [h1, h2, not_true_eq_false, and_false, false_and, ↓reduceIte]
      have hne : ord d ≠ ord (M.α d) := fun h => M.α_ne d (ord.injective h).symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt, not_lt.mpr (le_of_lt hlt)]
      · simp [hgt, not_lt.mpr (le_of_lt hgt)]
    · simp [h1, h2]
    · simp [h1, h2]
    · simp only [h1, h2, not_false_eq_true, and_false, false_and, ↓reduceIte]
      have hne : ord d ≠ ord (M.α d) := fun h => M.α_ne d (ord.injective h).symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · simp [hlt, not_lt.mpr (le_of_lt hlt)]
      · simp [hgt, not_lt.mpr (le_of_lt hgt)]
  let MU : OrientedCombMap D := ⟨M.toCombMap, dirU, hdirU_α⟩
  have hU_shore : MU.IsDualDicutShore U := by
    refine ⟨hUne, hUprop, ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases Finset.mem_filter.mp he with ⟨_, hnot, hin⟩
    have hfalse : dirU e.1 = false := by
      dsimp only [dirU]
      rw [ite_eq_right (fun h => hnot h.1), ite_eq_left ⟨hnot, hin⟩]
    have htrue : dirU e.1 = true := e.2
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  -- Every dual dicut of a connected map is a nonempty primal directed circulation (`dual_dicut_is_dicycle`)!
  have hC : MU.IsDicycle (MU.dualOutDarts U) := MU.dual_dicut_is_dicycle hconn hU_shore
  -- Identify `|MU.dualOutDarts U| = |undirCut arc U|` via canonical edge bijection.
  have hcard_eq : (MU.dualOutDarts U).card =
      undirCutCard (fun e : M.FwdDarts => (M.faceOf e.1, M.faceOf (M.α e.1))) U := by
    let toM : MU.FwdDarts → M.FwdDarts := fun e =>
      if h : M.dir e.1 = true then ⟨e.1, h⟩
      else ⟨M.α e.1, by rw [M.dir_α]; cases hd : M.dir e.1 <;> simp_all⟩
    refine Finset.card_bij (fun e _ => toM e) (fun e he => ?_) (fun e₁ _ e₂ _ h => ?_) (fun e he => ?_)
    · rcases Finset.mem_filter.mp he with ⟨_, h1, h2⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [toM]
      split_ifs with hd
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨h2, by simpa [M.α_invol] using h1⟩
    · dsimp only [toM] at h
      split_ifs at h with hd1 hd2 hd2
      · exact Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h)
      · exfalso
        have hα : e₁.1 = M.α e₂.1 := congrArg (fun z : M.FwdDarts => z.1) h
        have hdir := MU.dir_α e₂.1
        rw [← hα, e₁.2, e₂.2] at hdir
        exact Bool.noConfusion hdir
      · exfalso
        have hα : M.α e₁.1 = e₂.1 := congrArg (fun z : M.FwdDarts => z.1) h
        have hdir := MU.dir_α e₁.1
        rw [hα, e₁.2, e₂.2] at hdir
        exact Bool.noConfusion hdir
      · exact Subtype.ext (M.α.injective (congrArg (fun z : M.FwdDarts => z.1) h))
    · rcases Finset.mem_filter.mp he with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · have hdirU : dirU e.1 = true := by simp [dirU, h1, h2]
        refine ⟨⟨e.1, hdirU⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, ?_⟩
        simp [toM, e.2]
      · have hdirU : dirU (M.α e.1) = true := by simp [dirU, h1, h2, M.α_invol]
        refine ⟨⟨M.α e.1, hdirU⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2, by simpa [MU, M.α_invol] using h1⟩, ?_⟩
        have hfalse : M.dir (M.α e.1) ≠ true := by rw [M.dir_α, e.2]; decide
        simp [toM, hfalse, M.α_invol]
  rw [← hcard_eq]
  -- Extract 3 distinct arcs `e₁, e₂, e₃ ∈ C := MU.dualOutDarts U` using simplicity!
  set C := MU.dualOutDarts U
  obtain ⟨e₁, he₁⟩ := hC.1
  let u : M.Vertex := MU.src e₁
  let v : M.Vertex := MU.tgt e₁
  have huv : u ≠ v := hS.1 e₁.1
  have hin_v : 0 < MU.inDegC C v :=
    Finset.card_pos.mpr ⟨e₁, Finset.mem_filter.mpr ⟨he₁, rfl⟩⟩
  have hout_v : 0 < MU.outDegC C v := by rw [hC.2 v]; exact hin_v
  obtain ⟨e₂, he₂_flt⟩ := Finset.card_pos.mp hout_v
  rcases Finset.mem_filter.mp he₂_flt with ⟨he₂, hsrc₂⟩
  let w : M.Vertex := MU.tgt e₂
  have hvw : v ≠ w := by rw [← hsrc₂]; exact hS.1 e₂.1
  have huw : u ≠ w := by
    intro heq
    have h1 : M.vertOf (M.α e₂.1) = M.vertOf e₁.1 := heq.symm
    have h2 : M.vertOf (M.α (M.α e₂.1)) = M.vertOf (M.α e₁.1) := by
      rw [M.α_invol]; exact hsrc₂
    have hdart : M.α e₂.1 = e₁.1 := hS.2 (M.α e₂.1) e₁.1 h1 h2
    have hdir := MU.dir_α e₂.1
    rw [hdart, e₁.2, e₂.2] at hdir
    exact Bool.noConfusion hdir
  have hin_w : 0 < MU.inDegC C w :=
    Finset.card_pos.mpr ⟨e₂, Finset.mem_filter.mpr ⟨he₂, rfl⟩⟩
  have hout_w : 0 < MU.outDegC C w := by rw [hC.2 w]; exact hin_w
  obtain ⟨e₃, he₃_flt⟩ := Finset.card_pos.mp hout_w
  rcases Finset.mem_filter.mp he₃_flt with ⟨he₃, hsrc₃⟩
  have hne12 : e₁ ≠ e₂ := fun h => huv (by change MU.src e₁ = v; rw [h]; exact hsrc₂)
  have hne13 : e₁ ≠ e₃ := fun h => huw (by change MU.src e₁ = w; rw [h]; exact hsrc₃)
  have hne23 : e₂ ≠ e₃ := fun h => hvw (hsrc₂.symm.trans (by rw [h]; exact hsrc₃))
  have hsub : ({e₁, e₂, e₃} : Finset MU.FwdDarts) ⊆ C := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard3 : ({e₁, e₂, e₃} : Finset MU.FwdDarts).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23]
  exact hcard3 ▸ Finset.card_le_card hsub

/-- All darts of any simple directed cycle lie in a single connected component of `M`. -/
lemma simple_dicycle_same_comp (M : OrientedCombMap D)
    {C : Finset M.FwdDarts} (hC : M.IsSimpleDicycle C)
    {e₁ e₂ : M.FwdDarts} (h1 : e₁ ∈ C) (h2 : e₂ ∈ C) :
    M.compOf e₁.1 = M.compOf e₂.1 := by
  let k := M.compOf e₁.1
  let Ck : Finset M.FwdDarts := C.filter fun e => M.compOf e.1 = k
  have hCk_sub : Ck ⊆ C := Finset.filter_subset _ _
  have hCk_ne : Ck.Nonempty := ⟨e₁, Finset.mem_filter.mpr ⟨h1, rfl⟩⟩
  have hCk_dc : M.IsDicycle Ck := by
    refine ⟨hCk_ne, fun v => ?_⟩
    obtain ⟨d, rfl⟩ := orbitOf_surjective M.σ v
    have hcomp_src : ∀ e : M.FwdDarts, M.src e = M.vertOf d → M.compOf e.1 = M.compOf d := fun e hs =>
      M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp hs))
    have hcomp_tgt : ∀ e : M.FwdDarts, M.tgt e = M.vertOf d → M.compOf e.1 = M.compOf d := fun e ht =>
      (M.compOf_α e.1).symm.trans
        (M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp ht)))
    by_cases hdk : M.compOf d = k
    · have ho : Ck.filter (fun e => M.src e = M.vertOf d) = C.filter (fun e => M.src e = M.vertOf d) := by
        ext e; simp only [Ck, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hcomp_src e h.2).trans hdk⟩, h.2⟩⟩
      have hi : Ck.filter (fun e => M.tgt e = M.vertOf d) = C.filter (fun e => M.tgt e = M.vertOf d) := by
        ext e; simp only [Ck, Finset.mem_filter]
        exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hcomp_tgt e h.2).trans hdk⟩, h.2⟩⟩
      change M.outDegC Ck (M.vertOf d) = M.inDegC Ck (M.vertOf d)
      simp only [outDegC, inDegC, ho, hi]
      exact hC.1.2 (M.vertOf d)
    · have ho : Ck.filter (fun e => M.src e = M.vertOf d) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heCk, hs⟩
        exact hdk ((hcomp_src e hs).symm.trans (Finset.mem_filter.mp heCk).2)
      have hi : Ck.filter (fun e => M.tgt e = M.vertOf d) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heCk, ht⟩
        exact hdk ((hcomp_tgt e ht).symm.trans (Finset.mem_filter.mp heCk).2)
      change M.outDegC Ck (M.vertOf d) = M.inDegC Ck (M.vertOf d)
      simp only [outDegC, inDegC, ho, hi]
  have hCk_eq : Ck = C := hC.2.2 Ck hCk_sub hCk_dc
  have h2' : e₂ ∈ Ck := hCk_eq ▸ h2
  exact (Finset.mem_filter.mp h2').2.symm

/-- Finite family of all simple directed 3-cycles of `M`. -/
noncomputable def dicycles3 (M : OrientedCombMap D) : Finset (Finset M.FwdDarts) :=
  Finset.univ.filter fun C => M.IsSimpleDicycle C ∧ C.card = 3

/-- The `{0, 1}` incidence matrix of all simple directed 3-cycles vs. forward darts of `M`. -/
noncomputable def dicycle3Matrix (M : OrientedCombMap D) :
    Matrix {C : Finset M.FwdDarts // C ∈ M.dicycles3} M.FwdDarts ℤ :=
  fun C e => if e ∈ C.1 then 1 else 0

/-- Restrict a simple directed cycle lying in component `k` to `M.compSubOriented k`. -/
private lemma compSubOriented_dicycle_restrict (M : OrientedCombMap D) (k : M.Comp)
    {C : Finset M.FwdDarts} (hC : M.IsSimpleDicycle C)
    (hCk : ∀ e ∈ C, M.compOf e.1 = k) :
    let Mk := M.compSubOriented k
    let Csub : Finset Mk.FwdDarts := Finset.univ.filter fun e => (⟨e.1.1, e.2⟩ : M.FwdDarts) ∈ C
    Mk.IsSimpleDicycle Csub ∧ Csub.card = C.card := by
  intro Mk Csub
  have hcard : Csub.card = C.card := by
    refine Finset.card_bij (fun e _ => (⟨e.1.1, e.2⟩ : M.FwdDarts))
      (fun e he => (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h)))
      (fun e he => ⟨⟨⟨e.1, hCk e he⟩, e.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
  have hsub_ne : Csub.Nonempty := by
    obtain ⟨e, he⟩ := hC.1.1
    exact ⟨⟨⟨e.1, hCk e he⟩, e.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩⟩
  have hdeg_eq : ∀ x : {d : D // M.compOf d = k},
      Mk.outDegC Csub (Mk.vertOf x) = M.outDegC C (M.vertOf x.1) ∧
      Mk.inDegC Csub (Mk.vertOf x) = M.inDegC C (M.vertOf x.1) := by
    intro x
    constructor
    · refine Finset.card_bij (fun e _ => (⟨e.1.1, e.2⟩ : M.FwdDarts))
        (fun e he => by
          rcases Finset.mem_filter.mp he with ⟨heC, hs⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heC).2,
            (M.toCombMap.compSub_vertOf_eq_iff k e.1 x).mp hs⟩)
        (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h)))
        (fun e he => by
          rcases Finset.mem_filter.mp he with ⟨heC, hs⟩
          exact ⟨⟨⟨e.1, hCk e heC⟩, e.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC⟩,
              (M.toCombMap.compSub_vertOf_eq_iff k ⟨e.1, hCk e heC⟩ x).mpr hs⟩, rfl⟩)
    · refine Finset.card_bij (fun e _ => (⟨e.1.1, e.2⟩ : M.FwdDarts))
        (fun e he => by
          rcases Finset.mem_filter.mp he with ⟨heC, ht⟩
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp heC).2,
            (M.toCombMap.compSub_vertOf_eq_iff k (Mk.α e.1) x).mp ht⟩)
        (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h)))
        (fun e he => by
          rcases Finset.mem_filter.mp he with ⟨heC, ht⟩
          exact ⟨⟨⟨e.1, hCk e heC⟩, e.2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, heC⟩,
              (M.toCombMap.compSub_vertOf_eq_iff k (Mk.α ⟨e.1, hCk e heC⟩) x).mpr ht⟩, rfl⟩)
  have hsub_dc : Mk.IsDicycle Csub := by
    refine ⟨hsub_ne, fun v => ?_⟩
    obtain ⟨x, rfl⟩ := orbitOf_surjective Mk.σ v
    have h1 := (hdeg_eq x).1
    have h2 := (hdeg_eq x).2
    change Mk.outDegC Csub (Mk.vertOf x) = Mk.inDegC Csub (Mk.vertOf x)
    rw [h1, h2, hC.1.2]
  have hsub_out1 : ∀ v : Mk.Vertex, Mk.outDegC Csub v ≤ 1 := by
    intro v
    obtain ⟨x, rfl⟩ := orbitOf_surjective Mk.σ v
    change Mk.outDegC Csub (Mk.vertOf x) ≤ 1
    rw [(hdeg_eq x).1]
    exact hC.2.1 (M.vertOf x.1)
  have hsub_min : ∀ C' : Finset Mk.FwdDarts, C' ⊆ Csub → Mk.IsDicycle C' → C' = Csub := by
    intro C' hC'sub hC'dc
    let Clift : Finset M.FwdDarts := C'.image fun e => ⟨e.1.1, e.2⟩
    have hClift_sub : Clift ⊆ C := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      exact (Finset.mem_filter.mp (hC'sub he')).2
    have hClift_dc : M.IsDicycle Clift := by
      obtain ⟨e₀, he₀⟩ := hC'dc.1
      refine ⟨⟨⟨e₀.1.1, e₀.2⟩, Finset.mem_image_of_mem _ he₀⟩, fun v => ?_⟩
      obtain ⟨d, rfl⟩ := orbitOf_surjective M.σ v
      by_cases hdk : M.compOf d = k
      · let x : {z : D // M.compOf z = k} := ⟨d, hdk⟩
        have ho : M.outDegC Clift (M.vertOf d) = Mk.outDegC C' (Mk.vertOf x) := by
          symm
          refine Finset.card_bij (fun e _ => (⟨e.1.1, e.2⟩ : M.FwdDarts))
            (fun e he => by
              rcases Finset.mem_filter.mp he with ⟨he', hs⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he',
                (M.toCombMap.compSub_vertOf_eq_iff k e.1 x).mp hs⟩)
            (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h)))
            (fun e he => by
              rcases Finset.mem_filter.mp he with ⟨he', hs⟩
              rcases Finset.mem_image.mp he' with ⟨e', he'C, rfl⟩
              exact ⟨e', Finset.mem_filter.mpr ⟨he'C,
                (M.toCombMap.compSub_vertOf_eq_iff k e'.1 x).mpr hs⟩, rfl⟩)
        have hi : M.inDegC Clift (M.vertOf d) = Mk.inDegC C' (Mk.vertOf x) := by
          symm
          refine Finset.card_bij (fun e _ => (⟨e.1.1, e.2⟩ : M.FwdDarts))
            (fun e he => by
              rcases Finset.mem_filter.mp he with ⟨he', ht⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ he',
                (M.toCombMap.compSub_vertOf_eq_iff k (Mk.α e.1) x).mp ht⟩)
            (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h)))
            (fun e he => by
              rcases Finset.mem_filter.mp he with ⟨he', ht⟩
              rcases Finset.mem_image.mp he' with ⟨e', he'C, rfl⟩
              exact ⟨e', Finset.mem_filter.mpr ⟨he'C,
                (M.toCombMap.compSub_vertOf_eq_iff k (Mk.α e'.1) x).mpr ht⟩, rfl⟩)
        change M.outDegC Clift (M.vertOf d) = M.inDegC Clift (M.vertOf d)
        rw [ho, hi, hC'dc.2]
      · have ho : Clift.filter (fun e => M.src e = M.vertOf d) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rcases Finset.mem_filter.mp he with ⟨he', hs⟩
          rcases Finset.mem_image.mp he' with ⟨e', _, rfl⟩
          exact hdk ((M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp hs))).symm.trans e'.1.2)
        have hi : Clift.filter (fun e => M.tgt e = M.vertOf d) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro e he
          rcases Finset.mem_filter.mp he with ⟨he', ht⟩
          rcases Finset.mem_image.mp he' with ⟨e', _, rfl⟩
          have hc : M.compOf (M.α e'.1.1) = M.compOf d :=
            M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_σ (orbitOf_eq_iff.mp ht))
          exact hdk (hc.symm.trans ((M.compOf_α e'.1.1).trans e'.1.2))
        change M.outDegC Clift (M.vertOf d) = M.inDegC Clift (M.vertOf d)
        simp only [outDegC, inDegC, ho, hi]
    have hClift_eq : Clift = C := hC.2.2 Clift hClift_sub hClift_dc
    refine Finset.Subset.antisymm hC'sub fun e he => ?_
    have heC : (⟨e.1.1, e.2⟩ : M.FwdDarts) ∈ Clift := hClift_eq.symm ▸ (Finset.mem_filter.mp he).2
    rcases Finset.mem_image.mp heC with ⟨e', he', heq⟩
    have : e' = e := Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) heq))
    rwa [← this]
  exact ⟨⟨hsub_dc, hsub_out1, hsub_min⟩, hcard⟩

/-- **CROWN JEWEL — Simple Planar Directed 3-Cycle Equitable Row Signing & Total Unimodularity:**
In EVERY finite simple planar oriented combinatorial map `M` (connected OR disconnected, zero
topological axioms!), the `{0, 1}` incidence matrix `M.dicycle3Matrix` of all simple directed
3-cycles satisfies Ghouila-Houri's equitable row signing and is **totally unimodular**! -/
theorem simple_planar_dicycle3_equitableRowSigning {M : OrientedCombMap D}
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap) :
    TotalUnimodularity.HasEquitableRowSigning M.dicycle3Matrix := by
  let rowComp : {C : Finset M.FwdDarts // C ∈ M.dicycles3} → M.Comp := fun C =>
    M.compOf (Finset.mem_filter.mp C.2).2.1.1.1.choose.1
  let colComp : M.FwdDarts → M.Comp := fun e => M.compOf e.1
  have hrowComp_eq : ∀ (C : {C : Finset M.FwdDarts // C ∈ M.dicycles3}) (e : M.FwdDarts),
      e ∈ C.1 → M.compOf e.1 = rowComp C := by
    intro C e he
    have hC := (Finset.mem_filter.mp C.2).2.1
    exact M.simple_dicycle_same_comp hC he hC.1.1.choose_spec
  refine blockDiag_hasEquitableRowSigning M.dicycle3Matrix rowComp colComp ?_ ?_
  · intro C e hne
    have hnot : e ∉ C.1 := fun he => hne (hrowComp_eq C e he).symm
    simp [dicycle3Matrix, hnot]
  · intro k
    let Mk := M.compSubOriented k
    have hconn_k : Mk.numComps = 1 := M.toCombMap.compSub_numComps k
    have hP_k : Mk.IsPlanarMap := M.toCombMap.isPlanarMap_compSub hP k
    have hS_k : Mk.IsSimpleMap := M.toCombMap.isSimpleMap_compSub hS k
    let arc_k : Mk.FwdDarts → Mk.Face × Mk.Face := fun e => (Mk.faceOf e.1, Mk.faceOf (Mk.α e.1))
    -- For every directed 3-cycle `C` in component `k`, obtain a size-3 dual dicut shore `U_C`.
    have hex_shore : ∀ C : {C : {C : Finset M.FwdDarts // C ∈ M.dicycles3} // rowComp C = k},
        ∃ U : Finset Mk.Face, Mk.IsDualDicutShore U ∧
          undirCutCard arc_k U = 3 ∧
          ∀ e : Mk.FwdDarts, e ∈ Mk.dualOutDarts U ↔ (⟨e.1.1, e.2⟩ : M.FwdDarts) ∈ C.1.1 := by
      intro C
      have hC_spec := (Finset.mem_filter.mp C.1.2).2
      have hCk : ∀ e ∈ C.1.1, M.compOf e.1 = k := fun e he => (hrowComp_eq C.1 e he).trans C.2
      obtain ⟨hsub_s, hsub_card⟩ := M.compSubOriented_dicycle_restrict k hC_spec.1 hCk
      obtain ⟨U, hU_shore, hU_out⟩ := Mk.exists_dual_dicut_of_simple_dicycle hconn_k hP_k hsub_s
      have hcut_eq : undirCut arc_k U = Mk.dualOutDarts U := by
        ext e
        simp only [mem_undirCut, dualOutDarts, Finset.mem_filter, Finset.mem_univ, true_and, arc_k]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact h
          · exfalso
            have hin : e ∈ Mk.dualInDarts U := Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1, h2⟩
            rw [hU_shore.2.2] at hin
            exact Finset.notMem_empty e hin
        · exact Or.inl
      refine ⟨U, hU_shore, ?_, fun e => ?_⟩
      · rw [undirCutCard, hcut_eq, hU_out, hsub_card, hC_spec.2]
      · rw [hU_out]; simp
    choose shore hshore_dc hshore_card hshore_iff using hex_shore
    let ℱ : Finset (Finset Mk.Face) := Finset.univ.image shore
    have hℱ_min : ∀ U ∈ ℱ, U.Nonempty ∧ U ≠ Finset.univ ∧ undirCutCard arc_k U = 3 := by
      intro U hU
      rcases Finset.mem_image.mp hU with ⟨C, _, rfl⟩
      exact ⟨(hshore_dc C).1, (hshore_dc C).2.1, hshore_card C⟩
    have hℱ_dicut : ∀ U ∈ ℱ, ∀ e : Mk.FwdDarts, ¬ ((arc_k e).1 ∉ U ∧ (arc_k e).2 ∈ U) := by
      intro U hU e he
      rcases Finset.mem_image.mp hU with ⟨C, _, rfl⟩
      have hin : e ∈ Mk.dualInDarts (shore C) := Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩
      rw [(hshore_dc C).2.2] at hin
      exact Finset.notMem_empty e hin
    have hsign_k := odd_mincut_dicut_equitableRowSigning arc_k (lam := 3) ⟨1, rfl⟩
      (fun X hXne hXprop => Mk.simple_dual_cut_card_ge_three hconn_k hS_k hXne hXprop)
      ℱ hℱ_min hℱ_dicut
    -- `shore` is injective on rows in block `k` because `dualOutDarts (shore C)` determines `C`!
    have hshore_inj : Function.Injective shore := by
      intro C₁ C₂ heq
      apply Subtype.ext; apply Subtype.ext
      ext e
      by_cases hk : M.compOf e.1 = k
      · let ek : Mk.FwdDarts := ⟨⟨e.1, hk⟩, e.2⟩
        rw [← hshore_iff C₁ ek, ← hshore_iff C₂ ek, heq]
      · have h1 : e ∉ C₁.1.1 := fun h => hk ((hrowComp_eq C₁.1 e h).trans C₁.2)
        have h2 : e ∉ C₂.1.1 := fun h => hk ((hrowComp_eq C₂.1 e h).trans C₂.2)
        simp [h1, h2]
    intro S hS
    let f : {C : {C : Finset M.FwdDarts // C ∈ M.dicycles3} // rowComp C = k} →
        {U : Finset Mk.Face // U ∈ ℱ} :=
      fun C => ⟨shore C, Finset.mem_image_of_mem shore (Finset.mem_univ C)⟩
    have hf_inj : Function.Injective f := fun C₁ C₂ h => hshore_inj (congrArg Subtype.val h)
    obtain ⟨ε₀, hε₀_pm, hε₀_sum⟩ := hsign_k (S.image f) (hS.image f)
    refine ⟨fun C => ε₀ (f C), fun C hC => hε₀_pm (f C) (Finset.mem_image_of_mem f hC), fun e => ?_⟩
    let ek : Mk.FwdDarts := ⟨⟨e.1.1, e.2⟩, e.1.2⟩
    have hsum_eq : ∑ C ∈ S, ε₀ (f C) * (M.dicycle3Matrix.submatrix Subtype.val Subtype.val) C e =
        ∑ U ∈ S.image f, ε₀ U * TotalUnimodularity.dicutMatrix ℱ arc_k U ek := by
      rw [Finset.sum_image (fun a _ b _ h => hf_inj h)]
      refine Finset.sum_congr rfl fun C _ => ?_
      congr 1
      simp only [Matrix.submatrix_apply, dicycle3Matrix, TotalUnimodularity.dicutMatrix, f]
      have hmem_out : (arc_k ek).1 ∈ shore C ∧ (arc_k ek).2 ∉ shore C ↔ e.1 ∈ C.1.1 := by
        have h1 : (arc_k ek).1 ∈ shore C ∧ (arc_k ek).2 ∉ shore C ↔ ek ∈ Mk.dualOutDarts (shore C) := by
          simp [dualOutDarts, arc_k]
        exact h1.trans (hshore_iff C ek)
      by_cases h : e.1 ∈ C.1.1
      · simp [h, hmem_out.mpr h]
      · simp [h, mt hmem_out.mp h]
    rw [hsum_eq]
    exact hε₀_sum ek

theorem simple_planar_dicycle3_isTotallyUnimodular {M : OrientedCombMap D}
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap) :
    TotalUnimodularity.IsTotallyUnimodular M.dicycle3Matrix :=
  TotalUnimodularity.isTotallyUnimodular_of_equitableRowSigning
    (M.simple_planar_dicycle3_equitableRowSigning hP hS)

/-- **Algebraic Zero-Topology Laminar Nesting of Simple Planar Directed 3-Cycles:**
Every finite simple planar oriented combinatorial map `M` (connected or disconnected!) carries a
canonical componentwise-rooted orientation `orient` and strict enclosure relation `enclosed` on
its simple directed 3-cycles satisfying all 7 laminar nesting axioms. -/
theorem simple_planar_dicycle3_laminar_nesting {M : OrientedCombMap D}
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap) :
    ∃ (orient : {C : Finset M.FwdDarts // C ∈ M.dicycles3} → Bool)
      (enclosed : {C : Finset M.FwdDarts // C ∈ M.dicycles3} →
                  {C : Finset M.FwdDarts // C ∈ M.dicycles3} → Prop),
      (∀ t, ¬ enclosed t t) ∧
      (∀ {t₁ t₂ t₃}, enclosed t₁ t₂ → enclosed t₂ t₃ → enclosed t₁ t₃) ∧
      (∀ {t t₁ t₂}, enclosed t t₁ → enclosed t t₂ → t₁ ≠ t₂ → enclosed t₁ t₂ ∨ enclosed t₂ t₁) ∧
      (∀ {t₁ t₂ e}, t₁ ≠ t₂ → e ∈ t₁.1 → e ∈ t₂.1 → orient t₁ = orient t₂ →
        enclosed t₁ t₂ ∨ enclosed t₂ t₁) ∧
      (∀ {t₁ t₂ e}, e ∈ t₁.1 → e ∈ t₂.1 → orient t₁ ≠ orient t₂ → ¬ enclosed t₁ t₂) ∧
      (∀ {t₁ t₂ t₃ e}, e ∈ t₁.1 → e ∈ t₂.1 → orient t₁ = orient t₂ →
        enclosed t₁ t₃ → enclosed t₃ t₂ → e ∈ t₃.1 ∧ orient t₃ = orient t₁) ∧
      (∀ {t₁ t₂ t₃ e}, e ∈ t₁.1 → e ∈ t₂.1 → orient t₁ ≠ orient t₂ →
        enclosed t₁ t₃ → ¬ (e ∈ t₃.1 ∧ orient t₃ = orient t₁) → enclosed t₂ t₃) := by
  let T := {C : Finset M.FwdDarts // C ∈ M.dicycles3}
  let compOfT : T → M.Comp := fun t => M.compOf (Finset.mem_filter.mp t.2).2.1.1.1.choose.1
  have hcompOfT : ∀ (t : T) (e : M.FwdDarts), e ∈ t.1 → M.compOf e.1 = compOfT t := fun t e he =>
    M.simple_dicycle_same_comp (Finset.mem_filter.mp t.2).2.1 he
      (Finset.mem_filter.mp t.2).2.1.1.1.choose_spec
  -- Pick a root face `rootFace k` in each connected component `k : M.Comp`.
  let rootFace : ∀ k : M.Comp, (M.compSub k).Face := fun k =>
    (M.compSub k).faceOf ⟨(M.compOf_surjective k).choose, (M.compOf_surjective k).choose_spec⟩
  -- For each `t : T`, pick its dual size-3 dicut shore inside component `compOfT t`.
  have hex_shore : ∀ t : T,
      let k := compOfT t
      let Mk := M.compSubOriented k
      ∃ U : Finset Mk.Face, Mk.IsDualDicutShore U ∧
        undirCutCard (fun e : Mk.FwdDarts => (Mk.faceOf e.1, Mk.faceOf (Mk.α e.1))) U = 3 ∧
        ∀ e : Mk.FwdDarts, e ∈ Mk.dualOutDarts U ↔ (⟨e.1.1, e.2⟩ : M.FwdDarts) ∈ t.1 := by
    intro t k Mk
    have hC_spec := (Finset.mem_filter.mp t.2).2
    have hconn_k : Mk.numComps = 1 := M.toCombMap.compSub_numComps k
    have hP_k : Mk.IsPlanarMap := M.toCombMap.isPlanarMap_compSub hP k
    obtain ⟨hsub_s, hsub_card⟩ := M.compSubOriented_dicycle_restrict k hC_spec.1 (hcompOfT t)
    obtain ⟨U, hU_shore, hU_out⟩ := Mk.exists_dual_dicut_of_simple_dicycle hconn_k hP_k hsub_s
    have hcut_eq : undirCut (fun e : Mk.FwdDarts => (Mk.faceOf e.1, Mk.faceOf (Mk.α e.1))) U =
        Mk.dualOutDarts U := by
      ext e
      simp only [mem_undirCut, dualOutDarts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact h
        · exfalso
          have hin : e ∈ Mk.dualInDarts U := Finset.mem_filter.mpr ⟨Finset.mem_univ e, h1, h2⟩
          rw [hU_shore.2.2] at hin
          exact Finset.notMem_empty e hin
      · exact Or.inl
    refine ⟨U, hU_shore, ?_, fun e => ?_⟩
    · rw [undirCutCard, hcut_eq, hU_out, hsub_card, hC_spec.2]
    · rw [hU_out]; simp
  let shore : ∀ t : T, Finset (M.compSub (compOfT t)).Face := fun t => (hex_shore t).choose
  have hshore_dc : ∀ t : T, (M.compSubOriented (compOfT t)).IsDualDicutShore (shore t) :=
    fun t => (hex_shore t).choose_spec.1
  have hshore_card : ∀ t : T,
      undirCutCard (fun e : (M.compSubOriented (compOfT t)).FwdDarts =>
        ((M.compSubOriented (compOfT t)).faceOf e.1,
         (M.compSubOriented (compOfT t)).faceOf ((M.compSubOriented (compOfT t)).α e.1)))
        (shore t) = 3 := fun t => (hex_shore t).choose_spec.2.1
  have hshore_iff : ∀ (t : T) (e : (M.compSubOriented (compOfT t)).FwdDarts),
      e ∈ (M.compSubOriented (compOfT t)).dualOutDarts (shore t) ↔
        (⟨e.1.1, e.2⟩ : M.FwdDarts) ∈ t.1 := fun t => (hex_shore t).choose_spec.2.2
  -- Normalized rooted shore inside `M.compSub (compOfT t)` and its lift into `M.Face`.
  let orient : T → Bool := fun t => decide (rootFace (compOfT t) ∉ shore t)
  let normSub : ∀ t : T, Finset (M.compSub (compOfT t)).Face := fun t =>
    if rootFace (compOfT t) ∈ shore t then Finset.univ \ shore t else shore t
  let normGlobal : T → Finset M.Face := fun t =>
    (normSub t).image (M.toCombMap.compSub_faceLift (compOfT t))
  let enclosed : T → T → Prop := fun t₁ t₂ => normGlobal t₁ ⊂ normGlobal t₂
  -- Basic properties of `normSub` and `normGlobal`.
  have hnormSub_ne : ∀ t : T, (normSub t).Nonempty := by
    intro t; dsimp only [normSub]
    split_ifs
    · obtain ⟨f, hf⟩ := exists_not_mem_of_ne_univ (hshore_dc t).2.1
      exact ⟨f, Finset.mem_sdiff.mpr ⟨Finset.mem_univ f, hf⟩⟩
    · exact (hshore_dc t).1
  have hnormSub_prop : ∀ t : T, normSub t ≠ Finset.univ := by
    intro t; dsimp only [normSub]
    split_ifs
    · intro hu; obtain ⟨f, hf⟩ := (hshore_dc t).1
      have hmem : f ∈ Finset.univ \ shore t := by rw [hu]; exact Finset.mem_univ f
      exact (Finset.mem_sdiff.mp hmem).2 hf
    · exact (hshore_dc t).2.1
  have hnormSub_no_root : ∀ t : T, rootFace (compOfT t) ∉ normSub t := by
    intro t; dsimp only [normSub]; split_ifs with h <;> simp [h]
  have hnormSub_card : ∀ t : T,
      undirCutCard (fun e : (M.compSubOriented (compOfT t)).FwdDarts =>
        ((M.compSubOriented (compOfT t)).faceOf e.1,
         (M.compSubOriented (compOfT t)).faceOf ((M.compSubOriented (compOfT t)).α e.1)))
        (normSub t) = 3 := by
    intro t; dsimp only [normSub]
    split_ifs
    · exact (undirCutCard_compl _ (shore t)).trans (hshore_card t)
    · exact hshore_card t
  have hnormGlobal_ne : ∀ t : T, (normGlobal t).Nonempty := fun t =>
    (hnormSub_ne t).image _
  -- Global family `normGlobal` is laminar across ALL components!
  have hnormGlobal_lam : ∀ t₁ t₂ : T,
      normGlobal t₁ ⊆ normGlobal t₂ ∨ normGlobal t₂ ⊆ normGlobal t₁ ∨
      Disjoint (normGlobal t₁) (normGlobal t₂) := by
    intro t₁ t₂
    by_cases hck : compOfT t₁ = compOfT t₂
    · have hcast : ∀ (k₁ k₂ : M.Comp), k₁ = k₂ →
          ∀ (U₁ : Finset (M.compSub k₁).Face) (U₂ : Finset (M.compSub k₂).Face),
          (U₁.Nonempty ∧ U₁ ≠ Finset.univ ∧ rootFace k₁ ∉ U₁ ∧
            undirCutCard (fun e : (M.compSubOriented k₁).FwdDarts =>
              ((M.compSubOriented k₁).faceOf e.1,
               (M.compSubOriented k₁).faceOf ((M.compSubOriented k₁).α e.1))) U₁ = 3) →
          (U₂.Nonempty ∧ U₂ ≠ Finset.univ ∧ rootFace k₂ ∉ U₂ ∧
            undirCutCard (fun e : (M.compSubOriented k₂).FwdDarts =>
              ((M.compSubOriented k₂).faceOf e.1,
               (M.compSubOriented k₂).faceOf ((M.compSubOriented k₂).α e.1))) U₂ = 3) →
          U₁.image (M.toCombMap.compSub_faceLift k₁) ⊆ U₂.image (M.toCombMap.compSub_faceLift k₂) ∨
          U₂.image (M.toCombMap.compSub_faceLift k₂) ⊆ U₁.image (M.toCombMap.compSub_faceLift k₁) ∨
          Disjoint (U₁.image (M.toCombMap.compSub_faceLift k₁))
            (U₂.image (M.toCombMap.compSub_faceLift k₂)) := by
        rintro k _ rfl U₁ U₂ h1 h2
        let Mk := M.compSubOriented k
        let arc_k : Mk.FwdDarts → Mk.Face × Mk.Face :=
          fun e => (Mk.faceOf e.1, Mk.faceOf (Mk.α e.1))
        have hnc := odd_mincut_not_crosses arc_k (lam := 3) ⟨1, rfl⟩
          (fun X hXne hXprop => Mk.simple_dual_cut_card_ge_three
            (M.toCombMap.compSub_numComps k) (M.toCombMap.isSimpleMap_compSub hS k) hXne hXprop)
          h1.2.2.2 h2.2.2.2
        have hrel : U₁ ⊆ U₂ ∨ U₂ ⊆ U₁ ∨ Disjoint U₁ U₂ := by
          by_contra hnone
          push Not at hnone
          obtain ⟨hn12, hn21, hnd⟩ := hnone
          have hinter : (U₁ ∩ U₂).Nonempty := by
            rw [Finset.not_disjoint_iff] at hnd
            obtain ⟨x, hx1, hx2⟩ := hnd
            exact ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
          have hunion : U₁ ∪ U₂ ≠ Finset.univ := by
            intro hu
            have hmem : rootFace k ∈ U₁ ∪ U₂ := by rw [hu]; exact Finset.mem_univ _
            rcases Finset.mem_union.mp hmem with hm | hm
            · exact h1.2.2.1 hm
            · exact h2.2.2.1 hm
          exact hnc ⟨hinter, hunion, hn12, hn21⟩
        rcases hrel with hs | hs | hd
        · exact Or.inl (Finset.image_subset_image hs)
        · exact Or.inr (Or.inl (Finset.image_subset_image hs))
        · refine Or.inr (Or.inr (Finset.disjoint_left.mpr fun f hf1 hf2 => ?_))
          rcases Finset.mem_image.mp hf1 with ⟨x₁, hx₁, rfl⟩
          rcases Finset.mem_image.mp hf2 with ⟨x₂, hx₂, heq⟩
          have hx : x₁ = x₂ := M.toCombMap.compSub_faceLift_injective k heq.symm
          exact Finset.disjoint_left.mp hd hx₁ (hx ▸ hx₂)
      exact hcast (compOfT t₁) (compOfT t₂) hck (normSub t₁) (normSub t₂)
        ⟨hnormSub_ne t₁, hnormSub_prop t₁, hnormSub_no_root t₁, hnormSub_card t₁⟩
        ⟨hnormSub_ne t₂, hnormSub_prop t₂, hnormSub_no_root t₂, hnormSub_card t₂⟩
    · refine Or.inr (Or.inr (Finset.disjoint_left.mpr fun f hf1 hf2 => ?_))
      rcases Finset.mem_image.mp hf1 with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hf2 with ⟨x₂, _, heq⟩
      exact M.toCombMap.compSub_faceLift_disjoint hck x₁ x₂ heq.symm
  -- Exact global characterization of `e ∈ t.1` and `orient t` in terms of `M.faceOf e.1`, `M.faceOf (M.α e.1)` and `normGlobal t`!
  have hmem_global_of_mem : ∀ (t : T) (e : M.FwdDarts), e ∈ t.1 →
      (orient t = true → M.faceOf e.1 ∈ normGlobal t ∧ M.faceOf (M.α e.1) ∉ normGlobal t) ∧
      (orient t = false → M.faceOf e.1 ∉ normGlobal t ∧ M.faceOf (M.α e.1) ∈ normGlobal t) := by
    intro t e he
    have hk : M.compOf e.1 = compOfT t := hcompOfT t e he
    let ek : (M.compSubOriented (compOfT t)).FwdDarts := ⟨⟨e.1, hk⟩, e.2⟩
    have hout := (hshore_iff t ek).mpr he
    rcases (Finset.mem_filter.mp hout).2 with ⟨hL, hR⟩
    have hL_lift : M.toCombMap.compSub_faceLift (compOfT t) ((M.compSub (compOfT t)).faceOf ek.1) =
        M.faceOf e.1 := rfl
    have hR_lift : M.toCombMap.compSub_faceLift (compOfT t) ((M.compSub (compOfT t)).faceOf ((M.compSub (compOfT t)).α ek.1)) =
        M.faceOf (M.α e.1) := rfl
    have hinj := M.toCombMap.compSub_faceLift_injective (compOfT t)
    constructor
    · intro ho
      have hnr : rootFace (compOfT t) ∉ shore t := by simpa [orient] using ho
      have hns : normSub t = shore t := by simp [normSub, hnr]
      refine ⟨?_, ?_⟩
      · rw [← hL_lift]; exact Finset.mem_image_of_mem _ (by rw [hns]; exact hL)
      · rw [← hR_lift]; intro hmem
        rcases Finset.mem_image.mp hmem with ⟨f, hf, hfeq⟩
        rw [hinj hfeq, hns] at hf; exact hR hf
    · intro ho
      have hr : rootFace (compOfT t) ∈ shore t := by simpa [orient] using ho
      have hns : normSub t = Finset.univ \ shore t := by simp [normSub, hr]
      refine ⟨?_, ?_⟩
      · rw [← hL_lift]; intro hmem
        rcases Finset.mem_image.mp hmem with ⟨f, hf, hfeq⟩
        rw [hinj hfeq, hns] at hf; exact (Finset.mem_sdiff.mp hf).2 hL
      · rw [← hR_lift]; exact Finset.mem_image_of_mem _ (by
          rw [hns]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hR⟩)
  -- Converse: if `M.faceOf e.1 ∈ normGlobal t` and `M.faceOf (M.α e.1) ∉ normGlobal t`, then `e ∈ t.1 ∧ orient t = true`!
  have hcross_pos : ∀ (t : T) (e : M.FwdDarts),
      M.faceOf e.1 ∈ normGlobal t → M.faceOf (M.α e.1) ∉ normGlobal t →
      e ∈ t.1 ∧ orient t = true := by
    intro t e hL hR
    rcases Finset.mem_image.mp hL with ⟨fL, hfL, hL_eq⟩
    obtain ⟨xL, rfl⟩ := orbitOf_surjective (M.compSub (compOfT t)).φ fL
    have hcomp_e : M.compOf e.1 = compOfT t := by
      have hsc : M.φ.SameCycle xL.1 e.1 := orbitOf_eq_iff.mp hL_eq
      exact (M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_φ hsc)).symm.trans xL.2
    let ek : (M.compSubOriented (compOfT t)).FwdDarts := ⟨⟨e.1, hcomp_e⟩, e.2⟩
    have hfLeq : (M.compSub (compOfT t)).faceOf ek.1 = (M.compSub (compOfT t)).faceOf xL :=
      M.toCombMap.compSub_faceLift_injective (compOfT t) hL_eq.symm
    have hLsub : (M.compSub (compOfT t)).faceOf ek.1 ∈ normSub t := hfLeq ▸ hfL
    have hRsub : (M.compSub (compOfT t)).faceOf ((M.compSub (compOfT t)).α ek.1) ∉ normSub t := fun hmem =>
      hR (Finset.mem_image_of_mem _ hmem)
    by_cases hr : rootFace (compOfT t) ∈ shore t
    · exfalso
      have hns : normSub t = Finset.univ \ shore t := by simp [normSub, hr]
      rw [hns] at hLsub hRsub
      have hLnot : (M.compSub (compOfT t)).faceOf ek.1 ∉ shore t := (Finset.mem_sdiff.mp hLsub).2
      have hRin : (M.compSub (compOfT t)).faceOf ((M.compSub (compOfT t)).α ek.1) ∈ shore t := by
        by_contra hnot; exact hRsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
      have hin : ek ∈ (M.compSubOriented (compOfT t)).dualInDarts (shore t) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ ek, hLnot, hRin⟩
      rw [(hshore_dc t).2.2] at hin
      exact Finset.notMem_empty ek hin
    · have hns : normSub t = shore t := by simp [normSub, hr]
      rw [hns] at hLsub hRsub
      have hout : ek ∈ (M.compSubOriented (compOfT t)).dualOutDarts (shore t) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ ek, hLsub, hRsub⟩
      exact ⟨(hshore_iff t ek).mp hout, by simp [orient, hr]⟩
  -- Symmetric converse: if `M.faceOf e.1 ∉ normGlobal t` and `M.faceOf (M.α e.1) ∈ normGlobal t`, then `e ∈ t.1 ∧ orient t = false`!
  have hcross_neg : ∀ (t : T) (e : M.FwdDarts),
      M.faceOf e.1 ∉ normGlobal t → M.faceOf (M.α e.1) ∈ normGlobal t →
      e ∈ t.1 ∧ orient t = false := by
    intro t e hL hR
    rcases Finset.mem_image.mp hR with ⟨fR, hfR, hR_eq⟩
    obtain ⟨xR, rfl⟩ := orbitOf_surjective (M.compSub (compOfT t)).φ fR
    have hcomp_e : M.compOf e.1 = compOfT t := by
      have hsc : M.φ.SameCycle xR.1 (M.α e.1) := orbitOf_eq_iff.mp hR_eq
      exact (M.compOf_α e.1).symm.trans ((M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_φ hsc)).symm.trans xR.2)
    let ek : (M.compSubOriented (compOfT t)).FwdDarts := ⟨⟨e.1, hcomp_e⟩, e.2⟩
    have hfReq : (M.compSub (compOfT t)).faceOf ((M.compSub (compOfT t)).α ek.1) =
        (M.compSub (compOfT t)).faceOf xR :=
      M.toCombMap.compSub_faceLift_injective (compOfT t) hR_eq.symm
    have hRsub : (M.compSub (compOfT t)).faceOf ((M.compSub (compOfT t)).α ek.1) ∈ normSub t := hfReq ▸ hfR
    have hLsub : (M.compSub (compOfT t)).faceOf ek.1 ∉ normSub t := fun hmem =>
      hL (Finset.mem_image_of_mem _ hmem)
    by_cases hr : rootFace (compOfT t) ∈ shore t
    · have hns : normSub t = Finset.univ \ shore t := by simp [normSub, hr]
      rw [hns] at hLsub hRsub
      have hRnot : (M.compSub (compOfT t)).faceOf ((M.compSub (compOfT t)).α ek.1) ∉ shore t :=
        (Finset.mem_sdiff.mp hRsub).2
      have hLin : (M.compSub (compOfT t)).faceOf ek.1 ∈ shore t := by
        by_contra hnot; exact hLsub (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnot⟩)
      have hout : ek ∈ (M.compSubOriented (compOfT t)).dualOutDarts (shore t) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ ek, hLin, hRnot⟩
      exact ⟨(hshore_iff t ek).mp hout, by simp [orient, hr]⟩
    · exfalso
      have hns : normSub t = shore t := by simp [normSub, hr]
      rw [hns] at hLsub hRsub
      have hin : ek ∈ (M.compSubOriented (compOfT t)).dualInDarts (shore t) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ ek, hLsub, hRsub⟩
      rw [(hshore_dc t).2.2] at hin
      exact Finset.notMem_empty ek hin
  -- Injectivity of `normGlobal`: distinct directed 3-cycles have distinct normalized shores!
  have hnormGlobal_inj : Function.Injective normGlobal := by
    intro t₁ t₂ heq
    apply Subtype.ext
    ext e
    constructor
    · intro he
      cases ho : orient t₁
      · obtain ⟨hL, hR⟩ := (hmem_global_of_mem t₁ e he).2 ho
        rw [heq] at hL hR
        exact (hcross_neg t₂ e hL hR).1
      · obtain ⟨hL, hR⟩ := (hmem_global_of_mem t₁ e he).1 ho
        rw [heq] at hL hR
        exact (hcross_pos t₂ e hL hR).1
    · intro he
      cases ho : orient t₂
      · obtain ⟨hL, hR⟩ := (hmem_global_of_mem t₂ e he).2 ho
        rw [← heq] at hL hR
        exact (hcross_neg t₁ e hL hR).1
      · obtain ⟨hL, hR⟩ := (hmem_global_of_mem t₂ e he).1 ho
        rw [← heq] at hL hR
        exact (hcross_pos t₁ e hL hR).1
  refine ⟨orient, enclosed, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Irreflexive
    intro t h; exact lt_irrefl (normGlobal t) h
  · -- 2. Transitive
    intro t₁ t₂ t₃ h12 h23; exact h12.trans h23
  · -- 3. Laminar ancestors
    intro t t₁ t₂ h1 h2 hne
    have hneq : normGlobal t₁ ≠ normGlobal t₂ := fun h => hne (hnormGlobal_inj h)
    rcases hnormGlobal_lam t₁ t₂ with hs | hs | hd
    · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hneq⟩)
    · exact Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hneq.symm⟩)
    · exfalso
      obtain ⟨f, hf⟩ := hnormGlobal_ne t
      exact Finset.disjoint_left.mp hd (h1.1 hf) (h2.1 hf)
  · -- 4. Same-side comparable
    intro t₁ t₂ e hne he1 he2 ho
    have hneq : normGlobal t₁ ≠ normGlobal t₂ := fun h => hne (hnormGlobal_inj h)
    rcases hnormGlobal_lam t₁ t₂ with hs | hs | hd
    · exact Or.inl (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hneq⟩)
    · exact Or.inr (Finset.ssubset_iff_subset_ne.mpr ⟨hs, hneq.symm⟩)
    · exfalso
      cases ho1 : orient t₁
      · have ho2 : orient t₂ = false := ho.symm.trans ho1
        exact Finset.disjoint_left.mp hd
          ((hmem_global_of_mem t₁ e he1).2 ho1).2 ((hmem_global_of_mem t₂ e he2).2 ho2).2
      · have ho2 : orient t₂ = true := ho.symm.trans ho1
        exact Finset.disjoint_left.mp hd
          ((hmem_global_of_mem t₁ e he1).1 ho1).1 ((hmem_global_of_mem t₂ e he2).1 ho2).1
  · -- 5. Opposite-side incomparable
    intro t₁ t₂ e he1 he2 ho hsub
    cases ho1 : orient t₁ <;> cases ho2 : orient t₂
    · exact ho (ho1.trans ho2.symm)
    · exact ((hmem_global_of_mem t₂ e he2).1 ho2).2 (hsub.1 ((hmem_global_of_mem t₁ e he1).2 ho1).2)
    · exact ((hmem_global_of_mem t₂ e he2).2 ho2).1 (hsub.1 ((hmem_global_of_mem t₁ e he1).1 ho1).1)
    · exact ho (ho1.trans ho2.symm)
  · -- 6. No-gap between same-side
    intro t₁ t₂ t₃ e he1 he2 ho h13 h32
    cases ho1 : orient t₁
    · have ho2 : orient t₂ = false := ho.symm.trans ho1
      have hR3 : M.faceOf (M.α e.1) ∈ normGlobal t₃ := h13.1 ((hmem_global_of_mem t₁ e he1).2 ho1).2
      have hL3 : M.faceOf e.1 ∉ normGlobal t₃ := fun h =>
        ((hmem_global_of_mem t₂ e he2).2 ho2).1 (h32.1 h)
      exact hcross_neg t₃ e hL3 hR3
    · have ho2 : orient t₂ = true := ho.symm.trans ho1
      have hL3 : M.faceOf e.1 ∈ normGlobal t₃ := h13.1 ((hmem_global_of_mem t₁ e he1).1 ho1).1
      have hR3 : M.faceOf (M.α e.1) ∉ normGlobal t₃ := fun h =>
        ((hmem_global_of_mem t₂ e he2).1 ho2).2 (h32.1 h)
      exact hcross_pos t₃ e hL3 hR3
  · -- 7. Opposite-side enclose transfer
    intro t₁ t₂ t₃ e he1 he2 ho h13 hnot3
    cases ho1 : orient t₁ <;> cases ho2 : orient t₂
    · exact False.elim (ho (ho1.trans ho2.symm))
    · have hR3 : M.faceOf (M.α e.1) ∈ normGlobal t₃ := h13.1 ((hmem_global_of_mem t₁ e he1).2 ho1).2
      have hL3 : M.faceOf e.1 ∈ normGlobal t₃ := by
        by_contra hLnot
        obtain ⟨he3, ho3⟩ := hcross_neg t₃ e hLnot hR3
        exact hnot3 ⟨he3, ho3.trans ho1.symm⟩
      have hL2 : M.faceOf e.1 ∈ normGlobal t₂ := ((hmem_global_of_mem t₂ e he2).1 ho2).1
      have hR2 : M.faceOf (M.α e.1) ∉ normGlobal t₂ := ((hmem_global_of_mem t₂ e he2).1 ho2).2
      rcases hnormGlobal_lam t₂ t₃ with hs | hs | hd
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨hs, fun heq => hR2 (heq ▸ hR3)⟩
      · exact False.elim (hR2 (hs hR3))
      · exact False.elim (Finset.disjoint_left.mp hd hL2 hL3)
    · have hL3 : M.faceOf e.1 ∈ normGlobal t₃ := h13.1 ((hmem_global_of_mem t₁ e he1).1 ho1).1
      have hR3 : M.faceOf (M.α e.1) ∈ normGlobal t₃ := by
        by_contra hRnot
        obtain ⟨he3, ho3⟩ := hcross_pos t₃ e hL3 hRnot
        exact hnot3 ⟨he3, ho3.trans ho1.symm⟩
      have hR2 : M.faceOf (M.α e.1) ∈ normGlobal t₂ := ((hmem_global_of_mem t₂ e he2).2 ho2).2
      have hL2 : M.faceOf e.1 ∉ normGlobal t₂ := ((hmem_global_of_mem t₂ e he2).2 ho2).1
      rcases hnormGlobal_lam t₂ t₃ with hs | hs | hd
      · refine Finset.ssubset_iff_subset_ne.mpr ⟨hs, fun heq => hL2 (heq ▸ hL3)⟩
      · exact False.elim (hL2 (hs hL3))
      · exact False.elim (Finset.disjoint_left.mp hd hR2 hR3)
    · exact False.elim (ho (ho1.trans ho2.symm))

end OrientedCombMap

namespace CombMap

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Simple Connected Map Dual-Edge-Cut Lower Bound (`≥ 3`, Unoriented `CombMap` Form):**
In any connected simple combinatorial map `M`, every proper nonempty face subset `U` is separated
from `Uᶜ` by at least `3` edges `e : M.Edge`. -/
theorem simple_dual_edge_cut_card_ge_three {M : CombMap D}
    (hconn : M.numComps = 1) (hS : M.IsSimpleMap)
    {U : Finset M.Face} (hUne : U.Nonempty) (hUprop : U ≠ Finset.univ) :
    3 ≤ (Finset.univ.filter fun e : M.Edge =>
      ∃ d : D, M.edgeOf d = e ∧ M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∉ U).card := by
  let ord : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let dir0 : D → Bool := fun d => decide (ord d < ord (M.α d))
  have hdir0 : ∀ d : D, dir0 (M.α d) = !dir0 d := by
    intro d; dsimp only [dir0]; rw [M.α_invol]
    have hne : ord d ≠ ord (M.α d) := fun h => M.α_ne d (ord.injective h).symm
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · simp [hlt, not_lt.mpr (le_of_lt hlt)]
    · simp [hgt, not_lt.mpr (le_of_lt hgt)]
  let M0 : OrientedCombMap D := ⟨M, dir0, hdir0⟩
  have hge := M0.simple_dual_cut_card_ge_three hconn hS hUne hUprop
  have hcard : undirCutCard (fun e : M0.FwdDarts => (M0.faceOf e.1, M0.faceOf (M0.α e.1))) U =
      (Finset.univ.filter fun e : M.Edge =>
        ∃ d : D, M.edgeOf d = e ∧ M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∉ U).card := by
    refine Finset.card_bij (fun e _ => M.edgeOf e.1) (fun e he => ?_)
      (fun e₁ _ e₂ _ h => ?_) (fun e he => ?_)
    · rcases Finset.mem_filter.mp he with ⟨_, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1, rfl, h1, h2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, M.α e.1, orbitOf_apply M.α e.1, h2, by simpa [M.α_invol] using h1⟩
    · have hsc : M.α.SameCycle e₁.1 e₂.1 := orbitOf_eq_iff.mp h
      obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.α e₁.1 e₂.1).mp hsc
      have hor : e₂.1 = e₁.1 ∨ e₂.1 = M.α e₁.1 := by
        rw [← hn]
        have hall : ∀ m : ℕ, (M.α ^ m) e₁.1 = e₁.1 ∨ (M.α ^ m) e₁.1 = M.α e₁.1 := fun m => by
          induction m with
          | zero => left; simp
          | succ m ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            rcases ih with h' | h'
            · right; rw [h']
            · left; rw [h', M.α_invol]
        exact hall n
      rcases hor with heq | heq
      · exact Subtype.ext heq.symm
      · exfalso
        have hd := M0.dir_α e₁.1
        rw [← heq, e₂.2, e₁.2] at hd
        exact Bool.noConfusion hd
    · rcases Finset.mem_filter.mp he with ⟨_, d, rfl, h1, h2⟩
      cases hd : dir0 d
      · have hd' : dir0 (M.α d) = true := by rw [hdir0, hd]; rfl
        refine ⟨⟨M.α d, hd'⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨h2, by simpa [M0, M.α_invol] using h1⟩⟩,
          orbitOf_apply M.α d⟩
      · exact ⟨⟨d, hd⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨h1, h2⟩⟩, rfl⟩
  omega

end CombMap

end DATG.Core.PlanarDuality

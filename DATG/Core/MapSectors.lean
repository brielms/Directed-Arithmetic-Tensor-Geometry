/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.MapPeriods
import Mathlib.Tactic

/-!
# DATG.Core.MapSectors — Planar Sector Decomposition & Unconditional Two-Mark Acyclic 2-Coloring

Pure, maximum-generality planar map sector decomposition and acyclic 2-coloring engine built
directly on `DATG.Core.PlanarDuality`, `DATG.Core.SignedTraversal`, and `DATG.Core.MapPeriods`
(zero topology axioms, purely algebraic over `CombMap` / `OrientedCombMap`):

1. **Section 1 — Dart Steps, Orbit Enumeration, `ZMod 3` Zero-Period Helpers & Digraph Bridges:**
   - `dartToStep`: canonical dart-to-signed-step conversion with shore-crossing characterization.
   - `faceIncident_of_dart` & `faceIncident_of_alpha_dart`: face incidence at both dart endpoints.
   - `orbitPowBijection`: cyclic `Fin (orbitSize π (orbitOf π x))` enumeration of permutation orbits.
   - `isAcyclicColoring_two_of_no_mono_dirCycle`: lossless bridge from `IsDirCycle`-free boolean
     colorings on `flipDigraph` to `HoleRotation.Digraph.IsAcyclicColoring (M.toDigraph hS) 2`.
   - `simpleCircuit_rotate_to_mem` & `simpleCircuit_split_at_mem`: cyclic rotation and vertex
     splitting of simple signed circuits.
2. **Section 2 — Close Poles Case A (Adjacent Poles with No Common Neighbors):**
   - `planar_adjacent_no_common_two_dicoloring`: global `ZMod 3` potential off `{a, b}` yielding an
     explicit acyclic 2-coloring giving both poles the same color.
3. **Section 3 — Close Poles Case B (Single Lone Path `a - u - b`, No Edge `ab`):**
   - Algebraic slit-splitting of the lone common neighbor `u` into left/right copies `u_L, u_R`
     using the `M.σ`-rotation around `u`.
   - Proves every simple circuit in the slit graph has zero `ZMod 3` period (handling both
     one-sided avoidance and two-sided separation via opposing `a`-face and `b`-face shores).
   - `planar_lone_common_neighbor_two_dicoloring`: acyclic 2-coloring with both poles blue and `u` red.
4. **Section 4 — General Multi-Pillar Sector Decomposition (`k ≥ 2`) & Close-Poles Theorem:**
   - Enumerates all `k ≥ 2` length-1 and length-2 pillars between poles `a, b` in cyclic `M.σ`-order
     around `a` and extracts the `k` consecutive pillar-pair dual shores `S_0, ..., S_{k-1}`.
   - Proves `∑ i, 1_{S_i}(f) = 1` for every face `f : M.Face`, giving an exact face partition
     `faceSector : M.Face → Fin k`, unique interior vertex sectors, two-sector incidence at every
     common neighbor, consecutive-pillar adjacency on `U`, and zero `ZMod 3` period inside every
     sector (by stepping `M.σ` around boundary common neighbors on the exterior sector side).
   - Proves the **Close-Poles Sector 2-Dicoloring Theorem (`planar_close_poles_two_dicoloring`)**,
     including the single-rim-vertex blue-switch when `|U| ≥ 3`, no edge `ab`, and `D[U]` is a
     directed rim cycle.
5. **Section 5 — Unified Master Core Theorems & Simultaneous Precoloring Bridges:**
   - `planar_zero_or_one_mark_two_dicoloring`: `≤ 1` mark `IsAcyclicColoring _ 2`.
   - `planar_two_mark_two_dicoloring`: unconditional connected simple planar 2-mark acyclic
     2-coloring with both marks sharing the same color.
   - `planar_two_mark_two_dicoloring_uncond`: componentwise unconditional version (no connectedness
     hypothesis).
   - `planar_separated_marks_simultaneous_two_dicoloring` &
     `planar_dist_three_marks_simultaneous_two_dicoloring`: direct `IsAcyclicColoring _ 2`
     simultaneous-precoloring exports for separated and distance-`≥ 3` mark sets.
-/

namespace DATG.Core.MapSectors

/-- Helper: `0 ≠ 1` in `ZMod 3`. -/
private lemma zmod3_zero_ne_one : (0 : ZMod 3) ≠ 1 := by decide

private lemma zmod3_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨v, hv⟩
  interval_cases v
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-- Helper: in `ZMod 3`, there always exists a residue avoiding any two given residues. -/
lemma exists_zmod3_avoiding_two (x y : ZMod 3) : ∃ ℓ : ZMod 3, ℓ ≠ x ∧ ℓ ≠ y := by
  rcases zmod3_cases x with rfl | rfl | rfl <;> rcases zmod3_cases y with rfl | rfl | rfl
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨2, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨1, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩
  · exact ⟨0, by decide, by decide⟩

/-- Helper: three consecutive `ZMod 3` values `t, t + 1, t + 2` cover all of `ZMod 3`. -/
lemma zmod3_consecutive_hits (t ℓ : ZMod 3) : t = ℓ ∨ t + 1 = ℓ ∨ t + 1 + 1 = ℓ := by
  rcases zmod3_cases t with rfl | rfl | rfl <;> rcases zmod3_cases ℓ with rfl | rfl | rfl <;> decide

open scoped BigOperators Classical
open DATG.Core.PlanarDuality
open DATG.Core.DirectedConnectivity
open DATG.Core.SignedTraversal
open DATG.Core.MapPeriods

/-! ## Section 1: Dart Steps, Orbit Enumeration, `ZMod 3` Helpers & Digraph Bridges -/

section MapSectorPrimitives

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Simple maps are loopless on forward darts. -/
lemma isSimpleMap_loopless (M : OrientedCombMap D) (hS : M.IsSimpleMap) :
    ∀ e : M.FwdDarts, M.src e ≠ M.tgt e := fun e => hS.1 e.1

/-- Simple maps have no digons on forward darts. -/
lemma isSimpleMap_noDigons (M : OrientedCombMap D) (hS : M.IsSimpleMap) :
    ∀ e₁ e₂ : M.FwdDarts, ¬ (M.src e₁ = M.tgt e₂ ∧ M.tgt e₁ = M.src e₂) := by
  rintro e₁ e₂ ⟨h1, h2⟩
  have hα : M.vertOf (M.α e₁.1) = M.vertOf (M.α (M.α e₂.1)) := by
    rw [M.α_invol]; exact h2
  have heq : e₁.1 = M.α e₂.1 := hS.2 e₁.1 (M.α e₂.1) h1 hα
  have hdir := congrArg M.dir heq
  rw [e₁.2, M.dir_α, e₂.2] at hdir
  exact Bool.noConfusion hdir

/-- Canonical signed step corresponding to traversing a dart `d : D` from `vertOf d` to
`vertOf (α d)`. -/
def dartToStep (M : OrientedCombMap D) (d : D) : M.FwdDarts × Bool :=
  if h : M.dir d = true then (⟨d, h⟩, false)
  else (⟨M.α d, by rw [M.dir_α, Bool.eq_false_iff.mpr h]; rfl⟩, true)

lemma stepSrc_dartToStep (M : OrientedCombMap D) (d : D) :
    stepSrc M.src M.tgt (dartToStep M d) = M.vertOf d := by
  by_cases h : M.dir d = true
  · simp [dartToStep, stepSrc, OrientedCombMap.src, h]
  · simp [dartToStep, stepSrc, OrientedCombMap.tgt, h, M.α_invol]

lemma stepDst_dartToStep (M : OrientedCombMap D) (d : D) :
    stepDst M.src M.tgt (dartToStep M d) = M.vertOf (M.α d) := by
  by_cases h : M.dir d = true
  · simp [dartToStep, stepDst, OrientedCombMap.tgt, h]
  · simp [dartToStep, stepDst, OrientedCombMap.src, h]

lemma stepRev_dartToStep (M : OrientedCombMap D) (d : D) :
    stepRev (dartToStep M d) = dartToStep M (M.α d) := by
  unfold dartToStep stepRev
  by_cases h : M.dir d = true
  · have hα : M.dir (M.α d) = false := by rw [M.dir_α, h]; rfl
    simp [h, hα, M.α_invol]
  · have hα : M.dir (M.α d) = true := by rw [M.dir_α, Bool.eq_false_iff.mpr h]; rfl
    simp [h, hα]

lemma dartToStep_fst_val (M : OrientedCombMap D) (d : D) :
    (dartToStep M d).1.1 = d ∨ (dartToStep M d).1.1 = M.α d := by
  unfold dartToStep
  split_ifs <;> simp

lemma dartToStep_fst_eq_iff (M : OrientedCombMap D) (d₁ d₂ : D) :
    (dartToStep M d₁).1 = (dartToStep M d₂).1 ↔ d₁ = d₂ ∨ d₁ = M.α d₂ := by
  constructor
  · intro h
    have hv : (dartToStep M d₁).1.1 = (dartToStep M d₂).1.1 := congrArg Subtype.val h
    rcases dartToStep_fst_val M d₁ with h1 | h1 <;> rcases dartToStep_fst_val M d₂ with h2 | h2
    · left; rw [← h1, ← h2, hv]
    · right; rw [← h1, ← h2, hv]
    · right; rw [h1, h2] at hv; exact M.α.injective (by simpa [M.α_invol] using hv)
    · left; rw [h1, h2] at hv; exact M.α.injective hv
  · rintro (rfl | rfl)
    · rfl
    · rw [← stepRev_dartToStep]; rfl

lemma dartToStep_injective (M : OrientedCombMap D) : Function.Injective (dartToStep M) := by
  intro d₁ d₂ h
  have h1 : (dartToStep M d₁).1 = (dartToStep M d₂).1 := congrArg Prod.fst h
  rcases (dartToStep_fst_eq_iff M d₁ d₂).mp h1 with rfl | rfl
  · rfl
  · exfalso
    have h2 : (dartToStep M (M.α d₂)).2 = (dartToStep M d₂).2 := congrArg Prod.snd h
    rw [← stepRev_dartToStep] at h2
    simp only [stepRev] at h2
    cases (dartToStep M d₂).2 <;> simp at h2

/-- Convert a signed step back into the unique dart `d : D` it traverses. -/
def stepToDart (M : OrientedCombMap D) (s : M.FwdDarts × Bool) : D :=
  if s.2 then M.α s.1.1 else s.1.1

lemma dartToStep_stepToDart (M : OrientedCombMap D) (s : M.FwdDarts × Bool) :
    dartToStep M (stepToDart M s) = s := by
  cases s with | mk e b =>
  cases b
  · simp [stepToDart, dartToStep, e.2]
  · have hα : M.dir (M.α e.1) = false := by rw [M.dir_α, e.2]; rfl
    simp [stepToDart, dartToStep, hα, M.α_invol]

lemma stepToDart_dartToStep (M : OrientedCombMap D) (d : D) :
    stepToDart M (dartToStep M d) = d :=
  dartToStep_injective M (dartToStep_stepToDart M (dartToStep M d))

lemma vertOf_stepToDart (M : OrientedCombMap D) (s : M.FwdDarts × Bool) :
    M.vertOf (stepToDart M s) = stepSrc M.src M.tgt s := by
  rw [← stepSrc_dartToStep M (stepToDart M s), dartToStep_stepToDart]

lemma vertOf_α_stepToDart (M : OrientedCombMap D) (s : M.FwdDarts × Bool) :
    M.vertOf (M.α (stepToDart M s)) = stepDst M.src M.tgt s := by
  rw [← stepDst_dartToStep M (stepToDart M s), dartToStep_stepToDart]

/-- Dart-level crossing characterization for the dual shore `U` of a simple circuit `w`. -/
lemma dartToStep_mem_iff_of_shore (M : OrientedCombMap D)
    {w : List (M.FwdDarts × Bool)} {U : Finset M.Face}
    (hmf : ∀ e : M.FwdDarts, (e, false) ∈ w ↔ M.faceOf e.1 ∈ U ∧ M.faceOf (M.α e.1) ∉ U)
    (hmt : ∀ e : M.FwdDarts, (e, true) ∈ w ↔ M.faceOf e.1 ∉ U ∧ M.faceOf (M.α e.1) ∈ U)
    (d : D) :
    dartToStep M d ∈ w ↔ M.faceOf d ∈ U ∧ M.faceOf (M.α d) ∉ U := by
  unfold dartToStep
  split_ifs with h
  · exact hmf ⟨d, h⟩
  · rw [hmt]; simp [M.α_invol, and_comm]

/-- A dart whose edge does not appear in either direction on `w` has both incident faces on the
same side of the dual shore `U`. -/
lemma face_mem_iff_of_not_mem_circuit (M : OrientedCombMap D)
    {w : List (M.FwdDarts × Bool)} {U : Finset M.Face}
    (hmf : ∀ e : M.FwdDarts, (e, false) ∈ w ↔ M.faceOf e.1 ∈ U ∧ M.faceOf (M.α e.1) ∉ U)
    (hmt : ∀ e : M.FwdDarts, (e, true) ∈ w ↔ M.faceOf e.1 ∉ U ∧ M.faceOf (M.α e.1) ∈ U)
    {d : D} (h1 : dartToStep M d ∉ w) (h2 : dartToStep M (M.α d) ∉ w) :
    M.faceOf d ∈ U ↔ M.faceOf (M.α d) ∈ U := by
  have h1' := mt (dartToStep_mem_iff_of_shore M hmf hmt d).mpr h1
  have h2' := mt (dartToStep_mem_iff_of_shore M hmf hmt (M.α d)).mpr h2
  rw [M.α_invol] at h2'
  tauto

/-- Every dart `d` makes `faceOf d` incident with `vertOf d`. -/
lemma faceIncident_of_dart (M : CombMap D) (d : D) :
    FaceIncident M (M.vertOf d) (M.faceOf d) :=
  ⟨d, rfl, rfl⟩

/-- Every dart `d` ALSO makes `faceOf d` incident with `vertOf (α d)` (via `M.φ d = M.σ⁻¹ (M.α d)`). -/
lemma faceIncident_of_alpha_dart (M : CombMap D) (d : D) :
    FaceIncident M (M.vertOf (M.α d)) (M.faceOf d) := by
  refine ⟨M.φ d, ?_, ?_⟩
  · change M.vertOf (M.σ⁻¹ (M.α d)) = M.vertOf (M.α d)
    exact orbitOf_symm_apply M.σ (M.α d)
  · exact orbitOf_apply M.φ d

/-- Cyclic enumeration of a permutation orbit by powers `0, 1, ..., orbitSize - 1`. -/
theorem orbitPowBijection {α : Type*} [Fintype α] [DecidableEq α]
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
  have hp_min : ∀ m : ℕ, 0 < m → m < p → (π ^ m) x ≠ x := fun m hm hlt h =>
    Nat.find_min hper_ex hlt ⟨hm, h⟩
  have hpow_mul : ∀ q : ℕ, (π ^ (p * q)) x = x := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hp_spec.2, ih]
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

/-- Stepping along `M.σ^r d` preserves `M.faceOf · ∈ U` across any contiguous run of darts whose
edges do not appear on a simple circuit `w`. -/
lemma sigma_pow_face_mem_invariant (M : OrientedCombMap D)
    {w : List (M.FwdDarts × Bool)} {U : Finset M.Face}
    (hmf : ∀ e : M.FwdDarts, (e, false) ∈ w ↔ M.faceOf e.1 ∈ U ∧ M.faceOf (M.α e.1) ∉ U)
    (hmt : ∀ e : M.FwdDarts, (e, true) ∈ w ↔ M.faceOf e.1 ∉ U ∧ M.faceOf (M.α e.1) ∈ U)
    (d₀ : D) (r : ℕ)
    (havoid : ∀ t : ℕ, 1 ≤ t → t ≤ r →
      dartToStep M ((M.σ ^ t) d₀) ∉ w ∧ dartToStep M (M.α ((M.σ ^ t) d₀)) ∉ w) :
    M.faceOf ((M.σ ^ r) d₀) ∈ U ↔ M.faceOf d₀ ∈ U := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hprev := ih fun t h1 h2 => havoid t h1 (by omega)
    have hav := havoid (r + 1) (by omega) (le_refl _)
    have hstep : M.faceOf ((M.σ ^ (r + 1)) d₀) ∈ U ↔ M.faceOf (M.α ((M.σ ^ (r + 1)) d₀)) ∈ U :=
      face_mem_iff_of_not_mem_circuit M hmf hmt hav.1 hav.2
    have hασ : M.faceOf (M.α ((M.σ ^ (r + 1)) d₀)) = M.faceOf ((M.σ ^ r) d₀) := by
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact M.faceOf_α_σ _
    rw [hασ] at hstep
    exact hstep.trans hprev

/-- Stepping along `M.σ^r d` up to a dart `d_end = (M.σ^r) d₀` (where intermediate darts
`1 ≤ t < r` avoid `w`, while `d_end` itself need not avoid `w`) gives
`M.faceOf (M.α d_end) ∈ U ↔ M.faceOf d₀ ∈ U`. -/
lemma sigma_pow_alpha_face_mem_invariant (M : OrientedCombMap D)
    {w : List (M.FwdDarts × Bool)} {U : Finset M.Face}
    (hmf : ∀ e : M.FwdDarts, (e, false) ∈ w ↔ M.faceOf e.1 ∈ U ∧ M.faceOf (M.α e.1) ∉ U)
    (hmt : ∀ e : M.FwdDarts, (e, true) ∈ w ↔ M.faceOf e.1 ∉ U ∧ M.faceOf (M.α e.1) ∈ U)
    (d₀ : D) {r : ℕ} (hr : 1 ≤ r)
    (havoid : ∀ t : ℕ, 1 ≤ t → t < r →
      dartToStep M ((M.σ ^ t) d₀) ∉ w ∧ dartToStep M (M.α ((M.σ ^ t) d₀)) ∉ w) :
    M.faceOf (M.α ((M.σ ^ r) d₀)) ∈ U ↔ M.faceOf d₀ ∈ U := by
  have hr' : r = (r - 1) + 1 := by omega
  rw [hr', pow_succ', Equiv.Perm.mul_apply, M.faceOf_α_σ]
  exact sigma_pow_face_mem_invariant M hmf hmt d₀ (r - 1) fun t h1 h2 => havoid t h1 (by omega)

/-- If all defective faces of `M` are incident to `a` or `b`, and a dual shore `U` agrees on
membership across all faces incident to `a` or `b`, then `∑ f ∈ U, (faceLoad M f : ZMod 3) = 0`. -/
lemma zmod3_sum_zero_of_poles_same_side (M : OrientedCombMap D) (a b : M.Vertex)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      FaceIncident M.toCombMap a f ∨ FaceIncident M.toCombMap b f)
    (U : Finset M.Face)
    (hsame : ∀ f₁ f₂ : M.Face,
      (FaceIncident M.toCombMap a f₁ ∨ FaceIncident M.toCombMap b f₁) →
      (FaceIncident M.toCombMap a f₂ ∨ FaceIncident M.toCombMap b f₂) →
      (f₁ ∈ U ↔ f₂ ∈ U)) :
    ∑ f ∈ U, (faceLoad M f : ZMod 3) = 0 := by
  have hdvd_zero : ∀ f : M.Face, 3 ∣ faceLoad M f → (faceLoad M f : ZMod 3) = 0 := by
    rintro f ⟨q, hq⟩
    rw [hq]; push_cast
    have h3 : (3 : ZMod 3) = 0 := rfl
    rw [h3, zero_mul]
  by_cases hex : ∃ f₀ ∈ U, FaceIncident M.toCombMap a f₀ ∨ FaceIncident M.toCombMap b f₀
  · obtain ⟨f₀, hf₀U, hinc₀⟩ := hex
    have htot0 : ∑ f : M.Face, (faceLoad M f : ZMod 3) = 0 := by
      have h1 : (∑ f : M.Face, (faceLoad M f : ZMod 3)) =
          ((∑ f : M.Face, faceLoad M f : ℕ) : ZMod 3) := by push_cast; rfl
      rw [h1, sum_faceLoad]; push_cast
      have h3 : (3 : ZMod 3) = 0 := rfl
      rw [h3, zero_mul]
    have hcompl0 : ∑ f ∈ Uᶜ, (faceLoad M f : ZMod 3) = 0 := by
      refine Finset.sum_eq_zero fun f hf => hdvd_zero f ?_
      by_contra hndvd
      exact Finset.mem_compl.mp hf ((hsame f₀ f hinc₀ (hdef f hndvd)).mp hf₀U)
    have hadd := Finset.sum_add_sum_compl U (fun f => (faceLoad M f : ZMod 3))
    rw [hcompl0, add_zero] at hadd
    exact hadd.trans htot0
  · push Not at hex
    refine Finset.sum_eq_zero fun f hfU => hdvd_zero f ?_
    by_contra hndvd
    exact (hdef f hndvd).elim (hex f hfU).1 (hex f hfU).2

/-- Direct `ZMod 3` sum of the `+1 / -1` step weight equals `(walkK w : ZMod 3)`. -/
lemma sum_zmod3_step_eq_walkK {E : Type*} (w : List (E × Bool)) :
    (w.map (fun s : E × Bool => if s.2 then (-1 : ZMod 3) else 1)).sum = (walkK w : ZMod 3) := by
  induction w with
  | nil => simp
  | cons s ws ih =>
    simp only [List.map_cons, List.sum_cons, walkK_cons, Int.cast_add, ih]
    congr 1
    cases s with | mk e b =>
    cases b
    · simp [stepK]
    · simp [stepK]; rfl

/-- `ZMod 3` potential integration wrapper: if every simple circuit in `(V, E, src, dst)` avoiding
`Avoid` has `(walkK w : ZMod 3) = 0`, then there exists `pot : V → ZMod 3` with
`pot (dst e) - pot (src e) = 1` on every edge with both endpoints outside `Avoid`. -/
theorem exists_zmod3_potential_of_zero_circuits {V E : Type*} {src dst : E → V}
    (Avoid : Set V)
    (hzero : ∀ (u : V) (w : List (E × Bool)),
      IsSimpleCircuit src dst u w →
      (∀ x ∈ w.map (stepSrc src dst), x ∉ Avoid) →
      (walkK w : ZMod 3) = 0) :
    ∃ pot : V → ZMod 3, ∀ e : E, src e ∉ Avoid → dst e ∉ Avoid →
      pot (dst e) - pot (src e) = 1 := by
  let wgt : E × Bool → ZMod 3 := fun s => if s.2 then -1 else 1
  have hrev : ∀ s, wgt (stepRev s) = -wgt s := fun s => by
    cases s with | mk e b => cases b <;> simp [wgt, stepRev]
  obtain ⟨pot, hpot⟩ := potential_of_zero_periods (src := src) (dst := dst) Avoid wgt hrev
    (fun u w hsc hav => by rw [sum_zmod3_step_eq_walkK w]; exact hzero u w hsc hav)
  exact ⟨pot, fun e hs ht => hpot e hs ht⟩

/-- Cyclic rotation of a simple signed circuit to start at any visited vertex `u₁`. -/
theorem simpleCircuit_rotate_to_mem {V E : Type*} {src dst : E → V}
    {u₀ u₁ : V} {w : List (E × Bool)}
    (hsc : IsSimpleCircuit src dst u₀ w) (hu₁ : u₁ ∈ w.map (stepSrc src dst)) :
    ∃ w' : List (E × Bool),
      IsSimpleCircuit src dst u₁ w' ∧
      w'.Perm w ∧
      walkK w' = walkK w := by
  rcases hsc with ⟨_, hw, hndV, hndE⟩
  obtain ⟨s₁, hs₁_mem, hs₁_src⟩ := List.mem_map.mp hu₁
  obtain ⟨p, q, rfl⟩ := List.append_of_mem hs₁_mem
  obtain ⟨v, hp, hq⟩ := isSignedWalk_split_append hw
  have hvu : v = u₁ := hq.1.symm.trans hs₁_src
  subst hvu
  let w' := (s₁ :: q) ++ p
  have hperm : w'.Perm (p ++ s₁ :: q) := List.perm_append_comm
  refine ⟨w', ⟨List.cons_ne_nil _ _, isSignedWalk_append hq hp,
    (hperm.map (stepSrc src dst)).nodup_iff.mpr hndV,
    (hperm.map Prod.fst).nodup_iff.mpr hndE⟩, hperm, ?_⟩
  simp only [w', walkK_append]
  omega

/-- Split a simple signed circuit starting at `u₁` at any second visited vertex `u₂ ≠ u₁` into two
nonempty simple signed walks `w₁ : u₁ ↝ u₂` and `w₂ : u₂ ↝ u₁` with `w = w₁ ++ w₂`. -/
theorem simpleCircuit_split_at_mem {V E : Type*} {src dst : E → V}
    {u₁ u₂ : V} {w : List (E × Bool)}
    (hsc : IsSimpleCircuit src dst u₁ w) (hu₂ : u₂ ∈ w.map (stepSrc src dst)) (hne : u₂ ≠ u₁) :
    ∃ w₁ w₂ : List (E × Bool),
      w = w₁ ++ w₂ ∧
      w₁ ≠ [] ∧ w₂ ≠ [] ∧
      IsSignedWalk src dst u₁ u₂ w₁ ∧
      IsSignedWalk src dst u₂ u₁ w₂ ∧
      (∀ x ∈ w₁.map (stepSrc src dst), x ≠ u₂) ∧
      (∀ x ∈ w₂.map (stepSrc src dst), x ≠ u₁) := by
  rcases hsc with ⟨_, hw, hndV, _⟩
  obtain ⟨s₂, hs₂_mem, hs₂_src⟩ := List.mem_map.mp hu₂
  obtain ⟨w₁, w₂', rfl⟩ := List.append_of_mem hs₂_mem
  obtain ⟨v, hw₁, hw₂⟩ := isSignedWalk_split_append hw
  have hvu : v = u₂ := hw₂.1.symm.trans hs₂_src
  subst v
  have hw₁_ne : w₁ ≠ [] := by
    intro hemp; subst hemp
    have : u₁ = u₂ := hw₁
    exact hne this.symm
  rw [List.map_append] at hndV
  have hdisj := (List.nodup_append.mp hndV).2.2
  have hu₁_in : u₁ ∈ w₁.map (stepSrc src dst) := by
    cases w₁ with
    | nil => exact (hw₁_ne rfl).elim
    | cons s₁ ws₁ => exact List.mem_map.mpr ⟨s₁, List.mem_cons_self .., hw₁.1⟩
  have hu₂_in : u₂ ∈ (s₂ :: w₂').map (stepSrc src dst) :=
    List.mem_map.mpr ⟨s₂, List.mem_cons_self .., hs₂_src⟩
  refine ⟨w₁, s₂ :: w₂', rfl, hw₁_ne, List.cons_ne_nil _ _, hw₁, hw₂, ?_, ?_⟩
  · intro x hx; exact hdisj x hx u₂ hu₂_in
  · intro x hx heq; exact hdisj u₁ hu₁_in x hx heq.symm

/-- Lift a closed walk in `HoleRotation.Digraph.stepIn` on `M.toDigraph hS` to a simple forward
signed circuit whose vertices stay inside `A`. -/
lemma exists_simpleForwardCircuit_of_transGen (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    (A : Finset M.Vertex) {v : M.Vertex}
    (hcyc : Relation.TransGen ((M.toDigraph hS).stepIn A) v v) :
    ∃ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w ∧
      (∀ s ∈ w, s.2 = false) ∧
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∈ A) := by
  have hlift : ∀ {a b : M.Vertex}, Relation.TransGen ((M.toDigraph hS).stepIn A) a b →
      ∃ w : List (M.FwdDarts × Bool),
        w ≠ [] ∧ IsSignedWalk M.src M.tgt a b w ∧
        (∀ s ∈ w, s.2 = false) ∧ (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∈ A) := by
    intro a b htr
    induction htr with
    | single hab =>
      rcases hab with ⟨ha, _, e, hs, ht⟩
      refine ⟨[(e, false)], List.cons_ne_nil _ _, ⟨hs, ht⟩, fun s hs' => ?_, fun x hx => ?_⟩
      · rw [List.mem_singleton.mp hs']
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hx
        rw [hx]; simp only [stepSrc, Bool.false_eq_true, ↓reduceIte]; exact hs.symm ▸ ha
    | @tail b c _ hbc ih =>
      obtain ⟨w, hne, hw, hfwd, hA⟩ := ih
      rcases hbc with ⟨hb, _, e, hs, ht⟩
      refine ⟨w ++ [(e, false)], by simp, isSignedWalk_append hw ⟨hs, ht⟩, ?_, ?_⟩
      · intro s hm
        rcases List.mem_append.mp hm with h1 | h2
        · exact hfwd s h1
        · rw [List.mem_singleton.mp h2]
      · intro x hx
        rw [List.map_append] at hx
        rcases List.mem_append.mp hx with h1 | h2
        · exact hA x h1
        · simp only [List.map_cons, List.map_nil, List.mem_singleton] at h2
          rw [h2]; simp only [stepSrc, Bool.false_eq_true, ↓reduceIte]; exact hs.symm ▸ hb
  obtain ⟨w, hne, hw, hfwd, hA⟩ := hlift hcyc
  refine closed_walk_induction.{_, _, 0} (src := M.src) (dst := M.tgt)
    (P := fun a l => (∀ s ∈ l, s.2 = false) → (∀ x ∈ l.map (stepSrc M.src M.tgt), x ∈ A) →
      ∃ (u : M.Vertex) (w₀ : List (M.FwdDarts × Bool)),
        IsSimpleCircuit M.src M.tgt u w₀ ∧
        (∀ s ∈ w₀, s.2 = false) ∧
        (∀ x ∈ w₀.map (stepSrc M.src M.tgt), x ∈ A))
    (fun a l hsc hf hAm => ⟨a, l, hsc, hf, hAm⟩)
    (fun _ s _ hf _ => by
      have h1 := hf s (List.mem_cons_self ..)
      have h2 := hf (stepRev s) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      simp [stepRev, h1] at h2)
    (fun _ _ l mid _ _ _ _ hmsub _ _ ih1 _ hf hAm =>
      ih1 (fun s hs => hf s (hmsub s hs))
        (fun x hx => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
          exact hAm _ (List.mem_map.mpr ⟨s, hmsub s hs, rfl⟩)))
    hne hw hfwd hA

/-- Convert a simple forward circuit `w` into an `IsDirCycle` on `flipDigraph` with exact vertex
list `w.map (stepSrc M.src M.tgt)`. -/
lemma simpleForwardCircuit_to_isDirCycle (M : OrientedCombMap D)
    (hloop : ∀ e : M.FwdDarts, M.src e ≠ M.tgt e)
    {u : M.Vertex} {w : List (M.FwdDarts × Bool)}
    (hsc : IsSimpleCircuit M.src M.tgt u w) (hfwd : ∀ s ∈ w, s.2 = false) :
    IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) hloop) (w.map (stepSrc M.src M.tgt)) := by
  have hwalk_dir : ∀ {a b : M.Vertex} (l : List (M.FwdDarts × Bool)),
      (hl : l ≠ []) → IsSignedWalk M.src M.tgt a b l → (∀ s ∈ l, s.2 = false) →
      IsDirWalk (flipDigraph M.src M.tgt (fun _ => false) hloop) (l.map (stepSrc M.src M.tgt)) ∧
      (l.map (stepSrc M.src M.tgt)).head (by simp [hl]) = a ∧
      (flipDigraph M.src M.tgt (fun _ => false) hloop).adj
        ((l.map (stepSrc M.src M.tgt)).getLast (by simp [hl])) b := by
    intro a b l
    induction l generalizing a with
    | nil => intro hl; exact (hl rfl).elim
    | cons s ws ih =>
      intro _ hw hf
      have hs2 : s.2 = false := hf s (List.mem_cons_self ..)
      have hs_src : M.src s.1 = a := by simpa [stepSrc, hs2] using hw.1
      cases ws with
      | nil =>
        have hs_tgt : M.tgt s.1 = b := by simpa [stepDst, hs2, IsSignedWalk] using hw.2
        refine ⟨trivial, by simp [stepSrc, hs2, hs_src], ?_⟩
        simp only [List.map_cons, List.map_nil, List.getLast_singleton, stepSrc, hs2]
        exact ⟨s.1, rfl, hs_tgt⟩
      | cons s' ws' =>
        obtain ⟨ihw, ihhd, ihlast⟩ := ih (List.cons_ne_nil _ _) hw.2
          (fun x hx => hf x (List.mem_cons_of_mem _ hx))
        have hs'2 : s'.2 = false := hf s' (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        have hs_tgt : M.tgt s.1 = stepSrc M.src M.tgt s' := by
          have h1 := hw.2.1
          simpa [stepDst, hs2] using h1.symm
        refine ⟨?_, by simp [stepSrc, hs2, hs_src], ?_⟩
        · simp only [List.map_cons, IsDirWalk]
          exact ⟨⟨s.1, by simp [stepSrc, hs2], hs_tgt⟩, ihw⟩
        · simp only [List.map_cons, List.getLast_cons (List.cons_ne_nil _ _)]
          exact ihlast
  obtain ⟨hdw, hhd, hlast⟩ := hwalk_dir w hsc.1 hsc.2.1 hfwd
  refine ⟨by simp [hsc.1], hsc.2.2.1, hdw, ?_⟩
  rwa [hhd]

/-- **Bridge Lemma (`isAcyclicColoring_two_of_no_mono_dirCycle`):**
Any boolean coloring `col : M.Vertex → Bool` with no monochromatic `IsDirCycle` yields an exact
`HoleRotation.Digraph.IsAcyclicColoring (M.toDigraph hS) 2`. -/
theorem isAcyclicColoring_two_of_no_mono_dirCycle (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    (col : M.Vertex → Bool)
    (hno : ∀ (b : Bool) (cyc : List M.Vertex),
      IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) (isSimpleMap_loopless M hS)) cyc →
      ¬ (∀ v ∈ cyc, col v = b)) :
    (M.toDigraph hS).IsAcyclicColoring 2 (fun v => if col v then 1 else 0) := by
  intro i v hcyc
  obtain ⟨u, w, hsc, hfwd, hmem⟩ :=
    exists_simpleForwardCircuit_of_transGen M hS
      (Finset.univ.filter fun x => (if col x then (1 : Fin 2) else 0) = i) hcyc
  have hdc := simpleForwardCircuit_to_isDirCycle M (isSimpleMap_loopless M hS) hsc hfwd
  fin_cases i
  · refine hno false (w.map (stepSrc M.src M.tgt)) hdc fun x hx => ?_
    have h1 := (Finset.mem_filter.mp (hmem x hx)).2
    cases hcx : col x <;> simp [hcx] at h1 ⊢
  · refine hno true (w.map (stepSrc M.src M.tgt)) hdc fun x hx => ?_
    have h1 := (Finset.mem_filter.mp (hmem x hx)).2
    cases hcx : col x <;> simp [hcx] at h1 ⊢

/-- Cyclic next-step identity in a closed signed walk. -/
lemma closed_walk_step_succ {V E : Type*} {src dst : E → V}
    {u : V} {w : List (E × Bool)} (hne : w ≠ []) (hw : IsSignedWalk src dst u u w)
    (k : ℕ) (hk : k < w.length) :
    stepDst src dst (w.get ⟨k, hk⟩) =
      stepSrc src dst (w.get ⟨(k + 1) % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hne)⟩) := by
  have hchain : ∀ {a b : V} (l : List (E × Bool)),
      IsSignedWalk src dst a b l →
      (∀ (i : ℕ) (hi : i + 1 < l.length),
        stepDst src dst (l.get ⟨i, by omega⟩) = stepSrc src dst (l.get ⟨i + 1, hi⟩)) ∧
      (∀ (h0 : 0 < l.length), stepSrc src dst (l.get ⟨0, h0⟩) = a) ∧
      (∀ (hl : 0 < l.length), stepDst src dst (l.get ⟨l.length - 1, by omega⟩) = b) := by
    intro a b l
    induction l generalizing a with
    | nil => intro _; exact ⟨fun _ hi => by simp at hi, fun h0 => by simp at h0, fun h0 => by simp at h0⟩
    | cons s ws ih =>
      intro h
      obtain ⟨ih1, ih2, ih3⟩ := ih h.2
      refine ⟨fun i hi => ?_, fun _ => h.1, fun _ => ?_⟩
      · cases i with
        | zero => exact (ih2 (by simp at hi; omega)).symm
        | succ i' => exact ih1 i' (by simp at hi; omega)
      · cases ws with
        | nil => exact h.2
        | cons _ _ => exact ih3 (by simp)
  obtain ⟨h1, h2, h3⟩ := hchain w hw
  by_cases hlast : k + 1 < w.length
  · have hget : w.get ⟨(k + 1) % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hne)⟩ =
        w.get ⟨k + 1, hlast⟩ := by congr 1; exact Fin.ext (Nat.mod_eq_of_lt hlast)
    rw [hget]; exact h1 k hlast
  · have hkeq : k = w.length - 1 := by omega
    have hmod : (k + 1) % w.length = 0 := by rw [show k + 1 = w.length by omega, Nat.mod_self]
    have hget1 : w.get ⟨k, hk⟩ = w.get ⟨w.length - 1, by omega⟩ := by congr 1; exact Fin.ext hkeq
    have hget2 : w.get ⟨(k + 1) % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hne)⟩ =
        w.get ⟨0, List.length_pos_of_ne_nil hne⟩ := by congr 1; exact Fin.ext hmod
    rw [hget1, hget2, h3 (List.length_pos_of_ne_nil hne), h2 (List.length_pos_of_ne_nil hne)]

/-- Every simple forward signed circuit in a simple oriented map has length at least `3`. -/
lemma simpleForwardCircuit_length_ge_three (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    {u : M.Vertex} {w : List (M.FwdDarts × Bool)}
    (hsc : IsSimpleCircuit M.src M.tgt u w) (hfwd : ∀ s ∈ w, s.2 = false) :
    3 ≤ w.length := by
  have hloop := isSimpleMap_loopless M hS
  have hnd := isSimpleMap_noDigons M hS
  by_contra hlt
  cases w with
  | nil => exact hsc.1 rfl
  | cons s₀ rest =>
    have hs0 : s₀.2 = false := hfwd s₀ (List.mem_cons_self ..)
    cases rest with
    | nil =>
      have h1 : M.src s₀.1 = u := by simpa [stepSrc, hs0] using hsc.2.1.1
      have h2 : M.tgt s₀.1 = u := by simpa [stepDst, hs0, IsSignedWalk] using hsc.2.1.2
      exact hloop s₀.1 (h1.trans h2.symm)
    | cons s₁ rest' =>
      have hs1 : s₁.2 = false := hfwd s₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      cases rest' with
      | cons _ _ => simp at hlt
      | nil =>
        have h1 : M.src s₀.1 = u := by simpa [stepSrc, hs0] using hsc.2.1.1
        have h2 : M.src s₁.1 = M.tgt s₀.1 := by simpa [stepSrc, stepDst, hs0, hs1] using hsc.2.1.2.1
        have h3 : M.tgt s₁.1 = u := by simpa [stepDst, hs1, IsSignedWalk] using hsc.2.1.2.2
        exact hnd s₀.1 s₁.1 ⟨h1.trans h3.symm, h2.symm⟩

/-- Every vertex on a simple forward circuit `w` of length `≥ 3` has two DISTINCT consecutive
neighbors (predecessor and successor) on `w`, linked by forward arcs of `M`. -/
lemma simpleForwardCircuit_pred_succ (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    {u : M.Vertex} {w : List (M.FwdDarts × Bool)}
    (hsc : IsSimpleCircuit M.src M.tgt u w) (hfwd : ∀ s ∈ w, s.2 = false)
    (k : Fin w.length) :
    let v := stepSrc M.src M.tgt (w.get k)
    let k_prev : Fin w.length := ⟨(k.1 + w.length - 1) % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hsc.1)⟩
    let k_next : Fin w.length := ⟨(k.1 + 1) % w.length, Nat.mod_lt _ (List.length_pos_of_ne_nil hsc.1)⟩
    let e_in := (w.get k_prev).1
    let e_out := (w.get k).1
    M.tgt e_in = v ∧ M.src e_out = v ∧
    M.src e_in = stepSrc M.src M.tgt (w.get k_prev) ∧
    M.tgt e_out = stepSrc M.src M.tgt (w.get k_next) ∧
    M.src e_in ≠ M.tgt e_out ∧
    M.src e_in ≠ v ∧ M.tgt e_out ≠ v := by
  have hlen3 := simpleForwardCircuit_length_ge_three M hS hsc hfwd
  have hpos : 0 < w.length := by omega
  let k_prev : Fin w.length := ⟨(k.1 + w.length - 1) % w.length, Nat.mod_lt _ hpos⟩
  let k_next : Fin w.length := ⟨(k.1 + 1) % w.length, Nat.mod_lt _ hpos⟩
  have hf_prev : (w.get k_prev).2 = false := hfwd _ (List.get_mem _ _)
  have hf_cur : (w.get k).2 = false := hfwd _ (List.get_mem _ _)
  have hsrc_in : M.src (w.get k_prev).1 = stepSrc M.src M.tgt (w.get k_prev) := by
    dsimp only [stepSrc]; rw [hf_prev]; rfl
  have hsrc_out : M.src (w.get k).1 = stepSrc M.src M.tgt (w.get k) := by
    dsimp only [stepSrc]; rw [hf_cur]; rfl
  have htgt_in : M.tgt (w.get k_prev).1 = stepSrc M.src M.tgt (w.get k) := by
    have h1 := closed_walk_step_succ hsc.1 hsc.2.1 k_prev.1 k_prev.2
    have hmod : ((k.1 + w.length - 1) % w.length + 1) % w.length = k.1 := by
      rw [Nat.mod_add_mod, show k.1 + w.length - 1 + 1 = k.1 + w.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
    have hget : w.get ⟨(k_prev.1 + 1) % w.length, Nat.mod_lt _ hpos⟩ = w.get k := by
      congr 1; exact Fin.ext hmod
    rw [hget] at h1
    have hdst : stepDst M.src M.tgt (w.get k_prev) = M.tgt (w.get k_prev).1 := by
      dsimp only [stepDst]; rw [hf_prev]; rfl
    exact hdst.symm.trans h1
  have htgt_out : M.tgt (w.get k).1 = stepSrc M.src M.tgt (w.get k_next) := by
    have h1 := closed_walk_step_succ hsc.1 hsc.2.1 k.1 k.2
    have hdst : stepDst M.src M.tgt (w.get k) = M.tgt (w.get k).1 := by
      dsimp only [stepDst]; rw [hf_cur]; rfl
    exact hdst.symm.trans h1
  have hinj_v : Function.Injective (fun i : Fin w.length => stepSrc M.src M.tgt (w.get i)) := by
    intro i j hij
    have hinj := List.nodup_iff_injective_get.mp hsc.2.2.1
    have h1 : (w.map (stepSrc M.src M.tgt)).get (i.cast (List.length_map _).symm) =
        (w.map (stepSrc M.src M.tgt)).get (j.cast (List.length_map _).symm) := by
      simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
      simpa [List.get_eq_getElem] using hij
    exact Fin.ext (by simpa using congrArg Fin.val (hinj h1))
  have hne_pn : k_prev ≠ k_next := by
    intro heq
    have hv : (k.1 + w.length - 1) % w.length = (k.1 + 1) % w.length := congrArg Fin.val heq
    have hstep : (((k.1 + w.length - 1) % w.length) + 1) % w.length =
        (((k.1 + 1) % w.length) + 1) % w.length := congrArg (fun n => (n + 1) % w.length) hv
    rw [Nat.mod_add_mod, Nat.mod_add_mod,
      show k.1 + w.length - 1 + 1 = k.1 + w.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt k.2, Nat.add_assoc] at hstep
    by_cases hlt : k.1 + 2 < w.length
    · rw [Nat.mod_eq_of_lt hlt] at hstep; omega
    · have hsub : (k.1 + 2) % w.length = k.1 + 2 - w.length := by
        have hadd : k.1 + 2 = (k.1 + 2 - w.length) + w.length := by omega
        conv_lhs => rw [hadd, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hsub] at hstep; omega
  have hne_pk : k_prev ≠ k := by
    intro heq
    have hv : (k.1 + w.length - 1) % w.length = k.1 := congrArg Fin.val heq
    have h1 : (((k.1 + w.length - 1) % w.length) + 1) % w.length = (k.1 + 1) % w.length :=
      congrArg (fun n => (n + 1) % w.length) hv
    rw [Nat.mod_add_mod, show k.1 + w.length - 1 + 1 = k.1 + w.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt k.2] at h1
    by_cases hlt : k.1 + 1 < w.length
    · rw [Nat.mod_eq_of_lt hlt] at h1; omega
    · rw [show k.1 + 1 = w.length by omega, Nat.mod_self] at h1; omega
  have hne_nk : k_next ≠ k := by
    intro heq
    have hv : (k.1 + 1) % w.length = k.1 := congrArg Fin.val heq
    by_cases hlt : k.1 + 1 < w.length
    · rw [Nat.mod_eq_of_lt hlt] at hv; omega
    · rw [show k.1 + 1 = w.length by omega, Nat.mod_self] at hv; omega
  refine ⟨htgt_in, hsrc_out, hsrc_in, htgt_out, ?_, ?_, ?_⟩
  · rw [hsrc_in, htgt_out]; exact fun h => hne_pn (hinj_v h)
  · rw [hsrc_in]; exact fun h => hne_pk (hinj_v h)
  · rw [htgt_out]; exact fun h => hne_nk (hinj_v h)

end MapSectorPrimitives

/-! ## Section 2: Close Poles Case A — Adjacent Poles with No Common Neighbors -/

section AdjacentNoCommon

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Close Poles Case A (`planar_adjacent_no_common_two_dicoloring`):**
When two distinct poles `a, b` are adjacent by an edge `ab` and share NO common neighbor, every
simple circuit avoiding `{a, b}` keeps `a` and `b` on the same side of its dual shore (connected
across `ab`), hence has zero `ZMod 3` period. Integrating the global `ZMod 3` potential off `{a, b}`
and coloring `{a, b} ∪ {v ∉ {a, b} | pot v = 2}` blue gives an exact acyclic 2-coloring with both
poles blue. -/
theorem planar_adjacent_no_common_two_dicoloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (a b : M.Vertex)
    (d_ab : D) (hd_a : M.vertOf d_ab = a) (hd_b : M.vertOf (M.α d_ab) = b)
    (hno_common : ∀ v : M.Vertex,
      ¬ ((∃ d₁ : D, M.vertOf d₁ = a ∧ M.vertOf (M.α d₁) = v) ∧
         (∃ d₂ : D, M.vertOf d₂ = b ∧ M.vertOf (M.α d₂) = v)))
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      FaceIncident M.toCombMap a f ∨ FaceIncident M.toCombMap b f) :
    ∃ col : M.Vertex → Fin 2,
      (M.toDigraph hS).IsAcyclicColoring 2 col ∧ col a = 1 ∧ col b = 1 := by
  have hzero : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      (∀ x ∈ w.map (stepSrc M.src M.tgt), x ∉ ({a, b} : Set M.Vertex)) →
      (walkK w : ZMod 3) = 0 := by
    intro u w hsc hav
    obtain ⟨U, _, _, hmf, hmt, _, hKz3, _, hfib⟩ := exists_shore_of_simple_circuit M hconn hP hsc
    rw [hKz3]
    have ha_av : a ∉ w.map (stepSrc M.src M.tgt) := fun hm => hav a hm (Or.inl rfl)
    have hb_av : b ∉ w.map (stepSrc M.src M.tgt) := fun hm => hav b hm (Or.inr rfl)
    have hnot1 : dartToStep M d_ab ∉ w := fun hm =>
      ha_av (List.mem_map.mpr ⟨dartToStep M d_ab, hm, (stepSrc_dartToStep M d_ab).trans hd_a⟩)
    have hnot2 : dartToStep M (M.α d_ab) ∉ w := fun hm =>
      hb_av (List.mem_map.mpr ⟨dartToStep M (M.α d_ab), hm, (stepSrc_dartToStep M (M.α d_ab)).trans hd_b⟩)
    have hbridge : M.faceOf d_ab ∈ U ↔ M.faceOf (M.α d_ab) ∈ U :=
      face_mem_iff_of_not_mem_circuit M hmf hmt hnot1 hnot2
    have hinc_a : FaceIncident M.toCombMap a (M.faceOf d_ab) := hd_a ▸ faceIncident_of_dart M.toCombMap d_ab
    have hinc_b : FaceIncident M.toCombMap b (M.faceOf (M.α d_ab)) :=
      hd_b ▸ faceIncident_of_dart M.toCombMap (M.α d_ab)
    refine zmod3_sum_zero_of_poles_same_side M a b hdef U fun f₁ f₂ h1 h2 => ?_
    have heq1 : f₁ ∈ U ↔ M.faceOf d_ab ∈ U := by
      rcases h1 with h1a | h1b
      · exact hfib a ha_av f₁ (M.faceOf d_ab) h1a hinc_a
      · exact (hfib b hb_av f₁ (M.faceOf (M.α d_ab)) h1b hinc_b).trans hbridge.symm
    have heq2 : f₂ ∈ U ↔ M.faceOf d_ab ∈ U := by
      rcases h2 with h2a | h2b
      · exact hfib a ha_av f₂ (M.faceOf d_ab) h2a hinc_a
      · exact (hfib b hb_av f₂ (M.faceOf (M.α d_ab)) h2b hinc_b).trans hbridge.symm
    exact heq1.trans heq2.symm
  obtain ⟨pot, hpot⟩ := exists_zmod3_potential_of_zero_circuits (src := M.src) (dst := M.tgt)
    ({a, b} : Set M.Vertex) hzero
  let colB : M.Vertex → Bool := fun v => decide (v = a ∨ v = b ∨ pot v = 2)
  refine ⟨fun v => if colB v then 1 else 0,
    isAcyclicColoring_two_of_no_mono_dirCycle M hS colB ?_,
    by simp [colB], by simp [colB]⟩
  intro bcol cyc hcyc hall
  obtain ⟨u, w, hsc, hfwd, hmap⟩ := isDirCycle_to_simpleCircuit hcyc
  have hlen3 := simpleForwardCircuit_length_ge_three M hS hsc hfwd
  have hpos : 0 < w.length := by omega
  have hcol_k : ∀ k : Fin w.length, colB (stepSrc M.src M.tgt (w.get k)) = bcol := fun k =>
    hall _ (hmap ▸ List.mem_map.mpr ⟨w.get k, List.get_mem _ _, rfl⟩)
  cases bcol
  · -- Red (`false`): every vertex avoids `{a, b}` and has `pot ≠ 2`.
    have hps := simpleForwardCircuit_pred_succ M hS hsc hfwd ⟨0, hpos⟩
    set k_prev : Fin w.length := ⟨(0 + w.length - 1) % w.length, Nat.mod_lt _ hpos⟩
    set k_next : Fin w.length := ⟨(0 + 1) % w.length, Nat.mod_lt _ hpos⟩
    have hc0 : colB (stepSrc M.src M.tgt (w.get ⟨0, hpos⟩)) = false := hcol_k ⟨0, hpos⟩
    have hcp : colB (stepSrc M.src M.tgt (w.get k_prev)) = false := hcol_k k_prev
    have hcn : colB (stepSrc M.src M.tgt (w.get k_next)) = false := hcol_k k_next
    simp only [colB, decide_eq_false_iff_not, not_or] at hc0 hcp hcn
    have he1 := hpot (w.get k_prev).1
      (by rw [hps.2.2.1]; exact fun h => h.elim hcp.1 hcp.2.1)
      (by rw [hps.1]; exact fun h => h.elim hc0.1 hc0.2.1)
    have he2 := hpot (w.get ⟨0, hpos⟩).1
      (by rw [hps.2.1]; exact fun h => h.elim hc0.1 hc0.2.1)
      (by rw [hps.2.2.2.1]; exact fun h => h.elim hcn.1 hcn.2.1)
    rw [hps.1, hps.2.2.1] at he1
    rw [hps.2.1, hps.2.2.2.1] at he2
    have h1 : pot (stepSrc M.src M.tgt (w.get ⟨0, hpos⟩)) =
        pot (stepSrc M.src M.tgt (w.get k_prev)) + 1 := by
      rw [← he1]; ring
    have h2 : pot (stepSrc M.src M.tgt (w.get k_next)) =
        pot (stepSrc M.src M.tgt (w.get k_prev)) + 1 + 1 := by
      rw [← h1, ← he2]; ring
    rcases zmod3_consecutive_hits (pot (stepSrc M.src M.tgt (w.get k_prev))) 2 with h | h | h
    · exact hcp.2.2 h
    · exact hc0.2.2 (h1.trans h)
    · exact hcn.2.2 (h2.trans h)
  · -- Blue (`true`): every vertex `v ∉ {a, b}` has `pot v = 2`, hence no ordinary blue edge and
    -- at most one neighbor in `{a, b}` (since `U = ∅`), so no vertex outside `{a, b}` can lie on `w`.
    have hex_ord : ∃ k : Fin w.length,
        stepSrc M.src M.tgt (w.get k) ≠ a ∧ stepSrc M.src M.tgt (w.get k) ≠ b := by
      by_contra hnot; push Not at hnot
      have hsub : (w.map (stepSrc M.src M.tgt)).toFinset ⊆ ({a, b} : Finset M.Vertex) := by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hs
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hka : stepSrc M.src M.tgt (w.get k) = a
        · exact Or.inl hka
        · exact Or.inr (hnot k hka)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hsc.2.2.1, List.length_map] at hcard
      have hle2 : ({a, b} : Finset M.Vertex).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨k, hka, hkb⟩ := hex_ord
    have hps := simpleForwardCircuit_pred_succ M hS hsc hfwd k
    set v := stepSrc M.src M.tgt (w.get k)
    set k_prev : Fin w.length := ⟨(k.1 + w.length - 1) % w.length, Nat.mod_lt _ hpos⟩
    set k_next : Fin w.length := ⟨(k.1 + 1) % w.length, Nat.mod_lt _ hpos⟩
    have hck : colB v = true := hcol_k k
    have hcp : colB (stepSrc M.src M.tgt (w.get k_prev)) = true := hcol_k k_prev
    have hcn : colB (stepSrc M.src M.tgt (w.get k_next)) = true := hcol_k k_next
    simp only [colB, decide_eq_true_eq] at hck hcp hcn
    have hpv : pot v = 2 := by rcases hck with h | h | h; exact (hka h).elim; exact (hkb h).elim; exact h
    have hp_in_pole : stepSrc M.src M.tgt (w.get k_prev) = a ∨ stepSrc M.src M.tgt (w.get k_prev) = b := by
      by_contra hnp; push Not at hnp
      have hpp : pot (stepSrc M.src M.tgt (w.get k_prev)) = 2 := by
        rcases hcp with h | h | h; exact (hnp.1 h).elim; exact (hnp.2 h).elim; exact h
      have he := hpot (w.get k_prev).1
        (by rw [hps.2.2.1]; exact fun h => h.elim hnp.1 hnp.2)
        (by rw [hps.1]; exact fun h => h.elim hka hkb)
      rw [hps.1, hps.2.2.1, hpv, hpp, sub_self] at he
      exact zmod3_zero_ne_one he
    have hn_in_pole : stepSrc M.src M.tgt (w.get k_next) = a ∨ stepSrc M.src M.tgt (w.get k_next) = b := by
      by_contra hnp; push Not at hnp
      have hpn : pot (stepSrc M.src M.tgt (w.get k_next)) = 2 := by
        rcases hcn with h | h | h; exact (hnp.1 h).elim; exact (hnp.2 h).elim; exact h
      have he := hpot (w.get k).1
        (by rw [hps.2.1]; exact fun h => h.elim hka hkb)
        (by rw [hps.2.2.2.1]; exact fun h => h.elim hnp.1 hnp.2)
      rw [hps.2.1, hps.2.2.2.1, hpv, hpn, sub_self] at he
      exact zmod3_zero_ne_one he
    have hne_pn : stepSrc M.src M.tgt (w.get k_prev) ≠ stepSrc M.src M.tgt (w.get k_next) := by
      rw [← hps.2.2.1, ← hps.2.2.2.1]; exact hps.2.2.2.2.1
    rcases hp_in_pole with hpa | hpb <;> rcases hn_in_pole with hna | hnb
    · exact hne_pn (hpa.trans hna.symm)
    · exact hno_common v
        ⟨⟨(w.get k_prev).1.1, (hps.2.2.1.trans hpa), hps.1⟩,
         ⟨M.α (w.get k).1.1, (hps.2.2.2.1.trans hnb), by rw [M.α_invol]; exact hps.2.1⟩⟩
    · exact hno_common v
        ⟨⟨M.α (w.get k).1.1, (hps.2.2.2.1.trans hna), by rw [M.α_invol]; exact hps.2.1⟩,
         ⟨(w.get k_prev).1.1, (hps.2.2.1.trans hpb), hps.1⟩⟩
    · exact hne_pn (hpb.trans hnb.symm)

end AdjacentNoCommon

/-! ## Section 3: Close Poles Case B — Lone Common Neighbor (`¬ adj a b`, `U = {u}`) -/

section LoneCommonNeighbor

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Helper for Section 3: a simple circuit `pw` in `M` starting at `u` avoiding `{a, b}` whose
outgoing dart at `u` lies at `M.σ`-index `io` and incoming dart's reverse lies at `M.σ`-index `ii`
separates `a`-faces and `b`-faces when `io` and `ii` lie on opposite sides of `(d_a, d_b)`. -/
private lemma lone_shore_two_sides (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (a b u : M.Vertex) (d_a d_b : D)
    (hda_s : M.vertOf d_a = u) (hda_t : M.vertOf (M.α d_a) = a)
    (hdb_t : M.vertOf (M.α d_b) = b)
    (rb : Fin (orbitSize M.σ (orbitOf M.σ d_a)))
    (hrb : (M.σ ^ rb.1) d_a = d_b)
    (pw : List (M.FwdDarts × Bool))
    (hsc : IsSimpleCircuit M.src M.tgt u pw)
    (hav : ∀ x ∈ pw.map (stepSrc M.src M.tgt), x ≠ a ∧ x ≠ b)
    (io ii : Fin (orbitSize M.σ (orbitOf M.σ d_a)))
    (d_out d_in : D)
    (hio : (M.σ ^ io.1) d_a = d_out) (hii : (M.σ ^ ii.1) d_a = d_in)
    (hmem_out : dartToStep M d_out ∈ pw)
    (hmem_in : dartToStep M (M.α d_in) ∈ pw) :
    ∃ U : Finset M.Face,
      (walkK pw : ZMod 3) = ∑ f ∈ U, (faceLoad M f : ZMod 3) ∧
      (0 < io.1 → io.1 < rb.1 → rb.1 < ii.1 →
        (∀ f, FaceIncident M.toCombMap b f → f ∈ U) ∧
        (∀ f, FaceIncident M.toCombMap a f → f ∉ U)) ∧
      (rb.1 < io.1 → 0 < ii.1 → ii.1 < rb.1 →
        (∀ f, FaceIncident M.toCombMap a f → f ∈ U) ∧
        (∀ f, FaceIncident M.toCombMap b f → f ∉ U)) := by
  let N := orbitSize M.σ (orbitOf M.σ d_a)
  have horb := orbitPowBijection M.σ d_a
  have hN_pos : 0 < N := orbitSize_pos M.σ (orbitOf M.σ d_a)
  have hpow_mod : ∀ n : ℕ, (M.σ ^ n) d_a = (M.σ ^ (n % N)) d_a := by
    intro n
    have hmul : ∀ q : ℕ, (M.σ ^ (N * q)) d_a = d_a := fun q => by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, horb.2.1, ih]
    have hdiv : n = n % N + N * (n / N) := (Nat.mod_add_div n N).symm
    conv_lhs => rw [hdiv]
    rw [pow_add, Equiv.Perm.mul_apply, hmul]
  have hpow_vert : ∀ n : ℕ, M.vertOf ((M.σ ^ n) d_a) = u := fun n => by
    rw [hpow_mod n]
    exact ((horb.2.2 ((M.σ ^ (n % N)) d_a)).mpr ⟨⟨n % N, Nat.mod_lt n hN_pos⟩, rfl⟩).trans hda_s
  have hd_out : M.vertOf d_out = u := hio ▸ hpow_vert io.1
  have hd_in : M.vertOf d_in = u := hii ▸ hpow_vert ii.1
  obtain ⟨U, _, _, hmf, hmt, _, hKz3, _, hfib⟩ := exists_shore_of_simple_circuit M hconn hP hsc
  have ha_av : a ∉ pw.map (stepSrc M.src M.tgt) := fun hm => (hav a hm).1 rfl
  have hb_av : b ∉ pw.map (stepSrc M.src M.tgt) := fun hm => (hav b hm).2 rfl
  have hx_av : ∀ x : D, M.vertOf x = u → x ≠ d_out → x ≠ d_in →
      dartToStep M x ∉ pw ∧ dartToStep M (M.α x) ∉ pw := by
    intro x hx hne1 hne2
    constructor
    · intro hm
      obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.mp hm
      obtain ⟨i₂, hi₂⟩ := List.mem_iff_get.mp hmem_out
      have hsrc_eq : (pw.map (stepSrc M.src M.tgt)).get (i₁.cast (List.length_map _).symm) =
          (pw.map (stepSrc M.src M.tgt)).get (i₂.cast (List.length_map _).symm) := by
        simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
        have h1 : pw[i₁.1] = dartToStep M x := by simpa [List.get_eq_getElem] using hi₁
        have h2 : pw[i₂.1] = dartToStep M d_out := by simpa [List.get_eq_getElem] using hi₂
        rw [h1, h2, stepSrc_dartToStep, stepSrc_dartToStep, hx, hd_out]
      have hi_eq : i₁ = i₂ := Fin.ext (by
        simpa using congrArg Fin.val ((List.nodup_iff_injective_get.mp hsc.2.2.1) hsrc_eq))
      subst hi_eq
      exact hne1 (dartToStep_injective M (hi₁.symm.trans hi₂))
    · intro hm
      have hndDst : (pw.map (stepDst M.src M.tgt)).Nodup :=
        (map_stepDst_perm_map_stepSrc hsc.2.1).nodup_iff.mpr hsc.2.2.1
      obtain ⟨i₁, hi₁⟩ := List.mem_iff_get.mp hm
      obtain ⟨i₂, hi₂⟩ := List.mem_iff_get.mp hmem_in
      have hdst_eq : (pw.map (stepDst M.src M.tgt)).get (i₁.cast (List.length_map _).symm) =
          (pw.map (stepDst M.src M.tgt)).get (i₂.cast (List.length_map _).symm) := by
        simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast]
        have h1 : pw[i₁.1] = dartToStep M (M.α x) := by simpa [List.get_eq_getElem] using hi₁
        have h2 : pw[i₂.1] = dartToStep M (M.α d_in) := by simpa [List.get_eq_getElem] using hi₂
        rw [h1, h2, stepDst_dartToStep, stepDst_dartToStep, M.α_invol, M.α_invol, hx, hd_in]
      have hi_eq : i₁ = i₂ := Fin.ext (by
        simpa using congrArg Fin.val ((List.nodup_iff_injective_get.mp hndDst) hdst_eq))
      subst hi_eq
      exact hne2 (M.α.injective (dartToStep_injective M (hi₁.symm.trans hi₂)))
  have hout_inU : M.faceOf d_out ∈ U := (dartToStep_mem_iff_of_shore M hmf hmt d_out).mp hmem_out |>.1
  have hin_notU : M.faceOf d_in ∉ U := by
    have h := (dartToStep_mem_iff_of_shore M hmf hmt (M.α d_in)).mp hmem_in |>.2
    rwa [M.α_invol] at h
  have hinc_da : FaceIncident M.toCombMap a (M.faceOf d_a) :=
    hda_t ▸ faceIncident_of_alpha_dart M.toCombMap d_a
  have hinc_db : FaceIncident M.toCombMap b (M.faceOf d_b) :=
    hdb_t ▸ faceIncident_of_alpha_dart M.toCombMap d_b
  have hio_lt : io.1 < N := io.2
  have hii_lt : ii.1 < N := ii.2
  have hrb_lt : rb.1 < N := rb.2
  refine ⟨U, hKz3, ?_, ?_⟩
  · intro hio_pos hio_rb hrb_ii
    have hdb_inU : M.faceOf d_b ∈ U := by
      have hstep := sigma_pow_face_mem_invariant M hmf hmt d_out (rb.1 - io.1)
        (fun t h1 h2 => by
          have heq : (M.σ ^ t) d_out = (M.σ ^ (io.1 + t)) d_a := by
            rw [← hio, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm]
          rw [heq]
          refine hx_av _ (hpow_vert _) ?_ ?_
          · intro h
            have hidx := horb.1 (a₁ := ⟨io.1 + t, by omega⟩) (a₂ := io) (h.trans hio.symm)
            have hv := congrArg Fin.val hidx; dsimp only at hv; omega
          · intro h
            have hidx := horb.1 (a₁ := ⟨io.1 + t, by omega⟩) (a₂ := ii) (h.trans hii.symm)
            have hv := congrArg Fin.val hidx; dsimp only at hv; omega)
      have hend : (M.σ ^ (rb.1 - io.1)) d_out = d_b := by
        rw [← hio, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hio_rb), hrb]
      rw [hend] at hstep
      exact hstep.mpr hout_inU
    have hda_notU : M.faceOf d_a ∉ U := by
      have hstep := sigma_pow_face_mem_invariant M hmf hmt d_in (N - ii.1)
        (fun t h1 h2 => by
          have heq : (M.σ ^ t) d_in = (M.σ ^ (ii.1 + t)) d_a := by
            rw [← hii, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm]
          rw [heq, hpow_mod]
          refine hx_av _ (hpow_vert _) ?_ ?_
          · intro h
            have hidx := horb.1 (a₁ := ⟨(ii.1 + t) % N, Nat.mod_lt _ hN_pos⟩) (a₂ := io) (h.trans hio.symm)
            have hv := congrArg Fin.val hidx; dsimp only at hv
            by_cases hlt : ii.1 + t < N
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · rw [show ii.1 + t = N by omega, Nat.mod_self] at hv; omega
          · intro h
            have hidx := horb.1 (a₁ := ⟨(ii.1 + t) % N, Nat.mod_lt _ hN_pos⟩) (a₂ := ii) (h.trans hii.symm)
            have hv := congrArg Fin.val hidx; dsimp only at hv
            by_cases hlt : ii.1 + t < N
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · rw [show ii.1 + t = N by omega, Nat.mod_self] at hv; omega)
      have hend : (M.σ ^ (N - ii.1)) d_in = d_a := by
        rw [← hii, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hii_lt), horb.2.1]
      rw [hend] at hstep
      exact fun hm => hin_notU (hstep.mp hm)
    exact ⟨fun f hf => (hfib b hb_av (M.faceOf d_b) f hinc_db hf).mp hdb_inU,
      fun f hf hmem => hda_notU ((hfib a ha_av (M.faceOf d_a) f hinc_da hf).mpr hmem)⟩
  · intro hrb_io hii_pos hii_rb
    have hda_inU : M.faceOf d_a ∈ U := by
      have hstep := sigma_pow_face_mem_invariant M hmf hmt d_out (N - io.1)
        (fun t h1 h2 => by
          have heq : (M.σ ^ t) d_out = (M.σ ^ (io.1 + t)) d_a := by
            rw [← hio, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm]
          rw [heq, hpow_mod]
          refine hx_av _ (hpow_vert _) ?_ ?_
          · intro h
            have hidx := horb.1 (a₁ := ⟨(io.1 + t) % N, Nat.mod_lt _ hN_pos⟩) (a₂ := io) (h.trans hio.symm)
            have hv := congrArg Fin.val hidx; dsimp only at hv
            by_cases hlt : io.1 + t < N
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · rw [show io.1 + t = N by omega, Nat.mod_self] at hv; omega
          · intro h
            have hidx := horb.1 (a₁ := ⟨(io.1 + t) % N, Nat.mod_lt _ hN_pos⟩) (a₂ := ii) (h.trans hii.symm)
            have hv := congrArg Fin.val hidx; dsimp only at hv
            by_cases hlt : io.1 + t < N
            · rw [Nat.mod_eq_of_lt hlt] at hv; omega
            · rw [show io.1 + t = N by omega, Nat.mod_self] at hv; omega)
      have hend : (M.σ ^ (N - io.1)) d_out = d_a := by
        rw [← hio, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hio_lt), horb.2.1]
      rw [hend] at hstep
      exact hstep.mpr hout_inU
    have hdb_notU : M.faceOf d_b ∉ U := by
      have hstep := sigma_pow_face_mem_invariant M hmf hmt d_in (rb.1 - ii.1)
        (fun t h1 h2 => by
          have heq : (M.σ ^ t) d_in = (M.σ ^ (ii.1 + t)) d_a := by
            rw [← hii, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm]
          rw [heq]
          refine hx_av _ (hpow_vert _) ?_ ?_
          · intro h
            have hidx := horb.1 (a₁ := ⟨ii.1 + t, by omega⟩) (a₂ := io) (h.trans hio.symm)
            have hv := congrArg Fin.val hidx; dsimp only at hv; omega
          · intro h
            have hidx := horb.1 (a₁ := ⟨ii.1 + t, by omega⟩) (a₂ := ii) (h.trans hii.symm)
            have hv := congrArg Fin.val hidx; dsimp only at hv; omega)
      have hend : (M.σ ^ (rb.1 - ii.1)) d_in = d_b := by
        rw [← hii, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hii_rb), hrb]
      rw [hend] at hstep
      exact fun hm => hin_notU (hstep.mp hm)
    exact ⟨fun f hf => (hfib a ha_av (M.faceOf d_a) f hinc_da hf).mp hda_inU,
      fun f hf hmem => hdb_notU ((hfib b hb_av (M.faceOf d_b) f hinc_db hf).mpr hmem)⟩

/-- Helper for Section 3: every simple circuit in the slit graph around `u` has zero `ZMod 3` period. -/
private lemma lone_cut_zero_zmod3 (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (a b u : M.Vertex) (hab : a ≠ b)
    (d_a d_b : D)
    (hda_s : M.vertOf d_a = u) (hda_t : M.vertOf (M.α d_a) = a)
    (hdb_s : M.vertOf d_b = u) (hdb_t : M.vertOf (M.α d_b) = b)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      FaceIncident M.toCombMap a f ∨ FaceIncident M.toCombMap b f)
    (rb : Fin (orbitSize M.σ (orbitOf M.σ d_a)))
    (hrb : (M.σ ^ rb.1) d_a = d_b)
    (posU : ∀ d : D, M.vertOf d = u → Fin (orbitSize M.σ (orbitOf M.σ d_a)))
    (hposU_spec : ∀ (d : D) (hd : M.vertOf d = u), (M.σ ^ (posU d hd).1) d_a = d)
    (hposU_eq : ∀ (d : D) (hd : M.vertOf d = u) (i : Fin (orbitSize M.σ (orbitOf M.σ d_a))),
      (M.σ ^ i.1) d_a = d → posU d hd = i) :
    let sideOf : ∀ d : D, M.vertOf d = u → Bool := fun d hd => decide (rb.1 < (posU d hd).1)
    let CutV := Bool ⊕ {v : M.Vertex // v ≠ a ∧ v ≠ b ∧ v ≠ u}
    let OrdE := {e : M.FwdDarts // M.src e ≠ a ∧ M.src e ≠ b ∧ M.tgt e ≠ a ∧ M.tgt e ≠ b}
    let cutVertOfDart : ∀ (d : D), M.vertOf d ≠ a → M.vertOf d ≠ b → CutV := fun d ha hb =>
      if hu : M.vertOf d = u then Sum.inl (sideOf d hu) else Sum.inr ⟨M.vertOf d, ha, hb, hu⟩
    let cutSrc : OrdE → CutV := fun e => cutVertOfDart e.1.1 e.2.1 e.2.2.1
    let cutDst : OrdE → CutV := fun e => cutVertOfDart (M.α e.1.1) e.2.2.2.1 e.2.2.2.2
    ∀ (x₀ : CutV) (w_cut : List (OrdE × Bool)),
      IsSimpleCircuit cutSrc cutDst x₀ w_cut →
      (∀ x ∈ w_cut.map (stepSrc cutSrc cutDst), x ∉ (∅ : Set CutV)) →
      (walkK w_cut : ZMod 3) = 0 := by
  intro sideOf CutV OrdE cutVertOfDart cutSrc cutDst x₀ w_cut hsc _
  let N := orbitSize M.σ (orbitOf M.σ d_a)
  have horb := orbitPowBijection M.σ d_a
  have hN_pos : 0 < N := orbitSize_pos M.σ (orbitOf M.σ d_a)
  have hua : u ≠ a := fun h => hS.1 d_a (hda_s.trans (h.trans hda_t.symm))
  have hub : u ≠ b := fun h => hS.1 d_b (hdb_s.trans (h.trans hdb_t.symm))
  have hdab_ne : d_a ≠ d_b := fun h =>
    hab (hda_t.symm.trans ((congrArg (fun x => M.vertOf (M.α x)) h).trans hdb_t))
  have hrb_pos : 0 < rb.1 := by
    by_contra h0
    have hrb0 : rb.1 = 0 := by omega
    rw [hrb0, pow_zero] at hrb
    exact hdab_ne hrb
  have hpow_mod : ∀ n : ℕ, (M.σ ^ n) d_a = (M.σ ^ (n % N)) d_a := by
    intro n
    have hmul : ∀ q : ℕ, (M.σ ^ (N * q)) d_a = d_a := fun q => by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, horb.2.1, ih]
    have hdiv : n = n % N + N * (n / N) := (Nat.mod_add_div n N).symm
    conv_lhs => rw [hdiv]
    rw [pow_add, Equiv.Perm.mul_apply, hmul]
  have hpow_vert : ∀ n : ℕ, M.vertOf ((M.σ ^ n) d_a) = u := fun n => by
    rw [hpow_mod n]
    exact ((horb.2.2 ((M.σ ^ (n % N)) d_a)).mpr ⟨⟨n % N, Nat.mod_lt n hN_pos⟩, rfl⟩).trans hda_s
  have hside_false : ∀ (d : D) (hd : M.vertOf d = u),
      d ≠ d_a → d ≠ d_b → sideOf d hd = false → 0 < (posU d hd).1 ∧ (posU d hd).1 < rb.1 := by
    intro d hd hna hnb hsf
    simp only [sideOf, decide_eq_false_iff_not, not_lt] at hsf
    have hne0 : (posU d hd).1 ≠ 0 := fun h0 => hna (by
      have := hposU_spec d hd; rw [h0, pow_zero] at this; exact this.symm)
    have hnerb : (posU d hd).1 ≠ rb.1 := fun hr => hnb (by
      have := hposU_spec d hd; rw [hr] at this; exact this.symm.trans hrb)
    omega
  have hside_true : ∀ (d : D) (hd : M.vertOf d = u),
      sideOf d hd = true → rb.1 < (posU d hd).1 ∧ (posU d hd).1 < N := by
    intro d hd hst
    simp only [sideOf, decide_eq_true_eq] at hst
    exact ⟨hst, (posU d hd).2⟩
  let projV : CutV → M.Vertex := fun x => match x with
    | Sum.inl _ => u
    | Sum.inr v => v.1
  have hproj_dart : ∀ (d : D) (ha : M.vertOf d ≠ a) (hb : M.vertOf d ≠ b),
      projV (cutVertOfDart d ha hb) = M.vertOf d := by
    intro d ha hb; dsimp only [cutVertOfDart, projV]; split_ifs with hu
    · exact hu.symm
    · rfl
  have hproj_src : ∀ e : OrdE, projV (cutSrc e) = M.src e.1 := fun e =>
    hproj_dart e.1.1 e.2.1 e.2.2.1
  have hproj_dst : ∀ e : OrdE, projV (cutDst e) = M.tgt e.1 := fun e =>
    hproj_dart (M.α e.1.1) e.2.2.2.1 e.2.2.2.2
  have hproj_stepSrc : ∀ s : OrdE × Bool,
      projV (stepSrc cutSrc cutDst s) = stepSrc M.src M.tgt (s.1.1, s.2) := by
    rintro ⟨e, b'⟩; cases b' <;> simp [stepSrc, hproj_src, hproj_dst]
  have hproj_stepDst : ∀ s : OrdE × Bool,
      projV (stepDst cutSrc cutDst s) = stepDst M.src M.tgt (s.1.1, s.2) := by
    rintro ⟨e, b'⟩; cases b' <;> simp [stepDst, hproj_src, hproj_dst]
  let projWalk : List (OrdE × Bool) → List (M.FwdDarts × Bool) := fun l => l.map fun s => (s.1.1, s.2)
  have hproj_walk : ∀ {x y : CutV} {l : List (OrdE × Bool)},
      IsSignedWalk cutSrc cutDst x y l → IsSignedWalk M.src M.tgt (projV x) (projV y) (projWalk l) := by
    intro x y l hw
    induction l generalizing x with
    | nil => exact congrArg projV hw
    | cons s ws ih =>
      exact ⟨by rw [← hproj_stepSrc s, hw.1], by rw [← hproj_stepDst s]; exact ih hw.2⟩
  have hproj_walkK : ∀ l : List (OrdE × Bool), walkK (projWalk l) = walkK l := by
    intro l; induction l with
    | nil => simp [projWalk]
    | cons s ws ih => simp [projWalk, stepK, ih]
  have hproj_mapSrc : ∀ l : List (OrdE × Bool),
      (projWalk l).map (stepSrc M.src M.tgt) = (l.map (stepSrc cutSrc cutDst)).map projV := by
    intro l; simp [projWalk, List.map_map, Function.comp_def, hproj_stepSrc]
  have hstep_to_side : ∀ (s : OrdE × Bool) (side : Bool),
      stepSrc cutSrc cutDst s = Sum.inl side →
      let d := stepToDart M (s.1.1, s.2)
      ∃ hd : M.vertOf d = u, d ≠ d_a ∧ d ≠ d_b ∧ sideOf d hd = side := by
    rintro ⟨e, b'⟩ side hsrc
    cases b'
    · simp only [stepSrc, Bool.false_eq_true, ↓reduceIte, cutSrc, cutVertOfDart] at hsrc
      split_ifs at hsrc with hu
      · refine ⟨hu, ?_, ?_, Sum.inl.inj hsrc⟩
        · intro heq
          have heq' : e.1.1 = d_a := by simpa [stepToDart] using heq
          exact e.2.2.2.1 (by change M.vertOf (M.α e.1.1) = a; rw [heq', hda_t])
        · intro heq
          have heq' : e.1.1 = d_b := by simpa [stepToDart] using heq
          exact e.2.2.2.2 (by change M.vertOf (M.α e.1.1) = b; rw [heq', hdb_t])
    · simp only [stepSrc, ↓reduceIte, cutDst, cutVertOfDart] at hsrc
      split_ifs at hsrc with hu
      · refine ⟨hu, ?_, ?_, Sum.inl.inj hsrc⟩
        · intro heq
          have heq' : M.α e.1.1 = d_a := by simpa [stepToDart] using heq
          have h1 : M.vertOf e.1.1 = a := by
            have := congrArg (fun z => M.vertOf (M.α z)) heq'
            simpa [M.α_invol, hda_t] using this
          exact e.2.1 h1
        · intro heq
          have heq' : M.α e.1.1 = d_b := by simpa [stepToDart] using heq
          have h1 : M.vertOf e.1.1 = b := by
            have := congrArg (fun z => M.vertOf (M.α z)) heq'
            simpa [M.α_invol, hdb_t] using this
          exact e.2.2.1 h1
  have hstep_dst_side : ∀ (s : OrdE × Bool) (side : Bool),
      stepDst cutSrc cutDst s = Sum.inl side →
      let d := M.α (stepToDart M (s.1.1, s.2))
      ∃ hd : M.vertOf d = u, d ≠ d_a ∧ d ≠ d_b ∧ sideOf d hd = side := by
    intro s side hdst
    have hrev : stepSrc cutSrc cutDst (stepRev s) = Sum.inl side := by rwa [stepSrc_stepRev]
    have h1 := hstep_to_side (stepRev s) side hrev
    have hdart_eq : stepToDart M ((stepRev s).1.1, (stepRev s).2) = M.α (stepToDart M (s.1.1, s.2)) := by
      cases s with | mk e b' => cases b' <;> simp [stepRev, stepToDart, M.α_invol]
    simpa only [hdart_eq] using h1
  rw [← hproj_walkK w_cut]
  by_cases hboth : Sum.inl false ∈ w_cut.map (stepSrc cutSrc cutDst) ∧
      Sum.inl true ∈ w_cut.map (stepSrc cutSrc cutDst)
  · -- Case 2: `w_cut` visits BOTH `u_L` and `u_R`: rotate to `u_L` and split at `u_R`.
    obtain ⟨w', hsc', hperm', hKeq⟩ := simpleCircuit_rotate_to_mem hsc hboth.1
    rw [hproj_walkK w_cut, ← hKeq]
    have htrue_in : Sum.inl true ∈ w'.map (stepSrc cutSrc cutDst) := by
      obtain ⟨s, hs, hss⟩ := List.mem_map.mp hboth.2
      exact List.mem_map.mpr ⟨s, hperm'.mem_iff.mpr hs, hss⟩
    obtain ⟨w₁, w₂, rfl, hw₁_ne, hw₂_ne, hw₁_walk, hw₂_walk, hw₁_noR, hw₂_noL⟩ :=
      simpleCircuit_split_at_mem hsc' htrue_in (fun h => Bool.noConfusion (Sum.inl.inj h))
    have hsc_sub : ∀ (l : List (OrdE × Bool)) (s₁ s₂ : Bool),
        l ≠ [] →
        IsSignedWalk cutSrc cutDst (Sum.inl s₁) (Sum.inl s₂) l →
        (l.map (stepSrc cutSrc cutDst)).Nodup →
        (l.map Prod.fst).Nodup →
        (∀ x ∈ l.map (stepSrc cutSrc cutDst), x ≠ Sum.inl s₂) →
        s₁ ≠ s₂ →
        IsSimpleCircuit M.src M.tgt u (projWalk l) ∧
        (∀ x ∈ (projWalk l).map (stepSrc M.src M.tgt), x ≠ a ∧ x ≠ b) ∧
        ∃ (d_out d_in : D) (hd_out : M.vertOf d_out = u) (hd_in : M.vertOf d_in = u),
          d_out ≠ d_a ∧ d_out ≠ d_b ∧ d_in ≠ d_a ∧ d_in ≠ d_b ∧
          sideOf d_out hd_out = s₁ ∧ sideOf d_in hd_in = s₂ ∧
          dartToStep M d_out ∈ projWalk l ∧ dartToStep M (M.α d_in) ∈ projWalk l := by
      intro l s₁ s₂ hlne hlw hndV hndE hno2 hne12
      have hndV_proj : ((projWalk l).map (stepSrc M.src M.tgt)).Nodup := by
        rw [hproj_mapSrc]
        refine hndV.map_on fun x hx y hy hxy => ?_
        cases x with
        | inl bx =>
          cases y with
          | inl by_ =>
            have hne_x : bx ≠ s₂ := fun h => hno2 (Sum.inl bx) hx (congrArg Sum.inl h)
            have hne_y : by_ ≠ s₂ := fun h => hno2 (Sum.inl by_) hy (congrArg Sum.inl h)
            cases bx <;> cases by_ <;> cases s₂ <;> first | rfl | exact (hne_x rfl).elim | exact (hne_y rfl).elim
          | inr vy => exact (vy.2.2.2 hxy.symm).elim
        | inr vx =>
          cases y with
          | inl _ => exact (vx.2.2.2 hxy).elim
          | inr vy => exact congrArg Sum.inr (Subtype.ext hxy)
      have hndE_proj : ((projWalk l).map Prod.fst).Nodup := by
        have : (projWalk l).map Prod.fst = (l.map Prod.fst).map Subtype.val := by
          simp [projWalk, List.map_map, Function.comp_def]
        rw [this]; exact hndE.map Subtype.val_injective
      have hav_ab : ∀ x ∈ (projWalk l).map (stepSrc M.src M.tgt), x ≠ a ∧ x ≠ b := by
        intro x hx
        rw [hproj_mapSrc] at hx
        obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
        cases y with
        | inl _ => exact ⟨hua, hub⟩
        | inr v => exact ⟨v.2.1, v.2.2.1⟩
      refine ⟨⟨by simp [projWalk, hlne], hproj_walk hlw, hndV_proj, hndE_proj⟩, hav_ab, ?_⟩
      let st_first := l.head hlne
      let st_last := l.getLast hlne
      have hfirst_src : stepSrc cutSrc cutDst st_first = Sum.inl s₁ := by
        cases l with
        | nil => exact (hlne rfl).elim
        | cons s ws => exact hlw.1
      have hlast_dst : stepDst cutSrc cutDst st_last = Sum.inl s₂ := by
        have haux : ∀ {a' b' : CutV} (ll : List (OrdE × Bool)) (hll : ll ≠ []),
            IsSignedWalk cutSrc cutDst a' b' ll → stepDst cutSrc cutDst (ll.getLast hll) = b' := by
          intro a' b' ll
          induction ll generalizing a' with
          | nil => intro h; exact (h rfl).elim
          | cons s ws ihl =>
            intro _ hw'
            cases ws with
            | nil => exact hw'.2
            | cons s' ws' => exact ihl (List.cons_ne_nil _ _) hw'.2
        exact haux l hlne hlw
      obtain ⟨hd_out, hout_a, hout_b, hs_out⟩ := hstep_to_side st_first s₁ hfirst_src
      obtain ⟨hd_in, hin_a, hin_b, hs_in⟩ := hstep_dst_side st_last s₂ hlast_dst
      refine ⟨stepToDart M (st_first.1.1, st_first.2), M.α (stepToDart M (st_last.1.1, st_last.2)),
        hd_out, hd_in, hout_a, hout_b, hin_a, hin_b, hs_out, hs_in, ?_, ?_⟩
      · rw [dartToStep_stepToDart]
        exact List.mem_map.mpr ⟨st_first, List.head_mem hlne, rfl⟩
      · rw [M.α_invol, dartToStep_stepToDart]
        exact List.mem_map.mpr ⟨st_last, List.getLast_mem hlne, rfl⟩
    have hndV1 : (w₁.map (stepSrc cutSrc cutDst)).Nodup := by
      have := hsc'.2.2.1; rw [List.map_append] at this; exact (List.nodup_append.mp this).1
    have hndV2 : (w₂.map (stepSrc cutSrc cutDst)).Nodup := by
      have := hsc'.2.2.1; rw [List.map_append] at this; exact (List.nodup_append.mp this).2.1
    have hndE1 : (w₁.map Prod.fst).Nodup := by
      have := hsc'.2.2.2; rw [List.map_append] at this; exact (List.nodup_append.mp this).1
    have hndE2 : (w₂.map Prod.fst).Nodup := by
      have := hsc'.2.2.2; rw [List.map_append] at this; exact (List.nodup_append.mp this).2.1
    obtain ⟨hsc1, hav1, d1o, d1i, h1o, h1i, h1oa, h1ob, _, _, hs1o, hs1i, hm1o, hm1i⟩ :=
      hsc_sub w₁ false true hw₁_ne hw₁_walk hndV1 hndE1 hw₁_noR Bool.false_ne_true
    obtain ⟨hsc2, hav2, d2o, d2i, h2o, h2i, _, _, h2ia, h2ib, hs2o, hs2i, hm2o, hm2i⟩ :=
      hsc_sub w₂ true false hw₂_ne hw₂_walk hndV2 hndE2 hw₂_noL Bool.false_ne_true.symm
    have hp1o := hside_false d1o h1o h1oa h1ob hs1o
    have hp1i := hside_true d1i h1i hs1i
    have hp2o := hside_true d2o h2o hs2o
    have hp2i := hside_false d2i h2i h2ia h2ib hs2i
    obtain ⟨U₁, hK1, hU1_ab, _⟩ :=
      lone_shore_two_sides M hconn hP a b u d_a d_b hda_s hda_t hdb_t rb hrb
        (projWalk w₁) hsc1 hav1 (posU d1o h1o) (posU d1i h1i) d1o d1i
        (hposU_spec d1o h1o) (hposU_spec d1i h1i) hm1o hm1i
    obtain ⟨U₂, hK2, _, hU2_ab⟩ :=
      lone_shore_two_sides M hconn hP a b u d_a d_b hda_s hda_t hdb_t rb hrb
        (projWalk w₂) hsc2 hav2 (posU d2o h2o) (posU d2i h2i) d2o d2i
        (hposU_spec d2o h2o) (hposU_spec d2i h2i) hm2o hm2i
    obtain ⟨hU1_b, hU1_na⟩ := hU1_ab hp1o.1 hp1o.2 hp1i.1
    obtain ⟨hU2_a, hU2_nb⟩ := hU2_ab hp2o.1 hp2i.1 hp2i.2
    let Fa : Finset M.Face := Finset.univ.filter fun f => FaceIncident M.toCombMap a f
    let Fb : Finset M.Face := Finset.univ.filter fun f => FaceIncident M.toCombMap b f
    have hdisj_ab : Disjoint Fa Fb := Finset.disjoint_filter.mpr fun f _ hfa hfb =>
      hU1_na f hfa (hU1_b f hfb)
    have hdvd_zero : ∀ f : M.Face, 3 ∣ faceLoad M f → (faceLoad M f : ZMod 3) = 0 := by
      rintro f ⟨q, hq⟩; rw [hq]; push_cast; have h3 : (3 : ZMod 3) = 0 := rfl; rw [h3, zero_mul]
    have hsum_U1 : ∑ f ∈ U₁, (faceLoad M f : ZMod 3) = ∑ f ∈ Fb, (faceLoad M f : ZMod 3) := by
      have hsub : Fb ⊆ U₁ := fun f hf => hU1_b f (Finset.mem_filter.mp hf).2
      rw [← Finset.sum_subset hsub]
      intro f hfU hfnFb
      refine hdvd_zero f ?_
      by_contra hndvd
      rcases hdef f hndvd with hfa | hfb
      · exact hU1_na f hfa hfU
      · exact hfnFb (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfb⟩)
    have hsum_U2 : ∑ f ∈ U₂, (faceLoad M f : ZMod 3) = ∑ f ∈ Fa, (faceLoad M f : ZMod 3) := by
      have hsub : Fa ⊆ U₂ := fun f hf => hU2_a f (Finset.mem_filter.mp hf).2
      rw [← Finset.sum_subset hsub]
      intro f hfU hfnFa
      refine hdvd_zero f ?_
      by_contra hndvd
      rcases hdef f hndvd with hfa | hfb
      · exact hfnFa (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa⟩)
      · exact hU2_nb f hfb hfU
    have hsum_ab : ∑ f ∈ Fa ∪ Fb, (faceLoad M f : ZMod 3) = ∑ f : M.Face, (faceLoad M f : ZMod 3) := by
      refine Finset.sum_subset (Finset.subset_univ _) fun f _ hfn => hdvd_zero f ?_
      by_contra hndvd
      rcases hdef f hndvd with hfa | hfb
      · exact hfn (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfa⟩))
      · exact hfn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfb⟩))
    have htot0 : ∑ f : M.Face, (faceLoad M f : ZMod 3) = 0 := by
      have h1 : (∑ f : M.Face, (faceLoad M f : ZMod 3)) =
          ((∑ f : M.Face, faceLoad M f : ℕ) : ZMod 3) := by push_cast; rfl
      rw [h1, sum_faceLoad]; push_cast; have h3 : (3 : ZMod 3) = 0 := rfl; rw [h3, zero_mul]
    rw [walkK_append, Int.cast_add, ← hproj_walkK w₁, ← hproj_walkK w₂,
      hK1, hK2, hsum_U1, hsum_U2, add_comm, ← Finset.sum_union hdisj_ab, hsum_ab, htot0]
  · -- Case 1: at least one of `u_L`, `u_R` is avoided by `w_cut`.
    have hmiss : Sum.inl false ∉ w_cut.map (stepSrc cutSrc cutDst) ∨
        Sum.inl true ∉ w_cut.map (stepSrc cutSrc cutDst) := by tauto
    have hndV_proj : ((projWalk w_cut).map (stepSrc M.src M.tgt)).Nodup := by
      rw [hproj_mapSrc]
      refine hsc.2.2.1.map_on fun x hx y hy hxy => ?_
      cases x with
      | inl bx =>
        cases y with
        | inl by_ =>
          rcases hmiss with hmf | hmt
          · have hbx : bx = true := by cases bx; exact (hmf hx).elim; rfl
            have hby : by_ = true := by cases by_; exact (hmf hy).elim; rfl
            rw [hbx, hby]
          · have hbx : bx = false := by cases bx; rfl; exact (hmt hx).elim
            have hby : by_ = false := by cases by_; rfl; exact (hmt hy).elim
            rw [hbx, hby]
        | inr vy => exact (vy.2.2.2 hxy.symm).elim
      | inr vx =>
        cases y with
        | inl _ => exact (vx.2.2.2 hxy).elim
        | inr vy => exact congrArg Sum.inr (Subtype.ext hxy)
    have hndE_proj : ((projWalk w_cut).map Prod.fst).Nodup := by
      have : (projWalk w_cut).map Prod.fst = (w_cut.map Prod.fst).map Subtype.val := by
        simp [projWalk, List.map_map, Function.comp_def]
      rw [this]; exact hsc.2.2.2.map Subtype.val_injective
    have hsc_M : IsSimpleCircuit M.src M.tgt (projV x₀) (projWalk w_cut) :=
      ⟨by simp [projWalk, hsc.1], hproj_walk hsc.2.1, hndV_proj, hndE_proj⟩
    obtain ⟨U, _, _, hmf, hmt, _, hKz3, _, hfib⟩ :=
      exists_shore_of_simple_circuit M hconn hP hsc_M
    rw [hKz3]
    have ha_av : a ∉ (projWalk w_cut).map (stepSrc M.src M.tgt) := by
      rw [hproj_mapSrc]; intro hm
      obtain ⟨y, _, hy⟩ := List.mem_map.mp hm
      cases y with
      | inl _ => exact hua hy
      | inr v => exact v.2.1 hy
    have hb_av : b ∉ (projWalk w_cut).map (stepSrc M.src M.tgt) := by
      rw [hproj_mapSrc]; intro hm
      obtain ⟨y, _, hy⟩ := List.mem_map.mp hm
      cases y with
      | inl _ => exact hub hy
      | inr v => exact v.2.2.1 hy
    have havoid_side : ∀ (missed : Bool), Sum.inl missed ∉ w_cut.map (stepSrc cutSrc cutDst) →
        ∀ (x : D) (hx : M.vertOf x = u), sideOf x hx = missed →
          dartToStep M x ∉ projWalk w_cut ∧ dartToStep M (M.α x) ∉ projWalk w_cut := by
      intro missed hmissed x hx hsx
      constructor
      · intro hm
        obtain ⟨s, hs_in, hs_eq⟩ := List.mem_map.mp hm
        have hxe : stepToDart M (s.1.1, s.2) = x := by rw [hs_eq, stepToDart_dartToStep]
        have hsrc_s : stepSrc cutSrc cutDst s = Sum.inl missed := by
          cases s with | mk e b' =>
          cases b'
          · simp only [stepToDart, Bool.false_eq_true, ↓reduceIte] at hxe
            subst x
            simp only [stepSrc, Bool.false_eq_true, ↓reduceIte, cutSrc, cutVertOfDart, hx, ↓reduceDIte, hsx]
          · simp only [stepToDart, ↓reduceIte] at hxe
            subst x
            simp only [stepSrc, ↓reduceIte, cutDst, cutVertOfDart, hx, ↓reduceDIte, hsx]
        exact hmissed (List.mem_map.mpr ⟨s, hs_in, hsrc_s⟩)
      · intro hm
        obtain ⟨s, hs_in, hs_eq⟩ := List.mem_map.mp hm
        have hxe : M.α (stepToDart M (s.1.1, s.2)) = x := by
          rw [hs_eq, stepToDart_dartToStep, M.α_invol]
        have hdst_s : stepDst cutSrc cutDst s = Sum.inl missed := by
          cases s with | mk e b' =>
          cases b'
          · simp only [stepToDart, Bool.false_eq_true, ↓reduceIte] at hxe
            subst x
            simp only [stepDst, Bool.false_eq_true, ↓reduceIte, cutDst, cutVertOfDart, hx, ↓reduceDIte, hsx]
          · simp only [stepToDart, ↓reduceIte, M.α_invol] at hxe
            subst x
            simp only [stepDst, ↓reduceIte, cutSrc, cutVertOfDart, hx, ↓reduceDIte, hsx]
        have hm_dst := stepDst_mem_map_stepSrc_of_closed hsc.2.1 hs_in
        rw [hdst_s] at hm_dst
        exact hmissed hm_dst
    have hbridge : ∃ fa fb : M.Face,
        FaceIncident M.toCombMap a fa ∧ FaceIncident M.toCombMap b fb ∧ (fa ∈ U ↔ fb ∈ U) := by
      rcases hmiss with hmissL | hmissR
      · have hstep := sigma_pow_alpha_face_mem_invariant M hmf hmt d_a hrb_pos
          (fun t h1 h2 => by
            have hvt := hpow_vert t
            have hpos_t : posU ((M.σ ^ t) d_a) hvt = ⟨t, by omega⟩ :=
              hposU_eq _ hvt ⟨t, by omega⟩ rfl
            have hst : sideOf ((M.σ ^ t) d_a) hvt = false := by
              simp only [sideOf, hpos_t, decide_eq_false_iff_not]; omega
            exact havoid_side false hmissL _ hvt hst)
        rw [hrb] at hstep
        exact ⟨M.faceOf d_a, M.faceOf (M.α d_b),
          hda_t ▸ faceIncident_of_alpha_dart M.toCombMap d_a,
          hdb_t ▸ faceIncident_of_dart M.toCombMap (M.α d_b), hstep.symm⟩
      · have hstep := sigma_pow_alpha_face_mem_invariant M hmf hmt d_b (by omega : 1 ≤ N - rb.1)
          (fun t h1 h2 => by
            have heq : (M.σ ^ t) d_b = (M.σ ^ (rb.1 + t)) d_a := by
              rw [← hrb, ← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm]
            rw [heq]
            have hvt := hpow_vert (rb.1 + t)
            have hpos_t : posU ((M.σ ^ (rb.1 + t)) d_a) hvt = ⟨rb.1 + t, by omega⟩ :=
              hposU_eq _ hvt ⟨rb.1 + t, by omega⟩ rfl
            have hst : sideOf ((M.σ ^ (rb.1 + t)) d_a) hvt = true := by
              simp only [sideOf, hpos_t, decide_eq_true_eq]; omega
            exact havoid_side true hmissR _ hvt hst)
        have hend : (M.σ ^ (N - rb.1)) d_b = d_a := by
          rw [← hrb, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt rb.2), horb.2.1]
        rw [hend] at hstep
        exact ⟨M.faceOf (M.α d_a), M.faceOf d_b,
          hda_t ▸ faceIncident_of_dart M.toCombMap (M.α d_a),
          hdb_t ▸ faceIncident_of_alpha_dart M.toCombMap d_b, hstep⟩
    obtain ⟨fa, fb, hfa, hfb, hfab⟩ := hbridge
    refine zmod3_sum_zero_of_poles_same_side M a b hdef U fun f₁ f₂ h1 h2 => ?_
    have heq1 : f₁ ∈ U ↔ fa ∈ U := by
      rcases h1 with h1a | h1b
      · exact hfib a ha_av f₁ fa h1a hfa
      · exact (hfib b hb_av f₁ fb h1b hfb).trans hfab.symm
    have heq2 : f₂ ∈ U ↔ fa ∈ U := by
      rcases h2 with h2a | h2b
      · exact hfib a ha_av f₂ fa h2a hfa
      · exact (hfib b hb_av f₂ fb h2b hfb).trans hfab.symm
    exact heq1.trans heq2.symm

/-- **Close Poles Case B (`planar_lone_common_neighbor_two_dicoloring`):**
When `a ≠ b` share a UNIQUE common neighbor `u`, split `u` into two boundary copies `u_L, u_R`
according to the two open `M.σ`-intervals between the darts `d_a : u → a` and `d_b : u → b`.
Every simple circuit in this slit graph has zero `ZMod 3` period, yielding a `ZMod 3` potential on
the slit graph. Choosing a blue label avoiding `pot u_L` and `pot u_R` makes both poles blue, `u`
red, and both color classes acyclic. -/
theorem planar_lone_common_neighbor_two_dicoloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (a b u : M.Vertex) (hab : a ≠ b)
    (d_a d_b : D)
    (hda_s : M.vertOf d_a = u) (hda_t : M.vertOf (M.α d_a) = a)
    (hdb_s : M.vertOf d_b = u) (hdb_t : M.vertOf (M.α d_b) = b)
    (hu_uniq : ∀ v : M.Vertex,
      (∃ d₁ : D, M.vertOf d₁ = a ∧ M.vertOf (M.α d₁) = v) →
      (∃ d₂ : D, M.vertOf d₂ = b ∧ M.vertOf (M.α d₂) = v) → v = u)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      FaceIncident M.toCombMap a f ∨ FaceIncident M.toCombMap b f) :
    ∃ col : M.Vertex → Fin 2,
      (M.toDigraph hS).IsAcyclicColoring 2 col ∧ col a = 1 ∧ col b = 1 := by
  have hua : u ≠ a := fun h => hS.1 d_a (hda_s.trans (h.trans hda_t.symm))
  have hub : u ≠ b := fun h => hS.1 d_b (hdb_s.trans (h.trans hdb_t.symm))
  let N := orbitSize M.σ (orbitOf M.σ d_a)
  have horb := orbitPowBijection M.σ d_a
  obtain ⟨rb, hrb⟩ := (horb.2.2 d_b).mp (hdb_s.trans hda_s.symm)
  have hpos_ex : ∀ d : D, M.vertOf d = u → ∃ i : Fin N, (M.σ ^ i.1) d_a = d := fun d hd =>
    (horb.2.2 d).mp (hd.trans hda_s.symm)
  let posU : ∀ d : D, M.vertOf d = u → Fin N := fun d hd => (hpos_ex d hd).choose
  have hposU_spec : ∀ (d : D) (hd : M.vertOf d = u), (M.σ ^ (posU d hd).1) d_a = d :=
    fun d hd => (hpos_ex d hd).choose_spec
  have hposU_eq : ∀ (d : D) (hd : M.vertOf d = u) (i : Fin N),
      (M.σ ^ i.1) d_a = d → posU d hd = i := fun d hd i hi =>
    horb.1 ((hposU_spec d hd).trans hi.symm)
  let sideOf : ∀ d : D, M.vertOf d = u → Bool := fun d hd => decide (rb.1 < (posU d hd).1)
  let CutV := Bool ⊕ {v : M.Vertex // v ≠ a ∧ v ≠ b ∧ v ≠ u}
  let OrdE := {e : M.FwdDarts // M.src e ≠ a ∧ M.src e ≠ b ∧ M.tgt e ≠ a ∧ M.tgt e ≠ b}
  let cutVertOfDart : ∀ (d : D), M.vertOf d ≠ a → M.vertOf d ≠ b → CutV := fun d ha hb =>
    if hu : M.vertOf d = u then Sum.inl (sideOf d hu)
    else Sum.inr ⟨M.vertOf d, ha, hb, hu⟩
  let cutSrc : OrdE → CutV := fun e => cutVertOfDart e.1.1 e.2.1 e.2.2.1
  let cutDst : OrdE → CutV := fun e => cutVertOfDart (M.α e.1.1) e.2.2.2.1 e.2.2.2.2
  let projV : CutV → M.Vertex := fun x => match x with
    | Sum.inl _ => u
    | Sum.inr v => v.1
  have hproj_dart : ∀ (d : D) (ha : M.vertOf d ≠ a) (hb : M.vertOf d ≠ b),
      projV (cutVertOfDart d ha hb) = M.vertOf d := by
    intro d ha hb; dsimp only [cutVertOfDart, projV]; split_ifs with hu
    · exact hu.symm
    · rfl
  have hproj_src : ∀ e : OrdE, projV (cutSrc e) = M.src e.1 := fun e =>
    hproj_dart e.1.1 e.2.1 e.2.2.1
  have hproj_dst : ∀ e : OrdE, projV (cutDst e) = M.tgt e.1 := fun e =>
    hproj_dart (M.α e.1.1) e.2.2.2.1 e.2.2.2.2
  have hzero_cut := lone_cut_zero_zmod3 M hconn hP hS a b u hab d_a d_b
    hda_s hda_t hdb_s hdb_t hdef rb hrb posU hposU_spec hposU_eq
  obtain ⟨pot, hpot⟩ := exists_zmod3_potential_of_zero_circuits (src := cutSrc) (dst := cutDst)
    (∅ : Set CutV) hzero_cut
  obtain ⟨ℓ, hℓL, hℓR⟩ := exists_zmod3_avoiding_two (pot (Sum.inl false)) (pot (Sum.inl true))
  let colB : M.Vertex → Bool := fun v =>
    if hv : v = a ∨ v = b then true
    else if hu : v = u then false
    else decide (pot (Sum.inr ⟨v, fun h => hv (Or.inl h), fun h => hv (Or.inr h), hu⟩) = ℓ)
  have hcol_a : colB a = true := by simp [colB]
  have hcol_b : colB b = true := by simp [colB]
  have hcol_u : colB u = false := by simp [colB, hua, hub]
  have hpot_ne_of_red : ∀ (x : CutV), colB (projV x) = false → pot x ≠ ℓ := by
    intro x hred
    cases x with
    | inl side => cases side; exact hℓL.symm; exact hℓR.symm
    | inr v =>
      have h1 : colB v.1 = false := hred
      simp only [colB, v.2.1, v.2.2.1, v.2.2.2, or_self, ↓reduceDIte, decide_eq_false_iff_not] at h1
      exact h1
  refine ⟨fun v => if colB v then 1 else 0,
    isAcyclicColoring_two_of_no_mono_dirCycle M hS colB ?_,
    by simp [hcol_a], by simp [hcol_b]⟩
  intro bcol cyc hcyc hall
  obtain ⟨v₀, w, hsc, hfwd, hmap⟩ := isDirCycle_to_simpleCircuit hcyc
  have hlen3 := simpleForwardCircuit_length_ge_three M hS hsc hfwd
  have hpos : 0 < w.length := by omega
  have hcol_k : ∀ k : Fin w.length, colB (stepSrc M.src M.tgt (w.get k)) = bcol := fun k =>
    hall _ (hmap ▸ List.mem_map.mpr ⟨w.get k, List.get_mem _ _, rfl⟩)
  cases bcol
  · -- Red (`false`): every vertex avoids `{a, b}` and since `w.length ≥ 3`, some vertex `v ≠ u` lies on `w`!
    have hex_ne_u : ∃ k : Fin w.length, stepSrc M.src M.tgt (w.get k) ≠ u := by
      by_contra hnot; push Not at hnot
      have hsub : (w.map (stepSrc M.src M.tgt)).toFinset ⊆ ({u} : Finset M.Vertex) := by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hs
        exact Finset.mem_singleton.mpr (hnot k)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hsc.2.2.1, List.length_map, Finset.card_singleton] at hcard
      omega
    obtain ⟨k, hku⟩ := hex_ne_u
    have hps := simpleForwardCircuit_pred_succ M hS hsc hfwd k
    set k_prev : Fin w.length := ⟨(k.1 + w.length - 1) % w.length, Nat.mod_lt _ hpos⟩
    set k_next : Fin w.length := ⟨(k.1 + 1) % w.length, Nat.mod_lt _ hpos⟩
    have hne_ab : ∀ j : Fin w.length,
        stepSrc M.src M.tgt (w.get j) ≠ a ∧ stepSrc M.src M.tgt (w.get j) ≠ b := fun j => by
      have hc := hcol_k j
      exact ⟨fun h => by rw [h, hcol_a] at hc; exact Bool.noConfusion hc,
        fun h => by rw [h, hcol_b] at hc; exact Bool.noConfusion hc⟩
    let e_in : OrdE := ⟨(w.get k_prev).1,
      by rw [hps.2.2.1]; exact (hne_ab k_prev).1,
      by rw [hps.2.2.1]; exact (hne_ab k_prev).2,
      by rw [hps.1]; exact (hne_ab k).1,
      by rw [hps.1]; exact (hne_ab k).2⟩
    let e_out : OrdE := ⟨(w.get k).1,
      by rw [hps.2.1]; exact (hne_ab k).1,
      by rw [hps.2.1]; exact (hne_ab k).2,
      by rw [hps.2.2.2.1]; exact (hne_ab k_next).1,
      by rw [hps.2.2.2.1]; exact (hne_ab k_next).2⟩
    have hmid_eq : cutDst e_in = cutSrc e_out := by
      dsimp only [cutDst, cutSrc, cutVertOfDart, e_in, e_out]
      have h1 : M.vertOf (M.α (w.get k_prev).1.1) ≠ u := by
        change M.tgt (w.get k_prev).1 ≠ u; rw [hps.1]; exact hku
      have h2 : M.vertOf (w.get k).1.1 ≠ u := by
        change M.src (w.get k).1 ≠ u; rw [hps.2.1]; exact hku
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg Sum.inr (Subtype.ext (hps.1.trans hps.2.1.symm))
    have h1 := hpot e_in (Set.notMem_empty _) (Set.notMem_empty _)
    have h2 := hpot e_out (Set.notMem_empty _) (Set.notMem_empty _)
    rw [← hmid_eq] at h2
    have hred1 : pot (cutSrc e_in) ≠ ℓ := hpot_ne_of_red _ (by rw [hproj_src, hps.2.2.1]; exact hcol_k k_prev)
    have hred2 : pot (cutDst e_in) ≠ ℓ := hpot_ne_of_red _ (by rw [hproj_dst, hps.1]; exact hcol_k k)
    have hred3 : pot (cutDst e_out) ≠ ℓ := hpot_ne_of_red _ (by rw [hproj_dst, hps.2.2.2.1]; exact hcol_k k_next)
    have hp2 : pot (cutDst e_in) = pot (cutSrc e_in) + 1 := by rw [← h1]; ring
    have hp3 : pot (cutDst e_out) = pot (cutSrc e_in) + 1 + 1 := by rw [← hp2, ← h2]; ring
    rcases zmod3_consecutive_hits (pot (cutSrc e_in)) ℓ with h | h | h
    · exact hred1 h
    · exact hred2 (hp2.trans h)
    · exact hred3 (hp3.trans h)
  · -- Blue (`true`): `u` is red, no edge between interior blue vertices, and every
    -- interior vertex has at most one neighbor in `{a, b}` (since `u` is the unique common neighbor!).
    have hex_ord : ∃ k : Fin w.length,
        stepSrc M.src M.tgt (w.get k) ≠ a ∧ stepSrc M.src M.tgt (w.get k) ≠ b := by
      by_contra hnot; push Not at hnot
      have hsub : (w.map (stepSrc M.src M.tgt)).toFinset ⊆ ({a, b} : Finset M.Vertex) := by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp hs
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_cases hka : stepSrc M.src M.tgt (w.get k) = a
        · exact Or.inl hka
        · exact Or.inr (hnot k hka)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hsc.2.2.1, List.length_map] at hcard
      have hle2 : ({a, b} : Finset M.Vertex).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨k, hka, hkb⟩ := hex_ord
    have hps := simpleForwardCircuit_pred_succ M hS hsc hfwd k
    set v := stepSrc M.src M.tgt (w.get k)
    set k_prev : Fin w.length := ⟨(k.1 + w.length - 1) % w.length, Nat.mod_lt _ hpos⟩
    set k_next : Fin w.length := ⟨(k.1 + 1) % w.length, Nat.mod_lt _ hpos⟩
    have hku : v ≠ u := fun h => by have hc : colB v = true := hcol_k k; rw [h, hcol_u] at hc; exact Bool.noConfusion hc
    have hpv_eq : pot (Sum.inr ⟨v, hka, hkb, hku⟩) = ℓ := by
      have hc : colB v = true := hcol_k k
      simp only [colB, hka, hkb, hku, or_self, ↓reduceDIte, decide_eq_true_eq] at hc
      exact hc
    have hp_pole : stepSrc M.src M.tgt (w.get k_prev) = a ∨ stepSrc M.src M.tgt (w.get k_prev) = b := by
      by_contra hnp; push Not at hnp
      have hpu : stepSrc M.src M.tgt (w.get k_prev) ≠ u := fun h => by
        have hc := hcol_k k_prev; rw [h, hcol_u] at hc; exact Bool.noConfusion hc
      have hpp : pot (Sum.inr ⟨stepSrc M.src M.tgt (w.get k_prev), hnp.1, hnp.2, hpu⟩) = ℓ := by
        have hc := hcol_k k_prev
        simp only [colB, hnp.1, hnp.2, hpu, or_self, ↓reduceDIte, decide_eq_true_eq] at hc
        exact hc
      let e_in : OrdE := ⟨(w.get k_prev).1,
        by rw [hps.2.2.1]; exact hnp.1, by rw [hps.2.2.1]; exact hnp.2,
        by rw [hps.1]; exact hka, by rw [hps.1]; exact hkb⟩
      have he := hpot e_in (Set.notMem_empty _) (Set.notMem_empty _)
      have hs_eq : cutSrc e_in = Sum.inr ⟨stepSrc M.src M.tgt (w.get k_prev), hnp.1, hnp.2, hpu⟩ := by
        dsimp only [cutSrc, cutVertOfDart, e_in]
        have h1 : M.vertOf (w.get k_prev).1.1 ≠ u := by change M.src _ ≠ u; rw [hps.2.2.1]; exact hpu
        simp only [h1, ↓reduceDIte]; exact congrArg Sum.inr (Subtype.ext hps.2.2.1)
      have ht_eq : cutDst e_in = Sum.inr ⟨v, hka, hkb, hku⟩ := by
        dsimp only [cutDst, cutVertOfDart, e_in]
        have h1 : M.vertOf (M.α (w.get k_prev).1.1) ≠ u := by change M.tgt _ ≠ u; rw [hps.1]; exact hku
        simp only [h1, ↓reduceDIte]; exact congrArg Sum.inr (Subtype.ext hps.1)
      rw [hs_eq, ht_eq, hpv_eq, hpp, sub_self] at he
      exact zmod3_zero_ne_one he
    have hn_pole : stepSrc M.src M.tgt (w.get k_next) = a ∨ stepSrc M.src M.tgt (w.get k_next) = b := by
      by_contra hnp; push Not at hnp
      have hnu : stepSrc M.src M.tgt (w.get k_next) ≠ u := fun h => by
        have hc := hcol_k k_next; rw [h, hcol_u] at hc; exact Bool.noConfusion hc
      have hpn : pot (Sum.inr ⟨stepSrc M.src M.tgt (w.get k_next), hnp.1, hnp.2, hnu⟩) = ℓ := by
        have hc := hcol_k k_next
        simp only [colB, hnp.1, hnp.2, hnu, or_self, ↓reduceDIte, decide_eq_true_eq] at hc
        exact hc
      let e_out : OrdE := ⟨(w.get k).1,
        by rw [hps.2.1]; exact hka, by rw [hps.2.1]; exact hkb,
        by rw [hps.2.2.2.1]; exact hnp.1, by rw [hps.2.2.2.1]; exact hnp.2⟩
      have he := hpot e_out (Set.notMem_empty _) (Set.notMem_empty _)
      have hs_eq : cutSrc e_out = Sum.inr ⟨v, hka, hkb, hku⟩ := by
        dsimp only [cutSrc, cutVertOfDart, e_out]
        have h1 : M.vertOf (w.get k).1.1 ≠ u := by change M.src _ ≠ u; rw [hps.2.1]; exact hku
        simp only [h1, ↓reduceDIte]; exact congrArg Sum.inr (Subtype.ext hps.2.1)
      have ht_eq : cutDst e_out = Sum.inr ⟨stepSrc M.src M.tgt (w.get k_next), hnp.1, hnp.2, hnu⟩ := by
        dsimp only [cutDst, cutVertOfDart, e_out]
        have h1 : M.vertOf (M.α (w.get k).1.1) ≠ u := by change M.tgt _ ≠ u; rw [hps.2.2.2.1]; exact hnu
        simp only [h1, ↓reduceDIte]; exact congrArg Sum.inr (Subtype.ext hps.2.2.2.1)
      rw [hs_eq, ht_eq, hpv_eq, hpn, sub_self] at he
      exact zmod3_zero_ne_one he
    have hne_pn : stepSrc M.src M.tgt (w.get k_prev) ≠ stepSrc M.src M.tgt (w.get k_next) := by
      rw [← hps.2.2.1, ← hps.2.2.2.1]; exact hps.2.2.2.2.1
    rcases hp_pole with hpa | hpb <;> rcases hn_pole with hna | hnb
    · exact hne_pn (hpa.trans hna.symm)
    · exact hku (hu_uniq v
        ⟨(w.get k_prev).1.1, hps.2.2.1.trans hpa, hps.1⟩
        ⟨M.α (w.get k).1.1, hps.2.2.2.1.trans hnb, by rw [M.α_invol]; exact hps.2.1⟩)
    · exact hku (hu_uniq v
        ⟨M.α (w.get k).1.1, hps.2.2.2.1.trans hna, by rw [M.α_invol]; exact hps.2.1⟩
        ⟨(w.get k_prev).1.1, hps.2.2.1.trans hpb, hps.1⟩)
    · exact hne_pn (hpb.trans hnb.symm)

end LoneCommonNeighbor

/-! ## Section 4: General Multi-Pillar Sector Decomposition (`k ≥ 2`) & Close-Poles Theorem -/

section MultiPillarSectors

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- Helper: cyclic successor in `Fin k` (for `0 < k`). -/
def finSucc {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.1 + 1) % k, Nat.mod_lt _ hk⟩

/-- Helper: cyclic predecessor in `Fin k` (for `0 < k`). -/
def finPred {k : ℕ} (hk : 0 < k) (i : Fin k) : Fin k :=
  ⟨(i.1 + k - 1) % k, Nat.mod_lt _ hk⟩

lemma finSucc_finPred {k : ℕ} (hk : 0 < k) (i : Fin k) :
    finSucc hk (finPred hk i) = i := by
  apply Fin.ext; dsimp only [finSucc, finPred]
  rw [Nat.mod_add_mod, show i.1 + k - 1 + 1 = i.1 + k by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt i.2]

lemma finPred_finSucc {k : ℕ} (hk : 0 < k) (i : Fin k) :
    finPred hk (finSucc hk i) = i := by
  apply Fin.ext; dsimp only [finSucc, finPred]
  have hi := i.2
  by_cases hlt : i.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hlt, show i.1 + 1 + k - 1 = i.1 + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  · rw [show i.1 + 1 = k by omega, Nat.mod_self, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega : k - 1 < k)]; omega

lemma finSucc_ne_self {k : ℕ} (hk2 : 2 ≤ k) (i : Fin k) :
    finSucc (by omega : 0 < k) i ≠ i := by
  intro h
  have hv : (i.1 + 1) % k = i.1 := congrArg Fin.val h
  by_cases hlt : i.1 + 1 < k
  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
  · rw [show i.1 + 1 = k by omega, Nat.mod_self] at hv; omega

lemma finPred_ne_self {k : ℕ} (hk2 : 2 ≤ k) (i : Fin k) :
    finPred (by omega : 0 < k) i ≠ i := fun h =>
  finSucc_ne_self hk2 (finPred (by omega) i) (by rw [finSucc_finPred]; exact h.symm)

/-- Internal bundle of the multi-pillar sector decomposition (`k ≥ 2` pillars around `a, b`). -/
private structure MultiPillarData (M : OrientedCombMap D) (a b : M.Vertex) (U : Finset M.Vertex) where
  k : ℕ
  hk2 : 2 ≤ k
  hkpos : 0 < k
  p : Fin k → D
  hp_a : ∀ i : Fin k, M.vertOf (p i) = a
  hp_tgt : ∀ i : Fin k, M.vertOf (M.α (p i)) = b ∨ M.vertOf (M.α (p i)) ∈ U
  hp_inj : Function.Injective p
  hp_surj : ∀ d : D, M.vertOf d = a → (M.vertOf (M.α d) = b ∨ M.vertOf (M.α d) ∈ U) →
    ∃ i : Fin k, p i = d
  hvp_inj : Function.Injective (fun i : Fin k => M.vertOf (M.α (p i)))
  qMid : ∀ i : Fin k, M.vertOf (M.α (p i)) ≠ b → D
  hqMid_s : ∀ (i : Fin k) (hnb : M.vertOf (M.α (p i)) ≠ b), M.vertOf (qMid i hnb) = M.vertOf (M.α (p i))
  hqMid_t : ∀ (i : Fin k) (hnb : M.vertOf (M.α (p i)) ≠ b), M.vertOf (M.α (qMid i hnb)) = b
  DP : Finset D
  hmem_DP_iff : ∀ d : D, d ∈ DP ↔
    (M.vertOf d = a ∧ (M.vertOf (M.α d) = b ∨ M.vertOf (M.α d) ∈ U)) ∨
    (M.vertOf (M.α d) = a ∧ (M.vertOf d = b ∨ M.vertOf d ∈ U)) ∨
    (M.vertOf d = b ∧ M.vertOf (M.α d) ∈ U) ∨
    (M.vertOf (M.α d) = b ∧ M.vertOf d ∈ U)
  faceSec : M.Face → Fin k
  hnonPillar_sec : ∀ d : D, d ∉ DP → faceSec (M.faceOf d) = faceSec (M.faceOf (M.α d))
  hint_same_sec : ∀ v : M.Vertex, v ≠ a → v ≠ b → v ∉ U →
    ∀ d₁ d₂ : D, M.vertOf d₁ = v → M.vertOf d₂ = v →
      faceSec (M.faceOf d₁) = faceSec (M.faceOf d₂)
  hcommon_sec : ∀ (m : Fin k) (hnb : M.vertOf (M.α (p m)) ≠ b)
    (rm : Fin (orbitSize M.σ (orbitOf M.σ (M.α (p m))))),
    (M.σ ^ rm.1) (M.α (p m)) = qMid m hnb →
    (∀ t : ℕ, 1 ≤ t → t < rm.1 →
      (M.σ ^ t) (M.α (p m)) ∉ DP ∧ faceSec (M.faceOf ((M.σ ^ t) (M.α (p m)))) = finPred hkpos m) ∧
    (∀ t : ℕ, rm.1 < t → t < orbitSize M.σ (orbitOf M.σ (M.α (p m))) →
      (M.σ ^ t) (M.α (p m)) ∉ DP ∧ faceSec (M.faceOf ((M.σ ^ t) (M.α (p m)))) = m) ∧
    (∀ d : D, M.vertOf d = M.vertOf (M.α (p m)) → d ∉ DP →
      faceSec (M.faceOf d) = finPred hkpos m ∨ faceSec (M.faceOf d) = m)

/-- Stage 1 of Section 4: build the exact face-sector partition `faceSec : M.Face → Fin k` from the
cyclic `M.σ`-ordering of the `k ≥ 2` pillars around `a`. -/
private lemma exists_multi_pillar_data (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (a b : M.Vertex) (hab : a ≠ b)
    (U : Finset M.Vertex)
    (hU_def : ∀ v : M.Vertex, v ∈ U ↔
      (∃ d₁ : D, M.vertOf d₁ = a ∧ M.vertOf (M.α d₁) = v) ∧
      (∃ d₂ : D, M.vertOf d₂ = b ∧ M.vertOf (M.α d₂) = v))
    (hpillar_ge2 : 2 ≤ (Finset.univ.filter fun d : D =>
      M.vertOf d = a ∧ (M.vertOf (M.α d) = b ∨ M.vertOf (M.α d) ∈ U)).card) :
    Nonempty (MultiPillarData M a b U) := by
  have ha_notU : a ∉ U := fun h => by
    obtain ⟨⟨d₁, h1, h2⟩, _⟩ := (hU_def a).mp h
    exact hS.1 d₁ (h1.trans h2.symm)
  have hb_notU : b ∉ U := fun h => by
    obtain ⟨_, ⟨d₂, h1, h2⟩⟩ := (hU_def b).mp h
    exact hS.1 d₂ (h1.trans h2.symm)
  let Pa : Finset D := Finset.univ.filter fun d : D =>
    M.vertOf d = a ∧ (M.vertOf (M.α d) = b ∨ M.vertOf (M.α d) ∈ U)
  set k := Pa.card
  have hk2 : 2 ≤ k := hpillar_ge2
  have hkpos : 0 < k := by omega
  obtain ⟨d₀, hd₀_Pa⟩ := Finset.card_pos.mp hkpos
  have hd₀_a : M.vertOf d₀ = a := (Finset.mem_filter.mp hd₀_Pa).2.1
  let Na := orbitSize M.σ (orbitOf M.σ d₀)
  have horb_a := orbitPowBijection M.σ d₀
  have hNa_pos : 0 < Na := orbitSize_pos M.σ (orbitOf M.σ d₀)
  let posSet : Finset ℕ := (Finset.range Na).filter fun t => (M.σ ^ t) d₀ ∈ Pa
  have hposSet_card : posSet.card = k := by
    refine Finset.card_bij (fun t _ => (M.σ ^ t) d₀)
      (fun t ht => (Finset.mem_filter.mp ht).2)
      (fun t₁ ht₁ t₂ ht₂ heq => by
        have h1 := List.mem_range.mp (by simpa using (Finset.mem_filter.mp ht₁).1)
        have h2 := List.mem_range.mp (by simpa using (Finset.mem_filter.mp ht₂).1)
        exact congrArg Fin.val (horb_a.1 (a₁ := ⟨t₁, h1⟩) (a₂ := ⟨t₂, h2⟩) heq))
      (fun d hd => by
        have hda : M.vertOf d = a := (Finset.mem_filter.mp hd).2.1
        obtain ⟨i, hi⟩ := (horb_a.2.2 d).mp (hda.trans hd₀_a.symm)
        exact ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr i.2, hi.symm ▸ hd⟩, hi⟩)
  let idxEmb : Fin k ↪o ℕ := posSet.orderEmbOfFin hposSet_card
  let idx : Fin k → ℕ := fun i => idxEmb i
  have hidx_mem : ∀ i : Fin k, idx i ∈ posSet := fun i =>
    Finset.orderEmbOfFin_mem posSet hposSet_card i
  have hidx_lt_Na : ∀ i : Fin k, idx i < Na := fun i =>
    Finset.mem_range.mp (Finset.mem_filter.mp (hidx_mem i)).1
  have hidx_strict : StrictMono idx := idxEmb.strictMono
  have hidx0 : idx ⟨0, hkpos⟩ = 0 := by
    have h0mem : 0 ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hNa_pos, by simpa using hd₀_Pa⟩
    have h0r : 0 ∈ Set.range idxEmb := by
      rw [Finset.range_orderEmbOfFin posSet hposSet_card]; exact h0mem
    obtain ⟨j, hj⟩ := h0r
    have hle : idx ⟨0, hkpos⟩ ≤ 0 := (idxEmb.monotone (show (⟨0, hkpos⟩ : Fin k) ≤ j from Nat.zero_le j.1)).trans (le_of_eq hj)
    omega
  let p : Fin k → D := fun i => (M.σ ^ (idx i)) d₀
  have hp_Pa : ∀ i : Fin k, p i ∈ Pa := fun i => (Finset.mem_filter.mp (hidx_mem i)).2
  have hp_a : ∀ i : Fin k, M.vertOf (p i) = a := fun i => (Finset.mem_filter.mp (hp_Pa i)).2.1
  have hp_tgt : ∀ i : Fin k, M.vertOf (M.α (p i)) = b ∨ M.vertOf (M.α (p i)) ∈ U := fun i =>
    (Finset.mem_filter.mp (hp_Pa i)).2.2
  have hp_inj : Function.Injective p := fun i j hij =>
    hidx_strict.injective (congrArg Fin.val (horb_a.1 (a₁ := ⟨idx i, hidx_lt_Na i⟩)
      (a₂ := ⟨idx j, hidx_lt_Na j⟩) hij))
  have hp_surj_Pa : ∀ d ∈ Pa, ∃ i : Fin k, p i = d := by
    intro d hd
    have hda : M.vertOf d = a := (Finset.mem_filter.mp hd).2.1
    obtain ⟨j, hj⟩ := (horb_a.2.2 d).mp (hda.trans hd₀_a.symm)
    have hjm : j.1 ∈ posSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.2, hj.symm ▸ hd⟩
    have hjr : j.1 ∈ Set.range idxEmb := by
      rw [Finset.range_orderEmbOfFin posSet hposSet_card]; exact hjm
    obtain ⟨i, hi⟩ := hjr
    exact ⟨i, by dsimp only [p, idx]; rw [hi, hj]⟩
  let vp : Fin k → M.Vertex := fun i => M.vertOf (M.α (p i))
  have hvp_inj : Function.Injective vp := fun i j hij =>
    hp_inj (hS.2 (p i) (p j) ((hp_a i).trans (hp_a j).symm) hij)
  have hq_ex : ∀ i : Fin k, vp i ≠ b → ∃ d : D, M.vertOf d = vp i ∧ M.vertOf (M.α d) = b := by
    intro i hnb
    have hU_i : vp i ∈ U := (hp_tgt i).resolve_left hnb
    obtain ⟨_, ⟨d₂, hdb, hdv⟩⟩ := (hU_def (vp i)).mp hU_i
    exact ⟨M.α d₂, hdv, by rw [M.α_invol]; exact hdb⟩
  let qMid : ∀ i : Fin k, vp i ≠ b → D := fun i hnb => (hq_ex i hnb).choose
  have hqMid_s : ∀ (i : Fin k) (hnb : vp i ≠ b), M.vertOf (qMid i hnb) = vp i :=
    fun i hnb => (hq_ex i hnb).choose_spec.1
  have hqMid_t : ∀ (i : Fin k) (hnb : vp i ≠ b), M.vertOf (M.α (qMid i hnb)) = b :=
    fun i hnb => (hq_ex i hnb).choose_spec.2
  let pillarWalk : Fin k → List (M.FwdDarts × Bool) := fun i =>
    if h : vp i = b then [dartToStep M (p i)]
    else [dartToStep M (p i), dartToStep M (qMid i h)]
  have hpw_walk : ∀ i : Fin k, IsSignedWalk M.src M.tgt a b (pillarWalk i) := by
    intro i; dsimp only [pillarWalk]; split_ifs with h
    · exact ⟨(stepSrc_dartToStep M (p i)).trans (hp_a i), (stepDst_dartToStep M (p i)).trans h⟩
    · exact ⟨(stepSrc_dartToStep M (p i)).trans (hp_a i),
        (stepSrc_dartToStep M (qMid i h)).trans ((hqMid_s i h).trans (stepDst_dartToStep M (p i)).symm),
        (stepDst_dartToStep M (qMid i h)).trans (hqMid_t i h)⟩
  have hpw_mem : ∀ (i : Fin k) (d : D),
      dartToStep M d ∈ pillarWalk i ↔
        d = p i ∨ (∃ h : vp i ≠ b, d = qMid i h) := by
    intro i d; dsimp only [pillarWalk]; split_ifs with h
    · simp only [List.mem_singleton, h, ne_eq, not_true_eq_false, IsEmpty.exists_iff, or_false]
      exact ⟨fun h1 => dartToStep_injective M h1, fun h1 => h1 ▸ rfl⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      exact ⟨fun h1 => h1.elim (fun h2 => Or.inl (dartToStep_injective M h2))
          (fun h2 => Or.inr ⟨h, dartToStep_injective M h2⟩),
        fun h1 => h1.elim (fun heq => Or.inl (heq ▸ rfl)) (fun ⟨_, heq⟩ => Or.inr (heq ▸ rfl))⟩
  let DP : Finset D := Finset.univ.filter fun d : D =>
    ∃ i : Fin k, dartToStep M d ∈ pillarWalk i ∨ dartToStep M (M.α d) ∈ pillarWalk i
  have hmem_DP_iff : ∀ d : D, d ∈ DP ↔
      (M.vertOf d = a ∧ (M.vertOf (M.α d) = b ∨ M.vertOf (M.α d) ∈ U)) ∨
      (M.vertOf (M.α d) = a ∧ (M.vertOf d = b ∨ M.vertOf d ∈ U)) ∨
      (M.vertOf d = b ∧ M.vertOf (M.α d) ∈ U) ∨
      (M.vertOf (M.α d) = b ∧ M.vertOf d ∈ U) := by
    intro d
    simp only [DP, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, h1 | h2⟩
      · rcases (hpw_mem i d).mp h1 with rfl | ⟨hnb, rfl⟩
        · exact Or.inl ⟨hp_a i, hp_tgt i⟩
        · exact Or.inr (Or.inr (Or.inr ⟨hqMid_t i hnb, (hqMid_s i hnb).symm ▸ (hp_tgt i).resolve_left hnb⟩))
      · rcases (hpw_mem i (M.α d)).mp h2 with heq | ⟨hnb, heq⟩
        · have hd_eq : d = M.α (p i) := M.α.injective (by simpa [M.α_invol] using heq)
          subst hd_eq
          exact Or.inr (Or.inl ⟨by rw [M.α_invol]; exact hp_a i, hp_tgt i⟩)
        · have hd_eq : d = M.α (qMid i hnb) := M.α.injective (by simpa [M.α_invol] using heq)
          subst hd_eq
          exact Or.inr (Or.inr (Or.inl ⟨hqMid_t i hnb, by
            rw [M.α_invol, hqMid_s i hnb]; exact (hp_tgt i).resolve_left hnb⟩))
    · rintro (h1 | h2 | h3 | h4)
      · obtain ⟨i, hi⟩ := hp_surj_Pa d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
        exact ⟨i, Or.inl ((hpw_mem i d).mpr (Or.inl hi.symm))⟩
      · obtain ⟨i, hi⟩ := hp_surj_Pa (M.α d)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [M.α_invol] using h2⟩)
        exact ⟨i, Or.inr ((hpw_mem i (M.α d)).mpr (Or.inl hi.symm))⟩
      · obtain ⟨⟨d₁, hd1a, hd1u⟩, _⟩ := (hU_def (M.vertOf (M.α d))).mp h3.2
        obtain ⟨i, hi⟩ := hp_surj_Pa d₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1a, Or.inr (hd1u.symm ▸ h3.2)⟩)
        have hvp_eq : vp i = M.vertOf (M.α d) := by dsimp only [vp]; rw [hi, hd1u]
        have hnb : vp i ≠ b := fun h => hb_notU (by rw [← h, hvp_eq]; exact h3.2)
        have hd_eq : M.α d = qMid i hnb := hS.2 (M.α d) (qMid i hnb)
          ((hqMid_s i hnb).trans hvp_eq).symm (by rw [M.α_invol, hqMid_t i hnb]; exact h3.1)
        exact ⟨i, Or.inr ((hpw_mem i (M.α d)).mpr (Or.inr ⟨hnb, hd_eq⟩))⟩
      · obtain ⟨⟨d₁, hd1a, hd1u⟩, _⟩ := (hU_def (M.vertOf d)).mp h4.2
        obtain ⟨i, hi⟩ := hp_surj_Pa d₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1a, Or.inr (hd1u.symm ▸ h4.2)⟩)
        have hvp_eq : vp i = M.vertOf d := by dsimp only [vp]; rw [hi, hd1u]
        have hnb : vp i ≠ b := fun h => hb_notU (by rw [← h, hvp_eq]; exact h4.2)
        have hd_eq : d = qMid i hnb := hS.2 d (qMid i hnb)
          ((hqMid_s i hnb).trans hvp_eq).symm (h4.1.trans (hqMid_t i hnb).symm)
        exact ⟨i, Or.inl ((hpw_mem i d).mpr (Or.inr ⟨hnb, hd_eq⟩))⟩
  have hpw_disj : ∀ (i j : Fin k) (d : D),
      dartToStep M d ∈ pillarWalk i →
      (dartToStep M d ∈ pillarWalk j → i = j) ∧
      (dartToStep M (M.α d) ∉ pillarWalk j) := by
    intro i j d h1
    constructor
    · intro h2
      rcases (hpw_mem i d).mp h1 with rfl | ⟨hni, rfl⟩ <;>
        rcases (hpw_mem j _).mp h2 with h2' | ⟨hnj, h2'⟩
      · exact hp_inj h2'
      · exfalso
        have ha_eq := (hp_a i).symm.trans ((congrArg M.vertOf h2').trans (hqMid_s j hnj))
        exact ha_notU (ha_eq.symm ▸ (hp_tgt j).resolve_left hnj)
      · exfalso
        have ha_eq := (hqMid_s i hni).symm.trans ((congrArg M.vertOf h2').trans (hp_a j))
        exact ha_notU (ha_eq ▸ (hp_tgt i).resolve_left hni)
      · exact hvp_inj ((hqMid_s i hni).symm.trans ((congrArg M.vertOf h2').trans (hqMid_s j hnj)))
    · intro h2
      rcases (hpw_mem i d).mp h1 with rfl | ⟨hni, rfl⟩ <;>
        rcases (hpw_mem j _).mp h2 with h2' | ⟨hnj, h2'⟩
      · have : vp i = a := (congrArg M.vertOf h2').trans (hp_a j)
        rcases hp_tgt i with h | h
        · exact hab (this.symm.trans h)
        · exact ha_notU (this ▸ h)
      · have h1' : M.vertOf (M.α (qMid j hnj)) = a := by rw [← h2', M.α_invol]; exact hp_a i
        exact hab (h1'.symm.trans (hqMid_t j hnj))
      · have h1' : b = a := (hqMid_t i hni).symm.trans ((congrArg M.vertOf h2').trans (hp_a j))
        exact hab h1'.symm
      · have h1' : b = vp j := (hqMid_t i hni).symm.trans ((congrArg M.vertOf h2').trans (hqMid_s j hnj))
        exact hnj h1'.symm
  let succK : Fin k → Fin k := finSucc hkpos
  let predK : Fin k → Fin k := finPred hkpos
  have hsucc_pred : ∀ i : Fin k, succK (predK i) = i := finSucc_finPred hkpos
  have hpred_succ : ∀ i : Fin k, predK (succK i) = i := finPred_finSucc hkpos
  let secCirc : Fin k → List (M.FwdDarts × Bool) := fun i =>
    pillarWalk i ++ walkRev (pillarWalk (succK i))
  have hsc_sec : ∀ i : Fin k, IsSimpleCircuit M.src M.tgt a (secCirc i) := by
    intro i
    have hne_ij : i ≠ succK i := (finSucc_ne_self hk2 i).symm
    have hwalk : IsSignedWalk M.src M.tgt a a (secCirc i) :=
      isSignedWalk_append (hpw_walk i) (isSignedWalk_rev (hpw_walk (succK i)))
    have hne_nil : secCirc i ≠ [] := by
      dsimp only [secCirc, pillarWalk]; split_ifs <;> simp
    have hdst_p : ∀ j : Fin k, stepDst M.src M.tgt (dartToStep M (p j)) = vp j := fun j =>
      stepDst_dartToStep M (p j)
    have hndV : ((secCirc i).map (stepSrc M.src M.tgt)).Nodup := by
      dsimp only [secCirc, pillarWalk, walkRev]
      have hne_a : ∀ j : Fin k, vp j ≠ a := fun j h => hS.1 (p j) ((hp_a j).trans h.symm)
      split_ifs with h1 h2 h2
      · exact (hne_ij (hvp_inj (h1.trans h2.symm))).elim
      · have hv2a : vp (succK i) ≠ a := hne_a (succK i)
        simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, stepSrc_stepRev, stepSrc_dartToStep, hdst_p,
          stepDst_dartToStep, hp_a, hqMid_t, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, not_or, and_true]
        exact ⟨⟨hab, hv2a.symm⟩, Ne.symm h2⟩
      · have hv1a : vp i ≠ a := hne_a i
        simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, stepSrc_stepRev, stepSrc_dartToStep, hdst_p,
          hp_a, hqMid_s, h2, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, not_or, and_true]
        exact ⟨⟨hv1a.symm, hab⟩, h1⟩
      · have hv1a : vp i ≠ a := hne_a i
        have hv2a : vp (succK i) ≠ a := hne_a (succK i)
        have hvv : vp i ≠ vp (succK i) := fun h => hne_ij (hvp_inj h)
        simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, stepSrc_stepRev, stepSrc_dartToStep, hdst_p,
          stepDst_dartToStep, hp_a, hqMid_s, hqMid_t, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, not_or, and_true]
        exact ⟨⟨hv1a.symm, hab, hv2a.symm⟩, ⟨h1, hvv⟩, Ne.symm h2⟩
    have hndE : ((secCirc i).map Prod.fst).Nodup := by
      have hne_edge : ∀ (j₁ j₂ : Fin k) (d₁ d₂ : D),
          dartToStep M d₁ ∈ pillarWalk j₁ → dartToStep M d₂ ∈ pillarWalk j₂ →
          (dartToStep M d₁).1 = (dartToStep M d₂).1 → j₁ = j₂ ∧ d₁ = d₂ := by
        intro j₁ j₂ d₁ d₂ h1 h2 heq
        rcases (dartToStep_fst_eq_iff M d₁ d₂).mp heq with rfl | rfl
        · exact ⟨(hpw_disj j₁ j₂ d₁ h1).1 h2, rfl⟩
        · exact ((hpw_disj j₂ j₁ d₂ h2).2 h1).elim
      have hfst_rev : ∀ s : M.FwdDarts × Bool, (stepRev s).1 = s.1 := fun _ => rfl
      dsimp only [secCirc, pillarWalk, walkRev]
      split_ifs with h1 h2 h2
      · exact (hne_ij (hvp_inj (h1.trans h2.symm))).elim
      · simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, hfst_rev, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, not_or, and_true]
        refine ⟨⟨fun h => hne_ij (hne_edge i (succK i) (p i) (qMid (succK i) h2)
            (by simp [pillarWalk, h1]) (by simp [pillarWalk, h2]) h).1,
          fun h => hne_ij (hne_edge i (succK i) (p i) (p (succK i))
            (by simp [pillarWalk, h1]) (by simp [pillarWalk, h2]) h).1⟩,
          fun h => by
            have hd := (hne_edge (succK i) (succK i) (qMid (succK i) h2) (p (succK i))
              (by simp [pillarWalk, h2]) (by simp [pillarWalk, h2]) h).2
            have ha := (hqMid_s (succK i) h2).symm.trans ((congrArg M.vertOf hd).trans (hp_a (succK i)))
            exact ha_notU (ha ▸ (hp_tgt (succK i)).resolve_left h2)⟩
      · simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, hfst_rev, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, not_or, and_true]
        refine ⟨⟨fun h => by
            have hd := (hne_edge i i (p i) (qMid i h1)
              (by simp [pillarWalk, h1]) (by simp [pillarWalk, h1]) h).2
            have ha := (hp_a i).symm.trans ((congrArg M.vertOf hd).trans (hqMid_s i h1))
            exact ha_notU (ha.symm ▸ (hp_tgt i).resolve_left h1),
          fun h => hne_ij (hne_edge i (succK i) (p i) (p (succK i))
            (by simp [pillarWalk, h1]) (by simp [pillarWalk, h2]) h).1⟩,
          fun h => hne_ij (hne_edge i (succK i) (qMid i h1) (p (succK i))
            (by simp [pillarWalk, h1]) (by simp [pillarWalk, h2]) h).1⟩
      · simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.cons_append, hfst_rev, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, not_false_eq_true, List.nodup_nil, not_or, and_true]
        refine ⟨⟨fun h => by
            have hd := (hne_edge i i (p i) (qMid i h1)
              (by simp [pillarWalk, h1]) (by simp [pillarWalk, h1]) h).2
            have ha := (hp_a i).symm.trans ((congrArg M.vertOf hd).trans (hqMid_s i h1))
            exact ha_notU (ha.symm ▸ (hp_tgt i).resolve_left h1),
          fun h => hne_ij (hne_edge i (succK i) (p i) (qMid (succK i) h2)
            (by simp [pillarWalk, h1]) (by simp [pillarWalk, h2]) h).1,
          fun h => hne_ij (hne_edge i (succK i) (p i) (p (succK i))
            (by simp [pillarWalk, h1]) (by simp [pillarWalk, h2]) h).1⟩,
          ⟨fun h => hne_ij (hne_edge i (succK i) (qMid i h1) (qMid (succK i) h2)
            (by simp [pillarWalk, h1]) (by simp [pillarWalk, h2]) h).1,
           fun h => hne_ij (hne_edge i (succK i) (qMid i h1) (p (succK i))
            (by simp [pillarWalk, h1]) (by simp [pillarWalk, h2]) h).1⟩,
          fun h => by
            have hd := (hne_edge (succK i) (succK i) (qMid (succK i) h2) (p (succK i))
              (by simp [pillarWalk, h2]) (by simp [pillarWalk, h2]) h).2
            have ha := (hqMid_s (succK i) h2).symm.trans ((congrArg M.vertOf hd).trans (hp_a (succK i)))
            exact ha_notU (ha ▸ (hp_tgt (succK i)).resolve_left h2)⟩
    exact ⟨hne_nil, hwalk, hndV, hndE⟩
  have hshore_ex : ∀ i : Fin k, ∃ S : Finset M.Face,
      (∀ d : D, dartToStep M d ∈ secCirc i ↔ M.faceOf d ∈ S ∧ M.faceOf (M.α d) ∉ S) ∧
      (∀ d : D, dartToStep M d ∉ secCirc i → dartToStep M (M.α d) ∉ secCirc i →
        (M.faceOf d ∈ S ↔ M.faceOf (M.α d) ∈ S)) := by
    intro i
    obtain ⟨S, _, _, hmf, hmt, _, _, _, _⟩ := exists_shore_of_simple_circuit M hconn hP (hsc_sec i)
    exact ⟨S, fun d => dartToStep_mem_iff_of_shore M hmf hmt d,
      fun d h1 h2 => face_mem_iff_of_not_mem_circuit M hmf hmt h1 h2⟩
  let Sec : Fin k → Finset M.Face := fun i => (hshore_ex i).choose
  have hSec_mem : ∀ (i : Fin k) (d : D),
      dartToStep M d ∈ secCirc i ↔ M.faceOf d ∈ Sec i ∧ M.faceOf (M.α d) ∉ Sec i :=
    fun i => (hshore_ex i).choose_spec.1
  have hSec_eq : ∀ (i : Fin k) (d : D),
      dartToStep M d ∉ secCirc i → dartToStep M (M.α d) ∉ secCirc i →
      (M.faceOf d ∈ Sec i ↔ M.faceOf (M.α d) ∈ Sec i) :=
    fun i => (hshore_ex i).choose_spec.2
  have hmem_secCirc : ∀ (i : Fin k) (d : D),
      dartToStep M d ∈ secCirc i ↔
        dartToStep M d ∈ pillarWalk i ∨ dartToStep M (M.α d) ∈ pillarWalk (succK i) := by
    intro i d
    simp only [secCirc, List.mem_append, walkRev, List.mem_reverse, List.mem_map]
    constructor
    · rintro (h | ⟨s, hs, hrev⟩)
      · exact Or.inl h
      · right
        have h1 : s = stepRev (dartToStep M d) := by rw [← hrev, stepRev_stepRev]
        rw [h1, stepRev_dartToStep] at hs
        exact hs
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨dartToStep M (M.α d), h, by rw [stepRev_dartToStep, M.α_invol]⟩
  let covCnt : M.Face → ℕ := fun f => ∑ i : Fin k, if f ∈ Sec i then 1 else 0
  have hcovCnt_α : ∀ d : D, covCnt (M.faceOf d) = covCnt (M.faceOf (M.α d)) := by
    intro d
    by_cases hDP : d ∈ DP
    · obtain ⟨m, hm | hm⟩ := (Finset.mem_filter.mp hDP).2
      · have hne_mp : m ≠ predK m := (finPred_ne_self hk2 m).symm
        have h_m : M.faceOf d ∈ Sec m ∧ M.faceOf (M.α d) ∉ Sec m :=
          (hSec_mem m d).mp ((hmem_secCirc m d).mpr (Or.inl hm))
        have h_p : M.faceOf (M.α d) ∈ Sec (predK m) ∧ M.faceOf d ∉ Sec (predK m) := by
          have h1 := (hSec_mem (predK m) (M.α d)).mp
            ((hmem_secCirc (predK m) (M.α d)).mpr (Or.inr (by rw [M.α_invol, hsucc_pred]; exact hm)))
          rwa [M.α_invol] at h1
        have h_other : ∀ i : Fin k, i ≠ m → i ≠ predK m → (M.faceOf d ∈ Sec i ↔ M.faceOf (M.α d) ∈ Sec i) := by
          intro i him hip
          refine hSec_eq i d ?_ ?_
          · intro hmem
            rcases (hmem_secCirc i d).mp hmem with h1 | h2
            · exact him ((hpw_disj m i d hm).1 h1).symm
            · exact (hpw_disj m (succK i) d hm).2 h2
          · intro hmem
            rcases (hmem_secCirc i (M.α d)).mp hmem with h1 | h2
            · exact (hpw_disj m i d hm).2 h1
            · rw [M.α_invol] at h2
              have heq := (hpw_disj m (succK i) d hm).1 h2
              exact hip (by rw [← hpred_succ i, ← heq])
        dsimp only [covCnt]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_mp.symm, Finset.mem_univ _⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_mp.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ i ∈ (Finset.univ.erase m).erase (predK m), (if M.faceOf d ∈ Sec i then 1 else 0) =
            ∑ i ∈ (Finset.univ.erase m).erase (predK m), (if M.faceOf (M.α d) ∈ Sec i then 1 else 0) :=
          Finset.sum_congr rfl fun i hi => by
            have h1 := Finset.mem_erase.mp hi
            have h2 := Finset.mem_erase.mp h1.2
            simp [h_other i h2.1 h1.1]
        simp only [h_m.1, h_m.2, h_p.1, h_p.2, ↓reduceIte, hrest]; omega
      · have hne_mp : m ≠ predK m := (finPred_ne_self hk2 m).symm
        have h_m : M.faceOf (M.α d) ∈ Sec m ∧ M.faceOf d ∉ Sec m := by
          have h1 := (hSec_mem m (M.α d)).mp ((hmem_secCirc m (M.α d)).mpr (Or.inl hm))
          rwa [M.α_invol] at h1
        have h_p : M.faceOf d ∈ Sec (predK m) ∧ M.faceOf (M.α d) ∉ Sec (predK m) :=
          (hSec_mem (predK m) d).mp
            ((hmem_secCirc (predK m) d).mpr (Or.inr (by rw [hsucc_pred]; exact hm)))
        have h_other : ∀ i : Fin k, i ≠ m → i ≠ predK m → (M.faceOf d ∈ Sec i ↔ M.faceOf (M.α d) ∈ Sec i) := by
          intro i him hip
          refine hSec_eq i d ?_ ?_
          · intro hmem
            rcases (hmem_secCirc i d).mp hmem with h1 | h2
            · exact (hpw_disj m i (M.α d) hm).2 (by rwa [M.α_invol])
            · have heq := (hpw_disj m (succK i) (M.α d) hm).1 h2
              exact hip (by rw [← hpred_succ i, ← heq])
          · intro hmem
            rcases (hmem_secCirc i (M.α d)).mp hmem with h1 | h2
            · exact him ((hpw_disj m i (M.α d) hm).1 h1).symm
            · exact (hpw_disj m (succK i) (M.α d) hm).2 h2
        dsimp only [covCnt]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_mp.symm, Finset.mem_univ _⟩),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne_mp.symm, Finset.mem_univ _⟩)]
        have hrest : ∑ i ∈ (Finset.univ.erase m).erase (predK m), (if M.faceOf d ∈ Sec i then 1 else 0) =
            ∑ i ∈ (Finset.univ.erase m).erase (predK m), (if M.faceOf (M.α d) ∈ Sec i then 1 else 0) :=
          Finset.sum_congr rfl fun i hi => by
            have h1 := Finset.mem_erase.mp hi
            have h2 := Finset.mem_erase.mp h1.2
            simp [h_other i h2.1 h1.1]
        simp only [h_m.1, h_m.2, h_p.1, h_p.2, ↓reduceIte, hrest]; omega
    · dsimp only [covCnt]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : dartToStep M d ∉ secCirc i := fun hm =>
        hDP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases (hmem_secCirc i d).mp hm with ha | hb
          · exact ⟨i, Or.inl ha⟩
          · exact ⟨succK i, Or.inr hb⟩⟩)
      have h2 : dartToStep M (M.α d) ∉ secCirc i := fun hm =>
        hDP (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rcases (hmem_secCirc i (M.α d)).mp hm with ha | hb
          · exact ⟨i, Or.inr ha⟩
          · rw [M.α_invol] at hb; exact ⟨succK i, Or.inl hb⟩⟩)
      simp [hSec_eq i d h1 h2]
  have hcovCnt_const : ∀ f₁ f₂ : M.Face, covCnt f₁ = covCnt f₂ := by
    intro f₁ f₂
    obtain ⟨d₁, rfl⟩ := orbitOf_surjective M.φ f₁
    obtain ⟨d₂, rfl⟩ := orbitOf_surjective M.φ f₂
    have hsub : Subsingleton M.Comp := Fintype.card_le_one_iff_subsingleton.mp (le_of_eq hconn)
    have hrel : M.compRel d₁ d₂ := M.compOf_eq_iff.mp (hsub.elim _ _)
    induction hrel with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · change covCnt (M.faceOf x) = covCnt (M.faceOf (M.σ x))
        rw [hcovCnt_α (M.σ x), M.faceOf_α_σ]
      · exact hcovCnt_α x
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  have hpow_a_mod : ∀ n : ℕ, (M.σ ^ n) d₀ = (M.σ ^ (n % Na)) d₀ := by
    intro n
    have hmul : ∀ q : ℕ, (M.σ ^ (Na * q)) d₀ = d₀ := fun q => by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, horb_a.2.1, ih]
    have hdiv : n = n % Na + Na * (n / Na) := (Nat.mod_add_div n Na).symm
    conv_lhs => rw [hdiv]
    rw [pow_add, Equiv.Perm.mul_apply, hmul]
  have hd₀_in_Sec : ∀ i : Fin k, M.faceOf d₀ ∈ Sec i ↔ i = ⟨0, hkpos⟩ := by
    intro i
    have hp0 : p ⟨0, hkpos⟩ = d₀ := by dsimp only [p]; rw [hidx0, pow_zero]; rfl
    by_cases hi0 : i = ⟨0, hkpos⟩
    · subst hi0
      have h1 := (hSec_mem ⟨0, hkpos⟩ d₀).mp
        ((hmem_secCirc ⟨0, hkpos⟩ d₀).mpr (Or.inl ((hpw_mem ⟨0, hkpos⟩ d₀).mpr (Or.inl hp0.symm))))
      exact ⟨fun _ => rfl, fun _ => h1.1⟩
    · constructor
      · intro hmem; exfalso
        by_cases hlast : succK i = ⟨0, hkpos⟩
        · have h1 := (hSec_mem i (M.α d₀)).mp
            ((hmem_secCirc i (M.α d₀)).mpr (Or.inr (by
              rw [M.α_invol, hlast]; exact (hpw_mem ⟨0, hkpos⟩ d₀).mpr (Or.inl hp0.symm))))
          rw [M.α_invol] at h1
          exact h1.2 hmem
        · have hi_lt_k := i.2
          have hi_gt0 : 0 < i.1 := by
            by_contra h0; exact hi0 (Fin.ext (show i.1 = 0 by omega))
          have hi_lt : i.1 + 1 < k := by
            by_contra hge
            apply hlast; apply Fin.ext
            dsimp only [succK, finSucc]; rw [show i.1 + 1 = k by omega, Nat.mod_self]
          have hsucc_val : (succK i).1 = i.1 + 1 := Nat.mod_eq_of_lt hi_lt
          have hidx_i_gt0 : 0 < idx i := by
            rw [← hidx0]; exact hidx_strict (show (⟨0, hkpos⟩ : Fin k) < i from hi_gt0)
          have hidx_lt : idx i < idx (succK i) :=
            hidx_strict (show i < succK i by change i.1 < (succK i).1; omega)
          have hidx_s_lt : idx (succK i) < Na := hidx_lt_Na (succK i)
          have hstart_not : M.faceOf (p (succK i)) ∉ Sec i := by
            have h1 := (hSec_mem i (M.α (p (succK i)))).mp
              ((hmem_secCirc i (M.α (p (succK i)))).mpr
                (Or.inr (by rw [M.α_invol]; exact (hpw_mem (succK i) _).mpr (Or.inl rfl))))
            rw [M.α_invol] at h1; exact h1.2
          have hx_av_a : ∀ x : D, M.vertOf x = a → x ≠ p i → x ≠ p (succK i) →
              dartToStep M x ∉ secCirc i ∧ dartToStep M (M.α x) ∉ secCirc i := by
            intro x hxa h1 h2
            constructor
            · intro hm
              rcases (hmem_secCirc i x).mp hm with ha' | hb'
              · rcases (hpw_mem i x).mp ha' with rfl | ⟨hni, rfl⟩
                · exact h1 rfl
                · exact ha_notU (hxa ▸ (hqMid_s i hni).symm ▸ (hp_tgt i).resolve_left hni)
              · rcases (hpw_mem (succK i) (M.α x)).mp hb' with hEq | ⟨hns, hEq⟩
                · have hta : M.vertOf (M.α x) = a := hEq ▸ hp_a (succK i)
                  exact hS.1 x (hxa.trans hta.symm)
                · have htb : M.vertOf (M.α (M.α x)) = b := hEq ▸ hqMid_t (succK i) hns
                  rw [M.α_invol] at htb
                  exact hab (hxa.symm.trans htb)
            · intro hm
              rcases (hmem_secCirc i (M.α x)).mp hm with ha' | hb'
              · rcases (hpw_mem i (M.α x)).mp ha' with hEq | ⟨hni, hEq⟩
                · have hta : M.vertOf (M.α x) = a := hEq ▸ hp_a i
                  exact hS.1 x (hxa.trans hta.symm)
                · have htb : M.vertOf (M.α (M.α x)) = b := hEq ▸ hqMid_t i hni
                  rw [M.α_invol] at htb
                  exact hab (hxa.symm.trans htb)
              · rw [M.α_invol] at hb'
                rcases (hpw_mem (succK i) x).mp hb' with rfl | ⟨hns, rfl⟩
                · exact h2 rfl
                · exact ha_notU (hxa ▸ (hqMid_s (succK i) hns).symm ▸ (hp_tgt (succK i)).resolve_left hns)
          have hstep : M.faceOf ((M.σ ^ (Na - idx (succK i))) (p (succK i))) ∈ Sec i ↔
              M.faceOf (p (succK i)) ∈ Sec i := by
            have hind : ∀ r : ℕ, r ≤ Na - idx (succK i) →
                (M.faceOf ((M.σ ^ r) (p (succK i))) ∈ Sec i ↔ M.faceOf (p (succK i)) ∈ Sec i) := by
              intro r hr
              induction r with
              | zero => simp
              | succ r ihr =>
                have hprev := ihr (by omega)
                have heq : (M.σ ^ (r + 1)) (p (succK i)) = (M.σ ^ ((idx (succK i) + (r + 1)) % Na)) d₀ := by
                  dsimp only [p]
                  rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_comm, hpow_a_mod]
                have hxa : M.vertOf ((M.σ ^ (r + 1)) (p (succK i))) = a := by
                  rw [heq]
                  exact ((horb_a.2.2 _).mpr ⟨⟨(idx (succK i) + (r + 1)) % Na, Nat.mod_lt _ hNa_pos⟩, rfl⟩).trans hd₀_a
                have hne1 : (M.σ ^ (r + 1)) (p (succK i)) ≠ p i := by
                  rw [heq]; intro h
                  have hidx := horb_a.1 (a₁ := ⟨(idx (succK i) + (r + 1)) % Na, Nat.mod_lt _ hNa_pos⟩)
                    (a₂ := ⟨idx i, hidx_lt_Na i⟩) h
                  have hv := congrArg Fin.val hidx; dsimp only at hv
                  by_cases hlt : idx (succK i) + (r + 1) < Na
                  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
                  · rw [show idx (succK i) + (r + 1) = Na by omega, Nat.mod_self] at hv; omega
                have hne2 : (M.σ ^ (r + 1)) (p (succK i)) ≠ p (succK i) := by
                  rw [heq]; intro h
                  have hidx := horb_a.1 (a₁ := ⟨(idx (succK i) + (r + 1)) % Na, Nat.mod_lt _ hNa_pos⟩)
                    (a₂ := ⟨idx (succK i), hidx_s_lt⟩) h
                  have hv := congrArg Fin.val hidx; dsimp only at hv
                  by_cases hlt : idx (succK i) + (r + 1) < Na
                  · rw [Nat.mod_eq_of_lt hlt] at hv; omega
                  · rw [show idx (succK i) + (r + 1) = Na by omega, Nat.mod_self] at hv; omega
                have hav := hx_av_a _ hxa hne1 hne2
                have hfl := hSec_eq i _ hav.1 hav.2
                have hασ : M.faceOf (M.α ((M.σ ^ (r + 1)) (p (succK i)))) =
                    M.faceOf ((M.σ ^ r) (p (succK i))) := by
                  rw [pow_succ', Equiv.Perm.mul_apply]; exact M.faceOf_α_σ _
                rw [hασ] at hfl
                exact hfl.trans hprev
            exact hind _ (le_refl _)
          have hend : (M.σ ^ (Na - idx (succK i))) (p (succK i)) = d₀ := by
            dsimp only [p]
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt hidx_s_lt), horb_a.2.1]
          rw [hend] at hstep
          exact hstart_not (hstep.mp hmem)
      · intro h; exact (hi0 h).elim
  have hcovCnt_one : ∀ f : M.Face, covCnt f = 1 := by
    intro f
    rw [hcovCnt_const f (M.faceOf d₀)]
    dsimp only [covCnt]
    have hsum : (∑ i : Fin k, if M.faceOf d₀ ∈ Sec i then 1 else 0) =
        ∑ i : Fin k, if i = ⟨0, hkpos⟩ then 1 else 0 :=
      Finset.sum_congr rfl fun i _ => by simp only [hd₀_in_Sec i]
    rw [hsum]
    simp
  have hfaceSec_ex : ∀ f : M.Face, ∃! i : Fin k, f ∈ Sec i := by
    intro f
    have h1 : (Finset.univ.filter fun i : Fin k => f ∈ Sec i).card = 1 := by
      rw [Finset.card_filter]; exact hcovCnt_one f
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h1
    have hi_mem : i ∈ Finset.univ.filter fun j : Fin k => f ∈ Sec j := by
      rw [hi]; exact Finset.mem_singleton_self i
    refine ⟨i, (Finset.mem_filter.mp hi_mem).2, fun j hj => ?_⟩
    have hm : j ∈ Finset.univ.filter fun i : Fin k => f ∈ Sec i :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    rw [hi, Finset.mem_singleton] at hm
    exact hm
  let faceSec : M.Face → Fin k := fun f => (hfaceSec_ex f).choose
  have hfaceSec_iff : ∀ (f : M.Face) (i : Fin k), f ∈ Sec i ↔ faceSec f = i := fun f i => by
    constructor
    · intro hf; exact ((hfaceSec_ex f).choose_spec.2 i hf).symm
    · intro h; rw [← h]; exact (hfaceSec_ex f).choose_spec.1
  have hnonPillar_sec : ∀ d : D, d ∉ DP → faceSec (M.faceOf d) = faceSec (M.faceOf (M.α d)) := by
    intro d hd
    let i := faceSec (M.faceOf d)
    have h1 : dartToStep M d ∉ secCirc i := fun hm =>
      hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases (hmem_secCirc i d).mp hm with ha | hb
        · exact ⟨i, Or.inl ha⟩
        · exact ⟨succK i, Or.inr hb⟩⟩)
    have h2 : dartToStep M (M.α d) ∉ secCirc i := fun hm =>
      hd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        rcases (hmem_secCirc i (M.α d)).mp hm with ha | hb
        · exact ⟨i, Or.inr ha⟩
        · rw [M.α_invol] at hb; exact ⟨succK i, Or.inl hb⟩⟩)
    exact ((hfaceSec_iff (M.faceOf (M.α d)) i).mp
      ((hSec_eq i d h1 h2).mp ((hfaceSec_iff (M.faceOf d) i).mpr rfl))).symm
  have hint_same_sec : ∀ (v : M.Vertex), v ≠ a → v ≠ b → v ∉ U →
      ∀ d₁ d₂ : D, M.vertOf d₁ = v → M.vertOf d₂ = v →
        faceSec (M.faceOf d₁) = faceSec (M.faceOf d₂) := by
    intro v hva hvb hvU d₁ d₂ h1 h2
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow M.σ d₁ d₂).mp (orbitOf_eq_iff.mp (h1.trans h2.symm))
    rw [← hn]; clear hn h2 d₂
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      have hvn : M.vertOf ((M.σ ^ (n + 1)) d₁) = v := by
        have hsc : M.σ.SameCycle d₁ ((M.σ ^ (n + 1)) d₁) :=
          (sameCycle_iff_exists_nat_pow M.σ _ _).mpr ⟨n + 1, rfl⟩
        exact (orbitOf_eq_iff.mpr hsc.symm).trans h1
      have hnotDP : (M.σ ^ (n + 1)) d₁ ∉ DP := by
        rw [hmem_DP_iff, hvn]; push Not
        refine ⟨fun h => (hva h).elim, ?_, fun h => (hvb h).elim, fun _ => hvU⟩
        intro _; exact ⟨hvb, hvU⟩
      rw [pow_succ', Equiv.Perm.mul_apply] at hnotDP
      rw [hnonPillar_sec _ hnotDP, M.faceOf_α_σ]
      exact ih
  have hcommon_sec : ∀ (m : Fin k) (hnb : vp m ≠ b)
      (rm : Fin (orbitSize M.σ (orbitOf M.σ (M.α (p m))))),
      (M.σ ^ rm.1) (M.α (p m)) = qMid m hnb →
      (∀ t : ℕ, 1 ≤ t → t < rm.1 →
        (M.σ ^ t) (M.α (p m)) ∉ DP ∧ faceSec (M.faceOf ((M.σ ^ t) (M.α (p m)))) = predK m) ∧
      (∀ t : ℕ, rm.1 < t → t < orbitSize M.σ (orbitOf M.σ (M.α (p m))) →
        (M.σ ^ t) (M.α (p m)) ∉ DP ∧ faceSec (M.faceOf ((M.σ ^ t) (M.α (p m)))) = m) ∧
      (∀ d : D, M.vertOf d = vp m → d ∉ DP →
        faceSec (M.faceOf d) = predK m ∨ faceSec (M.faceOf d) = m) := by
    intro m hnb rm hrm
    let da_m := M.α (p m)
    let db_m := qMid m hnb
    let Nm := orbitSize M.σ (orbitOf M.σ da_m)
    have horb_m := orbitPowBijection M.σ da_m
    have hda_v : M.vertOf da_m = vp m := rfl
    have hdb_v : M.vertOf db_m = vp m := hqMid_s m hnb
    have hda_sec : faceSec (M.faceOf da_m) = predK m := by
      have h1 := (hSec_mem (predK m) da_m).mp
        ((hmem_secCirc (predK m) da_m).mpr
          (Or.inr (by dsimp only [da_m]; rw [M.α_invol, hsucc_pred]; exact (hpw_mem m _).mpr (Or.inl rfl))))
      exact (hfaceSec_iff _ _).mp h1.1
    have hdb_sec : faceSec (M.faceOf db_m) = m := by
      have h1 := (hSec_mem m db_m).mp
        ((hmem_secCirc m db_m).mpr (Or.inl ((hpw_mem m _).mpr (Or.inr ⟨hnb, rfl⟩))))
      exact (hfaceSec_iff _ _).mp h1.1
    have hnotDP_of_ne : ∀ d : D, M.vertOf d = vp m → d ≠ da_m → d ≠ db_m → d ∉ DP := by
      intro d hdv hne1 hne2 hmem
      have hvu : vp m ∈ U := (hp_tgt m).resolve_left hnb
      have hva : vp m ≠ a := fun h => ha_notU (h ▸ hvu)
      rw [hmem_DP_iff, hdv] at hmem
      rcases hmem with ⟨h, _⟩ | ⟨h1, _⟩ | ⟨h, _⟩ | ⟨h1, _⟩
      · exact hva h
      · exact hne1 (hS.2 d da_m hdv (by dsimp only [da_m]; rw [M.α_invol]; exact h1.trans (hp_a m).symm))
      · exact hnb h
      · exact hne2 (hS.2 d db_m (hdv.trans hdb_v.symm) (h1.trans (hqMid_t m hnb).symm))
    have hpow_v : ∀ t : ℕ, t < Nm → M.vertOf ((M.σ ^ t) da_m) = vp m := fun t ht =>
      ((horb_m.2.2 _).mpr ⟨⟨t, ht⟩, rfl⟩).trans hda_v
    have hpart1 : ∀ t : ℕ, t < rm.1 →
        (1 ≤ t → (M.σ ^ t) da_m ∉ DP) ∧ faceSec (M.faceOf ((M.σ ^ t) da_m)) = predK m := by
      intro t ht
      induction t with
      | zero => exact ⟨fun h => by omega, by simpa using hda_sec⟩
      | succ t iht =>
        have hprev := (iht (by omega)).2
        have hlt_Nm : t + 1 < Nm := lt_trans ht rm.2
        have hne1 : (M.σ ^ (t + 1)) da_m ≠ da_m := fun h => by
          have := horb_m.1 (a₁ := ⟨t + 1, hlt_Nm⟩) (a₂ := ⟨0, orbitSize_pos _ _⟩) (by simpa using h)
          have hv := congrArg Fin.val this; dsimp only at hv; omega
        have hne2 : (M.σ ^ (t + 1)) da_m ≠ db_m := fun h => by
          have := horb_m.1 (a₁ := ⟨t + 1, hlt_Nm⟩) (a₂ := rm) (h.trans hrm.symm)
          have hv := congrArg Fin.val this; dsimp only at hv; omega
        have hnd := hnotDP_of_ne _ (hpow_v (t + 1) hlt_Nm) hne1 hne2
        refine ⟨fun _ => hnd, ?_⟩
        rw [hnonPillar_sec _ hnd, pow_succ', Equiv.Perm.mul_apply, M.faceOf_α_σ]
        exact hprev
    have hpart2 : ∀ r : ℕ, rm.1 + r < Nm →
        (1 ≤ r → (M.σ ^ (rm.1 + r)) da_m ∉ DP) ∧ faceSec (M.faceOf ((M.σ ^ (rm.1 + r)) da_m)) = m := by
      intro r hr
      induction r with
      | zero => exact ⟨fun h => by omega, by rw [Nat.add_zero, hrm]; exact hdb_sec⟩
      | succ r ihr =>
        have hprev := (ihr (by omega)).2
        have hne1 : (M.σ ^ (rm.1 + (r + 1))) da_m ≠ da_m := fun h => by
          have := horb_m.1 (a₁ := ⟨rm.1 + (r + 1), hr⟩) (a₂ := ⟨0, orbitSize_pos _ _⟩) (by simpa using h)
          have hv := congrArg Fin.val this; dsimp only at hv; omega
        have hne2 : (M.σ ^ (rm.1 + (r + 1))) da_m ≠ db_m := fun h => by
          have := horb_m.1 (a₁ := ⟨rm.1 + (r + 1), hr⟩) (a₂ := rm) (h.trans hrm.symm)
          have hv := congrArg Fin.val this; dsimp only at hv; omega
        have hnd := hnotDP_of_ne _ (hpow_v _ hr) hne1 hne2
        refine ⟨fun _ => hnd, ?_⟩
        rw [hnonPillar_sec _ hnd, show rm.1 + (r + 1) = (rm.1 + r) + 1 by omega,
          pow_succ', Equiv.Perm.mul_apply, M.faceOf_α_σ]
        exact hprev
    refine ⟨fun t h1 h2 => ⟨(hpart1 t h2).1 h1, (hpart1 t h2).2⟩,
      fun t h1 h2 => by
        change t < Nm at h2
        have ht : t = rm.1 + (t - rm.1) := by omega
        rw [ht]; exact ⟨(hpart2 (t - rm.1) (by omega)).1 (by omega), (hpart2 (t - rm.1) (by omega)).2⟩,
      fun d hdv hnd => ?_⟩
    obtain ⟨j, rfl⟩ := (horb_m.2.2 d).mp (hdv.trans hda_v.symm)
    by_cases hj0 : j.1 = 0
    · exfalso; apply hnd
      rw [hj0, pow_zero, Equiv.Perm.coe_one, id_eq]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m, Or.inr (by
        dsimp only [da_m]; rw [M.α_invol]; exact (hpw_mem m _).mpr (Or.inl rfl))⟩⟩
    · by_cases hjm : j.1 = rm.1
      · exfalso; apply hnd
        rw [hjm, hrm]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨m, Or.inl ((hpw_mem m _).mpr (Or.inr ⟨hnb, rfl⟩))⟩⟩
      · by_cases hlt : j.1 < rm.1
        · exact Or.inl (hpart1 j.1 hlt).2
        · have ht : j.1 = rm.1 + (j.1 - rm.1) := by omega
          rw [ht]; exact Or.inr (hpart2 (j.1 - rm.1) (by omega)).2
  exact ⟨⟨k, hk2, hkpos, p, hp_a, hp_tgt, hp_inj,
    fun d h1 h2 => hp_surj_Pa d (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩),
    hvp_inj, qMid, hqMid_s, hqMid_t, DP, hmem_DP_iff, faceSec, hnonPillar_sec,
    hint_same_sec, hcommon_sec⟩⟩

/-- Stage 2 of Section 4: inside every sector `i : Fin pd.k`, every simple circuit avoiding `{a, b}`
has zero `ZMod 3` period, yielding an exact `ZMod 3` sector potential `pot i : M.Vertex → ZMod 3`. -/
private lemma exists_sector_potentials (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    (a b : M.Vertex) (hab : a ≠ b) (U : Finset M.Vertex)
    (pd : MultiPillarData M a b U)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      FaceIncident M.toCombMap a f ∨ FaceIncident M.toCombMap b f) :
    ∃ pot : Fin pd.k → M.Vertex → ZMod 3,
      ∀ (i : Fin pd.k) (e : M.FwdDarts),
        M.src e ≠ a → M.src e ≠ b → M.tgt e ≠ a → M.tgt e ≠ b →
        pd.faceSec (M.faceOf e.1) = i → pot i (M.tgt e) - pot i (M.src e) = 1 := by
  let SecEdge (i : Fin pd.k) : Type _ :=
    {e : M.FwdDarts // M.src e ≠ a ∧ M.src e ≠ b ∧ M.tgt e ≠ a ∧ M.tgt e ≠ b ∧
      pd.faceSec (M.faceOf e.1) = i}
  have hpot_ex : ∀ i : Fin pd.k, ∃ pot : M.Vertex → ZMod 3,
      ∀ e : SecEdge i, pot (M.tgt e.1) - pot (M.src e.1) = 1 := by
    intro i
    obtain ⟨pot, hpot⟩ := exists_zmod3_potential_of_zero_circuits
      (src := fun e : SecEdge i => M.src e.1)
      (dst := fun e : SecEdge i => M.tgt e.1) (∅ : Set M.Vertex) (by
        intro u₀ w_sec hsc_s _
        let w : List (M.FwdDarts × Bool) := w_sec.map fun s => (s.1.1, s.2)
        have hK_eq : walkK w = walkK w_sec := by
          have haux : ∀ l : List (SecEdge i × Bool), walkK (l.map fun s => (s.1.1, s.2)) = walkK l := by
            intro l; induction l with
            | nil => simp
            | cons s ws ih => simp [stepK, ih]
          exact haux w_sec
        rw [← hK_eq]
        have hwalk_M : IsSignedWalk M.src M.tgt u₀ u₀ w := by
          have haux : ∀ {x y : M.Vertex} (l : List (SecEdge i × Bool)),
              IsSignedWalk (fun e : SecEdge i => M.src e.1) (fun e : SecEdge i => M.tgt e.1) x y l →
              IsSignedWalk M.src M.tgt x y (l.map fun s => (s.1.1, s.2)) := by
            intro x y l hl
            induction l generalizing x with
            | nil => exact hl
            | cons s ws ih =>
              cases s with | mk e b' =>
              have h1 : stepSrc M.src M.tgt (e.1, b') = x := by cases b' <;> exact hl.1
              have h2 : stepDst M.src M.tgt (e.1, b') =
                  stepDst (fun e : SecEdge i => M.src e.1) (fun e : SecEdge i => M.tgt e.1) (e, b') := by
                cases b' <;> rfl
              exact ⟨h1, h2.symm ▸ ih hl.2⟩
          exact haux w_sec hsc_s.2.1
        have hmapSrc : w.map (stepSrc M.src M.tgt) =
            w_sec.map (stepSrc (fun e : SecEdge i => M.src e.1) (fun e : SecEdge i => M.tgt e.1)) := by
          simp only [w, List.map_map]
          refine List.map_congr_left fun s _ => by cases s with | mk e b' => cases b' <;> rfl
        have hndE_M : (w.map Prod.fst).Nodup := by
          have : w.map Prod.fst = (w_sec.map Prod.fst).map Subtype.val := by
            simp [w, List.map_map, Function.comp_def]
          rw [this]; exact hsc_s.2.2.2.map Subtype.val_injective
        have hsc_M : IsSimpleCircuit M.src M.tgt u₀ w :=
          ⟨by simp [w, hsc_s.1], hwalk_M, hmapSrc ▸ hsc_s.2.2.1, hndE_M⟩
        obtain ⟨X, _, _, hmf, hmt, _, hKz3, _, hfib⟩ :=
          exists_shore_of_simple_circuit M hconn hP hsc_M
        rw [hKz3]
        have ha_av : a ∉ w.map (stepSrc M.src M.tgt) := by
          rintro hm
          obtain ⟨s, hs, hsrc⟩ := List.mem_map.mp hm
          obtain ⟨ss, _, rfl⟩ := List.mem_map.mp hs
          cases hss : ss.2 <;> simp [stepSrc, hss] at hsrc
          · exact ss.1.2.1 hsrc
          · exact ss.1.2.2.2.1 hsrc
        have hb_av : b ∉ w.map (stepSrc M.src M.tgt) := by
          rintro hm
          obtain ⟨s, hs, hsrc⟩ := List.mem_map.mp hm
          obtain ⟨ss, _, rfl⟩ := List.mem_map.mp hs
          cases hss : ss.2 <;> simp [stepSrc, hss] at hsrc
          · exact ss.1.2.2.1 hsrc
          · exact ss.1.2.2.2.2.1 hsrc
        have hdart_av_of_sec : ∀ d : D, d ∉ pd.DP → pd.faceSec (M.faceOf d) ≠ i →
            dartToStep M d ∉ w ∧ dartToStep M (M.α d) ∉ w := by
          intro d hd hsec_ne
          have hsec_α : pd.faceSec (M.faceOf (M.α d)) ≠ i := by rwa [← pd.hnonPillar_sec d hd]
          have haux : ∀ x : D, pd.faceSec (M.faceOf x) ≠ i → pd.faceSec (M.faceOf (M.α x)) ≠ i →
              dartToStep M x ∉ w := by
            intro x h1 h2 hm
            obtain ⟨ss, _, heq⟩ := List.mem_map.mp hm
            have hf : ss.1.1 = (dartToStep M x).1 := congrArg Prod.fst heq
            rcases dartToStep_fst_val M x with hv | hv
            · rw [← hf] at hv; exact h1 (hv ▸ ss.1.2.2.2.2.2)
            · rw [← hf] at hv; exact h2 (hv ▸ ss.1.2.2.2.2.2)
          exact ⟨haux d hsec_ne hsec_α, haux (M.α d) hsec_α (by rwa [M.α_invol])⟩
        have hbridge : ∃ fa fb : M.Face,
            FaceIncident M.toCombMap a fa ∧ FaceIncident M.toCombMap b fb ∧ (fa ∈ X ↔ fb ∈ X) := by
          by_cases hpi_b : M.vertOf (M.α (pd.p i)) = b
          · have hn1 : dartToStep M (pd.p i) ∉ w := fun hm =>
              ha_av (List.mem_map.mpr ⟨_, hm, (stepSrc_dartToStep M (pd.p i)).trans (pd.hp_a i)⟩)
            have hn2 : dartToStep M (M.α (pd.p i)) ∉ w := fun hm =>
              hb_av (List.mem_map.mpr ⟨_, hm, (stepSrc_dartToStep M (M.α (pd.p i))).trans hpi_b⟩)
            exact ⟨M.faceOf (pd.p i), M.faceOf (M.α (pd.p i)),
              ⟨pd.p i, pd.hp_a i, rfl⟩,
              ⟨M.α (pd.p i), hpi_b, rfl⟩,
              face_mem_iff_of_not_mem_circuit M hmf hmt hn1 hn2⟩
          · let da_i := M.α (pd.p i)
            let db_i := pd.qMid i hpi_b
            have horb_i := orbitPowBijection M.σ da_i
            obtain ⟨ri, hri⟩ := (horb_i.2.2 db_i).mp (pd.hqMid_s i hpi_b)
            have hri_pos : 1 ≤ ri.1 := by
              by_contra h0
              have hri0 : ri.1 = 0 := by omega
              rw [hri0, pow_zero] at hri
              have : a = b := (pd.hp_a i).symm.trans (by
                have h1 : M.α da_i = M.α db_i := congrArg M.α hri
                dsimp only [da_i] at h1; rw [M.α_invol] at h1
                exact (congrArg M.vertOf h1).trans (pd.hqMid_t i hpi_b))
              exact hab this
            have hcom := (pd.hcommon_sec i hpi_b ri hri).1
            have hstep := sigma_pow_alpha_face_mem_invariant M hmf hmt da_i hri_pos
              (fun t h1 h2 => by
                obtain ⟨hnd, hsec⟩ := hcom t h1 h2
                exact hdart_av_of_sec _ hnd (hsec.symm ▸ finPred_ne_self pd.hk2 i))
            rw [hri] at hstep
            have hda_a : M.vertOf (M.α da_i) = a := by
              change M.vertOf (M.α (M.α (pd.p i))) = a; rw [M.α_invol]; exact pd.hp_a i
            exact ⟨M.faceOf da_i, M.faceOf (M.α db_i),
              by rw [← hda_a]; exact faceIncident_of_alpha_dart M.toCombMap da_i,
              ⟨M.α db_i, pd.hqMid_t i hpi_b, rfl⟩,
              hstep.symm⟩
        obtain ⟨fa, fb, hfa, hfb, hfab⟩ := hbridge
        refine zmod3_sum_zero_of_poles_same_side M a b hdef X fun f₁ f₂ h1 h2 => ?_
        have heq1 : f₁ ∈ X ↔ fa ∈ X := by
          rcases h1 with h1a | h1b
          · exact hfib a ha_av f₁ fa h1a hfa
          · exact (hfib b hb_av f₁ fb h1b hfb).trans hfab.symm
        have heq2 : f₂ ∈ X ↔ fa ∈ X := by
          rcases h2 with h2a | h2b
          · exact hfib a ha_av f₂ fa h2a hfa
          · exact (hfib b hb_av f₂ fb h2b hfb).trans hfab.symm
        exact heq1.trans heq2.symm)
    exact ⟨pot, fun e => hpot e (Set.notMem_empty _) (Set.notMem_empty _)⟩
  exact ⟨fun i => (hpot_ex i).choose, fun i e h1 h2 h3 h4 h5 =>
    (hpot_ex i).choose_spec ⟨e, h1, h2, h3, h4, h5⟩⟩

/-- Stage 3 of Section 4: shared sector-coloring verifier (works uniformly for both the all-red-`U`
coloring and the single-rim-vertex blue-switch coloring). -/
private lemma verify_multi_pillar_coloring (M : OrientedCombMap D) (hS : M.IsSimpleMap)
    (a b : M.Vertex) (U : Finset M.Vertex)
    (hU_def : ∀ v : M.Vertex, v ∈ U ↔
      (∃ d₁ : D, M.vertOf d₁ = a ∧ M.vertOf (M.α d₁) = v) ∧
      (∃ d₂ : D, M.vertOf d₂ = b ∧ M.vertOf (M.α d₂) = v))
    (pd : MultiPillarData M a b U)
    (pot : Fin pd.k → M.Vertex → ZMod 3)
    (hpot_arc : ∀ (i : Fin pd.k) (e : M.FwdDarts),
      M.src e ≠ a → M.src e ≠ b → M.tgt e ≠ a → M.tgt e ≠ b →
      pd.faceSec (M.faceOf e.1) = i → pot i (M.tgt e) - pot i (M.src e) = 1)
    (blueU : Option (Fin pd.k)) (ℓ : Fin pd.k → ZMod 3)
    (hblueU_spec : ∀ m : Fin pd.k, blueU = some m →
      M.vertOf (M.α (pd.p m)) ≠ b ∧ (∀ j : Fin pd.k, M.vertOf (M.α (pd.p j)) ≠ b) ∧
      ℓ m = pot m (M.vertOf (M.α (pd.p m))) ∧
      ℓ (finPred pd.hkpos m) = pot (finPred pd.hkpos m) (M.vertOf (M.α (pd.p m))))
    (hred_bdry : ∀ (i m : Fin pd.k), M.vertOf (M.α (pd.p m)) ≠ b →
      (m = i ∨ m = finSucc pd.hkpos i) → blueU ≠ some m →
      pot i (M.vertOf (M.α (pd.p m))) ≠ ℓ i)
    (hno_U_cyc : ∀ cyc : List M.Vertex,
      IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) (isSimpleMap_loopless M hS)) cyc →
      ¬ (∀ v ∈ cyc, ∃ m : Fin pd.k, M.vertOf (M.α (pd.p m)) = v ∧
        M.vertOf (M.α (pd.p m)) ≠ b ∧ blueU ≠ some m)) :
    ∃ col : M.Vertex → Fin 2,
      (M.toDigraph hS).IsAcyclicColoring 2 col ∧ col a = 1 ∧ col b = 1 := by
  let vp : Fin pd.k → M.Vertex := fun i => M.vertOf (M.α (pd.p i))
  have ha_notU : a ∉ U := fun h => by
    obtain ⟨⟨d₁, h1, h2⟩, _⟩ := (hU_def a).mp h; exact hS.1 d₁ (h1.trans h2.symm)
  have hb_notU : b ∉ U := fun h => by
    obtain ⟨_, ⟨d₂, h1, h2⟩⟩ := (hU_def b).mp h; exact hS.1 d₂ (h1.trans h2.symm)
  have hU_to_fin : ∀ u ∈ U, ∃ m : Fin pd.k, vp m = u ∧ vp m ≠ b := by
    intro u hu
    obtain ⟨⟨d₁, h1a, h1u⟩, _⟩ := (hU_def u).mp hu
    obtain ⟨m, hm⟩ := pd.hp_surj d₁ h1a (Or.inr (h1u.symm ▸ hu))
    have hvpm : vp m = u := by dsimp only [vp]; rw [hm, h1u]
    exact ⟨m, hvpm, hvpm.symm ▸ fun h => hb_notU (h ▸ hu)⟩
  have hU_dart_sec : ∀ (m : Fin pd.k), vp m ≠ b → ∀ d : D, M.vertOf d = vp m → d ∉ pd.DP →
      pd.faceSec (M.faceOf d) = finPred pd.hkpos m ∨ pd.faceSec (M.faceOf d) = m := by
    intro m hnb d hdv hnd
    have horb_m := orbitPowBijection M.σ (M.α (pd.p m))
    obtain ⟨rm, hrm⟩ := (horb_m.2.2 (pd.qMid m hnb)).mp (pd.hqMid_s m hnb)
    exact (pd.hcommon_sec m hnb rm hrm).2.2 d hdv hnd
  have hord_notDP : ∀ e : M.FwdDarts, M.src e ≠ a → M.src e ≠ b → M.tgt e ≠ a → M.tgt e ≠ b →
      e.1 ∉ pd.DP ∧ M.α e.1 ∉ pd.DP := by
    intro e h1 h2 h3 h4
    constructor
    · rw [pd.hmem_DP_iff]; push Not
      exact ⟨fun h => (h1 h).elim, fun h => (h3 h).elim, fun h => (h2 h).elim, fun h => (h4 h).elim⟩
    · rw [pd.hmem_DP_iff, M.α_invol]; push Not
      exact ⟨fun h => (h3 h).elim, fun h => (h1 h).elim, fun h => (h4 h).elim, fun h => (h2 h).elim⟩
  let vertSec : M.Vertex → Fin pd.k := fun v => pd.faceSec (M.faceOf (orbitOf_surjective M.σ v).choose)
  have hdart_vertSec : ∀ (v : M.Vertex), v ≠ a → v ≠ b → v ∉ U →
      ∀ d : D, M.vertOf d = v → pd.faceSec (M.faceOf d) = vertSec v := by
    intro v hva hvb hvU d hd
    exact pd.hint_same_sec v hva hvb hvU d _ hd (orbitOf_surjective M.σ v).choose_spec
  have hord_edge_vertSec_src : ∀ (e : M.FwdDarts),
      M.src e ≠ a → M.src e ≠ b → M.src e ∉ U → pd.faceSec (M.faceOf e.1) = vertSec (M.src e) :=
    fun e h1 h2 h3 => hdart_vertSec (M.src e) h1 h2 h3 e.1 rfl
  have hord_edge_vertSec_tgt : ∀ (e : M.FwdDarts),
      M.src e ≠ a → M.src e ≠ b → M.tgt e ≠ a → M.tgt e ≠ b → M.tgt e ∉ U →
      pd.faceSec (M.faceOf e.1) = vertSec (M.tgt e) := fun e h1 h2 h3 h4 h5 => by
    rw [pd.hnonPillar_sec e.1 (hord_notDP e h1 h2 h3 h4).1]
    exact hdart_vertSec (M.tgt e) h3 h4 h5 (M.α e.1) rfl
  have hsec_bdry : ∀ (i m : Fin pd.k), vp m ≠ b →
      ∀ d : D, M.vertOf d = vp m → d ∉ pd.DP → pd.faceSec (M.faceOf d) = i →
      m = i ∨ m = finSucc pd.hkpos i := by
    intro i m hnb d hdv hnd hsec
    rcases hU_dart_sec m hnb d hdv hnd with h1 | h1
    · right; rw [← finSucc_finPred pd.hkpos m, h1.symm.trans hsec]
    · left; exact h1.symm.trans hsec
  let colB : M.Vertex → Bool := fun v =>
    if v = a ∨ v = b then true
    else if v ∈ U then decide (∃ m : Fin pd.k, blueU = some m ∧ v = vp m)
    else decide (pot (vertSec v) v = ℓ (vertSec v))
  have hcol_a : colB a = true := by simp [colB]
  have hcol_b : colB b = true := by simp [colB]
  have hcol_U_iff : ∀ v ∈ U, colB v = true ↔ ∃ m : Fin pd.k, blueU = some m ∧ v = vp m := by
    intro v hvU
    have hva : v ≠ a := fun h => ha_notU (h ▸ hvU)
    have hvb : v ≠ b := fun h => hb_notU (h ▸ hvU)
    simp only [colB, hva, hvb, or_self, ↓reduceIte, hvU, decide_eq_true_eq]
  have hcol_int_iff : ∀ v : M.Vertex, v ≠ a → v ≠ b → v ∉ U →
      (colB v = true ↔ pot (vertSec v) v = ℓ (vertSec v)) := by
    intro v hva hvb hvU
    simp only [colB, hva, hvb, or_self, ↓reduceIte, hvU, decide_eq_true_eq]
  refine ⟨fun v => if colB v then 1 else 0,
    isAcyclicColoring_two_of_no_mono_dirCycle M hS colB ?_,
    by simp [hcol_a], by simp [hcol_b]⟩
  intro bcol cyc hcyc hall
  obtain ⟨v₀, w, hsc, hfwd, hmap⟩ := isDirCycle_to_simpleCircuit hcyc
  have hlen3 := simpleForwardCircuit_length_ge_three M hS hsc hfwd
  have hpos : 0 < w.length := by omega
  have hcol_k : ∀ j : Fin w.length, colB (stepSrc M.src M.tgt (w.get j)) = bcol := fun j =>
    hall _ (hmap ▸ List.mem_map.mpr ⟨w.get j, List.get_mem _ _, rfl⟩)
  cases bcol
  · -- Red (`false`): every vertex avoids `{a, b}`.
    by_cases hex_int : ∃ j : Fin w.length, stepSrc M.src M.tgt (w.get j) ∉ U
    · obtain ⟨j, hjU⟩ := hex_int
      have hps := simpleForwardCircuit_pred_succ M hS hsc hfwd j
      set v := stepSrc M.src M.tgt (w.get j)
      set i := vertSec v
      set j_prev : Fin w.length := ⟨(j.1 + w.length - 1) % w.length, Nat.mod_lt _ hpos⟩
      set j_next : Fin w.length := ⟨(j.1 + 1) % w.length, Nat.mod_lt _ hpos⟩
      have hne_ab : ∀ r : Fin w.length,
          stepSrc M.src M.tgt (w.get r) ≠ a ∧ stepSrc M.src M.tgt (w.get r) ≠ b := fun r => by
        have hc := hcol_k r
        exact ⟨fun h => by rw [h, hcol_a] at hc; exact Bool.noConfusion hc,
          fun h => by rw [h, hcol_b] at hc; exact Bool.noConfusion hc⟩
      have hsec_in : pd.faceSec (M.faceOf (w.get j_prev).1.1) = i := by
        have := hord_edge_vertSec_tgt (w.get j_prev).1
          (by rw [hps.2.2.1]; exact (hne_ab j_prev).1)
          (by rw [hps.2.2.1]; exact (hne_ab j_prev).2)
          (by rw [hps.1]; exact (hne_ab j).1)
          (by rw [hps.1]; exact (hne_ab j).2)
          (by rw [hps.1]; exact hjU)
        rwa [hps.1] at this
      have hsec_out : pd.faceSec (M.faceOf (w.get j).1.1) = i := by
        have := hord_edge_vertSec_src (w.get j).1
          (by rw [hps.2.1]; exact (hne_ab j).1)
          (by rw [hps.2.1]; exact (hne_ab j).2)
          (by rw [hps.2.1]; exact hjU)
        rwa [hps.2.1] at this
      have he1 := hpot_arc i (w.get j_prev).1
        (by rw [hps.2.2.1]; exact (hne_ab j_prev).1)
        (by rw [hps.2.2.1]; exact (hne_ab j_prev).2)
        (by rw [hps.1]; exact (hne_ab j).1)
        (by rw [hps.1]; exact (hne_ab j).2)
        hsec_in
      have he2 := hpot_arc i (w.get j).1
        (by rw [hps.2.1]; exact (hne_ab j).1)
        (by rw [hps.2.1]; exact (hne_ab j).2)
        (by rw [hps.2.2.2.1]; exact (hne_ab j_next).1)
        (by rw [hps.2.2.2.1]; exact (hne_ab j_next).2)
        hsec_out
      rw [hps.1, hps.2.2.1] at he1
      rw [hps.2.1, hps.2.2.2.1] at he2
      have hred_pot : ∀ (r : Fin w.length) (d : D),
          M.vertOf d = stepSrc M.src M.tgt (w.get r) → d ∉ pd.DP →
          pd.faceSec (M.faceOf d) = i → pot i (stepSrc M.src M.tgt (w.get r)) ≠ ℓ i := by
        intro r d hdv hnd hds
        have hcr := hcol_k r
        have hra := (hne_ab r).1; have hrb := (hne_ab r).2
        by_cases hrU : stepSrc M.src M.tgt (w.get r) ∈ U
        · obtain ⟨m, hm_eq, hm_nb⟩ := hU_to_fin _ hrU
          have hbm : blueU ≠ some m := fun hEq => by
            have htr := (hcol_U_iff _ hrU).mpr ⟨m, hEq, hm_eq.symm⟩
            rw [hcr] at htr; exact Bool.noConfusion htr
          have hbd := hsec_bdry i m hm_nb d (hdv.trans hm_eq.symm) hnd hds
          rw [← hm_eq]
          exact hred_bdry i m hm_nb hbd hbm
        · have hsec_r : vertSec (stepSrc M.src M.tgt (w.get r)) = i := by
            rw [← hdart_vertSec _ hra hrb hrU d hdv, hds]
          intro heq_p
          have htr := (hcol_int_iff _ hra hrb hrU).mpr (by rw [hsec_r]; exact heq_p)
          rw [hcr] at htr; exact Bool.noConfusion htr
      have hnd_in := hord_notDP (w.get j_prev).1
        (by rw [hps.2.2.1]; exact (hne_ab j_prev).1) (by rw [hps.2.2.1]; exact (hne_ab j_prev).2)
        (by rw [hps.1]; exact (hne_ab j).1) (by rw [hps.1]; exact (hne_ab j).2)
      have hnd_out := hord_notDP (w.get j).1
        (by rw [hps.2.1]; exact (hne_ab j).1) (by rw [hps.2.1]; exact (hne_ab j).2)
        (by rw [hps.2.2.2.1]; exact (hne_ab j_next).1) (by rw [hps.2.2.2.1]; exact (hne_ab j_next).2)
      have hp_prev := hred_pot j_prev (w.get j_prev).1.1 hps.2.2.1 hnd_in.1 hsec_in
      have hp_cur := hred_pot j (w.get j).1.1 hps.2.1 hnd_out.1 hsec_out
      have hp_next := hred_pot j_next (M.α (w.get j).1.1) hps.2.2.2.1 hnd_out.2
        (by rw [← pd.hnonPillar_sec _ hnd_out.1]; exact hsec_out)
      have hv_eq : pot i v = pot i (stepSrc M.src M.tgt (w.get j_prev)) + 1 := by rw [← he1]; ring
      have hn_eq : pot i (stepSrc M.src M.tgt (w.get j_next)) =
          pot i (stepSrc M.src M.tgt (w.get j_prev)) + 1 + 1 := by rw [← hv_eq, ← he2]; ring
      rcases zmod3_consecutive_hits (pot i (stepSrc M.src M.tgt (w.get j_prev))) (ℓ i) with h | h | h
      · exact hp_prev h
      · exact hp_cur (hv_eq.trans h)
      · exact hp_next (hn_eq.trans h)
    · push Not at hex_int
      refine hno_U_cyc cyc hcyc fun x hx => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (hmap.symm ▸ hx)
      obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hs
      have hjU : stepSrc M.src M.tgt (w.get j) ∈ U := hex_int j
      obtain ⟨m, hm_eq, hm_nb⟩ := hU_to_fin _ hjU
      refine ⟨m, hm_eq, hm_nb, fun hEq => ?_⟩
      have htr := (hcol_U_iff _ hjU).mpr ⟨m, hEq, hm_eq.symm⟩
      rw [hcol_k j] at htr; exact Bool.noConfusion htr
  · -- Blue (`true`): check that NO interior vertex `v ∉ {a, b} ∪ U` can lie on `w`!
    have hno_int : ∀ j : Fin w.length,
        stepSrc M.src M.tgt (w.get j) = a ∨ stepSrc M.src M.tgt (w.get j) = b ∨
        stepSrc M.src M.tgt (w.get j) ∈ U := by
      intro j
      by_contra hnot; push Not at hnot
      rcases hnot with ⟨hja, hjb, hjU⟩
      have hps := simpleForwardCircuit_pred_succ M hS hsc hfwd j
      set v := stepSrc M.src M.tgt (w.get j)
      set i := vertSec v
      set j_prev : Fin w.length := ⟨(j.1 + w.length - 1) % w.length, Nat.mod_lt _ hpos⟩
      set j_next : Fin w.length := ⟨(j.1 + 1) % w.length, Nat.mod_lt _ hpos⟩
      have hpv : pot i v = ℓ i := (hcol_int_iff v hja hjb hjU).mp (hcol_k j)
      have hnbr_in_pole : ∀ (r : Fin w.length) (e : M.FwdDarts),
          (M.src e = stepSrc M.src M.tgt (w.get r) ∧ M.tgt e = v) ∨
          (M.src e = v ∧ M.tgt e = stepSrc M.src M.tgt (w.get r)) →
          stepSrc M.src M.tgt (w.get r) = a ∨ stepSrc M.src M.tgt (w.get r) = b := by
        intro r e hed
        by_contra hnp; push Not at hnp
        have hsec_e : pd.faceSec (M.faceOf e.1) = i := by
          rcases hed with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · have := hord_edge_vertSec_tgt e (hs.symm ▸ hnp.1) (hs.symm ▸ hnp.2)
              (ht.symm ▸ hja) (ht.symm ▸ hjb) (ht.symm ▸ hjU)
            rwa [ht] at this
          · have := hord_edge_vertSec_src e (hs.symm ▸ hja) (hs.symm ▸ hjb) (hs.symm ▸ hjU)
            rwa [hs] at this
        have hpot_e : pot i (M.tgt e) - pot i (M.src e) = 1 := by
          rcases hed with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · exact hpot_arc i e (hs.symm ▸ hnp.1) (hs.symm ▸ hnp.2) (ht.symm ▸ hja) (ht.symm ▸ hjb) hsec_e
          · exact hpot_arc i e (hs.symm ▸ hja) (hs.symm ▸ hjb) (ht.symm ▸ hnp.1) (ht.symm ▸ hnp.2) hsec_e
        have hpot_r : pot i (stepSrc M.src M.tgt (w.get r)) = ℓ i := by
          have hcr := hcol_k r
          by_cases hrU : stepSrc M.src M.tgt (w.get r) ∈ U
          · obtain ⟨m₀, hbu, hcr_eq⟩ := (hcol_U_iff _ hrU).mp hcr
            obtain ⟨hm0_nb, _, hℓ0, hℓp⟩ := hblueU_spec m₀ hbu
            have hnd_e : e.1 ∉ pd.DP ∧ M.α e.1 ∉ pd.DP := by
              rcases hed with ⟨hs, ht⟩ | ⟨hs, ht⟩
              · exact hord_notDP e (hs.symm ▸ hnp.1) (hs.symm ▸ hnp.2) (ht.symm ▸ hja) (ht.symm ▸ hjb)
              · exact hord_notDP e (hs.symm ▸ hja) (hs.symm ▸ hjb) (ht.symm ▸ hnp.1) (ht.symm ▸ hnp.2)
            have hsec_m0 : i = finPred pd.hkpos m₀ ∨ i = m₀ := by
              rcases hed with ⟨hs, _⟩ | ⟨_, ht⟩
              · have h := hU_dart_sec m₀ hm0_nb e.1 (hs.trans hcr_eq) hnd_e.1
                rwa [hsec_e] at h
              · have h := hU_dart_sec m₀ hm0_nb (M.α e.1) (ht.trans hcr_eq) hnd_e.2
                rwa [← pd.hnonPillar_sec e.1 hnd_e.1, hsec_e] at h
            rw [hcr_eq]
            rcases hsec_m0 with hi | hi
            · rw [hi]; exact hℓp.symm
            · rw [hi]; exact hℓ0.symm
          · have hnd_e : e.1 ∉ pd.DP ∧ M.α e.1 ∉ pd.DP := by
              rcases hed with ⟨hs, ht⟩ | ⟨hs, ht⟩
              · exact hord_notDP e (hs.symm ▸ hnp.1) (hs.symm ▸ hnp.2) (ht.symm ▸ hja) (ht.symm ▸ hjb)
              · exact hord_notDP e (hs.symm ▸ hja) (hs.symm ▸ hjb) (ht.symm ▸ hnp.1) (ht.symm ▸ hnp.2)
            have hsec_r : vertSec (stepSrc M.src M.tgt (w.get r)) = i := by
              rcases hed with ⟨hs, _⟩ | ⟨_, ht⟩
              · rw [← hdart_vertSec _ hnp.1 hnp.2 hrU e.1 hs, hsec_e]
              · rw [← hdart_vertSec _ hnp.1 hnp.2 hrU (M.α e.1) ht, ← pd.hnonPillar_sec e.1 hnd_e.1, hsec_e]
            have hp := (hcol_int_iff _ hnp.1 hnp.2 hrU).mp hcr
            rwa [hsec_r] at hp
        rcases hed with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · rw [hs, ht, hpv, hpot_r, sub_self] at hpot_e; exact zmod3_zero_ne_one hpot_e
        · rw [hs, ht, hpv, hpot_r, sub_self] at hpot_e; exact zmod3_zero_ne_one hpot_e
      have hp_pole := hnbr_in_pole j_prev (w.get j_prev).1 (Or.inl ⟨hps.2.2.1, hps.1⟩)
      have hn_pole := hnbr_in_pole j_next (w.get j).1 (Or.inr ⟨hps.2.1, hps.2.2.2.1⟩)
      have hne_pn : stepSrc M.src M.tgt (w.get j_prev) ≠ stepSrc M.src M.tgt (w.get j_next) := by
        rw [← hps.2.2.1, ← hps.2.2.2.1]; exact hps.2.2.2.2.1
      rcases hp_pole with hpa | hpb <;> rcases hn_pole with hna | hnb
      · exact hne_pn (hpa.trans hna.symm)
      · exact hjU ((hU_def v).mpr
          ⟨⟨(w.get j_prev).1.1, hps.2.2.1.trans hpa, hps.1⟩,
           ⟨M.α (w.get j).1.1, hps.2.2.2.1.trans hnb, by rw [M.α_invol]; exact hps.2.1⟩⟩)
      · exact hjU ((hU_def v).mpr
          ⟨⟨M.α (w.get j).1.1, hps.2.2.2.1.trans hna, by rw [M.α_invol]; exact hps.2.1⟩,
           ⟨(w.get j_prev).1.1, hps.2.2.1.trans hpb, hps.1⟩⟩)
      · exact hne_pn (hpb.trans hnb.symm)
    cases hbu : blueU with
    | none =>
      have hsub : (w.map (stepSrc M.src M.tgt)).toFinset ⊆ ({a, b} : Finset M.Vertex) := by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hs
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hno_int j with h | h | hjU
        · exact Or.inl h
        · exact Or.inr h
        · exfalso
          obtain ⟨m, hm, _⟩ := (hcol_U_iff _ hjU).mp (hcol_k j)
          rw [hbu] at hm; cases hm
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hsc.2.2.1, List.length_map] at hcard
      have hle2 : ({a, b} : Finset M.Vertex).card ≤ 2 := Finset.card_le_two
      omega
    | some m₀ =>
      obtain ⟨_, hall_nb, _, _⟩ := hblueU_spec m₀ hbu
      have hsub : (w.map (stepSrc M.src M.tgt)).toFinset ⊆ ({a, b, vp m₀} : Finset M.Vertex) := by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hs
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hno_int j with h | h | hjU
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · obtain ⟨m, hm, hvpm⟩ := (hcol_U_iff _ hjU).mp (hcol_k j)
          rw [hbu] at hm
          exact Or.inr (Or.inr (hvpm.trans (congrArg vp (Option.some.inj hm.symm))))
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hsc.2.2.1, List.length_map] at hcard
      have hle3 : ({a, b, vp m₀} : Finset M.Vertex).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
      have hlen_eq3 : w.length = 3 := by omega
      have heq_set : (w.map (stepSrc M.src M.tgt)).toFinset = {a, b, vp m₀} :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [List.toFinset_card_of_nodup hsc.2.2.1, List.length_map, hlen_eq3]; exact hle3)
      have ha_mem : a ∈ w.map (stepSrc M.src M.tgt) :=
        List.mem_toFinset.mp (heq_set.symm ▸ Finset.mem_insert_self a _)
      obtain ⟨ka, hka⟩ := List.mem_iff_get.mp ha_mem
      let ka' : Fin w.length := ⟨ka.1, by simpa using ka.2⟩
      have hka_v : stepSrc M.src M.tgt (w.get ka') = a := by
        simpa [ka', List.get_eq_getElem] using hka
      have hps := simpleForwardCircuit_pred_succ M hS hsc hfwd ka'
      set kp : Fin w.length := ⟨(ka'.1 + w.length - 1) % w.length, Nat.mod_lt _ hpos⟩
      set kn : Fin w.length := ⟨(ka'.1 + 1) % w.length, Nat.mod_lt _ hpos⟩
      have hkp_in : stepSrc M.src M.tgt (w.get kp) = b ∨ stepSrc M.src M.tgt (w.get kp) = vp m₀ := by
        have hm := hsub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w.get kp, List.get_mem _ _, rfl⟩))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (hps.2.2.2.2.2.1 (hps.2.2.1.trans (h.trans hka_v.symm))).elim
        · exact Or.inl h
        · exact Or.inr h
      have hkn_in : stepSrc M.src M.tgt (w.get kn) = b ∨ stepSrc M.src M.tgt (w.get kn) = vp m₀ := by
        have hm := hsub (List.mem_toFinset.mpr (List.mem_map.mpr ⟨w.get kn, List.get_mem _ _, rfl⟩))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (hps.2.2.2.2.2.2 (hps.2.2.2.1.trans (h.trans hka_v.symm))).elim
        · exact Or.inl h
        · exact Or.inr h
      have hno_ab : ∀ d : D, ¬ (M.vertOf d = a ∧ M.vertOf (M.α d) = b) := fun d ⟨h1, h2⟩ => by
        obtain ⟨j, hj⟩ := pd.hp_surj d h1 (Or.inl h2)
        exact hall_nb j (by rw [hj]; exact h2)
      have hne_pn : stepSrc M.src M.tgt (w.get kp) ≠ stepSrc M.src M.tgt (w.get kn) := by
        rw [← hps.2.2.1, ← hps.2.2.2.1]; exact hps.2.2.2.2.1
      rcases hkp_in with hpb | hpv <;> rcases hkn_in with hnb | hnv
      · exact hne_pn (hpb.trans hnb.symm)
      · exact hno_ab (M.α (w.get kp).1.1)
          ⟨hps.1.trans hka_v, by rw [M.α_invol]; exact hps.2.2.1.trans hpb⟩
      · exact hno_ab (w.get ka').1.1
          ⟨hps.2.1.trans hka_v, hps.2.2.2.1.trans hnb⟩
      · exact hne_pn (hpv.trans hnv.symm)

/-- **Multi-Pillar Sector Decomposition & 2-Dicoloring Theorem (`planar_multi_pillar_two_dicoloring`):**
In any connected planar simple oriented map `M` with two distinct poles `a, b` and `k ≥ 2`
length-1/length-2 pillars between `a` and `b`, every face belongs to a unique sector
`faceSec : M.Face → Fin k` bounded by consecutive pillars, each sector has a `ZMod 3` potential
off `{a, b}`, and `M` has an acyclic 2-coloring with both poles blue (including the
single-rim-vertex blue-switch when `|U| ≥ 3`, no edge `ab`, and `D[U]` contains a directed rim cycle). -/
theorem planar_multi_pillar_two_dicoloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (a b : M.Vertex) (hab : a ≠ b)
    (U : Finset M.Vertex)
    (hU_def : ∀ v : M.Vertex, v ∈ U ↔
      (∃ d₁ : D, M.vertOf d₁ = a ∧ M.vertOf (M.α d₁) = v) ∧
      (∃ d₂ : D, M.vertOf d₂ = b ∧ M.vertOf (M.α d₂) = v))
    (hpillar_ge2 : 2 ≤ (Finset.univ.filter fun d : D =>
      M.vertOf d = a ∧ (M.vertOf (M.α d) = b ∨ M.vertOf (M.α d) ∈ U)).card)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      FaceIncident M.toCombMap a f ∨ FaceIncident M.toCombMap b f) :
    ∃ col : M.Vertex → Fin 2,
      (M.toDigraph hS).IsAcyclicColoring 2 col ∧ col a = 1 ∧ col b = 1 := by
  obtain ⟨pd⟩ := exists_multi_pillar_data M hconn hP hS a b hab U hU_def hpillar_ge2
  obtain ⟨pot, hpot_arc⟩ := exists_sector_potentials M hconn hP a b hab U pd hdef
  let k := pd.k
  have hk2 : 2 ≤ k := pd.hk2
  have hkpos : 0 < k := pd.hkpos
  let succK : Fin k → Fin k := finSucc hkpos
  let predK : Fin k → Fin k := finPred hkpos
  have hsucc_pred : ∀ i : Fin k, succK (predK i) = i := finSucc_finPred hkpos
  have hpred_succ : ∀ i : Fin k, predK (succK i) = i := finPred_finSucc hkpos
  let vp : Fin k → M.Vertex := fun i => M.vertOf (M.α (pd.p i))
  have ha_notU : a ∉ U := fun h => by
    obtain ⟨⟨d₁, h1, h2⟩, _⟩ := (hU_def a).mp h; exact hS.1 d₁ (h1.trans h2.symm)
  have hU_dart_sec : ∀ (m : Fin k), vp m ≠ b → ∀ d : D, M.vertOf d = vp m → d ∉ pd.DP →
      pd.faceSec (M.faceOf d) = predK m ∨ pd.faceSec (M.faceOf d) = m := by
    intro m hnb d hdv hnd
    have horb_m := orbitPowBijection M.σ (M.α (pd.p m))
    obtain ⟨rm, hrm⟩ := (horb_m.2.2 (pd.qMid m hnb)).mp (pd.hqMid_s m hnb)
    exact (pd.hcommon_sec m hnb rm hrm).2.2 d hdv hnd
  have hord_notDP : ∀ e : M.FwdDarts, M.src e ≠ a → M.src e ≠ b → M.tgt e ≠ a → M.tgt e ≠ b →
      e.1 ∉ pd.DP ∧ M.α e.1 ∉ pd.DP := by
    intro e h1 h2 h3 h4
    constructor
    · rw [pd.hmem_DP_iff]; push Not
      exact ⟨fun h => (h1 h).elim, fun h => (h3 h).elim, fun h => (h2 h).elim, fun h => (h4 h).elim⟩
    · rw [pd.hmem_DP_iff, M.α_invol]; push Not
      exact ⟨fun h => (h3 h).elim, fun h => (h1 h).elim, fun h => (h4 h).elim, fun h => (h2 h).elim⟩
  have hU_adj_consec : ∀ (m n : Fin k) (e : M.FwdDarts),
      vp m ≠ b → vp n ≠ b → M.src e = vp m → M.tgt e = vp n →
      (n = succK m ∧ (pd.faceSec (M.faceOf e.1) = m ∨ k = 2)) ∨
      (m = succK n ∧ (pd.faceSec (M.faceOf e.1) = n ∨ k = 2)) := by
    intro m n e hmb hnb hsm htn
    have hmn : m ≠ n := fun h => hS.1 e.1 (hsm.trans ((congrArg vp h).trans htn.symm))
    have hma : vp m ≠ a := fun h => ha_notU (h ▸ (pd.hp_tgt m).resolve_left hmb)
    have hna : vp n ≠ a := fun h => ha_notU (h ▸ (pd.hp_tgt n).resolve_left hnb)
    have hnd := hord_notDP e (hsm.symm ▸ hma) (hsm.symm ▸ hmb) (htn.symm ▸ hna) (htn.symm ▸ hnb)
    have hsec_eq : pd.faceSec (M.faceOf e.1) = pd.faceSec (M.faceOf (M.α e.1)) := pd.hnonPillar_sec e.1 hnd.1
    have hm_sec := hU_dart_sec m hmb e.1 hsm hnd.1
    have hn_sec := hU_dart_sec n hnb (M.α e.1) htn hnd.2
    rw [← hsec_eq] at hn_sec
    rcases hm_sec with h1 | h1 <;> rcases hn_sec with h2 | h2
    · exfalso
      have heq : predK m = predK n := h1.symm.trans h2
      exact hmn (by rw [← hsucc_pred m, ← hsucc_pred n, heq])
    · right
      have hm_eq : m = succK n := by rw [← hsucc_pred m, h1.symm.trans h2]
      exact ⟨hm_eq, Or.inl h2⟩
    · left
      have hn_eq : n = succK m := by rw [← hsucc_pred n, h2.symm.trans h1]
      exact ⟨hn_eq, Or.inl h1⟩
    · exact (hmn (h1.symm.trans h2)).elim
  have hno_path_cyc : ∀ (m_skip : Fin k),
      ∀ cyc : List M.Vertex,
        IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) (isSimpleMap_loopless M hS)) cyc →
        ¬ (∀ v ∈ cyc, ∃ m : Fin k, vp m = v ∧ vp m ≠ b ∧ m ≠ m_skip) := by
    intro m_skip cyc hcyc hall
    obtain ⟨v₀, w, hsc, hfwd, hmap⟩ := isDirCycle_to_simpleCircuit hcyc
    have hlen3 := simpleForwardCircuit_length_ge_three M hS hsc hfwd
    have hpos : 0 < w.length := by omega
    have hm_of : ∀ j : Fin w.length, ∃ m : Fin k, vp m = stepSrc M.src M.tgt (w.get j) ∧
        vp m ≠ b ∧ m ≠ m_skip := fun j =>
      hall _ (hmap ▸ List.mem_map.mpr ⟨w.get j, List.get_mem _ _, rfl⟩)
    let mOf : Fin w.length → Fin k := fun j => (hm_of j).choose
    have hmOf_v : ∀ j, vp (mOf j) = stepSrc M.src M.tgt (w.get j) := fun j => (hm_of j).choose_spec.1
    have hmOf_nb : ∀ j, vp (mOf j) ≠ b := fun j => (hm_of j).choose_spec.2.1
    have hmOf_ne : ∀ j, mOf j ≠ m_skip := fun j => (hm_of j).choose_spec.2.2
    let rank : Fin k → ℕ := fun m => (m.1 + k - m_skip.1) % k
    have hrank_pos : ∀ m : Fin k, m ≠ m_skip → 1 ≤ rank m ∧ rank m < k := by
      intro m hne
      have hm_lt : m.1 < k := m.2
      have hms_lt : m_skip.1 < k := m_skip.2
      have hlt : rank m < k := Nat.mod_lt _ hkpos
      refine ⟨?_, hlt⟩
      by_contra h0
      dsimp only [rank] at h0
      have hmod0 : (m.1 + k - m_skip.1) % k = 0 := by omega
      apply hne; apply Fin.ext
      by_cases hge : m_skip.1 ≤ m.1
      · have h1 : (m.1 + k - m_skip.1) % k = m.1 - m_skip.1 := by
          rw [show m.1 + k - m_skip.1 = (m.1 - m_skip.1) + k by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        rw [h1] at hmod0; omega
      · have h1 : (m.1 + k - m_skip.1) % k = m.1 + k - m_skip.1 := Nat.mod_eq_of_lt (by omega)
        rw [h1] at hmod0; omega
    have hrank_succ : ∀ m : Fin k, m ≠ m_skip → succK m ≠ m_skip → rank (succK m) = rank m + 1 := by
      intro m hne1 hne2
      have hm_lt := m.2; have hms_lt := m_skip.2
      have h1 := hrank_pos m hne1
      have h2 := hrank_pos (succK m) hne2
      have hmod : rank (succK m) = (rank m + 1) % k := by
        dsimp only [rank, succK, finSucc]
        have heq1 : ((m.1 + 1) % k + k - m_skip.1) % k = (m.1 + 1 + k - m_skip.1) % k := by
          by_cases hlt : m.1 + 1 < k
          · rw [Nat.mod_eq_of_lt hlt]
          · rw [show m.1 + 1 = k by omega, Nat.mod_self, Nat.zero_add,
              show k + k - m_skip.1 = (k - m_skip.1) + k by omega, Nat.add_mod_right]
        rw [heq1, Nat.mod_add_mod, show m.1 + k - m_skip.1 + 1 = m.1 + 1 + k - m_skip.1 by omega]
      rw [hmod] at h2 ⊢
      by_cases hlt : rank m + 1 < k
      · exact Nat.mod_eq_of_lt hlt
      · rw [show rank m + 1 = k by omega, Nat.mod_self] at h2; omega
    obtain ⟨j₀, _, hj₀_min⟩ := (Finset.univ : Finset (Fin w.length)).exists_min_image
      (fun j => rank (mOf j)) ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    have hps := simpleForwardCircuit_pred_succ M hS hsc hfwd j₀
    set jp : Fin w.length := ⟨(j₀.1 + w.length - 1) % w.length, Nat.mod_lt _ hpos⟩
    set jn : Fin w.length := ⟨(j₀.1 + 1) % w.length, Nat.mod_lt _ hpos⟩
    have hadj_p := hU_adj_consec (mOf jp) (mOf j₀) (w.get jp).1 (hmOf_nb jp) (hmOf_nb j₀)
      (hps.2.2.1.trans (hmOf_v jp).symm) (hps.1.trans (hmOf_v j₀).symm)
    have hadj_n := hU_adj_consec (mOf j₀) (mOf jn) (w.get j₀).1 (hmOf_nb j₀) (hmOf_nb jn)
      (hps.2.1.trans (hmOf_v j₀).symm) (hps.2.2.2.1.trans (hmOf_v jn).symm)
    have hmin_p : rank (mOf j₀) ≤ rank (mOf jp) := hj₀_min jp (Finset.mem_univ _)
    have hmin_n : rank (mOf j₀) ≤ rank (mOf jn) := hj₀_min jn (Finset.mem_univ _)
    have hp_eq : mOf jp = succK (mOf j₀) := by
      rcases hadj_p with ⟨h1, _⟩ | ⟨h1, _⟩
      · exfalso
        have hrs := hrank_succ (mOf jp) (hmOf_ne jp) (h1.symm ▸ hmOf_ne j₀)
        rw [← h1] at hrs; omega
      · exact h1
    have hn_eq : mOf jn = succK (mOf j₀) := by
      rcases hadj_n with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact h1
      · exfalso
        have hrs := hrank_succ (mOf jn) (hmOf_ne jn) (h1.symm ▸ hmOf_ne j₀)
        rw [← h1] at hrs; omega
    have hne_pn : stepSrc M.src M.tgt (w.get jp) ≠ stepSrc M.src M.tgt (w.get jn) := by
      rw [← hps.2.2.1, ← hps.2.2.2.1]; exact hps.2.2.2.2.1
    exact hne_pn ((hmOf_v jp).symm.trans ((congrArg vp (hp_eq.trans hn_eq.symm)).trans (hmOf_v jn)))
  by_cases hU_cyc : ∃ cyc : List M.Vertex,
      IsDirCycle (flipDigraph M.src M.tgt (fun _ => false) (isSimpleMap_loopless M hS)) cyc ∧
      (∀ v ∈ cyc, ∃ m : Fin k, vp m = v ∧ vp m ≠ b)
  · -- **RIM-CYCLE SWITCH CASE:**
    have hall_nb : ∀ j : Fin k, vp j ≠ b := by
      intro j hjb
      obtain ⟨cyc, hcyc, hall⟩ := hU_cyc
      refine hno_path_cyc j cyc hcyc fun v hv => ?_
      obtain ⟨m, hmv, hmnb⟩ := hall v hv
      exact ⟨m, hmv, hmnb, fun heq => hmnb (heq ▸ hjb)⟩
    have hk3 : 3 ≤ k := by
      obtain ⟨cyc, hcyc, hall⟩ := hU_cyc
      obtain ⟨_, w, hsc, hfwd, hmap⟩ := isDirCycle_to_simpleCircuit hcyc
      have hlen3 := simpleForwardCircuit_length_ge_three M hS hsc hfwd
      have hsub : cyc.toFinset ⊆ Finset.univ.image vp := fun v hv => by
        obtain ⟨m, hmv, _⟩ := hall v (List.mem_toFinset.mp hv)
        exact Finset.mem_image.mpr ⟨m, Finset.mem_univ _, hmv⟩
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup (hmap ▸ hsc.2.2.1), ← hmap, List.length_map] at hcard
      have himg : (Finset.univ.image vp).card ≤ k := by
        calc (Finset.univ.image vp).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_image_le
          _ = k := by simp
      omega
    let m0 : Fin k := ⟨0, hkpos⟩
    obtain ⟨cyc, hcyc, hall⟩ := hU_cyc
    obtain ⟨_, w, hsc, hfwd, hmap⟩ := isDirCycle_to_simpleCircuit hcyc
    have hm0_in : vp m0 ∈ w.map (stepSrc M.src M.tgt) := by
      by_contra hnot
      refine hno_path_cyc m0 cyc hcyc fun v hv => ?_
      obtain ⟨m, hmv, hmnb⟩ := hall v hv
      exact ⟨m, hmv, hmnb, fun heq => hnot (hmap.symm ▸ (heq ▸ hmv.symm ▸ hv))⟩
    obtain ⟨j0, hj0⟩ := List.mem_iff_get.mp hm0_in
    let j0' : Fin w.length := ⟨j0.1, by simpa using j0.2⟩
    have hj0_v : stepSrc M.src M.tgt (w.get j0') = vp m0 := by
      simpa [j0', List.get_eq_getElem] using hj0
    have hps := simpleForwardCircuit_pred_succ M hS hsc hfwd j0'
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hsc.1
    set jp : Fin w.length := ⟨(j0'.1 + w.length - 1) % w.length, Nat.mod_lt _ hpos⟩
    set jn : Fin w.length := ⟨(j0'.1 + 1) % w.length, Nat.mod_lt _ hpos⟩
    obtain ⟨mp, hmp_v, hmp_nb⟩ := hall _ (hmap ▸ List.mem_map.mpr ⟨w.get jp, List.get_mem _ _, rfl⟩)
    obtain ⟨mn, hmn_v, hmn_nb⟩ := hall _ (hmap ▸ List.mem_map.mpr ⟨w.get jn, List.get_mem _ _, rfl⟩)
    have hadj_p := hU_adj_consec mp m0 (w.get jp).1 hmp_nb (hall_nb m0)
      (hps.2.2.1.trans hmp_v.symm) (hps.1.trans hj0_v)
    have hadj_n := hU_adj_consec m0 mn (w.get j0').1 (hall_nb m0) hmn_nb
      (hps.2.1.trans hj0_v) (hps.2.2.2.1.trans hmn_v.symm)
    have hne_pn : mp ≠ mn := fun h => by
      have h1 : stepSrc M.src M.tgt (w.get jp) = stepSrc M.src M.tgt (w.get jn) :=
        hmp_v.symm.trans ((congrArg vp h).trans hmn_v)
      rw [← hps.2.2.1, ← hps.2.2.2.1] at h1
      exact hps.2.2.2.2.1 h1
    have hpot_diff_edge : ∀ (s : Fin k) (e : M.FwdDarts) (x y : M.Vertex),
        x ≠ a → x ≠ b → y ≠ a → y ≠ b →
        ((M.src e = x ∧ M.tgt e = y) ∨ (M.src e = y ∧ M.tgt e = x)) →
        pd.faceSec (M.faceOf e.1) = s → pot s x ≠ pot s y := by
      intro s e x y hxa hxb hya hyb hor hsec heq
      rcases hor with ⟨hs, ht⟩ | ⟨hs, ht⟩
      · have h := hpot_arc s e (hs.symm ▸ hxa) (hs.symm ▸ hxb) (ht.symm ▸ hya) (ht.symm ▸ hyb) hsec
        rw [hs, ht, heq, sub_self] at h; exact zmod3_zero_ne_one h
      · have h := hpot_arc s e (hs.symm ▸ hya) (hs.symm ▸ hyb) (ht.symm ▸ hxa) (ht.symm ▸ hxb) hsec
        rw [hs, ht, heq, sub_self] at h; exact zmod3_zero_ne_one h
    have hne_a_all : ∀ j : Fin k, vp j ≠ a := fun j h =>
      ha_notU (h ▸ (pd.hp_tgt j).resolve_left (hall_nb j))
    have hdiff_both : pot m0 (vp (succK m0)) ≠ pot m0 (vp m0) ∧
        pot (predK m0) (vp (predK m0)) ≠ pot (predK m0) (vp m0) := by
      have hne_k2 : k ≠ 2 := by omega
      rcases hadj_p with ⟨hp1, hpsec | hk2'⟩ | ⟨hp1, hpsec | hk2'⟩ <;>
        rcases hadj_n with ⟨hn1, hnsec | hk2''⟩ | ⟨hn1, hnsec | hk2''⟩
      · have hmp_eq : mp = predK m0 := by rw [hp1, hpred_succ]
        refine ⟨hpot_diff_edge m0 (w.get j0').1 (vp (succK m0)) (vp m0)
            (hne_a_all _) (hall_nb _) (hne_a_all _) (hall_nb _)
            (Or.inr ⟨hps.2.1.trans hj0_v, hps.2.2.2.1.trans (hmn_v.symm.trans (congrArg vp hn1))⟩) hnsec,
          hpot_diff_edge (predK m0) (w.get jp).1 (vp (predK m0)) (vp m0)
            (hne_a_all _) (hall_nb _) (hne_a_all _) (hall_nb _)
            (Or.inl ⟨hps.2.2.1.trans (hmp_v.symm.trans (congrArg vp hmp_eq)), hps.1.trans hj0_v⟩)
            (hmp_eq ▸ hpsec)⟩
      · exact (hne_k2 hk2'').elim
      · exfalso
        have h1 : mp = predK m0 := by rw [hp1, hpred_succ]
        have h2 : mn = predK m0 := by rw [hn1, hpred_succ]
        exact hne_pn (h1.trans h2.symm)
      · exact (hne_k2 hk2'').elim
      · exact (hne_k2 hk2').elim
      · exact (hne_k2 hk2').elim
      · exact (hne_k2 hk2').elim
      · exact (hne_k2 hk2').elim
      · exfalso; exact hne_pn (hp1.trans hn1.symm)
      · exact (hne_k2 hk2'').elim
      · have hmn_eq : mn = predK m0 := by rw [hn1, hpred_succ]
        refine ⟨hpot_diff_edge m0 (w.get jp).1 (vp (succK m0)) (vp m0)
            (hne_a_all _) (hall_nb _) (hne_a_all _) (hall_nb _)
            (Or.inl ⟨hps.2.2.1.trans (hmp_v.symm.trans (congrArg vp hp1)), hps.1.trans hj0_v⟩) hpsec,
          hpot_diff_edge (predK m0) (w.get j0').1 (vp (predK m0)) (vp m0)
            (hne_a_all _) (hall_nb _) (hne_a_all _) (hall_nb _)
            (Or.inr ⟨hps.2.1.trans hj0_v, hps.2.2.2.1.trans (hmn_v.symm.trans (congrArg vp hmn_eq))⟩)
            (hmn_eq ▸ hnsec)⟩
      · exact (hne_k2 hk2'').elim
      · exact (hne_k2 hk2').elim
      · exact (hne_k2 hk2').elim
      · exact (hne_k2 hk2').elim
      · exact (hne_k2 hk2').elim
    let ℓ : Fin k → ZMod 3 := fun i =>
      if i = m0 then pot m0 (vp m0)
      else if i = predK m0 then pot (predK m0) (vp m0)
      else (exists_zmod3_avoiding_two (pot i (vp i)) (pot i (vp (succK i)))).choose
    refine verify_multi_pillar_coloring M hS a b U hU_def pd pot hpot_arc (some m0) ℓ ?_ ?_ ?_
    · intro m hm
      have hmm : m = m0 := Option.some.inj hm.symm
      subst hmm
      have hne_mp : predK m0 ≠ m0 := finPred_ne_self hk2 m0
      refine ⟨hall_nb m0, hall_nb, by simp [ℓ]; rfl, by
        change ℓ (predK m0) = pot (predK m0) (vp m0); simp [ℓ, hne_mp]⟩
    · intro i m _ hbd hne_m
      have hm_ne0 : m ≠ m0 := fun h => hne_m (congrArg some h.symm)
      by_cases hi0 : i = m0
      · subst hi0
        simp only [ℓ, ↓reduceIte]
        rcases hbd with rfl | rfl
        · exact (hm_ne0 rfl).elim
        · exact hdiff_both.1
      · by_cases hip : i = predK m0
        · subst hip
          simp only [ℓ, hi0, ↓reduceIte]
          rcases hbd with rfl | hEq
          · exact hdiff_both.2
          · change m = succK (predK m0) at hEq
            rw [hsucc_pred] at hEq; exact (hm_ne0 hEq).elim
        · simp only [ℓ, hi0, hip, ↓reduceIte]
          have hspec := (exists_zmod3_avoiding_two (pot i (vp i)) (pot i (vp (succK i)))).choose_spec
          rcases hbd with rfl | rfl
          · exact hspec.1.symm
          · exact hspec.2.symm
    · intro cyc' hcyc' hall'
      refine hno_path_cyc m0 cyc' hcyc' fun v hv => ?_
      obtain ⟨m, hmv, hmnb, hmne⟩ := hall' v hv
      exact ⟨m, hmv, hmnb, fun h => hmne (congrArg some h.symm)⟩
  · -- **NO DIRECTED CYCLE IN `D[U]`:**
    let ℓ : Fin k → ZMod 3 := fun i =>
      (exists_zmod3_avoiding_two (pot i (vp i)) (pot i (vp (succK i)))).choose
    refine verify_multi_pillar_coloring M hS a b U hU_def pd pot hpot_arc none ℓ
      (fun _ h => nomatch h) ?_ ?_
    · intro i m _ hbd _
      have hspec := (exists_zmod3_avoiding_two (pot i (vp i)) (pot i (vp (succK i)))).choose_spec
      rcases hbd with rfl | rfl
      · exact hspec.1.symm
      · exact hspec.2.symm
    · intro cyc hcyc hall
      exact hU_cyc ⟨cyc, hcyc, fun v hv => by obtain ⟨m, h1, h2, _⟩ := hall v hv; exact ⟨m, h1, h2⟩⟩

/-- **Close-Poles Sector 2-Dicoloring Theorem (`planar_close_poles_two_dicoloring`):**
Unifies all close-pole configurations (`a ≠ b`, either `adj a b` or `∃ u, adj a u ∧ adj b u`)
on any connected planar simple oriented combinatorial map `M` whose defective faces are all
incident to `{a, b}`: yields an exact acyclic 2-coloring with `col a = col b = 1`. -/
theorem planar_close_poles_two_dicoloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (a b : M.Vertex) (hab : a ≠ b)
    (hclose : (∃ d : D, M.vertOf d = a ∧ M.vertOf (M.α d) = b) ∨
      (∃ u : M.Vertex, (∃ d₁ : D, M.vertOf d₁ = a ∧ M.vertOf (M.α d₁) = u) ∧
        (∃ d₂ : D, M.vertOf d₂ = b ∧ M.vertOf (M.α d₂) = u)))
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
      FaceIncident M.toCombMap a f ∨ FaceIncident M.toCombMap b f) :
    ∃ col : M.Vertex → Fin 2,
      (M.toDigraph hS).IsAcyclicColoring 2 col ∧ col a = 1 ∧ col b = 1 := by
  let U : Finset M.Vertex := Finset.univ.filter fun v : M.Vertex =>
    (∃ d₁ : D, M.vertOf d₁ = a ∧ M.vertOf (M.α d₁) = v) ∧
    (∃ d₂ : D, M.vertOf d₂ = b ∧ M.vertOf (M.α d₂) = v)
  have hU_def : ∀ v : M.Vertex, v ∈ U ↔
      (∃ d₁ : D, M.vertOf d₁ = a ∧ M.vertOf (M.α d₁) = v) ∧
      (∃ d₂ : D, M.vertOf d₂ = b ∧ M.vertOf (M.α d₂) = v) := fun v => by simp [U]
  let Pa : Finset D := Finset.univ.filter fun d : D =>
    M.vertOf d = a ∧ (M.vertOf (M.α d) = b ∨ M.vertOf (M.α d) ∈ U)
  by_cases hge2 : 2 ≤ Pa.card
  · exact planar_multi_pillar_two_dicoloring M hconn hP hS a b hab U hU_def hge2 hdef
  · by_cases hadj : ∃ d : D, M.vertOf d = a ∧ M.vertOf (M.α d) = b
    · obtain ⟨d_ab, hda, hdb⟩ := hadj
      have hd_mem : d_ab ∈ Pa := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hda, Or.inl hdb⟩
      have hno_common : ∀ v : M.Vertex,
          ¬ ((∃ d₁ : D, M.vertOf d₁ = a ∧ M.vertOf (M.α d₁) = v) ∧
             (∃ d₂ : D, M.vertOf d₂ = b ∧ M.vertOf (M.α d₂) = v)) := by
        intro v hv
        have hvU : v ∈ U := (hU_def v).mpr hv
        obtain ⟨⟨d₁, hd1a, hd1v⟩, ⟨d₂, hd2b, hd2v⟩⟩ := hv
        have hvb : v ≠ b := fun h => hS.1 d₂ (hd2b.trans (h.symm.trans hd2v.symm))
        have hd1_mem : d₁ ∈ Pa := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1a, Or.inr (hd1v.symm ▸ hvU)⟩
        have hne : d₁ ≠ d_ab := fun h => hvb (hd1v.symm.trans ((congrArg (fun x => M.vertOf (M.α x)) h).trans hdb))
        have h2 : 2 ≤ Pa.card := by
          calc 2 = ({d₁, d_ab} : Finset D).card := (Finset.card_pair hne).symm
            _ ≤ Pa.card := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨hd1_mem, Finset.singleton_subset_iff.mpr hd_mem⟩)
        exact hge2 h2
      exact planar_adjacent_no_common_two_dicoloring M hconn hP hS a b d_ab hda hdb hno_common hdef
    · obtain ⟨u, ⟨d₁, hd1a, hd1u⟩, ⟨d₂, hd2b, hd2u⟩⟩ := hclose.resolve_left hadj
      have huU : u ∈ U := (hU_def u).mpr ⟨⟨d₁, hd1a, hd1u⟩, ⟨d₂, hd2b, hd2u⟩⟩
      have hd1_mem : d₁ ∈ Pa := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd1a, Or.inr (hd1u.symm ▸ huU)⟩
      have hu_uniq : ∀ v : M.Vertex,
          (∃ e₁ : D, M.vertOf e₁ = a ∧ M.vertOf (M.α e₁) = v) →
          (∃ e₂ : D, M.vertOf e₂ = b ∧ M.vertOf (M.α e₂) = v) → v = u := by
        intro v hv1 hv2
        by_contra hne
        have hvU : v ∈ U := (hU_def v).mpr ⟨hv1, hv2⟩
        obtain ⟨e₁, he1a, he1v⟩ := hv1
        have he1_mem : e₁ ∈ Pa := Finset.mem_filter.mpr ⟨Finset.mem_univ _, he1a, Or.inr (he1v.symm ▸ hvU)⟩
        have hd_ne : e₁ ≠ d₁ := fun h => hne (he1v.symm.trans ((congrArg (fun x => M.vertOf (M.α x)) h).trans hd1u))
        have h2 : 2 ≤ Pa.card := by
          calc 2 = ({e₁, d₁} : Finset D).card := (Finset.card_pair hd_ne).symm
            _ ≤ Pa.card := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨he1_mem, Finset.singleton_subset_iff.mpr hd1_mem⟩)
        exact hge2 h2
      exact planar_lone_common_neighbor_two_dicoloring M hconn hP hS a b u hab
        (M.α d₁) (M.α d₂) hd1u (by rw [M.α_invol]; exact hd1a) hd2u (by rw [M.α_invol]; exact hd2b)
        hu_uniq hdef

end MultiPillarSectors

/-! ## Section 5: Unified Master Core Theorems & Simultaneous Precoloring Bridges -/

section MasterCoreTheorems

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Zero- or One-Mark Core Acyclic 2-Coloring Theorem (`planar_zero_or_one_mark_two_dicoloring`):**
Direct `HoleRotation.Digraph.IsAcyclicColoring (M.toDigraph hS) 2` bridge for connected planar
simple oriented maps with `≤ 1` marked vertex covering all defective faces. -/
theorem planar_zero_or_one_mark_two_dicoloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (S : Finset M.Vertex) (hScard : S.card ≤ 1)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f) :
    ∃ col : M.Vertex → Fin 2,
      (M.toDigraph hS).IsAcyclicColoring 2 col ∧
      ∀ u ∈ S, ∀ v ∈ S, col u = col v := by
  obtain ⟨_, colB, _, hno⟩ := planar_zero_or_one_mark_dicoloring M hconn hP
    (isSimpleMap_loopless M hS) (isSimpleMap_noDigons M hS) S hScard hdef
  refine ⟨fun v => if colB v then 1 else 0,
    isAcyclicColoring_two_of_no_mono_dirCycle M hS colB hno, fun u hu v hv => ?_⟩
  rw [Finset.card_le_one.mp hScard u hu v hv]

/-- **Unified Master Core Theorem (`planar_two_mark_two_dicoloring`):**
For ANY connected planar simple oriented combinatorial map `M` whose defective faces
(`¬ (3 ∣ faceLoad M f)`) are all incident with a vertex set `S : Finset M.Vertex` of size `≤ 2`,
the induced digraph `M.toDigraph hS` has an exact acyclic `2`-coloring
(`HoleRotation.Digraph.IsAcyclicColoring (M.toDigraph hS) 2`), AND all marks in `S` receive the
same color! -/
theorem planar_two_mark_two_dicoloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (S : Finset M.Vertex) (hScard : S.card ≤ 2)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → ∃ v ∈ S, FaceIncident M.toCombMap v f) :
    ∃ col : M.Vertex → Fin 2,
      (M.toDigraph hS).IsAcyclicColoring 2 col ∧
      ∀ u ∈ S, ∀ v ∈ S, col u = col v := by
  by_cases hle1 : S.card ≤ 1
  · exact planar_zero_or_one_mark_two_dicoloring M hconn hP hS S hle1 hdef
  · have hcard2 : S.card = 2 := by omega
    obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp hcard2
    have hdef_ab : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) →
        FaceIncident M.toCombMap a f ∨ FaceIncident M.toCombMap b f := by
      intro f hf
      obtain ⟨v, hv, hinc⟩ := hdef f hf
      rw [hSab, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Or.inl hinc
      · exact Or.inr hinc
    by_cases hclose : (∃ d : D, M.vertOf d = a ∧ M.vertOf (M.α d) = b) ∨
        (∃ u : M.Vertex, (∃ d₁ : D, M.vertOf d₁ = a ∧ M.vertOf (M.α d₁) = u) ∧
          (∃ d₂ : D, M.vertOf d₂ = b ∧ M.vertOf (M.α d₂) = u))
    · obtain ⟨col, hcol, hca, hcb⟩ :=
        planar_close_poles_two_dicoloring M hconn hP hS a b hab hclose hdef_ab
      refine ⟨col, hcol, fun u hu v hv => ?_⟩
      rw [hSab, Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [hca, hcb]
    · -- Distant marks (`dist ≥ 3`): delegate to `MapPeriods.planar_dist_three_marks_exact_orders_and_simultaneous_dicoloring`!
      have hno_adj : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S) := by
        intro e ⟨hs, ht⟩
        rw [hSab, Finset.mem_insert, Finset.mem_singleton] at hs ht
        rcases hs with hs | hs <;> rcases ht with ht | ht
        · exact hS.1 e.1 (hs.trans ht.symm)
        · exact hclose (Or.inl ⟨e.1, hs, ht⟩)
        · exact hclose (Or.inl ⟨M.α e.1, ht, by rw [M.α_invol]; exact hs⟩)
        · exact hS.1 e.1 (hs.trans ht.symm)
      have hno_common : ∀ (e₁ e₂ : M.FwdDarts) (m₁ m₂ v : M.Vertex),
          m₁ ∈ S → m₂ ∈ S → m₁ ≠ m₂ →
          ((M.src e₁ = m₁ ∧ M.tgt e₁ = v) ∨ (M.src e₁ = v ∧ M.tgt e₁ = m₁)) →
          ¬ ((M.src e₂ = m₂ ∧ M.tgt e₂ = v) ∨ (M.src e₂ = v ∧ M.tgt e₂ = m₂)) := by
        intro e₁ e₂ m₁ m₂ v hm1 hm2 hne h1 h2
        have hdart : ∀ (e : M.FwdDarts) (x y : M.Vertex),
            ((M.src e = x ∧ M.tgt e = y) ∨ (M.src e = y ∧ M.tgt e = x)) →
            ∃ d : D, M.vertOf d = x ∧ M.vertOf (M.α d) = y := by
          intro e x y hor
          rcases hor with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · exact ⟨e.1, hs, ht⟩
          · exact ⟨M.α e.1, ht, by rw [M.α_invol]; exact hs⟩
        obtain ⟨d₁, hd1s, hd1t⟩ := hdart e₁ m₁ v h1
        obtain ⟨d₂, hd2s, hd2t⟩ := hdart e₂ m₂ v h2
        rw [hSab, Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
        · exact hne rfl
        · exact hclose (Or.inr ⟨v, ⟨d₁, hd1s, hd1t⟩, ⟨d₂, hd2s, hd2t⟩⟩)
        · exact hclose (Or.inr ⟨v, ⟨d₂, hd2s, hd2t⟩, ⟨d₁, hd1s, hd1t⟩⟩)
        · exact hne rfl
      let assign : M.Face → Option M.Vertex := fun f =>
        if FaceIncident M.toCombMap a f then some a
        else if FaceIncident M.toCombMap b f then some b
        else none
      have hassign_inc : ∀ f m, assign f = some m → m ∈ S ∧ FaceIncident M.toCombMap m f := by
        intro f m hm
        dsimp only [assign] at hm
        split_ifs at hm with ha hb
        · cases hm; exact ⟨hSab ▸ Finset.mem_insert_self .., ha⟩
        · cases hm; exact ⟨hSab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _), hb⟩
      have hdef_as : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → (assign f).isSome := by
        intro f hf
        rcases hdef_ab f hf with ha | hb
        · simp [assign, ha]
        · by_cases ha : FaceIncident M.toCombMap a f <;> simp [assign, ha, hb]
      have hmod3 : ∀ m : M.Vertex, m ≠ a → m ≠ b →
          3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), faceLoad M f := by
        intro m hma hmb
        have hemp : Finset.univ.filter (fun f : M.Face => assign f = some m) = ∅ := by
          ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          dsimp only [assign]; split_ifs <;> simp [hma.symm, hmb.symm]
        rw [hemp]; simp
      obtain ⟨_, ⟨p, _, _, _, _, _, _, hsim⟩⟩ :=
        planar_dist_three_marks_exact_orders_and_simultaneous_dicoloring
          M hconn hP (isSimpleMap_loopless M hS) (isSimpleMap_noDigons M hS)
          S hno_adj hno_common assign hassign_inc hdef_as a b hmod3
      let q : M.Vertex → Bool := fun v => if v ∈ S then true else p v
      refine ⟨fun v => if q v then 1 else 0,
        isAcyclicColoring_two_of_no_mono_dirCycle M hS q
          (hsim q (fun v hv => by simp [q, hv])),
        fun u hu v hv => by simp [q, hu, hv]⟩

/-- Canonical component index of a vertex in a combinatorial map. -/
def vertComp (M : CombMap D) : M.Vertex → M.Comp :=
  Quotient.lift M.compOf fun _ _ h => M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_σ h)

/-- Canonical component index of a face in a combinatorial map. -/
def faceComp (M : CombMap D) : M.Face → M.Comp :=
  Quotient.lift M.compOf fun _ _ h => M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_φ h)

lemma vertComp_vertOf (M : CombMap D) (d : D) : vertComp M (M.vertOf d) = M.compOf d := rfl
lemma faceComp_faceOf (M : CombMap D) (d : D) : faceComp M (M.faceOf d) = M.compOf d := rfl

lemma faceIncident_same_comp (M : CombMap D) {v : M.Vertex} {f : M.Face}
    (h : FaceIncident M v f) : vertComp M v = faceComp M f := by
  obtain ⟨d, rfl, rfl⟩ := h; rfl

/-- **Componentwise Unconditional Master Core Theorem (`planar_two_mark_two_dicoloring_uncond`):**
For ANY (not necessarily connected!) planar simple oriented combinatorial map `M`, if within
each connected component `c : M.Comp` there exists a set `S_c` of at most `2` vertices meeting
every defective face in component `c`, then `M.toDigraph hS` has an exact acyclic `2`-coloring! -/
theorem planar_two_mark_two_dicoloring_uncond (M : OrientedCombMap D)
    (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (hdef_comp : ∀ c : M.Comp, ∃ S_c : Finset M.Vertex, S_c.card ≤ 2 ∧
      ∀ f : M.Face, faceComp M.toCombMap f = c → ¬ (3 ∣ faceLoad M f) →
        ∃ v ∈ S_c, FaceIncident M.toCombMap v f) :
    ∃ col : M.Vertex → Fin 2, (M.toDigraph hS).IsAcyclicColoring 2 col := by
  -- Color each connected component `Mc := M.compSubOriented c` independently via `planar_two_mark_two_dicoloring`!
  have hcomp_col : ∀ c : M.Comp, ∃ col_c : (M.compSubOriented c).Vertex → Fin 2,
      ((M.compSubOriented c).toDigraph (M.toCombMap.isSimpleMap_compSub hS c)).IsAcyclicColoring 2 col_c := by
    intro c
    let Mc := M.compSubOriented c
    have hconn_c : Mc.numComps = 1 := M.toCombMap.compSub_numComps c
    have hP_c : Mc.IsPlanarMap := M.toCombMap.isPlanarMap_compSub hP c
    have hS_c : Mc.IsSimpleMap := M.toCombMap.isSimpleMap_compSub hS c
    obtain ⟨S_c, hSc_card, hSc_def⟩ := hdef_comp c
    -- Canonical vertex lift `vLift : Mc.Vertex → M.Vertex` (injective!).
    let vLift : Mc.Vertex → M.Vertex :=
      Quotient.lift (fun x => M.vertOf x.1) fun x y h =>
        (M.toCombMap.compSub_vertOf_eq_iff c x y).mp (orbitOf_eq_iff.mpr h)
    have hvLift_inj : Function.Injective vLift := by
      intro u₁ u₂ h
      obtain ⟨x, rfl⟩ := orbitOf_surjective Mc.σ u₁
      obtain ⟨y, rfl⟩ := orbitOf_surjective Mc.σ u₂
      exact (M.toCombMap.compSub_vertOf_eq_iff c x y).mpr h
    let S' : Finset Mc.Vertex := Finset.univ.filter fun v' => vLift v' ∈ S_c
    have hS'_card : S'.card ≤ 2 := by
      calc S'.card ≤ S_c.card := Finset.card_le_card_of_injOn vLift
            (fun v' hv' => (Finset.mem_filter.mp hv').2)
            (fun _ _ _ _ h => hvLift_inj h)
        _ ≤ 2 := hSc_card
    -- Exact faceLoad equality: `faceLoad Mc f' = faceLoad M (M.toCombMap.compSub_faceLift c f')`!
    have hload_eq : ∀ f' : Mc.Face, faceLoad Mc f' = faceLoad M (M.toCombMap.compSub_faceLift c f') := by
      intro f'
      obtain ⟨x₀, rfl⟩ := orbitOf_surjective Mc.φ f'
      unfold faceLoad
      congr 1
      · refine Finset.card_bij (fun e' _ => ⟨e'.1.1, e'.2⟩)
          (fun e' he' => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (M.toCombMap.compSub_faceOf_eq_iff c e'.1 x₀).mp (Finset.mem_filter.mp he').2⟩)
          (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h)))
          (fun e he => by
            have hfeq : M.faceOf e.1 = M.faceOf x₀.1 := (Finset.mem_filter.mp he).2
            have hce : M.compOf e.1 = c :=
              (M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_φ (orbitOf_eq_iff.mp hfeq))).trans x₀.2
            exact ⟨⟨⟨e.1, hce⟩, e.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (M.toCombMap.compSub_faceOf_eq_iff c ⟨e.1, hce⟩ x₀).mpr hfeq⟩, rfl⟩)
      · congr 1
        refine Finset.card_bij (fun e' _ => ⟨e'.1.1, e'.2⟩)
          (fun e' he' => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (M.toCombMap.compSub_faceOf_eq_iff c (Mc.α e'.1) x₀).mp (Finset.mem_filter.mp he').2⟩)
          (fun _ _ _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : M.FwdDarts => z.1) h)))
          (fun e he => by
            have hfeq : M.faceOf (M.α e.1) = M.faceOf x₀.1 := (Finset.mem_filter.mp he).2
            have hce : M.compOf e.1 = c := by
              rw [← M.compOf_α e.1]
              exact (M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_φ (orbitOf_eq_iff.mp hfeq))).trans x₀.2
            exact ⟨⟨⟨e.1, hce⟩, e.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (M.toCombMap.compSub_faceOf_eq_iff c (Mc.α ⟨e.1, hce⟩) x₀).mpr hfeq⟩, rfl⟩)
    have hdef' : ∀ f' : Mc.Face, ¬ (3 ∣ faceLoad Mc f') → ∃ v' ∈ S', FaceIncident Mc.toCombMap v' f' := by
      intro f' hndvd
      rw [hload_eq f'] at hndvd
      obtain ⟨x₀, rfl⟩ := orbitOf_surjective Mc.φ f'
      have hfcomp : faceComp M.toCombMap (M.faceOf x₀.1) = c := x₀.2
      obtain ⟨v, hvS, d, hdv, hdf⟩ := hSc_def (M.faceOf x₀.1) hfcomp hndvd
      have hdc : M.compOf d = c :=
        (M.compOf_eq_iff.mpr (M.compRel_of_sameCycle_φ (orbitOf_eq_iff.mp hdf))).trans x₀.2
      refine ⟨Mc.vertOf ⟨d, hdc⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        change M.vertOf d ∈ S_c; rw [hdv]; exact hvS⟩,
        ⟨d, hdc⟩, rfl, (M.toCombMap.compSub_faceOf_eq_iff c ⟨d, hdc⟩ x₀).mpr hdf⟩
    obtain ⟨col_c, hcol_c, _⟩ := planar_two_mark_two_dicoloring Mc hconn_c hP_c hS_c S' hS'_card hdef'
    exact ⟨col_c, hcol_c⟩
  -- Pull back each vertex `v : M.Vertex` to its unique component `c = vertComp v`!
  let colC : ∀ c : M.Comp, (M.compSubOriented c).Vertex → Fin 2 := fun c => (hcomp_col c).choose
  have hcolC_ac : ∀ c : M.Comp,
      ((M.compSubOriented c).toDigraph (M.toCombMap.isSimpleMap_compSub hS c)).IsAcyclicColoring 2 (colC c) :=
    fun c => (hcomp_col c).choose_spec
  let liftInComp : ∀ (c : M.Comp) (v : M.Vertex), vertComp M.toCombMap v = c →
      (M.compSubOriented c).Vertex := fun c v hv =>
    let d := (orbitOf_surjective M.σ v).choose
    have hd : M.vertOf d = v := (orbitOf_surjective M.σ v).choose_spec
    have hdc : M.compOf d = c := by rw [← vertComp_vertOf M.toCombMap d, hd, hv]
    (M.compSubOriented c).vertOf ⟨d, hdc⟩
  let col : M.Vertex → Fin 2 := fun v =>
    colC (vertComp M.toCombMap v) (liftInComp (vertComp M.toCombMap v) v rfl)
  have hcol_inComp : ∀ (c : M.Comp) (v : M.Vertex) (hv : vertComp M.toCombMap v = c),
      colC c (liftInComp c v hv) = col v := by
    intro c v hv; subst hv; rfl
  refine ⟨col, fun i v hcyc => ?_⟩
  let A := Finset.univ.filter fun x : M.Vertex => col x = i
  have hstep_lift : ∀ (c0 : M.Comp) {x y : M.Vertex},
      Relation.TransGen ((M.toDigraph hS).stepIn A) x y →
      ∀ (hx : vertComp M.toCombMap x = c0),
      ∃ (hy : vertComp M.toCombMap y = c0),
        Relation.TransGen
          (((M.compSubOriented c0).toDigraph (M.toCombMap.isSimpleMap_compSub hS c0)).stepIn
            (Finset.univ.filter fun x' => colC c0 x' = i))
          (liftInComp c0 x hx) (liftInComp c0 y hy) := by
    intro c0 x y htr
    induction htr with
    | @single b' hab =>
      intro hx
      rcases hab with ⟨hxA, hyA, e, hse, hte⟩
      have hce : M.compOf e.1 = c0 := by
        rw [← vertComp_vertOf M.toCombMap e.1]
        change vertComp M.toCombMap (M.src e) = c0
        rw [hse, hx]
      have hy : vertComp M.toCombMap b' = c0 := by
        rw [← hte]; change M.compOf (M.α e.1) = c0; rw [M.compOf_α, hce]
      refine ⟨hy, Relation.TransGen.single ⟨?_, ?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol_inComp c0 x hx).trans (Finset.mem_filter.mp hxA).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol_inComp c0 b' hy).trans (Finset.mem_filter.mp hyA).2⟩
      · refine ⟨⟨⟨e.1, hce⟩, e.2⟩, ?_, ?_⟩
        · exact (M.toCombMap.compSub_vertOf_eq_iff c0 _ _).mpr
            (hse.trans (orbitOf_surjective M.σ x).choose_spec.symm)
        · exact (M.toCombMap.compSub_vertOf_eq_iff c0 _ _).mpr
            (hte.trans (orbitOf_surjective M.σ b').choose_spec.symm)
    | @tail y z _ hyz ih =>
      intro hx
      obtain ⟨hy, htr1⟩ := ih hx
      rcases hyz with ⟨hyA, hzA, e, hse, hte⟩
      have hce : M.compOf e.1 = c0 := by
        rw [← vertComp_vertOf M.toCombMap e.1]
        change vertComp M.toCombMap (M.src e) = c0
        rw [hse, hy]
      have hz : vertComp M.toCombMap z = c0 := by
        rw [← hte]; change M.compOf (M.α e.1) = c0; rw [M.compOf_α, hce]
      refine ⟨hz, Relation.TransGen.tail htr1 ⟨?_, ?_, ?_⟩⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol_inComp c0 y hy).trans (Finset.mem_filter.mp hyA).2⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol_inComp c0 z hz).trans (Finset.mem_filter.mp hzA).2⟩
      · refine ⟨⟨⟨e.1, hce⟩, e.2⟩, ?_, ?_⟩
        · exact (M.toCombMap.compSub_vertOf_eq_iff c0 _ _).mpr
            (hse.trans (orbitOf_surjective M.σ y).choose_spec.symm)
        · exact (M.toCombMap.compSub_vertOf_eq_iff c0 _ _).mpr
            (hte.trans (orbitOf_surjective M.σ z).choose_spec.symm)
  obtain ⟨_, htr⟩ := hstep_lift (vertComp M.toCombMap v) hcyc rfl
  exact hcolC_ac (vertComp M.toCombMap v) i (liftInComp (vertComp M.toCombMap v) v rfl) htr

/-- **Separated Marks Simultaneous Acyclic 2-Coloring Bridge (`planar_separated_marks_simultaneous_two_dicoloring`):**
Directly bridges `MapPeriods.planar_separated_marks_exact_orders_and_simultaneous_dicoloring` to
`HoleRotation.Digraph.IsAcyclicColoring (M.toDigraph hS) 2`: produces ONE fixed coloring `p` off `S`
such that EVERY precoloring `q : M.Vertex → Fin 2` agreeing with `p` off `S` is an exact
`IsAcyclicColoring (M.toDigraph hS) 2 q`! -/
theorem planar_separated_marks_simultaneous_two_dicoloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (S : Finset M.Vertex)
    (hind : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    (assign : M.Face → Option M.Vertex)
    (hassign_inc : ∀ f m, assign f = some m → m ∈ S ∧ FaceIncident M.toCombMap m f)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → (assign f).isSome)
    (m₁ m₂ : M.Vertex)
    (hmod3 : ∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
      3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), faceLoad M f)
    (hK_ge : ∀ (u : M.Vertex) (w : List (M.FwdDarts × Bool)),
      IsSimpleCircuit M.src M.tgt u w →
      3 * (((w.map (stepSrc M.src M.tgt)).filter fun x => decide (x ∈ S)).length : ℤ) ≤ walkK w) :
    ∃ p : M.Vertex → Fin 2,
      ∀ q : M.Vertex → Fin 2, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        (M.toDigraph hS).IsAcyclicColoring 2 q := by
  obtain ⟨_, ⟨pB, _, _, _, _, _, _, hsim⟩⟩ :=
    planar_separated_marks_exact_orders_and_simultaneous_dicoloring
      M hconn hP (isSimpleMap_loopless M hS) (isSimpleMap_noDigons M hS)
      S hind assign hassign_inc hdef m₁ m₂ hmod3 hK_ge
  refine ⟨fun v => if pB v then 1 else 0, fun q hq => ?_⟩
  let qB : M.Vertex → Bool := fun v => decide (q v = 1)
  have hq_eq : (fun v => if qB v then (1 : Fin 2) else 0) = q := by
    funext v; dsimp only [qB]
    by_cases h1 : q v = 1
    · simp [h1]
    · have h0 : q v = 0 := by
        apply Fin.ext; have := (q v).2
        have hne : (q v).1 ≠ 1 := fun h => h1 (Fin.ext h)
        omega
      simp [h0]
  have hqB_off : ∀ v : M.Vertex, v ∉ S → qB v = pB v := by
    intro v hv
    have h1 := hq v hv
    dsimp only [qB]; rw [h1]
    cases hpx : pB v <;> simp [hpx]
  rw [← hq_eq]
  exact isAcyclicColoring_two_of_no_mono_dirCycle M hS qB (hsim qB hqB_off)

/-- **Graph-Distance `≥ 3` Marks Simultaneous Acyclic 2-Coloring Bridge
(`planar_dist_three_marks_simultaneous_two_dicoloring`):**
Direct `HoleRotation.Digraph.IsAcyclicColoring (M.toDigraph hS) 2` simultaneous-precoloring export
when distinct marks in `S` are non-adjacent and share no common neighbor. -/
theorem planar_dist_three_marks_simultaneous_two_dicoloring (M : OrientedCombMap D)
    (hconn : M.numComps = 1) (hP : M.IsPlanarMap) (hS : M.IsSimpleMap)
    (S : Finset M.Vertex)
    (hno_adj : ∀ e : M.FwdDarts, ¬ (M.src e ∈ S ∧ M.tgt e ∈ S))
    (hno_common : ∀ (e₁ e₂ : M.FwdDarts) (m₁ m₂ v : M.Vertex),
      m₁ ∈ S → m₂ ∈ S → m₁ ≠ m₂ →
      ((M.src e₁ = m₁ ∧ M.tgt e₁ = v) ∨ (M.src e₁ = v ∧ M.tgt e₁ = m₁)) →
      ¬ ((M.src e₂ = m₂ ∧ M.tgt e₂ = v) ∨ (M.src e₂ = v ∧ M.tgt e₂ = m₂)))
    (assign : M.Face → Option M.Vertex)
    (hassign_inc : ∀ f m, assign f = some m → m ∈ S ∧ FaceIncident M.toCombMap m f)
    (hdef : ∀ f : M.Face, ¬ (3 ∣ faceLoad M f) → (assign f).isSome)
    (m₁ m₂ : M.Vertex)
    (hmod3 : ∀ m : M.Vertex, m ≠ m₁ → m ≠ m₂ →
      3 ∣ ∑ f ∈ Finset.univ.filter (fun f => assign f = some m), faceLoad M f) :
    ∃ p : M.Vertex → Fin 2,
      ∀ q : M.Vertex → Fin 2, (∀ v : M.Vertex, v ∉ S → q v = p v) →
        (M.toDigraph hS).IsAcyclicColoring 2 q := by
  obtain ⟨_, ⟨pB, _, _, _, _, _, _, hsim⟩⟩ :=
    planar_dist_three_marks_exact_orders_and_simultaneous_dicoloring
      M hconn hP (isSimpleMap_loopless M hS) (isSimpleMap_noDigons M hS)
      S hno_adj hno_common assign hassign_inc hdef m₁ m₂ hmod3
  refine ⟨fun v => if pB v then 1 else 0, fun q hq => ?_⟩
  let qB : M.Vertex → Bool := fun v => decide (q v = 1)
  have hq_eq : (fun v => if qB v then (1 : Fin 2) else 0) = q := by
    funext v; dsimp only [qB]
    by_cases h1 : q v = 1
    · simp [h1]
    · have h0 : q v = 0 := by
        apply Fin.ext; have := (q v).2
        have hne : (q v).1 ≠ 1 := fun h => h1 (Fin.ext h)
        omega
      simp [h0]
  have hqB_off : ∀ v : M.Vertex, v ∉ S → qB v = pB v := by
    intro v hv
    have h1 := hq v hv
    dsimp only [qB]; rw [h1]
    cases hpx : pB v <;> simp [hpx]
  rw [← hq_eq]
  exact isAcyclicColoring_two_of_no_mono_dirCycle M hS qB (hsim qB hqB_off)

end MasterCoreTheorems

end DATG.Core.MapSectors

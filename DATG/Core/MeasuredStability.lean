/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.Coverage
import DATG.Core.GaloisResidual
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# DATG.Core.MeasuredStability — Two-Law Measured Relations, Cyclic Gap-Sumset Rigidity, & Exact Partition Cleanup

Sovereign, maximum-generality core engine for finite two-law measured directed relations on
`DATG.Core.Coverage.Digraph`, cyclic interval sumset rigidity on `Fin m`, deterministic
large-neighborhood walk composition, exact two-weight cyclic-interval partition cleanup, and
averaged weighted edit-distance core extraction:

1. **Cyclic Interval Template `I(m, d)` & Exact Gap-Sumset Rigidity:**
   - Modular cyclic arithmetic (`cycShift`, `cycShiftBack`, `cycDist`), contiguous cyclic intervals
     `cycInterval m a len`, and the prescribed cyclic interval template `CyclicIntervalRel m d` /
     `cyclicIntervalDigraph m d` (which is `QFree q` at `m = q * d + 1`).
   - **Jump-Step Decomposition (`cycDist_path_steps`):** Every cyclic displacement `1 ≤ t ≤ k * d`
     decomposes into `⌈t / d⌉ ≤ k` steps in `{1, ..., d}` inside `cyclicIntervalDigraph m d`.
   - **Exact Cyclic Gap-Sumset Lower Bound & Equality Rigidity (`cyclic_sumset_card_ge`,
     `cyclic_sumset_equality_unique_run`, `cyclic_sumset_len_one_four`,
     `cyclic_interval_sumset_rigidity`):** For any nonempty subset `J ⊆ Fin m` and interval length
     `L ≥ 1` with `J + [1, L] ≠ univ`, `|J + [1, L]| ≥ |J| + L - 1`. At equality with `L ≥ 2` and
     `P` disjoint from `J + [1, L]` (`|J| + |P| + L - 1 = m`), both `J` and `P` are single
     contiguous cyclic intervals sharing a unique endpoint `a : Fin m`. At `L = 1, m = 4,
     |J| = |P| = 2`, the only alternative is an antipodal pair `J = P = {a, a + 2}`.

2. **Deterministic Large-Neighborhood Link Composition:**
   - Single-step hit lemmas (`out_hit_of_missing_le`, `in_hit_of_missing_le`), length-2 bridge
     (`link_compose_two`), arbitrary-length (`s ≥ 2`) deterministic core walk composition
     (`compose_core_links`), and unified two-law set-to-set / vertex-to-set link composition
     (`link_compose_walk`).

3. **Exact Two-Weight Cyclic-Interval Partition Cleanup & Load Averaging:**
   - **Two-Weight Interval Partition Cleanup (`twoWeight_interval_partition_cleanup`):** For every
     `q ≥ 3`, `d ≥ 1`, `m = q * d + 1`, `η = 1 / (64 * q * m)`, any `QFree D q` digraph with
     two nonnegative measures `w, p` satisfying approximate primal/dual load bounds, disjoint cores
     of mass in `[1 - η, 1 + η]`, uncovered mass `≤ η`, two-law `I(m, d)` link density, and the
     `q = 3` local discrepancy guard, there exists a global partition `label : V → Fin m` extending
     every core such that every cross-arc follows `CyclicIntervalRel m d`.
   - **Exact Weighted-Partition Load Averaging (`partition_interval_inner_closure`):** Any
     `I(q * d + 1, d)`-cross-structured partition whose induced parts each have a low-load vertex
     yields a global low-load vertex by exact averaging over all `q * d + 1` parts (with unweighted
     and combined cleanup corollaries).

4. **Averaged Weighted Edit-Distance Core Extraction:**
   - General Markov + double-counting core extractor (`extract_cores_from_edit_distance_general`,
     `extract_cores_from_edit_distance`) turning an averaged missing-link energy bound
     `≤ η² / 8` under `ν = w + p` into disjoint cores satisfying all core, uncovered, link-density,
     and discrepancy hypotheses, plus end-to-end cleanup (`twoWeight_interval_cleanup_of_edit_distance`).

5. **Sharpness of the `q = 3` Local Discrepancy Guard:**
   - Explicit 9-vertex strictly positive two-law obstruction (`discrepancy_guard_necessary_at_three`)
     satisfying all `q = 3, d = 1` girth, load, core-mass, uncovered-mass, and exact link-density
     hypotheses while having no core-extending partition with cross-arcs in `I(4, 1)`.
-/

open Finset
open scoped BigOperators Classical

namespace DATG.Core.MeasuredStability

open DATG.Core.Coverage
open DATG.Core.GaloisResidual

/-! ## Section 1: Cyclic Arithmetic, Jump-Step Decomposition, & Exact Gap-Sumset Rigidity -/

section CyclicCombinatorics

/-- Forward cyclic shift on `Fin m`: `a ↦ (a + t) mod m`. -/
def cycShift {m : ℕ} (a : Fin m) (t : ℕ) : Fin m :=
  ⟨(a.val + t) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt)⟩

/-- Backward cyclic shift on `Fin m`: `a ↦ (a - t) mod m`. -/
def cycShiftBack {m : ℕ} (a : Fin m) (t : ℕ) : Fin m :=
  cycShift a (m - t % m)

/-- Directed cyclic distance `(j - i) mod m` in `{0, ..., m - 1}`. -/
def cycDist (m : ℕ) (i j : Fin m) : ℕ :=
  (j.val + m - i.val) % m

lemma cycShift_zero {m : ℕ} (a : Fin m) : cycShift a 0 = a := by
  apply Fin.ext
  simp [cycShift, Nat.mod_eq_of_lt a.isLt]

lemma cycShift_add {m : ℕ} (a : Fin m) (s t : ℕ) :
    cycShift (cycShift a s) t = cycShift a (s + t) := by
  apply Fin.ext
  simp only [cycShift, Nat.mod_add_mod, Nat.add_assoc]

lemma cycShift_mod {m : ℕ} (a : Fin m) (t : ℕ) :
    cycShift a (t % m) = cycShift a t := by
  apply Fin.ext
  simp only [cycShift, Nat.add_mod_mod]

lemma cycShift_period {m : ℕ} (a : Fin m) : cycShift a m = a := by
  apply Fin.ext
  simp [cycShift, Nat.add_mod_right, Nat.mod_eq_of_lt a.isLt]

lemma cycShift_cycShiftBack {m : ℕ} (a : Fin m) (t : ℕ) :
    cycShift (cycShiftBack a t) t = a := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have hlt : t % m < m := Nat.mod_lt t hm
  have hmodle : t % m ≤ t := Nat.mod_le t m
  rw [cycShiftBack, cycShift_add, ← cycShift_mod]
  have hdiv : (m - t % m + t) % m = 0 := by
    have h1 : m - t % m + t = m + (t - t % m) := by omega
    have h2 : t - t % m = m * (t / m) := by
      have hdm := Nat.div_add_mod t m
      omega
    rw [h1, h2, Nat.add_mul_mod_self_left, Nat.mod_self]
  rw [hdiv, cycShift_zero]

lemma cycShiftBack_cycShift {m : ℕ} (a : Fin m) (t : ℕ) :
    cycShiftBack (cycShift a t) t = a := by
  rw [cycShiftBack, cycShift_add, Nat.add_comm, ← cycShift_add]
  exact cycShift_cycShiftBack a t

lemma cycShift_cancel {m : ℕ} {a b : Fin m} (t : ℕ) (h : cycShift a t = cycShift b t) :
    a = b := by
  have := congr_arg (fun x => cycShiftBack x t) h
  simpa only [cycShiftBack_cycShift] using this

lemma cycShift_injective {m : ℕ} (t : ℕ) : Function.Injective (fun a : Fin m => cycShift a t) :=
  fun _ _ h => cycShift_cancel t h

lemma cycShift_bijective {m : ℕ} (t : ℕ) : Function.Bijective (fun a : Fin m => cycShift a t) :=
  ⟨cycShift_injective t, fun b => ⟨cycShiftBack b t, cycShift_cycShiftBack b t⟩⟩

lemma cycDist_lt {m : ℕ} (i j : Fin m) : cycDist m i j < m :=
  Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)

@[simp]
lemma cycDist_self {m : ℕ} (i : Fin m) : cycDist m i i = 0 := by
  unfold cycDist
  have hi : i.val < m := i.isLt
  have h : i.val + m - i.val = m := by omega
  rw [h, Nat.mod_self]

lemma cycShift_cycDist {m : ℕ} (i j : Fin m) : cycShift i (cycDist m i j) = j := by
  apply Fin.ext
  have hi : i.val < m := i.isLt
  have hj : j.val < m := j.isLt
  simp only [cycShift, cycDist, Nat.add_mod_mod]
  have h : i.val + (j.val + m - i.val) = j.val + m := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

lemma cycShift_eq_iff {m : ℕ} (a b : Fin m) (t : ℕ) :
    cycShift a t = b ↔ t % m = cycDist m a b := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
  have ha : a.val < m := a.isLt
  have hb : b.val < m := b.isLt
  have ht : t % m < m := Nat.mod_lt t hm
  constructor
  · intro h
    have hv : (a.val + t % m) % m = b.val := by
      have h0 := congr_arg Fin.val h
      simpa [cycShift, Nat.add_mod_mod] using h0
    unfold cycDist
    by_cases hlt : a.val + t % m < m
    · rw [Nat.mod_eq_of_lt hlt] at hv
      have h1 : b.val + m - a.val = t % m + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt ht]
    · have hge : m ≤ a.val + t % m := by omega
      have hsub : (a.val + t % m) % m = a.val + t % m - m := by
        rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at hv
      have h1 : b.val + m - a.val = t % m := by omega
      rw [h1, Nat.mod_eq_of_lt ht]
  · intro h
    rw [← cycShift_mod, h, cycShift_cycDist]

lemma cycDist_cycShift_right {m : ℕ} (a : Fin m) (t : ℕ) :
    cycDist m a (cycShift a t) = t % m :=
  ((cycShift_eq_iff a (cycShift a t) t).1 rfl).symm

lemma cycDist_cycShiftBack_left {m : ℕ} (a : Fin m) (t : ℕ) :
    cycDist m (cycShiftBack a t) a = t % m :=
  ((cycShift_eq_iff (cycShiftBack a t) a t).1 (cycShift_cycShiftBack a t)).symm

lemma cycDist_eq_zero_iff {m : ℕ} (i j : Fin m) : cycDist m i j = 0 ↔ i = j := by
  constructor
  · intro h
    have := cycShift_cycDist i j
    rw [h, cycShift_zero] at this
    exact this
  · rintro rfl
    exact cycDist_self i

lemma cycDist_pos_of_ne {m : ℕ} {i j : Fin m} (h : i ≠ j) : 1 ≤ cycDist m i j := by
  have hne : cycDist m i j ≠ 0 := fun h0 => h ((cycDist_eq_zero_iff i j).1 h0)
  omega

lemma cycDist_add_mod {m : ℕ} (a b c : Fin m) :
    (cycDist m a b + cycDist m b c) % m = cycDist m a c := by
  rw [← cycShift_eq_iff, ← cycShift_add, cycShift_cycDist, cycShift_cycDist]

lemma cycDist_symm_add {m : ℕ} {a b : Fin m} (h : a ≠ b) :
    cycDist m a b + cycDist m b a = m := by
  have hmod : (cycDist m a b + cycDist m b a) % m = 0 := by
    rw [cycDist_add_mod, cycDist_self]
  have h1 : 1 ≤ cycDist m a b := cycDist_pos_of_ne h
  have h2 : 1 ≤ cycDist m b a := cycDist_pos_of_ne h.symm
  have h3 : cycDist m a b < m := cycDist_lt a b
  have h4 : cycDist m b a < m := cycDist_lt b a
  have hdiv := Nat.div_add_mod (cycDist m a b + cycDist m b a) m
  rw [hmod, add_zero] at hdiv
  have hq : (cycDist m a b + cycDist m b a) / m = 1 := by
    have hq1 : 1 ≤ (cycDist m a b + cycDist m b a) / m := by nlinarith
    have hq2 : (cycDist m a b + cycDist m b a) / m ≤ 1 := by nlinarith
    omega
  rw [hq, mul_one] at hdiv
  exact hdiv.symm

lemma cycDist_shift_left {m : ℕ} (a b : Fin m) (t : ℕ) :
    cycDist m (cycShift a t) (cycShift b t) = cycDist m a b := by
  have h : cycShift (cycShift a t) (cycDist m a b) = cycShift b t := by
    rw [cycShift_add, Nat.add_comm, ← cycShift_add, cycShift_cycDist]
  have hmod := (cycShift_eq_iff (cycShift a t) (cycShift b t) (cycDist m a b)).1 h
  rw [Nat.mod_eq_of_lt (cycDist_lt a b)] at hmod
  exact hmod.symm

lemma cycShift_cycShift_eq_iff {m : ℕ} (a : Fin m) {s t : ℕ} (hs : s < m) (ht : t < m) :
    cycShift a s = cycShift a t ↔ s = t := by
  constructor
  · intro h
    have h1 := congr_arg (cycDist m a) h
    rw [cycDist_cycShift_right, cycDist_cycShift_right, Nat.mod_eq_of_lt hs,
      Nat.mod_eq_of_lt ht] at h1
    exact h1
  · intro h; rw [h]

/-- Cyclic interval `[a, a + len - 1]` of `len` consecutive positions modulo `m`. -/
def cycInterval (m : ℕ) (a : Fin m) (len : ℕ) : Finset (Fin m) :=
  (Finset.range len).image (cycShift a)

lemma mem_cycInterval_iff {m : ℕ} (a x : Fin m) {len : ℕ} (hlen : len ≤ m) :
    x ∈ cycInterval m a len ↔ cycDist m a x < len := by
  unfold cycInterval
  rw [Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [Finset.mem_range] at ht
    rw [cycDist_cycShift_right, Nat.mod_eq_of_lt (lt_of_lt_of_le ht hlen)]
    exact ht
  · intro hlt
    exact ⟨cycDist m a x, Finset.mem_range.2 hlt, cycShift_cycDist a x⟩

lemma card_cycInterval {m : ℕ} (a : Fin m) {len : ℕ} (hlen : len ≤ m) :
    (cycInterval m a len).card = len := by
  unfold cycInterval
  rw [Finset.card_image_of_injOn]
  · exact Finset.card_range len
  · intro s hs t ht heq
    rw [Finset.mem_coe, Finset.mem_range] at hs ht
    exact (cycShift_cycShift_eq_iff a (lt_of_lt_of_le hs hlen) (lt_of_lt_of_le ht hlen)).1 heq

lemma mem_cycInterval_back_iff {m : ℕ} (a x : Fin m) {d : ℕ} (hd : d < m) :
    x ∈ cycInterval m (cycShiftBack a d) (d + 1) ↔ cycDist m x a ≤ d := by
  rw [mem_cycInterval_iff _ _ (by omega)]
  constructor
  · intro hlt
    set r := cycDist m (cycShiftBack a d) x with hr_def
    have hr : r ≤ d := by omega
    have hshift : cycShift x (d - r) = a := by
      have h1 : cycShift (cycShiftBack a d) r = x := cycShift_cycDist _ _
      rw [← h1, cycShift_add]
      have h2 : r + (d - r) = d := by omega
      rw [h2, cycShift_cycShiftBack]
    have hmod := (cycShift_eq_iff x a (d - r)).1 hshift
    rw [Nat.mod_eq_of_lt (by omega : d - r < m)] at hmod
    omega
  · intro hle
    set s := cycDist m x a with hs_def
    have hshift : cycShift (cycShiftBack a d) (d - s) = x := by
      apply cycShift_cancel s
      rw [cycShift_add]
      have h1 : d - s + s = d := by omega
      rw [h1, cycShift_cycShiftBack, cycShift_cycDist]
    have hmod := (cycShift_eq_iff (cycShiftBack a d) x (d - s)).1 hshift
    rw [Nat.mod_eq_of_lt (by omega : d - s < m)] at hmod
    omega

lemma cycInterval_start_unique {m : ℕ} {a₁ a₂ : Fin m} {len : ℕ}
    (hlen1 : 1 ≤ len) (hlenm : len < m)
    (heq : cycInterval m a₁ len = cycInterval m a₂ len) : a₁ = a₂ := by
  have hmem : a₂ ∈ cycInterval m a₁ len := by
    rw [heq, mem_cycInterval_iff a₂ a₂ (by omega), cycDist_self]
    omega
  have hdist : cycDist m a₁ a₂ < len := (mem_cycInterval_iff a₁ a₂ (by omega)).1 hmem
  by_contra hne
  have hpos : 1 ≤ cycDist m a₁ a₂ := cycDist_pos_of_ne hne
  have hpred_not : cycShiftBack a₂ 1 ∉ cycInterval m a₂ len := by
    rw [mem_cycInterval_iff a₂ _ (by omega)]
    have h1 : cycShift a₂ (m - 1) = cycShiftBack a₂ 1 := by
      simp [cycShiftBack, Nat.mod_eq_of_lt (by omega : 1 < m)]
    rw [← h1, cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    omega
  have hpred_in : cycShiftBack a₂ 1 ∈ cycInterval m a₁ len := by
    rw [mem_cycInterval_iff a₁ _ (by omega)]
    have h1 : cycShift a₁ (cycDist m a₁ a₂ - 1) = cycShiftBack a₂ 1 := by
      apply cycShift_cancel 1
      rw [cycShift_add, cycShift_cycShiftBack]
      have h2 : cycDist m a₁ a₂ - 1 + 1 = cycDist m a₁ a₂ := by omega
      rw [h2, cycShift_cycDist]
    rw [← h1, cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega : cycDist m a₁ a₂ - 1 < m)]
    omega
  rw [heq] at hpred_in
  exact hpred_not hpred_in

/-- Prescribed cyclic interval relation `I(m, d)`: jumps of length `1, ..., d` modulo `m`. -/
def CyclicIntervalRel (m d : ℕ) (i j : Fin m) : Prop :=
  1 ≤ cycDist m i j ∧ cycDist m i j ≤ d

/-- The canonical cyclic interval digraph `I(m, d)` as a `Coverage.Digraph (Fin m)`. -/
def cyclicIntervalDigraph (m d : ℕ) : Digraph (Fin m) where
  adj := CyclicIntervalRel m d
  loopless v h := by
    have := h.1
    rw [cycDist_self] at this
    omega

/-- `I(q * d + 1, d)` has no directed closed walk of length `1 ≤ ℓ ≤ q`. -/
theorem cyclicIntervalDigraph_qFree (q d : ℕ) :
    QFree (cyclicIntervalDigraph (q * d + 1) d) q := by
  have hwalk : ∀ ℓ : ℕ, ∀ u v : Fin (q * d + 1),
      ReachIn (cyclicIntervalDigraph (q * d + 1) d) ℓ u v →
      ∃ s : ℕ, ℓ ≤ s ∧ s ≤ ℓ * d ∧ cycShift u s = v := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro u v h
      subst h
      exact ⟨0, le_refl 0, Nat.zero_le _, cycShift_zero u⟩
    | succ ℓ ih =>
      intro u v ⟨w, huw, hwv⟩
      obtain ⟨s, hs1, hs2, hshift⟩ := ih w v hwv
      refine ⟨cycDist (q * d + 1) u w + s, ?_, ?_, ?_⟩
      · have := huw.1; omega
      · have := huw.2
        have hmul : (ℓ + 1) * d = d + ℓ * d := by ring
        omega
      · rw [← cycShift_add, cycShift_cycDist, hshift]
  intro ℓ hℓ1 hℓq ⟨v, hcyc⟩
  obtain ⟨s, hs1, hs2, hshift⟩ := hwalk ℓ v v hcyc
  have hs_le : s ≤ q * d := le_trans hs2 (Nat.mul_le_mul_right d hℓq)
  have hmod := (cycShift_eq_iff v v s).1 hshift
  rw [cycDist_self, Nat.mod_eq_of_lt (by omega : s < q * d + 1)] at hmod
  omega

/-- **Jump-Step Decomposition:** Any cyclic displacement `1 ≤ cycDist m i j ≤ k * d` with `d ≥ 1`
decomposes into a directed walk in `I(m, d)` of exact length `s = ⌈cycDist m i j / d⌉ ≤ k`. -/
theorem cycDist_path_steps {m d k : ℕ} (hd : 1 ≤ d) {i j : Fin m}
    (h1 : 1 ≤ cycDist m i j) (h2 : cycDist m i j ≤ k * d) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ k ∧ s = (cycDist m i j + d - 1) / d ∧
      ReachIn (cyclicIntervalDigraph m d) s i j := by
  induction k generalizing i with
  | zero =>
    simp at h2
    omega
  | succ k ih =>
    by_cases hle : cycDist m i j ≤ d
    · refine ⟨1, le_refl 1, by omega, ?_, ⟨j, ⟨h1, hle⟩, rfl⟩⟩
      exact (Nat.div_eq_of_lt_le (by omega) (by omega)).symm
    · have hgt : d < cycDist m i j := by omega
      have hdm : d < m := lt_trans hgt (cycDist_lt i j)
      let i' : Fin m := cycShift i d
      have hstep : CyclicIntervalRel m d i i' := by
        refine ⟨?_, ?_⟩
        · rw [cycDist_cycShift_right, Nat.mod_eq_of_lt hdm]; exact hd
        · rw [cycDist_cycShift_right, Nat.mod_eq_of_lt hdm]
      have hdist' : cycDist m i' j = cycDist m i j - d := by
        have hsh : cycShift i' (cycDist m i j - d) = j := by
          dsimp only [i']
          rw [cycShift_add]
          have hsum : d + (cycDist m i j - d) = cycDist m i j := by omega
          rw [hsum, cycShift_cycDist]
        have hmod := (cycShift_eq_iff i' j (cycDist m i j - d)).1 hsh
        rw [Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (cycDist_lt i j))] at hmod
        exact hmod.symm
      have h1' : 1 ≤ cycDist m i' j := by omega
      have h2' : cycDist m i' j ≤ k * d := by
        have hmul : (k + 1) * d = k * d + d := by ring
        omega
      obtain ⟨s, hs1, hsk, hseq, hreach⟩ := ih h1' h2'
      refine ⟨s + 1, by omega, by omega, ?_, ⟨i', hstep, hreach⟩⟩
      rw [hseq, hdist']
      have hadd : cycDist m i j + d - 1 = (cycDist m i j - d + d - 1) + d := by omega
      rw [hadd, Nat.add_div_right _ (by omega : 0 < d)]

/-- Cyclic positive-jump sumset `J + [1, L] = { j + t mod m | j ∈ J, 1 ≤ t ≤ L }`. -/
def cycSumset {m : ℕ} (J : Finset (Fin m)) (L : ℕ) : Finset (Fin m) :=
  J.biUnion fun j => (Finset.Icc 1 L).image (cycShift j)

lemma mem_cycSumset_iff {m : ℕ} {J : Finset (Fin m)} {L : ℕ} {x : Fin m} :
    x ∈ cycSumset J L ↔ ∃ j ∈ J, ∃ t, 1 ≤ t ∧ t ≤ L ∧ cycShift j t = x := by
  simp [cycSumset, and_assoc]

lemma mem_cycSumset_iff_cycDist {m : ℕ} {J : Finset (Fin m)} {L : ℕ} (hLm : L < m) {x : Fin m} :
    x ∈ cycSumset J L ↔ ∃ j ∈ J, 1 ≤ cycDist m j x ∧ cycDist m j x ≤ L := by
  rw [mem_cycSumset_iff]
  constructor
  · rintro ⟨j, hj, t, ht1, htL, rfl⟩
    refine ⟨j, hj, ?_, ?_⟩ <;>
      rw [cycDist_cycShift_right, Nat.mod_eq_of_lt (lt_of_le_of_lt htL hLm)]
    · exact ht1
    · exact htL
  · rintro ⟨j, hj, h1, hL⟩
    exact ⟨j, hj, cycDist m j x, h1, hL, cycShift_cycDist j x⟩

/-- Unit forward cyclic translate `A + 1`. -/
def cycShiftSet {m : ℕ} (A : Finset (Fin m)) : Finset (Fin m) :=
  A.image (fun x => cycShift x 1)

/-- Right-boundary (run-endpoint) set of `A`: elements of `A` whose `+1` successor lies outside `A`. -/
def cycEnds {m : ℕ} (A : Finset (Fin m)) : Finset (Fin m) :=
  A.filter fun x => cycShift x 1 ∉ A

lemma mem_cycShiftSet {m : ℕ} {A : Finset (Fin m)} {x : Fin m} :
    x ∈ cycShiftSet A ↔ cycShiftBack x 1 ∈ A := by
  simp only [cycShiftSet, Finset.mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [cycShiftBack_cycShift]
  · intro h
    exact ⟨cycShiftBack x 1, h, cycShift_cycShiftBack x 1⟩

lemma card_cycShiftSet {m : ℕ} (A : Finset (Fin m)) : (cycShiftSet A).card = A.card :=
  Finset.card_image_of_injective A (cycShift_injective 1)

lemma cycSumset_one {m : ℕ} (J : Finset (Fin m)) : cycSumset J 1 = cycShiftSet J := by
  ext x
  simp only [mem_cycSumset_iff, cycShiftSet, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, t, ht1, ht2, rfl⟩
    have ht : t = 1 := by omega
    subst ht
    exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨j, hj, 1, le_refl 1, le_refl 1, rfl⟩

lemma cycSumset_succ {m : ℕ} (J : Finset (Fin m)) {L : ℕ} (hL : 1 ≤ L) :
    cycSumset J (L + 1) = cycSumset J L ∪ cycShiftSet (cycSumset J L) := by
  ext x
  simp only [mem_cycSumset_iff, Finset.mem_union, cycShiftSet, Finset.mem_image]
  constructor
  · rintro ⟨j, hj, t, ht1, ht2, rfl⟩
    by_cases htL : t ≤ L
    · exact Or.inl ⟨j, hj, t, ht1, htL, rfl⟩
    · have ht : t = L + 1 := by omega
      subst ht
      refine Or.inr ⟨cycShift j L, ⟨j, hj, L, hL, le_refl L, rfl⟩, ?_⟩
      rw [cycShift_add]
  · rintro (⟨j, hj, t, ht1, htL, rfl⟩ | ⟨y, ⟨j, hj, t, ht1, htL, rfl⟩, rfl⟩)
    · exact ⟨j, hj, t, ht1, by omega, rfl⟩
    · refine ⟨j, hj, t + 1, by omega, by omega, ?_⟩
      rw [cycShift_add]

lemma cycSumset_mono {m : ℕ} (J : Finset (Fin m)) {a b : ℕ} (hab : a ≤ b) :
    cycSumset J a ⊆ cycSumset J b := by
  intro x hx
  rcases mem_cycSumset_iff.1 hx with ⟨j, hj, t, ht1, hta, rfl⟩
  exact mem_cycSumset_iff.2 ⟨j, hj, t, ht1, hta.trans hab, rfl⟩

lemma cycShiftSet_sdiff_eq_image_cycEnds {m : ℕ} (A : Finset (Fin m)) :
    cycShiftSet A \ A = (cycEnds A).image (fun x => cycShift x 1) := by
  ext x
  simp only [Finset.mem_sdiff, cycShiftSet, cycEnds, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨y, hy, rfl⟩, hnot⟩
    exact ⟨y, ⟨hy, hnot⟩, rfl⟩
  · rintro ⟨y, ⟨hy, hnot⟩, rfl⟩
    exact ⟨⟨y, hy, rfl⟩, hnot⟩

lemma card_union_cycShiftSet {m : ℕ} (A : Finset (Fin m)) :
    (A ∪ cycShiftSet A).card = A.card + (cycEnds A).card := by
  have hunion : A ∪ cycShiftSet A = A ∪ (cycShiftSet A \ A) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  rw [hunion, Finset.card_union_of_disjoint disjoint_sdiff_self_right,
    cycShiftSet_sdiff_eq_image_cycEnds,
    Finset.card_image_of_injective _ (cycShift_injective 1)]

lemma eq_univ_of_cycShiftSet_subset {m : ℕ} {A : Finset (Fin m)} (hne : A.Nonempty)
    (hsub : cycShiftSet A ⊆ A) : A = Finset.univ := by
  obtain ⟨a, ha⟩ := hne
  have hshift : ∀ t : ℕ, cycShift a t ∈ A := by
    intro t
    induction t with
    | zero => simpa [cycShift_zero] using ha
    | succ t ih =>
      rw [← cycShift_add]
      exact hsub (Finset.mem_image.2 ⟨cycShift a t, ih, rfl⟩)
  ext x
  simp only [Finset.mem_univ, iff_true]
  rw [← cycShift_cycDist a x]
  exact hshift (cycDist m a x)

lemma cycEnds_nonempty_of_ne_univ {m : ℕ} {A : Finset (Fin m)} (hne : A.Nonempty)
    (hproper : A ≠ Finset.univ) : (cycEnds A).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsub : cycShiftSet A ⊆ A := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
    by_contra hnot
    have : y ∈ cycEnds A := Finset.mem_filter.2 ⟨hy, hnot⟩
    rw [hemp] at this
    exact Finset.notMem_empty y this
  exact hproper (eq_univ_of_cycShiftSet_subset hne hsub)

lemma cycEnds_cycShiftSet {m : ℕ} (A : Finset (Fin m)) :
    cycEnds (cycShiftSet A) = cycShiftSet (cycEnds A) := by
  ext x
  simp only [cycEnds, Finset.mem_filter, mem_cycShiftSet]
  rw [cycShiftBack_cycShift, cycShift_cycShiftBack]

/-- **Single-Run Rigidity:** A nonempty proper cyclic subset `A ⊂ Fin m` has a single run
endpoint (`|cycEnds A| = 1`) if and only if it is a single contiguous cyclic interval. -/
theorem card_cycEnds_eq_one_iff_cycInterval {m : ℕ} {A : Finset (Fin m)}
    (hne : A.Nonempty) (hproper : A ≠ Finset.univ) :
    (cycEnds A).card = 1 ↔ ∃ a : Fin m, A = cycInterval m a A.card := by
  have hm_lt : A.card < m := by
    have hlt := Finset.card_lt_card (Finset.ssubset_univ_iff.2 hproper)
    simpa [Finset.card_univ, Fintype.card_fin] using hlt
  have hcard_pos : 1 ≤ A.card := Finset.card_pos.2 hne
  constructor
  · intro hcard1
    obtain ⟨e, he_eq⟩ := Finset.card_eq_one.1 hcard1
    have he_mem_ends : e ∈ cycEnds A := by rw [he_eq]; exact Finset.mem_singleton_self e
    have heA : e ∈ A := (Finset.mem_filter.1 he_mem_ends).1
    have hnot_all : ∃ j : ℕ, cycShiftBack e j ∉ A := by
      obtain ⟨z, hz⟩ : ∃ z : Fin m, z ∉ A := by
        by_contra hall
        push Not at hall
        exact hproper (Finset.eq_univ_iff_forall.2 hall)
      exact ⟨cycDist m z e, by
        have hsh : cycShiftBack e (cycDist m z e) = z := by
          apply cycShift_cancel (cycDist m z e)
          rw [cycShift_cycShiftBack, cycShift_cycDist]
        rwa [hsh]⟩
    let r : ℕ := Nat.find hnot_all
    have hr_not : cycShiftBack e r ∉ A := Nat.find_spec hnot_all
    have hr_min : ∀ j < r, cycShiftBack e j ∈ A := fun j hj =>
      Classical.not_not.1 (Nat.find_min hnot_all hj)
    have hr_pos : 1 ≤ r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0] at hr_not
      have he0 : cycShiftBack e 0 = e := by
        simp [cycShiftBack, cycShift_period]
      rw [he0] at hr_not
      exact hr_not heA
    have hr_le : r ≤ m := by
      by_contra hgt
      have hlt_m : m < r := by omega
      obtain ⟨z, hz⟩ : ∃ z : Fin m, z ∉ A := by
        by_contra hall
        push Not at hall
        exact hproper (Finset.eq_univ_iff_forall.2 hall)
      have hz_in : cycShiftBack e (cycDist m z e) ∈ A :=
        hr_min (cycDist m z e) (lt_trans (cycDist_lt z e) hlt_m)
      have hsh : cycShiftBack e (cycDist m z e) = z := by
        apply cycShift_cancel (cycDist m z e)
        rw [cycShift_cycShiftBack, cycShift_cycDist]
      rw [hsh] at hz_in
      exact hz hz_in
    let B : Finset (Fin m) := (Finset.range r).image (cycShiftBack e)
    have hBA : B ⊆ A := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨j, hj, rfl⟩
      exact hr_min j (Finset.mem_range.1 hj)
    have heB : e ∈ B := by
      refine Finset.mem_image.2 ⟨0, Finset.mem_range.2 (by omega), ?_⟩
      simp [cycShiftBack, cycShift_period]
    have hAB : A ⊆ B := by
      by_contra hnsub
      have hdiff_ne : (A \ B).Nonempty := Finset.sdiff_nonempty.2 hnsub
      have hdiff_closed : cycShiftSet (A \ B) ⊆ A \ B := by
        intro x hx
        rcases Finset.mem_image.1 hx with ⟨y, hy, rfl⟩
        rcases Finset.mem_sdiff.1 hy with ⟨hyA, hyB⟩
        have hy_ne_e : y ≠ e := fun h => hyB (h ▸ heB)
        have hy_not_end : y ∉ cycEnds A := by
          rw [he_eq, Finset.mem_singleton]
          exact hy_ne_e
        have hsuccA : cycShift y 1 ∈ A := by
          by_contra hnot
          exact hy_not_end (Finset.mem_filter.2 ⟨hyA, hnot⟩)
        refine Finset.mem_sdiff.2 ⟨hsuccA, ?_⟩
        intro hsuccB
        rcases Finset.mem_image.1 hsuccB with ⟨j, hj, heqj⟩
        rw [Finset.mem_range] at hj
        have hy_eq : y = cycShiftBack e (j + 1) := by
          apply cycShift_cancel 1
          rw [← heqj]
          apply cycShift_cancel j
          rw [cycShift_cycShiftBack, cycShift_add, Nat.add_comm 1 j, cycShift_cycShiftBack]
        by_cases hj1 : j + 1 < r
        · exact hyB (hy_eq ▸ Finset.mem_image.2 ⟨j + 1, Finset.mem_range.2 hj1, rfl⟩)
        · have hjr : j + 1 = r := by omega
          rw [hjr] at hy_eq
          exact hr_not (hy_eq ▸ hyA)
      have huniv : A \ B = Finset.univ := eq_univ_of_cycShiftSet_subset hdiff_ne hdiff_closed
      have : e ∈ A \ B := by rw [huniv]; exact Finset.mem_univ e
      exact (Finset.mem_sdiff.1 this).2 heB
    have hA_eq_B : A = B := Finset.Subset.antisymm hAB hBA
    have hB_eq : B = cycInterval m (cycShiftBack e (r - 1)) r := by
      ext x
      rw [mem_cycInterval_iff _ _ hr_le]
      simp only [B, Finset.mem_image, Finset.mem_range]
      constructor
      · rintro ⟨j, hj, rfl⟩
        have hsh : cycShift (cycShiftBack e (r - 1)) (r - 1 - j) = cycShiftBack e j := by
          apply cycShift_cancel j
          rw [cycShift_cycShiftBack, cycShift_add]
          have hsum : r - 1 - j + j = r - 1 := by omega
          rw [hsum, cycShift_cycShiftBack]
        rw [← hsh, cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega : r - 1 - j < m)]
        omega
      · intro hlt
        set d0 := cycDist m (cycShiftBack e (r - 1)) x with hd0_def
        refine ⟨r - 1 - d0, by omega, ?_⟩
        apply cycShift_cancel (r - 1 - d0)
        rw [cycShift_cycShiftBack]
        have h1 : cycShift (cycShiftBack e (r - 1)) d0 = x := cycShift_cycDist _ _
        rw [← h1, cycShift_add]
        have hsum : d0 + (r - 1 - d0) = r - 1 := by omega
        rw [hsum, cycShift_cycShiftBack]
    have hr_card : r = A.card := by
      rw [hA_eq_B, hB_eq, card_cycInterval _ hr_le]
    refine ⟨cycShiftBack e (A.card - 1), ?_⟩
    rw [← hr_card]
    exact hA_eq_B.trans hB_eq
  · rintro ⟨a, hA⟩
    let k : ℕ := A.card
    have hk_le : k ≤ m := le_of_lt hm_lt
    have hk_pos : 1 ≤ k := hcard_pos
    have hk_lt : k < m := hm_lt
    have hAk : A = cycInterval m a k := hA
    have hends : cycEnds A = {cycShift a (k - 1)} := by
      ext x
      simp only [cycEnds, Finset.mem_filter, Finset.mem_singleton]
      rw [hAk, mem_cycInterval_iff a x hk_le, mem_cycInterval_iff a (cycShift x 1) hk_le]
      constructor
      · rintro ⟨hlt, hnot⟩
        have hdist1 : cycDist m a (cycShift x 1) = (cycDist m a x + 1) % m := by
          have hsh : cycShift a (cycDist m a x + 1) = cycShift x 1 := by
            rw [← cycShift_add, cycShift_cycDist]
          exact ((cycShift_eq_iff a (cycShift x 1) (cycDist m a x + 1)).1 hsh).symm
        rw [hdist1, Nat.mod_eq_of_lt (by omega : cycDist m a x + 1 < m)] at hnot
        have hdeq : cycDist m a x = k - 1 := by omega
        rw [← hdeq, cycShift_cycDist]
      · rintro rfl
        rw [cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega : k - 1 < m),
          cycShift_add, cycDist_cycShift_right,
          Nat.mod_eq_of_lt (by omega : k - 1 + 1 < m)]
        omega
    rw [hends, Finset.card_singleton]

/-- Monotone step lower bound for cyclic jump sumsets: each unit increase in interval length
adds at least one element whenever the final sumset is proper. -/
theorem cyclic_sumset_card_step {m a b : ℕ} {J : Finset (Fin m)} (hJ : J.Nonempty)
    (ha : 1 ≤ a) (hab : a ≤ b) (hproper : cycSumset J b ≠ Finset.univ) :
    (cycSumset J a).card + (b - a) ≤ (cycSumset J b).card := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hEq : a = b + 1
    · subst hEq; simp
    · have hab' : a ≤ b := by omega
      have hb1 : 1 ≤ b := le_trans ha hab'
      have hsub : cycSumset J b ⊆ cycSumset J (b + 1) := cycSumset_mono J (Nat.le_succ b)
      have hproper_b : cycSumset J b ≠ Finset.univ := fun heq =>
        hproper (Finset.eq_univ_iff_forall.2 fun x => hsub (heq ▸ Finset.mem_univ x))
      have hne_b : (cycSumset J b).Nonempty := by
        obtain ⟨j, hj⟩ := hJ
        exact ⟨cycShift j 1, mem_cycSumset_iff.2 ⟨j, hj, 1, le_refl 1, hb1, rfl⟩⟩
      have hends : 1 ≤ (cycEnds (cycSumset J b)).card :=
        Finset.card_pos.2 (cycEnds_nonempty_of_ne_univ hne_b hproper_b)
      have hstep : (cycSumset J (b + 1)).card =
          (cycSumset J b).card + (cycEnds (cycSumset J b)).card := by
        rw [cycSumset_succ J hb1, card_union_cycShiftSet]
      have hih := ih hab' hproper_b
      omega

/-- **Exact Cyclic Gap-Sumset Lower Bound:** For any nonempty `J ⊆ Fin m` and `L ≥ 1` with
`J + [1, L] ≠ univ`, `|J + [1, L]| ≥ |J| + L - 1`. -/
theorem cyclic_sumset_card_ge {m L : ℕ} {J : Finset (Fin m)} (hJ : J.Nonempty)
    (hL : 1 ≤ L) (hproper : cycSumset J L ≠ Finset.univ) :
    J.card + L - 1 ≤ (cycSumset J L).card := by
  have hstep := cyclic_sumset_card_step hJ (le_refl 1) hL hproper
  rw [cycSumset_one, card_cycShiftSet] at hstep
  omega

/-- Closed-form sumset of a contiguous cyclic interval `[a, a + k - 1]` with `[1, L]`. -/
lemma cycSumset_cycInterval {m k L : ℕ} (a : Fin m) (hk : 1 ≤ k) (hL : 1 ≤ L)
    (hbound : k + L - 1 ≤ m) :
    cycSumset (cycInterval m a k) L = cycInterval m (cycShift a 1) (k + L - 1) := by
  ext x
  rw [mem_cycSumset_iff, mem_cycInterval_iff _ _ hbound]
  constructor
  · rintro ⟨j, hj, t, ht1, htL, rfl⟩
    have hjlt : cycDist m a j < k := (mem_cycInterval_iff a j (by omega)).1 hj
    have hsh : cycShift (cycShift a 1) (cycDist m a j + t - 1) = cycShift j t := by
      rw [cycShift_add]
      have hsum : 1 + (cycDist m a j + t - 1) = cycDist m a j + t := by omega
      rw [hsum, ← cycShift_add, cycShift_cycDist]
    rw [← hsh, cycDist_cycShift_right,
      Nat.mod_eq_of_lt (by omega : cycDist m a j + t - 1 < m)]
    omega
  · intro hlt
    set r := cycDist m (cycShift a 1) x
    by_cases hr : r < k
    · refine ⟨cycShift a r, ?_, 1, le_refl 1, hL, ?_⟩
      · rw [mem_cycInterval_iff a _ (by omega), cycDist_cycShift_right,
          Nat.mod_eq_of_lt (by omega : r < m)]
        exact hr
      · rw [cycShift_add, Nat.add_comm r 1, ← cycShift_add, cycShift_cycDist]
    · refine ⟨cycShift a (k - 1), ?_, r - (k - 1) + 1, by omega, by omega, ?_⟩
      · rw [mem_cycInterval_iff a _ (by omega), cycDist_cycShift_right,
          Nat.mod_eq_of_lt (by omega : k - 1 < m)]
        omega
      · rw [cycShift_add]
        have hsum : k - 1 + (r - (k - 1) + 1) = 1 + r := by omega
        rw [hsum, ← cycShift_add, cycShift_cycDist]

/-- Complement of `cycInterval m (cycShift a 1) (k + L - 1)` when `k + p + L - 1 = m`. -/
lemma univ_sdiff_cycSumset_cycInterval {m k p L : ℕ} (a : Fin m) (hk : 1 ≤ k) (hp : 1 ≤ p)
    (hL : 1 ≤ L) (hsum : k + p + L - 1 = m) :
    Finset.univ \ cycSumset (cycInterval m a k) L =
      cycInterval m (cycShiftBack a (p - 1)) p := by
  have hbound : k + L - 1 < m := by omega
  have htarget : cycInterval m (cycShiftBack a (p - 1)) p =
      cycInterval m (cycShiftBack a (p - 1)) ((p - 1) + 1) := by
    congr 1; omega
  rw [cycSumset_cycInterval a hk hL (le_of_lt hbound), htarget]
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
  rw [mem_cycInterval_iff _ _ (le_of_lt hbound),
    mem_cycInterval_back_iff a x (by omega : p - 1 < m)]
  by_cases hxa : x = a
  · rw [hxa, cycDist_self]
    have h1 : cycShift (cycShift a 1) (m - 1) = a := by
      rw [cycShift_add]
      have h1m : 1 + (m - 1) = m := by omega
      rw [h1m, cycShift_period]
    have hda : cycDist m (cycShift a 1) a = m - 1 := by
      have hmod := (cycShift_eq_iff (cycShift a 1) a (m - 1)).1 h1
      rw [Nat.mod_eq_of_lt (by omega : m - 1 < m)] at hmod
      exact hmod.symm
    rw [hda]
    omega
  · set d0 := cycDist m a x with hd0_def
    have hpos : 1 ≤ d0 := cycDist_pos_of_ne (Ne.symm hxa)
    have hlt : d0 < m := cycDist_lt a x
    have hsymm : d0 + cycDist m x a = m := cycDist_symm_add (Ne.symm hxa)
    have hsh : cycShift (cycShift a 1) (d0 - 1) = x := by
      rw [cycShift_add]
      have h1 : 1 + (d0 - 1) = d0 := by omega
      rw [h1, cycShift_cycDist]
    have hdist1 : cycDist m (cycShift a 1) x = d0 - 1 := by
      rw [← hsh, cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega : d0 - 1 < m)]
    rw [hdist1]
    omega

/-- **Exact Equality Rigidity (`L ≥ 2`):** When `2 ≤ L`, `J` and `P` are nonempty with
`Disjoint P (cycSumset J L)` and `|J| + |P| + L - 1 = m`, both `J` and `P` are single contiguous
cyclic intervals sharing a unique endpoint `a : Fin m`. -/
theorem cyclic_sumset_equality_unique_run {m L : ℕ} {J P : Finset (Fin m)}
    (hL : 2 ≤ L) (hJ : J.Nonempty) (hP : P.Nonempty)
    (hdisj : Disjoint P (cycSumset J L))
    (hsum : J.card + P.card + L - 1 = m) :
    ∃! a : Fin m, J = cycInterval m a J.card ∧
      P = cycInterval m (cycShiftBack a (P.card - 1)) P.card := by
  have hJ1 : 1 ≤ J.card := Finset.card_pos.2 hJ
  have hP1 : 1 ≤ P.card := Finset.card_pos.2 hP
  have hproper : cycSumset J L ≠ Finset.univ := by
    intro huniv
    obtain ⟨p, hp⟩ := hP
    exact Finset.disjoint_left.1 hdisj hp (huniv ▸ Finset.mem_univ p)
  have hcard_le : P.card + (cycSumset J L).card ≤ m := by
    have h := Finset.card_union_of_disjoint hdisj
    have hle : (P ∪ cycSumset J L).card ≤ (Finset.univ : Finset (Fin m)).card :=
      Finset.card_le_univ _
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  have hstep2 : (cycSumset J 2).card + (L - 2) ≤ (cycSumset J L).card :=
    cyclic_sumset_card_step hJ (by omega) hL hproper
  have hcard2 : (cycSumset J 2).card = J.card + (cycEnds J).card := by
    rw [cycSumset_succ J (le_refl 1), cycSumset_one, card_union_cycShiftSet,
      card_cycShiftSet, cycEnds_cycShiftSet, card_cycShiftSet]
  have hJ_proper : J ≠ Finset.univ := by
    intro huniv
    have hsub : cycShiftSet J ⊆ cycSumset J L := by
      rw [← cycSumset_one]
      exact cycSumset_mono J (by omega)
    have hcard : (cycShiftSet J).card = m := by
      rw [card_cycShiftSet, huniv, Finset.card_univ, Fintype.card_fin]
    have huniv' : cycShiftSet J = Finset.univ :=
      Finset.eq_univ_of_card _ (by simpa [Fintype.card_fin] using hcard)
    exact hproper (Finset.eq_univ_iff_forall.2 fun x => hsub (huniv' ▸ Finset.mem_univ x))
  have hends_pos : 1 ≤ (cycEnds J).card :=
    Finset.card_pos.2 (cycEnds_nonempty_of_ne_univ hJ hJ_proper)
  have hends_eq1 : (cycEnds J).card = 1 := by omega
  obtain ⟨a, hJa⟩ := (card_cycEnds_eq_one_iff_cycInterval hJ hJ_proper).1 hends_eq1
  have hP_eq : P = cycInterval m (cycShiftBack a (P.card - 1)) P.card := by
    have hsub : P ⊆ Finset.univ \ cycSumset J L := by
      intro x hx
      exact Finset.mem_sdiff.2 ⟨Finset.mem_univ x, Finset.disjoint_left.1 hdisj hx⟩
    have hge := cyclic_sumset_card_ge hJ (by omega) hproper
    have hcard_eq : (Finset.univ \ cycSumset J L).card = P.card := by
      have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (cycSumset J L))
      simp only [Finset.card_univ, Fintype.card_fin] at hc
      omega
    have hPsdiff : P = Finset.univ \ cycSumset J L :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard_eq)
    have hcomp := univ_sdiff_cycSumset_cycInterval a hJ1 hP1 (by omega) hsum
    rw [← hJa] at hcomp
    exact hPsdiff.trans hcomp
  refine ⟨a, ⟨hJa, hP_eq⟩, ?_⟩
  rintro a' ⟨hJa', _⟩
  exact (cycInterval_start_unique hJ1 (by omega : J.card < m) (hJa.symm.trans hJa')).symm

/-- **Exact Dichotomy at `L = 1, m = 4, |J| = |P| = 2`:** Either `J` and `P` are contiguous
cyclic intervals sharing a unique endpoint `a : Fin 4`, or `J = P = {a, a + 2}` is antipodal. -/
theorem cyclic_sumset_len_one_four {J P : Finset (Fin 4)}
    (hJ : J.card = 2) (hP : P.card = 2) (hdisj : Disjoint P (cycSumset J 1)) :
    (∃! a : Fin 4, J = cycInterval 4 a 2 ∧ P = cycInterval 4 (cycShiftBack a 1) 2) ∨
      (∃ a : Fin 4, J = {a, cycShift a 2} ∧ P = J) := by
  have hPsdiff : P = Finset.univ \ cycSumset J 1 := by
    have hsub : P ⊆ Finset.univ \ cycSumset J 1 := fun x hx =>
      Finset.mem_sdiff.2 ⟨Finset.mem_univ x, Finset.disjoint_left.1 hdisj hx⟩
    have hcs : (cycSumset J 1).card = 2 := by rw [cycSumset_one, card_cycShiftSet, hJ]
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (cycSumset J 1))
    rw [hcs] at hc
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨x, y, hxy, hJxy⟩ := Finset.card_eq_two.1 hJ
  have hd1 : 1 ≤ cycDist 4 x y := cycDist_pos_of_ne hxy
  have hd3 : cycDist 4 x y ≤ 3 := by have := cycDist_lt x y; omega
  have hcases : cycDist 4 x y = 1 ∨ cycDist 4 x y = 2 ∨ cycDist 4 x y = 3 := by omega
  rcases hcases with h1 | h2 | h3
  · left
    have hy : y = cycShift x 1 := by rw [← h1, cycShift_cycDist]
    have hJint : J = cycInterval 4 x 2 := by
      rw [hJxy, hy]
      ext z
      simp only [cycInterval, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (hz | hz)
        · exact ⟨0, by omega, by rw [hz, cycShift_zero]⟩
        · exact ⟨1, by omega, hz.symm⟩
      · rintro ⟨t, ht, rfl⟩
        have ht01 : t = 0 ∨ t = 1 := by omega
        rcases ht01 with rfl | rfl
        · exact Or.inl (cycShift_zero x)
        · exact Or.inr rfl
    have hPint : P = cycInterval 4 (cycShiftBack x 1) 2 := by
      rw [hPsdiff, hJint]
      exact univ_sdiff_cycSumset_cycInterval x (by omega) (by omega) (le_refl 1) (by omega)
    refine ⟨x, ⟨hJint, hPint⟩, ?_⟩
    rintro a' ⟨hJa', _⟩
    exact (cycInterval_start_unique (by omega) (by omega) (hJint.symm.trans hJa')).symm
  · right
    have hy : y = cycShift x 2 := by rw [← h2, cycShift_cycDist]
    have hJeq : J = {x, cycShift x 2} := by rw [hJxy, hy]
    refine ⟨x, hJeq, ?_⟩
    rw [hPsdiff, hJeq, cycSumset_one]
    ext z
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, cycShiftSet, Finset.mem_image,
      Finset.mem_insert, Finset.mem_singleton]
    have hx4 : ∀ t : ℕ, cycShift (cycShift x t) 1 = cycShift x (t + 1) := fun t => cycShift_add x t 1
    have hdist_lt : cycDist 4 x z < 4 := cycDist_lt x z
    have hcases_z : cycDist 4 x z = 0 ∨ cycDist 4 x z = 1 ∨ cycDist 4 x z = 2 ∨
        cycDist 4 x z = 3 := by omega
    rcases hcases_z with hz | hz | hz | hz
    · have hzx : z = x := ((cycDist_eq_zero_iff x z).1 hz).symm
      rw [hzx]
      constructor
      · intro _; exact Or.inl rfl
      · rintro _ ⟨u, hu | hu, heq⟩
        · rw [hu] at heq
          have hmod := (cycShift_eq_iff x x 1).1 heq
          rw [cycDist_self] at hmod; omega
        · rw [hu, hx4] at heq
          have hmod := (cycShift_eq_iff x x 3).1 heq
          rw [cycDist_self] at hmod; omega
    · have hzx : z = cycShift x 1 := by rw [← hz, cycShift_cycDist]
      rw [hzx]
      constructor
      · intro hnot
        exfalso
        exact hnot ⟨x, Or.inl rfl, rfl⟩
      · rintro (h | h)
        · have := congr_arg (cycDist 4 x) h
          rw [cycDist_cycShift_right, cycDist_self] at this; omega
        · have := congr_arg (cycDist 4 x) h
          rw [cycDist_cycShift_right, cycDist_cycShift_right] at this; omega
    · have hzx : z = cycShift x 2 := by rw [← hz, cycShift_cycDist]
      rw [hzx]
      constructor
      · intro _; exact Or.inr rfl
      · rintro _ ⟨u, hu | hu, heq⟩
        · rw [hu] at heq
          have := congr_arg (cycDist 4 x) heq
          rw [cycDist_cycShift_right, cycDist_cycShift_right] at this; omega
        · rw [hu, hx4] at heq
          have := congr_arg (cycDist 4 x) heq
          rw [cycDist_cycShift_right, cycDist_cycShift_right] at this; omega
    · have hzx : z = cycShift x 3 := by rw [← hz, cycShift_cycDist]
      rw [hzx]
      constructor
      · intro hnot
        exfalso
        exact hnot ⟨cycShift x 2, Or.inr rfl, hx4 2⟩
      · rintro (h | h)
        · have := congr_arg (cycDist 4 x) h
          rw [cycDist_cycShift_right, cycDist_self] at this; omega
        · have := congr_arg (cycDist 4 x) h
          rw [cycDist_cycShift_right, cycDist_cycShift_right] at this; omega
  · left
    have hsymm := cycDist_symm_add hxy
    have hx : x = cycShift y 1 := by
      have hyx : cycDist 4 y x = 1 := by omega
      rw [← hyx, cycShift_cycDist]
    have hJint : J = cycInterval 4 y 2 := by
      rw [hJxy, hx]
      ext z
      simp only [cycInterval, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro (hz | hz)
        · exact ⟨1, by omega, hz.symm⟩
        · exact ⟨0, by omega, by rw [hz, cycShift_zero]⟩
      · rintro ⟨t, ht, rfl⟩
        have ht01 : t = 0 ∨ t = 1 := by omega
        rcases ht01 with rfl | rfl
        · exact Or.inr (cycShift_zero y)
        · exact Or.inl rfl
    have hPint : P = cycInterval 4 (cycShiftBack y 1) 2 := by
      rw [hPsdiff, hJint]
      exact univ_sdiff_cycSumset_cycInterval y (by omega) (by omega) (le_refl 1) (by omega)
    refine ⟨y, ⟨hJint, hPint⟩, ?_⟩
    rintro a' ⟨hJa', _⟩
    exact (cycInterval_start_unique (by omega) (by omega) (hJint.symm.trans hJa')).symm

/-- **Unified Cyclic Interval Sumset Rigidity Theorem:** Combines the sharp cyclic sumset lower
bound (`J.card + L - 1 ≤ (cycSumset J L).card`) and exact unique-run equality rigidity for `L ≥ 2`. -/
theorem cyclic_interval_sumset_rigidity {m L : ℕ} {J P : Finset (Fin m)}
    (hL : 1 ≤ L) (hJ : J.Nonempty) (hP : P.Nonempty)
    (hdisj : Disjoint P (cycSumset J L)) :
    J.card + P.card + L - 1 ≤ m ∧
      (2 ≤ L → J.card + P.card + L - 1 = m →
        ∃! a : Fin m, J = cycInterval m a J.card ∧
          P = cycInterval m (cycShiftBack a (P.card - 1)) P.card) := by
  have hproper : cycSumset J L ≠ Finset.univ := by
    intro huniv
    obtain ⟨p, hp⟩ := hP
    exact Finset.disjoint_left.1 hdisj hp (huniv ▸ Finset.mem_univ p)
  have hge := cyclic_sumset_card_ge hJ hL hproper
  have hcard_le : P.card + (cycSumset J L).card ≤ m := by
    have h := Finset.card_union_of_disjoint hdisj
    have hle : (P ∪ cycSumset J L).card ≤ (Finset.univ : Finset (Fin m)).card :=
      Finset.card_le_univ _
    simp only [Finset.card_univ, Fintype.card_fin] at hle
    omega
  refine ⟨by omega, fun hL2 hsum =>
    cyclic_sumset_equality_unique_run hL2 hJ hP hdisj hsum⟩

end CyclicCombinatorics

/-! ## Section 2: Two-Law Measured Relations & Deterministic Large-Neighborhood Link Composition -/

section MeasuredLinkComposition

section MassBasics

variable {V : Type*}

/-- Total measure `μ(S) = ∑ x ∈ S, μ x` of a finite vertex subset `S`. -/
def mass (μ : V → ℝ) (S : Finset V) : ℝ :=
  ∑ x ∈ S, μ x

lemma mass_nonneg {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (S : Finset V) : 0 ≤ mass μ S :=
  Finset.sum_nonneg fun x _ => hμ x

lemma mass_mono {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) {S T : Finset V} (h : S ⊆ T) :
    mass μ S ≤ mass μ T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => hμ x

lemma mass_le_of_mem {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) {S : Finset V} {x : V} (hx : x ∈ S) :
    μ x ≤ mass μ S :=
  Finset.single_le_sum (fun y _ => hμ y) hx

lemma nonempty_of_mass_pos {μ : V → ℝ} {S : Finset V} (hpos : 0 < mass μ S) : S.Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  simp [hemp, mass] at hpos

lemma mass_sdiff_add_inter [DecidableEq V] (μ : V → ℝ) (A B : Finset V) :
    mass μ (A \ B) + mass μ (A ∩ B) = mass μ A := by
  unfold mass
  rw [← Finset.sum_union (disjoint_sdiff_inter A B), Finset.sdiff_union_inter]

lemma mass_union_le [DecidableEq V] {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (A B : Finset V) :
    mass μ (A ∪ B) ≤ mass μ A + mass μ B := by
  have hunion : A ∪ B = A ∪ (B \ A) := by
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]; tauto
  have hmono : mass μ (B \ A) ≤ mass μ B := mass_mono hμ Finset.sdiff_subset
  have hsum : mass μ (A ∪ B) = mass μ A + mass μ (B \ A) := by
    unfold mass
    rw [hunion, Finset.sum_union disjoint_sdiff_self_right]
  linarith

lemma mass_biUnion_le {α : Type*} [DecidableEq V] {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (s : Finset α) (f : α → Finset V) :
    mass μ (s.biUnion f) ≤ ∑ a ∈ s, mass μ (f a) := by
  induction s using Finset.induction_on with
  | empty => simp [mass]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := mass_union_le hμ (f a) (s.biUnion f)
    linarith

/-- Exact `s`-step directed walk in an arbitrary binary relation `T : ι → ι → Prop`. -/
def RelWalk {ι : Type*} (T : ι → ι → Prop) : ℕ → ι → ι → Prop
  | 0, a, b => a = b
  | s + 1, a, b => ∃ c : ι, T a c ∧ RelWalk T s c b

lemma relWalk_adj_iff_reachIn {ι : Type*} (B : Digraph ι) (s : ℕ) (a b : ι) :
    RelWalk B.adj s a b ↔ ReachIn B s a b := by
  induction s generalizing a with
  | zero => rfl
  | succ s ih =>
    simp only [RelWalk, ReachIn]
    exact exists_congr fun c => and_congr_right fun _ => ih c

end MassBasics

section NeighborhoodComposition

variable {V : Type*} [Fintype V]

/-- Single-vertex open out-neighborhood `O_u = {y | u → y}`. -/
noncomputable def outNbhd (D : Digraph V) (u : V) : Finset V :=
  D.outN {u}

/-- Single-vertex open in-neighborhood `I_v = {x | x → v}`. -/
noncomputable def inNbhd (D : Digraph V) (v : V) : Finset V :=
  D.inN {v}

@[simp]
lemma mem_outNbhd {D : Digraph V} {u y : V} : y ∈ outNbhd D u ↔ D.adj u y := by
  simp [outNbhd, Digraph.mem_outN]

@[simp]
lemma mem_inNbhd {D : Digraph V} {v x : V} : x ∈ inNbhd D v ↔ D.adj x v := by
  simp [inNbhd, Digraph.mem_inN]

variable [DecidableEq V]

/-- **Length-1 Forward Hit Lemma:** If `u` misses at most `η` of `K_j` in measure `μ`, then `O_u`
hits every subset `S ⊆ K_j` of `μ`-mass strictly exceeding `η`. -/
theorem out_hit_of_missing_le {D : Digraph V} {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {K S : Finset V} {u : V} {η : ℝ}
    (hSK : S ⊆ K) (hmiss : mass μ (K \ outNbhd D u) ≤ η) (hS : η < mass μ S) :
    ∃ y ∈ S, D.adj u y := by
  by_contra hno
  push Not at hno
  have hsub : S ⊆ K \ outNbhd D u := fun y hy =>
    Finset.mem_sdiff.2 ⟨hSK hy, by simp [mem_outNbhd, hno y hy]⟩
  have hle : mass μ S ≤ mass μ (K \ outNbhd D u) := mass_mono hμ hsub
  linarith

/-- **Length-1 Backward Hit Lemma:** If `v` misses at most `η` of `K_i` in measure `μ`, then `I_v`
hits every subset `S ⊆ K_i` of `μ`-mass strictly exceeding `η`. -/
theorem in_hit_of_missing_le {D : Digraph V} {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {K S : Finset V} {v : V} {η : ℝ}
    (hSK : S ⊆ K) (hmiss : mass μ (K \ inNbhd D v) ≤ η) (hS : η < mass μ S) :
    ∃ x ∈ S, D.adj x v := by
  by_contra hno
  push Not at hno
  have hsub : S ⊆ K \ inNbhd D v := fun x hx =>
    Finset.mem_sdiff.2 ⟨hSK hx, by simp [mem_inNbhd, hno x hx]⟩
  have hle : mass μ S ≤ mass μ (K \ inNbhd D v) := mass_mono hμ hsub
  linarith

/-- **Length-2 Deterministic Link Composition:** If `u` misses `≤ η` of middle core `M` and `v`
misses `≤ η` of `M`, while `2 * η < μ(M)`, then `u` reaches `v` in exactly `2` steps through `M`. -/
theorem link_compose_two {D : Digraph V} {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {M : Finset V} {u v : V} {η : ℝ}
    (hM : 2 * η < mass μ M)
    (hout : mass μ (M \ outNbhd D u) ≤ η)
    (hin : mass μ (M \ inNbhd D v) ≤ η) :
    ∃ z ∈ M, D.adj u z ∧ D.adj z v := by
  have hsplit := mass_sdiff_add_inter μ M (outNbhd D u)
  have hS : η < mass μ (M ∩ outNbhd D u) := by linarith
  obtain ⟨z, hz, hzv⟩ := in_hit_of_missing_le hμ Finset.inter_subset_left hin hS
  rcases Finset.mem_inter.1 hz with ⟨hzM, hzu⟩
  exact ⟨z, hzM, mem_outNbhd.1 hzu, hzv⟩

/-- **Multi-Step Deterministic Walk Composition:** Along any template walk `i₀ → i₁ → ... → i_s`
of length `s ≥ 2`, every `u ∈ K i₀` and every `v ∈ K i_s` are joined by a directed walk in `D`
of exact length `s`. -/
theorem compose_core_links {ι : Type*} {D : Digraph V} {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {T : ι → ι → Prop} {K : ι → Finset V} {η : ℝ}
    (hcore : ∀ i : ι, 1 - η ≤ mass μ (K i))
    (hη : 3 * η < 1)
    (hout : ∀ i j : ι, T i j → ∀ u ∈ K i, mass μ (K j \ outNbhd D u) ≤ η)
    (hin : ∀ i j : ι, T i j → ∀ v ∈ K j, mass μ (K i \ inNbhd D v) ≤ η)
    {s : ℕ} (hs : 2 ≤ s) {i j : ι} (hwalk : RelWalk T s i j)
    {u v : V} (hu : u ∈ K i) (hv : v ∈ K j) :
    ReachIn D s u v := by
  induction s generalizing i u with
  | zero => omega
  | succ s ih =>
    rcases hwalk with ⟨k, hik, hrest⟩
    by_cases hs2 : s = 1
    · subst hs2
      rcases hrest with ⟨j', hkj', rfl⟩
      have hMk : 2 * η < mass μ (K k) := by linarith [hcore k]
      obtain ⟨z, _, huz, hzv⟩ := link_compose_two hμ hMk (hout i k hik u hu) (hin k j' hkj' v hv)
      exact ⟨z, huz, ⟨v, hzv, rfl⟩⟩
    · have hs_ge : 2 ≤ s := by omega
      have hη_nonneg : 0 ≤ η :=
        le_trans (mass_nonneg hμ (K k \ outNbhd D u)) (hout i k hik u hu)
      have hKk : η < mass μ (K k) := by linarith [hcore k]
      obtain ⟨w, hwK, huw⟩ := out_hit_of_missing_le hμ (Finset.Subset.refl _) (hout i k hik u hu) hKk
      exact ⟨w, huw, ih hs_ge hrest hwK⟩

/-- **Unified Two-Law Set-to-Set Link Composition (`s ≥ 1`):** Given a template walk of length
`s ≥ 1` from `i` to `j`, any nonempty subset `S_out ⊆ K i`, and any subset `S_in ⊆ K j` of
`p`-mass `> η`, there exist `u ∈ S_out` and `v ∈ S_in` joined by a directed walk in `D` of exact
length `s`. -/
theorem link_compose_walk {ι : Type*} {D : Digraph V} {p : V → ℝ} (hp : ∀ x, 0 ≤ p x)
    {T : ι → ι → Prop} {K : ι → Finset V} {η : ℝ}
    (hcore : ∀ i : ι, 1 - η ≤ mass p (K i))
    (hη : 3 * η < 1)
    (hout : ∀ i j : ι, T i j → ∀ u ∈ K i, mass p (K j \ outNbhd D u) ≤ η)
    (hin : ∀ i j : ι, T i j → ∀ v ∈ K j, mass p (K i \ inNbhd D v) ≤ η)
    {s : ℕ} (hs : 1 ≤ s) {i j : ι} (hwalk : RelWalk T s i j)
    {S_out S_in : Finset V} (hSout_sub : S_out ⊆ K i) (hSin_sub : S_in ⊆ K j)
    (hSout_ne : S_out.Nonempty) (hSin_mass : η < mass p S_in) :
    ∃ u ∈ S_out, ∃ v ∈ S_in, ReachIn D s u v := by
  obtain ⟨u, hu⟩ := hSout_ne
  cases s with
  | zero => omega
  | succ s' =>
    rcases hwalk with ⟨k, hik, hrest⟩
    by_cases hs0 : s' = 0
    · subst hs0
      subst hrest
      obtain ⟨v, hv, huv⟩ :=
        out_hit_of_missing_le hp hSin_sub (hout i k hik u (hSout_sub hu)) hSin_mass
      exact ⟨u, hu, v, hv, ⟨v, huv, rfl⟩⟩
    · have hs2 : 2 ≤ s' + 1 := by omega
      have hη_nonneg : 0 ≤ η :=
        le_trans (mass_nonneg hp (K k \ outNbhd D u)) (hout i k hik u (hSout_sub hu))
      obtain ⟨v, hv⟩ := nonempty_of_mass_pos (lt_of_le_of_lt hη_nonneg hSin_mass)
      exact ⟨u, hu, v, hv,
        compose_core_links hp hcore hη hout hin hs2 ⟨k, hik, hrest⟩ (hSout_sub hu) (hSin_sub hv)⟩

end NeighborhoodComposition

end MeasuredLinkComposition

/-! ## Section 3: Exact Two-Weight Cyclic-Interval Partition Cleanup & Load Averaging -/

section TwoWeightPartitionCleanup

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Canonical quantitative tolerance `η(q, d) = 1 / (64 * q * (q * d + 1))`. -/
noncomputable def cleanupEta (q d : ℕ) : ℝ :=
  1 / (64 * (q : ℝ) * ((q * d + 1 : ℕ) : ℝ))

/-- Visible out-classes of vertex `x` under law `w` above threshold `η`. -/
noncomputable def visOut {m : ℕ} (D : Digraph V) (w : V → ℝ) (K : Fin m → Finset V) (η : ℝ)
    (x : V) : Finset (Fin m) :=
  Finset.univ.filter fun j => η < mass w (outNbhd D x ∩ K j)

/-- Visible in-classes of vertex `x` under law `p` above threshold `η`. -/
noncomputable def visIn {m : ℕ} (D : Digraph V) (p : V → ℝ) (K : Fin m → Finset V) (η : ℝ)
    (x : V) : Finset (Fin m) :=
  Finset.univ.filter fun i => η < mass p (inNbhd D x ∩ K i)

private lemma cleanupEta_pos {q d : ℕ} (hq : 3 ≤ q) : 0 < cleanupEta q d := by
  unfold cleanupEta
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hm0 : (0 : ℝ) < ((q * d + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.succ_pos (q * d))
  positivity

private lemma three_mul_cleanupEta_lt_one {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d) :
    3 * cleanupEta q d < 1 := by
  unfold cleanupEta
  have hq_ge : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hm_ge : (4 : ℝ) ≤ ((q * d + 1 : ℕ) : ℝ) := by
    have : 4 ≤ q * d + 1 := by nlinarith
    exact_mod_cast this
  have hden : (0 : ℝ) < 64 * (q : ℝ) * ((q * d + 1 : ℕ) : ℝ) := by positivity
  rw [mul_one_div, div_lt_one hden]
  nlinarith

private lemma cleanup_margin_ineq {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d) :
    ((q : ℝ) * (((q * d + 1 : ℕ) : ℝ) + 1) + 1) * cleanupEta q d ≤ 1 / 32 := by
  unfold cleanupEta
  let m : ℕ := q * d + 1
  have hm_ge : 4 ≤ m := by dsimp only [m]; nlinarith
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hden : (0 : ℝ) < 64 * (q : ℝ) * (m : ℝ) := by positivity
  rw [mul_one_div, div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 32)]
  have hq_le : (q : ℝ) + 1 ≤ (q : ℝ) * (m : ℝ) := by
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
    have hq3 : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  nlinarith

private lemma cleanup_h_le {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d) :
    15 / (16 * (q : ℝ)) ≤
      (31 / 32 - cleanupEta q d) / (q : ℝ) - (((q * d + 1 : ℕ) : ℝ) + 1) * cleanupEta q d := by
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hmarg := cleanup_margin_ineq hq hd
  rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
  have hmul : (q : ℝ) * (15 / (16 * (q : ℝ)) + (((q * d + 1 : ℕ) : ℝ) + 1) * cleanupEta q d) ≤
      (q : ℝ) * ((31 / 32 - cleanupEta q d) / (q : ℝ)) := by
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hq0
    have h1 : (q : ℝ) * (15 / (16 * (q : ℝ))) = 15 / 16 := by field_simp [hqne]
    have h2 : (q : ℝ) * ((31 / 32 - cleanupEta q d) / (q : ℝ)) = 31 / 32 - cleanupEta q d := by
      field_simp [hqne]
    rw [mul_add, h1, h2]
    linarith
  nlinarith

private lemma cleanup_d_mul_eta_lt_h {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d) :
    (d : ℝ) * cleanupEta q d < 15 / (16 * (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hd_lt : d < q * d + 1 := by nlinarith
  have hmη : ((q * d + 1 : ℕ) : ℝ) * cleanupEta q d = 1 / (64 * (q : ℝ)) := by
    unfold cleanupEta
    have hm_ne : ((q * d + 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (q * d))
    have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    field_simp [hm_ne, hq_ne]
  have hη_pos : 0 < cleanupEta q d := cleanupEta_pos hq
  have hdm : (d : ℝ) ≤ ((q * d + 1 : ℕ) : ℝ) := by exact_mod_cast (le_of_lt hd_lt)
  have h1 : (d : ℝ) * cleanupEta q d ≤ ((q * d + 1 : ℕ) : ℝ) * cleanupEta q d := by nlinarith
  have h2 : 1 / (64 * (q : ℝ)) < 15 / (16 * (q : ℝ)) := by
    have hq64 : (0 : ℝ) < 64 * (q : ℝ) := by positivity
    have hq16 : (0 : ℝ) < 16 * (q : ℝ) := by positivity
    rw [div_lt_div_iff₀ hq64 hq16]
    nlinarith
  linarith

private lemma mass_partition_cores {m : ℕ} (μ : V → ℝ) (K : Fin m → Finset V)
    (hK_disj : Pairwise fun i j => Disjoint (K i) (K j)) (N : Finset V) :
    mass μ N =
      (∑ i : Fin m, mass μ (N ∩ K i)) + mass μ (N ∩ (Finset.univ \ Finset.univ.biUnion K)) := by
  let U := Finset.univ.biUnion K
  have h1 : mass μ N = mass μ (N ∩ U) + mass μ (N ∩ (Finset.univ \ U)) := by
    have hpart : (N ∩ U) ∪ (N ∩ (Finset.univ \ U)) = N := by
      ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ,
        true_and]
      tauto
    have hdisj : Disjoint (N ∩ U) (N ∩ (Finset.univ \ U)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.1 (Finset.mem_inter.1 hx2).2).2 (Finset.mem_inter.1 hx1).2
    unfold mass
    rw [← Finset.sum_union hdisj, hpart]
  have h2 : N ∩ U = Finset.univ.biUnion fun i => N ∩ K i := by
    ext x; simp [U]
  rw [h1, h2]
  unfold mass
  rw [Finset.sum_biUnion fun i _ j _ hij =>
    (hK_disj hij).mono Finset.inter_subset_right Finset.inter_subset_right]

private lemma sum_vis_lower {m : ℕ} {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {K : Fin m → Finset V} (hK_disj : Pairwise fun i j => Disjoint (K i) (K j))
    {η : ℝ} (hunc : mass μ (Finset.univ \ Finset.univ.biUnion K) ≤ η)
    (N : Finset V) :
    let S := Finset.univ.filter fun i : Fin m => η < mass μ (N ∩ K i)
    mass μ N - (((m - S.card : ℕ) : ℝ) + 1) * η ≤ ∑ i ∈ S, mass μ (N ∩ K i) := by
  intro S
  have hpart := mass_partition_cores μ K hK_disj N
  have hsplit : ∑ i : Fin m, mass μ (N ∩ K i) =
      (∑ i ∈ S, mass μ (N ∩ K i)) + ∑ i ∈ Finset.univ \ S, mass μ (N ∩ K i) := by
    rw [add_comm, Finset.sum_sdiff (Finset.subset_univ S)]
  have hsmall : ∑ i ∈ Finset.univ \ S, mass μ (N ∩ K i) ≤ ((Finset.univ \ S).card : ℝ) * η := by
    calc
      ∑ i ∈ Finset.univ \ S, mass μ (N ∩ K i)
        ≤ ∑ _i ∈ Finset.univ \ S, η := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hnot : i ∉ S := (Finset.mem_sdiff.1 hi).2
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
            exact hnot
      _ = ((Finset.univ \ S).card : ℝ) * η := by simp [nsmul_eq_mul]
  have hcard : (Finset.univ \ S).card = m - S.card := by
    have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    simp only [Finset.card_univ, Fintype.card_fin] at hc
    omega
  have huncN : mass μ (N ∩ (Finset.univ \ Finset.univ.biUnion K)) ≤ η :=
    le_trans (mass_mono hμ Finset.inter_subset_right) hunc
  rw [hcard] at hsmall
  linarith

omit [Fintype V] in
private lemma twoLaw_disjoint_core_bound {w p : V → ℝ} (hp : ∀ x, 0 ≤ p x)
    {C A B : Finset V} {η : ℝ}
    (hAC : A ⊆ C) (hBC : B ⊆ C) (hdisj : Disjoint A B)
    (hpC : mass p C ≤ 1 + η)
    (hdisc : ∑ x ∈ C, max (w x - p x) 0 ≤ 1 / 16) :
    mass w A + mass p B ≤ 1 + η + 1 / 16 := by
  have hdiff : mass w A - mass p A ≤ ∑ x ∈ C, max (w x - p x) 0 := by
    unfold mass
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ x ∈ A, (w x - p x) ≤ ∑ x ∈ A, max (w x - p x) 0 :=
        Finset.sum_le_sum fun x _ => le_max_left _ _
      _ ≤ ∑ x ∈ C, max (w x - p x) 0 :=
        Finset.sum_le_sum_of_subset_of_nonneg hAC fun x _ _ => le_max_right _ _
  have hunion : mass p A + mass p B ≤ mass p C := by
    unfold mass
    rw [← Finset.sum_union hdisj]
    exact mass_mono hp (Finset.union_subset hAC hBC)
  linarith

/-- Helper: visible-class mass sum, minimum size `d + 1`, and exact total deficit bound `≤ 1 - h`. -/
private lemma cleanup_vis_stats {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {K : Fin (q * d + 1) → Finset V}
    (hK_disj : Pairwise fun i j => Disjoint (K i) (K j))
    (hcore_up : ∀ i, mass μ (K i) ≤ 1 + cleanupEta q d)
    (hunc : mass μ (Finset.univ \ Finset.univ.biUnion K) ≤ cleanupEta q d)
    {N : Finset V} {x : V}
    (hload : μ x + (q : ℝ) * mass μ N ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32)
    (hlight : μ x ≤ cleanupEta q d) :
    let S := Finset.univ.filter fun i : Fin (q * d + 1) => cleanupEta q d < mass μ (N ∩ K i)
    ((d : ℝ) + 15 / (16 * (q : ℝ)) ≤ ∑ i ∈ S, mass μ (N ∩ K i)) ∧
    (d + 1 ≤ S.card) ∧
    (S.card = d + 1 →
      ∑ i ∈ S, ((1 + cleanupEta q d) - mass μ (N ∩ K i)) ≤ 1 - 15 / (16 * (q : ℝ))) := by
  intro S
  have hη_pos : 0 < cleanupEta q d := cleanupEta_pos hq
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hh_le := cleanup_h_le hq hd
  have hN_mass : (d : ℝ) + (31 / 32 - cleanupEta q d) / (q : ℝ) ≤ mass μ N := by
    have hm_cast : ((q * d + 1 : ℕ) : ℝ) = (q : ℝ) * (d : ℝ) + 1 := by push_cast; ring
    rw [hm_cast] at hload
    have hmul : (q : ℝ) * ((d : ℝ) + (31 / 32 - cleanupEta q d) / (q : ℝ)) =
        (q : ℝ) * (d : ℝ) + (31 / 32 - cleanupEta q d) := by field_simp [hq_ne]
    nlinarith
  have hlow : mass μ N - (((q * d + 1 - S.card : ℕ) : ℝ) + 1) * cleanupEta q d ≤
      ∑ i ∈ S, mass μ (N ∩ K i) := sum_vis_lower hμ hK_disj hunc N
  have hsum_ge : (d : ℝ) + 15 / (16 * (q : ℝ)) ≤ ∑ i ∈ S, mass μ (N ∩ K i) := by
    have hsub : (((q * d + 1 - S.card : ℕ) : ℝ)) ≤ ((q * d + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le (q * d + 1) S.card
    have h2 : (((q * d + 1 - S.card : ℕ) : ℝ) + 1) * cleanupEta q d ≤
        (((q * d + 1 : ℕ) : ℝ) + 1) * cleanupEta q d := by nlinarith
    linarith
  have hcard_ge : d + 1 ≤ S.card := by
    by_contra hlt
    have hle_d : S.card ≤ d := by omega
    have hsum_le : ∑ i ∈ S, mass μ (N ∩ K i) ≤ (S.card : ℝ) * (1 + cleanupEta q d) := by
      calc
        ∑ i ∈ S, mass μ (N ∩ K i)
          ≤ ∑ _i ∈ S, (1 + cleanupEta q d) :=
              Finset.sum_le_sum fun i _ =>
                le_trans (mass_mono hμ Finset.inter_subset_right) (hcore_up i)
        _ = (S.card : ℝ) * (1 + cleanupEta q d) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hle_dR : (S.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hle_d
    have hdη := cleanup_d_mul_eta_lt_h hq hd
    nlinarith
  refine ⟨hsum_ge, hcard_ge, fun hcard => ?_⟩
  rw [hcard] at hlow
  rw [Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul]
  have hmd : (((q * d + 1 - (d + 1) : ℕ) : ℝ)) + ((d + 1 : ℕ) : ℝ) = ((q * d + 1 : ℕ) : ℝ) := by
    have hle : d + 1 ≤ q * d + 1 := by nlinarith
    exact_mod_cast Nat.sub_add_cancel hle
  have hd1 : ((d + 1 : ℕ) : ℝ) = (d : ℝ) + 1 := by push_cast; ring
  rw [hd1] at hmd ⊢
  nlinarith

/-- Helper: elimination of an illegal cross-arc `x → y` between two light vertices when `q = 3`. -/
private lemma cleanup_no_illegal_light_light_three {d : ℕ} (hd : 1 ≤ d)
    (D : Digraph V) (hQFree : QFree D 3)
    (w p : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x)
    (K : Fin (3 * d + 1) → Finset V)
    (hw_core_up : ∀ i, mass w (K i) ≤ 1 + cleanupEta 3 d)
    (hp_core_up : ∀ i, mass p (K i) ≤ 1 + cleanupEta 3 d)
    (hdisc : ∀ i, ∑ x ∈ K i, max (w x - p x) 0 ≤ 1 / 16)
    {x y : V} {a b : Fin (3 * d + 1)}
    (hxy : D.adj x y) (hne : a ≠ b) (ht_le : cycDist (3 * d + 1) b a ≤ 2 * d)
    (hJx : visOut D w K (cleanupEta 3 d) x = cycInterval (3 * d + 1) a (d + 1))
    (hPx : visIn D p K (cleanupEta 3 d) x = cycInterval (3 * d + 1) (cycShiftBack a d) (d + 1))
    (hJy : visOut D w K (cleanupEta 3 d) y = cycInterval (3 * d + 1) b (d + 1))
    (hPy : visIn D p K (cleanupEta 3 d) y = cycInterval (3 * d + 1) (cycShiftBack b d) (d + 1))
    (hdefOutY : ∑ k ∈ visOut D w K (cleanupEta 3 d) y,
        ((1 + cleanupEta 3 d) - mass w (outNbhd D y ∩ K k)) ≤ 11 / 16)
    (hdefInX : ∑ k ∈ visIn D p K (cleanupEta 3 d) x,
        ((1 + cleanupEta 3 d) - mass p (inNbhd D x ∩ K k)) ≤ 11 / 16)
    (hdefOutX : ∑ k ∈ visOut D w K (cleanupEta 3 d) x,
        ((1 + cleanupEta 3 d) - mass w (outNbhd D x ∩ K k)) ≤ 11 / 16)
    (hdefInY : ∑ k ∈ visIn D p K (cleanupEta 3 d) y,
        ((1 + cleanupEta 3 d) - mass p (inNbhd D y ∩ K k)) ≤ 11 / 16) :
    False := by
  let η : ℝ := cleanupEta 3 d
  have hη_pos : 0 < η := cleanupEta_pos (le_refl 3)
  have hd_lt_m : d < 3 * d + 1 := by omega
  have hOriented : IsOriented D := isOriented_of_qFree (by omega) hQFree
  have hmemJx : ∀ j, j ∈ visOut D w K η x ↔ cycDist (3 * d + 1) a j ≤ d := fun j => by
    rw [hJx, mem_cycInterval_iff _ _ (by omega)]; omega
  have hmemPx : ∀ i, i ∈ visIn D p K η x ↔ cycDist (3 * d + 1) i a ≤ d := fun i => by
    rw [hPx, mem_cycInterval_back_iff _ _ hd_lt_m]
  have hmemJy : ∀ j, j ∈ visOut D w K η y ↔ cycDist (3 * d + 1) b j ≤ d := fun j => by
    rw [hJy, mem_cycInterval_iff _ _ (by omega)]; omega
  have hmemPy : ∀ i, i ∈ visIn D p K η y ↔ cycDist (3 * d + 1) i b ≤ d := fun i => by
    rw [hPy, mem_cycInterval_back_iff _ _ hd_lt_m]
  let defOutY : Fin (3 * d + 1) → ℝ := fun k => (1 + η) - mass w (outNbhd D y ∩ K k)
  let defInX : Fin (3 * d + 1) → ℝ := fun k => (1 + η) - mass p (inNbhd D x ∩ K k)
  let defOutX : Fin (3 * d + 1) → ℝ := fun k => (1 + η) - mass w (outNbhd D x ∩ K k)
  let defInY : Fin (3 * d + 1) → ℝ := fun k => (1 + η) - mass p (inNbhd D y ∩ K k)
  have hdefOutY_nn : ∀ k, 0 ≤ defOutY k := fun k => by
    have h1 := mass_mono hw (Finset.inter_subset_right : outNbhd D y ∩ K k ⊆ K k)
    linarith [hw_core_up k]
  have hdefInX_nn : ∀ k, 0 ≤ defInX k := fun k => by
    have h1 := mass_mono hp (Finset.inter_subset_right : inNbhd D x ∩ K k ⊆ K k)
    linarith [hp_core_up k]
  have hdefOutX_nn : ∀ k, 0 ≤ defOutX k := fun k => by
    have h1 := mass_mono hw (Finset.inter_subset_right : outNbhd D x ∩ K k ⊆ K k)
    linarith [hw_core_up k]
  have hdefInY_nn : ∀ k, 0 ≤ defInY k := fun k => by
    have h1 := mass_mono hp (Finset.inter_subset_right : inNbhd D y ∩ K k ⊆ K k)
    linarith [hp_core_up k]
  have hshared_cost : ∀ k : Fin (3 * d + 1), 15 / 16 + η ≤ defOutY k + defInX k := by
    intro k
    have hdisj_k : Disjoint (outNbhd D y ∩ K k) (inNbhd D x ∩ K k) := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hyz : D.adj y z := mem_outNbhd.1 (Finset.mem_inter.1 hz1).1
      have hzx : D.adj z x := mem_inNbhd.1 (Finset.mem_inter.1 hz2).1
      exact hQFree 3 (by omega) (by omega) ⟨x, ⟨y, hxy, ⟨z, hyz, ⟨x, hzx, rfl⟩⟩⟩⟩
    have hbound := twoLaw_disjoint_core_bound hp Finset.inter_subset_right
      Finset.inter_subset_right hdisj_k (hp_core_up k) (hdisc k)
    dsimp only [defOutY, defInX]
    linarith
  set t := cycDist (3 * d + 1) b a with ht_def
  have ht1 : 1 ≤ t := cycDist_pos_of_ne hne.symm
  by_cases ht_lt2d : t < 2 * d
  · -- Subcase 4a: 1 ≤ t < 2 * d → two distinct shared indices k₁ ≠ k₂ in P_x ∩ J_y
    have hex2 : ∃ k₁ k₂ : Fin (3 * d + 1), k₁ ≠ k₂ ∧
        k₁ ∈ visOut D w K η y ∧ k₂ ∈ visOut D w K η y ∧
        k₁ ∈ visIn D p K η x ∧ k₂ ∈ visIn D p K η x := by
      by_cases ht_led : t ≤ d
      · exact ⟨b, a, hne.symm,
          (hmemJy b).2 (by rw [cycDist_self]; omega),
          (hmemJy a).2 ht_led,
          (hmemPx b).2 ht_led,
          (hmemPx a).2 (by rw [cycDist_self]; omega)⟩
      · let k₁ := cycShift b (t - d)
        let k₂ := cycShift b d
        have hk12 : k₁ ≠ k₂ := by
          intro heq
          have := (cycShift_cycShift_eq_iff b (by omega : t - d < 3 * d + 1) hd_lt_m).1 heq
          omega
        have hk1_out : k₁ ∈ visOut D w K η y :=
          (hmemJy k₁).2 (by
            rw [cycDist_cycShift_right, Nat.mod_eq_of_lt (by omega : t - d < 3 * d + 1)]; omega)
        have hk2_out : k₂ ∈ visOut D w K η y :=
          (hmemJy k₂).2 (by rw [cycDist_cycShift_right, Nat.mod_eq_of_lt hd_lt_m])
        have hk1_in : k₁ ∈ visIn D p K η x := by
          refine (hmemPx k₁).2 ?_
          have hsh : cycShift k₁ d = a := by
            dsimp only [k₁]; rw [cycShift_add]
            have hsum : t - d + d = t := by omega
            rw [hsum, cycShift_cycDist]
          have hmod := (cycShift_eq_iff k₁ a d).1 hsh
          rw [Nat.mod_eq_of_lt hd_lt_m] at hmod
          omega
        have hk2_in : k₂ ∈ visIn D p K η x := by
          refine (hmemPx k₂).2 ?_
          have hsh : cycShift k₂ (t - d) = a := by
            dsimp only [k₂]; rw [cycShift_add]
            have hsum : d + (t - d) = t := by omega
            rw [hsum, cycShift_cycDist]
          have hmod := (cycShift_eq_iff k₂ a (t - d)).1 hsh
          rw [Nat.mod_eq_of_lt (by omega : t - d < 3 * d + 1)] at hmod
          omega
        exact ⟨k₁, k₂, hk12, hk1_out, hk2_out, hk1_in, hk2_in⟩
    obtain ⟨k₁, k₂, hk12, hk1Y, hk2Y, hk1X, hk2X⟩ := hex2
    have hsubY : ({k₁, k₂} : Finset (Fin (3 * d + 1))) ⊆ visOut D w K η y := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hsubX : ({k₁, k₂} : Finset (Fin (3 * d + 1))) ⊆ visIn D p K η x := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hpairY : defOutY k₁ + defOutY k₂ ≤ 11 / 16 := by
      rw [← Finset.sum_pair hk12]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubY fun k _ _ => hdefOutY_nn k) hdefOutY
    have hpairX : defInX k₁ + defInX k₂ ≤ 11 / 16 := by
      rw [← Finset.sum_pair hk12]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsubX fun k _ _ => hdefInX_nn k) hdefInX
    linarith [hshared_cost k₁, hshared_cost k₂]
  · -- Subcase 4b: t = 2 * d → shared index k = b + d = a - d, distinct from a and b
    have ht_eq : t = 2 * d := by omega
    let k := cycShift b d
    have hk_outY : k ∈ visOut D w K η y :=
      (hmemJy k).2 (by rw [cycDist_cycShift_right, Nat.mod_eq_of_lt hd_lt_m])
    have hk_inX : k ∈ visIn D p K η x := by
      refine (hmemPx k).2 ?_
      have hsh : cycShift k d = a := by
        dsimp only [k]; rw [cycShift_add]
        have hsum : d + d = t := by omega
        rw [hsum, cycShift_cycDist]
      have hmod := (cycShift_eq_iff k a d).1 hsh
      rw [Nat.mod_eq_of_lt hd_lt_m] at hmod
      omega
    have hkb : k ≠ b := by
      intro heq
      have := congr_arg (cycDist (3 * d + 1) b) heq
      rw [cycDist_cycShift_right, Nat.mod_eq_of_lt hd_lt_m, cycDist_self] at this
      omega
    have hka : k ≠ a := by
      intro heq
      have hmod := (cycShift_eq_iff b a d).1 heq
      rw [Nat.mod_eq_of_lt hd_lt_m] at hmod
      omega
    -- Own-class bound at x (label a)
    have ha_outX : a ∈ visOut D w K η x := (hmemJx a).2 (by rw [cycDist_self]; omega)
    have ha_inX : a ∈ visIn D p K η x := (hmemPx a).2 (by rw [cycDist_self]; omega)
    have hdefOutX_a : defOutX a ≤ 11 / 16 :=
      le_trans (Finset.single_le_sum (fun j _ => hdefOutX_nn j) ha_outX) hdefOutX
    have hownX : mass w (outNbhd D x ∩ K a) + mass p (inNbhd D x ∩ K a) ≤ 1 + η + 1 / 16 := by
      have hdisj_a : Disjoint (outNbhd D x ∩ K a) (inNbhd D x ∩ K a) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        exact hOriented x z (mem_outNbhd.1 (Finset.mem_inter.1 hz1).1)
          (mem_inNbhd.1 (Finset.mem_inter.1 hz2).1)
      exact twoLaw_disjoint_core_bound hp Finset.inter_subset_right Finset.inter_subset_right
        hdisj_a (hp_core_up a) (hdisc a)
    have hdefInX_a : 4 / 16 + η ≤ defInX a := by
      dsimp only [defOutX, defInX] at hdefOutX_a ⊢
      linarith
    have hpairX : defInX k + defInX a ≤ 11 / 16 := by
      have hsub : ({k, a} : Finset (Fin (3 * d + 1))) ⊆ visIn D p K η x := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      rw [← Finset.sum_pair hka]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hdefInX_nn z) hdefInX
    -- Own-class bound at y (label b)
    have hb_outY : b ∈ visOut D w K η y := (hmemJy b).2 (by rw [cycDist_self]; omega)
    have hb_inY : b ∈ visIn D p K η y := (hmemPy b).2 (by rw [cycDist_self]; omega)
    have hdefInY_b : defInY b ≤ 11 / 16 :=
      le_trans (Finset.single_le_sum (fun i _ => hdefInY_nn i) hb_inY) hdefInY
    have hownY : mass w (outNbhd D y ∩ K b) + mass p (inNbhd D y ∩ K b) ≤ 1 + η + 1 / 16 := by
      have hdisj_b : Disjoint (outNbhd D y ∩ K b) (inNbhd D y ∩ K b) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        exact hOriented y z (mem_outNbhd.1 (Finset.mem_inter.1 hz1).1)
          (mem_inNbhd.1 (Finset.mem_inter.1 hz2).1)
      exact twoLaw_disjoint_core_bound hp Finset.inter_subset_right Finset.inter_subset_right
        hdisj_b (hp_core_up b) (hdisc b)
    have hdefOutY_b : 4 / 16 + η ≤ defOutY b := by
      dsimp only [defInY, defOutY] at hdefInY_b ⊢
      linarith
    have hpairY : defOutY k + defOutY b ≤ 11 / 16 := by
      have hsub : ({k, b} : Finset (Fin (3 * d + 1))) ⊆ visOut D w K η y := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      rw [← Finset.sum_pair hkb]
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hdefOutY_nn z) hdefOutY
    linarith [hshared_cost k]

/-- **Exact Two-Weight Cyclic-Interval Partition Cleanup Theorem:**
Fix `q ≥ 3`, `d ≥ 1`, `m = q * d + 1`, and `η = 1 / (64 * q * m)`.
For any `QFree D q` finite loopless digraph `D` and nonnegative measures `w, p : V → ℝ` with
disjoint cores `K : Fin m → Finset V` satisfying:
1. approximate primal/dual load lower bounds `w x + q * w(O_x) ≥ m - 1/32` and
   `p x + q * p(I_x) ≥ m - 1/32`,
2. core masses in `[1 - η, 1 + η]` and uncovered mass `≤ η` for both laws `w, p`,
3. two-law `I(m, d)` link density `μ(K_j \ O_u) ≤ η` and `μ(K_i \ I_v) ≤ η` for `μ ∈ {w, p}`,
4. local discrepancy guard `∑ x ∈ K i, max (w x - p x) 0 ≤ 1 / 16` when `q = 3`,

there exists a partition `label : V → Fin m` extending every core (`∀ i, ∀ u ∈ K i, label u = i`)
such that every cross-arc `x → y` (`label x ≠ label y`) follows `CyclicIntervalRel m d`. -/
theorem twoWeight_interval_partition_cleanup {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (D : Digraph V) (hQFree : QFree D q)
    (w p : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x)
    (K : Fin (q * d + 1) → Finset V)
    (hK_disj : Pairwise fun i j => Disjoint (K i) (K j))
    (hw_load : ∀ x : V, w x + (q : ℝ) * mass w (outNbhd D x) ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32)
    (hp_load : ∀ x : V, p x + (q : ℝ) * mass p (inNbhd D x) ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32)
    (hw_core : ∀ i, 1 - cleanupEta q d ≤ mass w (K i) ∧ mass w (K i) ≤ 1 + cleanupEta q d)
    (hp_core : ∀ i, 1 - cleanupEta q d ≤ mass p (K i) ∧ mass p (K i) ≤ 1 + cleanupEta q d)
    (hw_unc : mass w (Finset.univ \ Finset.univ.biUnion K) ≤ cleanupEta q d)
    (hp_unc : mass p (Finset.univ \ Finset.univ.biUnion K) ≤ cleanupEta q d)
    (hw_link_out : ∀ i j, CyclicIntervalRel (q * d + 1) d i j →
      ∀ u ∈ K i, mass w (K j \ outNbhd D u) ≤ cleanupEta q d)
    (hw_link_in : ∀ i j, CyclicIntervalRel (q * d + 1) d i j →
      ∀ v ∈ K j, mass w (K i \ inNbhd D v) ≤ cleanupEta q d)
    (hp_link_out : ∀ i j, CyclicIntervalRel (q * d + 1) d i j →
      ∀ u ∈ K i, mass p (K j \ outNbhd D u) ≤ cleanupEta q d)
    (hp_link_in : ∀ i j, CyclicIntervalRel (q * d + 1) d i j →
      ∀ v ∈ K j, mass p (K i \ inNbhd D v) ≤ cleanupEta q d)
    (hdisc : q = 3 → ∀ i, ∑ x ∈ K i, max (w x - p x) 0 ≤ 1 / 16) :
    ∃ label : V → Fin (q * d + 1),
      (∀ i, ∀ u ∈ K i, label u = i) ∧
      (∀ x y : V, D.adj x y → label x ≠ label y →
        CyclicIntervalRel (q * d + 1) d (label x) (label y)) := by
  let m : ℕ := q * d + 1
  let η : ℝ := cleanupEta q d
  have hη_pos : 0 < η := cleanupEta_pos hq
  have hη_3 : 3 * η < 1 := three_mul_cleanupEta_lt_one hq hd
  have hd_lt_m : d < m := by dsimp only [m]; nlinarith
  have h2d_lt_m : 2 * d < m := by dsimp only [m]; nlinarith
  have hOriented : IsOriented D := isOriented_of_qFree (by omega) hQFree
  -- Step 1: Visible-class statistics for light vertices
  have hvisOut_stats : ∀ x : V, w x ≤ η →
      ((d : ℝ) + 15 / (16 * (q : ℝ)) ≤ ∑ j ∈ visOut D w K η x, mass w (outNbhd D x ∩ K j)) ∧
      (d + 1 ≤ (visOut D w K η x).card) ∧
      ((visOut D w K η x).card = d + 1 →
        ∑ j ∈ visOut D w K η x, ((1 + η) - mass w (outNbhd D x ∩ K j)) ≤
          1 - 15 / (16 * (q : ℝ))) := fun x hwx =>
    cleanup_vis_stats hq hd hw hK_disj (fun i => (hw_core i).2) hw_unc (hw_load x) hwx
  have hvisIn_stats : ∀ x : V, p x ≤ η →
      ((d : ℝ) + 15 / (16 * (q : ℝ)) ≤ ∑ i ∈ visIn D p K η x, mass p (inNbhd D x ∩ K i)) ∧
      (d + 1 ≤ (visIn D p K η x).card) ∧
      ((visIn D p K η x).card = d + 1 →
        ∑ i ∈ visIn D p K η x, ((1 + η) - mass p (inNbhd D x ∩ K i)) ≤
          1 - 15 / (16 * (q : ℝ))) := fun x hpx =>
    cleanup_vis_stats hq hd hp hK_disj (fun i => (hp_core i).2) hp_unc (hp_load x) hpx
  -- Step 2: Forbidden cyclic differences between visOut and visIn
  have hforb_diff : ∀ x : V, ∀ i ∈ visIn D p K η x, ∀ j ∈ visOut D w K η x,
      ¬ (1 ≤ cycDist m j i ∧ cycDist m j i ≤ (q - 2) * d) := by
    intro x i hi j hj ⟨h1, h2⟩
    obtain ⟨s, hs1, hsq2, _, hpath⟩ := cycDist_path_steps hd h1 h2
    have hwalk : RelWalk (CyclicIntervalRel m d) s j i :=
      (relWalk_adj_iff_reachIn (cyclicIntervalDigraph m d) s j i).2 hpath
    have hj_mass : η < mass w (outNbhd D x ∩ K j) := (Finset.mem_filter.1 hj).2
    have hi_mass : η < mass p (inNbhd D x ∩ K i) := (Finset.mem_filter.1 hi).2
    have hj_ne : (outNbhd D x ∩ K j).Nonempty :=
      nonempty_of_mass_pos (lt_trans hη_pos hj_mass)
    obtain ⟨u, hu, v, hv, huv⟩ :=
      link_compose_walk hp (fun k => (hp_core k).1) hη_3 hp_link_out hp_link_in hs1 hwalk
        Finset.inter_subset_right Finset.inter_subset_right hj_ne hi_mass
    have hxu : D.adj x u := mem_outNbhd.1 (Finset.mem_inter.1 hu).1
    have hvx : D.adj v x := mem_inNbhd.1 (Finset.mem_inter.1 hv).1
    have h1' : ReachIn D (s + 1) x v := ⟨u, hxu, huv⟩
    have h2' : ReachIn D 1 v x := ⟨x, hvx, rfl⟩
    exact hQFree ((s + 1) + 1) (by omega) (by omega) ⟨x, reachIn_trans h1' h2'⟩
  -- Step 3: Exact cyclic interval structure for every light vertex
  have hlight_interval : ∀ x : V, w x ≤ η → p x ≤ η →
      ∃! a : Fin m,
        visOut D w K η x = cycInterval m a (d + 1) ∧
        visIn D p K η x = cycInterval m (cycShiftBack a d) (d + 1) := by
    intro x hwx hpx
    let J := visOut D w K η x
    let P := visIn D p K η x
    let L : ℕ := (q - 2) * d
    have hL1 : 1 ≤ L := by
      have hq2 : 1 ≤ q - 2 := by omega
      have hmul : 1 * 1 ≤ (q - 2) * d := Nat.mul_le_mul hq2 hd
      omega
    have hLm : L < m := by
      have h1 : q - 2 + 2 = q := by omega
      have h2 : (q - 2) * d + 2 * d = q * d := by
        calc (q - 2) * d + 2 * d = (q - 2 + 2) * d := by ring
          _ = q * d := by rw [h1]
      omega
    have hJ_card_ge : d + 1 ≤ J.card := (hvisOut_stats x hwx).2.1
    have hP_card_ge : d + 1 ≤ P.card := (hvisIn_stats x hpx).2.1
    have hJ_ne : J.Nonempty := Finset.card_pos.1 (by omega)
    have hP_ne : P.Nonempty := Finset.card_pos.1 (by omega)
    have hdisj : Disjoint P (cycSumset J L) := by
      rw [Finset.disjoint_left]
      intro i hi hsum
      rcases (mem_cycSumset_iff_cycDist hLm).1 hsum with ⟨j, hj, h1, h2⟩
      exact hforb_diff x i hi j hj ⟨h1, h2⟩
    have hrig := cyclic_interval_sumset_rigidity hL1 hJ_ne hP_ne hdisj
    have hsum_exact : (d + 1) + (d + 1) + L - 1 = m := by
      have h1 : q - 2 + 2 = q := by omega
      have h2 : (q - 2) * d + 2 * d = q * d := by
        calc (q - 2) * d + 2 * d = (q - 2 + 2) * d := by ring
          _ = q * d := by rw [h1]
      omega
    have hJ_card : J.card = d + 1 := by omega
    have hP_card : P.card = d + 1 := by omega
    have hsum_JP : J.card + P.card + L - 1 = m := by omega
    by_cases hL2 : 2 ≤ L
    · obtain ⟨a, ⟨hJa, hPa⟩, huniq⟩ := hrig.2 hL2 hsum_JP
      rw [hJ_card] at hJa
      rw [hP_card, Nat.add_sub_cancel] at hPa
      refine ⟨a, ⟨hJa, hPa⟩, ?_⟩
      rintro a' ⟨hJa', hPa'⟩
      exact huniq a' ⟨by rwa [hJ_card], by rwa [hP_card, Nat.add_sub_cancel]⟩
    · have hL_eq1 : L = 1 := by omega
      have hq3 : q = 3 := by
        have hq2 : q - 2 ≤ 1 := by
          by_contra hgt
          have : 2 * 1 ≤ (q - 2) * d := Nat.mul_le_mul (by omega) hd
          omega
        omega
      have hd1 : d = 1 := by
        have : (3 - 2) * d = 1 := by rw [← hq3]; exact hL_eq1
        omega
      subst hq3; subst hd1
      rcases cyclic_sumset_len_one_four hJ_card hP_card hdisj with hgood | ⟨_, _, hPJ⟩
      · exact hgood
      · exfalso
        have hbound_each : ∀ i ∈ J,
            mass w (outNbhd D x ∩ K i) + mass p (inNbhd D x ∩ K i) ≤ 1 + η + 1 / 16 := by
          intro i _
          have hdisj_i : Disjoint (outNbhd D x ∩ K i) (inNbhd D x ∩ K i) := by
            rw [Finset.disjoint_left]
            intro z hz1 hz2
            exact hOriented x z (mem_outNbhd.1 (Finset.mem_inter.1 hz1).1)
              (mem_inNbhd.1 (Finset.mem_inter.1 hz2).1)
          exact twoLaw_disjoint_core_bound hp Finset.inter_subset_right Finset.inter_subset_right
            hdisj_i (hp_core i).2 (hdisc rfl i)
        have hsum_up :
            (∑ i ∈ J, mass w (outNbhd D x ∩ K i)) + (∑ i ∈ P, mass p (inNbhd D x ∩ K i)) ≤
              2 * (1 + η + 1 / 16) := by
          rw [hPJ, ← Finset.sum_add_distrib]
          calc
            ∑ i ∈ J, (mass w (outNbhd D x ∩ K i) + mass p (inNbhd D x ∩ K i))
              ≤ ∑ _i ∈ J, (1 + η + 1 / 16) := Finset.sum_le_sum hbound_each
            _ = (J.card : ℝ) * (1 + η + 1 / 16) := by rw [Finset.sum_const, nsmul_eq_mul]
            _ = 2 * (1 + η + 1 / 16) := by rw [hJ_card]; norm_num
        have hlo1 : (1 : ℝ) + 15 / (16 * (3 : ℝ)) ≤ ∑ i ∈ J, mass w (outNbhd D x ∩ K i) := by
          have := (hvisOut_stats x hwx).1
          norm_num at this ⊢; exact this
        have hlo2 : (1 : ℝ) + 15 / (16 * (3 : ℝ)) ≤ ∑ i ∈ P, mass p (inNbhd D x ∩ K i) := by
          have := (hvisIn_stats x hpx).1
          norm_num at this ⊢; exact this
        have hη_val : η = 1 / 768 := by dsimp only [η]; unfold cleanupEta; norm_num
        linarith
  -- Step 4: Core consistency for light vertices inside K i
  have hlight_core_consistent : ∀ i : Fin m, ∀ x ∈ K i, w x ≤ η → p x ≤ η →
      visOut D w K η x = cycInterval m i (d + 1) ∧
      visIn D p K η x = cycInterval m (cycShiftBack i d) (d + 1) := by
    intro i x hxK hwx hpx
    obtain ⟨a, ⟨hJa, hPa⟩, _⟩ := hlight_interval x hwx hpx
    have hsee_out : ∀ j : Fin m, CyclicIntervalRel m d i j → j ∈ visOut D w K η x := by
      intro j hij
      refine Finset.mem_filter.2 ⟨Finset.mem_univ j, ?_⟩
      have hsp := mass_sdiff_add_inter w (K j) (outNbhd D x)
      rw [Finset.inter_comm] at hsp
      linarith [(hw_core j).1, hw_link_out i j hij x hxK]
    have hsee_in : ∀ k : Fin m, CyclicIntervalRel m d k i → k ∈ visIn D p K η x := by
      intro k hki
      refine Finset.mem_filter.2 ⟨Finset.mem_univ k, ?_⟩
      have hsp := mass_sdiff_add_inter p (K k) (inNbhd D x)
      rw [Finset.inter_comm] at hsp
      linarith [(hp_core k).1, hp_link_in k i hki x hxK]
    have hai : a = i := by
      set r := cycDist m a i with hr_def
      have hr_lt : r < m := cycDist_lt a i
      by_cases hr0 : r = 0
      · exact (cycDist_eq_zero_iff a i).1 hr0
      · exfalso
        by_cases hmid : r + d < m
        · have hmem : cycShift i d ∈ visOut D w K η x := by
            apply hsee_out
            refine ⟨?_, ?_⟩
            · rw [cycDist_cycShift_right, Nat.mod_eq_of_lt hd_lt_m]; exact hd
            · rw [cycDist_cycShift_right, Nat.mod_eq_of_lt hd_lt_m]
          rw [hJa, mem_cycInterval_iff a _ (by omega)] at hmem
          have hsh : cycShift a (r + d) = cycShift i d := by
            rw [← cycShift_add, cycShift_cycDist]
          have hdist : cycDist m a (cycShift i d) = r + d := by
            rw [← hsh, cycDist_cycShift_right, Nat.mod_eq_of_lt hmid]
          omega
        · have hmem : cycShiftBack i d ∈ visIn D p K η x := by
            apply hsee_in
            refine ⟨?_, ?_⟩
            · rw [cycDist_cycShiftBack_left, Nat.mod_eq_of_lt hd_lt_m]; exact hd
            · rw [cycDist_cycShiftBack_left, Nat.mod_eq_of_lt hd_lt_m]
          rw [hPa, mem_cycInterval_back_iff a _ hd_lt_m] at hmem
          have hne : a ≠ i := fun h => hr0 (by rw [hr_def, h, cycDist_self])
          have hsymm : r + cycDist m i a = m := cycDist_symm_add hne
          set s := cycDist m i a
          have hs_pos : 1 ≤ s := cycDist_pos_of_ne hne.symm
          have hs_le : s ≤ d := by omega
          have hsh : cycShift (cycShiftBack i d) (d + s) = a := by
            rw [← cycShift_add, cycShift_cycShiftBack, cycShift_cycDist]
          have hdist : cycDist m (cycShiftBack i d) a = d + s := by
            have hmod := (cycShift_eq_iff (cycShiftBack i d) a (d + s)).1 hsh
            rw [Nat.mod_eq_of_lt (by omega : d + s < m)] at hmod
            exact hmod.symm
          omega
    subst hai
    exact ⟨hJa, hPa⟩
  -- Step 5: Every heavy vertex belongs to a core
  have hheavy_in_core : ∀ x : V, ¬ (w x ≤ η ∧ p x ≤ η) → ∃ i : Fin m, x ∈ K i := by
    intro x hheavy
    by_contra hnot
    push Not at hnot
    have hx_unc : x ∈ Finset.univ \ Finset.univ.biUnion K := by
      refine Finset.mem_sdiff.2 ⟨Finset.mem_univ x, ?_⟩
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
      exact hnot
    exact hheavy ⟨le_trans (mass_le_of_mem hw hx_unc) hw_unc,
      le_trans (mass_le_of_mem hp hx_unc) hp_unc⟩
  -- Step 6: Define the global label function
  let label : V → Fin m := fun x =>
    if hx : w x ≤ η ∧ p x ≤ η then
      Classical.choose (hlight_interval x hx.1 hx.2).exists
    else
      Classical.choose (hheavy_in_core x hx)
  have hlabel_light : ∀ x : V, w x ≤ η → p x ≤ η →
      visOut D w K η x = cycInterval m (label x) (d + 1) ∧
      visIn D p K η x = cycInterval m (cycShiftBack (label x) d) (d + 1) := by
    intro x hwx hpx
    have hlbl : label x = Classical.choose (hlight_interval x hwx hpx).exists := by
      dsimp only [label]
      split_ifs with h'
      · rfl
      · exact (h' ⟨hwx, hpx⟩).elim
    rw [hlbl]
    exact Classical.choose_spec (hlight_interval x hwx hpx).exists
  have hlabel_heavy_core : ∀ x : V, ¬ (w x ≤ η ∧ p x ≤ η) → x ∈ K (label x) := by
    intro x hheavy
    have hlbl : label x = Classical.choose (hheavy_in_core x hheavy) := by
      dsimp only [label]
      split_ifs
      rfl
    rw [hlbl]
    exact Classical.choose_spec (hheavy_in_core x hheavy)
  have hlabel_extends : ∀ i : Fin m, ∀ u ∈ K i, label u = i := by
    intro i u hu
    by_cases hcond : w u ≤ η ∧ p u ≤ η
    · have hspec := hlabel_light u hcond.1 hcond.2
      have hcons := hlight_core_consistent i u hu hcond.1 hcond.2
      exact (hlight_interval u hcond.1 hcond.2).unique hspec hcons
    · have hu' : u ∈ K (label u) := hlabel_heavy_core u hcond
      by_contra hne
      exact Finset.disjoint_left.1 (hK_disj hne) hu' hu
  have hmem_visOut_light : ∀ x : V, w x ≤ η → p x ≤ η →
      ∀ j : Fin m, j ∈ visOut D w K η x ↔ cycDist m (label x) j ≤ d := by
    intro x hwx hpx j
    rw [(hlabel_light x hwx hpx).1, mem_cycInterval_iff _ _ (by omega)]
    omega
  have hmem_visIn_light : ∀ x : V, w x ≤ η → p x ≤ η →
      ∀ i : Fin m, i ∈ visIn D p K η x ↔ cycDist m i (label x) ≤ d := by
    intro x hwx hpx i
    rw [(hlabel_light x hwx hpx).2, mem_cycInterval_back_iff _ _ hd_lt_m]
  -- Step 7: Eliminate every illegal cross-arc x → y
  refine ⟨label, hlabel_extends, ?_⟩
  intro x y hxy hne_lbl
  by_contra hnot_rel
  let a := label x
  let b := label y
  have hdist_ab_pos : 1 ≤ cycDist m a b := cycDist_pos_of_ne hne_lbl
  have hdist_ab_gt : d < cycDist m a b := by
    by_contra hle
    exact hnot_rel (show CyclicIntervalRel m d a b from ⟨hdist_ab_pos, by omega⟩)
  set t := cycDist m b a with ht_def
  have hsymm_ab : cycDist m a b + t = m := cycDist_symm_add hne_lbl
  have ht1 : 1 ≤ t := cycDist_pos_of_ne hne_lbl.symm
  have ht_le : t ≤ (q - 1) * d := by
    have hmul : (q - 1) * d + d = q * d := by
      have h1 : q - 1 + 1 = q := by omega
      calc (q - 1) * d + d = (q - 1 + 1) * d := by ring
        _ = q * d := by rw [h1]
    omega
  by_cases hx_light : w x ≤ η ∧ p x ≤ η
  · by_cases hy_light : w y ≤ η ∧ p y ≤ η
    · by_cases hq4 : 4 ≤ q
      · -- Case 3: Both light and q ≥ 4
        have hq3_mul : (q - 3) * d + 2 * d = (q - 1) * d := by
          have h1 : q - 3 + 2 = q - 1 := by omega
          calc (q - 3) * d + 2 * d = (q - 3 + 2) * d := by ring
            _ = (q - 1) * d := by rw [h1]
        have hq3_mul1 : (q - 3) * d + d = (q - 2) * d := by
          have h1 : q - 3 + 1 = q - 2 := by omega
          calc (q - 3) * d + d = (q - 3 + 1) * d := by ring
            _ = (q - 2) * d := by rw [h1]
        have hex_ji : ∃ j ∈ visOut D w K η y, ∃ i ∈ visIn D p K η x,
            1 ≤ cycDist m j i ∧ cycDist m j i ≤ (q - 3) * d := by
          by_cases ht_a : t ≤ (q - 3) * d
          · exact ⟨b, (hmem_visOut_light y hy_light.1 hy_light.2 b).2 (by rw [cycDist_self]; omega),
              a, (hmem_visIn_light x hx_light.1 hx_light.2 a).2 (by rw [cycDist_self]; omega),
              ht1, ht_a⟩
          · by_cases ht_b : t ≤ (q - 2) * d
            · let j := cycShift b d
              have hj_in : j ∈ visOut D w K η y :=
                (hmem_visOut_light y hy_light.1 hy_light.2 j).2
                  (by rw [cycDist_cycShift_right, Nat.mod_eq_of_lt hd_lt_m])
              have hdist_ja : cycDist m j a = t - d := by
                have hsh : cycShift j (t - d) = a := by
                  dsimp only [j]; rw [cycShift_add]
                  have hsum : d + (t - d) = t := by
                    have : d ≤ (q - 3) * d := Nat.le_mul_of_pos_left d (by omega)
                    omega
                  rw [hsum, cycShift_cycDist]
                have hmod := (cycShift_eq_iff j a (t - d)).1 hsh
                rw [Nat.mod_eq_of_lt (by omega : t - d < m)] at hmod
                exact hmod.symm
              refine ⟨j, hj_in,
                a, (hmem_visIn_light x hx_light.1 hx_light.2 a).2 (by rw [cycDist_self]; omega),
                ?_, ?_⟩
              · rw [hdist_ja]
                have : d ≤ (q - 3) * d := Nat.le_mul_of_pos_left d (by omega)
                omega
              · rw [hdist_ja]; omega
            · let j := cycShift b d
              let i := cycShiftBack a d
              have hj_in : j ∈ visOut D w K η y :=
                (hmem_visOut_light y hy_light.1 hy_light.2 j).2
                  (by rw [cycDist_cycShift_right, Nat.mod_eq_of_lt hd_lt_m])
              have hi_in : i ∈ visIn D p K η x :=
                (hmem_visIn_light x hx_light.1 hx_light.2 i).2
                  (by rw [cycDist_cycShiftBack_left, Nat.mod_eq_of_lt hd_lt_m])
              have ht_gt2d : 2 * d < t := by
                have : 2 * d ≤ (q - 2) * d := Nat.mul_le_mul_right d (by omega)
                omega
              have hdist_ji : cycDist m j i = t - 2 * d := by
                have hsh : cycShift j (t - 2 * d) = i := by
                  apply cycShift_cancel d
                  dsimp only [j, i]
                  rw [cycShift_cycShiftBack, cycShift_add, cycShift_add]
                  have hsum : d + (t - 2 * d + d) = t := by omega
                  rw [hsum, cycShift_cycDist]
                have hmod := (cycShift_eq_iff j i (t - 2 * d)).1 hsh
                rw [Nat.mod_eq_of_lt (by omega : t - 2 * d < m)] at hmod
                exact hmod.symm
              refine ⟨j, hj_in, i, hi_in, ?_, ?_⟩ <;> (rw [hdist_ji]; omega)
        obtain ⟨j, hj, i, hi, h1, h2⟩ := hex_ji
        obtain ⟨s, hs1, hsq3, _, hpath⟩ := cycDist_path_steps hd h1 h2
        have hwalk : RelWalk (CyclicIntervalRel m d) s j i :=
          (relWalk_adj_iff_reachIn (cyclicIntervalDigraph m d) s j i).2 hpath
        have hj_mass : η < mass w (outNbhd D y ∩ K j) := (Finset.mem_filter.1 hj).2
        have hi_mass : η < mass p (inNbhd D x ∩ K i) := (Finset.mem_filter.1 hi).2
        have hj_ne : (outNbhd D y ∩ K j).Nonempty :=
          nonempty_of_mass_pos (lt_trans hη_pos hj_mass)
        obtain ⟨u, hu, v, hv, huv⟩ :=
          link_compose_walk hp (fun k => (hp_core k).1) hη_3 hp_link_out hp_link_in hs1 hwalk
            Finset.inter_subset_right Finset.inter_subset_right hj_ne hi_mass
        have hyu : D.adj y u := mem_outNbhd.1 (Finset.mem_inter.1 hu).1
        have hvx : D.adj v x := mem_inNbhd.1 (Finset.mem_inter.1 hv).1
        have h1' : ReachIn D (s + 2) x v := ⟨y, hxy, ⟨u, hyu, huv⟩⟩
        have h2' : ReachIn D 1 v x := ⟨x, hvx, rfl⟩
        exact hQFree ((s + 2) + 1) (by omega) (by omega) ⟨x, reachIn_trans h1' h2'⟩
      · -- Case 4: Both light and q = 3
        have hq3 : q = 3 := by omega
        subst hq3
        have hJy_card : (visOut D w K η y).card = d + 1 := by
          rw [(hlabel_light y hy_light.1 hy_light.2).1, card_cycInterval _ (by omega)]
        have hPx_card : (visIn D p K η x).card = d + 1 := by
          rw [(hlabel_light x hx_light.1 hx_light.2).2, card_cycInterval _ (by omega)]
        have hJx_card : (visOut D w K η x).card = d + 1 := by
          rw [(hlabel_light x hx_light.1 hx_light.2).1, card_cycInterval _ (by omega)]
        have hPy_card : (visIn D p K η y).card = d + 1 := by
          rw [(hlabel_light y hy_light.1 hy_light.2).2, card_cycInterval _ (by omega)]
        have h11 : (1 : ℝ) - 15 / (16 * (3 : ℝ)) = 11 / 16 := by norm_num
        exact cleanup_no_illegal_light_light_three hd D hQFree w p hw hp K
          (fun i => (hw_core i).2) (fun i => (hp_core i).2) (hdisc rfl)
          hxy hne_lbl ht_le
          (hlabel_light x hx_light.1 hx_light.2).1 (hlabel_light x hx_light.1 hx_light.2).2
          (hlabel_light y hy_light.1 hy_light.2).1 (hlabel_light y hy_light.1 hy_light.2).2
          (by have := (hvisOut_stats y hy_light.1).2.2 hJy_card; norm_num at this ⊢; exact this)
          (by have := (hvisIn_stats x hx_light.2).2.2 hPx_card; norm_num at this ⊢; exact this)
          (by have := (hvisOut_stats x hx_light.1).2.2 hJx_card; norm_num at this ⊢; exact this)
          (by have := (hvisIn_stats y hy_light.2).2.2 hPy_card; norm_num at this ⊢; exact this)
    · -- Case 2a: x is light and y is heavy (y ∈ K b)
      have hyK : y ∈ K b := hlabel_heavy_core y hy_light
      have hq2_mul : (q - 2) * d + d = (q - 1) * d := by
        have h1 : q - 2 + 1 = q - 1 := by omega
        calc (q - 2) * d + d = (q - 2 + 1) * d := by ring
          _ = (q - 1) * d := by rw [h1]
      have hex_i : ∃ i ∈ visIn D p K η x, 1 ≤ cycDist m b i ∧ cycDist m b i ≤ (q - 2) * d := by
        by_cases ht_le2 : t ≤ (q - 2) * d
        · exact ⟨a, (hmem_visIn_light x hx_light.1 hx_light.2 a).2 (by rw [cycDist_self]; omega),
            ht1, ht_le2⟩
        · let i := cycShiftBack a d
          have hi_in : i ∈ visIn D p K η x :=
            (hmem_visIn_light x hx_light.1 hx_light.2 i).2
              (by rw [cycDist_cycShiftBack_left, Nat.mod_eq_of_lt hd_lt_m])
          have ht_gtd : d < t := by
            have : d ≤ (q - 2) * d := Nat.le_mul_of_pos_left d (by omega)
            omega
          have hdist_bi : cycDist m b i = t - d := by
            have hsh : cycShift b (t - d) = i := by
              apply cycShift_cancel d
              dsimp only [i]
              rw [cycShift_cycShiftBack, cycShift_add]
              have hsum : t - d + d = t := by omega
              rw [hsum, cycShift_cycDist]
            have hmod := (cycShift_eq_iff b i (t - d)).1 hsh
            rw [Nat.mod_eq_of_lt (by omega : t - d < m)] at hmod
            exact hmod.symm
          exact ⟨i, hi_in, by rw [hdist_bi]; omega, by rw [hdist_bi]; omega⟩
      obtain ⟨i, hi, h1, h2⟩ := hex_i
      obtain ⟨s, hs1, hsq2, _, hpath⟩ := cycDist_path_steps hd h1 h2
      have hwalk : RelWalk (CyclicIntervalRel m d) s b i :=
        (relWalk_adj_iff_reachIn (cyclicIntervalDigraph m d) s b i).2 hpath
      have hi_mass : η < mass p (inNbhd D x ∩ K i) := (Finset.mem_filter.1 hi).2
      obtain ⟨u, hu, v, hv, huv⟩ :=
        link_compose_walk hp (fun k => (hp_core k).1) hη_3 hp_link_out hp_link_in hs1 hwalk
          (Finset.singleton_subset_iff.2 hyK) Finset.inter_subset_right
          (Finset.singleton_nonempty y) hi_mass
      rw [Finset.mem_singleton.1 hu] at huv
      have hvx : D.adj v x := mem_inNbhd.1 (Finset.mem_inter.1 hv).1
      have h1' : ReachIn D (s + 1) x v := ⟨y, hxy, huv⟩
      have h2' : ReachIn D 1 v x := ⟨x, hvx, rfl⟩
      exact hQFree ((s + 1) + 1) (by omega) (by omega) ⟨x, reachIn_trans h1' h2'⟩
  · -- x is heavy (x ∈ K a)
    have hxK : x ∈ K a := hlabel_heavy_core x hx_light
    by_cases hy_light : w y ≤ η ∧ p y ≤ η
    · -- Case 2b: x is heavy and y is light
      have hq2_mul : (q - 2) * d + d = (q - 1) * d := by
        have h1 : q - 2 + 1 = q - 1 := by omega
        calc (q - 2) * d + d = (q - 2 + 1) * d := by ring
          _ = (q - 1) * d := by rw [h1]
      have hex_j : ∃ j ∈ visOut D w K η y, 1 ≤ cycDist m j a ∧ cycDist m j a ≤ (q - 2) * d := by
        by_cases ht_le2 : t ≤ (q - 2) * d
        · exact ⟨b, (hmem_visOut_light y hy_light.1 hy_light.2 b).2 (by rw [cycDist_self]; omega),
            ht1, ht_le2⟩
        · let j := cycShift b d
          have hj_in : j ∈ visOut D w K η y :=
            (hmem_visOut_light y hy_light.1 hy_light.2 j).2
              (by rw [cycDist_cycShift_right, Nat.mod_eq_of_lt hd_lt_m])
          have ht_gtd : d < t := by
            have : d ≤ (q - 2) * d := Nat.le_mul_of_pos_left d (by omega)
            omega
          have hdist_ja : cycDist m j a = t - d := by
            have hsh : cycShift j (t - d) = a := by
              dsimp only [j]
              rw [cycShift_add]
              have hsum : d + (t - d) = t := by omega
              rw [hsum, cycShift_cycDist]
            have hmod := (cycShift_eq_iff j a (t - d)).1 hsh
            rw [Nat.mod_eq_of_lt (by omega : t - d < m)] at hmod
            exact hmod.symm
          exact ⟨j, hj_in, by rw [hdist_ja]; omega, by rw [hdist_ja]; omega⟩
      obtain ⟨j, hj, h1, h2⟩ := hex_j
      obtain ⟨s, hs1, hsq2, _, hpath⟩ := cycDist_path_steps hd h1 h2
      have hwalk : RelWalk (CyclicIntervalRel m d) s j a :=
        (relWalk_adj_iff_reachIn (cyclicIntervalDigraph m d) s j a).2 hpath
      have hj_mass : η < mass w (outNbhd D y ∩ K j) := (Finset.mem_filter.1 hj).2
      have hreach_ux : ∃ u ∈ outNbhd D y ∩ K j, ReachIn D s u x := by
        cases s with
        | zero => omega
        | succ s' =>
          by_cases hs0 : s' = 0
          · subst hs0
            rcases hwalk with ⟨a', hja', ha'⟩
            rw [ha'] at hja'
            obtain ⟨u, hu, hux⟩ :=
              in_hit_of_missing_le hw Finset.inter_subset_right (hw_link_in j a hja' x hxK) hj_mass
            exact ⟨u, hu, ⟨x, hux, rfl⟩⟩
          · obtain ⟨u, hu⟩ := nonempty_of_mass_pos (lt_trans hη_pos hj_mass)
            exact ⟨u, hu, compose_core_links hw (fun k => (hw_core k).1) hη_3
              hw_link_out hw_link_in (by omega) hwalk (Finset.mem_inter.1 hu).2 hxK⟩
      obtain ⟨u, hu, hux⟩ := hreach_ux
      have hyu : D.adj y u := mem_outNbhd.1 (Finset.mem_inter.1 hu).1
      have hcyc : ReachIn D (s + 2) x x := ⟨y, hxy, ⟨u, hyu, hux⟩⟩
      exact hQFree (s + 2) (by omega) (by omega) ⟨x, hcyc⟩
    · -- Case 1: Both x and y are heavy (x ∈ K a, y ∈ K b)
      have hyK : y ∈ K b := hlabel_heavy_core y hy_light
      obtain ⟨s, hs1, hsq1, _, hpath⟩ := cycDist_path_steps hd ht1 ht_le
      have hwalk : RelWalk (CyclicIntervalRel m d) s b a :=
        (relWalk_adj_iff_reachIn (cyclicIntervalDigraph m d) s b a).2 hpath
      cases s with
      | zero => omega
      | succ s' =>
        by_cases hs0 : s' = 0
        · subst hs0
          rcases hwalk with ⟨a', hba', ha'⟩
          rw [ha'] at hba'
          have hnot_yx : ¬ D.adj y x := hOriented x y hxy
          have hx_miss : x ∈ K a \ outNbhd D y :=
            Finset.mem_sdiff.2 ⟨hxK, by simp [mem_outNbhd, hnot_yx]⟩
          have hwx_le : w x ≤ η :=
            le_trans (mass_le_of_mem hw hx_miss) (hw_link_out b a hba' y hyK)
          have hpx_le : p x ≤ η :=
            le_trans (mass_le_of_mem hp hx_miss) (hp_link_out b a hba' y hyK)
          exact hx_light ⟨hwx_le, hpx_le⟩
        · have hyx : ReachIn D (s' + 1) y x :=
            compose_core_links hw (fun k => (hw_core k).1) hη_3
              hw_link_out hw_link_in (by omega) hwalk hyK hxK
          exact hQFree (s' + 2) (by omega) (by omega) ⟨x, ⟨y, hxy, hyx⟩⟩

/-- **Exact Weighted-Partition Load Averaging Corollary:**
For ANY partition `label : V → Fin (q * d + 1)` whose cross-arcs all follow
`CyclicIntervalRel (q * d + 1) d` and any nonnegative weight `w : V → ℝ`, if every induced part
`V_i = {x | label x = i}` has a vertex `x ∈ V_i` satisfying the internal load bound
`w x + q * w(O_x ∩ V_i) ≤ w(V_i)`, then globally `∃ x : V, w x + q * w(O_x) ≤ w(V)`. -/
theorem partition_interval_inner_closure {q d : ℕ}
    (D : Digraph V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (label : V → Fin (q * d + 1))
    (hcross : ∀ x y : V, D.adj x y → label x ≠ label y →
      CyclicIntervalRel (q * d + 1) d (label x) (label y))
    (hinner : ∀ i : Fin (q * d + 1),
      let Vi := Finset.univ.filter fun x : V => label x = i
      ∃ x ∈ Vi, w x + (q : ℝ) * mass w (outNbhd D x ∩ Vi) ≤ mass w Vi) :
    ∃ x : V, w x + (q : ℝ) * mass w (outNbhd D x) ≤ mass w Finset.univ := by
  let m : ℕ := q * d + 1
  let part : Fin m → Finset V := fun i => Finset.univ.filter fun x : V => label x = i
  have hpart_disj : Pairwise fun i j : Fin m => Disjoint (part i) (part j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact hij ((Finset.mem_filter.1 hx1).2.symm.trans (Finset.mem_filter.1 hx2).2)
  have hpart_cover : Finset.univ.biUnion part = (Finset.univ : Finset V) := by
    ext x; simp [part]
  have htot_eq : ∑ i : Fin m, mass w (part i) = mass w Finset.univ := by
    unfold mass
    rw [← Finset.sum_biUnion (fun i _ j _ hij => hpart_disj hij), hpart_cover]
  choose xof hxof_mem hxof_le using hinner
  have hbound : ∀ i : Fin m,
      w (xof i) + (q : ℝ) * mass w (outNbhd D (xof i)) ≤
        mass w (part i) + (q : ℝ) * ∑ r ∈ Finset.Icc 1 d, mass w (part (cycShift i r)) := by
    intro i
    have hlbl_xi : label (xof i) = i := (Finset.mem_filter.1 (hxof_mem i)).2
    have hsub : outNbhd D (xof i) ⊆
        (outNbhd D (xof i) ∩ part i) ∪
          (Finset.Icc 1 d).biUnion (fun r => part (cycShift i r)) := by
      intro y hy
      rw [Finset.mem_union]
      by_cases hsame : label y = i
      · exact Or.inl (Finset.mem_inter.2 ⟨hy, Finset.mem_filter.2 ⟨Finset.mem_univ y, hsame⟩⟩)
      · right
        have hrel : CyclicIntervalRel m d i (label y) := by
          rw [← hlbl_xi]
          exact hcross (xof i) y (mem_outNbhd.1 hy) (by rw [hlbl_xi]; exact Ne.symm hsame)
        refine Finset.mem_biUnion.2 ⟨cycDist m i (label y),
          Finset.mem_Icc.2 ⟨hrel.1, hrel.2⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ y, ?_⟩⟩
        rw [cycShift_cycDist]
    have hmass_out : mass w (outNbhd D (xof i)) ≤
        mass w (outNbhd D (xof i) ∩ part i) +
          ∑ r ∈ Finset.Icc 1 d, mass w (part (cycShift i r)) := by
      calc
        mass w (outNbhd D (xof i))
          ≤ mass w ((outNbhd D (xof i) ∩ part i) ∪
              (Finset.Icc 1 d).biUnion (fun r => part (cycShift i r))) := mass_mono hw hsub
        _ ≤ mass w (outNbhd D (xof i) ∩ part i) +
              mass w ((Finset.Icc 1 d).biUnion (fun r => part (cycShift i r))) :=
            mass_union_le hw _ _
        _ ≤ mass w (outNbhd D (xof i) ∩ part i) +
              ∑ r ∈ Finset.Icc 1 d, mass w (part (cycShift i r)) := by
            linarith [mass_biUnion_le hw (Finset.Icc 1 d) (fun r => part (cycShift i r))]
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hinner_i : w (xof i) + (q : ℝ) * mass w (outNbhd D (xof i) ∩ part i) ≤
        mass w (part i) := hxof_le i
    nlinarith
  have hsum_rhs :
      ∑ i : Fin m,
        (mass w (part i) + (q : ℝ) * ∑ r ∈ Finset.Icc 1 d, mass w (part (cycShift i r))) =
      (m : ℝ) * mass w Finset.univ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    have hshift : ∀ r ∈ Finset.Icc 1 d,
        ∑ i : Fin m, mass w (part (cycShift i r)) = mass w Finset.univ := by
      intro r _
      rw [← htot_eq]
      exact Fintype.sum_bijective (fun i : Fin m => cycShift i r) (cycShift_bijective r) _ _
        fun _ => rfl
    rw [Finset.sum_congr rfl hshift, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, htot_eq]
    have hsub1 : d + 1 - 1 = d := by omega
    rw [hsub1]
    have hm_cast : (m : ℝ) = 1 + (q : ℝ) * (d : ℝ) := by
      dsimp only [m]; push_cast; ring
    rw [hm_cast]
    ring
  have hsum_lhs :
      ∑ i : Fin m, (w (xof i) + (q : ℝ) * mass w (outNbhd D (xof i))) ≤
        (m : ℝ) * mass w Finset.univ := by
    rw [← hsum_rhs]
    exact Finset.sum_le_sum fun i _ => hbound i
  have hex_i : ∃ i : Fin m, w (xof i) + (q : ℝ) * mass w (outNbhd D (xof i)) ≤
      mass w Finset.univ := by
    by_contra hno
    push Not at hno
    have hne : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, Nat.succ_pos _⟩, Finset.mem_univ _⟩
    have hlt : ∑ _i : Fin m, mass w Finset.univ <
        ∑ i : Fin m, (w (xof i) + (q : ℝ) * mass w (outNbhd D (xof i))) :=
      Finset.sum_lt_sum_of_nonempty hne fun i _ => hno i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    linarith
  obtain ⟨i, hi⟩ := hex_i
  exact ⟨xof i, hi⟩

/-- **Unweighted Partition Load Averaging Corollary:** Unit-weight specialization of
`partition_interval_inner_closure` in natural-number cardinality form. -/
theorem partition_interval_inner_closure_unweighted {q d : ℕ}
    (D : Digraph V)
    (label : V → Fin (q * d + 1))
    (hcross : ∀ x y : V, D.adj x y → label x ≠ label y →
      CyclicIntervalRel (q * d + 1) d (label x) (label y))
    (hinner : ∀ i : Fin (q * d + 1),
      let Vi := Finset.univ.filter fun x : V => label x = i
      ∃ x ∈ Vi, 1 + q * (outNbhd D x ∩ Vi).card ≤ Vi.card) :
    ∃ x : V, 1 + q * (outNbhd D x).card ≤ Fintype.card V := by
  have hinnerR : ∀ i : Fin (q * d + 1),
      let Vi := Finset.univ.filter fun x : V => label x = i
      ∃ x ∈ Vi, (1 : ℝ) + (q : ℝ) * mass (fun _ => (1 : ℝ)) (outNbhd D x ∩ Vi) ≤
        mass (fun _ => (1 : ℝ)) Vi := by
    intro i
    obtain ⟨x, hx, hle⟩ := hinner i
    refine ⟨x, hx, ?_⟩
    simp only [mass, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hle
  obtain ⟨x, hx⟩ := partition_interval_inner_closure D (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
    label hcross hinnerR
  refine ⟨x, ?_⟩
  simp only [mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hx
  exact_mod_cast hx

/-- **Combined Cleanup + Inner-Part Closure Corollary:** Under the hypotheses of
`twoWeight_interval_partition_cleanup`, if every nonempty proper induced subset `S ⊂ V` has a
vertex satisfying `w x + q * w(O_x ∩ S) ≤ w(S)`, then globally `∃ x, w x + q * w(O_x) ≤ w(V)`. -/
theorem twoWeight_interval_global_load_of_proper_inner {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (D : Digraph V) (hQFree : QFree D q)
    (w p : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x)
    (K : Fin (q * d + 1) → Finset V)
    (hK_disj : Pairwise fun i j => Disjoint (K i) (K j))
    (hw_load : ∀ x : V, w x + (q : ℝ) * mass w (outNbhd D x) ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32)
    (hp_load : ∀ x : V, p x + (q : ℝ) * mass p (inNbhd D x) ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32)
    (hw_core : ∀ i, 1 - cleanupEta q d ≤ mass w (K i) ∧ mass w (K i) ≤ 1 + cleanupEta q d)
    (hp_core : ∀ i, 1 - cleanupEta q d ≤ mass p (K i) ∧ mass p (K i) ≤ 1 + cleanupEta q d)
    (hw_unc : mass w (Finset.univ \ Finset.univ.biUnion K) ≤ cleanupEta q d)
    (hp_unc : mass p (Finset.univ \ Finset.univ.biUnion K) ≤ cleanupEta q d)
    (hw_link_out : ∀ i j, CyclicIntervalRel (q * d + 1) d i j →
      ∀ u ∈ K i, mass w (K j \ outNbhd D u) ≤ cleanupEta q d)
    (hw_link_in : ∀ i j, CyclicIntervalRel (q * d + 1) d i j →
      ∀ v ∈ K j, mass w (K i \ inNbhd D v) ≤ cleanupEta q d)
    (hp_link_out : ∀ i j, CyclicIntervalRel (q * d + 1) d i j →
      ∀ u ∈ K i, mass p (K j \ outNbhd D u) ≤ cleanupEta q d)
    (hp_link_in : ∀ i j, CyclicIntervalRel (q * d + 1) d i j →
      ∀ v ∈ K j, mass p (K i \ inNbhd D v) ≤ cleanupEta q d)
    (hdisc : q = 3 → ∀ i, ∑ x ∈ K i, max (w x - p x) 0 ≤ 1 / 16)
    (hproper_inner : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ →
      ∃ x ∈ S, w x + (q : ℝ) * mass w (outNbhd D x ∩ S) ≤ mass w S) :
    ∃ x : V, w x + (q : ℝ) * mass w (outNbhd D x) ≤ mass w Finset.univ := by
  obtain ⟨label, hext, hcross⟩ :=
    twoWeight_interval_partition_cleanup hq hd D hQFree w p hw hp K hK_disj
      hw_load hp_load hw_core hp_core hw_unc hp_unc
      hw_link_out hw_link_in hp_link_out hp_link_in hdisc
  have hη_pos : 0 < cleanupEta q d := cleanupEta_pos hq
  have hη_3 : 3 * cleanupEta q d < 1 := three_mul_cleanupEta_lt_one hq hd
  have hK_ne : ∀ i : Fin (q * d + 1), (K i).Nonempty := fun i =>
    nonempty_of_mass_pos (by linarith [(hw_core i).1])
  refine partition_interval_inner_closure D w hw label hcross fun i => ?_
  let Vi := Finset.univ.filter fun x : V => label x = i
  have hVi_ne : Vi.Nonempty := by
    obtain ⟨u, hu⟩ := hK_ne i
    exact ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ u, hext i u hu⟩⟩
  have hVi_proper : Vi ≠ Finset.univ := by
    intro huniv
    let j : Fin (q * d + 1) := cycShift i 1
    have hji : j ≠ i := by
      intro heq
      have := congr_arg (cycDist (q * d + 1) i) heq
      have hm_gt1 : 1 < q * d + 1 := by nlinarith
      rw [cycDist_cycShift_right, Nat.mod_eq_of_lt hm_gt1, cycDist_self] at this
      omega
    obtain ⟨v, hv⟩ := hK_ne j
    have hv_in : v ∈ Vi := huniv ▸ Finset.mem_univ v
    have hlbl : label v = i := (Finset.mem_filter.1 hv_in).2
    exact hji ((hext j v hv).symm.trans hlbl)
  exact hproper_inner Vi hVi_ne hVi_proper

end TwoWeightPartitionCleanup

/-! ## Section 4: Averaged Weighted Edit-Distance Core Extraction & End-to-End Cleanup -/

section EditDistanceCoreExtraction

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Double-counting symmetry of the missing-link energy between any two vertex subsets `A, B`. -/
lemma missing_link_energy_comm (D : Digraph V) (ν : V → ℝ) (A B : Finset V) :
    ∑ x ∈ A, ν x * mass ν (B \ outNbhd D x) =
      ∑ y ∈ B, ν y * mass ν (A \ inNbhd D y) := by
  have hL : ∑ x ∈ A, ν x * mass ν (B \ outNbhd D x) =
      ∑ x ∈ A, ∑ y ∈ B, if ¬ D.adj x y then ν x * ν y else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold mass
    rw [Finset.mul_sum]
    have hfilt : B \ outNbhd D x = B.filter fun y => ¬ D.adj x y := by
      ext y; simp [Finset.mem_sdiff, Finset.mem_filter, mem_outNbhd]
    rw [hfilt, Finset.sum_filter]
  have hR : ∑ y ∈ B, ν y * mass ν (A \ inNbhd D y) =
      ∑ y ∈ B, ∑ x ∈ A, if ¬ D.adj x y then ν x * ν y else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold mass
    rw [Finset.mul_sum]
    have hfilt : A \ inNbhd D y = A.filter fun x => ¬ D.adj x y := by
      ext x; simp [Finset.mem_sdiff, Finset.mem_filter, mem_inNbhd]
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> ring
  rw [hL, hR, Finset.sum_comm]

/-- **General Averaged Weighted Edit-Distance Core Extraction:**
Given any finite index type `ι`, any template relation `T : ι → ι → Prop`, a partition
`part : ι → Finset V` of `V` whose parts have `w`- and `p`-mass within `η / 2` of `1`, and
`ν := w + p` satisfying the averaged missing-link energy bound
`∑_{(i, j) : T i j} ∑_{x ∈ part i} ν x * ν(part j \ O_x) ≤ η² / 8`,
discarding every vertex whose outgoing or incoming missing `ν`-mass exceeds `η` on any `T`-link
leaves disjoint cores `K i ⊆ part i` satisfying:
- core masses in `[1 - η, 1 + η]` for both `w` and `p`,
- total uncovered mass `≤ η` (in fact `≤ η / 4`) for both `w` and `p`,
- two-law `T`-link density `μ(K j \ O_u) ≤ η` and `μ(K i \ I_v) ≤ η` for `μ ∈ {w, p}`,
- local discrepancy inheritance `∑_{x ∈ K i} max (w x - p x) 0 ≤ ∑_{x ∈ part i} max (w x - p x) 0`. -/
theorem extract_cores_from_edit_distance_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : Digraph V) (T : ι → ι → Prop)
    (w p : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x)
    (part : ι → Finset V)
    (hpart_disj : Pairwise fun i j => Disjoint (part i) (part j))
    (hpart_cover : Finset.univ.biUnion part = Finset.univ)
    {η : ℝ} (hη : 0 < η)
    (hw_part : ∀ i, 1 - η / 2 ≤ mass w (part i) ∧ mass w (part i) ≤ 1 + η / 2)
    (hp_part : ∀ i, 1 - η / 2 ≤ mass p (part i) ∧ mass p (part i) ≤ 1 + η / 2)
    (henergy :
      let ν : V → ℝ := fun x => w x + p x
      ∑ e ∈ (Finset.univ : Finset (ι × ι)).filter (fun e => T e.1 e.2),
        ∑ x ∈ part e.1, ν x * mass ν (part e.2 \ outNbhd D x) ≤ η ^ 2 / 8) :
    ∃ K : ι → Finset V,
      (∀ i, K i ⊆ part i) ∧
      (Pairwise fun i j => Disjoint (K i) (K j)) ∧
      (∀ i, 1 - η ≤ mass w (K i) ∧ mass w (K i) ≤ 1 + η) ∧
      (∀ i, 1 - η ≤ mass p (K i) ∧ mass p (K i) ≤ 1 + η) ∧
      mass w (Finset.univ \ Finset.univ.biUnion K) ≤ η ∧
      mass p (Finset.univ \ Finset.univ.biUnion K) ≤ η ∧
      (∀ i j, T i j → ∀ u ∈ K i, mass w (K j \ outNbhd D u) ≤ η) ∧
      (∀ i j, T i j → ∀ v ∈ K j, mass w (K i \ inNbhd D v) ≤ η) ∧
      (∀ i j, T i j → ∀ u ∈ K i, mass p (K j \ outNbhd D u) ≤ η) ∧
      (∀ i j, T i j → ∀ v ∈ K j, mass p (K i \ inNbhd D v) ≤ η) ∧
      (∀ i, ∑ x ∈ K i, max (w x - p x) 0 ≤ ∑ x ∈ part i, max (w x - p x) 0) := by
  let ν : V → ℝ := fun x => w x + p x
  have hν : ∀ x, 0 ≤ ν x := fun x => add_nonneg (hw x) (hp x)
  have hw_le_ν : ∀ S : Finset V, mass w S ≤ mass ν S := fun S =>
    Finset.sum_le_sum fun x _ => le_add_of_nonneg_right (hp x)
  have hp_le_ν : ∀ S : Finset V, mass p S ≤ mass ν S := fun S =>
    Finset.sum_le_sum fun x _ => le_add_of_nonneg_left (hw x)
  let links : Finset (ι × ι) := Finset.univ.filter fun e => T e.1 e.2
  let badOut : ι → Finset V := fun i =>
    (part i).filter fun x => ∃ j : ι, T i j ∧ η < mass ν (part j \ outNbhd D x)
  let badIn : ι → Finset V := fun j =>
    (part j).filter fun y => ∃ i : ι, T i j ∧ η < mass ν (part i \ inNbhd D y)
  let bad : ι → Finset V := fun i => badOut i ∪ badIn i
  let K : ι → Finset V := fun i => part i \ bad i
  have hK_sub : ∀ i, K i ⊆ part i := fun _ => Finset.sdiff_subset
  have hbad_sub : ∀ i, bad i ⊆ part i := fun i =>
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hK_disj : Pairwise fun i j => Disjoint (K i) (K j) := fun i j hij =>
    (hpart_disj hij).mono (hK_sub i) (hK_sub j)
  -- Double sum over links equals nested sum over i, j
  have hsum_links_out :
      ∑ i : ι, ∑ x ∈ part i, ν x * (∑ j ∈ Finset.univ.filter (T i), mass ν (part j \ outNbhd D x)) =
        ∑ e ∈ links, ∑ x ∈ part e.1, ν x * mass ν (part e.2 \ outNbhd D x) := by
    have h1 : ∀ i : ι,
        ∑ x ∈ part i, ν x * (∑ j ∈ Finset.univ.filter (T i), mass ν (part j \ outNbhd D x)) =
          ∑ j ∈ Finset.univ.filter (T i), ∑ x ∈ part i, ν x * mass ν (part j \ outNbhd D x) := by
      intro i
      trans (∑ x ∈ part i, ∑ j ∈ Finset.univ.filter (T i), ν x * mass ν (part j \ outNbhd D x))
      · refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      · exact Finset.sum_comm
    rw [Finset.sum_congr rfl fun i _ => h1 i]
    have h2 : ∑ i : ι, ∑ j ∈ Finset.univ.filter (T i),
        ∑ x ∈ part i, ν x * mass ν (part j \ outNbhd D x) =
      ∑ i : ι, ∑ j : ι, if T i j then ∑ x ∈ part i, ν x * mass ν (part j \ outNbhd D x) else 0 := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
    rw [h2, ← Fintype.sum_prod_type']
    symm
    exact Finset.sum_filter (p := fun e : ι × ι => T e.1 e.2) _
  have hsum_links_in :
      ∑ j : ι, ∑ y ∈ part j, ν y * (∑ i ∈ Finset.univ.filter (fun i => T i j), mass ν (part i \ inNbhd D y)) =
        ∑ e ∈ links, ∑ y ∈ part e.2, ν y * mass ν (part e.1 \ inNbhd D y) := by
    have h1 : ∀ j : ι,
        ∑ y ∈ part j, ν y * (∑ i ∈ Finset.univ.filter (fun i => T i j), mass ν (part i \ inNbhd D y)) =
          ∑ i ∈ Finset.univ.filter (fun i => T i j), ∑ y ∈ part j, ν y * mass ν (part i \ inNbhd D y) := by
      intro j
      trans (∑ y ∈ part j, ∑ i ∈ Finset.univ.filter (fun i => T i j), ν y * mass ν (part i \ inNbhd D y))
      · refine Finset.sum_congr rfl fun y _ => Finset.mul_sum _ _ _
      · exact Finset.sum_comm
    rw [Finset.sum_congr rfl fun j _ => h1 j]
    have h2 : ∑ j : ι, ∑ i ∈ Finset.univ.filter (fun i => T i j),
        ∑ y ∈ part j, ν y * mass ν (part i \ inNbhd D y) =
      ∑ j : ι, ∑ i : ι, if T i j then ∑ y ∈ part j, ν y * mass ν (part i \ inNbhd D y) else 0 := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_filter _ _
    rw [h2, Finset.sum_comm, ← Fintype.sum_prod_type']
    symm
    exact Finset.sum_filter (p := fun e : ι × ι => T e.1 e.2) _
  -- Markov bound on outgoing bad mass
  have hbadOut_sum : ∑ i : ι, mass ν (badOut i) ≤ η / 8 := by
    have hmul : η * (∑ i : ι, mass ν (badOut i)) ≤ η ^ 2 / 8 := by
      calc
        η * (∑ i : ι, mass ν (badOut i))
          = ∑ i : ι, ∑ x ∈ badOut i, ν x * η := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              unfold mass
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => mul_comm _ _
        _ ≤ ∑ i : ι, ∑ x ∈ badOut i,
              ν x * (∑ j ∈ Finset.univ.filter (T i), mass ν (part j \ outNbhd D x)) := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x hx => ?_
              obtain ⟨j, hij, hj_gt⟩ := (Finset.mem_filter.1 hx).2
              have hle : η ≤ ∑ j' ∈ Finset.univ.filter (T i), mass ν (part j' \ outNbhd D x) :=
                le_trans (le_of_lt hj_gt)
                  (Finset.single_le_sum (f := fun j' => mass ν (part j' \ outNbhd D x))
                    (fun j' _ => mass_nonneg hν _)
                    (Finset.mem_filter.2 ⟨Finset.mem_univ j, hij⟩))
              exact mul_le_mul_of_nonneg_left hle (hν x)
        _ ≤ ∑ i : ι, ∑ x ∈ part i,
              ν x * (∑ j ∈ Finset.univ.filter (T i), mass ν (part j \ outNbhd D x)) := by
              refine Finset.sum_le_sum fun i _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ =>
                  mul_nonneg (hν x) (Finset.sum_nonneg fun _ _ => mass_nonneg hν _)
        _ = ∑ e ∈ links, ∑ x ∈ part e.1, ν x * mass ν (part e.2 \ outNbhd D x) := hsum_links_out
        _ ≤ η ^ 2 / 8 := henergy
    nlinarith
  -- Double-counting + Markov bound on incoming bad mass
  have hbadIn_sum : ∑ j : ι, mass ν (badIn j) ≤ η / 8 := by
    have henergy_in :
        ∑ e ∈ links, ∑ y ∈ part e.2, ν y * mass ν (part e.1 \ inNbhd D y) ≤ η ^ 2 / 8 := by
      have heq : ∑ e ∈ links, ∑ y ∈ part e.2, ν y * mass ν (part e.1 \ inNbhd D y) =
          ∑ e ∈ links, ∑ x ∈ part e.1, ν x * mass ν (part e.2 \ outNbhd D x) :=
        Finset.sum_congr rfl fun e _ => (missing_link_energy_comm D ν (part e.1) (part e.2)).symm
      rw [heq]
      exact henergy
    have hmul : η * (∑ j : ι, mass ν (badIn j)) ≤ η ^ 2 / 8 := by
      calc
        η * (∑ j : ι, mass ν (badIn j))
          = ∑ j : ι, ∑ y ∈ badIn j, ν y * η := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              unfold mass
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun y _ => mul_comm _ _
        _ ≤ ∑ j : ι, ∑ y ∈ badIn j,
              ν y * (∑ i ∈ Finset.univ.filter (fun i => T i j), mass ν (part i \ inNbhd D y)) := by
              refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun y hy => ?_
              obtain ⟨i, hij, hi_gt⟩ := (Finset.mem_filter.1 hy).2
              have hle : η ≤ ∑ i' ∈ Finset.univ.filter (fun i' => T i' j),
                  mass ν (part i' \ inNbhd D y) :=
                le_trans (le_of_lt hi_gt)
                  (Finset.single_le_sum (f := fun i' => mass ν (part i' \ inNbhd D y))
                    (fun i' _ => mass_nonneg hν _)
                    (Finset.mem_filter.2 ⟨Finset.mem_univ i, hij⟩))
              exact mul_le_mul_of_nonneg_left hle (hν y)
        _ ≤ ∑ j : ι, ∑ y ∈ part j,
              ν y * (∑ i ∈ Finset.univ.filter (fun i => T i j), mass ν (part i \ inNbhd D y)) := by
              refine Finset.sum_le_sum fun j _ =>
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun y _ _ =>
                  mul_nonneg (hν y) (Finset.sum_nonneg fun _ _ => mass_nonneg hν _)
        _ = ∑ e ∈ links, ∑ y ∈ part e.2, ν y * mass ν (part e.1 \ inNbhd D y) := hsum_links_in
        _ ≤ η ^ 2 / 8 := henergy_in
    nlinarith
  -- Total discarded ν-mass ≤ η / 4
  have hbad_sum : ∑ i : ι, mass ν (bad i) ≤ η / 4 := by
    have h1 : ∑ i : ι, mass ν (bad i) ≤
        (∑ i : ι, mass ν (badOut i)) + ∑ i : ι, mass ν (badIn i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun i _ => mass_union_le hν (badOut i) (badIn i)
    linarith
  have hbad_each : ∀ i : ι, mass ν (bad i) ≤ η / 4 := fun i =>
    le_trans (Finset.single_le_sum (fun j _ => mass_nonneg hν (bad j)) (Finset.mem_univ i)) hbad_sum
  -- Uncovered set equals the disjoint union of bad i
  have hunc_eq : Finset.univ \ Finset.univ.biUnion K = Finset.univ.biUnion bad := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_biUnion, K]
    constructor
    · intro hnot
      have hx_cov : x ∈ Finset.univ.biUnion part := by rw [hpart_cover]; exact Finset.mem_univ x
      rcases Finset.mem_biUnion.1 hx_cov with ⟨i, _, hxi⟩
      refine ⟨i, ?_⟩
      by_contra hxnbad
      exact hnot ⟨i, hxi, hxnbad⟩
    · rintro ⟨i, hxbad⟩ ⟨j, hxj_part, hxj_nbad⟩
      have hij : i = j := by
        by_contra hne
        exact Finset.disjoint_left.1 (hpart_disj hne) (hbad_sub i hxbad) hxj_part
      subst hij
      exact hxj_nbad hxbad
  have hunc_ν : mass ν (Finset.univ \ Finset.univ.biUnion K) ≤ η / 4 := by
    rw [hunc_eq]
    unfold mass
    rw [Finset.sum_biUnion fun i _ j _ hij =>
      (hpart_disj hij).mono (hbad_sub i) (hbad_sub j)]
    exact hbad_sum
  -- Link bounds in ν on K
  have hν_link_out : ∀ i j, T i j → ∀ u ∈ K i, mass ν (K j \ outNbhd D u) ≤ η := by
    intro i j hij u hu
    have hu_part : u ∈ part i := (Finset.mem_sdiff.1 hu).1
    have hu_not_out : u ∉ badOut i := fun h => (Finset.mem_sdiff.1 hu).2 (Finset.mem_union_left _ h)
    have hle : mass ν (part j \ outNbhd D u) ≤ η := by
      by_contra hgt
      push Not at hgt
      exact hu_not_out (Finset.mem_filter.2 ⟨hu_part, ⟨j, hij, hgt⟩⟩)
    exact le_trans (mass_mono hν (Finset.sdiff_subset_sdiff (hK_sub j) (Finset.Subset.refl _))) hle
  have hν_link_in : ∀ i j, T i j → ∀ v ∈ K j, mass ν (K i \ inNbhd D v) ≤ η := by
    intro i j hij v hv
    have hv_part : v ∈ part j := (Finset.mem_sdiff.1 hv).1
    have hv_not_in : v ∉ badIn j := fun h => (Finset.mem_sdiff.1 hv).2 (Finset.mem_union_right _ h)
    have hle : mass ν (part i \ inNbhd D v) ≤ η := by
      by_contra hgt
      push Not at hgt
      exact hv_not_in (Finset.mem_filter.2 ⟨hv_part, ⟨i, hij, hgt⟩⟩)
    exact le_trans (mass_mono hν (Finset.sdiff_subset_sdiff (hK_sub i) (Finset.Subset.refl _))) hle
  -- Assemble all conclusions
  refine ⟨K, hK_sub, hK_disj, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hsp : mass w (K i) + mass w (bad i) = mass w (part i) := Finset.sum_sdiff (hbad_sub i)
    have hbm : mass w (bad i) ≤ η / 4 := le_trans (hw_le_ν (bad i)) (hbad_each i)
    constructor
    · linarith [(hw_part i).1]
    · linarith [mass_mono hw (hK_sub i), (hw_part i).2]
  · intro i
    have hsp : mass p (K i) + mass p (bad i) = mass p (part i) := Finset.sum_sdiff (hbad_sub i)
    have hbm : mass p (bad i) ≤ η / 4 := le_trans (hp_le_ν (bad i)) (hbad_each i)
    constructor
    · linarith [(hp_part i).1]
    · linarith [mass_mono hp (hK_sub i), (hp_part i).2]
  · linarith [hw_le_ν (Finset.univ \ Finset.univ.biUnion K)]
  · linarith [hp_le_ν (Finset.univ \ Finset.univ.biUnion K)]
  · intro i j hij u hu
    exact le_trans (hw_le_ν _) (hν_link_out i j hij u hu)
  · intro i j hij v hv
    exact le_trans (hw_le_ν _) (hν_link_in i j hij v hv)
  · intro i j hij u hu
    exact le_trans (hp_le_ν _) (hν_link_out i j hij u hu)
  · intro i j hij v hv
    exact le_trans (hp_le_ν _) (hν_link_in i j hij v hv)
  · intro i
    exact Finset.sum_le_sum_of_subset_of_nonneg (hK_sub i) fun x _ _ => le_max_right _ _

/-- **Averaged Weighted Edit-Distance Core Extraction for Cyclic Interval Templates `I(m, d)`:**
Direct specialization of `extract_cores_from_edit_distance_general` to `Fin m` with
`CyclicIntervalRel m d`. -/
theorem extract_cores_from_edit_distance {m d : ℕ}
    (D : Digraph V)
    (w p : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x)
    (part : Fin m → Finset V)
    (hpart_disj : Pairwise fun i j => Disjoint (part i) (part j))
    (hpart_cover : Finset.univ.biUnion part = Finset.univ)
    {η : ℝ} (hη : 0 < η)
    (hw_part : ∀ i, 1 - η / 2 ≤ mass w (part i) ∧ mass w (part i) ≤ 1 + η / 2)
    (hp_part : ∀ i, 1 - η / 2 ≤ mass p (part i) ∧ mass p (part i) ≤ 1 + η / 2)
    (henergy :
      let ν : V → ℝ := fun x => w x + p x
      ∑ e ∈ (Finset.univ : Finset (Fin m × Fin m)).filter
          (fun e => CyclicIntervalRel m d e.1 e.2),
        ∑ x ∈ part e.1, ν x * mass ν (part e.2 \ outNbhd D x) ≤ η ^ 2 / 8) :
    ∃ K : Fin m → Finset V,
      (∀ i, K i ⊆ part i) ∧
      (Pairwise fun i j => Disjoint (K i) (K j)) ∧
      (∀ i, 1 - η ≤ mass w (K i) ∧ mass w (K i) ≤ 1 + η) ∧
      (∀ i, 1 - η ≤ mass p (K i) ∧ mass p (K i) ≤ 1 + η) ∧
      mass w (Finset.univ \ Finset.univ.biUnion K) ≤ η ∧
      mass p (Finset.univ \ Finset.univ.biUnion K) ≤ η ∧
      (∀ i j, CyclicIntervalRel m d i j → ∀ u ∈ K i, mass w (K j \ outNbhd D u) ≤ η) ∧
      (∀ i j, CyclicIntervalRel m d i j → ∀ v ∈ K j, mass w (K i \ inNbhd D v) ≤ η) ∧
      (∀ i j, CyclicIntervalRel m d i j → ∀ u ∈ K i, mass p (K j \ outNbhd D u) ≤ η) ∧
      (∀ i j, CyclicIntervalRel m d i j → ∀ v ∈ K j, mass p (K i \ inNbhd D v) ≤ η) ∧
      (∀ i, ∑ x ∈ K i, max (w x - p x) 0 ≤ ∑ x ∈ part i, max (w x - p x) 0) :=
  extract_cores_from_edit_distance_general D (CyclicIntervalRel m d) w p hw hp
    part hpart_disj hpart_cover hη hw_part hp_part henergy

/-- **End-to-End Two-Weight Edit-Distance Partition Cleanup:**
Combines `extract_cores_from_edit_distance` and `twoWeight_interval_partition_cleanup`: any
partition `part : Fin (q * d + 1) → Finset V` within weighted edit-distance energy `η² / 8` of
`I(q * d + 1, d)` (with approximate primal/dual load bounds and the `q = 3` discrepancy guard on
`part`) cleans up to an exact global partition `label : V → Fin (q * d + 1)` with every cross-arc
following `CyclicIntervalRel (q * d + 1) d`. -/
theorem twoWeight_interval_cleanup_of_edit_distance {q d : ℕ} (hq : 3 ≤ q) (hd : 1 ≤ d)
    (D : Digraph V) (hQFree : QFree D q)
    (w p : V → ℝ) (hw : ∀ x, 0 ≤ w x) (hp : ∀ x, 0 ≤ p x)
    (part : Fin (q * d + 1) → Finset V)
    (hpart_disj : Pairwise fun i j => Disjoint (part i) (part j))
    (hpart_cover : Finset.univ.biUnion part = Finset.univ)
    (hw_load : ∀ x : V, w x + (q : ℝ) * mass w (outNbhd D x) ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32)
    (hp_load : ∀ x : V, p x + (q : ℝ) * mass p (inNbhd D x) ≥ ((q * d + 1 : ℕ) : ℝ) - 1 / 32)
    (hw_part : ∀ i, 1 - cleanupEta q d / 2 ≤ mass w (part i) ∧
      mass w (part i) ≤ 1 + cleanupEta q d / 2)
    (hp_part : ∀ i, 1 - cleanupEta q d / 2 ≤ mass p (part i) ∧
      mass p (part i) ≤ 1 + cleanupEta q d / 2)
    (henergy :
      let ν : V → ℝ := fun x => w x + p x
      ∑ e ∈ (Finset.univ : Finset (Fin (q * d + 1) × Fin (q * d + 1))).filter
          (fun e => CyclicIntervalRel (q * d + 1) d e.1 e.2),
        ∑ x ∈ part e.1, ν x * mass ν (part e.2 \ outNbhd D x) ≤ (cleanupEta q d) ^ 2 / 8)
    (hdisc : q = 3 → ∀ i, ∑ x ∈ part i, max (w x - p x) 0 ≤ 1 / 16) :
    ∃ K : Fin (q * d + 1) → Finset V, ∃ label : V → Fin (q * d + 1),
      (∀ i, K i ⊆ part i) ∧
      (∀ i, 1 - cleanupEta q d ≤ mass w (K i)) ∧
      (∀ i, ∀ u ∈ K i, label u = i) ∧
      (∀ x y : V, D.adj x y → label x ≠ label y →
        CyclicIntervalRel (q * d + 1) d (label x) (label y)) := by
  obtain ⟨K, hK_sub, hK_disj, hw_core, hp_core, hw_unc, hp_unc,
      hw_lo, hw_li, hp_lo, hp_li, hdisc_inh⟩ :=
    extract_cores_from_edit_distance D w p hw hp part hpart_disj hpart_cover
      (cleanupEta_pos hq) hw_part hp_part henergy
  have hdiscK : q = 3 → ∀ i, ∑ x ∈ K i, max (w x - p x) 0 ≤ 1 / 16 :=
    fun hq3 i => le_trans (hdisc_inh i) (hdisc hq3 i)
  obtain ⟨label, hext, hcross⟩ :=
    twoWeight_interval_partition_cleanup hq hd D hQFree w p hw hp K hK_disj
      hw_load hp_load hw_core hp_core hw_unc hp_unc
      hw_lo hw_li hp_lo hp_li hdiscK
  exact ⟨K, label, hK_sub, fun i => (hw_core i).1, hext, hcross⟩

end EditDistanceCoreExtraction

/-! ## Section 5: Sharpness of the `q = 3` Local Discrepancy Guard (9-Vertex Antipodal Obstruction) -/

section DiscrepancySharpness

/-- Explicit 9-vertex digraph on `Fin 9` realizing the antipodal obstruction at `q = 3, d = 1`:
vertices `0..3` are `B_0..B_3`, vertices `4..7` are `A_0..A_3`, vertex `8` is the exceptional
antipodal vertex `x` with `B_0, B_2 → x → A_0, A_2`, internal arcs `B_i → A_i`, and complete
outer `C_4` joins `K_i → K_{(i + 1) mod 4}`. -/
def antipodalObstructionAdj (u v : Fin 9) : Bool :=
  if u.val < 4 then
    (v.val == u.val + 4) ||
    (v.val < 4 && v.val == (u.val + 1) % 4) ||
    (4 ≤ v.val && v.val < 8 && v.val - 4 == (u.val + 1) % 4) ||
    (v.val == 8 && (u.val == 0 || u.val == 2))
  else if u.val < 8 then
    (v.val < 4 && v.val == (u.val - 4 + 1) % 4) ||
    (4 ≤ v.val && v.val < 8 && v.val - 4 == (u.val - 4 + 1) % 4)
  else
    (v.val == 4) || (v.val == 6)

/-- The 9-vertex antipodal obstruction digraph as a `Coverage.Digraph (Fin 9)`. -/
def antipodalObstructionDigraph : Digraph (Fin 9) where
  adj u v := antipodalObstructionAdj u v = true
  loopless v := by
    fin_cases v <;> decide

/-- The four disjoint 2-vertex cores `K_i = {B_i, A_i}` inside `Fin 9`. -/
def antipodalCores (i : Fin 4) : Finset (Fin 9) :=
  {⟨i.val, by omega⟩, ⟨i.val + 4, by omega⟩}

/-- Strictly positive primal weight `w` (`e = 1 / 1024`): `w(A_i) = 1 - 5e/4`, `w(B_i) = w(x) = e`. -/
noncomputable def antipodalW (u : Fin 9) : ℝ :=
  if u.val < 4 then 1 / 1024
  else if u.val < 8 then 1 - 5 / 4096
  else 1 / 1024

/-- Strictly positive dual weight `p` (`e = 1 / 1024`): `p(B_i) = 1 - 5e/4`, `p(A_i) = p(x) = e`. -/
noncomputable def antipodalP (u : Fin 9) : ℝ :=
  if u.val < 4 then 1 - 5 / 4096
  else if u.val < 8 then 1 / 1024
  else 1 / 1024

/-- **Sharpness of the `q = 3` Local Discrepancy Guard:**
There exists a finite `QFree D 3` digraph on `Fin 9` with strictly positive measures `w, p` of
total mass `4` and four disjoint cores `K : Fin 4 → Finset (Fin 9)` satisfying ALL of hypotheses
(1)–(3) of `twoWeight_interval_partition_cleanup` at `q = 3, d = 1` (approximate primal/dual load
bounds, core/uncovered mass bounds, and exact zero-missing-mass `I(4, 1)` links), yet NO
partition `label : Fin 9 → Fin 4` extending `K` makes all cross-arcs follow `CyclicIntervalRel 4 1`. -/
theorem discrepancy_guard_necessary_at_three :
    let D := antipodalObstructionDigraph
    let K := antipodalCores
    let w := antipodalW
    let p := antipodalP
    QFree D 3 ∧
      (∀ x, 0 < w x) ∧ (∀ x, 0 < p x) ∧
      mass w Finset.univ = 4 ∧ mass p Finset.univ = 4 ∧
      (Pairwise fun i j => Disjoint (K i) (K j)) ∧
      (∀ x, w x + 3 * mass w (outNbhd D x) ≥ 4 - 1 / 32) ∧
      (∀ x, p x + 3 * mass p (inNbhd D x) ≥ 4 - 1 / 32) ∧
      (∀ i, 1 - cleanupEta 3 1 ≤ mass w (K i) ∧ mass w (K i) ≤ 1 + cleanupEta 3 1) ∧
      (∀ i, 1 - cleanupEta 3 1 ≤ mass p (K i) ∧ mass p (K i) ≤ 1 + cleanupEta 3 1) ∧
      mass w (Finset.univ \ Finset.univ.biUnion K) ≤ cleanupEta 3 1 ∧
      mass p (Finset.univ \ Finset.univ.biUnion K) ≤ cleanupEta 3 1 ∧
      (∀ i j, CyclicIntervalRel 4 1 i j → ∀ u ∈ K i, mass w (K j \ outNbhd D u) = 0) ∧
      (∀ i j, CyclicIntervalRel 4 1 i j → ∀ v ∈ K j, mass w (K i \ inNbhd D v) = 0) ∧
      (∀ i j, CyclicIntervalRel 4 1 i j → ∀ u ∈ K i, mass p (K j \ outNbhd D u) = 0) ∧
      (∀ i j, CyclicIntervalRel 4 1 i j → ∀ v ∈ K j, mass p (K i \ inNbhd D v) = 0) ∧
      ¬ ∃ label : Fin 9 → Fin 4,
        (∀ i, ∀ u ∈ K i, label u = i) ∧
        (∀ x y : Fin 9, D.adj x y → label x ≠ label y →
          CyclicIntervalRel 4 1 (label x) (label y)) := by
  dsimp only
  have hQ3 : QFree antipodalObstructionDigraph 3 := by
    intro m hm1 hm3 ⟨v, hcyc⟩
    have hm_cases : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    rcases hm_cases with rfl | rfl | rfl
    · rcases hcyc with ⟨w, hvw, hweq⟩
      rw [hweq] at hvw
      exact antipodalObstructionDigraph.loopless v hvw
    · rcases hcyc with ⟨w, hvw, ⟨z, hwz, hzeq⟩⟩
      rw [hzeq] at hwz
      have hcheck : ∀ a b : Fin 9,
          ¬ (antipodalObstructionAdj a b = true ∧ antipodalObstructionAdj b a = true) := by
        decide
      exact hcheck v w ⟨hvw, hwz⟩
    · rcases hcyc with ⟨w, hvw, ⟨z, hwz, ⟨u, hzu, hueq⟩⟩⟩
      rw [hueq] at hzu
      have hcheck : ∀ a b c : Fin 9,
          ¬ (antipodalObstructionAdj a b = true ∧ antipodalObstructionAdj b c = true ∧
             antipodalObstructionAdj c a = true) := by
        decide
      exact hcheck v w z ⟨hvw, hwz, hzu⟩
  have hw_pos : ∀ x : Fin 9, 0 < antipodalW x := fun x => by
    fin_cases x <;> norm_num [antipodalW]
  have hp_pos : ∀ x : Fin 9, 0 < antipodalP x := fun x => by
    fin_cases x <;> norm_num [antipodalP]
  have hw_tot : mass antipodalW Finset.univ = 4 := by
    simp only [mass, Fin.sum_univ_succ, Fin.sum_univ_zero, antipodalW]
    norm_num
  have hp_tot : mass antipodalP Finset.univ = 4 := by
    simp only [mass, Fin.sum_univ_succ, Fin.sum_univ_zero, antipodalP]
    norm_num
  have hK_disj : Pairwise fun i j : Fin 4 => Disjoint (antipodalCores i) (antipodalCores j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [antipodalCores]
  have hη : cleanupEta 3 1 = 1 / 768 := by
    unfold cleanupEta; norm_num
  have hcore_w : ∀ i : Fin 4,
      1 - cleanupEta 3 1 ≤ mass antipodalW (antipodalCores i) ∧
      mass antipodalW (antipodalCores i) ≤ 1 + cleanupEta 3 1 := by
    intro i
    rw [hη]
    fin_cases i <;> simp [mass, antipodalCores, antipodalW] <;> norm_num
  have hcore_p : ∀ i : Fin 4,
      1 - cleanupEta 3 1 ≤ mass antipodalP (antipodalCores i) ∧
      mass antipodalP (antipodalCores i) ≤ 1 + cleanupEta 3 1 := by
    intro i
    rw [hη]
    fin_cases i <;> simp [mass, antipodalCores, antipodalP] <;> norm_num
  have hunc_set : (Finset.univ : Finset (Fin 9)) \ Finset.univ.biUnion antipodalCores = {8} := by
    decide
  have hunc_w : mass antipodalW (Finset.univ \ Finset.univ.biUnion antipodalCores) ≤ cleanupEta 3 1 := by
    rw [hunc_set, hη]
    simp [mass, antipodalW]
    norm_num
  have hunc_p : mass antipodalP (Finset.univ \ Finset.univ.biUnion antipodalCores) ≤ cleanupEta 3 1 := by
    rw [hunc_set, hη]
    simp [mass, antipodalP]
    norm_num
  have hout_eq : ∀ x : Fin 9,
      outNbhd antipodalObstructionDigraph x =
        Finset.univ.filter fun y => antipodalObstructionAdj x y = true := by
    intro x; ext y; simp [mem_outNbhd, antipodalObstructionDigraph]
  have hin_eq : ∀ x : Fin 9,
      inNbhd antipodalObstructionDigraph x =
        Finset.univ.filter fun y => antipodalObstructionAdj y x = true := by
    intro x; ext y; simp [mem_inNbhd, antipodalObstructionDigraph]
  have hload_w : ∀ x : Fin 9,
      antipodalW x + 3 * mass antipodalW (outNbhd antipodalObstructionDigraph x) ≥ 4 - 1 / 32 := by
    intro x
    rw [hout_eq x]
    fin_cases x <;>
      (simp only [mass, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero,
        antipodalObstructionAdj, antipodalW]; norm_num)
  have hload_p : ∀ x : Fin 9,
      antipodalP x + 3 * mass antipodalP (inNbhd antipodalObstructionDigraph x) ≥ 4 - 1 / 32 := by
    intro x
    rw [hin_eq x]
    fin_cases x <;>
      (simp only [mass, Finset.sum_filter, Fin.sum_univ_succ, Fin.sum_univ_zero,
        antipodalObstructionAdj, antipodalP]; norm_num)
  have hlink_all : ∀ i j : Fin 4, CyclicIntervalRel 4 1 i j →
      ∀ u ∈ antipodalCores i, ∀ v ∈ antipodalCores j, antipodalObstructionDigraph.adj u v := by
    intro i j hij u hu v hv
    have hdec : ∀ i j : Fin 4, cycDist 4 i j = 1 →
        ∀ u ∈ antipodalCores i, ∀ v ∈ antipodalCores j, antipodalObstructionAdj u v = true := by
      decide
    exact hdec i j (by have := hij.1; have := hij.2; omega) u hu v hv
  have hlink_out_empty : ∀ i j : Fin 4, CyclicIntervalRel 4 1 i j →
      ∀ u ∈ antipodalCores i, antipodalCores j \ outNbhd antipodalObstructionDigraph u = ∅ := by
    intro i j hij u hu
    ext v
    simp only [Finset.mem_sdiff, mem_outNbhd, Finset.notMem_empty, iff_false, not_and, not_not]
    exact fun hv => hlink_all i j hij u hu v hv
  have hlink_in_empty : ∀ i j : Fin 4, CyclicIntervalRel 4 1 i j →
      ∀ v ∈ antipodalCores j, antipodalCores i \ inNbhd antipodalObstructionDigraph v = ∅ := by
    intro i j hij v hv
    ext u
    simp only [Finset.mem_sdiff, mem_inNbhd, Finset.notMem_empty, iff_false, not_and, not_not]
    exact fun hu => hlink_all i j hij u hu v hv
  have hno_label : ¬ ∃ label : Fin 9 → Fin 4,
      (∀ i, ∀ u ∈ antipodalCores i, label u = i) ∧
      (∀ x y : Fin 9, antipodalObstructionDigraph.adj x y → label x ≠ label y →
        CyclicIntervalRel 4 1 (label x) (label y)) := by
    rintro ⟨label, hext, hcross⟩
    have hB0 : label 0 = 0 := hext 0 0 (by decide)
    have hB2 : label 2 = 2 := hext 2 2 (by decide)
    have hA2 : label 6 = 2 := hext 2 6 (by decide)
    have h08 : antipodalObstructionDigraph.adj 0 8 := show antipodalObstructionAdj 0 8 = true by decide
    have h28 : antipodalObstructionDigraph.adj 2 8 := show antipodalObstructionAdj 2 8 = true by decide
    have h86 : antipodalObstructionDigraph.adj 8 6 := show antipodalObstructionAdj 8 6 = true by decide
    generalize h : label 8 = c
    fin_cases c
    · dsimp only at h
      have hrel := hcross 2 8 h28 (by rw [hB2, h]; decide)
      rw [hB2, h] at hrel
      exact absurd hrel.2 (by decide)
    · dsimp only at h
      have hrel := hcross 2 8 h28 (by rw [hB2, h]; decide)
      rw [hB2, h] at hrel
      exact absurd hrel.2 (by decide)
    · dsimp only at h
      have hrel := hcross 0 8 h08 (by rw [hB0, h]; decide)
      rw [hB0, h] at hrel
      exact absurd hrel.2 (by decide)
    · dsimp only at h
      have hrel := hcross 8 6 h86 (by rw [h, hA2]; decide)
      rw [h, hA2] at hrel
      exact absurd hrel.2 (by decide)
  exact ⟨hQ3, hw_pos, hp_pos, hw_tot, hp_tot, hK_disj, hload_w, hload_p,
    hcore_w, hcore_p, hunc_w, hunc_p,
    fun i j hij u hu => by rw [hlink_out_empty i j hij u hu]; simp [mass],
    fun i j hij v hv => by rw [hlink_in_empty i j hij v hv]; simp [mass],
    fun i j hij u hu => by rw [hlink_out_empty i j hij u hu]; simp [mass],
    fun i j hij v hv => by rw [hlink_in_empty i j hij v hv]; simp [mass],
    hno_label⟩

end DiscrepancySharpness

end DATG.Core.MeasuredStability

/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.BackwardSeparator

/-!
# DATG.Core.LightCycleCharge — Light `(q + 1)`-Cycles, Out-Prime Subdiagonal Growth, Unconditional Subdiagonal Order, and Exact Out-Prime Sharpness

Sovereign `DATG.Core` engine built directly on `DATG.Core.BackwardSeparator` (zero
conjecture-specific specialization):

1. **Directed `(q + 1)`-Cycles, Light Cycles, Out-Modules, and Light Charge (`N`):**
   - `IsDirCycleSet G m T`: vertex sets carrying a directed Hamiltonian `m`-cycle, with
     chordlessness (`isDirCycleSet_chordless`) and extraction on sourceless subsets of size
     `≤ q + 1` (`isDirCycleSet_of_no_source_card_le_succ`).
   - `IsLightCycle G w q δ T` and `cycleCharge G w δ T = 2 * δ - w(T) - w(O(T) \ T)`:
     common exits (`isLightCycle_common_exits`), strict row slack `< 1`
     (`isLightCycle_strict_slack`), vertex weight ceiling `< 2`
     (`isLightCycle_mem_weight_lt_two`), `0 < λ_T ≤ 1` (`isLightCycle_charge_le`),
     pairwise disjointness (`lightCycle_disjoint`), one-sided out-module characterization
     (`IsOutModule`, `IsOutPrime`, `not_isLightCycle_of_isOutPrime`), and transfer monotonicity
     (`lightCharge_transfer_le`).
2. **Master Local Backward-Separator Theorem with Light-Cycle Charge (`0 < δ ≤ q + 1`, ALL `q ≥ 2`):**
   - `realWeighted_local_seedBall_subdiagonal_allQ`:
     `((j - 1 : ℕ) : ℝ) * δ + min s (2 * (q - j + 1)) ≤ w(J_j(R)) + N(J_{j-1}(R))`.
3. **Out-Prime & Light-Cycle-Free Subdiagonal Growth and Second-Moment Order (`0 < δ ≤ q + 1`, ALL `q ≥ 1`):**
   - `realWeighted_subdiagonal_lightFree_ball_growth_allQ`,
     `realWeighted_subdiagonal_lightFree_order_secondMoment_allQ`, and
     `realWeighted_subdiagonal_outPrime_allQ`.
4. **Unconditional All-`q ≥ 1` Subdiagonal Order Theorem (`0 < δ ≤ q + 1`, ZERO Structural Hypothesis):**
   - Global light-cycle accounting via root-cycle double counting and ordered-pair transposition
     exclusion: `realWeighted_subdiagonal_order_allQ` (`(q : ℝ) * δ + 1 ≤ totalWeight w`),
     unweighted `girth_subdiagonal_order_allQ` (`q * d + 1 ≤ |V|` for ALL `q ≥ 1`, `1 ≤ d ≤ q + 1`),
     and sharp subdiagonal layered-power pullback
     `layered_power_sharp_ball_bound_subdiagonal_allS` (`|V| ≤ (q / t) * (q / t + 1)`).
5. **Exact Out-Prime Sharpness Witness (`q ≥ 2`, `q + 1 < δ ≤ q + 2`):**
   - `exists_outPrime_sharp_radius_two_witness`: explicit finite `QFree q`, out-prime, real-weighted
     (`w v ≥ 1`, `wOutDeg ≥ δ`) family with `w(H_2(o)) < 2 * δ`.
-/

namespace DATG.Core.LightCycleCharge

open Finset
open scoped BigOperators Classical
open DATG.Core.Coverage DATG.Core.GaloisResidual DATG.Core.LayeredGirth
open DATG.Core.DegeneratePeeling DATG.Core.BackwardSeparator

/-! ## Section 1: Directed `(q + 1)`-Cycles, Light Cycles, Out-Modules, and Light Charge -/

section LightCycles

variable {V : Type*} [Fintype V]

/-- Modular cancellation helper: `(a + b) % m = (a + c) % m` implies `b = c` when `b, c < m`. -/
private lemma nat_add_mod_left_inj {m a b c : ℕ} (hb : b < m) (hc : c < m)
    (h : (a + b) % m = (a + c) % m) : b = c := by
  have hm : 0 < m := by omega
  let a' : ℕ := a % m
  have ha : a' < m := Nat.mod_lt a hm
  have h1 : (a' + b) % m = (a' + c) % m := by
    dsimp only [a']
    simpa [Nat.add_mod, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt hc] using h
  by_cases h1lt : a' + b < m <;> by_cases h2lt : a' + c < m
  · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at h1; omega
  · rw [Nat.mod_eq_of_lt h1lt,
      show a' + c = (a' + c - m) + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rw [Nat.mod_eq_of_lt h2lt,
      show a' + b = (a' + b - m) + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
  · rw [show a' + b = (a' + b - m) + m by omega,
      show a' + c = (a' + c - m) + m by omega,
      Nat.add_mod_right, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega

/-- A finite vertex set `T` carries a directed Hamiltonian `m`-cycle in `G`. -/
def IsDirCycleSet (G : Digraph V) (m : ℕ) (T : Finset V) : Prop :=
  1 ≤ m ∧ T.card = m ∧
    ∃ f : Fin m → V, Function.Injective f ∧ (∀ i : Fin m, f i ∈ T) ∧
      ∀ i : Fin m, G.adj (f i) (f ⟨(i.1 + 1) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.1) i.2)⟩)

omit [Fintype V] in
lemma isDirCycleSet_image_eq {m : ℕ} {T : Finset V} {f : Fin m → V}
    (hcard : T.card = m) (hinj : Function.Injective f) (hmem : ∀ i : Fin m, f i ∈ T) :
    Finset.univ.image f = T := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
    exact hmem i
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_fin, hcard]

omit [Fintype V] in
lemma isDirCycleSet_surj {m : ℕ} {T : Finset V} {f : Fin m → V}
    (hcard : T.card = m) (hinj : Function.Injective f) (hmem : ∀ i : Fin m, f i ∈ T)
    {x : V} (hx : x ∈ T) :
    ∃ i : Fin m, f i = x := by
  have hx' : x ∈ Finset.univ.image f := (isDirCycleSet_image_eq hcard hinj hmem).symm ▸ hx
  rcases Finset.mem_image.1 hx' with ⟨i, _, hi⟩
  exact ⟨i, hi⟩

omit [Fintype V] in
lemma isDirCycleSet_walk_along {G : Digraph V} {m : ℕ} (hm : 1 ≤ m) {f : Fin m → V}
    (hadj : ∀ i : Fin m, G.adj (f i) (f ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩)) :
    ∀ (d : ℕ) (i : Fin m),
      ReachIn G d (f i) (f ⟨(i.1 + d) % m, Nat.mod_lt _ hm⟩) := by
  intro d
  induction d with
  | zero =>
    intro i
    change f i = f ⟨(i.1 + 0) % m, _⟩
    congr 1
    apply Fin.ext
    simp [Nat.mod_eq_of_lt i.2]
  | succ d ih =>
    intro i
    let nxt : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩
    have hstep : G.adj (f i) (f nxt) := hadj i
    have hrest := ih nxt
    have heq : (⟨(nxt.1 + d) % m, Nat.mod_lt _ hm⟩ : Fin m) =
        ⟨(i.1 + (d + 1)) % m, Nat.mod_lt _ hm⟩ := by
      apply Fin.ext
      dsimp only [nxt]
      rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 d]
    rw [heq] at hrest
    exact ⟨f nxt, hstep, hrest⟩

omit [Fintype V] in
/-- Every directed `(q + 1)`-cycle in a `QFree G q` digraph is chordless. -/
lemma isDirCycleSet_chordless {G : Digraph V} {q : ℕ} (hQ : QFree G q)
    {f : Fin (q + 1) → V}
    (hadj : ∀ i : Fin (q + 1),
      G.adj (f i) (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩))
    {i j : Fin (q + 1)} (hij : G.adj (f i) (f j)) :
    j.1 = (i.1 + 1) % (q + 1) := by
  let r : ℕ := (i.1 + (q + 1) - j.1) % (q + 1)
  have hr_lt : r < q + 1 := Nat.mod_lt _ (Nat.succ_pos q)
  have hwalk := isDirCycleSet_walk_along (Nat.succ_pos q) hadj r j
  have hmod : (j.1 + r) % (q + 1) = i.1 := by
    dsimp only [r]
    rw [Nat.add_mod_mod]
    have hsum : j.1 + (i.1 + (q + 1) - j.1) = i.1 + (q + 1) := by omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have hend : (⟨(j.1 + r) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = i :=
    Fin.ext hmod
  rw [hend] at hwalk
  have hcyc : ReachIn G (r + 1) (f i) (f i) := ⟨f j, hij, hwalk⟩
  have hr_ge : q ≤ r := by
    by_contra hlt
    exact hQ (r + 1) (by omega) (by omega) ⟨f i, hcyc⟩
  have hr_eq : r = q := by omega
  dsimp only [r] at hr_eq
  by_cases hji : j.1 ≤ i.1
  · have h1 : (i.1 + (q + 1) - j.1) = (i.1 - j.1) + (q + 1) := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hr_eq
    have hi : i.1 = q := by omega
    have hj : j.1 = 0 := by omega
    simp [hi, hj]
  · have h1 : i.1 + (q + 1) - j.1 < q + 1 := by omega
    rw [Nat.mod_eq_of_lt h1] at hr_eq
    have hj : j.1 = i.1 + 1 := by omega
    rw [hj, Nat.mod_eq_of_lt (by omega)]

omit [Fintype V] in
/-- Extract a periodic walk function from a closed walk `ReachIn G m v₀ v₀`. -/
private lemma reachIn_closed_to_fun {G : Digraph V} {m : ℕ} (hm : 1 ≤ m) {v₀ : V}
    (h : ReachIn G m v₀ v₀) :
    ∃ f : Fin m → V, ∀ i : Fin m, G.adj (f i) (f ⟨(i.1 + 1) % m, Nat.mod_lt _ hm⟩) := by
  have hseq : ∀ k : ℕ, ∀ u w : V, ReachIn G k u w →
      ∃ g : ℕ → V, g 0 = u ∧ g k = w ∧ ∀ j < k, G.adj (g j) (g (j + 1)) := by
    intro k
    induction k with
    | zero =>
      intro u w h0
      exact ⟨fun _ => u, rfl, h0, fun _ hj => by omega⟩
    | succ k ih =>
      intro u w ⟨z, huz, hzw⟩
      rcases ih z w hzw with ⟨g', hg0, hgk, hstep⟩
      refine ⟨fun j => if j = 0 then u else g' (j - 1), by simp, by simp [hgk], ?_⟩
      intro j hj
      cases j with
      | zero => simpa [hg0] using huz
      | succ j' =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        exact hstep j' (by omega)
  rcases hseq m v₀ v₀ h with ⟨g, hg0, hgm, hstep⟩
  refine ⟨fun i => g i.1, fun i => ?_⟩
  by_cases hlast : i.1 + 1 = m
  · have hmod : (i.1 + 1) % m = 0 := by rw [hlast, Nat.mod_self]
    have hgi := hstep i.1 i.2
    rw [hlast, hgm, ← hg0] at hgi
    simpa [hmod] using hgi
  · have hlt : i.1 + 1 < m := by omega
    have hmod : (i.1 + 1) % m = i.1 + 1 := Nat.mod_eq_of_lt hlt
    simpa [hmod] using hstep i.1 i.2

/-- Every nonempty sourceless subset `R` of cardinality at most `q + 1` in a `QFree G q` digraph
has cardinality exactly `q + 1` and carries a directed `(q + 1)`-cycle. -/
lemma isDirCycleSet_of_no_source_card_le_succ {G : Digraph V} {q : ℕ} (hQ : QFree G q)
    {R : Finset V} (hne : R.Nonempty) (hcard : R.card ≤ q + 1)
    (hnosrc : ∀ x ∈ R, ∃ y ∈ R, G.adj y x) :
    R.card = q + 1 ∧ IsDirCycleSet G (q + 1) R := by
  have : Nonempty {v : V // v ∈ R} := hne.to_subtype
  have hSF : (G.induce R).op.SinkFree := by
    intro ⟨x, hx⟩
    rcases hnosrc x hx with ⟨y, hy, hyx⟩
    exact ⟨⟨y, hy⟩, hyx⟩
  have hQind : QFree (G.induce R) q := qFree_induce hQ R
  have hQop : QFree (G.induce R).op q := (qFree_op_iff (G.induce R) q).2 hQind
  have hgt : q < R.card := by
    have h := qFree_lt_card_of_sinkFree (G.induce R).op hSF hQop
    rwa [Fintype.card_coe] at h
  have hRcard : R.card = q + 1 := by omega
  rcases exists_cycle_le_card_of_sinkFree (G.induce R).op hSF with ⟨m, hm1, hmle, hcyc_op⟩
  rw [Fintype.card_coe, hRcard] at hmle
  have hcyc : HasCycleOfLen (G.induce R) m := (hasCycleOfLen_op_iff (G.induce R) m).1 hcyc_op
  have hm_eq : m = q + 1 := by
    by_contra hne_m
    exact hQind m hm1 (by omega) hcyc
  subst hm_eq
  rcases hcyc with ⟨v₀, hv₀⟩
  rcases reachIn_closed_to_fun (Nat.succ_pos q) hv₀ with ⟨f₀, hf₀⟩
  let f : Fin (q + 1) → V := fun i => (f₀ i).1
  have hmem : ∀ i : Fin (q + 1), f i ∈ R := fun i => (f₀ i).2
  have hadj : ∀ i : Fin (q + 1),
      G.adj (f i) (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) := fun i => hf₀ i
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne_ij
    have hval : i.1 ≠ j.1 := fun h => hne_ij (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · let d : ℕ := j.1 - i.1
      have hwalk := isDirCycleSet_walk_along (Nat.succ_pos q) hadj d i
      have hmod : (⟨(i.1 + d) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = j := by
        apply Fin.ext
        change (i.1 + d) % (q + 1) = j.1
        rw [show i.1 + d = j.1 by omega, Nat.mod_eq_of_lt j.2]
      rw [hmod, ← hij] at hwalk
      exact hQ d (by omega) (by omega) ⟨f i, hwalk⟩
    · let d : ℕ := i.1 - j.1
      have hwalk := isDirCycleSet_walk_along (Nat.succ_pos q) hadj d j
      have hmod : (⟨(j.1 + d) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = i := by
        apply Fin.ext
        change (j.1 + d) % (q + 1) = i.1
        rw [show j.1 + d = i.1 by omega, Nat.mod_eq_of_lt i.2]
      rw [hmod, hij] at hwalk
      exact hQ d (by omega) (by omega) ⟨f j, hwalk⟩
  exact ⟨hRcard, Nat.succ_pos q, hRcard, f, hinj, hmem, hadj⟩

/-- Cycle charge `λ_T = 2 * δ - w(T) - w(O(T) \ T)`. -/
noncomputable def cycleCharge (G : Digraph V) (w : V → ℝ) (δ : ℝ) (T : Finset V) : ℝ :=
  2 * δ - wSet w T - wSet w (outBoundary G T)

/-- Light `(q + 1)`-cycle at degree floor `δ`: a directed `(q + 1)`-cycle `T` whose every vertex
has weighted out-degree at least `δ` and whose charge `λ_T` is strictly positive. -/
def IsLightCycle (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) (T : Finset V) : Prop :=
  IsDirCycleSet G (q + 1) T ∧ (∀ x ∈ T, δ ≤ wOutDeg G w x) ∧ 0 < cycleCharge G w δ T

/-- A proper subset `T` of cardinality at least `2` is a (one-sided) out-module if every pair of
vertices in `T` shares the same external out-neighborhood `O(u) \ T`. -/
def IsOutModule (G : Digraph V) (T : Finset V) : Prop :=
  2 ≤ T.card ∧ T ⊂ Finset.univ ∧ ∀ u ∈ T, ∀ v ∈ T, G.outN {u} \ T = G.outN {v} \ T

/-- A digraph is out-prime if it contains no proper nontrivial out-module. -/
def IsOutPrime (G : Digraph V) : Prop :=
  ∀ T : Finset V, ¬ IsOutModule G T

lemma isDirCycleSet_outN_subset {G : Digraph V} {q : ℕ} (hQ : QFree G q)
    {T : Finset V} {f : Fin (q + 1) → V}
    (hcard : T.card = q + 1) (hinj : Function.Injective f) (hmem : ∀ i, f i ∈ T)
    (hadj : ∀ i : Fin (q + 1),
      G.adj (f i) (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩))
    (i : Fin (q + 1)) :
    G.outN {f i} ⊆ insert (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) (outBoundary G T) := by
  intro y hy
  rcases G.mem_outN.1 hy with ⟨u, hu, huy⟩
  rw [Finset.mem_singleton] at hu
  have hiy : G.adj (f i) y := hu ▸ huy
  by_cases hyT : y ∈ T
  · rcases isDirCycleSet_surj hcard hinj hmem hyT with ⟨j, rfl⟩
    have hj := isDirCycleSet_chordless hQ hadj hiy
    have hjeq : j = ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ := Fin.ext hj
    rw [hjeq]
    exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (mem_outBoundary.2 ⟨hyT, f i, hmem i, hiy⟩)

lemma isLightCycle_wSet_ge {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hw : ∀ v, (1 : ℝ) ≤ w v) (hL : IsLightCycle G w q δ T) :
    ((q + 1 : ℕ) : ℝ) ≤ wSet w T := by
  have h1 : (T.card : ℝ) ≤ wSet w T := card_le_wSet_of_one_le fun v _ => hw v
  rw [hL.1.2.1] at h1
  exact h1

lemma isLightCycle_mem_weight_ge {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hL : IsLightCycle G w q δ T) :
    ∀ x ∈ T, δ - wSet w (outBoundary G T) ≤ w x := by
  rcases hL with ⟨⟨_, hcard, f, hinj, hmem, hadj⟩, hdeg, _⟩
  intro x hxT
  rcases isDirCycleSet_surj hcard hinj hmem hxT with ⟨j, rfl⟩
  let i : Fin (q + 1) := ⟨(j.1 + q) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  have hsucc : (⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = j := by
    apply Fin.ext
    dsimp only [i]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hsub := isDirCycleSet_outN_subset hQ hcard hinj hmem hadj i
  rw [hsucc] at hsub
  have hnotB : f j ∉ outBoundary G T := fun h => (mem_outBoundary.1 h).1 (hmem j)
  have hle : wOutDeg G w (f i) ≤ w (f j) + wSet w (outBoundary G T) := by
    have h1 := DegeneratePeeling.wSet_mono hsub (fun v _ => le_trans zero_le_one (hw v))
    unfold wOutDeg
    unfold wSet at h1 ⊢
    rwa [Finset.sum_insert hnotB] at h1
  linarith [hdeg (f i) (hmem i)]

lemma isLightCycle_v_le_avg {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hL : IsLightCycle G w q δ T) :
    ((q + 1 : ℕ) : ℝ) * (δ - wSet w (outBoundary G T)) ≤ wSet w T := by
  have hpt := isLightCycle_mem_weight_ge hQ hw hL
  have hsum : ∑ _x ∈ T, (δ - wSet w (outBoundary G T)) ≤ ∑ x ∈ T, w x :=
    Finset.sum_le_sum hpt
  rw [Finset.sum_const, nsmul_eq_mul, hL.1.2.1] at hsum
  exact hsum

omit [Fintype V] in
lemma isLightCycle_mem_weight_le_sub_q {w : V → ℝ} {q : ℕ} {T : Finset V}
    (hw : ∀ v, (1 : ℝ) ≤ w v) (hcard : T.card = q + 1) {x : V} (hx : x ∈ T) :
    w x ≤ wSet w T - (q : ℝ) := by
  have her : (T.erase x).card = q := by rw [Finset.card_erase_of_mem hx, hcard]; omega
  have h1 : (q : ℝ) ≤ wSet w (T.erase x) := by
    have := card_le_wSet_of_one_le (w := w) (S := T.erase x) (fun v _ => hw v)
    rwa [her] at this
  have h2 : wSet w T = w x + wSet w (T.erase x) := by
    unfold wSet
    exact (Finset.add_sum_erase T w hx).symm
  linarith

/-- Every vertex of a light `(q + 1)`-cycle sees EVERY vertex of its out-boundary `O(T) \ T`. -/
lemma isLightCycle_common_exits {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hL : IsLightCycle G w q δ T) :
    ∀ x ∈ T, outBoundary G T ⊆ G.outN {x} := by
  rcases hL with ⟨⟨_, hcard, f, hinj, hmem, hadj⟩, hdeg, hpos⟩
  unfold cycleCharge at hpos
  intro x hxT y hyB
  by_contra hny
  rcases isDirCycleSet_surj hcard hinj hmem hxT with ⟨i, rfl⟩
  let s : V := f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  have hsT : s ∈ T := hmem _
  have hsub : G.outN {f i} ⊆ insert s ((outBoundary G T).erase y) := by
    intro z hz
    have hz1 := isDirCycleSet_outN_subset hQ hcard hinj hmem hadj i hz
    rcases Finset.mem_insert.1 hz1 with rfl | hzB
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨?_, hzB⟩)
      rintro rfl
      exact hny hz
  have hs_not_er : s ∉ (outBoundary G T).erase y := fun h =>
    (mem_outBoundary.1 (Finset.mem_erase.1 h).2).1 hsT
  have hle : wOutDeg G w (f i) ≤ w s + wSet w ((outBoundary G T).erase y) := by
    have h1 := DegeneratePeeling.wSet_mono hsub (fun v _ => le_trans zero_le_one (hw v))
    unfold wOutDeg
    unfold wSet at h1 ⊢
    rwa [Finset.sum_insert hs_not_er] at h1
  have her_eq : wSet w (outBoundary G T) = w y + wSet w ((outBoundary G T).erase y) := by
    unfold wSet
    exact (Finset.add_sum_erase _ w hyB).symm
  have hws : w s ≤ wSet w T - (q : ℝ) := isLightCycle_mem_weight_le_sub_q hw hcard hsT
  have hwy : (1 : ℝ) ≤ w y := hw y
  have hq1 : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
  linarith [hdeg (f i) (hmem i)]

lemma isLightCycle_outN_sdiff_eq {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hL : IsLightCycle G w q δ T) {x : V} (hx : x ∈ T) :
    G.outN {x} \ T = outBoundary G T := by
  ext y
  rw [Finset.mem_sdiff, mem_outBoundary]
  constructor
  · rintro ⟨hyO, hyT⟩
    rcases G.mem_outN.1 hyO with ⟨u, hu, huy⟩
    rw [Finset.mem_singleton] at hu
    exact ⟨hyT, x, hx, hu ▸ huy⟩
  · rintro ⟨hyT, z, hzT, hzy⟩
    have hyB : y ∈ outBoundary G T := mem_outBoundary.2 ⟨hyT, z, hzT, hzy⟩
    exact ⟨isLightCycle_common_exits hQ hw hδ_le hL x hx hyB, hyT⟩

/-- Every vertex of a light `(q + 1)`-cycle has row slack strictly below `1`: `wOutDeg G w x < δ + 1`. -/
lemma isLightCycle_strict_slack {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hL : IsLightCycle G w q δ T) :
    ∀ x ∈ T, wOutDeg G w x < δ + 1 := by
  rcases hL with ⟨⟨_, hcard, f, hinj, hmem, hadj⟩, _, hpos⟩
  unfold cycleCharge at hpos
  intro x hxT
  rcases isDirCycleSet_surj hcard hinj hmem hxT with ⟨i, rfl⟩
  let s : V := f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  have hsub := isDirCycleSet_outN_subset hQ hcard hinj hmem hadj i
  have hs_notB : s ∉ outBoundary G T := fun h => (mem_outBoundary.1 h).1 (hmem _)
  have hle : wOutDeg G w (f i) ≤ w s + wSet w (outBoundary G T) := by
    have h1 := DegeneratePeeling.wSet_mono hsub (fun v _ => le_trans zero_le_one (hw v))
    unfold wOutDeg
    unfold wSet at h1 ⊢
    rwa [Finset.sum_insert hs_notB] at h1
  have hws : w s ≤ wSet w T - (q : ℝ) := isLightCycle_mem_weight_le_sub_q hw hcard (hmem _)
  have hq1 : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
  linarith

/-- Every vertex of a light `(q + 1)`-cycle has weight strictly less than `2`. -/
lemma isLightCycle_mem_weight_lt_two {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hq : 1 ≤ q) (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hL : IsLightCycle G w q δ T) :
    ∀ x ∈ T, w x < 2 := by
  intro x hxT
  let b := wSet w (outBoundary G T)
  let v := δ - b
  have hpos : 0 < 2 * δ - wSet w T - b := hL.2.2
  have hq1 : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
  have hcard : T.card = q + 1 := hL.1.2.1
  by_cases hv1 : 1 ≤ v
  · have hge := isLightCycle_mem_weight_ge hQ hw hL
    have her : (T.erase x).card = q := by rw [Finset.card_erase_of_mem hxT, hcard]; omega
    have hsum : (q : ℝ) * v ≤ wSet w (T.erase x) := by
      have h1 : ∑ _y ∈ T.erase x, v ≤ ∑ y ∈ T.erase x, w y :=
        Finset.sum_le_sum fun y hy => hge y (Finset.mem_erase.1 hy).2
      rw [Finset.sum_const, nsmul_eq_mul, her] at h1
      exact h1
    have hT : wSet w T = w x + wSet w (T.erase x) := by
      unfold wSet; exact (Finset.add_sum_erase T w hxT).symm
    have hq_ge : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  · have hws : w x ≤ wSet w T - (q : ℝ) := isLightCycle_mem_weight_le_sub_q hw hcard hxT
    linarith

lemma isLightCycle_charge_le {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hL : IsLightCycle G w q δ T) :
    cycleCharge G w δ T ≤ δ - (q : ℝ) := by
  have hTne : T.Nonempty := Finset.card_pos.1 (by rw [hL.1.2.1]; omega)
  rcases hTne with ⟨x, hxT⟩
  have hvx : δ - wSet w (outBoundary G T) ≤ w x := isLightCycle_mem_weight_ge hQ hw hL x hxT
  have hwx : w x ≤ wSet w T - (q : ℝ) := isLightCycle_mem_weight_le_sub_q hw hL.1.2.1 hxT
  unfold cycleCharge
  linarith

lemma isLightCycle_charge_le_one {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hL : IsLightCycle G w q δ T) :
    cycleCharge G w δ T ≤ 1 := by
  have h := isLightCycle_charge_le hQ hw hL
  have hq1 : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
  linarith

lemma isLightCycle_boundary_pos {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hq : 1 ≤ q) (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_pos : 0 < δ)
    (hL : IsLightCycle G w q δ T) :
    0 < wSet w (outBoundary G T) := by
  by_contra hle
  push Not at hle
  have hnn : 0 ≤ wSet w (outBoundary G T) := wSet_nonneg fun v _ => le_trans zero_le_one (hw v)
  have hb0 : wSet w (outBoundary G T) = 0 := le_antisymm hle hnn
  have havg := isLightCycle_v_le_avg hQ hw hL
  rw [hb0, sub_zero] at havg
  have hpos : 0 < 2 * δ - wSet w T - wSet w (outBoundary G T) := hL.2.2
  rw [hb0, sub_zero] at hpos
  have hq2 : (2 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by
    have : 2 ≤ q + 1 := by omega
    exact_mod_cast this
  nlinarith

lemma isLightCycle_boundary_lt_delta {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hL : IsLightCycle G w q δ T) :
    wSet w (outBoundary G T) < δ := by
  have ht := isLightCycle_wSet_ge hw hL
  have hpos : 0 < 2 * δ - wSet w T - wSet w (outBoundary G T) := hL.2.2
  linarith

/-- Every light `(q + 1)`-cycle is a proper one-sided out-module. -/
theorem isOutModule_of_isLightCycle {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hq : 1 ≤ q) (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ)) (hL : IsLightCycle G w q δ T) :
    IsOutModule G T := by
  refine ⟨by rw [hL.1.2.1]; omega, ?_, ?_⟩
  · have hbpos := isLightCycle_boundary_pos hq hQ hw hδ_pos hL
    have hbne : (outBoundary G T).Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp] at hbpos
      simp [wSet] at hbpos
    rcases hbne with ⟨y, hyB⟩
    refine Finset.ssubset_univ_iff.2 fun h => ?_
    have hyT : y ∈ T := h ▸ Finset.mem_univ y
    exact (mem_outBoundary.1 hyB).1 hyT
  · intro u hu v hv
    rw [isLightCycle_outN_sdiff_eq hQ hw hδ_le hL hu,
      isLightCycle_outN_sdiff_eq hQ hw hδ_le hL hv]

theorem not_isLightCycle_of_isOutPrime {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T : Finset V}
    (hq : 1 ≤ q) (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ)) (hP : IsOutPrime G) :
    ¬ IsLightCycle G w q δ T :=
  fun hL => hP T (isOutModule_of_isLightCycle hq hQ hw hδ_pos hδ_le hL)

/-- **Pairwise Disjointness of Distinct Light `(q + 1)`-Cycles (`q ≥ 2`):**
Distinct light cycles `T₁ ≠ T₂` in a `QFree G q` digraph (`q ≥ 2`) are vertex-disjoint. -/
theorem lightCycle_disjoint {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {T₁ T₂ : Finset V}
    (hq : 2 ≤ q) (hQ : QFree G q) (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hL₁ : IsLightCycle G w q δ T₁) (hL₂ : IsLightCycle G w q δ T₂) (hne : T₁ ≠ T₂) :
    Disjoint T₁ T₂ := by
  rw [Finset.disjoint_left]
  intro v₀ hv₀1 hv₀2
  rcases hL₁.1 with ⟨_, hcard1, f₁, hinj1, hmem1, hadj1⟩
  rcases hL₂.1 with ⟨_, hcard2, f₂, hinj2, hmem2, hadj2⟩
  have hnot_sub : ¬ T₁ ⊆ T₂ := fun hsub =>
    hne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard1, hcard2]))
  rcases isDirCycleSet_surj hcard1 hinj1 hmem1 hv₀1 with ⟨i₀, hi₀⟩
  -- Find a shared vertex `x = f₁ idx ∈ T₁ ∩ T₂` whose `T₁`-successor `y₁` lies outside `T₂`.
  have hex_out : ∃ r : ℕ, f₁ ⟨(i₀.1 + r) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ ∉ T₂ := by
    by_contra hall
    push Not at hall
    apply hnot_sub
    intro z hz1
    rcases isDirCycleSet_surj hcard1 hinj1 hmem1 hz1 with ⟨k, rfl⟩
    let r : ℕ := (k.1 + (q + 1) - i₀.1) % (q + 1)
    have hmod : (⟨(i₀.1 + r) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = k := by
      apply Fin.ext
      dsimp only [r]
      rw [Nat.add_mod_mod]
      have : i₀.1 + (k.1 + (q + 1) - i₀.1) = k.1 + (q + 1) := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt k.2]
    simpa [hmod] using hall r
  let r₀ := Nat.find hex_out
  have hr₀_not : f₁ ⟨(i₀.1 + r₀) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ ∉ T₂ :=
    Nat.find_spec hex_out
  have hr₀_pos : 1 ≤ r₀ := by
    by_contra h0
    have hr0 : r₀ = 0 := by omega
    have hmod : (⟨(i₀.1 + r₀) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = i₀ := by
      apply Fin.ext; simp [hr0, Nat.mod_eq_of_lt i₀.2]
    rw [hmod, hi₀] at hr₀_not
    exact hr₀_not hv₀2
  let idx : Fin (q + 1) := ⟨(i₀.1 + (r₀ - 1)) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  have hidx_in2 : f₁ idx ∈ T₂ := by
    by_contra hnot
    exact Nat.find_min hex_out (by omega : r₀ - 1 < r₀) hnot
  let idx1 : Fin (q + 1) := ⟨(idx.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  have hidx1_eq : idx1 = ⟨(i₀.1 + r₀) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ := by
    apply Fin.ext
    dsimp only [idx1, idx]
    rw [Nat.mod_add_mod, show i₀.1 + (r₀ - 1) + 1 = i₀.1 + r₀ by omega]
  have hy1_not2 : f₁ idx1 ∉ T₂ := hidx1_eq.symm ▸ hr₀_not
  have hx_y1 : G.adj (f₁ idx) (f₁ idx1) := hadj1 idx
  have hy1_B2 : f₁ idx1 ∈ outBoundary G T₂ :=
    mem_outBoundary.2 ⟨hy1_not2, f₁ idx, hidx_in2, hx_y1⟩
  -- Every vertex in `T₂` sees `y₁ = f₁ idx1`.
  have hall_T2_y1 : ∀ u ∈ T₂, G.adj u (f₁ idx1) := fun u hu2 => by
    have huO := isLightCycle_common_exits hQ hw hδ_le hL₂ u hu2 hy1_B2
    rcases G.mem_outN.1 huO with ⟨z, hz, hzy⟩
    rw [Finset.mem_singleton] at hz
    exact hz ▸ hzy
  -- Hence `f₁ idx` is the ONLY shared vertex of `T₁` and `T₂`.
  have huniq_shared : ∀ u ∈ T₁, u ∈ T₂ → u = f₁ idx := by
    intro u hu1 hu2
    rcases isDirCycleSet_surj hcard1 hinj1 hmem1 hu1 with ⟨k, rfl⟩
    have hky1 : G.adj (f₁ k) (f₁ idx1) := hall_T2_y1 (f₁ k) hu2
    have hch := isDirCycleSet_chordless hQ hadj1 hky1
    dsimp only [idx1] at hch
    have hmod_eq : (1 + k.1) % (q + 1) = (1 + idx.1) % (q + 1) := by
      simpa [Nat.add_comm] using hch.symm
    have hk_eq : k.1 = idx.1 := nat_add_mod_left_inj k.2 idx.2 hmod_eq
    exact congrArg f₁ (Fin.ext hk_eq)
  -- Take the `T₂`-successor `y₂` of `f₁ idx`.
  rcases isDirCycleSet_surj hcard2 hinj2 hmem2 hidx_in2 with ⟨j₂, hj₂⟩
  let y₂ : V := f₂ ⟨(j₂.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  have hy2_T2 : y₂ ∈ T₂ := hmem2 _
  have hx_y2 : G.adj (f₁ idx) y₂ := hj₂ ▸ hadj2 j₂
  have hy2_ne : y₂ ≠ f₁ idx := fun heq => G.loopless (f₁ idx) (heq ▸ hx_y2)
  have hy2_not1 : y₂ ∉ T₁ := fun hy2_1 => hy2_ne (huniq_shared y₂ hy2_1 hy2_T2)
  have hy2_B1 : y₂ ∈ outBoundary G T₁ :=
    mem_outBoundary.2 ⟨hy2_not1, f₁ idx, hmem1 idx, hx_y2⟩
  have hy1_y2 : G.adj (f₁ idx1) y₂ := by
    have hO := isLightCycle_common_exits hQ hw hδ_le hL₁ (f₁ idx1) (hmem1 idx1) hy2_B1
    rcases G.mem_outN.1 hO with ⟨z, hz, hzy⟩
    rw [Finset.mem_singleton] at hz
    exact hz ▸ hzy
  have hy2_y1 : G.adj y₂ (f₁ idx1) := hall_T2_y1 y₂ hy2_T2
  exact hQ 2 (by omega) hq ⟨f₁ idx1, ⟨y₂, hy1_y2, ⟨f₁ idx1, hy2_y1, rfl⟩⟩⟩

/-- Total light-cycle charge `N(S) = ∑_{T ⊆ S, IsLightCycle T} λ_T`. -/
noncomputable def lightCharge (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) (S : Finset V) : ℝ :=
  ∑ T ∈ S.powerset.filter (fun T => IsLightCycle G w q δ T), cycleCharge G w δ T

lemma lightCharge_nonneg (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) (S : Finset V) :
    0 ≤ lightCharge G w q δ S :=
  Finset.sum_nonneg fun _ hT => le_of_lt (Finset.mem_filter.1 hT).2.2.2

@[simp]
lemma lightCharge_empty (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) :
    lightCharge G w q δ ∅ = 0 := by
  unfold lightCharge
  have hfilt : (∅ : Finset V).powerset.filter (fun T => IsLightCycle G w q δ T) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro T hT
    rcases Finset.mem_filter.1 hT with ⟨hsub, hL⟩
    rw [Finset.mem_powerset, Finset.subset_empty] at hsub
    subst hsub
    have hcard := hL.1.2.1
    simp at hcard
  rw [hfilt, Finset.sum_empty]

lemma lightCharge_mono (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) {S₁ S₂ : Finset V}
    (h : S₁ ⊆ S₂) :
    lightCharge G w q δ S₁ ≤ lightCharge G w q δ S₂ := by
  unfold lightCharge
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ hT _ =>
    le_of_lt (Finset.mem_filter.1 hT).2.2.2
  intro T hT
  rcases Finset.mem_filter.1 hT with ⟨hsub, hL⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Subset.trans (Finset.mem_powerset.1 hsub) h), hL⟩

lemma lightCharge_eq_zero_of_no_lightCycle (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ)
    (hno : ∀ T : Finset V, ¬ IsLightCycle G w q δ T) (S : Finset V) :
    lightCharge G w q δ S = 0 := by
  unfold lightCharge
  refine Finset.sum_eq_zero fun T hT => absurd (Finset.mem_filter.1 hT).2 (hno T)

lemma lightCharge_restrictOut (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ)
    {X S : Finset V} (hSX : S ⊆ X) :
    lightCharge (restrictOut G X) w q δ S = lightCharge G w q δ S := by
  have hT_eq : ∀ T : Finset V, T ⊆ S →
      (outBoundary (restrictOut G X) T = outBoundary G T) ∧
      (cycleCharge (restrictOut G X) w δ T = cycleCharge G w δ T) ∧
      (IsLightCycle (restrictOut G X) w q δ T ↔ IsLightCycle G w q δ T) := by
    intro T hTS
    have hTX : T ⊆ X := Subset.trans hTS hSX
    have hB : outBoundary (restrictOut G X) T = outBoundary G T := by
      ext y
      simp only [mem_outBoundary, restrictOut]
      constructor
      · rintro ⟨hyT, x, hxT, _, hxy⟩
        exact ⟨hyT, x, hxT, hxy⟩
      · rintro ⟨hyT, x, hxT, hxy⟩
        exact ⟨hyT, x, hxT, hTX hxT, hxy⟩
    have hch : cycleCharge (restrictOut G X) w δ T = cycleCharge G w δ T := by
      unfold cycleCharge; rw [hB]
    have hdeg_iff : (∀ x ∈ T, δ ≤ wOutDeg (restrictOut G X) w x) ↔ ∀ x ∈ T, δ ≤ wOutDeg G w x := by
      constructor <;> intro h x hx
      · rw [← restrictOut_wOutDeg_of_mem G X w (hTX hx)]; exact h x hx
      · rw [restrictOut_wOutDeg_of_mem G X w (hTX hx)]; exact h x hx
    have hcyc_iff : IsDirCycleSet (restrictOut G X) (q + 1) T ↔ IsDirCycleSet G (q + 1) T := by
      unfold IsDirCycleSet
      refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
      constructor <;> rintro ⟨f, hinj, hmem, hadj⟩ <;> refine ⟨f, hinj, hmem, fun i => ?_⟩
      · exact (hadj i).2
      · exact ⟨hTX (hmem i), hadj i⟩
    refine ⟨hB, hch, ?_⟩
    unfold IsLightCycle
    rw [hcyc_iff, hdeg_iff, hch]
  unfold lightCharge
  have hfilt :
      S.powerset.filter (fun T => IsLightCycle (restrictOut G X) w q δ T) =
        S.powerset.filter (fun T => IsLightCycle G w q δ T) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor <;> rintro ⟨hTS, hL⟩
    · exact ⟨hTS, (hT_eq T hTS).2.2.1 hL⟩
    · exact ⟨hTS, (hT_eq T hTS).2.2.2 hL⟩
  rw [hfilt]
  refine Finset.sum_congr rfl fun T hT => ?_
  exact (hT_eq T (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1)).2.1

/-- **Transfer Monotonicity of Light-Cycle Charge (`N_new(S) ≤ N_old(S)`):**
For any `q`-free transfer `u ↦ z` with `u ∉ S` and `∀ x ∈ S, δ ≤ wOutDeg G w x`,
`lightCharge (transferGraph G u z) (transferWeight w u z) q δ S ≤ lightCharge G w q δ S`. -/
theorem lightCharge_transfer_le {G : Digraph V} {w : V → ℝ} {q : ℕ} {δ : ℝ} {u z : V}
    (hq : 1 ≤ q) (hQ' : QFree (transferGraph G u z) q)
    (hw : ∀ v, (1 : ℝ) ≤ w v) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (huz : u ≠ z) (hzu : ¬ G.adj z u)
    {S : Finset V} (huS : u ∉ S) (hdegS : ∀ x ∈ S, δ ≤ wOutDeg G w x) :
    lightCharge (transferGraph G u z) (transferWeight w u z) q δ S ≤
      lightCharge G w q δ S := by
  let G' := transferGraph G u z
  let w' := transferWeight w u z
  have hw' : ∀ v, (1 : ℝ) ≤ w' v := one_le_transferWeight hw u z
  have hlift : ∀ T ∈ S.powerset.filter (fun T => IsLightCycle G' w' q δ T),
      IsLightCycle G w q δ T ∧ cycleCharge G' w' δ T = cycleCharge G w δ T := by
    intro T hT
    rcases Finset.mem_filter.1 hT with ⟨hTS_pow, hL'⟩
    have hTS : T ⊆ S := Finset.mem_powerset.1 hTS_pow
    have huT : u ∉ T := fun h => huS (hTS h)
    have hzT : z ∉ T := by
      intro hz
      have hlt2 := isLightCycle_mem_weight_lt_two hq hQ' hw' hδ_le hL' z hz
      have hge2 : (2 : ℝ) ≤ w' z := by
        simp only [w', transferWeight, ↓reduceIte]
        linarith [hw z, hw u]
      linarith
    have hwT_eq : wSet w' T = wSet w T := by
      unfold wSet
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxz : x ≠ z := fun heq => hzT (heq ▸ hx)
      have hxu : x ≠ u := fun heq => huT (heq ▸ hx)
      simp [w', transferWeight, hxz, hxu]
    have hcyc_old : IsDirCycleSet G (q + 1) T := by
      rcases hL'.1 with ⟨h1, hcard, f, hinj, hmem, hadj⟩
      refine ⟨h1, hcard, f, hinj, hmem, fun i => ?_⟩
      have h := hadj i
      have hne_z : f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ ≠ z :=
        fun heq => hzT (heq ▸ hmem _)
      rcases h with ⟨_, _, hold | ⟨heq, _, _⟩⟩
      · exact hold
      · exact absurd heq hne_z
    have hdeg_old : ∀ x ∈ T, δ ≤ wOutDeg G w x := fun x hx => hdegS x (hTS hx)
    have hB_eq : wSet w' (outBoundary G' T) = wSet w (outBoundary G T) := by
      by_cases hzB' : z ∈ outBoundary G' T
      · have hall_both : ∀ x ∈ T, G.adj x u ∧ G.adj x z := by
          intro x hx
          have hxu : x ≠ u := fun heq => huT (heq ▸ hx)
          have hxO' := isLightCycle_common_exits hQ' hw' hδ_le hL' x hx hzB'
          have hxz' : G'.adj x z := by
            rcases G'.mem_outN.1 hxO' with ⟨v, hv, hvz⟩
            rw [Finset.mem_singleton] at hv
            exact hv ▸ hvz
          have hor : G.adj x z ∨ G.adj x u := by
            simpa using (transferGraph_adj_iff_of_ne hzu hxu huz.symm).1 hxz'
          by_contra hnot_both
          have hcases := wOutDeg_transfer_cases G w huz hzu hxu
          have hslack := isLightCycle_strict_slack hQ' hw' hδ_le hL' x hx
          have hd_old := hdeg_old x hx
          rcases hor with hxz_old | hxu_old
          · have hnu : ¬ G.adj x u := fun hu_o => hnot_both ⟨hu_o, hxz_old⟩
            simp [hnu, hxz_old] at hcases
            linarith [hw u]
          · have hnz : ¬ G.adj x z := fun hz_o => hnot_both ⟨hxu_old, hz_o⟩
            simp [hxu_old, hnz] at hcases
            linarith [hw z]
        have hTne : T.Nonempty := Finset.card_pos.1 (by rw [hL'.1.2.1]; omega)
        rcases hTne with ⟨x₀, hx₀⟩
        have huB_old : u ∈ outBoundary G T :=
          mem_outBoundary.2 ⟨huT, x₀, hx₀, (hall_both x₀ hx₀).1⟩
        have hzB_old : z ∈ outBoundary G T :=
          mem_outBoundary.2 ⟨hzT, x₀, hx₀, (hall_both x₀ hx₀).2⟩
        have hset_eq : outBoundary G' T = (outBoundary G T).erase u := by
          ext y
          rw [Finset.mem_erase, mem_outBoundary, mem_outBoundary]
          by_cases hyu : y = u
          · subst hyu
            simp only [ne_eq, not_true_eq_false, false_and, iff_false, not_and, not_exists]
            intro _ x _ hxu'
            exact transferGraph_no_in hxu'
          · by_cases hyz : y = z
            · subst hyz
              constructor
              · intro _
                exact ⟨huz.symm, hzT, x₀, hx₀, (hall_both x₀ hx₀).2⟩
              · intro _
                exact ⟨hzT, x₀, hx₀, (transferGraph_adj_iff_of_ne hzu
                  (fun heq => huT (heq ▸ hx₀)) huz.symm).2 (Or.inl (hall_both x₀ hx₀).2)⟩
            · constructor
              · rintro ⟨hyT, x, hx, hxy'⟩
                have hxu : x ≠ u := fun heq => huT (heq ▸ hx)
                have hxy : G.adj x y := by
                  rcases (transferGraph_adj_iff_of_ne hzu hxu hyu).1 hxy' with h | ⟨heq, _⟩
                  · exact h
                  · exact absurd heq hyz
                exact ⟨hyu, hyT, x, hx, hxy⟩
              · rintro ⟨_, hyT, x, hx, hxy⟩
                have hxu : x ≠ u := fun heq => huT (heq ▸ hx)
                exact ⟨hyT, x, hx, (transferGraph_adj_iff_of_ne hzu hxu hyu).2 (Or.inl hxy)⟩
        rw [hset_eq]
        exact wSet_transfer_erase_eq w huB_old hzB_old huz
      · have hno_uz : ∀ x ∈ T, ¬ G.adj x z ∧ ¬ G.adj x u := by
          intro x hx
          have hxu : x ≠ u := fun heq => huT (heq ▸ hx)
          constructor <;> intro h <;> apply hzB' <;> refine mem_outBoundary.2 ⟨hzT, x, hx, ?_⟩
          · exact (transferGraph_adj_iff_of_ne hzu hxu huz.symm).2 (Or.inl h)
          · exact (transferGraph_adj_iff_of_ne hzu hxu huz.symm).2 (Or.inr ⟨rfl, h⟩)
        have hset_eq : outBoundary G' T = outBoundary G T := by
          ext y
          rw [mem_outBoundary, mem_outBoundary]
          by_cases hyu : y = u
          · subst hyu
            constructor
            · rintro ⟨_, x, _, h⟩; exact absurd h transferGraph_no_in
            · rintro ⟨_, x, hx, h⟩; exact absurd h (hno_uz x hx).2
          · by_cases hyz : y = z
            · subst hyz
              constructor
              · intro h; exact absurd (mem_outBoundary.2 h) hzB'
              · rintro ⟨_, x, hx, h⟩; exact absurd h (hno_uz x hx).1
            · constructor
              · rintro ⟨hyT, x, hx, hxy'⟩
                have hxu : x ≠ u := fun heq => huT (heq ▸ hx)
                have hxy : G.adj x y := by
                  rcases (transferGraph_adj_iff_of_ne hzu hxu hyu).1 hxy' with h | ⟨heq, _⟩
                  · exact h
                  · exact absurd heq hyz
                exact ⟨hyT, x, hx, hxy⟩
              · rintro ⟨hyT, x, hx, hxy⟩
                have hxu : x ≠ u := fun heq => huT (heq ▸ hx)
                exact ⟨hyT, x, hx, (transferGraph_adj_iff_of_ne hzu hxu hyu).2 (Or.inl hxy)⟩
        rw [hset_eq]
        unfold wSet
        refine Finset.sum_congr rfl fun y hyB => ?_
        have hyu : y ≠ u := fun heq => by
          rcases (mem_outBoundary.1 (heq ▸ hyB)).2 with ⟨x, hx, hxu⟩
          exact (hno_uz x hx).2 hxu
        have hyz : y ≠ z := fun heq => by
          rcases (mem_outBoundary.1 (heq ▸ hyB)).2 with ⟨x, hx, hxz⟩
          exact (hno_uz x hx).1 hxz
        simp [w', transferWeight, hyz, hyu]
    have hch_eq : cycleCharge G' w' δ T = cycleCharge G w δ T := by
      unfold cycleCharge
      rw [hwT_eq, hB_eq]
    have hpos_old : 0 < cycleCharge G w δ T := hch_eq ▸ hL'.2.2
    exact ⟨⟨hcyc_old, hdeg_old, hpos_old⟩, hch_eq⟩
  unfold lightCharge
  calc
    ∑ T ∈ S.powerset.filter (fun T => IsLightCycle G' w' q δ T), cycleCharge G' w' δ T
        = ∑ T ∈ S.powerset.filter (fun T => IsLightCycle G' w' q δ T), cycleCharge G w δ T :=
          Finset.sum_congr rfl fun T hT => (hlift T hT).2
    _ ≤ ∑ T ∈ S.powerset.filter (fun T => IsLightCycle G w q δ T), cycleCharge G w δ T := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ hT _ =>
            le_of_lt (Finset.mem_filter.1 hT).2.2.2
          intro T hT
          exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hT).1, (hlift T hT).1⟩

end LightCycles

/-! ## Section 2: Master Local Backward-Separator Theorem with Light-Cycle Charge (`δ ≤ q + 1`) -/

section SubdiagonalLocal

variable {V : Type*} [Fintype V]

/-- **Master Local Backward-Separator Theorem with Light-Cycle Charge (`0 < δ ≤ q + 1`, ALL `q ≥ 2`):**
For every `q ≥ 2`, real `0 < δ ≤ q + 1`, radius `1 ≤ j ≤ q` with `j = 1 ∨ δ ≤ 2 * (q - j + 2)`,
`QFree G q` digraph `G`, real weights `w v ≥ 1` (unbounded `w_max`), seed set `R`, demand
`0 < s ≤ min δ (wSet w R)`, and degree floor `δ ≤ wOutDeg G w u` on `seedBall G R (j - 1)`:
`((j - 1 : ℕ) : ℝ) * δ + min s (2 * (q - j + 1)) ≤ wSet w (seedBall G R j) + lightCharge G w q δ (seedBall G R (j - 1))`. -/
theorem realWeighted_local_seedBall_subdiagonal_allQ
    {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (j : ℕ) (hj1 : 1 ≤ j) (hjq : j ≤ q) (h2 : j = 1 ∨ δ ≤ 2 * ((q - j + 2 : ℕ) : ℝ)) :
    ∀ (G : Digraph V), QFree G q →
      ∀ (w : V → ℝ), (∀ v, (1 : ℝ) ≤ w v) →
      ∀ (R : Finset V) (s : ℝ), 0 < s → s ≤ δ → s ≤ wSet w R →
      (∀ u ∈ seedBall G R (j - 1), δ ≤ wOutDeg G w u) →
      ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤
        wSet w (seedBall G R j) + lightCharge G w q δ (seedBall G R (j - 1)) := by
  induction j with
  | zero => omega
  | succ j' ih_j =>
    cases j' with
    | zero =>
      intro G _ w _ R s _ _ hsR _
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, seedBall_one, seedBall_zero,
        lightCharge_empty, add_zero]
      exact le_trans (min_le_left _ _) hsR
    | succ j'' =>
      let j : ℕ := j'' + 2
      have hj2 : 2 ≤ j := by omega
      have hj_pos : 1 ≤ j - 1 := by omega
      have hδ_prev : δ ≤ 2 * ((q - j + 2 : ℕ) : ℝ) := by
        rcases h2 with h | h
        · omega
        · exact h
      have ih_prev :
          ∀ (G : Digraph V), QFree G q →
            ∀ (w : V → ℝ), (∀ v, (1 : ℝ) ≤ w v) →
            ∀ (R : Finset V) (s : ℝ), 0 < s → s ≤ δ → s ≤ wSet w R →
            (∀ u ∈ seedBall G R (j - 2), δ ≤ wOutDeg G w u) →
            ((j - 2 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 2 : ℕ) : ℝ)) ≤
              wSet w (seedBall G R (j - 1)) + lightCharge G w q δ (seedBall G R (j - 2)) := by
        have h2_prev : j'' + 1 = 1 ∨ δ ≤ 2 * ((q - (j'' + 1) + 2 : ℕ) : ℝ) := by
          right
          have hle : q - j + 2 ≤ q - (j'' + 1) + 2 := by omega
          have hcast : ((q - j + 2 : ℕ) : ℝ) ≤ ((q - (j'' + 1) + 2 : ℕ) : ℝ) := by exact_mod_cast hle
          linarith
        have hstep := ih_j (by omega) (by omega) h2_prev
        intro G hQ w hw R s hs_pos hs_δ hs_R hdeg
        simpa [j, show q - (j'' + 1) + 1 = q - j + 2 by omega] using
          hstep G hQ w hw R s hs_pos hs_δ hs_R (by simpa [j] using hdeg)
      suffices hstrong : ∀ m : ℕ,
          ∀ (G : Digraph V), QFree G q →
            ∀ (w : V → ℝ), (∀ v, (1 : ℝ) ≤ w v) →
            ∀ (R : Finset V) (s : ℝ), 0 < s → s ≤ δ → s ≤ wSet w R →
            (∀ u ∈ seedBall G R (j - 1), δ ≤ wOutDeg G w u) →
            (seedBall G R (j - 1)).card = m →
            ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤
              wSet w (seedBall G R j) + lightCharge G w q δ (seedBall G R (j - 1)) by
        intro G hQ w hw R s hs_pos hs_δ hs_R hdeg
        exact hstrong (seedBall G R (j - 1)).card G hQ w hw R s hs_pos hs_δ hs_R hdeg rfl
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih_m =>
        intro G₀ hQ₀ w hw R₀ s hs_pos hs_δ hs_R₀ hdeg₀ hcard₀
        by_contra hfail
        push Not at hfail
        -- Step 1: Trim `R₀` to an inclusion-minimal subset `R ⊆ R₀` with `s ≤ wSet w R`.
        let cand : Finset (Finset V) := R₀.powerset.filter (fun R' => s ≤ wSet w R')
        have hcand_ne : cand.Nonempty := ⟨R₀, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Subset.rfl, hs_R₀⟩⟩
        rcases Finset.exists_min_image cand Finset.card hcand_ne with ⟨R, hRcand, hRmin⟩
        have hRsub : R ⊆ R₀ := Finset.mem_powerset.1 (Finset.mem_filter.1 hRcand).1
        have hs_R : s ≤ wSet w R := (Finset.mem_filter.1 hRcand).2
        have hXsub : seedBall G₀ R (j - 1) ⊆ seedBall G₀ R₀ (j - 1) :=
          seedBall_mono_seed G₀ hRsub (j - 1)
        have hYsub : seedBall G₀ R j ⊆ seedBall G₀ R₀ j :=
          seedBall_mono_seed G₀ hRsub j
        have hdegR : ∀ u ∈ seedBall G₀ R (j - 1), δ ≤ wOutDeg G₀ w u :=
          fun u hu => hdeg₀ u (hXsub hu)
        have hY_le : wSet w (seedBall G₀ R j) ≤ wSet w (seedBall G₀ R₀ j) :=
          DegeneratePeeling.wSet_mono hYsub fun v _ => le_trans zero_le_one (hw v)
        have hN_le : lightCharge G₀ w q δ (seedBall G₀ R (j - 1)) ≤
            lightCharge G₀ w q δ (seedBall G₀ R₀ (j - 1)) :=
          lightCharge_mono G₀ w q δ hXsub
        have hfailR : wSet w (seedBall G₀ R j) + lightCharge G₀ w q δ (seedBall G₀ R (j - 1)) <
            ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) := by linarith
        have hXcard_le : (seedBall G₀ R (j - 1)).card ≤ m := hcard₀ ▸ Finset.card_le_card hXsub
        have hXcard_eq : (seedBall G₀ R (j - 1)).card = m := by
          rcases Nat.eq_or_lt_of_le hXcard_le with heq | hlt
          · exact heq
          · exact absurd (ih_m _ hlt G₀ hQ₀ w hw R s hs_pos hs_δ hs_R hdegR rfl) (not_le_of_gt hfailR)
        have hR_ne : R.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          rw [hemp] at hs_R
          simp only [wSet, Finset.sum_empty] at hs_R
          linarith
        have hR_card_le : R.card ≤ q + 1 := by
          by_contra hgt
          rcases hR_ne with ⟨x, hxR⟩
          have herase_card : q + 1 ≤ (R.erase x).card := by
            rw [Finset.card_erase_of_mem hxR]; omega
          have herase_w : s ≤ wSet w (R.erase x) := by
            have h1 : ((R.erase x).card : ℝ) ≤ wSet w (R.erase x) :=
              card_le_wSet_of_one_le fun v _ => hw v
            have h2 : ((q + 1 : ℕ) : ℝ) ≤ ((R.erase x).card : ℝ) := by exact_mod_cast herase_card
            linarith
          have herase_cand : R.erase x ∈ cand :=
            Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Subset.trans (Finset.erase_subset _ _) hRsub), herase_w⟩
          have hle := hRmin (R.erase x) herase_cand
          rw [Finset.card_erase_of_mem hxR] at hle
          omega
        -- Step 2: Row restriction `G := restrictOut G₀ X`.
        let X : Finset V := seedBall G₀ R (j - 1)
        let Y : Finset V := seedBall G₀ R j
        let G : Digraph V := restrictOut G₀ X
        have hQ : QFree G q := qFree_restrictOut hQ₀ X
        have hseed_eq : ∀ r : ℕ, r ≤ j → seedBall G R r = seedBall G₀ R r := fun r hr =>
          seedBall_restrictOut_eq G₀ R X Subset.rfl r (by omega)
        have hX_eq : seedBall G R (j - 1) = X := hseed_eq (j - 1) (by omega)
        have hY_eq : seedBall G R j = Y := hseed_eq j le_rfl
        have hRX : R ⊆ X := subset_seedBall_of_pos G₀ R hj_pos
        have hXY : X ⊆ Y := seedBall_mono_radius G₀ R (by omega)
        have hdeg : ∀ u ∈ X, δ ≤ wOutDeg G w u := fun u hu => by
          rw [restrictOut_wOutDeg_of_mem G₀ X w hu]
          exact hdegR u hu
        have hno_out : ∀ u v : V, G.adj u v → u ∈ X := fun _ _ h => h.1
        have hfailG : wSet w Y + lightCharge G w q δ X <
            ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) := by
          rwa [lightCharge_restrictOut G₀ w q δ Subset.rfl]
        -- Reusable outer IH at any root `c ∈ R`.
        have hroot_ball : ∀ c ∈ R,
            ((j - 1 : ℕ) : ℝ) * δ ≤
              wSet w (puncturedOutBall G c (j - 1)) + lightCharge G w q δ X := by
          intro c hcR
          have hcX : c ∈ X := hRX hcR
          have hsub_prev : seedBall G (G.outN {c}) (j - 2) ⊆ X := by
            rw [← hX_eq]
            simpa [show j - 2 + 1 = j - 1 by omega] using seedBall_outN_pt_subset G hcR (j - 2)
          have hdeg_c : ∀ u ∈ seedBall G (G.outN {c}) (j - 2), δ ≤ wOutDeg G w u :=
            fun u hu => hdeg u (hsub_prev hu)
          have hih := ih_prev G hQ w hw (G.outN {c}) δ hδ_pos le_rfl (hdeg c hcX) hdeg_c
          rw [seedBall_outN_eq_puncturedOutBall hQ c (by omega), min_eq_left hδ_prev] at hih
          have hN_sub := lightCharge_mono G w q δ hsub_prev
          have hj_cast : ((j - 1 : ℕ) : ℝ) = ((j - 2 : ℕ) : ℝ) + 1 := by
            have : j - 1 = (j - 2) + 1 := by omega
            exact_mod_cast this
          rw [hj_cast, add_mul, one_mul]
          linarith
        -- Step 3: `2 ≤ R.card`.
        have hR_card_ge2 : 2 ≤ R.card := by
          by_contra hlt
          have hR1 : R.card = 1 := by
            have := Finset.card_pos.2 hR_ne
            omega
          rcases Finset.card_eq_one.1 hR1 with ⟨c, hReq⟩
          have hcR : c ∈ R := hReq ▸ Finset.mem_singleton_self c
          have hwc : s ≤ w c := by
            rw [hReq] at hs_R
            simpa [wSet] using hs_R
          have hH_sub : puncturedOutBall G c (j - 1) ⊆ Y := by
            rw [← hY_eq, ← seedBall_outN_eq_puncturedOutBall hQ c (by omega)]
            simpa [show j - 1 + 1 = j by omega] using seedBall_outN_pt_subset G hcR (j - 1)
          have hdisj : Disjoint ({c} : Finset V) (puncturedOutBall G c (j - 1)) := by
            rw [Finset.disjoint_singleton_left]
            exact notMem_puncturedOutBall_self G c (j - 1)
          have hunion_sub : {c} ∪ puncturedOutBall G c (j - 1) ⊆ Y :=
            Finset.union_subset (Finset.singleton_subset_iff.2 (hXY (hRX hcR))) hH_sub
          have hsum_le : w c + wSet w (puncturedOutBall G c (j - 1)) ≤ wSet w Y := by
            have h1 := DegeneratePeeling.wSet_mono hunion_sub (fun v _ => le_trans zero_le_one (hw v))
            unfold wSet at h1 ⊢
            rw [Finset.sum_union hdisj, Finset.sum_singleton] at h1
            exact h1
          have hball := hroot_ball c hcR
          have hmin : min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤ s := min_le_left _ _
          linarith
        -- Step 4: Every `v ∈ X` has a parent in `X`.
        have hpred : ∀ v ∈ X, ∃ p ∈ X, G.adj p v := by
          intro v hvX
          by_cases hvR : v ∈ R
          · by_contra hno_p
            push Not at hno_p
            have hno_in : ∀ a : V, ¬ G.adj a v := fun a hav => hno_p a (hno_out a v hav) hav
            have hne_other : (R.erase v).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hvR]; omega
            rcases hne_other with ⟨z, hz_er⟩
            have hzv : z ≠ v := (Finset.mem_erase.1 hz_er).1
            have hzR : z ∈ R := (Finset.mem_erase.1 hz_er).2
            let G' := transferGraph G v z
            let w' := transferWeight w v z
            let R' := R.erase v
            have hsubG' : Subdigraph G' G :=
              transferGraph_subdigraph_of_parents fun a hav => absurd hav (hno_in a)
            have hQ' : QFree G' q := qFree_mono hsubG' hQ
            have hw' : ∀ x, (1 : ℝ) ≤ w' x := one_le_transferWeight hw v z
            have hs_R' : s ≤ wSet w' R' := by
              rwa [wSet_transfer_erase_eq w hvR hzR hzv.symm]
            have hX'_sub : seedBall G' R' (j - 1) ⊆ X.erase v := by
              intro x hx
              have hxX : x ∈ X := hX_eq ▸ seedBall_mono_graph hsubG' R (j - 1)
                (seedBall_mono_seed G' (Finset.erase_subset v R) (j - 1) hx)
              have hxv : x ≠ v := fun heq =>
                notMem_seedBall_transfer G (Finset.notMem_erase v R) (j - 1) (heq ▸ hx)
              exact Finset.mem_erase.2 ⟨hxv, hxX⟩
            have hY'_sub : seedBall G' R' j ⊆ Y.erase v := by
              intro x hx
              have hxY : x ∈ Y := hY_eq ▸ seedBall_mono_graph hsubG' R j
                (seedBall_mono_seed G' (Finset.erase_subset v R) j hx)
              have hxv : x ≠ v := fun heq =>
                notMem_seedBall_transfer G (Finset.notMem_erase v R) j (heq ▸ hx)
              exact Finset.mem_erase.2 ⟨hxv, hxY⟩
            have hdeg' : ∀ x ∈ seedBall G' R' (j - 1), δ ≤ wOutDeg G' w' x := by
              intro x hx
              have hx_er := hX'_sub hx
              exact le_trans (hdeg x (Finset.mem_erase.1 hx_er).2)
                (wOutDeg_le_transfer G (fun y => le_trans zero_le_one (hw y))
                  hzv.symm (hno_in z) (Finset.mem_erase.1 hx_er).1)
            have hcard_lt : (seedBall G' R' (j - 1)).card < m := by
              rw [← hXcard_eq]
              exact lt_of_le_of_lt (Finset.card_le_card hX'_sub) (Finset.card_erase_lt_of_mem hvX)
            have hIH := ih_m _ hcard_lt G' hQ' w' hw' R' s hs_pos hs_δ hs_R' hdeg' rfl
            have hY'_le : wSet w' (seedBall G' R' j) ≤ wSet w Y := by
              calc
                wSet w' (seedBall G' R' j) ≤ wSet w' (Y.erase v) :=
                  DegeneratePeeling.wSet_mono hY'_sub fun y _ => le_trans zero_le_one (hw' y)
                _ = wSet w Y := wSet_transfer_erase_eq w (hXY hvX) (hXY (hRX hzR)) hzv.symm
            have hN'_le : lightCharge G' w' q δ (seedBall G' R' (j - 1)) ≤ lightCharge G w q δ X := by
              calc
                lightCharge G' w' q δ (seedBall G' R' (j - 1))
                    ≤ lightCharge G' w' q δ (X.erase v) := lightCharge_mono G' w' q δ hX'_sub
                _ ≤ lightCharge G w q δ (X.erase v) :=
                    lightCharge_transfer_le (by omega) hQ' hw hδ_le hzv.symm (hno_in z)
                      (Finset.notMem_erase v X) (fun x hx => hdeg x (Finset.mem_erase.1 hx).2)
                _ ≤ lightCharge G w q δ X := lightCharge_mono G w q δ (Finset.erase_subset v X)
            linarith
          · rcases exists_parent_in_seedBall_of_notMem (hX_eq.symm ▸ hvX) hvR with ⟨p, hp, hpv⟩
            exact ⟨p, hX_eq ▸ hp, hpv⟩
        -- Step 5: No nonseed `v ∈ X \ R` of weight `< δ` has a unique parent in `X`.
        have hno_uniq : ∀ v ∈ X, v ∉ R → w v < δ →
            ∀ p ∈ X, (∀ a ∈ X, G.adj a v → a = p) → False := by
          intro v hvX hvR hwv p hpX huniq
          have hdeg_p : δ ≤ wSet w (G.outN {p}) := hdeg p hpX
          have hex_z : ∃ z ∈ G.outN {p}, z ≠ v := by
            by_contra hall
            push Not at hall
            have hsub_v : G.outN {p} ⊆ {v} := fun z hz => Finset.mem_singleton.2 (hall z hz)
            have hle : wSet w (G.outN {p}) ≤ w v := by
              have h1 := DegeneratePeeling.wSet_mono hsub_v (fun y _ => le_trans zero_le_one (hw y))
              simpa [wSet] using h1
            linarith
          rcases hex_z with ⟨z, hzO, hzv⟩
          have hpz : G.adj p z := by
            rcases G.mem_outN.1 hzO with ⟨x, hx, hxz⟩
            rw [Finset.mem_singleton] at hx
            exact hx ▸ hxz
          have hzY : z ∈ Y := by
            rw [← hY_eq]
            exact outN_subset_seedBall_succ G R hj_pos (hX_eq.symm ▸ hpX) hzO
          have hzv_nadj : ¬ G.adj z v := fun h => by
            have hzp : z = p := huniq z (hno_out z v h) h
            exact G.loopless p (hzp ▸ hpz)
          let G' := transferGraph G v z
          let w' := transferWeight w v z
          have hsubG' : Subdigraph G' G :=
            transferGraph_subdigraph_of_parents fun a hav => by
              have hap : a = p := huniq a (hno_out a v hav) hav
              exact hap ▸ hpz
          have hQ' : QFree G' q := qFree_mono hsubG' hQ
          have hw' : ∀ x, (1 : ℝ) ≤ w' x := one_le_transferWeight hw v z
          have hs_R' : s ≤ wSet w' R := by
            refine le_trans hs_R (Finset.sum_le_sum fun x hxR => ?_)
            exact transferWeight_ge_of_ne (fun y => le_trans zero_le_one (hw y))
              (fun heq => hvR (heq ▸ hxR))
          have hX'_sub : seedBall G' R (j - 1) ⊆ X.erase v := by
            intro x hx
            have hxX : x ∈ X := hX_eq ▸ seedBall_mono_graph hsubG' R (j - 1) hx
            have hxv : x ≠ v := fun heq => notMem_seedBall_transfer G hvR (j - 1) (heq ▸ hx)
            exact Finset.mem_erase.2 ⟨hxv, hxX⟩
          have hY'_sub : seedBall G' R j ⊆ Y.erase v := by
            intro x hx
            have hxY : x ∈ Y := hY_eq ▸ seedBall_mono_graph hsubG' R j hx
            have hxv : x ≠ v := fun heq => notMem_seedBall_transfer G hvR j (heq ▸ hx)
            exact Finset.mem_erase.2 ⟨hxv, hxY⟩
          have hdeg' : ∀ x ∈ seedBall G' R (j - 1), δ ≤ wOutDeg G' w' x := by
            intro x hx
            have hx_er := hX'_sub hx
            exact le_trans (hdeg x (Finset.mem_erase.1 hx_er).2)
              (wOutDeg_le_transfer G (fun y => le_trans zero_le_one (hw y))
                hzv.symm hzv_nadj (Finset.mem_erase.1 hx_er).1)
          have hcard_lt : (seedBall G' R (j - 1)).card < m := by
            rw [← hXcard_eq]
            exact lt_of_le_of_lt (Finset.card_le_card hX'_sub) (Finset.card_erase_lt_of_mem hvX)
          have hIH := ih_m _ hcard_lt G' hQ' w' hw' R s hs_pos hs_δ hs_R' hdeg' rfl
          have hY'_le : wSet w' (seedBall G' R j) ≤ wSet w Y := by
            calc
              wSet w' (seedBall G' R j) ≤ wSet w' (Y.erase v) :=
                DegeneratePeeling.wSet_mono hY'_sub fun y _ => le_trans zero_le_one (hw' y)
              _ = wSet w Y := wSet_transfer_erase_eq w (hXY hvX) hzY hzv.symm
          have hN'_le : lightCharge G' w' q δ (seedBall G' R (j - 1)) ≤ lightCharge G w q δ X := by
            calc
              lightCharge G' w' q δ (seedBall G' R (j - 1))
                  ≤ lightCharge G' w' q δ (X.erase v) := lightCharge_mono G' w' q δ hX'_sub
              _ ≤ lightCharge G w q δ (X.erase v) :=
                  lightCharge_transfer_le (by omega) hQ' hw hδ_le hzv.symm hzv_nadj
                    (Finset.notMem_erase v X) (fun x hx => hdeg x (Finset.mem_erase.1 hx).2)
              _ ≤ lightCharge G w q δ X := lightCharge_mono G w q δ (Finset.erase_subset v X)
          linarith
        -- Step 6: Extract anchor `c ∈ R` with an outside parent `u₀ ∈ X \ R` and either
        -- `W 1 ∩ R = ∅` (acyclic source case) or `2 ≤ (W 1).card` (cyclic entry case).
        have hanchor : ∃ c ∈ R,
            (∃ u₀ ∈ backLayer G X c 1, u₀ ∉ R) ∧
            ((∀ u ∈ backLayer G X c 1, u ∉ R) ∨ 2 ≤ (backLayer G X c 1).card) := by
          by_cases hsrc : ∃ c ∈ R, ∀ x ∈ R, ¬ G.adj x c
          · rcases hsrc with ⟨c, hcR, hc_src⟩
            have hcX : c ∈ X := hRX hcR
            have hW1_disj : ∀ u ∈ backLayer G X c 1, u ∉ R := by
              intro u huW1 huR
              rcases Finset.mem_sdiff.1 huW1 with ⟨huB1, huB0⟩
              have huB1' : u ∈ backBall G X c 0 ∪ (G.inN (backBall G X c 0) ∩ X) := huB1
              rcases Finset.mem_union.1 huB1' with hu0 | hu_in
              · exact huB0 hu0
              · rcases G.mem_inN.1 (Finset.mem_inter.1 hu_in).1 with ⟨v, hv0, huv⟩
                exact hc_src u huR ((mem_backBall_zero.1 hv0).2 ▸ huv)
            rcases hpred c hcX with ⟨u₀, hu₀X, hu₀c⟩
            have hu₀W1 : u₀ ∈ backLayer G X c 1 := by
              refine Finset.mem_sdiff.2 ⟨mem_backBall_succ_of_adj hu₀X
                (mem_backBall_zero.2 ⟨hcX, rfl⟩) hu₀c, ?_⟩
              intro hu0
              exact G.loopless c ((mem_backBall_zero.1 hu0).2 ▸ hu₀c)
            exact ⟨c, hcR, ⟨u₀, hu₀W1, hW1_disj u₀ hu₀W1⟩, Or.inl hW1_disj⟩
          · push Not at hsrc
            have hRcyc := isDirCycleSet_of_no_source_card_le_succ hQ hR_ne hR_card_le hsrc
            by_cases hentry : ∃ c ∈ R, ∃ u₀ ∈ X, u₀ ∉ R ∧ G.adj u₀ c
            · rcases hentry with ⟨c, hcR, u₀, hu₀X, hu₀R, hu₀c⟩
              have hcX : c ∈ X := hRX hcR
              rcases hsrc c hcR with ⟨p_in, hp_inR, hp_inc⟩
              have hu₀W1 : u₀ ∈ backLayer G X c 1 := by
                refine Finset.mem_sdiff.2 ⟨mem_backBall_succ_of_adj hu₀X
                  (mem_backBall_zero.2 ⟨hcX, rfl⟩) hu₀c, ?_⟩
                intro hu0
                exact G.loopless c ((mem_backBall_zero.1 hu0).2 ▸ hu₀c)
              have hpinW1 : p_in ∈ backLayer G X c 1 := by
                refine Finset.mem_sdiff.2 ⟨mem_backBall_succ_of_adj (hRX hp_inR)
                  (mem_backBall_zero.2 ⟨hcX, rfl⟩) hp_inc, ?_⟩
                intro hp0
                exact G.loopless c ((mem_backBall_zero.1 hp0).2 ▸ hp_inc)
              have hne_pu : p_in ≠ u₀ := fun heq => hu₀R (heq ▸ hp_inR)
              have hcard2 : 2 ≤ (backLayer G X c 1).card :=
                Finset.one_lt_card.2 ⟨p_in, hpinW1, u₀, hu₀W1, hne_pu⟩
              exact ⟨c, hcR, ⟨u₀, hu₀W1, hu₀R⟩, Or.inr hcard2⟩
            · -- Cyclic `R` with NO outside entry from `X \ R`: closed by outer IH on `B = O(R) \ R`!
              exfalso
              push Not at hentry
              let B_ext : Finset V := outBoundary G R
              by_cases hBemp : B_ext = ∅
              · -- Every vertex of `R` has all successors inside `R`, hence unique successor of weight `≥ δ`.
                rcases hRcyc.2 with ⟨_, hcardR, f, hinj, hmem, hadj⟩
                have hfw : ∀ i : Fin (q + 1), δ ≤ w (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) := by
                  intro i
                  have hsub := isDirCycleSet_outN_subset hQ hcardR hinj hmem hadj i
                  change G.outN {f i} ⊆ insert _ B_ext at hsub
                  rw [hBemp] at hsub
                  have hsub' : G.outN {f i} ⊆ {f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩} := by
                    simpa using hsub
                  have hle : wOutDeg G w (f i) ≤ w (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) := by
                    have h1 := DegeneratePeeling.wSet_mono hsub' (fun v _ => le_trans zero_le_one (hw v))
                    simpa [wOutDeg, wSet] using h1
                  linarith [hdeg (f i) (hRX (hmem i))]
                have hR_ge : ((q + 1 : ℕ) : ℝ) * δ ≤ wSet w R := by
                  have hsum : ∑ i : Fin (q + 1), δ ≤
                      ∑ i : Fin (q + 1), w (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) :=
                    Finset.sum_le_sum fun i _ => hfw i
                  have hlhs : ∑ _i : Fin (q + 1), δ = ((q + 1 : ℕ) : ℝ) * δ := by
                    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
                  let σ : Fin (q + 1) ≃ Fin (q + 1) :=
                    { toFun := fun i => ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
                      invFun := fun i => ⟨(i.1 + q) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
                      left_inv := fun i => by
                        apply Fin.ext; simp only [Nat.mod_add_mod]
                        rw [show i.1 + 1 + q = i.1 + (q + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
                      right_inv := fun i => by
                        apply Fin.ext; simp only [Nat.mod_add_mod]
                        rw [show i.1 + q + 1 = i.1 + (q + 1) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2] }
                  have hrhs : ∑ i : Fin (q + 1), w (f (σ i)) = wSet w R := by
                    rw [Fintype.sum_equiv σ (fun i => w (f (σ i))) (fun i => w (f i)) (fun _ => rfl)]
                    unfold wSet
                    rw [← isDirCycleSet_image_eq hcardR hinj hmem, Finset.sum_image (fun _ _ _ _ h => hinj h)]
                  change ∑ i : Fin (q + 1), δ ≤ ∑ i : Fin (q + 1), w (f (σ i)) at hsum
                  linarith
                have hRY : wSet w R ≤ wSet w Y :=
                  DegeneratePeeling.wSet_mono (Subset.trans hRX hXY) (fun v _ => le_trans zero_le_one (hw v))
                have hN_nn : 0 ≤ lightCharge G w q δ X := lightCharge_nonneg G w q δ X
                have hj_le_q : ((j - 1 : ℕ) : ℝ) + 1 ≤ ((q + 1 : ℕ) : ℝ) := by
                  have : j - 1 + 1 ≤ q + 1 := by omega
                  exact_mod_cast this
                have hmin : min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤ δ := le_trans (min_le_left _ _) hs_δ
                nlinarith
              · have hBne : B_ext.Nonempty := Finset.nonempty_iff_ne_empty.2 hBemp
                have hB_sub_outR : B_ext ⊆ G.outN R := fun y hy => by
                  rcases (mem_outBoundary.1 hy).2 with ⟨x, hxR, hxy⟩
                  exact G.mem_outN.2 ⟨x, hxR, hxy⟩
                have hJB_sub : ∀ r : ℕ, seedBall G B_ext r ⊆ seedBall G R (r + 1) := fun r =>
                  Subset.trans (seedBall_mono_seed G hB_sub_outR r)
                    (seedBall_outN_subset_seedBall_succ G R r)
                have hJB_disj : ∀ r : ℕ, r ≤ j - 1 → Disjoint R (seedBall G B_ext r) := by
                  intro r
                  induction r with
                  | zero => intro _; simp [seedBall_zero]
                  | succ r' ih =>
                    intro hr
                    cases r' with
                    | zero =>
                      rw [seedBall_one, Finset.disjoint_left]
                      intro x hxR hxB
                      exact (mem_outBoundary.1 hxB).1 hxR
                    | succ r'' =>
                      have hprev := ih (by omega)
                      rw [seedBall_succ_succ, Finset.disjoint_union_right]
                      refine ⟨hprev, Finset.disjoint_left.2 fun y hyR hyO => ?_⟩
                      rcases G.mem_outN.1 hyO with ⟨x, hxJB, hxy⟩
                      have hxX : x ∈ X := by
                        rw [← hX_eq]
                        exact seedBall_mono_radius G R (by omega) (hJB_sub (r'' + 1) hxJB)
                      have hx_notR : x ∉ R := fun hxR => Finset.disjoint_left.1 hprev hxR hxJB
                      exact hentry y hyR x hxX hx_notR hxy
                have hJB_prev_sub_X : seedBall G B_ext (j - 2) ⊆ X := by
                  rw [← hX_eq]
                  simpa [show j - 2 + 1 = j - 1 by omega] using hJB_sub (j - 2)
                have hJB_curr_sub_Y : seedBall G B_ext (j - 1) ⊆ Y := by
                  rw [← hY_eq]
                  simpa [show j - 1 + 1 = j by omega] using hJB_sub (j - 1)
                have hdeg_B : ∀ u ∈ seedBall G B_ext (j - 2), δ ≤ wOutDeg G w u :=
                  fun u hu => hdeg u (hJB_prev_sub_X hu)
                have hwB_pos : 0 < wSet w B_ext := by
                  have h1 : (B_ext.card : ℝ) ≤ wSet w B_ext := card_le_wSet_of_one_le fun v _ => hw v
                  have h2 : (1 : ℝ) ≤ (B_ext.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hBne
                  linarith
                let sB : ℝ := min δ (wSet w B_ext)
                have hsB_pos : 0 < sB := lt_min hδ_pos hwB_pos
                have hsB_δ : sB ≤ δ := min_le_left _ _
                have hsB_B : sB ≤ wSet w B_ext := min_le_right _ _
                have hihB := ih_prev G hQ w hw B_ext sB hsB_pos hsB_δ hsB_B hdeg_B
                rw [min_eq_left (le_trans hsB_δ hδ_prev)] at hihB
                -- Split `Y` into disjoint `R` and `seedBall G B_ext (j - 1)`.
                have hY_split : wSet w R + wSet w (seedBall G B_ext (j - 1)) ≤ wSet w Y := by
                  have h1 := DegeneratePeeling.wSet_mono
                    (Finset.union_subset (Subset.trans hRX hXY) hJB_curr_sub_Y)
                    (fun v _ => le_trans zero_le_one (hw v))
                  unfold wSet at h1 ⊢
                  rw [Finset.sum_union (hJB_disj (j - 1) le_rfl)] at h1
                  exact h1
                -- Split `lightCharge X` into `(2δ - w(R) - w(B_ext))_+` plus `lightCharge (J_{j-2}(B_ext))`.
                have hN_split : max 0 (2 * δ - wSet w R - wSet w B_ext) +
                    lightCharge G w q δ (seedBall G B_ext (j - 2)) ≤ lightCharge G w q δ X := by
                  by_cases hch_pos : 0 < 2 * δ - wSet w R - wSet w B_ext
                  · rw [max_eq_right (le_of_lt hch_pos)]
                    have hLR : IsLightCycle G w q δ R :=
                      ⟨hRcyc.2, fun x hx => hdeg x (hRX hx), hch_pos⟩
                    have hR_not_in : R ∉ (seedBall G B_ext (j - 2)).powerset.filter
                        (fun T => IsLightCycle G w q δ T) := by
                      intro hmem
                      have hsub : R ⊆ seedBall G B_ext (j - 2) :=
                        Finset.mem_powerset.1 (Finset.mem_filter.1 hmem).1
                      rcases hR_ne with ⟨x, hxR⟩
                      exact Finset.disjoint_left.1 (hJB_disj (j - 2) (by omega)) hxR (hsub hxR)
                    have hins_sub :
                        insert R ((seedBall G B_ext (j - 2)).powerset.filter
                          (fun T => IsLightCycle G w q δ T)) ⊆
                          X.powerset.filter (fun T => IsLightCycle G w q δ T) := by
                      intro T hT
                      rcases Finset.mem_insert.1 hT with rfl | hT'
                      · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hRX, hLR⟩
                      · rcases Finset.mem_filter.1 hT' with ⟨hsub, hL⟩
                        exact Finset.mem_filter.2
                          ⟨Finset.mem_powerset.2 (Subset.trans (Finset.mem_powerset.1 hsub) hJB_prev_sub_X), hL⟩
                    unfold lightCharge
                    have hle := Finset.sum_le_sum_of_subset_of_nonneg hins_sub
                      fun _ hT _ => le_of_lt (Finset.mem_filter.1 hT).2.2.2
                    rw [Finset.sum_insert hR_not_in] at hle
                    exact hle
                  · push Not at hch_pos
                    rw [max_eq_left hch_pos, zero_add]
                    exact lightCharge_mono G w q δ hJB_prev_sub_X
                -- Scalar identity: `w(R) + min δ (w(B_ext)) + (2δ - w(R) - w(B_ext))_+ ≥ 2δ`.
                have hwR_ge_δ : δ ≤ wSet w R := by
                  have h1 : (R.card : ℝ) ≤ wSet w R := card_le_wSet_of_one_le fun v _ => hw v
                  rw [hRcyc.1] at h1
                  linarith
                have h2δ : 2 * δ ≤ wSet w R + sB + max 0 (2 * δ - wSet w R - wSet w B_ext) := by
                  dsimp only [sB]
                  by_cases hδB : δ ≤ wSet w B_ext
                  · rw [min_eq_left hδB]
                    linarith [le_max_left (0 : ℝ) (2 * δ - wSet w R - wSet w B_ext)]
                  · push Not at hδB
                    rw [min_eq_right (le_of_lt hδB)]
                    linarith [le_max_right (0 : ℝ) (2 * δ - wSet w R - wSet w B_ext)]
                have hj_cast : ((j - 1 : ℕ) : ℝ) = ((j - 2 : ℕ) : ℝ) + 1 := by
                  have : j - 1 = (j - 2) + 1 := by omega
                  exact_mod_cast this
                have hmin : min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤ δ := le_trans (min_le_left _ _) hs_δ
                rw [hj_cast, add_mul, one_mul] at hfailG
                linarith
        -- Step 7: Backward ball `B_γ` (`γ = q - j + 1`) from anchor `c`.
        rcases hanchor with ⟨c, hcR, ⟨u₀, hu₀W1, hu₀R⟩, hbranch⟩
        have hcX : c ∈ X := hRX hcR
        let γ : ℕ := q - j + 1
        have hγ1 : 1 ≤ γ := by omega
        let B : ℕ → Finset V := backBall G X c
        let W : ℕ → Finset V := backLayer G X c
        have hBγ_sub_Y : B γ ⊆ Y := Subset.trans (backBall_subset G X c γ) hXY
        have hH_sub_Y : puncturedOutBall G c (j - 1) ⊆ Y := by
          rw [← hY_eq, ← seedBall_outN_eq_puncturedOutBall hQ c (by omega)]
          simpa [show j - 1 + 1 = j by omega] using seedBall_outN_pt_subset G hcR (j - 1)
        have hdisj_BH : Disjoint (B γ) (puncturedOutBall G c (j - 1)) :=
          disjoint_backBall_puncturedOutBall hQ (by omega)
        have hBH_sum : wSet w (B γ) + wSet w (puncturedOutBall G c (j - 1)) ≤ wSet w Y := by
          have h1 := DegeneratePeeling.wSet_mono (Finset.union_subset hBγ_sub_Y hH_sub_Y)
            (fun v _ => le_trans zero_le_one (hw v))
          unfold wSet at h1 ⊢
          rw [Finset.sum_union hdisj_BH] at h1
          exact h1
        have hBγ_lt : wSet w (B γ) < min s (2 * (γ : ℝ)) := by
          have hball := hroot_ball c hcR
          linarith
        have hBγ_lt_δ : wSet w (B γ) < δ :=
          lt_of_lt_of_le (lt_of_lt_of_le hBγ_lt (min_le_left _ _)) hs_δ
        have hBγ_lt_2γ : wSet w (B γ) < 2 * (γ : ℝ) :=
          lt_of_lt_of_le hBγ_lt (min_le_right _ _)
        -- Strict inequality `w(B_γ) < δ ≤ q + 1` yields `|B_γ| ≤ q`.
        have hBγ_card_le_q : (B γ).card ≤ q := by
          have h1 : ((B γ).card : ℝ) ≤ wSet w (B γ) := card_le_wSet_of_one_le fun v _ => hw v
          have h2 : ((B γ).card : ℝ) < ((q + 1 : ℕ) : ℝ) :=
            lt_of_le_of_lt h1 (lt_of_lt_of_le hBγ_lt_δ hδ_le)
          have h3 : (B γ).card < q + 1 := by exact_mod_cast h2
          omega
        -- Step 8: Every `W h` for `3 ≤ h ≤ γ` has cardinality at least `2` (and `h = 2` in acyclic branch).
        have hWh_ge2_of_ge3 : ∀ h : ℕ, 3 ≤ h → h ≤ γ → 2 ≤ (W h).card := by
          intro h hh3 hhγ
          obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
          have hh'2 : 2 ≤ h' := by omega
          have hBh1_card : (B h').card ≤ q :=
            le_trans (Finset.card_le_card (backBall_mono G X c (by omega))) hBγ_card_le_q
          have hWh_ne : (W (h' + 1)).Nonempty := backLayer_succ_nonempty hQ hcX hpred hBh1_card
          by_contra hlt2
          change ¬ 2 ≤ (W (h' + 1)).card at hlt2
          have hWh1 : (W (h' + 1)).card = 1 := by
            have := Finset.card_pos.2 hWh_ne; omega
          rcases Finset.card_eq_one.1 hWh1 with ⟨p, hWh_eq⟩
          have hpW : p ∈ W (h' + 1) := hWh_eq ▸ Finset.mem_singleton_self p
          have hpX : p ∈ X := backBall_subset G X c (h' + 1) (Finset.mem_sdiff.1 hpW).1
          have hBh1_ne : (B h').Nonempty := ⟨c, mem_backBall_of_mem_X hcX h'⟩
          rcases exists_source_of_card_le_q hQ hBh1_ne hBh1_card with ⟨y, hyB, hy_src⟩
          have hyX : y ∈ X := backBall_subset G X c h' hyB
          have hy_uniq : ∀ a ∈ X, G.adj a y → a = p := by
            intro a haX hay
            have ha_notB : a ∉ B h' := fun haB => hy_src a haB hay
            have haW : a ∈ W (h' + 1) :=
              Finset.mem_sdiff.2 ⟨mem_backBall_succ_of_adj haX hyB hay, ha_notB⟩
            rw [hWh_eq] at haW
            exact Finset.mem_singleton.1 haW
          rcases hpred y hyX with ⟨a₀, ha₀X, ha₀y⟩
          have hpy : G.adj p y := hy_uniq a₀ ha₀X ha₀y ▸ ha₀y
          have hwy : w y < δ := by
            have hyγ : y ∈ B γ := backBall_mono G X c (by omega) hyB
            have hle : w y ≤ wSet w (B γ) :=
              Finset.single_le_sum (fun v _ => le_trans zero_le_one (hw v)) hyγ
            linarith
          have hyR : y ∈ R := by
            by_contra hy_notR
            exact hno_uniq y hyX hy_notR hwy p hpX hy_uniq
          have hdeg_y : δ ≤ wSet w (G.outN {y}) := hdeg y hyX
          have hBh1_lt_δ : wSet w (B h') < δ :=
            lt_of_le_of_lt (DegeneratePeeling.wSet_mono (backBall_mono G X c (by omega))
              (fun v _ => le_trans zero_le_one (hw v))) hBγ_lt_δ
          have hex_z : ∃ z ∈ G.outN {y}, z ∉ B h' := by
            by_contra hall
            push Not at hall
            have hle := DegeneratePeeling.wSet_mono (S := G.outN {y}) (T := B h')
              hall (fun v _ => le_trans zero_le_one (hw v))
            linarith
          rcases hex_z with ⟨z, hzOy, hz_notB⟩
          have hyz : G.adj y z := by
            rcases G.mem_outN.1 hzOy with ⟨v, hv, hvz⟩
            rw [Finset.mem_singleton] at hv
            exact hv ▸ hvz
          have hz2 : z ∈ seedBall G R 2 := by
            rw [seedBall_succ_succ, seedBall_one]
            exact Finset.mem_union_right _ (G.mem_outN.2 ⟨y, hyR, hyz⟩)
          have hzY : z ∈ Y := hY_eq ▸ seedBall_mono_radius G R hj2 hz2
          have huB1 : u₀ ∈ B 1 := (Finset.mem_sdiff.1 hu₀W1).1
          have huB : u₀ ∈ B h' := backBall_mono G X c (by omega) huB1
          have huX : u₀ ∈ X := backBall_subset G X c 1 huB1
          have huz : u₀ ≠ z := fun heq => hz_notB (heq ▸ huB)
          have hu_in : ∀ a : V, G.adj a u₀ → a ∈ B h' := fun a hau =>
            backBall_mono G X c (by omega) (mem_backBall_succ_of_adj (hno_out a u₀ hau) huB1 hau)
          have hzu : ¬ G.adj z u₀ := fun h => hz_notB (hu_in z h)
          have hB_entry : ∀ a b : V, a ∉ B h' → b ∈ B h' → G.adj a b → a = p := by
            intro a b ha_notB hbB hab
            have haW : a ∈ W (h' + 1) :=
              Finset.mem_sdiff.2 ⟨mem_backBall_succ_of_adj (hno_out a b hab) hbB hab, ha_notB⟩
            rw [hWh_eq] at haW
            exact Finset.mem_singleton.1 haW
          have hpz2 : ReachIn G 2 p z := ⟨y, hpy, ⟨z, hyz, rfl⟩⟩
          let G' := transferGraph G u₀ z
          let w' := transferWeight w u₀ z
          have hQ' : QFree G' q :=
            qFree_transfer_of_single_entry hQ hz_notB hu_in hB_entry hpz2
          have hw' : ∀ v, (1 : ℝ) ≤ w' v := one_le_transferWeight hw u₀ z
          have hs_R' : s ≤ wSet w' R := by
            refine le_trans hs_R (Finset.sum_le_sum fun x hxR => ?_)
            exact transferWeight_ge_of_ne (fun v => le_trans zero_le_one (hw v))
              (fun heq => hu₀R (heq ▸ hxR))
          have hX'_sub : seedBall G' R (j - 1) ⊆ X.erase u₀ := by
            intro x hx
            have hxX : x ∈ X := hX_eq ▸ seedBall_transfer_subset G hz2 (j - 1) hx
            have hxu : x ≠ u₀ := fun heq => notMem_seedBall_transfer G hu₀R (j - 1) (heq ▸ hx)
            exact Finset.mem_erase.2 ⟨hxu, hxX⟩
          have hY'_sub : seedBall G' R j ⊆ Y.erase u₀ := by
            intro x hx
            have hxY : x ∈ Y := hY_eq ▸ seedBall_transfer_subset G hz2 j hx
            have hxu : x ≠ u₀ := fun heq => notMem_seedBall_transfer G hu₀R j (heq ▸ hx)
            exact Finset.mem_erase.2 ⟨hxu, hxY⟩
          have hdeg' : ∀ x ∈ seedBall G' R (j - 1), δ ≤ wOutDeg G' w' x := by
            intro x hx
            have hx_er := hX'_sub hx
            exact le_trans (hdeg x (Finset.mem_erase.1 hx_er).2)
              (wOutDeg_le_transfer G (fun v => le_trans zero_le_one (hw v))
                huz hzu (Finset.mem_erase.1 hx_er).1)
          have hcard_lt : (seedBall G' R (j - 1)).card < m := by
            rw [← hXcard_eq]
            exact lt_of_le_of_lt (Finset.card_le_card hX'_sub) (Finset.card_erase_lt_of_mem huX)
          have hIH := ih_m _ hcard_lt G' hQ' w' hw' R s hs_pos hs_δ hs_R' hdeg' rfl
          have hY'_le : wSet w' (seedBall G' R j) ≤ wSet w Y := by
            calc
              wSet w' (seedBall G' R j) ≤ wSet w' (Y.erase u₀) :=
                DegeneratePeeling.wSet_mono hY'_sub fun v _ => le_trans zero_le_one (hw' v)
              _ = wSet w Y := wSet_transfer_erase_eq w (hXY huX) hzY huz
          have hN'_le : lightCharge G' w' q δ (seedBall G' R (j - 1)) ≤ lightCharge G w q δ X := by
            calc
              lightCharge G' w' q δ (seedBall G' R (j - 1))
                  ≤ lightCharge G' w' q δ (X.erase u₀) := lightCharge_mono G' w' q δ hX'_sub
              _ ≤ lightCharge G w q δ (X.erase u₀) :=
                  lightCharge_transfer_le (by omega) hQ' hw hδ_le huz hzu
                    (Finset.notMem_erase u₀ X) (fun x hx => hdeg x (Finset.mem_erase.1 hx).2)
              _ ≤ lightCharge G w q δ X := lightCharge_mono G w q δ (Finset.erase_subset u₀ X)
          linarith
        -- Step 9: Cardinality count `|B_γ| ≥ 2γ` in both branches.
        have hBγ_card_ge : 2 * γ ≤ (B γ).card := by
          rcases hbranch with hW1_disj | hW1_ge2
          · -- Acyclic branch: `|W 2| ≥ 2` as well.
            have hW2_ge2 : 2 ≤ γ → 2 ≤ (W 2).card := by
              intro hγ2
              have hB1_card : (B 1).card ≤ q :=
                le_trans (Finset.card_le_card (backBall_mono G X c (by omega))) hBγ_card_le_q
              have hW2_ne : (W 2).Nonempty := backLayer_succ_nonempty hQ hcX hpred hB1_card
              by_contra hlt2
              have hW2_1 : (W 2).card = 1 := by
                have := Finset.card_pos.2 hW2_ne; omega
              rcases Finset.card_eq_one.1 hW2_1 with ⟨p, hW2_eq⟩
              have hpW : p ∈ W 2 := hW2_eq ▸ Finset.mem_singleton_self p
              have hpX : p ∈ X := backBall_subset G X c 2 (Finset.mem_sdiff.1 hpW).1
              have hp_notB1 : p ∉ B 1 := (Finset.mem_sdiff.1 hpW).2
              have hB1_ne : (B 1).Nonempty := ⟨c, mem_backBall_of_mem_X hcX 1⟩
              rcases exists_source_of_card_le_q hQ hB1_ne hB1_card with ⟨y, hyB1, hy_src⟩
              have hyX : y ∈ X := backBall_subset G X c 1 hyB1
              have hy_uniq : ∀ a ∈ X, G.adj a y → a = p := by
                intro a haX hay
                have haW : a ∈ W 2 := Finset.mem_sdiff.2
                  ⟨mem_backBall_succ_of_adj haX hyB1 hay, fun haB1 => hy_src a haB1 hay⟩
                rw [hW2_eq] at haW
                exact Finset.mem_singleton.1 haW
              rcases hpred y hyX with ⟨a₀, ha₀X, ha₀y⟩
              have hpy : G.adj p y := hy_uniq a₀ ha₀X ha₀y ▸ ha₀y
              have hwy : w y < δ := by
                have hyγ : y ∈ B γ := backBall_mono G X c (by omega) hyB1
                have hle : w y ≤ wSet w (B γ) :=
                  Finset.single_le_sum (fun v _ => le_trans zero_le_one (hw v)) hyγ
                linarith
              have hyR : y ∈ R := by
                by_contra hy_notR
                exact hno_uniq y hyX hy_notR hwy p hpX hy_uniq
              have hy_notB0 : y ∉ B 0 := fun hy0 => hp_notB1 (mem_backBall_succ_of_adj hpX hy0 hpy)
              exact hW1_disj y (Finset.mem_sdiff.2 ⟨hyB1, hy_notB0⟩) hyR
            have hcard_ind : ∀ k : ℕ, 1 ≤ k → k ≤ γ → 2 * k ≤ (B k).card := by
              intro k
              induction k with
              | zero => omega
              | succ k' ih_k =>
                intro _ hkγ
                cases k' with
                | zero =>
                  have hB0 : (B 0).card = 1 := by simp [B, backBall, hcX]
                  have hW1 : 1 ≤ (W 1).card := Finset.card_pos.2 ⟨u₀, hu₀W1⟩
                  have h1 : (B 1).card = (B 0).card + (W 1).card := card_backBall_succ G X c 0
                  change 2 * 1 ≤ (B 1).card
                  omega
                | succ k'' =>
                  have hprev := ih_k (by omega) (by omega)
                  have hW : 2 ≤ (W (k'' + 2)).card := by
                    cases k'' with
                    | zero => exact hW2_ge2 (by omega)
                    | succ k''' => exact hWh_ge2_of_ge3 (k''' + 3) (by omega) hkγ
                  have h1 : (B (k'' + 2)).card = (B (k'' + 1)).card + (W (k'' + 2)).card :=
                    card_backBall_succ G X c (k'' + 1)
                  change 2 * (k'' + 2) ≤ (B (k'' + 2)).card
                  omega
            exact hcard_ind γ hγ1 le_rfl
          · -- Cyclic branch: `|W 0| = 1`, `|W 1| ≥ 2`, `|W 2| ≥ 1`, `|W h| ≥ 2` for `h ≥ 3`.
            change 2 ≤ (W 1).card at hW1_ge2
            by_cases hγ1_eq : γ = 1
            · rw [hγ1_eq]
              have hB0 : (B 0).card = 1 := by simp [B, backBall, hcX]
              have h1 : (B 1).card = (B 0).card + (W 1).card := card_backBall_succ G X c 0
              omega
            · have hγ2 : 2 ≤ γ := by omega
              have hcard_ind : ∀ k : ℕ, 2 ≤ k → k ≤ γ → 2 * k ≤ (B k).card := by
                intro k
                induction k with
                | zero => omega
                | succ k' ih_k =>
                  intro hk2 hkγ
                  cases k' with
                  | zero => omega
                  | succ k'' =>
                    cases k'' with
                    | zero =>
                      have hB0 : (B 0).card = 1 := by simp [B, backBall, hcX]
                      have h1 : (B 1).card = (B 0).card + (W 1).card := card_backBall_succ G X c 0
                      have hB1_card : (B 1).card ≤ q :=
                        le_trans (Finset.card_le_card (backBall_mono G X c (by omega))) hBγ_card_le_q
                      have hW2 : 1 ≤ (W 2).card :=
                        Finset.card_pos.2 (backLayer_succ_nonempty hQ hcX hpred hB1_card)
                      have h2 : (B 2).card = (B 1).card + (W 2).card := card_backBall_succ G X c 1
                      change 2 * 2 ≤ (B 2).card
                      omega
                    | succ k''' =>
                      have hprev : 2 * (k''' + 2) ≤ (B (k''' + 2)).card := ih_k (by omega) (by omega)
                      have hW := hWh_ge2_of_ge3 (k''' + 3) (by omega) hkγ
                      have h1 : (B (k''' + 3)).card = (B (k''' + 2)).card + (W (k''' + 3)).card :=
                        card_backBall_succ G X c (k''' + 2)
                      change 2 * (k''' + 3) ≤ (B (k''' + 3)).card
                      omega
              exact hcard_ind γ hγ2 le_rfl
        have hBγ_w_ge : 2 * (γ : ℝ) ≤ wSet w (B γ) := by
          have h1 : ((B γ).card : ℝ) ≤ wSet w (B γ) := card_le_wSet_of_one_le fun v _ => hw v
          have h2 : 2 * (γ : ℝ) ≤ ((B γ).card : ℝ) := by exact_mod_cast hBγ_card_ge
          linarith
        linarith

end SubdiagonalLocal

/-! ## Section 3: Out-Prime and Light-Cycle-Free Subdiagonal Theorems (`0 < δ ≤ q + 1`, ALL `q ≥ 1`) -/

section SubdiagonalLightFree

variable {V : Type*} [Fintype V]

/-- **Light-Cycle-Free Subdiagonal Ball Growth (`0 < δ ≤ q + 1`, ALL `q ≥ 1`):**
If `G` has no light `(q + 1)`-cycle at floor `δ ≤ q + 1`, then every root `o` and every
`1 ≤ j ≤ q` with `δ ≤ 2 * (q - j + 1)` satisfies `(j : ℝ) * δ ≤ w(H_j(o))`. -/
theorem realWeighted_subdiagonal_lightFree_ball_growth_allQ (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ)) (hdeg : ∀ v, δ ≤ wOutDeg G w v)
    (hno : ∀ T : Finset V, ¬ IsLightCycle G w q δ T) :
    ∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ q → δ ≤ 2 * ((q - j + 1 : ℕ) : ℝ) →
      (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j) := by
  intro o j hj1 hjq h2j
  by_cases hq1 : q = 1
  · subst hq1
    have hj_eq : j = 1 := by omega
    subst hj_eq
    simpa [puncturedOutBall_one, wOutDeg] using hdeg o
  · have hq2 : 2 ≤ q := by omega
    have h2 : j = 1 ∨ δ ≤ 2 * ((q - j + 2 : ℕ) : ℝ) := by
      right
      have hle : ((q - j + 1 : ℕ) : ℝ) ≤ ((q - j + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    have hloc := realWeighted_local_seedBall_subdiagonal_allQ hq2 hδ_pos hδ_le j hj1 hjq h2
      G hQ w hw (G.outN {o}) δ hδ_pos le_rfl (hdeg o) (fun u _ => hdeg u)
    rw [seedBall_outN_eq_puncturedOutBall hQ o hjq, min_eq_left h2j,
      lightCharge_eq_zero_of_no_lightCycle G w q δ hno, add_zero] at hloc
    have hj_cast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
      have : j = (j - 1) + 1 := by omega
      exact_mod_cast this
    rw [hj_cast, add_mul, one_mul]
    linarith

/-- **Light-Cycle-Free Subdiagonal Second-Moment Order Theorem (`0 < δ ≤ q + 1`, ALL `q ≥ 1`):**
`(q : ℝ) * δ + (∑ v, (w v) ^ 2) / totalWeight w ≤ totalWeight w`. -/
theorem realWeighted_subdiagonal_lightFree_order_secondMoment_allQ [Nonempty V] (G : Digraph V)
    {q : ℕ} (hq : 1 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ)) (hdeg : ∀ v, δ ≤ wOutDeg G w v)
    (hno : ∀ T : Finset V, ¬ IsLightCycle G w q δ T) :
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w := by
  have hW_pos : 0 < totalWeight w := by
    have hcard : (Fintype.card V : ℝ) ≤ totalWeight w := by
      simpa [totalWeight] using card_le_wSet_of_one_le (S := Finset.univ) (fun v _ => hw v)
    have hc : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    linarith
  refine realWeighted_order_secondMoment_of_halfRadius G hq hQ
    (fun v => le_trans zero_le_one (hw v)) hW_pos fun o j hj1 hjl => ?_
  have hjq : j ≤ q := by omega
  have h2j : δ ≤ 2 * ((q - j + 1 : ℕ) : ℝ) := by
    have hnat : q + 1 ≤ 2 * (q - j + 1) := by omega
    have hcast : ((q + 1 : ℕ) : ℝ) ≤ 2 * ((q - j + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  exact realWeighted_subdiagonal_lightFree_ball_growth_allQ G hq hQ hw hδ_pos hδ_le hdeg hno
    o j hj1 hjq h2j

/-- **Out-Prime Subdiagonal Ball Growth & Second-Moment Order (`0 < δ ≤ q + 1`, ALL `q ≥ 1`):**
Every nonempty finite `QFree G q` out-prime digraph (`q ≥ 1`) with real weights `w v ≥ 1` and
`∀ v, δ ≤ wOutDeg G w v` (`0 < δ ≤ q + 1`) satisfies BOTH pointwise ball growth
`(j : ℝ) * δ ≤ w(H_j(o))` (for `1 ≤ j ≤ q` with `δ ≤ 2 * (q - j + 1)`) AND the exact
second-moment order bound `(q : ℝ) * δ + (∑ v, (w v)^2) / W ≤ W`. -/
theorem realWeighted_subdiagonal_outPrime_allQ [Nonempty V] (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree G q) (hP : IsOutPrime G) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ q → δ ≤ 2 * ((q - j + 1 : ℕ) : ℝ) →
      (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j)) ∧
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w := by
  have hno : ∀ T : Finset V, ¬ IsLightCycle G w q δ T :=
    fun T => not_isLightCycle_of_isOutPrime hq hQ hw hδ_pos hδ_le hP
  exact ⟨realWeighted_subdiagonal_lightFree_ball_growth_allQ G hq hQ hw hδ_pos hδ_le hdeg hno,
    realWeighted_subdiagonal_lightFree_order_secondMoment_allQ G hq hQ hw hδ_pos hδ_le hdeg hno⟩

end SubdiagonalLightFree

/-! ## Section 4: Unconditional All-`q ≥ 1` Subdiagonal Order Theorem (`0 < δ ≤ q + 1`) -/

section SubdiagonalUnconditional

variable {V : Type*} [Fintype V]

/-- Scalar charging inequality per light cycle for `q ≥ 3`. -/
private lemma lightCycle_scalar_surplus {q K : ℕ} {δ t v lam : ℝ}
    (hq : 3 ≤ q) (hK1 : 1 ≤ K) (hKq : K ≤ q)
    (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ))
    (ht_ge : ((q + 1 : ℕ) : ℝ) ≤ t)
    (hv_le : ((q + 1 : ℕ) : ℝ) * v ≤ t)
    (hlam_eq : lam = δ - t + v)
    (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1) :
    lam * (((q : ℝ) - 4) * δ + 2 * lam + (K : ℝ) + 3) ≤ t * ((q : ℝ) - 2 * v) := by
  let D : ℝ := ((q + 1 : ℕ) : ℝ)
  let a : ℝ := t - D
  let e : ℝ := D - δ
  have hD_eq : D = (q : ℝ) + 1 := by dsimp only [D]; push_cast; ring
  have hD_pos : 0 < D := by
    have : (1 : ℝ) ≤ D := by dsimp only [D]; exact_mod_cast (by omega : 1 ≤ q + 1)
    linarith
  have ha_nn : 0 ≤ a := by dsimp only [a, D]; linarith
  have he_nn : 0 ≤ e := by dsimp only [e, D]; linarith
  have hK_le_q : (K : ℝ) ≤ (q : ℝ) := by exact_mod_cast hKq
  have hK_ge_1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
  have hv_bound : v ≤ 1 + a / D := by
    rw [show 1 + a / D = t / D by dsimp only [a]; field_simp; ring]
    exact (le_div_iff₀ hD_pos).2 (by dsimp only [D]; linarith)
  have hlam_bound : lam ≤ 1 - e - (q : ℝ) * a / D := by
    have h1 : lam = v - a - e := by dsimp only [a, e]; linarith
    have h2 : 1 + a / D - a - e = 1 - e - (q : ℝ) * a / D := by
      field_simp; rw [hD_eq]; ring
    linarith
  have hqa_lt_D : (q : ℝ) * a < D := by
    have h1 : (q : ℝ) * a / D < 1 := by linarith
    exact (div_lt_one hD_pos).1 h1
  have ht_pos : 0 < t := by linarith
  -- Lower bound on surplus `t * (q - 2 * v)`.
  have hsurplus : D * ((q : ℝ) - 2) + a * ((q : ℝ) - 4) - 2 * a ^ 2 / D ≤
      t * ((q : ℝ) - 2 * v) := by
    have h1 : t * ((q : ℝ) - 2 * (1 + a / D)) ≤ t * ((q : ℝ) - 2 * v) :=
      mul_le_mul_of_nonneg_left (by linarith) (le_of_lt ht_pos)
    have h2 : t * ((q : ℝ) - 2 * (1 + a / D)) =
        D * ((q : ℝ) - 2) + a * ((q : ℝ) - 4) - 2 * a ^ 2 / D := by
      have ht_eq : t = D + a := by dsimp only [a]; ring
      rw [ht_eq]; field_simp; ring
    linarith
  by_cases hq3 : q = 3
  · subst hq3
    have hD4 : D = 4 := by dsimp only [D]; norm_num
    have hfac_le : ((3 : ℝ) - 4) * δ + 2 * lam + (K : ℝ) + 3 ≤ 4 + e := by
      dsimp only [e] at *; linarith
    have hlhs : lam * (((3 : ℝ) - 4) * δ + 2 * lam + (K : ℝ) + 3) ≤
        (1 - e - 3 * a / 4) * (4 + e) := by
      have h1 : lam * (((3 : ℝ) - 4) * δ + 2 * lam + (K : ℝ) + 3) ≤ lam * (4 + e) :=
        mul_le_mul_of_nonneg_left hfac_le (le_of_lt hlam_pos)
      have h2 : lam * (4 + e) ≤ (1 - e - 3 * a / 4) * (4 + e) :=
        mul_le_mul_of_nonneg_right (by simpa [hD4] using hlam_bound) (by linarith)
      linarith
    have h1 : (1 - e - 3 * a / 4) * (4 + e) ≤ 4 - 3 * a := by nlinarith
    have h2 : 4 - 3 * a ≤ D * ((3 : ℝ) - 2) + a * ((3 : ℝ) - 4) - 2 * a ^ 2 / D := by
      have h3a : (3 : ℝ) * a < 4 := by
        have h' := hqa_lt_D
        rw [hD4] at h'
        simpa using h'
      rw [hD4]
      nlinarith
    push_cast at hsurplus ⊢
    linarith
  · have hq4 : 4 ≤ q := by omega
    have hq4_r : (4 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq4
    have hq_pos : (0 : ℝ) < (q : ℝ) := by linarith
    have hfac_le : ((q : ℝ) - 4) * δ + 2 * lam + (K : ℝ) + 3 ≤ ((q : ℝ) - 4) * D + (q : ℝ) + 5 := by
      have hδD : ((q : ℝ) - 4) * δ ≤ ((q : ℝ) - 4) * D :=
        mul_le_mul_of_nonneg_left (by dsimp only [D]; linarith) (by linarith)
      linarith
    have hrhs_nn : 0 ≤ ((q : ℝ) - 4) * D + (q : ℝ) + 5 := by nlinarith
    have hlhs : lam * (((q : ℝ) - 4) * δ + 2 * lam + (K : ℝ) + 3) ≤
        ((q : ℝ) - 4) * D + (q : ℝ) + 5 := by
      have h1 : lam * (((q : ℝ) - 4) * δ + 2 * lam + (K : ℝ) + 3) ≤
          lam * (((q : ℝ) - 4) * D + (q : ℝ) + 5) :=
        mul_le_mul_of_nonneg_left hfac_le (le_of_lt hlam_pos)
      have h2 : lam * (((q : ℝ) - 4) * D + (q : ℝ) + 5) ≤
          1 * (((q : ℝ) - 4) * D + (q : ℝ) + 5) :=
        mul_le_mul_of_nonneg_right hlam_le hrhs_nn
      linarith
    have ha2_bound : 2 * a ^ 2 / D ≤ 2 * D / (q : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ hD_pos (sq_pos_of_pos hq_pos)]
      have hqa_nn : 0 ≤ (q : ℝ) * a := mul_nonneg (le_of_lt hq_pos) ha_nn
      have h1 : ((q : ℝ) * a) ^ 2 ≤ D ^ 2 := by nlinarith
      nlinarith
    have hgap : 2 * D / (q : ℝ) ^ 2 ≤ (q : ℝ) - 3 := by
      rw [div_le_iff₀ (sq_pos_of_pos hq_pos), hD_eq]
      nlinarith [sq_nonneg ((q : ℝ) - 4)]
    have hdiff : ((q : ℝ) - 4) * D + (q : ℝ) + 5 + ((q : ℝ) - 3) = D * ((q : ℝ) - 2) := by
      rw [hD_eq]; ring
    have ha_term : 0 ≤ a * ((q : ℝ) - 4) := mul_nonneg ha_nn (by linarith)
    linarith

/-- **UNCONDITIONAL ALL-`q ≥ 1` SUBDIAGONAL ORDER THEOREM (`0 < δ ≤ q + 1`, ZERO Structural Hypothesis):**
For EVERY `q ≥ 1`, nonempty finite `QFree G q` digraph `G`, real weights `w v ≥ 1` (unbounded
`w_max`), and real `0 < δ ≤ q + 1` with `∀ v, δ ≤ wOutDeg G w v`:
`(q : ℝ) * δ + 1 ≤ totalWeight w`. -/
theorem realWeighted_subdiagonal_order_allQ [Nonempty V] (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 1 : ℕ) : ℝ)) (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (q : ℝ) * δ + 1 ≤ totalWeight w := by
  have hw0 : ∀ v, (0 : ℝ) ≤ w v := fun v => le_trans zero_le_one (hw v)
  have hW_pos : 0 < totalWeight w := by
    have hcard : (Fintype.card V : ℝ) ≤ totalWeight w := by
      simpa [totalWeight] using card_le_wSet_of_one_le (S := Finset.univ) (fun v _ => hw v)
    have hc : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    linarith
  -- Direct cases: `q = 1`, `q = 2` (radius 1 suffices!), and `δ ≤ q` (diagonal theorem).
  by_cases hq2 : q ≤ 2
  · refine realWeighted_order_add_one_of_secondMoment hw
      (realWeighted_order_secondMoment_of_halfRadius G hq hQ hw0 hW_pos fun o j hj1 hjl => ?_)
    have hj_eq : j = 1 := by omega
    subst hj_eq
    simpa [puncturedOutBall_one, wOutDeg] using hdeg o
  · by_cases hδq : δ ≤ (q : ℝ)
    · exact realWeighted_diagonal_order_add_one_allQ G hq hQ hw hδ_pos hδq hdeg
    · have hq3 : 3 ≤ q := by omega
      have hq2_ge : 2 ≤ q := by omega
      by_contra hlt_W
      push Not at hlt_W
      let W : ℝ := totalWeight w
      let l : ℕ := (q + 1) / 2
      let i : ℕ := q / 2
      have hli_sum : l + i = q := by omega
      have hi1 : 1 ≤ i := by omega
      have hil : i ≤ l := by omega
      have hlq : l ≤ q := by omega
      let ℒ : Finset (Finset V) :=
        Finset.univ.powerset.filter (fun T => IsLightCycle G w q δ T)
      let K : ℕ := ℒ.card
      -- If `K = 0`, no light cycle exists and the light-free theorem finishes immediately.
      by_cases hK0 : K = 0
      · have hno : ∀ T : Finset V, ¬ IsLightCycle G w q δ T := fun T hL => by
          have hmem : T ∈ ℒ := Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ T), hL⟩
          have hpos : 0 < K := Finset.card_pos.2 ⟨T, hmem⟩
          omega
        have hsm := realWeighted_subdiagonal_lightFree_order_secondMoment_allQ G hq hQ hw hδ_pos hδ_le hdeg hno
        have h1 := realWeighted_order_add_one_of_secondMoment hw hsm
        linarith
      · have hK1 : 1 ≤ K := by omega
        -- Step 1: `K ≤ q` by disjointness of light cycles and `w(T) ≥ q + 1`.
        have hℒ_disj : (ℒ : Set (Finset V)).PairwiseDisjoint id := by
          intro T₁ hT₁ T₂ hT₂ hne
          exact lightCycle_disjoint hq2_ge hQ hw hδ_le
            (Finset.mem_filter.1 hT₁).2 (Finset.mem_filter.1 hT₂).2 hne
        have hKq : K ≤ q := by
          have hsum_ge : ((K * (q + 1) : ℕ) : ℝ) ≤ ∑ T ∈ ℒ, wSet w T := by
            have h1 : ∑ _T ∈ ℒ, ((q + 1 : ℕ) : ℝ) ≤ ∑ T ∈ ℒ, wSet w T :=
              Finset.sum_le_sum fun T hT => isLightCycle_wSet_ge hw (Finset.mem_filter.1 hT).2
            rw [Finset.sum_const, nsmul_eq_mul] at h1
            simpa [K, Nat.cast_mul] using h1
          have hsum_le : ∑ T ∈ ℒ, wSet w T ≤ W := by
            have hbi := Finset.sum_biUnion (s := ℒ) (t := id) (f := w) hℒ_disj
            have h1 : ∑ x ∈ ℒ.biUnion id, w x ≤ ∑ x ∈ Finset.univ, w x :=
              Finset.sum_le_univ_sum_of_nonneg hw0
            simpa only [W, totalWeight, wSet, id_eq] using hbi ▸ h1
          have hqD : (q : ℝ) * δ + 1 ≤ ((q * (q + 1) + 1 : ℕ) : ℝ) := by
            have h1 : (q : ℝ) * δ ≤ (q : ℝ) * ((q + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hδ_le (Nat.cast_nonneg q)
            push_cast at h1 ⊢; linarith
          have hnat : K * (q + 1) < q * (q + 1) + 1 := by
            have hW_lt : W < (q : ℝ) * δ + 1 := hlt_W
            have : ((K * (q + 1) : ℕ) : ℝ) < ((q * (q + 1) + 1 : ℕ) : ℝ) := by linarith
            exact_mod_cast this
          have hle : K * (q + 1) ≤ q * (q + 1) := by omega
          exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos q)
        -- Step 2: Weighted reachability sum ceiling (3).
        have hreach_upper :
            ∑ x : V, w x * (wSet w (puncturedOutBall G x l) + wSet w (puncturedOutBall G x i)) +
              W ≤ W * W := by
          have hpt : ∀ x : V,
              wSet w (puncturedOutBall G x l) + wSet w (inBall G x i \ {x}) + w x ≤ W := by
            intro x
            have hdisj1 : Disjoint (puncturedOutBall G x l) (inBall G x i \ {x}) :=
              disjoint_outBall_sdiff_inBall_sdiff G hQ (by omega) x
            have hdisj2 : Disjoint (puncturedOutBall G x l ∪ (inBall G x i \ {x})) {x} := by
              rw [Finset.disjoint_singleton_right]
              simp [puncturedOutBall]
            unfold W totalWeight wSet
            have hunion : ∑ v ∈ (puncturedOutBall G x l ∪ (inBall G x i \ {x})) ∪ {x}, w v ≤
                ∑ v ∈ Finset.univ, w v := Finset.sum_le_univ_sum_of_nonneg hw0
            rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton] at hunion
            exact hunion
          have hsum_le :
              ∑ x : V, w x * (wSet w (puncturedOutBall G x l) + wSet w (inBall G x i \ {x}) + w x) ≤
                W * W := by
            calc
              ∑ x : V, w x * (wSet w (puncturedOutBall G x l) + wSet w (inBall G x i \ {x}) + w x)
                  ≤ ∑ x : V, w x * W :=
                    Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hw0 x)
              _ = W * W := by rw [← Finset.sum_mul]; rfl
          have hsum_eq :
              ∑ x : V, w x * (wSet w (puncturedOutBall G x l) + wSet w (inBall G x i \ {x}) + w x) =
                ∑ x : V, w x * (wSet w (puncturedOutBall G x l) + wSet w (puncturedOutBall G x i)) +
                  ∑ x : V, (w x) ^ 2 := by
            have h1 : ∀ x : V,
                w x * (wSet w (puncturedOutBall G x l) + wSet w (inBall G x i \ {x}) + w x) =
                  w x * wSet w (puncturedOutBall G x l) + w x * wSet w (inBall G x i \ {x}) + (w x) ^ 2 :=
              fun x => by ring
            have h2 : ∀ x : V,
                w x * (wSet w (puncturedOutBall G x l) + wSet w (puncturedOutBall G x i)) =
                  w x * wSet w (puncturedOutBall G x l) + w x * wSet w (puncturedOutBall G x i) :=
              fun x => by ring
            simp_rw [h1, h2, Finset.sum_add_distrib]
            have hdual := weighted_punctured_outBall_inBall_duality G w i
            change ∑ u : V, w u * wSet w (puncturedOutBall G u i) =
              ∑ v : V, w v * wSet w (inBall G v i \ {v}) at hdual
            linarith
          have hsq : W ≤ ∑ x : V, (w x) ^ 2 := by
            unfold W totalWeight wSet
            refine Finset.sum_le_sum fun x _ => ?_
            nlinarith [hw x]
          linarith
        -- Helper: `T` is disjoint from `seedBall G (outBoundary G T) r` for any `r ≤ q`.
        have hT_disj_JB : ∀ T ∈ ℒ, ∀ r : ℕ, r ≤ q →
            Disjoint T (seedBall G (outBoundary G T) r) := by
          intro T hT r hr
          cases r with
          | zero => simp [seedBall_zero]
          | succ r' =>
            rw [Finset.disjoint_left]
            intro y hyT hyJB
            rcases mem_seedBall_succ.1 hyJB with ⟨z, hzB, m, hm, hzy⟩
            have hyz : G.adj y z := by
              have hO := isLightCycle_common_exits hQ hw hδ_le (Finset.mem_filter.1 hT).2 y hyT hzB
              rcases G.mem_outN.1 hO with ⟨u, hu, huz⟩
              rw [Finset.mem_singleton] at hu
              exact hu ▸ huz
            exact hQ (m + 1) (by omega) (by omega) ⟨y, ⟨z, hyz, hzy⟩⟩
        -- Step 3: Pointwise lower bounds on `w(H_k(x))` for `1 ≤ k ≤ l`.
        have hball_ord : ∀ x : V, ∀ k : ℕ, 1 ≤ k → k ≤ l →
            (k : ℝ) * δ - lightCharge G w q δ (puncturedOutBall G x (k - 1)) ≤
              wSet w (puncturedOutBall G x k) := by
          intro x k hk1 hkl
          have hk2 : δ ≤ 2 * ((q - k + 1 : ℕ) : ℝ) := by
            have hnat : q + 1 ≤ 2 * (q - k + 1) := by omega
            have hcast : ((q + 1 : ℕ) : ℝ) ≤ 2 * ((q - k + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          have h2 : k = 1 ∨ δ ≤ 2 * ((q - k + 2 : ℕ) : ℝ) := by
            right
            have hle : ((q - k + 1 : ℕ) : ℝ) ≤ ((q - k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
            linarith
          have hloc := realWeighted_local_seedBall_subdiagonal_allQ hq2_ge hδ_pos hδ_le
            k hk1 (by omega) h2 G hQ w hw (G.outN {x}) δ hδ_pos le_rfl (hdeg x) (fun u _ => hdeg u)
          rw [seedBall_outN_eq_puncturedOutBall hQ x (by omega),
            seedBall_outN_eq_puncturedOutBall hQ x (by omega), min_eq_left hk2] at hloc
          have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
            have : k = (k - 1) + 1 := by omega
            exact_mod_cast this
          rw [hk_cast, add_mul, one_mul]
          linarith
        have hball_cyc : ∀ T ∈ ℒ, ∀ x ∈ T, ∀ k : ℕ, 1 ≤ k → k ≤ l →
            (k : ℝ) * δ - lightCharge G w q δ (puncturedOutBall G x (k - 1)) +
              ((k : ℝ) - (δ - wSet w (outBoundary G T))) ≤
              wSet w (puncturedOutBall G x k) := by
          intro T hT x hxT k hk1 hkl
          have hL : IsLightCycle G w q δ T := (Finset.mem_filter.1 hT).2
          rcases hL.1 with ⟨_, hcardT, f, hinj, hmem, hadj⟩
          rcases isDirCycleSet_surj hcardT hinj hmem hxT with ⟨idx, rfl⟩
          let B_T := outBoundary G T
          let S_int : Finset V := (Finset.Icc 1 k).image
            (fun r => f ⟨(idx.1 + r) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩)
          have hSint_sub_T : S_int ⊆ T := by
            intro y hy
            rcases Finset.mem_image.1 hy with ⟨r, _, rfl⟩
            exact hmem _
          have hSint_sub_H : S_int ⊆ puncturedOutBall G (f idx) k := by
            intro y hy
            rcases Finset.mem_image.1 hy with ⟨r, hr, rfl⟩
            rcases Finset.mem_Icc.1 hr with ⟨hr1, hrk⟩
            have hwalk := isDirCycleSet_walk_along (Nat.succ_pos q) hadj r idx
            refine mem_puncturedOutBall.2 ⟨(mem_outBall G).2 ((dirDist_le_coe_iff G).2 ⟨r, hrk, hwalk⟩), ?_⟩
            intro heq
            have hmod : (idx.1 + r) % (q + 1) = idx.1 := congrArg Fin.val (hinj heq)
            have hne_mod : (idx.1 + r) % (q + 1) ≠ idx.1 := by
              have h1 : idx.1 < q + 1 := idx.2
              have h2 : r < q + 1 := by omega
              by_cases hlt : idx.1 + r < q + 1
              · rw [Nat.mod_eq_of_lt hlt]; omega
              · have hsub : idx.1 + r - (q + 1) < q + 1 := by omega
                rw [show idx.1 + r = (idx.1 + r - (q + 1)) + (q + 1) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hsub]
                omega
            exact hne_mod hmod
          have hSint_card : S_int.card = k := by
            rw [Finset.card_image_of_injOn]
            · simp
            · intro r₁ hr₁ r₂ hr₂ heq
              rcases Finset.mem_Icc.1 hr₁ with ⟨h1a, h1b⟩
              rcases Finset.mem_Icc.1 hr₂ with ⟨h2a, h2b⟩
              have hmod : (idx.1 + r₁) % (q + 1) = (idx.1 + r₂) % (q + 1) :=
                congrArg Fin.val (hinj heq)
              exact nat_add_mod_left_inj (by omega : r₁ < q + 1) (by omega : r₂ < q + 1) hmod
          have hSint_w : (k : ℝ) ≤ wSet w S_int := by
            have h1 := card_le_wSet_of_one_le (w := w) (S := S_int) (fun v _ => hw v)
            rwa [hSint_card] at h1
          have hJB_sub_H : ∀ r : ℕ, r ≤ q → seedBall G B_T r ⊆ puncturedOutBall G (f idx) r := by
            intro r hr
            rw [← seedBall_outN_eq_puncturedOutBall hQ (f idx) hr]
            exact seedBall_mono_seed G (isLightCycle_common_exits hQ hw hδ_le hL (f idx) hxT) r
          have hdisj : Disjoint S_int (seedBall G B_T k) :=
            Disjoint.mono_left hSint_sub_T (hT_disj_JB T hT k (by omega))
          have hH_split : wSet w S_int + wSet w (seedBall G B_T k) ≤ wSet w (puncturedOutBall G (f idx) k) := by
            have h1 := DegeneratePeeling.wSet_mono
              (Finset.union_subset hSint_sub_H (hJB_sub_H k (by omega))) (fun v _ => hw0 v)
            unfold wSet at h1 ⊢
            rw [Finset.sum_union hdisj] at h1
            exact h1
          have hb_pos : 0 < wSet w B_T := isLightCycle_boundary_pos hq hQ hw hδ_pos hL
          have hb_le_δ : wSet w B_T ≤ δ := le_of_lt (isLightCycle_boundary_lt_delta hw hδ_le hL)
          have hk2 : wSet w B_T ≤ 2 * ((q - k + 1 : ℕ) : ℝ) := by
            have hnat : q + 1 ≤ 2 * (q - k + 1) := by omega
            have hcast : ((q + 1 : ℕ) : ℝ) ≤ 2 * ((q - k + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          have h2 : k = 1 ∨ δ ≤ 2 * ((q - k + 2 : ℕ) : ℝ) := by
            right
            have hnat : q + 1 ≤ 2 * (q - k + 2) := by omega
            have hcast : ((q + 1 : ℕ) : ℝ) ≤ 2 * ((q - k + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          have hloc := realWeighted_local_seedBall_subdiagonal_allQ hq2_ge hδ_pos hδ_le
            k hk1 (by omega) h2 G hQ w hw B_T (wSet w B_T) hb_pos hb_le_δ le_rfl (fun u _ => hdeg u)
          rw [min_eq_left hk2] at hloc
          have hN_le : lightCharge G w q δ (seedBall G B_T (k - 1)) ≤
              lightCharge G w q δ (puncturedOutBall G (f idx) (k - 1)) :=
            lightCharge_mono G w q δ (hJB_sub_H (k - 1) (by omega))
          have hk_cast : (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
            have : k = (k - 1) + 1 := by omega
            exact_mod_cast this
          rw [hk_cast, add_mul, one_mul]
          linarith
        -- Sum pointwise lower bounds over all `x : V`.
        have hpt_sum : ∀ x : V,
            (q : ℝ) * δ - lightCharge G w q δ (puncturedOutBall G x (l - 1)) -
              lightCharge G w q δ (puncturedOutBall G x (i - 1)) +
              (∑ T ∈ ℒ, if x ∈ T then (q : ℝ) - 2 * (δ - wSet w (outBoundary G T)) else 0) ≤
              wSet w (puncturedOutBall G x l) + wSet w (puncturedOutBall G x i) := by
          intro x
          have hq_cast : (q : ℝ) = (l : ℝ) + (i : ℝ) := by exact_mod_cast hli_sum.symm
          by_cases hex : ∃ T ∈ ℒ, x ∈ T
          · rcases hex with ⟨T₀, hT₀, hxT₀⟩
            have hsum_single :
                (∑ T ∈ ℒ, if x ∈ T then (q : ℝ) - 2 * (δ - wSet w (outBoundary G T)) else 0) =
                  (q : ℝ) - 2 * (δ - wSet w (outBoundary G T₀)) := by
              rw [Finset.sum_eq_single T₀]
              · simp [hxT₀]
              · intro T hT hne
                have hnotx : x ∉ T := fun hxT =>
                  Finset.disjoint_left.1 (hℒ_disj hT hT₀ hne) hxT hxT₀
                simp [hnotx]
              · intro hnot; exact absurd hT₀ hnot
            rw [hsum_single, hq_cast, add_mul]
            have h1 := hball_cyc T₀ hT₀ x hxT₀ l (by omega) le_rfl
            have h2 := hball_cyc T₀ hT₀ x hxT₀ i hi1 hil
            linarith
          · push Not at hex
            have hsum0 :
                (∑ T ∈ ℒ, if x ∈ T then (q : ℝ) - 2 * (δ - wSet w (outBoundary G T)) else 0) = 0 :=
              Finset.sum_eq_zero fun T hT => by simp [hex T hT]
            rw [hsum0, add_zero, hq_cast, add_mul]
            have h1 := hball_ord x l (by omega) le_rfl
            have h2 := hball_ord x i hi1 hil
            linarith
        have hglobal_lower :
            (q : ℝ) * δ * W +
              (∑ T ∈ ℒ, wSet w T * ((q : ℝ) - 2 * (δ - wSet w (outBoundary G T)))) -
              (∑ x : V, w x * lightCharge G w q δ (puncturedOutBall G x (l - 1)) +
               ∑ x : V, w x * lightCharge G w q δ (puncturedOutBall G x (i - 1))) ≤
              ∑ x : V, w x * (wSet w (puncturedOutBall G x l) + wSet w (puncturedOutBall G x i)) := by
          have h1 := Finset.sum_le_sum fun x (_ : x ∈ (Finset.univ : Finset V)) =>
            mul_le_mul_of_nonneg_left (hpt_sum x) (hw0 x)
          have hL_eq :
              ∑ x : V, w x * ((q : ℝ) * δ - lightCharge G w q δ (puncturedOutBall G x (l - 1)) -
                lightCharge G w q δ (puncturedOutBall G x (i - 1)) +
                ∑ T ∈ ℒ, if x ∈ T then (q : ℝ) - 2 * (δ - wSet w (outBoundary G T)) else 0) =
              (q : ℝ) * δ * W +
                (∑ T ∈ ℒ, wSet w T * ((q : ℝ) - 2 * (δ - wSet w (outBoundary G T)))) -
                (∑ x : V, w x * lightCharge G w q δ (puncturedOutBall G x (l - 1)) +
                 ∑ x : V, w x * lightCharge G w q δ (puncturedOutBall G x (i - 1))) := by
            have hdist : ∀ x : V,
                w x * ((q : ℝ) * δ - lightCharge G w q δ (puncturedOutBall G x (l - 1)) -
                  lightCharge G w q δ (puncturedOutBall G x (i - 1)) +
                  ∑ T ∈ ℒ, if x ∈ T then (q : ℝ) - 2 * (δ - wSet w (outBoundary G T)) else 0) =
                w x * ((q : ℝ) * δ) +
                (∑ T ∈ ℒ, w x * (if x ∈ T then (q : ℝ) - 2 * (δ - wSet w (outBoundary G T)) else 0)) -
                w x * lightCharge G w q δ (puncturedOutBall G x (l - 1)) -
                w x * lightCharge G w q δ (puncturedOutBall G x (i - 1)) := by
              intro x; rw [← Finset.mul_sum]; ring
            simp_rw [hdist, Finset.sum_sub_distrib, Finset.sum_add_distrib]
            have hA : ∑ x : V, w x * ((q : ℝ) * δ) = (q : ℝ) * δ * W := by
              rw [← Finset.sum_mul, mul_comm]; rfl
            have hB :
                ∑ x : V, ∑ T ∈ ℒ, w x * (if x ∈ T then (q : ℝ) - 2 * (δ - wSet w (outBoundary G T)) else 0) =
                  ∑ T ∈ ℒ, wSet w T * ((q : ℝ) - 2 * (δ - wSet w (outBoundary G T))) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun T _ => ?_
              have hptT : ∀ x : V,
                  w x * (if x ∈ T then (q : ℝ) - 2 * (δ - wSet w (outBoundary G T)) else 0) =
                    if x ∈ T then w x * ((q : ℝ) - 2 * (δ - wSet w (outBoundary G T))) else 0 := by
                intro x; split_ifs <;> ring
              have hfiltT : (Finset.univ : Finset V).filter (fun x => x ∈ T) = T := by
                ext x; simp
              simp_rw [hptT, ← Finset.sum_filter, hfiltT, ← Finset.sum_mul]
              rfl
            rw [hA, hB]; ring
          linarith
        -- Step 4: Upper bound on charged-root sums via `Finset.sum_comm`.
        have hcharge_swap : ∀ r : ℕ,
            ∑ x : V, w x * lightCharge G w q δ (puncturedOutBall G x r) =
              ∑ T ∈ ℒ, cycleCharge G w δ T *
                wSet w (Finset.univ.filter fun x : V => T ⊆ puncturedOutBall G x r) := by
          intro r
          have hexp : ∀ x : V,
              lightCharge G w q δ (puncturedOutBall G x r) =
                ∑ T ∈ ℒ, if T ⊆ puncturedOutBall G x r then cycleCharge G w δ T else 0 := by
            intro x
            unfold lightCharge
            rw [← Finset.sum_filter]
            congr 1
            ext T
            simp only [ℒ, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
            tauto
          simp_rw [hexp, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun T _ => ?_
          have hptT : ∀ x : V,
              w x * (if T ⊆ puncturedOutBall G x r then cycleCharge G w δ T else 0) =
                if T ⊆ puncturedOutBall G x r then cycleCharge G w δ T * w x else 0 := by
            intro x; split_ifs <;> ring
          simp_rw [hptT, ← Finset.sum_filter, ← Finset.mul_sum]
          rfl
        have hC_bound : ∀ T ∈ ℒ, ∀ k : ℕ, i ≤ k → k ≤ l →
            wSet w (Finset.univ.filter fun x : V => T ⊆ puncturedOutBall G x (k - 1)) ≤
              W - wSet w T - ((q - k + 1 : ℕ) : ℝ) * δ + (δ - wSet w (outBoundary G T)) +
                max 0 (wSet w (outBoundary G T) - 2 * (k : ℝ)) +
                lightCharge G w q δ (seedBall G (outBoundary G T) (q - k)) := by
          intro T hT k hik hkl
          have hk1 : 1 ≤ k := le_trans hi1 hik
          have hL := (Finset.mem_filter.1 hT).2
          let m := q - k + 1
          let B_T := outBoundary G T
          let C := Finset.univ.filter fun x : V => T ⊆ puncturedOutBall G x (k - 1)
          have hdisj_CT : Disjoint C T := by
            rw [Finset.disjoint_left]
            intro x hxC hxT
            exact notMem_puncturedOutBall_self G x (k - 1) ((Finset.mem_filter.1 hxC).2 hxT)
          have hdisj_T_Jm : Disjoint T (seedBall G B_T m) := hT_disj_JB T hT m (by omega)
          have hdisj_C_Jm : Disjoint C (seedBall G B_T m) := by
            rw [Finset.disjoint_left]
            intro x hxC hxJm
            have hTsub : T ⊆ puncturedOutBall G x (k - 1) := (Finset.mem_filter.1 hxC).2
            have hTne : T.Nonempty := Finset.card_pos.1 (by rw [hL.1.2.1]; omega)
            rcases hTne with ⟨y, hyT⟩
            have hyH : y ∈ puncturedOutBall G x (k - 1) := hTsub hyT
            rcases mem_puncturedOutBall.1 hyH with ⟨hyball, hne_yx⟩
            rw [mem_outBall, dirDist_le_coe_iff] at hyball
            rcases hyball with ⟨r₂, hr₂, hxy⟩
            cases r₂ with
            | zero =>
              change x = y at hxy
              exact hne_yx hxy.symm
            | succ r₂' =>
              have hkq : k ≤ q := by omega
              rcases mem_seedBall_succ.1 hxJm with ⟨z, hzB, r₁, hr₁, hzx⟩
              have hyz : G.adj y z := by
                have hO := isLightCycle_common_exits hQ hw hδ_le hL y hyT hzB
                rcases G.mem_outN.1 hO with ⟨u, hu, huz⟩
                rw [Finset.mem_singleton] at hu
                exact hu ▸ huz
              have hyx : ReachIn G (r₁ + 1) y x := ⟨z, hyz, hzx⟩
              have hcyc : ReachIn G (r₁ + 1 + (r₂' + 1)) y y := reachIn_trans hyx hxy
              exact hQ (r₁ + 1 + (r₂' + 1)) (by omega) (by omega) ⟨y, hcyc⟩
          have hsum_le_W : wSet w C + wSet w T + wSet w (seedBall G B_T m) ≤ W := by
            have h1 : Disjoint (C ∪ T) (seedBall G B_T m) :=
              Finset.disjoint_union_left.2 ⟨hdisj_C_Jm, hdisj_T_Jm⟩
            unfold W totalWeight wSet
            have h2 := Finset.sum_le_univ_sum_of_nonneg (s := (C ∪ T) ∪ seedBall G B_T m) hw0
            rw [Finset.sum_union h1, Finset.sum_union hdisj_CT] at h2
            exact h2
          -- Lower bound `wSet w (seedBall G B_T m)` using (1).
          have hb_pos : 0 < wSet w B_T := isLightCycle_boundary_pos hq hQ hw hδ_pos hL
          have hb_le_δ : wSet w B_T ≤ δ := le_of_lt (isLightCycle_boundary_lt_delta hw hδ_le hL)
          have hkq : k ≤ q := by omega
          have hm1_le : 1 ≤ m := by dsimp only [m]; omega
          have hmq_le : m ≤ q := by dsimp only [m]; omega
          have hm2 : m = 1 ∨ δ ≤ 2 * ((q - m + 2 : ℕ) : ℝ) := by
            right
            have hnat : q + 1 ≤ 2 * (q - m + 2) := by dsimp only [m, i] at hik ⊢; omega
            have hcast : ((q + 1 : ℕ) : ℝ) ≤ 2 * ((q - m + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          have hloc := realWeighted_local_seedBall_subdiagonal_allQ hq2_ge hδ_pos hδ_le
            m hm1_le hmq_le hm2 G hQ w hw B_T (wSet w B_T) hb_pos hb_le_δ le_rfl (fun u _ => hdeg u)
          have hqm1 : q - m + 1 = k := by dsimp only [m]; omega
          have hm1 : m - 1 = q - k := by dsimp only [m]; omega
          rw [hqm1, hm1] at hloc
          have hmin_eq : min (wSet w B_T) (2 * (k : ℝ)) =
              wSet w B_T - max 0 (wSet w B_T - 2 * (k : ℝ)) := by
            by_cases h : wSet w B_T ≤ 2 * (k : ℝ)
            · rw [min_eq_left h, max_eq_left (by linarith)]; ring
            · push Not at h
              rw [min_eq_right (le_of_lt h), max_eq_right (by linarith)]; ring
          have hm_cast : ((q - k + 1 : ℕ) : ℝ) = ((q - k : ℕ) : ℝ) + 1 := by
            have : q - k + 1 = (q - k) + 1 := by omega
            exact_mod_cast this
          rw [hmin_eq] at hloc
          rw [hm_cast, add_mul, one_mul]
          linarith
        -- Step 5: Ordered-pair transposition exclusion on `∑ T ∈ ℒ, λ_T * (N(J_i(B_T)) + N(J_l(B_T)))`.
        have hcross_excl : ∀ T₁ ∈ ℒ, ∀ T₂ ∈ ℒ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a + b = q →
            ¬ (T₂ ⊆ seedBall G (outBoundary G T₁) a ∧ T₁ ⊆ seedBall G (outBoundary G T₂) b) := by
          intro T₁ hT₁ T₂ hT₂ a b ha1 hb1 hab ⟨h12, h21⟩
          have hL₁ := (Finset.mem_filter.1 hT₁).2
          have hL₂ := (Finset.mem_filter.1 hT₂).2
          rcases Finset.card_pos.1 (by rw [hL₁.1.2.1]; omega : 0 < T₁.card) with ⟨x, hx1⟩
          rcases Finset.card_pos.1 (by rw [hL₂.1.2.1]; omega : 0 < T₂.card) with ⟨y, hy2⟩
          obtain ⟨a', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
          obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
          rcases mem_seedBall_succ.1 (h12 hy2) with ⟨z₁, hz₁B, r₁, hr₁, hz₁y⟩
          rcases mem_seedBall_succ.1 (h21 hx1) with ⟨z₂, hz₂B, r₂, hr₂, hz₂x⟩
          have hxz₁ : G.adj x z₁ := by
            have hO := isLightCycle_common_exits hQ hw hδ_le hL₁ x hx1 hz₁B
            rcases G.mem_outN.1 hO with ⟨u, hu, huz⟩
            rw [Finset.mem_singleton] at hu; exact hu ▸ huz
          have hyz₂ : G.adj y z₂ := by
            have hO := isLightCycle_common_exits hQ hw hδ_le hL₂ y hy2 hz₂B
            rcases G.mem_outN.1 hO with ⟨u, hu, huz⟩
            rw [Finset.mem_singleton] at hu; exact hu ▸ huz
          have hxy : ReachIn G (r₁ + 1) x y := ⟨z₁, hxz₁, hz₁y⟩
          have hyx : ReachIn G (r₂ + 1) y x := ⟨z₂, hyz₂, hz₂x⟩
          exact hQ (r₁ + 1 + (r₂ + 1)) (by omega) (by omega) ⟨x, reachIn_trans hxy hyx⟩
        have htrans_bound :
            ∑ T ∈ ℒ, cycleCharge G w δ T *
              (lightCharge G w q δ (seedBall G (outBoundary G T) (q - l)) +
               lightCharge G w q δ (seedBall G (outBoundary G T) (q - i))) ≤
              ∑ T ∈ ℒ, cycleCharge G w δ T * ((K - 1 : ℕ) : ℝ) := by
          let ind : Finset V → Finset V → ℕ → ℝ := fun T T' r =>
            if T' ⊆ seedBall G (outBoundary G T) r then 1 else 0
          have hexp_N : ∀ T ∈ ℒ,
              lightCharge G w q δ (seedBall G (outBoundary G T) (q - l)) +
                lightCharge G w q δ (seedBall G (outBoundary G T) (q - i)) =
                ∑ T' ∈ ℒ, cycleCharge G w δ T' * (ind T T' i + ind T T' l) := by
            intro T _
            have hql : q - l = i := by omega
            have hqi : q - i = l := by omega
            rw [hql, hqi]
            have hN_one : ∀ r : ℕ,
                lightCharge G w q δ (seedBall G (outBoundary G T) r) =
                  ∑ T' ∈ ℒ, cycleCharge G w δ T' * ind T T' r := by
              intro r
              unfold lightCharge
              have hpt : ∀ T' : Finset V,
                  cycleCharge G w δ T' * ind T T' r =
                    if T' ⊆ seedBall G (outBoundary G T) r then cycleCharge G w δ T' else 0 := by
                intro T'; dsimp only [ind]; split_ifs <;> ring
              simp_rw [hpt, ← Finset.sum_filter]
              congr 1; ext T'
              simp only [ℒ, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
              tauto
            rw [hN_one i, hN_one l, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun T' _ => by ring
          have hS_eq :
              ∑ T ∈ ℒ, cycleCharge G w δ T *
                (lightCharge G w q δ (seedBall G (outBoundary G T) (q - l)) +
                 lightCharge G w q δ (seedBall G (outBoundary G T) (q - i))) =
                ∑ T ∈ ℒ, ∑ T' ∈ ℒ,
                  cycleCharge G w δ T * cycleCharge G w δ T' * (ind T T' i + ind T T' l) := by
            refine Finset.sum_congr rfl fun T hT => ?_
            rw [hexp_N T hT, Finset.mul_sum]
            refine Finset.sum_congr rfl fun T' _ => by ring
          rw [hS_eq]
          let S_dbl : ℝ := ∑ T ∈ ℒ, ∑ T' ∈ ℒ,
            cycleCharge G w δ T * cycleCharge G w δ T' * (ind T T' i + ind T T' l)
          have h2S : 2 * S_dbl = ∑ T ∈ ℒ, ∑ T' ∈ ℒ,
              cycleCharge G w δ T * cycleCharge G w δ T' *
                ((ind T T' i + ind T T' l) + (ind T' T i + ind T' T l)) := by
            have hswap : S_dbl = ∑ T ∈ ℒ, ∑ T' ∈ ℒ,
                cycleCharge G w δ T * cycleCharge G w δ T' * (ind T' T i + ind T' T l) := by
              dsimp only [S_dbl]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun T' _ => by ring
            calc
              2 * S_dbl = S_dbl + S_dbl := by ring
              _ = (∑ T ∈ ℒ, ∑ T' ∈ ℒ,
                    cycleCharge G w δ T * cycleCharge G w δ T' * (ind T T' i + ind T T' l)) +
                  (∑ T ∈ ℒ, ∑ T' ∈ ℒ,
                    cycleCharge G w δ T * cycleCharge G w δ T' * (ind T' T i + ind T' T l)) := by
                conv_lhs => rhs; rw [hswap]
              _ = ∑ T ∈ ℒ, ∑ T' ∈ ℒ,
                    cycleCharge G w δ T * cycleCharge G w δ T' *
                      ((ind T T' i + ind T T' l) + (ind T' T i + ind T' T l)) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun T _ => ?_
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun T' _ => by ring
          have hpair_le : ∀ T ∈ ℒ, ∀ T' ∈ ℒ,
              cycleCharge G w δ T * cycleCharge G w δ T' *
                ((ind T T' i + ind T T' l) + (ind T' T i + ind T' T l)) ≤
                if T = T' then 0 else cycleCharge G w δ T + cycleCharge G w δ T' := by
            intro T hT T' hT'
            have hL := (Finset.mem_filter.1 hT).2
            have hL' := (Finset.mem_filter.1 hT').2
            by_cases heq : T = T'
            · subst heq
              simp only [↓reduceIte]
              have hnot_i : ¬ T ⊆ seedBall G (outBoundary G T) i := fun hsub => by
                rcases Finset.card_pos.1 (by rw [hL.1.2.1]; omega : 0 < T.card) with ⟨x, hx⟩
                exact Finset.disjoint_left.1 (hT_disj_JB T hT i (by omega)) hx (hsub hx)
              have hnot_l : ¬ T ⊆ seedBall G (outBoundary G T) l := fun hsub => by
                rcases Finset.card_pos.1 (by rw [hL.1.2.1]; omega : 0 < T.card) with ⟨x, hx⟩
                exact Finset.disjoint_left.1 (hT_disj_JB T hT l (by omega)) hx (hsub hx)
              simp [ind, hnot_i, hnot_l]
            · simp only [heq, ↓reduceIte]
              have h1 : ind T T' i + ind T' T l ≤ 1 := by
                dsimp only [ind]
                split_ifs with hA hB
                · exact absurd ⟨hA, hB⟩ (hcross_excl T hT T' hT' i l hi1 (by omega) (by omega))
                · norm_num
                · norm_num
                · norm_num
              have h2 : ind T T' l + ind T' T i ≤ 1 := by
                dsimp only [ind]
                split_ifs with hA hB
                · exact absurd ⟨hA, hB⟩ (hcross_excl T hT T' hT' l i (by omega) hi1 hli_sum)
                · norm_num
                · norm_num
                · norm_num
              have hlam1_pos : 0 < cycleCharge G w δ T := hL.2.2
              have hlam2_pos : 0 < cycleCharge G w δ T' := hL'.2.2
              have hlam1_le : cycleCharge G w δ T ≤ 1 := isLightCycle_charge_le_one hQ hw hδ_le hL
              have hlam2_le : cycleCharge G w δ T' ≤ 1 := isLightCycle_charge_le_one hQ hw hδ_le hL'
              have hsum2 : (ind T T' i + ind T T' l) + (ind T' T i + ind T' T l) ≤ 2 := by linarith
              have hprod_le : 2 * (cycleCharge G w δ T * cycleCharge G w δ T') ≤
                  cycleCharge G w δ T + cycleCharge G w δ T' := by nlinarith
              have hprod_nn : 0 ≤ cycleCharge G w δ T * cycleCharge G w δ T' :=
                mul_nonneg (le_of_lt hlam1_pos) (le_of_lt hlam2_pos)
              nlinarith
          have h2S_le : 2 * S_dbl ≤ ∑ T ∈ ℒ, ∑ T' ∈ ℒ,
              if T = T' then (0 : ℝ) else cycleCharge G w δ T + cycleCharge G w δ T' := by
            rw [h2S]
            exact Finset.sum_le_sum fun T hT => Finset.sum_le_sum fun T' hT' => hpair_le T hT T' hT'
          have hrhs_eq :
              (∑ T ∈ ℒ, ∑ T' ∈ ℒ,
                if T = T' then (0 : ℝ) else cycleCharge G w δ T + cycleCharge G w δ T') =
                2 * ∑ T ∈ ℒ, cycleCharge G w δ T * ((K - 1 : ℕ) : ℝ) := by
            have hsplit : ∀ T ∈ ℒ,
                (∑ T' ∈ ℒ, if T = T' then (0 : ℝ) else cycleCharge G w δ T + cycleCharge G w δ T') =
                  (∑ T' ∈ ℒ, if T = T' then (0 : ℝ) else cycleCharge G w δ T) +
                  (∑ T' ∈ ℒ, if T = T' then (0 : ℝ) else cycleCharge G w δ T') := by
              intro T _
              rw [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun T' _ => by split_ifs <;> ring
            rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
            have hpart1 :
                ∑ T ∈ ℒ, ∑ T' ∈ ℒ, (if T = T' then (0 : ℝ) else cycleCharge G w δ T) =
                  ∑ T ∈ ℒ, cycleCharge G w δ T * ((K - 1 : ℕ) : ℝ) := by
              refine Finset.sum_congr rfl fun T hT => ?_
              have hinner : ∑ T' ∈ ℒ, (if T = T' then (0 : ℝ) else cycleCharge G w δ T) =
                  ∑ _T' ∈ ℒ.erase T, cycleCharge G w δ T := by
                rw [← Finset.add_sum_erase _ _ hT]
                simp only [↓reduceIte, zero_add]
                refine Finset.sum_congr rfl fun T' hT' => by
                  have hne : T ≠ T' := (Finset.mem_erase.1 hT').1.symm
                  simp [hne]
              rw [hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hT, mul_comm]
            have hpart2 :
                ∑ T ∈ ℒ, ∑ T' ∈ ℒ, (if T = T' then (0 : ℝ) else cycleCharge G w δ T') =
                  ∑ T ∈ ℒ, cycleCharge G w δ T * ((K - 1 : ℕ) : ℝ) := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun T' hT' => ?_
              have hinner : ∑ T ∈ ℒ, (if T = T' then (0 : ℝ) else cycleCharge G w δ T') =
                  ∑ _T ∈ ℒ.erase T', cycleCharge G w δ T' := by
                rw [← Finset.add_sum_erase _ _ hT']
                simp only [↓reduceIte, zero_add]
                refine Finset.sum_congr rfl fun T hT => by
                  have hne : T ≠ T' := (Finset.mem_erase.1 hT).1
                  simp [hne]
              rw [hinner, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hT', mul_comm]
            rw [hpart1, hpart2]; ring
          change S_dbl ≤ _
          linarith
        -- Step 6: Combine charge upper bound with per-cycle scalar surplus.
        have hsub_le_surplus :
            ∑ x : V, w x * lightCharge G w q δ (puncturedOutBall G x (l - 1)) +
              ∑ x : V, w x * lightCharge G w q δ (puncturedOutBall G x (i - 1)) ≤
              ∑ T ∈ ℒ, wSet w T * ((q : ℝ) - 2 * (δ - wSet w (outBoundary G T))) := by
          rw [hcharge_swap (l - 1), hcharge_swap (i - 1), ← Finset.sum_add_distrib]
          have h1 :
              ∑ T ∈ ℒ, (cycleCharge G w δ T *
                  wSet w (Finset.univ.filter fun x : V => T ⊆ puncturedOutBall G x (l - 1)) +
                cycleCharge G w δ T *
                  wSet w (Finset.univ.filter fun x : V => T ⊆ puncturedOutBall G x (i - 1))) ≤
              ∑ T ∈ ℒ, (cycleCharge G w δ T *
                (2 * W - 2 * wSet w T - ((q + 2 : ℕ) : ℝ) * δ +
                  2 * (δ - wSet w (outBoundary G T)) + 2) +
                cycleCharge G w δ T *
                  (lightCharge G w q δ (seedBall G (outBoundary G T) (q - l)) +
                   lightCharge G w q δ (seedBall G (outBoundary G T) (q - i)))) := by
            refine Finset.sum_le_sum fun T hT => ?_
            have hL := (Finset.mem_filter.1 hT).2
            have hlam_nn : 0 ≤ cycleCharge G w δ T := le_of_lt hL.2.2
            have hCl := hC_bound T hT l hil le_rfl
            have hCi := hC_bound T hT i le_rfl hil
            have hml_mi : ((q - l + 1 : ℕ) : ℝ) + ((q - i + 1 : ℕ) : ℝ) = ((q + 2 : ℕ) : ℝ) := by
              have : (q - l + 1) + (q - i + 1) = q + 2 := by dsimp only [l, i]; omega
              exact_mod_cast this
            have hb_lt_D : wSet w (outBoundary G T) < ((q + 1 : ℕ) : ℝ) :=
              lt_of_lt_of_le (isLightCycle_boundary_lt_delta hw hδ_le hL) hδ_le
            have hpos_sum : max 0 (wSet w (outBoundary G T) - 2 * (l : ℝ)) +
                max 0 (wSet w (outBoundary G T) - 2 * (i : ℝ)) ≤ 2 := by
              have hli_r : (l : ℝ) + (i : ℝ) = (q : ℝ) := by exact_mod_cast hli_sum
              have hi_ge : (q : ℝ) - 1 ≤ 2 * (i : ℝ) := by
                have hnat : q ≤ 2 * i + 1 := by dsimp only [i]; omega
                have hcast : (q : ℝ) ≤ 2 * (i : ℝ) + 1 := by exact_mod_cast hnat
                linarith
              have hil_r : (i : ℝ) ≤ (l : ℝ) := by exact_mod_cast hil
              have hq1_r : ((q + 1 : ℕ) : ℝ) = (q : ℝ) + 1 := by push_cast; ring
              by_cases h1 : wSet w (outBoundary G T) ≤ 2 * (l : ℝ)
              · rw [max_eq_left (by linarith), zero_add]
                exact max_le (by norm_num) (by linarith)
              · rw [max_eq_right (by linarith), max_eq_right (by linarith)]
                linarith
            have hsum_C :
                wSet w (Finset.univ.filter fun x : V => T ⊆ puncturedOutBall G x (l - 1)) +
                  wSet w (Finset.univ.filter fun x : V => T ⊆ puncturedOutBall G x (i - 1)) ≤
                (2 * W - 2 * wSet w T - ((q + 2 : ℕ) : ℝ) * δ +
                  2 * (δ - wSet w (outBoundary G T)) + 2) +
                (lightCharge G w q δ (seedBall G (outBoundary G T) (q - l)) +
                 lightCharge G w q δ (seedBall G (outBoundary G T) (q - i))) := by
              nlinarith
            nlinarith
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
          rw [Finset.sum_add_distrib]
          have h2 :
              ∑ T ∈ ℒ, cycleCharge G w δ T *
                (2 * W - 2 * wSet w T - ((q + 2 : ℕ) : ℝ) * δ +
                  2 * (δ - wSet w (outBoundary G T)) + 2) +
              ∑ T ∈ ℒ, cycleCharge G w δ T * ((K - 1 : ℕ) : ℝ) ≤
              ∑ T ∈ ℒ, wSet w T * ((q : ℝ) - 2 * (δ - wSet w (outBoundary G T))) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun T hT => ?_
            have hL := (Finset.mem_filter.1 hT).2
            have hlam_pos : 0 < cycleCharge G w δ T := hL.2.2
            have hlam_le : cycleCharge G w δ T ≤ 1 := isLightCycle_charge_le_one hQ hw hδ_le hL
            have hlam_eq : cycleCharge G w δ T =
                δ - wSet w T + (δ - wSet w (outBoundary G T)) := by
              unfold cycleCharge; ring
            have hK_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
              rw [Nat.cast_sub hK1, Nat.cast_one]
            have hq2_cast : ((q + 2 : ℕ) : ℝ) = (q : ℝ) + 2 := by push_cast; ring
            have hstep_W :
                2 * W - 2 * wSet w T - ((q + 2 : ℕ) : ℝ) * δ +
                  2 * (δ - wSet w (outBoundary G T)) + 2 + ((K - 1 : ℕ) : ℝ) ≤
                ((q : ℝ) - 4) * δ + 2 * cycleCharge G w δ T + (K : ℝ) + 3 := by
              rw [hK_cast, hq2_cast]
              change W < (q : ℝ) * δ + 1 at hlt_W
              linarith
            have hsc := lightCycle_scalar_surplus hq3 hK1 hKq hδ_le
              (isLightCycle_wSet_ge hw hL) (isLightCycle_v_le_avg hQ hw hL)
              hlam_eq hlam_pos hlam_le
            nlinarith
          linarith
        -- Final contradiction: `q * δ * W + W ≤ W * W`, contradicting `W < q * δ + 1`.
        have hW_lt : W < (q : ℝ) * δ + 1 := hlt_W
        have hW_pos' : 0 < W := hW_pos
        have hWW : (q : ℝ) * δ * W + W ≤ W * W := by linarith
        nlinarith

/-- **UNCONDITIONAL ALL-`q ≥ 1` UNWEIGHTED SUBDIAGONAL ORDER THEOREM (`1 ≤ d ≤ q + 1`, ZERO Finite Cases):**
For EVERY `q ≥ 1`, `1 ≤ d ≤ q + 1`, and nonempty finite `QFree G q` digraph `G` with
`∀ v, d ≤ outDeg G v`: `q * d + 1 ≤ Fintype.card V`. -/
theorem girth_subdiagonal_order_allQ [Nonempty V] (G : Digraph V) {q d : ℕ}
    (hq : 1 ≤ q) (hd1 : 1 ≤ d) (hdq : d ≤ q + 1) (hQ : QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v) :
    q * d + 1 ≤ Fintype.card V := by
  have hδ_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hδ_le : (d : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast hdq
  have hdeg_w : ∀ v : V, (d : ℝ) ≤ wOutDeg G (fun _ => (1 : ℝ)) v := fun v => by
    have hv : (d : ℝ) ≤ (outDeg G v : ℝ) := by exact_mod_cast hdeg v
    simpa [wOutDeg, wSet, outDeg] using hv
  have h := realWeighted_subdiagonal_order_allQ G hq hQ (w := fun _ => (1 : ℝ))
    (fun _ => le_rfl) hδ_pos hδ_le hdeg_w
  have htot : totalWeight (fun _ : V => (1 : ℝ)) = (Fintype.card V : ℝ) := by
    simp [totalWeight, wSet]
  rw [htot] at h
  exact_mod_cast (show ((q * d + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) by push_cast; linarith)

/-- **Sharp All-`s` Subdiagonal Layered-Power Ball Pullback (`1 ≤ q / t`, `|V| ≤ s * (s + 1)`):**
For EVERY nonempty finite `QFree G q` digraph and step radius `t` with `1 ≤ q / t`, whenever
`Fintype.card V ≤ (q / t) * ((q / t) + 1)`, there exists a vertex `v` with
`(puncturedOutBall G v t).card ≤ (Fintype.card V - 1) / (q / t)`. -/
theorem layered_power_sharp_ball_bound_subdiagonal_allS [Nonempty V] (G : Digraph V) {q t : ℕ}
    (hQ : QFree G q) (hs : 1 ≤ q / t) (hn : Fintype.card V ≤ (q / t) * ((q / t) + 1)) :
    ∃ v : V, (puncturedOutBall G v t).card ≤ (Fintype.card V - 1) / (q / t) := by
  let s : ℕ := q / t
  have hs_pos : 0 < s := by omega
  rcases exists_eq_minPuncturedOutBallCard G t with ⟨v, hv⟩
  refine ⟨v, ?_⟩
  change (outBall G v t \ {v}).card ≤ (Fintype.card V - 1) / s
  rw [hv]
  let r := minPuncturedOutBallCard G t
  change r ≤ (Fintype.card V - 1) / s
  rcases Nat.eq_zero_or_pos r with hr0 | hrpos
  · simp [hr0]
  · have hQpow : QFree (digraphPower G t) s := digraphPower_qFree_div G hQ
    have hdeg_r : ∀ u : V, r ≤ outDeg (digraphPower G t) u := minPuncturedOutBallCard_le_outDeg G t
    have hr_le : r ≤ s + 1 := by
      by_contra hgt
      have hdeg_s : ∀ u : V, s + 1 ≤ outDeg (digraphPower G t) u :=
        fun u => le_trans (by omega) (hdeg_r u)
      have hord := girth_subdiagonal_order_allQ (digraphPower G t) hs (by omega) le_rfl hQpow hdeg_s
      change s * (s + 1) + 1 ≤ Fintype.card V at hord
      change Fintype.card V ≤ s * (s + 1) at hn
      omega
    have hord := girth_subdiagonal_order_allQ (digraphPower G t) hs hrpos hr_le hQpow hdeg_r
    change s * r + 1 ≤ Fintype.card V at hord
    have hmul : r * s ≤ Fintype.card V - 1 := by
      rw [Nat.mul_comm]; omega
    exact (Nat.le_div_iff_mul_le hs_pos).2 hmul

end SubdiagonalUnconditional

/-! ## Section 5: Exact Out-Prime Sharpness Witness (`q ≥ 2`, `q + 1 < δ ≤ q + 2`) -/

section OutPrimeSharpness

/-- Vertex type for the exact out-prime radius-`2` sharpness witness at parameter `q ≥ 2`:
root `o`, directed `(q + 1)`-cycle `cyc i`, exits `b` and `c`, and return tail `tail m`
(`0 ≤ m < q - 1`, corresponding to `x_1, ..., x_{q-1}` with `x_q = root`). -/
inductive SharpVert (q : ℕ) : Type
  | root : SharpVert q
  | cyc : Fin (q + 1) → SharpVert q
  | b : SharpVert q
  | c : SharpVert q
  | tail : Fin (q - 1) → SharpVert q
  deriving DecidableEq

/-- Explicit equivalence witnessing `Fintype (SharpVert q)`. -/
def sharpVertEquiv (q : ℕ) :
    SharpVert q ≃ Unit ⊕ Fin (q + 1) ⊕ Unit ⊕ Unit ⊕ Fin (q - 1) where
  toFun
    | .root => Sum.inl ()
    | .cyc i => Sum.inr (Sum.inl i)
    | .b => Sum.inr (Sum.inr (Sum.inl ()))
    | .c => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
    | .tail m => Sum.inr (Sum.inr (Sum.inr (Sum.inr m)))
  invFun
    | Sum.inl () => .root
    | Sum.inr (Sum.inl i) => .cyc i
    | Sum.inr (Sum.inr (Sum.inl ())) => .b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl ()))) => .c
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr m))) => .tail m
  left_inv := fun v => by cases v <;> rfl
  right_inv := fun x => by
    rcases x with ⟨⟩ | i | ⟨⟩ | ⟨⟩ | m <;> rfl

instance instFintypeSharpVert (q : ℕ) : Fintype (SharpVert q) :=
  Fintype.ofEquiv _ (sharpVertEquiv q).symm

/-- Return target `x_2` (`root` when `q = 2`, `tail ⟨1, _⟩` when `q ≥ 3`). -/
def sharpX2 (q : ℕ) : SharpVert q :=
  if h : 1 < q - 1 then SharpVert.tail ⟨1, h⟩ else SharpVert.root

/-- Next vertex along the return tail `x_h → x_{h+1}` (with `x_q = root`). -/
def sharpTailNext {q : ℕ} (m : Fin (q - 1)) : SharpVert q :=
  if h : m.1 + 1 < q - 1 then SharpVert.tail ⟨m.1 + 1, h⟩ else SharpVert.root

/-- Exact out-prime radius-`2` sharpness digraph on `SharpVert q` (`q ≥ 2`). -/
def sharpDigraph (q : ℕ) (hq : 2 ≤ q) : Digraph (SharpVert q) where
  adj u v :=
    match u with
    | .root => ∃ i : Fin (q + 1), v = .cyc i
    | .cyc i =>
        v = .cyc ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ ∨
        v = .c ∨ (i.1 ≠ 0 ∧ v = .b)
    | .b => v = .c ∨ v = sharpX2 q
    | .c => v = .tail ⟨0, by omega⟩
    | .tail m => v = sharpTailNext m
  loopless u := by
    cases u with
    | root => rintro ⟨i, h⟩; cases h
    | cyc i =>
      rintro (h | h | ⟨_, h⟩)
      · have hmod : i.1 = (i.1 + 1) % (q + 1) := congrArg Fin.val (SharpVert.cyc.inj h)
        have hi := i.2
        by_cases hlast : i.1 + 1 = q + 1
        · rw [hlast, Nat.mod_self] at hmod; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · cases h
      · cases h
    | b =>
      rintro (h | h)
      · cases h
      · dsimp only [sharpX2] at h; split_ifs at h
    | c => intro h; cases h
    | tail m =>
      intro h
      dsimp only [sharpTailNext] at h
      split_ifs at h with hm
      have hval : m.1 = m.1 + 1 := congrArg Fin.val (SharpVert.tail.inj h)
      omega

/-- Continuous real weights `≥ 1` on `SharpVert q` for `q + 1 < δ ≤ q + 2`. -/
def sharpWeight (q : ℕ) (δ : ℝ) : SharpVert q → ℝ
  | .root => δ
  | .cyc i => if i.1 = 1 then 2 else 1
  | .b => 1
  | .c => δ - 2
  | .tail _ => δ

/-- Phase potential in `{0, ..., q}` certifying `QFree (sharpDigraph q hq) q`. -/
private def sharpPhase (q : ℕ) : SharpVert q → ℕ
  | .root => 0
  | .cyc _ => 1
  | .b => 2
  | .c => 2
  | .tail m => if m.1 = 0 then 2 else m.1 + 2

private lemma sharpDigraph_phase_step {q : ℕ} (hq : 2 ≤ q) {u v : SharpVert q}
    (h : (sharpDigraph q hq).adj u v) :
    (v = .root ∧ sharpPhase q u = q) ∨ (v ≠ .root ∧ sharpPhase q v ≤ sharpPhase q u + 1) := by
  cases u with
  | root =>
    rcases h with ⟨i, rfl⟩
    exact Or.inr ⟨(fun h => by cases h), by simp [sharpPhase]⟩
  | cyc i =>
    rcases h with rfl | rfl | ⟨_, rfl⟩ <;> exact Or.inr ⟨(fun h => by cases h), by simp [sharpPhase]⟩
  | b =>
    rcases h with rfl | rfl
    · exact Or.inr ⟨(fun h => by cases h), by simp [sharpPhase]⟩
    · dsimp only [sharpX2]
      split_ifs with hq3
      · exact Or.inr ⟨(fun h => by cases h), by simp [sharpPhase]⟩
      · exact Or.inl ⟨rfl, by simp [sharpPhase]; omega⟩
  | c =>
    rcases h with rfl
    exact Or.inr ⟨(fun h => by cases h), by simp [sharpPhase]⟩
  | tail m =>
    rcases h with rfl
    dsimp only [sharpTailNext]
    split_ifs with hm
    · refine Or.inr ⟨(fun h => by cases h), ?_⟩
      simp only [sharpPhase, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      split_ifs <;> omega
    · refine Or.inl ⟨rfl, ?_⟩
      simp only [sharpPhase]
      split_ifs <;> omega

private lemma sharpDigraph_walk_from_root_phase {q : ℕ} (hq : 2 ≤ q) :
    ∀ (k : ℕ) (v : SharpVert q),
      ReachIn (sharpDigraph q hq) k .root v →
      (∃ r : ℕ, 1 ≤ r ∧ r ≤ k ∧ ReachIn (sharpDigraph q hq) r .root .root) ∨
        sharpPhase q v ≤ k := by
  intro k
  induction k with
  | zero =>
    intro v h
    change SharpVert.root = v at h
    subst h
    exact Or.inr (by simp [sharpPhase])
  | succ k ih =>
    intro v h
    rcases (hasDirWalk_succ_iff_snoc (sharpDigraph q hq) .root v k).1 h with ⟨u, hru, huv⟩
    rcases ih u hru with ⟨r, hr1, hrk, hcyc⟩ | hph
    · exact Or.inl ⟨r, hr1, by omega, hcyc⟩
    · rcases sharpDigraph_phase_step hq huv with ⟨rfl, _⟩ | ⟨_, hstep⟩
      · exact Or.inl ⟨k + 1, by omega, le_rfl, h⟩
      · exact Or.inr (by omega)

/-- Every `sharpDigraph q hq` (`q ≥ 2`) is `QFree q`. -/
lemma sharpDigraph_qFree {q : ℕ} (hq : 2 ≤ q) : QFree (sharpDigraph q hq) q := by
  let G := sharpDigraph q hq
  -- First: no short closed walk from `root`.
  have hno_root : ∀ m : ℕ, 1 ≤ m → m ≤ q → ¬ ReachIn G m .root .root := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1 hmq hwalk
      rcases (hasDirWalk_succ_iff_snoc G .root .root (m - 1)).1 (by rwa [Nat.sub_add_cancel hm1])
        with ⟨u, hru, hur⟩
      rcases sharpDigraph_walk_from_root_phase hq (m - 1) u hru with ⟨r, hr1, hrle, hcyc⟩ | hph
      · exact ih r (by omega) hr1 (by omega) hcyc
      · rcases sharpDigraph_phase_step hq hur with ⟨_, hq_eq⟩ | ⟨hne, _⟩
        · omega
        · exact hne rfl
  -- Second: any closed walk avoiding `root` cannot visit `tail`, `c`, or `b`, so stays in `cyc`.
  have hcyc_only : ∀ {m : ℕ} {v : SharpVert q}, 1 ≤ m → m ≤ q → ReachIn G m v v →
      ∃ i : Fin (q + 1), v = .cyc i := by
    intro m v hm1 hmq hwalk
    have hno_hit_root : ∀ r : ℕ, r ≤ m → ∀ u : SharpVert q,
        ReachIn G r v u → ReachIn G (m - r) u v → u ≠ .root := by
      intro r hr u hvu huv heq
      subst heq
      have hcat := reachIn_trans huv hvu
      rw [show m - r + r = m by omega] at hcat
      exact hno_root m hm1 hmq hcat
    cases v with
    | root => exact absurd hwalk (hno_root m hm1 hmq)
    | cyc i => exact ⟨i, rfl⟩
    | b =>
      have htail_step : ∀ r : ℕ, r ≤ m → ∀ u : SharpVert q,
          ReachIn G r .b u → ReachIn G (m - r) u .b →
          (r = 0 ∧ u = .b) ∨ u = .c ∨ ∃ t : Fin (q - 1), u = .tail t := by
        intro r
        induction r with
        | zero => intro _ u h _; exact Or.inl ⟨rfl, h.symm⟩
        | succ r ih =>
          intro hr u hbu hub
          rcases (hasDirWalk_succ_iff_snoc G .b u r).1 hbu with ⟨w, hbw, hwu⟩
          have hwb : ReachIn G (m - r) w .b := by
            have := reachIn_trans ((hasDirWalk_one_iff G w u).2 hwu) hub
            rwa [show 1 + (m - (r + 1)) = m - r by omega] at this
          have hu_nr : u ≠ .root := hno_hit_root (r + 1) hr u hbu hub
          rcases ih (by omega) w hbw hwb with ⟨_, rfl⟩ | rfl | ⟨t, rfl⟩
          · dsimp only [G, sharpDigraph] at hwu
            rcases hwu with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · dsimp only [sharpX2] at hu_nr ⊢
              split_ifs at hu_nr ⊢ with hq3
              · exact Or.inr (Or.inr ⟨⟨1, hq3⟩, rfl⟩)
              · exact absurd rfl hu_nr
          · dsimp only [G, sharpDigraph] at hwu
            rcases hwu with rfl
            exact Or.inr (Or.inr ⟨⟨0, by omega⟩, rfl⟩)
          · dsimp only [G, sharpDigraph] at hwu
            rcases hwu with rfl
            dsimp only [sharpTailNext] at hu_nr ⊢
            split_ifs at hu_nr ⊢ with ht
            · exact Or.inr (Or.inr ⟨⟨t.1 + 1, ht⟩, rfl⟩)
            · exact absurd rfl hu_nr
      rcases htail_step m le_rfl .b hwalk (by simp [ReachIn]) with ⟨hm0, _⟩ | hbc | ⟨_, hbt⟩
      · omega
      · cases hbc
      · cases hbt
    | c =>
      have htail_step : ∀ r : ℕ, r ≤ m → ∀ u : SharpVert q,
          ReachIn G r .c u → ReachIn G (m - r) u .c →
          (r = 0 ∧ u = .c) ∨ ∃ t : Fin (q - 1), u = .tail t := by
        intro r
        induction r with
        | zero => intro _ u h _; exact Or.inl ⟨rfl, h.symm⟩
        | succ r ih =>
          intro hr u hcu huc
          rcases (hasDirWalk_succ_iff_snoc G .c u r).1 hcu with ⟨w, hcw, hwu⟩
          have hwc : ReachIn G (m - r) w .c := by
            have := reachIn_trans ((hasDirWalk_one_iff G w u).2 hwu) huc
            rwa [show 1 + (m - (r + 1)) = m - r by omega] at this
          have hu_nr : u ≠ .root := hno_hit_root (r + 1) hr u hcu huc
          rcases ih (by omega) w hcw hwc with ⟨_, rfl⟩ | ⟨t, rfl⟩
          · dsimp only [G, sharpDigraph] at hwu
            rcases hwu with rfl
            exact Or.inr ⟨⟨0, by omega⟩, rfl⟩
          · dsimp only [G, sharpDigraph] at hwu
            rcases hwu with rfl
            dsimp only [sharpTailNext] at hu_nr ⊢
            split_ifs at hu_nr ⊢ with ht
            · exact Or.inr ⟨⟨t.1 + 1, ht⟩, rfl⟩
            · exact absurd rfl hu_nr
      rcases htail_step m le_rfl .c hwalk (by simp [ReachIn]) with ⟨hm0, _⟩ | ⟨_, hct⟩
      · omega
      · cases hct
    | tail t₀ =>
      have htail_inc : ∀ r : ℕ, r ≤ m → ∀ u : SharpVert q,
          ReachIn G r (.tail t₀) u → ReachIn G (m - r) u (.tail t₀) →
          ∃ t : Fin (q - 1), u = .tail t ∧ t.1 = t₀.1 + r := by
        intro r
        induction r with
        | zero => intro _ u h _; exact ⟨t₀, h.symm, by omega⟩
        | succ r ih =>
          intro hr u htu hut
          rcases (hasDirWalk_succ_iff_snoc G (.tail t₀) u r).1 htu with ⟨w, htw, hwu⟩
          have hwt : ReachIn G (m - r) w (.tail t₀) := by
            have := reachIn_trans ((hasDirWalk_one_iff G w u).2 hwu) hut
            rwa [show 1 + (m - (r + 1)) = m - r by omega] at this
          have hu_nr : u ≠ .root := hno_hit_root (r + 1) hr u htu hut
          rcases ih (by omega) w htw hwt with ⟨t, rfl, ht_eq⟩
          dsimp only [G, sharpDigraph] at hwu
          rcases hwu with rfl
          dsimp only [sharpTailNext] at hu_nr ⊢
          split_ifs at hu_nr ⊢ with ht
          · exact ⟨⟨t.1 + 1, ht⟩, rfl, by simp; omega⟩
          · exact absurd rfl hu_nr
      rcases htail_inc m le_rfl (.tail t₀) hwalk (by simp [ReachIn]) with ⟨t, ht_eq, hval⟩
      have := congrArg Fin.val (SharpVert.tail.inj ht_eq)
      omega
  -- Now finish `QFree G q`: every vertex on a short closed walk must be `cyc`,
  -- and each `cyc` step increments the index by `1 mod (q + 1)`.
  intro m hm1 hmq ⟨v₀, hwalk⟩
  have hcyc_walk : ∀ r : ℕ, r ≤ m → ∀ u : SharpVert q,
      ReachIn G r v₀ u → ReachIn G (m - r) u v₀ →
      ∃ i₀ i : Fin (q + 1), v₀ = .cyc i₀ ∧ u = .cyc i ∧ i.1 = (i₀.1 + r) % (q + 1) := by
    intro r
    induction r with
    | zero =>
      intro _ u h0 _
      rcases hcyc_only hm1 hmq hwalk with ⟨i₀, rfl⟩
      change SharpVert.cyc i₀ = u at h0
      exact ⟨i₀, i₀, rfl, h0.symm, by simp [Nat.mod_eq_of_lt i₀.2]⟩
    | succ r ih =>
      intro hr u hvu huv
      rcases (hasDirWalk_succ_iff_snoc G v₀ u r).1 hvu with ⟨w, hvw, hwu⟩
      have hwv : ReachIn G (m - r) w v₀ := by
        have := reachIn_trans ((hasDirWalk_one_iff G w u).2 hwu) huv
        rwa [show 1 + (m - (r + 1)) = m - r by omega] at this
      rcases ih (by omega) w hvw hwv with ⟨i₀, iw, hv₀_eq, rfl, hiw⟩
      have hu_cyc : ∃ iu : Fin (q + 1), u = .cyc iu := by
        have hcat := reachIn_trans huv hvu
        rw [show m - (r + 1) + (r + 1) = m by omega] at hcat
        exact hcyc_only hm1 hmq hcat
      rcases hu_cyc with ⟨iu, rfl⟩
      dsimp only [G, sharpDigraph] at hwu
      rcases hwu with h1 | h2 | ⟨_, h3⟩
      · have hiu : iu.1 = (iw.1 + 1) % (q + 1) := congrArg Fin.val (SharpVert.cyc.inj h1)
        refine ⟨i₀, iu, hv₀_eq, rfl, ?_⟩
        rw [hiu, hiw, Nat.mod_add_mod, Nat.add_assoc]
      · cases h2
      · cases h3
  rcases hcyc_walk m le_rfl v₀ hwalk (by simp [ReachIn]) with ⟨i₀, i₁, hv₀, hv₁, hmod⟩
  have hEq : i₀.1 = i₁.1 := congrArg Fin.val (SharpVert.cyc.inj (hv₀.symm.trans hv₁))
  rw [← hEq] at hmod
  have hi₀ := i₀.2
  by_cases hlt : i₀.1 + m < q + 1
  · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
  · have hsub : i₀.1 + m - (q + 1) < q + 1 := by omega
    rw [show i₀.1 + m = (i₀.1 + m - (q + 1)) + (q + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hsub] at hmod
    omega

/-- Every `sharpDigraph q hq` (`q ≥ 2`) is out-prime (`IsOutPrime`). -/
lemma sharpDigraph_isOutPrime {q : ℕ} (hq : 2 ≤ q) : IsOutPrime (sharpDigraph q hq) := by
  let G := sharpDigraph q hq
  -- First note `G` is strongly connected: every vertex reaches `root` and `root` reaches every vertex.
  have hroot_reach : ∀ v : SharpVert q, ∃ k : ℕ, ReachIn G k .root v := by
    have htail_r : ∀ n : ℕ, (hn : n < q - 1) → ∃ k : ℕ, ReachIn G k .root (.tail ⟨n, hn⟩) := by
      intro n
      induction n with
      | zero =>
        intro hn
        refine ⟨3, .cyc ⟨0, Nat.succ_pos q⟩, ⟨⟨0, Nat.succ_pos q⟩, rfl⟩,
          .c, Or.inr (Or.inl rfl), .tail ⟨0, hn⟩, rfl, rfl⟩
      | succ n ih =>
        intro hn
        rcases ih (by omega) with ⟨k, hk⟩
        refine ⟨k + 1, hasDirWalk_snoc G hk ?_⟩
        show SharpVert.tail ⟨n + 1, hn⟩ = sharpTailNext ⟨n, by omega⟩
        simp [sharpTailNext, hn]
    intro v
    cases v with
    | root => exact ⟨0, rfl⟩
    | cyc i => exact ⟨1, .cyc i, ⟨i, rfl⟩, rfl⟩
    | b =>
      refine ⟨2, .cyc ⟨1, by omega⟩, ⟨⟨1, by omega⟩, rfl⟩,
        .b, Or.inr (Or.inr ⟨by simp, rfl⟩), rfl⟩
    | c =>
      refine ⟨2, .cyc ⟨0, Nat.succ_pos q⟩, ⟨⟨0, Nat.succ_pos q⟩, rfl⟩,
        .c, Or.inr (Or.inl rfl), rfl⟩
    | tail m => exact htail_r m.1 m.2
  have hreach_root : ∀ v : SharpVert q, ∃ k : ℕ, ReachIn G k v .root := by
    have htail_to : ∀ d : ℕ, ∀ m : Fin (q - 1), q - 1 - m.1 = d →
        ∃ k : ℕ, ReachIn G k (.tail m) .root := by
      intro d
      induction d with
      | zero => intro m hm; have := m.2; omega
      | succ d ih =>
        intro m hm
        by_cases hlast : m.1 + 1 < q - 1
        · rcases ih ⟨m.1 + 1, hlast⟩ (by dsimp only; omega) with ⟨k, hk⟩
          refine ⟨k + 1, .tail ⟨m.1 + 1, hlast⟩, ?_, hk⟩
          show SharpVert.tail ⟨m.1 + 1, hlast⟩ = sharpTailNext m
          simp [sharpTailNext, hlast]
        · refine ⟨1, .root, ?_, rfl⟩
          show SharpVert.root = sharpTailNext m
          simp [sharpTailNext, hlast]
    intro v
    cases v with
    | root => exact ⟨0, rfl⟩
    | tail m => exact htail_to (q - 1 - m.1) m rfl
    | c =>
      rcases htail_to (q - 1 - 0) ⟨0, by omega⟩ rfl with ⟨k, hk⟩
      exact ⟨k + 1, .tail ⟨0, by omega⟩, rfl, hk⟩
    | b =>
      rcases htail_to (q - 1 - 0) ⟨0, by omega⟩ rfl with ⟨k, hk⟩
      exact ⟨k + 2, .c, Or.inl rfl, .tail ⟨0, by omega⟩, rfl, hk⟩
    | cyc i =>
      rcases htail_to (q - 1 - 0) ⟨0, by omega⟩ rfl with ⟨k, hk⟩
      exact ⟨k + 2, .c, Or.inr (Or.inl rfl), .tail ⟨0, by omega⟩, rfl, hk⟩
  -- Suppose `IsOutModule G M`.
  intro M ⟨hM2, hM_ssub, hM_mod⟩
  have hM_adj : ∀ u ∈ M, ∀ v ∈ M, ∀ w : SharpVert q, w ∉ M → (G.adj u w ↔ G.adj v w) := by
    intro u hu v hv w hwM
    have hmem := Finset.ext_iff.1 (hM_mod u hu v hv) w
    simp only [Finset.mem_sdiff, Digraph.mem_outN, Finset.mem_singleton, exists_eq_left,
      hwM, not_false_eq_true, and_true] at hmem
    exact hmem
  have hM_ne : M.Nonempty := Finset.card_pos.1 (by omega)
  have hex_ne : ∀ x : SharpVert q, ∃ y ∈ M, y ≠ x := fun x => by
    rcases Finset.one_lt_card.1 hM2 with ⟨a, ha, y, hy, hay⟩
    by_cases hax : a = x
    · exact ⟨y, hy, fun hyx => hay (hax.trans hyx.symm)⟩
    · exact ⟨a, ha, hax⟩
  have hMc_ne : (Finset.univ \ M).Nonempty := by
    rcases Finset.exists_of_ssubset hM_ssub with ⟨y, _, hyM⟩
    exact ⟨y, Finset.mem_sdiff.2 ⟨Finset.mem_univ y, hyM⟩⟩
  -- By strong connectivity, `M` has an outgoing edge to some `e ∉ M`, which is then a common exit.
  have hex_exit : ∃ e : SharpVert q, e ∉ M ∧ ∀ u ∈ M, G.adj u e := by
    rcases hM_ne with ⟨u₀, hu₀M⟩
    rcases hMc_ne with ⟨v₀, hv₀⟩
    have hv₀_notM : v₀ ∉ M := (Finset.mem_sdiff.1 hv₀).2
    rcases hreach_root u₀ with ⟨k₁, h1⟩
    rcases hroot_reach v₀ with ⟨k₂, h2⟩
    have hwalk : ReachIn G (k₁ + k₂) u₀ v₀ := reachIn_trans h1 h2
    have hex_step : ∀ k : ℕ, ∀ a y : SharpVert q, a ∈ M → y ∉ M → ReachIn G k a y →
        ∃ x ∈ M, ∃ e : SharpVert q, e ∉ M ∧ G.adj x e := by
      intro k
      induction k with
      | zero => intro a y ha hy h; exact absurd (h ▸ ha) hy
      | succ k ih =>
        intro a y ha hy ⟨w, haw, hwy⟩
        by_cases hwM : w ∈ M
        · exact ih w y hwM hy hwy
        · exact ⟨a, ha, w, hwM, haw⟩
    rcases hex_step (k₁ + k₂) u₀ v₀ hu₀M hv₀_notM hwalk with ⟨x, hxM, e, heM, hxe⟩
    exact ⟨e, heM, fun u huM => (hM_adj x hxM u huM e heM).1 hxe⟩
  rcases hex_exit with ⟨e, heM, hall_e⟩
  have hsep : ∀ u ∈ M, ∀ v ∈ M, ∀ w : SharpVert q, w ∉ M → G.adj u w → ¬ G.adj v w → False :=
    fun u hu v hv w hwM huw hnvw => hnvw ((hM_adj u hu v hv w hwM).1 huw)
  -- Helper: no subset `M ⊆ {cyc i}` of size `≥ 2` can be an out-module.
  have hno_cyc_sub : (∀ u ∈ M, ∃ i : Fin (q + 1), u = .cyc i) → False := by
    intro hsub_cyc
    have hclosed : ∀ i : Fin (q + 1), SharpVert.cyc i ∈ M →
        SharpVert.cyc ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ ∈ M := by
      intro i hiM
      by_contra hnext
      rcases hex_ne (.cyc i) with ⟨v, hvM, hne_vi⟩
      rcases hsub_cyc v hvM with ⟨j, rfl⟩
      have hne_ji : j.1 ≠ i.1 := fun h => hne_vi (congrArg SharpVert.cyc (Fin.ext h))
      refine hsep (.cyc i) hiM (.cyc j) hvM
        (.cyc ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) hnext (Or.inl rfl) ?_
      rintro (h1 | h2 | ⟨_, h3⟩)
      · have hmod : (1 + i.1) % (q + 1) = (1 + j.1) % (q + 1) := by
          simpa [Nat.add_comm] using congrArg Fin.val (SharpVert.cyc.inj h1)
        exact hne_ji (nat_add_mod_left_inj i.2 j.2 hmod).symm
      · cases h2
      · cases h3
    rcases hM_ne with ⟨u₀, hu₀M⟩
    rcases hsub_cyc u₀ hu₀M with ⟨i₀, rfl⟩
    have hall_cyc : ∀ r : ℕ,
        SharpVert.cyc ⟨(i₀.1 + r) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ ∈ M := by
      intro r
      induction r with
      | zero => simpa [Nat.mod_eq_of_lt i₀.2] using hu₀M
      | succ r ih =>
        have h := hclosed _ ih
        simpa [Nat.mod_add_mod, Nat.add_assoc] using h
    have h0M : SharpVert.cyc ⟨0, Nat.succ_pos q⟩ ∈ M := by
      have h := hall_cyc (q + 1 - i₀.1)
      have hmod : (i₀.1 + (q + 1 - i₀.1)) % (q + 1) = 0 := by
        rw [show i₀.1 + (q + 1 - i₀.1) = q + 1 by omega, Nat.mod_self]
      simpa [hmod] using h
    have h1M : SharpVert.cyc ⟨1, by omega⟩ ∈ M := by
      have := hclosed ⟨0, Nat.succ_pos q⟩ h0M
      simpa [Nat.mod_eq_of_lt (by omega : 1 < q + 1)] using this
    have hb_notM : SharpVert.b ∉ M := fun hbM => by
      rcases hsub_cyc .b hbM with ⟨_, h⟩; cases h
    refine hsep (.cyc ⟨1, by omega⟩) h1M (.cyc ⟨0, Nat.succ_pos q⟩) h0M .b hb_notM
      (Or.inr (Or.inr ⟨by simp, rfl⟩)) ?_
    rintro (h1 | h2 | ⟨h3, _⟩)
    · cases h1
    · cases h2
    · exact h3 rfl
  -- Case split on the common exit `e ∉ M`.
  cases e with
  | root =>
    have hc_notM : SharpVert.c ∉ M := fun hcM => by
      have h := hall_e .c hcM; cases h
    rcases Finset.one_lt_card.1 hM2 with ⟨u, huM, v, hvM, hne_uv⟩
    have hmem_in : ∀ w ∈ M, w = .b ∨ w = .tail ⟨q - 2, by omega⟩ := by
      intro w hwM
      have h := hall_e w hwM
      cases w with
      | root => rcases h with ⟨_, h⟩; cases h
      | cyc i => rcases h with h | h | ⟨_, h⟩ <;> cases h
      | b => exact Or.inl rfl
      | c => cases h
      | tail m =>
        dsimp only [G, sharpDigraph, sharpTailNext] at h
        split_ifs at h with hm
        right; congr 1; apply Fin.ext; dsimp only; have := m.2; omega
    rcases hmem_in u huM with rfl | rfl <;> rcases hmem_in v hvM with rfl | rfl
    · exact hne_uv rfl
    · refine hsep .b huM (.tail ⟨q - 2, by omega⟩) hvM .c hc_notM (Or.inl rfl) ?_
      intro h; dsimp only [G, sharpDigraph, sharpTailNext] at h; split_ifs at h
    · refine hsep .b hvM (.tail ⟨q - 2, by omega⟩) huM .c hc_notM (Or.inl rfl) ?_
      intro h; dsimp only [G, sharpDigraph, sharpTailNext] at h; split_ifs at h
    · exact hne_uv rfl
  | cyc j =>
    have hc_notM : SharpVert.c ∉ M := fun hcM => by
      have h := hall_e .c hcM; cases h
    rcases Finset.one_lt_card.1 hM2 with ⟨u, huM, v, hvM, hne_uv⟩
    let jprev : Fin (q + 1) := ⟨(j.1 + q) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
    have hmem_in : ∀ w ∈ M, w = .root ∨ w = .cyc jprev := by
      intro w hwM
      have h := hall_e w hwM
      cases w with
      | root => exact Or.inl rfl
      | cyc i =>
        rcases h with h1 | h2 | ⟨_, h3⟩
        · have hmod := congrArg Fin.val (SharpVert.cyc.inj h1)
          dsimp only at hmod
          have h1mod : (1 + i.1) % (q + 1) = (1 + jprev.1) % (q + 1) := by
            dsimp only [jprev]
            rw [Nat.add_comm 1 i.1, ← hmod, Nat.add_mod_mod,
              show 1 + (j.1 + q) = j.1 + (q + 1) by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt j.2]
          right; exact congrArg SharpVert.cyc (Fin.ext (nat_add_mod_left_inj i.2 jprev.2 h1mod))
        · cases h2
        · cases h3
      | b =>
        dsimp only [G, sharpDigraph] at h
        rcases h with h | h
        · cases h
        · dsimp only [sharpX2] at h; split_ifs at h
      | c => cases h
      | tail m => dsimp only [G, sharpDigraph, sharpTailNext] at h; split_ifs at h
    rcases hmem_in u huM with rfl | rfl <;> rcases hmem_in v hvM with rfl | rfl
    · exact hne_uv rfl
    · refine hsep (.cyc jprev) hvM .root huM .c hc_notM (Or.inr (Or.inl rfl)) ?_
      rintro ⟨_, h⟩; cases h
    · refine hsep (.cyc jprev) huM .root hvM .c hc_notM (Or.inr (Or.inl rfl)) ?_
      rintro ⟨_, h⟩; cases h
    · exact hne_uv rfl
  | b =>
    refine hno_cyc_sub fun u huM => ?_
    have h := hall_e u huM
    cases u with
    | root => rcases h with ⟨_, h⟩; cases h
    | cyc i => exact ⟨i, rfl⟩
    | b =>
      dsimp only [G, sharpDigraph] at h
      rcases h with h | h
      · cases h
      · dsimp only [sharpX2] at h; split_ifs at h
    | c => cases h
    | tail m => dsimp only [G, sharpDigraph, sharpTailNext] at h; split_ifs at h
  | c =>
    have hx2_notM : sharpX2 q ∉ M := fun hx2M => by
      have h := hall_e (sharpX2 q) hx2M
      dsimp only [G, sharpDigraph, sharpX2] at h
      split_ifs at h with hq3
      · dsimp only [sharpTailNext] at h; split_ifs at h
      · rcases h with ⟨_, h⟩; cases h
    by_cases hbM : SharpVert.b ∈ M
    · rcases hex_ne .b with ⟨u, huM, hne_ub⟩
      have hu_cyc : ∃ i : Fin (q + 1), u = .cyc i := by
        have h := hall_e u huM
        cases u with
        | root => rcases h with ⟨_, h⟩; cases h
        | cyc i => exact ⟨i, rfl⟩
        | b => exact absurd rfl hne_ub
        | c => cases h
        | tail m => dsimp only [G, sharpDigraph, sharpTailNext] at h; split_ifs at h
      rcases hu_cyc with ⟨i, rfl⟩
      refine hsep .b hbM (.cyc i) huM (sharpX2 q) hx2_notM (Or.inr rfl) ?_
      intro h
      dsimp only [G, sharpDigraph, sharpX2] at h
      split_ifs at h <;> (rcases h with h1 | h2 | ⟨_, h3⟩ <;> cases ‹_›)
    · refine hno_cyc_sub fun u huM => ?_
      have h := hall_e u huM
      cases u with
      | root => rcases h with ⟨_, h⟩; cases h
      | cyc i => exact ⟨i, rfl⟩
      | b => exact absurd huM hbM
      | c => cases h
      | tail m => dsimp only [G, sharpDigraph, sharpTailNext] at h; split_ifs at h
  | tail t =>
    have hc_notM : SharpVert.c ∉ M := fun hcM => by
      have h := hall_e .c hcM
      have ht0 : t.1 = 0 := congrArg Fin.val (SharpVert.tail.inj h)
      rcases hex_ne .c with ⟨u, huM, hne_uc⟩
      have hu := hall_e u huM
      cases u with
      | root => rcases hu with ⟨_, hu⟩; cases hu
      | cyc i => rcases hu with hu | hu | ⟨_, hu⟩ <;> cases hu
      | b =>
        dsimp only [G, sharpDigraph] at hu
        rcases hu with hu | hu
        · cases hu
        · dsimp only [sharpX2] at hu; split_ifs at hu with hq3
          have hval := congrArg Fin.val (SharpVert.tail.inj hu); dsimp only at hval; omega
      | c => exact hne_uc rfl
      | tail m =>
        dsimp only [G, sharpDigraph, sharpTailNext] at hu; split_ifs at hu with hm
        have hval := congrArg Fin.val (SharpVert.tail.inj hu); dsimp only at hval; omega
    rcases Finset.one_lt_card.1 hM2 with ⟨u, huM, v, hvM, hne_uv⟩
    have hmem_in : ∀ w ∈ M, w = .b ∨ ∃ m : Fin (q - 1), w = .tail m ∧ m.1 + 1 = t.1 := by
      intro w hwM
      have h := hall_e w hwM
      cases w with
      | root => rcases h with ⟨_, h⟩; cases h
      | cyc i => rcases h with h | h | ⟨_, h⟩ <;> cases h
      | b => exact Or.inl rfl
      | c => exact absurd hwM hc_notM
      | tail m =>
        dsimp only [G, sharpDigraph, sharpTailNext] at h
        split_ifs at h with hm
        exact Or.inr ⟨m, rfl, (congrArg Fin.val (SharpVert.tail.inj h)).symm⟩
    rcases hmem_in u huM with rfl | ⟨m₁, rfl, hm₁⟩ <;> rcases hmem_in v hvM with rfl | ⟨m₂, rfl, hm₂⟩
    · exact hne_uv rfl
    · refine hsep .b huM (.tail m₂) hvM .c hc_notM (Or.inl rfl) ?_
      intro h; dsimp only [G, sharpDigraph, sharpTailNext] at h; split_ifs at h
    · refine hsep .b hvM (.tail m₁) huM .c hc_notM (Or.inl rfl) ?_
      intro h; dsimp only [G, sharpDigraph, sharpTailNext] at h; split_ifs at h
    · exact hne_uv (congrArg SharpVert.tail (Fin.ext (by omega)))

/-- **Exact Out-Prime Sharpness Witness (`q ≥ 2`, `q + 1 < δ ≤ q + 2`):**
For EVERY `q ≥ 2` and EVERY real `δ` with `(q + 1 : ℝ) < δ ≤ (q + 2 : ℝ)`, the finite digraph
`sharpDigraph q hq` on `SharpVert q` with weights `sharpWeight q δ` is `QFree q`, out-prime,
satisfies `∀ v, 1 ≤ w v` and `∀ v, δ ≤ wOutDeg G w v`, yet fails radius-`2` ball growth:
`wSet w (puncturedOutBall G .root 2) < 2 * δ`. -/
theorem exists_outPrime_sharp_radius_two_witness {q : ℕ} (hq : 2 ≤ q) {δ : ℝ}
    (hδ_gt : ((q + 1 : ℕ) : ℝ) < δ) (hδ_le : δ ≤ ((q + 2 : ℕ) : ℝ)) :
    let G := sharpDigraph q hq
    let w := sharpWeight q δ
    QFree G q ∧ IsOutPrime G ∧ (∀ v : SharpVert q, (1 : ℝ) ≤ w v) ∧
      (∀ v : SharpVert q, δ ≤ wOutDeg G w v) ∧
      wSet w (puncturedOutBall G .root 2) < 2 * δ := by
  intro G w
  have hQ : QFree G q := sharpDigraph_qFree hq
  have hP : IsOutPrime G := sharpDigraph_isOutPrime hq
  have hδ3 : (3 : ℝ) < δ := by
    have h1 : (3 : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ q + 1)
    linarith
  have hw1 : ∀ v : SharpVert q, (1 : ℝ) ≤ w v := by
    intro v
    cases v with
    | root => simp only [w, sharpWeight]; linarith
    | cyc i => simp only [w, sharpWeight]; split_ifs <;> norm_num
    | b => simp only [w, sharpWeight]; norm_num
    | c => simp only [w, sharpWeight]; linarith
    | tail _ => simp only [w, sharpWeight]; linarith
  -- Sum of weights on the `(q + 1)`-cycle equals `q + 2`.
  let Tcyc : Finset (SharpVert q) := Finset.univ.image SharpVert.cyc
  have hTcyc_w : wSet w Tcyc = ((q + 2 : ℕ) : ℝ) := by
    unfold wSet Tcyc
    rw [Finset.sum_image (fun _ _ _ _ h => SharpVert.cyc.inj h)]
    have h1 : ∑ i : Fin (q + 1), w (.cyc i) =
        ∑ i : Fin (q + 1), ((1 : ℝ) + if i = ⟨1, by omega⟩ then 1 else 0) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [w, sharpWeight]
      by_cases hi1 : i.1 = 1
      · have heq : i = ⟨1, by omega⟩ := Fin.ext hi1
        simp [heq]; norm_num
      · have hne : i ≠ ⟨1, by omega⟩ := fun h => hi1 (congrArg Fin.val h)
        simp [hi1, hne]
    rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    push_cast; ring
  have hdeg : ∀ v : SharpVert q, δ ≤ wOutDeg G w v := by
    intro v
    cases v with
    | root =>
      have hout : G.outN {.root} = Tcyc := by
        ext y
        simp only [Digraph.mem_outN, Finset.mem_singleton, exists_eq_left, Tcyc, Finset.mem_image,
          Finset.mem_univ, true_and, G, sharpDigraph]
        exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
      unfold wOutDeg; rw [hout, hTcyc_w]; exact hδ_le
    | cyc i =>
      let nxt : SharpVert q := .cyc ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
      have hwb : w .b = 1 := rfl
      have hwc : w .c = δ - 2 := rfl
      by_cases hi0 : i.1 = 0
      · have hnxt1 : nxt = .cyc ⟨1, by omega⟩ := by
          dsimp only [nxt]; congr 1; apply Fin.ext
          simp [hi0, Nat.mod_eq_of_lt (by omega : 1 < q + 1)]
        have hsub : ({nxt, .c} : Finset (SharpVert q)) ⊆ G.outN {.cyc i} := by
          intro y hy
          rcases Finset.mem_insert.1 hy with rfl | hyc
          · exact G.mem_outN.2 ⟨.cyc i, Finset.mem_singleton_self _, Or.inl rfl⟩
          · rw [Finset.mem_singleton.1 hyc]
            exact G.mem_outN.2 ⟨.cyc i, Finset.mem_singleton_self _, Or.inr (Or.inl rfl)⟩
        have hle := DegeneratePeeling.wSet_mono hsub (fun x _ => le_trans zero_le_one (hw1 x))
        have hne : nxt ≠ .c := by dsimp only [nxt]; intro h; cases h
        have hwnxt : w nxt = 2 := by rw [hnxt1]; simp [w, sharpWeight]
        have hsum_pair : wSet w ({nxt, .c} : Finset (SharpVert q)) = w nxt + w .c := by
          unfold wSet; exact Finset.sum_pair hne
        change δ ≤ wSet w (G.outN {.cyc i})
        linarith
      · have hsub : ({nxt, .b, .c} : Finset (SharpVert q)) ⊆ G.outN {.cyc i} := by
          intro y hy
          rcases Finset.mem_insert.1 hy with rfl | hy2
          · exact G.mem_outN.2 ⟨.cyc i, Finset.mem_singleton_self _, Or.inl rfl⟩
          · rcases Finset.mem_insert.1 hy2 with rfl | hy3
            · exact G.mem_outN.2 ⟨.cyc i, Finset.mem_singleton_self _, Or.inr (Or.inr ⟨hi0, rfl⟩)⟩
            · rw [Finset.mem_singleton.1 hy3]
              exact G.mem_outN.2 ⟨.cyc i, Finset.mem_singleton_self _, Or.inr (Or.inl rfl)⟩
        have hle := DegeneratePeeling.wSet_mono hsub (fun x _ => le_trans zero_le_one (hw1 x))
        have h1 : nxt ∉ ({SharpVert.b, SharpVert.c} : Finset (SharpVert q)) := by
          simp [nxt]
        have h2 : (SharpVert.b : SharpVert q) ≠ .c := fun h => by cases h
        have hsum_tri : wSet w ({nxt, .b, .c} : Finset (SharpVert q)) = w nxt + (w .b + w .c) := by
          unfold wSet; rw [Finset.sum_insert h1, Finset.sum_pair h2]
        have hwnxt : 1 ≤ w nxt := hw1 nxt
        change δ ≤ wSet w (G.outN {.cyc i})
        linarith
    | b =>
      have hmem : sharpX2 q ∈ G.outN {.b} :=
        G.mem_outN.2 ⟨.b, Finset.mem_singleton_self _, Or.inr rfl⟩
      have hle : w (sharpX2 q) ≤ wOutDeg G w .b :=
        Finset.single_le_sum (fun x _ => le_trans zero_le_one (hw1 x)) hmem
      have hwx2 : w (sharpX2 q) = δ := by
        unfold sharpX2; split_ifs <;> rfl
      linarith
    | c =>
      have hmem : SharpVert.tail ⟨0, by omega⟩ ∈ G.outN {.c} :=
        G.mem_outN.2 ⟨.c, Finset.mem_singleton_self _, rfl⟩
      have hle : w (.tail ⟨0, by omega⟩) ≤ wOutDeg G w .c :=
        Finset.single_le_sum (fun x _ => le_trans zero_le_one (hw1 x)) hmem
      simpa [w, sharpWeight] using hle
    | tail m =>
      have hmem : sharpTailNext m ∈ G.outN {.tail m} :=
        G.mem_outN.2 ⟨.tail m, Finset.mem_singleton_self _, rfl⟩
      have hle : w (sharpTailNext m) ≤ wOutDeg G w (.tail m) :=
        Finset.single_le_sum (fun x _ => le_trans zero_le_one (hw1 x)) hmem
      have hwn : w (sharpTailNext m) = δ := by
        unfold sharpTailNext; split_ifs <;> rfl
      linarith
  -- Compute `puncturedOutBall G .root 2 ⊆ Tcyc ∪ {.b, .c}` and upper-bound its weight.
  have hH2_sub : puncturedOutBall G .root 2 ⊆ insert .b (insert .c Tcyc) := by
    intro y hy
    rcases mem_puncturedOutBall.1 hy with ⟨hyball, hne⟩
    rw [mem_outBall, dirDist_le_coe_iff] at hyball
    rcases hyball with ⟨r, hr, hwalk⟩
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases hr_cases with rfl | rfl | rfl
    · exact absurd hwalk.symm hne
    · rcases hwalk with ⟨z, ⟨i, rfl⟩, rfl⟩
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩))
    · rcases hwalk with ⟨z, ⟨i, rfl⟩, w', hzw', rfl⟩
      rcases hzw' with rfl | rfl | ⟨_, rfl⟩
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_self _ _
  have hb_not : SharpVert.b ∉ insert .c Tcyc := by
    simp [Tcyc]
  have hc_not : SharpVert.c ∉ Tcyc := by
    simp [Tcyc]
  have hH2_w : wSet w (puncturedOutBall G .root 2) < 2 * δ := by
    have hle := DegeneratePeeling.wSet_mono hH2_sub (fun x _ => le_trans zero_le_one (hw1 x))
    have hsum : wSet w (insert .b (insert .c Tcyc)) = w .b + w .c + wSet w Tcyc := by
      unfold wSet
      rw [Finset.sum_insert hb_not, Finset.sum_insert hc_not, add_assoc]
    rw [hsum, hTcyc_w] at hle
    have hq12 : ((q + 2 : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
    simp only [w, sharpWeight] at hle
    linarith
  exact ⟨hQ, hP, hw1, hdeg, hH2_w⟩

end OutPrimeSharpness

end DATG.Core.LightCycleCharge

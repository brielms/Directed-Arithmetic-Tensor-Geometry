/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.Bridges
import DATG.Targets.ES.IndegreeFive
import DATG.Targets.ES.AsymmetricIndegreeEight
import DATG.Targets.ES.ObligationPruning
import Mathlib.Tactic

/-!
# DATG.Targets.ES.AsymFiveAndWeightedDAG — Asymmetric-Only Pricing, Unrestricted `Δ⁻_asym ≤ 5 ⇒ 2q₂ ≤ n`, Weighted Max-DAG Bounds for `Δ⁻ ≤ 6, 7`, & 51-Vertex Obstruction

Machine-checked Lean 4.35 formalization of Astra #129 §§1–3 and §7.1 (arbitrary digons,
unbounded out-degrees, and zero forbidden cycles throughout):

1. **Asymmetric-Only Pricing & Global QK Trimming (§1, Eqs. (1)–(7)):**
   - Public decomposition record `MinQKDecomp` retaining `Q, P, priv, ex`, partition identity (1),
     and both full and asymmetric internal indegree bounds (2).
   - `protected_image_bound` (Eqs. (3)–(4)), `asym_pricing` (Eq. (5): `(k + 1) * E + k * τ + σ ≤ k * y`
     under asymmetric indegree at most `k` on `A` alone), `total_deg_pricing` (Eq. (6)), and
     `global_trim` (Eq. (7): `E* + τ* + |Z \ Q*| ≤ y` for EVERY quasi-kernel `Q*`).
2. **Parameterized Heavy-Target Lemma & Unrestricted Theorem 1 (§2, Eq. (8)):**
   - `heavy_target_on_subset`: parameterized two-color hole-rotation target on any `H₀` with
     `d⁻_{D^a[H₀]}(v) + w(v) ≤ 4`, holding for every independent direct cover.
   - `asymInDeg_le_five_es_qk_hr` and `asymInDeg_le_five_q2_le_half`:
     `Δ⁻_asym(D) ≤ 5 ⇒ 2 * q₂(D) ≤ |V|` with NO bound on total indegree `Δ⁻(D)`.
3. **Weighted Maximum Asymmetric DAG Exchange & Unconditional `Δ⁻ ≤ 6, 7` Bounds (§3, Eqs. (9)–(10)):**
   - `order_dag_expectation`, `maximum_weight_target_exchange`, forward-difference monotonicity,
     and the four unconditional headline theorems:
     * `deltaIn_le_six_q2_le_ten_nineteenths` (`Δ⁻ ≤ 6 ⇒ 19 * q₂ ≤ 10 * n`),
     * `deltaIn_le_seven_q2_le_nine_sixteenths` (`Δ⁻ ≤ 7 ⇒ 16 * q₂ ≤ 9 * n`),
     * `asymInDeg_le_six_q2_le_nine_seventeenths` (`Δ⁻_asym ≤ 6 ⇒ 17 * q₂ ≤ 9 * n`),
     * `asymInDeg_le_seven_q2_le_35_62` (`Δ⁻_asym ≤ 7 ⇒ 62 * q₂ ≤ 35 * n`).
4. **Exact 51-Vertex Single-Step Obstruction Witness (§7.1):**
   - `obstruction51_oriented_and_digon`: explicit oriented and digon `Fin 51` witnesses proving
     `Δ⁻ ≤ 6`, sink-free, `Q_ref` of size `26` (`2 * 26 = 52 = 51 + 1`), every local representative
     trial tying `|Q_new| = 26` and saturating (6) with `u' = 1`, while true `q₂ = 2`.
-/

namespace DATG.Targets.ES.AsymFiveAndWeightedDAG

open DATG.Core
open DATG.Core.Bridges
open DATG.Targets.ES.IndegreeFive
open DATG.Targets.ES.AsymmetricIndegreeEight
open DATG.Targets.ES.ObligationPruning
open scoped BigOperators Classical

/-! ## Section 1: Minimum-QK Decomposition, Asymmetric-Only Pricing & Global Trimming (§1) -/

section Section1

variable {V : Type*} [Fintype V]

/-- Full minimum-QK decomposition record retaining `Q`, inclusion-minimal `P ⊆ Q` with
`I(P) = I(Q)`, injective private predecessors `priv`, and exit assignment `ex : X → F`. -/
structure MinQKDecomp (D : HoleRotation.Digraph V) where
  Q : Finset V
  P : Finset V
  priv : V → V
  ex : V → V
  hQ : D.IsQuasiKernel 2 Q
  hQ_min : ∀ Q' : Finset V, D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card
  hPQ : P ⊆ Q
  hPA : D.inNbrsSet P = D.inNbrsSet Q
  hpriv_inj : Set.InjOn priv P
  hpriv_spec : ∀ p ∈ P, priv p ∈ D.inNbrsSet Q ∧ D.adj (priv p) p ∧ priv p ∉ D.inNbrsSet (P.erase p)
  hex_adj : ∀ x ∈ Q \ P, D.adj x (ex x)
  hex_F : ∀ x ∈ Q \ P, ex x ∈ Finset.univ \ D.closedIn Q

namespace MinQKDecomp

variable {D : HoleRotation.Digraph V} (d : MinQKDecomp D)

/-- First-layer predecessors `A = I(Q)`. -/
noncomputable def A : Finset V := D.inNbrsSet d.Q

/-- Second-layer remainder `F = V \ B(Q)`. -/
noncomputable def F : Finset V := Finset.univ \ D.closedIn d.Q

/-- Excess QK vertices `X = Q \ P`. -/
noncomputable def X : Finset V := d.Q \ d.P

/-- Assigned exit weight `w(v) = |{x ∈ X : ex x = v}|`. -/
noncomputable def w (v : V) : ℕ := (d.X.filter (fun x => d.ex x = v)).card

/-- Positive-weight targets `T = {v ∈ F : w(v) > 0}`. -/
noncomputable def T : Finset V := d.F.filter (fun v => 0 < d.w v)

/-- Zero-weight vertices `Z = F \ T`. -/
noncomputable def Z : Finset V := d.F \ d.T

/-- Heavy vertices `H = {v ∈ F : w(v) ≥ 2}`. -/
noncomputable def H : Finset V := d.F.filter (fun v => 2 ≤ d.w v)

/-- Excess predecessors `δ = |A| - |P|`. -/
noncomputable def δ : ℕ := d.A.card - d.P.card

/-- Budget `y = |Z| + δ`. -/
noncomputable def y : ℕ := d.Z.card + d.δ

/-- Total heavy load `L = ∑_{v ∈ T} (w(v) - 1)`. -/
noncomputable def L : ℕ := ∑ v ∈ d.T, (d.w v - 1)

/-- Directly covered positive targets `D₀(R₀) = T ∩ B_F(R₀)`. -/
noncomputable def D₀ (R₀ : Finset V) : Finset V := d.T ∩ D.closedInOn d.F R₀

/-- Directly covered excess weight `E(R₀) = ∑_{v ∈ D₀(R₀)} (w(v) - 1)`. -/
noncomputable def E (R₀ : Finset V) : ℕ := ∑ v ∈ d.D₀ R₀, (d.w v - 1)

/-- Directly absorbed positive targets `τ(R₀) = |T ∩ I_F(R₀)|`. -/
noncomputable def τ (R₀ : Finset V) : ℕ := (d.T ∩ D.inNbrsOnSet d.F R₀).card

/-- Positive targets absorbed by positive selections `σ(R₀) = |T ∩ I_F(R₀ ∩ T)|`. -/
noncomputable def σ (R₀ : Finset V) : ℕ := (d.T ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)).card

/-- Removed vertices of `P`: `U(R) = {p ∈ P : p → R}`. -/
noncomputable def U (R : Finset V) : Finset V := d.P.filter (fun p => ∃ r ∈ R, D.adj p r)

/-- Disabled first-layer vertices `H_A(R) = {a ∈ A : ∀ p ∈ P \ U(R), ¬(a → p)}`. -/
noncomputable def H_A (R : Finset V) : Finset V :=
  d.A.filter (fun a => ∀ p ∈ d.P \ d.U R, ¬ D.adj a p)

/-- Bad disabled vertices: those sending an arc to `R₀`. -/
noncomputable def Bad (R₀ : Finset V) : Finset V :=
  (d.H_A R₀).filter (fun a => ∃ r ∈ R₀, D.adj a r)

/-- Good disabled vertices: disabled vertices sending no arc to `R₀`. -/
noncomputable def Good (R₀ : Finset V) : Finset V :=
  d.H_A R₀ \ d.Bad R₀

lemma P_card_le_A_card : d.P.card ≤ d.A.card := by
  have hsub : d.P.image d.priv ⊆ d.A := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    exact (d.hpriv_spec p hp).1
  rw [← Finset.card_image_of_injOn d.hpriv_inj]
  exact Finset.card_le_card hsub

lemma disjoint_Q_A : Disjoint d.Q d.A := Finset.disjoint_left.mpr fun q hqQ hqA => by
  rcases (Finset.mem_filter.mp hqA).2 with ⟨q', hq'Q, hqq'⟩
  exact d.hQ.2.1 q hqQ q' hq'Q hqq'

lemma disjoint_F_Q : Disjoint d.F d.Q := Finset.disjoint_left.mpr fun _ hvF hvQ =>
  (Finset.mem_sdiff.mp hvF).2 (D.mem_closedIn.mpr (Or.inl hvQ))

lemma disjoint_F_A : Disjoint d.F d.A := Finset.disjoint_left.mpr fun v hvF hvA => by
  rcases (Finset.mem_filter.mp hvA).2 with ⟨q, hqQ, hvq⟩
  exact (Finset.mem_sdiff.mp hvF).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hqQ, hvq⟩))

lemma F_no_adj_Q : ∀ v ∈ d.F, ∀ q ∈ d.Q, ¬ D.adj v q := fun _ hvF q hqQ hvq =>
  (Finset.mem_sdiff.mp hvF).2 (D.mem_closedIn.mpr (Or.inr ⟨q, hqQ, hvq⟩))

lemma F_exists_exit_A : ∀ v ∈ d.F, ∃ a ∈ d.A, D.adj v a := by
  intro v hvF
  have hvNotB : v ∉ D.closedIn d.Q := (Finset.mem_sdiff.mp hvF).2
  have hv2 : v ∈ D.iterClosedIn 2 d.Q := d.hQ.2.2 (Finset.mem_univ v)
  rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.iterClosedIn_one, D.mem_closedIn] at hv2
  rcases hv2 with hv1 | ⟨u, hu1, hvu⟩
  · exact False.elim (hvNotB hv1)
  · rcases D.mem_closedIn.mp hu1 with huQ | ⟨q, hqQ, huq⟩
    · exact False.elim (d.F_no_adj_Q v hvF u huQ hvu)
    · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨q, hqQ, huq⟩⟩, hvu⟩

lemma H_subset_T : d.H ⊆ d.T := fun v hv =>
  Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hv).1, by have := (Finset.mem_filter.mp hv).2; omega⟩

lemma T_subset_F : d.T ⊆ d.F := Finset.filter_subset _ d.F

lemma H_subset_F : d.H ⊆ d.F := Finset.filter_subset _ d.F

lemma Z_subset_F : d.Z ⊆ d.F := Finset.sdiff_subset

lemma disjoint_T_Z : Disjoint d.T d.Z := Finset.disjoint_sdiff

lemma sum_w_T : ∑ v ∈ d.T, d.w v = d.X.card := by
  have hpart : d.T.biUnion (fun v => d.X.filter (fun x => d.ex x = v)) = d.X := by
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_filter, T, X]
    constructor
    · rintro ⟨_, _, hxX, _⟩; exact hxX
    · intro hxX
      exact ⟨d.ex x, ⟨d.hex_F x hxX, Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxX, rfl⟩⟩⟩,
        hxX, rfl⟩
  have hdisj : Set.PairwiseDisjoint (↑d.T : Set V) (fun v => d.X.filter (fun x => d.ex x = v)) :=
    fun v₁ _ v₂ _ hne => Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  change ∑ v ∈ d.T, (d.X.filter (fun x => d.ex x = v)).card = d.X.card
  rw [← Finset.card_biUnion hdisj, hpart]

/-- Partition identity (1b): `|Q| = |P| + ∑_{v ∈ T} w(v)`. -/
lemma Q_card_eq : d.Q.card = d.P.card + ∑ v ∈ d.T, d.w v := by
  rw [d.sum_w_T]
  have h1 := Finset.card_sdiff_of_subset d.hPQ
  have h2 := Finset.card_le_card d.hPQ
  change d.Q.card = d.P.card + (d.Q \ d.P).card
  omega

/-- Partition identity (1a): `n + L = 2 |Q| + y` (equivalently `n - 2 |Q| = y - L`). -/
lemma partition_eq : Fintype.card V + d.L = 2 * d.Q.card + d.y := by
  have hX_split : d.L + d.T.card = d.X.card := by
    have h1 : ∑ v ∈ d.T, (d.w v - 1) + ∑ _v ∈ d.T, 1 = ∑ v ∈ d.T, d.w v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hvT => ?_
      have hw1 : 1 ≤ d.w v := (Finset.mem_filter.mp hvT).2
      omega
    rw [Finset.sum_const, smul_eq_mul, mul_one, d.sum_w_T] at h1
    exact h1
  have hQ_split : d.Q.card = d.P.card + d.X.card := by
    have h1 := Finset.card_sdiff_of_subset d.hPQ
    have h2 := Finset.card_le_card d.hPQ
    dsimp only [X] at h1 ⊢; omega
  have hF_split : d.F.card = d.T.card + d.Z.card := by
    have h1 := Finset.card_sdiff_of_subset d.T_subset_F
    have h2 := Finset.card_le_card d.T_subset_F
    dsimp only [Z] at h1 ⊢; omega
  have hB_card : (D.closedIn d.Q).card = d.Q.card + d.A.card := by
    have hcl : D.closedIn d.Q = d.Q ∪ d.A := by
      ext u
      simp [HoleRotation.Digraph.closedIn, HoleRotation.Digraph.closedInOn,
        HoleRotation.Digraph.inNbrsSet, HoleRotation.Digraph.inNbrsOnSet, A]
    rw [hcl, Finset.card_union_of_disjoint d.disjoint_Q_A]
  have hV_split : Fintype.card V = d.Q.card + d.A.card + d.F.card := by
    have h1 : d.F.card = Fintype.card V - (D.closedIn d.Q).card := by
      dsimp only [F]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have h2 : (D.closedIn d.Q).card ≤ Fintype.card V := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card (Finset.subset_univ _)
    omega
  have hPA := d.P_card_le_A_card
  dsimp only [y, δ]; omega

/-- Extra-predecessor lemma: every heavy vertex `v ∈ H` receives an arc from `P`. -/
lemma extra_pred : ∀ v ∈ d.H, ∃ p ∈ d.P, D.adj p v := by
  intro v hvH
  have hvF : v ∈ d.F := (Finset.mem_filter.mp hvH).1
  have hw2 : 2 ≤ d.w v := (Finset.mem_filter.mp hvH).2
  by_contra hnoP
  push Not at hnoP
  let Q' : Finset V := insert v (d.Q.filter (fun q => ¬ D.adj q v))
  have hPQ' : d.P ⊆ Q' := fun p hpP =>
    Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨d.hPQ hpP, hnoP p hpP⟩)
  have hQ'_ind : D.IsIndep Q' := by
    intro a ha b hb hadj
    rcases Finset.mem_insert.mp ha with rfl | haF <;> rcases Finset.mem_insert.mp hb with rfl | hbF
    · exact D.loopless _ hadj
    · exact d.F_no_adj_Q a hvF b (Finset.mem_filter.mp hbF).1 hadj
    · exact (Finset.mem_filter.mp haF).2 hadj
    · exact d.hQ.2.1 a (Finset.mem_filter.mp haF).1 b (Finset.mem_filter.mp hbF).1 hadj
  have hQ'_qk : D.IsQuasiKernel 2 Q' := by
    refine ⟨Finset.subset_univ _, hQ'_ind, fun u _ => ?_⟩
    change u ∈ D.iterClosedIn 2 Q'
    by_cases huQ : u ∈ d.Q
    · by_cases huv : D.adj u v
      · have hu1 : u ∈ D.iterClosedIn 1 Q' := by
          rw [D.iterClosedIn_one, D.mem_closedIn]
          exact Or.inr ⟨v, Finset.mem_insert_self v _, huv⟩
        exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hu1
      · exact D.iterClosedIn_mono_step (Nat.zero_le 2) Q'
          (by rw [D.iterClosedIn_zero]; exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨huQ, huv⟩))
    · by_cases huA : u ∈ d.A
      · have huIP : u ∈ D.inNbrsSet d.P := d.hPA.symm ▸ huA
        rcases (Finset.mem_filter.mp huIP).2 with ⟨p, hpP, hup⟩
        have hu1 : u ∈ D.iterClosedIn 1 Q' := by
          rw [D.iterClosedIn_one, D.mem_closedIn]
          exact Or.inr ⟨p, hPQ' hpP, hup⟩
        exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hu1
      · have huF : u ∈ d.F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huB => by
          rcases D.mem_closedIn.mp huB with h1 | ⟨q, hqQ, huq⟩
          · exact huQ h1
          · exact huA (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨q, hqQ, huq⟩⟩)⟩
        obtain ⟨a, haA, hua⟩ := d.F_exists_exit_A u huF
        have haIP : a ∈ D.inNbrsSet d.P := d.hPA.symm ▸ haA
        rcases (Finset.mem_filter.mp haIP).2 with ⟨p, hpP, hap⟩
        have ha1 : a ∈ D.iterClosedIn 1 Q' := by
          rw [D.iterClosedIn_one, D.mem_closedIn]
          exact Or.inr ⟨p, hPQ' hpP, hap⟩
        rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
        exact Or.inr ⟨a, ha1, hua⟩
  have hrem_ge : 2 ≤ (d.Q.filter (fun q => D.adj q v)).card := by
    have hsub : d.X.filter (fun x => d.ex x = v) ⊆ d.Q.filter (fun q => D.adj q v) := fun x hx => by
      rcases Finset.mem_filter.mp hx with ⟨hxX, hxv⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hxX).1, hxv ▸ d.hex_adj x hxX⟩
    exact hw2.trans (Finset.card_le_card hsub)
  have hQ_part : (d.Q.filter (fun q => ¬ D.adj q v)).card + (d.Q.filter (fun q => D.adj q v)).card =
      d.Q.card := by
    have hd' : Disjoint (d.Q.filter (fun q => ¬ D.adj q v)) (d.Q.filter (fun q => D.adj q v)) :=
      Finset.disjoint_left.mpr fun q h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    rw [← Finset.card_union_of_disjoint hd']
    congr 1; ext q; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  have hQ'_card : Q'.card ≤ (d.Q.filter (fun q => ¬ D.adj q v)).card + 1 := Finset.card_insert_le _ _
  have hle := d.hQ_min Q' hQ'_qk
  omega

/-- Full internal indegree bound (2a): `d⁻_{D[F]}(v) + w(v) + 1 ≤ d⁻_D(v)` for all `v ∈ H`. -/
lemma inDegOn_F_bound : ∀ v ∈ d.H, D.inDegOn d.F v + d.w v + 1 ≤ D.inDeg v := by
  intro v hvH
  obtain ⟨p, hpP, hpv⟩ := d.extra_pred v hvH
  let Xv : Finset V := d.X.filter (fun x => d.ex x = v)
  have hsub : D.inNbrsOn d.F v ∪ insert p Xv ⊆ D.inNbrs v := fun u hu => by
    rcases Finset.mem_union.mp hu with huF | huQ
    · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.mem_inNbrsOn.mp huF).2⟩
    · rcases Finset.mem_insert.mp huQ with rfl | huX
      · exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ _, hpv⟩
      · have hxX : u ∈ d.X := (Finset.mem_filter.mp huX).1
        exact D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (Finset.mem_filter.mp huX).2 ▸ d.hex_adj u hxX⟩
  have hdisj : Disjoint (D.inNbrsOn d.F v) (insert p Xv) :=
    Finset.disjoint_left.mpr fun u huF huQ => by
      have huNotQ : u ∉ d.Q := fun hq =>
        Finset.disjoint_left.mp d.disjoint_F_Q (D.mem_inNbrsOn.mp huF).1 hq
      rcases Finset.mem_insert.mp huQ with rfl | huX
      · exact huNotQ (d.hPQ hpP)
      · exact huNotQ (Finset.mem_sdiff.mp (Finset.mem_filter.mp huX).1).1
  have hp_not_Xv : p ∉ Xv := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hpP
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hp_not_Xv] at hcard
  change (D.inNbrsOn d.F v).card + Xv.card + 1 ≤ (D.inNbrs v).card
  omega

/-- Asymmetric internal indegree bound (2b): `d⁻_{D^a[F]}(v) + w(v) + 1 ≤ d⁻_{D^a}(v)` for all `v ∈ H`. -/
lemma asym_inDegOn_F_bound : ∀ v ∈ d.H, D.asym.inDegOn d.F v + d.w v + 1 ≤ D.asym.inDeg v := by
  intro v hvH
  have hvF : v ∈ d.F := (Finset.mem_filter.mp hvH).1
  obtain ⟨p, hpP, hpv⟩ := d.extra_pred v hvH
  let Xv : Finset V := d.X.filter (fun x => d.ex x = v)
  have hsub : D.asym.inNbrsOn d.F v ∪ insert p Xv ⊆ D.asym.inNbrs v := fun u hu => by
    rcases Finset.mem_union.mp hu with huF | huQ
    · exact D.asym.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.asym.mem_inNbrsOn.mp huF).2⟩
    · rcases Finset.mem_insert.mp huQ with rfl | huX
      · exact D.asym.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, hpv, d.F_no_adj_Q v hvF u (d.hPQ hpP)⟩
      · have hxX : u ∈ d.X := (Finset.mem_filter.mp huX).1
        exact D.asym.mem_inNbrsOn.mpr
          ⟨Finset.mem_univ u, (Finset.mem_filter.mp huX).2 ▸ d.hex_adj u hxX,
            d.F_no_adj_Q v hvF u (Finset.mem_sdiff.mp hxX).1⟩
  have hdisj : Disjoint (D.asym.inNbrsOn d.F v) (insert p Xv) :=
    Finset.disjoint_left.mpr fun u huF huQ => by
      have huNotQ : u ∉ d.Q := fun hq =>
        Finset.disjoint_left.mp d.disjoint_F_Q (D.asym.mem_inNbrsOn.mp huF).1 hq
      rcases Finset.mem_insert.mp huQ with rfl | huX
      · exact huNotQ (d.hPQ hpP)
      · exact huNotQ (Finset.mem_sdiff.mp (Finset.mem_filter.mp huX).1).1
  have hp_not_Xv : p ∉ Xv := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).2 hpP
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_insert_of_notMem hp_not_Xv] at hcard
  change (D.asym.inNbrsOn d.F v).card + Xv.card + 1 ≤ (D.asym.inNbrs v).card
  omega

lemma H_A_card_le (R : Finset V) : (d.H_A R).card ≤ d.δ + (d.U R).card := by
  have hsub : (d.P \ d.U R).image d.priv ⊆ d.A \ d.H_A R := fun a ha => by
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    have hpP : p ∈ d.P := (Finset.mem_sdiff.mp hp).1
    exact Finset.mem_sdiff.mpr ⟨(d.hpriv_spec p hpP).1, fun hdis =>
      (Finset.mem_filter.mp hdis).2 p hp (d.hpriv_spec p hpP).2.1⟩
  have h1 : (d.P \ d.U R).card ≤ (d.A \ d.H_A R).card := by
    rw [← Finset.card_image_of_injOn (d.hpriv_inj.mono Finset.sdiff_subset)]
    exact Finset.card_le_card hsub
  have h2 : (d.P \ d.U R).card = d.P.card - (d.U R).card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ d.P)
  have h3 : (d.A \ d.H_A R).card = d.A.card - (d.H_A R).card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ d.A)
  have h4 : (d.U R).card ≤ d.P.card := Finset.card_le_card (Finset.filter_subset _ d.P)
  have h5 : (d.H_A R).card ≤ d.A.card := Finset.card_le_card (Finset.filter_subset _ d.A)
  have hPA := d.P_card_le_A_card
  dsimp only [δ]; omega

lemma H_A_mono {R₁ R₂ : Finset V} (h12 : R₁ ⊆ R₂) : d.H_A R₁ ⊆ d.H_A R₂ := fun a ha => by
  rcases Finset.mem_filter.mp ha with ⟨haA, hno⟩
  refine Finset.mem_filter.mpr ⟨haA, fun p hp => hno p ?_⟩
  rcases Finset.mem_sdiff.mp hp with ⟨hpP, hpNotU2⟩
  refine Finset.mem_sdiff.mpr ⟨hpP, fun hpU1 => hpNotU2 ?_⟩
  rcases Finset.mem_filter.mp hpU1 with ⟨_, r, hr1, hpr⟩
  exact Finset.mem_filter.mpr ⟨hpP, r, h12 hr1, hpr⟩

lemma sum_w_D₀ {R₀ : Finset V} (hR₀_F : R₀ ⊆ d.F) (hR₀_ind : D.IsIndep R₀) :
    ∑ v ∈ d.D₀ R₀, d.w v = d.E R₀ + d.τ R₀ + (R₀ ∩ d.T).card := by
  let I_R₀ : Finset V := d.T ∩ D.inNbrsOnSet d.F R₀
  have hsplit : d.D₀ R₀ = (R₀ ∩ d.T) ∪ I_R₀ := by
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
  have hdisj : Disjoint (R₀ ∩ d.T) I_R₀ := Finset.disjoint_left.mpr fun v h1 h2 => by
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨r, hrR₀, hvr⟩
    exact hR₀_ind v (Finset.mem_inter.mp h1).1 r hrR₀ hvr
  have h1 : ∑ v ∈ d.D₀ R₀, (d.w v - 1) + (d.D₀ R₀).card = ∑ v ∈ d.D₀ R₀, d.w v := by
    have hsum1 : ∑ v ∈ d.D₀ R₀, (d.w v - 1) + ∑ _v ∈ d.D₀ R₀, 1 = ∑ v ∈ d.D₀ R₀, d.w v := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hw1 : 1 ≤ d.w v := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
      omega
    simpa using hsum1
  have hcard : (d.D₀ R₀).card = (R₀ ∩ d.T).card + d.τ R₀ := by
    rw [hsplit, Finset.card_union_of_disjoint hdisj]; rfl
  change ∑ v ∈ d.D₀ R₀, d.w v = (∑ v ∈ d.D₀ R₀, (d.w v - 1)) + d.τ R₀ + (R₀ ∩ d.T).card
  omega

lemma σ_le_τ (R₀ : Finset V) : d.σ R₀ ≤ d.τ R₀ := by
  refine Finset.card_le_card fun v hv => ?_
  rcases Finset.mem_inter.mp hv with ⟨hvT, hvIn⟩
  rcases (Finset.mem_filter.mp hvIn).2 with ⟨r, hr, hvr⟩
  exact Finset.mem_inter.mpr ⟨hvT, Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp hvIn).1, r, (Finset.mem_inter.mp hr).1, hvr⟩⟩

lemma X_drop_ge_sum_w_D₀ {R₀ R : Finset V} (hD₀_R : d.D₀ R₀ ⊆ D.closedInOn d.F R) :
    ∑ v ∈ d.D₀ R₀, d.w v ≤ (d.X ∩ D.iterClosedIn 2 R).card := by
  have hdisj_fib : Set.PairwiseDisjoint (↑(d.D₀ R₀) : Set V)
      (fun v => d.X.filter (fun x => d.ex x = v)) := fun v₁ _ v₂ _ hne =>
    Finset.disjoint_left.mpr fun x h1 h2 =>
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsub_fib : (d.D₀ R₀).biUnion (fun v => d.X.filter (fun x => d.ex x = v)) ⊆
      d.X ∩ D.iterClosedIn 2 R := by
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨v, hvD₀, hxv⟩
    rcases Finset.mem_filter.mp hxv with ⟨hxX, rfl⟩
    refine Finset.mem_inter.mpr ⟨hxX, ?_⟩
    have hv1 : d.ex x ∈ D.iterClosedIn 1 R := by
      rw [D.iterClosedIn_one]
      exact D.closedInOn_mono (Finset.subset_univ d.F) Finset.Subset.rfl (hD₀_R hvD₀)
    rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
    exact Or.inr ⟨d.ex x, hv1, d.hex_adj x hxX⟩
  change ∑ v ∈ d.D₀ R₀, (d.X.filter (fun x => d.ex x = v)).card ≤ (d.X ∩ D.iterClosedIn 2 R).card
  rw [← Finset.card_biUnion hdisj_fib]
  exact Finset.card_le_card hsub_fib

lemma R_card_split_T_Z {R : Finset V} (hRF : R ⊆ d.F) :
    R.card = (R ∩ d.T).card + (R ∩ d.Z).card := by
  have hunion : R = (R ∩ d.T) ∪ (R ∩ d.Z) := by
    ext v; simp only [Z, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun hvR => by
        by_cases hvT : v ∈ d.T
        · exact Or.inl ⟨hvR, hvT⟩
        · exact Or.inr ⟨hvR, hRF hvR, hvT⟩,
      fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
  have hdisj : Disjoint (R ∩ d.T) (R ∩ d.Z) := Finset.disjoint_left.mpr fun v h1 h2 =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
  conv_lhs => rw [hunion]
  exact Finset.card_union_of_disjoint hdisj

/-- **Protected Image Bound (`Astra #129 §1.1`, Eqs. (3)–(4)):**
For any 2-QK `R₀` of `D[F]`, constructs disjoint protected subsets `J, W ⊆ Z ∩ R₀` via
`ObligationPruning.two_layer_rs_exchange` (with `S = ∅`), proving Eq. (3) and
`E + τ ≤ |J| + |Z \ R₀| + |Bad(R₀)| + |W|`. -/
theorem protected_image_bound {R₀ : Finset V} (hR₀ : D.IsQuasiKernelOn d.F 2 R₀) :
    ∃ J W : Finset V,
      J ⊆ d.Z ∩ R₀ ∧
      W ⊆ d.Z ∩ R₀ ∧
      Disjoint J W ∧
      W = ((d.Z ∩ R₀) \ J) ∩ D.inNbrsOnSet d.F (d.Good R₀) ∧
      J.card ≤ d.τ R₀ - d.σ R₀ ∧
      d.E R₀ + d.τ R₀ + (d.U R₀).card + (d.Z \ R₀).card ≤ d.Z.card ∧
      d.E R₀ + d.τ R₀ + (d.H_A R₀).card + (d.Z \ R₀).card ≤ d.y ∧
      d.E R₀ + d.τ R₀ ≤ J.card + (d.Z \ R₀).card + (d.Bad R₀).card + W.card := by
  rcases hR₀ with ⟨hR₀_F, hR₀_ind, hR₀_abs⟩
  -- Step 1: Eq. (3) from `two_layer_rs_exchange` applied to `(R₀, ∅)`.
  have hEq3_full : d.E R₀ + d.τ R₀ + (d.U R₀).card ≤ (R₀ ∩ d.Z).card := by
    have hEx := (two_layer_rs_exchange D d.hQ d.hPQ d.hPA
      (R := R₀) (S := (∅ : Finset V)) (X_drop := d.X ∩ D.iterClosedIn 2 R₀)
      hR₀_F (Finset.empty_subset _)
      (by simpa using hR₀_ind) Finset.inter_subset_left
      (by simp)
      (Finset.empty_subset _)
      (fun _ ha => False.elim (Finset.notMem_empty _ ha))
      (fun x hx w hw hxw => by
        rw [Finset.union_empty] at hw
        have hx1 : x ∈ D.iterClosedIn 1 R₀ := by
          rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨w, hw, hxw⟩
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr
          ⟨(Finset.mem_sdiff.mp hx).1, D.iterClosedIn_mono_step (by omega : 1 ≤ 2) R₀ hx1⟩))
      (fun v hv => by
        rw [Finset.union_empty]
        exact D.iterClosedInOn_mono (Finset.subset_univ d.F) Finset.Subset.rfl 2
          (hR₀_abs (Finset.mem_filter.mp hv).1))).2 d.hQ_min
    simp only [Finset.union_empty, Finset.card_empty, add_zero] at hEx
    have hX := d.X_drop_ge_sum_w_D₀ (R₀ := R₀) (R := R₀) Finset.inter_subset_right
    have hsum := d.sum_w_D₀ hR₀_F hR₀_ind
    have hsplit := d.R_card_split_T_Z hR₀_F
    change (d.U R₀).card + (d.X ∩ D.iterClosedIn 2 R₀).card ≤ R₀.card at hEx
    omega
  have hZ_split : (R₀ ∩ d.Z).card + (d.Z \ R₀).card = d.Z.card := by
    rw [Finset.inter_comm, add_comm]
    exact Finset.card_sdiff_add_card_inter d.Z R₀
  have hEq3a : d.E R₀ + d.τ R₀ + (d.U R₀).card + (d.Z \ R₀).card ≤ d.Z.card := by omega
  have hEq3b : d.E R₀ + d.τ R₀ + (d.H_A R₀).card + (d.Z \ R₀).card ≤ d.y := by
    have hHA := d.H_A_card_le R₀
    dsimp only [y]; omega
  -- Step 2: Build `J ⊆ Z ∩ R₀` covering the `τ - σ` targets in `T ∩ I_F(R₀) \ I_F(R₀ ∩ T)`.
  let I_R₀ : Finset V := d.T ∩ D.inNbrsOnSet d.F R₀
  let I_R₀T : Finset V := d.T ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)
  let S₁ : Finset V := I_R₀ \ I_R₀T
  have hI_sub : I_R₀T ⊆ I_R₀ := fun v hv => by
    rcases Finset.mem_inter.mp hv with ⟨hvT, hvIn⟩
    rcases (Finset.mem_filter.mp hvIn).2 with ⟨r, hr, hvr⟩
    exact Finset.mem_inter.mpr ⟨hvT, Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hvIn).1, r, (Finset.mem_inter.mp hr).1, hvr⟩⟩
  have hS₁_card : S₁.card = d.τ R₀ - d.σ R₀ := Finset.card_sdiff_of_subset hI_sub
  have hex_j : ∀ v ∈ S₁, ∃ r ∈ d.Z ∩ R₀, D.adj v r := by
    intro v hvS₁
    rcases Finset.mem_sdiff.mp hvS₁ with ⟨hvI, hvNotIT⟩
    rcases Finset.mem_inter.mp hvI with ⟨hvT, hvIn⟩
    rcases (Finset.mem_filter.mp hvIn).2 with ⟨r, hrR₀, hvr⟩
    have hrNotT : r ∉ d.T := fun hrT => hvNotIT (Finset.mem_inter.mpr
      ⟨hvT, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hvIn).1, r,
        Finset.mem_inter.mpr ⟨hrR₀, hrT⟩, hvr⟩⟩)
    exact ⟨r, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hR₀_F hrR₀, hrNotT⟩, hrR₀⟩, hvr⟩
  let f₁ : V → V := fun v => if hv : v ∈ S₁ then (hex_j v hv).choose else v
  let J : Finset V := S₁.image f₁
  have hJ_sub : J ⊆ d.Z ∩ R₀ := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨v, hvS₁, rfl⟩
    simp only [f₁, hvS₁, ↓reduceDIte]
    exact (hex_j v hvS₁).choose_spec.1
  have hJ_card : J.card ≤ d.τ R₀ - d.σ R₀ := hS₁_card ▸ Finset.card_image_le
  have hD₀_cov_TJ : d.D₀ R₀ ⊆ D.closedInOn d.F ((R₀ ∩ d.T) ∪ J) := by
    intro v hvD₀
    rcases Finset.mem_inter.mp hvD₀ with ⟨hvT, hvB⟩
    rcases (D.mem_closedInOn.mp hvB).2 with hvR₀ | ⟨r, hrR₀, hvr⟩
    · exact D.mem_closedInOn.mpr ⟨hR₀_F hvR₀, Or.inl (Finset.mem_union_left J (Finset.mem_inter.mpr ⟨hvR₀, hvT⟩))⟩
    · by_cases hvIT : v ∈ I_R₀T
      · rcases (Finset.mem_filter.mp (Finset.mem_inter.mp hvIT).2).2 with ⟨r', hr'RT, hvr'⟩
        exact D.mem_closedInOn.mpr ⟨d.T_subset_F hvT, Or.inr ⟨r', Finset.mem_union_left J hr'RT, hvr'⟩⟩
      · have hvS₁ : v ∈ S₁ := Finset.mem_sdiff.mpr
          ⟨Finset.mem_inter.mpr ⟨hvT, Finset.mem_filter.mpr ⟨d.T_subset_F hvT, r, hrR₀, hvr⟩⟩, hvIT⟩
        have hadj : D.adj v (f₁ v) := by
          simp only [f₁, hvS₁, ↓reduceDIte]; exact (hex_j v hvS₁).choose_spec.2
        exact D.mem_closedInOn.mpr ⟨d.T_subset_F hvT,
          Or.inr ⟨f₁ v, Finset.mem_union_right _ (Finset.mem_image_of_mem f₁ hvS₁), hadj⟩⟩
  -- Step 3: Shortest-path endpoints in `R₀` for `Z \ R₀` (splitting 1-step before 2-step!).
  have hex_z2 : ∀ v ∈ d.Z \ R₀, ∃ r ∈ R₀, v ∈ D.iterClosedInOn d.F 2 {r} := by
    intro v hv
    have hvF : v ∈ d.F := d.Z_subset_F (Finset.mem_sdiff.mp hv).1
    have hv2 := hR₀_abs hvF
    rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn] at hv2
    rcases hv2.2 with hv1 | ⟨u, hu1, hvu⟩
    · rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn] at hv1
      rcases hv1.2 with hv0 | ⟨r, hr0, hvr⟩
      · exact False.elim ((Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mp hv0).2)
      · have hrR₀ : r ∈ R₀ := (Finset.mem_inter.mp hr0).2
        refine ⟨r, hrR₀, D.iterClosedInOn_mono_step d.F (by omega : 1 ≤ 2) {r} ?_⟩
        rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
        exact ⟨hvF, Or.inr ⟨r, Finset.mem_inter.mpr ⟨hR₀_F hrR₀, Finset.mem_singleton_self r⟩, hvr⟩⟩
    · rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn] at hu1
      rcases hu1.2 with hu0 | ⟨r, hr0, hur⟩
      · have huR₀ : u ∈ R₀ := (Finset.mem_inter.mp hu0).2
        refine ⟨u, huR₀, D.iterClosedInOn_mono_step d.F (by omega : 1 ≤ 2) {u} ?_⟩
        rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
        exact ⟨hvF, Or.inr ⟨u, Finset.mem_inter.mpr ⟨hR₀_F huR₀, Finset.mem_singleton_self u⟩, hvu⟩⟩
      · have hrR₀ : r ∈ R₀ := (Finset.mem_inter.mp hr0).2
        refine ⟨r, hrR₀, ?_⟩
        have hu1' : u ∈ D.iterClosedInOn d.F 1 {r} := by
          rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
          exact ⟨hu1.1, Or.inr ⟨r, Finset.mem_inter.mpr ⟨hR₀_F hrR₀, Finset.mem_singleton_self r⟩, hur⟩⟩
        rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
        exact ⟨hvF, Or.inr ⟨u, hu1', hvu⟩⟩
  let fZ : V → V := fun v =>
    if h1 : ∃ r ∈ R₀, D.adj v r then h1.choose
    else if h2 : v ∈ d.Z \ R₀ then (hex_z2 v h2).choose
    else v
  let Zend : Finset V := (d.Z \ R₀).image fZ
  have hZend_sub : Zend ⊆ R₀ := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩
    dsimp only [fZ]
    split_ifs with h1
    · exact h1.choose_spec.1
    · exact (hex_z2 v hv).choose_spec.1
  have hZend_card : Zend.card ≤ (d.Z \ R₀).card := Finset.card_image_le
  have hZ_sdiff_cov : ∀ v ∈ d.Z \ R₀, v ∈ D.iterClosedInOn d.F 2 Zend := by
    intro v hv
    have hvF : v ∈ d.F := d.Z_subset_F (Finset.mem_sdiff.mp hv).1
    have hfZ_mem : fZ v ∈ Zend := Finset.mem_image_of_mem fZ hv
    dsimp only [fZ] at hfZ_mem ⊢
    by_cases h1 : ∃ r ∈ R₀, D.adj v r
    · simp only [h1, ↓reduceDIte] at hfZ_mem
      have h1_spec := h1.choose_spec
      refine D.iterClosedInOn_mono_step d.F (by omega : 1 ≤ 2) Zend ?_
      rw [HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn]
      exact ⟨hvF, Or.inr ⟨h1.choose, Finset.mem_inter.mpr ⟨hR₀_F h1_spec.1, hfZ_mem⟩, h1_spec.2⟩⟩
    · simp only [h1, hv, ↓reduceDIte] at hfZ_mem
      exact D.iterClosedInOn_mono Finset.Subset.rfl (Finset.singleton_subset_iff.mpr hfZ_mem) 2
        (hex_z2 v hv).choose_spec.2
  -- Step 4: Bad disabled endpoints `Bend` and good-disabled predecessors `W`.
  let fB : V → V := fun a => if ha : a ∈ d.Bad R₀ then (Finset.mem_filter.mp ha).2.choose else a
  let Bend : Finset V := (d.Bad R₀).image fB
  have hBend_sub : Bend ⊆ R₀ := fun r hr => by
    rcases Finset.mem_image.mp hr with ⟨a, ha, rfl⟩
    simp only [fB, ha, ↓reduceDIte]
    exact (Finset.mem_filter.mp ha).2.choose_spec.1
  have hBend_card : Bend.card ≤ (d.Bad R₀).card := Finset.card_image_le
  let W : Finset V := ((d.Z ∩ R₀) \ J) ∩ D.inNbrsOnSet d.F (d.Good R₀)
  have hW_sub : W ⊆ d.Z ∩ R₀ := Finset.inter_subset_left.trans Finset.sdiff_subset
  have hdisj_JW : Disjoint J W := Finset.disjoint_left.mpr fun v hvJ hvW =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp hvW).1).2 hvJ
  -- Step 5: Assemble `R_prot` and invoke `two_layer_rs_exchange` with `S = ∅`.
  let R_prot : Finset V := (R₀ ∩ d.T) ∪ J ∪ Zend ∪ Bend ∪ W
  have hRprot_sub_R₀ : R_prot ⊆ R₀ :=
    Finset.union_subset
      (Finset.union_subset
        (Finset.union_subset
          (Finset.union_subset Finset.inter_subset_left (hJ_sub.trans Finset.inter_subset_right))
          hZend_sub)
        hBend_sub)
      (hW_sub.trans Finset.inter_subset_right)
  have hRprot_F : R_prot ⊆ d.F := hRprot_sub_R₀.trans hR₀_F
  have hRprot_ind : D.IsIndep R_prot := fun a ha b hb =>
    hR₀_ind a (hRprot_sub_R₀ ha) b (hRprot_sub_R₀ hb)
  have hTJ_sub : (R₀ ∩ d.T) ∪ J ⊆ R_prot :=
    Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hZend_sub_prot : Zend ⊆ R_prot :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hBend_sub_prot : Bend ⊆ R_prot :=
    Finset.subset_union_right.trans Finset.subset_union_left
  have hD₀_cov_prot : d.D₀ R₀ ⊆ D.closedInOn d.F R_prot :=
    hD₀_cov_TJ.trans (D.closedInOn_mono Finset.Subset.rfl hTJ_sub)
  -- Every `v ∈ T` is absorbed within 2 steps in `F` by `R_prot`.
  have hT_cov : ∀ v ∈ d.T, v ∈ D.iterClosedIn 2 R_prot := by
    intro v hvT
    have hvF : v ∈ d.F := d.T_subset_F hvT
    by_cases hvB : v ∈ D.closedInOn d.F R₀
    · have hv1 : v ∈ D.iterClosedIn 1 R_prot := by
        rw [D.iterClosedIn_one]
        exact D.closedInOn_mono (Finset.subset_univ d.F) Finset.Subset.rfl
          (hD₀_cov_prot (Finset.mem_inter.mpr ⟨hvT, hvB⟩))
      exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) R_prot hv1
    · have hv2 := hR₀_abs hvF
      rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn] at hv2
      rcases hv2.2 with hv1 | ⟨w', hw1, hvw⟩
      · rw [HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.iterClosedInOn,
          Finset.inter_eq_right.mpr hR₀_F] at hv1
        exact False.elim (hvB hv1)
      · rw [HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.iterClosedInOn,
          Finset.inter_eq_right.mpr hR₀_F] at hw1
        rcases (D.mem_closedInOn.mp hw1).2 with hwR₀ | ⟨r, hrR₀, hwr⟩
        · exact False.elim (hvB (D.mem_closedInOn.mpr ⟨hvF, Or.inr ⟨w', hwR₀, hvw⟩⟩))
        · have hwF : w' ∈ d.F := (D.mem_closedInOn.mp hw1).1
          by_cases hwT : w' ∈ d.T
          · have hw1' : w' ∈ D.iterClosedIn 1 R_prot := by
              rw [D.iterClosedIn_one]
              exact D.closedInOn_mono (Finset.subset_univ d.F) Finset.Subset.rfl
                (hD₀_cov_prot (Finset.mem_inter.mpr ⟨hwT, hw1⟩))
            rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
            exact Or.inr ⟨w', hw1', hvw⟩
          · have hwNotR₀ : w' ∉ R₀ := fun hwR₀ => hR₀_ind w' hwR₀ r hrR₀ hwr
            have hwZR : w' ∈ d.Z \ R₀ := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hwF, hwT⟩, hwNotR₀⟩
            have hex1 : ∃ r' ∈ R₀, D.adj w' r' := ⟨r, hrR₀, hwr⟩
            have hfZ_mem : fZ w' ∈ Zend := Finset.mem_image_of_mem fZ hwZR
            have hfZ_adj : D.adj w' (fZ w') := by
              simp only [fZ, hex1, ↓reduceDIte]; exact hex1.choose_spec.2
            have hw1' : w' ∈ D.iterClosedIn 1 R_prot := by
              rw [D.iterClosedIn_one, D.mem_closedIn]
              exact Or.inr ⟨fZ w', hZend_sub_prot hfZ_mem, hfZ_adj⟩
            rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
            exact Or.inr ⟨w', hw1', hvw⟩
  -- Invoke `two_layer_rs_exchange` with `R = R_prot`, `S = ∅`.
  have hEx_prot := (two_layer_rs_exchange D d.hQ d.hPQ d.hPA
    (R := R_prot) (S := (∅ : Finset V)) (X_drop := d.X ∩ D.iterClosedIn 2 R_prot)
    hRprot_F (Finset.empty_subset _)
    (by simpa using hRprot_ind) Finset.inter_subset_left
    (by simp)
    (Finset.empty_subset _)
    (fun _ ha => False.elim (Finset.notMem_empty _ ha))
    (fun x hx w hw hxw => by
      rw [Finset.union_empty] at hw
      have hx1 : x ∈ D.iterClosedIn 1 R_prot := by
        rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨w, hw, hxw⟩
      exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_inter.mpr
        ⟨(Finset.mem_sdiff.mp hx).1, D.iterClosedIn_mono_step (by omega : 1 ≤ 2) R_prot hx1⟩))
    (fun v hv => by
      rw [Finset.union_empty]
      have hvF : v ∈ d.F := (Finset.mem_filter.mp hv).1
      have hnoAct := (Finset.mem_filter.mp hv).2
      by_cases hvT : v ∈ d.T
      · exact hT_cov v hvT
      · have hvZ : v ∈ d.Z := Finset.mem_sdiff.mpr ⟨hvF, hvT⟩
        by_cases hvR₀ : v ∈ R₀
        · by_cases hvJ : v ∈ J
          · exact D.iterClosedIn_mono_step (Nat.zero_le 2) R_prot
              (by rw [D.iterClosedIn_zero]; exact hTJ_sub (Finset.mem_union_right _ hvJ))
          · obtain ⟨a, haA, hva⟩ := d.F_exists_exit_A v hvF
            have haDis_prot : a ∈ d.H_A R_prot := by
              by_contra hnot
              apply hnoAct a _ hva
              refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨haA, ?_⟩))
              simpa [H_A, U, A, Finset.union_empty] using hnot
            have haDis : a ∈ d.H_A R₀ := d.H_A_mono hRprot_sub_R₀ haDis_prot
            by_cases haBad : a ∈ d.Bad R₀
            · have hfB_mem : fB a ∈ Bend := Finset.mem_image_of_mem fB haBad
              have hfB_adj : D.adj a (fB a) := by
                simp only [fB, haBad, ↓reduceDIte]; exact (Finset.mem_filter.mp haBad).2.choose_spec.2
              have ha1 : a ∈ D.iterClosedIn 1 R_prot := by
                rw [D.iterClosedIn_one, D.mem_closedIn]
                exact Or.inr ⟨fB a, hBend_sub_prot hfB_mem, hfB_adj⟩
              rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
              exact Or.inr ⟨a, ha1, hva⟩
            · have haGood : a ∈ d.Good R₀ := Finset.mem_sdiff.mpr ⟨haDis, haBad⟩
              have hvW : v ∈ W := Finset.mem_inter.mpr
                ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvZ, hvR₀⟩, hvJ⟩,
                  Finset.mem_filter.mpr ⟨hvF, a, haGood, hva⟩⟩
              exact D.iterClosedIn_mono_step (Nat.zero_le 2) R_prot
                (by rw [D.iterClosedIn_zero]; exact Finset.mem_union_right _ hvW)
        · exact D.iterClosedInOn_mono (Finset.subset_univ d.F) hZend_sub_prot 2
            (hZ_sdiff_cov v (Finset.mem_sdiff.mpr ⟨hvZ, hvR₀⟩)))).2 d.hQ_min
  simp only [Finset.union_empty, Finset.card_empty, add_zero] at hEx_prot
  have hX_prot := d.X_drop_ge_sum_w_D₀ (R₀ := R₀) (R := R_prot) hD₀_cov_prot
  have hsum := d.sum_w_D₀ hR₀_F hR₀_ind
  have hRprot_T_eq : R_prot ∩ d.T = R₀ ∩ d.T := Finset.Subset.antisymm
    (Finset.inter_subset_inter_right hRprot_sub_R₀)
    (Finset.subset_inter (Finset.subset_union_left.trans hTJ_sub) Finset.inter_subset_right)
  have hRprot_split : R_prot.card = (R₀ ∩ d.T).card + (R_prot ∩ d.Z).card := by
    rw [d.R_card_split_T_Z hRprot_F, hRprot_T_eq]
  have hRprotZ_le : (R_prot ∩ d.Z).card ≤ J.card + Zend.card + Bend.card + W.card := by
    have hsub : R_prot ∩ d.Z ⊆ J ∪ Zend ∪ Bend ∪ W := fun v hv => by
      rcases Finset.mem_inter.mp hv with ⟨hvP, hvZ⟩
      rcases Finset.mem_union.mp hvP with h1 | hW
      · rcases Finset.mem_union.mp h1 with h2 | hB
        · rcases Finset.mem_union.mp h2 with h3 | hZe
          · rcases Finset.mem_union.mp h3 with hRT | hJ
            · exact False.elim ((Finset.mem_sdiff.mp hvZ).2 (Finset.mem_inter.mp hRT).2)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hJ))
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hZe))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hB)
      · exact Finset.mem_union_right _ hW
    calc (R_prot ∩ d.Z).card
        ≤ (J ∪ Zend ∪ Bend ∪ W).card := Finset.card_le_card hsub
      _ ≤ (J ∪ Zend ∪ Bend).card + W.card := Finset.card_union_le _ _
      _ ≤ (J ∪ Zend).card + Bend.card + W.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ J.card + Zend.card + Bend.card + W.card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
  have hEq4 : d.E R₀ + d.τ R₀ ≤ J.card + (d.Z \ R₀).card + (d.Bad R₀).card + W.card := by
    omega
  exact ⟨J, W, hJ_sub, hW_sub, hdisj_JW, rfl, hJ_card, hEq3a, hEq3b, hEq4⟩

/-- **Asymmetric-Only Pricing (`Astra #129 §1.1`, Eq. (5)):**
For ANY `k ≥ 1` bounding asymmetric indegree on `A` alone (tolerating arbitrarily many incoming
digons!), `(k + 1) * E + k * τ + σ ≤ k * y`. -/
theorem asym_pricing {k : ℕ} (hk : 1 ≤ k) (hA_asym : ∀ a ∈ d.A, D.asym.inDeg a ≤ k)
    {R₀ : Finset V} (hR₀ : D.IsQuasiKernelOn d.F 2 R₀) :
    (k + 1) * d.E R₀ + k * d.τ R₀ + d.σ R₀ ≤ k * d.y := by
  obtain ⟨J, W, _, hW_sub, _, hW_eq, hJ_le, _, hEq3b, hEq4⟩ := d.protected_image_bound hR₀
  have hW_asym : W ⊆ (d.Good R₀).biUnion (fun a => D.asym.inNbrs a) := by
    intro v hvW
    have hvR₀ : v ∈ R₀ := (Finset.mem_inter.mp (hW_sub hvW)).2
    have hvIn : v ∈ D.inNbrsOnSet d.F (d.Good R₀) := (Finset.mem_inter.mp (hW_eq ▸ hvW)).2
    rcases (Finset.mem_filter.mp hvIn).2 with ⟨a, haGood, hva⟩
    have haNotBad : a ∉ d.Bad R₀ := (Finset.mem_sdiff.mp haGood).2
    have haDis : a ∈ d.H_A R₀ := (Finset.mem_sdiff.mp haGood).1
    have hnot_av : ¬ D.adj a v := fun hav =>
      haNotBad (Finset.mem_filter.mpr ⟨haDis, v, hvR₀, hav⟩)
    exact Finset.mem_biUnion.mpr ⟨a, haGood, D.asym.mem_inNbrsOn.mpr ⟨Finset.mem_univ v, hva, hnot_av⟩⟩
  have hGood_sub_A : d.Good R₀ ⊆ d.A :=
    Finset.sdiff_subset.trans (Finset.filter_subset _ d.A)
  have hW_le : W.card ≤ k * (d.Good R₀).card := calc
    W.card ≤ ((d.Good R₀).biUnion (fun a => D.asym.inNbrs a)).card := Finset.card_le_card hW_asym
    _ ≤ ∑ a ∈ d.Good R₀, D.asym.inDeg a := Finset.card_biUnion_le
    _ ≤ ∑ _a ∈ d.Good R₀, k := Finset.sum_le_sum fun a ha => hA_asym a (hGood_sub_A ha)
    _ = k * (d.Good R₀).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hGood_card : (d.Good R₀).card = (d.H_A R₀).card - (d.Bad R₀).card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have hBad_le : (d.Bad R₀).card ≤ (d.H_A R₀).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hσ_le : d.σ R₀ ≤ d.τ R₀ := d.σ_le_τ R₀
  have hB_W_le : (d.Bad R₀).card + W.card ≤ k * (d.H_A R₀).card := by
    have h1 : (d.Bad R₀).card ≤ k * (d.Bad R₀).card := Nat.le_mul_of_pos_left _ (by omega)
    have h2 : k * (d.Bad R₀).card + k * ((d.H_A R₀).card - (d.Bad R₀).card) = k * (d.H_A R₀).card := by
      rw [← mul_add, Nat.add_sub_of_le hBad_le]
    rw [hGood_card] at hW_le
    omega
  have hStep1 : d.E R₀ + d.σ R₀ ≤ (d.Z \ R₀).card + k * (d.H_A R₀).card := by omega
  have hStep2 : k * d.E R₀ + k * d.τ R₀ + k * (d.H_A R₀).card + k * (d.Z \ R₀).card ≤ k * d.y := by
    have hmul := Nat.mul_le_mul_left k hEq3b
    linarith
  have hz_le : (d.Z \ R₀).card ≤ k * (d.Z \ R₀).card := Nat.le_mul_of_pos_left _ (by omega)
  have hkE : (k + 1) * d.E R₀ = k * d.E R₀ + d.E R₀ := by ring
  omega

/-- **Total-Degree Pricing (`Astra #129 §1.2`, Eq. (6)):**
Projected directly from `ObligationPruning.dynamic_obligation_pruning_from_decomp`. -/
theorem total_deg_pricing {d_max : ℕ} (hd : 2 ≤ d_max) (hΔ : ∀ v : V, D.inDeg v ≤ d_max)
    {R₀ : Finset V} (hR₀ : D.IsQuasiKernelOn d.F 2 R₀) :
    d_max * d.E R₀ + (d_max - 1) * d.τ R₀ + d.σ R₀ ≤ (d_max - 1) * d.y := by
  obtain ⟨_, _, _, _, _, _, hIneq⟩ :=
    dynamic_obligation_pruning_from_decomp D hd hΔ d.hQ d.hQ_min d.hPQ d.hPA d.hpriv_inj
      (fun p hp => ⟨(d.hpriv_spec p hp).1, (d.hpriv_spec p hp).2.1⟩)
      (fun x hx => ⟨d.hex_adj x hx, d.hex_F x hx⟩) hR₀
  change d_max * d.E R₀ + (d_max - 1) * d.τ R₀ + d.σ R₀ + _ + _ + _ ≤ (d_max - 1) * d.y at hIneq
  omega

/-- **Global QK Trimming (`Astra #129 §1.3`, Eq. (7)):**
For **ANY** 2-quasi-kernel `Q*` of `D`, `E* + τ* + |Z \ Q*| ≤ y`. -/
theorem global_trim {Qstar : Finset V} (hQstar : D.IsQuasiKernel 2 Qstar) :
    (∑ v ∈ d.T ∩ D.closedIn Qstar, (d.w v - 1)) +
      (d.T ∩ D.inNbrsSet Qstar).card + (d.Z \ Qstar).card ≤ d.y := by
  let Dstar : Finset V := d.T ∩ D.closedIn Qstar
  let Estar : ℕ := ∑ v ∈ Dstar, (d.w v - 1)
  let τstar : ℕ := (d.T ∩ D.inNbrsSet Qstar).card
  let Xelig : Finset V := (d.X ∩ Qstar).filter (fun x => d.ex x ∈ Dstar)
  have hXelig_sub_Qstar : Xelig ⊆ Qstar := (Finset.filter_subset _ _).trans Finset.inter_subset_right
  have hXelig_sub_X : Xelig ⊆ d.X := (Finset.filter_subset _ _).trans Finset.inter_subset_left
  let cands : Finset (Finset V) :=
    Xelig.powerset.filter (fun S => D.inNbrsSet ((Qstar \ Xelig) ∪ S) = D.inNbrsSet Qstar)
  have hXelig_mem : Xelig ∈ cands := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, by rw [Finset.sdiff_union_of_subset hXelig_sub_Qstar]⟩
  obtain ⟨S, hS_mem, hS_min⟩ := Finset.exists_min_image cands Finset.card ⟨Xelig, hXelig_mem⟩
  have hS_sub : S ⊆ Xelig := Finset.mem_powerset.mp (Finset.mem_filter.mp hS_mem).1
  have hS_inEq : D.inNbrsSet ((Qstar \ Xelig) ∪ S) = D.inNbrsSet Qstar := (Finset.mem_filter.mp hS_mem).2
  let Q' : Finset V := (Qstar \ Xelig) ∪ S
  have hQ'_sub : Q' ⊆ Qstar := Finset.union_subset Finset.sdiff_subset (hS_sub.trans hXelig_sub_Qstar)
  have hdisj_QS : Disjoint (Qstar \ Xelig) S := Finset.sdiff_disjoint.mono_right hS_sub
  -- `Q'` is a valid 2-QK of `D`.
  have hQ'_qk : D.IsQuasiKernel 2 Q' := by
    refine ⟨Finset.subset_univ _, fun a ha b hb => hQstar.2.1 a (hQ'_sub ha) b (hQ'_sub hb), fun v _ => ?_⟩
    change v ∈ D.iterClosedIn 2 Q'
    by_cases hvQ' : v ∈ Q'
    · exact D.iterClosedIn_mono_step (Nat.zero_le 2) Q' (by rwa [D.iterClosedIn_zero])
    · by_cases hvQs : v ∈ Qstar
      · have hvElig : v ∈ Xelig := by
          by_contra hnot
          exact hvQ' (Finset.mem_union_left S (Finset.mem_sdiff.mpr ⟨hvQs, hnot⟩))
        have hvX : v ∈ d.X := hXelig_sub_X hvElig
        have hexDstar : d.ex v ∈ Dstar := (Finset.mem_filter.mp hvElig).2
        have hexB : d.ex v ∈ D.closedIn Qstar := (Finset.mem_inter.mp hexDstar).2
        rcases D.mem_closedIn.mp hexB with hexQs | ⟨q, hqQs, hexq⟩
        · have hexNotElig : d.ex v ∉ Xelig := fun h =>
            Finset.disjoint_left.mp d.disjoint_F_Q (d.hex_F v hvX)
              (Finset.mem_sdiff.mp (hXelig_sub_X h)).1
          have hexQ' : d.ex v ∈ Q' := Finset.mem_union_left S (Finset.mem_sdiff.mpr ⟨hexQs, hexNotElig⟩)
          have hv1 : v ∈ D.iterClosedIn 1 Q' := by
            rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨d.ex v, hexQ', d.hex_adj v hvX⟩
          exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hv1
        · have hexIn : d.ex v ∈ D.inNbrsSet Q' := by
            rw [hS_inEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hqQs, hexq⟩
          rcases (Finset.mem_filter.mp hexIn).2 with ⟨q', hq'Q', hexq'⟩
          have hex1 : d.ex v ∈ D.iterClosedIn 1 Q' := by
            rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨q', hq'Q', hexq'⟩
          rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
          exact Or.inr ⟨d.ex v, hex1, d.hex_adj v hvX⟩
      · have hv2 : v ∈ D.iterClosedIn 2 Qstar := hQstar.2.2 (Finset.mem_univ v)
        rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.iterClosedIn_one, D.mem_closedIn] at hv2
        rcases hv2 with hv1 | ⟨u, hu1, hvu⟩
        · rcases D.mem_closedIn.mp hv1 with h1 | ⟨q, hq, hvq⟩
          · exact False.elim (hvQs h1)
          · have hvIn : v ∈ D.inNbrsSet Q' := by
              rw [hS_inEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, hvq⟩
            rcases (Finset.mem_filter.mp hvIn).2 with ⟨q', hq'Q', hvq'⟩
            have hv1' : v ∈ D.iterClosedIn 1 Q' := by
              rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨q', hq'Q', hvq'⟩
            exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hv1'
        · rcases D.mem_closedIn.mp hu1 with huQs | ⟨q, hq, huq⟩
          · have hvIn : v ∈ D.inNbrsSet Q' := by
              rw [hS_inEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, huQs, hvu⟩
            rcases (Finset.mem_filter.mp hvIn).2 with ⟨q', hq'Q', hvq'⟩
            have hv1' : v ∈ D.iterClosedIn 1 Q' := by
              rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨q', hq'Q', hvq'⟩
            exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hv1'
          · have huIn : u ∈ D.inNbrsSet Q' := by
              rw [hS_inEq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, huq⟩
            rcases (Finset.mem_filter.mp huIn).2 with ⟨q', hq'Q', huq'⟩
            have hu1' : u ∈ D.iterClosedIn 1 Q' := by
              rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨q', hq'Q', huq'⟩
            rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
            exact Or.inr ⟨u, hu1', hvu⟩
  have hQ_le_Q' : d.Q.card ≤ Q'.card := d.hQ_min Q' hQ'_qk
  -- Private predecessors for `S`, disjoint from `(P ∩ Q*).image priv` and `A ∩ Q*`, all in `A`.
  have hex_privS : ∀ x ∈ S, ∃ a ∈ d.A, D.adj a x ∧ ∀ q' ∈ Q', q' ≠ x → ¬ D.adj a q' := by
    intro x hxS
    have hnot_eq : D.inNbrsSet ((Qstar \ Xelig) ∪ S.erase x) ≠ D.inNbrsSet Qstar := by
      intro heq
      have hmem : S.erase x ∈ cands := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr ((Finset.erase_subset x S).trans hS_sub), heq⟩
      have hlt : (S.erase x).card < S.card := Finset.card_erase_lt_of_mem hxS
      have hle := hS_min (S.erase x) hmem
      omega
    have hsub : D.inNbrsSet ((Qstar \ Xelig) ∪ S.erase x) ⊆ D.inNbrsSet Qstar := by
      rw [← hS_inEq]
      intro u hu
      rcases (Finset.mem_filter.mp hu).2 with ⟨q', hq', huq'⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ u, q', ?_, huq'⟩
      rcases Finset.mem_union.mp hq' with h1 | h2
      · exact Finset.mem_union_left S h1
      · exact Finset.mem_union_right _ (Finset.erase_subset x S h2)
    have hex_a : ∃ a ∈ D.inNbrsSet Qstar, a ∉ D.inNbrsSet ((Qstar \ Xelig) ∪ S.erase x) := by
      by_contra hnone; push Not at hnone
      exact hnot_eq (Finset.Subset.antisymm hsub hnone)
    rcases hex_a with ⟨a, haIn, haNot⟩
    rw [← hS_inEq] at haIn
    rcases (Finset.mem_filter.mp haIn).2 with ⟨q', hq'Q', haq'⟩
    have hqx : q' = x := by
      by_contra hne
      apply haNot
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, q', ?_, haq'⟩
      rcases Finset.mem_union.mp hq'Q' with h1 | h2
      · exact Finset.mem_union_left _ h1
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, h2⟩)
    rw [hqx] at haq'
    have haA : a ∈ d.A := Finset.mem_filter.mpr
      ⟨Finset.mem_univ a, x, (Finset.mem_sdiff.mp (hXelig_sub_X (hS_sub hxS))).1, haq'⟩
    refine ⟨a, haA, haq', fun q'' hq'' hne haq'' => haNot ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ a, q'', ?_, haq''⟩
    rcases Finset.mem_union.mp hq'' with h1 | h2
    · exact Finset.mem_union_left _ h1
    · exact Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hne, h2⟩)
  let privS : V → V := fun x => if hx : x ∈ S then (hex_privS x hx).choose else x
  have hprivS_spec : ∀ x ∈ S, privS x ∈ d.A ∧ D.adj (privS x) x ∧
      ∀ q' ∈ Q', q' ≠ x → ¬ D.adj (privS x) q' := fun x hx => by
    simp only [privS, hx, ↓reduceDIte]; exact (hex_privS x hx).choose_spec
  have hprivS_inj : Set.InjOn privS S := by
    intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' : x₁ ∈ S := Finset.mem_coe.mp hx₁
    have hx₂' : x₂ ∈ S := Finset.mem_coe.mp hx₂
    by_contra hne
    exact (hprivS_spec x₁ hx₁').2.2 x₂ (Finset.mem_union_right _ hx₂') (Ne.symm hne)
      (heq ▸ (hprivS_spec x₂ hx₂').2.1)
  have hA_pack : S.card + (d.P ∩ Qstar).card + (d.A ∩ Qstar).card ≤ d.A.card := by
    let I₁ : Finset V := S.image privS
    let I₂ : Finset V := (d.P ∩ Qstar).image d.priv
    let I₃ : Finset V := d.A ∩ Qstar
    have hI₁_A : I₁ ⊆ d.A := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩; exact (hprivS_spec x hx).1
    have hI₂_A : I₂ ⊆ d.A := fun a ha => by
      rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
      exact (d.hpriv_spec p (Finset.mem_inter.mp hp).1).1
    have hI₃_A : I₃ ⊆ d.A := Finset.inter_subset_left
    have hd12 : Disjoint I₁ I₂ := Finset.disjoint_left.mpr fun a h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨x, hxS, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨p, hpPQ, heq⟩
      have hpP : p ∈ d.P := (Finset.mem_inter.mp hpPQ).1
      have hpQs : p ∈ Qstar := (Finset.mem_inter.mp hpPQ).2
      have hpNotElig : p ∉ Xelig := fun h => (Finset.mem_sdiff.mp (hXelig_sub_X h)).2 hpP
      have hpQ' : p ∈ Q' := Finset.mem_union_left S (Finset.mem_sdiff.mpr ⟨hpQs, hpNotElig⟩)
      have hpx : p ≠ x := fun h => hpNotElig (h ▸ hS_sub hxS)
      exact (hprivS_spec x hxS).2.2 p hpQ' hpx (heq ▸ (d.hpriv_spec p hpP).2.1)
    have hd13 : Disjoint I₁ I₃ := Finset.disjoint_left.mpr fun a h1 h3 => by
      rcases Finset.mem_image.mp h1 with ⟨x, hxS, rfl⟩
      exact hQstar.2.1 _ (Finset.mem_inter.mp h3).2 x (hXelig_sub_Qstar (hS_sub hxS))
        (hprivS_spec x hxS).2.1
    have hd23 : Disjoint I₂ I₃ := Finset.disjoint_left.mpr fun a h2 h3 => by
      rcases Finset.mem_image.mp h2 with ⟨p, hpPQ, rfl⟩
      exact hQstar.2.1 _ (Finset.mem_inter.mp h3).2 p (Finset.mem_inter.mp hpPQ).2
        (d.hpriv_spec p (Finset.mem_inter.mp hpPQ).1).2.1
    have hcard_u : (I₁ ∪ I₂ ∪ I₃).card = I₁.card + I₂.card + I₃.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
        Finset.card_union_of_disjoint hd12]
    have hI₁_c : I₁.card = S.card := Finset.card_image_of_injOn hprivS_inj
    have hI₂_c : I₂.card = (d.P ∩ Qstar).card :=
      Finset.card_image_of_injOn (d.hpriv_inj.mono Finset.inter_subset_left)
    have hle : (I₁ ∪ I₂ ∪ I₃).card ≤ d.A.card :=
      Finset.card_le_card (Finset.union_subset (Finset.union_subset hI₁_A hI₂_A) hI₃_A)
    rw [hcard_u, hI₁_c, hI₂_c] at hle
    exact hle
  -- Upper bound on `((X ∩ Q*) \ Xelig).card` via `Dstar` fibers.
  have hX_rem : ((d.X ∩ Qstar) \ Xelig).card + ∑ v ∈ Dstar, d.w v ≤ d.X.card := by
    let Fib : Finset V := Dstar.biUnion (fun v => d.X.filter (fun x => d.ex x = v))
    have hdisj_fib : Set.PairwiseDisjoint (↑Dstar : Set V)
        (fun v => d.X.filter (fun x => d.ex x = v)) := fun v₁ _ v₂ _ hne =>
      Finset.disjoint_left.mpr fun x h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hFib_card : Fib.card = ∑ v ∈ Dstar, d.w v := Finset.card_biUnion hdisj_fib
    have hFib_sub : Fib ⊆ d.X := Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ d.X
    have hRem_sub : (d.X ∩ Qstar) \ Xelig ⊆ d.X := Finset.sdiff_subset.trans Finset.inter_subset_left
    have hdisj_RF : Disjoint ((d.X ∩ Qstar) \ Xelig) Fib := Finset.disjoint_left.mpr fun x h1 h2 => by
      rcases Finset.mem_biUnion.mp h2 with ⟨v, hvD, hxv⟩
      have heq : d.ex x = v := (Finset.mem_filter.mp hxv).2
      exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp h1).1, heq ▸ hvD⟩)
    rw [← hFib_card, ← Finset.card_union_of_disjoint hdisj_RF]
    exact Finset.card_le_card (Finset.union_subset hRem_sub hFib_sub)
  have hsum_Dstar : ∑ v ∈ Dstar, d.w v = Estar + τstar + (d.T ∩ Qstar).card := by
    have hsplit : Dstar = (d.T ∩ Qstar) ∪ (d.T ∩ D.inNbrsSet Qstar) := by
      ext v
      simp only [Dstar, Finset.mem_inter, Finset.mem_union, D.mem_closedIn,
        HoleRotation.Digraph.inNbrsSet, HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter,
        Finset.mem_univ, true_and]
      tauto
    have hdisj : Disjoint (d.T ∩ Qstar) (d.T ∩ D.inNbrsSet Qstar) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨q, hq, hvq⟩
        exact hQstar.2.1 v (Finset.mem_inter.mp h1).2 q hq hvq
    have h1 : Estar + Dstar.card = ∑ v ∈ Dstar, d.w v := by
      have hsum1 : ∑ v ∈ Dstar, (d.w v - 1) + ∑ _v ∈ Dstar, 1 = ∑ v ∈ Dstar, d.w v := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hw1 : 1 ≤ d.w v := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).1).2
        omega
      simpa [Estar] using hsum1
    have hcard : Dstar.card = (d.T ∩ Qstar).card + τstar := by
      rw [hsplit, Finset.card_union_of_disjoint hdisj]
    omega
  -- Decompose `Q'` across the five parts `P, X, A, T, Z` of `V`.
  have hQ'_bound : Q'.card ≤ (d.P ∩ Qstar).card + ((d.X ∩ Qstar) \ Xelig).card + S.card +
      (d.A ∩ Qstar).card + (d.T ∩ Qstar).card + (d.Z ∩ Qstar).card := by
    have hsub : Q' ⊆ (d.P ∩ Qstar) ∪ ((d.X ∩ Qstar) \ Xelig) ∪ S ∪
        (d.A ∩ Qstar) ∪ (d.T ∩ Qstar) ∪ (d.Z ∩ Qstar) := by
      intro v hvQ'
      have hvQs : v ∈ Qstar := hQ'_sub hvQ'
      by_cases hvP : v ∈ d.P
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hvP, hvQs⟩)))))
      · by_cases hvX : v ∈ d.X
        · by_cases hvS : v ∈ S
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ hvS)))
          · have hvNotElig : v ∉ Xelig := fun h => by
              rcases Finset.mem_union.mp hvQ' with h1 | h2
              · exact (Finset.mem_sdiff.mp h1).2 h
              · exact hvS h2
            exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_right _
                (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr ⟨hvX, hvQs⟩, hvNotElig⟩)))))
        · by_cases hvA : v ∈ d.A
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvA, hvQs⟩)))
          · have hvF : v ∈ d.F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvB => by
              rcases D.mem_closedIn.mp hvB with hvQ | ⟨q, hqQ, hvq⟩
              · exact hvX (Finset.mem_sdiff.mpr ⟨hvQ, hvP⟩)
              · exact hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ v, q, hqQ, hvq⟩)⟩
            by_cases hvT : v ∈ d.T
            · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hvT, hvQs⟩))
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hvF, hvT⟩, hvQs⟩)
    calc Q'.card
        ≤ ((d.P ∩ Qstar) ∪ ((d.X ∩ Qstar) \ Xelig) ∪ S ∪ (d.A ∩ Qstar) ∪ (d.T ∩ Qstar) ∪ (d.Z ∩ Qstar)).card :=
          Finset.card_le_card hsub
      _ ≤ ((d.P ∩ Qstar) ∪ ((d.X ∩ Qstar) \ Xelig) ∪ S ∪ (d.A ∩ Qstar) ∪ (d.T ∩ Qstar)).card +
            (d.Z ∩ Qstar).card := Finset.card_union_le _ _
      _ ≤ ((d.P ∩ Qstar) ∪ ((d.X ∩ Qstar) \ Xelig) ∪ S ∪ (d.A ∩ Qstar)).card +
            (d.T ∩ Qstar).card + (d.Z ∩ Qstar).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ ((d.P ∩ Qstar) ∪ ((d.X ∩ Qstar) \ Xelig) ∪ S).card +
            (d.A ∩ Qstar).card + (d.T ∩ Qstar).card + (d.Z ∩ Qstar).card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _
      _ ≤ ((d.P ∩ Qstar) ∪ ((d.X ∩ Qstar) \ Xelig)).card + S.card +
            (d.A ∩ Qstar).card + (d.T ∩ Qstar).card + (d.Z ∩ Qstar).card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _
      _ ≤ (d.P ∩ Qstar).card + ((d.X ∩ Qstar) \ Xelig).card + S.card +
            (d.A ∩ Qstar).card + (d.T ∩ Qstar).card + (d.Z ∩ Qstar).card :=
          Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
            (Nat.add_le_add_right (Finset.card_union_le _ _) _) _) _) _
  have hZ_split : (d.Z \ Qstar).card + (d.Z ∩ Qstar).card = d.Z.card :=
    Finset.card_sdiff_add_card_inter d.Z Qstar
  have hQ_split : d.Q.card = d.P.card + d.X.card := by
    have h1 := Finset.card_sdiff_of_subset d.hPQ
    have h2 := Finset.card_le_card d.hPQ
    dsimp only [X] at h1 ⊢; omega
  have hPA := d.P_card_le_A_card
  change Estar + τstar + (d.Z \ Qstar).card ≤ d.Z.card + (d.A.card - d.P.card)
  omega

end MinQKDecomp

/-- Existence of a full `MinQKDecomp` for any given minimum-cardinality 2-QK `Q` of a sink-free digraph. -/
theorem exists_minQKDecomp_of_min_qk (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree)
    {Q : Finset V} (hQ : D.IsQuasiKernel 2 Q)
    (hQ_min : ∀ Q' : Finset V, D.IsQuasiKernel 2 Q' → Q.card ≤ Q'.card) :
    ∃ d : MinQKDecomp D, d.Q = Q := by
  let A : Finset V := D.inNbrsSet Q
  let F : Finset V := Finset.univ \ D.closedIn Q
  obtain ⟨P, hPQ, hPA, priv, hpriv_inj, hpriv_spec⟩ := exists_minimal_inCover D Q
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
      · exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, q, hqQ, huq⟩, hvu⟩
  have hX_exit_F : ∀ x ∈ Q \ P, ∀ u : V, D.adj x u → u ∈ F := by
    intro x hxX u hxu
    have hxQ : x ∈ Q := (Finset.mem_sdiff.mp hxX).1
    have hxNotP : x ∉ P := (Finset.mem_sdiff.mp hxX).2
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun huB => ?_⟩
    rcases D.mem_closedIn.mp huB with huQ | ⟨q, hqQ, huq⟩
    · exact hQ.2.1 x hxQ u huQ hxu
    · have huA : u ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ u, q, hqQ, huq⟩
      rw [← hPA] at huA
      rcases (Finset.mem_filter.mp huA).2 with ⟨p, hpP, hup⟩
      let Q' : Finset V := Q.erase x
      have hPQ' : P ⊆ Q' := fun z hzP =>
        Finset.mem_erase.mpr ⟨fun h => hxNotP (h ▸ hzP), hPQ hzP⟩
      have hQ'_qk : D.IsQuasiKernel 2 Q' := by
        refine ⟨Finset.subset_univ _, fun a ha b hb =>
          hQ.2.1 a (Finset.erase_subset x Q ha) b (Finset.erase_subset x Q hb), fun v _ => ?_⟩
        change v ∈ D.iterClosedIn 2 Q'
        by_cases hvQ' : v ∈ Q'
        · exact D.iterClosedIn_mono_step (Nat.zero_le 2) Q' (by rwa [D.iterClosedIn_zero])
        · by_cases hvx : v = x
          · subst hvx
            have hu1 : u ∈ D.iterClosedIn 1 Q' := by
              rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨p, hPQ' hpP, hup⟩
            rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
            exact Or.inr ⟨u, hu1, hxu⟩
          · by_cases hvA : v ∈ A
            · rw [← hPA] at hvA
              rcases (Finset.mem_filter.mp hvA).2 with ⟨p', hp'P, hvp'⟩
              have hv1 : v ∈ D.iterClosedIn 1 Q' := by
                rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨p', hPQ' hp'P, hvp'⟩
              exact D.iterClosedIn_mono_step (by omega : 1 ≤ 2) Q' hv1
            · have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, fun hvB => by
                rcases D.mem_closedIn.mp hvB with hvQ | ⟨q', hq'Q, hvq'⟩
                · exact hvQ' (Finset.mem_erase.mpr ⟨hvx, hvQ⟩)
                · exact hvA (Finset.mem_filter.mpr ⟨Finset.mem_univ v, q', hq'Q, hvq'⟩)⟩
              obtain ⟨a, haA, hva⟩ := hF_exit_A v hvF
              rw [← hPA] at haA
              rcases (Finset.mem_filter.mp haA).2 with ⟨p', hp'P, hap'⟩
              have ha1 : a ∈ D.iterClosedIn 1 Q' := by
                rw [D.iterClosedIn_one, D.mem_closedIn]; exact Or.inr ⟨p', hPQ' hp'P, hap'⟩
              rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
              exact Or.inr ⟨a, ha1, hva⟩
      have hle := hQ_min Q' hQ'_qk
      have hlt : Q'.card < Q.card := Finset.card_erase_lt_of_mem hxQ
      omega
  choose ex hex using hsf
  exact ⟨⟨Q, P, priv, ex, hQ, hQ_min, hPQ, hPA, hpriv_inj, hpriv_spec,
    fun x _ => hex x, fun x hx => hX_exit_F x hx (ex x) (hex x)⟩, rfl⟩

/-- Every finite loopless sink-free digraph has a `MinQKDecomp`. -/
theorem exists_minQKDecomp (D : HoleRotation.Digraph V) (hsf : D.IsSinkFree) :
    Nonempty (MinQKDecomp D) := by
  obtain ⟨Q, hQ, hQ_min⟩ := exists_min_qk D
  obtain ⟨d, _⟩ := exists_minQKDecomp_of_min_qk D hsf hQ hQ_min
  exact ⟨d⟩

end Section1

/-! ## Section 2: Parameterized Heavy-Target Lemma & Unrestricted `Δ⁻_asym ≤ 5 ⇒ 2q₂ ≤ n` (§2) -/

section Section2

variable {V : Type*} [Fintype V]

private lemma perm_exists_period {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) :
    ∃ p > 0, (σ^[p]) a = a := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (σ^[n]) a)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · refine ⟨j - i, by omega, ?_⟩
    apply σ.injective.iterate i
    rw [← Function.iterate_add_apply, show i + (j - i) = j by omega]; exact heq.symm
  · refine ⟨i - j, by omega, ?_⟩
    apply σ.injective.iterate j
    rw [← Function.iterate_add_apply, show j + (i - j) = i by omega]; exact heq

private lemma perm_iter_symm {β : Type*} [Finite β] (σ : Equiv.Perm β) (a : β) (k : ℕ) :
    ∃ m : ℕ, (σ^[m]) ((σ^[k]) a) = a ∧ (σ.symm^[m]) a = (σ^[k]) a := by
  obtain ⟨p, hp, hpa⟩ := perm_exists_period σ a
  have hmul_p : ∀ q : ℕ, (σ^[q * p]) a = a := by
    intro q; induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul, Function.iterate_add_apply, hpa, ih]
  have hkq : k ≤ (k + 1) * p :=
    (Nat.le_succ k).trans (by simpa using Nat.mul_le_mul_left (k + 1) hp)
  let m := (k + 1) * p - k
  have hfwd : (σ^[m]) ((σ^[k]) a) = a := by
    rw [← Function.iterate_add_apply, show m + k = (k + 1) * p by omega, hmul_p (k + 1)]
  have hcomp : ∀ (n : ℕ) (x : β), (σ^[n]) ((σ.symm^[n]) x) = x := fun n x => by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply, ih, Equiv.apply_symm_apply]
  have hbwd : (σ.symm^[m]) a = (σ^[k]) a := by
    apply σ.injective.iterate m; rw [hcomp m a, hfwd]
  exact ⟨m, hfwd, hbwd⟩

private lemma transGen_of_trans_reflTrans {β : Type*} {r : β → β → Prop} {a b c : β}
    (h1 : Relation.TransGen r a b) (h2 : Relation.ReflTransGen r b c) :
    Relation.TransGen r a c := by
  induction h2 with
  | refl => exact h1
  | tail _ hxy ih => exact Relation.TransGen.tail ih hxy

omit [Fintype V] in
/-- Union of two `H`-acyclic sets with zero arcs from the second into the first is `H`-acyclic. -/
lemma isAcyclic_union_of_no_back_arcs (H : HoleRotation.Digraph V) {A B : Finset V}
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
/-- Contracted two-color hole-rotation target on `V₂ ∪ W ∪ V₄` via `IndegreeFive.two_color_hole_rotation_loops`. -/
private lemma contracted_two_color_target (H : HoleRotation.Digraph V) (hH_ori : H.IsOriented)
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
  let G : LoopDigraph α :=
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
    two_color_hole_rotation_loops G Gb hGb_ori (fun _ _ h => Or.inl h) hG_inDeg
  let R : Finset V := Rα.image Subtype.val
  let B : Finset V := Bα.image Subtype.val
  have hR_sub_V₂ : R ⊆ V₂ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hB_sub_V₂ : B ⊆ V₂ := fun v hv => by rcases Finset.mem_image.mp hv with ⟨u, _, rfl⟩; exact u.2
  have hR_card : R.card = Rα.card := Finset.card_image_of_injective Rα Subtype.val_injective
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
        intro ha hb
        exact Relation.TransGen.tail (ih ha (hB_sub_V₂ hyz.1))
          ⟨hmem (hB_sub_V₂ hyz.1) hyz.1, hmem hb hyz.2.1, hyz.2.2⟩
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
    have hV₄_acyc : H.IsAcyclic V₄ := H.isAcyclic_of_isIndep fun u hu v hv hadj => by
      have h0 := hV₄_in v hv
      have hpos : 0 < H.inDegOn Hv v := Finset.card_pos.mpr ⟨u, H.mem_inNbrsOn.mpr ⟨hV₄_sub hu, hadj⟩⟩
      omega
    rw [Finset.union_comm]
    refine isAcyclic_union_of_no_back_arcs H hV₄_acyc hRW_acyc fun b hb a ha hadj => ?_
    have hbHv : b ∈ Hv := by
      rcases Finset.mem_union.mp hb with hbR | hbW
      · exact hV₂_sub (hR_sub_V₂ hbR)
      · exact hW_sub hbW
    have h0 := hV₄_in a ha
    have hpos : 0 < H.inDegOn Hv a := Finset.card_pos.mpr ⟨b, H.mem_inNbrsOn.mpr ⟨hbHv, hadj⟩⟩
    omega
  have hK'_max : ∀ S : Finset V, S ⊆ H' → H.IsAcyclic S → S.card ≤ (R ∪ W ∪ V₄).card := by
    intro S hSH' hS_acyc
    let Wmiss : Finset V := W \ S
    let Del : Finset α := Finset.univ.filter (fun u : α => ∃ x ∈ Wmiss, WReachFrom u.1 x)
    have hDel_le : Del.card ≤ Wmiss.card := by
      let f : V → Option α := fun x =>
        if hex : ∃ u : α, WReachFrom u.1 x then some hex.choose else none
      have hsub : Del.image (some : α → Option α) ⊆ Wmiss.image f := by
        intro o ho
        rcases Finset.mem_image.mp ho with ⟨u, hu, rfl⟩
        rcases (Finset.mem_filter.mp hu).2 with ⟨x, hxW, hreach⟩
        refine Finset.mem_image.mpr ⟨x, hxW, ?_⟩
        have hex : ∃ u' : α, WReachFrom u'.1 x := ⟨u, hreach⟩
        simp only [f, hex, ↓reduceDIte]
        congr 1; exact Subtype.ext (hWReach_uniq hex.choose_spec hreach)
      rw [← Finset.card_image_of_injective Del (Option.some_injective α)]
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    let RS : Finset α := Finset.univ.filter (fun u : α => u.1 ∈ S ∧ u ∉ Del)
    have hRS_acyc : G.IsAcyclic RS := by
      intro u hu
      have hlift_step : ∀ {a b : α}, G.stepIn RS a b → Relation.TransGen (H.stepIn S) a.1 b.1 := by
        intro a b hab
        have haS : a.1 ∈ S := (Finset.mem_filter.mp hab.1).2.1
        have haNotDel : a ∉ Del := (Finset.mem_filter.mp hab.1).2.2
        have hbS : b.1 ∈ S := (Finset.mem_filter.mp hab.2.1).2.1
        rcases hab.2.2 with hdir | ⟨x, hxW, hxb, hreach⟩
        · exact Relation.TransGen.single ⟨haS, hbS, hdir⟩
        · rcases hreach with ⟨ha2, _, x₀, hx₀W, hax₀, hpath⟩
          have hinS : ∀ z ∈ W, Relation.ReflTransGen (H.stepIn W) x₀ z → z ∈ S := by
            intro z hzW hrz
            by_contra hzNotS
            exact haNotDel (Finset.mem_filter.mpr ⟨Finset.mem_univ a, z,
              Finset.mem_sdiff.mpr ⟨hzW, hzNotS⟩, ha2, hzW, x₀, hx₀W, hax₀, hrz⟩)
          have hlift_path : ∀ z, Relation.ReflTransGen (H.stepIn W) x₀ z →
              Relation.ReflTransGen (H.stepIn S) x₀ z := by
            intro z hrz
            induction hrz with
            | refl => exact Relation.ReflTransGen.refl
            | @tail p q hrp hpq ih =>
              exact Relation.ReflTransGen.tail ih
                ⟨hinS p hpq.1 hrp, hinS q hpq.2.1 (Relation.ReflTransGen.tail hrp hpq), hpq.2.2⟩
          have h1 : Relation.TransGen (H.stepIn S) a.1 x₀ :=
            Relation.TransGen.single ⟨haS, hinS x₀ hx₀W Relation.ReflTransGen.refl, hax₀⟩
          have h2 : Relation.TransGen (H.stepIn S) a.1 x :=
            transGen_of_trans_reflTrans h1 (hlift_path x hpath)
          exact Relation.TransGen.tail h2 ⟨hinS x hxW hpath, hbS, hxb⟩
      have hlift : ∀ {a b : α}, Relation.TransGen (G.stepIn RS) a b →
          Relation.TransGen (H.stepIn S) a.1 b.1 := by
        intro a b hab
        induction hab with
        | single h => exact hlift_step h
        | tail _ hbc ih => exact ih.trans (hlift_step hbc)
      exact hS_acyc u.1 (hlift hu)
    have hRS_le_R : RS.card ≤ Rα.card := hRα_max RS hRS_acyc
    have hK'_card : (R ∪ W ∪ V₄).card = Rα.card + W.card + V₄.card := by
      have hdisj_RW : Disjoint R W := hdisj_V₂W.mono_left hR_sub_V₂
      have hdisj_RW_V₄ : Disjoint (R ∪ W) V₄ := Finset.disjoint_union_left.mpr
        ⟨hdisj_V₂V₄.mono_left hR_sub_V₂, hdisj_WV₄⟩
      rw [Finset.card_union_of_disjoint hdisj_RW_V₄, Finset.card_union_of_disjoint hdisj_RW, hR_card]
    have hS_V₂_le : (S ∩ V₂).card ≤ RS.card + Del.card := by
      have hsub : S ∩ V₂ ⊆ (RS ∪ Del).image Subtype.val := by
        intro z hz
        rcases Finset.mem_inter.mp hz with ⟨hzS, hz2⟩
        by_cases hD : (⟨z, hz2⟩ : α) ∈ Del
        · exact Finset.mem_image.mpr ⟨⟨z, hz2⟩, Finset.mem_union_right RS hD, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨z, hz2⟩, Finset.mem_union_left Del
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzS, hD⟩), rfl⟩
      calc (S ∩ V₂).card
          ≤ ((RS ∪ Del).image Subtype.val).card := Finset.card_le_card hsub
        _ ≤ (RS ∪ Del).card := Finset.card_image_le
        _ ≤ RS.card + Del.card := Finset.card_union_le RS Del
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
      have hd1 : Disjoint (S ∩ V₂) (S ∩ W) := hdisj_V₂W.mono Finset.inter_subset_right Finset.inter_subset_right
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
    have hsub : V₂ \ (R ∪ B) ⊆ (Finset.univ \ (Rα ∪ Bα)).image Subtype.val := by
      intro v hv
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

omit [Fintype V] in
/-- **Parameterized Heavy-Target Lemma (`Astra #129 §2`, Eq. (8)):**
For ANY heavy subset `H₀` with `2 ≤ w(v)` and `d⁻_{D^a[H₀]}(v) + w(v) ≤ 4`, builds an asymmetric
DAG target `K_target ⊆ H₀` and the disjoint cycle partition `orbits` of the weight-3 cycles `Cyc`,
satisfying Eq. (8) and the exact cycle credit bounds for **EVERY** independent direct cover `R`. -/
theorem heavy_target_on_subset [Fintype V] (D : HoleRotation.Digraph V) (w : V → ℕ) (H₀ : Finset V)
    (hw2 : ∀ v ∈ H₀, 2 ≤ w v)
    (hdeg : ∀ v ∈ H₀, D.asym.inDegOn H₀ v + w v ≤ 4) :
    let V₃ := H₀.filter (fun v => w v = 3)
    let Cyc := V₃.filter (fun v => Relation.TransGen (D.asym.stepIn V₃) v v)
    let W₃ := V₃ \ Cyc
    let N := H₀ \ Cyc
    ∃ (K_target : Finset V) (orbits : Finset (Finset V)) (r : ℕ),
      K_target ⊆ H₀ ∧
      D.asym.IsAcyclic K_target ∧
      Set.PairwiseDisjoint (↑orbits : Set (Finset V)) id ∧
      orbits.biUnion id = Cyc ∧
      (∀ O ∈ orbits, 3 ≤ O.card) ∧
      4 * r ≤ W₃.card ∧
      (∀ R : Finset V, D.IsIndep R → K_target ⊆ D.closedIn R →
        let L_N := ∑ v ∈ N, (w v - 1)
        let E_N := ∑ v ∈ N ∩ D.closedIn R, (w v - 1)
        let τ_N := (N ∩ D.inNbrsSet R).card
        L_N ≤ E_N + τ_N + r ∧
        2 * W₃.card ≤ E_N ∧
        (∀ O ∈ orbits,
          let E_O := ∑ v ∈ O ∩ D.closedIn R, (w v - 1)
          let τ_O := (O ∩ D.inNbrsSet R).card
          let σ_O := (O ∩ D.inNbrsSet (R ∩ O)).card
          2 * (O.card - 1) ≤ E_O ∧
          (O ⊆ D.closedIn R ∨ (1 ≤ τ_O ∧ 2 ≤ τ_O + σ_O)))) := by
  intro V₃ Cyc W₃ N
  let H : HoleRotation.Digraph V := D.asym
  have hH_ori : H.IsOriented := D.asym_isOriented
  let V₂ : Finset V := H₀.filter (fun v => w v = 2)
  let V₄ : Finset V := H₀.filter (fun v => w v = 4)
  have hH₀_part : H₀ = V₂ ∪ V₃ ∪ V₄ := by
    ext v; simp only [V₂, V₃, V₄, Finset.mem_filter, Finset.mem_union]
    constructor
    · intro hv
      have h2 := hw2 v hv
      have hd := hdeg v hv
      have hcases : w v = 2 ∨ w v = 3 ∨ w v = 4 := by omega
      rcases hcases with h | h | h
      · exact Or.inl (Or.inl ⟨hv, h⟩)
      · exact Or.inl (Or.inr ⟨hv, h⟩)
      · exact Or.inr ⟨hv, h⟩
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  have hV₂_sub : V₂ ⊆ H₀ := Finset.filter_subset _ H₀
  have hV₃_sub : V₃ ⊆ H₀ := Finset.filter_subset _ H₀
  have hV₄_sub : V₄ ⊆ H₀ := Finset.filter_subset _ H₀
  have hCyc_sub_V₃ : Cyc ⊆ V₃ := Finset.filter_subset _ V₃
  have hCyc_sub_H₀ : Cyc ⊆ H₀ := hCyc_sub_V₃.trans hV₃_sub
  have hW₃_sub_H₀ : W₃ ⊆ H₀ := Finset.sdiff_subset.trans hV₃_sub
  have hV₂_in : ∀ v ∈ V₂, H.inDegOn H₀ v ≤ 2 := fun v hv => by
    have := hdeg v (hV₂_sub hv); have := (Finset.mem_filter.mp hv).2
    change D.asym.inDegOn H₀ v ≤ 2; omega
  have hV₃_in : ∀ v ∈ V₃, H.inDegOn H₀ v ≤ 1 := fun v hv => by
    have := hdeg v (hV₃_sub hv); have := (Finset.mem_filter.mp hv).2
    change D.asym.inDegOn H₀ v ≤ 1; omega
  have hV₄_in : ∀ v ∈ V₄, H.inDegOn H₀ v = 0 := fun v hv => by
    have := hdeg v (hV₄_sub hv); have := (Finset.mem_filter.mp hv).2
    change D.asym.inDegOn H₀ v = 0; omega
  have hdisj_V₂W : Disjoint V₂ W₃ := Finset.disjoint_left.mpr fun z h2 hW => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hW).1).2; omega
  have hdisj_V₂V₄ : Disjoint V₂ V₄ := Finset.disjoint_left.mpr fun z h2 h4 => by
    have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h4).2; omega
  have hdisj_WV₄ : Disjoint W₃ V₄ := Finset.disjoint_left.mpr fun z hW h4 => by
    have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hW).1).2; have := (Finset.mem_filter.mp h4).2; omega
  have hN_eq : N = V₂ ∪ W₃ ∪ V₄ := by
    ext v; simp only [N, W₃, Finset.mem_sdiff, Finset.mem_union]
    rw [hH₀_part]; simp only [Finset.mem_union]
    constructor
    · rintro ⟨((h2 | h3) | h4), hnotC⟩
      · exact Or.inl (Or.inl h2)
      · exact Or.inl (Or.inr ⟨h3, hnotC⟩)
      · exact Or.inr h4
    · rintro ((h2 | ⟨h3, hnotC⟩) | h4)
      · refine ⟨Or.inl (Or.inl h2), fun hC => ?_⟩
        have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp (hCyc_sub_V₃ hC)).2; omega
      · exact ⟨Or.inl (Or.inr h3), hnotC⟩
      · refine ⟨Or.inr h4, fun hC => ?_⟩
        have := (Finset.mem_filter.mp h4).2; have := (Finset.mem_filter.mp (hCyc_sub_V₃ hC)).2; omega
  -- Decompose `Cyc` into disjoint directed cycles (`orbits`).
  have hCyc_unique_in : ∀ v ∈ Cyc, ∃! u : V, u ∈ H₀ ∧ H.adj u v := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvV₃, hcyc⟩
    have hex_u : ∃ u ∈ V₃, H.adj u v := by
      cases hcyc with | single h => exact ⟨v, hvV₃, h.2.2⟩ | tail _ h => exact ⟨_, h.1, h.2.2⟩
    rcases hex_u with ⟨u, huV₃, huv⟩
    refine ⟨u, ⟨hV₃_sub huV₃, huv⟩, fun u' ⟨hu'H₀, hu'v⟩ => ?_⟩
    by_contra hne
    have h2 : 2 ≤ H.inDegOn H₀ v := by
      have hsub : ({u', u} : Finset V) ⊆ H.inNbrsOn H₀ v := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact H.mem_inNbrsOn.mpr ⟨hu'H₀, hu'v⟩
        · rw [Finset.mem_singleton.mp hz1]; exact H.mem_inNbrsOn.mpr ⟨hV₃_sub huV₃, huv⟩
      calc 2 = ({u', u} : Finset V).card := (Finset.card_pair hne).symm
        _ ≤ H.inDegOn H₀ v := Finset.card_le_card hsub
    have := hV₃_in v hvV₃; omega
  have hCyc_pred_in_Cyc : ∀ v ∈ Cyc, ∀ u ∈ H₀, H.adj u v → u ∈ Cyc := fun v hv u huH₀ huv => by
    rcases Finset.mem_filter.mp hv with ⟨_, hcyc⟩
    have huniq := (hCyc_unique_in v hv).choose_spec
    have hex_in_cyc : ∃ w' ∈ Cyc, H.adj w' v := by
      cases hcyc with
      | single h => exact False.elim (H.loopless v h.2.2)
      | @tail w' _ hvw hwv => exact ⟨w', Finset.mem_filter.mpr ⟨hwv.1, Relation.TransGen.head hwv hvw⟩, hwv.2.2⟩
    rcases hex_in_cyc with ⟨w', hwCyc, hwv⟩
    exact ((huniq.2 u ⟨huH₀, huv⟩).trans (huniq.2 w' ⟨hCyc_sub_H₀ hwCyc, hwv⟩).symm) ▸ hwCyc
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
      obtain ⟨m₁, hm₁, _⟩ := perm_iter_symm succCyc v₁ k₁
      obtain ⟨m₂, hm₂, _⟩ := perm_iter_symm succCyc v₂ k₂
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
  have hReps_inter : ∀ O (hO : O ∈ orbits), O ∩ Reps = {rep O hO} := fun O hO => by
    ext z; simp only [Finset.mem_inter, Reps, Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨hzO, ⟨O', hO'⟩, h⟩ => by
        subst h; by_cases hEq : O' = O
        · subst hEq; rfl
        · exact False.elim (Finset.disjoint_left.mp (horbits_disj hO' hO hEq) (hrep_mem O' hO') hzO),
      fun h => by subst h; exact ⟨hrep_mem O hO, ⟨O, hO⟩, rfl⟩⟩
  -- Build contracted two-color target on `N = V₂ ∪ W₃ ∪ V₄`.
  have hW₃_acyc : H.IsAcyclic W₃ := fun v hv => by
    have hvW : v ∈ W₃ := by cases hv with | single h => exact h.1 | tail _ h => exact h.2.1
    have hlift : ∀ {a b}, Relation.TransGen (H.stepIn W₃) a b → Relation.TransGen (H.stepIn V₃) a b := by
      intro a b h; induction h with
      | single hxy => exact Relation.TransGen.single ⟨(Finset.mem_sdiff.mp hxy.1).1, (Finset.mem_sdiff.mp hxy.2.1).1, hxy.2.2⟩
      | tail _ hbc ih => exact Relation.TransGen.tail ih ⟨(Finset.mem_sdiff.mp hbc.1).1, (Finset.mem_sdiff.mp hbc.2.1).1, hbc.2.2⟩
    exact (Finset.mem_sdiff.mp hvW).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hvW).1, hlift hv⟩)
  obtain ⟨R_red, B_blue, hR_sub_V₂, _, hB_acyc, hKN_acyc, hKN_max, h4r_le⟩ :=
    contracted_two_color_target H hH_ori H₀ V₂ W₃ V₄ hV₂_sub hW₃_sub_H₀ hV₄_sub
      hdisj_V₂W hdisj_V₂V₄ hdisj_WV₄ hV₂_in (fun v hv => hV₃_in v (Finset.mem_sdiff.mp hv).1) hV₄_in hW₃_acyc
  let r : ℕ := (V₂ \ (R_red ∪ B_blue)).card
  let K_N : Finset V := R_red ∪ W₃ ∪ V₄
  let K_target : Finset V := K_N ∪ (Cyc \ Reps)
  have hKN_sub_N : K_N ⊆ N := by
    rw [hN_eq]
    exact Finset.union_subset (Finset.union_subset (hR_sub_V₂.trans (Finset.subset_union_left.trans Finset.subset_union_left))
      (Finset.subset_union_right.trans Finset.subset_union_left)) Finset.subset_union_right
  have hK_sub_H₀ : K_target ⊆ H₀ := Finset.union_subset (hKN_sub_N.trans Finset.sdiff_subset)
    (Finset.sdiff_subset.trans hCyc_sub_H₀)
  have hK_acyc : H.IsAcyclic K_target := by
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
      obtain ⟨m, _, hbwd⟩ := perm_iter_symm succCyc ⟨v, hvC⟩ k
      have hnotRep : ((predEquiv^[m]) ⟨v, hvC⟩).1 ∈ Cyc \ Reps := hback m
      rw [Equiv.symm_symm predEquiv, hk] at hbwd; rw [hbwd] at hnotRep
      exact (Finset.mem_sdiff.mp hnotRep).2
        (Finset.mem_image.mpr ⟨⟨orb ⟨v, hvC⟩, horb_mem⟩, Finset.mem_attach _ _, rfl⟩)
    dsimp only [K_target]; rw [Finset.union_comm]
    refine isAcyclic_union_of_no_back_arcs H hCyc_no_reps_acyc hKN_acyc fun b hb a ha hadj => ?_
    have hbN : b ∈ N := hKN_sub_N hb
    have hbCyc : b ∈ Cyc := hCyc_pred_in_Cyc a (Finset.mem_sdiff.mp ha).1 b (Finset.sdiff_subset hbN) hadj
    exact (Finset.mem_sdiff.mp hbN).2 hbCyc
  refine ⟨K_target, orbits, r, hK_sub_H₀, hK_acyc, horbits_disj, horbits_biUnion, horbits_card3, h4r_le, ?_⟩
  intro R hR_ind hK_cov L_N E_N τ_N
  have hKN_cov : K_N ⊆ D.closedIn R := Finset.subset_union_left.trans hK_cov
  let M : Finset V := N \ D.closedIn R
  have hM_sub_V₂ : M ⊆ V₂ := fun v hv => by
    rcases Finset.mem_sdiff.mp hv with ⟨hvN, hvNotB⟩
    rw [hN_eq] at hvN
    rcases Finset.mem_union.mp hvN with h1 | h4
    · rcases Finset.mem_union.mp h1 with h2 | hW
      · exact h2
      · exact False.elim (hvNotB (hKN_cov (Finset.mem_union_left V₄ (Finset.mem_union_right R_red hW))))
    · exact False.elim (hvNotB (hKN_cov (Finset.mem_union_right _ h4)))
  have hM_le : M.card ≤ (K_N ∩ D.inNbrsSet R).card + r := by
    let U_test : Finset V := (K_N ∩ R) ∪ (M ∩ B_blue)
    have hU_sub : U_test ⊆ V₂ ∪ W₃ ∪ V₄ := Finset.union_subset
      (Finset.inter_subset_left.trans (hN_eq ▸ hKN_sub_N))
      (Finset.inter_subset_left.trans (hN_eq ▸ Finset.sdiff_subset))
    have hU_acyc : H.IsAcyclic U_test :=
      isAcyclic_union_of_no_back_arcs H
        (H.isAcyclic_of_isIndep fun a ha b hb hadj =>
          hR_ind a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hadj.1)
        (hB_acyc.mono Finset.inter_subset_right)
        (fun b hb a ha hadj => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hb).1).2
          (D.mem_closedIn.mpr (Or.inr ⟨a, (Finset.mem_inter.mp ha).2, hadj.1⟩)))
    have hU_disj : Disjoint (K_N ∩ R) (M ∩ B_blue) := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2
        (D.mem_closedIn.mpr (Or.inl (Finset.mem_inter.mp h1).2))
    have hU_le : (K_N ∩ R).card + (M ∩ B_blue).card ≤ K_N.card := by
      rw [← Finset.card_union_of_disjoint hU_disj]; exact hKN_max U_test hU_sub hU_acyc
    have hKN_split : K_N.card = (K_N ∩ R).card + (K_N ∩ D.inNbrsSet R).card := by
      have hunion : K_N = (K_N ∩ R) ∪ (K_N ∩ D.inNbrsSet R) := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter, HoleRotation.Digraph.inNbrsSet,
          HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hvK => by
            rcases D.mem_closedIn.mp (hKN_cov hvK) with hvR | hexR
            · exact Or.inl ⟨hvK, hvR⟩
            · exact Or.inr ⟨hvK, hexR⟩,
          fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
      have hdisj : Disjoint (K_N ∩ R) (K_N ∩ D.inNbrsSet R) := Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨r', hr', hvr'⟩
        exact hR_ind v (Finset.mem_inter.mp h1).2 r' hr' hvr'
      conv_lhs => rw [hunion]; exact Finset.card_union_of_disjoint hdisj
    have hM_sdiff_le : (M \ B_blue).card ≤ r := Finset.card_le_card fun v hv => by
      rcases Finset.mem_sdiff.mp hv with ⟨hvM, hvNotB⟩
      refine Finset.mem_sdiff.mpr ⟨hM_sub_V₂ hvM, fun hvRB => ?_⟩
      rcases Finset.mem_union.mp hvRB with hvR | hvB
      · exact (Finset.mem_sdiff.mp hvM).2 (hKN_cov (Finset.mem_union_left V₄ (Finset.mem_union_left W₃ hvR)))
      · exact hvNotB hvB
    have hM_split := Finset.card_sdiff_add_card_inter M B_blue
    omega
  have hw2_sub : ∀ v ∈ V₂, w v - 1 = 1 := fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
  have hwW_sub : ∀ v ∈ W₃, w v - 1 = 2 := fun v hv => by
    have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2; omega
  have hw4_sub : ∀ v ∈ V₄, w v - 1 = 3 := fun v hv => by have := (Finset.mem_filter.mp hv).2; omega
  have hLN_eq : L_N = V₂.card + 2 * W₃.card + 3 * V₄.card := by
    have hd2' : Disjoint (V₂ ∪ W₃) V₄ := Finset.disjoint_union_left.mpr ⟨hdisj_V₂V₄, hdisj_WV₄⟩
    dsimp only [L_N]
    rw [hN_eq, Finset.sum_union hd2', Finset.sum_union hdisj_V₂W,
      Finset.sum_congr rfl hw2_sub, Finset.sum_congr rfl hwW_sub, Finset.sum_congr rfl hw4_sub]
    simp [mul_comm]
  have hEN_eq : E_N = (V₂.card - M.card) + 2 * W₃.card + 3 * V₄.card := by
    have hEq : N ∩ D.closedIn R = (V₂ \ M) ∪ W₃ ∪ V₄ := by
      ext v; simp only [M, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
      constructor
      · rintro ⟨hvN, hvB⟩
        rw [hN_eq] at hvN
        rcases Finset.mem_union.mp hvN with h1 | h4
        · rcases Finset.mem_union.mp h1 with h2 | hW
          · exact Or.inl (Or.inl ⟨h2, fun h => h.2 hvB⟩)
          · exact Or.inl (Or.inr hW)
        · exact Or.inr h4
      · rintro ((⟨h2, hNotM⟩ | hW) | h4)
        · have hvN : v ∈ N := by rw [hN_eq]; exact Finset.mem_union_left V₄ (Finset.mem_union_left W₃ h2)
          exact ⟨hvN, by by_contra hnb; exact hNotM ⟨hvN, hnb⟩⟩
        · have hvN : v ∈ N := by rw [hN_eq]; exact Finset.mem_union_left V₄ (Finset.mem_union_right V₂ hW)
          exact ⟨hvN, hKN_cov (Finset.mem_union_left V₄ (Finset.mem_union_right R_red hW))⟩
        · have hvN : v ∈ N := by rw [hN_eq]; exact Finset.mem_union_right _ h4
          exact ⟨hvN, hKN_cov (Finset.mem_union_right _ h4)⟩
    have hd1 : Disjoint (V₂ \ M) W₃ := hdisj_V₂W.mono_left Finset.sdiff_subset
    have hd2' : Disjoint ((V₂ \ M) ∪ W₃) V₄ := Finset.disjoint_union_left.mpr
      ⟨hdisj_V₂V₄.mono_left Finset.sdiff_subset, hdisj_WV₄⟩
    dsimp only [E_N]
    rw [hEq, Finset.sum_union hd2', Finset.sum_union hd1,
      Finset.sum_congr rfl (fun v hv => hw2_sub v (Finset.mem_sdiff.mp hv).1),
      Finset.sum_congr rfl hwW_sub, Finset.sum_congr rfl hw4_sub]
    simp [Finset.card_sdiff_of_subset hM_sub_V₂, mul_comm]
  have hτ_le : (K_N ∩ D.inNbrsSet R).card ≤ τ_N :=
    Finset.card_le_card (Finset.inter_subset_inter_right hKN_sub_N)
  have hM_le_V₂ : M.card ≤ V₂.card := Finset.card_le_card hM_sub_V₂
  refine ⟨by omega, by omega, fun O hO => ?_⟩
  have hO_Cyc : O ⊆ Cyc := by rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_sub_Cyc v
  have hO_V₃ : O ⊆ V₃ := hO_Cyc.trans hCyc_sub_V₃
  have hEO : ∑ v ∈ O ∩ D.closedIn R, (w v - 1) = 2 * (O ∩ D.closedIn R).card := by
    have hterm : ∀ v ∈ O ∩ D.closedIn R, w v - 1 = 2 := fun v hv => by
      have := (Finset.mem_filter.mp (hO_V₃ (Finset.mem_inter.mp hv).1)).2; omega
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  let x₀ := rep O hO
  have hx₀_O : x₀ ∈ O := hrep_mem O hO
  have hrest_cov : O.erase x₀ ⊆ D.closedIn R := fun v hv => by
    have hvO : v ∈ O := (Finset.mem_erase.mp hv).2
    have hvNotRep : v ∉ Reps := fun hr => (Finset.mem_erase.mp hv).1
      (Finset.mem_singleton.mp (by rw [← hReps_inter O hO]; exact Finset.mem_inter.mpr ⟨hvO, hr⟩))
    exact hK_cov (Finset.mem_union_right K_N (Finset.mem_sdiff.mpr ⟨hO_Cyc hvO, hvNotRep⟩))
  have hEO_ge : 2 * (O.card - 1) ≤ ∑ v ∈ O ∩ D.closedIn R, (w v - 1) := by
    rw [hEO]
    have hsub : O.erase x₀ ⊆ O ∩ D.closedIn R := fun v hv =>
      Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hv).2, hrest_cov hv⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hx₀_O] at hle
    omega
  refine ⟨hEO_ge, ?_⟩
  by_cases hfull : O ⊆ D.closedIn R
  · exact Or.inl hfull
  · right
    have hx₀_notCov : x₀ ∉ D.closedIn R := fun hx₀C => hfull fun v hv => by
      by_cases hvx : v = x₀; · exact hvx ▸ hx₀C
      · exact hrest_cov (Finset.mem_erase.mpr ⟨hvx, hv⟩)
    let x₀' : {z // z ∈ Cyc} := ⟨x₀, hO_Cyc hx₀_O⟩
    let x₁' := succCyc x₀'; let x₂' := succCyc x₁'
    have hx₁_O : x₁'.1 ∈ O := by rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_closed_succ v x₀' hx₀_O
    have hx₂_O : x₂'.1 ∈ O := by rcases Finset.mem_image.mp hO with ⟨v, _, rfl⟩; exact horb_closed_succ v x₁' hx₁_O
    have h01 : x₀ ≠ x₁'.1 := fun h => H.loopless x₀ (by have := hsucc_adj x₀'; rwa [← h] at this)
    have h12 : x₁'.1 ≠ x₂'.1 := fun h => H.loopless x₁'.1 (by have := hsucc_adj x₁'; rwa [← h] at this)
    have h02 : x₀ ≠ x₂'.1 := fun h => hH_ori x₀ x₁'.1 (hsucc_adj x₀') (by have := hsucc_adj x₁'; rwa [← h] at this)
    have hx₁_cov : x₁'.1 ∈ D.closedIn R := hrest_cov (Finset.mem_erase.mpr ⟨h01.symm, hx₁_O⟩)
    have hx₂_cov : x₂'.1 ∈ D.closedIn R := hrest_cov (Finset.mem_erase.mpr ⟨h02.symm, hx₂_O⟩)
    have hx₁_notR : x₁'.1 ∉ R := fun hx₁R =>
      hx₀_notCov (D.mem_closedIn.mpr (Or.inr ⟨x₁'.1, hx₁R, (hsucc_adj x₀').1⟩))
    have hx₁_IR : x₁'.1 ∈ O ∩ D.inNbrsSet R := by
      rcases D.mem_closedIn.mp hx₁_cov with h | ⟨r', hr', hxr⟩
      · exact False.elim (hx₁_notR h)
      · exact Finset.mem_inter.mpr ⟨hx₁_O, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r', hr', hxr⟩⟩
    have hτ1 : 1 ≤ (O ∩ D.inNbrsSet R).card := Finset.card_pos.mpr ⟨x₁'.1, hx₁_IR⟩
    refine ⟨hτ1, ?_⟩
    by_cases hx₂R : x₂'.1 ∈ R
    · have hx₁_IRO : x₁'.1 ∈ O ∩ D.inNbrsSet (R ∩ O) := Finset.mem_inter.mpr
        ⟨hx₁_O, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x₂'.1, Finset.mem_inter.mpr ⟨hx₂R, hx₂_O⟩,
          (hsucc_adj x₁').1⟩⟩
      have hσ1 : 1 ≤ (O ∩ D.inNbrsSet (R ∩ O)).card := Finset.card_pos.mpr ⟨x₁'.1, hx₁_IRO⟩
      omega
    · have hx₂_IR : x₂'.1 ∈ O ∩ D.inNbrsSet R := by
        rcases D.mem_closedIn.mp hx₂_cov with h | ⟨r', hr', hxr⟩
        · exact False.elim (hx₂R h)
        · exact Finset.mem_inter.mpr ⟨hx₂_O, Finset.mem_filter.mpr ⟨Finset.mem_univ _, r', hr', hxr⟩⟩
      have hτ2 : 2 ≤ (O ∩ D.inNbrsSet R).card := by
        have hsub : ({x₁'.1, x₂'.1} : Finset V) ⊆ O ∩ D.inNbrsSet R := fun z hz => by
          rcases Finset.mem_insert.mp hz with rfl | hz1
          · exact hx₁_IR
          · rw [Finset.mem_singleton.mp hz1]; exact hx₂_IR
        exact (Finset.card_pair h12).symm ▸ Finset.card_le_card hsub
      omega

/-- **Theorem 1 (`Astra #129 §2`, `HoleRotation.Digraph` form — UNRESTRICTED TOTAL INDEGREE!):**
Every finite loopless sink-free digraph `D` with `Δ⁻_asym(D) ≤ 5` (NO bound on total indegree
`Δ⁻(D)`, arbitrary digons, unbounded out-degrees, zero forbidden cycles!) has a 2-quasi-kernel
`Q` with `2 * Q.card ≤ Fintype.card V`. -/
theorem asymInDeg_le_five_es_qk_hr (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔa : ∀ v : V, D.asym.inDeg v ≤ 5) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 2 * Q.card ≤ Fintype.card V := by
  obtain ⟨d⟩ := exists_minQKDecomp D hsf
  have hH_w2 : ∀ v ∈ d.H, 2 ≤ d.w v := fun v hv => (Finset.mem_filter.mp hv).2
  have hH_deg : ∀ v ∈ d.H, D.asym.inDegOn d.H v + d.w v ≤ 4 := fun v hv => by
    have h1 : D.asym.inDegOn d.H v ≤ D.asym.inDegOn d.F v := D.asym.inDegOn_mono d.H_subset_F v
    have h2 := d.asym_inDegOn_F_bound v hv
    have h5 := hΔa v
    omega
  let V₃ : Finset V := d.H.filter (fun v => d.w v = 3)
  let Cyc : Finset V := V₃.filter (fun v => Relation.TransGen (D.asym.stepIn V₃) v v)
  let W₃ : Finset V := V₃ \ Cyc
  let N : Finset V := d.H \ Cyc
  obtain ⟨K_target, orbits, r, hK_sub, hK_acyc, horbits_disj, horbits_biUnion, horbits_card3,
      h4r_le, hTarget⟩ := heavy_target_on_subset D d.w d.H hH_w2 hH_deg
  change orbits.biUnion id = Cyc at horbits_biUnion
  change 4 * r ≤ W₃.card at h4r_le
  obtain ⟨R₀, hR₀, hK_cov_F⟩ := target_lemma_on_asym_acyclic D d.F K_target (hK_sub.trans d.H_subset_F) hK_acyc
  have hK_cov : K_target ⊆ D.closedIn R₀ := hK_cov_F.trans (D.closedInOn_mono (Finset.subset_univ d.F) Finset.Subset.rfl)
  obtain ⟨hLN_le, hEN_W3, hOrb_spec⟩ := hTarget R₀ hR₀.2.1 hK_cov
  change ∑ v ∈ N, (d.w v - 1) ≤ (∑ v ∈ N ∩ D.closedIn R₀, (d.w v - 1)) + (N ∩ D.inNbrsSet R₀).card + r at hLN_le
  change 2 * W₃.card ≤ ∑ v ∈ N ∩ D.closedIn R₀, (d.w v - 1) at hEN_W3
  -- Bridge global `D.closedIn R₀` / `D.inNbrsSet R₀` on subsets of `d.T` to `d.D₀ R₀`, `d.E R₀`, `d.τ R₀`, `d.σ R₀`.
  have hcl_eq : ∀ {S : Finset V}, S ⊆ d.T → S ∩ D.closedIn R₀ = S ∩ d.D₀ R₀ := fun hST => by
    ext v; simp only [MinQKDecomp.D₀, Finset.mem_inter, D.mem_closedIn, D.mem_closedInOn]
    exact ⟨fun ⟨hvS, hvB⟩ => ⟨hvS, hST hvS, d.T_subset_F (hST hvS), hvB⟩,
      fun ⟨hvS, _, _, hvB⟩ => ⟨hvS, hvB⟩⟩
  have hin_eq : ∀ {S : Finset V}, S ⊆ d.T →
      S ∩ D.inNbrsSet R₀ = S ∩ (d.T ∩ D.inNbrsOnSet d.F R₀) := fun hST => by
    ext v; simp only [Finset.mem_inter, HoleRotation.Digraph.inNbrsSet,
      HoleRotation.Digraph.inNbrsOnSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hvS, hvIn⟩ => ⟨hvS, hST hvS, d.T_subset_F (hST hvS), hvIn⟩,
      fun ⟨hvS, _, _, hvIn⟩ => ⟨hvS, hvIn⟩⟩
  have hN_sub_T : N ⊆ d.T := Finset.sdiff_subset.trans d.H_subset_T
  have hCyc_sub_H : Cyc ⊆ d.H := (Finset.filter_subset _ V₃).trans (Finset.filter_subset _ d.H)
  have hdisj_NCyc : Disjoint N Cyc := Finset.sdiff_disjoint
  have hN_credit : 5 * (∑ v ∈ N, (d.w v - 1)) ≤
      6 * (∑ v ∈ N ∩ d.D₀ R₀, (d.w v - 1)) + 5 * (N ∩ (d.T ∩ D.inNbrsOnSet d.F R₀)).card := by
    rw [← hcl_eq hN_sub_T, ← hin_eq hN_sub_T]
    omega
  have horb_credit : ∀ O ∈ orbits,
      5 * (∑ v ∈ O, (d.w v - 1)) ≤
        6 * (∑ v ∈ O ∩ d.D₀ R₀, (d.w v - 1)) +
        5 * (O ∩ (d.T ∩ D.inNbrsOnSet d.F R₀)).card +
        (O ∩ (d.T ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T))).card := by
    intro O hO
    have hO_Cyc : O ⊆ Cyc := fun v hv => by
      rw [← horbits_biUnion]; exact Finset.mem_biUnion.mpr ⟨O, hO, hv⟩
    have hO_V₃ : O ⊆ V₃ := hO_Cyc.trans (Finset.filter_subset _ V₃)
    have hO_T : O ⊆ d.T := hO_Cyc.trans (hCyc_sub_H.trans d.H_subset_T)
    have hLO : ∑ v ∈ O, (d.w v - 1) = 2 * O.card := by
      have ht : ∀ v ∈ O, d.w v - 1 = 2 := fun v hv => by
        have := (Finset.mem_filter.mp (hO_V₃ hv)).2; omega
      rw [Finset.sum_congr rfl ht, Finset.sum_const, smul_eq_mul, mul_comm]
    have hσ_sub : O ∩ D.inNbrsSet (R₀ ∩ O) ⊆ O ∩ (d.T ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T)) := fun v hv => by
      rcases Finset.mem_inter.mp hv with ⟨hvO, hvIn⟩
      rcases (Finset.mem_filter.mp hvIn).2 with ⟨r', hr', hvr'⟩
      exact Finset.mem_inter.mpr ⟨hvO, Finset.mem_inter.mpr ⟨hO_T hvO,
        Finset.mem_filter.mpr ⟨d.T_subset_F (hO_T hvO), r',
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hr').1, hO_T (Finset.mem_inter.mp hr').2⟩, hvr'⟩⟩⟩
    have hσ_le : (O ∩ D.inNbrsSet (R₀ ∩ O)).card ≤ (O ∩ (d.T ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T))).card :=
      Finset.card_le_card hσ_sub
    rw [← hcl_eq hO_T, ← hin_eq hO_T, hLO]
    have hO3 := horbits_card3 O hO
    obtain ⟨hEO_ge, hcases⟩ := hOrb_spec O hO
    rcases hcases with hfull | ⟨hτ1, hτσ2⟩
    · rw [Finset.inter_eq_left.mpr hfull, hLO]; omega
    · omega
  have hL_eq : d.L = (∑ v ∈ N, (d.w v - 1)) + ∑ O ∈ orbits, ∑ v ∈ O, (d.w v - 1) := by
    have hL_H : d.L = ∑ v ∈ d.H, (d.w v - 1) := by
      symm
      refine Finset.sum_subset d.H_subset_T fun v hvT hvNotH => ?_
      have hlt2 : ¬ 2 ≤ d.w v := fun h2 => hvNotH (Finset.mem_filter.mpr ⟨d.T_subset_F hvT, h2⟩)
      have hw1 : 0 < d.w v := (Finset.mem_filter.mp hvT).2
      omega
    have hH_split : d.H = N ∪ Cyc := (Finset.sdiff_union_of_subset hCyc_sub_H).symm
    rw [hL_H, hH_split, Finset.sum_union hdisj_NCyc, ← horbits_biUnion, Finset.sum_biUnion horbits_disj]
    rfl
  have hE_ge : (∑ v ∈ N ∩ d.D₀ R₀, (d.w v - 1)) + ∑ O ∈ orbits, ∑ v ∈ O ∩ d.D₀ R₀, (d.w v - 1) ≤ d.E R₀ := by
    have hdO : Set.PairwiseDisjoint (↑orbits : Set (Finset V)) (fun O => O ∩ d.D₀ R₀) :=
      fun a ha b hb hne => (horbits_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hdNC : Disjoint (N ∩ d.D₀ R₀) (orbits.biUnion (fun O => O ∩ d.D₀ R₀)) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases Finset.mem_biUnion.mp h2 with ⟨O, hO, hvO⟩
        exact Finset.disjoint_left.mp hdisj_NCyc (Finset.mem_inter.mp h1).1
          (by rw [← horbits_biUnion]; exact Finset.mem_biUnion.mpr ⟨O, hO, (Finset.mem_inter.mp hvO).1⟩)
    rw [← Finset.sum_biUnion hdO, ← Finset.sum_union hdNC]
    exact Finset.sum_le_sum_of_subset (Finset.union_subset Finset.inter_subset_right
      (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right))
  have hτ_ge : (N ∩ (d.T ∩ D.inNbrsOnSet d.F R₀)).card +
      ∑ O ∈ orbits, (O ∩ (d.T ∩ D.inNbrsOnSet d.F R₀)).card ≤ d.τ R₀ := by
    have hdO : Set.PairwiseDisjoint (↑orbits : Set (Finset V))
        (fun O => O ∩ (d.T ∩ D.inNbrsOnSet d.F R₀)) :=
      fun a ha b hb hne => (horbits_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
    have hdNC : Disjoint (N ∩ (d.T ∩ D.inNbrsOnSet d.F R₀))
        (orbits.biUnion (fun O => O ∩ (d.T ∩ D.inNbrsOnSet d.F R₀))) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by
        rcases Finset.mem_biUnion.mp h2 with ⟨O, hO, hvO⟩
        exact Finset.disjoint_left.mp hdisj_NCyc (Finset.mem_inter.mp h1).1
          (by rw [← horbits_biUnion]; exact Finset.mem_biUnion.mpr ⟨O, hO, (Finset.mem_inter.mp hvO).1⟩)
    rw [← Finset.card_biUnion hdO, ← Finset.card_union_of_disjoint hdNC]
    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
      (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right))
  have hσ_ge : ∑ O ∈ orbits, (O ∩ (d.T ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T))).card ≤ d.σ R₀ := by
    have hdO : Set.PairwiseDisjoint (↑orbits : Set (Finset V))
        (fun O => O ∩ (d.T ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T))) :=
      fun a ha b hb hne => (horbits_disj ha hb hne).mono Finset.inter_subset_left Finset.inter_subset_left
    rw [← Finset.card_biUnion hdO]
    exact Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
  have horb_sum : 5 * (∑ O ∈ orbits, ∑ v ∈ O, (d.w v - 1)) ≤
      6 * (∑ O ∈ orbits, ∑ v ∈ O ∩ d.D₀ R₀, (d.w v - 1)) +
      5 * (∑ O ∈ orbits, (O ∩ (d.T ∩ D.inNbrsOnSet d.F R₀)).card) +
      ∑ O ∈ orbits, (O ∩ (d.T ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T))).card := by
    rw [Finset.mul_sum]
    calc ∑ O ∈ orbits, 5 * ∑ v ∈ O, (d.w v - 1)
        ≤ ∑ O ∈ orbits, (6 * (∑ v ∈ O ∩ d.D₀ R₀, (d.w v - 1)) +
            5 * (O ∩ (d.T ∩ D.inNbrsOnSet d.F R₀)).card +
            (O ∩ (d.T ∩ D.inNbrsOnSet d.F (R₀ ∩ d.T))).card) := Finset.sum_le_sum horb_credit
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have h5L_le : 5 * d.L ≤ 6 * d.E R₀ + 5 * d.τ R₀ + d.σ R₀ := by
    rw [hL_eq, mul_add]
    omega
  have hPrune5 : 6 * d.E R₀ + 5 * d.τ R₀ + d.σ R₀ ≤ 5 * d.y :=
    d.asym_pricing (k := 5) (by omega) (fun a _ => hΔa a) hR₀
  have hPart := d.partition_eq
  exact ⟨d.Q, d.hQ, by omega⟩

/-- **Theorem 1 (`Astra #129 §2`, `Coverage.Digraph` / `q₂` form — UNRESTRICTED TOTAL INDEGREE!):**
Every finite loopless sink-free digraph `D` with `Δ⁻_asym(D) ≤ 5` (NO bound on total indegree
`Δ⁻(D)`, arbitrary digons, unbounded out-degrees, zero forbidden cycles!) satisfies
`2 * D.q2 ≤ Fintype.card V`. -/
theorem asymInDeg_le_five_q2_le_half [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) (hΔa : ∀ v : V, ((asymCov D).inN {v}).card ≤ 5) :
    2 * D.q2 ≤ Fintype.card V := by
  have hΔa_hr : ∀ v : V, (covToHR D).asym.inDeg v ≤ 5 := fun v => by
    rw [← covToHR_asym_eq, covToHR_inDeg_eq]; exact hΔa v
  obtain ⟨Q, hQ, hcard⟩ := asymInDeg_le_five_es_qk_hr (covToHR D) hsf hΔa_hr
  have hq2_le : D.q2 ≤ Q.card := D.q2_le_of_isQuasiKernel ((covToHR_isQuasiKernel_iff D Q).mp hQ)
  omega

end Section2

/-! ## Section 3: Weighted Maximum Asymmetric DAG Exchange & Unconditional `Δ⁻ ≤ 6, 7` Bounds (§3) -/

section Section3

variable {V : Type*} [Fintype V]

/-- Order-based selection probability `p(i, o) = 1/(i+1) + 1/(o+1) - 1/(i+o+1)`. -/
noncomputable def pOrd (i o : ℕ) : ℝ :=
  1 / ((i : ℝ) + 1) + 1 / ((o : ℝ) + 1) - 1 / ((i : ℝ) + (o : ℝ) + 1)

/-- Permutation symmetry: for any subset `S ⊆ Fin m` containing `x₀`, the number of permutations
of `Fin m` placing `x₀` earliest in `S` satisfies `|S| * |Ev(S, x₀)| = m!`. -/
private lemma card_perm_min_at {m : ℕ} (S : Finset (Fin m)) {x₀ : Fin m} (hx₀ : x₀ ∈ S) :
    S.card * ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter
      (fun π => ∀ y ∈ S, (π x₀).val ≤ (π y).val)).card = m.factorial := by
  let Ev (x : Fin m) : Finset (Equiv.Perm (Fin m)) :=
    Finset.univ.filter (fun π => ∀ y ∈ S, (π x).val ≤ (π y).val)
  have hcard_eq : ∀ x ∈ S, (Ev x).card = (Ev x₀).card := by
    intro x hx
    let φ : Equiv.Perm (Fin m) → Equiv.Perm (Fin m) := fun π => π * Equiv.swap x x₀
    have hφ_inj : Function.Injective φ := fun π₁ π₂ h => by
      have := congrArg (fun τ => τ * Equiv.swap x x₀) h
      simpa [φ, mul_assoc] using this
    have hφ_img : (Ev x).image φ = Ev x₀ := by
      ext τ
      simp only [Ev, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨π, hπ, rfl⟩ y hyS
        have hy' : Equiv.swap x x₀ y ∈ S := by
          by_cases h1 : y = x
          · subst h1; simpa using hx₀
          · by_cases h2 : y = x₀
            · subst h2; simpa using hx
            · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hyS
        simpa [φ, Equiv.Perm.mul_apply] using hπ (Equiv.swap x x₀ y) hy'
      · intro hτ
        refine ⟨τ * Equiv.swap x x₀, ?_, by simp [φ, mul_assoc]⟩
        intro y hyS
        have hy' : Equiv.swap x x₀ y ∈ S := by
          by_cases h1 : y = x
          · subst h1; simpa using hx₀
          · by_cases h2 : y = x₀
            · subst h2; simpa using hx
            · simpa [Equiv.swap_apply_of_ne_of_ne h1 h2] using hyS
        simpa [Equiv.Perm.mul_apply] using hτ (Equiv.swap x x₀ y) hy'
    rw [← hφ_img, Finset.card_image_of_injective _ hφ_inj]
  have hdisj : Set.PairwiseDisjoint (↑S : Set (Fin m)) Ev := by
    intro x₁ _ x₂ _ hne
    refine Finset.disjoint_left.mpr fun π h1 h2 => hne ?_
    have h12 : (π x₁).val ≤ (π x₂).val := (Finset.mem_filter.mp h1).2 x₂ ‹x₂ ∈ S›
    have h21 : (π x₂).val ≤ (π x₁).val := (Finset.mem_filter.mp h2).2 x₁ ‹x₁ ∈ S›
    exact π.injective (Fin.ext (le_antisymm h12 h21))
  have hcover : S.biUnion Ev = Finset.univ := by
    ext π
    simp only [Ev, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    obtain ⟨x, hxS, hxmin⟩ := S.exists_min_image (fun y => (π y).val) ⟨x₀, hx₀⟩
    exact ⟨x, hxS, fun y hyS => hxmin y hyS⟩
  have hsum : ∑ x ∈ S, (Ev x).card = S.card * (Ev x₀).card := by
    rw [Finset.sum_congr rfl hcard_eq, Finset.sum_const, smul_eq_mul]
  calc S.card * (Ev x₀).card
      = ∑ x ∈ S, (Ev x).card := hsum.symm
    _ = (S.biUnion Ev).card := (Finset.card_biUnion hdisj).symm
    _ = (Finset.univ : Finset (Equiv.Perm (Fin m))).card := by rw [hcover]
    _ = m.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

omit [Fintype V] in
/-- **General Permutation-Order Weighted Induced-DAG Expectation (`Astra #129 §3`):**
For any finite vertex subset `M` and real vertex weights `a : V → ℝ`, there exists an asymmetric
DAG `N ⊆ M` satisfying `∑_{v ∈ M} a(v) * (1/(i(v)+1) + 1/(o(v)+1) - 1/(i(v)+o(v)+1)) ≤ ∑_{v ∈ N} a(v)`. -/
theorem order_dag_expectation (D : HoleRotation.Digraph V) (M : Finset V) (a : V → ℝ) :
    ∃ N : Finset V, N ⊆ M ∧ D.asym.IsAcyclic N ∧
      ∑ v ∈ M, a v * pOrd (D.asym.inDegOn M v) (D.asym.outDegOn M v) ≤ ∑ v ∈ N, a v := by
  let α := {v : V // v ∈ M}
  let m : ℕ := Fintype.card α
  let e : α ≃ Fin m := Fintype.equivFin α
  let rk (π : Equiv.Perm (Fin m)) (v : V) : ℕ :=
    if hv : v ∈ M then (π (e ⟨v, hv⟩)).val else 0
  have hrk_inj : ∀ (π : Equiv.Perm (Fin m)) {u v : V}, u ∈ M → v ∈ M → rk π u = rk π v → u = v := by
    intro π u v hu hv heq
    simp only [rk, hu, hv, ↓reduceDIte] at heq
    have h1 : e ⟨u, hu⟩ = e ⟨v, hv⟩ := π.injective (Fin.ext heq)
    have h2 : (⟨u, hu⟩ : α) = ⟨v, hv⟩ := e.injective h1
    exact congrArg Subtype.val h2
  let Nset (π : Equiv.Perm (Fin m)) : Finset V :=
    M.filter (fun v =>
      (∀ u ∈ D.asym.inNbrsOn M v, rk π v < rk π u) ∨
      (∀ u ∈ D.asym.outNbrsOn M v, rk π v < rk π u))
  have hN_sub : ∀ π, Nset π ⊆ M := fun π => Finset.filter_subset _ M
  have hN_acyc : ∀ π, D.asym.IsAcyclic (Nset π) := by
    intro π v₀ hv₀
    obtain ⟨k, f, hk, hf0, hfk, hstep⟩ := HoleRotation.Digraph.transGen_iff_exists_walk.mp hv₀
    have hne : (Finset.range k).Nonempty := ⟨0, Finset.mem_range.mpr hk⟩
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ := (Finset.range k).exists_max_image (fun t => rk π (f t)) hne
    have ht₀_lt : t₀ < k := Finset.mem_range.mp ht₀_mem
    have hft₀_N : f t₀ ∈ Nset π := (hstep t₀ ht₀_lt).1
    have hft₀_M : f t₀ ∈ M := hN_sub π hft₀_N
    -- Successor along the closed walk gives an out-neighbor in `M` with smaller rank.
    let t_next : ℕ := if t₀ + 1 < k then t₀ + 1 else 0
    have ht_next_mem : t_next ∈ Finset.range k := Finset.mem_range.mpr (by dsimp only [t_next]; split_ifs <;> omega)
    have hstep_next : D.asym.stepIn (Nset π) (f t₀) (f t_next) := by
      dsimp only [t_next]
      split_ifs with hlt
      · exact hstep t₀ ht₀_lt
      · have heq : t₀ + 1 = k := by omega
        have hs := hstep t₀ ht₀_lt
        rw [heq, hfk, ← hf0] at hs
        exact hs
    have hw_out : f t_next ∈ D.asym.outNbrsOn M (f t₀) :=
      D.asym.mem_outNbrsOn.mpr ⟨hN_sub π hstep_next.2.1, hstep_next.2.2⟩
    have hw_rk : rk π (f t_next) ≤ rk π (f t₀) := ht₀_max t_next ht_next_mem
    -- Predecessor along the closed walk gives an in-neighbor in `M` with smaller rank.
    let t_prev : ℕ := if 0 < t₀ then t₀ - 1 else k - 1
    have ht_prev_mem : t_prev ∈ Finset.range k := Finset.mem_range.mpr (by dsimp only [t_prev]; split_ifs <;> omega)
    have hstep_prev : D.asym.stepIn (Nset π) (f t_prev) (f t₀) := by
      dsimp only [t_prev]
      split_ifs with hpos
      · have hs := hstep (t₀ - 1) (by omega)
        rwa [show t₀ - 1 + 1 = t₀ by omega] at hs
      · have ht0 : t₀ = 0 := by omega
        have hs := hstep (k - 1) (by omega)
        rw [show k - 1 + 1 = k by omega, hfk, ← hf0, ← ht0] at hs
        exact hs
    have hu_in : f t_prev ∈ D.asym.inNbrsOn M (f t₀) :=
      D.asym.mem_inNbrsOn.mpr ⟨hN_sub π hstep_prev.1, hstep_prev.2.2⟩
    have hu_rk : rk π (f t_prev) ≤ rk π (f t₀) := ht₀_max t_prev ht_prev_mem
    rcases (Finset.mem_filter.mp hft₀_N).2 with hin | hout
    · have := hin (f t_prev) hu_in; omega
    · have := hout (f t_next) hw_out; omega
  -- Exact marginal probability for every `v ∈ M`.
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hmarg : ∀ v ∈ M,
      (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun π => v ∈ Nset π)).card : ℝ) /
        (m.factorial : ℝ) = pOrd (D.asym.inDegOn M v) (D.asym.outDegOn M v) := by
    intro v hvM
    let x₀ : Fin m := e ⟨v, hvM⟩
    let embIn : {u : V // u ∈ D.asym.inNbrsOn M v} → Fin m :=
      fun u => e ⟨u.1, (D.asym.mem_inNbrsOn.mp u.2).1⟩
    let embOut : {u : V // u ∈ D.asym.outNbrsOn M v} → Fin m :=
      fun u => e ⟨u.1, (D.asym.mem_outNbrsOn.mp u.2).1⟩
    have hembIn_inj : Function.Injective embIn := fun u₁ u₂ h =>
      Subtype.ext (congrArg (Subtype.val : α → V) (e.injective h))
    have hembOut_inj : Function.Injective embOut := fun u₁ u₂ h =>
      Subtype.ext (congrArg (Subtype.val : α → V) (e.injective h))
    let Iv : Finset (Fin m) := (D.asym.inNbrsOn M v).attach.image embIn
    let Ov : Finset (Fin m) := (D.asym.outNbrsOn M v).attach.image embOut
    have hIv_card : Iv.card = D.asym.inDegOn M v := by
      rw [Finset.card_image_of_injective _ hembIn_inj, Finset.card_attach]; rfl
    have hOv_card : Ov.card = D.asym.outDegOn M v := by
      rw [Finset.card_image_of_injective _ hembOut_inj, Finset.card_attach]; rfl
    have hx₀_not_Iv : x₀ ∉ Iv := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨u, _, heq⟩
      have huv : u.1 = v := congrArg (Subtype.val : α → V) (e.injective heq)
      have hadj := (D.asym.mem_inNbrsOn.mp u.2).2
      rw [huv] at hadj; exact D.asym.loopless v hadj
    have hx₀_not_Ov : x₀ ∉ Ov := by
      intro hm; rcases Finset.mem_image.mp hm with ⟨u, _, heq⟩
      have huv : u.1 = v := congrArg (Subtype.val : α → V) (e.injective heq)
      have hadj := (D.asym.mem_outNbrsOn.mp u.2).2
      rw [huv] at hadj; exact D.asym.loopless v hadj
    have hdisj_IO : Disjoint Iv Ov := Finset.disjoint_left.mpr fun z h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨u₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨u₂, _, heq⟩
      have h12 : u₂.1 = u₁.1 := congrArg Subtype.val (e.injective heq)
      exact D.asym_isOriented u₁.1 v (D.asym.mem_inNbrsOn.mp u₁.2).2
        (h12 ▸ (D.asym.mem_outNbrsOn.mp u₂.2).2)
    let S₁ : Finset (Fin m) := insert x₀ Iv
    let S₂ : Finset (Fin m) := insert x₀ Ov
    let S₃ : Finset (Fin m) := insert x₀ (Iv ∪ Ov)
    have hS₁_card : S₁.card = D.asym.inDegOn M v + 1 := by
      rw [Finset.card_insert_of_notMem hx₀_not_Iv, hIv_card]
    have hS₂_card : S₂.card = D.asym.outDegOn M v + 1 := by
      rw [Finset.card_insert_of_notMem hx₀_not_Ov, hOv_card]
    have hS₃_card : S₃.card = D.asym.inDegOn M v + D.asym.outDegOn M v + 1 := by
      have hx₀_not : x₀ ∉ Iv ∪ Ov := fun h => by
        rcases Finset.mem_union.mp h with h1 | h2
        · exact hx₀_not_Iv h1
        · exact hx₀_not_Ov h2
      rw [Finset.card_insert_of_notMem hx₀_not, Finset.card_union_of_disjoint hdisj_IO, hIv_card, hOv_card]
    let Ev₁ : Finset (Equiv.Perm (Fin m)) :=
      Finset.univ.filter (fun π => ∀ y ∈ S₁, (π x₀).val ≤ (π y).val)
    let Ev₂ : Finset (Equiv.Perm (Fin m)) :=
      Finset.univ.filter (fun π => ∀ y ∈ S₂, (π x₀).val ≤ (π y).val)
    let Ev₃ : Finset (Equiv.Perm (Fin m)) :=
      Finset.univ.filter (fun π => ∀ y ∈ S₃, (π x₀).val ≤ (π y).val)
    have hEv₁_iff : ∀ π : Equiv.Perm (Fin m),
        π ∈ Ev₁ ↔ ∀ u ∈ D.asym.inNbrsOn M v, rk π v < rk π u := by
      intro π
      simp only [Ev₁, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h u hu
        have huM : u ∈ M := (D.asym.mem_inNbrsOn.mp hu).1
        have hle := h (embIn ⟨u, hu⟩) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem embIn (Finset.mem_attach _ _)))
        have hne : rk π v ≠ rk π u := fun heq =>
          D.asym.loopless v (hrk_inj π hvM huM heq ▸ (D.asym.mem_inNbrsOn.mp hu).2)
        simp only [rk, hvM, huM, ↓reduceDIte] at hne ⊢
        change (π (e ⟨v, hvM⟩)).val ≤ (π (e ⟨u, huM⟩)).val at hle
        omega
      · intro h y hy
        rcases Finset.mem_insert.mp hy with rfl | hyI
        · exact le_rfl
        · rcases Finset.mem_image.mp hyI with ⟨u, _, rfl⟩
          have huM : u.1 ∈ M := (D.asym.mem_inNbrsOn.mp u.2).1
          have hlt := h u.1 u.2
          simp only [rk, hvM, huM, ↓reduceDIte] at hlt
          exact le_of_lt hlt
    have hEv₂_iff : ∀ π : Equiv.Perm (Fin m),
        π ∈ Ev₂ ↔ ∀ u ∈ D.asym.outNbrsOn M v, rk π v < rk π u := by
      intro π
      simp only [Ev₂, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h u hu
        have huM : u ∈ M := (D.asym.mem_outNbrsOn.mp hu).1
        have hle := h (embOut ⟨u, hu⟩) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem embOut (Finset.mem_attach _ _)))
        have hne : rk π v ≠ rk π u := fun heq =>
          D.asym.loopless v (hrk_inj π hvM huM heq ▸ (D.asym.mem_outNbrsOn.mp hu).2)
        simp only [rk, hvM, huM, ↓reduceDIte] at hne ⊢
        change (π (e ⟨v, hvM⟩)).val ≤ (π (e ⟨u, huM⟩)).val at hle
        omega
      · intro h y hy
        rcases Finset.mem_insert.mp hy with rfl | hyO
        · exact le_rfl
        · rcases Finset.mem_image.mp hyO with ⟨u, _, rfl⟩
          have huM : u.1 ∈ M := (D.asym.mem_outNbrsOn.mp u.2).1
          have hlt := h u.1 u.2
          simp only [rk, hvM, huM, ↓reduceDIte] at hlt
          exact le_of_lt hlt
    have hEv_inter : Ev₁ ∩ Ev₂ = Ev₃ := by
      ext π; simp only [Ev₁, Ev₂, Ev₃, S₁, S₂, S₃, Finset.mem_inter, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ y (rfl | hyI | hyO)
        · exact le_rfl
        · exact h1 y (Or.inr hyI)
        · exact h2 y (Or.inr hyO)
      · intro h
        refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · rcases hy with rfl | hyI
          · exact le_rfl
          · exact h y (Or.inr (Or.inl hyI))
        · rcases hy with rfl | hyO
          · exact le_rfl
          · exact h y (Or.inr (Or.inr hyO))
    have hEv_union : Ev₁ ∪ Ev₂ = Finset.univ.filter (fun π => v ∈ Nset π) := by
      ext π
      simp only [Finset.mem_union, hEv₁_iff, hEv₂_iff, Finset.mem_filter, Finset.mem_univ, true_and,
        Nset, hvM]
    have h1 := card_perm_min_at S₁ (Finset.mem_insert_self x₀ Iv)
    have h2 := card_perm_min_at S₂ (Finset.mem_insert_self x₀ Ov)
    have h3 := card_perm_min_at S₃ (Finset.mem_insert_self x₀ (Iv ∪ Ov))
    have h1r : (Ev₁.card : ℝ) / (m.factorial : ℝ) = 1 / ((D.asym.inDegOn M v : ℝ) + 1) := by
      have hS1_pos : (0 : ℝ) < (S₁.card : ℝ) := by rw [hS₁_card]; positivity
      have h1' : (S₁.card : ℝ) * (Ev₁.card : ℝ) = (m.factorial : ℝ) := by exact_mod_cast h1
      rw [div_eq_div_iff (ne_of_gt hm_pos) (by positivity)]
      rw [hS₁_card] at h1'; push_cast at h1' ⊢; linarith
    have h2r : (Ev₂.card : ℝ) / (m.factorial : ℝ) = 1 / ((D.asym.outDegOn M v : ℝ) + 1) := by
      have h2' : (S₂.card : ℝ) * (Ev₂.card : ℝ) = (m.factorial : ℝ) := by exact_mod_cast h2
      rw [div_eq_div_iff (ne_of_gt hm_pos) (by positivity)]
      rw [hS₂_card] at h2'; push_cast at h2' ⊢; linarith
    have h3r : (Ev₃.card : ℝ) / (m.factorial : ℝ) =
        1 / ((D.asym.inDegOn M v : ℝ) + (D.asym.outDegOn M v : ℝ) + 1) := by
      have h3' : (S₃.card : ℝ) * (Ev₃.card : ℝ) = (m.factorial : ℝ) := by exact_mod_cast h3
      rw [div_eq_div_iff (ne_of_gt hm_pos) (by positivity)]
      rw [hS₃_card] at h3'; push_cast at h3' ⊢; linarith
    have hinc : ((Ev₁ ∪ Ev₂).card : ℝ) + (Ev₃.card : ℝ) = (Ev₁.card : ℝ) + (Ev₂.card : ℝ) := by
      rw [← hEv_inter]; exact_mod_cast Finset.card_union_add_card_inter Ev₁ Ev₂
    rw [← hEv_union]
    unfold pOrd
    rw [← h1r, ← h2r, ← h3r, ← add_div, ← sub_div]
    congr 1; linarith
  -- Average over all `π : Equiv.Perm (Fin m)` and pick a maximizer.
  have huniv_ne : (Finset.univ : Finset (Equiv.Perm (Fin m))).Nonempty :=
    ⟨Equiv.refl _, Finset.mem_univ _⟩
  obtain ⟨π_max, _, hπ_max⟩ :=
    (Finset.univ : Finset (Equiv.Perm (Fin m))).exists_max_image (fun π => ∑ v ∈ Nset π, a v) huniv_ne
  refine ⟨Nset π_max, hN_sub π_max, hN_acyc π_max, ?_⟩
  have hsum_swap : ∑ π : Equiv.Perm (Fin m), ∑ v ∈ Nset π, a v =
      ∑ v ∈ M, a v * (((Finset.univ : Finset (Equiv.Perm (Fin m))).filter (fun π => v ∈ Nset π)).card : ℝ) := by
    have h1 : ∀ π : Equiv.Perm (Fin m), ∑ v ∈ Nset π, a v =
        ∑ v ∈ M, if v ∈ Nset π then a v else 0 := fun π => by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext v; simp only [Finset.mem_filter]
      exact ⟨fun hv => ⟨hN_sub π hv, hv⟩, fun h => h.2⟩
    rw [Finset.sum_congr rfl (fun π _ => h1 π), Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have havg_eq : ∑ v ∈ M, a v * pOrd (D.asym.inDegOn M v) (D.asym.outDegOn M v) =
      (∑ π : Equiv.Perm (Fin m), ∑ v ∈ Nset π, a v) / (m.factorial : ℝ) := by
    rw [hsum_swap, Finset.sum_div]
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [← hmarg v hv, mul_div_assoc]
  have hle_max : ∑ π : Equiv.Perm (Fin m), ∑ v ∈ Nset π, a v ≤
      (m.factorial : ℝ) * ∑ v ∈ Nset π_max, a v := by
    calc ∑ π : Equiv.Perm (Fin m), ∑ v ∈ Nset π, a v
        ≤ ∑ _π : Equiv.Perm (Fin m), ∑ v ∈ Nset π_max, a v :=
          Finset.sum_le_sum fun π _ => hπ_max π (Finset.mem_univ π)
      _ = ((Finset.univ : Finset (Equiv.Perm (Fin m))).card : ℝ) * ∑ v ∈ Nset π_max, a v := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (m.factorial : ℝ) * ∑ v ∈ Nset π_max, a v := by
          rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [havg_eq, div_le_iff₀ hm_pos, mul_comm]
  exact hle_max

omit [Fintype V] in
/-- **Weighted Maximum Asymmetric DAG Exchange (`Astra #129 §3`, Eqs. (9)–(10)):**
Selects a maximum-weight asymmetric DAG `K ⊆ H` and a maximal independent 2-QK `R₀` of `D[F]`
directly covering `K`, proving:
- Eq. (9): `a(N) ≤ a(C)` for every asymmetric DAG `N ⊆ M`,
- Degree cap `i(v) + w(v) + 2 ≤ d` on `M`, and
- Eq. (10): injective unique parent map `b : M_tight → R_K` with `a(v) ≤ a(b(v))` and
  `∑_{M_tight} (a - 1) ≤ ∑_{R_K} (a - 1)`. -/
theorem maximum_weight_target_exchange (D : HoleRotation.Digraph V)
    (F H : Finset V) (hHF : H ⊆ F)
    (d : ℕ) (w : V → ℕ) (a : V → ℝ)
    (ha_pos : ∀ v ∈ H, 0 < a v)
    (ha_ge1 : ∀ v ∈ H, 1 ≤ a v)
    (h2a : ∀ u ∈ H, ∀ v ∈ H, ∀ z ∈ H, a z < a u + a v)
    (hdeg : ∀ v ∈ H, D.asym.inDegOn F v + w v + 1 ≤ d) :
    ∃ (K R₀ : Finset V) (b : V → V),
      K ⊆ H ∧
      D.asym.IsAcyclic K ∧
      D.IsQuasiKernelOn F 2 R₀ ∧
      K ⊆ D.closedInOn F R₀ ∧
      (let M := H \ D.closedInOn F R₀
       let C := K ∩ D.inNbrsOnSet F R₀
       let R_K := K ∩ R₀
       let M_tight := M.filter (fun v => D.asym.inDegOn M v + w v + 2 = d)
       (∀ N : Finset V, N ⊆ M → D.asym.IsAcyclic N → ∑ v ∈ N, a v ≤ ∑ v ∈ C, a v) ∧
       (∀ v ∈ M, D.asym.inDegOn M v + w v + 2 ≤ d) ∧
       (∀ v ∈ M_tight, b v ∈ R_K ∧ a v ≤ a (b v)) ∧
       Set.InjOn b M_tight ∧
       ∑ v ∈ M_tight, (a v - 1) ≤ ∑ r ∈ R_K, (a r - 1)) := by
  let dags : Finset (Finset V) := H.powerset.filter D.asym.IsAcyclic
  have hdags_ne : dags.Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), D.asym.isAcyclic_empty⟩⟩
  obtain ⟨K, hK_mem, hK_max⟩ := dags.exists_max_image (fun S => ∑ v ∈ S, a v) hdags_ne
  have hKH : K ⊆ H := Finset.mem_powerset.mp (Finset.mem_filter.mp hK_mem).1
  have hK_acyc : D.asym.IsAcyclic K := (Finset.mem_filter.mp hK_mem).2
  obtain ⟨R₁, hR₁, hK_cov₁⟩ := target_lemma_on_asym_acyclic D F K (hKH.trans hHF) hK_acyc
  let extCands : Finset (Finset V) := F.powerset.filter (fun R => R₁ ⊆ R ∧ D.IsIndep R)
  have hR₁_mem : R₁ ∈ extCands :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hR₁.1, Finset.Subset.rfl, hR₁.2.1⟩
  obtain ⟨R₀, hR₀_mem, hR₀_max⟩ := extCands.exists_max_image Finset.card ⟨R₁, hR₁_mem⟩
  have hR₀_F : R₀ ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hR₀_mem).1
  have hR₁_R₀ : R₁ ⊆ R₀ := (Finset.mem_filter.mp hR₀_mem).2.1
  have hR₀_ind : D.IsIndep R₀ := (Finset.mem_filter.mp hR₀_mem).2.2
  have hR₀_qk : D.IsQuasiKernelOn F 2 R₀ :=
    ⟨hR₀_F, hR₀_ind, hR₁.2.2.trans (D.iterClosedInOn_mono Finset.Subset.rfl hR₁_R₀ 2)⟩
  have hK_cov : K ⊆ D.closedInOn F R₀ := hK_cov₁.trans (D.closedInOn_mono Finset.Subset.rfl hR₁_R₀)
  -- Maximality of `R₀` in `F`: every `v ∈ F \ R₀` is adjacent in some direction to `R₀`.
  have hR₀_max_ind : ∀ v ∈ F, v ∉ R₀ → ∃ r ∈ R₀, D.adj v r ∨ D.adj r v := by
    intro v hvF hvNot
    by_contra hno; push Not at hno
    let R' : Finset V := insert v R₀
    have hR'_ind : D.IsIndep R' := by
      intro x hx y hy hadj
      rcases Finset.mem_insert.mp hx with rfl | hxR <;> rcases Finset.mem_insert.mp hy with rfl | hyR
      · exact D.loopless _ hadj
      · exact (hno y hyR).1 hadj
      · exact (hno x hxR).2 hadj
      · exact hR₀_ind x hxR y hyR hadj
    have hR'_mem : R' ∈ extCands := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hvF hR₀_F),
        hR₁_R₀.trans (Finset.subset_insert v R₀), hR'_ind⟩
    have hle := hR₀_max R' hR'_mem
    rw [Finset.card_insert_of_notMem hvNot] at hle
    omega
  let M : Finset V := H \ D.closedInOn F R₀
  let C : Finset V := K ∩ D.inNbrsOnSet F R₀
  let R_K : Finset V := K ∩ R₀
  let M_tight : Finset V := M.filter (fun v => D.asym.inDegOn M v + w v + 2 = d)
  have hK_split : K = R_K ∪ C := by
    ext v; simp only [R_K, C, Finset.mem_union, Finset.mem_inter, HoleRotation.Digraph.inNbrsOnSet,
      Finset.mem_filter]
    exact ⟨fun hvK => by
        rcases (D.mem_closedInOn.mp (hK_cov hvK)).2 with hvR | hexR
        · exact Or.inl ⟨hvK, hvR⟩
        · exact Or.inr ⟨hvK, hHF (hKH hvK), hexR⟩,
      fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
  have hdisj_RKC : Disjoint R_K C := Finset.disjoint_left.mpr fun v h1 h2 => by
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨r, hr, hvr⟩
    exact hR₀_ind v (Finset.mem_inter.mp h1).2 r hr hvr
  -- Eq. (9): `a(N) ≤ a(C)` for every asymmetric DAG `N ⊆ M`.
  have hEq9 : ∀ N : Finset V, N ⊆ M → D.asym.IsAcyclic N → ∑ v ∈ N, a v ≤ ∑ v ∈ C, a v := by
    intro N hNM hN_acyc
    have hdisj_RN : Disjoint R_K N := Finset.disjoint_left.mpr fun v h1 h2 =>
      (Finset.mem_sdiff.mp (hNM h2)).2 (D.mem_closedInOn.mpr ⟨hR₀_F (Finset.mem_inter.mp h1).2,
        Or.inl (Finset.mem_inter.mp h1).2⟩)
    have hRN_sub_H : R_K ∪ N ⊆ H :=
      Finset.union_subset (Finset.inter_subset_left.trans hKH) (hNM.trans Finset.sdiff_subset)
    have hRN_acyc : D.asym.IsAcyclic (R_K ∪ N) :=
      isAcyclic_union_of_no_back_arcs D.asym
        (D.asym.isAcyclic_of_isIndep fun x hx y hy hadj =>
          hR₀_ind x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2 hadj.1)
        hN_acyc
        (fun b hb r hr hadj => (Finset.mem_sdiff.mp (hNM hb)).2
          (D.mem_closedInOn.mpr ⟨hHF (Finset.mem_sdiff.mp (hNM hb)).1,
            Or.inr ⟨r, (Finset.mem_inter.mp hr).2, hadj.1⟩⟩))
    have hle := hK_max (R_K ∪ N) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hRN_sub_H, hRN_acyc⟩)
    rw [Finset.sum_union hdisj_RN] at hle
    conv_rhs at hle => rw [hK_split]
    rw [Finset.sum_union hdisj_RKC] at hle
    linarith
  -- Every `v ∈ M` has an asymmetric predecessor in `R₀` AND an asymmetric predecessor in `K`.
  have hM_pred_R₀ : ∀ v ∈ M, ∃ r ∈ R₀, D.asym.adj r v := by
    intro v hvM
    have hvH : v ∈ H := (Finset.mem_sdiff.mp hvM).1
    have hvNotB : v ∉ D.closedInOn F R₀ := (Finset.mem_sdiff.mp hvM).2
    have hvNotR₀ : v ∉ R₀ := fun hvR => hvNotB (D.mem_closedInOn.mpr ⟨hHF hvH, Or.inl hvR⟩)
    obtain ⟨r, hrR₀, hadj⟩ := hR₀_max_ind v (hHF hvH) hvNotR₀
    have hnot_vr : ¬ D.adj v r := fun hvr => hvNotB (D.mem_closedInOn.mpr ⟨hHF hvH, Or.inr ⟨r, hrR₀, hvr⟩⟩)
    rcases hadj with hvr | hrv
    · exact False.elim (hnot_vr hvr)
    · exact ⟨r, hrR₀, hrv, hnot_vr⟩
  have hM_pred_K : ∀ v ∈ M, ∃ k ∈ K, D.asym.adj k v := by
    intro v hvM
    have hvH : v ∈ H := (Finset.mem_sdiff.mp hvM).1
    have hvNotK : v ∉ K := fun hvK => (Finset.mem_sdiff.mp hvM).2 (hK_cov hvK)
    by_contra hno; push Not at hno
    have hins_acyc : D.asym.IsAcyclic (insert v K) := D.asym.isAcyclic_insert_of_no_in hK_acyc hno
    have hins_mem : insert v K ∈ dags :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hvH hKH), hins_acyc⟩
    have hle := hK_max (insert v K) hins_mem
    rw [Finset.sum_insert hvNotK] at hle
    have hpos := ha_pos v hvH
    linarith
  -- Degree cap on `M`: `D.asym.inDegOn M v + w v + 2 ≤ d`.
  have hM_sub_F : M ⊆ F := Finset.sdiff_subset.trans hHF
  have hM_deg : ∀ v ∈ M, D.asym.inDegOn M v + w v + 2 ≤ d := by
    intro v hvM
    obtain ⟨r, hrR₀, hrv⟩ := hM_pred_R₀ v hvM
    have hr_not_M : r ∉ M := fun hrM =>
      (Finset.mem_sdiff.mp hrM).2 (D.mem_closedInOn.mpr ⟨hR₀_F hrR₀, Or.inl hrR₀⟩)
    have hr_not_inM : r ∉ D.asym.inNbrsOn M v := fun h => hr_not_M (D.asym.mem_inNbrsOn.mp h).1
    have hsub : insert r (D.asym.inNbrsOn M v) ⊆ D.asym.inNbrsOn F v := fun u hu => by
      rcases Finset.mem_insert.mp hu with rfl | huM
      · exact D.asym.mem_inNbrsOn.mpr ⟨hR₀_F hrR₀, hrv⟩
      · exact D.asym.inNbrsOn_mono hM_sub_F v huM
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hr_not_inM] at hcard
    have hdv := hdeg v (Finset.mem_sdiff.mp hvM).1
    change (D.asym.inNbrsOn M v).card + w v + 2 ≤ d
    change (D.asym.inNbrsOn F v).card + w v + 1 ≤ d at hdv
    omega
  -- Unique parent map `b : M_tight → R_K` with `a v ≤ a (b v)` and `Set.InjOn b M_tight`.
  have hTight_uniq : ∀ v ∈ M_tight,
      ∃ r ∈ R_K, D.asym.adj r v ∧ (∀ k ∈ K, D.asym.adj k v → k = r) := by
    intro v hvT
    have hvM : v ∈ M := (Finset.mem_filter.mp hvT).1
    have htight : D.asym.inDegOn M v + w v + 2 = d := (Finset.mem_filter.mp hvT).2
    obtain ⟨r, hrR₀, hrv⟩ := hM_pred_R₀ v hvM
    obtain ⟨k, hkK, hkv⟩ := hM_pred_K v hvM
    have hout_eq : ∀ u₁ u₂ : V, u₁ ∈ D.asym.inNbrsOn F v → u₁ ∉ M →
        u₂ ∈ D.asym.inNbrsOn F v → u₂ ∉ M → u₁ = u₂ := by
      intro u₁ u₂ h1 hn1 h2 hn2
      by_contra hne
      have hsub : insert u₁ (insert u₂ (D.asym.inNbrsOn M v)) ⊆ D.asym.inNbrsOn F v := fun z hz => by
        rcases Finset.mem_insert.mp hz with rfl | hz1
        · exact h1
        · rcases Finset.mem_insert.mp hz1 with rfl | hz2
          · exact h2
          · exact D.asym.inNbrsOn_mono hM_sub_F v hz2
      have h1not : u₁ ∉ insert u₂ (D.asym.inNbrsOn M v) := fun hm => by
        rcases Finset.mem_insert.mp hm with h | h
        · exact hne h
        · exact hn1 (D.asym.mem_inNbrsOn.mp h).1
      have h2not : u₂ ∉ D.asym.inNbrsOn M v := fun hm => hn2 (D.asym.mem_inNbrsOn.mp hm).1
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem h1not, Finset.card_insert_of_notMem h2not] at hcard
      have hdv := hdeg v (Finset.mem_sdiff.mp hvM).1
      change (D.asym.inNbrsOn F v).card + w v + 1 ≤ d at hdv
      change (D.asym.inNbrsOn M v).card + w v + 2 = d at htight
      omega
    have hr_notM : r ∉ M := fun hm => (Finset.mem_sdiff.mp hm).2 (D.mem_closedInOn.mpr ⟨hR₀_F hrR₀, Or.inl hrR₀⟩)
    have hk_notM : k ∉ M := fun hm => (Finset.mem_sdiff.mp hm).2 (hK_cov hkK)
    have hrk : r = k := hout_eq r k (D.asym.mem_inNbrsOn.mpr ⟨hR₀_F hrR₀, hrv⟩) hr_notM
      (D.asym.mem_inNbrsOn.mpr ⟨hHF (hKH hkK), hkv⟩) hk_notM
    have hrRK : r ∈ R_K := Finset.mem_inter.mpr ⟨hrk ▸ hkK, hrR₀⟩
    refine ⟨r, hrRK, hrv, fun k' hk'K hk'v => ?_⟩
    have hk'_notM : k' ∉ M := fun hm => (Finset.mem_sdiff.mp hm).2 (hK_cov hk'K)
    exact hout_eq k' r (D.asym.mem_inNbrsOn.mpr ⟨hHF (hKH hk'K), hk'v⟩) hk'_notM
      (D.asym.mem_inNbrsOn.mpr ⟨hR₀_F hrR₀, hrv⟩) hr_notM
  let b : V → V := fun v => if hv : v ∈ M_tight then (hTight_uniq v hv).choose else v
  have hb_spec : ∀ v ∈ M_tight,
      b v ∈ R_K ∧ D.asym.adj (b v) v ∧ ∀ k ∈ K, D.asym.adj k v → k = b v := fun v hv => by
    simp only [b, hv, ↓reduceDIte]; exact (hTight_uniq v hv).choose_spec
  have hb_val : ∀ v ∈ M_tight, b v ∈ R_K ∧ a v ≤ a (b v) := by
    intro v hvT
    have hvM : v ∈ M := (Finset.mem_filter.mp hvT).1
    have hvH : v ∈ H := (Finset.mem_sdiff.mp hvM).1
    have hvNotK : v ∉ K := fun hvK => (Finset.mem_sdiff.mp hvM).2 (hK_cov hvK)
    obtain ⟨hbRK, _, hbUniq⟩ := hb_spec v hvT
    have hbK : b v ∈ K := (Finset.mem_inter.mp hbRK).1
    let K' : Finset V := insert v (K.erase (b v))
    have hK'_acyc : D.asym.IsAcyclic K' := by
      refine D.asym.isAcyclic_insert_of_no_in (hK_acyc.mono (Finset.erase_subset _ K)) fun u hu huv => ?_
      exact (Finset.mem_erase.mp hu).1 (hbUniq u (Finset.mem_erase.mp hu).2 huv)
    have hK'_sub : K' ⊆ H := Finset.insert_subset hvH ((Finset.erase_subset _ K).trans hKH)
    have hle := hK_max K' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hK'_sub, hK'_acyc⟩)
    have hvNotEr : v ∉ K.erase (b v) := fun h => hvNotK (Finset.erase_subset _ K h)
    have hsum_er : a (b v) + ∑ x ∈ K.erase (b v), a x = ∑ x ∈ K, a x := Finset.add_sum_erase K a hbK
    rw [Finset.sum_insert hvNotEr] at hle
    exact ⟨hbRK, by linarith⟩
  have hb_inj : Set.InjOn b M_tight := by
    intro v₁ hv₁ v₂ hv₂ heq
    have hv₁T : v₁ ∈ M_tight := Finset.mem_coe.mp hv₁
    have hv₂T : v₂ ∈ M_tight := Finset.mem_coe.mp hv₂
    by_contra hne
    have hv₁M : v₁ ∈ M := (Finset.mem_filter.mp hv₁T).1
    have hv₂M : v₂ ∈ M := (Finset.mem_filter.mp hv₂T).1
    have hv₁H : v₁ ∈ H := (Finset.mem_sdiff.mp hv₁M).1
    have hv₂H : v₂ ∈ H := (Finset.mem_sdiff.mp hv₂M).1
    let u₀ : V := b v₁
    have hu₀RK : u₀ ∈ R_K := (hb_spec v₁ hv₁T).1
    have hu₀K : u₀ ∈ K := (Finset.mem_inter.mp hu₀RK).1
    have hu₀H : u₀ ∈ H := hKH hu₀K
    have hv₁NotK : v₁ ∉ K := fun h => (Finset.mem_sdiff.mp hv₁M).2 (hK_cov h)
    have hv₂NotK : v₂ ∉ K := fun h => (Finset.mem_sdiff.mp hv₂M).2 (hK_cov h)
    let Krest : Finset V := K.erase u₀
    let K'' : Finset V := ({v₁, v₂} : Finset V) ∪ Krest
    have hpair_acyc : D.asym.IsAcyclic ({v₁, v₂} : Finset V) := by
      refine D.asym.isAcyclic_of_totDegOn_le_one D.asym_isOriented fun x hx => ?_
      have hsub : D.asym.undirNbrsOn {v₁, v₂} x ⊆ ({v₁, v₂} : Finset V).erase x := fun z hz => by
        rcases D.asym.mem_undirNbrsOn.mp hz with ⟨hzP, hadj⟩
        exact Finset.mem_erase.mpr ⟨fun h => D.asym.undirAdj_irrefl x (h ▸ hadj), hzP⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem hx, Finset.card_pair hne] at hcard
      exact hcard
    have hno_back : ∀ k ∈ Krest, ∀ z ∈ ({v₁, v₂} : Finset V), ¬ D.asym.adj k z := by
      intro k hk z hz hkz
      have hkK : k ∈ K := (Finset.mem_erase.mp hk).2
      have hkne : k ≠ u₀ := (Finset.mem_erase.mp hk).1
      rcases Finset.mem_insert.mp hz with hz1 | hz2
      · rw [hz1] at hkz
        exact hkne ((hb_spec v₁ hv₁T).2.2 k hkK hkz)
      · rw [Finset.mem_singleton.mp hz2] at hkz
        exact hkne (((hb_spec v₂ hv₂T).2.2 k hkK hkz).trans heq.symm)
    have hK''_acyc : D.asym.IsAcyclic K'' :=
      isAcyclic_union_of_no_back_arcs D.asym hpair_acyc
        (hK_acyc.mono (Finset.erase_subset u₀ K)) hno_back
    have hK''_sub : K'' ⊆ H := Finset.union_subset
      (Finset.insert_subset hv₁H (Finset.singleton_subset_iff.mpr hv₂H))
      ((Finset.erase_subset u₀ K).trans hKH)
    have hdisj_PK : Disjoint ({v₁, v₂} : Finset V) Krest := Finset.disjoint_left.mpr fun z h1 h2 => by
      have hzK : z ∈ K := (Finset.mem_erase.mp h2).2
      rcases Finset.mem_insert.mp h1 with rfl | h12
      · exact hv₁NotK hzK
      · exact hv₂NotK (Finset.mem_singleton.mp h12 ▸ hzK)
    have hle := hK_max K'' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hK''_sub, hK''_acyc⟩)
    rw [Finset.sum_union hdisj_PK, Finset.sum_pair hne] at hle
    have hsum_er : a u₀ + ∑ x ∈ Krest, a x = ∑ x ∈ K, a x := Finset.add_sum_erase K a hu₀K
    have h2strict := h2a v₁ hv₁H v₂ hv₂H u₀ hu₀H
    linarith
  have hEq10 : ∑ v ∈ M_tight, (a v - 1) ≤ ∑ r ∈ R_K, (a r - 1) := by
    have himg_sub : M_tight.image b ⊆ R_K := fun r hr => by
      rcases Finset.mem_image.mp hr with ⟨v, hv, rfl⟩; exact (hb_val v hv).1
    calc ∑ v ∈ M_tight, (a v - 1)
        ≤ ∑ v ∈ M_tight, (a (b v) - 1) := Finset.sum_le_sum fun v hv => by linarith [(hb_val v hv).2]
      _ = ∑ r ∈ M_tight.image b, (a r - 1) :=
          (Finset.sum_image (f := fun r => a r - 1) (g := b)
            (fun x hx y hy hxy => hb_inj hx hy hxy)).symm
      _ ≤ ∑ r ∈ R_K, (a r - 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun r hr _ => by
            have := ha_ge1 r (hKH (Finset.mem_inter.mp hr).1); linarith
  exact ⟨K, R₀, b, hKH, hK_acyc, hR₀_qk, hK_cov, hEq9, hM_deg, hb_val, hb_inj, hEq10⟩

/-! ### Forward-Difference Monotonicity & Exact Pointwise Price Tables -/

/-- Target surplus function `t_w = w - 1 - λ * w`. -/
noncomputable def tPrice (lam : ℝ) (w : ℕ) : ℝ :=
  (w : ℝ) - 1 - lam * (w : ℝ)

/-- Weighted DAG price `a_w = 1 + (w - 1) / k + λ * w`. -/
noncomputable def aPrice (k : ℕ) (lam : ℝ) (w : ℕ) : ℝ :=
  1 + ((w : ℝ) - 1) / (k : ℝ) + lam * (w : ℝ)

/-- Local comparison functional `F_{w,i}(o)` from Astra #129 §3. -/
noncomputable def FLocal (d k : ℕ) (lam : ℝ) (w i o : ℕ) : ℝ :=
  aPrice k lam w * pOrd i o + (if i + w + 2 = d then aPrice k lam w - 1 else 0) -
    tPrice lam w + ((o : ℝ) - (i : ℝ)) / 6

/-- Forward difference of `o ↦ a * pOrd i o + o / 6` is nondecreasing in `o`. -/
private lemma forward_diff_pOrd_mono {a : ℝ} (ha : 0 ≤ a) (i o : ℕ) :
    ((a * pOrd i (o + 1) + ((o + 1 : ℕ) : ℝ) / 6) - (a * pOrd i o + (o : ℝ) / 6)) ≤
    ((a * pOrd i (o + 2) + ((o + 2 : ℕ) : ℝ) / 6) - (a * pOrd i (o + 1) + ((o + 1 : ℕ) : ℝ) / 6)) := by
  have hd : ∀ n : ℕ,
      (a * pOrd i (n + 1) + ((n + 1 : ℕ) : ℝ) / 6) - (a * pOrd i n + (n : ℝ) / 6) =
      (1 / 6 : ℝ) - a * (1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) -
        1 / (((i : ℝ) + (n : ℝ) + 1) * ((i : ℝ) + (n : ℝ) + 2))) := by
    intro n
    unfold pOrd
    push_cast
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < (i : ℝ) + (n : ℝ) + 1 := by positivity
    have h4 : (0 : ℝ) < (i : ℝ) + (n : ℝ) + 2 := by positivity
    field_simp
    ring
  rw [hd o, hd (o + 1)]
  suffices h : 1 / ((((o + 1 : ℕ) : ℝ) + 1) * (((o + 1 : ℕ) : ℝ) + 2)) -
      1 / (((i : ℝ) + ((o + 1 : ℕ) : ℝ) + 1) * ((i : ℝ) + ((o + 1 : ℕ) : ℝ) + 2)) ≤
      1 / (((o : ℝ) + 1) * ((o : ℝ) + 2)) -
      1 / (((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2)) by
    nlinarith
  have hdiff : (1 / (((o : ℝ) + 1) * ((o : ℝ) + 2)) -
      1 / (((o : ℝ) + 2) * ((o : ℝ) + 3))) -
      (1 / (((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2)) -
      1 / (((i : ℝ) + (o : ℝ) + 2) * ((i : ℝ) + (o : ℝ) + 3))) =
      2 / (((o : ℝ) + 1) * ((o : ℝ) + 2) * ((o : ℝ) + 3)) -
      2 / (((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2) * ((i : ℝ) + (o : ℝ) + 3)) := by
    have h1 : (0 : ℝ) < (o : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (o : ℝ) + 2 := by positivity
    have h3 : (0 : ℝ) < (o : ℝ) + 3 := by positivity
    have h4 : (0 : ℝ) < (i : ℝ) + (o : ℝ) + 1 := by positivity
    have h5 : (0 : ℝ) < (i : ℝ) + (o : ℝ) + 2 := by positivity
    have h6 : (0 : ℝ) < (i : ℝ) + (o : ℝ) + 3 := by positivity
    field_simp
    ring
  have hle_den : ((o : ℝ) + 1) * ((o : ℝ) + 2) * ((o : ℝ) + 3) ≤
      ((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2) * ((i : ℝ) + (o : ℝ) + 3) := by
    have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
    have h12 : ((o : ℝ) + 1) * ((o : ℝ) + 2) ≤ ((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2) :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    exact mul_le_mul h12 (by linarith) (by positivity) (by positivity)
  have hpos_den : (0 : ℝ) < ((o : ℝ) + 1) * ((o : ℝ) + 2) * ((o : ℝ) + 3) := by positivity
  have hdiv_le : 2 / (((i : ℝ) + (o : ℝ) + 1) * ((i : ℝ) + (o : ℝ) + 2) * ((i : ℝ) + (o : ℝ) + 3)) ≤
      2 / (((o : ℝ) + 1) * ((o : ℝ) + 2) * ((o : ℝ) + 3)) :=
    div_le_div_of_nonneg_left (by norm_num) hpos_den hle_den
  push_cast
  have hr1 : (o : ℝ) + 1 + 1 = (o : ℝ) + 2 := by ring
  have hr2 : (o : ℝ) + 1 + 2 = (o : ℝ) + 3 := by ring
  have hr3 : (i : ℝ) + ((o : ℝ) + 1) + 1 = (i : ℝ) + (o : ℝ) + 2 := by ring
  have hr4 : (i : ℝ) + ((o : ℝ) + 1) + 2 = (i : ℝ) + (o : ℝ) + 3 := by ring
  rw [hr1, hr2, hr3, hr4]
  linarith

/-- Threshold test proving `0 ≤ a * pOrd i o + o / 6 + c` for ALL unbounded `o : ℕ`
from finite checks up to `o₀` and a single forward-difference sign check at `o₀`. -/
private lemma local_nonneg_of_threshold {a c : ℝ} (ha : 0 ≤ a) {i o₀ : ℕ}
    (hsmall : ∀ o < o₀, 0 ≤ a * pOrd i o + (o : ℝ) / 6 + c)
    (hval : 0 ≤ a * pOrd i o₀ + (o₀ : ℝ) / 6 + c)
    (hdiff : 0 ≤ (a * pOrd i (o₀ + 1) + ((o₀ + 1 : ℕ) : ℝ) / 6) -
      (a * pOrd i o₀ + (o₀ : ℝ) / 6)) :
    ∀ o : ℕ, 0 ≤ a * pOrd i o + (o : ℝ) / 6 + c := by
  have hdiff_ge : ∀ t : ℕ,
      0 ≤ (a * pOrd i (o₀ + t + 1) + ((o₀ + t + 1 : ℕ) : ℝ) / 6) -
        (a * pOrd i (o₀ + t) + ((o₀ + t : ℕ) : ℝ) / 6) := by
    intro t
    induction t with
    | zero => simpa using hdiff
    | succ t ih =>
      have hm := forward_diff_pOrd_mono ha i (o₀ + t)
      have h1 : o₀ + (t + 1) = o₀ + t + 1 := by omega
      have h2 : o₀ + t + 1 + 1 = o₀ + t + 2 := by omega
      rw [h1, h2]
      linarith
  have htail : ∀ t : ℕ, 0 ≤ a * pOrd i (o₀ + t) + ((o₀ + t : ℕ) : ℝ) / 6 + c := by
    intro t
    induction t with
    | zero => simpa using hval
    | succ t ih =>
      have hd := hdiff_ge t
      rw [show o₀ + (t + 1) = o₀ + t + 1 by omega]
      linarith
  intro o
  by_cases hlt : o < o₀
  · exact hsmall o hlt
  · have heq : o₀ + (o - o₀) = o := by omega
    rw [← heq]
    exact htail (o - o₀)

/-- Unified master weighted-DAG QK size bound (`Astra #129 §3`), supporting both total-degree
(`k = d - 1`) and asymmetric-only (`k = d`) pricing! -/
theorem weighted_dag_q2_master {D : HoleRotation.Digraph V} (d : MinQKDecomp D)
    {d_cap k : ℕ} (hd_cap : 3 ≤ d_cap) (hk : 1 ≤ k) {lam : ℝ} (hlam : 0 ≤ lam)
    (hH_deg : ∀ v ∈ d.H, D.asym.inDegOn d.F v + d.w v + 1 ≤ d_cap)
    (hPrice : ∀ R₀ : Finset V, D.IsQuasiKernelOn d.F 2 R₀ →
      (k + 1) * d.E R₀ + k * d.τ R₀ ≤ k * d.y)
    (h2a : aPrice k lam (d_cap - 1) < 2 * aPrice k lam 2)
    (hLocal : ∀ w i o : ℕ, 2 ≤ w → i + w + 2 ≤ d_cap → 0 ≤ FLocal d_cap k lam w i o) :
    (2 - lam) * (d.Q.card : ℝ) ≤ (Fintype.card V : ℝ) := by
  let a : V → ℝ := fun v => aPrice k lam (d.w v)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have ha_ge1 : ∀ v ∈ d.H, 1 ≤ a v := fun v hv => by
    have hw2 : 2 ≤ d.w v := (Finset.mem_filter.mp hv).2
    have hw2r : (2 : ℝ) ≤ (d.w v : ℝ) := by exact_mod_cast hw2
    have h1 : (0 : ℝ) ≤ ((d.w v : ℝ) - 1) / (k : ℝ) := div_nonneg (by linarith) (le_of_lt hk_pos)
    have h2 : (0 : ℝ) ≤ lam * (d.w v : ℝ) := mul_nonneg hlam (Nat.cast_nonneg _)
    dsimp only [a, aPrice]; linarith
  have ha_pos : ∀ v ∈ d.H, 0 < a v := fun v hv => by linarith [ha_ge1 v hv]
  have ha_mono : ∀ w₁ w₂ : ℕ, w₁ ≤ w₂ → aPrice k lam w₁ ≤ aPrice k lam w₂ := fun w₁ w₂ h12 => by
    have hw : (w₁ : ℝ) ≤ (w₂ : ℝ) := by exact_mod_cast h12
    dsimp only [aPrice]
    have hdiv : ((w₁ : ℝ) - 1) / (k : ℝ) ≤ ((w₂ : ℝ) - 1) / (k : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (le_of_lt hk_pos)
    have hmul : lam * (w₁ : ℝ) ≤ lam * (w₂ : ℝ) := mul_le_mul_of_nonneg_left hw hlam
    linarith
  have h2a_H : ∀ u ∈ d.H, ∀ v ∈ d.H, ∀ z ∈ d.H, a z < a u + a v := fun u hu v hv z hz => by
    have hu2 : 2 ≤ d.w u := (Finset.mem_filter.mp hu).2
    have hv2 : 2 ≤ d.w v := (Finset.mem_filter.mp hv).2
    have hz_le : d.w z ≤ d_cap - 1 := by have := hH_deg z hz; omega
    have ha_u : aPrice k lam 2 ≤ a u := ha_mono 2 (d.w u) hu2
    have ha_v : aPrice k lam 2 ≤ a v := ha_mono 2 (d.w v) hv2
    have ha_z : a z ≤ aPrice k lam (d_cap - 1) := ha_mono (d.w z) (d_cap - 1) hz_le
    linarith
  obtain ⟨K, R₀, b, hKH, _, hR₀_qk, hK_cov, hEq9, hM_deg, _, _, hEq10⟩ :=
    maximum_weight_target_exchange D d.F d.H d.H_subset_F d_cap d.w a ha_pos ha_ge1 h2a_H hH_deg
  let M : Finset V := d.H \ D.closedInOn d.F R₀
  let C : Finset V := K ∩ D.inNbrsOnSet d.F R₀
  let R_K : Finset V := K ∩ R₀
  let M_tight : Finset V := M.filter (fun v => D.asym.inDegOn M v + d.w v + 2 = d_cap)
  obtain ⟨N, hNM, hN_acyc, hN_exp⟩ := order_dag_expectation D M a
  have hN_le_C : ∑ v ∈ N, a v ≤ ∑ v ∈ C, a v := hEq9 N hNM hN_acyc
  have hExp_le_C : ∑ v ∈ M, a v * pOrd (D.asym.inDegOn M v) (D.asym.outDegOn M v) ≤ ∑ v ∈ C, a v :=
    hN_exp.trans hN_le_C
  -- Sum `FLocal ≥ 0` over `M` and cancel `(o - i) / 6` via `sum_outDegOn_eq_sum_inDegOn`.
  have hM_sum_nonneg : 0 ≤ ∑ v ∈ M, FLocal d_cap k lam (d.w v) (D.asym.inDegOn M v) (D.asym.outDegOn M v) :=
    Finset.sum_nonneg fun v hvM =>
      hLocal (d.w v) (D.asym.inDegOn M v) (D.asym.outDegOn M v)
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp hvM).1).2 (hM_deg v hvM)
  have hdeg_cancel : ∑ v ∈ M, ((D.asym.outDegOn M v : ℝ) - (D.asym.inDegOn M v : ℝ)) / 6 = 0 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Nat.cast_sum, ← Nat.cast_sum,
      D.asym.sum_outDegOn_eq_sum_inDegOn M, sub_self, zero_div]
  have htight_sum : ∑ v ∈ M, (if D.asym.inDegOn M v + d.w v + 2 = d_cap then a v - 1 else 0) =
      ∑ v ∈ M_tight, (a v - 1) := by
    rw [← Finset.sum_filter]
  have hM_t_le : ∑ v ∈ M, tPrice lam (d.w v) ≤ ∑ v ∈ C, a v + ∑ r ∈ R_K, (a r - 1) := by
    have hsplit : ∑ v ∈ M, FLocal d_cap k lam (d.w v) (D.asym.inDegOn M v) (D.asym.outDegOn M v) =
        (∑ v ∈ M, a v * pOrd (D.asym.inDegOn M v) (D.asym.outDegOn M v)) +
        (∑ v ∈ M, if D.asym.inDegOn M v + d.w v + 2 = d_cap then a v - 1 else 0) -
        (∑ v ∈ M, tPrice lam (d.w v)) +
        (∑ v ∈ M, ((D.asym.outDegOn M v : ℝ) - (D.asym.inDegOn M v : ℝ)) / 6) := by
      simp only [FLocal, a, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsplit, hdeg_cancel, add_zero, htight_sum] at hM_sum_nonneg
    linarith
  -- Compare `∑_{v ∈ H} t_w` to `(1 + 1/k) * E + τ` across `H = R_K ⊔ C ⊔ ((H \ K) ∩ B_F(R₀)) ⊔ M`.
  let Hcov : Finset V := d.H ∩ D.closedInOn d.F R₀
  let Hrem : Finset V := (d.H \ K) ∩ D.closedInOn d.F R₀
  have hH_split : d.H = Hcov ∪ M := by
    ext v; simp only [Hcov, M, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hdisj_Hcov_M : Disjoint Hcov M := Finset.disjoint_left.mpr fun v h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hHcov_split : Hcov = K ∪ Hrem := by
    ext v; simp only [Hcov, Hrem, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    exact ⟨fun ⟨hvH, hvB⟩ => by
        by_cases hvK : v ∈ K
        · exact Or.inl hvK
        · exact Or.inr ⟨⟨hvH, hvK⟩, hvB⟩,
      fun h => by
        rcases h with hvK | ⟨⟨hvH, _⟩, hvB⟩
        · exact ⟨hKH hvK, hK_cov hvK⟩
        · exact ⟨hvH, hvB⟩⟩
  have hdisj_KHrem : Disjoint K Hrem := Finset.disjoint_left.mpr fun v h1 h2 =>
    (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 h1
  have hK_split : K = R_K ∪ C := by
    ext v; simp only [R_K, C, Finset.mem_union, Finset.mem_inter, HoleRotation.Digraph.inNbrsOnSet,
      Finset.mem_filter]
    exact ⟨fun hvK => by
        rcases (D.mem_closedInOn.mp (hK_cov hvK)).2 with hvR | hexR
        · exact Or.inl ⟨hvK, hvR⟩
        · exact Or.inr ⟨hvK, d.H_subset_F (hKH hvK), hexR⟩,
      fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
  have hdisj_RKC : Disjoint R_K C := Finset.disjoint_left.mpr fun v h1 h2 => by
    rcases (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2 with ⟨r, hr, hvr⟩
    exact hR₀_qk.2.1 v (Finset.mem_inter.mp h1).2 r hr hvr
  let pay (v : V) : ℝ :=
    (1 + 1 / (k : ℝ)) * ((d.w v - 1 : ℕ) : ℝ) + (if v ∈ D.inNbrsOnSet d.F R₀ then 1 else 0)
  have hpay_RK : ∀ v ∈ R_K, tPrice lam (d.w v) + (a v - 1) ≤ pay v := fun v hv => by
    have hw1 : 1 ≤ d.w v := by have := (Finset.mem_filter.mp (hKH (Finset.mem_inter.mp hv).1)).2; omega
    have hcast : ((d.w v - 1 : ℕ) : ℝ) = (d.w v : ℝ) - 1 := by rw [Nat.cast_sub hw1, Nat.cast_one]
    dsimp only [tPrice, a, aPrice, pay]
    rw [hcast]
    have h1 : (1 + 1 / (k : ℝ)) * ((d.w v : ℝ) - 1) =
        ((d.w v : ℝ) - 1 - lam * (d.w v : ℝ)) +
        (1 + ((d.w v : ℝ) - 1) / (k : ℝ) + lam * (d.w v : ℝ) - 1) := by ring
    rw [h1]
    split_ifs <;> linarith
  have hpay_C : ∀ v ∈ C, tPrice lam (d.w v) + a v ≤ pay v := fun v hv => by
    have hw1 : 1 ≤ d.w v := by have := (Finset.mem_filter.mp (hKH (Finset.mem_inter.mp hv).1)).2; omega
    have hcast : ((d.w v - 1 : ℕ) : ℝ) = (d.w v : ℝ) - 1 := by rw [Nat.cast_sub hw1, Nat.cast_one]
    have hvIn : v ∈ D.inNbrsOnSet d.F R₀ := (Finset.mem_inter.mp hv).2
    dsimp only [tPrice, a, aPrice, pay]
    rw [hcast]
    simp only [hvIn, ↓reduceIte]
    have h1 : (1 + 1 / (k : ℝ)) * ((d.w v : ℝ) - 1) + 1 =
        ((d.w v : ℝ) - 1 - lam * (d.w v : ℝ)) +
        (1 + ((d.w v : ℝ) - 1) / (k : ℝ) + lam * (d.w v : ℝ)) := by ring
    linarith
  have hpay_rem : ∀ v ∈ Hrem, tPrice lam (d.w v) ≤ pay v := fun v hv => by
    have hvH : v ∈ d.H := (Finset.mem_sdiff.mp (Finset.mem_inter.mp hv).1).1
    have hw1 : 1 ≤ d.w v := by have := (Finset.mem_filter.mp hvH).2; omega
    have hcast : ((d.w v - 1 : ℕ) : ℝ) = (d.w v : ℝ) - 1 := by rw [Nat.cast_sub hw1, Nat.cast_one]
    have ha1 := ha_ge1 v hvH
    dsimp only [tPrice, a, aPrice, pay] at ha1 ⊢
    rw [hcast]
    have h1 : (1 + 1 / (k : ℝ)) * ((d.w v : ℝ) - 1) =
        ((d.w v : ℝ) - 1 - lam * (d.w v : ℝ)) +
        (1 + ((d.w v : ℝ) - 1) / (k : ℝ) + lam * (d.w v : ℝ) - 1) := by ring
    rw [h1]
    split_ifs <;> linarith
  have hH_t_le_pay : ∑ v ∈ d.H, tPrice lam (d.w v) ≤ ∑ v ∈ Hcov, pay v := by
    rw [hH_split, Finset.sum_union hdisj_Hcov_M, hHcov_split, Finset.sum_union hdisj_KHrem,
      Finset.sum_union hdisj_KHrem, hK_split, Finset.sum_union hdisj_RKC, Finset.sum_union hdisj_RKC]
    have hRK : ∑ v ∈ R_K, tPrice lam (d.w v) + ∑ v ∈ R_K, (a v - 1) ≤ ∑ v ∈ R_K, pay v := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpay_RK
    have hC : ∑ v ∈ C, tPrice lam (d.w v) + ∑ v ∈ C, a v ≤ ∑ v ∈ C, pay v := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum hpay_C
    have hRem : ∑ v ∈ Hrem, tPrice lam (d.w v) ≤ ∑ v ∈ Hrem, pay v := Finset.sum_le_sum hpay_rem
    linarith
  have hpay_le_y : ∑ v ∈ Hcov, pay v ≤ (d.y : ℝ) := by
    have hHcov_D₀ : Hcov ⊆ d.D₀ R₀ := fun v hv =>
      Finset.mem_inter.mpr ⟨d.H_subset_T (Finset.mem_inter.mp hv).1, (Finset.mem_inter.mp hv).2⟩
    have hE_part : ∑ v ∈ Hcov, ((d.w v - 1 : ℕ) : ℝ) ≤ (d.E R₀ : ℝ) := by
      dsimp only [MinQKDecomp.E]
      rw [Nat.cast_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hHcov_D₀ fun _ _ _ => Nat.cast_nonneg _
    have hτ_part : ∑ v ∈ Hcov, (if v ∈ D.inNbrsOnSet d.F R₀ then (1 : ℝ) else 0) ≤ (d.τ R₀ : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsub : Hcov.filter (fun v => v ∈ D.inNbrsOnSet d.F R₀) ⊆ d.T ∩ D.inNbrsOnSet d.F R₀ := fun v hv =>
        Finset.mem_inter.mpr ⟨d.H_subset_T (Finset.mem_inter.mp (Finset.mem_filter.mp hv).1).1,
          (Finset.mem_filter.mp hv).2⟩
      exact_mod_cast Finset.card_le_card hsub
    have hsum_pay : ∑ v ∈ Hcov, pay v =
        (1 + 1 / (k : ℝ)) * (∑ v ∈ Hcov, ((d.w v - 1 : ℕ) : ℝ)) +
        ∑ v ∈ Hcov, (if v ∈ D.inNbrsOnSet d.F R₀ then (1 : ℝ) else 0) := by
      simp only [pay, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1k_nn : (0 : ℝ) ≤ 1 + 1 / (k : ℝ) := by positivity
    have hpr : ((k : ℝ) + 1) * (d.E R₀ : ℝ) + (k : ℝ) * (d.τ R₀ : ℝ) ≤ (k : ℝ) * (d.y : ℝ) := by
      exact_mod_cast hPrice R₀ hR₀_qk
    have hdiv_pr : (1 + 1 / (k : ℝ)) * (d.E R₀ : ℝ) + (d.τ R₀ : ℝ) ≤ (d.y : ℝ) := by
      have hmul : (k : ℝ) * ((1 + 1 / (k : ℝ)) * (d.E R₀ : ℝ) + (d.τ R₀ : ℝ)) ≤ (k : ℝ) * (d.y : ℝ) := by
        have heq : (k : ℝ) * ((1 + 1 / (k : ℝ)) * (d.E R₀ : ℝ) + (d.τ R₀ : ℝ)) =
            ((k : ℝ) + 1) * (d.E R₀ : ℝ) + (k : ℝ) * (d.τ R₀ : ℝ) := by
          field_simp
        linarith
      exact le_of_mul_le_mul_left hmul hk_pos
    have hmul_E : (1 + 1 / (k : ℝ)) * (∑ v ∈ Hcov, ((d.w v - 1 : ℕ) : ℝ)) ≤
        (1 + 1 / (k : ℝ)) * (d.E R₀ : ℝ) := mul_le_mul_of_nonneg_left hE_part h1k_nn
    linarith
  have hH_t_ge : (d.L : ℝ) - lam * (d.Q.card : ℝ) ≤ ∑ v ∈ d.H, tPrice lam (d.w v) := by
    have hL_H : ∑ v ∈ d.H, ((d.w v : ℝ) - 1) = (d.L : ℝ) := by
      have hL_eq : d.L = ∑ v ∈ d.H, (d.w v - 1) := by
        symm
        refine Finset.sum_subset d.H_subset_T fun v hvT hvNotH => ?_
        have hlt2 : ¬ 2 ≤ d.w v := fun h2 => hvNotH (Finset.mem_filter.mpr ⟨d.T_subset_F hvT, h2⟩)
        have hw1 : 0 < d.w v := (Finset.mem_filter.mp hvT).2
        omega
      rw [hL_eq, Nat.cast_sum]
      refine Finset.sum_congr rfl fun v hvH => ?_
      have hw1 : 1 ≤ d.w v := by have := (Finset.mem_filter.mp hvH).2; omega
      rw [Nat.cast_sub hw1, Nat.cast_one]
    have hW_le_Q : ∑ v ∈ d.H, (d.w v : ℝ) ≤ (d.Q.card : ℝ) := by
      have h1 : ∑ v ∈ d.H, d.w v ≤ d.Q.card := by
        calc ∑ v ∈ d.H, d.w v
            ≤ ∑ v ∈ d.T, d.w v := Finset.sum_le_sum_of_subset d.H_subset_T
          _ = d.X.card := d.sum_w_T
          _ ≤ d.Q.card := Finset.card_le_card Finset.sdiff_subset
      exact_mod_cast h1
    have hsplit : ∑ v ∈ d.H, tPrice lam (d.w v) =
        (∑ v ∈ d.H, ((d.w v : ℝ) - 1)) - lam * (∑ v ∈ d.H, (d.w v : ℝ)) := by
      simp only [tPrice, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsplit, hL_H]
    have hmul := mul_le_mul_of_nonneg_left hW_le_Q hlam
    linarith
  have hPartR : (Fintype.card V : ℝ) + (d.L : ℝ) = 2 * (d.Q.card : ℝ) + (d.y : ℝ) := by
    exact_mod_cast d.partition_eq
  linarith

/-- Helper wrapper connecting `FLocal` directly to `local_nonneg_of_threshold`. -/
private lemma FLocal_nonneg_of_threshold {d k w i o₀ : ℕ} {lam : ℝ}
    (ha : 0 ≤ aPrice k lam w)
    (hsmall : ∀ o < o₀, 0 ≤ FLocal d k lam w i o)
    (hval : 0 ≤ FLocal d k lam w i o₀)
    (hdiff : 0 ≤ (aPrice k lam w * pOrd i (o₀ + 1) + ((o₀ + 1 : ℕ) : ℝ) / 6) -
      (aPrice k lam w * pOrd i o₀ + (o₀ : ℝ) / 6)) :
    ∀ o : ℕ, 0 ≤ FLocal d k lam w i o := by
  let c : ℝ := (if i + w + 2 = d then aPrice k lam w - 1 else 0) - tPrice lam w - (i : ℝ) / 6
  have hrew : ∀ o : ℕ, FLocal d k lam w i o = aPrice k lam w * pOrd i o + (o : ℝ) / 6 + c := by
    intro o; dsimp only [FLocal, c]; ring
  intro o
  rw [hrew o]
  exact local_nonneg_of_threshold ha
    (fun o' ho' => by rw [← hrew o']; exact hsmall o' ho')
    (by rw [← hrew o₀]; exact hval) hdiff o

/-- Exact numerical table for `d = 6, k = 5, λ = 1/10` (`Δ⁻ ≤ 6 ⇒ 19 q₂ ≤ 10 n`). -/
private lemma FLocal_d6_k5 :
    ∀ w i o : ℕ, 2 ≤ w → i + w + 2 ≤ 6 → 0 ≤ FLocal 6 5 (1 / 10 : ℝ) w i o := by
  intro w i o hw2 hcap
  have hw_le : w ≤ 4 := by omega
  interval_cases w
  · have hi_le : i ≤ 2 := by omega
    interval_cases i
    · exact FLocal_nonneg_of_threshold (o₀ := 0) (by norm_num [aPrice]) (by intro o' h; omega)
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 1) (by norm_num [aPrice])
        (by intro o' h; interval_cases o'; norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 1) (by norm_num [aPrice])
        (by intro o' h; interval_cases o'; norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
  · have hi_le : i ≤ 1 := by omega
    interval_cases i
    · exact FLocal_nonneg_of_threshold (o₀ := 0) (by norm_num [aPrice]) (by intro o' h; omega)
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 1) (by norm_num [aPrice])
        (by intro o' h; interval_cases o'; norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
  · have hi0 : i = 0 := by omega
    subst hi0
    exact FLocal_nonneg_of_threshold (o₀ := 0) (by norm_num [aPrice]) (by intro o' h; omega)
      (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o

/-- Exact numerical table for `d = 7, k = 6, λ = 2/9` (`Δ⁻ ≤ 7 ⇒ 16 q₂ ≤ 9 n`). -/
private lemma FLocal_d7_k6 :
    ∀ w i o : ℕ, 2 ≤ w → i + w + 2 ≤ 7 → 0 ≤ FLocal 7 6 (2 / 9 : ℝ) w i o := by
  intro w i o hw2 hcap
  have hw_le : w ≤ 5 := by omega
  interval_cases w
  · have hi_le : i ≤ 3 := by omega
    interval_cases i
    · exact FLocal_nonneg_of_threshold (o₀ := 0) (by norm_num [aPrice]) (by intro o' h; omega)
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 1) (by norm_num [aPrice])
        (by intro o' h; interval_cases o'; norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 2) (by norm_num [aPrice])
        (by intro o' h; interval_cases o' <;> norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 2) (by norm_num [aPrice])
        (by intro o' h; interval_cases o' <;> norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
  · have hi_le : i ≤ 2 := by omega
    interval_cases i
    · exact FLocal_nonneg_of_threshold (o₀ := 0) (by norm_num [aPrice]) (by intro o' h; omega)
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 1) (by norm_num [aPrice])
        (by intro o' h; interval_cases o'; norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 2) (by norm_num [aPrice])
        (by intro o' h; interval_cases o' <;> norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
  · have hi_le : i ≤ 1 := by omega
    interval_cases i
    · exact FLocal_nonneg_of_threshold (o₀ := 0) (by norm_num [aPrice]) (by intro o' h; omega)
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 2) (by norm_num [aPrice])
        (by intro o' h; interval_cases o' <;> norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
  · have hi0 : i = 0 := by omega
    subst hi0
    exact FLocal_nonneg_of_threshold (o₀ := 0) (by norm_num [aPrice]) (by intro o' h; omega)
      (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o

/-- Exact numerical table for `d = 6, k = 6, λ = 1/9` (`Δ⁻_asym ≤ 6 ⇒ 17 q₂ ≤ 9 n`). -/
private lemma FLocal_d6_k6 :
    ∀ w i o : ℕ, 2 ≤ w → i + w + 2 ≤ 6 → 0 ≤ FLocal 6 6 (1 / 9 : ℝ) w i o := by
  intro w i o hw2 hcap
  have hw_le : w ≤ 4 := by omega
  interval_cases w
  · have hi_le : i ≤ 2 := by omega
    interval_cases i
    · exact FLocal_nonneg_of_threshold (o₀ := 0) (by norm_num [aPrice]) (by intro o' h; omega)
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 1) (by norm_num [aPrice])
        (by intro o' h; interval_cases o'; norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 1) (by norm_num [aPrice])
        (by intro o' h; interval_cases o'; norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
  · have hi_le : i ≤ 1 := by omega
    interval_cases i
    · exact FLocal_nonneg_of_threshold (o₀ := 0) (by norm_num [aPrice]) (by intro o' h; omega)
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 1) (by norm_num [aPrice])
        (by intro o' h; interval_cases o'; norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
  · have hi0 : i = 0 := by omega
    subst hi0
    exact FLocal_nonneg_of_threshold (o₀ := 0) (by norm_num [aPrice]) (by intro o' h; omega)
      (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o

/-- Exact numerical table for `d = 7, k = 7, λ = 8/35` (`Δ⁻_asym ≤ 7 ⇒ 62 q₂ ≤ 35 n`). -/
private lemma FLocal_d7_k7 :
    ∀ w i o : ℕ, 2 ≤ w → i + w + 2 ≤ 7 → 0 ≤ FLocal 7 7 (8 / 35 : ℝ) w i o := by
  intro w i o hw2 hcap
  have hw_le : w ≤ 5 := by omega
  interval_cases w
  · have hi_le : i ≤ 3 := by omega
    interval_cases i
    · exact FLocal_nonneg_of_threshold (o₀ := 0) (by norm_num [aPrice]) (by intro o' h; omega)
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 1) (by norm_num [aPrice])
        (by intro o' h; interval_cases o'; norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 2) (by norm_num [aPrice])
        (by intro o' h; interval_cases o' <;> norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 2) (by norm_num [aPrice])
        (by intro o' h; interval_cases o' <;> norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
  · have hi_le : i ≤ 2 := by omega
    interval_cases i
    · exact FLocal_nonneg_of_threshold (o₀ := 0) (by norm_num [aPrice]) (by intro o' h; omega)
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 1) (by norm_num [aPrice])
        (by intro o' h; interval_cases o'; norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 2) (by norm_num [aPrice])
        (by intro o' h; interval_cases o' <;> norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
  · have hi_le : i ≤ 1 := by omega
    interval_cases i
    · exact FLocal_nonneg_of_threshold (o₀ := 0) (by norm_num [aPrice]) (by intro o' h; omega)
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
    · exact FLocal_nonneg_of_threshold (o₀ := 2) (by norm_num [aPrice])
        (by intro o' h; interval_cases o' <;> norm_num [FLocal, aPrice, tPrice, pOrd])
        (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o
  · have hi0 : i = 0 := by omega
    subst hi0
    exact FLocal_nonneg_of_threshold (o₀ := 0) (by norm_num [aPrice]) (by intro o' h; omega)
      (by norm_num [FLocal, aPrice, tPrice, pOrd]) (by norm_num [aPrice, pOrd]) o

/-- **Headline Theorem 2(a) (`HoleRotation.Digraph` form):**
Every finite loopless sink-free digraph with `Δ⁻(D) ≤ 6` (arbitrary digons, unbounded out-degrees,
zero forbidden cycles) has a 2-QK `Q` with `19 * Q.card ≤ 10 * Fintype.card V`. -/
theorem deltaIn_le_six_q2_le_ten_nineteenths_hr (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 6) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 19 * Q.card ≤ 10 * Fintype.card V := by
  obtain ⟨d⟩ := exists_minQKDecomp D hsf
  have hbound := weighted_dag_q2_master d (d_cap := 6) (k := 5) (lam := (1 / 10 : ℝ))
    (by omega) (by omega) (by norm_num)
    (fun v hv => by
      have h1 := d.asym_inDegOn_F_bound v hv
      have h2 : D.asym.inDeg v ≤ D.inDeg v :=
        Finset.card_le_card fun u hu => D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.asym.mem_inNbrsOn.mp hu).2.1⟩
      have h6 := hΔ v
      omega)
    (fun R₀ hR₀ => by have := d.total_deg_pricing (d_max := 6) (by omega) hΔ hR₀; omega)
    (by norm_num [aPrice]) FLocal_d6_k5
  have hr : ((19 * d.Q.card : ℕ) : ℝ) ≤ ((10 * Fintype.card V : ℕ) : ℝ) := by push_cast; linarith
  exact ⟨d.Q, d.hQ, by exact_mod_cast hr⟩

/-- **Headline Theorem 2(a) (`Coverage.Digraph` / `q₂` form):**
`Δ⁻(D) ≤ 6 ⇒ 19 * q₂(D) ≤ 10 * Fintype.card V` (unconditional, arbitrary digons). -/
theorem deltaIn_le_six_q2_le_ten_nineteenths [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) (hΔ : ∀ v : V, (D.inN {v}).card ≤ 6) :
    19 * D.q2 ≤ 10 * Fintype.card V := by
  have hΔ_hr : ∀ v : V, (covToHR D).inDeg v ≤ 6 := fun v => by rw [covToHR_inDeg_eq]; exact hΔ v
  obtain ⟨Q, hQ, hcard⟩ := deltaIn_le_six_q2_le_ten_nineteenths_hr (covToHR D) hsf hΔ_hr
  have hq2_le : D.q2 ≤ Q.card := D.q2_le_of_isQuasiKernel ((covToHR_isQuasiKernel_iff D Q).mp hQ)
  omega

/-- **Headline Theorem 2(b) (`HoleRotation.Digraph` form):**
Every finite loopless sink-free digraph with `Δ⁻(D) ≤ 7` has a 2-QK `Q` with
`16 * Q.card ≤ 9 * Fintype.card V`. -/
theorem deltaIn_le_seven_q2_le_nine_sixteenths_hr (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔ : ∀ v : V, D.inDeg v ≤ 7) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 16 * Q.card ≤ 9 * Fintype.card V := by
  obtain ⟨d⟩ := exists_minQKDecomp D hsf
  have hbound := weighted_dag_q2_master d (d_cap := 7) (k := 6) (lam := (2 / 9 : ℝ))
    (by omega) (by omega) (by norm_num)
    (fun v hv => by
      have h1 := d.asym_inDegOn_F_bound v hv
      have h2 : D.asym.inDeg v ≤ D.inDeg v :=
        Finset.card_le_card fun u hu => D.mem_inNbrsOn.mpr ⟨Finset.mem_univ u, (D.asym.mem_inNbrsOn.mp hu).2.1⟩
      have h7 := hΔ v
      omega)
    (fun R₀ hR₀ => by have := d.total_deg_pricing (d_max := 7) (by omega) hΔ hR₀; omega)
    (by norm_num [aPrice]) FLocal_d7_k6
  have hr : ((16 * d.Q.card : ℕ) : ℝ) ≤ ((9 * Fintype.card V : ℕ) : ℝ) := by push_cast; linarith
  exact ⟨d.Q, d.hQ, by exact_mod_cast hr⟩

/-- **Headline Theorem 2(b) (`Coverage.Digraph` / `q₂` form):**
`Δ⁻(D) ≤ 7 ⇒ 16 * q₂(D) ≤ 9 * Fintype.card V` (unconditional, arbitrary digons). -/
theorem deltaIn_le_seven_q2_le_nine_sixteenths [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) (hΔ : ∀ v : V, (D.inN {v}).card ≤ 7) :
    16 * D.q2 ≤ 9 * Fintype.card V := by
  have hΔ_hr : ∀ v : V, (covToHR D).inDeg v ≤ 7 := fun v => by rw [covToHR_inDeg_eq]; exact hΔ v
  obtain ⟨Q, hQ, hcard⟩ := deltaIn_le_seven_q2_le_nine_sixteenths_hr (covToHR D) hsf hΔ_hr
  have hq2_le : D.q2 ≤ Q.card := D.q2_le_of_isQuasiKernel ((covToHR_isQuasiKernel_iff D Q).mp hQ)
  omega

/-- **Headline Theorem 2(c) (`HoleRotation.Digraph` form — NO total indegree cap!):**
Every finite loopless sink-free digraph with `Δ⁻_asym(D) ≤ 6` has a 2-QK `Q` with
`17 * Q.card ≤ 9 * Fintype.card V`. -/
theorem asymInDeg_le_six_q2_le_nine_seventeenths_hr (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔa : ∀ v : V, D.asym.inDeg v ≤ 6) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 17 * Q.card ≤ 9 * Fintype.card V := by
  obtain ⟨d⟩ := exists_minQKDecomp D hsf
  have hbound := weighted_dag_q2_master d (d_cap := 6) (k := 6) (lam := (1 / 9 : ℝ))
    (by omega) (by omega) (by norm_num)
    (fun v hv => by have h1 := d.asym_inDegOn_F_bound v hv; have h6 := hΔa v; omega)
    (fun R₀ hR₀ => by have := d.asym_pricing (k := 6) (by omega) (fun a _ => hΔa a) hR₀; omega)
    (by norm_num [aPrice]) FLocal_d6_k6
  have hr : ((17 * d.Q.card : ℕ) : ℝ) ≤ ((9 * Fintype.card V : ℕ) : ℝ) := by push_cast; linarith
  exact ⟨d.Q, d.hQ, by exact_mod_cast hr⟩

/-- **Headline Theorem 2(c) (`Coverage.Digraph` / `q₂` form — NO total indegree cap!):**
`Δ⁻_asym(D) ≤ 6 ⇒ 17 * q₂(D) ≤ 9 * Fintype.card V` (unconditional, arbitrary digons). -/
theorem asymInDeg_le_six_q2_le_nine_seventeenths [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) (hΔa : ∀ v : V, ((asymCov D).inN {v}).card ≤ 6) :
    17 * D.q2 ≤ 9 * Fintype.card V := by
  have hΔa_hr : ∀ v : V, (covToHR D).asym.inDeg v ≤ 6 := fun v => by
    rw [← covToHR_asym_eq, covToHR_inDeg_eq]; exact hΔa v
  obtain ⟨Q, hQ, hcard⟩ := asymInDeg_le_six_q2_le_nine_seventeenths_hr (covToHR D) hsf hΔa_hr
  have hq2_le : D.q2 ≤ Q.card := D.q2_le_of_isQuasiKernel ((covToHR_isQuasiKernel_iff D Q).mp hQ)
  omega

/-- **Headline Theorem 2(d) (`HoleRotation.Digraph` form — NO total indegree cap!):**
Every finite loopless sink-free digraph with `Δ⁻_asym(D) ≤ 7` has a 2-QK `Q` with
`62 * Q.card ≤ 35 * Fintype.card V`. -/
theorem asymInDeg_le_seven_q2_le_35_62_hr (D : HoleRotation.Digraph V)
    (hsf : D.IsSinkFree) (hΔa : ∀ v : V, D.asym.inDeg v ≤ 7) :
    ∃ Q : Finset V, D.IsQuasiKernel 2 Q ∧ 62 * Q.card ≤ 35 * Fintype.card V := by
  obtain ⟨d⟩ := exists_minQKDecomp D hsf
  have hbound := weighted_dag_q2_master d (d_cap := 7) (k := 7) (lam := (8 / 35 : ℝ))
    (by omega) (by omega) (by norm_num)
    (fun v hv => by have h1 := d.asym_inDegOn_F_bound v hv; have h7 := hΔa v; omega)
    (fun R₀ hR₀ => by have := d.asym_pricing (k := 7) (by omega) (fun a _ => hΔa a) hR₀; omega)
    (by norm_num [aPrice]) FLocal_d7_k7
  have hr : ((62 * d.Q.card : ℕ) : ℝ) ≤ ((35 * Fintype.card V : ℕ) : ℝ) := by push_cast; linarith
  exact ⟨d.Q, d.hQ, by exact_mod_cast hr⟩

/-- **Headline Theorem 2(d) (`Coverage.Digraph` / `q₂` form — NO total indegree cap!):**
`Δ⁻_asym(D) ≤ 7 ⇒ 62 * q₂(D) ≤ 35 * Fintype.card V` (unconditional, arbitrary digons). -/
theorem asymInDeg_le_seven_q2_le_35_62 [DecidableEq V] (D : Coverage.Digraph V)
    (hsf : D.SinkFree) (hΔa : ∀ v : V, ((asymCov D).inN {v}).card ≤ 7) :
    62 * D.q2 ≤ 35 * Fintype.card V := by
  have hΔa_hr : ∀ v : V, (covToHR D).asym.inDeg v ≤ 7 := fun v => by
    rw [← covToHR_asym_eq, covToHR_inDeg_eq]; exact hΔa v
  obtain ⟨Q, hQ, hcard⟩ := asymInDeg_le_seven_q2_le_35_62_hr (covToHR D) hsf hΔa_hr
  have hq2_le : D.q2 ≤ Q.card := D.q2_le_of_isQuasiKernel ((covToHR_isQuasiKernel_iff D Q).mp hQ)
  omega

end Section3

/-! ## Section 4: Exact 51-Vertex Single-Step Obstruction Witness (§7.1) -/

section Section4

/-- Explicit 51-vertex single-step obstruction adjacency (`digon = false` is oriented;
`digon = true` replaces `33 → 34` by `30 → 34`, creating the digon `30 ↔ 34`).
Vertex blocks:
- `0..5`: two disjoint directed weight-4 triangles `{0,1,2}` and `{3,4,5}` (`T`),
- `6..29`: `24` private `X` vertices (`4` per target in `T`),
- `30, 31`: `P = {p, p₀}`,
- `32, 33, 34, 35`: `A = {a₀, a₁, a₂, c₀}`,
- `36..50`: `15` private `Z` vertices (`5` per disabled vertex `a₀, a₁, a₂`). -/
def obs51Adj (digon : Bool) (u v : Fin 51) : Bool :=
  let a := u.val
  let b := v.val
  (a < 3 && b == (a + 1) % 3) ||
  (3 ≤ a && a < 6 && b == 3 + (a - 3 + 1) % 3) ||
  (6 ≤ a && a < 30 && b == (a - 6) / 4) ||
  (a == 30 && b < 6) ||
  (a < 6 && b == 35) ||
  (a == 35 && b == 31) ||
  (32 ≤ a && a < 35 && b == 30) ||
  (a == 31 && b == 32) ||
  (a == 32 && b == 33) ||
  (if digon then (a == 30 && b == 34) else (a == 33 && b == 34)) ||
  (36 ≤ a && b == 32 + (a - 36) / 5)

/-- Explicit 51-vertex obstruction as a `HoleRotation.Digraph (Fin 51)`. -/
def obs51HR (digon : Bool) : HoleRotation.Digraph (Fin 51) where
  adj u v := obs51Adj digon u v = true
  loopless v h := by
    have hv := v.isLt
    cases digon <;>
      simp only [obs51Adj, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        Bool.false_eq_true, ite_false, ite_true] at h <;> omega

/-- Explicit 51-vertex obstruction as a `Coverage.Digraph (Fin 51)`. -/
def obs51Cov (digon : Bool) : Coverage.Digraph (Fin 51) := hrToCov (obs51HR digon)

/-- Reference sets of the 51-vertex obstruction. -/
def obs51T : Finset (Fin 51) := Finset.univ.filter (fun v => v.val < 6)
def obs51X : Finset (Fin 51) := Finset.univ.filter (fun v => 6 ≤ v.val ∧ v.val < 30)
def obs51P : Finset (Fin 51) := {⟨30, by omega⟩, ⟨31, by omega⟩}
def obs51Qref : Finset (Fin 51) := Finset.univ.filter (fun v => 6 ≤ v.val ∧ v.val < 32)
def obs51A : Finset (Fin 51) := Finset.univ.filter (fun v => 32 ≤ v.val ∧ v.val < 36)
def obs51Z : Finset (Fin 51) := Finset.univ.filter (fun v => 36 ≤ v.val)
def obs51F : Finset (Fin 51) := obs51T ∪ obs51Z
def obs51Qopt : Finset (Fin 51) := {⟨30, by omega⟩, ⟨35, by omega⟩}
def obs51Ball1 : Finset (Fin 51) := {⟨6, by omega⟩, ⟨0, by omega⟩, ⟨1, by omega⟩, ⟨35, by omega⟩}
def obs51Ball2 : Finset (Fin 51) := {⟨36, by omega⟩, ⟨32, by omega⟩, ⟨30, by omega⟩, ⟨33, by omega⟩}

/-- Exit assignment on `obs51X` sending `x ∈ 6..29` to `(x - 6) / 4 ∈ 0..5`. -/
def obs51Ex (x : Fin 51) : Fin 51 :=
  if h : 6 ≤ x.val ∧ x.val < 30 then ⟨(x.val - 6) / 4, by omega⟩ else x

/-- Weight function `w(v) = |{x ∈ X : ex x = v}|` on the 51-vertex obstruction. -/
def obs51W (v : Fin 51) : ℕ := (obs51X.filter (fun x => obs51Ex x = v)).card

/-- Polymorphic membership helper for `inNbrsSet` (avoids `Decidable` instance mismatch on `Fin n`). -/
private lemma mem_inNbrsSet_iff {W : Type*} [Fintype W] (D : HoleRotation.Digraph W)
    {S : Finset W} {u : W} : u ∈ D.inNbrsSet S ↔ ∃ x ∈ S, D.adj u x := by
  simp [HoleRotation.Digraph.inNbrsSet, HoleRotation.Digraph.inNbrsOnSet]

/-- Polymorphic membership helper for `inNbrsOnSet` (avoids `Decidable` instance mismatch on `Fin n`). -/
private lemma mem_inNbrsOnSet_iff {W : Type*} (D : HoleRotation.Digraph W)
    {F S : Finset W} {u : W} : u ∈ D.inNbrsOnSet F S ↔ u ∈ F ∧ ∃ x ∈ S, D.adj u x := by
  simp [HoleRotation.Digraph.inNbrsOnSet]

/-- Polymorphic 2-step absorption characterization inside `F`. -/
private lemma mem_iterClosedInOn_two_iff {W : Type*} (D : HoleRotation.Digraph W)
    {F R₀ : Finset W} (hRF : R₀ ⊆ F) {v : W} :
    v ∈ D.iterClosedInOn F 2 R₀ ↔
      v ∈ F ∧ (v ∈ R₀ ∨ (∃ r ∈ R₀, D.adj v r) ∨
        ∃ w ∈ F, D.adj v w ∧ ∃ r ∈ R₀, D.adj w r) := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, HoleRotation.Digraph.iterClosedInOn, D.mem_closedInOn,
    HoleRotation.Digraph.iterClosedInOn, HoleRotation.Digraph.iterClosedInOn,
    Finset.inter_eq_right.mpr hRF]
  simp only [D.mem_closedInOn]
  constructor
  · rintro ⟨hvF, ⟨_, hvR | hex⟩ | ⟨w, ⟨hwF, hwR | hex⟩, hvw⟩⟩
    · exact ⟨hvF, Or.inl hvR⟩
    · exact ⟨hvF, Or.inr (Or.inl hex)⟩
    · exact ⟨hvF, Or.inr (Or.inl ⟨w, hwR, hvw⟩)⟩
    · exact ⟨hvF, Or.inr (Or.inr ⟨w, hwF, hvw, hex⟩)⟩
  · rintro ⟨hvF, hvR | hex | ⟨w, hwF, hvw, hex⟩⟩
    · exact ⟨hvF, Or.inl ⟨hvF, Or.inl hvR⟩⟩
    · exact ⟨hvF, Or.inl ⟨hvF, Or.inr hex⟩⟩
    · exact ⟨hvF, Or.inr ⟨w, ⟨hwF, Or.inr hex⟩, hvw⟩⟩

private lemma obs51_adj_iff (digon : Bool) (u v : Fin 51) :
    (obs51HR digon).adj u v ↔
      (u.val < 3 ∧ v.val = (u.val + 1) % 3) ∨
      (3 ≤ u.val ∧ u.val < 6 ∧ v.val = 3 + (u.val - 3 + 1) % 3) ∨
      (6 ≤ u.val ∧ u.val < 30 ∧ v.val = (u.val - 6) / 4) ∨
      (u.val = 30 ∧ v.val < 6) ∨
      (u.val < 6 ∧ v.val = 35) ∨
      (u.val = 35 ∧ v.val = 31) ∨
      (32 ≤ u.val ∧ u.val < 35 ∧ v.val = 30) ∨
      (u.val = 31 ∧ v.val = 32) ∨
      (u.val = 32 ∧ v.val = 33) ∨
      (if digon then (u.val = 30 ∧ v.val = 34) else (u.val = 33 ∧ v.val = 34)) ∨
      (36 ≤ u.val ∧ v.val = 32 + (u.val - 36) / 5) := by
  cases digon
  · simp only [obs51HR, obs51Adj, Bool.false_eq_true, ite_false, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, or_assoc, and_assoc]
  · simp only [obs51HR, obs51Adj, ite_true, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, or_assoc, and_assoc]

private lemma obs51_oriented : (obs51HR false).IsOriented := by
  intro u v huv hvu
  rw [obs51_adj_iff] at huv hvu
  have hu := u.isLt; have hv := v.isLt
  simp only [Bool.false_eq_true, ite_false] at huv hvu
  omega

private lemma obs51_digon_witness :
    (obs51HR true).adj ⟨30, by omega⟩ ⟨34, by omega⟩ ∧
    (obs51HR true).adj ⟨34, by omega⟩ ⟨30, by omega⟩ := by
  constructor <;> simp [obs51HR, obs51Adj]

private lemma obs51_sinkFree (digon : Bool) : (obs51HR digon).IsSinkFree := by
  intro v
  have hv := v.isLt
  by_cases h1 : v.val < 6
  · exact ⟨⟨35, by omega⟩, (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩)))))⟩
  · by_cases h2 : v.val < 30
    · exact ⟨⟨(v.val - 6) / 4, by omega⟩,
        (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inl ⟨by omega, h2, rfl⟩)))⟩
    · by_cases h3 : v.val = 30
      · exact ⟨⟨0, by omega⟩,
          (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h3, by simp⟩))))⟩
      · by_cases h4 : v.val = 31
        · exact ⟨⟨32, by omega⟩,
            (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩))))))))⟩
        · by_cases h5 : v.val < 35
          · exact ⟨⟨30, by omega⟩,
              (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, h5, rfl⟩)))))))⟩
          · by_cases h6 : v.val = 35
            · exact ⟨⟨31, by omega⟩,
                (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, rfl⟩))))))⟩
            · exact ⟨⟨32 + (v.val - 36) / 5, by omega⟩,
                (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))))))))))⟩

private lemma obs51_inDeg_le_six (digon : Bool) (v : Fin 51) : (obs51HR digon).inDeg v ≤ 6 := by
  have hv := v.isLt
  change ((obs51HR digon).inNbrs v).card ≤ 6
  have hcard6 : ∀ (a b c d e f : Fin 51), ({a, b, c, d, e, f} : Finset (Fin 51)).card ≤ 6 := fun a b c d e f => by
    have h1 := Finset.card_insert_le a {b, c, d, e, f}
    have h2 := Finset.card_insert_le b {c, d, e, f}
    have h3 := Finset.card_insert_le c {d, e, f}
    have h4 := Finset.card_insert_le d {e, f}
    have h5 := Finset.card_insert_le e {f}
    simp only [Finset.card_singleton] at h5; omega
  have hcard3 : ∀ (a b c : Fin 51), ({a, b, c} : Finset (Fin 51)).card ≤ 6 := fun a b c => by
    have h1 := Finset.card_insert_le a {b, c}
    have h2 := Finset.card_insert_le b {c}
    simp only [Finset.card_singleton] at h2; omega
  by_cases h1 : v.val < 3
  · refine (Finset.card_le_card (t := ({⟨(v.val + 2) % 3, by omega⟩, ⟨6 + 4 * v.val, by omega⟩,
      ⟨6 + 4 * v.val + 1, by omega⟩, ⟨6 + 4 * v.val + 2, by omega⟩,
      ⟨6 + 4 * v.val + 3, by omega⟩, ⟨30, by omega⟩} : Finset (Fin 51))) ?_).trans (hcard6 _ _ _ _ _ _)
    intro u hu; have hadj := ((obs51_adj_iff digon u v).mp ((obs51HR digon).mem_inNbrsOn.mp hu).2)
    have huLt := u.isLt
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hadj <;> omega
  · by_cases h2 : v.val < 6
    · refine (Finset.card_le_card (t := ({⟨3 + (v.val - 3 + 2) % 3, by omega⟩, ⟨6 + 4 * v.val, by omega⟩,
        ⟨6 + 4 * v.val + 1, by omega⟩, ⟨6 + 4 * v.val + 2, by omega⟩,
        ⟨6 + 4 * v.val + 3, by omega⟩, ⟨30, by omega⟩} : Finset (Fin 51))) ?_).trans (hcard6 _ _ _ _ _ _)
      intro u hu; have hadj := ((obs51_adj_iff digon u v).mp ((obs51HR digon).mem_inNbrsOn.mp hu).2)
      have huLt := u.isLt
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hadj <;> omega
    · by_cases h3 : v.val < 30
      · have hemp : (obs51HR digon).inNbrs v = ∅ := by
          ext u; simp only [Finset.notMem_empty, iff_false]
          intro hu; have hadj := ((obs51_adj_iff digon u v).mp ((obs51HR digon).mem_inNbrsOn.mp hu).2)
          have huLt := u.isLt
          cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hadj <;> omega
        rw [hemp]; simp
      · by_cases h4 : v.val = 30
        · refine (Finset.card_le_card (t := ({⟨32, by omega⟩, ⟨33, by omega⟩, ⟨34, by omega⟩} : Finset (Fin 51))) ?_).trans (hcard3 _ _ _)
          intro u hu; have hadj := ((obs51_adj_iff digon u v).mp ((obs51HR digon).mem_inNbrsOn.mp hu).2)
          have huLt := u.isLt
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hadj <;> omega
        · by_cases h5 : v.val = 31
          · refine (Finset.card_le_card (t := ({⟨35, by decide⟩} : Finset (Fin 51))) ?_).trans (by simp)
            intro u hu; have hadj := ((obs51_adj_iff digon u v).mp ((obs51HR digon).mem_inNbrsOn.mp hu).2)
            have huLt := u.isLt
            simp only [Finset.mem_singleton, Fin.ext_iff]
            cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hadj <;> omega
          · by_cases h6 : v.val = 32
            · refine (Finset.card_le_card (t := ({⟨31, by omega⟩, ⟨36, by omega⟩, ⟨37, by omega⟩,
                ⟨38, by omega⟩, ⟨39, by omega⟩, ⟨40, by omega⟩} : Finset (Fin 51))) ?_).trans (hcard6 _ _ _ _ _ _)
              intro u hu; have hadj := ((obs51_adj_iff digon u v).mp ((obs51HR digon).mem_inNbrsOn.mp hu).2)
              have huLt := u.isLt
              simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
              cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hadj <;> omega
            · by_cases h7 : v.val = 33
              · refine (Finset.card_le_card (t := ({⟨32, by omega⟩, ⟨41, by omega⟩, ⟨42, by omega⟩,
                  ⟨43, by omega⟩, ⟨44, by omega⟩, ⟨45, by omega⟩} : Finset (Fin 51))) ?_).trans (hcard6 _ _ _ _ _ _)
                intro u hu; have hadj := ((obs51_adj_iff digon u v).mp ((obs51HR digon).mem_inNbrsOn.mp hu).2)
                have huLt := u.isLt
                simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
                cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hadj <;> omega
              · by_cases h8 : v.val = 34
                · refine (Finset.card_le_card (t := ({if digon then ⟨30, by omega⟩ else ⟨33, by omega⟩,
                    ⟨46, by omega⟩, ⟨47, by omega⟩, ⟨48, by omega⟩, ⟨49, by omega⟩, ⟨50, by omega⟩} : Finset (Fin 51))) ?_).trans (hcard6 _ _ _ _ _ _)
                  intro u hu; have hadj := ((obs51_adj_iff digon u v).mp ((obs51HR digon).mem_inNbrsOn.mp hu).2)
                  have huLt := u.isLt
                  cases digon <;> simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
                    Bool.false_eq_true, ite_false, ite_true] at hadj ⊢ <;> omega
                · by_cases h9 : v.val = 35
                  · refine (Finset.card_le_card (t := ({⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩,
                      ⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩} : Finset (Fin 51))) ?_).trans (hcard6 _ _ _ _ _ _)
                    intro u hu; have hadj := ((obs51_adj_iff digon u v).mp ((obs51HR digon).mem_inNbrsOn.mp hu).2)
                    have huLt := u.isLt
                    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
                    cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hadj <;> omega
                  · have hemp : (obs51HR digon).inNbrs v = ∅ := by
                      ext u; simp only [Finset.notMem_empty, iff_false]
                      intro hu; have hadj := ((obs51_adj_iff digon u v).mp ((obs51HR digon).mem_inNbrsOn.mp hu).2)
                      have huLt := u.isLt
                      cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hadj <;> omega
                    rw [hemp]; simp

private lemma obs51_cards :
    obs51T.card = 6 ∧ obs51X.card = 24 ∧ obs51P.card = 2 ∧
    obs51Qref.card = 26 ∧ obs51A.card = 4 ∧ obs51Z.card = 15 ∧ obs51Qopt.card = 2 := by
  decide

private lemma obs51_W_eq_four : ∀ v ∈ obs51T, obs51W v = 4 := by
  intro v hv
  have hv6 : v.val < 6 := by simpa [obs51T] using hv
  have hcases : v = ⟨0, by decide⟩ ∨ v = ⟨1, by decide⟩ ∨ v = ⟨2, by decide⟩ ∨
      v = ⟨3, by decide⟩ ∨ v = ⟨4, by decide⟩ ∨ v = ⟨5, by decide⟩ := by
    simp only [Fin.ext_iff]; omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma obs51_Qref_inNbrs (digon : Bool) :
    (obs51HR digon).inNbrsSet obs51Qref = obs51A ∧
    (obs51HR digon).inNbrsSet obs51P = obs51A ∧
    Finset.univ \ (obs51HR digon).closedIn obs51Qref = obs51F := by
  have hQ_in : (obs51HR digon).inNbrsSet obs51Qref = obs51A := by
    ext u
    rw [mem_inNbrsSet_iff]
    simp only [obs51Qref, obs51A, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, huq⟩
      rw [obs51_adj_iff] at huq
      have huLt := u.isLt
      cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at huq <;> omega
    · rintro ⟨hu1, hu2⟩
      by_cases h35 : u.val = 35
      · exact ⟨⟨31, by omega⟩, ⟨by simp, by simp⟩,
          (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h35, rfl⟩))))))⟩
      · exact ⟨⟨30, by omega⟩, ⟨by simp, by simp⟩,
          (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu1, by omega, rfl⟩)))))))⟩
  have hP_in : (obs51HR digon).inNbrsSet obs51P = obs51A := by
    ext u
    rw [mem_inNbrsSet_iff]
    simp only [obs51P, obs51A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨q, rfl | rfl, huq⟩ <;>
      · rw [obs51_adj_iff] at huq; have huLt := u.isLt
        cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at huq <;> omega
    · rintro ⟨hu1, hu2⟩
      by_cases h35 : u.val = 35
      · exact ⟨⟨31, by omega⟩, Or.inr rfl,
          (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h35, rfl⟩))))))⟩
      · exact ⟨⟨30, by omega⟩, Or.inl rfl,
          (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hu1, by omega, rfl⟩)))))))⟩
  have hF_eq : Finset.univ \ (obs51HR digon).closedIn obs51Qref = obs51F := by
    ext v
    have hv_in : (∃ q ∈ obs51Qref, (obs51HR digon).adj v q) ↔ v ∈ obs51A := by
      rw [← mem_inNbrsSet_iff, hQ_in]
    simp only [obs51F, obs51T, obs51Z, Finset.mem_sdiff, Finset.mem_univ, true_and,
      HoleRotation.Digraph.mem_closedIn, Finset.mem_union, Finset.mem_filter, hv_in]
    simp only [obs51Qref, obs51A, Finset.mem_filter, Finset.mem_univ, true_and]
    have hvLt := v.isLt; omega
  exact ⟨hQ_in, hP_in, hF_eq⟩

private lemma obs51_Qref_isQK (digon : Bool) : (obs51HR digon).IsQuasiKernel 2 obs51Qref := by
  refine ⟨Finset.subset_univ _, ?_, fun v _ => ?_⟩
  · intro u hu v hv huv
    rcases (Finset.mem_filter.mp hu).2 with ⟨hu1, hu2⟩
    rcases (Finset.mem_filter.mp hv).2 with ⟨hv1, hv2⟩
    rw [obs51_adj_iff] at huv
    cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at huv <;> omega
  · change v ∈ (obs51HR digon).iterClosedIn 2 obs51Qref
    have hvLt := v.isLt
    by_cases hQ : 6 ≤ v.val ∧ v.val < 32
    · exact (obs51HR digon).iterClosedIn_mono_step (Nat.zero_le 2) obs51Qref
        (by rw [(obs51HR digon).iterClosedIn_zero]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hQ⟩)
    · by_cases hA : 32 ≤ v.val ∧ v.val < 36
      · have hvIn : v ∈ (obs51HR digon).inNbrsSet obs51Qref := by
          rw [(obs51_Qref_inNbrs digon).1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hA⟩
        rcases (mem_inNbrsSet_iff _).mp hvIn with ⟨q, hq, hvq⟩
        exact (obs51HR digon).iterClosedIn_mono_step (by omega : 1 ≤ 2) obs51Qref
          (by rw [(obs51HR digon).iterClosedIn_one, (obs51HR digon).mem_closedIn]; exact Or.inr ⟨q, hq, hvq⟩)
      · by_cases hT : v.val < 6
        · have ha1 : (⟨35, by omega⟩ : Fin 51) ∈ (obs51HR digon).iterClosedIn 1 obs51Qref := by
            rw [(obs51HR digon).iterClosedIn_one, (obs51HR digon).mem_closedIn]
            exact Or.inr ⟨⟨31, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp⟩,
              (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩
          rw [show (2 : ℕ) = 1 + 1 by rfl, (obs51HR digon).iterClosedIn_succ, (obs51HR digon).mem_closedIn]
          exact Or.inr ⟨⟨35, by omega⟩, ha1,
            (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hT, rfl⟩)))))⟩
        · let a : Fin 51 := ⟨32 + (v.val - 36) / 5, by omega⟩
          have ha1 : a ∈ (obs51HR digon).iterClosedIn 1 obs51Qref := by
            rw [(obs51HR digon).iterClosedIn_one, (obs51HR digon).mem_closedIn]
            exact Or.inr ⟨⟨30, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, by simp⟩,
              (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by dsimp [a]; omega, by dsimp [a]; omega, rfl⟩)))))))⟩
          rw [show (2 : ℕ) = 1 + 1 by rfl, (obs51HR digon).iterClosedIn_succ, (obs51HR digon).mem_closedIn]
          exact Or.inr ⟨a, ha1,
            (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))))))))))⟩

private lemma obs51_Qopt_isQK (digon : Bool) : (obs51HR digon).IsQuasiKernel 2 obs51Qopt := by
  refine ⟨Finset.subset_univ _, ?_, fun v _ => ?_⟩
  · intro u hu v hv huv
    rcases Finset.mem_insert.mp hu with rfl | hu1 <;> rcases Finset.mem_insert.mp hv with rfl | hv1
    · exact (obs51HR digon).loopless _ huv
    · rw [Finset.mem_singleton.mp hv1, obs51_adj_iff] at huv
      cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at huv <;> omega
    · rw [Finset.mem_singleton.mp hu1, obs51_adj_iff] at huv
      cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at huv <;> omega
    · rw [Finset.mem_singleton.mp hu1, Finset.mem_singleton.mp hv1] at huv
      exact (obs51HR digon).loopless _ huv
  · change v ∈ (obs51HR digon).iterClosedIn 2 obs51Qopt
    have hvLt := v.isLt
    have hT1 : ∀ t : Fin 51, t.val < 6 → t ∈ (obs51HR digon).iterClosedIn 1 obs51Qopt := fun t ht => by
      rw [(obs51HR digon).iterClosedIn_one, (obs51HR digon).mem_closedIn]
      exact Or.inr ⟨⟨35, by omega⟩, Finset.mem_insert_of_mem (Finset.mem_singleton_self _),
        (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ht, rfl⟩)))))⟩
    have hA1 : ∀ a : Fin 51, 32 ≤ a.val → a.val < 35 → a ∈ (obs51HR digon).iterClosedIn 1 obs51Qopt := fun a ha1 ha2 => by
      rw [(obs51HR digon).iterClosedIn_one, (obs51HR digon).mem_closedIn]
      exact Or.inr ⟨⟨30, by omega⟩, Finset.mem_insert_self _ _,
        (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨ha1, ha2, rfl⟩)))))))⟩
    by_cases h1 : v.val < 6
    · exact (obs51HR digon).iterClosedIn_mono_step (by omega : 1 ≤ 2) obs51Qopt (hT1 v h1)
    · by_cases h2 : v.val < 30
      · rw [show (2 : ℕ) = 1 + 1 by rfl, (obs51HR digon).iterClosedIn_succ, (obs51HR digon).mem_closedIn]
        exact Or.inr ⟨⟨(v.val - 6) / 4, by omega⟩, hT1 _ (by dsimp; omega),
          (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inl ⟨by omega, h2, rfl⟩)))⟩
      · by_cases h3 : v.val = 30
        · exact (obs51HR digon).iterClosedIn_mono_step (Nat.zero_le 2) obs51Qopt
            (by rw [(obs51HR digon).iterClosedIn_zero]
                have hv30 : v = ⟨30, by omega⟩ := Fin.ext h3
                rw [hv30]; exact Finset.mem_insert_self _ _)
        · by_cases h4 : v.val = 31
          · rw [show (2 : ℕ) = 1 + 1 by rfl, (obs51HR digon).iterClosedIn_succ, (obs51HR digon).mem_closedIn]
            exact Or.inr ⟨⟨32, by omega⟩, hA1 _ (by simp) (by simp),
              (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, rfl⟩))))))))⟩
          · by_cases h5 : v.val < 35
            · exact (obs51HR digon).iterClosedIn_mono_step (by omega : 1 ≤ 2) obs51Qopt (hA1 v (by omega) h5)
            · by_cases h6 : v.val = 35
              · exact (obs51HR digon).iterClosedIn_mono_step (Nat.zero_le 2) obs51Qopt
                  (by rw [(obs51HR digon).iterClosedIn_zero]
                      have hv35 : v = ⟨35, by omega⟩ := Fin.ext h6
                      rw [hv35]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              · rw [show (2 : ℕ) = 1 + 1 by rfl, (obs51HR digon).iterClosedIn_succ, (obs51HR digon).mem_closedIn]
                exact Or.inr ⟨⟨32 + (v.val - 36) / 5, by omega⟩, hA1 _ (by dsimp; omega) (by dsimp; omega),
                  (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩))))))))))⟩

private lemma obs51_q2_ge_two (digon : Bool) (Q : Finset (Fin 51))
    (hQ : (obs51HR digon).IsQuasiKernel 2 Q) :
    (Q ∩ obs51Ball1).Nonempty ∧ (Q ∩ obs51Ball2).Nonempty ∧ 2 ≤ Q.card := by
  have hhit1 : (Q ∩ obs51Ball1).Nonempty := by
    have h6 := hQ.2.2 (Finset.mem_univ (⟨6, by omega⟩ : Fin 51))
    change (⟨6, by omega⟩ : Fin 51) ∈ (obs51HR digon).iterClosedIn 2 Q at h6
    rw [show (2 : ℕ) = 1 + 1 by rfl, (obs51HR digon).iterClosedIn_succ, (obs51HR digon).iterClosedIn_one,
      (obs51HR digon).mem_closedIn] at h6
    rcases h6 with h1 | ⟨w, hw1, h6w⟩
    · rcases (obs51HR digon).mem_closedIn.mp h1 with hq | ⟨q, hqQ, h6q⟩
      · exact ⟨⟨6, by omega⟩, Finset.mem_inter.mpr ⟨hq, by simp [obs51Ball1]⟩⟩
      · rw [obs51_adj_iff] at h6q
        have hq0 : q = ⟨0, by omega⟩ := Fin.ext (by
          dsimp only; cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h6q <;> omega)
        exact ⟨q, Finset.mem_inter.mpr ⟨hqQ, by rw [hq0]; simp [obs51Ball1]⟩⟩
    · rw [obs51_adj_iff] at h6w
      have hw0 : w = ⟨0, by omega⟩ := Fin.ext (by
        dsimp only; cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h6w <;> omega)
      subst hw0
      rcases (obs51HR digon).mem_closedIn.mp hw1 with hq | ⟨q, hqQ, h0q⟩
      · exact ⟨⟨0, by omega⟩, Finset.mem_inter.mpr ⟨hq, by simp [obs51Ball1]⟩⟩
      · rw [obs51_adj_iff] at h0q
        have hq_cases : q = ⟨1, by omega⟩ ∨ q = ⟨35, by omega⟩ := by
          simp only [Fin.ext_iff]
          cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h0q <;> omega
        rcases hq_cases with rfl | rfl
        · exact ⟨⟨1, by omega⟩, Finset.mem_inter.mpr ⟨hqQ, by simp [obs51Ball1]⟩⟩
        · exact ⟨⟨35, by omega⟩, Finset.mem_inter.mpr ⟨hqQ, by simp [obs51Ball1]⟩⟩
  have hhit2 : (Q ∩ obs51Ball2).Nonempty := by
    have h36 := hQ.2.2 (Finset.mem_univ (⟨36, by omega⟩ : Fin 51))
    change (⟨36, by omega⟩ : Fin 51) ∈ (obs51HR digon).iterClosedIn 2 Q at h36
    rw [show (2 : ℕ) = 1 + 1 by rfl, (obs51HR digon).iterClosedIn_succ, (obs51HR digon).iterClosedIn_one,
      (obs51HR digon).mem_closedIn] at h36
    rcases h36 with h1 | ⟨w, hw1, h36w⟩
    · rcases (obs51HR digon).mem_closedIn.mp h1 with hq | ⟨q, hqQ, h36q⟩
      · exact ⟨⟨36, by omega⟩, Finset.mem_inter.mpr ⟨hq, by simp [obs51Ball2]⟩⟩
      · rw [obs51_adj_iff] at h36q
        have hq32 : q = ⟨32, by omega⟩ := Fin.ext (by
          dsimp only; cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h36q <;> omega)
        exact ⟨q, Finset.mem_inter.mpr ⟨hqQ, by rw [hq32]; simp [obs51Ball2]⟩⟩
    · rw [obs51_adj_iff] at h36w
      have hw32 : w = ⟨32, by omega⟩ := Fin.ext (by
        dsimp only; cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h36w <;> omega)
      subst hw32
      rcases (obs51HR digon).mem_closedIn.mp hw1 with hq | ⟨q, hqQ, h32q⟩
      · exact ⟨⟨32, by omega⟩, Finset.mem_inter.mpr ⟨hq, by simp [obs51Ball2]⟩⟩
      · rw [obs51_adj_iff] at h32q
        have hq_cases : q = ⟨30, by omega⟩ ∨ q = ⟨33, by omega⟩ := by
          simp only [Fin.ext_iff]
          cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h32q <;> omega
        rcases hq_cases with rfl | rfl
        · exact ⟨⟨30, by omega⟩, Finset.mem_inter.mpr ⟨hqQ, by simp [obs51Ball2]⟩⟩
        · exact ⟨⟨33, by omega⟩, Finset.mem_inter.mpr ⟨hqQ, by simp [obs51Ball2]⟩⟩
  have hdisj : Disjoint obs51Ball1 obs51Ball2 := by decide
  obtain ⟨q₁, hq₁⟩ := hhit1
  obtain ⟨q₂, hq₂⟩ := hhit2
  have hne : q₁ ≠ q₂ := fun h =>
    Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hq₁).2 (h ▸ (Finset.mem_inter.mp hq₂).2)
  have hsub : ({q₁, q₂} : Finset (Fin 51)) ⊆ Q :=
    Finset.insert_subset (Finset.mem_inter.mp hq₁).1 (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hq₂).1)
  have hcard : 2 ≤ Q.card := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
  exact ⟨⟨q₁, hq₁⟩, ⟨q₂, hq₂⟩, hcard⟩

private lemma obs51_local_trial_structure (digon : Bool) (R₀ : Finset (Fin 51))
    (hR₀ : (obs51HR digon).IsQuasiKernelOn obs51F 2 R₀) :
    ∃ r₀ r₁ : Fin 51, r₀.val < 3 ∧ 3 ≤ r₁.val ∧ r₁.val < 6 ∧
      obs51Z ⊆ R₀ ∧ R₀ = insert r₀ (insert r₁ obs51Z) := by
  let D := obs51HR digon
  rcases hR₀ with ⟨hR₀_F, hR₀_ind, hR₀_abs⟩
  -- Every `z ∈ obs51Z` has no out-neighbor in `obs51F`, hence `obs51Z ⊆ R₀`.
  have hZ_no_F : ∀ z ∈ obs51Z, ∀ u ∈ obs51F, ¬ D.adj z u := fun z hz u hu hzu => by
    have hz36 : 36 ≤ z.val := (Finset.mem_filter.mp hz).2
    have huF : u.val < 6 ∨ 36 ≤ u.val := by
      rcases Finset.mem_union.mp hu with hT | hZ
      · exact Or.inl (Finset.mem_filter.mp hT).2
      · exact Or.inr (Finset.mem_filter.mp hZ).2
    rw [obs51_adj_iff] at hzu
    have hzLt := z.isLt; have huLt := u.isLt
    cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hzu <;> omega
  have hZ_sub : obs51Z ⊆ R₀ := by
    intro z hz
    have hz2 := (mem_iterClosedInOn_two_iff D hR₀_F).mp (hR₀_abs (Finset.mem_union_right obs51T hz))
    rcases hz2.2 with hzR | ⟨r, hrR, hzr⟩ | ⟨w, hwF, hzw, _⟩
    · exact hzR
    · exact False.elim (hZ_no_F z hz r (hR₀_F hrR) hzr)
    · exact False.elim (hZ_no_F z hz w hwF hzw)
  -- Each 3-cycle `C₁ = {0,1,2}` and `C₂ = {3,4,5}` is out-closed in `obs51F`, so `R₀` picks exactly 1 vertex from each.
  let C₁ : Finset (Fin 51) := {⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩}
  let C₂ : Finset (Fin 51) := {⟨3, by omega⟩, ⟨4, by omega⟩, ⟨5, by omega⟩}
  have hC₁_out : ∀ u ∈ C₁, ∀ w ∈ obs51F, D.adj u w → w ∈ C₁ := fun u hu w hw huw => by
    simp only [C₁, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hu ⊢
    have hwF : w.val < 6 ∨ 36 ≤ w.val := by
      rcases Finset.mem_union.mp hw with hT | hZ
      · exact Or.inl (Finset.mem_filter.mp hT).2
      · exact Or.inr (Finset.mem_filter.mp hZ).2
    rw [obs51_adj_iff] at huw
    cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at huw <;> omega
  have hC₂_out : ∀ u ∈ C₂, ∀ w ∈ obs51F, D.adj u w → w ∈ C₂ := fun u hu w hw huw => by
    simp only [C₂, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hu ⊢
    have hwF : w.val < 6 ∨ 36 ≤ w.val := by
      rcases Finset.mem_union.mp hw with hT | hZ
      · exact Or.inl (Finset.mem_filter.mp hT).2
      · exact Or.inr (Finset.mem_filter.mp hZ).2
    rw [obs51_adj_iff] at huw
    cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at huw <;> omega
  have hex_r0 : ∃ r₀ ∈ C₁, R₀ ∩ C₁ = {r₀} := by
    have h0F : (⟨0, by omega⟩ : Fin 51) ∈ obs51F :=
      Finset.mem_union_left obs51Z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    have h02 := (mem_iterClosedInOn_two_iff D hR₀_F).mp (hR₀_abs h0F)
    have hne : (R₀ ∩ C₁).Nonempty := by
      rcases h02.2 with h0R | ⟨r, hrR, h0r⟩ | ⟨w, hwF, h0w, r, hrR, hwr⟩
      · exact ⟨⟨0, by omega⟩, Finset.mem_inter.mpr ⟨h0R, by simp [C₁]⟩⟩
      · exact ⟨r, Finset.mem_inter.mpr ⟨hrR, hC₁_out _ (by simp [C₁]) r (hR₀_F hrR) h0r⟩⟩
      · have hwC₁ : w ∈ C₁ := hC₁_out _ (by simp [C₁]) w hwF h0w
        exact ⟨r, Finset.mem_inter.mpr ⟨hrR, hC₁_out w hwC₁ r (hR₀_F hrR) hwr⟩⟩
    obtain ⟨r₀, hr₀⟩ := hne
    refine ⟨r₀, (Finset.mem_inter.mp hr₀).2, Finset.Subset.antisymm (fun x hx => ?_)
      (Finset.singleton_subset_iff.mpr hr₀)⟩
    rw [Finset.mem_singleton]
    by_contra hne'
    have hxC : x ∈ C₁ := (Finset.mem_inter.mp hx).2
    have hrC : r₀ ∈ C₁ := (Finset.mem_inter.mp hr₀).2
    have hxR : x ∈ R₀ := (Finset.mem_inter.mp hx).1
    have hrR : r₀ ∈ R₀ := (Finset.mem_inter.mp hr₀).1
    simp only [C₁, Finset.mem_insert, Finset.mem_singleton] at hxC hrC
    rcases hxC with rfl | rfl | rfl <;> rcases hrC with rfl | rfl | rfl
    · exact hne' rfl
    · exact hR₀_ind _ hxR _ hrR ((obs51_adj_iff digon _ _).mpr (Or.inl ⟨by simp, by simp⟩))
    · exact hR₀_ind _ hrR _ hxR ((obs51_adj_iff digon _ _).mpr (Or.inl ⟨by simp, by simp⟩))
    · exact hR₀_ind _ hrR _ hxR ((obs51_adj_iff digon _ _).mpr (Or.inl ⟨by simp, by simp⟩))
    · exact hne' rfl
    · exact hR₀_ind _ hxR _ hrR ((obs51_adj_iff digon _ _).mpr (Or.inl ⟨by simp, by simp⟩))
    · exact hR₀_ind _ hxR _ hrR ((obs51_adj_iff digon _ _).mpr (Or.inl ⟨by simp, by simp⟩))
    · exact hR₀_ind _ hrR _ hxR ((obs51_adj_iff digon _ _).mpr (Or.inl ⟨by simp, by simp⟩))
    · exact hne' rfl
  have hex_r1 : ∃ r₁ ∈ C₂, R₀ ∩ C₂ = {r₁} := by
    have h3F : (⟨3, by omega⟩ : Fin 51) ∈ obs51F :=
      Finset.mem_union_left obs51Z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
    have h32 := (mem_iterClosedInOn_two_iff D hR₀_F).mp (hR₀_abs h3F)
    have hne : (R₀ ∩ C₂).Nonempty := by
      rcases h32.2 with h3R | ⟨r, hrR, h3r⟩ | ⟨w, hwF, h3w, r, hrR, hwr⟩
      · exact ⟨⟨3, by omega⟩, Finset.mem_inter.mpr ⟨h3R, by simp [C₂]⟩⟩
      · exact ⟨r, Finset.mem_inter.mpr ⟨hrR, hC₂_out _ (by simp [C₂]) r (hR₀_F hrR) h3r⟩⟩
      · have hwC₂ : w ∈ C₂ := hC₂_out _ (by simp [C₂]) w hwF h3w
        exact ⟨r, Finset.mem_inter.mpr ⟨hrR, hC₂_out w hwC₂ r (hR₀_F hrR) hwr⟩⟩
    obtain ⟨r₁, hr₁⟩ := hne
    refine ⟨r₁, (Finset.mem_inter.mp hr₁).2, Finset.Subset.antisymm (fun x hx => ?_)
      (Finset.singleton_subset_iff.mpr hr₁)⟩
    rw [Finset.mem_singleton]
    by_contra hne'
    have hxC : x ∈ C₂ := (Finset.mem_inter.mp hx).2
    have hrC : r₁ ∈ C₂ := (Finset.mem_inter.mp hr₁).2
    have hxR : x ∈ R₀ := (Finset.mem_inter.mp hx).1
    have hrR : r₁ ∈ R₀ := (Finset.mem_inter.mp hr₁).1
    simp only [C₂, Finset.mem_insert, Finset.mem_singleton] at hxC hrC
    rcases hxC with rfl | rfl | rfl <;> rcases hrC with rfl | rfl | rfl
    · exact hne' rfl
    · exact hR₀_ind _ hxR _ hrR ((obs51_adj_iff digon _ _).mpr (Or.inr (Or.inl ⟨by simp, by simp, by simp⟩)))
    · exact hR₀_ind _ hrR _ hxR ((obs51_adj_iff digon _ _).mpr (Or.inr (Or.inl ⟨by simp, by simp, by simp⟩)))
    · exact hR₀_ind _ hrR _ hxR ((obs51_adj_iff digon _ _).mpr (Or.inr (Or.inl ⟨by simp, by simp, by simp⟩)))
    · exact hne' rfl
    · exact hR₀_ind _ hxR _ hrR ((obs51_adj_iff digon _ _).mpr (Or.inr (Or.inl ⟨by simp, by simp, by simp⟩)))
    · exact hR₀_ind _ hxR _ hrR ((obs51_adj_iff digon _ _).mpr (Or.inr (Or.inl ⟨by simp, by simp, by simp⟩)))
    · exact hR₀_ind _ hrR _ hxR ((obs51_adj_iff digon _ _).mpr (Or.inr (Or.inl ⟨by simp, by simp, by simp⟩)))
    · exact hne' rfl
  obtain ⟨r₀, hr₀C₁, hR₀C₁⟩ := hex_r0
  obtain ⟨r₁, hr₁C₂, hR₀C₂⟩ := hex_r1
  have hr₀R₀ : r₀ ∈ R₀ := (Finset.mem_inter.mp (by rw [hR₀C₁]; exact Finset.mem_singleton_self r₀)).1
  have hr₁R₀ : r₁ ∈ R₀ := (Finset.mem_inter.mp (by rw [hR₀C₂]; exact Finset.mem_singleton_self r₁)).1
  have hr₀Lt : r₀.val < 3 := by simp only [C₁, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hr₀C₁; omega
  have hr₁B : 3 ≤ r₁.val ∧ r₁.val < 6 := by simp only [C₂, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hr₁C₂; omega
  refine ⟨r₀, r₁, hr₀Lt, hr₁B.1, hr₁B.2, hZ_sub, ?_⟩
  ext v
  simp only [Finset.mem_insert]
  constructor
  · intro hvR
    rcases Finset.mem_union.mp (hR₀_F hvR) with hvT | hvZ
    · have hv6 : v.val < 6 := (Finset.mem_filter.mp hvT).2
      by_cases hv3 : v.val < 3
      · have hvC₁ : v ∈ C₁ := by simp only [C₁, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        have hmem : v ∈ R₀ ∩ C₁ := Finset.mem_inter.mpr ⟨hvR, hvC₁⟩
        rw [hR₀C₁, Finset.mem_singleton] at hmem; exact Or.inl hmem
      · have hvC₂ : v ∈ C₂ := by simp only [C₂, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
        have hmem : v ∈ R₀ ∩ C₂ := Finset.mem_inter.mpr ⟨hvR, hvC₂⟩
        rw [hR₀C₂, Finset.mem_singleton] at hmem; exact Or.inr (Or.inl hmem)
    · exact Or.inr (Or.inr hvZ)
  · rintro (rfl | rfl | hvZ)
    · exact hr₀R₀
    · exact hr₁R₀
    · exact hZ_sub hvZ

private lemma obs51_local_trial_qnew (digon : Bool) (R₀ : Finset (Fin 51))
    (r₀ r₁ : Fin 51) (hr₀Lt : r₀.val < 3) (hr₁_lo : 3 ≤ r₁.val) (hr₁_hi : r₁.val < 6)
    (hR₀_F : R₀ ⊆ obs51F) (hR₀_abs : obs51F ⊆ (obs51HR digon).iterClosedInOn obs51F 2 R₀)
    (hR₀_eq : R₀ = insert r₀ (insert r₁ obs51Z))
    (hD₀_eq : obs51T ∩ (obs51HR digon).closedInOn obs51F R₀ =
      {r₀, r₁, ⟨(r₀.val + 2) % 3, by omega⟩, ⟨3 + (r₁.val - 3 + 2) % 3, by omega⟩})
    (hU_eq : obs51P.filter (fun p => ∃ r ∈ R₀, (obs51HR digon).adj p r) = {⟨30, by decide⟩}) :
    let D := obs51HR digon
    let U := obs51P.filter (fun p => ∃ r ∈ R₀, D.adj p r)
    let Qnew := (obs51P \ U) ∪ (obs51X \ D.iterClosedIn 2 R₀) ∪ R₀
    D.IsQuasiKernel 2 Qnew ∧ Qnew.card = obs51Qref.card := by
  intro D U Qnew
  let D₀ := obs51T ∩ D.closedInOn obs51F R₀
  let p₀ : Fin 51 := ⟨(r₀.val + 2) % 3, by omega⟩
  let p₁ : Fin 51 := ⟨3 + (r₁.val - 3 + 2) % 3, by omega⟩
  have hr₀R₀ : r₀ ∈ R₀ := hR₀_eq ▸ Finset.mem_insert_self r₀ _
  have hPU_eq : obs51P \ U = {⟨31, by decide⟩} := by
    rw [show U = {⟨30, by decide⟩} from hU_eq]; ext v
    simp only [obs51P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  let s₀ : Fin 51 := ⟨(r₀.val + 1) % 3, by omega⟩
  let s₁ : Fin 51 := ⟨3 + (r₁.val - 3 + 1) % 3, by omega⟩
  have hXsurv_eq : obs51X \ D.iterClosedIn 2 R₀ =
      obs51X.filter (fun x => obs51Ex x = s₀) ∪ obs51X.filter (fun x => obs51Ex x = s₁) := by
    have hX_b2_iff : ∀ x ∈ obs51X, x ∈ D.iterClosedIn 2 R₀ ↔ obs51Ex x ∈ D₀ := by
      intro x hxX
      rcases (Finset.mem_filter.mp hxX).2 with ⟨hx1, hx2⟩
      have hx_not_R₀ : x ∉ R₀ := fun hxR => by
        rcases Finset.mem_union.mp (hR₀_F hxR) with hT | hZ
        · have := (Finset.mem_filter.mp hT).2; omega
        · have := (Finset.mem_filter.mp hZ).2; omega
      have hx_only_out : ∀ w : Fin 51, D.adj x w ↔ w = obs51Ex x := fun w => by
        rw [obs51_adj_iff]
        simp only [obs51Ex, hx1, hx2, and_self, ↓reduceDIte, Fin.ext_iff]
        constructor
        · intro h
          cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at h <;> omega
        · intro h
          exact Or.inr (Or.inr (Or.inl ⟨trivial, trivial, h⟩))
      have hexT : obs51Ex x ∈ obs51T := by
        simp only [obs51Ex, obs51T, hx1, hx2, and_self, ↓reduceDIte, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      constructor
      · intro hx2R
        rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.iterClosedIn_one, D.mem_closedIn] at hx2R
        rcases hx2R with hx1R | ⟨w, hw1R, hxw⟩
        · rcases D.mem_closedIn.mp hx1R with hxR | ⟨r, hrR, hxr⟩
          · exact False.elim (hx_not_R₀ hxR)
          · rw [hx_only_out] at hxr; subst hxr
            exact Finset.mem_inter.mpr ⟨hexT, D.mem_closedInOn.mpr ⟨Finset.mem_union_left obs51Z hexT, Or.inl hrR⟩⟩
        · rw [hx_only_out] at hxw; subst hxw
          rcases D.mem_closedIn.mp hw1R with hwR | ⟨r, hrR, hwr⟩
          · exact Finset.mem_inter.mpr ⟨hexT, D.mem_closedInOn.mpr ⟨Finset.mem_union_left obs51Z hexT, Or.inl hwR⟩⟩
          · exact Finset.mem_inter.mpr ⟨hexT, D.mem_closedInOn.mpr ⟨Finset.mem_union_left obs51Z hexT, Or.inr ⟨r, hrR, hwr⟩⟩⟩
      · intro hexD₀
        have hw1 : obs51Ex x ∈ D.iterClosedIn 1 R₀ := by
          rw [D.iterClosedIn_one]
          exact D.closedInOn_mono (Finset.subset_univ obs51F) Finset.Subset.rfl (Finset.mem_inter.mp hexD₀).2
        rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.mem_closedIn]
        exact Or.inr ⟨obs51Ex x, hw1, (hx_only_out (obs51Ex x)).mpr rfl⟩
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hxX, hxNot2⟩
      have hexNotD₀ : obs51Ex x ∉ D₀ := fun h => hxNot2 ((hX_b2_iff x hxX).mpr h)
      have hexNotD₀' : obs51Ex x ∉ ({r₀, r₁, p₀, p₁} : Finset (Fin 51)) := by rwa [← hD₀_eq]
      rcases (Finset.mem_filter.mp hxX).2 with ⟨hx1, hx2⟩
      have hexLt : (obs51Ex x).val < 6 := by simp only [obs51Ex, hx1, hx2, and_self, ↓reduceDIte]; omega
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p₀, p₁] at hexNotD₀'
      by_cases hs : (obs51Ex x).val = s₀.val
      · exact Or.inl ⟨hxX, Fin.ext hs⟩
      · exact Or.inr ⟨hxX, Fin.ext (by dsimp only [s₀, s₁] at hs ⊢; omega)⟩
    · rintro (⟨hxX, hxs⟩ | ⟨hxX, hxs⟩)
      · refine ⟨hxX, fun h2 => ?_⟩
        have hmem : obs51Ex x ∈ ({r₀, r₁, p₀, p₁} : Finset (Fin 51)) := by
          rw [← hD₀_eq]; exact (hX_b2_iff x hxX).mp h2
        rw [hxs] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, s₀, p₀, p₁] at hmem; omega
      · refine ⟨hxX, fun h2 => ?_⟩
        have hmem : obs51Ex x ∈ ({r₀, r₁, p₀, p₁} : Finset (Fin 51)) := by
          rw [← hD₀_eq]; exact (hX_b2_iff x hxX).mp h2
        rw [hxs] at hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, s₁, p₀, p₁] at hmem; omega
  have hmem_Qnew : ∀ v : Fin 51, v ∈ Qnew ↔
      v.val = 31 ∨ (v ∈ obs51X ∧ (obs51Ex v = s₀ ∨ obs51Ex v = s₁)) ∨
      v = r₀ ∨ v = r₁ ∨ 36 ≤ v.val := fun v => by
    dsimp only [Qnew]
    rw [hPU_eq, hXsurv_eq, hR₀_eq]
    simp only [obs51Z, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
    tauto
  have hQnew_qk : D.IsQuasiKernel 2 Qnew := by
    refine ⟨Finset.subset_univ _, ?_, ?_⟩
    · intro u hu v hv huv
      have hu' := (hmem_Qnew u).mp hu
      have hv' := (hmem_Qnew v).mp hv
      have huLt := u.isLt
      have hvLt := v.isLt
      rw [obs51_adj_iff] at huv
      have hv_val : v.val = 31 ∨ (6 ≤ v.val ∧ v.val < 30) ∨ v.val = r₀.val ∨ v.val = r₁.val ∨ 36 ≤ v.val := by
        rcases hv' with h | ⟨hvX, _⟩ | rfl | rfl | h
        · exact Or.inl h
        · exact Or.inr (Or.inl (Finset.mem_filter.mp hvX).2)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
      rcases hu' with hu31 | ⟨huX, huS⟩ | hur0 | hur1 | huZ
      · have hv32 : v.val = 32 := by
          clear hv_val; cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at huv <;> omega
        clear huv; omega
      · rcases (Finset.mem_filter.mp huX).2 with ⟨hu1, hu2⟩
        have hveq : v.val = (u.val - 6) / 4 := by
          clear hv_val; cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at huv <;> omega
        have hex_val : (obs51Ex u).val = (u.val - 6) / 4 := by
          simp only [obs51Ex, hu1, hu2, and_self, ↓reduceDIte]
        clear huv
        rcases huS with h0 | h1
        · have hvs : v.val = s₀.val := by rw [hveq, ← hex_val, h0]
          dsimp only [s₀] at hvs; omega
        · have hvs : v.val = s₁.val := by rw [hveq, ← hex_val, h1]
          dsimp only [s₁] at hvs; omega
      · rw [hur0] at huv
        have hv_or : v.val = (r₀.val + 1) % 3 ∨ v.val = 35 := by
          clear hv_val; cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at huv <;> omega
        clear huv; omega
      · rw [hur1] at huv
        have hv_or : v.val = 3 + (r₁.val - 3 + 1) % 3 ∨ v.val = 35 := by
          clear hv_val; cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at huv <;> omega
        clear huv; omega
      · have hv32_34 : 32 ≤ v.val ∧ v.val < 35 := by
          clear hv_val; cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at huv <;> omega
        clear huv; omega
    · intro v _
      have hvLt := v.isLt
      have hR₀_sub_Qnew : R₀ ⊆ Qnew := Finset.subset_union_right
      have h31_Qnew : (⟨31, by decide⟩ : Fin 51) ∈ Qnew := (hmem_Qnew ⟨31, by decide⟩).mpr (Or.inl rfl)
      have h0step : ∀ w ∈ Qnew, w ∈ D.iterClosedIn 2 Qnew := fun w hw => by
        rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.iterClosedIn_one, D.mem_closedIn]
        exact Or.inl (D.mem_closedIn.mpr (Or.inl hw))
      have h1step : ∀ u w, w ∈ Qnew → D.adj u w → u ∈ D.iterClosedIn 2 Qnew := fun u w hw huw => by
        rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.iterClosedIn_one, D.mem_closedIn]
        exact Or.inl (D.mem_closedIn.mpr (Or.inr ⟨w, hw, huw⟩))
      have h2step : ∀ u w z, z ∈ Qnew → D.adj u w → D.adj w z → u ∈ D.iterClosedIn 2 Qnew := fun u w z hz huw hwz => by
        rw [show (2 : ℕ) = 1 + 1 by rfl, D.iterClosedIn_succ, D.iterClosedIn_one, D.mem_closedIn]
        exact Or.inr ⟨w, D.mem_closedIn.mpr (Or.inr ⟨z, hz, hwz⟩), huw⟩
      by_cases hF : v.val < 6 ∨ 36 ≤ v.val
      · have hvF : v ∈ obs51F := by
          rcases hF with hT | hZ
          · exact Finset.mem_union_left obs51Z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT⟩)
          · exact Finset.mem_union_right obs51T (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZ⟩)
        exact D.iterClosedInOn_mono (Finset.subset_univ obs51F) hR₀_sub_Qnew 2 (hR₀_abs hvF)
      · by_cases hX : v.val < 30
        · by_cases h2R : v ∈ D.iterClosedIn 2 R₀
          · exact D.iterClosedIn_mono hR₀_sub_Qnew 2 h2R
          · have hvX : v ∈ obs51X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hX⟩
            exact h0step v (Finset.mem_union_left R₀ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hvX, h2R⟩)))
        · by_cases h30 : v.val = 30
          · exact h1step v r₀ (hR₀_sub_Qnew hr₀R₀)
              ((obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h30, by omega⟩)))))
          · by_cases h31 : v.val = 31
            · exact h0step v ((hmem_Qnew v).mpr (Or.inl h31))
            · by_cases h35 : v.val = 35
              · exact h1step v ⟨31, by decide⟩ h31_Qnew
                  ((obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h35, rfl⟩)))))))
              · exact h2step v ⟨30, by decide⟩ r₀ (hR₀_sub_Qnew hr₀R₀)
                  ((obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩))))))))
                  ((obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩)))))
  have hs0T : s₀ ∈ obs51T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [s₀]; omega⟩
  have hs1T : s₁ ∈ obs51T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [s₁]; omega⟩
  have hs01 : s₀ ≠ s₁ := fun h => by have := congrArg Fin.val h; dsimp only [s₀, s₁] at this; omega
  have hXsurv_card : (obs51X \ D.iterClosedIn 2 R₀).card = 8 := by
    rw [hXsurv_eq, Finset.card_union_of_disjoint]
    · have h1 : (obs51X.filter (fun x => obs51Ex x = s₀)).card = 4 := obs51_W_eq_four s₀ hs0T
      have h2 : (obs51X.filter (fun x => obs51Ex x = s₁)).card = 4 := obs51_W_eq_four s₁ hs1T
      omega
    · exact Finset.disjoint_left.mpr fun x h1 h2 =>
        hs01 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hR₀_card : R₀.card = 17 := by
    rw [hR₀_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, obs51_cards.2.2.2.2.2.1]
    · simp only [obs51Z, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · simp only [obs51Z, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]; omega
  have hQnew_card : Qnew.card = obs51Qref.card := by
    have hd1 : Disjoint (obs51P \ U) (obs51X \ D.iterClosedIn 2 R₀) :=
      Finset.disjoint_left.mpr fun v h1 h2 => by
        rw [hPU_eq, Finset.mem_singleton] at h1; subst h1
        have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2; dsimp at this; omega
    have hd2 : Disjoint ((obs51P \ U) ∪ (obs51X \ D.iterClosedIn 2 R₀)) R₀ :=
      Finset.disjoint_left.mpr fun v h1 h2 => by
        have hvF : v.val < 6 ∨ 36 ≤ v.val := by
          rcases Finset.mem_union.mp (hR₀_F h2) with hT | hZ
          · exact Or.inl (Finset.mem_filter.mp hT).2
          · exact Or.inr (Finset.mem_filter.mp hZ).2
        rcases Finset.mem_union.mp h1 with hP | hX
        · rw [hPU_eq, Finset.mem_singleton] at hP; subst hP; dsimp at hvF; omega
        · have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hX).1).2; omega
    dsimp only [Qnew]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hPU_eq,
      Finset.card_singleton, hXsurv_card, hR₀_card, obs51_cards.2.2.2.1]
  exact ⟨hQnew_qk, hQnew_card⟩

private lemma obs51_local_trial_tie (digon : Bool) (R₀ : Finset (Fin 51))
    (hR₀ : (obs51HR digon).IsQuasiKernelOn obs51F 2 R₀) :
    let D := obs51HR digon
    let D₀ := obs51T ∩ D.closedInOn obs51F R₀
    let E := ∑ v ∈ D₀, (obs51W v - 1)
    let τ := (obs51T ∩ D.inNbrsOnSet obs51F R₀).card
    let σ := (obs51T ∩ D.inNbrsOnSet obs51F (R₀ ∩ obs51T)).card
    let U := obs51P.filter (fun p => ∃ r ∈ R₀, D.adj p r)
    let Qnew := (obs51P \ U) ∪ (obs51X \ D.iterClosedIn 2 R₀) ∪ R₀
    let y := obs51Z.card + (obs51A.card - obs51P.card)
    obs51Z ⊆ R₀ ∧
    E = 12 ∧ τ = 2 ∧ σ = 2 ∧ U.card = 1 ∧ y = 17 ∧
    6 * E + 5 * τ + σ + U.card = 5 * y ∧
    D.IsQuasiKernel 2 Qnew ∧ Qnew.card = obs51Qref.card := by
  intro D D₀ E τ σ U Qnew y
  obtain ⟨r₀, r₁, hr₀Lt, hr₁_lo, hr₁_hi, hZ_sub, hR₀_eq⟩ := obs51_local_trial_structure digon R₀ hR₀
  have hr₁B : 3 ≤ r₁.val ∧ r₁.val < 6 := ⟨hr₁_lo, hr₁_hi⟩
  rcases hR₀ with ⟨hR₀_F, _, hR₀_abs⟩
  have hr₀R₀ : r₀ ∈ R₀ := hR₀_eq ▸ Finset.mem_insert_self r₀ _
  have hr₁R₀ : r₁ ∈ R₀ := hR₀_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self r₁ _)
  have hR₀T_eq : R₀ ∩ obs51T = {r₀, r₁} := by
    ext v; rw [hR₀_eq]
    simp only [obs51T, obs51Z, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl | rfl | hz, hv6⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, by omega⟩
      · exact ⟨Or.inr (Or.inl rfl), by omega⟩
  -- Explicit predecessors `p₀, p₁` of `r₀, r₁` in their respective triangles.
  let p₀ : Fin 51 := ⟨(r₀.val + 2) % 3, by omega⟩
  let p₁ : Fin 51 := ⟨3 + (r₁.val - 3 + 2) % 3, by omega⟩
  have hIT_eq : obs51T ∩ D.inNbrsOnSet obs51F R₀ = {p₀, p₁} := by
    ext v
    rw [Finset.mem_inter, mem_inNbrsOnSet_iff]
    simp only [obs51T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hv6, _, r, hrR, hvr⟩
      rw [hR₀_eq] at hrR
      rw [obs51_adj_iff] at hvr
      rcases Finset.mem_insert.mp hrR with rfl | hr1
      · left; apply Fin.ext; dsimp only [p₀]
        cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hvr <;> omega
      · rcases Finset.mem_insert.mp hr1 with rfl | hrZ
        · right; apply Fin.ext; dsimp only [p₁]
          cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hvr <;> omega
        · have hz36 : 36 ≤ r.val := (Finset.mem_filter.mp hrZ).2
          cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hvr <;> omega
    · rintro (rfl | rfl)
      · refine ⟨by dsimp only [p₀]; omega,
          Finset.mem_union_left obs51Z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [p₀]; omega⟩),
          r₀, hr₀R₀, (obs51_adj_iff digon _ _).mpr (Or.inl ⟨by dsimp only [p₀]; omega, by dsimp only [p₀]; omega⟩)⟩
      · refine ⟨by dsimp only [p₁]; omega,
          Finset.mem_union_left obs51Z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [p₁]; omega⟩),
          r₁, hr₁R₀, (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inl ⟨by dsimp only [p₁]; omega, by dsimp only [p₁]; omega, by dsimp only [p₁]; omega⟩))⟩
  have hIT_T_eq : obs51T ∩ D.inNbrsOnSet obs51F (R₀ ∩ obs51T) = {p₀, p₁} := by
    rw [hR₀T_eq]
    ext v
    rw [Finset.mem_inter, mem_inNbrsOnSet_iff]
    simp only [obs51T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hv6, _, r, rfl | rfl, hvr⟩
      · rw [obs51_adj_iff] at hvr; left; apply Fin.ext; dsimp only [p₀]
        cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hvr <;> omega
      · rw [obs51_adj_iff] at hvr; right; apply Fin.ext; dsimp only [p₁]
        cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hvr <;> omega
    · rintro (rfl | rfl)
      · refine ⟨by dsimp only [p₀]; omega,
          Finset.mem_union_left obs51Z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [p₀]; omega⟩),
          r₀, Or.inl rfl, (obs51_adj_iff digon _ _).mpr (Or.inl ⟨by dsimp only [p₀]; omega, by dsimp only [p₀]; omega⟩)⟩
      · refine ⟨by dsimp only [p₁]; omega,
          Finset.mem_union_left obs51Z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only [p₁]; omega⟩),
          r₁, Or.inr rfl, (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inl ⟨by dsimp only [p₁]; omega, by dsimp only [p₁]; omega, by dsimp only [p₁]; omega⟩))⟩
  have hp01 : p₀ ≠ p₁ := fun h => by have := congrArg Fin.val h; dsimp only [p₀, p₁] at this; omega
  have hτ_eq : τ = 2 := by dsimp only [τ]; rw [hIT_eq, Finset.card_pair hp01]
  have hσ_eq : σ = 2 := by dsimp only [σ]; rw [hIT_T_eq, Finset.card_pair hp01]
  have hD₀_eq : D₀ = {r₀, r₁, p₀, p₁} := by
    ext v
    have hmem : v ∈ D₀ ↔ v ∈ (R₀ ∩ obs51T) ∪ (obs51T ∩ D.inNbrsOnSet obs51F R₀) := by
      dsimp only [D₀]
      simp only [Finset.mem_union, Finset.mem_inter, mem_inNbrsOnSet_iff, D.mem_closedInOn]
      constructor
      · rintro ⟨hvT, hvF, hvR | hex⟩
        · exact Or.inl ⟨hvR, hvT⟩
        · exact Or.inr ⟨hvT, hvF, hex⟩
      · rintro (⟨hvR, hvT⟩ | ⟨hvT, hvF, hex⟩)
        · exact ⟨hvT, hR₀_F hvR, Or.inl hvR⟩
        · exact ⟨hvT, hvF, Or.inr hex⟩
    rw [hmem, hR₀T_eq, hIT_eq]
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto
  have hD₀_card : D₀.card = 4 := by
    rw [hD₀_eq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, p₀, p₁] <;> omega
  have hE_eq : E = 12 := by
    have hterm : ∀ v ∈ D₀, obs51W v - 1 = 3 := fun v hv => by
      have := obs51_W_eq_four v (Finset.mem_inter.mp hv).1; omega
    dsimp only [E]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, hD₀_card]
  have hU_eq : U = {⟨30, by decide⟩} := by
    ext p
    simp only [U, obs51P, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, r, hrR, hpr⟩
      · rfl
      · exfalso
        have hrF := hR₀_F hrR
        have hr_val : r.val < 6 ∨ 36 ≤ r.val := by
          rcases Finset.mem_union.mp hrF with hT | hZ
          · exact Or.inl (Finset.mem_filter.mp hT).2
          · exact Or.inr (Finset.mem_filter.mp hZ).2
        rw [obs51_adj_iff] at hpr
        cases digon <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hpr <;> omega
    · rintro rfl
      exact ⟨Or.inl rfl, r₀, hr₀R₀, (obs51_adj_iff digon _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))))⟩
  have hU_card : U.card = 1 := by rw [hU_eq, Finset.card_singleton]
  have hy_eq : y = 17 := by dsimp only [y]; rcases obs51_cards with ⟨_, _, hP, _, hA, hZ, _⟩; omega
  obtain ⟨hQnew_qk, hQnew_card⟩ :=
    obs51_local_trial_qnew digon R₀ r₀ r₁ hr₀Lt hr₁_lo hr₁_hi hR₀_F hR₀_abs hR₀_eq hD₀_eq hU_eq
  exact ⟨hZ_sub, hE_eq, hτ_eq, hσ_eq, hU_card, hy_eq, by omega, hQnew_qk, hQnew_card⟩

/-- **Exact 51-Vertex Single-Step Obstruction Witness (`Astra #129 §7.1`):**
Certifies BOTH the oriented (`digon = false`) and digon (`digon = true`) 51-vertex graphs:
- `Δ⁻ ≤ 6`, sink-free, oriented (`digon = false`) / digon `30 ↔ 34` (`digon = true`);
- Reference QK `Q_ref` of size `26` (`2 * 26 = 52 = 51 + 1`) with `I(P) = I(Q_ref) = A`;
- Every local 2-QK trial `R₀` in `D[F]` satisfies `E = 12, τ = 2, σ = 2, u' = 1, y = 17`,
  saturating Eq. (6) (`6 * E + 5 * τ + σ + u' = 5 * y`), and ties `|Q_new| = 26`;
- True minimum quasi-kernel size is `q₂ = 2`, certified by the explicit 2-vertex QK `{30, 35}`
  and two pairwise-disjoint closed forward 2-balls `obs51Ball1` and `obs51Ball2`! -/
theorem obstruction51_oriented_and_digon :
    (obs51HR false).IsOriented ∧
    ((obs51HR true).adj ⟨30, by omega⟩ ⟨34, by omega⟩ ∧
     (obs51HR true).adj ⟨34, by omega⟩ ⟨30, by omega⟩) ∧
    (∀ digon : Bool,
      let D := obs51HR digon
      D.IsSinkFree ∧
      (∀ v : Fin 51, D.inDeg v ≤ 6) ∧
      D.IsQuasiKernel 2 obs51Qref ∧
      obs51Qref.card = 26 ∧
      2 * obs51Qref.card = Fintype.card (Fin 51) + 1 ∧
      D.inNbrsSet obs51Qref = obs51A ∧
      D.inNbrsSet obs51P = obs51A ∧
      Finset.univ \ D.closedIn obs51Qref = obs51F ∧
      (∀ R₀ : Finset (Fin 51), D.IsQuasiKernelOn obs51F 2 R₀ →
        let D₀ := obs51T ∩ D.closedInOn obs51F R₀
        let E := ∑ v ∈ D₀, (obs51W v - 1)
        let τ := (obs51T ∩ D.inNbrsOnSet obs51F R₀).card
        let σ := (obs51T ∩ D.inNbrsOnSet obs51F (R₀ ∩ obs51T)).card
        let U := obs51P.filter (fun p => ∃ r ∈ R₀, D.adj p r)
        let Qnew := (obs51P \ U) ∪ (obs51X \ D.iterClosedIn 2 R₀) ∪ R₀
        let y := obs51Z.card + (obs51A.card - obs51P.card)
        obs51Z ⊆ R₀ ∧ E = 12 ∧ τ = 2 ∧ σ = 2 ∧ U.card = 1 ∧ y = 17 ∧
        6 * E + 5 * τ + σ + U.card = 5 * y ∧
        D.IsQuasiKernel 2 Qnew ∧ Qnew.card = obs51Qref.card) ∧
      D.IsQuasiKernel 2 obs51Qopt ∧
      obs51Qopt.card = 2 ∧
      Disjoint obs51Ball1 obs51Ball2 ∧
      (∀ Q : Finset (Fin 51), D.IsQuasiKernel 2 Q →
        (Q ∩ obs51Ball1).Nonempty ∧ (Q ∩ obs51Ball2).Nonempty ∧ 2 ≤ Q.card) ∧
      (obs51Cov digon).q2 = 2) := by
  refine ⟨obs51_oriented, obs51_digon_witness, fun digon => ?_⟩
  have hq2_le : (obs51Cov digon).q2 ≤ 2 := by
    have h1 := (obs51Cov digon).q2_le_of_isQuasiKernel
      ((hrToCov_isQuasiKernel_iff (obs51HR digon) obs51Qopt).mpr (obs51_Qopt_isQK digon))
    rw [obs51_cards.2.2.2.2.2.2] at h1; exact h1
  have hq2_ge : 2 ≤ (obs51Cov digon).q2 := by
    obtain ⟨Q, hQ, hcard⟩ := (obs51Cov digon).exists_isQuasiKernel_card_eq_q2
    have hge := (obs51_q2_ge_two digon Q ((hrToCov_isQuasiKernel_iff (obs51HR digon) Q).mp hQ)).2.2
    omega
  exact ⟨obs51_sinkFree digon, obs51_inDeg_le_six digon, obs51_Qref_isQK digon,
    obs51_cards.2.2.2.1, by rw [obs51_cards.2.2.2.1, Fintype.card_fin],
    (obs51_Qref_inNbrs digon).1, (obs51_Qref_inNbrs digon).2.1, (obs51_Qref_inNbrs digon).2.2,
    obs51_local_trial_tie digon, obs51_Qopt_isQK digon, obs51_cards.2.2.2.2.2.2,
    by decide, obs51_q2_ge_two digon, by omega⟩

end Section4

end DATG.Targets.ES.AsymFiveAndWeightedDAG

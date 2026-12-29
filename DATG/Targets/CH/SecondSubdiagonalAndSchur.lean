/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.BackwardSeparator
import DATG.Core.LightCycleCharge
import DATG.Core.DegeneratePeeling
import DATG.Core.StationaryQuadratic
import DATG.Core.SchurMonotonicity
import DATG.Core.SignedSupport
import DATG.Core.InhomogeneousSchur
import DATG.Targets.CH.UpperHalfPlane
import DATG.Targets.CH.ConnectivityAndStationary
import DATG.Targets.CH.SignedInverseAndStability

/-!
# DATG.Targets.CH.SecondSubdiagonalAndSchur — Many-Gate Surgery, Second-Subdiagonal Disjoint-Packing Trap Charge (`0 < δ ≤ q + 2`), Unidirectional 3-Block `WeightedCH(3)`, & Private-Periphery Analytic Closure

Target formalization of Carbon #1 Tracks A & B in `DATG`:

1. **Track A — Theorem A.1 (Exact Many-Gate Surgery & Directed Diameter `≤ q` Rigidity):**
   - `qFree_transferGraph_iff_dist_gt_q`: exact 3-way equivalence
     `QFree (transferGraph G u z) q ↔ (∀ a ∈ I_G(u), dist_{G-u}(z, a) ≥ q) ↔ dist_G(z, u) > q`.
   - `qFree_transferGraph_of_multiGate_twoStep`: multi-gate 2-step girth preservation.
   - `minimal_counterexample_diam_le_q`: every vertex-minimal counterexample to any fixed-floor
     (`w v ≥ 1`) order bound has directed diameter `≤ q` and is strongly connected.
2. **Track A — Theorems A.2 & A.3 (Prefix Acyclicity, Disjoint-Packing Trap Charge `N_pack`, &
   Zero-Table Second-Subdiagonal Trap-Free Order at `0 < δ ≤ q + 2`):**
   - `backBall_card_le_q_of_lt_succ_succ`: every strict backward prefix obeys `|B_{h-1}(c)| ≤ q`
     (`1 ≤ h ≤ γ ≤ q - 1`) whenever `|B_γ(c)| ≤ q + 1`.
   - `IsLightTrap2`, `packTrapCharge` (`N_pack`), universal union-mass monotonicity
     `wSet_union_outN_le_transfer`, Case-B exclusion & transfer monotonicity
     `packTrapCharge_transfer_le`, all-`δ` radius-2 sink lemma `realWeighted_radiusTwo_packTrapCharge`,
     and local seed-ball inequality `realWeighted_local_seedBall_secondSubdiagonal_allQ`.
   - `realWeighted_secondSubdiagonal_trapFree_order`: zero-table trap-free (`N_pack = 0`)
     second-subdiagonal order `W ≥ q * δ + (∑ w^2) / W ≥ q * δ + 1` for ALL even `q = 2k ≥ 2`
     and ALL `q ∈ {1, 2, 3}`, plus odd `q ≥ 5` bound `W ≥ (q - 1) * δ + min δ (q + 1) + (∑ w^2) / W`
     giving `n ≥ q * (q + 2)` at `d = q + 2`.
3. **Track B — Theorem B.2 (Unidirectional 3-Block Biregular `QFree(3)` Closure):**
   - `unidirThreeBlock_pigeonhole`: 3-cycle pigeonhole `p₀₁ + p₁₂ ≤ 1`, `p₁₂ + p₂₀ ≤ 1`, `p₂₀ + p₀₁ ≤ 1`.
   - `unidirThreeBlock_stationaryQuad_lt_one`: strict `C < 1`, `σ > 1`, `0 < stationaryScore`,
     and full `[0, 2]` power-tilt window across both `max p ≤ 2/3` and `p > 2/3`.
   - `unidirThreeBlock_weightedCH_three`: unconditional `WeightedCH D 3` via block averaging and
     `SignedSupport.minimal_support_sub_allOnes_primal_dual_eq`.
4. **Track B — Theorem B.3 (12-Line Analytic Closure of Private-Periphery `D(v, r, m, h)`):**
   - Explicit `QFree(3)`, strongly connected digraph `privatePeripheryDigraph v r m h`
     (`r, m, h ≥ 1, v ≥ 3r + 1`), exact forest elimination `(I_{II} - P_{II})⁻¹ = I_{II} + P_{II}`,
     and 12-line analytic proof of strict `C < 1`, `σ > 1`, `[0, 2]` tilt, and strictly positive
     constant Schur-eliminated core reward `g_hat_X > 0`.
-/

namespace DATG.Targets.CH.SecondSubdiagonalAndSchur

open Finset Matrix
open scoped BigOperators Classical

open DATG.Core
open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.LayeredGirth
open DATG.Core.DegeneratePeeling
open DATG.Core.BackwardSeparator
open DATG.Core.LightCycleCharge
open DATG.Core.SignedSupport
open DATG.Core.SpectralPerron
open DATG.Core.SchurMonotonicity
open DATG.Core.StationaryQuadratic
open DATG.Core.InhomogeneousSchur
open DATG.Targets.CH.SignedInverseAndStability

/-! ## Section 1: Theorem A.1 — Exact Many-Gate Surgery & Directed Diameter `≤ q` Rigidity -/

section TheoremA1

variable {V : Type*}

/-- Vertex deletion `delVert G u` on the same ambient type `V`: removes all arcs incident to `u`. -/
def delVert (G : Digraph V) (u : V) : Digraph V where
  adj a b := a ≠ u ∧ b ≠ u ∧ G.adj a b
  loopless a h := G.loopless a h.2.2

lemma delVert_subdigraph (G : Digraph V) (u : V) : Subdigraph (delVert G u) G :=
  fun _ _ h => h.2.2

lemma delVert_subdigraph_transferGraph (G : Digraph V) (u z : V) :
    Subdigraph (delVert G u) (transferGraph G u z) :=
  fun _ _ ⟨ha, hb, hab⟩ => ⟨ha, hb, Or.inl hab⟩

private lemma reachIn_exists_new_arc' {G G' : Digraph V} {k : ℕ} {x y : V}
    (hwalk : ReachIn G' k x y) (hnot : ¬ ReachIn G k x y) :
    ∃ (r : ℕ) (a b : V), r + 1 ≤ k ∧
      ReachIn G' r x a ∧ G'.adj a b ∧ ¬ G.adj a b ∧ ReachIn G' (k - r - 1) b y := by
  induction k generalizing x with
  | zero => exact absurd hwalk hnot
  | succ k ih =>
    rcases hwalk with ⟨w, hxw, hwy⟩
    by_cases hold : G.adj x w
    · have hnot' : ¬ ReachIn G k w y := fun h => hnot ⟨w, hold, h⟩
      rcases ih hwy hnot' with ⟨r, a, b, hr, hwa, hab, hnab, hby⟩
      refine ⟨r + 1, a, b, by omega, ⟨w, hxw, hwa⟩, hab, hnab, ?_⟩
      simpa [show k + 1 - (r + 1) - 1 = k - r - 1 by omega] using hby
    · exact ⟨0, x, w, by omega, rfl, hxw, hold, by simpa using hwy⟩

private lemma reachIn_first_entry' {G : Digraph V} {B : Finset V} {k : ℕ} {z a : V}
    (hz : z ∉ B) (ha : a ∈ B) (hwalk : ReachIn G k z a) :
    ∃ (r : ℕ) (x y : V), r + 1 ≤ k ∧ x ∉ B ∧ y ∈ B ∧
      ReachIn G r z x ∧ G.adj x y ∧ ReachIn G (k - r - 1) y a := by
  induction k generalizing z with
  | zero =>
    change z = a at hwalk
    exact absurd (hwalk ▸ ha) hz
  | succ k ih =>
    rcases hwalk with ⟨w, hzw, hwa⟩
    by_cases hwB : w ∈ B
    · exact ⟨0, z, w, by omega, hz, hwB, rfl, hzw, by simpa using hwa⟩
    · rcases ih hwB hwa with ⟨r, x, y, hr, hxB, hyB, hwx, hxy, hya⟩
      refine ⟨r + 1, x, y, by omega, hxB, hyB, ⟨w, hzw, hwx⟩, hxy, ?_⟩
      simpa [show k + 1 - (r + 1) - 1 = k - r - 1 by omega] using hya

private lemma reachIn_delVert_of_no_short_to_u {G : Digraph V} {u : V} :
    ∀ (k : ℕ) (x y : V), x ≠ u → y ≠ u → ReachIn G k x y →
      (∀ t : ℕ, 1 ≤ t → t < k → ¬ ReachIn G t x u) →
      ReachIn (delVert G u) k x y := by
  intro k
  induction k with
  | zero => intro x y _ _ h _; exact h
  | succ k ih =>
    intro x y hxu hyu ⟨w, hxw, hwy⟩ hno
    cases k with
    | zero =>
      change w = y at hwy
      subst hwy
      exact ⟨w, ⟨hxu, hyu, hxw⟩, rfl⟩
    | succ k' =>
      have hwu : w ≠ u := by
        intro heq
        subst heq
        exact hno 1 le_rfl (by omega) ⟨w, hxw, rfl⟩
      have hno' : ∀ t : ℕ, 1 ≤ t → t < k' + 1 → ¬ ReachIn G t w u := fun t ht1 htk hwt =>
        hno (t + 1) (by omega) (by omega) ⟨w, hxw, hwt⟩
      exact ⟨w, ⟨hxu, hwu, hxw⟩, ih w y hwu hyu hwy hno'⟩

/-- **Theorem A.1 (Part 1 — Exact 3-Way Single-Contraction Equivalence):**
For `q ≥ 1`, `QFree G q`, `u ≠ z`, and `¬ G.adj z u`, the following are equivalent:
1. `QFree (transferGraph G u z) q`;
2. Every `a ∈ I_G(u)` satisfies `dist_{G - u}(z, a) ≥ q` (`∀ 1 ≤ r < q, ¬ ReachIn (delVert G u) r z a`);
3. `∀ 1 ≤ r ≤ q, ¬ ReachIn G r z u` (equivalently `(q : ℕ∞) < dirDist G z u`). -/
theorem qFree_transferGraph_iff_dist_gt_q {G : Digraph V} {q : ℕ}
    (_hq : 1 ≤ q) (hQ : GaloisResidual.QFree G q) {u z : V} (huz : u ≠ z) (hzu : ¬ G.adj z u) :
    (GaloisResidual.QFree (transferGraph G u z) q ↔
      ∀ a : V, G.adj a u → ∀ r : ℕ, 1 ≤ r → r < q → ¬ ReachIn (delVert G u) r z a) ∧
    (GaloisResidual.QFree (transferGraph G u z) q ↔
      ∀ r : ℕ, 1 ≤ r → r ≤ q → ¬ ReachIn G r z u) ∧
    (GaloisResidual.QFree (transferGraph G u z) q ↔ (q : ℕ∞) < dirDist G z u) := by
  let G' := transferGraph G u z
  have h12 : GaloisResidual.QFree G' q →
      ∀ a : V, G.adj a u → ∀ r : ℕ, 1 ≤ r → r < q → ¬ ReachIn (delVert G u) r z a := by
    intro hQ' a hau r hr1 hrq hza
    have hau_ne : a ≠ u := fun h => G.loopless u (h ▸ hau)
    have haz_ne : a ≠ z := fun h => hzu (h ▸ hau)
    have hza' : ReachIn G' r z a := reachIn_mono (delVert_subdigraph_transferGraph G u z) hza
    have haz' : G'.adj a z := ⟨hau_ne, huz.symm, Or.inr ⟨rfl, haz_ne, hau⟩⟩
    exact hQ' (r + 1) (by omega) (by omega) ⟨z, hasDirWalk_snoc G' hza' haz'⟩
  have h23 : (∀ a : V, G.adj a u → ∀ r : ℕ, 1 ≤ r → r < q → ¬ ReachIn (delVert G u) r z a) →
      ∀ r : ℕ, 1 ≤ r → r ≤ q → ¬ ReachIn G r z u := by
    intro hgates
    by_contra hfail
    push Not at hfail
    have hex : ∃ r : ℕ, 1 ≤ r ∧ r ≤ q ∧ ReachIn G r z u := hfail
    let r₀ := Nat.find hex
    have hr₀ := Nat.find_spec hex
    have hr₀_ge2 : 2 ≤ r₀ := by
      by_contra hlt
      have hr1 : r₀ = 1 := by omega
      have h1 : ReachIn G 1 z u := hr1 ▸ hr₀.2.2
      rcases h1 with ⟨w, hzw, hwu⟩
      change w = u at hwu
      exact hzu (hwu ▸ hzw)
    obtain ⟨m, hm_eq⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r₀ ≠ 0)
    have hrm : ReachIn G (m + 1) z u := by
      have h : ReachIn G r₀ z u := hr₀.2.2
      rwa [hm_eq] at h
    rcases (hasDirWalk_succ_iff_snoc G z u m).1 hrm with ⟨a, hza, hau⟩
    have hau_ne : a ≠ u := fun h => G.loopless u (h ▸ hau)
    have hno_short : ∀ t : ℕ, 1 ≤ t → t < m → ¬ ReachIn G t z u := fun t ht1 htm hzt =>
      Nat.find_min hex (by omega : t < r₀) ⟨ht1, by omega, hzt⟩
    have hdel : ReachIn (delVert G u) m z a :=
      reachIn_delVert_of_no_short_to_u m z a huz.symm hau_ne hza hno_short
    exact hgates a hau m (by omega) (by omega) hdel
  have h31 : (∀ r : ℕ, 1 ≤ r → r ≤ q → ¬ ReachIn G r z u) → GaloisResidual.QFree G' q := by
    intro hno m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro hm1 hmq ⟨v₀, hcyc⟩
      by_cases hold : ReachIn G m v₀ v₀
      · exact hQ m hm1 hmq ⟨v₀, hold⟩
      · rcases reachIn_exists_new_arc' hcyc hold with ⟨r, a, b, hr, hv₀a, hab, hnab, hbv₀⟩
        have hb_eq_z : b = z := by
          rcases hab with ⟨_, _, h | ⟨hbz, _, _⟩⟩
          · exact absurd h hnab
          · exact hbz
        have hau : G.adj a u := by
          rcases hab with ⟨_, _, h | ⟨_, _, hau⟩⟩
          · exact absurd h hnab
          · exact hau
        rcases hb_eq_z with rfl
        have hza' : ReachIn G' (m - 1) b a := by
          have hcat := reachIn_trans hbv₀ hv₀a
          rwa [show m - r - 1 + r = m - 1 by omega] at hcat
        have hza_old : ReachIn G (m - 1) b a := by
          by_contra hnot_old
          rcases reachIn_exists_new_arc' hza' hnot_old with ⟨r₁, x, y, hr₁, hzx, hxy, hnxy, _⟩
          have hy_eq_z : y = b := by
            rcases hxy with ⟨_, _, h | ⟨hyz, _, _⟩⟩
            · exact absurd h hnxy
            · exact hyz
          have hxz : G'.adj x b := hy_eq_z ▸ hxy
          exact ih (r₁ + 1) (by omega) (by omega) (by omega) ⟨b, hasDirWalk_snoc G' hzx hxz⟩
        have hzu_m : ReachIn G m b u := by
          have hcat := hasDirWalk_snoc G hza_old hau
          rwa [show m - 1 + 1 = m by omega] at hcat
        exact hno m hm1 hmq hzu_m
  have h3dist : (∀ r : ℕ, 1 ≤ r → r ≤ q → ¬ ReachIn G r z u) ↔ (q : ℕ∞) < dirDist G z u := by
    rw [lt_iff_not_ge, dirDist_le_coe_iff]
    unfold ReachLe
    constructor
    · rintro h ⟨r, hrq, hrz⟩
      rcases Nat.eq_zero_or_pos r with rfl | hr1
      · exact huz.symm hrz
      · exact h r hr1 hrq hrz
    · intro h r _ hrq hrz
      exact h ⟨r, hrq, hrz⟩
  have hiff12 : GaloisResidual.QFree G' q ↔
      ∀ a : V, G.adj a u → ∀ r : ℕ, 1 ≤ r → r < q → ¬ ReachIn (delVert G u) r z a :=
    ⟨h12, fun h => h31 (h23 h)⟩
  have hiff13 : GaloisResidual.QFree G' q ↔ ∀ r : ℕ, 1 ≤ r → r ≤ q → ¬ ReachIn G r z u :=
    ⟨fun h => h23 (h12 h), h31⟩
  exact ⟨hiff12, hiff13, hiff13.trans h3dist⟩

/-- **Theorem A.1 (Part 2 — Multi-Gate Two-Step Girth-Preservation Corollary):**
If `u ∈ B`, `z ∉ B`, `I_G(u) ⊆ B`, and every exterior entry tail `p ∉ B` into `B` admits a
1-step or 2-step directed walk to `z` in `G`, then `transferGraph G u z` preserves `QFree q`. -/
theorem qFree_transferGraph_of_multiGate_twoStep {G : Digraph V} {q : ℕ}
    (hq : 1 ≤ q) (hQ : GaloisResidual.QFree G q) {B : Finset V} {u z : V}
    (huB : u ∈ B) (hzB : z ∉ B)
    (hu_in : ∀ a : V, G.adj a u → a ∈ B)
    (hgates : ∀ p b : V, p ∉ B → b ∈ B → G.adj p b → G.adj p z ∨ ReachIn G 2 p z) :
    GaloisResidual.QFree (transferGraph G u z) q := by
  have huz : u ≠ z := fun h => hzB (h ▸ huB)
  have hzu : ¬ G.adj z u := fun h => hzB (hu_in z h)
  rw [(qFree_transferGraph_iff_dist_gt_q hq hQ huz hzu).2.1]
  intro r hr1 hrq hwalk
  rcases reachIn_first_entry' hzB huB hwalk with ⟨t, p, b, ht, hpB, hbB, hzp, hpb, hbu⟩
  have hbu_ne : b ≠ u := fun h => hpB (hu_in p (h ▸ hpb))
  have ht2 : t + 2 ≤ r := by
    by_contra hlt
    have h0 : r - t - 1 = 0 := by omega
    rw [h0] at hbu
    exact hbu_ne hbu
  rcases hgates p b hpB hbB hpb with hpz1 | hpz2
  · exact hQ (t + 1) (by omega) (by omega) ⟨z, hasDirWalk_snoc G hzp hpz1⟩
  · exact hQ (t + 2) (by omega) (by omega) ⟨z, reachIn_trans hzp hpz2⟩

/-- **Theorem A.1 (Part 4 — Support-Minimal Directed Diameter `≤ q` Rigidity):**
Every vertex-minimal (`|V|` minimal) nonempty `QFree(q)` weighted counterexample `(G, w)`
(`|V| ≥ 2`, `w v ≥ 1`, `wOutDeg G w v ≥ δ`, `totalWeight w < M`) satisfies `dirDist G z u ≤ q`
for every ordered pair `z ≠ u` (and hence is strongly connected of directed diameter `≤ q`). -/
theorem minimal_counterexample_diam_le_q [Fintype V] [DecidableEq V]
    {G : Digraph V} {q : ℕ} (hq : 1 ≤ q) (hQ : GaloisResidual.QFree G q)
    (hcard : 2 ≤ Fintype.card V)
    {w : V → ℝ} (hw : ∀ v : V, (1 : ℝ) ≤ w v)
    {δ M : ℝ} (hdeg : ∀ v : V, δ ≤ wOutDeg G w v)
    (hfail : totalWeight w < M)
    (hmin : ∀ (m : ℕ), 0 < m → m < Fintype.card V →
      ∀ (H : Digraph (Fin m)) (wH : Fin m → ℝ),
        GaloisResidual.QFree H q → (∀ x, (1 : ℝ) ≤ wH x) → (∀ x, δ ≤ wOutDeg H wH x) →
        M ≤ totalWeight wH) :
    (∀ z u : V, z ≠ u → dirDist G z u ≤ (q : ℕ∞)) ∧
    G.IsStronglyConnected := by
  have hdiam : ∀ z u : V, z ≠ u → dirDist G z u ≤ (q : ℕ∞) := by
    intro z u hzu_ne
    by_contra hgt
    have hlt : (q : ℕ∞) < dirDist G z u := lt_of_not_ge hgt
    have hno_adj : ¬ G.adj z u := by
      intro hadj
      have hle : dirDist G z u ≤ (1 : ℕ∞) :=
        dirDist_le_of_hasDirWalk G (k := 1) ⟨u, hadj, rfl⟩
      have h1q : (1 : ℕ∞) ≤ (q : ℕ∞) := by exact_mod_cast hq
      exact hgt (le_trans hle h1q)
    let G' := transferGraph G u z
    let w' := transferWeight w u z
    have hQ' : GaloisResidual.QFree G' q :=
      (qFree_transferGraph_iff_dist_gt_q hq hQ hzu_ne.symm hno_adj).2.2.mpr hlt
    let S : Finset V := Finset.univ.erase u
    have hScard : S.card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]
    let e : Fin S.card ≃ {v : V // v ∈ S} :=
      (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let H : Digraph (Fin S.card) := (G'.induce S).comap e
    let wH : Fin S.card → ℝ := fun i => w' (e i).1
    have hQH : GaloisResidual.QFree H q := qFree_comap' _ e (DegeneratePeeling.qFree_induce hQ' S)
    have hwH : ∀ i : Fin S.card, (1 : ℝ) ≤ wH i := fun i =>
      one_le_transferWeight hw u z (e i).1
    have hdegH : ∀ i : Fin S.card, δ ≤ wOutDeg H wH i := by
      intro i
      have hi_ne : (e i).1 ≠ u := (Finset.mem_erase.1 (e i).2).1
      have hdeg_eq : wOutDeg H wH i = wOutDeg G' w' (e i).1 := by
        unfold wOutDeg wSet
        refine Finset.sum_bij (fun j _ => (e j).1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro j hj
          rcases H.mem_outN.1 hj with ⟨k, hk, hkj⟩
          rw [Finset.mem_singleton] at hk
          subst hk
          exact G'.mem_outN.2 ⟨(e k).1, Finset.mem_singleton_self _, hkj⟩
        · intro a _ b _ hab
          exact e.injective (Subtype.ext hab)
        · intro y hy
          rcases G'.mem_outN.1 hy with ⟨x, hx, hxy⟩
          rw [Finset.mem_singleton] at hx
          subst hx
          have hy_ne : y ≠ u := fun heq => transferGraph_no_in (heq ▸ hxy)
          have hyS : y ∈ S := Finset.mem_erase.2 ⟨hy_ne, Finset.mem_univ y⟩
          refine ⟨e.symm ⟨y, hyS⟩, ?_, by simp⟩
          refine H.mem_outN.2 ⟨i, Finset.mem_singleton_self i, ?_⟩
          change G'.adj (e i).1 (e (e.symm ⟨y, hyS⟩)).1
          simpa using hxy
      rw [hdeg_eq]
      exact le_trans (hdeg (e i).1)
        (wOutDeg_le_transfer G (fun v => le_trans zero_le_one (hw v)) hzu_ne.symm hno_adj hi_ne)
    have htotH : totalWeight wH = totalWeight w := by
      calc totalWeight wH
          = ∑ x : {v : V // v ∈ S}, w' x.1 := Equiv.sum_comp e (fun x : {v : V // v ∈ S} => w' x.1)
        _ = wSet w' S := by unfold wSet; rw [Finset.univ_eq_attach, Finset.sum_attach S w']
        _ = wSet w Finset.univ := by
            have hS_eq : S = @Finset.erase V (fun a b => Classical.propDecidable (a = b)) Finset.univ u := by
              ext x; simp [S]
            rw [hS_eq]
            exact wSet_transfer_erase_eq w (Finset.mem_univ u) (Finset.mem_univ z) hzu_ne.symm
        _ = totalWeight w := rfl
    have hM_le := hmin S.card (by omega) (by omega) H wH hQH hwH hdegH
    linarith
  refine ⟨hdiam, fun z u => ?_⟩
  by_cases hzu : z = u
  · subst hzu; exact Relation.ReflTransGen.refl
  · rcases (dirDist_le_coe_iff G).1 (hdiam z u hzu) with ⟨r, hrq, hwalk⟩
    clear hdiam hzu hrq
    induction r generalizing z with
    | zero =>
      change z = u at hwalk
      subst hwalk
      exact Relation.ReflTransGen.refl
    | succ r ih =>
      rcases hwalk with ⟨w, hzw, hwu⟩
      exact Relation.ReflTransGen.head hzw (ih w hwu)

end TheoremA1

/-! ## Section 2: Theorems A.2 & A.3 — Prefix Acyclicity, Disjoint-Packing Trap Charge (`N_pack`), & Zero-Table Trap-Free Second-Subdiagonal Order (`0 < δ ≤ q + 2`) -/

section SecondSubdiagonalPacking

variable {V : Type*} [Fintype V]

/-- **Lemma A.2a (`backBall_card_le_q_of_lt_succ_succ` — Prefix Acyclicity at `δ ≤ q + 2`):**
Whenever `X` is sourceless in `G[X]`, `γ ≤ q - 1`, `QFree G q` (`q ≥ 2`), and
`(backBall G X c γ).card ≤ q + 1`, EVERY strict backward prefix satisfies
`(backBall G X c (h - 1)).card ≤ q` for all `1 ≤ h ≤ γ`. -/
theorem backBall_card_le_q_of_lt_succ_succ
    {G : Digraph V} {X : Finset V} {q γ h : ℕ} {c : V}
    (hq : 2 ≤ q) (hγ : γ ≤ q - 1) (hh1 : 1 ≤ h) (hhγ : h ≤ γ)
    (hQ : GaloisResidual.QFree G q) (hc : c ∈ X)
    (hpred : ∀ v ∈ X, ∃ p ∈ X, G.adj p v)
    (hcard : (backBall G X c γ).card ≤ q + 1) :
    (backBall G X c (h - 1)).card ≤ q := by
  by_contra hgt
  push Not at hgt
  let B : Finset V := backBall G X c (h - 1)
  have hB_gt : q < B.card := hgt
  have hB_sub_h : B ⊆ backBall G X c h := backBall_mono G X c (by omega)
  have hh_sub_γ : backBall G X c h ⊆ backBall G X c γ := backBall_mono G X c hhγ
  have hB_card_le : B.card ≤ q + 1 :=
    le_trans (Finset.card_le_card (Subset.trans hB_sub_h hh_sub_γ)) hcard
  have hB_card_eq : B.card = q + 1 := by omega
  have hBh_card_le : (backBall G X c h).card ≤ q + 1 :=
    le_trans (Finset.card_le_card hh_sub_γ) hcard
  have hB_eq_h : B = backBall G X c h :=
    Finset.eq_of_subset_of_card_le hB_sub_h (by omega)
  have hB_closed : ∀ v ∈ B, ∀ p ∈ X, G.adj p v → p ∈ B := by
    intro v hv p hpX hpv
    have hph : p ∈ backBall G X c h := by
      have hh_eq : h = (h - 1) + 1 := by omega
      rw [hh_eq]
      exact mem_backBall_succ_of_adj hpX hv hpv
    rwa [← hB_eq_h] at hph
  have hB_nosrc : ∀ v ∈ B, ∃ p ∈ B, G.adj p v := by
    intro v hv
    rcases hpred v (backBall_subset G X c (h - 1) hv) with ⟨p, hpX, hpv⟩
    exact ⟨p, hB_closed v hv p hpX hpv, hpv⟩
  have hB_ne : B.Nonempty := ⟨c, mem_backBall_of_mem_X hc (h - 1)⟩
  rcases (isDirCycleSet_of_no_source_card_le_succ hQ hB_ne (by omega) hB_nosrc).2 with
    ⟨_, hcardB, f, hinj, hmem, hadj⟩
  rcases isDirCycleSet_surj hcardB hinj hmem (mem_backBall_of_mem_X hc (h - 1)) with ⟨i₀, hi₀⟩
  have huniq_pred : ∀ (j : Fin (q + 1)) (p : V), p ∈ X → G.adj p (f j) →
      p = f ⟨(j.1 + q) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ := by
    intro j p hpX hpj
    have hpB : p ∈ B := hB_closed (f j) (hmem j) p hpX hpj
    rcases isDirCycleSet_surj hcardB hinj hmem hpB with ⟨i, rfl⟩
    have hch := isDirCycleSet_chordless hQ hadj hpj
    congr 1
    apply Fin.ext
    change i.1 = (j.1 + q) % (q + 1)
    rw [hch, Nat.mod_add_mod, show i.1 + 1 + q = i.1 + (q + 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have hreach_form : ∀ t : ℕ, t ≤ h - 1 → ∀ x ∈ backBall G X c t,
      ∃ r : ℕ, r ≤ t ∧ x = f ⟨(i₀.1 + r * q) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ := by
    intro t
    induction t with
    | zero =>
      intro _ x hx
      have hxc : x = c := (mem_backBall_zero.1 hx).2
      refine ⟨0, le_rfl, ?_⟩
      rw [hxc, ← hi₀]
      congr 1; apply Fin.ext; simp [Nat.mod_eq_of_lt i₀.2]
    | succ t ih =>
      intro ht x hx
      unfold backBall at hx
      rcases Finset.mem_union.1 hx with hprev | hnew
      · rcases ih (by omega) x hprev with ⟨r, hrt, rfl⟩
        exact ⟨r, by omega, rfl⟩
      · rcases Finset.mem_inter.1 hnew with ⟨hin, hxX⟩
        rcases G.mem_inN.1 hin with ⟨y, hy, hxy⟩
        rcases ih (by omega) y hy with ⟨r, hrt, rfl⟩
        have hpx := huniq_pred ⟨(i₀.1 + r * q) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ x hxX hxy
        refine ⟨r + 1, by omega, ?_⟩
        rw [hpx]
        congr 1; apply Fin.ext
        change ((i₀.1 + r * q) % (q + 1) + q) % (q + 1) = (i₀.1 + (r + 1) * q) % (q + 1)
        rw [Nat.mod_add_mod, show i₀.1 + r * q + q = i₀.1 + (r + 1) * q by ring]
  let img : Finset V :=
    (Finset.range h).image (fun r => f ⟨(i₀.1 + r * q) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩)
  have hB_sub_img : B ⊆ img := by
    intro x hx
    rcases hreach_form (h - 1) le_rfl x hx with ⟨r, hrt, rfl⟩
    exact Finset.mem_image.2 ⟨r, Finset.mem_range.2 (by omega), rfl⟩
  have hle : B.card ≤ h := by
    calc B.card ≤ img.card := Finset.card_le_card hB_sub_img
      _ ≤ (Finset.range h).card := Finset.card_image_le
      _ = h := Finset.card_range h
  omega

/-- Trap deficit `λ_T = 2 * δ - w(T ∪ O_G(T))`. -/
noncomputable def trapDeficit (G : Digraph V) (w : V → ℝ) (δ : ℝ) (T : Finset V) : ℝ :=
  2 * δ - wSet w (T ∪ G.outN T)

lemma union_outN_eq_union_outBoundary (G : Digraph V) (T : Finset V) :
    T ∪ G.outN T = T ∪ outBoundary G T := by
  ext y
  simp only [Finset.mem_union, Digraph.mem_outN, mem_outBoundary]
  by_cases hy : y ∈ T <;> simp [hy]

lemma trapDeficit_eq_cycleCharge (G : Digraph V) (w : V → ℝ) (δ : ℝ) (T : Finset V) :
    trapDeficit G w δ T = cycleCharge G w δ T := by
  unfold trapDeficit cycleCharge
  rw [union_outN_eq_union_outBoundary]
  have hdisj : Disjoint T (outBoundary G T) := by
    rw [Finset.disjoint_left]
    intro x hx hB
    exact (mem_outBoundary.1 hB).1 hx
  unfold wSet
  rw [Finset.sum_union hdisj]
  ring

/-- Higher-excess light trap predicate `IsLightTrap2 G w q δ T` (`q + 1 ≤ |T| ≤ q + 2`,
sourceless and sink-free in `G[T]`, `∀ x ∈ T, δ ≤ wOutDeg G w x`, and `0 < trapDeficit G w δ T`). -/
def IsLightTrap2 (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) (T : Finset V) : Prop :=
  q + 1 ≤ T.card ∧ T.card ≤ q + 2 ∧
    (∀ x ∈ T, (∃ p ∈ T, G.adj p x) ∧ (∃ y ∈ T, G.adj x y)) ∧
    (∀ x ∈ T, δ ≤ wOutDeg G w x) ∧
    0 < trapDeficit G w δ T

/-- Valid pairwise-disjoint trap packings inside `S`. -/
noncomputable def validTrapPackings (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) (S : Finset V) :
    Finset (Finset (Finset V)) :=
  (S.powerset.filter (fun T => IsLightTrap2 G w q δ T)).powerset.filter
    (fun P => (P : Set (Finset V)).PairwiseDisjoint id)

lemma empty_mem_validTrapPackings (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) (S : Finset V) :
    (∅ : Finset (Finset V)) ∈ validTrapPackings G w q δ S := by
  simp [validTrapPackings]

/-- **Disjoint-Packing Trap Charge `packTrapCharge` (`N_pack`):**
Maximum total trap deficit over all pairwise-disjoint families of `IsLightTrap2` subsets in `S`. -/
noncomputable def packTrapCharge (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) (S : Finset V) : ℝ :=
  (validTrapPackings G w q δ S).sup' ⟨∅, empty_mem_validTrapPackings G w q δ S⟩
    (fun P => ∑ T ∈ P, trapDeficit G w δ T)

lemma packTrapCharge_nonneg (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) (S : Finset V) :
    0 ≤ packTrapCharge G w q δ S := by
  have h : (∑ T ∈ (∅ : Finset (Finset V)), trapDeficit G w δ T) ≤
      packTrapCharge G w q δ S :=
    Finset.le_sup' (f := fun P => ∑ T ∈ P, trapDeficit G w δ T)
      (empty_mem_validTrapPackings G w q δ S)
  rwa [Finset.sum_empty] at h

@[simp]
lemma packTrapCharge_empty (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) :
    packTrapCharge G w q δ ∅ = 0 := by
  apply le_antisymm _ (packTrapCharge_nonneg G w q δ ∅)
  refine Finset.sup'_le _ _ fun P hP => ?_
  have hP_emp : P = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro T hTP
    have hT := (Finset.mem_powerset.1 (Finset.mem_filter.1 hP).1) hTP
    rcases Finset.mem_filter.1 hT with ⟨hsub, hL⟩
    rw [Finset.mem_powerset, Finset.subset_empty] at hsub
    subst hsub
    have := hL.1
    simp at this
  rw [hP_emp, Finset.sum_empty]

lemma packTrapCharge_mono (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ) {S₁ S₂ : Finset V}
    (h : S₁ ⊆ S₂) :
    packTrapCharge G w q δ S₁ ≤ packTrapCharge G w q δ S₂ := by
  refine Finset.sup'_le _ _ fun P hP => ?_
  refine Finset.le_sup' (f := fun P => ∑ T ∈ P, trapDeficit G w δ T) ?_
  rcases Finset.mem_filter.1 hP with ⟨hPsub, hPdisj⟩
  refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun T hTP => ?_, hPdisj⟩
  rcases Finset.mem_filter.1 (Finset.mem_powerset.1 hPsub hTP) with ⟨hTS, hL⟩
  exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Subset.trans (Finset.mem_powerset.1 hTS) h), hL⟩

lemma packTrapCharge_restrictOut (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ)
    {X S : Finset V} (hSX : S ⊆ X) :
    packTrapCharge (restrictOut G X) w q δ S = packTrapCharge G w q δ S := by
  have hT_eq : ∀ T : Finset V, T ⊆ S →
      (T ∪ (restrictOut G X).outN T = T ∪ G.outN T) ∧
      (trapDeficit (restrictOut G X) w δ T = trapDeficit G w δ T) ∧
      (IsLightTrap2 (restrictOut G X) w q δ T ↔ IsLightTrap2 G w q δ T) := by
    intro T hTS
    have hTX : T ⊆ X := Subset.trans hTS hSX
    have hU : T ∪ (restrictOut G X).outN T = T ∪ G.outN T := by
      ext y
      simp only [Finset.mem_union, Digraph.mem_outN, restrictOut]
      constructor
      · rintro (hy | ⟨x, hxT, _, hxy⟩)
        · exact Or.inl hy
        · exact Or.inr ⟨x, hxT, hxy⟩
      · rintro (hy | ⟨x, hxT, hxy⟩)
        · exact Or.inl hy
        · exact Or.inr ⟨x, hxT, hTX hxT, hxy⟩
    have hdef : trapDeficit (restrictOut G X) w δ T = trapDeficit G w δ T := by
      unfold trapDeficit; rw [hU]
    have hdeg_iff : (∀ x ∈ T, δ ≤ wOutDeg (restrictOut G X) w x) ↔ ∀ x ∈ T, δ ≤ wOutDeg G w x := by
      constructor <;> intro h x hx
      · rw [← restrictOut_wOutDeg_of_mem G X w (hTX hx)]; exact h x hx
      · rw [restrictOut_wOutDeg_of_mem G X w (hTX hx)]; exact h x hx
    have hss_iff :
        (∀ x ∈ T, (∃ p ∈ T, (restrictOut G X).adj p x) ∧ (∃ y ∈ T, (restrictOut G X).adj x y)) ↔
        (∀ x ∈ T, (∃ p ∈ T, G.adj p x) ∧ (∃ y ∈ T, G.adj x y)) := by
      constructor <;> intro h x hx <;> rcases h x hx with ⟨⟨p, hp, hpx⟩, ⟨y, hy, hxy⟩⟩
      · exact ⟨⟨p, hp, hpx.2⟩, ⟨y, hy, hxy.2⟩⟩
      · exact ⟨⟨p, hp, hTX hp, hpx⟩, ⟨y, hy, hTX hx, hxy⟩⟩
    refine ⟨hU, hdef, ?_⟩
    unfold IsLightTrap2
    rw [hss_iff, hdeg_iff, hdef]
  have hpack_eq : validTrapPackings (restrictOut G X) w q δ S = validTrapPackings G w q δ S := by
    unfold validTrapPackings
    congr 2
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun ⟨hTS, hL⟩ => ⟨hTS, (hT_eq T hTS).2.2.1 hL⟩,
      fun ⟨hTS, hL⟩ => ⟨hTS, (hT_eq T hTS).2.2.2 hL⟩⟩
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun P hP => ?_
    have hP' : P ∈ validTrapPackings G w q δ S := hpack_eq ▸ hP
    have hsum : ∑ T ∈ P, trapDeficit (restrictOut G X) w δ T = ∑ T ∈ P, trapDeficit G w δ T := by
      refine Finset.sum_congr rfl fun T hTP => ?_
      have hTS := Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hP').1 hTP)).1
      exact (hT_eq T hTS).2.1
    rw [hsum]
    exact Finset.le_sup' (f := fun P => ∑ T ∈ P, trapDeficit G w δ T) hP'
  · refine Finset.sup'_le _ _ fun P hP => ?_
    have hP' : P ∈ validTrapPackings (restrictOut G X) w q δ S := hpack_eq.symm ▸ hP
    have hsum : ∑ T ∈ P, trapDeficit G w δ T = ∑ T ∈ P, trapDeficit (restrictOut G X) w δ T := by
      refine Finset.sum_congr rfl fun T hTP => ?_
      have hTS := Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hP).1 hTP)).1
      exact ((hT_eq T hTS).2.1).symm
    rw [hsum]
    exact Finset.le_sup' (f := fun P => ∑ T ∈ P, trapDeficit (restrictOut G X) w δ T) hP'

lemma packTrapCharge_disjoint_insert_le (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ)
    {R S' X : Finset V} (hRX : R ⊆ X) (hS'X : S' ⊆ X) (hdisj : Disjoint R S')
    (hLR : IsLightTrap2 G w q δ R) :
    trapDeficit G w δ R + packTrapCharge G w q δ S' ≤ packTrapCharge G w q δ X := by
  have hR_ne : R.Nonempty := Finset.card_pos.1 (by have := hLR.1; omega)
  rw [← le_sub_iff_add_le']
  refine Finset.sup'_le _ _ fun P hP => ?_
  rw [le_sub_iff_add_le']
  rcases Finset.mem_filter.1 hP with ⟨hPsub, hPdisj⟩
  have hR_disj_all : ∀ T ∈ P, Disjoint R T := fun T hTP => by
    have hTS' : T ⊆ S' :=
      Finset.mem_powerset.1 (Finset.mem_filter.1 (Finset.mem_powerset.1 hPsub hTP)).1
    exact Disjoint.mono_right hTS' hdisj
  have hR_not_P : R ∉ P := fun hRP => by
    rcases hR_ne with ⟨x, hxR⟩
    exact Finset.disjoint_left.1 (hR_disj_all R hRP) hxR hxR
  have hins_mem : insert R P ∈ validTrapPackings G w q δ X := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun T hT => ?_, ?_⟩
    · rcases Finset.mem_insert.1 hT with rfl | hTP
      · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hRX, hLR⟩
      · rcases Finset.mem_filter.1 (Finset.mem_powerset.1 hPsub hTP) with ⟨hTS', hLT⟩
        exact Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 (Subset.trans (Finset.mem_powerset.1 hTS') hS'X), hLT⟩
    · intro T₁ hT₁ T₂ hT₂ hne
      rcases Finset.mem_insert.1 hT₁ with rfl | hT₁P <;>
      rcases Finset.mem_insert.1 hT₂ with rfl | hT₂P
      · exact (hne rfl).elim
      · exact hR_disj_all T₂ hT₂P
      · exact (hR_disj_all T₁ hT₁P).symm
      · exact hPdisj hT₁P hT₂P hne
  have hle := Finset.le_sup' (f := fun Q => ∑ T ∈ Q, trapDeficit G w δ T) hins_mem
  rwa [Finset.sum_insert hR_not_P] at hle

lemma trapDeficit_le_packTrapCharge (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ)
    {R S : Finset V} (hRS : R ⊆ S) (hLR : IsLightTrap2 G w q δ R) :
    trapDeficit G w δ R ≤ packTrapCharge G w q δ S := by
  have h := packTrapCharge_disjoint_insert_le G w q δ hRS (Finset.empty_subset S)
    (Finset.disjoint_empty_right R) hLR
  simpa using h

lemma packTrapCharge_eq_zero_of_no_lightTrap2 (G : Digraph V) (w : V → ℝ) (q : ℕ) (δ : ℝ)
    (S : Finset V) (hno : ∀ T : Finset V, ¬ IsLightTrap2 G w q δ T) :
    packTrapCharge G w q δ S = 0 := by
  apply le_antisymm _ (packTrapCharge_nonneg G w q δ S)
  refine Finset.sup'_le _ _ fun P hP => ?_
  have hP_emp : P = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro T hTP
    exact hno T (Finset.mem_filter.1 (Finset.mem_powerset.1 (Finset.mem_filter.1 hP).1 hTP)).2
  rw [hP_emp, Finset.sum_empty]

/-- **Lemma A.2c (Universal Union-Mass Monotonicity — All `δ > 0`, Zero Common-Exit Hypothesis):**
For any `w ≥ 0`, `u ≠ z`, `¬ G.adj z u`, and any `T ⊆ V \ {u}`,
`w(T ∪ O_G(T)) ≤ w'(T ∪ O_{G'}(T))` and hence `trapDeficit G' w' δ T ≤ trapDeficit G w δ T`. -/
theorem wSet_union_outN_le_transfer (G : Digraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    {u z : V} (huz : u ≠ z) (hzu : ¬ G.adj z u) {T : Finset V} (huT : u ∉ T) :
    wSet w (T ∪ G.outN T) ≤
      wSet (transferWeight w u z) (T ∪ (transferGraph G u z).outN T) := by
  let G' := transferGraph G u z
  let w' := transferWeight w u z
  let U : Finset V := T ∪ G.outN T
  let U' : Finset V := T ∪ G'.outN T
  have hw'_nn : ∀ v, 0 ≤ w' v := fun v => by
    dsimp only [w', transferWeight]
    split_ifs <;> linarith [hw v, hw u, hw z]
  have hsub_ne : ∀ x ∈ U, x ≠ u → x ∈ U' := by
    intro x hxU hxu
    rcases Finset.mem_union.1 hxU with hxT | hxO
    · exact Finset.mem_union_left _ hxT
    · rcases G.mem_outN.1 hxO with ⟨a, haT, hax⟩
      have hau : a ≠ u := fun h => huT (h ▸ haT)
      exact Finset.mem_union_right _ (G'.mem_outN.2 ⟨a, haT, ⟨hau, hxu, Or.inl hax⟩⟩)
  by_cases huU : u ∈ U
  · have huO : u ∈ G.outN T := (Finset.mem_union.1 huU).resolve_left huT
    rcases G.mem_outN.1 huO with ⟨a, haT, hau⟩
    have ha_ne_u : a ≠ u := fun h => huT (h ▸ haT)
    have ha_ne_z : a ≠ z := fun h => hzu (h ▸ hau)
    have hzU' : z ∈ U' :=
      Finset.mem_union_right _ (G'.mem_outN.2 ⟨a, haT, ⟨ha_ne_u, huz.symm, Or.inr ⟨rfl, ha_ne_z, hau⟩⟩⟩)
    have hsub : (insert z U).erase u ⊆ U' := by
      intro x hx
      rcases Finset.mem_erase.1 hx with ⟨hxu, hxins⟩
      rcases Finset.mem_insert.1 hxins with rfl | hxU
      · exact hzU'
      · exact hsub_ne x hxU hxu
    calc wSet w U
        ≤ wSet w (insert z U) :=
          DegeneratePeeling.wSet_mono (Finset.subset_insert z U) (fun v _ => hw v)
      _ = wSet w' ((insert z U).erase u) :=
          (wSet_transfer_erase_eq w (Finset.mem_insert_of_mem huU) (Finset.mem_insert_self z U) huz).symm
      _ ≤ wSet w' U' := DegeneratePeeling.wSet_mono hsub (fun v _ => hw'_nn v)
  · have hsub : U ⊆ U' := fun x hx => hsub_ne x hx (fun h => huU (h ▸ hx))
    calc wSet w U
        ≤ wSet w' U := Finset.sum_le_sum fun x hx =>
          transferWeight_ge_of_ne hw (fun h => huU (h ▸ hx))
      _ ≤ wSet w' U' := DegeneratePeeling.wSet_mono hsub (fun v _ => hw'_nn v)

lemma trapDeficit_transfer_le (G : Digraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (δ : ℝ)
    {u z : V} (huz : u ≠ z) (hzu : ¬ G.adj z u) {T : Finset V} (huT : u ∉ T) :
    trapDeficit (transferGraph G u z) (transferWeight w u z) δ T ≤ trapDeficit G w δ T := by
  unfold trapDeficit
  linarith [wSet_union_outN_le_transfer G hw huz hzu huT]

omit [Fintype V] in
private lemma reachInOn_trans' {G : Digraph V} {T : Finset V} {k₁ k₂ : ℕ} {x y z : V}
    (h1 : ReachInOn G T k₁ x y) (h2 : ReachInOn G T k₂ y z) :
    ReachInOn G T (k₁ + k₂) x z := by
  induction k₁ generalizing x with
  | zero =>
    rcases h1 with ⟨_, rfl⟩
    simpa using h2
  | succ k₁ ih =>
    rcases h1 with ⟨hxT, w, hxw, hwy⟩
    have hrew : k₁ + 1 + k₂ = (k₁ + k₂) + 1 := by omega
    rw [hrew]
    exact ⟨hxT, w, hxw, ih hwy⟩

omit [Fintype V] in
/-- Extract a simple directed path `t : Fin (L + 1) → V` inside `T` from a shortest `ReachInOn` walk. -/
private lemma exists_simple_path_in_finset {G : Digraph V} {T : Finset V} {z a : V}
    (hzT : z ∈ T) (haT : a ∈ T) (hreach : ∃ k : ℕ, ReachInOn G T k z a) :
    ∃ (L : ℕ) (t : Fin (L + 1) → V),
      Function.Injective t ∧ t ⟨0, Nat.succ_pos L⟩ = z ∧ t ⟨L, Nat.lt_succ_self L⟩ = a ∧
      (∀ i : Fin (L + 1), t i ∈ T) ∧
      (∀ i : ℕ, (hi : i < L) → G.adj (t ⟨i, by omega⟩) (t ⟨i + 1, by omega⟩)) := by
  let L : ℕ := Nat.find hreach
  have hL : ReachInOn G T L z a := Nat.find_spec hreach
  have hwalk_fun : ∀ (k : ℕ) (x y : V), ReachInOn G T k x y → x ∈ T → y ∈ T →
      ∃ f : Fin (k + 1) → V, f ⟨0, Nat.succ_pos k⟩ = x ∧ f ⟨k, Nat.lt_succ_self k⟩ = y ∧
        (∀ i : Fin (k + 1), f i ∈ T) ∧
        (∀ i : ℕ, (hi : i < k) → G.adj (f ⟨i, by omega⟩) (f ⟨i + 1, by omega⟩)) := by
    intro k
    induction k with
    | zero =>
      intro x y hxy hxT _
      rcases hxy with ⟨_, hxy⟩
      refine ⟨fun _ => x, rfl, hxy, fun _ => hxT, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      intro x y ⟨_, w, hxw, hwy⟩ hxT hyT
      have hwT : w ∈ T := by
        cases k with
        | zero => exact hwy.1
        | succ _ => exact hwy.1
      rcases ih w y hwy hwT hyT with ⟨g, hg0, hgk, hgT, hgadj⟩
      refine ⟨fun i => if h0 : i.1 = 0 then x else g ⟨i.1 - 1, by omega⟩, by simp, ?_, ?_, ?_⟩
      · simp [hgk]
      · intro i
        dsimp only
        split_ifs with h0
        · exact hxT
        · exact hgT _
      · intro i hi
        dsimp only
        by_cases h0 : i = 0
        · subst h0
          simp only [↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
          exact hg0.symm ▸ hxw
        · have hi' : i - 1 < k := by omega
          have heq : i + 1 - 1 = (i - 1) + 1 := by omega
          simp only [h0, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, heq]
          exact hgadj (i - 1) hi'
  rcases hwalk_fun L z a hL hzT haT with ⟨t, ht0, htL, htT, htadj⟩
  have hsubwalk : ∀ (p q : ℕ) (hp : p ≤ q) (hq : q ≤ L),
      ReachInOn G T (q - p) (t ⟨p, by omega⟩) (t ⟨q, by omega⟩) := by
    intro p q hp hq
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [Nat.add_sub_cancel_left]
    induction d generalizing p with
    | zero => exact ⟨htT ⟨p, by omega⟩, rfl⟩
    | succ d ih =>
      have hpL : p < L := by omega
      have hstep : G.adj (t ⟨p, by omega⟩) (t ⟨p + 1, by omega⟩) := htadj p hpL
      have hrest := ih (p + 1) (by omega) (by omega)
      have hrew : p + (d + 1) = p + 1 + d := by omega
      exact ⟨htT ⟨p, by omega⟩, t ⟨p + 1, by omega⟩, hstep, by
        simpa only [hrew] using hrest⟩
  have hinj : Function.Injective t := by
    intro i j hij
    by_contra hne
    have hlt : i.1 < j.1 ∨ j.1 < i.1 := by
      have : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      omega
    have hcut : ∀ (a' b' : Fin (L + 1)), a'.1 < b'.1 → t a' = t b' → False := by
      intro a' b' hab htab
      have h1 : ReachInOn G T a'.1 z (t a') := by
        have h := hsubwalk 0 a'.1 (Nat.zero_le _) (by omega)
        rwa [Nat.sub_zero, ht0] at h
      have h2 : ReachInOn G T (L - b'.1) (t b') a := by
        have h := hsubwalk b'.1 L (by omega) le_rfl
        rwa [htL] at h
      rw [htab] at h1
      have hshort : ReachInOn G T (a'.1 + (L - b'.1)) z a := reachInOn_trans' h1 h2
      exact Nat.find_min hreach (by omega : a'.1 + (L - b'.1) < L) hshort
    rcases hlt with h | h
    · exact hcut i j h hij
    · exact hcut j i h hij.symm
  exact ⟨L, t, hinj, ht0, htL, htT, htadj⟩

/-- **Lemma A.2d (Complete Case-B Exclusion & Disjoint-Packing Monotonicity at `0 < δ ≤ q + 2`):**
Under either a subdigraph transfer (`Subdigraph G' G`, Steps 4 & 5) or a two-step single-entry
transfer (Step 8), every `IsLightTrap2 G' w' q δ T` inside `S ⊆ V \ {u}` already satisfies
`IsLightTrap2 G w q δ T` with `trapDeficit G' w' δ T ≤ trapDeficit G w δ T`, and consequently
`packTrapCharge G' w' q δ S ≤ packTrapCharge G w q δ S`. -/
theorem packTrapCharge_transfer_le {G : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQ : GaloisResidual.QFree G q)
    {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ} (hδ_le : δ ≤ ((q + 2 : ℕ) : ℝ))
    {u z : V} (huz : u ≠ z) (hzu : ¬ G.adj z u)
    {S : Finset V} (huS : u ∉ S) (hdeg : ∀ x ∈ S, δ ≤ wOutDeg G w x)
    (hcase : Subdigraph (transferGraph G u z) G ∨
      ∃ (B : Finset V) (p y : V),
        u ∈ B ∧ z ∉ B ∧ (∀ a : V, G.adj a u → a ∈ B) ∧
        p ∉ B ∧ (∀ a b : V, a ∉ B → b ∈ B → G.adj a b → a = p) ∧
        y ∈ B ∧ y ≠ u ∧ G.adj p y ∧ G.adj y z) :
    packTrapCharge (transferGraph G u z) (transferWeight w u z) q δ S ≤
      packTrapCharge G w q δ S := by
  let G' := transferGraph G u z
  let w' := transferWeight w u z
  have hw0 : ∀ v, 0 ≤ w v := fun v => le_trans zero_le_one (hw v)
  have hQ' : GaloisResidual.QFree G' q := by
    rcases hcase with hsub | ⟨B, p, y, _, hzB, hu_in, _, hB_entry, _, _, hpy, hyz⟩
    · exact qFree_mono hsub hQ
    · exact qFree_transfer_of_single_entry hQ hzB hu_in hB_entry ⟨y, hpy, ⟨z, hyz, rfl⟩⟩
  have htrap_keep : ∀ T : Finset V, T ⊆ S → IsLightTrap2 G' w' q δ T →
      IsLightTrap2 G w q δ T ∧ trapDeficit G' w' δ T ≤ trapDeficit G w δ T := by
    intro T hTS hLT'
    have huT : u ∉ T := fun h => huS (hTS h)
    have hdef_le : trapDeficit G' w' δ T ≤ trapDeficit G w δ T :=
      trapDeficit_transfer_le G hw0 δ huz hzu huT
    have hdef_pos : 0 < trapDeficit G w δ T := lt_of_lt_of_le hLT'.2.2.2.2 hdef_le
    -- If every internal arc of `G'[T]` is already in `G`, done immediately.
    by_cases hall_old : ∀ a ∈ T, ∀ b ∈ T, G'.adj a b → G.adj a b
    · refine ⟨⟨hLT'.1, hLT'.2.1, ?_, fun x hx => hdeg x (hTS hx), hdef_pos⟩, hdef_le⟩
      intro x hx
      rcases hLT'.2.2.1 x hx with ⟨⟨p, hp, hpx⟩, ⟨y, hy, hxy⟩⟩
      exact ⟨⟨p, hp, hall_old p hp x hx hpx⟩, ⟨y, hy, hall_old x hx y hy hxy⟩⟩
    · exfalso
      push Not at hall_old
      rcases hall_old with ⟨a, haT, b, hbT, hab', hnab⟩
      rcases hcase with hsub | ⟨B, p, y, huB, hzB, hu_in, hp_notB, hB_entry, hyB, hyu, hpy, hyz⟩
      · exact hnab (hsub a b hab')
      · -- `a →_{G'} b` is genuinely new, so `b = z` and `G.adj a u` (hence `a ∈ B`).
        have hbz : b = z := by
          rcases hab' with ⟨_, _, h | ⟨hbz, _, _⟩⟩
          · exact absurd h hnab
          · exact hbz
        have hau : G.adj a u := by
          rcases hab' with ⟨_, _, h | ⟨_, _, hau⟩⟩
          · exact absurd h hnab
          · exact hau
        subst hbz
        have haz' : G'.adj a b := hab'
        have hzT : b ∈ T := hbT
        have haB : a ∈ B := hu_in a hau
        -- Step 1: Show `a` is reachable from `z = b` inside `G'[T]`.
        have hreach_za : ∃ k : ℕ, ReachInOn G' T k b a := by
          by_contra hnot_reach
          let Rz : Finset V := T.filter (fun v => ∃ k : ℕ, ReachInOn G' T k b v)
          have hzRz : b ∈ Rz := Finset.mem_filter.2 ⟨hzT, ⟨0, ⟨hzT, rfl⟩⟩⟩
          have ha_notRz : a ∉ Rz := fun h => hnot_reach (Finset.mem_filter.1 h).2
          have hRz_sub : Rz ⊆ T.erase a := by
            intro x hx
            exact Finset.mem_erase.2 ⟨fun h => ha_notRz (h ▸ hx), (Finset.mem_filter.1 hx).1⟩
          have hRz_card : Rz.card ≤ q + 1 := by
            have h1 := Finset.card_le_card hRz_sub
            have h2 := Finset.card_erase_of_mem haT
            have h3 := hLT'.2.1
            omega
          have hRz_nosrc_op : ∀ x ∈ Rz, ∃ w ∈ Rz, G'.op.adj w x := by
            intro x hxRz
            rcases Finset.mem_filter.1 hxRz with ⟨hxT, ⟨k, hbk⟩⟩
            rcases (hLT'.2.2.1 x hxT).2 with ⟨w, hwT, hxw⟩
            have hbw : ReachInOn G' T (k + 1) b w :=
              reachInOn_trans' hbk ⟨hxT, w, hxw, ⟨hwT, rfl⟩⟩
            exact ⟨w, Finset.mem_filter.2 ⟨hwT, ⟨k + 1, hbw⟩⟩, hxw⟩
          have hQ'_op : GaloisResidual.QFree G'.op q := (LayeredGirth.qFree_op_iff G' q).2 hQ'
          have hRz_cyc := isDirCycleSet_of_no_source_card_le_succ hQ'_op ⟨b, hzRz⟩ hRz_card hRz_nosrc_op
          have hT_er_card : (T.erase a).card ≤ q + 1 := by
            rw [Finset.card_erase_of_mem haT]; have := hLT'.2.1; omega
          have hRz_eq : Rz = T.erase a := Finset.eq_of_subset_of_card_le hRz_sub (by omega)
          rcases (hLT'.2.2.1 a haT).1 with ⟨w, hwT, hwa⟩
          have hwa_ne : w ≠ a := fun h => G'.loopless a (h ▸ hwa)
          have hwRz : w ∈ Rz := hRz_eq ▸ Finset.mem_erase.2 ⟨hwa_ne, hwT⟩
          rcases (Finset.mem_filter.1 hwRz).2 with ⟨k, hbw⟩
          exact hnot_reach ⟨k + 1, reachInOn_trans' hbw ⟨hwT, a, hwa, ⟨haT, rfl⟩⟩⟩
        -- Step 2: Shortest simple path `t : Fin (L + 1) → V` from `z = b` to `a` inside `T`.
        rcases exists_simple_path_in_finset hzT haT hreach_za with
          ⟨L, t, hinj, ht0, htL, htT, htadj⟩
        let m : ℕ := L + 1
        have hL_pos : 1 ≤ L := by
          by_contra h0
          have hL0 : L = 0 := by omega
          have hba : b = a := by
            calc b = t ⟨0, Nat.succ_pos L⟩ := ht0.symm
              _ = t ⟨L, Nat.lt_succ_self L⟩ := by congr 1; exact Fin.ext hL0.symm
              _ = a := htL
          exact G'.loopless a (hba ▸ haz')
        have ht_old : ∀ i : ℕ, (hi : i < L) → G.adj (t ⟨i, by omega⟩) (t ⟨i + 1, by omega⟩) := by
          intro i hi
          have hadj' := htadj i hi
          rcases hadj' with ⟨_, _, h | ⟨hb_eq, _, _⟩⟩
          · exact h
          · exfalso
            have heq : t ⟨i + 1, by omega⟩ = t ⟨0, Nat.succ_pos L⟩ := hb_eq.trans ht0.symm
            have hidx := congrArg Fin.val (hinj heq)
            simp at hidx
        have hG_walk : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j ≤ L),
            ReachIn G (j - i) (t ⟨i, by omega⟩) (t ⟨j, by omega⟩) := by
          intro i j hij hj
          obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
          rw [Nat.add_sub_cancel_left]
          induction d generalizing i with
          | zero => rfl
          | succ d ih =>
            have hiL : i < L := by omega
            have hrest := ih (i + 1) (by omega) (by omega)
            have hrew : i + (d + 1) = i + 1 + d := by omega
            exact ⟨t ⟨i + 1, by omega⟩, ht_old i hiL, by simpa only [hrew] using hrest⟩
        have hm_ge : q + 1 ≤ m := by
          by_contra hlt
          have hwalk_za : ReachIn G' L b a := by
            have hsub' : ∀ (i j : ℕ) (hij : i ≤ j) (hj : j ≤ L),
                ReachIn G' (j - i) (t ⟨i, by omega⟩) (t ⟨j, by omega⟩) := by
              intro i j hij hj
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
              rw [Nat.add_sub_cancel_left]
              induction d generalizing i with
              | zero => rfl
              | succ d ih =>
                have hiL : i < L := by omega
                have hrest := ih (i + 1) (by omega) (by omega)
                have hrew : i + (d + 1) = i + 1 + d := by omega
                exact ⟨t ⟨i + 1, by omega⟩, htadj i hiL, by simpa only [hrew] using hrest⟩
            have h := hsub' 0 L (Nat.zero_le L) le_rfl
            rwa [Nat.sub_zero, ht0, htL] at h
          exact hQ' m (by omega) (by omega) ⟨b, hasDirWalk_snoc G' hwalk_za haz'⟩
        let C : Finset V := Finset.univ.image t
        have hC_sub_T : C ⊆ T := by
          intro x hx
          rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩
          exact htT i
        have hC_card : C.card = m := by
          rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
        have hm_le : m ≤ q + 2 := by
          have := Finset.card_le_card hC_sub_T
          have := hLT'.2.1
          omega
        -- Step 3: First entry `r` into `B` along `t`, giving `t (r - 1) = p` and `q ≤ r ≤ L`.
        have hexB : ∃ k : ℕ, ∃ hk : k ≤ L, t ⟨k, by omega⟩ ∈ B := ⟨L, le_rfl, htL.symm ▸ haB⟩
        let r : ℕ := Nat.find hexB
        have hr_spec := Nat.find_spec hexB
        have hr_le : r ≤ L := hr_spec.1
        have htr_B : t ⟨r, by omega⟩ ∈ B := hr_spec.2
        have hr_pos : 1 ≤ r := by
          by_contra h0
          have hr0 : r = 0 := by omega
          have h0B : t ⟨0, Nat.succ_pos L⟩ ∈ B := by
            convert htr_B using 2; exact Fin.ext hr0.symm
          exact hzB (ht0 ▸ h0B)
        have htr1_notB : t ⟨r - 1, by omega⟩ ∉ B := by
          intro hmem
          exact Nat.find_min hexB (by omega : r - 1 < r) ⟨by omega, hmem⟩
        have htr1_adj : G.adj (t ⟨r - 1, by omega⟩) (t ⟨r, by omega⟩) := by
          have := ht_old (r - 1) (by omega)
          have hrew : r - 1 + 1 = r := by omega
          simpa only [hrew] using this
        have htr1_eq_p : t ⟨r - 1, by omega⟩ = p := hB_entry _ _ htr1_notB htr_B htr1_adj
        have hq_le_r : q ≤ r := by
          by_contra hlt
          have hzp : ReachIn G (r - 1) b p := by
            have h := hG_walk 0 (r - 1) (Nat.zero_le _) (by omega)
            rwa [Nat.sub_zero, ht0, htr1_eq_p] at h
          have hpb2 : ReachIn G 2 p b := ⟨y, hpy, ⟨b, hyz, rfl⟩⟩
          have hcyc : ReachIn G (r + 1) b b := by
            have h1 := reachIn_trans hzp hpb2
            simpa [show r - 1 + 2 = r + 1 by omega] using h1
          exact hQ (r + 1) (by omega) (by omega) ⟨b, hcyc⟩
        -- Crucial universal exclusions for `z = b`:
        have hz_no_y : ¬ G.adj b y := fun hby =>
          hQ 2 (by omega) hq ⟨b, ⟨y, hby, ⟨b, hyz, rfl⟩⟩⟩
        have hz_no_B : ∀ x ∈ B, ¬ G.adj b x := fun x hxB hbx => by
          have hbp : b = p := hB_entry b x hzB hxB hbx
          exact hz_no_y (hbp.symm ▸ hpy)
        have hO'_sub_O : ∀ x : V, G'.adj b x → G.adj b x := by
          intro x hbx'
          rcases hbx' with ⟨_, _, h | ⟨_, hbx_ne, _⟩⟩
          · exact h
          · exact absurd rfl hbx_ne
        -- Chords from `z = b` to `t j`:
        have hchord_bound : ∀ j : Fin (L + 1), G'.adj b (t j) → 1 ≤ j.1 ∧ j.1 ≤ r + 1 - q := by
          intro j hbj'
          have hbj : G.adj b (t j) := hO'_sub_O (t j) hbj'
          have hj0 : 1 ≤ j.1 := by
            by_contra h0
            have hj_eq : j.1 = 0 := by omega
            have htj : t j = b := by
              rw [show j = ⟨0, Nat.succ_pos L⟩ from Fin.ext hj_eq, ht0]
            exact G.loopless b (htj ▸ hbj)
          have hj_lt_r : j.1 < r := by
            by_contra hge
            have hjB : t j ∈ B := by
              by_cases hjeq : j.1 = r
              · rwa [show j = ⟨r, by omega⟩ from Fin.ext hjeq]
              · have hjL : j.1 = L := by omega
                rw [show j = ⟨L, Nat.lt_succ_self L⟩ from Fin.ext hjL, htL]
                exact haB
            exact hz_no_B (t j) hjB hbj
          refine ⟨hj0, ?_⟩
          by_contra hgt
          have hjp : ReachIn G (r - 1 - j.1) (t j) p := by
            have h := hG_walk j.1 (r - 1) (by omega) (by omega)
            rwa [htr1_eq_p] at h
          have hbp_step : ReachIn G 1 b (t j) := ⟨t j, hbj, rfl⟩
          have hpb2 : ReachIn G 2 p b := ⟨y, hpy, ⟨b, hyz, rfl⟩⟩
          have hcyc : ReachIn G (r + 2 - j.1) b b := by
            have h1 := reachIn_trans hbp_step hjp
            have h2 := reachIn_trans h1 hpb2
            simpa [show 1 + (r - 1 - j.1) + 2 = r + 2 - j.1 by omega] using h2
          exact hQ (r + 2 - j.1) (by omega) (by omega) ⟨b, hcyc⟩
        -- Step 4: Unified complement-size bound `q + 1 ≤ (U' \ G'.outN {b}).card`!
        let U' : Finset V := T ∪ G'.outN T
        let Oz' : Finset V := G'.outN {b}
        let K : Finset V := U' \ Oz'
        have hOz'_sub_U' : Oz' ⊆ U' := by
          intro x hx
          rcases G'.mem_outN.1 hx with ⟨v, hv, hvx⟩
          rw [Finset.mem_singleton] at hv
          exact Finset.mem_union_right _ (G'.mem_outN.2 ⟨b, hzT, hv ▸ hvx⟩)
        have hK_not_u : ∀ x ∈ K, x ≠ u := by
          intro x hxK hxu
          subst hxu
          have hxU' : x ∈ U' := (Finset.mem_sdiff.1 hxK).1
          rcases Finset.mem_union.1 hxU' with hxT | hxO
          · exact huT hxT
          · rcases G'.mem_outN.1 hxO with ⟨v, _, hvx⟩
            exact transferGraph_no_in hvx
        have hz_in_K : b ∈ K := by
          refine Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ hzT, ?_⟩
          intro hmem
          rcases G'.mem_outN.1 hmem with ⟨v, hv, hvb⟩
          rw [Finset.mem_singleton] at hv
          exact G'.loopless b (hv ▸ hvb)
        have hy_in_K : y ∈ K := by
          have hpT : p ∈ T := htr1_eq_p ▸ htT ⟨r - 1, by omega⟩
          have hpu : p ≠ u := fun h => huT (h ▸ hpT)
          have hpy' : G'.adj p y := ⟨hpu, hyu, Or.inl hpy⟩
          refine Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (G'.mem_outN.2 ⟨p, hpT, hpy'⟩), ?_⟩
          intro hmem
          rcases G'.mem_outN.1 hmem with ⟨v, hv, hvy⟩
          rw [Finset.mem_singleton] at hv
          exact hz_no_y (hO'_sub_O y (hv ▸ hvy))
        have hK_card_ge : q + 1 ≤ K.card := by
          by_cases hr_eq : r = q
          · -- `r = q`: `O_{G'}(b) ∩ C ⊆ {t 1}`
            let t1 : V := t ⟨1, by omega⟩
            have hC1_sub_K : C.erase t1 ⊆ K := by
              intro x hx
              rcases Finset.mem_erase.1 hx with ⟨hx1, hxC⟩
              rcases Finset.mem_image.1 hxC with ⟨j, _, rfl⟩
              refine Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ (htT j), ?_⟩
              intro hmem
              rcases G'.mem_outN.1 hmem with ⟨v, hv, hvj⟩
              rw [Finset.mem_singleton] at hv
              have hjb := hchord_bound j (hv ▸ hvj)
              have hj1 : j.1 = 1 := by omega
              exact hx1 (congrArg t (Fin.ext hj1))
            have ht1_mem : t1 ∈ C := Finset.mem_image.2 ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
            have hC1_card : (C.erase t1).card = m - 1 := by
              rw [Finset.card_erase_of_mem ht1_mem, hC_card]
            by_cases hm2 : m = q + 2
            · have := Finset.card_le_card hC1_sub_K; omega
            · have hm1 : m = q + 1 := by omega
              have hy_notC : y ∉ C := by
                intro hyC
                rcases Finset.mem_image.1 hyC with ⟨j, _, htj⟩
                by_cases hjr : j.1 < r
                · exact Nat.find_min hexB hjr ⟨by omega, htj.symm ▸ hyB⟩
                · have hjL : j.1 = L := by omega
                  have hya : y = a := by
                    calc y = t j := htj.symm
                      _ = t ⟨L, Nat.lt_succ_self L⟩ := congrArg t (Fin.ext hjL)
                      _ = a := htL
                  exact hnab (hya ▸ hyz)
              have hy_notC1 : y ∉ C.erase t1 := fun h => hy_notC (Finset.mem_erase.1 h).2
              have hins_sub : insert y (C.erase t1) ⊆ K :=
                Finset.insert_subset hy_in_K hC1_sub_K
              have hle := Finset.card_le_card hins_sub
              rw [Finset.card_insert_of_notMem hy_notC1, hC1_card] at hle
              omega
          · -- `r = q + 1`, `m = q + 2`: `O_{G'}(b) ∩ C ⊆ {t 1, t 2}` and `y ∉ C`!
            have hr_val : r = q + 1 := by omega
            have hm_val : m = q + 2 := by omega
            let t1 : V := t ⟨1, by omega⟩
            let t2 : V := t ⟨2, by omega⟩
            have hC12_sub_K : (C.erase t1).erase t2 ⊆ K := by
              intro x hx
              rcases Finset.mem_erase.1 hx with ⟨hx2, hx'⟩
              rcases Finset.mem_erase.1 hx' with ⟨hx1, hxC⟩
              rcases Finset.mem_image.1 hxC with ⟨j, _, rfl⟩
              refine Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ (htT j), ?_⟩
              intro hmem
              rcases G'.mem_outN.1 hmem with ⟨v, hv, hvj⟩
              rw [Finset.mem_singleton] at hv
              have hjb := hchord_bound j (hv ▸ hvj)
              have hj12 : j.1 = 1 ∨ j.1 = 2 := by omega
              rcases hj12 with hj1 | hj2
              · exact hx1 (congrArg t (Fin.ext hj1))
              · exact hx2 (congrArg t (Fin.ext hj2))
            have ht1_mem : t1 ∈ C := Finset.mem_image.2 ⟨⟨1, by omega⟩, Finset.mem_univ _, rfl⟩
            have ht2_ne_t1 : t2 ≠ t1 := fun h => by
              have := congrArg Fin.val (hinj h); simp at this
            have ht2_mem : t2 ∈ C.erase t1 := Finset.mem_erase.2 ⟨ht2_ne_t1,
              Finset.mem_image.2 ⟨⟨2, by omega⟩, Finset.mem_univ _, rfl⟩⟩
            have hC12_card : ((C.erase t1).erase t2).card = q := by
              rw [Finset.card_erase_of_mem ht2_mem, Finset.card_erase_of_mem ht1_mem, hC_card]
              omega
            have hy_notC : y ∉ C := by
              intro hyC
              rcases Finset.mem_image.1 hyC with ⟨j, _, htj⟩
              by_cases hjr : j.1 < r
              · exact Nat.find_min hexB hjr ⟨by omega, htj.symm ▸ hyB⟩
              · have hjL : j.1 = L := by omega
                have hya : y = a := by
                  calc y = t j := htj.symm
                    _ = t ⟨L, Nat.lt_succ_self L⟩ := congrArg t (Fin.ext hjL)
                    _ = a := htL
                exact hnab (hya ▸ hyz)
            have hy_notC12 : y ∉ (C.erase t1).erase t2 := fun h =>
              hy_notC (Finset.mem_erase.1 (Finset.mem_erase.1 h).2).2
            have hins_sub : insert y ((C.erase t1).erase t2) ⊆ K :=
              Finset.insert_subset hy_in_K hC12_sub_K
            have hle := Finset.card_le_card hins_sub
            rw [Finset.card_insert_of_notMem hy_notC12, hC12_card] at hle
            omega
        -- Step 5: Compute `w'(K) ≥ K.card + 1 ≥ q + 2` and derive `w'(U') ≥ 2 δ`!
        have hw'_b : (2 : ℝ) ≤ w' b := by
          dsimp only [w', transferWeight]
          simp only [↓reduceIte]
          linarith [hw b, hw u]
        have hw'_K_ge : ((q + 2 : ℕ) : ℝ) ≤ wSet w' K := by
          have hsplit : wSet w' K = w' b + wSet w' (K.erase b) := by
            unfold wSet
            rw [← Finset.add_sum_erase K w' hz_in_K]
          have hrest : ((K.erase b).card : ℝ) ≤ wSet w' (K.erase b) :=
            card_le_wSet_of_one_le fun x _ =>
              one_le_transferWeight hw u b x
          have hcard_er : (K.erase b).card = K.card - 1 := Finset.card_erase_of_mem hz_in_K
          have hcast : ((q + 2 : ℕ) : ℝ) ≤ (2 : ℝ) + ((K.erase b).card : ℝ) := by
            have hnat : q + 2 ≤ 2 + (K.erase b).card := by omega
            exact_mod_cast hnat
          linarith
        have hU'_split : wSet w' U' = wOutDeg G' w' b + wSet w' K := by
          unfold wOutDeg wSet
          have hdisj : Disjoint Oz' K := disjoint_sdiff_self_right
          have hunion : Oz' ∪ K = U' := Finset.union_sdiff_of_subset hOz'_sub_U'
          rw [← hunion, Finset.sum_union hdisj]
        have hdeg_b : δ ≤ wOutDeg G' w' b := hLT'.2.2.2.1 b hzT
        have hpos_def : 0 < 2 * δ - wSet w' U' := hLT'.2.2.2.2
        linarith
  -- Transfer monotonicity of `packTrapCharge` from `htrap_keep`:
  refine Finset.sup'_le _ _ fun P hP => ?_
  rcases Finset.mem_filter.1 hP with ⟨hPsub, hPdisj⟩
  have hP_valid : P ∈ validTrapPackings G w q δ S := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun T hTP => ?_, hPdisj⟩
    rcases Finset.mem_filter.1 (Finset.mem_powerset.1 hPsub hTP) with ⟨hTS, hLT'⟩
    exact Finset.mem_filter.2 ⟨hTS, (htrap_keep T (Finset.mem_powerset.1 hTS) hLT').1⟩
  have hsum_le : ∑ T ∈ P, trapDeficit G' w' δ T ≤ ∑ T ∈ P, trapDeficit G w δ T := by
    refine Finset.sum_le_sum fun T hTP => ?_
    rcases Finset.mem_filter.1 (Finset.mem_powerset.1 hPsub hTP) with ⟨hTS, hLT'⟩
    exact (htrap_keep T (Finset.mem_powerset.1 hTS) hLT').2
  exact le_trans hsum_le (Finset.le_sup' (f := fun Q => ∑ T ∈ Q, trapDeficit G w δ T) hP_valid)

/-- Peeling sources from a nonempty sink-free finset produces a nonempty sourceless and sink-free
subset (no girth bound required). -/
private lemma exists_sourceless_sinkFree_subset (G : Digraph V) {R : Finset V}
    (hRne : R.Nonempty) (hsink : ∀ x ∈ R, ∃ y ∈ R, G.adj x y) :
    ∃ T : Finset V, T ⊆ R ∧ T.Nonempty ∧
      ∀ x ∈ T, (∃ p ∈ T, G.adj p x) ∧ (∃ y ∈ T, G.adj x y) := by
  suffices h : ∀ (n : ℕ) (S : Finset V), S.card = n → S.Nonempty →
      (∀ x ∈ S, ∃ y ∈ S, G.adj x y) →
      ∃ T : Finset V, T ⊆ S ∧ T.Nonempty ∧
        ∀ x ∈ T, (∃ p ∈ T, G.adj p x) ∧ (∃ y ∈ T, G.adj x y) from
    h R.card R rfl hRne hsink
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hScard hSne hSsink
    by_cases hsrc : ∃ u ∈ S, ∀ p ∈ S, ¬ G.adj p u
    · rcases hsrc with ⟨u, huS, hu_src⟩
      let S' : Finset V := S.erase u
      have hS'ne : S'.Nonempty := by
        rcases hSsink u huS with ⟨y, hyS, huy⟩
        exact ⟨y, Finset.mem_erase.2 ⟨fun h => G.loopless u (h ▸ huy), hyS⟩⟩
      have hS'sink : ∀ x ∈ S', ∃ y ∈ S', G.adj x y := by
        intro x hxS'
        have hxS : x ∈ S := (Finset.mem_erase.1 hxS').2
        rcases hSsink x hxS with ⟨y, hyS, hxy⟩
        have hyu : y ≠ u := fun h => hu_src x hxS (h ▸ hxy)
        exact ⟨y, Finset.mem_erase.2 ⟨hyu, hyS⟩, hxy⟩
      have hcard_lt : S'.card < n := by
        rw [← hScard]; exact Finset.card_erase_lt_of_mem huS
      rcases ih S'.card hcard_lt S' rfl hS'ne hS'sink with ⟨T, hTS', hTne, hTss⟩
      exact ⟨T, Subset.trans hTS' (Finset.erase_subset u S), hTne, hTss⟩
    · push Not at hsrc
      exact ⟨S, Subset.rfl, hSne, fun x hx => ⟨hsrc x hx, hSsink x hx⟩⟩

/-- **Theorem A.2e (Part 2 — All-`δ` Radius-2 Sink Lemma):**
At `j = 2`, the uncapped inequality `δ + s ≤ w(J_2(R₀)) + packTrapCharge G w q δ R₀` holds for
ALL `q ≥ 2`, `0 < δ ≤ q + 2`, `w ≥ 1`, `0 < s ≤ min δ (w(R₀))` (removing the `2γ` cap at `j = 2`,
in particular covering `q = 3, δ ≤ 5` where `2(q - 2 + 1) = 4 < 5`!). -/
theorem realWeighted_radiusTwo_packTrapCharge {G : Digraph V} {q : ℕ}
    (_hq : 2 ≤ q) (hQ : GaloisResidual.QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v)
    {δ : ℝ} (_hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 2 : ℕ) : ℝ))
    {R₀ : Finset V} {s : ℝ} (hs_pos : 0 < s) (hs_δ : s ≤ δ) (hs_R₀ : s ≤ wSet w R₀)
    (hdeg : ∀ x ∈ R₀, δ ≤ wOutDeg G w x) :
    δ + s ≤ wSet w (seedBall G R₀ 2) + packTrapCharge G w q δ R₀ := by
  by_cases hok : δ + s ≤ wSet w (seedBall G R₀ 2)
  · linarith [packTrapCharge_nonneg G w q δ R₀]
  · push Not at hok
    have hw0 : ∀ v, 0 ≤ w v := fun v => le_trans zero_le_one (hw v)
    have hex : ∃ k : ℕ, ∃ R : Finset V, R ⊆ R₀ ∧ R.card = k ∧ s ≤ wSet w R :=
      ⟨R₀.card, R₀, Subset.rfl, rfl, hs_R₀⟩
    rcases Nat.find_spec hex with ⟨R, hRR₀, hRcard, hs_R⟩
    have hRne : R.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      rw [hemp] at hs_R
      simp [wSet] at hs_R
      linarith
    have hRcard_le : R.card ≤ q + 2 := by
      obtain ⟨v₀, hv₀R⟩ := hRne
      have hlt : wSet w (R.erase v₀) < s := by
        by_contra hge
        push Not at hge
        exact Nat.find_min hex (by rw [← hRcard]; exact Finset.card_erase_lt_of_mem hv₀R)
          ⟨R.erase v₀, Subset.trans (Finset.erase_subset v₀ R) hRR₀, rfl, hge⟩
      have h1 : ((R.erase v₀).card : ℝ) ≤ wSet w (R.erase v₀) :=
        card_le_wSet_of_one_le fun x _ => hw x
      have h2 : ((R.erase v₀).card : ℝ) < ((q + 2 : ℕ) : ℝ) := by linarith
      have h3 : (R.erase v₀).card < q + 2 := by exact_mod_cast h2
      rw [Finset.card_erase_of_mem hv₀R] at h3
      have hpos : 0 < R.card := Finset.card_pos.2 ⟨v₀, hv₀R⟩
      omega
    have hRsink : ∀ x ∈ R, ∃ y ∈ R, G.adj x y := by
      intro x hxR
      by_contra hnosucc
      push Not at hnosucc
      have hdisj : Disjoint R (G.outN {x}) := by
        rw [Finset.disjoint_left]
        intro y hyR hyO
        rcases G.mem_outN.1 hyO with ⟨z, hz, hzy⟩
        rw [Finset.mem_singleton] at hz
        exact hnosucc y hyR (hz ▸ hzy)
      have hsub : R ∪ G.outN {x} ⊆ seedBall G R₀ 2 := by
        rw [seedBall_succ_succ, seedBall_one]
        refine Finset.union_subset (Subset.trans hRR₀ Finset.subset_union_left) ?_
        intro y hyO
        rcases G.mem_outN.1 hyO with ⟨z, hz, hzy⟩
        rw [Finset.mem_singleton] at hz
        exact Finset.mem_union_right _ (G.mem_outN.2 ⟨x, hRR₀ hxR, hz ▸ hzy⟩)
      have hle := DegeneratePeeling.wSet_mono hsub (fun v _ => hw0 v)
      unfold wSet at hle hok hs_R
      rw [Finset.sum_union hdisj] at hle
      have hdx : δ ≤ ∑ v ∈ G.outN {x}, w v := hdeg x (hRR₀ hxR)
      linarith
    rcases exists_sourceless_sinkFree_subset G hRne hRsink with ⟨T, hTR, hTne, hTss⟩
    have hT_card_ge : q + 1 ≤ T.card := by
      by_contra hlt
      rcases exists_source_of_card_le_q hQ hTne (by omega : T.card ≤ q) with ⟨u, huT, husrc⟩
      rcases (hTss u huT).1 with ⟨p, hpT, hpu⟩
      exact husrc p hpT hpu
    have hT_card_le : T.card ≤ q + 2 := le_trans (Finset.card_le_card hTR) hRcard_le
    have hTU_sub : T ∪ G.outN T ⊆ seedBall G R₀ 2 := by
      rw [seedBall_succ_succ, seedBall_one]
      have hTR₀ : T ⊆ R₀ := Subset.trans hTR hRR₀
      refine Finset.union_subset (Subset.trans hTR₀ Finset.subset_union_left) ?_
      intro y hyO
      rcases G.mem_outN.1 hyO with ⟨x, hxT, hxy⟩
      exact Finset.mem_union_right _ (G.mem_outN.2 ⟨x, hTR₀ hxT, hxy⟩)
    have hwTU_le : wSet w (T ∪ G.outN T) ≤ wSet w (seedBall G R₀ 2) :=
      DegeneratePeeling.wSet_mono hTU_sub (fun v _ => hw0 v)
    have hdef_pos : 0 < trapDeficit G w δ T := by
      unfold trapDeficit; linarith
    have hLT : IsLightTrap2 G w q δ T :=
      ⟨hT_card_ge, hT_card_le, hTss, fun x hx => hdeg x (hRR₀ (hTR hx)), hdef_pos⟩
    have hpack := trapDeficit_le_packTrapCharge G w q δ (Subset.trans hTR hRR₀) hLT
    unfold trapDeficit at hpack
    linarith

/-- Helper for Step 6b(ii) (`B_ext = ∅`): every closed sourceless, sink-free `QFree(q)` trap `R`
of cardinality `q + 1 ≤ |R| ≤ q + 2` with `∀ x ∈ R, G.outN {x} ⊆ R ∧ δ ≤ wOutDeg G w x` satisfies
`(q : ℝ) * δ ≤ wSet w R`. -/
private lemma closed_trap_weight_ge_q_mul_delta {G : Digraph V} {q : ℕ}
    (hq : 2 ≤ q) (hQ : GaloisResidual.QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_nn : 0 ≤ δ)
    {R : Finset V} (hR_lo : q + 1 ≤ R.card) (hR_hi : R.card ≤ q + 2)
    (hRss : ∀ x ∈ R, (∃ p ∈ R, G.adj p x) ∧ (∃ y ∈ R, G.adj x y))
    (hRclosed : ∀ x ∈ R, G.outN {x} ⊆ R) (hRdeg : ∀ x ∈ R, δ ≤ wOutDeg G w x) :
    (q : ℝ) * δ ≤ wSet w R := by
  have hw0 : ∀ v, 0 ≤ w v := fun v => le_trans zero_le_one (hw v)
  have hRne : R.Nonempty := Finset.card_pos.1 (by omega)
  by_cases hcard1 : R.card = q + 1
  · rcases (isDirCycleSet_of_no_source_card_le_succ hQ hRne (by omega)
      (fun x hx => (hRss x hx).1)).2 with ⟨_, hcardR, f, hinj, hmem, hadj⟩
    have hfw : ∀ i : Fin (q + 1), δ ≤ w (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) := by
      intro i
      have hsub : G.outN {f i} ⊆ {f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩} := by
        intro y hy
        rcases G.mem_outN.1 hy with ⟨x, hx, hxy⟩
        rw [Finset.mem_singleton] at hx
        have hfy : G.adj (f i) y := hx ▸ hxy
        have hyR : y ∈ R := hRclosed (f i) (hmem i) hy
        rcases isDirCycleSet_surj hcardR hinj hmem hyR with ⟨j, rfl⟩
        have hch := isDirCycleSet_chordless hQ hadj hfy
        rw [Finset.mem_singleton]
        congr 1; exact Fin.ext hch
      have hle := DegeneratePeeling.wSet_mono hsub (fun v _ => hw0 v)
      simpa [wOutDeg, wSet] using le_trans (hRdeg (f i) (hmem i)) hle
    have hsum : ∑ i : Fin (q + 1), δ ≤
        ∑ i : Fin (q + 1), w (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) :=
      Finset.sum_le_sum fun i _ => hfw i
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
    have hlhs : ∑ _i : Fin (q + 1), δ = ((q + 1 : ℕ) : ℝ) * δ := by
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    change ∑ i : Fin (q + 1), δ ≤ ∑ i : Fin (q + 1), w (f (σ i)) at hsum
    have hq1 : (q : ℝ) * δ ≤ ((q + 1 : ℕ) : ℝ) * δ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ q) hδ_nn
    linarith
  · -- `R.card = q + 2`
    have hcard2 : R.card = q + 2 := by omega
    by_cases hham : ∃ g : Fin (q + 2) → V, Function.Injective g ∧ (∀ i, g i ∈ R) ∧
        ∀ i : Fin (q + 2), G.adj (g i) (g ⟨(i.1 + 1) % (q + 2), Nat.mod_lt _ (by omega)⟩)
    · -- Subcase 2A: Hamiltonian `(q + 2)`-cycle `g` on `R`.
      rcases hham with ⟨g, hginj, hgmem, hgadj⟩
      have hg_img : Finset.univ.image g = R := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact hgmem i
        · rw [Finset.card_image_of_injective _ hginj, Finset.card_fin, hcard2]
      have hg_surj : ∀ x ∈ R, ∃ i : Fin (q + 2), g i = x := by
        intro x hx
        rw [← hg_img] at hx
        rcases Finset.mem_image.1 hx with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      have hg_walk : ∀ (k : ℕ) (i : Fin (q + 2)),
          ReachIn G k (g i) (g ⟨(i.1 + k) % (q + 2), Nat.mod_lt _ (by omega)⟩) := by
        intro k
        induction k with
        | zero =>
          intro i
          have hidx : (⟨(i.1 + 0) % (q + 2), Nat.mod_lt _ (by omega)⟩ : Fin (q + 2)) = i :=
            Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
          rw [hidx]; rfl
        | succ k ih =>
          intro i
          have h1 := hgadj i
          have h2 := ih ⟨(i.1 + 1) % (q + 2), Nat.mod_lt _ (by omega)⟩
          have hidx : (⟨((i.1 + 1) % (q + 2) + k) % (q + 2), Nat.mod_lt _ (by omega)⟩ : Fin (q + 2)) =
              ⟨(i.1 + (k + 1)) % (q + 2), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; simp only [Nat.mod_add_mod, show i.1 + 1 + k = i.1 + (k + 1) by omega]
          rw [hidx] at h2
          exact ⟨_, h1, h2⟩
      have hstep12 : ∀ i j : Fin (q + 2), G.adj (g i) (g j) →
          j.1 = (i.1 + 1) % (q + 2) ∨ j.1 = (i.1 + 2) % (q + 2) := by
        intro i j hij
        let d : ℕ := (i.1 + (q + 2) - j.1) % (q + 2)
        have hd_lt : d < q + 2 := Nat.mod_lt _ (by omega)
        have hj_add : (j.1 + d) % (q + 2) = i.1 := by
          dsimp only [d]
          rw [Nat.add_mod_mod, show j.1 + (i.1 + (q + 2) - j.1) = i.1 + (q + 2) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        have hwalk : ReachIn G d (g j) (g i) := by
          have := hg_walk d j
          have hidx : (⟨(j.1 + d) % (q + 2), Nat.mod_lt _ (by omega)⟩ : Fin (q + 2)) = i :=
            Fin.ext hj_add
          rwa [hidx] at this
        have h1step : ReachIn G 1 (g i) (g j) := ⟨g j, hij, rfl⟩
        have hcyc : ReachIn G (d + 1) (g i) (g i) := by
          have := reachIn_trans h1step hwalk
          simpa [Nat.add_comm] using this
        have hd_ge : q ≤ d := by
          by_contra hlt
          exact hQ (d + 1) (by omega) (by omega) ⟨g i, hcyc⟩
        have hd_cases : d = q ∨ d = q + 1 := by omega
        rcases hd_cases with hdq | hdq1
        · right
          have h1 : (i.1 + 2) % (q + 2) = j.1 := by
            rw [← hj_add, hdq, Nat.mod_add_mod,
              show j.1 + q + 2 = j.1 + (q + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
          exact h1.symm
        · left
          have h1 : (i.1 + 1) % (q + 2) = j.1 := by
            rw [← hj_add, hdq1, Nat.mod_add_mod,
              show j.1 + (q + 1) + 1 = j.1 + (q + 2) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
          exact h1.symm
      -- Chordal vertices: `i` with `G.adj (g i) (g (i + 2))`.
      let Chord : Finset (Fin (q + 2)) :=
        Finset.univ.filter (fun i => G.adj (g i) (g ⟨(i.1 + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩))
      have hchord_dist : ∀ a ∈ Chord, ∀ b ∈ Chord,
          let d := (b.1 + (q + 2) - a.1) % (q + 2)
          d = 0 ∨ d = 1 ∨ d = q + 1 := by
        intro a ha b hb
        dsimp only
        set d : ℕ := (b.1 + (q + 2) - a.1) % (q + 2)
        have hd_lt : d < q + 2 := Nat.mod_lt _ (by omega)
        by_contra hmid
        have hd_lo : 2 ≤ d := by omega
        have hd_hi : d ≤ q := by omega
        have ha_adj : G.adj (g a) (g ⟨(a.1 + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩) :=
          (Finset.mem_filter.1 ha).2
        have hb_adj : G.adj (g b) (g ⟨(b.1 + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩) :=
          (Finset.mem_filter.1 hb).2
        have h1 : ReachIn G (d - 2) (g ⟨(a.1 + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩) (g b) := by
          have := hg_walk (d - 2) ⟨(a.1 + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩
          have hidx : (⟨((a.1 + 2) % (q + 2) + (d - 2)) % (q + 2), Nat.mod_lt _ (by omega)⟩ : Fin (q + 2)) = b := by
            apply Fin.ext
            simp only [Nat.mod_add_mod, show a.1 + 2 + (d - 2) = a.1 + d by omega]
            dsimp only [d]
            rw [Nat.add_mod_mod, show a.1 + (b.1 + (q + 2) - a.1) = b.1 + (q + 2) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
          rwa [hidx] at this
        have h2 : ReachIn G (q - d) (g ⟨(b.1 + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩) (g a) := by
          have := hg_walk (q - d) ⟨(b.1 + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩
          have hidx : (⟨((b.1 + 2) % (q + 2) + (q - d)) % (q + 2), Nat.mod_lt _ (by omega)⟩ : Fin (q + 2)) = a := by
            apply Fin.ext
            simp only [Nat.mod_add_mod, show b.1 + 2 + (q - d) = b.1 + (q + 2) - d by omega]
            by_cases hba : a.1 ≤ b.1
            · have hd_eq : d = b.1 - a.1 := by
                dsimp only [d]
                rw [show b.1 + (q + 2) - a.1 = (b.1 - a.1) + (q + 2) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              rw [hd_eq, show b.1 + (q + 2) - (b.1 - a.1) = a.1 + (q + 2) by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
            · have hd_eq : d = b.1 + (q + 2) - a.1 := by
                dsimp only [d]; exact Nat.mod_eq_of_lt (by omega)
              rw [hd_eq, show b.1 + (q + 2) - (b.1 + (q + 2) - a.1) = a.1 by omega,
                Nat.mod_eq_of_lt a.2]
          rwa [hidx] at this
        have hcyc : ReachIn G q (g a) (g a) := by
          have ha1 : ReachIn G 1 (g a) (g ⟨(a.1 + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩) :=
            ⟨_, ha_adj, rfl⟩
          have hb1 : ReachIn G 1 (g b) (g ⟨(b.1 + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩) :=
            ⟨_, hb_adj, rfl⟩
          have hcat := reachIn_trans (reachIn_trans ha1 h1) (reachIn_trans hb1 h2)
          simpa [show 1 + (d - 2) + (1 + (q - d)) = q by omega] using hcat
        exact hQ q (by omega) le_rfl ⟨g a, hcyc⟩
      have hChord_le2 : Chord.card ≤ 2 := by
        by_cases hemp : Chord = ∅
        · simp [hemp]
        · rcases Finset.nonempty_iff_ne_empty.2 hemp with ⟨a, haC⟩
          let a_next : Fin (q + 2) := ⟨(a.1 + 1) % (q + 2), Nat.mod_lt _ (by omega)⟩
          let a_prev : Fin (q + 2) := ⟨(a.1 + q + 1) % (q + 2), Nat.mod_lt _ (by omega)⟩
          have hsub : Chord ⊆ {a, a_next, a_prev} := by
            intro b hbC
            simp only [Finset.mem_insert, Finset.mem_singleton]
            have hd := hchord_dist a haC b hbC
            rcases hd with h0 | h1 | hq1
            · left
              apply Fin.ext
              by_cases hba : a.1 ≤ b.1
              · rw [show b.1 + (q + 2) - a.1 = (b.1 - a.1) + (q + 2) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0
                omega
              · rw [Nat.mod_eq_of_lt (by omega : b.1 + (q + 2) - a.1 < q + 2)] at h0
                omega
            · right; left
              apply Fin.ext
              change b.1 = (a.1 + 1) % (q + 2)
              by_cases hba : a.1 ≤ b.1
              · rw [show b.1 + (q + 2) - a.1 = (b.1 - a.1) + (q + 2) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
                rw [show a.1 + 1 = b.1 by omega, Nat.mod_eq_of_lt b.2]
              · rw [Nat.mod_eq_of_lt (by omega : b.1 + (q + 2) - a.1 < q + 2)] at h1
                have ha_last : a.1 = q + 1 := by omega
                have hb_zero : b.1 = 0 := by omega
                rw [ha_last, hb_zero, Nat.mod_self]
            · right; right
              apply Fin.ext
              change b.1 = (a.1 + q + 1) % (q + 2)
              by_cases hba : a.1 ≤ b.1
              · rw [show b.1 + (q + 2) - a.1 = (b.1 - a.1) + (q + 2) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hq1
                have ha0 : a.1 = 0 := by omega
                have hb_last : b.1 = q + 1 := by omega
                rw [ha0, hb_last, zero_add, Nat.mod_eq_of_lt (by omega)]
              · rw [Nat.mod_eq_of_lt (by omega : b.1 + (q + 2) - a.1 < q + 2)] at hq1
                rw [show a.1 + q + 1 = b.1 + (q + 2) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
          have hnot_both : ¬ (a_next ∈ Chord ∧ a_prev ∈ Chord) := by
            rintro ⟨hn, hp⟩
            have hd := hchord_dist a_prev hp a_next hn
            have hd2 : (a_next.1 + (q + 2) - a_prev.1) % (q + 2) = 2 := by
              dsimp only [a_next, a_prev]
              by_cases ha0 : a.1 = 0
              · rw [ha0]; simp [Nat.mod_eq_of_lt (by omega : 1 < q + 2),
                  Nat.mod_eq_of_lt (by omega : q + 1 < q + 2)]
                rw [show 1 + (q + 2) - (q + 1) = 2 by omega, Nat.mod_eq_of_lt (by omega)]
              · by_cases ha_last : a.1 = q + 1
                · rw [ha_last]
                  rw [show q + 1 + 1 = q + 2 by omega, Nat.mod_self,
                    show q + 1 + q + 1 = q + (q + 2) by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : q < q + 2),
                    show 0 + (q + 2) - q = 2 by omega, Nat.mod_eq_of_lt (by omega)]
                · rw [Nat.mod_eq_of_lt (by omega : a.1 + 1 < q + 2),
                    show a.1 + q + 1 = (a.1 - 1) + (q + 2) by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : a.1 - 1 < q + 2),
                    show a.1 + 1 + (q + 2) - (a.1 - 1) = 2 + (q + 2) by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hd2] at hd
            omega
          by_cases hn : a_next ∈ Chord
          · have hp : a_prev ∉ Chord := fun hp => hnot_both ⟨hn, hp⟩
            have hsub2 : Chord ⊆ {a, a_next} := fun b hb => by
              rcases Finset.mem_insert.1 (hsub hb) with rfl | hb'
              · exact Finset.mem_insert_self _ _
              · rcases Finset.mem_insert.1 hb' with rfl | hb''
                · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
                · exact absurd (Finset.mem_singleton.1 hb'' ▸ hb) hp
            exact le_trans (Finset.card_le_card hsub2) Finset.card_le_two
          · have hsub2 : Chord ⊆ {a, a_prev} := fun b hb => by
              rcases Finset.mem_insert.1 (hsub hb) with rfl | hb'
              · exact Finset.mem_insert_self _ _
              · rcases Finset.mem_insert.1 hb' with rfl | hb''
                · exact absurd hb hn
                · exact Finset.mem_insert_of_mem hb''
            exact le_trans (Finset.card_le_card hsub2) Finset.card_le_two
      let NonC : Finset (Fin (q + 2)) := Finset.univ \ Chord
      have hNonC_card : q ≤ NonC.card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      let σ : Fin (q + 2) → V := fun i => g ⟨(i.1 + 1) % (q + 2), Nat.mod_lt _ (by omega)⟩
      have hσ_inj : Function.Injective σ := by
        intro i j hij
        have h1 := congrArg Fin.val (hginj hij)
        change (i.1 + 1) % (q + 2) = (j.1 + 1) % (q + 2) at h1
        apply Fin.ext
        by_cases hi : i.1 + 1 < q + 2 <;> by_cases hj : j.1 + 1 < q + 2
        · rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1; omega
        · have hj' : j.1 + 1 = q + 2 := by omega
          rw [Nat.mod_eq_of_lt hi, hj', Nat.mod_self] at h1; omega
        · have hi' : i.1 + 1 = q + 2 := by omega
          rw [hi', Nat.mod_self, Nat.mod_eq_of_lt hj] at h1; omega
        · omega
      have hw_σ : ∀ i ∈ NonC, δ ≤ w (σ i) := by
        intro i hi
        have hnotC : ¬ G.adj (g i) (g ⟨(i.1 + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩) := by
          have := (Finset.mem_sdiff.1 hi).2
          simpa [Chord] using this
        have hsub : G.outN {g i} ⊆ {σ i} := by
          intro y hy
          rcases G.mem_outN.1 hy with ⟨x, hx, hxy⟩
          rw [Finset.mem_singleton] at hx
          have hgiy : G.adj (g i) y := hx ▸ hxy
          rcases hg_surj y (hRclosed (g i) (hgmem i) hy) with ⟨j, rfl⟩
          rcases hstep12 i j hgiy with hj1 | hj2
          · rw [Finset.mem_singleton]; exact congrArg g (Fin.ext hj1)
          · exact absurd (by rwa [show j = ⟨(i.1 + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩ from Fin.ext hj2] at hgiy) hnotC
        have hle := DegeneratePeeling.wSet_mono hsub (fun v _ => hw0 v)
        simpa [wOutDeg, wSet] using le_trans (hRdeg (g i) (hgmem i)) hle
      calc (q : ℝ) * δ
          ≤ (NonC.card : ℝ) * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hNonC_card) hδ_nn
        _ = ∑ _i ∈ NonC, δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ NonC, w (σ i) := Finset.sum_le_sum hw_σ
        _ = wSet w (NonC.image σ) := by
            unfold wSet; rw [Finset.sum_image (fun _ _ _ _ h => hσ_inj h)]
        _ ≤ wSet w R := DegeneratePeeling.wSet_mono
            (fun y hy => by rcases Finset.mem_image.1 hy with ⟨i, _, rfl⟩; exact hgmem _)
            (fun v _ => hw0 v)
    · -- Subcase 2B: `G[R]` has NO `(q + 2)`-cycle! Extract a simple `(q + 1)`-cycle `f` inside `R`.
      rcases hRne with ⟨x₀, hx₀R⟩
      have hsucc : ∀ x : V, x ∈ R → ∃ y : V, y ∈ R ∧ G.adj x y := fun x hx => (hRss x hx).2
      let step : {x : V // x ∈ R} → {x : V // x ∈ R} := fun x =>
        ⟨Classical.choose (hsucc x.1 x.2), (Classical.choose_spec (hsucc x.1 x.2)).1⟩
      have hstep_adj : ∀ x : {x : V // x ∈ R}, G.adj x.1 (step x).1 := fun x =>
        (Classical.choose_spec (hsucc x.1 x.2)).2
      let seq : ℕ → {x : V // x ∈ R} := fun k => step^[k] ⟨x₀, hx₀R⟩
      have hseq_adj : ∀ k : ℕ, G.adj (seq k).1 (seq (k + 1)).1 := fun k => by
        dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hstep_adj _
      have hex_rep : ∃ b : ℕ, ∃ a : ℕ, a < b ∧ seq a = seq b := by
        have hnotinj : ¬ Function.Injective (fun i : Fin (R.card + 1) => seq i.1) := by
          intro hinj
          have hle := Fintype.card_le_of_injective _ hinj
          rw [Fintype.card_fin, Fintype.card_coe] at hle
          omega
        rw [Function.Injective] at hnotinj
        push Not at hnotinj
        rcases hnotinj with ⟨i, j, hij, hne⟩
        have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact ⟨j.1, i.1, hlt, hij⟩
        · exact ⟨i.1, j.1, hgt, hij.symm⟩
      let b₀ : ℕ := Nat.find hex_rep
      rcases Nat.find_spec hex_rep with ⟨a₀, ha₀_lt, hrep_eq⟩
      let len : ℕ := b₀ - a₀
      have hlen_pos : 1 ≤ len := by omega
      have hseq_inj : ∀ i j : Fin len, seq (a₀ + i.1) = seq (a₀ + j.1) → i = j := by
        intro i j hij
        by_contra hne
        have hne' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · exact Nat.find_min hex_rep (by omega : a₀ + j.1 < b₀) ⟨a₀ + i.1, by omega, hij⟩
        · exact Nat.find_min hex_rep (by omega : a₀ + i.1 < b₀) ⟨a₀ + j.1, by omega, hij.symm⟩
      have hseq_walk : ∀ (k : ℕ) (start : ℕ), ReachIn G k (seq start).1 (seq (start + k)).1 := by
        intro k
        induction k with
        | zero => intro start; rfl
        | succ k ih =>
          intro start
          have h1 := hseq_adj start
          have h2 := ih (start + 1)
          rw [show start + 1 + k = start + (k + 1) by omega] at h2
          exact ⟨_, h1, h2⟩
      have hlen_ge : q + 1 ≤ len := by
        by_contra hlt
        have hcyc := hseq_walk len a₀
        rw [show a₀ + len = b₀ by omega, ← hrep_eq] at hcyc
        exact hQ len hlen_pos (by omega) ⟨(seq a₀).1, hcyc⟩
      have hlen_le : len ≤ q + 2 := by
        have hle := Fintype.card_le_of_injective (fun i : Fin len => seq (a₀ + i.1)) hseq_inj
        rw [Fintype.card_fin, Fintype.card_coe, hcard2] at hle
        exact hle
      have hlen_eq : len = q + 1 := by
        by_contra hne
        have hlen2 : len = q + 2 := by omega
        refine hham ⟨fun i => (seq (a₀ + i.1)).1, ?_, fun i => (seq (a₀ + i.1)).2, ?_⟩
        · intro i j hij
          have heq := hseq_inj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (Subtype.ext hij)
          exact Fin.ext (congrArg (fun x : Fin len => x.1) heq)
        · intro i
          dsimp only
          by_cases hlast : i.1 + 1 < q + 2
          · have hmod : (i.1 + 1) % (q + 2) = i.1 + 1 := Nat.mod_eq_of_lt hlast
            rw [hmod]
            simpa [show a₀ + (i.1 + 1) = a₀ + i.1 + 1 by omega] using hseq_adj (a₀ + i.1)
          · have hi_eq : i.1 = q + 1 := by omega
            have hmod : (i.1 + 1) % (q + 2) = 0 := by rw [hi_eq]; exact Nat.mod_self _
            rw [hmod, add_zero]
            have h1 := hseq_adj (a₀ + i.1)
            rwa [show a₀ + i.1 + 1 = b₀ by omega, ← hrep_eq] at h1
      -- Build the `(q + 1)`-cycle `f : Fin (q + 1) → V` inside `R`!
      let f : Fin (q + 1) → V := fun i => (seq (a₀ + i.1)).1
      have hfinj : Function.Injective f := fun i j hij => by
        have heq := hseq_inj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (Subtype.ext hij)
        exact Fin.ext (congrArg (fun x : Fin len => x.1) heq)
      have hfmem : ∀ i : Fin (q + 1), f i ∈ R := fun i => (seq (a₀ + i.1)).2
      have hfadj : ∀ i : Fin (q + 1),
          G.adj (f i) (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) := by
        intro i
        dsimp only [f]
        by_cases hlast : i.1 + 1 < q + 1
        · have hmod : (i.1 + 1) % (q + 1) = i.1 + 1 := Nat.mod_eq_of_lt hlast
          rw [hmod]
          simpa [show a₀ + (i.1 + 1) = a₀ + i.1 + 1 by omega] using hseq_adj (a₀ + i.1)
        · have hi_eq : i.1 = q := by omega
          have h0 : (i.1 + 1) % (q + 1) = 0 := by rw [hi_eq]; exact Nat.mod_self _
          rw [h0, add_zero]
          have h1 := hseq_adj (a₀ + i.1)
          rwa [show a₀ + i.1 + 1 = b₀ by omega, ← hrep_eq] at h1
      let C : Finset V := Finset.univ.image f
      have hC_sub : C ⊆ R := fun x hx => by
        rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact hfmem i
      have hC_card : C.card = q + 1 := by
        rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
      have hRC_card : (R \ C).card = 1 := by
        rw [Finset.card_sdiff_of_subset hC_sub, hcard2, hC_card]; omega
      rcases Finset.card_eq_one.1 hRC_card with ⟨v_star, hRC_eq⟩
      have hv_star_mem : v_star ∈ R \ C := hRC_eq ▸ Finset.mem_singleton_self v_star
      have hv_star_R : v_star ∈ R := (Finset.mem_sdiff.1 hv_star_mem).1
      have hv_star_notC : v_star ∉ C := (Finset.mem_sdiff.1 hv_star_mem).2
      rcases (hRss v_star hv_star_R).2 with ⟨y₀, hy₀R, hv_y₀⟩
      have hy₀C : y₀ ∈ C := by
        by_contra hnotC
        have hy_mem : y₀ ∈ R \ C := Finset.mem_sdiff.2 ⟨hy₀R, hnotC⟩
        rw [hRC_eq, Finset.mem_singleton] at hy_mem
        exact G.loopless v_star (hy_mem ▸ hv_y₀)
      rcases Finset.mem_image.1 hy₀C with ⟨j₀, _, hj₀_eq⟩
      have hv_fj₀ : G.adj v_star (f j₀) := hj₀_eq ▸ hv_y₀
      -- Walk along `f` of length `k`:
      have hf_walk : ∀ (k : ℕ) (i : Fin (q + 1)),
          ReachIn G k (f i) (f ⟨(i.1 + k) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) := by
        intro k
        induction k with
        | zero =>
          intro i
          have hidx : (⟨(i.1 + 0) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = i :=
            Fin.ext (by simp [Nat.mod_eq_of_lt i.2])
          rw [hidx]; rfl
        | succ k ih =>
          intro i
          have h1 := hfadj i
          have h2 := ih ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
          have hidx : (⟨((i.1 + 1) % (q + 1) + k) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) =
              ⟨(i.1 + (k + 1)) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ := by
            apply Fin.ext; simp only [Nat.mod_add_mod, show i.1 + 1 + k = i.1 + (k + 1) by omega]
          rw [hidx] at h2
          exact ⟨_, h1, h2⟩
      -- At most one `i₀` on `C` sends an arc to `v_star`!
      let i₀ : Fin (q + 1) := ⟨(j₀.1 + q - 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
      have huniq_to_v : ∀ i : Fin (q + 1), G.adj (f i) v_star → i = i₀ := by
        intro i hiv
        let d : ℕ := (i.1 + (q + 1) - j₀.1) % (q + 1)
        have hd_lt : d < q + 1 := Nat.mod_lt _ (Nat.succ_pos q)
        have hjd : (j₀.1 + d) % (q + 1) = i.1 := by
          dsimp only [d]
          rw [Nat.add_mod_mod, show j₀.1 + (i.1 + (q + 1) - j₀.1) = i.1 + (q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        have hwalk : ReachIn G d (f j₀) (f i) := by
          have := hf_walk d j₀
          have hidx : (⟨(j₀.1 + d) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = i :=
            Fin.ext hjd
          rwa [hidx] at this
        have hcyc : ReachIn G (d + 2) v_star v_star := by
          have h1step : ReachIn G 1 v_star (f j₀) := ⟨f j₀, hv_fj₀, rfl⟩
          have h1 := reachIn_trans h1step hwalk
          have h2 := hasDirWalk_snoc G h1 hiv
          simpa [show 1 + d + 1 = d + 2 by omega] using h2
        have hd_ge : q - 1 ≤ d := by
          by_contra hlt
          exact hQ (d + 2) (by omega) (by omega) ⟨v_star, hcyc⟩
        have hd_neq : d ≠ q := by
          intro hdq
          -- Splicing `f i → v_star → f j₀` into `C` gives a Hamiltonian `(q + 2)`-cycle!
          let g : Fin (q + 2) → V := fun k =>
            if hk : k.1 < q + 1 then f ⟨(j₀.1 + k.1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
            else v_star
          have hginj : Function.Injective g := by
            intro a b hab
            by_cases ha : a.1 < q + 1 <;> by_cases hb : b.1 < q + 1
            · simp only [g, ha, hb, ↓reduceDIte] at hab
              have h1 := congrArg Fin.val (hfinj hab)
              change (j₀.1 + a.1) % (q + 1) = (j₀.1 + b.1) % (q + 1) at h1
              apply Fin.ext
              by_cases ha1 : j₀.1 + a.1 < q + 1 <;> by_cases hb1 : j₀.1 + b.1 < q + 1
              · rw [Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt hb1] at h1; omega
              · rw [Nat.mod_eq_of_lt ha1, show j₀.1 + b.1 = (j₀.1 + b.1 - (q + 1)) + (q + 1) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
              · rw [Nat.mod_eq_of_lt hb1, show j₀.1 + a.1 = (j₀.1 + a.1 - (q + 1)) + (q + 1) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
              · rw [show j₀.1 + a.1 = (j₀.1 + a.1 - (q + 1)) + (q + 1) by omega,
                  show j₀.1 + b.1 = (j₀.1 + b.1 - (q + 1)) + (q + 1) by omega,
                  Nat.add_mod_right, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
            · simp only [g, ha, hb, ↓reduceDIte] at hab
              exact absurd (hab ▸ Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) hv_star_notC
            · simp only [g, ha, hb, ↓reduceDIte] at hab
              exact absurd (hab.symm ▸ Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) hv_star_notC
            · exact Fin.ext (by omega)
          refine hham ⟨g, hginj, fun k => by dsimp only [g]; split_ifs; exact hfmem _; exact hv_star_R, ?_⟩
          intro k
          by_cases hk : k.1 < q
          · have hk1 : k.1 < q + 1 := by omega
            have hk2 : (k.1 + 1) % (q + 2) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have hk3 : k.1 + 1 < q + 1 := by omega
            dsimp only [g]
            simp only [hk1, hk2, hk3, ↓reduceDIte]
            have hstep := hfadj ⟨(j₀.1 + k.1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
            have hidx : (⟨((j₀.1 + k.1) % (q + 1) + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) =
                ⟨(j₀.1 + (k.1 + 1)) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ := by
              apply Fin.ext; simp only [Nat.mod_add_mod, show j₀.1 + k.1 + 1 = j₀.1 + (k.1 + 1) by omega]
            rwa [hidx] at hstep
          · by_cases hkq : k.1 = q
            · have hk1 : k.1 < q + 1 := by omega
              have hk2 : (k.1 + 1) % (q + 2) = q + 1 := by rw [hkq]; exact Nat.mod_eq_of_lt (by omega)
              have hk3 : ¬ (q + 1 < q + 1) := Nat.lt_irrefl _
              dsimp only [g]
              simp only [hk1, hk2, hk3, ↓reduceDIte]
              have hi_eq : (⟨(j₀.1 + k.1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = i :=
                Fin.ext (by
                  change (j₀.1 + k.1) % (q + 1) = i.1
                  have hkd : j₀.1 + k.1 = j₀.1 + d := by omega
                  rw [hkd]
                  exact hjd)
              rwa [hi_eq]
            · have hkq1 : k.1 = q + 1 := by omega
              have hk1 : ¬ (k.1 < q + 1) := by omega
              have hk2 : (k.1 + 1) % (q + 2) = 0 := by rw [hkq1]; exact Nat.mod_self _
              have hk3 : (0 : ℕ) < q + 1 := Nat.succ_pos q
              dsimp only [g]
              simp only [hk1, hk2, hk3, ↓reduceDIte, add_zero]
              have hj_eq : (⟨j₀.1 % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = j₀ :=
                Fin.ext (Nat.mod_eq_of_lt j₀.2)
              rwa [hj_eq]
        have hd_val : d = q - 1 := by omega
        apply Fin.ext
        change i.1 = (j₀.1 + q - 1) % (q + 1)
        rw [← hjd, hd_val, show j₀.1 + (q - 1) = j₀.1 + q - 1 by omega]
      -- Every `i ≠ i₀` (`q` vertices on `C`) has unique out-neighbor `f (i + 1)` in `R`!
      let Good : Finset (Fin (q + 1)) := Finset.univ.erase i₀
      have hGood_card : Good.card = q := by
        simp [Good]
      let σ : Fin (q + 1) → V := fun i => f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
      have hσ_inj : Function.Injective σ := by
        intro a b hab
        have h1 := congrArg Fin.val (hfinj hab)
        change (a.1 + 1) % (q + 1) = (b.1 + 1) % (q + 1) at h1
        apply Fin.ext
        by_cases ha : a.1 + 1 < q + 1 <;> by_cases hb : b.1 + 1 < q + 1
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1; omega
        · have hb' : b.1 + 1 = q + 1 := by omega
          rw [Nat.mod_eq_of_lt ha, hb', Nat.mod_self] at h1; omega
        · have ha' : a.1 + 1 = q + 1 := by omega
          rw [ha', Nat.mod_self, Nat.mod_eq_of_lt hb] at h1; omega
        · omega
      have hw_σ : ∀ i ∈ Good, δ ≤ w (σ i) := by
        intro i hi
        have hne : i ≠ i₀ := (Finset.mem_erase.1 hi).1
        have hsub : G.outN {f i} ⊆ {σ i} := by
          intro y hy
          rcases G.mem_outN.1 hy with ⟨x, hx, hxy⟩
          rw [Finset.mem_singleton] at hx
          have hfiy : G.adj (f i) y := hx ▸ hxy
          have hyR : y ∈ R := hRclosed (f i) (hfmem i) hy
          by_cases hyC : y ∈ C
          · rcases Finset.mem_image.1 hyC with ⟨j, _, rfl⟩
            have hch := isDirCycleSet_chordless hQ hfadj hfiy
            rw [Finset.mem_singleton]; exact congrArg f (Fin.ext hch)
          · have hyv : y = v_star := by
              have hmem : y ∈ R \ C := Finset.mem_sdiff.2 ⟨hyR, hyC⟩
              rw [hRC_eq, Finset.mem_singleton] at hmem; exact hmem
            exact absurd (huniq_to_v i (hyv ▸ hfiy)) hne
        have hle := DegeneratePeeling.wSet_mono hsub (fun v _ => hw0 v)
        simpa [wOutDeg, wSet] using le_trans (hRdeg (f i) (hfmem i)) hle
      calc (q : ℝ) * δ
          = (Good.card : ℝ) * δ := by rw [hGood_card]
        _ = ∑ _i ∈ Good, δ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i ∈ Good, w (σ i) := Finset.sum_le_sum hw_σ
        _ = wSet w (Good.image σ) := by
            unfold wSet; rw [Finset.sum_image (fun _ _ _ _ h => hσ_inj h)]
        _ ≤ wSet w R := DegeneratePeeling.wSet_mono
            (fun y hy => by rcases Finset.mem_image.1 hy with ⟨i, _, rfl⟩; exact hfmem _)
            (fun v _ => hw0 v)

/-- **Theorem A.2e (Part 1 — Master Zero-Table Local Seed-Ball Inequality at `0 < δ ≤ q + 2`):**
For ALL `q ≥ 2`, `0 < δ ≤ q + 2`, `QFree G q`, arbitrary real weights `w v ≥ 1` (unbounded `w_max`),
every `1 ≤ j ≤ q` with `j = 1 ∨ δ ≤ 2 * (q - j + 2)`, every `R : Finset V` with
`∀ x ∈ J_{j-1}(R), δ ≤ wOutDeg G w x`, and every `0 < s ≤ min δ (w(R))`:
`(j - 1) * δ + min s (2 * (q - j + 1)) ≤ w(J_j(R)) + packTrapCharge G w q δ (J_{j-1}(R))`. -/
theorem realWeighted_local_seedBall_secondSubdiagonal_allQ
    {q : ℕ} (hq : 2 ≤ q) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 2 : ℕ) : ℝ)) :
    ∀ j : ℕ, 1 ≤ j → j ≤ q → (j = 1 ∨ δ ≤ 2 * ((q - j + 2 : ℕ) : ℝ)) →
      ∀ (G : Digraph V) (_hQ : GaloisResidual.QFree G q) (w : V → ℝ) (_hw : ∀ v, (1 : ℝ) ≤ w v)
        (R : Finset V) (s : ℝ) (_hs_pos : 0 < s) (_hs_δ : s ≤ δ) (_hs_R : s ≤ wSet w R)
        (_hdeg : ∀ u ∈ seedBall G R (j - 1), δ ≤ wOutDeg G w u),
        ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤
          wSet w (seedBall G R j) + packTrapCharge G w q δ (seedBall G R (j - 1)) := by
  intro j
  induction j with
  | zero => intro hj1; omega
  | succ j_prev ih_j =>
    intro hj1 hjq h2
    cases j_prev with
    | zero =>
      -- `j = 1`: trivial!
      intro G _ w _ R s _ _ hs_R _
      have hmin : min s (2 * ((q - 1 + 1 : ℕ) : ℝ)) ≤ s := min_le_left _ _
      have hN : 0 ≤ packTrapCharge G w q δ (seedBall G R 0) := packTrapCharge_nonneg _ _ _ _ _
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, seedBall_one]
      linarith
    | succ j_pp =>
      cases j_pp with
      | zero =>
        -- `j = 2`: directly proved in stronger uncapped form by `realWeighted_radiusTwo_packTrapCharge`!
        intro G hQ w hw R s hs_pos hs_δ hs_R hdeg
        have hrad2 := realWeighted_radiusTwo_packTrapCharge hq hQ hw hδ_pos hδ_le hs_pos hs_δ hs_R
          (by simpa [seedBall_one] using hdeg)
        have hmin : min s (2 * ((q - 2 + 1 : ℕ) : ℝ)) ≤ s := min_le_left _ _
        simp only [show 2 - 1 = 1 by rfl, Nat.cast_one, one_mul, seedBall_one] at hrad2 ⊢
        linarith
      | succ j_ppp =>
        -- `j = j_ppp + 3 ≥ 3`, so `γ = q - j + 1` obeys `1 ≤ γ ≤ q - 2 ≤ q - 1`!
        let j : ℕ := j_ppp + 3
        change 1 ≤ j at hj1
        change j ≤ q at hjq
        change j = 1 ∨ δ ≤ 2 * ((q - j + 2 : ℕ) : ℝ) at h2
        have hj3 : 3 ≤ j := by omega
        have hj2 : 2 ≤ j := by omega
        have hj_pos : 1 ≤ j - 1 := by omega
        have hδ_prev : δ ≤ 2 * ((q - (j - 1) + 1 : ℕ) : ℝ) := by
          rcases h2 with h1 | h2'
          · omega
          · simpa [show q - (j - 1) + 1 = q - j + 2 by omega] using h2'
        have ih_prev : ∀ (G : Digraph V) (_hQ : GaloisResidual.QFree G q) (w : V → ℝ)
            (_hw : ∀ v, (1 : ℝ) ≤ w v) (R : Finset V) (s : ℝ) (_hs_pos : 0 < s)
            (_hs_δ : s ≤ δ) (_hs_R : s ≤ wSet w R)
            (_hdeg : ∀ u ∈ seedBall G R (j - 2), δ ≤ wOutDeg G w u),
            ((j - 2 : ℕ) : ℝ) * δ + min s (2 * ((q - (j - 1) + 1 : ℕ) : ℝ)) ≤
              wSet w (seedBall G R (j - 1)) + packTrapCharge G w q δ (seedBall G R (j - 2)) := by
          have h2_prev : j - 1 = 1 ∨ δ ≤ 2 * ((q - (j - 1) + 2 : ℕ) : ℝ) := by
            right
            have hle : ((q - (j - 1) + 1 : ℕ) : ℝ) ≤ ((q - (j - 1) + 2 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_succ _
            linarith
          simpa [show j - 1 = j_ppp + 2 by omega, show j - 2 = j_ppp + 1 by omega] using
            ih_j (by omega) (by omega) h2_prev
        -- Inner strong induction on `m = (seedBall G R (j - 1)).card`.
        suffices hmain : ∀ m : ℕ,
            ∀ (G : Digraph V) (_hQ : GaloisResidual.QFree G q) (w : V → ℝ) (_hw : ∀ v, (1 : ℝ) ≤ w v)
              (R : Finset V) (s : ℝ) (_hs_pos : 0 < s) (_hs_δ : s ≤ δ) (_hs_R : s ≤ wSet w R)
              (_hdeg : ∀ u ∈ seedBall G R (j - 1), δ ≤ wOutDeg G w u),
              (seedBall G R (j - 1)).card = m →
              ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤
                wSet w (seedBall G R j) + packTrapCharge G w q δ (seedBall G R (j - 1)) from
          fun G hQ w hw R s hs_pos hs_δ hs_R hdeg =>
            hmain (seedBall G R (j - 1)).card G hQ w hw R s hs_pos hs_δ hs_R hdeg rfl
        intro m
        induction m using Nat.strong_induction_on with
        | h m ih_m =>
          intro G₀ hQ₀ w hw R₀ s hs_pos hs_δ hs_R₀ hdeg₀ hXcard
          by_contra hfail₀
          push Not at hfail₀
          -- Step 1: Shrink `R₀` to minimal-cardinality `R ⊆ R₀` with `s ≤ wSet w R`, so `|R| ≤ q + 2`.
          have hexR : ∃ k : ℕ, ∃ R' : Finset V, R' ⊆ R₀ ∧ R'.card = k ∧ s ≤ wSet w R' :=
            ⟨R₀.card, R₀, Subset.rfl, rfl, hs_R₀⟩
          rcases Nat.find_spec hexR with ⟨R, hRR₀, hRcard, hs_R⟩
          have hR_ne : R.Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            rw [hemp] at hs_R
            simp [wSet] at hs_R; linarith
          have hR_card_le : R.card ≤ q + 2 := by
            obtain ⟨v₀, hv₀⟩ := hR_ne
            have hlt : wSet w (R.erase v₀) < s := by
              by_contra hge
              push Not at hge
              exact Nat.find_min hexR (by rw [← hRcard]; exact Finset.card_erase_lt_of_mem hv₀)
                ⟨R.erase v₀, Subset.trans (Finset.erase_subset v₀ R) hRR₀, rfl, hge⟩
            have h1 : ((R.erase v₀).card : ℝ) ≤ wSet w (R.erase v₀) :=
              card_le_wSet_of_one_le fun v _ => hw v
            have h2 : ((R.erase v₀).card : ℝ) < ((q + 2 : ℕ) : ℝ) := by linarith
            have h3 : (R.erase v₀).card < q + 2 := by exact_mod_cast h2
            rw [Finset.card_erase_of_mem hv₀] at h3
            have hpos : 0 < R.card := Finset.card_pos.2 ⟨v₀, hv₀⟩
            omega
          have hXR_sub : seedBall G₀ R (j - 1) ⊆ seedBall G₀ R₀ (j - 1) :=
            seedBall_mono_seed G₀ hRR₀ (j - 1)
          have hYR_sub : seedBall G₀ R j ⊆ seedBall G₀ R₀ j := seedBall_mono_seed G₀ hRR₀ j
          have hdegR : ∀ u ∈ seedBall G₀ R (j - 1), δ ≤ wOutDeg G₀ w u :=
            fun u hu => hdeg₀ u (hXR_sub hu)
          have hfailR : wSet w (seedBall G₀ R j) + packTrapCharge G₀ w q δ (seedBall G₀ R (j - 1)) <
              ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) := by
            have hYle := DegeneratePeeling.wSet_mono hYR_sub (fun v _ => le_trans zero_le_one (hw v))
            have hNle := packTrapCharge_mono G₀ w q δ hXR_sub
            linarith
          have hXcard_le : (seedBall G₀ R (j - 1)).card ≤ m := by
            rw [← hXcard]; exact Finset.card_le_card hXR_sub
          -- Step 2: Restrict outgoing arcs to `X := seedBall G₀ R (j - 1)`.
          let X : Finset V := seedBall G₀ R (j - 1)
          let Y : Finset V := seedBall G₀ R j
          let G : Digraph V := restrictOut G₀ X
          have hQ : GaloisResidual.QFree G q := qFree_restrictOut hQ₀ X
          have hseed_eq : ∀ r : ℕ, r ≤ j → seedBall G R r = seedBall G₀ R r := fun r hr =>
            seedBall_restrictOut_eq G₀ R X Subset.rfl r (by omega)
          have hX_eq : seedBall G R (j - 1) = X := hseed_eq (j - 1) (by omega)
          have hY_eq : seedBall G R j = Y := hseed_eq j le_rfl
          have hRX : R ⊆ X := subset_seedBall_of_pos G₀ R hj_pos
          have hXY : X ⊆ Y := seedBall_mono_radius G₀ R (by omega)
          have hdeg : ∀ u ∈ X, δ ≤ wOutDeg G w u := fun u hu => by
            rw [restrictOut_wOutDeg_of_mem G₀ X w hu]; exact hdegR u hu
          have hno_out : ∀ a b : V, G.adj a b → a ∈ X := fun _ _ h => h.1
          have hfailG : wSet w Y + packTrapCharge G w q δ X <
              ((j - 1 : ℕ) : ℝ) * δ + min s (2 * ((q - j + 1 : ℕ) : ℝ)) := by
            rwa [packTrapCharge_restrictOut G₀ w q δ Subset.rfl]
          -- Step 3: Outer IH gives punctured `(j - 1)`-ball bound for every `c ∈ R`.
          have hroot_ball : ∀ c ∈ R,
              ((j - 1 : ℕ) : ℝ) * δ ≤
                wSet w (puncturedOutBall G c (j - 1)) + packTrapCharge G w q δ X := by
            intro c hcR
            have hsubX : seedBall G (G.outN {c}) (j - 2) ⊆ X := by
              rw [← hX_eq]
              simpa [show j - 2 + 1 = j - 1 by omega] using seedBall_outN_pt_subset G hcR (j - 2)
            have hdeg_c : ∀ u ∈ seedBall G (G.outN {c}) (j - 2), δ ≤ wOutDeg G w u :=
              fun u hu => hdeg u (hsubX hu)
            have hih := ih_prev G hQ w hw (G.outN {c}) δ hδ_pos le_rfl (hdeg c (hRX hcR)) hdeg_c
            rw [seedBall_outN_eq_puncturedOutBall hQ c (by omega), min_eq_left hδ_prev] at hih
            have hN_le := packTrapCharge_mono G w q δ hsubX
            have hj_cast : ((j - 1 : ℕ) : ℝ) = ((j - 2 : ℕ) : ℝ) + 1 := by
              have : j - 1 = (j - 2) + 1 := by omega
              exact_mod_cast this
            rw [hj_cast, add_mul, one_mul]
            linarith
          -- Step 4: Every `v ∈ X` has a parent in `X`.
          have hpred : ∀ v ∈ X, ∃ p ∈ X, G.adj p v := by
            intro v hvX
            by_cases hvR : v ∈ R
            · by_contra hno_in
              push Not at hno_in
              have hno_in' : ∀ a : V, ¬ G.adj a v := fun a hav => hno_in a (hno_out a v hav) hav
              by_cases hR1 : R = {v}
              · have hv_out_sub_X : seedBall G (G.outN {v}) (j - 2) ⊆ X := by
                  rw [← hX_eq]
                  simpa [show j - 2 + 1 = j - 1 by omega] using seedBall_outN_pt_subset G hvR (j - 2)
                have hv_out_sub_Y : seedBall G (G.outN {v}) (j - 1) ⊆ Y := by
                  rw [← hY_eq]
                  simpa [show j - 1 + 1 = j by omega] using seedBall_outN_pt_subset G hvR (j - 1)
                have hv_not_out : v ∉ seedBall G (G.outN {v}) (j - 1) := by
                  rw [seedBall_outN_eq_puncturedOutBall hQ v (by omega)]
                  exact notMem_puncturedOutBall_self G v (j - 1)
                have hY_ge : w v + wSet w (seedBall G (G.outN {v}) (j - 1)) ≤ wSet w Y := by
                  have hsub : insert v (seedBall G (G.outN {v}) (j - 1)) ⊆ Y :=
                    Finset.insert_subset (hXY hvX) hv_out_sub_Y
                  have hle := DegeneratePeeling.wSet_mono hsub
                    (fun u _ => le_trans zero_le_one (hw u))
                  unfold wSet at hle ⊢
                  rwa [Finset.sum_insert hv_not_out] at hle
                have hwv : s ≤ w v := by
                  rw [hR1] at hs_R; simpa [wSet] using hs_R
                have hih := ih_prev G hQ w hw (G.outN {v}) δ hδ_pos le_rfl (hdeg v hvX)
                  (fun u hu => hdeg u (hv_out_sub_X hu))
                rw [min_eq_left hδ_prev] at hih
                have hN_le := packTrapCharge_mono G w q δ hv_out_sub_X
                have hj_cast : ((j - 1 : ℕ) : ℝ) = ((j - 2 : ℕ) : ℝ) + 1 := by
                  have : j - 1 = (j - 2) + 1 := by omega
                  exact_mod_cast this
                have hmin : min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤ s := min_le_left _ _
                rw [hj_cast, add_mul, one_mul] at hfailG
                linarith
              · have hex_z : ∃ z ∈ R, z ≠ v := by
                  by_contra hall
                  push Not at hall
                  apply hR1
                  ext x
                  simp only [Finset.mem_singleton]
                  exact ⟨fun hx => hall x hx, fun hx => hx ▸ hvR⟩
                rcases hex_z with ⟨z, hzR, hzv⟩
                let G' := transferGraph G v z
                let w' := transferWeight w v z
                let R' : Finset V := R.erase v
                have hsubG' : Subdigraph G' G :=
                  transferGraph_subdigraph_of_parents fun a hav => absurd hav (hno_in' a)
                have hQ' : GaloisResidual.QFree G' q := qFree_mono hsubG' hQ
                have hw' : ∀ x, (1 : ℝ) ≤ w' x := one_le_transferWeight hw v z
                have hs_R' : s ≤ wSet w' R' := by
                  rwa [wSet_transfer_erase_eq w hvR hzR hzv.symm]
                have hX'_sub : seedBall G' R' (j - 1) ⊆ X.erase v := by
                  intro x hx
                  have hxX : x ∈ X := hX_eq ▸ seedBall_mono_seed G (Finset.erase_subset v R) (j - 1)
                    (seedBall_mono_graph hsubG' R' (j - 1) hx)
                  have hxv : x ≠ v := fun heq =>
                    notMem_seedBall_transfer G (Finset.notMem_erase v R) (j - 1) (heq ▸ hx)
                  exact Finset.mem_erase.2 ⟨hxv, hxX⟩
                have hY'_sub : seedBall G' R' j ⊆ Y.erase v := by
                  intro x hx
                  have hxY : x ∈ Y := hY_eq ▸ seedBall_mono_seed G (Finset.erase_subset v R) j
                    (seedBall_mono_graph hsubG' R' j hx)
                  have hxv : x ≠ v := fun heq =>
                    notMem_seedBall_transfer G (Finset.notMem_erase v R) j (heq ▸ hx)
                  exact Finset.mem_erase.2 ⟨hxv, hxY⟩
                have hdeg' : ∀ x ∈ seedBall G' R' (j - 1), δ ≤ wOutDeg G' w' x := by
                  intro x hx
                  have hx_er := hX'_sub hx
                  exact le_trans (hdeg x (Finset.mem_erase.1 hx_er).2)
                    (wOutDeg_le_transfer G (fun y => le_trans zero_le_one (hw y))
                      hzv.symm (hno_in' z) (Finset.mem_erase.1 hx_er).1)
                have hcard_lt : (seedBall G' R' (j - 1)).card < m :=
                  lt_of_le_of_lt (Finset.card_le_card hX'_sub)
                    (lt_of_lt_of_le (Finset.card_erase_lt_of_mem hvX) hXcard_le)
                have hIH := ih_m _ hcard_lt G' hQ' w' hw' R' s hs_pos hs_δ hs_R' hdeg' rfl
                have hY'_le : wSet w' (seedBall G' R' j) ≤ wSet w Y := by
                  calc wSet w' (seedBall G' R' j)
                      ≤ wSet w' (Y.erase v) :=
                        DegeneratePeeling.wSet_mono hY'_sub fun y _ => le_trans zero_le_one (hw' y)
                    _ = wSet w Y := wSet_transfer_erase_eq w (hXY hvX) (hXY (hRX hzR)) hzv.symm
                have hN'_le : packTrapCharge G' w' q δ (seedBall G' R' (j - 1)) ≤
                    packTrapCharge G w q δ X := by
                  calc packTrapCharge G' w' q δ (seedBall G' R' (j - 1))
                      ≤ packTrapCharge G' w' q δ (X.erase v) := packTrapCharge_mono G' w' q δ hX'_sub
                    _ ≤ packTrapCharge G w q δ (X.erase v) :=
                        packTrapCharge_transfer_le hq hQ hw hδ_le hzv.symm (hno_in' z)
                          (Finset.notMem_erase v X) (fun x hx => hdeg x (Finset.mem_erase.1 hx).2)
                          (Or.inl hsubG')
                    _ ≤ packTrapCharge G w q δ X :=
                        packTrapCharge_mono G w q δ (Finset.erase_subset v X)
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
            have hQ' : GaloisResidual.QFree G' q := qFree_mono hsubG' hQ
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
            have hcard_lt : (seedBall G' R (j - 1)).card < m :=
              lt_of_le_of_lt (Finset.card_le_card hX'_sub)
                (lt_of_lt_of_le (Finset.card_erase_lt_of_mem hvX) hXcard_le)
            have hIH := ih_m _ hcard_lt G' hQ' w' hw' R s hs_pos hs_δ hs_R' hdeg' rfl
            have hY'_le : wSet w' (seedBall G' R j) ≤ wSet w Y := by
              calc wSet w' (seedBall G' R j)
                  ≤ wSet w' (Y.erase v) :=
                    DegeneratePeeling.wSet_mono hY'_sub fun y _ => le_trans zero_le_one (hw' y)
                _ = wSet w Y := wSet_transfer_erase_eq w (hXY hvX) hzY hzv.symm
            have hN'_le : packTrapCharge G' w' q δ (seedBall G' R (j - 1)) ≤
                packTrapCharge G w q δ X := by
              calc packTrapCharge G' w' q δ (seedBall G' R (j - 1))
                  ≤ packTrapCharge G' w' q δ (X.erase v) := packTrapCharge_mono G' w' q δ hX'_sub
                _ ≤ packTrapCharge G w q δ (X.erase v) :=
                    packTrapCharge_transfer_le hq hQ hw hδ_le hzv.symm hzv_nadj
                      (Finset.notMem_erase v X) (fun x hx => hdeg x (Finset.mem_erase.1 hx).2)
                      (Or.inl hsubG')
                _ ≤ packTrapCharge G w q δ X :=
                    packTrapCharge_mono G w q δ (Finset.erase_subset v X)
            linarith
          -- Step 6: Extract anchor `c ∈ R` with outside parent `u₀ ∈ X \ R`.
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
              have hR_card_ge : q + 1 ≤ R.card := by
                by_contra hlt
                rcases exists_source_of_card_le_q hQ hR_ne (by omega : R.card ≤ q) with ⟨c, hcR, hcsrc⟩
                rcases hsrc c hcR with ⟨p, hpR, hpc⟩
                exact hcsrc p hpR hpc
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
              · -- Sourceless `R` with NO outside entry from `X \ R`: closed by outer IH on `B_ext` or `closed_trap_weight_ge_q_mul_delta`!
                exfalso
                push Not at hentry
                let B_ext : Finset V := outBoundary G R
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
                have hY_split : wSet w R + wSet w (seedBall G B_ext (j - 1)) ≤ wSet w Y := by
                  have h1 := DegeneratePeeling.wSet_mono
                    (Finset.union_subset (Subset.trans hRX hXY) hJB_curr_sub_Y)
                    (fun v _ => le_trans zero_le_one (hw v))
                  unfold wSet at h1 ⊢
                  rw [Finset.sum_union (hJB_disj (j - 1) le_rfl)] at h1
                  exact h1
                have hj_cast : ((j - 1 : ℕ) : ℝ) = ((j - 2 : ℕ) : ℝ) + 1 := by
                  have : j - 1 = (j - 2) + 1 := by omega
                  exact_mod_cast this
                have hmin_s : min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤ s := min_le_left _ _
                by_cases hRsink : ∃ u ∈ R, ∀ y ∈ R, ¬ G.adj u y
                · -- Sink `u ∈ R`: `G.outN {u} ⊆ B_ext`, so `δ ≤ w(B_ext)`!
                  rcases hRsink with ⟨u, huR, hu_sink⟩
                  have hu_sub_B : G.outN {u} ⊆ B_ext := by
                    intro y hy
                    rcases G.mem_outN.1 hy with ⟨x, hx, hxy⟩
                    rw [Finset.mem_singleton] at hx
                    have huy : G.adj u y := hx ▸ hxy
                    exact mem_outBoundary.2 ⟨fun hyR => hu_sink y hyR huy, ⟨u, huR, huy⟩⟩
                  have hδ_le_B : δ ≤ wSet w B_ext :=
                    le_trans (hdeg u (hRX huR))
                      (DegeneratePeeling.wSet_mono hu_sub_B (fun v _ => le_trans zero_le_one (hw v)))
                  have hihB := ih_prev G hQ w hw B_ext δ hδ_pos le_rfl hδ_le_B
                    (fun x hx => hdeg x (hJB_prev_sub_X hx))
                  rw [min_eq_left hδ_prev] at hihB
                  have hN_le := packTrapCharge_mono G w q δ hJB_prev_sub_X
                  rw [hj_cast, add_mul, one_mul] at hfailG
                  linarith
                · -- `G[R]` is BOTH sourceless and sink-free!
                  push Not at hRsink
                  have hRss : ∀ x ∈ R, (∃ p ∈ R, G.adj p x) ∧ (∃ y ∈ R, G.adj x y) :=
                    fun x hx => ⟨hsrc x hx, hRsink x hx⟩
                  by_cases hBemp : B_ext = ∅
                  · have hRclosed : ∀ x ∈ R, G.outN {x} ⊆ R := by
                      intro x hxR y hyO
                      by_contra hy_notR
                      rcases G.mem_outN.1 hyO with ⟨z, hz, hzy⟩
                      rw [Finset.mem_singleton] at hz
                      have hyB : y ∈ B_ext := mem_outBoundary.2 ⟨hy_notR, ⟨x, hxR, hz ▸ hzy⟩⟩
                      rw [hBemp] at hyB
                      exact Finset.notMem_empty y hyB
                    have hR_ge := closed_trap_weight_ge_q_mul_delta hq hQ hw (le_of_lt hδ_pos)
                      hR_card_ge hR_card_le hRss hRclosed (fun x hx => hdeg x (hRX hx))
                    have hRY := DegeneratePeeling.wSet_mono (Subset.trans hRX hXY)
                      (fun v _ => le_trans zero_le_one (hw v))
                    have hN_nn := packTrapCharge_nonneg G w q δ X
                    have hj_le_q : ((j - 1 : ℕ) : ℝ) + 1 ≤ (q : ℝ) := by
                      have : j - 1 + 1 ≤ q := by omega
                      exact_mod_cast this
                    have hmin_δ : min s (2 * ((q - j + 1 : ℕ) : ℝ)) ≤ δ := le_trans hmin_s hs_δ
                    nlinarith
                  · have hBne : B_ext.Nonempty := Finset.nonempty_iff_ne_empty.2 hBemp
                    have hwB_pos : 0 < wSet w B_ext := by
                      have h1 : (B_ext.card : ℝ) ≤ wSet w B_ext := card_le_wSet_of_one_le fun v _ => hw v
                      have h2 : (1 : ℝ) ≤ (B_ext.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hBne
                      linarith
                    let sB : ℝ := min δ (wSet w B_ext)
                    have hsB_pos : 0 < sB := lt_min hδ_pos hwB_pos
                    have hsB_δ : sB ≤ δ := min_le_left _ _
                    have hsB_B : sB ≤ wSet w B_ext := min_le_right _ _
                    have hihB := ih_prev G hQ w hw B_ext sB hsB_pos hsB_δ hsB_B
                      (fun x hx => hdeg x (hJB_prev_sub_X hx))
                    rw [min_eq_left (le_trans hsB_δ hδ_prev)] at hihB
                    have hdef_eq : trapDeficit G w δ R = 2 * δ - wSet w R - wSet w B_ext :=
                      trapDeficit_eq_cycleCharge G w δ R
                    have hN_split : max 0 (trapDeficit G w δ R) +
                        packTrapCharge G w q δ (seedBall G B_ext (j - 2)) ≤
                        packTrapCharge G w q δ X := by
                      by_cases hdef_pos : 0 < trapDeficit G w δ R
                      · rw [max_eq_right (le_of_lt hdef_pos)]
                        have hLR : IsLightTrap2 G w q δ R :=
                          ⟨hR_card_ge, hR_card_le, hRss, fun x hx => hdeg x (hRX hx), hdef_pos⟩
                        exact packTrapCharge_disjoint_insert_le G w q δ hRX hJB_prev_sub_X
                          (hJB_disj (j - 2) (by omega)) hLR
                      · push Not at hdef_pos
                        rw [max_eq_left hdef_pos, zero_add]
                        exact packTrapCharge_mono G w q δ hJB_prev_sub_X
                    have hδs : δ + s ≤ wSet w R + sB + max 0 (trapDeficit G w δ R) := by
                      rw [hdef_eq]
                      dsimp only [sB]
                      by_cases hδB : δ ≤ wSet w B_ext
                      · rw [min_eq_left hδB]
                        linarith [le_max_left (0 : ℝ) (2 * δ - wSet w R - wSet w B_ext)]
                      · push Not at hδB
                        rw [min_eq_right (le_of_lt hδB)]
                        linarith [le_max_right (0 : ℝ) (2 * δ - wSet w R - wSet w B_ext)]
                    rw [hj_cast, add_mul, one_mul] at hfailG
                    linarith
          -- Step 7: Backward ball `B_γ` (`γ = q - j + 1 ≤ q - 2 ≤ q - 1`) from anchor `c`.
          rcases hanchor with ⟨c, hcR, ⟨u₀, hu₀W1, hu₀R⟩, hbranch⟩
          have hcX : c ∈ X := hRX hcR
          let γ : ℕ := q - j + 1
          have hγ1 : 1 ≤ γ := by omega
          have hγ_le : γ ≤ q - 1 := by omega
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
          -- Strict inequality `w(B_γ) < δ ≤ q + 2` yields `|B_γ| ≤ q + 1`, so Lemma A.2a gives `|B_{h-1}| ≤ q`!
          have hBγ_card_le_q1 : (B γ).card ≤ q + 1 := by
            have h1 : ((B γ).card : ℝ) ≤ wSet w (B γ) := card_le_wSet_of_one_le fun v _ => hw v
            have h2 : ((B γ).card : ℝ) < ((q + 2 : ℕ) : ℝ) :=
              lt_of_le_of_lt h1 (lt_of_lt_of_le hBγ_lt_δ hδ_le)
            have h3 : (B γ).card < q + 2 := by exact_mod_cast h2
            omega
          have hB_prefix_le_q : ∀ h : ℕ, 1 ≤ h → h ≤ γ → (B (h - 1)).card ≤ q := fun h hh1 hhγ =>
            backBall_card_le_q_of_lt_succ_succ hq hγ_le hh1 hhγ hQ hcX hpred hBγ_card_le_q1
          -- Step 8: Every `W h` for `3 ≤ h ≤ γ` has cardinality at least `2`.
          have hWh_ge2_of_ge3 : ∀ h : ℕ, 3 ≤ h → h ≤ γ → 2 ≤ (W h).card := by
            intro h hh3 hhγ
            obtain ⟨h', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
            have hh'2 : 2 ≤ h' := by omega
            have hBh1_card : (B h').card ≤ q := by
              simpa using hB_prefix_le_q (h' + 1) (by omega) hhγ
            have hWh_ne : (W (h' + 1)).Nonempty := backLayer_succ_nonempty hQ hcX hpred hBh1_card
            by_contra hlt2
            change ¬ 2 ≤ (W (h' + 1)).card at hlt2
            have hWh1 : (W (h' + 1)).card = 1 := by
              have := Finset.card_pos.2 hWh_ne; omega
            rcases Finset.card_eq_one.1 hWh1 with ⟨p, hWh_eq⟩
            have hpW : p ∈ W (h' + 1) := hWh_eq ▸ Finset.mem_singleton_self p
            have hpX : p ∈ X := backBall_subset G X c (h' + 1) (Finset.mem_sdiff.1 hpW).1
            have hp_notB : p ∉ B h' := (Finset.mem_sdiff.1 hpW).2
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
            have hyu : y ≠ u₀ := fun heq => hu₀R (heq ▸ hyR)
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
            have hQ' : GaloisResidual.QFree G' q :=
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
            have hcard_lt : (seedBall G' R (j - 1)).card < m :=
              lt_of_le_of_lt (Finset.card_le_card hX'_sub)
                (lt_of_lt_of_le (Finset.card_erase_lt_of_mem huX) hXcard_le)
            have hIH := ih_m _ hcard_lt G' hQ' w' hw' R s hs_pos hs_δ hs_R' hdeg' rfl
            have hY'_le : wSet w' (seedBall G' R j) ≤ wSet w Y := by
              calc wSet w' (seedBall G' R j)
                  ≤ wSet w' (Y.erase u₀) :=
                    DegeneratePeeling.wSet_mono hY'_sub fun v _ => le_trans zero_le_one (hw' v)
                _ = wSet w Y := wSet_transfer_erase_eq w (hXY huX) hzY huz
            have hN'_le : packTrapCharge G' w' q δ (seedBall G' R (j - 1)) ≤
                packTrapCharge G w q δ X := by
              calc packTrapCharge G' w' q δ (seedBall G' R (j - 1))
                  ≤ packTrapCharge G' w' q δ (X.erase u₀) := packTrapCharge_mono G' w' q δ hX'_sub
                _ ≤ packTrapCharge G w q δ (X.erase u₀) :=
                    packTrapCharge_transfer_le hq hQ hw hδ_le huz hzu
                      (Finset.notMem_erase u₀ X) (fun x hx => hdeg x (Finset.mem_erase.1 hx).2)
                      (Or.inr ⟨B h', p, y, huB, hz_notB, hu_in, hp_notB, hB_entry, hyB, hyu, hpy, hyz⟩)
                _ ≤ packTrapCharge G w q δ X :=
                    packTrapCharge_mono G w q δ (Finset.erase_subset u₀ X)
            linarith
          -- Step 9: Cardinality count `|B_γ| ≥ 2γ` in both branches.
          have hBγ_card_ge : 2 * γ ≤ (B γ).card := by
            rcases hbranch with hW1_disj | hW1_ge2
            · have hW2_ge2 : 2 ≤ γ → 2 ≤ (W 2).card := by
                intro hγ2
                have hB1_card : (B 1).card ≤ q := by simpa using hB_prefix_le_q 2 (by omega) hγ2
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
                have hy_notB0 : y ∉ B 0 := fun hy0 =>
                  hp_notB1 (mem_backBall_succ_of_adj hpX hy0 hpy)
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
                    change 2 * 1 ≤ (B 1).card; omega
                  | succ k'' =>
                    have hprev := ih_k (by omega) (by omega)
                    have hW : 2 ≤ (W (k'' + 2)).card := by
                      cases k'' with
                      | zero => exact hW2_ge2 (by omega)
                      | succ k''' => exact hWh_ge2_of_ge3 (k''' + 3) (by omega) hkγ
                    have h1 : (B (k'' + 2)).card = (B (k'' + 1)).card + (W (k'' + 2)).card :=
                      card_backBall_succ G X c (k'' + 1)
                    change 2 * (k'' + 2) ≤ (B (k'' + 2)).card; omega
              exact hcard_ind γ hγ1 le_rfl
            · change 2 ≤ (W 1).card at hW1_ge2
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
                        have hB1_card : (B 1).card ≤ q := by simpa using hB_prefix_le_q 2 (by omega) hγ2
                        have hW2 : 1 ≤ (W 2).card :=
                          Finset.card_pos.2 (backLayer_succ_nonempty hQ hcX hpred hB1_card)
                        have h2 : (B 2).card = (B 1).card + (W 2).card := card_backBall_succ G X c 1
                        change 2 * 2 ≤ (B 2).card; omega
                      | succ k''' =>
                        have hprev : 2 * (k''' + 2) ≤ (B (k''' + 2)).card := ih_k (by omega) (by omega)
                        have hW := hWh_ge2_of_ge3 (k''' + 3) (by omega) hkγ
                        have h1 : (B (k''' + 3)).card = (B (k''' + 2)).card + (W (k''' + 3)).card :=
                          card_backBall_succ G X c (k''' + 2)
                        change 2 * (k''' + 3) ≤ (B (k''' + 3)).card; omega
                exact hcard_ind γ hγ2 le_rfl
          have hBγ_w_ge : 2 * (γ : ℝ) ≤ wSet w (B γ) := by
            have h1 : ((B γ).card : ℝ) ≤ wSet w (B γ) := card_le_wSet_of_one_le fun v _ => hw v
            have h2 : 2 * (γ : ℝ) ≤ ((B γ).card : ℝ) := by exact_mod_cast hBγ_card_ge
            linarith
          linarith

/-- **Theorem A.3 (Part 1 & 2 — Zero-Table Trap-Free Second-Subdiagonal Order for All Even `q ≥ 2`
and All `q ∈ {1, 2, 3}`):**
Whenever `0 < δ ≤ q + 2`, `w v ≥ 1` (unbounded `w_max`), `∀ v, δ ≤ wOutDeg G w v`, and
`packTrapCharge G w q δ Finset.univ = 0` (no `IsLightTrap2` trap in `G`), for EVERY even `q ≥ 2`
and EVERY `q ∈ {1, 2, 3}`:
`q * δ + (∑ v, (w v)^2) / W ≤ W` and `q * δ + 1 ≤ W`. -/
theorem realWeighted_secondSubdiagonal_trapFree_order [Nonempty V] (G : Digraph V) {q : ℕ}
    (hq : (Even q ∧ 2 ≤ q) ∨ q = 1 ∨ q = 2 ∨ q = 3) (hQ : GaloisResidual.QFree G q)
    {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 2 : ℕ) : ℝ))
    (hdeg : ∀ v, δ ≤ wOutDeg G w v)
    (htrapFree : packTrapCharge G w q δ Finset.univ = 0) :
    ((q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w) ∧
    ((q : ℝ) * δ + 1 ≤ totalWeight w) := by
  have hq1 : 1 ≤ q := by
    rcases hq with ⟨_, h2⟩ | rfl | rfl | rfl <;> omega
  have hW_pos : 0 < totalWeight w := by
    have hcard : (Fintype.card V : ℝ) ≤ totalWeight w := by
      simpa [totalWeight] using card_le_wSet_of_one_le (S := Finset.univ) (fun v _ => hw v)
    have hc : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    linarith
  have hN0 : ∀ S : Finset V, packTrapCharge G w q δ S = 0 := fun S =>
    le_antisymm (le_trans (packTrapCharge_mono G w q δ (Finset.subset_univ S)) (le_of_eq htrapFree))
      (packTrapCharge_nonneg G w q δ S)
  have hsm : (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w := by
    refine realWeighted_order_secondMoment_of_halfRadius G hq1 hQ
      (fun v => le_trans zero_le_one (hw v)) hW_pos fun o j hj1 hjl => ?_
    by_cases hj_eq1 : j = 1
    · subst hj_eq1
      simpa [puncturedOutBall_one, wOutDeg] using hdeg o
    · have hq2 : 2 ≤ q := by omega
      by_cases hq3 : q = 3
      · subst hq3
        have hj_eq2 : j = 2 := by omega
        subst hj_eq2
        have h2 := realWeighted_radiusTwo_packTrapCharge (by omega) hQ hw hδ_pos hδ_le hδ_pos le_rfl
          (hdeg o) (fun x _ => hdeg x)
        rw [seedBall_outN_eq_puncturedOutBall hQ o (by omega), hN0, add_zero] at h2
        push_cast; linarith
      · have heven : Even q := by
          rcases hq with ⟨he, _⟩ | h1 | h2 | h3
          · exact he
          · omega
          · subst h2; exact even_two
          · omega
        rcases heven with ⟨k, rfl⟩
        have hjk : j ≤ k := by omega
        have h2j : δ ≤ 2 * ((k + k - j + 1 : ℕ) : ℝ) := by
          have hnat : k + k + 2 ≤ 2 * (k + k - j + 1) := by omega
          have hcast : ((k + k + 2 : ℕ) : ℝ) ≤ 2 * ((k + k - j + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        have h2j' : j = 1 ∨ δ ≤ 2 * ((k + k - j + 2 : ℕ) : ℝ) := by
          right
          have hle : ((k + k - j + 1 : ℕ) : ℝ) ≤ ((k + k - j + 2 : ℕ) : ℝ) := by
            exact_mod_cast Nat.le_succ _
          linarith
        have hloc := realWeighted_local_seedBall_secondSubdiagonal_allQ hq2 hδ_pos hδ_le j hj1 (by omega)
          h2j' G hQ w hw (G.outN {o}) δ hδ_pos le_rfl (hdeg o) (fun x _ => hdeg x)
        rw [seedBall_outN_eq_puncturedOutBall hQ o (by omega), min_eq_left h2j, hN0, add_zero] at hloc
        have hj_cast : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
          have : j = (j - 1) + 1 := by omega
          exact_mod_cast this
        rw [hj_cast, add_mul, one_mul]
        linarith
  exact ⟨hsm, realWeighted_order_add_one_of_secondMoment hw hsm⟩

/-- **Theorem A.3 (Part 3 — Odd `q ≥ 5` Zero-Table Trap-Free Second-Subdiagonal Order):**
For every odd `q ≥ 5`, `0 < δ ≤ q + 2`, `w v ≥ 1`, `∀ v, δ ≤ wOutDeg G w v`, and
`packTrapCharge G w q δ Finset.univ = 0`:
`(q - 1) * δ + min δ (q + 1) + (∑ v, (w v)^2) / W ≤ W` (and in particular, for unweighted `d = q + 2`,
`q * (q + 2) ≤ Fintype.card V`). -/
theorem realWeighted_secondSubdiagonal_trapFree_order_oddQ [Nonempty V] (G : Digraph V) {q : ℕ}
    (hq : 5 ≤ q) (hodd : Odd q) (hQ : GaloisResidual.QFree G q)
    {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 2 : ℕ) : ℝ))
    (hdeg : ∀ v, δ ≤ wOutDeg G w v)
    (htrapFree : packTrapCharge G w q δ Finset.univ = 0) :
    (((q - 1 : ℕ) : ℝ) * δ + min δ ((q + 1 : ℕ) : ℝ) +
      (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w) ∧
    (((q - 1 : ℕ) : ℝ) * δ + min δ ((q + 1 : ℕ) : ℝ) + 1 ≤ totalWeight w) := by
  rcases hodd with ⟨m, rfl⟩
  have hm2 : 2 ≤ m := by omega
  have hq2 : 2 ≤ 2 * m + 1 := by omega
  have hw0 : ∀ v, 0 ≤ w v := fun v => le_trans zero_le_one (hw v)
  have hW_pos : 0 < totalWeight w := by
    have hcard : (Fintype.card V : ℝ) ≤ totalWeight w := by
      simpa [totalWeight] using card_le_wSet_of_one_le (S := Finset.univ) (fun v _ => hw v)
    have hc : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    linarith
  have hN0 : ∀ S : Finset V, packTrapCharge G w (2 * m + 1) δ S = 0 := fun S =>
    le_antisymm (le_trans (packTrapCharge_mono G w (2 * m + 1) δ (Finset.subset_univ S)) (le_of_eq htrapFree))
      (packTrapCharge_nonneg G w (2 * m + 1) δ S)
  let k₁ : ℕ := m
  let k₂ : ℕ := m + 1
  have hball₁ : ∀ x : V, (k₁ : ℝ) * δ ≤ wSet w (puncturedOutBall G x k₁) := by
    intro x
    have h2 : δ ≤ 2 * ((2 * m + 1 - k₁ + 1 : ℕ) : ℝ) := by
      have hnat : 2 * m + 1 + 2 ≤ 2 * (2 * m + 1 - k₁ + 1) := by omega
      have hcast : ((2 * m + 1 + 2 : ℕ) : ℝ) ≤ 2 * ((2 * m + 1 - k₁ + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have h2' : k₁ = 1 ∨ δ ≤ 2 * ((2 * m + 1 - k₁ + 2 : ℕ) : ℝ) := by
      right
      have hle : ((2 * m + 1 - k₁ + 1 : ℕ) : ℝ) ≤ ((2 * m + 1 - k₁ + 2 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ _
      linarith
    have hloc := realWeighted_local_seedBall_secondSubdiagonal_allQ hq2 hδ_pos hδ_le k₁ (by omega)
      (by omega) h2' G hQ w hw (G.outN {x}) δ hδ_pos le_rfl (hdeg x) (fun u _ => hdeg u)
    rw [seedBall_outN_eq_puncturedOutBall hQ x (by omega), min_eq_left h2, hN0, add_zero] at hloc
    have hcast : (k₁ : ℝ) = ((k₁ - 1 : ℕ) : ℝ) + 1 := by
      have : k₁ = (k₁ - 1) + 1 := by omega
      exact_mod_cast this
    rw [hcast, add_mul, one_mul]; linarith
  have hball₂ : ∀ x : V, ((k₂ - 1 : ℕ) : ℝ) * δ + min δ ((2 * m + 1 + 1 : ℕ) : ℝ) ≤
      wSet w (puncturedOutBall G x k₂) := by
    intro x
    have h2' : k₂ = 1 ∨ δ ≤ 2 * ((2 * m + 1 - k₂ + 2 : ℕ) : ℝ) := by
      right
      have hnat : 2 * m + 1 + 2 ≤ 2 * (2 * m + 1 - k₂ + 2) := by omega
      have hcast : ((2 * m + 1 + 2 : ℕ) : ℝ) ≤ 2 * ((2 * m + 1 - k₂ + 2 : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    have hloc := realWeighted_local_seedBall_secondSubdiagonal_allQ hq2 hδ_pos hδ_le k₂ (by omega)
      (by omega) h2' G hQ w hw (G.outN {x}) δ hδ_pos le_rfl (hdeg x) (fun u _ => hdeg u)
    rw [seedBall_outN_eq_puncturedOutBall hQ x (by omega), hN0, add_zero] at hloc
    have hcap : 2 * ((2 * m + 1 - k₂ + 1 : ℕ) : ℝ) = ((2 * m + 1 + 1 : ℕ) : ℝ) := by
      have : 2 * (2 * m + 1 - k₂ + 1) = 2 * m + 1 + 1 := by omega
      exact_mod_cast this
    rwa [hcap] at hloc
  -- Double counting via `disjoint_outBall_sdiff_inBall_sdiff` and `weighted_punctured_outBall_inBall_duality`!
  have hdual := weighted_punctured_outBall_inBall_duality G w k₂
  have hpoint : ∀ x : V,
      w x + wSet w (puncturedOutBall G x k₁) + wSet w (inBall G x k₂ \ {x}) ≤ totalWeight w := by
    intro x
    have hdisj1 : Disjoint ({x} : Finset V) (puncturedOutBall G x k₁) :=
      Finset.disjoint_singleton_left.2 (notMem_puncturedOutBall_self G x k₁)
    have hdisj2 : Disjoint ({x} ∪ puncturedOutBall G x k₁) (inBall G x k₂ \ {x}) := by
      rw [Finset.disjoint_union_left]
      exact ⟨Finset.disjoint_singleton_left.2 (by simp),
        disjoint_outBall_sdiff_inBall_sdiff G hQ (show k₁ + k₂ ≤ 2 * m + 1 by omega) x⟩
    have hsub : ({x} ∪ puncturedOutBall G x k₁) ∪ (inBall G x k₂ \ {x}) ⊆ Finset.univ :=
      Finset.subset_univ _
    have hle := DegeneratePeeling.wSet_mono hsub (fun v _ => hw0 v)
    unfold totalWeight wSet at hle ⊢
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton] at hle
    exact hle
  have hsum_le :
      ∑ x : V, (w x) ^ 2 +
        ∑ x : V, w x * (wSet w (puncturedOutBall G x k₁) + wSet w (puncturedOutBall G x k₂)) ≤
        totalWeight w * totalWeight w := by
    have h1 : ∑ x : V, w x * (w x + wSet w (puncturedOutBall G x k₁) + wSet w (inBall G x k₂ \ {x})) ≤
        ∑ x : V, w x * totalWeight w :=
      Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpoint x) (hw0 x)
    have hrhs : ∑ x : V, w x * totalWeight w = totalWeight w * totalWeight w := by
      rw [← Finset.sum_mul]; rfl
    have hlhs : ∑ x : V, w x * (w x + wSet w (puncturedOutBall G x k₁) + wSet w (inBall G x k₂ \ {x})) =
        ∑ x : V, (w x) ^ 2 +
          ∑ x : V, w x * (wSet w (puncturedOutBall G x k₁) + wSet w (puncturedOutBall G x k₂)) := by
      have hsplit : ∀ x : V,
          w x * (w x + wSet w (puncturedOutBall G x k₁) + wSet w (inBall G x k₂ \ {x})) =
          (w x) ^ 2 + w x * wSet w (puncturedOutBall G x k₁) + w x * wSet w (inBall G x k₂ \ {x}) :=
        fun x => by ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      have hdual' : ∑ x : V, w x * wSet w (inBall G x k₂ \ {x}) =
          ∑ x : V, w x * wSet w (puncturedOutBall G x k₂) := hdual.symm
      rw [hdual']
      have hadd : ∀ x : V, w x * (wSet w (puncturedOutBall G x k₁) + wSet w (puncturedOutBall G x k₂)) =
          w x * wSet w (puncturedOutBall G x k₁) + w x * wSet w (puncturedOutBall G x k₂) :=
        fun x => by ring
      simp_rw [hadd, Finset.sum_add_distrib]
      ring
    linarith
  let Bnd : ℝ := ((2 * m + 1 - 1 : ℕ) : ℝ) * δ + min δ ((2 * m + 1 + 1 : ℕ) : ℝ)
  have hball_sum : ∀ x : V, Bnd ≤ wSet w (puncturedOutBall G x k₁) + wSet w (puncturedOutBall G x k₂) := by
    intro x
    have h1 := hball₁ x
    have h2 := hball₂ x
    have hcast : ((2 * m + 1 - 1 : ℕ) : ℝ) = (k₁ : ℝ) + ((k₂ - 1 : ℕ) : ℝ) := by
      have : 2 * m + 1 - 1 = k₁ + (k₂ - 1) := by omega
      exact_mod_cast this
    dsimp only [Bnd]
    rw [hcast, add_mul]; linarith
  have hlower : Bnd * totalWeight w + ∑ x : V, (w x) ^ 2 ≤ totalWeight w * totalWeight w := by
    have hm : Bnd * totalWeight w ≤
        ∑ x : V, w x * (wSet w (puncturedOutBall G x k₁) + wSet w (puncturedOutBall G x k₂)) := by
      calc Bnd * totalWeight w = ∑ x : V, w x * Bnd := by
            unfold totalWeight wSet; rw [← Finset.sum_mul, mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hball_sum x) (hw0 x)
    linarith
  have hW_ne : totalWeight w ≠ 0 := ne_of_gt hW_pos
  have hsm : Bnd + (∑ x : V, (w x) ^ 2) / totalWeight w ≤ totalWeight w := by
    have hdiv := div_le_div_of_nonneg_right hlower (le_of_lt hW_pos)
    rw [add_div, mul_div_cancel_right₀ _ hW_ne, mul_div_cancel_right₀ _ hW_ne] at hdiv
    exact hdiv
  have hsq : totalWeight w ≤ ∑ v : V, (w v) ^ 2 := by
    unfold totalWeight wSet
    refine Finset.sum_le_sum fun v _ => by nlinarith [hw v]
  have hone : 1 ≤ (∑ v : V, (w v) ^ 2) / totalWeight w := by
    rw [le_div_iff₀ hW_pos, one_mul]; exact hsq
  exact ⟨hsm, by linarith⟩

/-- Unweighted corollary of Theorem A.3 (Part 3): for every odd `q ≥ 5`, every trap-free `QFree G q`
digraph of minimum out-degree `≥ q + 2` has at least `q * (q + 2)` vertices. -/
theorem girth_secondSubdiagonal_trapFree_order_oddQ [Nonempty V] (G : Digraph V) {q : ℕ}
    (hq : 5 ≤ q) (hodd : Odd q) (hQ : GaloisResidual.QFree G q)
    (hdeg : ∀ v : V, q + 2 ≤ outDeg G v)
    (htrapFree : packTrapCharge G (fun _ => (1 : ℝ)) q ((q + 2 : ℕ) : ℝ) Finset.univ = 0) :
    q * (q + 2) ≤ Fintype.card V := by
  have hres := (realWeighted_secondSubdiagonal_trapFree_order_oddQ G hq hodd hQ
    (w := fun _ => (1 : ℝ)) (fun _ => le_rfl) (δ := ((q + 2 : ℕ) : ℝ))
    (by exact_mod_cast (by omega : 0 < q + 2)) le_rfl
    (fun v => by
      have h : ((q + 2 : ℕ) : ℝ) ≤ ((G.outN {v}).card : ℝ) := by
        exact_mod_cast (show q + 2 ≤ (G.outN {v}).card from by
          have h1 := hdeg v
          unfold outDeg at h1
          have heq : G.outN {v} = outN G v := by
            ext x; simp [Digraph.mem_outN, mem_outN]
          rwa [heq])
      simpa [wOutDeg, wSet] using h) htrapFree).2
  have hmin : min ((q + 2 : ℕ) : ℝ) ((q + 1 : ℕ) : ℝ) = ((q + 1 : ℕ) : ℝ) :=
    min_eq_right (by exact_mod_cast Nat.le_succ (q + 1))
  rw [hmin] at hres
  have htot : totalWeight (fun _ : V => (1 : ℝ)) = (Fintype.card V : ℝ) := by
    simp [totalWeight, wSet]
  rw [htot] at hres
  have hcast : ((q * (q + 2) : ℕ) : ℝ) =
      ((q - 1 : ℕ) : ℝ) * ((q + 2 : ℕ) : ℝ) + ((q + 1 : ℕ) : ℝ) + 1 := by
    have hnat : q * (q + 2) = (q - 1) * (q + 2) + (q + 1) + 1 := by
      cases q with
      | zero => omega
      | succ k => simp; ring
    exact_mod_cast hnat
  exact_mod_cast (hcast.symm ▸ hres)

end SecondSubdiagonalPacking

/-! ## Section 3: Theorem B.2 — Unconditional `WeightedCH D 3` & Strict `C < 1` on All Unidirectional 3-Block Biregular `QFree(3)` Digraphs -/

section UnidirectionalThreeBlock

open DATG.Core.MeasuredStability

variable {V : Type*}

/-- **Unidirectional 3-Block Biregular Partition (`V₀ → V₁ → V₂ → V₀`):**
A partition `V = V₀ ⊔ V₁ ⊔ V₂` into three nonempty blocks with regular internal degrees
`d₀₀, d₁₁, d₂₂`, zero backward cross-arcs (`d₁₀ = d₂₁ = d₀₂ = 0`), and cross-biregular forward
degrees `d₀₁, d₁₂, d₂₀` (expressed in exact integer cross-multiplied form for arbitrary block sizes). -/
structure IsUnidirBiregularThreeBlock [Fintype V] [DecidableEq V]
    (D : Digraph V) (V₀ V₁ V₂ : Finset V) (d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀ : ℕ) : Prop where
  disj₀₁ : Disjoint V₀ V₁
  disj₁₂ : Disjoint V₁ V₂
  disj₂₀ : Disjoint V₂ V₀
  cover : V₀ ∪ V₁ ∪ V₂ = Finset.univ
  ne₀ : V₀.Nonempty
  ne₁ : V₁.Nonempty
  ne₂ : V₂.Nonempty
  out₀₀ : ∀ v ∈ V₀, (outNbhd D v ∩ V₀).card = d₀₀
  in₀₀ : ∀ v ∈ V₀, (inNbhd D v ∩ V₀).card = d₀₀
  out₁₁ : ∀ v ∈ V₁, (outNbhd D v ∩ V₁).card = d₁₁
  in₁₁ : ∀ v ∈ V₁, (inNbhd D v ∩ V₁).card = d₁₁
  out₂₂ : ∀ v ∈ V₂, (outNbhd D v ∩ V₂).card = d₂₂
  in₂₂ : ∀ v ∈ V₂, (inNbhd D v ∩ V₂).card = d₂₂
  zero₁₀ : ∀ u ∈ V₁, ∀ v ∈ V₀, ¬ D.adj u v
  zero₂₁ : ∀ u ∈ V₂, ∀ v ∈ V₁, ¬ D.adj u v
  zero₀₂ : ∀ u ∈ V₀, ∀ v ∈ V₂, ¬ D.adj u v
  out₀₁ : ∀ v ∈ V₀, (outNbhd D v ∩ V₁).card = d₀₁
  in₀₁ : ∀ v ∈ V₁, (inNbhd D v ∩ V₀).card * V₁.card = d₀₁ * V₀.card
  out₁₂ : ∀ v ∈ V₁, (outNbhd D v ∩ V₂).card = d₁₂
  in₁₂ : ∀ v ∈ V₂, (inNbhd D v ∩ V₁).card * V₂.card = d₁₂ * V₁.card
  out₂₀ : ∀ v ∈ V₂, (outNbhd D v ∩ V₀).card = d₂₀
  in₂₀ : ∀ v ∈ V₀, (inNbhd D v ∩ V₂).card * V₀.card = d₂₀ * V₂.card

/-- Cyclic rotation `(V₀, V₁, V₂) ↦ (V₁, V₂, V₀)` preserves `IsUnidirBiregularThreeBlock`. -/
lemma IsUnidirBiregularThreeBlock.rot [Fintype V] [DecidableEq V] {D : Digraph V}
    {V₀ V₁ V₂ : Finset V} {d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀ : ℕ}
    (hB : IsUnidirBiregularThreeBlock D V₀ V₁ V₂ d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀) :
    IsUnidirBiregularThreeBlock D V₁ V₂ V₀ d₁₁ d₂₂ d₀₀ d₁₂ d₂₀ d₀₁ where
  disj₀₁ := hB.disj₁₂
  disj₁₂ := hB.disj₂₀
  disj₂₀ := hB.disj₀₁
  cover := by
    ext x
    have hx := Finset.mem_univ x
    rw [← hB.cover] at hx
    simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hx ⊢
    tauto
  ne₀ := hB.ne₁
  ne₁ := hB.ne₂
  ne₂ := hB.ne₀
  out₀₀ := hB.out₁₁
  in₀₀ := hB.in₁₁
  out₁₁ := hB.out₂₂
  in₁₁ := hB.in₂₂
  out₂₂ := hB.out₀₀
  in₂₂ := hB.in₀₀
  zero₁₀ := hB.zero₂₁
  zero₂₁ := hB.zero₀₂
  zero₀₂ := hB.zero₁₀
  out₀₁ := hB.out₁₂
  in₀₁ := hB.in₁₂
  out₁₂ := hB.out₂₀
  in₁₂ := hB.in₂₀
  out₂₀ := hB.out₀₁
  in₂₀ := hB.in₀₁

lemma IsUnidirBiregularThreeBlock.card_ge_three [Fintype V] [DecidableEq V] {D : Digraph V}
    {V₀ V₁ V₂ : Finset V} {d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀ : ℕ}
    (hB : IsUnidirBiregularThreeBlock D V₀ V₁ V₂ d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀) :
    3 ≤ Fintype.card V := by
  have hdisj01_2 : Disjoint (V₀ ∪ V₁) V₂ :=
    Finset.disjoint_union_left.2 ⟨hB.disj₂₀.symm, hB.disj₁₂⟩
  have hcard : Fintype.card V = V₀.card + V₁.card + V₂.card := by
    rw [← Finset.card_univ, ← hB.cover, Finset.card_union_of_disjoint hdisj01_2,
      Finset.card_union_of_disjoint hB.disj₀₁]
  have h0 := Finset.card_pos.2 hB.ne₀
  have h1 := Finset.card_pos.2 hB.ne₁
  have h2 := Finset.card_pos.2 hB.ne₂
  omega

/-- Internal regularity inside a `QFree(3)` digraph automatically gives `1 + 3 * d ≤ |S|`. -/
private lemma regular_block_qFree3_slack [Fintype V] [DecidableEq V] {D : Digraph V}
    (hQ : GaloisResidual.QFree D 3) {S : Finset V} {d : ℕ} (hSne : S.Nonempty)
    (hout : ∀ v ∈ S, (outNbhd D v ∩ S).card = d)
    (hin : ∀ v ∈ S, (inNbhd D v ∩ S).card = d) :
    0 ≤ 1 - (1 + 3 * (d : ℝ)) / (S.card : ℝ) ∧
    1 - (1 + 3 * (d : ℝ)) / (S.card : ℝ) < 1 := by
  obtain ⟨v₀, hv₀⟩ := hSne
  have : Nonempty {x : V // x ∈ S} := ⟨⟨v₀, hv₀⟩⟩
  have hregS : ∀ v : {x : V // x ∈ S},
      (outNbhd (D.induce S) v).card = d ∧ (inNbhd (D.induce S) v).card = d := by
    intro v
    constructor
    · have hbij : (outNbhd (D.induce S) v).card = (outNbhd D v.1 ∩ S).card := by
        refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
        · intro w hw
          have hadj : D.adj v.1 w.1 := (mem_outNbhd (D := D.induce S)).1 hw
          exact Finset.mem_inter.2 ⟨mem_outNbhd.2 hadj, w.2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro y hy
          rcases Finset.mem_inter.1 hy with ⟨hyo, hyS⟩
          have hadj : (D.induce S).adj v ⟨y, hyS⟩ := (mem_outNbhd (D := D)).1 hyo
          exact ⟨⟨y, hyS⟩, (mem_outNbhd (D := D.induce S)).2 hadj, rfl⟩
      rw [hbij, hout v.1 v.2]
    · have hbij : (inNbhd (D.induce S) v).card = (inNbhd D v.1 ∩ S).card := by
        refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
        · intro w hw
          have hadj : D.adj w.1 v.1 := (mem_inNbhd (D := D.induce S)).1 hw
          exact Finset.mem_inter.2 ⟨mem_inNbhd.2 hadj, w.2⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro y hy
          rcases Finset.mem_inter.1 hy with ⟨hyi, hyS⟩
          have hadj : (D.induce S).adj ⟨y, hyS⟩ v := (mem_inNbhd (D := D)).1 hyi
          exact ⟨⟨y, hyS⟩, (mem_inNbhd (D := D.induce S)).2 hadj, rfl⟩
      rw [hbij, hin v.1 v.2]
  have hge := regular_qFree3_card_ge (DegeneratePeeling.qFree_induce hQ S) hregS
  rw [Fintype.card_coe] at hge
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 ⟨v₀, hv₀⟩)
  have hgeR : (1 + 3 * (d : ℝ)) ≤ (S.card : ℝ) := by exact_mod_cast hge
  have hpos_num : (0 : ℝ) < 1 + 3 * (d : ℝ) := by positivity
  refine ⟨?_, ?_⟩
  · rw [sub_nonneg, div_le_one hSpos]; exact hgeR
  · linarith [div_pos hpos_num hSpos]

/-- **Theorem B.2 (Part 1 — 3-Cycle Pigeonhole Law):**
On any cross-biregular unidirectional 3-block `QFree(3)` digraph, each positive forward cross
density forces the sum of the other two cross densities to be `≤ 1`:
- `0 < d₀₁ → d₁₂ / |V₂| + d₂₀ / |V₀| ≤ 1`,
- `0 < d₁₂ → d₂₀ / |V₀| + d₀₁ / |V₁| ≤ 1`,
- `0 < d₂₀ → d₀₁ / |V₁| + d₁₂ / |V₂| ≤ 1`. -/
theorem unidirThreeBlock_pigeonhole [Fintype V] [DecidableEq V] {D : Digraph V}
    (hQ : GaloisResidual.QFree D 3) {V₀ V₁ V₂ : Finset V} {d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀ : ℕ}
    (hB : IsUnidirBiregularThreeBlock D V₀ V₁ V₂ d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀) :
    (0 < d₀₁ → (d₁₂ : ℝ) / (V₂.card : ℝ) + (d₂₀ : ℝ) / (V₀.card : ℝ) ≤ 1) ∧
    (0 < d₁₂ → (d₂₀ : ℝ) / (V₀.card : ℝ) + (d₀₁ : ℝ) / (V₁.card : ℝ) ≤ 1) ∧
    (0 < d₂₀ → (d₀₁ : ℝ) / (V₁.card : ℝ) + (d₁₂ : ℝ) / (V₂.card : ℝ) ≤ 1) := by
  have hone : ∀ {A B C : Finset V} {a₀ a₁ a₂ b₀₁ b₁₂ b₂₀ : ℕ},
      IsUnidirBiregularThreeBlock D A B C a₀ a₁ a₂ b₀₁ b₁₂ b₂₀ →
      0 < b₀₁ → (b₁₂ : ℝ) / (C.card : ℝ) + (b₂₀ : ℝ) / (A.card : ℝ) ≤ 1 := by
    intro A B C a₀ a₁ a₂ b₀₁ b₁₂ b₂₀ h hpos
    rcases h.ne₀ with ⟨v₀, hv₀⟩
    have hO_pos : 0 < (outNbhd D v₀ ∩ B).card := by rwa [h.out₀₁ v₀ hv₀]
    rcases Finset.card_pos.1 hO_pos with ⟨u₁, hu₁⟩
    rcases Finset.mem_inter.1 hu₁ with ⟨hv₀u₁, hu₁B⟩
    have hadj01 : D.adj v₀ u₁ := mem_outNbhd.1 hv₀u₁
    have hdisj : Disjoint (outNbhd D u₁ ∩ C) (inNbhd D v₀ ∩ C) := by
      rw [Finset.disjoint_left]
      intro w hwO hwI
      have h12 : D.adj u₁ w := mem_outNbhd.1 (Finset.mem_inter.1 hwO).1
      have h20 : D.adj w v₀ := mem_inNbhd.1 (Finset.mem_inter.1 hwI).1
      exact hQ 3 (by omega) le_rfl ⟨v₀, ⟨u₁, hadj01, ⟨w, h12, ⟨v₀, h20, rfl⟩⟩⟩⟩
    have hcard_le : (outNbhd D u₁ ∩ C).card + (inNbhd D v₀ ∩ C).card ≤ C.card := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    rw [h.out₁₂ u₁ hu₁B] at hcard_le
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 h.ne₀)
    have hCpos : (0 : ℝ) < (C.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 h.ne₂)
    have hcard_R : (b₁₂ : ℝ) + ((inNbhd D v₀ ∩ C).card : ℝ) ≤ (C.card : ℝ) := by
      exact_mod_cast hcard_le
    have hin_eq : ((inNbhd D v₀ ∩ C).card : ℝ) * (A.card : ℝ) = (b₂₀ : ℝ) * (C.card : ℝ) := by
      exact_mod_cast h.in₂₀ v₀ hv₀
    have hratio : ((inNbhd D v₀ ∩ C).card : ℝ) / (C.card : ℝ) = (b₂₀ : ℝ) / (A.card : ℝ) := by
      rw [div_eq_div_iff (ne_of_gt hCpos) (ne_of_gt hApos)]; exact hin_eq
    have hdiv := div_le_div_of_nonneg_right hcard_R (le_of_lt hCpos)
    rw [add_div, hratio, div_self (ne_of_gt hCpos)] at hdiv
    exact hdiv
  exact ⟨hone hB, hone hB.rot, hone hB.rot.rot⟩

/-- **Theorem B.2 (Part 2A — Pure 3×3 Quotient Inequality `C < 1`):**
Under 3-cycle pigeonhole (`p₀₁ + p₁₂ ≤ 1`, `p₁₂ + p₂₀ ≤ 1`, `p₂₀ + p₀₁ ≤ 1`), nonnegative internal
slacks (`0 ≤ a_i < 1`), positive load equations `(1 - a_i) X_i + 3 p_{i,i+1} X_{i+1} = 1`, and
steady-state cyclic flux balance `m₀ (p₀₁ X₁) = m₁ (p₁₂ X₂) = m₂ (p₂₀ X₀)`, the stationary
quadratic obeys `C_quot < 1` strictly across both `max p ≤ 2/3` and `p > 2/3`. -/
theorem unidirThreeBlock_quotient_C_lt_one
    {a₀ a₁ a₂ p₀₁ p₁₂ p₂₀ X₀ X₁ X₂ m₀ m₁ m₂ : ℝ}
    (ha₀ : 0 ≤ a₀) (ha₀_lt : a₀ < 1) (ha₁ : 0 ≤ a₁) (ha₁_lt : a₁ < 1)
    (ha₂ : 0 ≤ a₂) (ha₂_lt : a₂ < 1)
    (hp₀₁ : 0 < p₀₁) (hp₁₂ : 0 < p₁₂) (hp₂₀ : 0 < p₂₀)
    (hpig₀₁ : p₀₁ + p₁₂ ≤ 1) (hpig₁₂ : p₁₂ + p₂₀ ≤ 1) (hpig₂₀ : p₂₀ + p₀₁ ≤ 1)
    (hX₀ : 0 < X₀) (hX₁ : 0 < X₁) (hX₂ : 0 < X₂)
    (hl₀ : (1 - a₀) * X₀ + 3 * p₀₁ * X₁ = 1)
    (hl₁ : (1 - a₁) * X₁ + 3 * p₁₂ * X₂ = 1)
    (hl₂ : (1 - a₂) * X₂ + 3 * p₂₀ * X₀ = 1)
    (hm₀ : 0 < m₀) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hm_sum : m₀ + m₁ + m₂ = 1)
    (hflux₀₁ : m₀ * (p₀₁ * X₁) = m₁ * (p₁₂ * X₂))
    (hflux₁₂ : m₁ * (p₁₂ * X₂) = m₂ * (p₂₀ * X₀)) :
    (1 - a₀) * m₀ ^ 2 + (1 - a₁) * m₁ ^ 2 + (1 - a₂) * m₂ ^ 2 +
      3 * p₀₁ * m₀ * m₁ + 3 * p₁₂ * m₁ * m₂ + 3 * p₂₀ * m₂ * m₀ < 1 := by
  let A : ℝ := p₀₁ * X₁
  let B : ℝ := p₁₂ * X₂
  let E : ℝ := p₂₀ * X₀
  let Φ : ℝ := m₀ * A
  have hA : 0 < A := mul_pos hp₀₁ hX₁
  have hB : 0 < B := mul_pos hp₁₂ hX₂
  have hE : 0 < E := mul_pos hp₂₀ hX₀
  have hΦ : 0 < Φ := mul_pos hm₀ hA
  have hA_lt : 3 * A < 1 := by
    have : 0 < (1 - a₀) * X₀ := mul_pos (by linarith) hX₀
    dsimp only [A]; linarith
  have hB_lt : 3 * B < 1 := by
    have : 0 < (1 - a₁) * X₁ := mul_pos (by linarith) hX₁
    dsimp only [B]; linarith
  have hE_lt : 3 * E < 1 := by
    have : 0 < (1 - a₂) * X₂ := mul_pos (by linarith) hX₂
    dsimp only [E]; linarith
  have hm₀_eq : m₀ = Φ / A := (eq_div_iff (ne_of_gt hA)).2 rfl
  have hm₁_eq : m₁ = Φ / B := (eq_div_iff (ne_of_gt hB)).2 hflux₀₁.symm
  have hm₂_eq : m₂ = Φ / E := (eq_div_iff (ne_of_gt hE)).2 (hflux₀₁.trans hflux₁₂).symm
  let Δ : ℝ := (2 - 3 * p₀₁) * E + (2 - 3 * p₁₂) * A + (2 - 3 * p₂₀) * B
  have hexpand :
      1 - ((1 - a₀) * m₀ ^ 2 + (1 - a₁) * m₁ ^ 2 + (1 - a₂) * m₂ ^ 2 +
        3 * p₀₁ * m₀ * m₁ + 3 * p₁₂ * m₁ * m₂ + 3 * p₂₀ * m₂ * m₀) =
      a₀ * m₀ ^ 2 + a₁ * m₁ ^ 2 + a₂ * m₂ ^ 2 + (Φ ^ 2 / (A * B * E)) * Δ := by
    have hcross : (2 - 3 * p₀₁) * m₀ * m₁ + (2 - 3 * p₁₂) * m₁ * m₂ + (2 - 3 * p₂₀) * m₂ * m₀ =
        (Φ ^ 2 / (A * B * E)) * Δ := by
      rw [hm₀_eq, hm₁_eq, hm₂_eq]
      dsimp only [Δ]
      field_simp [ne_of_gt hA, ne_of_gt hB, ne_of_gt hE]
    have h1 : (m₀ + m₁ + m₂) ^ 2 = 1 := by rw [hm_sum]; ring
    have hpoly : (m₀ + m₁ + m₂) ^ 2 -
        ((1 - a₀) * m₀ ^ 2 + (1 - a₁) * m₁ ^ 2 + (1 - a₂) * m₂ ^ 2 +
          3 * p₀₁ * m₀ * m₁ + 3 * p₁₂ * m₁ * m₂ + 3 * p₂₀ * m₂ * m₀) =
        a₀ * m₀ ^ 2 + a₁ * m₁ ^ 2 + a₂ * m₂ ^ 2 +
          ((2 - 3 * p₀₁) * m₀ * m₁ + (2 - 3 * p₁₂) * m₁ * m₂ + (2 - 3 * p₂₀) * m₂ * m₀) := by ring
    linarith
  have hgt_case : ∀ {p q r aY XY u v w : ℝ},
      (2 / 3 : ℝ) < p → p + q ≤ 1 → r + p ≤ 1 →
      0 ≤ aY → aY < 1 → 0 < XY → 0 < u → 0 < v → 0 < w →
      u = p * XY → (1 - aY) * XY + 3 * v = 1 → 3 * w < 1 →
      0 < (2 - 3 * p) * w + (2 - 3 * q) * u + (2 - 3 * r) * v := by
    intro p q r aY XY u v w hp hpq hrp haY _ hXY hu hv hw hu_eq hlY hw_lt
    let δp : ℝ := p - 2 / 3
    have hδp : 0 < δp := by dsimp only [δp]; linarith
    have h2q : 1 + 3 * δp ≤ 2 - 3 * q := by dsimp only [δp]; linarith
    have h2r : 1 + 3 * δp ≤ 2 - 3 * r := by dsimp only [δp]; linarith
    have h2p : 2 - 3 * p = -3 * δp := by dsimp only [δp]; ring
    have haXY : 0 ≤ aY * XY := mul_nonneg haY (le_of_lt hXY)
    have h3v : 1 - XY ≤ 3 * v := by linarith
    have huv_gt : 1 / 3 < u + v := by
      have hp_pos : 0 < p := by linarith
      have h1 : 3 * p * (u + v) = 3 * p * u + p * (3 * v) := by ring
      have h2 : p * (1 - XY) ≤ p * (3 * v) := mul_le_mul_of_nonneg_left h3v (le_of_lt hp_pos)
      have h3 : 3 * p * u + p * (1 - XY) = p + (3 * p - 1) * u := by rw [hu_eq]; ring
      have h4 : 0 < (3 * p - 1) * u := mul_pos (by linarith) hu
      have h3p : 0 < 3 * p := by linarith
      have h13 : (1 / 3 : ℝ) * (3 * p) < (u + v) * (3 * p) := by linarith
      exact lt_of_mul_lt_mul_right h13 (le_of_lt h3p)
    have hsub : 0 < u + v - w := by linarith
    have hqu : (1 + 3 * δp) * u ≤ (2 - 3 * q) * u := mul_le_mul_of_nonneg_right h2q (le_of_lt hu)
    have hrv : (1 + 3 * δp) * v ≤ (2 - 3 * r) * v := mul_le_mul_of_nonneg_right h2r (le_of_lt hv)
    have hdw : 0 < 3 * δp * (u + v - w) := mul_pos (by linarith) hsub
    have hcomb : (2 - 3 * p) * w + (1 + 3 * δp) * u + (1 + 3 * δp) * v =
        (u + v) + 3 * δp * (u + v - w) := by rw [h2p]; ring
    linarith
  have hΔ_pos : 0 < Δ := by
    by_cases h1 : (2 / 3 : ℝ) < p₀₁
    · exact hgt_case h1 hpig₀₁ hpig₂₀ ha₁ ha₁_lt hX₁ hA hB hE rfl (by dsimp only [B]; linarith) hE_lt
    · by_cases h2 : (2 / 3 : ℝ) < p₁₂
      · have h := hgt_case h2 hpig₁₂ hpig₀₁ ha₂ ha₂_lt hX₂ hB hE hA rfl (by dsimp only [E]; linarith) hA_lt
        dsimp only [Δ]; linarith
      · by_cases h3 : (2 / 3 : ℝ) < p₂₀
        · have h := hgt_case h3 hpig₂₀ hpig₁₂ ha₀ ha₀_lt hX₀ hE hA hB rfl (by dsimp only [A]; linarith) hB_lt
          dsimp only [Δ]; linarith
        · push Not at h1 h2 h3
          have hpos_one : 0 < 2 - 3 * p₀₁ ∨ 0 < 2 - 3 * p₁₂ := by
            by_contra hboth
            push Not at hboth
            linarith
          have h20_nn : 0 ≤ (2 - 3 * p₀₁) * E := mul_nonneg (by linarith) (le_of_lt hE)
          have h21_nn : 0 ≤ (2 - 3 * p₁₂) * A := mul_nonneg (by linarith) (le_of_lt hA)
          have h22_nn : 0 ≤ (2 - 3 * p₂₀) * B := mul_nonneg (by linarith) (le_of_lt hB)
          rcases hpos_one with hpos | hpos
          · have hlt : 0 < (2 - 3 * p₀₁) * E := mul_pos hpos hE
            dsimp only [Δ]; linarith
          · have hlt : 0 < (2 - 3 * p₁₂) * A := mul_pos hpos hA
            dsimp only [Δ]; linarith
  have hfac_pos : 0 < Φ ^ 2 / (A * B * E) :=
    div_pos (sq_pos_of_pos hΦ) (mul_pos (mul_pos hA hB) hE)
  have hsq_nn : 0 ≤ a₀ * m₀ ^ 2 + a₁ * m₁ ^ 2 + a₂ * m₂ ^ 2 := by positivity
  have hterm_pos : 0 < (Φ ^ 2 / (A * B * E)) * Δ := mul_pos hfac_pos hΔ_pos
  linarith

/-- Quotient load matrix `M_*` on `Fin 3` associated with a unidirectional 3-block biregular digraph. -/
noncomputable def unidirQuotientMat [Fintype V] (V₀ V₁ V₂ : Finset V)
    (d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀ : ℕ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => (1 + 3 * (d₀₀ : ℝ)) / (V₀.card : ℝ)
    | 0, 1 => 3 * (d₀₁ : ℝ) / (V₁.card : ℝ)
    | 1, 1 => (1 + 3 * (d₁₁ : ℝ)) / (V₁.card : ℝ)
    | 1, 2 => 3 * (d₁₂ : ℝ) / (V₂.card : ℝ)
    | 2, 0 => 3 * (d₂₀ : ℝ) / (V₀.card : ℝ)
    | 2, 2 => (1 + 3 * (d₂₂ : ℝ)) / (V₂.card : ℝ)
    | _, _ => 0

/-- Helper: split a sum over `Finset.univ` across the 3 disjoint blocks `V₀ ⊔ V₁ ⊔ V₂`. -/
private lemma sum_threeBlock_split [Fintype V] [DecidableEq V] {V₀ V₁ V₂ : Finset V}
    (h01 : Disjoint V₀ V₁) (h12 : Disjoint V₁ V₂) (h20 : Disjoint V₂ V₀)
    (hcov : V₀ ∪ V₁ ∪ V₂ = Finset.univ) (f : V → ℝ) :
    ∑ v : V, f v = (∑ v ∈ V₀, f v) + (∑ v ∈ V₁, f v) + (∑ v ∈ V₂, f v) := by
  have h01_2 : Disjoint (V₀ ∪ V₁) V₂ := Finset.disjoint_union_left.2 ⟨h20.symm, h12⟩
  rw [← hcov, Finset.sum_union h01_2, Finset.sum_union h01]

/-- Helper: block-constant vector `w(v) = W_i / |V_i|` on a unidirectional 3-block digraph has exact
block-constant out-masses and load-matrix products equal to `unidirQuotientMat *ᵥ W`. -/
private lemma unidirThreeBlock_const_masses [Fintype V] [DecidableEq V] {D : Digraph V}
    {V₀ V₁ V₂ : Finset V} {d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀ : ℕ}
    (hB : IsUnidirBiregularThreeBlock D V₀ V₁ V₂ d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀)
    (W₀ W₁ W₂ : ℝ) :
    let w : V → ℝ := fun v =>
      if v ∈ V₀ then W₀ / (V₀.card : ℝ)
      else if v ∈ V₁ then W₁ / (V₁.card : ℝ)
      else W₂ / (V₂.card : ℝ)
    (∀ v ∈ V₀, outMass D w v = (d₀₀ : ℝ) / (V₀.card : ℝ) * W₀ + (d₀₁ : ℝ) / (V₁.card : ℝ) * W₁ ∧
               inMass D w v = (d₀₀ : ℝ) / (V₀.card : ℝ) * W₀ + (d₂₀ : ℝ) / (V₀.card : ℝ) * W₂) ∧
    (∀ v ∈ V₁, outMass D w v = (d₁₁ : ℝ) / (V₁.card : ℝ) * W₁ + (d₁₂ : ℝ) / (V₂.card : ℝ) * W₂ ∧
               inMass D w v = (d₀₁ : ℝ) / (V₁.card : ℝ) * W₀ + (d₁₁ : ℝ) / (V₁.card : ℝ) * W₁) ∧
    (∀ v ∈ V₂, outMass D w v = (d₂₀ : ℝ) / (V₀.card : ℝ) * W₀ + (d₂₂ : ℝ) / (V₂.card : ℝ) * W₂ ∧
               inMass D w v = (d₁₂ : ℝ) / (V₂.card : ℝ) * W₁ + (d₂₂ : ℝ) / (V₂.card : ℝ) * W₂) ∧
    mass w Finset.univ = W₀ + W₁ + W₂ := by
  dsimp only
  let w : V → ℝ := fun v =>
    if v ∈ V₀ then W₀ / (V₀.card : ℝ)
    else if v ∈ V₁ then W₁ / (V₁.card : ℝ)
    else W₂ / (V₂.card : ℝ)
  have hn₀ : (V₀.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.2 (Finset.card_pos.2 hB.ne₀))
  have hn₁ : (V₁.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.2 (Finset.card_pos.2 hB.ne₁))
  have hn₂ : (V₂.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.2 (Finset.card_pos.2 hB.ne₂))
  have hmass_set : ∀ S : Finset V, mass w S =
      ((S ∩ V₀).card : ℝ) * (W₀ / (V₀.card : ℝ)) +
      ((S ∩ V₁).card : ℝ) * (W₁ / (V₁.card : ℝ)) +
      ((S ∩ V₂).card : ℝ) * (W₂ / (V₂.card : ℝ)) := by
    intro S
    have hcovS : (S ∩ V₀) ∪ (S ∩ V₁) ∪ (S ∩ V₂) = S := by
      rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left, hB.cover,
        Finset.inter_univ]
    have h01 : Disjoint (S ∩ V₀) (S ∩ V₁) :=
      Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hB.disj₀₁
    have h01_2 : Disjoint ((S ∩ V₀) ∪ (S ∩ V₁)) (S ∩ V₂) :=
      Finset.disjoint_union_left.2
        ⟨Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hB.disj₂₀.symm,
         Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right hB.disj₁₂⟩
    unfold mass
    conv_lhs => rw [← hcovS]
    rw [Finset.sum_union h01_2, Finset.sum_union h01]
    have h0 : ∑ x ∈ S ∩ V₀, w x = ((S ∩ V₀).card : ℝ) * (W₀ / (V₀.card : ℝ)) := by
      calc ∑ x ∈ S ∩ V₀, w x = ∑ _x ∈ S ∩ V₀, (W₀ / (V₀.card : ℝ)) :=
            Finset.sum_congr rfl fun x hx => by
              dsimp only [w]; simp only [(Finset.mem_inter.1 hx).2, ↓reduceIte]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h1 : ∑ x ∈ S ∩ V₁, w x = ((S ∩ V₁).card : ℝ) * (W₁ / (V₁.card : ℝ)) := by
      calc ∑ x ∈ S ∩ V₁, w x = ∑ _x ∈ S ∩ V₁, (W₁ / (V₁.card : ℝ)) :=
            Finset.sum_congr rfl fun x hx => by
              have hnot0 : x ∉ V₀ := Finset.disjoint_right.1 hB.disj₀₁ (Finset.mem_inter.1 hx).2
              dsimp only [w]; simp only [hnot0, (Finset.mem_inter.1 hx).2, ↓reduceIte]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ S ∩ V₂, w x = ((S ∩ V₂).card : ℝ) * (W₂ / (V₂.card : ℝ)) := by
      calc ∑ x ∈ S ∩ V₂, w x = ∑ _x ∈ S ∩ V₂, (W₂ / (V₂.card : ℝ)) :=
            Finset.sum_congr rfl fun x hx => by
              have hnot0 : x ∉ V₀ := Finset.disjoint_left.1 hB.disj₂₀ (Finset.mem_inter.1 hx).2
              have hnot1 : x ∉ V₁ := Finset.disjoint_right.1 hB.disj₁₂ (Finset.mem_inter.1 hx).2
              dsimp only [w]; simp only [hnot0, hnot1, ↓reduceIte]
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [h0, h1, h2]
  have hzero_out02 : ∀ v ∈ V₀, (outNbhd D v ∩ V₂).card = 0 := fun v hv =>
    Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun u hu =>
      hB.zero₀₂ v hv u (Finset.mem_inter.1 hu).2 (mem_outNbhd.1 (Finset.mem_inter.1 hu).1))
  have hzero_in01 : ∀ v ∈ V₀, (inNbhd D v ∩ V₁).card = 0 := fun v hv =>
    Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun u hu =>
      hB.zero₁₀ u (Finset.mem_inter.1 hu).2 v hv (mem_inNbhd.1 (Finset.mem_inter.1 hu).1))
  have hzero_out10 : ∀ v ∈ V₁, (outNbhd D v ∩ V₀).card = 0 := fun v hv =>
    Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun u hu =>
      hB.zero₁₀ v hv u (Finset.mem_inter.1 hu).2 (mem_outNbhd.1 (Finset.mem_inter.1 hu).1))
  have hzero_in12 : ∀ v ∈ V₁, (inNbhd D v ∩ V₂).card = 0 := fun v hv =>
    Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun u hu =>
      hB.zero₂₁ u (Finset.mem_inter.1 hu).2 v hv (mem_inNbhd.1 (Finset.mem_inter.1 hu).1))
  have hzero_out21 : ∀ v ∈ V₂, (outNbhd D v ∩ V₁).card = 0 := fun v hv =>
    Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun u hu =>
      hB.zero₂₁ v hv u (Finset.mem_inter.1 hu).2 (mem_outNbhd.1 (Finset.mem_inter.1 hu).1))
  have hzero_in20 : ∀ v ∈ V₂, (inNbhd D v ∩ V₀).card = 0 := fun v hv =>
    Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun u hu =>
      hB.zero₀₂ u (Finset.mem_inter.1 hu).2 v hv (mem_inNbhd.1 (Finset.mem_inter.1 hu).1))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v hv
    constructor
    · unfold outMass; rw [hmass_set, hB.out₀₀ v hv, hB.out₀₁ v hv, hzero_out02 v hv]; simp; ring
    · unfold inMass; rw [hmass_set, hB.in₀₀ v hv, hzero_in01 v hv]
      have hr : ((inNbhd D v ∩ V₂).card : ℝ) / (V₂.card : ℝ) = (d₂₀ : ℝ) / (V₀.card : ℝ) := by
        rw [div_eq_div_iff hn₂ hn₀]; exact_mod_cast hB.in₂₀ v hv
      calc (d₀₀ : ℝ) * (W₀ / (V₀.card : ℝ)) + ((0 : ℕ) : ℝ) * (W₁ / (V₁.card : ℝ)) +
              ((inNbhd D v ∩ V₂).card : ℝ) * (W₂ / (V₂.card : ℝ))
          = (d₀₀ : ℝ) / (V₀.card : ℝ) * W₀ + (((inNbhd D v ∩ V₂).card : ℝ) / (V₂.card : ℝ)) * W₂ := by
              simp; ring
        _ = (d₀₀ : ℝ) / (V₀.card : ℝ) * W₀ + (d₂₀ : ℝ) / (V₀.card : ℝ) * W₂ := by rw [hr]
  · intro v hv
    constructor
    · unfold outMass; rw [hmass_set, hzero_out10 v hv, hB.out₁₁ v hv, hB.out₁₂ v hv]; simp; ring
    · unfold inMass; rw [hmass_set, hB.in₁₁ v hv, hzero_in12 v hv]
      have hr : ((inNbhd D v ∩ V₀).card : ℝ) / (V₀.card : ℝ) = (d₀₁ : ℝ) / (V₁.card : ℝ) := by
        rw [div_eq_div_iff hn₀ hn₁]; exact_mod_cast hB.in₀₁ v hv
      calc ((inNbhd D v ∩ V₀).card : ℝ) * (W₀ / (V₀.card : ℝ)) +
              (d₁₁ : ℝ) * (W₁ / (V₁.card : ℝ)) + ((0 : ℕ) : ℝ) * (W₂ / (V₂.card : ℝ))
          = (((inNbhd D v ∩ V₀).card : ℝ) / (V₀.card : ℝ)) * W₀ + (d₁₁ : ℝ) / (V₁.card : ℝ) * W₁ := by
              simp; ring
        _ = (d₀₁ : ℝ) / (V₁.card : ℝ) * W₀ + (d₁₁ : ℝ) / (V₁.card : ℝ) * W₁ := by rw [hr]
  · intro v hv
    constructor
    · unfold outMass; rw [hmass_set, hB.out₂₀ v hv, hzero_out21 v hv, hB.out₂₂ v hv]; simp; ring
    · unfold inMass; rw [hmass_set, hzero_in20 v hv, hB.in₂₂ v hv]
      have hr : ((inNbhd D v ∩ V₁).card : ℝ) / (V₁.card : ℝ) = (d₁₂ : ℝ) / (V₂.card : ℝ) := by
        rw [div_eq_div_iff hn₁ hn₂]; exact_mod_cast hB.in₁₂ v hv
      calc ((0 : ℕ) : ℝ) * (W₀ / (V₀.card : ℝ)) +
              ((inNbhd D v ∩ V₁).card : ℝ) * (W₁ / (V₁.card : ℝ)) + (d₂₂ : ℝ) * (W₂ / (V₂.card : ℝ))
          = (((inNbhd D v ∩ V₁).card : ℝ) / (V₁.card : ℝ)) * W₁ + (d₂₂ : ℝ) / (V₂.card : ℝ) * W₂ := by
              simp; ring
        _ = (d₁₂ : ℝ) / (V₂.card : ℝ) * W₁ + (d₂₂ : ℝ) / (V₂.card : ℝ) * W₂ := by rw [hr]
  · rw [hmass_set, Finset.univ_inter, Finset.univ_inter, Finset.univ_inter]
    field_simp [hn₀, hn₁, hn₂]

/-- Block-sum double counting: summing `outMass D w v` over `v ∈ V₀` equals
`d₀₀ * mass w V₀ + (d₀₁ * |V₀| / |V₁|) * mass w V₁`. -/
private lemma unidirThreeBlock_sum_outMass_V0 [Fintype V] [DecidableEq V] {D : Digraph V}
    {V₀ V₁ V₂ : Finset V} {d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀ : ℕ}
    (hB : IsUnidirBiregularThreeBlock D V₀ V₁ V₂ d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀) (w : V → ℝ) :
    ∑ v ∈ V₀, outMass D w v =
      (d₀₀ : ℝ) * mass w V₀ + ((d₀₁ : ℝ) * (V₀.card : ℝ) / (V₁.card : ℝ)) * mass w V₁ := by
  have hn₁ : (V₁.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.2 (Finset.card_pos.2 hB.ne₁))
  have hswap : ∑ v ∈ V₀, outMass D w v =
      ∑ u : V, ((inNbhd D u ∩ V₀).card : ℝ) * w u := by
    have h1 : ∀ v ∈ V₀, outMass D w v = ∑ u : V, if D.adj v u then w u else 0 := fun v _ => by
      unfold outMass mass
      have hf : outNbhd D v = Finset.univ.filter (fun u => D.adj v u) := by
        ext u; simp [mem_outNbhd]
      rw [hf, Finset.sum_filter]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    have hf : inNbhd D u ∩ V₀ = V₀.filter (fun v => D.adj v u) := by
      ext v; simp [mem_inNbhd, and_comm]
    rw [← Finset.sum_filter, ← hf, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, sum_threeBlock_split hB.disj₀₁ hB.disj₁₂ hB.disj₂₀ hB.cover]
  have h0 : ∑ u ∈ V₀, ((inNbhd D u ∩ V₀).card : ℝ) * w u = (d₀₀ : ℝ) * mass w V₀ := by
    unfold mass; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => by rw [hB.in₀₀ u hu]
  have h1 : ∑ u ∈ V₁, ((inNbhd D u ∩ V₀).card : ℝ) * w u =
      ((d₀₁ : ℝ) * (V₀.card : ℝ) / (V₁.card : ℝ)) * mass w V₁ := by
    unfold mass; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hrat : ((inNbhd D u ∩ V₀).card : ℝ) = (d₀₁ : ℝ) * (V₀.card : ℝ) / (V₁.card : ℝ) := by
      rw [eq_div_iff hn₁]; exact_mod_cast hB.in₀₁ u hu
    rw [hrat]
  have h2 : ∑ u ∈ V₂, ((inNbhd D u ∩ V₀).card : ℝ) * w u = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    have h0' : (inNbhd D u ∩ V₀).card = 0 :=
      Finset.card_eq_zero.2 (Finset.eq_empty_iff_forall_notMem.2 fun v hv =>
        hB.zero₀₂ v (Finset.mem_inter.1 hv).2 u hu (mem_inNbhd.1 (Finset.mem_inter.1 hv).1))
    rw [h0']; simp
  rw [h0, h1, h2, add_zero]

/-- **Theorem B.2 (Part 2B — Strict `C < 1`, `σ > 1`, `S > 0`, & Full `[0, 2]` Power-Tilt Window on
Unidirectional 3-Block Biregular `QFree(3)` Digraphs):**
For every strongly connected unidirectional 3-block biregular `QFree(3)` digraph with positive
forward cross degrees and positive load solution `(I + 3 • A) *ᵥ x = 1` (`x > 0`),
`stationaryQuad D 3 m < 1` strictly, `1 < ∑ x`, `0 < stationaryScore D x π`, and all power-tilted
scores for `β ∈ [0, 2]` are nonnegative. -/
theorem unidirThreeBlock_stationaryQuad_lt_one [Fintype V] [DecidableEq V] {D : Digraph V}
    (hQ : GaloisResidual.QFree D 3) (hSC : D.IsStronglyConnected)
    {V₀ V₁ V₂ : Finset V} {d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀ : ℕ}
    (hB : IsUnidirBiregularThreeBlock D V₀ V₁ V₂ d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀)
    (hd₀₁ : 0 < d₀₁) (hd₁₂ : 0 < d₁₂) (hd₂₀ : 0 < d₂₀)
    {x π : V → ℝ} (hx : ∀ v, 0 < x v)
    (hload : loadMatrix D 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ v, 0 < π v) (hπ_sum : ∑ v : V, π v = 1)
    (hPπ : (weightBiasedMarkov D x)ᵀ *ᵥ π = π) :
    let s := outMass D x
    let m := dualProb π s
    let z := dualPotential π x s
    let h := normPotential π x s
    stationaryQuad D 3 m < 1 ∧
    1 < ∑ v : V, x v ∧
    0 < stationaryScore D x π ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 2 →
      0 ≤ powerScore D x h β ∧ 0 ≤ tiltedScore D x z (fun u => u ^ β)) := by
  dsimp only
  have hcard : 2 ≤ Fintype.card V := by have := hB.card_ge_three; omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hn₀_pos : (0 : ℝ) < (V₀.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.ne₀)
  have hn₁_pos : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.ne₁)
  have hn₂_pos : (0 : ℝ) < (V₂.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.ne₂)
  have hn₀ : (V₀.card : ℝ) ≠ 0 := ne_of_gt hn₀_pos
  have hn₁ : (V₁.card : ℝ) ≠ 0 := ne_of_gt hn₁_pos
  have hn₂ : (V₂.card : ℝ) ≠ 0 := ne_of_gt hn₂_pos
  -- Step 1: Block-averaging + injectivity of `loadMatrix D 3` proves `x` is block-constant!
  let X₀ : ℝ := mass x V₀
  let X₁ : ℝ := mass x V₁
  let X₂ : ℝ := mass x V₂
  have hX₀ : 0 < X₀ := Finset.sum_pos (fun v _ => hx v) hB.ne₀
  have hX₁ : 0 < X₁ := Finset.sum_pos (fun v _ => hx v) hB.ne₁
  have hX₂ : 0 < X₂ := Finset.sum_pos (fun v _ => hx v) hB.ne₂
  let a₀ : ℝ := 1 - (1 + 3 * (d₀₀ : ℝ)) / (V₀.card : ℝ)
  let a₁ : ℝ := 1 - (1 + 3 * (d₁₁ : ℝ)) / (V₁.card : ℝ)
  let a₂ : ℝ := 1 - (1 + 3 * (d₂₂ : ℝ)) / (V₂.card : ℝ)
  let p₀₁ : ℝ := (d₀₁ : ℝ) / (V₁.card : ℝ)
  let p₁₂ : ℝ := (d₁₂ : ℝ) / (V₂.card : ℝ)
  let p₂₀ : ℝ := (d₂₀ : ℝ) / (V₀.card : ℝ)
  have hblock_eq : ∀ {A B C : Finset V} {c₀ c₁ c₂ e₀₁ e₁₂ e₂₀ : ℕ},
      IsUnidirBiregularThreeBlock D A B C c₀ c₁ c₂ e₀₁ e₁₂ e₂₀ →
      ((1 + 3 * (c₀ : ℝ)) / (A.card : ℝ)) * mass x A +
        3 * ((e₀₁ : ℝ) / (B.card : ℝ)) * mass x B = 1 := by
    intro A B C c₀ c₁ c₂ e₀₁ e₁₂ e₂₀ hb
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hb.ne₀)
    have hBne : (B.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.2 (Finset.card_pos.2 hb.ne₁))
    have hsum : ∑ v ∈ A, (x v + 3 * outMass D x v) = (A.card : ℝ) := by
      calc ∑ v ∈ A, (x v + 3 * outMass D x v) = ∑ _v ∈ A, (1 : ℝ) :=
            Finset.sum_congr rfl fun v _ => by
              have h := congrFun hload v; rwa [loadMatrix_mulVec] at h
        _ = (A.card : ℝ) := by simp
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, unidirThreeBlock_sum_outMass_V0 hb x] at hsum
    change mass x A + 3 * ((c₀ : ℝ) * mass x A + ((e₀₁ : ℝ) * (A.card : ℝ) / (B.card : ℝ)) * mass x B) =
      (A.card : ℝ) at hsum
    have hdiv := congrArg (fun t => t / (A.card : ℝ)) hsum
    rw [div_self (ne_of_gt hApos)] at hdiv
    have hrew : (mass x A + 3 * ((c₀ : ℝ) * mass x A +
          ((e₀₁ : ℝ) * (A.card : ℝ) / (B.card : ℝ)) * mass x B)) / (A.card : ℝ) =
        ((1 + 3 * (c₀ : ℝ)) / (A.card : ℝ)) * mass x A +
          3 * ((e₀₁ : ℝ) / (B.card : ℝ)) * mass x B := by
      field_simp [ne_of_gt hApos, hBne]; ring
    linarith
  have hl₀ : (1 - a₀) * X₀ + 3 * p₀₁ * X₁ = 1 := by
    have h := hblock_eq hB; dsimp only [a₀, p₀₁, X₀, X₁]; linarith
  have hl₁ : (1 - a₁) * X₁ + 3 * p₁₂ * X₂ = 1 := by
    have h := hblock_eq hB.rot; dsimp only [a₁, p₁₂, X₁, X₂]; linarith
  have hl₂ : (1 - a₂) * X₂ + 3 * p₂₀ * X₀ = 1 := by
    have h := hblock_eq hB.rot.rot; dsimp only [a₂, p₂₀, X₂, X₀]; linarith
  let xbar : V → ℝ := fun v =>
    if v ∈ V₀ then X₀ / (V₀.card : ℝ)
    else if v ∈ V₁ then X₁ / (V₁.card : ℝ)
    else X₂ / (V₂.card : ℝ)
  have hxbar_masses := unidirThreeBlock_const_masses hB X₀ X₁ X₂
  have hload_xbar : loadMatrix D 3 *ᵥ xbar = fun _ => 1 := by
    ext v
    rw [loadMatrix_mulVec]
    have hv_cov : v ∈ V₀ ∪ V₁ ∪ V₂ := by rw [hB.cover]; exact Finset.mem_univ v
    rcases Finset.mem_union.1 hv_cov with hv01 | hv2
    · rcases Finset.mem_union.1 hv01 with hv0 | hv1
      · have hout := (hxbar_masses.1 v hv0).1
        have hxv : xbar v = X₀ / (V₀.card : ℝ) := by dsimp only [xbar]; simp [hv0]
        rw [hxv, hout]
        have hrew : X₀ / (V₀.card : ℝ) +
            3 * ((d₀₀ : ℝ) / (V₀.card : ℝ) * X₀ + (d₀₁ : ℝ) / (V₁.card : ℝ) * X₁) =
            (1 - a₀) * X₀ + 3 * p₀₁ * X₁ := by
          dsimp only [a₀, p₀₁]; field_simp [hn₀, hn₁]; ring
        linarith
      · have hnot0 : v ∉ V₀ := Finset.disjoint_right.1 hB.disj₀₁ hv1
        have hout := (hxbar_masses.2.1 v hv1).1
        have hxv : xbar v = X₁ / (V₁.card : ℝ) := by dsimp only [xbar]; simp [hnot0, hv1]
        rw [hxv, hout]
        have hrew : X₁ / (V₁.card : ℝ) +
            3 * ((d₁₁ : ℝ) / (V₁.card : ℝ) * X₁ + (d₁₂ : ℝ) / (V₂.card : ℝ) * X₂) =
            (1 - a₁) * X₁ + 3 * p₁₂ * X₂ := by
          dsimp only [a₁, p₁₂]; field_simp [hn₁, hn₂]; ring
        linarith
    · have hnot0 : v ∉ V₀ := Finset.disjoint_left.1 hB.disj₂₀ hv2
      have hnot1 : v ∉ V₁ := Finset.disjoint_right.1 hB.disj₁₂ hv2
      have hout := (hxbar_masses.2.2.1 v hv2).1
      have hxv : xbar v = X₂ / (V₂.card : ℝ) := by dsimp only [xbar]; simp [hnot0, hnot1]
      rw [hxv, hout]
      have hrew : X₂ / (V₂.card : ℝ) +
          3 * ((d₂₀ : ℝ) / (V₀.card : ℝ) * X₀ + (d₂₂ : ℝ) / (V₂.card : ℝ) * X₂) =
          (1 - a₂) * X₂ + 3 * p₂₀ * X₀ := by
        dsimp only [a₂, p₂₀]; field_simp [hn₂, hn₀]; ring
      linarith
  have hx_eq : x = xbar :=
    loadMatrix_nat_mulVec_injective D (by omega : 2 ≤ 3)
      (by change loadMatrix D 3 *ᵥ x = loadMatrix D 3 *ᵥ xbar; rw [hload, hload_xbar])
  -- Step 2: Construct explicit block-constant stationary law `πbar` and prove `π = πbar`!
  have hp₀₁ : 0 < p₀₁ := div_pos (Nat.cast_pos.2 hd₀₁) hn₁_pos
  have hp₁₂ : 0 < p₁₂ := div_pos (Nat.cast_pos.2 hd₁₂) hn₂_pos
  have hp₂₀ : 0 < p₂₀ := div_pos (Nat.cast_pos.2 hd₂₀) hn₀_pos
  let A : ℝ := p₀₁ * X₁
  let B : ℝ := p₁₂ * X₂
  let E : ℝ := p₂₀ * X₀
  have hA : 0 < A := mul_pos hp₀₁ hX₁
  have hB_pos : 0 < B := mul_pos hp₁₂ hX₂
  have hE : 0 < E := mul_pos hp₂₀ hX₀
  let invSum : ℝ := 1 / A + 1 / B + 1 / E
  have hinvSum : 0 < invSum :=
    add_pos (add_pos (div_pos zero_lt_one hA) (div_pos zero_lt_one hB_pos)) (div_pos zero_lt_one hE)
  let Φ : ℝ := 1 / invSum
  have hΦ : 0 < Φ := div_pos zero_lt_one hinvSum
  let m₀ : ℝ := Φ / A
  let m₁ : ℝ := Φ / B
  let m₂ : ℝ := Φ / E
  have hm₀ : 0 < m₀ := div_pos hΦ hA
  have hm₁ : 0 < m₁ := div_pos hΦ hB_pos
  have hm₂ : 0 < m₂ := div_pos hΦ hE
  have hm_sum : m₀ + m₁ + m₂ = 1 := by
    dsimp only [m₀, m₁, m₂, Φ, invSum]
    field_simp [ne_of_gt hA, ne_of_gt hB_pos, ne_of_gt hE, ne_of_gt hinvSum]
  have hflux₀₁ : m₀ * A = m₁ * B := by
    dsimp only [m₀, m₁]; rw [div_mul_cancel₀ _ (ne_of_gt hA), div_mul_cancel₀ _ (ne_of_gt hB_pos)]
  have hflux₁₂ : m₁ * B = m₂ * E := by
    dsimp only [m₁, m₂]; rw [div_mul_cancel₀ _ (ne_of_gt hB_pos), div_mul_cancel₀ _ (ne_of_gt hE)]
  let mbar : V → ℝ := fun v =>
    if v ∈ V₀ then m₀ / (V₀.card : ℝ)
    else if v ∈ V₁ then m₁ / (V₁.card : ℝ)
    else m₂ / (V₂.card : ℝ)
  have hmbar_pos : ∀ v : V, 0 < mbar v := fun v => by
    dsimp only [mbar]
    split_ifs
    · exact div_pos hm₀ hn₀_pos
    · exact div_pos hm₁ hn₁_pos
    · exact div_pos hm₂ hn₂_pos
  have hs_pos : ∀ v : V, 0 < outMass D x v := fun v =>
    Finset.sum_pos (fun u _ => hx u) (hO v)
  let Zs : ℝ := ∑ v : V, mbar v * outMass D x v
  have hZs_pos : 0 < Zs := Finset.sum_pos (fun v _ => mul_pos (hmbar_pos v) (hs_pos v)) Finset.univ_nonempty
  let πbar : V → ℝ := fun v => mbar v * outMass D x v / Zs
  have hπbar_pos : ∀ v : V, 0 < πbar v := fun v => div_pos (mul_pos (hmbar_pos v) (hs_pos v)) hZs_pos
  have hπbar_sum : ∑ v : V, πbar v = 1 := by
    dsimp only [πbar]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hZs_pos)
  have hmbar_masses := unidirThreeBlock_const_masses hB m₀ m₁ m₂
  have hPπbar : (weightBiasedMarkov D x)ᵀ *ᵥ πbar = πbar := by
    ext v
    have hbal_term : ((weightBiasedMarkov D x)ᵀ *ᵥ πbar) v =
        x v * inMass D (fun u => mbar u / Zs) v := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, weightBiasedMarkov, Matrix.of_apply]
      have hf : inNbhd D v = Finset.univ.filter (fun u => D.adj u v) := by
        ext u; simp [mem_inNbhd]
      unfold inMass mass
      rw [hf, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      split_ifs
      · dsimp only [πbar]
        have hs0 : outMass D x u ≠ 0 := ne_of_gt (hs_pos u)
        field_simp [hs0, ne_of_gt hZs_pos]
      · simp
    rw [hbal_term]
    have hin_div : inMass D (fun u => mbar u / Zs) v = inMass D mbar v / Zs := by
      unfold inMass mass; rw [Finset.sum_div]
    rw [hin_div]
    dsimp only [πbar]
    suffices hcore : x v * inMass D mbar v = mbar v * outMass D x v by
      rw [← mul_div_assoc, hcore]
    rw [hx_eq]
    have hv_cov : v ∈ V₀ ∪ V₁ ∪ V₂ := by rw [hB.cover]; exact Finset.mem_univ v
    rcases Finset.mem_union.1 hv_cov with hv01 | hv2
    · rcases Finset.mem_union.1 hv01 with hv0 | hv1
      · have hx_v : xbar v = X₀ / (V₀.card : ℝ) := by dsimp only [xbar]; simp [hv0]
        have hm_v : mbar v = m₀ / (V₀.card : ℝ) := by dsimp only [mbar]; simp [hv0]
        rw [hx_v, hm_v, (hmbar_masses.1 v hv0).2, (hxbar_masses.1 v hv0).1]
        have hEq : m₂ * (p₂₀ * X₀) = m₀ * (p₀₁ * X₁) := (hflux₀₁.trans hflux₁₂).symm
        dsimp only [p₀₁, p₂₀] at hEq
        have h1 : X₀ / (V₀.card : ℝ) * ((d₀₀ : ℝ) / (V₀.card : ℝ) * m₀ + (d₂₀ : ℝ) / (V₀.card : ℝ) * m₂) =
            m₀ / (V₀.card : ℝ) * ((d₀₀ : ℝ) / (V₀.card : ℝ) * X₀) +
            (m₂ * ((d₂₀ : ℝ) / (V₀.card : ℝ) * X₀)) / (V₀.card : ℝ) := by ring
        rw [h1, hEq]; ring
      · have hnot0 : v ∉ V₀ := Finset.disjoint_right.1 hB.disj₀₁ hv1
        have hx_v : xbar v = X₁ / (V₁.card : ℝ) := by dsimp only [xbar]; simp [hnot0, hv1]
        have hm_v : mbar v = m₁ / (V₁.card : ℝ) := by dsimp only [mbar]; simp [hnot0, hv1]
        rw [hx_v, hm_v, (hmbar_masses.2.1 v hv1).2, (hxbar_masses.2.1 v hv1).1]
        have hEq : m₀ * (p₀₁ * X₁) = m₁ * (p₁₂ * X₂) := hflux₀₁
        dsimp only [p₀₁, p₁₂] at hEq
        have h1 : X₁ / (V₁.card : ℝ) * ((d₀₁ : ℝ) / (V₁.card : ℝ) * m₀ + (d₁₁ : ℝ) / (V₁.card : ℝ) * m₁) =
            m₁ / (V₁.card : ℝ) * ((d₁₁ : ℝ) / (V₁.card : ℝ) * X₁) +
            (m₀ * ((d₀₁ : ℝ) / (V₁.card : ℝ) * X₁)) / (V₁.card : ℝ) := by ring
        rw [h1, hEq]; ring
    · have hnot0 : v ∉ V₀ := Finset.disjoint_left.1 hB.disj₂₀ hv2
      have hnot1 : v ∉ V₁ := Finset.disjoint_right.1 hB.disj₁₂ hv2
      have hx_v : xbar v = X₂ / (V₂.card : ℝ) := by dsimp only [xbar]; simp [hnot0, hnot1]
      have hm_v : mbar v = m₂ / (V₂.card : ℝ) := by dsimp only [mbar]; simp [hnot0, hnot1]
      rw [hx_v, hm_v, (hmbar_masses.2.2.1 v hv2).2, (hxbar_masses.2.2.1 v hv2).1]
      have hEq : m₁ * (p₁₂ * X₂) = m₂ * (p₂₀ * X₀) := hflux₁₂
      dsimp only [p₁₂, p₂₀] at hEq
      have h1 : X₂ / (V₂.card : ℝ) * ((d₁₂ : ℝ) / (V₂.card : ℝ) * m₁ + (d₂₂ : ℝ) / (V₂.card : ℝ) * m₂) =
          m₂ / (V₂.card : ℝ) * ((d₂₂ : ℝ) / (V₂.card : ℝ) * X₂) +
          (m₁ * ((d₁₂ : ℝ) / (V₂.card : ℝ) * X₂)) / (V₂.card : ℝ) := by ring
      rw [h1, hEq]; ring
  have hπ_eq : π = πbar :=
    weightBiased_stationary_unique hcard hSC hx hπbar_pos hπbar_sum hPπbar
      (fun v => le_of_lt (hπ_pos v)) hπ_sum hPπ
  have hm_eq : dualProb π (outMass D x) = mbar := by
    have hΛ : dualLambda πbar (outMass D x) = 1 / Zs := by
      unfold dualLambda dualMeasure
      have hterm : ∀ v : V, πbar v / outMass D x v = mbar v / Zs := fun v => by
        dsimp only [πbar]; field_simp [ne_of_gt (hs_pos v), ne_of_gt hZs_pos]
      simp_rw [hterm, ← Finset.sum_div]
      have hsum_m : ∑ v : V, mbar v = 1 := by
        simpa [mass, hm_sum] using hmbar_masses.2.2.2
      rw [hsum_m]
    ext v
    rw [hπ_eq]
    unfold dualProb dualMeasure
    rw [hΛ]
    dsimp only [πbar]
    field_simp [ne_of_gt (hs_pos v), ne_of_gt hZs_pos]
  -- Step 3: Evaluate `stationaryQuad D 3 mbar = C_quot < 1`!
  have hC_eq : stationaryQuad D 3 (dualProb π (outMass D x)) =
      (1 - a₀) * m₀ ^ 2 + (1 - a₁) * m₁ ^ 2 + (1 - a₂) * m₂ ^ 2 +
        3 * p₀₁ * m₀ * m₁ + 3 * p₁₂ * m₁ * m₂ + 3 * p₂₀ * m₂ * m₀ := by
    rw [hm_eq]
    have hquad_mulVec : stationaryQuad D 3 mbar = ∑ v : V, mbar v * (loadMatrix D 3 *ᵥ mbar) v := by
      unfold stationaryQuad
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hquad_mulVec, sum_threeBlock_split hB.disj₀₁ hB.disj₁₂ hB.disj₂₀ hB.cover]
    have h0 : ∑ v ∈ V₀, mbar v * (loadMatrix D 3 *ᵥ mbar) v = (1 - a₀) * m₀ ^ 2 + 3 * p₀₁ * m₀ * m₁ := by
      have hterm : ∀ v ∈ V₀, mbar v * (loadMatrix D 3 *ᵥ mbar) v =
          ((1 - a₀) * m₀ ^ 2 + 3 * p₀₁ * m₀ * m₁) / (V₀.card : ℝ) := fun v hv => by
        rw [loadMatrix_mulVec, (hmbar_masses.1 v hv).1]
        have hm_v : mbar v = m₀ / (V₀.card : ℝ) := by dsimp only [mbar]; simp [hv]
        rw [hm_v]; dsimp only [a₀, p₀₁]; field_simp [hn₀, hn₁]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn₀]
    have h1 : ∑ v ∈ V₁, mbar v * (loadMatrix D 3 *ᵥ mbar) v = (1 - a₁) * m₁ ^ 2 + 3 * p₁₂ * m₁ * m₂ := by
      have hterm : ∀ v ∈ V₁, mbar v * (loadMatrix D 3 *ᵥ mbar) v =
          ((1 - a₁) * m₁ ^ 2 + 3 * p₁₂ * m₁ * m₂) / (V₁.card : ℝ) := fun v hv => by
        have hnot0 : v ∉ V₀ := Finset.disjoint_right.1 hB.disj₀₁ hv
        rw [loadMatrix_mulVec, (hmbar_masses.2.1 v hv).1]
        have hm_v : mbar v = m₁ / (V₁.card : ℝ) := by dsimp only [mbar]; simp [hnot0, hv]
        rw [hm_v]; dsimp only [a₁, p₁₂]; field_simp [hn₁, hn₂]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn₁]
    have h2 : ∑ v ∈ V₂, mbar v * (loadMatrix D 3 *ᵥ mbar) v = (1 - a₂) * m₂ ^ 2 + 3 * p₂₀ * m₂ * m₀ := by
      have hterm : ∀ v ∈ V₂, mbar v * (loadMatrix D 3 *ᵥ mbar) v =
          ((1 - a₂) * m₂ ^ 2 + 3 * p₂₀ * m₂ * m₀) / (V₂.card : ℝ) := fun v hv => by
        have hnot0 : v ∉ V₀ := Finset.disjoint_left.1 hB.disj₂₀ hv
        have hnot1 : v ∉ V₁ := Finset.disjoint_right.1 hB.disj₁₂ hv
        rw [loadMatrix_mulVec, (hmbar_masses.2.2.1 v hv).1]
        have hm_v : mbar v = m₂ / (V₂.card : ℝ) := by dsimp only [mbar]; simp [hnot0, hnot1]
        rw [hm_v]; dsimp only [a₂, p₂₀]; field_simp [hn₂, hn₀]; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hn₂]
    rw [h0, h1, h2]; ring
  have ⟨ha₀, ha₀_lt⟩ := regular_block_qFree3_slack hQ hB.ne₀ hB.out₀₀ hB.in₀₀
  have ⟨ha₁, ha₁_lt⟩ := regular_block_qFree3_slack hQ hB.ne₁ hB.out₁₁ hB.in₁₁
  have ⟨ha₂, ha₂_lt⟩ := regular_block_qFree3_slack hQ hB.ne₂ hB.out₂₂ hB.in₂₂
  have hpig := unidirThreeBlock_pigeonhole hQ hB
  have hC_lt : stationaryQuad D 3 (dualProb π (outMass D x)) < 1 := by
    rw [hC_eq]
    exact unidirThreeBlock_quotient_C_lt_one ha₀ ha₀_lt ha₁ ha₁_lt ha₂ ha₂_lt hp₀₁ hp₁₂ hp₂₀
      (hpig.2.2 hd₂₀) (hpig.1 hd₀₁) (hpig.2.1 hd₁₂) hX₀ hX₁ hX₂ hl₀ hl₁ hl₂ hm₀ hm₁ hm₂ hm_sum
      hflux₀₁ hflux₁₂
  -- Step 4: Conclude `1 < ∑ x`, `0 < stationaryScore`, and full `[0, 2]` power-tilt window!
  have hσC : 1 ≤ (∑ v : V, x v) * stationaryQuad D 3 (dualProb π (outMass D x)) :=
    one_le_sigma_mul_stationaryQuad hx hO hload hπ_pos hPπ
  have hσ_pos : 0 < ∑ v : V, x v := Finset.sum_pos (fun v _ => hx v) Finset.univ_nonempty
  have hσ_gt1 : 1 < ∑ v : V, x v := by
    by_contra hle
    push Not at hle
    have hlt := mul_lt_mul_of_pos_left hC_lt hσ_pos
    linarith
  have hS_pos : 0 < stationaryScore D x π := by
    have heq := stationary_score_eq_one_sub_quad_add_correction hOr hx hO hload hπ_pos hPπ
    have hcorr := stationaryStepCorrection_nonneg hOr hx hO hload hπ_pos hPπ
    have hΛ_pos := dualLambda_pos hπ_pos hs_pos
    have hdiv_pos : 0 < stationaryScore D x π / dualLambda π (outMass D x) := by linarith
    exact (div_pos_iff_of_pos_right hΛ_pos).1 hdiv_pos
  have hwin := quadratic_le_one_implies_monotone_tilts_and_power_window hcard hSC hOr hx hload
    hπ_pos hPπ (le_of_lt hC_lt)
  exact ⟨hC_lt, hσ_gt1, hS_pos, hwin.2.2.1⟩

private lemma three_cauchy_schwarz {x₀ x₁ x₂ y₀ y₁ y₂ : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hy : y₀ + y₁ + y₂ = 1) :
    1 ≤ (x₀ + x₁ + x₂) * (y₀ ^ 2 / x₀ + y₁ ^ 2 / x₁ + y₂ ^ 2 / x₂) := by
  have h01 : 0 ≤ (y₀ * x₁ - y₁ * x₀) ^ 2 / (x₀ * x₁) :=
    div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hx₀ hx₁))
  have h12 : 0 ≤ (y₁ * x₂ - y₂ * x₁) ^ 2 / (x₁ * x₂) :=
    div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hx₁ hx₂))
  have h20 : 0 ≤ (y₂ * x₀ - y₀ * x₂) ^ 2 / (x₂ * x₀) :=
    div_nonneg (sq_nonneg _) (le_of_lt (mul_pos hx₂ hx₀))
  have hid : (x₀ + x₁ + x₂) * (y₀ ^ 2 / x₀ + y₁ ^ 2 / x₁ + y₂ ^ 2 / x₂) - (y₀ + y₁ + y₂) ^ 2 =
      (y₀ * x₁ - y₁ * x₀) ^ 2 / (x₀ * x₁) +
      (y₁ * x₂ - y₂ * x₁) ^ 2 / (x₁ * x₂) +
      (y₂ * x₀ - y₀ * x₂) ^ 2 / (x₂ * x₀) := by
    field_simp [ne_of_gt hx₀, ne_of_gt hx₁, ne_of_gt hx₂]
    ring
  rw [hy] at hid
  linarith

/-- **Theorem B.2 (Part 3 — Unconditional `WeightedCH D 3` on All Unidirectional 3-Block Biregular
`QFree(3)` Digraphs):**
For EVERY finite unidirectional 3-block biregular `QFree(3)` digraph `D` (with NO strong connectivity,
NO positive-load, and NO positive cross-degree assumptions!), `WeightedCH D 3` holds unconditionally. -/
theorem unidirThreeBlock_weightedCH_three [Fintype V] [DecidableEq V] {D : Digraph V}
    (hQ : GaloisResidual.QFree D 3) {V₀ V₁ V₂ : Finset V} {d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀ : ℕ}
    (hB : IsUnidirBiregularThreeBlock D V₀ V₁ V₂ d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀) :
    WeightedCH D 3 := by
  by_contra hnot
  unfold WeightedCH at hnot
  push Not at hnot
  rcases hnot with ⟨w, hw0, hstrict⟩
  have hn₀_pos : (0 : ℝ) < (V₀.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.ne₀)
  have hn₁_pos : (0 : ℝ) < (V₁.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.ne₁)
  have hn₂_pos : (0 : ℝ) < (V₂.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hB.ne₂)
  let M : Matrix (Fin 3) (Fin 3) ℝ := unidirQuotientMat V₀ V₁ V₂ d₀₀ d₁₁ d₂₂ d₀₁ d₁₂ d₂₀
  let a₀ : ℝ := 1 - (1 + 3 * (d₀₀ : ℝ)) / (V₀.card : ℝ)
  let a₁ : ℝ := 1 - (1 + 3 * (d₁₁ : ℝ)) / (V₁.card : ℝ)
  let a₂ : ℝ := 1 - (1 + 3 * (d₂₂ : ℝ)) / (V₂.card : ℝ)
  let p₀₁ : ℝ := (d₀₁ : ℝ) / (V₁.card : ℝ)
  let p₁₂ : ℝ := (d₁₂ : ℝ) / (V₂.card : ℝ)
  let p₂₀ : ℝ := (d₂₀ : ℝ) / (V₀.card : ℝ)
  have ⟨ha₀, ha₀_lt⟩ := regular_block_qFree3_slack hQ hB.ne₀ hB.out₀₀ hB.in₀₀
  have ⟨ha₁, ha₁_lt⟩ := regular_block_qFree3_slack hQ hB.ne₁ hB.out₁₁ hB.in₁₁
  have ⟨ha₂, ha₂_lt⟩ := regular_block_qFree3_slack hQ hB.ne₂ hB.out₂₂ hB.in₂₂
  -- Block-averaged witness `W : Fin 3 → ℝ` shows `HasStrictPosWitness (M - allOnes)`.
  let W : Fin 3 → ℝ := fun i =>
    match i with
    | ⟨0, _⟩ => mass w V₀
    | ⟨1, _⟩ => mass w V₁
    | ⟨2, _⟩ => mass w V₂
  have hW_sum : ∑ j : Fin 3, W j = mass w Finset.univ := by
    rw [Fin.sum_univ_three]
    unfold mass
    exact (sum_threeBlock_split hB.disj₀₁ hB.disj₁₂ hB.disj₂₀ hB.cover w).symm
  have hrow_strict : ∀ {A B C : Finset V} {c₀ c₁ c₂ e₀₁ e₁₂ e₂₀ : ℕ},
      IsUnidirBiregularThreeBlock D A B C c₀ c₁ c₂ e₀₁ e₁₂ e₂₀ →
      mass w Finset.univ <
        ((1 + 3 * (c₀ : ℝ)) / (A.card : ℝ)) * mass w A +
        3 * ((e₀₁ : ℝ) / (B.card : ℝ)) * mass w B := by
    intro A B C c₀ c₁ c₂ e₀₁ e₁₂ e₂₀ hb
    have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hb.ne₀)
    have hBne : (B.card : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.2 (Finset.card_pos.2 hb.ne₁))
    have hsum_lt : (A.card : ℝ) * mass w Finset.univ < ∑ v ∈ A, (w v + 3 * outMass D w v) := by
      calc (A.card : ℝ) * mass w Finset.univ
          = ∑ _v ∈ A, mass w Finset.univ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ < ∑ v ∈ A, (w v + 3 * outMass D w v) :=
            Finset.sum_lt_sum_of_nonempty hb.ne₀ fun v _ => hstrict v
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, unidirThreeBlock_sum_outMass_V0 hb w] at hsum_lt
    change (A.card : ℝ) * mass w Finset.univ <
      mass w A + 3 * ((c₀ : ℝ) * mass w A + ((e₀₁ : ℝ) * (A.card : ℝ) / (B.card : ℝ)) * mass w B) at hsum_lt
    have hdiv := div_lt_div_of_pos_right hsum_lt hApos
    rw [mul_div_cancel_left₀ _ (ne_of_gt hApos)] at hdiv
    have hrew : (mass w A + 3 * ((c₀ : ℝ) * mass w A +
          ((e₀₁ : ℝ) * (A.card : ℝ) / (B.card : ℝ)) * mass w B)) / (A.card : ℝ) =
        ((1 + 3 * (c₀ : ℝ)) / (A.card : ℝ)) * mass w A +
          3 * ((e₀₁ : ℝ) / (B.card : ℝ)) * mass w B := by
      field_simp [ne_of_gt hApos, hBne]; ring
    linarith
  have hM_mul : ∀ v : Fin 3 → ℝ,
      (M *ᵥ v) 0 = (1 - a₀) * v 0 + 3 * p₀₁ * v 1 ∧
      (M *ᵥ v) 1 = (1 - a₁) * v 1 + 3 * p₁₂ * v 2 ∧
      (M *ᵥ v) 2 = 3 * p₂₀ * v 0 + (1 - a₂) * v 2 := by
    intro v
    have h0 : (0 : Fin 3).1 = 0 := rfl
    have h1 : (1 : Fin 3).1 = 1 := rfl
    have h2 : (2 : Fin 3).1 = 2 := rfl
    refine ⟨?_, ?_, ?_⟩ <;>
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, M, unidirQuotientMat, Matrix.of_apply,
        h0, h1, h2]
      dsimp only [a₀, a₁, a₂, p₀₁, p₁₂, p₂₀]; ring
  have hW_witness : HasStrictPosWitness (M - allOnes) := by
    rw [hasStrictPosWitness_sub_allOnes_iff]
    refine ⟨W, fun i => ?_, fun i => ?_⟩
    · fin_cases i <;> exact Finset.sum_nonneg fun v _ => hw0 v
    · rw [hW_sum]
      fin_cases i
      · change mass w Finset.univ < (M *ᵥ W) 0
        rw [(hM_mul W).1]; dsimp only [a₀, p₀₁, W]; linarith [hrow_strict hB]
      · change mass w Finset.univ < (M *ᵥ W) 1
        rw [(hM_mul W).2.1]; dsimp only [a₁, p₁₂, W]; linarith [hrow_strict hB.rot]
      · change mass w Finset.univ < (M *ᵥ W) 2
        rw [(hM_mul W).2.2]; dsimp only [a₂, p₂₀, W]; linarith [hrow_strict hB.rot.rot]
  -- Extract minimal positive support `U ⊆ Fin 3` of `M - allOnes`.
  rcases exists_minimalPosSupport_of_hasStrictPosWitness hW_witness with ⟨U, hUne, hminU⟩
  -- Eliminate all proper nonempty subsets `U ≠ univ` (unidirectional structure forces a nonpositive row!).
  have hU_univ : U = Finset.univ := by
    by_contra hne_univ
    rcases hminU.1 with ⟨y, hy0, hypos⟩
    have hnot_all : ¬ ((0 : Fin 3) ∈ U ∧ (1 : Fin 3) ∈ U ∧ (2 : Fin 3) ∈ U) := by
      rintro ⟨h0, h1, h2⟩
      apply hne_univ
      ext i; fin_cases i <;> simp [h0, h1, h2]
    have hex_row : ∃ r : Fin 3, ∃ hr : r ∈ U, ∀ j : Fin 3, j ∈ U → M r j ≤ 1 := by
      by_cases h0 : (0 : Fin 3) ∈ U
      · by_cases h1 : (1 : Fin 3) ∈ U
        · have h2 : (2 : Fin 3) ∉ U := fun h2 => hnot_all ⟨h0, h1, h2⟩
          refine ⟨1, h1, fun j hj => ?_⟩
          fin_cases j
          · simp [M, unidirQuotientMat]
          · simp [M, unidirQuotientMat]; linarith
          · exact absurd hj h2
        · refine ⟨0, h0, fun j hj => ?_⟩
          fin_cases j
          · simp [M, unidirQuotientMat]; linarith
          · exact absurd hj h1
          · simp [M, unidirQuotientMat]
      · by_cases h2 : (2 : Fin 3) ∈ U
        · refine ⟨2, h2, fun j hj => ?_⟩
          fin_cases j
          · exact absurd hj h0
          · simp [M, unidirQuotientMat]
          · simp [M, unidirQuotientMat]; linarith
        · have h1 : (1 : Fin 3) ∈ U := by
            rcases hUne with ⟨i, hi⟩
            fin_cases i
            · exact absurd hi h0
            · exact hi
            · exact absurd hi h2
          refine ⟨1, h1, fun j hj => ?_⟩
          fin_cases j
          · exact absurd hj h0
          · simp [M, unidirQuotientMat]; linarith
          · exact absurd hj h2
    rcases hex_row with ⟨r, hrU, hMr⟩
    have hpos_r := hypos ⟨r, hrU⟩
    have hle0 : (principalSub (M - allOnes) U *ᵥ y) ⟨r, hrU⟩ ≤ 0 := by
      simp only [Matrix.mulVec, dotProduct, principalSub_apply, Matrix.sub_apply, allOnes_apply]
      refine Finset.sum_nonpos fun j _ => ?_
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hMr j.1 j.2]) (hy0 j)
    linarith
  subst hU_univ
  -- All three cross degrees must be strictly positive!
  have hd_pos : 0 < d₀₁ ∧ 0 < d₁₂ ∧ 0 < d₂₀ := by
    rcases hW_witness with ⟨y, hy0, hypos⟩
    refine ⟨?_, ?_, ?_⟩
    · by_contra h0
      have hd0 : d₀₁ = 0 := by omega
      have hp := hypos 0
      rw [sub_allOnes_mulVec, (hM_mul y).1, Fin.sum_univ_three] at hp
      have hp0 : p₀₁ = 0 := by simp [p₀₁, hd0]
      rw [hp0] at hp
      nlinarith [hy0 0, hy0 1, hy0 2]
    · by_contra h0
      have hd0 : d₁₂ = 0 := by omega
      have hp := hypos 1
      rw [sub_allOnes_mulVec, (hM_mul y).2.1, Fin.sum_univ_three] at hp
      have hp0 : p₁₂ = 0 := by simp [p₁₂, hd0]
      rw [hp0] at hp
      nlinarith [hy0 0, hy0 1, hy0 2]
    · by_contra h0
      have hd0 : d₂₀ = 0 := by omega
      have hp := hypos 2
      rw [sub_allOnes_mulVec, (hM_mul y).2.2, Fin.sum_univ_three] at hp
      have hp0 : p₂₀ = 0 := by simp [p₂₀, hd0]
      rw [hp0] at hp
      nlinarith [hy0 0, hy0 1, hy0 2]
  -- Apply `minimal_support_sub_allOnes_primal_dual_eq` on `principalSub M univ - allOnes`!
  rw [principalSub_sub, principalSub_allOnes] at hminU
  rcases minimal_support_sub_allOnes_primal_dual_eq hminU with ⟨hu_pos, _, _, hMu, _⟩
  let u : Fin 3 → ℝ := fun i => (((principalSub M Finset.univ - allOnes)⁻¹ *ᵥ fun _ => 1) ⟨i, Finset.mem_univ i⟩)
  have hu_pos' : ∀ i : Fin 3, 0 < u i := fun i => hu_pos ⟨i, Finset.mem_univ i⟩
  let T : ℝ := ∑ j : Fin 3, u j
  have hT_pos : 0 < T := Finset.sum_pos (fun j _ => hu_pos' j) Finset.univ_nonempty
  have hT_eq : ∑ j : {i : Fin 3 // i ∈ (Finset.univ : Finset (Fin 3))},
      (((principalSub M Finset.univ - allOnes)⁻¹ *ᵥ fun _ => 1) j) = T := by
    let e : {i : Fin 3 // i ∈ (Finset.univ : Finset (Fin 3))} ≃ Fin 3 :=
      { toFun := Subtype.val, invFun := fun i => ⟨i, Finset.mem_univ i⟩,
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact Equiv.sum_comp e u
  have hMu' : ∀ i : Fin 3, (M *ᵥ u) i = T + 1 := fun i => by
    have h := hMu ⟨i, Finset.mem_univ i⟩
    rw [hT_eq] at h
    have hmul : (principalSub M Finset.univ *ᵥ fun j => u j.1) ⟨i, Finset.mem_univ i⟩ = (M *ᵥ u) i := by
      let e : {i : Fin 3 // i ∈ (Finset.univ : Finset (Fin 3))} ≃ Fin 3 :=
        { toFun := Subtype.val, invFun := fun i => ⟨i, Finset.mem_univ i⟩,
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      simp only [Matrix.mulVec, dotProduct, principalSub_apply]
      exact Equiv.sum_comp e (fun j => M i j * u j)
    simpa [u] using hmul.symm.trans h
  let X : Fin 3 → ℝ := fun i => u i / (T + 1)
  have hX_pos : ∀ i : Fin 3, 0 < X i := fun i => div_pos (hu_pos' i) (by linarith)
  have hX_sum_lt : X 0 + X 1 + X 2 < 1 := by
    have hsum : X 0 + X 1 + X 2 = T / (T + 1) := by
      dsimp only [X, T]; rw [Fin.sum_univ_three]; ring
    rw [hsum, div_lt_one (by linarith)]; linarith
  have hMX : ∀ i : Fin 3, (M *ᵥ X) i = 1 := fun i => by
    have h1 : (M *ᵥ X) i = (M *ᵥ u) i / (T + 1) := by
      simp only [Matrix.mulVec, dotProduct, X, ← mul_div_assoc, ← Finset.sum_div]
    rw [h1, hMu' i, div_self (by linarith)]
  have hl₀ : (1 - a₀) * X 0 + 3 * p₀₁ * X 1 = 1 := by rw [← (hM_mul X).1, hMX 0]
  have hl₁ : (1 - a₁) * X 1 + 3 * p₁₂ * X 2 = 1 := by rw [← (hM_mul X).2.1, hMX 1]
  have hl₂ : (1 - a₂) * X 2 + 3 * p₂₀ * X 0 = 1 := by
    have h := hMX 2; rw [(hM_mul X).2.2] at h; linarith
  have hp₀₁ : 0 < p₀₁ := div_pos (Nat.cast_pos.2 hd_pos.1) hn₁_pos
  have hp₁₂ : 0 < p₁₂ := div_pos (Nat.cast_pos.2 hd_pos.2.1) hn₂_pos
  have hp₂₀ : 0 < p₂₀ := div_pos (Nat.cast_pos.2 hd_pos.2.2) hn₀_pos
  let A : ℝ := p₀₁ * X 1
  let B : ℝ := p₁₂ * X 2
  let E : ℝ := p₂₀ * X 0
  have hA : 0 < A := mul_pos hp₀₁ (hX_pos 1)
  have hB_pos : 0 < B := mul_pos hp₁₂ (hX_pos 2)
  have hE : 0 < E := mul_pos hp₂₀ (hX_pos 0)
  let invSum : ℝ := 1 / A + 1 / B + 1 / E
  have hinvSum : 0 < invSum :=
    add_pos (add_pos (div_pos zero_lt_one hA) (div_pos zero_lt_one hB_pos)) (div_pos zero_lt_one hE)
  let Φ : ℝ := 1 / invSum
  have hΦ : 0 < Φ := div_pos zero_lt_one hinvSum
  let m₀ : ℝ := Φ / A
  let m₁ : ℝ := Φ / B
  let m₂ : ℝ := Φ / E
  have hm₀ : 0 < m₀ := div_pos hΦ hA
  have hm₁ : 0 < m₁ := div_pos hΦ hB_pos
  have hm₂ : 0 < m₂ := div_pos hΦ hE
  have hm_sum : m₀ + m₁ + m₂ = 1 := by
    dsimp only [m₀, m₁, m₂, Φ, invSum]
    field_simp [ne_of_gt hA, ne_of_gt hB_pos, ne_of_gt hE, ne_of_gt hinvSum]
  have hflux₀₁ : m₀ * A = m₁ * B := by
    dsimp only [m₀, m₁]; rw [div_mul_cancel₀ _ (ne_of_gt hA), div_mul_cancel₀ _ (ne_of_gt hB_pos)]
  have hflux₁₂ : m₁ * B = m₂ * E := by
    dsimp only [m₁, m₂]; rw [div_mul_cancel₀ _ (ne_of_gt hB_pos), div_mul_cancel₀ _ (ne_of_gt hE)]
  have hpig := unidirThreeBlock_pigeonhole hQ hB
  have hC_lt : (1 - a₀) * m₀ ^ 2 + (1 - a₁) * m₁ ^ 2 + (1 - a₂) * m₂ ^ 2 +
      3 * p₀₁ * m₀ * m₁ + 3 * p₁₂ * m₁ * m₂ + 3 * p₂₀ * m₂ * m₀ < 1 :=
    unidirThreeBlock_quotient_C_lt_one ha₀ ha₀_lt ha₁ ha₁_lt ha₂ ha₂_lt hp₀₁ hp₁₂ hp₂₀
      (hpig.2.2 hd_pos.2.2) (hpig.1 hd_pos.1) (hpig.2.1 hd_pos.2.1)
      (hX_pos 0) (hX_pos 1) (hX_pos 2) hl₀ hl₁ hl₂ hm₀ hm₁ hm₂ hm_sum hflux₀₁ hflux₁₂
  have hC_sq : (1 - a₀) * m₀ ^ 2 + (1 - a₁) * m₁ ^ 2 + (1 - a₂) * m₂ ^ 2 +
      3 * p₀₁ * m₀ * m₁ + 3 * p₁₂ * m₁ * m₂ + 3 * p₂₀ * m₂ * m₀ =
      m₀ ^ 2 / X 0 + m₁ ^ 2 / X 1 + m₂ ^ 2 / X 2 := by
    have h0 : (1 - a₀) * m₀ ^ 2 + 3 * p₂₀ * m₂ * m₀ = m₀ ^ 2 / X 0 := by
      have hbal : 3 * p₂₀ * m₂ * X 0 = 3 * p₀₁ * X 1 * m₀ := by
        have h := (hflux₀₁.trans hflux₁₂).symm; dsimp only [A, E] at h; linarith
      have h1 : ((1 - a₀) * m₀ ^ 2 + 3 * p₂₀ * m₂ * m₀) * X 0 = m₀ ^ 2 := by
        calc ((1 - a₀) * m₀ ^ 2 + 3 * p₂₀ * m₂ * m₀) * X 0
            = (1 - a₀) * X 0 * m₀ ^ 2 + (3 * p₂₀ * m₂ * X 0) * m₀ := by ring
          _ = (1 - a₀) * X 0 * m₀ ^ 2 + (3 * p₀₁ * X 1 * m₀) * m₀ := by rw [hbal]
          _ = ((1 - a₀) * X 0 + 3 * p₀₁ * X 1) * m₀ ^ 2 := by ring
          _ = m₀ ^ 2 := by rw [hl₀, one_mul]
      exact (eq_div_iff (ne_of_gt (hX_pos 0))).2 h1
    have h1 : (1 - a₁) * m₁ ^ 2 + 3 * p₀₁ * m₀ * m₁ = m₁ ^ 2 / X 1 := by
      have hbal : 3 * p₀₁ * m₀ * X 1 = 3 * p₁₂ * X 2 * m₁ := by
        dsimp only [A, B] at hflux₀₁; linarith
      have h1' : ((1 - a₁) * m₁ ^ 2 + 3 * p₀₁ * m₀ * m₁) * X 1 = m₁ ^ 2 := by
        calc ((1 - a₁) * m₁ ^ 2 + 3 * p₀₁ * m₀ * m₁) * X 1
            = (1 - a₁) * X 1 * m₁ ^ 2 + (3 * p₀₁ * m₀ * X 1) * m₁ := by ring
          _ = (1 - a₁) * X 1 * m₁ ^ 2 + (3 * p₁₂ * X 2 * m₁) * m₁ := by rw [hbal]
          _ = ((1 - a₁) * X 1 + 3 * p₁₂ * X 2) * m₁ ^ 2 := by ring
          _ = m₁ ^ 2 := by rw [hl₁, one_mul]
      exact (eq_div_iff (ne_of_gt (hX_pos 1))).2 h1'
    have h2 : (1 - a₂) * m₂ ^ 2 + 3 * p₁₂ * m₁ * m₂ = m₂ ^ 2 / X 2 := by
      have hbal : 3 * p₁₂ * m₁ * X 2 = 3 * p₂₀ * X 0 * m₂ := by
        dsimp only [B, E] at hflux₁₂; linarith
      have h2' : ((1 - a₂) * m₂ ^ 2 + 3 * p₁₂ * m₁ * m₂) * X 2 = m₂ ^ 2 := by
        calc ((1 - a₂) * m₂ ^ 2 + 3 * p₁₂ * m₁ * m₂) * X 2
            = (1 - a₂) * X 2 * m₂ ^ 2 + (3 * p₁₂ * m₁ * X 2) * m₂ := by ring
          _ = (1 - a₂) * X 2 * m₂ ^ 2 + (3 * p₂₀ * X 0 * m₂) * m₂ := by rw [hbal]
          _ = ((1 - a₂) * X 2 + 3 * p₂₀ * X 0) * m₂ ^ 2 := by ring
          _ = m₂ ^ 2 := by rw [hl₂, one_mul]
      exact (eq_div_iff (ne_of_gt (hX_pos 2))).2 h2'
    linarith
  have hCS : 1 ≤ (X 0 + X 1 + X 2) * (m₀ ^ 2 / X 0 + m₁ ^ 2 / X 1 + m₂ ^ 2 / X 2) :=
    three_cauchy_schwarz (hX_pos 0) (hX_pos 1) (hX_pos 2) hm_sum
  have hC_pos : 0 < m₀ ^ 2 / X 0 + m₁ ^ 2 / X 1 + m₂ ^ 2 / X 2 :=
    add_pos (add_pos (div_pos (sq_pos_of_pos hm₀) (hX_pos 0))
      (div_pos (sq_pos_of_pos hm₁) (hX_pos 1))) (div_pos (sq_pos_of_pos hm₂) (hX_pos 2))
  have hXsum_pos : 0 < X 0 + X 1 + X 2 := add_pos (add_pos (hX_pos 0) (hX_pos 1)) (hX_pos 2)
  have hprod_lt : (X 0 + X 1 + X 2) * (m₀ ^ 2 / X 0 + m₁ ^ 2 / X 1 + m₂ ^ 2 / X 2) < 1 := by
    have h1 := mul_lt_mul_of_pos_left (hC_sq ▸ hC_lt) hXsum_pos
    linarith
  linarith

end UnidirectionalThreeBlock

/-! ## Section 4: Theorem B.3 — 12-Line Analytic Closure of Private-Periphery `D(v, r, m, h)` via Forest Elimination -/

section PrivatePeriphery

open DATG.Core.MeasuredStability

/-- Vertex type of the 4-parameter private-periphery 3-block digraph `D(v, r, m, h)`:
- `Sum.inl i`: core `X ≅ Fin v`,
- `Sum.inr (Sum.inl (i, a))`: private middle layer `Y = ⨆_i Y_i`,
- `Sum.inr (Sum.inr (i, a, b))`: private outer layer `Z = ⨆_{i,a} Z_{i,a}`. -/
abbrev PPVert (v m h : ℕ) : Type :=
  Fin v ⊕ (Fin v × Fin m) ⊕ (Fin v × Fin m × Fin h)

/-- Explicit 4-parameter private-periphery 3-block digraph `D(v, r, m, h)`. -/
def privatePeripheryDigraph (v r m h : ℕ) : Digraph (PPVert v m h) where
  adj u w :=
    match u, w with
    | Sum.inl i, Sum.inl j => 1 ≤ (j.1 + v - i.1) % v ∧ (j.1 + v - i.1) % v ≤ r
    | Sum.inl i, Sum.inr (Sum.inl (j, _)) => i = j
    | Sum.inr (Sum.inl (i, _)), Sum.inl j => r < (i.1 + v - j.1) % v
    | Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inr (i', a', _)) => i = i' ∧ a = a'
    | Sum.inr (Sum.inr (i, _, _)), Sum.inl j => j ≠ i
    | _, _ => False
  loopless u := by
    cases u with
    | inl i =>
      simp only [show i.1 + v - i.1 = v by omega, Nat.mod_self]
      omega
    | inr u' =>
      cases u' <;> simp

/-- Core subset `X = Sum.inl '' Fin v` inside `PPVert v m h`. -/
def ppCoreSet (v m h : ℕ) : Finset (PPVert v m h) :=
  Finset.univ.image Sum.inl

/-- **Theorem B.3 (Part 0A — `QFree 3` of `D(v, r, m, h)` for all `3 * r + 1 ≤ v`):** -/
theorem privatePeripheryDigraph_qFree (v r m h : ℕ) (hv : 3 * r + 1 ≤ v) :
    GaloisResidual.QFree (privatePeripheryDigraph v r m h) 3 := by
  let D := privatePeripheryDigraph v r m h
  have hcore_no : ∀ (k : ℕ), 1 ≤ k → k ≤ 3 → ∀ i : Fin v, ¬ ReachIn D k (Sum.inl i) (Sum.inl i) := by
    intro k hk1 hk3 i hcyc
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · rcases hcyc with ⟨w, hiw, hwi⟩
      change w = Sum.inl i at hwi
      exact D.loopless (Sum.inl i) (hwi ▸ hiw)
    · rcases hcyc with ⟨a, hia, b, hab, hbi⟩
      change b = Sum.inl i at hbi
      subst hbi
      cases a with
      | inl j =>
        rcases hia with ⟨h1, h2⟩
        rcases hab with ⟨h3, h4⟩
        have hsum : ((j.1 + v - i.1) % v + (i.1 + v - j.1) % v) % v = 0 := by
          rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod,
            show j.1 + v - i.1 + (i.1 + v - j.1) = 2 * v by omega,
            Nat.mul_mod_left]
        rw [Nat.mod_eq_of_lt (by omega)] at hsum
        omega
      | inr a' =>
        cases a' with
        | inl y =>
          rcases y with ⟨j, _⟩
          have hij : i = j := hia
          subst hij
          have hgt : r < (i.1 + v - i.1) % v := hab
          rw [show i.1 + v - i.1 = v by omega, Nat.mod_self] at hgt
          omega
        | inr z => exact hia
    · rcases hcyc with ⟨a, hia, b, hab, c, hbc, hci⟩
      change c = Sum.inl i at hci
      subst hci
      cases a with
      | inl j =>
        cases b with
        | inl k =>
          rcases hia with ⟨h1, h2⟩
          rcases hab with ⟨h3, h4⟩
          rcases hbc with ⟨h5, h6⟩
          have hsum : ((j.1 + v - i.1) % v + (k.1 + v - j.1) % v + (i.1 + v - k.1) % v) % v = 0 := by
            have h12 : ((j.1 + v - i.1) % v + (k.1 + v - j.1) % v) % v =
                (j.1 + v - i.1 + (k.1 + v - j.1)) % v := by
              rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [Nat.add_mod, h12, Nat.mod_mod, ← Nat.add_mod,
              show j.1 + v - i.1 + (k.1 + v - j.1) + (i.1 + v - k.1) = 3 * v by omega,
              Nat.mul_mod_left]
          rw [Nat.mod_eq_of_lt (by omega)] at hsum
          omega
        | inr b' =>
          cases b' with
          | inl y =>
            rcases y with ⟨j', _⟩
            have hjj' : j = j' := hab
            subst hjj'
            have h1 : (j.1 + v - i.1) % v ≤ r := hia.2
            have h2 : r < (j.1 + v - i.1) % v := hbc
            omega
          | inr z => exact hab
      | inr a' =>
        cases a' with
        | inl y =>
          rcases y with ⟨j, _⟩
          have hij : i = j := hia
          subst hij
          cases b with
          | inl k =>
            have h1 : r < (i.1 + v - k.1) % v := hab
            have h2 : (i.1 + v - k.1) % v ≤ r := hbc.2
            omega
          | inr b' =>
            cases b' with
            | inl y2 => exact hab
            | inr z =>
              rcases z with ⟨i', a', _⟩
              have hii' : i = i' := hab.1
              subst hii'
              exact hbc rfl
        | inr z => exact hia
  intro k hk1 hk3 ⟨u, hcyc⟩
  cases u with
  | inl i => exact hcore_no k hk1 hk3 i hcyc
  | inr u' =>
    have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk_cases with rfl | rfl | rfl
    · rcases hcyc with ⟨w, huw, hwu⟩
      change w = Sum.inr u' at hwu
      exact D.loopless _ (hwu ▸ huw)
    · rcases hcyc with ⟨a, hua, b, hab, hbu⟩
      change b = Sum.inr u' at hbu; subst hbu
      cases u' with
      | inl y =>
        cases a with
        | inl i => exact hcore_no 2 (by omega) (by omega) i ⟨Sum.inr (Sum.inl y), hab, ⟨Sum.inl i, hua, rfl⟩⟩
        | inr a' => cases a' with | inl _ => exact hua | inr _ => exact hab
      | inr z =>
        cases a with
        | inl i => exact hcore_no 2 (by omega) (by omega) i ⟨Sum.inr (Sum.inr z), hab, ⟨Sum.inl i, hua, rfl⟩⟩
        | inr _ => exact hua
    · rcases hcyc with ⟨a, hua, b, hab, c, hbc, hcu⟩
      change c = Sum.inr u' at hcu; subst hcu
      cases u' with
      | inl y =>
        cases a with
        | inl i =>
          exact hcore_no 3 (by omega) le_rfl i ⟨b, hab, ⟨Sum.inr (Sum.inl y), hbc, ⟨Sum.inl i, hua, rfl⟩⟩⟩
        | inr a' =>
          cases a' with
          | inl _ => exact hua
          | inr z =>
            cases b with
            | inl i =>
              exact hcore_no 3 (by omega) le_rfl i ⟨Sum.inr (Sum.inl y), hbc, ⟨Sum.inr (Sum.inr z), hua, ⟨Sum.inl i, hab, rfl⟩⟩⟩
            | inr _ => exact hab
      | inr z =>
        cases a with
        | inl i =>
          exact hcore_no 3 (by omega) le_rfl i ⟨b, hab, ⟨Sum.inr (Sum.inr z), hbc, ⟨Sum.inl i, hua, rfl⟩⟩⟩
        | inr _ => exact hua

/-- **Theorem B.3 (Part 0B — Strong Connectivity of `D(v, r, m, h)`):** -/
theorem privatePeripheryDigraph_strong (v r m h : ℕ)
    (hr : 1 ≤ r) (hv : 3 * r + 1 ≤ v) :
    (privatePeripheryDigraph v r m h).IsStronglyConnected := by
  let D := privatePeripheryDigraph v r m h
  have hv_pos : 0 < v := by omega
  have hstep : ∀ i : Fin v, D.adj (Sum.inl i) (Sum.inl ⟨(i.1 + 1) % v, Nat.mod_lt _ hv_pos⟩) := by
    intro i
    have hmod : ((i.1 + 1) % v + v - i.1) % v = 1 := by
      by_cases hi : i.1 + 1 < v
      · rw [Nat.mod_eq_of_lt hi, show i.1 + 1 + v - i.1 = 1 + v by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hil : i.1 = v - 1 := by omega
        rw [show i.1 + 1 = v by omega, Nat.mod_self, hil,
          show 0 + v - (v - 1) = 1 by omega, Nat.mod_eq_of_lt (by omega)]
    change 1 ≤ _ ∧ _ ≤ r
    rw [hmod]; omega
  have hcore_reach : ∀ i j : Fin v, Relation.ReflTransGen D.adj (Sum.inl i) (Sum.inl j) := by
    intro i j
    have hk : ∀ (k : ℕ) (a : Fin v),
        Relation.ReflTransGen D.adj (Sum.inl a) (Sum.inl ⟨(a.1 + k) % v, Nat.mod_lt _ hv_pos⟩) := by
      intro k
      induction k with
      | zero =>
        intro a
        have hidx : (⟨(a.1 + 0) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) = a :=
          Fin.ext (by simp [Nat.mod_eq_of_lt a.2])
        rw [hidx]
      | succ k ih =>
        intro a
        have h1 := hstep a
        have h2 := ih ⟨(a.1 + 1) % v, Nat.mod_lt _ hv_pos⟩
        have hidx : (⟨((a.1 + 1) % v + k) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) =
            ⟨(a.1 + (k + 1)) % v, Nat.mod_lt _ hv_pos⟩ := by
          apply Fin.ext; simp only [Nat.mod_add_mod, show a.1 + 1 + k = a.1 + (k + 1) by omega]
        rw [hidx] at h2
        exact Relation.ReflTransGen.head h1 h2
    have hd := hk ((j.1 + v - i.1) % v) i
    have hidx : (⟨(i.1 + (j.1 + v - i.1) % v) % v, Nat.mod_lt _ hv_pos⟩ : Fin v) = j := by
      apply Fin.ext
      change (i.1 + (j.1 + v - i.1) % v) % v = j.1
      rw [Nat.add_mod_mod, show i.1 + (j.1 + v - i.1) = j.1 + v by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
    rwa [hidx] at hd
  have hto_core : ∀ u : PPVert v m h, ∃ i : Fin v, Relation.ReflTransGen D.adj u (Sum.inl i) := by
    intro u
    cases u with
    | inl i => exact ⟨i, Relation.ReflTransGen.refl⟩
    | inr u' =>
      cases u' with
      | inl y =>
        rcases y with ⟨i, a⟩
        let j : Fin v := ⟨(i.1 + 1) % v, Nat.mod_lt _ hv_pos⟩
        have hmod : (i.1 + v - j.1) % v = v - 1 := by
          dsimp only [j]
          by_cases hi : i.1 + 1 < v
          · rw [Nat.mod_eq_of_lt hi, show i.1 + v - (i.1 + 1) = v - 1 by omega,
              Nat.mod_eq_of_lt (by omega)]
          · have hil : i.1 = v - 1 := by omega
            rw [show i.1 + 1 = v by omega, Nat.mod_self, hil,
              show v - 1 + v - 0 = (v - 1) + v by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)]
        have hadj : D.adj (Sum.inr (Sum.inl (i, a))) (Sum.inl j) := by
          change r < (i.1 + v - j.1) % v; rw [hmod]; omega
        exact ⟨j, Relation.ReflTransGen.single hadj⟩
      | inr z =>
        rcases z with ⟨i, a, b⟩
        let j : Fin v := ⟨(i.1 + 1) % v, Nat.mod_lt _ hv_pos⟩
        have hne : j ≠ i := by
          intro heq
          have hv1 := congrArg Fin.val heq
          dsimp only [j] at hv1
          by_cases hi : i.1 + 1 < v
          · rw [Nat.mod_eq_of_lt hi] at hv1; omega
          · rw [show i.1 + 1 = v by omega, Nat.mod_self] at hv1; omega
        exact ⟨j, Relation.ReflTransGen.single hne⟩
  have hfrom_core : ∀ w : PPVert v m h, ∃ i : Fin v, Relation.ReflTransGen D.adj (Sum.inl i) w := by
    intro w
    cases w with
    | inl i => exact ⟨i, Relation.ReflTransGen.refl⟩
    | inr w' =>
      cases w' with
      | inl y => exact ⟨y.1, Relation.ReflTransGen.single rfl⟩
      | inr z =>
        rcases z with ⟨i, a, b⟩
        have h1 : D.adj (Sum.inl i) (Sum.inr (Sum.inl (i, a))) := rfl
        have h2 : D.adj (Sum.inr (Sum.inl (i, a))) (Sum.inr (Sum.inr (i, a, b))) := ⟨rfl, rfl⟩
        exact ⟨i, Relation.ReflTransGen.head h1 (Relation.ReflTransGen.single h2)⟩
  intro u w
  rcases hto_core u with ⟨i, hui⟩
  rcases hfrom_core w with ⟨j, hjw⟩
  exact Relation.ReflTransGen.trans (Relation.ReflTransGen.trans hui (hcore_reach i j)) hjw

/-- **Theorem B.3 (Part 1 — Exact Forest Elimination on Periphery `I = Y ⊔ Z`):**
Because every arc inside `I = (ppCoreSet v m h)ᶜ` goes strictly from `Y` to `Z`, the principal
submatrix `P_{II}` is 2-step nilpotent (`P_{II}^2 = 0`), so `(1 - P_{II})⁻¹ = 1 + P_{II}` identically! -/
theorem privatePeriphery_periphery_forest_inv (v r m h : ℕ) (x : PPVert v m h → ℝ) :
    let D := privatePeripheryDigraph v r m h
    let P := weightBiasedMarkov D x
    let I := (ppCoreSet v m h)ᶜ
    principalSub P I * principalSub P I = 0 ∧
    IsUnit (1 - principalSub P I).det ∧
    (1 - principalSub P I)⁻¹ = 1 + principalSub P I := by
  dsimp only
  let D := privatePeripheryDigraph v r m h
  let P := weightBiasedMarkov D x
  let I := (ppCoreSet v m h)ᶜ
  have hsq : principalSub P I * principalSub P I = 0 := by
    ext a b
    simp only [Matrix.mul_apply, principalSub_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    have ha_notX : ∀ i : Fin v, a.1 ≠ Sum.inl i := fun i heq => by
      have haI : a.1 ∈ I := a.2
      rw [Finset.mem_compl] at haI
      exact haI (Finset.mem_image.2 ⟨i, Finset.mem_univ i, heq.symm⟩)
    have hk_notX : ∀ i : Fin v, k.1 ≠ Sum.inl i := fun i heq => by
      have hkI : k.1 ∈ I := k.2
      rw [Finset.mem_compl] at hkI
      exact hkI (Finset.mem_image.2 ⟨i, Finset.mem_univ i, heq.symm⟩)
    have hb_notX : ∀ i : Fin v, b.1 ≠ Sum.inl i := fun i heq => by
      have hbI : b.1 ∈ I := b.2
      rw [Finset.mem_compl] at hbI
      exact hbI (Finset.mem_image.2 ⟨i, Finset.mem_univ i, heq.symm⟩)
    have hcases : ∀ u w z : PPVert v m h,
        (∀ i : Fin v, u ≠ Sum.inl i) → (∀ i : Fin v, w ≠ Sum.inl i) → (∀ i : Fin v, z ≠ Sum.inl i) →
        P u w * P w z = 0 := by
      rintro (i | (⟨i₁, a₁⟩ | ⟨i₁, a₁, b₁⟩)) (j | (⟨i₂, a₂⟩ | ⟨i₂, a₂, b₂⟩)) (l | (⟨i₃, a₃⟩ | ⟨i₃, a₃, b₃⟩)) hu hw hz
      all_goals first
        | exact (hu _ rfl).elim
        | exact (hw _ rfl).elim
        | exact (hz _ rfl).elim
        | simp [P, weightBiasedMarkov, D, privatePeripheryDigraph]
    exact hcases a.1 k.1 b.1 ha_notX hk_notX hb_notX
  have hmul : (1 - principalSub P I) * (1 + principalSub P I) = 1 := by
    calc (1 - principalSub P I) * (1 + principalSub P I)
        = 1 - principalSub P I * principalSub P I := by noncomm_ring
      _ = 1 := by rw [hsq, sub_zero]
  have hdet_u : IsUnit (1 - principalSub P I).det := by
    have h1 := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact isUnit_iff_exists_inv.2 ⟨(1 + principalSub P I).det, h1⟩
  have hinv : (1 - principalSub P I)⁻¹ = 1 + principalSub P I := by
    calc (1 - principalSub P I)⁻¹
        = (1 - principalSub P I)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = (1 - principalSub P I)⁻¹ * ((1 - principalSub P I) * (1 + principalSub P I)) := by rw [hmul]
      _ = ((1 - principalSub P I)⁻¹ * (1 - principalSub P I)) * (1 + principalSub P I) :=
            (Matrix.mul_assoc _ _ _).symm
      _ = 1 * (1 + principalSub P I) := by rw [Matrix.nonsing_inv_mul _ hdet_u]
      _ = 1 + principalSub P I := Matrix.one_mul _
  exact ⟨hsq, hdet_u, hinv⟩

/-- Helper: exact degree counts in `privatePeripheryDigraph v r m h` (`3 * r + 1 ≤ v`). -/
private lemma pp_circulant_card (v r : ℕ) (hv : 3 * r + 1 ≤ v) (i : Fin v) :
    (Finset.univ.filter fun j : Fin v => 1 ≤ (j.1 + v - i.1) % v ∧ (j.1 + v - i.1) % v ≤ r).card = r ∧
    (Finset.univ.filter fun j : Fin v => 1 ≤ (i.1 + v - j.1) % v ∧ (i.1 + v - j.1) % v ≤ r).card = r ∧
    (Finset.univ.filter fun j : Fin v => r < (i.1 + v - j.1) % v).card = v - 1 - r ∧
    (Finset.univ.filter fun j : Fin v => r < (j.1 + v - i.1) % v).card = v - 1 - r := by
  have hv_pos : 0 < v := by omega
  have hfwd : (Finset.univ.filter fun j : Fin v => 1 ≤ (j.1 + v - i.1) % v ∧ (j.1 + v - i.1) % v ≤ r).card = r := by
    have hbij : (Finset.univ.filter fun j : Fin v =>
        1 ≤ (j.1 + v - i.1) % v ∧ (j.1 + v - i.1) % v ≤ r).card = (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij (fun j hj => ⟨(j.1 + v - i.1) % v - 1, by
          have := (Finset.mem_filter.1 hj).2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.1 ha).2
        have hb' := (Finset.mem_filter.1 hb).2
        have heq := congrArg Fin.val hab
        dsimp only at heq
        have hmod : (a.1 + v - i.1) % v = (b.1 + v - i.1) % v := by omega
        apply Fin.ext
        calc a.1 = (i.1 + (a.1 + v - i.1) % v) % v := by
              rw [Nat.add_mod_mod, show i.1 + (a.1 + v - i.1) = a.1 + v by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
          _ = (i.1 + (b.1 + v - i.1) % v) % v := by rw [hmod]
          _ = b.1 := by
              rw [Nat.add_mod_mod, show i.1 + (b.1 + v - i.1) = b.1 + v by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
      · intro k _
        let j : Fin v := ⟨(i.1 + k.1 + 1) % v, Nat.mod_lt _ hv_pos⟩
        have hmod : (j.1 + v - i.1) % v = k.1 + 1 := by
          dsimp only [j]
          by_cases hlt : i.1 + k.1 + 1 < v
          · rw [Nat.mod_eq_of_lt hlt, show i.1 + k.1 + 1 + v - i.1 = (k.1 + 1) + v by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · have hsplit : i.1 + k.1 + 1 = (i.1 + k.1 + 1 - v) + v := by omega
            have hinner : (i.1 + k.1 + 1) % v = i.1 + k.1 + 1 - v := by
              calc (i.1 + k.1 + 1) % v = ((i.1 + k.1 + 1 - v) + v) % v := congrArg (· % v) hsplit
                _ = (i.1 + k.1 + 1 - v) % v := Nat.add_mod_right _ _
                _ = i.1 + k.1 + 1 - v := Nat.mod_eq_of_lt (by omega)
            rw [hinner, show i.1 + k.1 + 1 - v + v - i.1 = k.1 + 1 by omega,
              Nat.mod_eq_of_lt (by omega)]
        refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, by rw [hmod]; omega⟩, ?_⟩
        apply Fin.ext; dsimp only; rw [hmod]; omega
    simpa using hbij
  have hbwd : (Finset.univ.filter fun j : Fin v => 1 ≤ (i.1 + v - j.1) % v ∧ (i.1 + v - j.1) % v ≤ r).card = r := by
    have hbij : (Finset.univ.filter fun j : Fin v =>
        1 ≤ (i.1 + v - j.1) % v ∧ (i.1 + v - j.1) % v ≤ r).card = (Finset.univ : Finset (Fin r)).card := by
      refine Finset.card_bij (fun j hj => ⟨(i.1 + v - j.1) % v - 1, by
          have := (Finset.mem_filter.1 hj).2; omega⟩) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.1 ha).2
        have hb' := (Finset.mem_filter.1 hb).2
        have heq := congrArg Fin.val hab
        dsimp only at heq
        have hmod : (i.1 + v - a.1) % v = (i.1 + v - b.1) % v := by omega
        apply Fin.ext
        calc a.1 = (i.1 + v - (i.1 + v - a.1) % v) % v := by
              by_cases hai : a.1 ≤ i.1
              · have hinner : (i.1 + v - a.1) % v = i.1 - a.1 := by
                  rw [show i.1 + v - a.1 = (i.1 - a.1) + v by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                rw [hinner, show i.1 + v - (i.1 - a.1) = a.1 + v by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt a.2]
              · rw [Nat.mod_eq_of_lt (by omega : i.1 + v - a.1 < v),
                  show i.1 + v - (i.1 + v - a.1) = a.1 by omega, Nat.mod_eq_of_lt a.2]
          _ = (i.1 + v - (i.1 + v - b.1) % v) % v := by rw [hmod]
          _ = b.1 := by
              by_cases hbi : b.1 ≤ i.1
              · have hinner : (i.1 + v - b.1) % v = i.1 - b.1 := by
                  rw [show i.1 + v - b.1 = (i.1 - b.1) + v by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega)]
                rw [hinner, show i.1 + v - (i.1 - b.1) = b.1 + v by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
              · rw [Nat.mod_eq_of_lt (by omega : i.1 + v - b.1 < v),
                  show i.1 + v - (i.1 + v - b.1) = b.1 by omega, Nat.mod_eq_of_lt b.2]
      · intro k _
        let j : Fin v := ⟨(i.1 + v - (k.1 + 1)) % v, Nat.mod_lt _ hv_pos⟩
        have hmod : (i.1 + v - j.1) % v = k.1 + 1 := by
          dsimp only [j]
          by_cases hle : k.1 + 1 ≤ i.1
          · have hinner : (i.1 + v - (k.1 + 1)) % v = i.1 - (k.1 + 1) := by
              rw [show i.1 + v - (k.1 + 1) = (i.1 - (k.1 + 1)) + v by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            rw [hinner, show i.1 + v - (i.1 - (k.1 + 1)) = (k.1 + 1) + v by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          · rw [Nat.mod_eq_of_lt (by omega : i.1 + v - (k.1 + 1) < v),
              show i.1 + v - (i.1 + v - (k.1 + 1)) = k.1 + 1 by omega,
              Nat.mod_eq_of_lt (by omega)]
        refine ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ j, by rw [hmod]; omega⟩, ?_⟩
        apply Fin.ext; dsimp only; rw [hmod]; omega
    simpa using hbij
  have hcomp : ∀ (f : Fin v → ℕ), (∀ j, f j = 0 ↔ j = i) →
      (Finset.univ.filter fun j : Fin v => 1 ≤ f j ∧ f j ≤ r).card = r →
      (Finset.univ.filter fun j : Fin v => r < f j).card = v - 1 - r := by
    intro f hf0 hrcard
    have hdisj : Disjoint ({i} : Finset (Fin v))
        (Finset.univ.filter fun j : Fin v => 1 ≤ f j ∧ f j ≤ r) := by
      rw [Finset.disjoint_singleton_left, Finset.mem_filter]
      intro h; have := (hf0 i).2 rfl; omega
    have hle_eq : (Finset.univ.filter fun j : Fin v => f j ≤ r) =
        {i} ∪ (Finset.univ.filter fun j : Fin v => 1 ≤ f j ∧ f j ≤ r) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton]
      constructor
      · intro hle
        by_cases h0 : f j = 0
        · exact Or.inl ((hf0 j).1 h0)
        · exact Or.inr ⟨by omega, hle⟩
      · rintro (rfl | ⟨_, hle⟩)
        · rw [(hf0 j).2 rfl]; exact Nat.zero_le r
        · exact hle
    have hpart : (Finset.univ.filter fun j : Fin v => f j ≤ r).card +
        (Finset.univ.filter fun j : Fin v => r < f j).card = v := by
      have hdisj2 : Disjoint (Finset.univ.filter fun j : Fin v => f j ≤ r)
          (Finset.univ.filter fun j : Fin v => r < f j) := by
        rw [Finset.disjoint_left]; intro j h1 h2
        have := (Finset.mem_filter.1 h1).2; have := (Finset.mem_filter.1 h2).2; omega
      have hunion : (Finset.univ.filter fun j : Fin v => f j ≤ r) ∪
          (Finset.univ.filter fun j : Fin v => r < f j) = Finset.univ := by
        ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
      rw [← Finset.card_union_of_disjoint hdisj2, hunion, Finset.card_univ, Fintype.card_fin]
    rw [hle_eq, Finset.card_union_of_disjoint hdisj, Finset.card_singleton, hrcard] at hpart
    omega
  have h0_bwd : ∀ j : Fin v, (i.1 + v - j.1) % v = 0 ↔ j = i := fun j => by
    constructor
    · intro h0
      apply Fin.ext
      by_cases hji : j.1 ≤ i.1
      · rw [show i.1 + v - j.1 = (i.1 - j.1) + v by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h0; omega
      · rw [Nat.mod_eq_of_lt (by omega : i.1 + v - j.1 < v)] at h0; omega
    · rintro rfl; rw [show j.1 + v - j.1 = v by omega, Nat.mod_self]
  have h0_fwd : ∀ j : Fin v, (j.1 + v - i.1) % v = 0 ↔ j = i := fun j => by
    constructor
    · intro h0
      apply Fin.ext
      by_cases hij : i.1 ≤ j.1
      · rw [show j.1 + v - i.1 = (j.1 - i.1) + v by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at h0; omega
      · rw [Nat.mod_eq_of_lt (by omega : j.1 + v - i.1 < v)] at h0; omega
    · rintro rfl; rw [show j.1 + v - j.1 = v by omega, Nat.mod_self]
  exact ⟨hfwd, hbwd, hcomp _ h0_bwd hbwd, hcomp _ h0_fwd hfwd⟩

/-- Block-constant vector on `PPVert v m h` taking values `c₀` on `X`, `c₁` on `Y`, `c₂` on `Z`. -/
private def ppMkVec (v m h : ℕ) (c₀ c₁ c₂ : ℝ) : PPVert v m h → ℝ
  | Sum.inl _ => c₀
  | Sum.inr (Sum.inl _) => c₁
  | Sum.inr (Sum.inr _) => c₂

/-- Exact out-mass and in-mass formulas for block-constant vectors on `privatePeripheryDigraph`. -/
private lemma pp_outMass_inMass (v r m h : ℕ) (hv : 3 * r + 1 ≤ v) (c₀ c₁ c₂ : ℝ) :
    let D := privatePeripheryDigraph v r m h
    ((∀ i : Fin v, outMass D (ppMkVec v m h c₀ c₁ c₂) (Sum.inl i) = (r : ℝ) * c₀ + (m : ℝ) * c₁) ∧
     (∀ i : Fin v, ∀ a : Fin m, outMass D (ppMkVec v m h c₀ c₁ c₂) (Sum.inr (Sum.inl (i, a))) =
        ((v - 1 - r : ℕ) : ℝ) * c₀ + (h : ℝ) * c₂) ∧
     (∀ i : Fin v, ∀ a : Fin m, ∀ b : Fin h, outMass D (ppMkVec v m h c₀ c₁ c₂) (Sum.inr (Sum.inr (i, a, b))) =
        ((v - 1 : ℕ) : ℝ) * c₀)) ∧
    ((∀ i : Fin v, inMass D (ppMkVec v m h c₀ c₁ c₂) (Sum.inl i) =
        (r : ℝ) * c₀ + ((v - 1 - r : ℕ) : ℝ) * (m : ℝ) * c₁ + ((v - 1 : ℕ) : ℝ) * (m : ℝ) * (h : ℝ) * c₂) ∧
     (∀ i : Fin v, ∀ a : Fin m, inMass D (ppMkVec v m h c₀ c₁ c₂) (Sum.inr (Sum.inl (i, a))) = c₀) ∧
     (∀ i : Fin v, ∀ a : Fin m, ∀ b : Fin h, inMass D (ppMkVec v m h c₀ c₁ c₂) (Sum.inr (Sum.inr (i, a, b))) = c₁)) := by
  dsimp only
  let D := privatePeripheryDigraph v r m h
  refine ⟨⟨fun i => ?_, fun i a => ?_, fun i a b => ?_⟩, ⟨fun i => ?_, fun i a => ?_, fun i a b => ?_⟩⟩
  · unfold outMass mass
    have hf : outNbhd D (Sum.inl i) = Finset.univ.filter (fun u => D.adj (Sum.inl i) u) := by
      ext u; simp [mem_outNbhd]
    rw [hf, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∑ j : Fin v, (if D.adj (Sum.inl i) (Sum.inl j) then ppMkVec v m h c₀ c₁ c₂ (Sum.inl j) else 0) =
        (r : ℝ) * c₀ := by
      rw [← Finset.sum_filter]; simp only [ppMkVec, Finset.sum_const, nsmul_eq_mul]
      have hset : (Finset.univ.filter fun j : Fin v => D.adj (Sum.inl i) (Sum.inl j)) =
          (Finset.univ.filter fun j : Fin v => 1 ≤ (j.1 + v - i.1) % v ∧ (j.1 + v - i.1) % v ≤ r) := by
        ext j; simp [D, privatePeripheryDigraph]
      rw [hset]; congr 1; exact_mod_cast (pp_circulant_card v r hv i).1
    have h2 : ∑ y : Fin v × Fin m,
        (if D.adj (Sum.inl i) (Sum.inr (Sum.inl y)) then ppMkVec v m h c₀ c₁ c₂ (Sum.inr (Sum.inl y)) else 0) =
        (m : ℝ) * c₁ := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ j : Fin v,
          ∑ _a : Fin m, (if i = j then c₁ else 0) = if i = j then (m : ℝ) * c₁ else 0 := fun j => by
        split_ifs <;> simp
      simp only [D, privatePeripheryDigraph, ppMkVec, hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have h3 : ∑ z : Fin v × Fin m × Fin h,
        (if D.adj (Sum.inl i) (Sum.inr (Sum.inr z)) then ppMkVec v m h c₀ c₁ c₂ (Sum.inr (Sum.inr z)) else 0) = 0 := by
      simp [D, privatePeripheryDigraph]
    rw [h1, h2, h3, add_zero]
  · unfold outMass mass
    have hf : outNbhd D (Sum.inr (Sum.inl (i, a))) =
        Finset.univ.filter (fun u => D.adj (Sum.inr (Sum.inl (i, a))) u) := by
      ext u; simp [mem_outNbhd]
    rw [hf, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∑ j : Fin v, (if D.adj (Sum.inr (Sum.inl (i, a))) (Sum.inl j) then ppMkVec v m h c₀ c₁ c₂ (Sum.inl j) else 0) =
        ((v - 1 - r : ℕ) : ℝ) * c₀ := by
      rw [← Finset.sum_filter]; simp only [ppMkVec, Finset.sum_const, nsmul_eq_mul]
      have hset : (Finset.univ.filter fun j : Fin v => D.adj (Sum.inr (Sum.inl (i, a))) (Sum.inl j)) =
          (Finset.univ.filter fun j : Fin v => r < (i.1 + v - j.1) % v) := by
        ext j; simp [D, privatePeripheryDigraph]
      rw [hset]; congr 1; exact_mod_cast (pp_circulant_card v r hv i).2.2.1
    have h2 : ∑ y : Fin v × Fin m,
        (if D.adj (Sum.inr (Sum.inl (i, a))) (Sum.inr (Sum.inl y)) then ppMkVec v m h c₀ c₁ c₂ (Sum.inr (Sum.inl y)) else 0) = 0 := by
      simp [D, privatePeripheryDigraph]
    have h3 : ∑ z : Fin v × Fin m × Fin h,
        (if D.adj (Sum.inr (Sum.inl (i, a))) (Sum.inr (Sum.inr z)) then ppMkVec v m h c₀ c₁ c₂ (Sum.inr (Sum.inr z)) else 0) =
        (h : ℝ) * c₂ := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hinner : ∀ j : Fin v, ∀ a' : Fin m,
          ∑ _b : Fin h, (if i = j ∧ a = a' then c₂ else 0) =
            if i = j ∧ a = a' then (h : ℝ) * c₂ else 0 := fun j a' => by
        split_ifs <;> simp
      simp only [D, privatePeripheryDigraph, ppMkVec, hinner]
      have hmid : ∀ j : Fin v, ∑ a' : Fin m, (if i = j ∧ a = a' then (h : ℝ) * c₂ else 0) =
          if i = j then (h : ℝ) * c₂ else 0 := fun j => by
        by_cases hij : i = j <;> simp [hij]
      simp only [hmid, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [h1, h2, h3, zero_add]
  · unfold outMass mass
    have hf : outNbhd D (Sum.inr (Sum.inr (i, a, b))) =
        Finset.univ.filter (fun u => D.adj (Sum.inr (Sum.inr (i, a, b))) u) := by
      ext u; simp [mem_outNbhd]
    rw [hf, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∑ j : Fin v, (if D.adj (Sum.inr (Sum.inr (i, a, b))) (Sum.inl j) then ppMkVec v m h c₀ c₁ c₂ (Sum.inl j) else 0) =
        ((v - 1 : ℕ) : ℝ) * c₀ := by
      rw [← Finset.sum_filter]; simp only [ppMkVec, Finset.sum_const, nsmul_eq_mul]
      have hset : (Finset.univ.filter fun j : Fin v => D.adj (Sum.inr (Sum.inr (i, a, b))) (Sum.inl j)) =
          Finset.univ.erase i := by
        ext j; simp [D, privatePeripheryDigraph]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have h2 : ∑ y : Fin v × Fin m,
        (if D.adj (Sum.inr (Sum.inr (i, a, b))) (Sum.inr (Sum.inl y)) then ppMkVec v m h c₀ c₁ c₂ (Sum.inr (Sum.inl y)) else 0) = 0 := by
      simp [D, privatePeripheryDigraph]
    have h3 : ∑ z : Fin v × Fin m × Fin h,
        (if D.adj (Sum.inr (Sum.inr (i, a, b))) (Sum.inr (Sum.inr z)) then ppMkVec v m h c₀ c₁ c₂ (Sum.inr (Sum.inr z)) else 0) = 0 := by
      simp [D, privatePeripheryDigraph]
    rw [h1, h2, h3, add_zero, add_zero]
  · unfold inMass mass
    have hf : inNbhd D (Sum.inl i) = Finset.univ.filter (fun u => D.adj u (Sum.inl i)) := by
      ext u; simp [mem_inNbhd]
    rw [hf, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : ∑ j : Fin v, (if D.adj (Sum.inl j) (Sum.inl i) then ppMkVec v m h c₀ c₁ c₂ (Sum.inl j) else 0) =
        (r : ℝ) * c₀ := by
      rw [← Finset.sum_filter]; simp only [ppMkVec, Finset.sum_const, nsmul_eq_mul]
      have hset : (Finset.univ.filter fun j : Fin v => D.adj (Sum.inl j) (Sum.inl i)) =
          (Finset.univ.filter fun j : Fin v => 1 ≤ (i.1 + v - j.1) % v ∧ (i.1 + v - j.1) % v ≤ r) := by
        ext j; simp [D, privatePeripheryDigraph]
      rw [hset]; congr 1; exact_mod_cast (pp_circulant_card v r hv i).2.1
    have h2 : ∑ y : Fin v × Fin m,
        (if D.adj (Sum.inr (Sum.inl y)) (Sum.inl i) then ppMkVec v m h c₀ c₁ c₂ (Sum.inr (Sum.inl y)) else 0) =
        ((v - 1 - r : ℕ) : ℝ) * (m : ℝ) * c₁ := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ j : Fin v,
          ∑ _a : Fin m, (if r < (j.1 + v - i.1) % v then c₁ else 0) =
            if r < (j.1 + v - i.1) % v then (m : ℝ) * c₁ else 0 := fun j => by
        split_ifs <;> simp
      simp only [D, privatePeripheryDigraph, ppMkVec, hinner]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hset : (Finset.univ.filter fun j : Fin v => r < (j.1 + v - i.1) % v).card = v - 1 - r :=
        (pp_circulant_card v r hv i).2.2.2
      rw [hset]; ring
    have h3 : ∑ z : Fin v × Fin m × Fin h,
        (if D.adj (Sum.inr (Sum.inr z)) (Sum.inl i) then ppMkVec v m h c₀ c₁ c₂ (Sum.inr (Sum.inr z)) else 0) =
        ((v - 1 : ℕ) : ℝ) * (m : ℝ) * (h : ℝ) * c₂ := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hinner : ∀ j : Fin v,
          ∑ _a : Fin m, ∑ _b : Fin h, (if i ≠ j then c₂ else 0) =
            if i ≠ j then (m : ℝ) * (h : ℝ) * c₂ else 0 := fun j => by
        split_ifs <;> simp [mul_assoc]
      simp only [D, privatePeripheryDigraph, ppMkVec, hinner]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hset : (Finset.univ.filter fun j : Fin v => i ≠ j) = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [hset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
      ring
    rw [h1, h2, h3, add_assoc]
  · unfold inMass mass
    have hf : inNbhd D (Sum.inr (Sum.inl (i, a))) =
        Finset.univ.filter (fun u => D.adj u (Sum.inr (Sum.inl (i, a)))) := by
      ext u; simp [mem_inNbhd]
    rw [hf, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp [D, privatePeripheryDigraph, ppMkVec]
  · unfold inMass mass
    have hf : inNbhd D (Sum.inr (Sum.inr (i, a, b))) =
        Finset.univ.filter (fun u => D.adj u (Sum.inr (Sum.inr (i, a, b)))) := by
      ext u; simp [mem_inNbhd]
    rw [hf, Finset.sum_filter, Fintype.sum_sum_type, Fintype.sum_sum_type]
    rw [Fintype.sum_prod_type]
    have hmid : ∀ j : Fin v, ∑ a' : Fin m, (if j = i ∧ a' = a then c₁ else 0) =
        if j = i then c₁ else 0 := fun j => by
      by_cases hji : j = i <;> simp [hji]
    simp [D, privatePeripheryDigraph, ppMkVec, hmid]

/-- Pure-real 12-line analytic core of Theorem B.3: `Group₁ > 0` and `Group₂ > 0` imply `C < 1`. -/
private lemma pp_analytic_C_lt_one {v r m h w₁ w₂ : ℝ}
    (hr_ge1 : 1 ≤ r) (hm_ge1 : 1 ≤ m) (hh_ge1 : 1 ≤ h) (hv_ge3r1 : 3 * r + 1 ≤ v)
    (hw₁_gt : 5 / 9 < w₁) (hw₂_pos : 0 < w₂) :
    (((1 + 3 * r) / v) + (1 / (v * m)) * w₁ ^ 2 + (1 / (v * m * h)) * w₂ ^ 2 +
      (3 * (v - r) / v) * w₁ + (3 / (v * m)) * w₁ * w₂ + (3 * (v - 1) / v) * w₂) /
      (1 + w₁ + w₂) ^ 2 < 1 := by
  have hv_ge4 : 4 ≤ v := by linarith
  have hv_pos : 0 < v := by linarith
  have hm_pos : 0 < m := by linarith
  have hh_pos : 0 < h := by linarith
  have hw₁_pos : 0 < w₁ := by linarith
  let W : ℝ := 1 + w₁ + w₂
  have hW_pos : 0 < W := by dsimp only [W]; linarith
  let a₂ : ℝ := 1 - 1 / (v * m * h)
  let Group₁ : ℝ := w₂ * (a₂ * w₂ + (2 - 3 / (v * m)) * w₁ + (2 - 3 * (v - 1) / v))
  let Group₂ : ℝ := (1 - (1 + 3 * r) / v) + (1 - 1 / (v * m)) * w₁ ^ 2 + (2 - 3 * (v - r) / v) * w₁
  have hvm_ge : v ≤ v * m := by simpa using mul_le_mul_of_nonneg_left hm_ge1 (le_of_lt hv_pos)
  have hvmh_ge : v ≤ v * m * h := by
    have := mul_le_mul_of_nonneg_left hh_ge1 (le_of_lt (mul_pos hv_pos hm_pos)); linarith
  have hG₁_pos : 0 < Group₁ := by
    have ha₂_nn : 0 ≤ a₂ := by
      dsimp only [a₂]; rw [sub_nonneg, div_le_one (mul_pos (mul_pos hv_pos hm_pos) hh_pos)]; linarith
    have hvm : 2 - 3 / v ≤ 2 - 3 / (v * m) := by
      have : 3 / (v * m) ≤ 3 / v := by rw [div_le_div_iff₀ (mul_pos hv_pos hm_pos) hv_pos]; linarith
      linarith
    have hcoeff_pos : 0 < 2 - 3 / v := by rw [sub_pos, div_lt_iff₀ hv_pos]; linarith
    have h1 : (2 - 3 / v) * (5 / 9 : ℝ) ≤ (2 - 3 / (v * m)) * w₁ := by
      have ha := mul_le_mul_of_nonneg_right hvm (le_of_lt hw₁_pos)
      have hb := mul_le_mul_of_nonneg_left (le_of_lt hw₁_gt) (le_of_lt hcoeff_pos)
      linarith
    have h2 : (2 - 3 / v) * (5 / 9 : ℝ) + (2 - 3 * (v - 1) / v) = 1 / 9 + 4 / (3 * v) := by
      field_simp [ne_of_gt hv_pos]; ring
    have ha₂w₂ : 0 ≤ a₂ * w₂ := mul_nonneg ha₂_nn (le_of_lt hw₂_pos)
    have hpos_br : 0 < a₂ * w₂ + (2 - 3 / (v * m)) * w₁ + (2 - 3 * (v - 1) / v) := by
      linarith [div_pos (by norm_num : (0 : ℝ) < 4) (show 0 < 3 * v by linarith)]
    exact mul_pos hw₂_pos hpos_br
  have hG₂_pos : 0 < Group₂ := by
    let dv : ℝ := v - 3 * r - 1
    have hdv_nn : 0 ≤ dv := by dsimp only [dv]; linarith
    have h1 : 1 - 1 / v ≤ 1 - 1 / (v * m) := by
      have : 1 / (v * m) ≤ 1 / v := by rw [div_le_div_iff₀ (mul_pos hv_pos hm_pos) hv_pos]; linarith
      linarith
    have h2 : v * ((1 - (1 + 3 * r) / v) + (1 - 1 / v) * w₁ ^ 2 + (2 - 3 * (v - r) / v) * w₁) =
        dv + (v - 1) * w₁ ^ 2 - (dv + 1) * w₁ := by
      dsimp only [dv]; field_simp [ne_of_gt hv_pos]; ring
    have h3 : (1 - (1 + 3 * r) / v) + (1 - 1 / v) * w₁ ^ 2 + (2 - 3 * (v - r) / v) * w₁ ≤ Group₂ := by
      have := mul_le_mul_of_nonneg_right h1 (sq_nonneg w₁); dsimp only [Group₂]; linarith
    have hvG₂ : dv + (v - 1) * w₁ ^ 2 - (dv + 1) * w₁ ≤ v * Group₂ := by
      have := mul_le_mul_of_nonneg_left h3 (le_of_lt hv_pos); linarith
    have hpos_num : 0 < dv + (v - 1) * w₁ ^ 2 - (dv + 1) * w₁ := by
      by_cases hw1_le : w₁ ≤ 1
      · have hrew : dv + (v - 1) * w₁ ^ 2 - (dv + 1) * w₁ = dv * (1 - w₁) + w₁ * ((v - 1) * w₁ - 1) := by ring
        have hdv1 : 0 ≤ dv * (1 - w₁) := mul_nonneg hdv_nn (by linarith)
        have hv1w : 1 < (v - 1) * w₁ := by
          have := mul_lt_mul' (show (3 : ℝ) ≤ v - 1 by linarith) hw₁_gt (by norm_num) (by linarith)
          linarith
        have h2' : 0 < w₁ * ((v - 1) * w₁ - 1) := mul_pos hw₁_pos (by linarith)
        rw [hrew]; linarith
      · push Not at hw1_le
        have hv_ge_dv3 : dv + 3 ≤ v - 1 := by dsimp only [dv]; linarith
        have h1' : dv + (dv + 3) * w₁ ^ 2 - (dv + 1) * w₁ ≤ dv + (v - 1) * w₁ ^ 2 - (dv + 1) * w₁ := by
          have := mul_le_mul_of_nonneg_right hv_ge_dv3 (sq_nonneg w₁); linarith
        have h2' : dv + (dv + 3) * w₁ ^ 2 - (dv + 1) * w₁ = dv * (w₁ ^ 2 - w₁ + 1) + w₁ * (3 * w₁ - 1) := by ring
        have hsq : 0 < w₁ ^ 2 - w₁ + 1 := by
          have : w₁ ^ 2 - w₁ + 1 = (w₁ - 1) ^ 2 + w₁ := by ring
          linarith [sq_nonneg (w₁ - 1)]
        have hdv_t : 0 ≤ dv * (w₁ ^ 2 - w₁ + 1) := mul_nonneg hdv_nn (le_of_lt hsq)
        have hw_t : 0 < w₁ * (3 * w₁ - 1) := mul_pos hw₁_pos (by linarith)
        linarith
    exact pos_of_mul_pos_right (by linarith : 0 < v * Group₂) (le_of_lt hv_pos)
  have hsplit : W ^ 2 - (((1 + 3 * r) / v) + (1 / (v * m)) * w₁ ^ 2 + (1 / (v * m * h)) * w₂ ^ 2 +
      (3 * (v - r) / v) * w₁ + (3 / (v * m)) * w₁ * w₂ + (3 * (v - 1) / v) * w₂) = Group₁ + Group₂ := by
    dsimp only [W, Group₁, Group₂, a₂]
    field_simp [ne_of_gt hv_pos, ne_of_gt hm_pos, ne_of_gt hh_pos]
    ring
  rw [div_lt_one (sq_pos_of_pos hW_pos)]
  dsimp only [W] at hsplit
  linarith

/-- Helper: unique block-constant stationary law and exact `stationaryQuad` formula on `D(v, r, m, h)`. -/
private lemma pp_stationary_and_quad
    (v r m h : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m) (hh : 1 ≤ h) (hv : 3 * r + 1 ≤ v)
    {x π : PPVert v m h → ℝ} (hx : ∀ u, 0 < x u)
    (hload : loadMatrix (privatePeripheryDigraph v r m h) 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ u, 0 < π u) (hπ_sum : ∑ u, π u = 1)
    (hPπ : (weightBiasedMarkov (privatePeripheryDigraph v r m h) x)ᵀ *ᵥ π = π)
    {x₀ x₁ x₂ w₁ w₂ W mX mY mZ : ℝ}
    (hx_eq : x = ppMkVec v m h x₀ x₁ x₂)
    (hl_X : (1 + 3 * (r : ℝ)) * x₀ + 3 * (m : ℝ) * x₁ = 1)
    (hl_Y : x₁ + 3 * ((v : ℝ) - 1 - (r : ℝ)) * x₀ + 3 * (h : ℝ) * x₂ = 1)
    (hl_Z : x₂ + 3 * ((v : ℝ) - 1) * x₀ = 1)
    (hw₁_pos : 0 < w₁) (hw₂_pos : 0 < w₂) (hW_eq : W = 1 + w₁ + w₂)
    (hw₁_mul : (1 - x₁) * w₁ = 3 * (m : ℝ) * x₁)
    (hw₂_mul : (1 - x₂) * w₂ = 3 * (h : ℝ) * x₂ * w₁)
    (hmX : mX = 1 / ((v : ℝ) * W))
    (hmY : mY = w₁ / ((v : ℝ) * (m : ℝ) * W))
    (hmZ : mZ = w₂ / ((v : ℝ) * (m : ℝ) * (h : ℝ) * W)) :
    stationaryQuad (privatePeripheryDigraph v r m h) 3
      (dualProb π (outMass (privatePeripheryDigraph v r m h) x)) =
      (((1 + 3 * (r : ℝ)) / (v : ℝ)) + (1 / ((v : ℝ) * (m : ℝ))) * w₁ ^ 2 +
        (1 / ((v : ℝ) * (m : ℝ) * (h : ℝ))) * w₂ ^ 2 +
        (3 * ((v : ℝ) - (r : ℝ)) / (v : ℝ)) * w₁ +
        (3 / ((v : ℝ) * (m : ℝ))) * w₁ * w₂ +
        (3 * ((v : ℝ) - 1) / (v : ℝ)) * w₂) / (1 + w₁ + w₂) ^ 2 := by
  let D := privatePeripheryDigraph v r m h
  let P := weightBiasedMarkov D x
  have hSC : D.IsStronglyConnected := privatePeripheryDigraph_strong v r m h hr hv
  have hcard : 2 ≤ Fintype.card (PPVert v m h) := by
    simp only [PPVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have : 4 ≤ v := by omega
    omega
  have : Nonempty (PPVert v m h) := Fintype.card_pos_iff.mp (by omega)
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hW_pos : 0 < W := by linarith only [hW_eq, hw₁_pos, hw₂_pos]
  have hv1_cast : ((v - 1 : ℕ) : ℝ) = (v : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hvl_cast : ((v - 1 - r : ℕ) : ℝ) = (v : ℝ) - 1 - (r : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  have hmY_eq : (m : ℝ) * mY = w₁ * mX := by
    rw [hmX, hmY]; field_simp [ne_of_gt hv_pos, ne_of_gt hm_pos, ne_of_gt hW_pos]
  have hmZ_eq : (m : ℝ) * (h : ℝ) * mZ = w₂ * mX := by
    rw [hmX, hmZ]; field_simp [ne_of_gt hv_pos, ne_of_gt hm_pos, ne_of_gt hh_pos, ne_of_gt hW_pos]
  let mbar : PPVert v m h → ℝ := ppMkVec v m h mX mY mZ
  have hmbar_pos : ∀ u, 0 < mbar u := fun u => by
    rcases u with _ | (_ | _) <;> dsimp only [mbar, ppMkVec]
    · rw [hmX]; exact div_pos zero_lt_one (mul_pos hv_pos hW_pos)
    · rw [hmY]; exact div_pos hw₁_pos (mul_pos (mul_pos hv_pos hm_pos) hW_pos)
    · rw [hmZ]; exact div_pos hw₂_pos (mul_pos (mul_pos (mul_pos hv_pos hm_pos) hh_pos) hW_pos)
  have hs_pos : ∀ u, 0 < outMass D x u := fun u => Finset.sum_pos (fun w _ => hx w) (hO u)
  have hs_val : ∀ u, outMass D x u = (1 - x u) / 3 := fun u => by
    have h := congrFun hload u; rw [loadMatrix_mulVec] at h; linarith only [h]
  let Zs : ℝ := ∑ u, mbar u * outMass D x u
  have hZs_pos : 0 < Zs := Finset.sum_pos (fun u _ => mul_pos (hmbar_pos u) (hs_pos u)) Finset.univ_nonempty
  let πbar : PPVert v m h → ℝ := fun u => mbar u * outMass D x u / Zs
  have hπbar_pos : ∀ u, 0 < πbar u := fun u => div_pos (mul_pos (hmbar_pos u) (hs_pos u)) hZs_pos
  have hπbar_sum : ∑ u, πbar u = 1 := by
    dsimp only [πbar]; rw [← Finset.sum_div]; exact div_self (ne_of_gt hZs_pos)
  have hPπbar : Pᵀ *ᵥ πbar = πbar := by
    ext u
    have hbal_term : (Pᵀ *ᵥ πbar) u = x u * inMass D (fun w => mbar w / Zs) u := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, P, weightBiasedMarkov, Matrix.of_apply]
      have hf : inNbhd D u = Finset.univ.filter (fun w => D.adj w u) := by
        ext w; simp [mem_inNbhd]
      unfold inMass mass
      rw [hf, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      split_ifs
      · dsimp only [πbar]; field_simp [ne_of_gt (hs_pos w), ne_of_gt hZs_pos]
      · simp
    rw [hbal_term]
    have hin_div : inMass D (fun w => mbar w / Zs) u = inMass D mbar u / Zs := by
      unfold inMass mass; rw [Finset.sum_div]
    rw [hin_div]
    dsimp only [πbar]
    suffices hcore : x u * inMass D mbar u = mbar u * outMass D x u by
      rw [← mul_div_assoc, hcore]
    rw [hs_val u, hx_eq]
    have hm_in := (pp_outMass_inMass v r m h hv mX mY mZ).2
    rcases u with i | (⟨i, a⟩ | ⟨i, a, b⟩)
    · rw [hm_in.1 i, hvl_cast, hv1_cast]
      dsimp only [mbar, ppMkVec]
      have h1x₂ : 3 * ((v : ℝ) - 1) * x₀ = 1 - x₂ := by linarith only [hl_Z]
      have hnum : 3 * x₀ * ((r : ℝ) + ((v : ℝ) - 1 - (r : ℝ)) * w₁ + ((v : ℝ) - 1) * w₂) = 1 - x₀ := by
        calc 3 * x₀ * ((r : ℝ) + ((v : ℝ) - 1 - (r : ℝ)) * w₁ + ((v : ℝ) - 1) * w₂)
            = 3 * (r : ℝ) * x₀ + (3 * ((v : ℝ) - 1 - (r : ℝ)) * x₀) * w₁ +
                (3 * ((v : ℝ) - 1) * x₀) * w₂ := by ring
          _ = 3 * (r : ℝ) * x₀ + (3 * ((v : ℝ) - 1 - (r : ℝ)) * x₀) * w₁ + (1 - x₂) * w₂ := by rw [h1x₂]
          _ = 3 * (r : ℝ) * x₀ + (3 * ((v : ℝ) - 1 - (r : ℝ)) * x₀ + 3 * (h : ℝ) * x₂) * w₁ := by
                rw [hw₂_mul]; ring
          _ = 3 * (r : ℝ) * x₀ + (1 - x₁) * w₁ := by
                rw [show 3 * ((v : ℝ) - 1 - (r : ℝ)) * x₀ + 3 * (h : ℝ) * x₂ = 1 - x₁ by linarith only [hl_Y]]
          _ = 3 * (r : ℝ) * x₀ + 3 * (m : ℝ) * x₁ := by rw [hw₁_mul]
          _ = 1 - x₀ := by linarith only [hl_X]
      calc x₀ * ((r : ℝ) * mX + ((v : ℝ) - 1 - (r : ℝ)) * (m : ℝ) * mY + ((v : ℝ) - 1) * (m : ℝ) * (h : ℝ) * mZ)
          = x₀ * ((r : ℝ) * mX + ((v : ℝ) - 1 - (r : ℝ)) * ((m : ℝ) * mY) +
              ((v : ℝ) - 1) * ((m : ℝ) * (h : ℝ) * mZ)) := by ring
        _ = x₀ * ((r : ℝ) * mX + ((v : ℝ) - 1 - (r : ℝ)) * (w₁ * mX) + ((v : ℝ) - 1) * (w₂ * mX)) := by
              rw [hmY_eq, hmZ_eq]
        _ = (3 * x₀ * ((r : ℝ) + ((v : ℝ) - 1 - (r : ℝ)) * w₁ + ((v : ℝ) - 1) * w₂)) * (mX / 3) := by ring
        _ = (1 - x₀) * (mX / 3) := by rw [hnum]
        _ = mX * ((1 - x₀) / 3) := by ring
    · rw [hm_in.2.1 i a]
      dsimp only [mbar, ppMkVec]
      have hmul : 3 * (m : ℝ) * (x₁ * mX) = 3 * (m : ℝ) * (mY * ((1 - x₁) / 3)) := by
        calc 3 * (m : ℝ) * (x₁ * mX) = (3 * (m : ℝ) * x₁) * mX := by ring
          _ = ((1 - x₁) * w₁) * mX := by rw [← hw₁_mul]
          _ = (1 - x₁) * (w₁ * mX) := by ring
          _ = (1 - x₁) * ((m : ℝ) * mY) := by rw [← hmY_eq]
          _ = 3 * (m : ℝ) * (mY * ((1 - x₁) / 3)) := by ring
      exact mul_left_cancel₀ (show (3 : ℝ) * (m : ℝ) ≠ 0 by linarith only [hm_pos]) hmul
    · rw [hm_in.2.2 i a b]
      dsimp only [mbar, ppMkVec]
      have hmul : 3 * (m : ℝ) * (h : ℝ) * (x₂ * mY) = 3 * (m : ℝ) * (h : ℝ) * (mZ * ((1 - x₂) / 3)) := by
        calc 3 * (m : ℝ) * (h : ℝ) * (x₂ * mY) = (3 * (h : ℝ) * x₂) * ((m : ℝ) * mY) := by ring
          _ = (3 * (h : ℝ) * x₂) * (w₁ * mX) := by rw [hmY_eq]
          _ = (3 * (h : ℝ) * x₂ * w₁) * mX := by ring
          _ = ((1 - x₂) * w₂) * mX := by rw [← hw₂_mul]
          _ = (1 - x₂) * (w₂ * mX) := by ring
          _ = (1 - x₂) * ((m : ℝ) * (h : ℝ) * mZ) := by rw [← hmZ_eq]
          _ = 3 * (m : ℝ) * (h : ℝ) * (mZ * ((1 - x₂) / 3)) := by ring
      exact mul_left_cancel₀ (mul_ne_zero (by linarith only [hm_pos]) (ne_of_gt hh_pos)) hmul
  have hπ_eq : π = πbar :=
    weightBiased_stationary_unique hcard hSC hx hπbar_pos hπbar_sum hPπbar
      (fun u => le_of_lt (hπ_pos u)) hπ_sum hPπ
  have hmbar_sum : ∑ u, mbar u = 1 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [mbar, ppMkVec, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_prod, nsmul_eq_mul, Nat.cast_mul]
    rw [hmX, hmY, hmZ]
    have h1 : (v : ℝ) * (1 / ((v : ℝ) * W)) +
        ((v : ℝ) * (m : ℝ) * (w₁ / ((v : ℝ) * (m : ℝ) * W)) +
        (v : ℝ) * ((m : ℝ) * (h : ℝ)) * (w₂ / ((v : ℝ) * (m : ℝ) * (h : ℝ) * W))) =
        (1 + w₁ + w₂) / W := by
      field_simp [ne_of_gt hv_pos, ne_of_gt hm_pos, ne_of_gt hh_pos, ne_of_gt hW_pos]; ring
    rw [h1, ← hW_eq, div_self (ne_of_gt hW_pos)]
  have hm_eq : dualProb π (outMass D x) = mbar := by
    have hΛ : dualLambda πbar (outMass D x) = 1 / Zs := by
      unfold dualLambda dualMeasure
      have hterm : ∀ u, πbar u / outMass D x u = mbar u / Zs := fun u => by
        dsimp only [πbar]; field_simp [ne_of_gt (hs_pos u), ne_of_gt hZs_pos]
      simp_rw [hterm, ← Finset.sum_div, hmbar_sum]
    ext u
    rw [hπ_eq]
    unfold dualProb dualMeasure
    rw [hΛ]
    dsimp only [πbar]
    field_simp [ne_of_gt (hs_pos u), ne_of_gt hZs_pos]
  rw [hm_eq]
  have hquad_mulVec : stationaryQuad D 3 mbar = ∑ u, mbar u * (loadMatrix D 3 *ᵥ mbar) u := by
    unfold stationaryQuad
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hquad_mulVec, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hm_out := (pp_outMass_inMass v r m h hv mX mY mZ).1
  have hX_s : ∑ i : Fin v, mbar (Sum.inl i) * (loadMatrix D 3 *ᵥ mbar) (Sum.inl i) =
      ((1 + 3 * (r : ℝ)) / (v : ℝ) + 3 * w₁ / (v : ℝ)) / W ^ 2 := by
    have ht : ∀ i : Fin v, mbar (Sum.inl i) * (loadMatrix D 3 *ᵥ mbar) (Sum.inl i) =
        mX * (mX + 3 * ((r : ℝ) * mX + (m : ℝ) * mY)) := fun i => by
      rw [loadMatrix_mulVec, hm_out.1 i]; rfl
    rw [Finset.sum_congr rfl fun i _ => ht i, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, hmX, hmY]
    field_simp [ne_of_gt hv_pos, ne_of_gt hm_pos, ne_of_gt hW_pos]; ring
  have hY_s : ∑ y : Fin v × Fin m,
      mbar (Sum.inr (Sum.inl y)) * (loadMatrix D 3 *ᵥ mbar) (Sum.inr (Sum.inl y)) =
      (w₁ ^ 2 / ((v : ℝ) * (m : ℝ)) + 3 * ((v : ℝ) - 1 - (r : ℝ)) * w₁ / (v : ℝ) +
        3 * w₁ * w₂ / ((v : ℝ) * (m : ℝ))) / W ^ 2 := by
    have ht : ∀ y : Fin v × Fin m,
        mbar (Sum.inr (Sum.inl y)) * (loadMatrix D 3 *ᵥ mbar) (Sum.inr (Sum.inl y)) =
        mY * (mY + 3 * (((v : ℝ) - 1 - (r : ℝ)) * mX + (h : ℝ) * mZ)) := fun ⟨i, a⟩ => by
      rw [loadMatrix_mulVec, hm_out.2.1 i a, hvl_cast]; rfl
    rw [Finset.sum_congr rfl fun y _ => ht y, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, hmX, hmY, hmZ]
    field_simp [ne_of_gt hv_pos, ne_of_gt hm_pos, ne_of_gt hh_pos, ne_of_gt hW_pos]; ring
  have hZ_s : ∑ z : Fin v × Fin m × Fin h,
      mbar (Sum.inr (Sum.inr z)) * (loadMatrix D 3 *ᵥ mbar) (Sum.inr (Sum.inr z)) =
      (w₂ ^ 2 / ((v : ℝ) * (m : ℝ) * (h : ℝ)) + 3 * ((v : ℝ) - 1) * w₂ / (v : ℝ)) / W ^ 2 := by
    have ht : ∀ z : Fin v × Fin m × Fin h,
        mbar (Sum.inr (Sum.inr z)) * (loadMatrix D 3 *ᵥ mbar) (Sum.inr (Sum.inr z)) =
        mZ * (mZ + 3 * (((v : ℝ) - 1) * mX)) := fun ⟨i, a, b⟩ => by
      rw [loadMatrix_mulVec, hm_out.2.2 i a b, hv1_cast]; rfl
    rw [Finset.sum_congr rfl fun z _ => ht z, Finset.sum_const, Finset.card_univ, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_mul, hmX, hmZ]
    field_simp [ne_of_gt hv_pos, ne_of_gt hm_pos, ne_of_gt hh_pos, ne_of_gt hW_pos]
  rw [hX_s, hY_s, hZ_s, ← hW_eq]
  field_simp [ne_of_gt hv_pos, ne_of_gt hm_pos, ne_of_gt hh_pos, ne_of_gt hW_pos]; ring

/-- Helper: exact constant evaluation of `schurReward` on the core `X` via forest elimination. -/
private lemma pp_schurReward_const (v r m h : ℕ)
    {x g_P : PPVert v m h → ℝ} {x₀ x₁ x₂ s₀ s₁ s₂ g₀ g₁ g₂ : ℝ}
    (hx_eq : x = ppMkVec v m h x₀ x₁ x₂)
    (hs_block : ∀ u, outMass (privatePeripheryDigraph v r m h) x u = ppMkVec v m h s₀ s₁ s₂ u)
    (hg_block : ∀ u, g_P u = ppMkVec v m h g₀ g₁ g₂ u) :
    ∀ u : {w // w ∈ ppCoreSet v m h},
      schurReward (weightBiasedMarkov (privatePeripheryDigraph v r m h) x) (ppCoreSet v m h) g_P u =
        g₀ + (m : ℝ) * (x₁ / s₀) * (g₁ + (h : ℝ) * (x₂ / s₁) * g₂) := by
  let D := privatePeripheryDigraph v r m h
  let P := weightBiasedMarkov D x
  let Xset := ppCoreSet v m h
  have hsub_eq : principalSub ((1 : Matrix (PPVert v m h) (PPVert v m h) ℝ) - P) Xsetᶜ =
      1 - principalSub P Xsetᶜ := by
    ext a b
    simp only [principalSub_apply, Matrix.sub_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      simp [hab, hne]
  have hforest := privatePeriphery_periphery_forest_inv v r m h x
  intro ⟨u, huX⟩
  rcases Finset.mem_image.1 huX with ⟨i, _, rfl⟩
  unfold schurReward
  rw [hsub_eq, hforest.2.2, Pi.add_apply]
  have hbase : blockVec g_P Xset ⟨Sum.inl i, huX⟩ = g₀ := by
    simpa [blockVec, ppMkVec] using hg_block (Sum.inl i)
  rw [hbase, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
  let eI : (Fin v × Fin m) ⊕ (Fin v × Fin m × Fin h) ≃ {w : PPVert v m h // w ∈ Xsetᶜ} :=
    { toFun := fun s => ⟨Sum.inr s, by simp [Xset, ppCoreSet]⟩
      invFun := fun w => match hw : w.1 with
        | Sum.inl k => (by exfalso; have := w.2; simp [Xset, ppCoreSet, hw] at this)
        | Sum.inr s => s
      left_inv := fun _ => rfl
      right_inv := fun w => by
        rcases w with ⟨wval, hw⟩
        rcases wval with k | s
        · exfalso; simp [Xset, ppCoreSet] at hw
        · rfl }
  have heI_inl : ∀ y : Fin v × Fin m, (eI (Sum.inl y)).1 = Sum.inr (Sum.inl y) := fun _ => rfl
  have heI_inr : ∀ z : Fin v × Fin m × Fin h, (eI (Sum.inr z)).1 = Sum.inr (Sum.inr z) := fun _ => rfl
  have hPII_y : ∀ (j : Fin v) (a : Fin m) (hy : Sum.inr (Sum.inl (j, a)) ∈ Xsetᶜ),
      (principalSub P Xsetᶜ *ᵥ blockVec g_P Xsetᶜ) ⟨Sum.inr (Sum.inl (j, a)), hy⟩ =
        (h : ℝ) * (x₂ / s₁) * g₂ := by
    intro j a hy
    simp only [Matrix.mulVec, dotProduct, principalSub_apply, blockVec]
    rw [← Equiv.sum_comp eI, Fintype.sum_sum_type]
    have hYY : ∑ y' : Fin v × Fin m,
        P (Sum.inr (Sum.inl (j, a))) (eI (Sum.inl y')).1 * g_P (eI (Sum.inl y')).1 = 0 := by
      simp [heI_inl, P, weightBiasedMarkov, D, privatePeripheryDigraph]
    have hYZ : ∑ z' : Fin v × Fin m × Fin h,
        P (Sum.inr (Sum.inl (j, a))) (eI (Sum.inr z')).1 * g_P (eI (Sum.inr z')).1 =
        (h : ℝ) * (x₂ / s₁) * g₂ := by
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type]
      have hterm : ∀ j' : Fin v, ∀ a' : Fin m, ∀ b' : Fin h,
          P (Sum.inr (Sum.inl (j, a))) (eI (Sum.inr (j', a', b'))).1 *
            g_P (eI (Sum.inr (j', a', b'))).1 =
          if j = j' ∧ a = a' then (x₂ / s₁) * g₂ else 0 := fun j' a' b' => by
        rw [heI_inr]
        simp only [P, weightBiasedMarkov, Matrix.of_apply]
        rw [hg_block, hs_block, hx_eq]
        simp only [D, privatePeripheryDigraph, ppMkVec]
        split_ifs <;> ring
      simp_rw [hterm]
      have hinner : ∀ j' : Fin v, ∀ a' : Fin m,
          ∑ _b' : Fin h, (if j = j' ∧ a = a' then (x₂ / s₁) * g₂ else 0) =
            if j = j' ∧ a = a' then (h : ℝ) * ((x₂ / s₁) * g₂) else 0 := fun j' a' => by
        split_ifs <;> simp
      simp_rw [hinner]
      have hmid : ∀ j' : Fin v,
          ∑ a' : Fin m, (if j = j' ∧ a = a' then (h : ℝ) * ((x₂ / s₁) * g₂) else 0) =
            if j = j' then (h : ℝ) * ((x₂ / s₁) * g₂) else 0 := fun j' => by
        by_cases hjj : j = j' <;> simp [hjj]
      simp only [hmid, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    rw [hYY, hYZ, zero_add]
  have hmul_XI : (blockSub P Xset Xsetᶜ *ᵥ
      (blockVec g_P Xsetᶜ + principalSub P Xsetᶜ *ᵥ blockVec g_P Xsetᶜ)) ⟨Sum.inl i, huX⟩ =
      (m : ℝ) * (x₁ / s₀) * (g₁ + (h : ℝ) * (x₂ / s₁) * g₂) := by
    rw [Matrix.mulVec, dotProduct]
    simp only [blockSub_apply, Pi.add_apply]
    rw [← Equiv.sum_comp eI, Fintype.sum_sum_type]
    have hXZ : ∑ z' : Fin v × Fin m × Fin h,
        P (Sum.inl i) (eI (Sum.inr z')).1 *
          (blockVec g_P Xsetᶜ (eI (Sum.inr z')) +
            (principalSub P Xsetᶜ *ᵥ blockVec g_P Xsetᶜ) (eI (Sum.inr z'))) = 0 := by
      refine Finset.sum_eq_zero fun z' _ => ?_
      rw [heI_inr]
      have hP0 : P (Sum.inl i) (Sum.inr (Sum.inr z')) = 0 := by
        simp [P, weightBiasedMarkov, D, privatePeripheryDigraph]
      rw [hP0, zero_mul]
    have hXY : ∑ y' : Fin v × Fin m,
        P (Sum.inl i) (eI (Sum.inl y')).1 *
          (blockVec g_P Xsetᶜ (eI (Sum.inl y')) +
            (principalSub P Xsetᶜ *ᵥ blockVec g_P Xsetᶜ) (eI (Sum.inl y'))) =
        (m : ℝ) * (x₁ / s₀) * (g₁ + (h : ℝ) * (x₂ / s₁) * g₂) := by
      rw [Fintype.sum_prod_type]
      have hterm : ∀ j : Fin v, ∀ a : Fin m,
          P (Sum.inl i) (eI (Sum.inl (j, a))).1 *
            (blockVec g_P Xsetᶜ (eI (Sum.inl (j, a))) +
              (principalSub P Xsetᶜ *ᵥ blockVec g_P Xsetᶜ) (eI (Sum.inl (j, a)))) =
          if i = j then (x₁ / s₀) * (g₁ + (h : ℝ) * (x₂ / s₁) * g₂) else 0 := fun j a => by
        have hy_mem : Sum.inr (Sum.inl (j, a)) ∈ Xsetᶜ := (eI (Sum.inl (j, a))).2
        have hPII := hPII_y j a hy_mem
        have hg1 : blockVec g_P Xsetᶜ (eI (Sum.inl (j, a))) = g₁ := by
          simpa [blockVec, heI_inl, ppMkVec] using hg_block (Sum.inr (Sum.inl (j, a)))
        have heI_eq : eI (Sum.inl (j, a)) = ⟨Sum.inr (Sum.inl (j, a)), hy_mem⟩ := rfl
        rw [heI_inl, hg1, heI_eq, hPII]
        have hPval : P (Sum.inl i) (Sum.inr (Sum.inl (j, a))) = if i = j then x₁ / s₀ else 0 := by
          simp only [P, weightBiasedMarkov, Matrix.of_apply]
          rw [hs_block, hx_eq]
          simp only [D, privatePeripheryDigraph, ppMkVec]
        rw [hPval]; split_ifs <;> ring
      simp_rw [hterm]
      have hinner : ∀ j : Fin v,
          ∑ _a : Fin m, (if i = j then (x₁ / s₀) * (g₁ + (h : ℝ) * (x₂ / s₁) * g₂) else 0) =
            if i = j then (m : ℝ) * ((x₁ / s₀) * (g₁ + (h : ℝ) * (x₂ / s₁) * g₂)) else 0 := fun j => by
        split_ifs <;> simp
      simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; ring
    rw [hXY, hXZ, add_zero]
  rw [hmul_XI]

/-- **Theorem B.3 (Part 2 — 12-Line Analytic Closure of `D(v, r, m, h)`):**
For EVERY integer tuple `(v, r, m, h)` with `r, m, h ≥ 1` and `v ≥ 3r + 1`, and EVERY positive
load solution `(I + 3 • A) *ᵥ x = 1` (`x > 0`) with stationary law `π`:
1. `stationaryQuad D 3 m < 1` strictly (12-line analytic proof: `w₁ > 5/9`, `Group₁ > 0`, `Group₂ > 0`),
2. `1 < ∑ u, x u` and `0 < stationaryScore D x π`,
3. full `[0, 2]` power-tilt window (`powerScore ≥ 0` & `tiltedScore ≥ 0`), AND
4. the Schur-eliminated core reward `schurReward P (ppCoreSet v m h) g_P` is a **strictly positive
   constant** on the core `X` (via forest elimination + `InhomogeneousSchur.schurReward_stationary_conservation`)! -/
theorem privatePeriphery_stationaryQuad_lt_one_and_schurReward_pos
    (v r m h : ℕ) (hr : 1 ≤ r) (hm : 1 ≤ m) (hh : 1 ≤ h) (hv : 3 * r + 1 ≤ v)
    {x π : PPVert v m h → ℝ} (hx : ∀ u, 0 < x u)
    (hload : loadMatrix (privatePeripheryDigraph v r m h) 3 *ᵥ x = fun _ => 1)
    (hπ_pos : ∀ u, 0 < π u) (hπ_sum : ∑ u, π u = 1)
    (hPπ : (weightBiasedMarkov (privatePeripheryDigraph v r m h) x)ᵀ *ᵥ π = π) :
    let D := privatePeripheryDigraph v r m h
    let P := weightBiasedMarkov D x
    let s := outMass D x
    let mprob := dualProb π s
    let z := dualPotential π x s
    let hpot := normPotential π x s
    let g_P : PPVert v m h → ℝ := fun u => (nonMass D x u - outMass D x u) / outMass D x u
    stationaryQuad D 3 mprob < 1 ∧
    1 < ∑ u, x u ∧
    0 < stationaryScore D x π ∧
    (∀ β : ℝ, 0 ≤ β → β ≤ 2 →
      0 ≤ powerScore D x hpot β ∧ 0 ≤ tiltedScore D x z (fun u => u ^ β)) ∧
    (∃ c_X : ℝ, 0 < c_X ∧
      ∀ i : {u // u ∈ ppCoreSet v m h}, schurReward P (ppCoreSet v m h) g_P i = c_X) := by
  dsimp only
  let D := privatePeripheryDigraph v r m h
  let P := weightBiasedMarkov D x
  have hQ : GaloisResidual.QFree D 3 := privatePeripheryDigraph_qFree v r m h hv
  have hSC : D.IsStronglyConnected := privatePeripheryDigraph_strong v r m h hr hv
  have hOr : IsOriented D := isOriented_of_qFree (by omega) hQ
  have hcard : 2 ≤ Fintype.card (PPVert v m h) := by
    simp only [PPVert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have : 4 ≤ v := by omega
    omega
  have : Nonempty (PPVert v m h) := Fintype.card_pos_iff.mp (by omega)
  have hO := (strong_card_ge_two_nbhd_nonempty hcard hSC).1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hh_pos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hv_ge3r1 : 3 * (r : ℝ) + 1 ≤ (v : ℝ) := by exact_mod_cast hv
  have hv1_cast : ((v - 1 : ℕ) : ℝ) = (v : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hvl_cast : ((v - 1 - r : ℕ) : ℝ) = (v : ℝ) - 1 - (r : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  -- Step 1: Opaque block-constant scalars `(x₀, x₁, x₂)` for `x` (zero nested `let` expansion!).
  obtain ⟨den, hden_eq⟩ : ∃ t : ℝ,
      t = (1 + 3 * (r : ℝ)) + 3 * (m : ℝ) * (9 * (h : ℝ) * ((v : ℝ) - 1) - 3 * ((v : ℝ) - 1 - (r : ℝ))) :=
    ⟨_, rfl⟩
  have hden_pos : 0 < den := by
    rw [hden_eq]
    have hv1 : (0 : ℝ) ≤ (v : ℝ) - 1 := by linarith
    have h9 : 9 * ((v : ℝ) - 1) ≤ 9 * (h : ℝ) * ((v : ℝ) - 1) := by
      have := mul_le_mul_of_nonneg_right hh_ge1 hv1; linarith
    have hpos1 : 0 < 9 * (h : ℝ) * ((v : ℝ) - 1) - 3 * ((v : ℝ) - 1 - (r : ℝ)) := by linarith
    have hpos2 : 0 < 3 * (m : ℝ) * (9 * (h : ℝ) * ((v : ℝ) - 1) - 3 * ((v : ℝ) - 1 - (r : ℝ))) :=
      mul_pos (by linarith) hpos1
    linarith
  obtain ⟨x₀, hx₀_eq⟩ : ∃ t : ℝ, t = (1 + 3 * (m : ℝ) * (3 * (h : ℝ) - 1)) / den := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂_eq⟩ : ∃ t : ℝ, t = 1 - 3 * ((v : ℝ) - 1) * x₀ := ⟨_, rfl⟩
  obtain ⟨x₁, hx₁_eq⟩ : ∃ t : ℝ, t = (1 - (1 + 3 * (r : ℝ)) * x₀) / (3 * (m : ℝ)) := ⟨_, rfl⟩
  have hl_X : (1 + 3 * (r : ℝ)) * x₀ + 3 * (m : ℝ) * x₁ = 1 := by
    rw [hx₁_eq]; field_simp [ne_of_gt hm_pos]; ring
  have hl_Z : x₂ + 3 * ((v : ℝ) - 1) * x₀ = 1 := by rw [hx₂_eq]; ring
  have hl_Y : x₁ + 3 * ((v : ℝ) - 1 - (r : ℝ)) * x₀ + 3 * (h : ℝ) * x₂ = 1 := by
    have hx₀_mul : den * x₀ = 1 + 3 * (m : ℝ) * (3 * (h : ℝ) - 1) := by
      rw [hx₀_eq]; exact mul_div_cancel₀ _ (ne_of_gt hden_pos)
    have hmul : 3 * (m : ℝ) * (x₁ + 3 * ((v : ℝ) - 1 - (r : ℝ)) * x₀ + 3 * (h : ℝ) * x₂) =
        3 * (m : ℝ) := by
      have h1 : 3 * (m : ℝ) * x₁ = 1 - (1 + 3 * (r : ℝ)) * x₀ := by linarith only [hl_X]
      have h3 : 3 * (m : ℝ) * (x₁ + 3 * ((v : ℝ) - 1 - (r : ℝ)) * x₀ + 3 * (h : ℝ) * x₂) =
          (3 * (m : ℝ) * x₁) + 9 * (m : ℝ) * ((v : ℝ) - 1 - (r : ℝ)) * x₀ +
            9 * (m : ℝ) * (h : ℝ) * x₂ := by ring
      rw [h3, h1, hx₂_eq]
      have h4 : 1 - (1 + 3 * (r : ℝ)) * x₀ + 9 * (m : ℝ) * ((v : ℝ) - 1 - (r : ℝ)) * x₀ +
            9 * (m : ℝ) * (h : ℝ) * (1 - 3 * ((v : ℝ) - 1) * x₀) =
          1 + 9 * (m : ℝ) * (h : ℝ) - den * x₀ := by
        rw [hden_eq]; ring
      rw [h4, hx₀_mul]; ring
    exact mul_left_cancel₀ (show (3 : ℝ) * (m : ℝ) ≠ 0 by linarith only [hm_pos]) (by linarith only [hmul])
  have hload_mk : loadMatrix D 3 *ᵥ ppMkVec v m h x₀ x₁ x₂ = fun _ => 1 := by
    ext u
    rw [loadMatrix_mulVec]
    have hm_out := (pp_outMass_inMass v r m h hv x₀ x₁ x₂).1
    rcases u with i | (⟨i, a⟩ | ⟨i, a, b⟩)
    · rw [hm_out.1 i]; dsimp only [ppMkVec]; linarith only [hl_X]
    · rw [hm_out.2.1 i a, hvl_cast]; dsimp only [ppMkVec]; linarith only [hl_Y]
    · rw [hm_out.2.2 i a b, hv1_cast]; dsimp only [ppMkVec]; linarith only [hl_Z]
  have hx_eq : x = ppMkVec v m h x₀ x₁ x₂ :=
    loadMatrix_nat_mulVec_injective D (by omega : 2 ≤ 3)
      (by change loadMatrix D 3 *ᵥ x = loadMatrix D 3 *ᵥ ppMkVec v m h x₀ x₁ x₂; rw [hload, hload_mk])
  have hx₀ : 0 < x₀ := by
    have := hx (Sum.inl ⟨0, by omega⟩); rwa [hx_eq] at this
  have hx₁ : 0 < x₁ := by
    have := hx (Sum.inr (Sum.inl (⟨0, by omega⟩, ⟨0, by omega⟩))); rwa [hx_eq] at this
  have hx₂ : 0 < x₂ := by
    have := hx (Sum.inr (Sum.inr (⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩))); rwa [hx_eq] at this
  have hx₁_lt1 : x₁ < 1 := by
    have h1 : 0 < 3 * ((v : ℝ) - 1 - (r : ℝ)) * x₀ := mul_pos (by linarith only [hv_ge3r1, hr_ge1]) hx₀
    have h2 : 0 < 3 * (h : ℝ) * x₂ := mul_pos (by linarith only [hh_pos]) hx₂
    linarith only [hl_Y, h1, h2]
  have hx₂_lt1 : x₂ < 1 := by
    have h1 : 0 < 3 * ((v : ℝ) - 1) * x₀ := mul_pos (by linarith only [hv_ge3r1, hr_ge1]) hx₀
    linarith only [hl_Z, h1]
  -- Step 2: 12-line analytic proof of `w₁ > 5/9` and `C < 1`!
  have hx₀_ub : x₀ < 1 / (9 * (r : ℝ)) := by
    have h1 : 3 * ((v : ℝ) - 1) * x₀ < 1 := by linarith only [hl_Z, hx₂]
    have h2 : 9 * (r : ℝ) * x₀ ≤ 3 * ((v : ℝ) - 1) * x₀ :=
      mul_le_mul_of_nonneg_right (by linarith only [hv_ge3r1]) (le_of_lt hx₀)
    rw [lt_div_iff₀ (show (0 : ℝ) < 9 * (r : ℝ) by linarith only [hr_pos])]; linarith only [h1, h2]
  have h3mx₁ : (5 / 9 : ℝ) < 3 * (m : ℝ) * x₁ := by
    have h1 : (1 + 3 * (r : ℝ)) * x₀ < (1 + 3 * (r : ℝ)) / (9 * (r : ℝ)) := by
      have hpos : 0 < 1 + 3 * (r : ℝ) := by linarith only [hr_pos]
      calc (1 + 3 * (r : ℝ)) * x₀ < (1 + 3 * (r : ℝ)) * (1 / (9 * (r : ℝ))) :=
            mul_lt_mul_of_pos_left hx₀_ub hpos
        _ = (1 + 3 * (r : ℝ)) / (9 * (r : ℝ)) := by ring
    have h2 : (1 + 3 * (r : ℝ)) / (9 * (r : ℝ)) ≤ 4 / 9 := by
      rw [div_le_div_iff₀ (show (0 : ℝ) < 9 * (r : ℝ) by linarith only [hr_pos]) (by norm_num)]
      linarith only [hr_ge1]
    linarith only [hl_X, h1, h2]
  obtain ⟨w₁, hw₁_eq⟩ : ∃ t : ℝ, t = 3 * (m : ℝ) * x₁ / (1 - x₁) := ⟨_, rfl⟩
  obtain ⟨w₂, hw₂_eq⟩ : ∃ t : ℝ, t = w₁ * (3 * (h : ℝ) * x₂ / (1 - x₂)) := ⟨_, rfl⟩
  obtain ⟨W, hW_eq⟩ : ∃ t : ℝ, t = 1 + w₁ + w₂ := ⟨_, rfl⟩
  have hw₁_gt : (5 / 9 : ℝ) < w₁ := by
    have h1 : 3 * (m : ℝ) * x₁ < w₁ := by
      rw [hw₁_eq, lt_div_iff₀ (by linarith only [hx₁_lt1] : 0 < 1 - x₁)]
      have hsq : 0 < 3 * (m : ℝ) * x₁ * x₁ := mul_pos (mul_pos (by linarith only [hm_pos]) hx₁) hx₁
      have hrew : 3 * (m : ℝ) * x₁ * (1 - x₁) = 3 * (m : ℝ) * x₁ - 3 * (m : ℝ) * x₁ * x₁ := by ring
      linarith only [hsq, hrew]
    linarith only [h3mx₁, h1]
  have hw₁_pos : 0 < w₁ := by linarith only [hw₁_gt]
  have hw₂_pos : 0 < w₂ := by
    rw [hw₂_eq]; exact mul_pos hw₁_pos (div_pos (mul_pos (by linarith only [hh_pos]) hx₂) (by linarith only [hx₂_lt1]))
  have hw₁_mul : (1 - x₁) * w₁ = 3 * (m : ℝ) * x₁ := by
    rw [hw₁_eq]; exact mul_div_cancel₀ _ (ne_of_gt (by linarith only [hx₁_lt1]))
  have hw₂_mul : (1 - x₂) * w₂ = 3 * (h : ℝ) * x₂ * w₁ := by
    have hne : 1 - x₂ ≠ 0 := ne_of_gt (by linarith only [hx₂_lt1])
    calc (1 - x₂) * w₂ = w₁ * ((1 - x₂) * (3 * (h : ℝ) * x₂ / (1 - x₂))) := by rw [hw₂_eq]; ring
      _ = w₁ * (3 * (h : ℝ) * x₂) := by rw [mul_div_cancel₀ _ hne]
      _ = 3 * (h : ℝ) * x₂ * w₁ := by ring
  have hC_eval := pp_stationary_and_quad v r m h hr hm hh hv hx hload hπ_pos hπ_sum hPπ hx_eq
    hl_X hl_Y hl_Z hw₁_pos hw₂_pos hW_eq hw₁_mul hw₂_mul
    (mX := 1 / ((v : ℝ) * W)) (mY := w₁ / ((v : ℝ) * (m : ℝ) * W))
    (mZ := w₂ / ((v : ℝ) * (m : ℝ) * (h : ℝ) * W)) rfl rfl rfl
  have hC_lt : stationaryQuad D 3 (dualProb π (outMass D x)) < 1 := by
    rw [hC_eval]
    exact pp_analytic_C_lt_one hr_ge1 hm_ge1 hh_ge1 hv_ge3r1 hw₁_gt hw₂_pos
  -- Step 3: Conclude `1 < ∑ x`, `0 < stationaryScore`, and `[0, 2]` tilt window!
  have hs_pos : ∀ u, 0 < outMass D x u := fun u => Finset.sum_pos (fun w _ => hx w) (hO u)
  have hσC : 1 ≤ (∑ u, x u) * stationaryQuad D 3 (dualProb π (outMass D x)) :=
    one_le_sigma_mul_stationaryQuad hx hO hload hπ_pos hPπ
  have hσ_pos : 0 < ∑ u, x u := Finset.sum_pos (fun u _ => hx u) Finset.univ_nonempty
  have hσ_gt1 : 1 < ∑ u, x u := by
    by_contra hle
    push Not at hle
    have hlt := mul_lt_mul_of_pos_left hC_lt hσ_pos
    linarith only [hσC, hlt, hle]
  have hS_pos : 0 < stationaryScore D x π := by
    have heq := stationary_score_eq_one_sub_quad_add_correction hOr hx hO hload hπ_pos hPπ
    have hcorr := stationaryStepCorrection_nonneg hOr hx hO hload hπ_pos hPπ
    have hΛ_pos := dualLambda_pos hπ_pos hs_pos
    have hdiv_pos : 0 < stationaryScore D x π / dualLambda π (outMass D x) := by linarith only [heq, hcorr, hC_lt]
    exact (div_pos_iff_of_pos_right hΛ_pos).1 hdiv_pos
  have hwin := quadratic_le_one_implies_monotone_tilts_and_power_window hcard hSC hOr hx hload
    hπ_pos hPπ (le_of_lt hC_lt)
  -- Step 4: Forest elimination + `InhomogeneousSchur.schurReward_stationary_conservation`!
  let Xset := ppCoreSet v m h
  let g_P : PPVert v m h → ℝ := fun u => (nonMass D x u - outMass D x u) / outMass D x u
  have hs_val : ∀ u, outMass D x u = (1 - x u) / 3 := fun u => by
    have h := congrFun hload u; rw [loadMatrix_mulVec] at h; linarith only [h]
  obtain ⟨s₀, hs₀_eq⟩ : ∃ t : ℝ, t = (1 - x₀) / 3 := ⟨_, rfl⟩
  obtain ⟨s₁, hs₁_eq⟩ : ∃ t : ℝ, t = (1 - x₁) / 3 := ⟨_, rfl⟩
  obtain ⟨s₂, hs₂_eq⟩ : ∃ t : ℝ, t = (1 - x₂) / 3 := ⟨_, rfl⟩
  have hs_block : ∀ u, outMass D x u = ppMkVec v m h s₀ s₁ s₂ u := fun u => by
    rw [hs_val u, hx_eq, hs₀_eq, hs₁_eq, hs₂_eq]; rcases u with _ | (_ | _) <;> rfl
  obtain ⟨r₀, hr₀_eq⟩ : ∃ t : ℝ, t = mass x Finset.univ - x₀ - s₀ -
      ((r : ℝ) * x₀ + ((v - 1 - r : ℕ) : ℝ) * (m : ℝ) * x₁ +
        ((v - 1 : ℕ) : ℝ) * (m : ℝ) * (h : ℝ) * x₂) := ⟨_, rfl⟩
  obtain ⟨r₁, hr₁_eq⟩ : ∃ t : ℝ, t = mass x Finset.univ - x₁ - s₁ - x₀ := ⟨_, rfl⟩
  obtain ⟨r₂, hr₂_eq⟩ : ∃ t : ℝ, t = mass x Finset.univ - x₂ - s₂ - x₁ := ⟨_, rfl⟩
  obtain ⟨g₀, hg₀_eq⟩ : ∃ t : ℝ, t = (r₀ - s₀) / s₀ := ⟨_, rfl⟩
  obtain ⟨g₁, hg₁_eq⟩ : ∃ t : ℝ, t = (r₁ - s₁) / s₁ := ⟨_, rfl⟩
  obtain ⟨g₂, hg₂_eq⟩ : ∃ t : ℝ, t = (r₂ - s₂) / s₂ := ⟨_, rfl⟩
  have hg_block : ∀ u, g_P u = ppMkVec v m h g₀ g₁ g₂ u := fun u => by
    have hpart := oriented_vertex_partition_sum hOr x u
    have hr_u : nonMass D x u = mass x Finset.univ - x u - outMass D x u - inMass D x u := by
      linarith only [hpart]
    dsimp only [g_P]
    rw [hr_u, hs_block u, hx_eq]
    have hx_in := (pp_outMass_inMass v r m h hv x₀ x₁ x₂).2
    rcases u with i | (⟨i, a⟩ | ⟨i, a, b⟩)
    · rw [hx_in.1 i, hg₀_eq, hr₀_eq]; simp only [ppMkVec, hx_eq]
    · rw [hx_in.2.1 i a, hg₁_eq, hr₁_eq]; simp only [ppMkVec, hx_eq]
    · rw [hx_in.2.2 i a b, hg₂_eq, hr₂_eq]; simp only [ppMkVec, hx_eq]
  let c_X : ℝ := g₀ + (m : ℝ) * (x₁ / s₀) * (g₁ + (h : ℝ) * (x₂ / s₁) * g₂)
  have hschur_const : ∀ u : {w // w ∈ Xset}, schurReward P Xset g_P u = c_X :=
    pp_schurReward_const v r m h hx_eq hs_block hg_block
  have hsub_eq : principalSub ((1 : Matrix (PPVert v m h) (PPVert v m h) ℝ) - P) Xsetᶜ =
      1 - principalSub P Xsetᶜ := by
    ext a b
    simp only [principalSub_apply, Matrix.sub_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; simp
    · have hne : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
      simp [hab, hne]
  have hforest := privatePeriphery_periphery_forest_inv v r m h x
  have hcons := schurReward_stationary_conservation g_P hPπ (hsub_eq ▸ hforest.2.1)
  have hdot_eq : π ⬝ᵥ g_P = stationaryScore D x π := rfl
  have hX_mass_pos : 0 < ∑ u : {w // w ∈ Xset}, π u.1 :=
    Finset.sum_pos (fun u _ => hπ_pos u.1)
      ⟨⟨Sum.inl ⟨0, by omega⟩, Finset.mem_image.2 ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩,
        Finset.mem_univ _⟩
  have hrhs_eq : blockVec π Xset ⬝ᵥ schurReward P Xset g_P = (∑ u : {w // w ∈ Xset}, π u.1) * c_X := by
    simp only [dotProduct, blockVec, hschur_const, ← Finset.sum_mul]
  have hcX_pos : 0 < c_X := by
    have hmul_pos : 0 < (∑ u : {w // w ∈ Xset}, π u.1) * c_X := by
      rw [← hrhs_eq, ← hcons, hdot_eq]; exact hS_pos
    exact pos_of_mul_pos_right hmul_pos (le_of_lt hX_mass_pos)
  exact ⟨hC_lt, hσ_gt1, hS_pos, hwin.2.2.1, ⟨c_X, hcX_pos, hschur_const⟩⟩

end PrivatePeriphery

end DATG.Targets.CH.SecondSubdiagonalAndSchur

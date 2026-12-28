/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.LayeredGirth

/-!
# DATG.Core.DegeneratePeeling — Non-Uniform Fiber Blowups, Continuous Real-Weighted Half-Radius Girth, Oracle Degenerate Peeling, and Exact Farkas Weighted Peeling

General sovereign `DATG.Core` engine built directly on `DATG.Core.LayeredGirth` (zero
conjecture-specific specialization):

1. **Punctured Out-Balls & Non-Uniform Fiber Blowups:**
   - `puncturedOutBall G u m = outBall G u m \ {u}` with exact layer-recursion and girth
     no-back-arc closure lemmas.
   - `fiberBlowup G m` replacing each vertex `v` by an independent fiber `Fin (m v)` with
     complete joins lifted from `G`, preserving `QFree G q` (`fiberBlowup_qFree`), exact order
     `∑ v, m v` (`fiberBlowup_card`), and exact out-degree `∑ v ∈ O(u), m v` (`fiberBlowup_outDeg`).
2. **Continuous Real-Weighted Half-Radius, Second-Moment Order, Radius-2, and Trap-Free Diagonal:**
   - Zero-cloning continuous real-weighted half-radius ball growth
     (`realWeighted_halfRadius_ball_growth`) and second-moment order theorem
     (`realWeighted_girth_order_secondMoment`, `realWeighted_girth_order_add_one`): for any
     nonempty finite `QFree G q` digraph (`q ≥ 1`), real weights `w v ≥ 1` (unbounded `w_max`),
     and real `0 < δ ≤ ⌊q/2⌋ + 1` with `∀ v, δ ≤ wOutDeg G w v`, every root satisfies
     `j * δ ≤ w(H_j(o))` (`1 ≤ j ≤ ⌈q/2⌉`) and `q * δ + (∑ v, w v ^ 2) / W ≤ W`.
   - Exact radius-`2` continuous real-weighted ball growth for all `q ≥ 2` and real `0 < δ ≤ q`
     (`realWeighted_radius_two_ball_growth`) via exact unique-neighbor weight cancellation.
   - Continuous real-weighted trap-freeness along the diagonal `δ ≤ q`
     (`realWeighted_trap_free_diagonal`).
3. **Oracle-Driven Degenerate Peeling Orders, Reachability Prefixes, and Topological Prefixes:**
   - Generic greedy peeling order builder (`exists_peelingOrder_of_step`) specializing to
     unweighted (`exists_degenerateOrder_unweighted`) and real-weighted
     (`exists_degenerateOrder_weighted`) degenerate orderings.
   - Exact acyclic topological prefix weight bound (`exists_acyclic_prefix_weight_bound`) and
     cycle-immune reach-to-prefix order/prefix bounds (`exists_reach_order_of_no_trapped`,
     `exists_reach_prefix_weight_bound`, `exists_reach_prefix_card_bound`).
   - Minimal strongly-connected out-closed trap extraction (`exists_minimal_outClosed_trap`).
4. **Exact Farkas Weighted Prefix-Repair Peeling (`x_y`-Cancellation Law):**
   - `exact_farkas_weighted_peeling` and `exact_farkas_weighted_peeling_of_boundary` proving
     `1 - b_w - x(Y) / q ≤ x(E_≺(y))` with exact diagonal `x_y` cancellation.
-/

namespace DATG.Core.DegeneratePeeling

open Finset
open scoped BigOperators Classical
open DATG.Core.Coverage DATG.Core.GaloisResidual DATG.Core.LayeredGirth

/-! ## Section 1: Punctured Out-Balls, Induced Subdigraph Helpers, and Non-Uniform Fiber Blowup -/

section PuncturedAndFiber

variable {V : Type*}

/-- Punctured `m`-step out-ball `H_m(u) = outBall G u m \ {u}` (positive walks of length `1..m`). -/
noncomputable def puncturedOutBall [Fintype V] (G : Digraph V) (u : V) (m : ℕ) : Finset V :=
  outBall G u m \ {u}

lemma mem_puncturedOutBall [Fintype V] {G : Digraph V} {u v : V} {m : ℕ} :
    v ∈ puncturedOutBall G u m ↔ v ∈ outBall G u m ∧ v ≠ u := by
  simp [puncturedOutBall]

lemma notMem_puncturedOutBall_self [Fintype V] (G : Digraph V) (u : V) (m : ℕ) :
    u ∉ puncturedOutBall G u m := by
  simp [puncturedOutBall]

lemma puncturedOutBall_zero [Fintype V] (G : Digraph V) (u : V) :
    puncturedOutBall G u 0 = ∅ := by
  simp [puncturedOutBall, outBall_zero]

lemma puncturedOutBall_one [Fintype V] (G : Digraph V) (u : V) :
    puncturedOutBall G u 1 = G.outN {u} := by
  ext v
  simp only [puncturedOutBall, Finset.mem_sdiff, mem_outBall, Finset.mem_singleton,
    Digraph.mem_outN, exists_eq_left]
  rw [dirDist_le_coe_iff, reachLe_one_iff]
  constructor
  · rintro ⟨rfl | huv, hne⟩
    · exact absurd rfl hne
    · exact huv
  · intro huv
    exact ⟨Or.inr huv, fun h => G.loopless u (h ▸ huv)⟩

lemma puncturedOutBall_mono [Fintype V] (G : Digraph V) (u : V) {a b : ℕ} (hab : a ≤ b) :
    puncturedOutBall G u a ⊆ puncturedOutBall G u b :=
  Finset.sdiff_subset_sdiff (outBall_mono G u hab) Subset.rfl

lemma outLayer_subset_puncturedOutBall [Fintype V] (G : Digraph V) (u : V) {k m : ℕ}
    (hk : 1 ≤ k) (hkm : k ≤ m) :
    outLayer G u k ⊆ puncturedOutBall G u m := by
  intro v hv
  refine mem_puncturedOutBall.2 ⟨outLayer_subset_outBall G u hkm hv, ?_⟩
  rintro rfl
  rw [mem_outLayer, dirDist_self] at hv
  have h0 : (0 : ℕ) = k := by exact_mod_cast hv
  omega

lemma disjoint_puncturedOutBall_outLayer_succ [Fintype V] (G : Digraph V) (u : V) (m : ℕ) :
    Disjoint (puncturedOutBall G u m) (outLayer G u (m + 1)) :=
  Disjoint.mono_left Finset.sdiff_subset (disjoint_outBall_outLayer_succ G u m)

lemma puncturedOutBall_succ [Fintype V] (G : Digraph V) (u : V) (m : ℕ) :
    puncturedOutBall G u (m + 1) = puncturedOutBall G u m ∪ outLayer G u (m + 1) := by
  ext v
  simp only [puncturedOutBall, outBall_succ_eq_union, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h1 | h2, hne⟩
    · exact Or.inl ⟨h1, hne⟩
    · exact Or.inr h2
  · rintro (⟨h1, hne⟩ | h2)
    · exact ⟨Or.inl h1, hne⟩
    · refine ⟨Or.inr h2, ?_⟩
      rintro rfl
      rw [mem_outLayer, dirDist_self] at h2
      have h0 : (0 : ℕ) = m + 1 := by exact_mod_cast h2
      omega

lemma card_puncturedOutBall_succ [Fintype V] (G : Digraph V) (u : V) (m : ℕ) :
    (puncturedOutBall G u (m + 1)).card =
      (puncturedOutBall G u m).card + (outLayer G u (m + 1)).card := by
  rw [puncturedOutBall_succ,
    Finset.card_union_of_disjoint (disjoint_puncturedOutBall_outLayer_succ G u m)]

lemma wSet_puncturedOutBall_succ [Fintype V] (G : Digraph V) (w : V → ℝ) (u : V) (m : ℕ) :
    wSet w (puncturedOutBall G u (m + 1)) =
      wSet w (puncturedOutBall G u m) + wSet w (outLayer G u (m + 1)) := by
  unfold wSet
  rw [puncturedOutBall_succ,
    Finset.sum_union (disjoint_puncturedOutBall_outLayer_succ G u m)]

lemma card_puncturedOutBall_lt_univ [Fintype V] (G : Digraph V) (u : V) (m : ℕ) :
    (puncturedOutBall G u m).card < Fintype.card V := by
  have hss : puncturedOutBall G u m ⊂ Finset.univ :=
    Finset.ssubset_univ_iff.2 fun h => by
      have hu : u ∈ puncturedOutBall G u m := h ▸ Finset.mem_univ u
      exact notMem_puncturedOutBall_self G u m hu
  simpa using Finset.card_lt_card hss

lemma qFree_induce [Fintype V] {G : Digraph V} {q : ℕ} (hQ : QFree G q) (S : Finset V) :
    QFree (G.induce S) q :=
  qFree_of_hom (G.induce S) Subtype.val (fun _ _ h => h) hQ

lemma outN_subset_puncturedOutBall_succ_of_qFree [Fintype V] {G : Digraph V} {q k : ℕ}
    (hQ : QFree G q) (hk : k + 1 ≤ q) {u x : V} (hx : x ∈ puncturedOutBall G u k) :
    G.outN {x} ⊆ puncturedOutBall G u (k + 1) := by
  intro y hy
  have hxball : x ∈ outBall G u k := (mem_puncturedOutBall.1 hx).1
  refine mem_puncturedOutBall.2 ⟨outN_subset_outBall_succ G hxball hy, ?_⟩
  intro hyu
  subst hyu
  rcases G.mem_outN.1 hy with ⟨z, hz, hzy⟩
  rw [Finset.mem_singleton] at hz
  have hxy : G.adj x y := hz ▸ hzy
  have hxball' : x ∈ outBall G y (q - 1) := outBall_mono G y (by omega) hxball
  exact no_arc_outBall_to_root_of_qFree G hQ (by omega) hxball' hxy

lemma outN_induce_card [Fintype V] (G : Digraph V) (S : Finset V) (u : {v : V // v ∈ S}) :
    outDeg (G.induce S) u = (G.outN {u.1} ∩ S).card := by
  unfold outDeg
  refine Finset.card_bij (fun y _ => y.1) ?_ ?_ ?_
  · intro y hy
    rcases (G.induce S).mem_outN.1 hy with ⟨z, hz, hzy⟩
    rw [Finset.mem_singleton] at hz
    have huy : G.adj u.1 y.1 := hz ▸ hzy
    exact Finset.mem_inter.2 ⟨G.mem_outN.2 ⟨u.1, Finset.mem_singleton_self _, huy⟩, y.2⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro y hy
    rcases Finset.mem_inter.1 hy with ⟨hyO, hyS⟩
    rcases G.mem_outN.1 hyO with ⟨z, hz, hzy⟩
    rw [Finset.mem_singleton] at hz
    have huy : G.adj u.1 y := hz ▸ hzy
    refine ⟨⟨y, hyS⟩, ?_, rfl⟩
    exact (G.induce S).mem_outN.2 ⟨u, Finset.mem_singleton_self _, huy⟩

lemma wOutDeg_induce_eq [Fintype V] (G : Digraph V) (S : Finset V) (w : V → ℝ)
    (u : {v : V // v ∈ S}) :
    wOutDeg (G.induce S) (fun y => w y.1) u = wSet w (G.outN {u.1} ∩ S) := by
  unfold wOutDeg wSet
  refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro y hy
    rcases (G.induce S).mem_outN.1 hy with ⟨z, hz, hzy⟩
    rw [Finset.mem_singleton] at hz
    have huy : G.adj u.1 y.1 := hz ▸ hzy
    exact Finset.mem_inter.2 ⟨G.mem_outN.2 ⟨u.1, Finset.mem_singleton_self _, huy⟩, y.2⟩
  · intro _ _ _ _ h
    exact Subtype.ext h
  · intro y hy
    rcases Finset.mem_inter.1 hy with ⟨hyO, hyS⟩
    rcases G.mem_outN.1 hyO with ⟨z, hz, hzy⟩
    rw [Finset.mem_singleton] at hz
    have huy : G.adj u.1 y := hz ▸ hzy
    refine ⟨⟨y, hyS⟩, ?_, rfl⟩
    exact (G.induce S).mem_outN.2 ⟨u, Finset.mem_singleton_self _, huy⟩

lemma totalWeight_induce_eq [Fintype V] (S : Finset V) (w : V → ℝ) :
    totalWeight (fun y : {v : V // v ∈ S} => w y.1) = wSet w S := by
  unfold totalWeight wSet
  rw [Finset.univ_eq_attach, Finset.sum_attach S w]

lemma card_le_wSet_of_one_le {w : V → ℝ} {S : Finset V} (hw : ∀ v ∈ S, (1 : ℝ) ≤ w v) :
    (S.card : ℝ) ≤ wSet w S := by
  unfold wSet
  calc
    (S.card : ℝ) = ∑ _v ∈ S, (1 : ℝ) := by simp
    _ ≤ ∑ v ∈ S, w v := Finset.sum_le_sum hw

lemma wSet_nonneg {w : V → ℝ} {S : Finset V} (hw : ∀ v ∈ S, (0 : ℝ) ≤ w v) :
    0 ≤ wSet w S :=
  Finset.sum_nonneg hw

lemma wSet_mono {w : V → ℝ} {S T : Finset V} (hST : S ⊆ T) (hw : ∀ v ∈ T, (0 : ℝ) ≤ w v) :
    wSet w S ≤ wSet w T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST (fun v hv _ => hw v hv)

/-- **Non-Uniform Independent-Fiber Blowup:**
Replaces each vertex `v : V` by an independent fiber `Fin (m v)` of cardinality `m v`, lifting
every arc `u → v` of `G` to a complete join `Fin (m u) ⇒ Fin (m v)`. -/
def fiberBlowup (G : Digraph V) (m : V → ℕ) : Digraph (Σ v : V, Fin (m v)) where
  adj x y := G.adj x.1 y.1
  loopless x := G.loopless x.1

/-- Projection `Sigma.fst` is a digraph homomorphism, so `fiberBlowup G m` preserves `QFree G q`. -/
theorem fiberBlowup_qFree {G : Digraph V} {m : V → ℕ} {q : ℕ} (hQ : QFree G q) :
    QFree (fiberBlowup G m) q :=
  qFree_of_hom (fiberBlowup G m) Sigma.fst (fun _ _ h => h) hQ

/-- Exact vertex cardinality of `fiberBlowup G m`: equals `∑ v, m v`. -/
theorem fiberBlowup_card [Fintype V] (m : V → ℕ) :
    Fintype.card (Σ v : V, Fin (m v)) = ∑ v : V, m v := by
  rw [Fintype.card_sigma]
  simp

/-- Exact out-degree of any fiber copy `⟨u, i⟩` in `fiberBlowup G m`: equals `∑ v ∈ O_G(u), m v`. -/
theorem fiberBlowup_outDeg [Fintype V] (G : Digraph V) (m : V → ℕ) (x : Σ v : V, Fin (m v)) :
    outDeg (fiberBlowup G m) x = ∑ v ∈ G.outN {x.1}, m v := by
  unfold outDeg
  have hset : (fiberBlowup G m).outN {x} =
      (G.outN {x.1}).sigma (fun v => (Finset.univ : Finset (Fin (m v)))) := by
    ext y
    simp only [Digraph.mem_outN, Finset.mem_singleton, exists_eq_left,
      Finset.mem_sigma, Finset.mem_univ, and_true]
    rfl
  rw [hset, Finset.card_sigma]
  simp

lemma fiberBlowup_nonempty {m : V → ℕ} {v : V} (hv : 0 < m v) :
    Nonempty (Σ u : V, Fin (m u)) :=
  ⟨⟨v, ⟨0, hv⟩⟩⟩

/-- Packaged induced fiber-blowup theorem: lifting a nonnegative multiplicity `m : V → ℕ` on a
subset `X : Finset V` (positive on at least one vertex of `X`) produces a nonempty `QFree q`
digraph of exact order `∑ v ∈ X, m v` and exact out-degree `∑ y ∈ O_G(u) ∩ X, m y`. -/
theorem induce_fiberBlowup_properties [Fintype V] {G : Digraph V} {q : ℕ} (hQ : QFree G q)
    (X : Finset V) (m : V → ℕ) (hpos : ∃ v ∈ X, 0 < m v) :
    let H := fiberBlowup (G.induce X) (fun v => m v.1)
    Nonempty (Σ v : {x : V // x ∈ X}, Fin (m v.1)) ∧
    QFree H q ∧
    Fintype.card (Σ v : {x : V // x ∈ X}, Fin (m v.1)) = ∑ v ∈ X, m v ∧
    ∀ x : Σ v : {x : V // x ∈ X}, Fin (m v.1),
      outDeg H x = ∑ y ∈ G.outN {x.1.1} ∩ X, m y := by
  intro H
  rcases hpos with ⟨v₀, hv₀X, hv₀pos⟩
  refine ⟨⟨⟨⟨v₀, hv₀X⟩, ⟨0, hv₀pos⟩⟩⟩, fiberBlowup_qFree (qFree_induce hQ X), ?_, ?_⟩
  · rw [fiberBlowup_card, Finset.univ_eq_attach, Finset.sum_attach X m]
  · intro x
    rw [fiberBlowup_outDeg]
    refine Finset.sum_bij (fun y _ => y.1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro y hy
      rcases (G.induce X).mem_outN.1 hy with ⟨z, hz, hzy⟩
      rw [Finset.mem_singleton] at hz
      subst hz
      exact Finset.mem_inter.2 ⟨G.mem_outN.2 ⟨x.1.1, Finset.mem_singleton_self _, hzy⟩, y.2⟩
    · intro _ _ _ _ h
      exact Subtype.ext h
    · intro y hy
      rcases Finset.mem_inter.1 hy with ⟨hyO, hyX⟩
      rcases G.mem_outN.1 hyO with ⟨z, hz, hzy⟩
      rw [Finset.mem_singleton] at hz
      subst hz
      refine ⟨⟨y, hyX⟩, ?_, rfl⟩
      exact (G.induce X).mem_outN.2 ⟨x.1, Finset.mem_singleton_self _, hzy⟩

end PuncturedAndFiber

/-! ## Section 2: Continuous Real-Weighted Half-Radius, Second-Moment Order, Radius-2, and Trap-Free Diagonal -/

section RealWeightedHalfRadius

variable {V : Type*} [Fintype V]

/-- **Weighted Second-Moment Order Closure from Half-Radius Ball Growth:**
For any nonempty finite `QFree G q` digraph (`q ≥ 1`) with nonnegative real weights `w` of
positive total weight `W`, if every vertex satisfies `j * δ ≤ w(H_j(o))` for `1 ≤ j ≤ ⌈q/2⌉`,
then `q * δ + (∑ v, (w v) ^ 2) / W ≤ W`. -/
theorem realWeighted_order_secondMoment_of_halfRadius [Nonempty V] (G : Digraph V)
    {q : ℕ} (hq : 1 ≤ q) (hQ : QFree G q)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hW_pos : 0 < totalWeight w)
    {δ : ℝ}
    (hball : ∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 →
      (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j)) :
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w := by
  let k₁ : ℕ := (q + 1) / 2
  let k₂ : ℕ := q / 2
  have hk_sum : k₁ + k₂ = q := by omega
  have hk₁_ge : 1 ≤ k₁ := by omega
  have hk₁_le : k₁ ≤ (q + 1) / 2 := le_rfl
  have hk₂_le : k₂ ≤ (q + 1) / 2 := by omega
  have hpt : ∀ x : V,
      wSet w (puncturedOutBall G x k₁) + wSet w (inBall G x k₂ \ {x}) + w x ≤ totalWeight w := by
    intro x
    have hdisj1 : Disjoint (puncturedOutBall G x k₁) (inBall G x k₂ \ {x}) :=
      disjoint_outBall_sdiff_inBall_sdiff G hQ (by omega) x
    have hdisj2 : Disjoint (puncturedOutBall G x k₁ ∪ (inBall G x k₂ \ {x})) {x} := by
      rw [Finset.disjoint_singleton_right]
      simp [puncturedOutBall]
    unfold totalWeight wSet
    have hunion : ∑ v ∈ (puncturedOutBall G x k₁ ∪ (inBall G x k₂ \ {x})) ∪ {x}, w v ≤
        ∑ v ∈ Finset.univ, w v := Finset.sum_le_univ_sum_of_nonneg hw
    rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, Finset.sum_singleton] at hunion
    exact hunion
  have hsum_le :
      ∑ x : V, w x * (wSet w (puncturedOutBall G x k₁) + wSet w (inBall G x k₂ \ {x}) + w x) ≤
        totalWeight w * totalWeight w := by
    calc
      ∑ x : V, w x * (wSet w (puncturedOutBall G x k₁) + wSet w (inBall G x k₂ \ {x}) + w x)
          ≤ ∑ x : V, w x * totalWeight w :=
            Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hw x)
      _ = totalWeight w * totalWeight w := by
            rw [← Finset.sum_mul]; rfl
  have hsum_eq :
      ∑ x : V, w x * (wSet w (puncturedOutBall G x k₁) + wSet w (inBall G x k₂ \ {x}) + w x) =
        ∑ x : V, w x * (wSet w (puncturedOutBall G x k₁) + wSet w (puncturedOutBall G x k₂)) +
          ∑ x : V, (w x) ^ 2 := by
    have h1 : ∀ x : V,
        w x * (wSet w (puncturedOutBall G x k₁) + wSet w (inBall G x k₂ \ {x}) + w x) =
          w x * wSet w (puncturedOutBall G x k₁) + w x * wSet w (inBall G x k₂ \ {x}) + (w x) ^ 2 := by
      intro x; ring
    have h2 : ∀ x : V,
        w x * (wSet w (puncturedOutBall G x k₁) + wSet w (puncturedOutBall G x k₂)) =
          w x * wSet w (puncturedOutBall G x k₁) + w x * wSet w (puncturedOutBall G x k₂) := by
      intro x; ring
    simp_rw [h1, h2, Finset.sum_add_distrib]
    have hdual := weighted_punctured_outBall_inBall_duality G w k₂
    change ∑ u : V, w u * wSet w (puncturedOutBall G u k₂) =
      ∑ v : V, w v * wSet w (inBall G v k₂ \ {v}) at hdual
    linarith
  have hball_sum : ∀ x : V,
      (q : ℝ) * δ ≤ wSet w (puncturedOutBall G x k₁) + wSet w (puncturedOutBall G x k₂) := by
    intro x
    have h1 : (k₁ : ℝ) * δ ≤ wSet w (puncturedOutBall G x k₁) := hball x k₁ hk₁_ge hk₁_le
    have h2 : (k₂ : ℝ) * δ ≤ wSet w (puncturedOutBall G x k₂) := by
      rcases Nat.eq_zero_or_pos k₂ with hk20 | hk2pos
      · simp [hk20, puncturedOutBall_zero, wSet]
      · exact hball x k₂ hk2pos hk₂_le
    have hq_cast : (q : ℝ) = (k₁ : ℝ) + (k₂ : ℝ) := by exact_mod_cast hk_sum.symm
    rw [hq_cast, add_mul]
    linarith
  have hlower :
      (q : ℝ) * δ * totalWeight w + ∑ x : V, (w x) ^ 2 ≤ totalWeight w * totalWeight w := by
    have hmul_sum :
        (q : ℝ) * δ * totalWeight w ≤
          ∑ x : V, w x * (wSet w (puncturedOutBall G x k₁) + wSet w (puncturedOutBall G x k₂)) := by
      calc
        (q : ℝ) * δ * totalWeight w = ∑ x : V, w x * ((q : ℝ) * δ) := by
          unfold totalWeight wSet
          rw [← Finset.sum_mul, mul_comm]
        _ ≤ ∑ x : V, w x * (wSet w (puncturedOutBall G x k₁) + wSet w (puncturedOutBall G x k₂)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hball_sum x) (hw x)
    linarith
  have hdiv :
      ((q : ℝ) * δ * totalWeight w + ∑ x : V, (w x) ^ 2) / totalWeight w ≤
        (totalWeight w * totalWeight w) / totalWeight w :=
    div_le_div_of_nonneg_right hlower (le_of_lt hW_pos)
  have hW_ne : totalWeight w ≠ 0 := ne_of_gt hW_pos
  have hlhs : ((q : ℝ) * δ * totalWeight w + ∑ x : V, (w x) ^ 2) / totalWeight w =
      (q : ℝ) * δ + (∑ x : V, (w x) ^ 2) / totalWeight w := by
    rw [add_div, mul_div_cancel_right₀ _ hW_ne]
  have hrhs : (totalWeight w * totalWeight w) / totalWeight w = totalWeight w :=
    mul_div_cancel_right₀ _ hW_ne
  linarith

/-- If `∀ v, 1 ≤ w v`, then `1 ≤ (∑ v, (w v)^2) / totalWeight w`, upgrading the second-moment
order bound to `(q : ℝ) * δ + 1 ≤ totalWeight w`. -/
lemma realWeighted_order_add_one_of_secondMoment [Nonempty V] {w : V → ℝ}
    (hw : ∀ v, (1 : ℝ) ≤ w v) {q : ℕ} {δ : ℝ}
    (hsm : (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w) :
    (q : ℝ) * δ + 1 ≤ totalWeight w := by
  have hW_pos : 0 < totalWeight w := by
    have hcard : (Fintype.card V : ℝ) ≤ totalWeight w := by
      simpa [totalWeight] using card_le_wSet_of_one_le (S := Finset.univ) (fun v _ => hw v)
    have hc : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
    linarith
  have hsq : totalWeight w ≤ ∑ v : V, (w v) ^ 2 := by
    unfold totalWeight wSet
    refine Finset.sum_le_sum fun v _ => ?_
    have hv := hw v
    nlinarith
  have hone : 1 ≤ (∑ v : V, (w v) ^ 2) / totalWeight w := by
    rw [le_div_iff₀ hW_pos, one_mul]
    exact hsq
  linarith

/-- Unweighted order closure from half-radius ball growth: `∀ o, ∀ 1 ≤ j ≤ ⌈q/2⌉, j * d ≤ |H_j(o)|`
implies `q * d + 1 ≤ |V|`. -/
theorem card_order_of_halfRadius [Nonempty V] (G : Digraph V) {q d : ℕ}
    (hq : 1 ≤ q) (hQ : QFree G q)
    (hball : ∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 →
      j * d ≤ (puncturedOutBall G o j).card) :
    q * d + 1 ≤ Fintype.card V := by
  have hsm := realWeighted_order_secondMoment_of_halfRadius G hq hQ (w := fun _ => (1 : ℝ))
    (fun _ => by norm_num) (by
      have hc : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
      simpa [totalWeight, wSet] using hc)
    (δ := (d : ℝ)) (fun o j hj1 hjl => by
      have hb : ((j * d : ℕ) : ℝ) ≤ ((puncturedOutBall G o j).card : ℝ) := by
        exact_mod_cast hball o j hj1 hjl
      simpa [wSet] using hb)
  have h1 := realWeighted_order_add_one_of_secondMoment (w := fun _ => (1 : ℝ))
    (fun _ => le_rfl) hsm
  have htot : totalWeight (fun _ : V => (1 : ℝ)) = (Fintype.card V : ℝ) := by
    simp [totalWeight, wSet]
  rw [htot] at h1
  exact_mod_cast (show ((q * d + 1 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) by push_cast; linarith)

/-- **Continuous Real-Weighted Half-Radius & Second-Moment Order Theorem (Simultaneous Induction):**
For any nonempty finite `QFree G q` digraph (`q ≥ 1`), real weights `w : V → ℝ` with `∀ v, 1 ≤ w v`
(completely unbounded `w_max`), and real `0 < δ ≤ ⌊q/2⌋ + 1` satisfying `∀ v, δ ≤ wOutDeg G w v`:
1. `∀ o, ∀ j, 1 ≤ j → j ≤ (q + 1) / 2 → (j : ℝ) * δ ≤ w(H_j(o))`, and
2. `(q : ℝ) * δ + (∑ v, (w v)^2) / W ≤ W` (hence `(q : ℝ) * δ + 1 ≤ W`). -/
private theorem realWeighted_halfRadius_and_order_aux :
    ∀ (n : ℕ) {V : Type*} [Fintype V] [Nonempty V], Fintype.card V = n →
      ∀ (G : Digraph V) {q : ℕ} (_hq : 1 ≤ q) (_hQ : QFree G q)
        {w : V → ℝ} (_hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
        (_hδ_pos : 0 < δ) (_hδ_le : δ ≤ ((q / 2 : ℕ) : ℝ) + 1)
        (_hdeg : ∀ v, δ ≤ wOutDeg G w v),
        (∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 →
          (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j)) ∧
        (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ hcard G q hq hQ w hw δ hδ_pos hδ_le hdeg
    have hball : ∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 →
        (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j) := by
      by_contra hfail
      push Not at hfail
      rcases hfail with ⟨o, j₀, hj₀1, hj₀le, hj₀lt⟩
      have hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ (q + 1) / 2 ∧ wSet w (puncturedOutBall G o j) < (j : ℝ) * δ :=
        ⟨j₀, hj₀1, hj₀le, hj₀lt⟩
      let j := Nat.find hex
      have hj_spec := Nat.find_spec hex
      have hj1 : 1 ≤ j := hj_spec.1
      have hjle : j ≤ (q + 1) / 2 := hj_spec.2.1
      have hjlt : wSet w (puncturedOutBall G o j) < (j : ℝ) * δ := hj_spec.2.2
      have hj_min : ∀ k : ℕ, k < j → (k : ℝ) * δ ≤ wSet w (puncturedOutBall G o k) := by
        intro k hkj
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · simp [puncturedOutBall_zero, wSet]
        · by_contra hlt
          push Not at hlt
          exact Nat.find_min hex hkj ⟨hkpos, le_trans (le_of_lt hkj) hjle, hlt⟩
      have hj2 : 2 ≤ j := by
        by_contra hlt
        have hj_eq : j = 1 := by omega
        rw [hj_eq, puncturedOutBall_one] at hjlt
        have hd1 : δ ≤ wSet w (G.outN {o}) := hdeg o
        simp only [Nat.cast_one, one_mul] at hjlt
        linarith
      have hq2 : 2 ≤ q := by omega
      let X : Finset V := puncturedOutBall G o (j - 1)
      let A : Finset V := outLayer G o (j - 1)
      let L : Finset V := outLayer G o j
      have hHj_eq : wSet w (puncturedOutBall G o j) = wSet w X + wSet w L := by
        have h1 : j = (j - 1) + 1 := by omega
        conv_lhs => rw [h1]
        simpa [X, L, ← h1] using wSet_puncturedOutBall_succ G w o (j - 1)
      have hX_eq : wSet w X = wSet w (puncturedOutBall G o (j - 2)) + wSet w A := by
        have h1 : j - 1 = (j - 2) + 1 := by omega
        dsimp only [X, A]
        conv_lhs => rw [h1]
        simpa [← h1] using wSet_puncturedOutBall_succ G w o (j - 2)
      let b : ℝ := wSet w L
      let v : ℝ := δ - b
      have hb_nn : 0 ≤ b := wSet_nonneg fun x _ => le_trans zero_le_one (hw x)
      have hX_ge : ((j - 1 : ℕ) : ℝ) * δ ≤ wSet w X := hj_min (j - 1) (by omega)
      have hH2_ge : ((j - 2 : ℕ) : ℝ) * δ ≤ wSet w (puncturedOutBall G o (j - 2)) :=
        hj_min (j - 2) (by omega)
      have hj_cast1 : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
        have : j = (j - 1) + 1 := by omega
        exact_mod_cast this
      have hj_cast2 : ((j - 1 : ℕ) : ℝ) = ((j - 2 : ℕ) : ℝ) + 1 := by
        have : j - 1 = (j - 2) + 1 := by omega
        exact_mod_cast this
      have hX_lt : wSet w X < ((j - 1 : ℕ) : ℝ) * δ + v := by
        dsimp only [v, b]
        rw [hj_cast1] at hjlt
        linarith
      have hv_pos : 0 < v := by
        dsimp only [v, b]
        rw [hj_cast1] at hjlt
        linarith
      have hA_lt : wSet w A < δ + v := by
        rw [hj_cast2] at hX_lt
        linarith
      have hA_card_lt : (A.card : ℝ) < δ + v :=
        lt_of_le_of_lt (card_le_wSet_of_one_le fun x _ => hw x) hA_lt
      have hX_out : ∀ u ∈ X, G.outN {u} ⊆ X ∪ L := by
        intro u hu
        have hsub : G.outN {u} ⊆ puncturedOutBall G o j := by
          have h1 : j = (j - 1) + 1 := by omega
          rw [h1]
          exact outN_subset_puncturedOutBall_succ_of_qFree hQ (by omega) hu
        have h1 : j = (j - 1) + 1 := by omega
        rw [h1, puncturedOutBall_succ] at hsub
        simpa [X, L, ← h1] using hsub
      have hP_out : ∀ u ∈ X, u ∉ A → G.outN {u} ⊆ X := by
        intro u hu huA
        have hu_prev : u ∈ puncturedOutBall G o (j - 2) := by
          have h1 : j - 1 = (j - 2) + 1 := by omega
          dsimp only [X] at hu
          rw [h1, puncturedOutBall_succ] at hu
          rcases Finset.mem_union.1 hu with hp | ha
          · exact hp
          · exact absurd (by simpa [A, ← h1] using ha) huA
        have h1 : j - 1 = (j - 2) + 1 := by omega
        dsimp only [X]
        rw [h1]
        exact outN_subset_puncturedOutBall_succ_of_qFree hQ (by omega) hu_prev
      have hA_inX : ∀ u ∈ A, v ≤ wSet w (G.outN {u} ∩ X) := by
        intro u huA
        have huX : u ∈ X := outLayer_subset_puncturedOutBall G o (by omega) le_rfl huA
        have hsub : G.outN {u} ⊆ (G.outN {u} ∩ X) ∪ (G.outN {u} ∩ L) := by
          intro y hy
          rcases Finset.mem_union.1 (hX_out u huX hy) with hyX | hyL
          · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hy, hyX⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hy, hyL⟩)
        have hdisj : Disjoint (G.outN {u} ∩ X) (G.outN {u} ∩ L) :=
          (disjoint_puncturedOutBall_outLayer_succ G o (j - 1)).mono
            Finset.inter_subset_right
            (by
              have h1 : j = (j - 1) + 1 := by omega
              simp [L, ← h1])
        have hsum_ge : wOutDeg G w u ≤ wSet w (G.outN {u} ∩ X) + wSet w (G.outN {u} ∩ L) := by
          unfold wOutDeg wSet
          rw [← Finset.sum_union hdisj]
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => le_trans zero_le_one (hw x))
        have hL_le : wSet w (G.outN {u} ∩ L) ≤ b :=
          wSet_mono Finset.inter_subset_right (fun x _ => le_trans zero_le_one (hw x))
        have hd := hdeg u
        dsimp only [v]
        linarith
      have hA_hasNb : ∀ u : {x : V // x ∈ A}, ∃ y : V, y ∈ G.outN {u.1} ∩ X := by
        intro u
        by_contra hno
        push Not at hno
        have hemp : G.outN {u.1} ∩ X = ∅ := Finset.eq_empty_iff_forall_notMem.2 hno
        have hge := hA_inX u.1 u.2
        rw [hemp] at hge
        simp only [wSet, Finset.sum_empty] at hge
        linarith
      choose f hf using hA_hasNb
      let S : Finset V := Finset.univ.image f
      have hS_sub : S ⊆ X := by
        intro y hy
        rcases Finset.mem_image.1 hy with ⟨u, _, rfl⟩
        exact (Finset.mem_inter.1 (hf u)).2
      have hS_card : S.card ≤ A.card := by
        calc
          S.card ≤ (Finset.univ : Finset {x : V // x ∈ A}).card := Finset.card_image_le
          _ = A.card := by simp
      let w' : {x : V // x ∈ X} → ℝ := fun x => if x.1 ∈ S then w x.1 + b else w x.1
      have hw'_ge : ∀ x : {x : V // x ∈ X}, (1 : ℝ) ≤ w' x := by
        intro x
        dsimp only [w']
        split_ifs <;> linarith [hw x.1]
      have hX_ne : X.Nonempty := by
        have h1 : G.outN {o} ⊆ X := by
          rw [← puncturedOutBall_one]
          exact puncturedOutBall_mono G o (by omega)
        have ho_ne : (G.outN {o}).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hd := hdeg o
          unfold wOutDeg wSet at hd
          rw [hemp, Finset.sum_empty] at hd
          linarith
        exact ho_ne.mono h1
      have : Nonempty {x : V // x ∈ X} := hX_ne.to_subtype
      have hdeg' : ∀ x : {x : V // x ∈ X}, δ ≤ wOutDeg (G.induce X) w' x := by
        intro x
        have hge_w : wSet w (G.outN {x.1} ∩ X) ≤ wOutDeg (G.induce X) w' x := by
          rw [← wOutDeg_induce_eq G X w x]
          unfold wOutDeg wSet
          refine Finset.sum_le_sum fun y _ => ?_
          dsimp only [w']
          split_ifs <;> linarith
        by_cases hxA : x.1 ∈ A
        · let y : V := f ⟨x.1, hxA⟩
          have hy_mem : y ∈ G.outN {x.1} ∩ X := hf ⟨x.1, hxA⟩
          have hyX : y ∈ X := (Finset.mem_inter.1 hy_mem).2
          have hyS : y ∈ S := Finset.mem_image.2 ⟨⟨x.1, hxA⟩, Finset.mem_univ _, rfl⟩
          have hy_out : (⟨y, hyX⟩ : {z : V // z ∈ X}) ∈ (G.induce X).outN {x} := by
            rcases G.mem_outN.1 (Finset.mem_inter.1 hy_mem).1 with ⟨z, hz, hzy⟩
            rw [Finset.mem_singleton] at hz
            have hxy : G.adj x.1 y := hz ▸ hzy
            exact (G.induce X).mem_outN.2 ⟨x, Finset.mem_singleton_self x, hxy⟩
          have hadd_b : wSet w (G.outN {x.1} ∩ X) + b ≤ wOutDeg (G.induce X) w' x := by
            rw [← wOutDeg_induce_eq G X w x]
            unfold wOutDeg wSet
            rw [← Finset.add_sum_erase _ _ hy_out]
            conv_rhs => rw [← Finset.add_sum_erase _ _ hy_out]
            have hhead : w y + b = w' ⟨y, hyX⟩ := by simp [w', hyS]
            have htail : ∑ z ∈ ((G.induce X).outN {x}).erase ⟨y, hyX⟩, w z.1 ≤
                ∑ z ∈ ((G.induce X).outN {x}).erase ⟨y, hyX⟩, w' z := by
              refine Finset.sum_le_sum fun z _ => ?_
              dsimp only [w']
              split_ifs <;> linarith
            linarith
          have hinX := hA_inX x.1 hxA
          dsimp only [v] at hinX
          linarith
        · have hsub := hP_out x.1 x.2 hxA
          have hinter : G.outN {x.1} ∩ X = G.outN {x.1} := Finset.inter_eq_left.2 hsub
          rw [hinter] at hge_w
          exact le_trans (hdeg x.1) hge_w
      have hX_card_lt : Fintype.card {x : V // x ∈ X} < n := by
        rw [Fintype.card_coe, ← hcard]
        exact card_puncturedOutBall_lt_univ G o (j - 1)
      have hIH := ih (Fintype.card {x : V // x ∈ X}) hX_card_lt rfl (G.induce X) hq
        (qFree_induce hQ X) hw'_ge hδ_pos hδ_le hdeg'
      have hW'_ge : (q : ℝ) * δ + 1 ≤ totalWeight w' :=
        realWeighted_order_add_one_of_secondMoment hw'_ge hIH.2
      have hW'_eq : totalWeight w' = wSet w X + (S.card : ℝ) * b := by
        unfold totalWeight wSet
        have hsplit : ∀ x : {z : V // z ∈ X}, w' x = w x.1 + if x.1 ∈ S then b else 0 := by
          intro x; dsimp only [w']; split_ifs <;> ring
        simp_rw [hsplit, Finset.sum_add_distrib]
        have h1 : ∑ x : {z : V // z ∈ X}, w x.1 = ∑ x ∈ X, w x := by
          rw [Finset.univ_eq_attach, Finset.sum_attach X w]
        have h2 : ∑ x : {z : V // z ∈ X}, (if x.1 ∈ S then b else 0) = (S.card : ℝ) * b := by
          rw [Finset.univ_eq_attach, Finset.sum_attach X (fun z => if z ∈ S then b else 0),
            Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
          have hfilt : X.filter (· ∈ S) = S := by
            ext z
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨hS_sub h, h⟩⟩
          rw [hfilt]
        rw [h1, h2]
      have hS_card_le : (S.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hS_card
      have hW'_lt : totalWeight w' < (((j - 1 : ℕ) : ℝ) + δ) * δ + v - v ^ 2 := by
        have hAb : (S.card : ℝ) * b ≤ (δ + v) * b :=
          mul_le_mul_of_nonneg_right (le_trans hS_card_le (le_of_lt hA_card_lt)) hb_nn
        have hb_eq : b = δ - v := by dsimp only [v]; ring
        rw [hb_eq] at hAb
        rw [hW'_eq]
        nlinarith
      have hj_delta_le : ((j - 1 : ℕ) : ℝ) + δ ≤ (q : ℝ) := by
        have hnat : (j - 1) + (q / 2 + 1) ≤ q := by omega
        have hcast : ((j - 1 : ℕ) : ℝ) + (((q / 2 : ℕ) : ℝ) + 1) ≤ (q : ℝ) := by
          exact_mod_cast hnat
        linarith
      have hquad : v - v ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (v - 1 / 2)]
      nlinarith
    have hW_pos : 0 < totalWeight w := by
      have hcard_le : (Fintype.card V : ℝ) ≤ totalWeight w := by
        simpa [totalWeight] using card_le_wSet_of_one_le (S := Finset.univ) (fun v _ => hw v)
      have hc : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos (α := V)
      linarith
    exact ⟨hball, realWeighted_order_secondMoment_of_halfRadius G hq hQ
      (fun v => le_trans zero_le_one (hw v)) hW_pos hball⟩

/-- **Continuous Real-Weighted Half-Radius Ball Growth (`δ ≤ ⌊q/2⌋ + 1`, Unbounded `w_max`):**
Every vertex `o` in a nonempty finite `QFree G q` digraph (`q ≥ 1`) with `w v ≥ 1` and
`wOutDeg G w v ≥ δ` (`0 < δ ≤ ⌊q/2⌋ + 1`) satisfies `j * δ ≤ w(H_j(o))` for `1 ≤ j ≤ ⌈q/2⌉`. -/
theorem realWeighted_halfRadius_ball_growth [Nonempty V] (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q / 2 : ℕ) : ℝ) + 1)
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    ∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 →
      (j : ℝ) * δ ≤ wSet w (puncturedOutBall G o j) :=
  (realWeighted_halfRadius_and_order_aux (Fintype.card V) rfl G hq hQ hw hδ_pos hδ_le hdeg).1

/-- **Continuous Real-Weighted Second-Moment Order Theorem (`δ ≤ ⌊q/2⌋ + 1`, Unbounded `w_max`):**
Under `w v ≥ 1` and `wOutDeg G w v ≥ δ` (`0 < δ ≤ ⌊q/2⌋ + 1`),
`q * δ + (∑ v, (w v) ^ 2) / W ≤ W`. -/
theorem realWeighted_girth_order_secondMoment [Nonempty V] (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q / 2 : ℕ) : ℝ) + 1)
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (q : ℝ) * δ + (∑ v : V, (w v) ^ 2) / totalWeight w ≤ totalWeight w :=
  (realWeighted_halfRadius_and_order_aux (Fintype.card V) rfl G hq hQ hw hδ_pos hδ_le hdeg).2

/-- **Continuous Real-Weighted Order Corollary (`δ ≤ ⌊q/2⌋ + 1`):** `q * δ + 1 ≤ W`. -/
theorem realWeighted_girth_order_add_one [Nonempty V] (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q / 2 : ℕ) : ℝ) + 1)
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    (q : ℝ) * δ + 1 ≤ totalWeight w :=
  realWeighted_order_add_one_of_secondMoment hw
    (realWeighted_girth_order_secondMoment G hq hQ hw hδ_pos hδ_le hdeg)

/-- **Unweighted Sparse-Wedge Half-Radius Ball Growth (`2 * d - 2 ≤ q`):**
Direct `w ≡ 1` specialization of `realWeighted_halfRadius_ball_growth`. -/
theorem unweighted_halfRadius_ball_growth [Nonempty V] (G : Digraph V) {q d : ℕ}
    (hq : 1 ≤ q) (hd : 1 ≤ d) (hQ : QFree G q) (h2d : 2 * d - 2 ≤ q)
    (hdeg : ∀ v : V, d ≤ outDeg G v) :
    ∀ o : V, ∀ j : ℕ, 1 ≤ j → j ≤ (q + 1) / 2 →
      j * d ≤ (puncturedOutBall G o j).card := by
  intro o j hj1 hjl
  have hδ_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hδ_le : (d : ℝ) ≤ ((q / 2 : ℕ) : ℝ) + 1 := by
    have : d ≤ q / 2 + 1 := by omega
    exact_mod_cast this
  have hdeg_w : ∀ v : V, (d : ℝ) ≤ wOutDeg G (fun _ => (1 : ℝ)) v := by
    intro v
    have hv : (d : ℝ) ≤ (outDeg G v : ℝ) := by exact_mod_cast hdeg v
    simpa [wOutDeg, wSet, outDeg] using hv
  have h := realWeighted_halfRadius_ball_growth G hq hQ (w := fun _ => (1 : ℝ))
    (fun _ => le_rfl) hδ_pos hδ_le hdeg_w o j hj1 hjl
  have hcast : ((j * d : ℕ) : ℝ) ≤ ((puncturedOutBall G o j).card : ℝ) := by
    simpa [wSet, Nat.cast_mul] using h
  exact_mod_cast hcast

/-- **Continuous Real-Weighted Radius-2 Ball Growth (`q ≥ 2`, Real `0 < δ ≤ q`, Unbounded `w_max`):**
In any finite `QFree G q` digraph (`q ≥ 2`) with `w v ≥ 1` and `wOutDeg G w v ≥ δ` (`0 < δ ≤ q`),
every vertex `o` satisfies `2 * δ ≤ w(H_2(o))` via exact unique-internal-neighbor cancellation. -/
theorem realWeighted_radius_two_ball_growth (G : Digraph V) {q : ℕ}
    (hq : 2 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ (q : ℝ))
    (hdeg : ∀ v, δ ≤ wOutDeg G w v) :
    ∀ o : V, 2 * δ ≤ wSet w (puncturedOutBall G o 2) := by
  intro o
  by_contra hlt
  push Not at hlt
  let L₁ : Finset V := outLayer G o 1
  let L₂ : Finset V := outLayer G o 2
  have hL₁_eq : L₁ = G.outN {o} := outLayer_one G o
  have hH₂_eq : wSet w (puncturedOutBall G o 2) = wSet w L₁ + wSet w L₂ := by
    have h := wSet_puncturedOutBall_succ G w o 1
    rw [puncturedOutBall_one] at h
    simpa [L₁, L₂, hL₁_eq] using h
  have hL₁_ge : δ ≤ wSet w L₁ := by
    rw [hL₁_eq]
    exact hdeg o
  have hL₂_nn : 0 ≤ wSet w L₂ := wSet_nonneg fun x _ => le_trans zero_le_one (hw x)
  have hL₂_lt : wSet w L₂ < δ := by linarith
  have hL₁_lt : wSet w L₁ < 2 * (q : ℝ) := by linarith
  have hL₁_card_lt : L₁.card < 2 * q := by
    have hc : (L₁.card : ℝ) < ((2 * q : ℕ) : ℝ) := by
      have := lt_of_le_of_lt (card_le_wSet_of_one_le fun x _ => hw x) hL₁_lt
      simpa [Nat.cast_mul] using this
    exact_mod_cast hc
  have hL₁_ne : L₁.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp] at hL₁_ge
    simp only [wSet, Finset.sum_empty] at hL₁_ge
    linarith
  have hL₁_out : ∀ u ∈ L₁, G.outN {u} ⊆ L₁ ∪ L₂ := by
    intro u hu
    have hu1 : u ∈ puncturedOutBall G o 1 := by
      rw [puncturedOutBall_one, ← hL₁_eq]; exact hu
    have hsub := outN_subset_puncturedOutBall_succ_of_qFree hQ (by omega) hu1
    rw [puncturedOutBall_succ, puncturedOutBall_one, ← hL₁_eq] at hsub
    exact hsub
  have hL₁_in : ∀ u ∈ L₁, (G.outN {u} ∩ L₁).Nonempty := by
    intro u hu
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsubL₂ : G.outN {u} ⊆ L₂ := by
      intro y hy
      rcases Finset.mem_union.1 (hL₁_out u hu hy) with hy1 | hy2
      · exfalso
        have : y ∈ G.outN {u} ∩ L₁ := Finset.mem_inter.2 ⟨hy, hy1⟩
        rw [hemp] at this
        exact Finset.notMem_empty y this
      · exact hy2
    have hle : wOutDeg G w u ≤ wSet w L₂ :=
      wSet_mono hsubL₂ (fun x _ => le_trans zero_le_one (hw x))
    linarith [hdeg u]
  have : Nonempty {x : V // x ∈ L₁} := hL₁_ne.to_subtype
  have hSF : (G.induce L₁).SinkFree := by
    intro ⟨u, hu⟩
    rcases hL₁_in u hu with ⟨y, hy⟩
    rcases Finset.mem_inter.1 hy with ⟨hyO, hy1⟩
    rcases G.mem_outN.1 hyO with ⟨z, hz, hzy⟩
    rw [Finset.mem_singleton] at hz
    exact ⟨⟨y, hy1⟩, hz ▸ hzy⟩
  have hL₁_card_gt : q < L₁.card := by
    have h := qFree_lt_card_of_sinkFree (G.induce L₁) hSF (qFree_induce hQ L₁)
    rwa [Fintype.card_coe] at h
  have hex_deg1 : ∃ u ∈ L₁, (G.outN {u} ∩ L₁).card ≤ 1 := by
    by_contra hall
    push Not at hall
    have hdeg2 : ∀ u : {x : V // x ∈ L₁}, 2 ≤ outDeg (G.induce L₁) u := by
      intro u
      rw [outN_induce_card]
      have := hall u.1 u.2
      omega
    have h2q := exact_minOutDeg_two_qFree_bound (G.induce L₁) hdeg2 (qFree_induce hQ L₁)
    rw [Fintype.card_coe] at h2q
    omega
  rcases hex_deg1 with ⟨u, hu, hu_le1⟩
  have hu_pos : 1 ≤ (G.outN {u} ∩ L₁).card := Finset.card_pos.2 (hL₁_in u hu)
  have hu_eq1 : (G.outN {u} ∩ L₁).card = 1 := by omega
  rcases Finset.card_eq_one.1 hu_eq1 with ⟨u', hu'_eq⟩
  have hu'_mem : u' ∈ L₁ := by
    have : u' ∈ G.outN {u} ∩ L₁ := hu'_eq ▸ Finset.mem_singleton_self u'
    exact (Finset.mem_inter.1 this).2
  have hL₁_w_ge : w u' + (q : ℝ) ≤ wSet w L₁ := by
    have h1 : wSet w L₁ = w u' + wSet w (L₁.erase u') := by
      unfold wSet
      exact (Finset.add_sum_erase L₁ w hu'_mem).symm
    have h2 : ((L₁.erase u').card : ℝ) ≤ wSet w (L₁.erase u') :=
      card_le_wSet_of_one_le fun x _ => hw x
    have h3 : q ≤ (L₁.erase u').card := by
      rw [Finset.card_erase_of_mem hu'_mem]
      omega
    have h3r : (q : ℝ) ≤ ((L₁.erase u').card : ℝ) := by exact_mod_cast h3
    linarith
  have hL₂_w_ge : δ - w u' ≤ wSet w L₂ := by
    have hsub : G.outN {u} ⊆ (G.outN {u} ∩ L₁) ∪ (G.outN {u} ∩ L₂) := by
      intro y hy
      rcases Finset.mem_union.1 (hL₁_out u hu hy) with hy1 | hy2
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hy, hy1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.2 ⟨hy, hy2⟩)
    have hdisj : Disjoint (G.outN {u} ∩ L₁) (G.outN {u} ∩ L₂) :=
      (outLayer_disjoint G o (by decide : 1 ≠ 2)).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hsum : wOutDeg G w u ≤ wSet w (G.outN {u} ∩ L₁) + wSet w (G.outN {u} ∩ L₂) := by
      unfold wOutDeg wSet
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => le_trans zero_le_one (hw x))
    have h1 : wSet w (G.outN {u} ∩ L₁) = w u' := by
      rw [hu'_eq]; simp [wSet]
    have h2 : wSet w (G.outN {u} ∩ L₂) ≤ wSet w L₂ :=
      wSet_mono Finset.inter_subset_right (fun x _ => le_trans zero_le_one (hw x))
    linarith [hdeg u]
  linarith

/-- Unweighted radius-2 ball growth for all `q ≥ 2` and `1 ≤ d ≤ q`. -/
theorem unweighted_radius_two_ball_growth (G : Digraph V) {q d : ℕ}
    (hq : 2 ≤ q) (hd : 1 ≤ d) (hdq : d ≤ q) (hQ : QFree G q)
    (hdeg : ∀ v : V, d ≤ outDeg G v) :
    ∀ o : V, 2 * d ≤ (puncturedOutBall G o 2).card := by
  intro o
  have h := realWeighted_radius_two_ball_growth G hq hQ (w := fun _ => (1 : ℝ))
    (fun _ => le_rfl) (δ := (d : ℝ)) (by exact_mod_cast (show 0 < d by omega))
    (by exact_mod_cast hdq)
    (fun v => by
      have hv : (d : ℝ) ≤ (outDeg G v : ℝ) := by exact_mod_cast hdeg v
      simpa [wOutDeg, wSet, outDeg] using hv) o
  have hcast : ((2 * d : ℕ) : ℝ) ≤ ((puncturedOutBall G o 2).card : ℝ) := by
    simpa [wSet, Nat.cast_mul] using h
  exact_mod_cast hcast

/-- **Continuous Real-Weighted Trap-Free Diagonal Lemma (`δ ≤ q`, All Real `v > 0`):**
In a `QFree G q` digraph (`q ≥ 1`) with `w v ≥ 1` and real `δ ≤ q`, if `w(A) < δ + v` (`v > 0`)
and any nonempty `U ⊆ A` with internal out-weight `≥ v` (when `v ≥ 1`) satisfies `q * v + 1 ≤ w(U)`,
then NO nonempty subset `U ⊆ A` can satisfy `∀ u ∈ U, v ≤ w(O_U(u))`. -/
theorem realWeighted_trap_free_diagonal (G : Digraph V) {q : ℕ}
    (hq : 1 ≤ q) (hQ : QFree G q) {w : V → ℝ} (hw : ∀ x, (1 : ℝ) ≤ w x)
    {δ v : ℝ} (hδ_le : δ ≤ (q : ℝ)) (hv_pos : 0 < v)
    {A : Finset V} (hA : wSet w A < δ + v)
    (hord : 1 ≤ v → ∀ U : Finset V, U ⊆ A → U.Nonempty →
      (∀ u ∈ U, v ≤ wSet w (G.outN {u} ∩ U)) → (q : ℝ) * v + 1 ≤ wSet w U) :
    ∀ U : Finset V, U ⊆ A → U.Nonempty → ¬ ∀ u ∈ U, v ≤ wSet w (G.outN {u} ∩ U) := by
  intro U hUA hUne htrap
  have hU_le_A : wSet w U ≤ wSet w A :=
    wSet_mono hUA (fun x _ => le_trans zero_le_one (hw x))
  by_cases hv1 : 1 ≤ v
  · have hqU : (q : ℝ) * v + 1 ≤ wSet w U := hord hv1 U hUA hUne htrap
    have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    nlinarith
  · push Not at hv1
    have : Nonempty {x : V // x ∈ U} := hUne.to_subtype
    have hSF : (G.induce U).SinkFree := by
      intro ⟨u, hu⟩
      have hne : (G.outN {u} ∩ U).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have hge := htrap u hu
        rw [hemp] at hge
        simp only [wSet, Finset.sum_empty] at hge
        linarith
      rcases hne with ⟨y, hy⟩
      rcases Finset.mem_inter.1 hy with ⟨hyO, hyU⟩
      rcases G.mem_outN.1 hyO with ⟨z, hz, hzy⟩
      rw [Finset.mem_singleton] at hz
      exact ⟨⟨y, hyU⟩, hz ▸ hzy⟩
    have hcard : q + 1 ≤ U.card := by
      have h := qFree_lt_card_of_sinkFree (G.induce U) hSF (qFree_induce hQ U)
      rw [Fintype.card_coe] at h
      omega
    have hU_ge : (q : ℝ) + 1 ≤ wSet w U := by
      have hc : ((q + 1 : ℕ) : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hcard
      have hwU := card_le_wSet_of_one_le (S := U) (fun x _ => hw x)
      push_cast at hc
      linarith
    linarith

end RealWeightedHalfRadius

/-! ## Section 3: Linear Orderings, Oracle-Driven Degenerate Peeling, Reachability & Topological Prefixes -/

section PeelingAndPrefixes

variable {V : Type*}

/-- Elements strictly earlier than position `i` in a linear ordering `e : Fin Y.card ≃ {y // y ∈ Y}`. -/
def earlierSet (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y}) (i : Fin Y.card) : Finset V :=
  ((Finset.univ : Finset (Fin Y.card)).filter (· < i)).map
    ⟨fun j => (e j).1, fun _ _ h => e.injective (Subtype.ext h)⟩

/-- Elements strictly later than position `i` in a linear ordering `e : Fin Y.card ≃ {y // y ∈ Y}`. -/
def laterSet (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y}) (i : Fin Y.card) : Finset V :=
  ((Finset.univ : Finset (Fin Y.card)).filter (i < ·)).map
    ⟨fun j => (e j).1, fun _ _ h => e.injective (Subtype.ext h)⟩

/-- Prefix of the first `m` elements in a linear ordering `e : Fin Y.card ≃ {y // y ∈ Y}`. -/
def prefixSet (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y}) (m : ℕ) : Finset V :=
  ((Finset.univ : Finset (Fin Y.card)).filter (fun j => j.val < m)).map
    ⟨fun j => (e j).1, fun _ _ h => e.injective (Subtype.ext h)⟩

/-- Suffix of elements at index `≥ m` in a linear ordering `e : Fin Y.card ≃ {y // y ∈ Y}`. -/
def suffixSet (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y}) (m : ℕ) : Finset V :=
  ((Finset.univ : Finset (Fin Y.card)).filter (fun j => m ≤ j.val)).map
    ⟨fun j => (e j).1, fun _ _ h => e.injective (Subtype.ext h)⟩

lemma mem_earlierSet {Y : Finset V} {e : Fin Y.card ≃ {y : V // y ∈ Y}} {i : Fin Y.card} {z : V} :
    z ∈ earlierSet Y e i ↔ ∃ j : Fin Y.card, j < i ∧ (e j).1 = z := by
  simp only [earlierSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

lemma mem_laterSet {Y : Finset V} {e : Fin Y.card ≃ {y : V // y ∈ Y}} {i : Fin Y.card} {z : V} :
    z ∈ laterSet Y e i ↔ ∃ j : Fin Y.card, i < j ∧ (e j).1 = z := by
  simp only [laterSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

lemma mem_prefixSet {Y : Finset V} {e : Fin Y.card ≃ {y : V // y ∈ Y}} {m : ℕ} {z : V} :
    z ∈ prefixSet Y e m ↔ ∃ j : Fin Y.card, j.val < m ∧ (e j).1 = z := by
  simp only [prefixSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

lemma mem_suffixSet {Y : Finset V} {e : Fin Y.card ≃ {y : V // y ∈ Y}} {m : ℕ} {z : V} :
    z ∈ suffixSet Y e m ↔ ∃ j : Fin Y.card, m ≤ j.val ∧ (e j).1 = z := by
  simp only [suffixSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

lemma earlierSet_subset (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y}) (i : Fin Y.card) :
    earlierSet Y e i ⊆ Y := by
  intro z hz
  rcases mem_earlierSet.1 hz with ⟨j, _, rfl⟩
  exact (e j).2

lemma laterSet_subset (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y}) (i : Fin Y.card) :
    laterSet Y e i ⊆ Y := by
  intro z hz
  rcases mem_laterSet.1 hz with ⟨j, _, rfl⟩
  exact (e j).2

lemma prefixSet_subset (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y}) (m : ℕ) :
    prefixSet Y e m ⊆ Y := by
  intro z hz
  rcases mem_prefixSet.1 hz with ⟨j, _, rfl⟩
  exact (e j).2

lemma suffixSet_subset (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y}) (m : ℕ) :
    suffixSet Y e m ⊆ Y := by
  intro z hz
  rcases mem_suffixSet.1 hz with ⟨j, _, rfl⟩
  exact (e j).2

lemma disjoint_earlierSet_laterSet (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y})
    (i : Fin Y.card) :
    Disjoint (earlierSet Y e i) (laterSet Y e i) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rcases mem_earlierSet.1 hz1 with ⟨j1, hj1, rfl⟩
  rcases mem_laterSet.1 hz2 with ⟨j2, hj2, hEq⟩
  have hj : j2 = j1 := e.injective (Subtype.ext hEq)
  subst hj
  exact lt_asymm hj1 hj2

lemma outN_inter_eq_earlier_union_later [Fintype V] (G : Digraph V) (Y : Finset V)
    (e : Fin Y.card ≃ {y : V // y ∈ Y}) (i : Fin Y.card) :
    G.outN {(e i).1} ∩ Y =
      (G.outN {(e i).1} ∩ earlierSet Y e i) ∪ (G.outN {(e i).1} ∩ laterSet Y e i) := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_union, mem_earlierSet, mem_laterSet]
  constructor
  · rintro ⟨hzO, hzY⟩
    let j := e.symm ⟨z, hzY⟩
    have hjz : (e j).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzY⟩)
    rcases lt_trichotomy j i with hlt | rfl | hgt
    · exact Or.inl ⟨hzO, j, hlt, hjz⟩
    · exfalso
      rcases G.mem_outN.1 hzO with ⟨a, ha, haz⟩
      rw [Finset.mem_singleton] at ha
      exact G.loopless (e j).1 (by rw [ha] at haz; rwa [← hjz] at haz)
    · exact Or.inr ⟨hzO, j, hgt, hjz⟩
  · rintro (⟨hzO, j, _, rfl⟩ | ⟨hzO, j, _, rfl⟩)
    · exact ⟨hzO, (e j).2⟩
    · exact ⟨hzO, (e j).2⟩

lemma card_outN_inter_eq_earlier_add_later [Fintype V] (G : Digraph V) (Y : Finset V)
    (e : Fin Y.card ≃ {y : V // y ∈ Y}) (i : Fin Y.card) :
    (G.outN {(e i).1} ∩ Y).card =
      (G.outN {(e i).1} ∩ earlierSet Y e i).card + (G.outN {(e i).1} ∩ laterSet Y e i).card := by
  rw [outN_inter_eq_earlier_union_later G Y e i, Finset.card_union_of_disjoint]
  exact (disjoint_earlierSet_laterSet Y e i).mono Finset.inter_subset_right Finset.inter_subset_right

lemma wSet_outN_inter_eq_earlier_add_later [Fintype V] (G : Digraph V) (w : V → ℝ) (Y : Finset V)
    (e : Fin Y.card ≃ {y : V // y ∈ Y}) (i : Fin Y.card) :
    wSet w (G.outN {(e i).1} ∩ Y) =
      wSet w (G.outN {(e i).1} ∩ earlierSet Y e i) + wSet w (G.outN {(e i).1} ∩ laterSet Y e i) := by
  unfold wSet
  rw [outN_inter_eq_earlier_union_later G Y e i, Finset.sum_union]
  exact (disjoint_earlierSet_laterSet Y e i).mono Finset.inter_subset_right Finset.inter_subset_right

lemma prefixSet_card (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y}) {m : ℕ} (hm : m ≤ Y.card) :
    (prefixSet Y e m).card = m := by
  unfold prefixSet
  rw [Finset.card_map]
  have hbij : ((Finset.univ : Finset (Fin Y.card)).filter (fun j => j.val < m)).card =
      (Finset.range m).card := by
    refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_range.2 (Finset.mem_filter.1 hj).2
    · intro _ _ _ _ h
      exact Fin.ext h
    · intro k hk
      have hkm : k < m := Finset.mem_range.1 hk
      refine ⟨⟨k, lt_of_lt_of_le hkm hm⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkm⟩, rfl⟩
  rw [hbij, Finset.card_range]

lemma sdiff_prefixSet_eq_suffixSet (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y}) (m : ℕ) :
    Y \ prefixSet Y e m = suffixSet Y e m := by
  ext z
  simp only [Finset.mem_sdiff, mem_prefixSet, mem_suffixSet]
  constructor
  · rintro ⟨hzY, hnot⟩
    let j := e.symm ⟨z, hzY⟩
    have hjz : (e j).1 = z := congrArg Subtype.val (e.apply_symm_apply ⟨z, hzY⟩)
    refine ⟨j, ?_, hjz⟩
    by_contra hlt
    exact hnot ⟨j, by omega, hjz⟩
  · rintro ⟨j, hjm, rfl⟩
    refine ⟨(e j).2, ?_⟩
    rintro ⟨j', hj'm, hEq⟩
    have hjj' : j' = j := e.injective (Subtype.ext hEq)
    subst hjj'
    omega

lemma suffixSet_zero (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y}) :
    suffixSet Y e 0 = Y := by
  rw [← sdiff_prefixSet_eq_suffixSet]
  have hp0 : prefixSet Y e 0 = ∅ := by
    ext z; simp [mem_prefixSet]
  rw [hp0, Finset.sdiff_empty]

lemma suffixSet_card_eq_empty (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y}) :
    suffixSet Y e Y.card = ∅ := by
  ext z
  simp only [mem_suffixSet, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro j hj
  exact absurd hj (not_le_of_gt j.isLt)

lemma prefixSet_succ (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y}) {m : ℕ}
    (hm : m < Y.card) :
    prefixSet Y e (m + 1) = insert (e ⟨m, hm⟩).1 (prefixSet Y e m) := by
  ext z
  simp only [mem_prefixSet, Finset.mem_insert]
  constructor
  · rintro ⟨j, hjm, rfl⟩
    by_cases hjeq : j.val = m
    · left
      have : j = ⟨m, hm⟩ := Fin.ext hjeq
      rw [this]
    · right
      exact ⟨j, by omega, rfl⟩
  · rintro (rfl | ⟨j, hjm, rfl⟩)
    · exact ⟨⟨m, hm⟩, by simp, rfl⟩
    · exact ⟨j, by omega, rfl⟩

lemma notMem_prefixSet_at (Y : Finset V) (e : Fin Y.card ≃ {y : V // y ∈ Y}) {m : ℕ}
    (hm : m < Y.card) :
    (e ⟨m, hm⟩).1 ∉ prefixSet Y e m := by
  intro h
  rcases mem_prefixSet.1 h with ⟨j, hjm, hEq⟩
  have hjj : j = ⟨m, hm⟩ := e.injective (Subtype.ext hEq)
  subst hjj
  simp at hjm

/-- **Generic Greedy Peeling Order Builder:**
Given any predicate `P : Finset V → V → Prop` such that every nonempty subset `S ⊆ Y` contains
a vertex `y ∈ S` satisfying `P S y`, produces a linear ordering `e : Fin Y.card ≃ {y // y ∈ Y}`
such that every `i : Fin Y.card` satisfies `P (insert (e i).1 (laterSet Y e i)) (e i).1`. -/
theorem exists_peelingOrder_of_step (Y : Finset V) (P : Finset V → V → Prop)
    (hstep : ∀ S : Finset V, S ⊆ Y → S.Nonempty → ∃ y ∈ S, P S y) :
    ∃ e : Fin Y.card ≃ {y : V // y ∈ Y},
      ∀ i : Fin Y.card, P (insert (e i).1 (laterSet Y e i)) (e i).1 := by
  suffices h : ∀ (n : ℕ) (S : Finset V), S.card = n →
      (∀ T : Finset V, T ⊆ S → T.Nonempty → ∃ y ∈ T, P T y) →
      ∃ e : Fin S.card ≃ {y : V // y ∈ S},
        ∀ i : Fin S.card, P (insert (e i).1 (laterSet S e i)) (e i).1 by
    exact h Y.card Y rfl hstep
  intro n
  induction n with
  | zero =>
    intro S hSc _
    refine ⟨{
      toFun := fun i => Fin.elim0 (hSc ▸ i)
      invFun := fun y => by
        exfalso
        have : S = ∅ := Finset.card_eq_zero.1 hSc
        rw [this] at y
        exact Finset.notMem_empty y.1 y.2
      left_inv := fun i => Fin.elim0 (hSc ▸ i)
      right_inv := fun y => by
        exfalso
        have : S = ∅ := Finset.card_eq_zero.1 hSc
        rw [this] at y
        exact Finset.notMem_empty y.1 y.2
    }, fun i => Fin.elim0 (hSc ▸ i)⟩
  | succ k ih =>
    intro S hSc hs
    have hSne : S.Nonempty := Finset.card_pos.1 (by omega)
    rcases hs S Subset.rfl hSne with ⟨y₀, hy₀S, hPy₀⟩
    let S' : Finset V := S.erase y₀
    have hS'c : S'.card = k := by
      rw [Finset.card_erase_of_mem hy₀S, hSc]; omega
    rcases ih S' hS'c (fun T hT hTne => hs T (hT.trans (Finset.erase_subset y₀ S)) hTne)
      with ⟨e', he'⟩
    have hcard_eq : S.card = S'.card + 1 := by omega
    let castFin : Fin S.card ≃ Fin (S'.card + 1) := finCongr hcard_eq
    let toF : Fin (S'.card + 1) → {y : V // y ∈ S} :=
      Fin.cases ⟨y₀, hy₀S⟩ (fun j => ⟨(e' j).1, Finset.mem_of_mem_erase (e' j).2⟩)
    let invF : {y : V // y ∈ S} → Fin (S'.card + 1) := fun y =>
      if h : y.1 = y₀ then 0 else (e'.symm ⟨y.1, Finset.mem_erase.2 ⟨h, y.2⟩⟩).succ
    let e0 : Fin (S'.card + 1) ≃ {y : V // y ∈ S} :=
      { toFun := toF
        invFun := invF
        left_inv := fun j => by
          refine Fin.cases ?_ ?_ j
          · simp [toF, invF]
          · intro j'
            have hne : (e' j').1 ≠ y₀ := (Finset.mem_erase.1 (e' j').2).1
            simp [toF, invF, hne]
        right_inv := fun y => by
          dsimp only [toF, invF]
          split_ifs with h
          · exact Subtype.ext h.symm
          · simp }
    let e : Fin S.card ≃ {y : V // y ∈ S} := castFin.trans e0
    refine ⟨e, fun i => ?_⟩
    let i' : Fin (S'.card + 1) := castFin i
    have hi_eq : i = castFin.symm i' := (castFin.symm_apply_apply i).symm
    rw [hi_eq]
    have he_cast : ∀ a : Fin (S'.card + 1), e (castFin.symm a) = e0 a := fun a => by
      simp [e]
    refine Fin.cases ?_ ?_ i'
    · have h0 : (e (castFin.symm 0)).1 = y₀ := by simp [he_cast, e0, toF]
      have hlat : insert (e (castFin.symm 0)).1 (laterSet S e (castFin.symm 0)) = S := by
        rw [h0]
        ext z
        simp only [Finset.mem_insert, mem_laterSet]
        constructor
        · rintro (rfl | ⟨j, _, rfl⟩)
          · exact hy₀S
          · exact (e j).2
        · intro hzS
          by_cases hz : z = y₀
          · exact Or.inl hz
          · right
            let j' := e'.symm ⟨z, Finset.mem_erase.2 ⟨hz, hzS⟩⟩
            refine ⟨castFin.symm j'.succ, ?_, ?_⟩
            · show (castFin.symm (0 : Fin (S'.card + 1))).val < (castFin.symm j'.succ).val
              simp [castFin]
            · simp [he_cast, e0, toF, j']
      rw [hlat, h0]
      exact hPy₀
    · intro j'
      have hj_val : (e (castFin.symm j'.succ)).1 = (e' j').1 := by simp [he_cast, e0, toF]
      have hlat : laterSet S e (castFin.symm j'.succ) = laterSet S' e' j' := by
        ext z
        simp only [mem_laterSet]
        constructor
        · rintro ⟨a, hlt, rfl⟩
          have hlt' : j'.succ < castFin a := by
            show j'.succ.val < (castFin a).val
            have h1 : (castFin.symm j'.succ).val < a.val := hlt
            simpa [castFin] using h1
          obtain ⟨b, hb⟩ : ∃ b : Fin S'.card, b.succ = castFin a :=
            (Fin.exists_succ_eq (x := castFin a)).2
              (by intro h0; rw [h0] at hlt'; exact Fin.not_lt_zero _ hlt')
          have ha : a = castFin.symm b.succ := by rw [hb, castFin.symm_apply_apply]
          refine ⟨b, ?_, ?_⟩
          · rw [← hb] at hlt'; exact Fin.succ_lt_succ_iff.1 hlt'
          · rw [ha, he_cast]; simp [e0, toF]
        · rintro ⟨b, hlt, rfl⟩
          refine ⟨castFin.symm b.succ, ?_, ?_⟩
          · show (castFin.symm j'.succ).val < (castFin.symm b.succ).val
            have h1 : j'.succ.val < b.succ.val := Fin.succ_lt_succ_iff.2 hlt
            simpa [castFin] using h1
          · simp [he_cast, e0, toF]
      rw [hlat, hj_val]
      exact he' j'

/-- **Oracle-Driven Unweighted Degenerate Peeling Order:**
Given an order-bound oracle on nonempty subsets `S ⊆ Y` (if every `u ∈ S` has internal out-degree
`≥ r + 1` in `S`, then `|S| > |Y|`), produces a linear ordering `e` of `Y` where every vertex has
at most `r` later out-neighbors in `Y`. -/
theorem exists_degenerateOrder_unweighted [Fintype V] (G : Digraph V) (Y : Finset V) (r : ℕ)
    (horacle : ∀ S : Finset V, S ⊆ Y → S.Nonempty →
      (∀ u ∈ S, r + 1 ≤ (G.outN {u} ∩ S).card) → Y.card < S.card) :
    ∃ e : Fin Y.card ≃ {y : V // y ∈ Y},
      ∀ i : Fin Y.card, (G.outN {(e i).1} ∩ laterSet Y e i).card ≤ r := by
  have hstep : ∀ S : Finset V, S ⊆ Y → S.Nonempty →
      ∃ y ∈ S, (G.outN {y} ∩ S).card ≤ r := by
    intro S hSY hSne
    by_contra hno
    push Not at hno
    have hgt := horacle S hSY hSne (fun u hu => hno u hu)
    have hle := Finset.card_le_card hSY
    omega
  rcases exists_peelingOrder_of_step Y (fun S y => (G.outN {y} ∩ S).card ≤ r) hstep with ⟨e, he⟩
  refine ⟨e, fun i => ?_⟩
  have hi := he i
  have hEq : G.outN {(e i).1} ∩ insert (e i).1 (laterSet Y e i) =
      G.outN {(e i).1} ∩ laterSet Y e i := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hzO, hself | hzL⟩
      · exfalso
        rcases G.mem_outN.1 hzO with ⟨a, ha, haz⟩
        rw [Finset.mem_singleton] at ha
        exact G.loopless (e i).1 (by rw [ha, hself] at haz; exact haz)
      · exact ⟨hzO, hzL⟩
    · rintro ⟨hzO, hzL⟩
      exact ⟨hzO, Or.inr hzL⟩
  rwa [hEq] at hi

/-- **Oracle-Driven Real-Weighted Degenerate Peeling Order:**
Given nonnegative weights `w : V → ℝ` and an order oracle (`∀ S ⊆ Y, S.Nonempty →
(∀ u ∈ S, r_p ≤ w(O_S(u))) → w(Y) < w(S)`), produces a linear ordering `e` of `Y` where every
vertex has later internal out-weight strictly below `r_p`. -/
theorem exists_degenerateOrder_weighted [Fintype V] (G : Digraph V) (w : V → ℝ) (Y : Finset V)
    (hw : ∀ y ∈ Y, 0 ≤ w y) (r_p : ℝ)
    (horacle : ∀ S : Finset V, S ⊆ Y → S.Nonempty →
      (∀ u ∈ S, r_p ≤ wSet w (G.outN {u} ∩ S)) → wSet w Y < wSet w S) :
    ∃ e : Fin Y.card ≃ {y : V // y ∈ Y},
      ∀ i : Fin Y.card, wSet w (G.outN {(e i).1} ∩ laterSet Y e i) < r_p := by
  have hstep : ∀ S : Finset V, S ⊆ Y → S.Nonempty →
      ∃ y ∈ S, wSet w (G.outN {y} ∩ S) < r_p := by
    intro S hSY hSne
    by_contra hno
    push Not at hno
    have hgt := horacle S hSY hSne hno
    have hle := wSet_mono hSY hw
    linarith
  rcases exists_peelingOrder_of_step Y (fun S y => wSet w (G.outN {y} ∩ S) < r_p) hstep with ⟨e, he⟩
  refine ⟨e, fun i => ?_⟩
  have hi := he i
  have hEq : G.outN {(e i).1} ∩ insert (e i).1 (laterSet Y e i) =
      G.outN {(e i).1} ∩ laterSet Y e i := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hzO, hself | hzL⟩
      · exfalso
        rcases G.mem_outN.1 hzO with ⟨a, ha, haz⟩
        rw [Finset.mem_singleton] at ha
        exact G.loopless (e i).1 (by rw [ha, hself] at haz; exact haz)
      · exact ⟨hzO, hzL⟩
    · rintro ⟨hzO, hzL⟩
      exact ⟨hzO, Or.inr hzL⟩
  rwa [hEq] at hi

/-- **Exact Acyclic Topological Prefix Weight Bound:**
If `G` is acyclic on `A` and `w v ≥ 1` on `A`, then for any real budget `B ≥ 0` there exists a
topological prefix `A_del ⊆ A` (so NO vertex of `A \ A_del` sends an arc into `A_del`) with
`w(A_del) ≤ B`, `|(A \ A_del)| ≤ max 0 (w(A) - B) + 1`, and (when `B ≤ w(A)`)
`|(A \ A_del)| ≤ ⌊w(A) - B⌋ + 1`. -/
theorem exists_acyclic_prefix_weight_bound (G : Digraph V) (w : V → ℝ) (A : Finset V)
    (hAc : IsAcyclicOn G A) (hw : ∀ v ∈ A, (1 : ℝ) ≤ w v) {B : ℝ} (hB : 0 ≤ B) :
    ∃ A_del : Finset V, A_del ⊆ A ∧
      (∀ x ∈ A \ A_del, ∀ y ∈ A_del, ¬ G.adj x y) ∧
      wSet w A_del ≤ B ∧
      ((A \ A_del).card : ℝ) ≤ max 0 (wSet w A - B) + 1 ∧
      (B ≤ wSet w A → (A \ A_del).card ≤ Nat.floor (wSet w A - B) + 1) := by
  let good : Finset (Finset V) :=
    A.powerset.filter fun D => (∀ x ∈ A \ D, ∀ y ∈ D, ¬ G.adj x y) ∧ wSet w D ≤ B
  have hgood_ne : good.Nonempty := by
    refine ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset A, ?_, ?_⟩⟩
    · intro _ _ y hy; exact (Finset.notMem_empty y hy).elim
    · simpa [wSet] using hB
  obtain ⟨A_del, hA_del_mem, hA_del_max⟩ := Finset.exists_max_image good Finset.card hgood_ne
  rcases Finset.mem_filter.1 hA_del_mem with ⟨hsub_p, hnoarc, hBw⟩
  have hsub : A_del ⊆ A := Finset.mem_powerset.1 hsub_p
  refine ⟨A_del, hsub, hnoarc, hBw, ?_, ?_⟩
  · by_cases hrem : (A \ A_del).Nonempty
    · have hAc_op : IsAcyclicOn G.op (A \ A_del) := by
        intro v hv k hk hw_op
        have hwalk_G : ∀ {m : ℕ} {a b : V},
            ReachInOn G.op (A \ A_del) m a b → ReachInOn G (A \ A_del) m b a := by
          intro m
          induction m with
          | zero => rintro a b ⟨ha, rfl⟩; exact ⟨ha, rfl⟩
          | succ m ih =>
            rintro a b ⟨ha, z, haz, hzb⟩
            have hbz : ReachInOn G (A \ A_del) m b z := ih hzb
            have hsnoc : ∀ {r : ℕ} {x y w : V},
                ReachInOn G (A \ A_del) r x y → y ∈ A \ A_del → w ∈ A \ A_del → G.adj y w →
                ReachInOn G (A \ A_del) (r + 1) x w := by
              intro r
              induction r with
              | zero => rintro x y w ⟨hx, rfl⟩ _ hw' hyw; exact ⟨hx, w, hyw, hw', rfl⟩
              | succ r ihr =>
                rintro x y w ⟨hx, t, hxt, hty⟩ hy' hw' hyw
                exact ⟨hx, t, hxt, ihr hty hy' hw' hyw⟩
            have hz_mem : z ∈ A \ A_del := by
              cases m with
              | zero => exact hzb.1
              | succ _ => exact hzb.1
            exact hsnoc hbz hz_mem ha haz
        have hG := hwalk_G hw_op
        have hmono : ∀ {m : ℕ} {a b : V},
            ReachInOn G (A \ A_del) m a b → ReachInOn G A m a b := by
          intro m
          induction m with
          | zero => rintro a b ⟨ha, rfl⟩; exact ⟨Finset.sdiff_subset ha, rfl⟩
          | succ m ih => rintro a b ⟨ha, z, haz, hzb⟩; exact ⟨Finset.sdiff_subset ha, z, haz, ih hzb⟩
        exact hAc v (Finset.sdiff_subset hv) k hk (hmono hG)
      obtain ⟨z₀, hz₀_rem, hz₀_src⟩ := exists_sink_of_acyclicOn hrem hAc_op
      have hz₀A : z₀ ∈ A := (Finset.mem_sdiff.1 hz₀_rem).1
      have hz₀not : z₀ ∉ A_del := (Finset.mem_sdiff.1 hz₀_rem).2
      have hins_noarc : ∀ x ∈ A \ insert z₀ A_del, ∀ y ∈ insert z₀ A_del, ¬ G.adj x y := by
        intro x hx y hy
        have hx_rem : x ∈ A \ A_del := Finset.mem_sdiff.2
          ⟨(Finset.mem_sdiff.1 hx).1, fun h => (Finset.mem_sdiff.1 hx).2 (Finset.mem_insert_of_mem h)⟩
        rcases Finset.mem_insert.1 hy with rfl | hyD
        · exact hz₀_src x hx_rem
        · exact hnoarc x hx_rem y hyD
      have hgtB : B < wSet w (insert z₀ A_del) := by
        by_contra hleB
        push Not at hleB
        have hins_mem : insert z₀ A_del ∈ good :=
          Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hz₀A hsub),
            hins_noarc, hleB⟩
        have hcard_le := hA_del_max (insert z₀ A_del) hins_mem
        rw [Finset.card_insert_of_notMem hz₀not] at hcard_le
        omega
      have hw_split : wSet w A = wSet w (insert z₀ A_del) + wSet w ((A \ A_del).erase z₀) := by
        have hpart : insert z₀ A_del ∪ (A \ A_del).erase z₀ = A := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff]
          constructor
          · rintro ((rfl | hxD) | ⟨_, hxA, _⟩)
            · exact hz₀A
            · exact hsub hxD
            · exact hxA
          · intro hxA
            by_cases hx1 : x = z₀
            · exact Or.inl (Or.inl hx1)
            · by_cases hx2 : x ∈ A_del
              · exact Or.inl (Or.inr hx2)
              · exact Or.inr ⟨hx1, hxA, hx2⟩
        have hdisj : Disjoint (insert z₀ A_del) ((A \ A_del).erase z₀) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_erase.1 hx2 with ⟨hxne, hxrem⟩
          rcases Finset.mem_insert.1 hx1 with rfl | hxD
          · exact hxne rfl
          · exact (Finset.mem_sdiff.1 hxrem).2 hxD
        unfold wSet
        conv_lhs => rw [← hpart]
        rw [Finset.sum_union hdisj]
      have hcard_er : (((A \ A_del).erase z₀).card : ℝ) ≤ wSet w ((A \ A_del).erase z₀) :=
        card_le_wSet_of_one_le fun x hx => hw x (Finset.sdiff_subset (Finset.mem_of_mem_erase hx))
      have hcard_sub : (((A \ A_del).card : ℝ) - 1) = (((A \ A_del).erase z₀).card : ℝ) := by
        rw [Finset.card_erase_of_mem hz₀_rem, Nat.cast_sub (Finset.card_pos.2 hrem), Nat.cast_one]
      have hlt : ((A \ A_del).card : ℝ) < wSet w A - B + 1 := by linarith
      linarith [le_max_right (0 : ℝ) (wSet w A - B)]
    · rw [Finset.not_nonempty_iff_eq_empty] at hrem
      rw [hrem, Finset.card_empty, Nat.cast_zero]
      linarith [le_max_left (0 : ℝ) (wSet w A - B)]
  · intro hBA
    by_cases hrem : (A \ A_del).Nonempty
    · have hAc_op : IsAcyclicOn G.op (A \ A_del) := by
        intro v hv k hk hw_op
        have hwalk_G : ∀ {m : ℕ} {a b : V},
            ReachInOn G.op (A \ A_del) m a b → ReachInOn G (A \ A_del) m b a := by
          intro m
          induction m with
          | zero => rintro a b ⟨ha, rfl⟩; exact ⟨ha, rfl⟩
          | succ m ih =>
            rintro a b ⟨ha, z, haz, hzb⟩
            have hbz : ReachInOn G (A \ A_del) m b z := ih hzb
            have hsnoc : ∀ {r : ℕ} {x y w : V},
                ReachInOn G (A \ A_del) r x y → y ∈ A \ A_del → w ∈ A \ A_del → G.adj y w →
                ReachInOn G (A \ A_del) (r + 1) x w := by
              intro r
              induction r with
              | zero => rintro x y w ⟨hx, rfl⟩ _ hw' hyw; exact ⟨hx, w, hyw, hw', rfl⟩
              | succ r ihr =>
                rintro x y w ⟨hx, t, hxt, hty⟩ hy' hw' hyw
                exact ⟨hx, t, hxt, ihr hty hy' hw' hyw⟩
            have hz_mem : z ∈ A \ A_del := by
              cases m with
              | zero => exact hzb.1
              | succ _ => exact hzb.1
            exact hsnoc hbz hz_mem ha haz
        have hmono : ∀ {m : ℕ} {a b : V},
            ReachInOn G (A \ A_del) m a b → ReachInOn G A m a b := by
          intro m
          induction m with
          | zero => rintro a b ⟨ha, rfl⟩; exact ⟨Finset.sdiff_subset ha, rfl⟩
          | succ m ih => rintro a b ⟨ha, z, haz, hzb⟩; exact ⟨Finset.sdiff_subset ha, z, haz, ih hzb⟩
        exact hAc v (Finset.sdiff_subset hv) k hk (hmono (hwalk_G hw_op))
      obtain ⟨z₀, hz₀_rem, hz₀_src⟩ := exists_sink_of_acyclicOn hrem hAc_op
      have hz₀A : z₀ ∈ A := (Finset.mem_sdiff.1 hz₀_rem).1
      have hz₀not : z₀ ∉ A_del := (Finset.mem_sdiff.1 hz₀_rem).2
      have hins_noarc : ∀ x ∈ A \ insert z₀ A_del, ∀ y ∈ insert z₀ A_del, ¬ G.adj x y := by
        intro x hx y hy
        have hx_rem : x ∈ A \ A_del := Finset.mem_sdiff.2
          ⟨(Finset.mem_sdiff.1 hx).1, fun h => (Finset.mem_sdiff.1 hx).2 (Finset.mem_insert_of_mem h)⟩
        rcases Finset.mem_insert.1 hy with rfl | hyD
        · exact hz₀_src x hx_rem
        · exact hnoarc x hx_rem y hyD
      have hgtB : B < wSet w (insert z₀ A_del) := by
        by_contra hleB
        push Not at hleB
        have hins_mem : insert z₀ A_del ∈ good :=
          Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hz₀A hsub),
            hins_noarc, hleB⟩
        have hcard_le := hA_del_max (insert z₀ A_del) hins_mem
        rw [Finset.card_insert_of_notMem hz₀not] at hcard_le
        omega
      have hw_split : wSet w A = wSet w (insert z₀ A_del) + wSet w ((A \ A_del).erase z₀) := by
        have hpart : insert z₀ A_del ∪ (A \ A_del).erase z₀ = A := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_sdiff]
          constructor
          · rintro ((rfl | hxD) | ⟨_, hxA, _⟩)
            · exact hz₀A
            · exact hsub hxD
            · exact hxA
          · intro hxA
            by_cases hx1 : x = z₀
            · exact Or.inl (Or.inl hx1)
            · by_cases hx2 : x ∈ A_del
              · exact Or.inl (Or.inr hx2)
              · exact Or.inr ⟨hx1, hxA, hx2⟩
        have hdisj : Disjoint (insert z₀ A_del) ((A \ A_del).erase z₀) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_erase.1 hx2 with ⟨hxne, hxrem⟩
          rcases Finset.mem_insert.1 hx1 with rfl | hxD
          · exact hxne rfl
          · exact (Finset.mem_sdiff.1 hxrem).2 hxD
        unfold wSet
        conv_lhs => rw [← hpart]
        rw [Finset.sum_union hdisj]
      have hcard_er : (((A \ A_del).erase z₀).card : ℝ) ≤ wSet w ((A \ A_del).erase z₀) :=
        card_le_wSet_of_one_le fun x hx => hw x (Finset.sdiff_subset (Finset.mem_of_mem_erase hx))
      have hlt_er : (((A \ A_del).erase z₀).card : ℝ) ≤ wSet w A - B := by linarith
      have hfl : ((A \ A_del).erase z₀).card ≤ Nat.floor (wSet w A - B) :=
        Nat.le_floor hlt_er
      rw [Finset.card_erase_of_mem hz₀_rem] at hfl
      have hpos := Finset.card_pos.2 hrem
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hrem
      rw [hrem, Finset.card_empty]
      exact Nat.zero_le _

/-- **No-Trapped-Subset Reachability Order (Cycle-Immune):**
If every nonempty subset `U ⊆ A` has an arc leaving `U` into `(P ∪ A) \ U` (equivalently `U = ∅`,
even if `G[A]` contains directed cycles!), then `A` has a linear ordering `e` in which every
vertex `e i` sends an arc into `P ∪ earlierSet A e i`. -/
theorem exists_reach_order_of_no_trapped (G : Digraph V) (P A : Finset V)
    (hnotrap : ∀ U : Finset V, U ⊆ A → U.Nonempty → ∃ u ∈ U, ∃ y ∈ (P ∪ A) \ U, G.adj u y) :
    ∃ e : Fin A.card ≃ {a : V // a ∈ A},
      ∀ i : Fin A.card, ∃ y ∈ P ∪ earlierSet A e i, G.adj (e i).1 y := by
  have hstep : ∀ S : Finset V, S ⊆ A → S.Nonempty →
      ∃ u ∈ S, ∃ y ∈ P ∪ (A \ S), G.adj u y := by
    intro S hSA hSne
    rcases hnotrap S hSA hSne with ⟨u, huS, y, hy, huy⟩
    refine ⟨u, huS, y, ?_, huy⟩
    rcases Finset.mem_sdiff.1 hy with ⟨hyPA, hynotS⟩
    rcases Finset.mem_union.1 hyPA with hyP | hyA
    · exact Finset.mem_union_left _ hyP
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hyA, hynotS⟩)
  rcases exists_peelingOrder_of_step A (fun S u => ∃ y ∈ P ∪ (A \ S), G.adj u y) hstep with ⟨e, he⟩
  refine ⟨e, fun i => ?_⟩
  rcases he i with ⟨y, hy, huy⟩
  refine ⟨y, ?_, huy⟩
  rcases Finset.mem_union.1 hy with hyP | hyDiff
  · exact Finset.mem_union_left _ hyP
  · exact Finset.mem_union_right _ (by
      rcases Finset.mem_sdiff.1 hyDiff with ⟨hyA, hynot⟩
      let j := e.symm ⟨y, hyA⟩
      have hjy : (e j).1 = y := congrArg Subtype.val (e.apply_symm_apply ⟨y, hyA⟩)
      refine mem_earlierSet.2 ⟨j, ?_, hjy⟩
      by_contra hge
      push Not at hge
      apply hynot
      rcases eq_or_lt_of_le hge with hEq | hlt
      · exact Finset.mem_insert.2 (Or.inl (by rw [← hjy, hEq]))
      · exact Finset.mem_insert_of_mem (mem_laterSet.2 ⟨j, hlt, hjy⟩))

/-- **Cycle-Immune Weighted Reachability Prefix Bound:**
Under the no-trapped-subset hypothesis `hnotrap` on `(P, A)` and `w v ≥ 1` on `A`, for any budget
`B ≥ 0` there exists a kept subset `A' ⊆ A` such that:
1. every `a ∈ A'` has an out-neighbor in `P ∪ A'`,
2. the deleted weight satisfies `w(A \ A') ≤ B`, and
3. `|A'| ≤ max 0 (w(A) - B) + 1`. -/
theorem exists_reach_prefix_weight_bound (G : Digraph V) (w : V → ℝ) (P A : Finset V)
    (hnotrap : ∀ U : Finset V, U ⊆ A → U.Nonempty → ∃ u ∈ U, ∃ y ∈ (P ∪ A) \ U, G.adj u y)
    (hw : ∀ v ∈ A, (1 : ℝ) ≤ w v) {B : ℝ} (hB : 0 ≤ B) :
    ∃ A' : Finset V, A' ⊆ A ∧
      (∀ a ∈ A', ∃ y ∈ P ∪ A', G.adj a y) ∧
      wSet w (A \ A') ≤ B ∧
      (A'.card : ℝ) ≤ max 0 (wSet w A - B) + 1 := by
  rcases exists_reach_order_of_no_trapped G P A hnotrap with ⟨e, he⟩
  have hex : ∃ m : ℕ, m ≤ A.card ∧ wSet w (suffixSet A e m) ≤ B :=
    ⟨A.card, le_rfl, by rw [suffixSet_card_eq_empty]; simpa [wSet] using hB⟩
  let m := Nat.find hex
  have hm_spec := Nat.find_spec hex
  have hm_le : m ≤ A.card := hm_spec.1
  have hm_w : wSet w (suffixSet A e m) ≤ B := hm_spec.2
  let A' : Finset V := prefixSet A e m
  have hA'_sub : A' ⊆ A := prefixSet_subset A e m
  have hA'_sdiff : A \ A' = suffixSet A e m := sdiff_prefixSet_eq_suffixSet A e m
  refine ⟨A', hA'_sub, ?_, hA'_sdiff ▸ hm_w, ?_⟩
  · intro a ha
    rcases mem_prefixSet.1 ha with ⟨i, him, rfl⟩
    rcases he i with ⟨y, hy, hay⟩
    refine ⟨y, ?_, hay⟩
    rcases Finset.mem_union.1 hy with hyP | hyE
    · exact Finset.mem_union_left _ hyP
    · exact Finset.mem_union_right _ (by
        rcases mem_earlierSet.1 hyE with ⟨j, hji, rfl⟩
        exact mem_prefixSet.2 ⟨j, lt_trans hji him, rfl⟩)
  · rw [prefixSet_card A e hm_le]
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · rw [hm0, Nat.cast_zero]
      linarith [le_max_left (0 : ℝ) (wSet w A - B)]
    · have hm1_lt : m - 1 < A.card := by omega
      have hgt : B < wSet w (suffixSet A e (m - 1)) := by
        by_contra hle
        push Not at hle
        exact Nat.find_min hex (by omega) ⟨by omega, hle⟩
      have hpart : wSet w A = wSet w (prefixSet A e (m - 1)) + wSet w (suffixSet A e (m - 1)) := by
        rw [← sdiff_prefixSet_eq_suffixSet]
        unfold wSet
        exact (Finset.sum_sdiff (prefixSet_subset A e (m - 1))).symm.trans (add_comm _ _)
      have hc : (((m - 1 : ℕ) : ℝ)) ≤ wSet w (prefixSet A e (m - 1)) := by
        simpa [prefixSet_card A e (by omega : m - 1 ≤ A.card)] using
          card_le_wSet_of_one_le (S := prefixSet A e (m - 1))
            (fun x hx => hw x (prefixSet_subset A e (m - 1) hx))
      have hm_cast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
        have : m = (m - 1) + 1 := by omega
        exact_mod_cast this
      linarith [le_max_right (0 : ℝ) (wSet w A - B)]

/-- **Cycle-Immune Unweighted Reachability Prefix Bound:**
Under `hnotrap` on `(P, A)`, for any deletion cap `b : ℕ`, keeps `A' ⊆ A` of exact size
`A.card - b` with `|A \ A'| ≤ b` and every `a ∈ A'` retaining an out-neighbor in `P ∪ A'`. -/
theorem exists_reach_prefix_card_bound (G : Digraph V) (P A : Finset V)
    (hnotrap : ∀ U : Finset V, U ⊆ A → U.Nonempty → ∃ u ∈ U, ∃ y ∈ (P ∪ A) \ U, G.adj u y)
    (b : ℕ) :
    ∃ A' : Finset V, A' ⊆ A ∧
      (∀ a ∈ A', ∃ y ∈ P ∪ A', G.adj a y) ∧
      A'.card = A.card - b ∧
      (A \ A').card ≤ b := by
  rcases exists_reach_order_of_no_trapped G P A hnotrap with ⟨e, he⟩
  let m : ℕ := A.card - b
  have hm_le : m ≤ A.card := Nat.sub_le A.card b
  let A' : Finset V := prefixSet A e m
  have hA'_sub : A' ⊆ A := prefixSet_subset A e m
  have hA'_card : A'.card = m := prefixSet_card A e hm_le
  refine ⟨A', hA'_sub, ?_, hA'_card, ?_⟩
  · intro a ha
    rcases mem_prefixSet.1 ha with ⟨i, him, rfl⟩
    rcases he i with ⟨y, hy, hay⟩
    refine ⟨y, ?_, hay⟩
    rcases Finset.mem_union.1 hy with hyP | hyE
    · exact Finset.mem_union_left _ hyP
    · exact Finset.mem_union_right _ (by
        rcases mem_earlierSet.1 hyE with ⟨j, hji, rfl⟩
        exact mem_prefixSet.2 ⟨j, lt_trans hji him, rfl⟩)
  · rw [Finset.card_sdiff_of_subset hA'_sub, hA'_card]
    omega

/-- **Minimal Strongly-Connected Out-Closed Trap Extraction:**
Every nonempty finite subset `U` contains a nonempty subset `T ⊆ U` that is out-closed inside `U`
(`∀ u ∈ T, ∀ y ∈ U, G.adj u y → y ∈ T`) and strongly connected inside `T`. -/
theorem exists_minimal_outClosed_trap (G : Digraph V) (U : Finset V) (hUne : U.Nonempty) :
    ∃ T : Finset V, T ⊆ U ∧ T.Nonempty ∧
      (∀ u ∈ T, ∀ y ∈ U, G.adj u y → y ∈ T) ∧
      (∀ x ∈ T, ∀ y ∈ T, ∃ k : ℕ, ReachInOn G T k x y) := by
  let fam : Finset (Finset V) :=
    U.powerset.filter fun T => T.Nonempty ∧ ∀ u ∈ T, ∀ y ∈ U, G.adj u y → y ∈ T
  have hfam_ne : fam.Nonempty :=
    ⟨U, Finset.mem_filter.2 ⟨Finset.mem_powerset_self U, hUne, fun _ _ _ hy _ => hy⟩⟩
  obtain ⟨T, hTmem, hTmin⟩ := Finset.exists_min_image fam Finset.card hfam_ne
  rcases Finset.mem_filter.1 hTmem with ⟨hTp, hTne, hTout⟩
  have hTU : T ⊆ U := Finset.mem_powerset.1 hTp
  refine ⟨T, hTU, hTne, hTout, fun x hxT y hyT => ?_⟩
  let R : Finset V := T.filter fun z => ∃ k : ℕ, ReachInOn G T k x z
  have hRsub : R ⊆ T := Finset.filter_subset _ T
  have hRne : R.Nonempty := ⟨x, Finset.mem_filter.2 ⟨hxT, 0, hxT, rfl⟩⟩
  have hRout : ∀ u ∈ R, ∀ w ∈ U, G.adj u w → w ∈ R := by
    intro u huR w hwU huw
    rcases Finset.mem_filter.1 huR with ⟨huT, k, hxu⟩
    have hwT : w ∈ T := hTout u huT w hwU huw
    refine Finset.mem_filter.2 ⟨hwT, k + 1, ?_⟩
    have hsnoc : ∀ {m : ℕ} {a b : V},
        ReachInOn G T m a b → b ∈ T → G.adj b w → ReachInOn G T (m + 1) a w := by
      intro m
      induction m with
      | zero => rintro a b ⟨ha, rfl⟩ _ hbw; exact ⟨ha, w, hbw, hwT, rfl⟩
      | succ m ih => rintro a b ⟨ha, t, hat, htb⟩ hbT hbw; exact ⟨ha, t, hat, ih htb hbT hbw⟩
    exact hsnoc hxu huT huw
  have hRfam : R ∈ fam :=
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hRsub.trans hTU), hRne, hRout⟩
  have hcard_le : T.card ≤ R.card := hTmin R hRfam
  have hReq : R = T := Finset.eq_of_subset_of_card_le hRsub hcard_le
  have hyR : y ∈ R := hReq.symm ▸ hyT
  exact (Finset.mem_filter.1 hyR).2

end PeelingAndPrefixes

/-! ## Section 4: Exact Farkas Weighted Prefix-Repair Peeling (`x_y`-Cancellation Law) -/

section ExactFarkasPeeling

variable {V : Type*} [Fintype V]

/-- **Exact Farkas Weighted Prefix-Repair Peeling (`x_y`-Cancellation Law):**
Given `q ≥ 1`, nonnegative weights `x : V → ℝ`, a layer `Y : Finset V`, boundary loss `b_w : ℝ`,
a score floor `q * (1 - b_w) ≤ x y + q * x(O_Y(y))` for all `y ∈ Y`, and a weighted order oracle
`∀ S ⊆ Y, S.Nonempty → ∃ y ∈ S, x y + q * x(O_S(y)) ≤ x(S)`, produces a peeling order `e` on `Y`
in which EVERY `y = e i` satisfies
`1 - b_w - x(Y) / q ≤ x(E_≺(y))`,
with the diagonal atom `x_y` canceling identically. -/
theorem exact_farkas_weighted_peeling (G : Digraph V) {q : ℕ} (hq : 1 ≤ q)
    (x : V → ℝ) (Y : Finset V) (hx : ∀ v ∈ Y, 0 ≤ x v) (b_w : ℝ)
    (hscore : ∀ y ∈ Y, (q : ℝ) * (1 - b_w) ≤ x y + (q : ℝ) * wSet x (G.outN {y} ∩ Y))
    (horacle : ∀ S : Finset V, S ⊆ Y → S.Nonempty →
      ∃ y ∈ S, x y + (q : ℝ) * wSet x (G.outN {y} ∩ S) ≤ wSet x S) :
    ∃ e : Fin Y.card ≃ {y : V // y ∈ Y},
      ∀ i : Fin Y.card,
        1 - b_w - wSet x Y / (q : ℝ) ≤ wSet x (G.outN {(e i).1} ∩ earlierSet Y e i) := by
  rcases exists_peelingOrder_of_step Y
      (fun S y => x y + (q : ℝ) * wSet x (G.outN {y} ∩ S) ≤ wSet x S) horacle with ⟨e, he⟩
  refine ⟨e, fun i => ?_⟩
  let S : Finset V := insert (e i).1 (laterSet Y e i)
  have hSY : S ⊆ Y := Finset.insert_subset (e i).2 (laterSet_subset Y e i)
  have hpeel : x (e i).1 + (q : ℝ) * wSet x (G.outN {(e i).1} ∩ S) ≤ wSet x S := he i
  have hS_le_Y : wSet x S ≤ wSet x Y := wSet_mono hSY hx
  have hEq : G.outN {(e i).1} ∩ S = G.outN {(e i).1} ∩ laterSet Y e i := by
    ext z
    simp only [S, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hzO, hself | hzL⟩
      · exfalso
        rcases G.mem_outN.1 hzO with ⟨a, ha, haz⟩
        rw [Finset.mem_singleton] at ha
        exact G.loopless (e i).1 (by rw [ha, hself] at haz; exact haz)
      · exact ⟨hzO, hzL⟩
    · rintro ⟨hzO, hzL⟩
      exact ⟨hzO, Or.inr hzL⟩
  rw [hEq] at hpeel
  have hsplit := wSet_outN_inter_eq_earlier_add_later G x Y e i
  have hsc := hscore (e i).1 (e i).2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hmul : (q : ℝ) * (1 - b_w) - wSet x Y ≤
      (q : ℝ) * wSet x (G.outN {(e i).1} ∩ earlierSet Y e i) := by
    nlinarith
  have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hq_pos)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hlhs : ((q : ℝ) * (1 - b_w) - wSet x Y) / (q : ℝ) = 1 - b_w - wSet x Y / (q : ℝ) := by
    rw [sub_div, mul_div_cancel_left₀ _ hq_ne]
  have hrhs : ((q : ℝ) * wSet x (G.outN {(e i).1} ∩ earlierSet Y e i)) / (q : ℝ) =
      wSet x (G.outN {(e i).1} ∩ earlierSet Y e i) :=
    mul_div_cancel_left₀ _ hq_ne
  linarith

/-- **Boundary-Form Exact Farkas Weighted Prefix-Repair Peeling:**
Given disjoint/arbitrary `P, Y, L : Finset V` with `O(y) ⊆ P ∪ Y ∪ L` for all `y ∈ Y`,
`wSet x L ≤ b_w`, `q ≤ x y + q * x(O(y))` (in particular whenever `x(O_{P ∪ Y}(y)) ≥ 1 - b_w`
or `x(O(y)) ≥ 1`), and the weighted order oracle on `Y`, produces a peeling order `e` on `Y`
where every `y = e i` avoiding `P` satisfies `1 - b_w - x(Y) / q ≤ x(E_≺(y))`. -/
theorem exact_farkas_weighted_peeling_of_boundary (G : Digraph V) {q : ℕ} (hq : 1 ≤ q)
    (x : V → ℝ) (hx : ∀ v : V, 0 ≤ x v) (P Y L : Finset V) (b_w : ℝ)
    (hout : ∀ y ∈ Y, G.outN {y} ⊆ P ∪ Y ∪ L)
    (hb : wSet x L ≤ b_w)
    (hscore : ∀ y ∈ Y, (q : ℝ) ≤ x y + (q : ℝ) * wSet x (G.outN {y}))
    (horacle : ∀ S : Finset V, S ⊆ Y → S.Nonempty →
      ∃ y ∈ S, x y + (q : ℝ) * wSet x (G.outN {y} ∩ S) ≤ wSet x S) :
    ∃ e : Fin Y.card ≃ {y : V // y ∈ Y},
      ∀ i : Fin Y.card, Disjoint (G.outN {(e i).1}) P →
        1 - b_w - wSet x Y / (q : ℝ) ≤ wSet x (G.outN {(e i).1} ∩ earlierSet Y e i) := by
  rcases exists_peelingOrder_of_step Y
      (fun S y => x y + (q : ℝ) * wSet x (G.outN {y} ∩ S) ≤ wSet x S) horacle with ⟨e, he⟩
  refine ⟨e, fun i hdisjP => ?_⟩
  let S : Finset V := insert (e i).1 (laterSet Y e i)
  have hSY : S ⊆ Y := Finset.insert_subset (e i).2 (laterSet_subset Y e i)
  have hpeel : x (e i).1 + (q : ℝ) * wSet x (G.outN {(e i).1} ∩ S) ≤ wSet x S := he i
  have hS_le_Y : wSet x S ≤ wSet x Y := wSet_mono hSY (fun v _ => hx v)
  have hEq : G.outN {(e i).1} ∩ S = G.outN {(e i).1} ∩ laterSet Y e i := by
    ext z
    simp only [S, Finset.mem_inter, Finset.mem_insert]
    constructor
    · rintro ⟨hzO, hself | hzL⟩
      · exfalso
        rcases G.mem_outN.1 hzO with ⟨a, ha, haz⟩
        rw [Finset.mem_singleton] at ha
        exact G.loopless (e i).1 (by rw [ha, hself] at haz; exact haz)
      · exact ⟨hzO, hzL⟩
    · rintro ⟨hzO, hzL⟩
      exact ⟨hzO, Or.inr hzL⟩
  rw [hEq] at hpeel
  have hsubYL : G.outN {(e i).1} ⊆ (G.outN {(e i).1} ∩ Y) ∪ L := by
    intro z hz
    have hzPYL := hout (e i).1 (e i).2 hz
    rcases Finset.mem_union.1 hzPYL with hzPY | hzL
    · rcases Finset.mem_union.1 hzPY with hzP | hzY
      · exact absurd hzP (Finset.disjoint_left.1 hdisjP hz)
      · exact Finset.mem_union_left _ (Finset.mem_inter.2 ⟨hz, hzY⟩)
    · exact Finset.mem_union_right _ hzL
  have hw_out_le : wSet x (G.outN {(e i).1}) ≤ wSet x (G.outN {(e i).1} ∩ Y) + b_w := by
    have h1 : wSet x (G.outN {(e i).1}) ≤ wSet x ((G.outN {(e i).1} ∩ Y) ∪ L) :=
      wSet_mono hsubYL (fun v _ => hx v)
    have h2 : wSet x ((G.outN {(e i).1} ∩ Y) ∪ L) ≤ wSet x (G.outN {(e i).1} ∩ Y) + wSet x L := by
      unfold wSet
      have hiu := Finset.sum_union_inter (s₁ := G.outN {(e i).1} ∩ Y) (s₂ := L) (f := x)
      have hinter_nn : 0 ≤ ∑ v ∈ (G.outN {(e i).1} ∩ Y) ∩ L, x v :=
        Finset.sum_nonneg fun v _ => hx v
      linarith
    linarith
  have hsplit := wSet_outN_inter_eq_earlier_add_later G x Y e i
  have hsc := hscore (e i).1 (e i).2
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := le_of_lt hq_pos
  have hmul : (q : ℝ) * (1 - b_w) - wSet x Y ≤
      (q : ℝ) * wSet x (G.outN {(e i).1} ∩ earlierSet Y e i) := by
    have hq_out : (q : ℝ) * wSet x (G.outN {(e i).1}) ≤
        (q : ℝ) * (wSet x (G.outN {(e i).1} ∩ Y) + b_w) :=
      mul_le_mul_of_nonneg_left hw_out_le hq_nn
    nlinarith
  have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt hq_pos)
  have hq_ne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
  have hlhs : ((q : ℝ) * (1 - b_w) - wSet x Y) / (q : ℝ) = 1 - b_w - wSet x Y / (q : ℝ) := by
    rw [sub_div, mul_div_cancel_left₀ _ hq_ne]
  have hrhs : ((q : ℝ) * wSet x (G.outN {(e i).1} ∩ earlierSet Y e i)) / (q : ℝ) =
      wSet x (G.outN {(e i).1} ∩ earlierSet Y e i) :=
    mul_div_cancel_left₀ _ hq_ne
  linarith

end ExactFarkasPeeling

end DATG.Core.DegeneratePeeling

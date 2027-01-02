/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.BilateralPolarization
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# DATG.Core.HallCirculationAndTransport — Weighted-Hall Circulation Foundations, Shifted Absorption–Expansion, Arbitrary-Height Layered Transport, Circular Cut Obstructions, & Spectral-Trace Identities

Sovereign Core Engine #87 of Directed Arithmetic Tensor Geometry (`DATG`), built on
`DATG.Core.BilateralPolarization` (#86) and formalizing conjecture-free weighted-Hall circulation,
layered Markov transport, circular-labelling super-orbits, coordinatewise cut obstructions,
bipartite circulation impossibilities, and `C_3`-free spectral-trace identities:

1. **Section 1 — Weighted-Hall Circulation Foundations & All-`q` Shifted Absorption–Expansion (`q ≥ 2`):**
   - `scc_hereditary_weakness`: forward-closed / SCC hereditary weakness for all `q`.
   - `non_sc_hall_circ_counterexample`: explicit all-`q ≥ 2` non-SC counterexample
     `G_q = C_{q+1}^{(1)} ⇒ {v} ⇒ C_{q+1}^{(2)}` to weighted-Hall circulation.
   - `universal_absorption_law`, `singleton_hall_circ_lower_bound`, `q2_single_root_hall_circ`,
     `stationary_markov_hall_circ_of_singleton_weak`.
   - `shifted_absorption_expansion_all_q`: all-`q ≥ 2` Shifted Absorption–Expansion Packing
     Inequality (`SAE-q`):
     `(q - 1) * w(R) ≤ (q - 1) * w(B \ Z) + ∑_{d=1}^{q-2} w(B A^d \ B)`,
     specializing directly to `q2_hall_circ_unconditional` (unconditional full `q = 2`
     weighted-Hall circulation for every subset `Z`).
2. **Section 2 — Arbitrary-Height Layered Forward Mass, Internal-Closure Reduction, & All-`q`, All-`l` Markov-Transport Conflict Prices:**
   - `CyclicLayeredDAG`, `arbitrary_height_forward_nonempty`, `arbitrary_height_layered_forward_mass`,
     `q2_arbitrary_height_unconditional`.
   - `internalClosureL` & `arbitrary_height_internal_closure_reduction`: for all `q ≥ 2`,
     `l ≥ q + 1`, arbitrary finite internal DAG height, and any `K = K₀ ∪ K₁` with
     `j ∈ K₀ ⊆ internalClosureL A layer j` and `K₁ ⊆ layerSetL layer (c + 1)`, every shell
     `d ∈ Icc 1 (q - 1)` satisfies `w((T_j ∪ K₁) A^d \ (T_j ∪ K₁)) ≤ w(K A^d \ K)` and hence
     `p_w q A w (T_j ∪ K₁) ≤ p_w q A w K`.
   - `CyclicLayeredHeight2`, `general_forward_mass_lemma`, `all_q_all_l_markov_transport_prices`:
     exact weighted-Hall forward transports, Markov kernels, and `PriceCertificateQ` optimality
     witnesses across all `q ≥ 3`, `l ≥ q + 1`, and arbitrary height-`≤ 2` internal DAGs.
3. **Section 3 — Circular-Labelling Super-Orbits, Coordinatewise Cut Obstructions, Bipartite Circulation Impossibility, & Spectral-Trace `C_3`-Free Identity:**
   - `SuperOrbit`, `times`, `superOrbit_const_multiplicity`, `circularSlots`,
     `superOrbit_of_circular_labelling`, `tightArc`, `tightReach`, `tightPhase`, and
     `coordinatewise_cut_obstruction` (all `q ≥ 2`).
   - `boundary`, `cutVec`, `bipartite_eulerian_marginals_balanced`,
     `h2m_bipartite_circulation_impossibility`, `g6_bip_refutes_euler_support`.
   - `weighted_spectral_trace_c3_free` and `weighted_spectral_sum_c3_free`.
-/

open Finset Matrix Function
open scoped BigOperators Classical

namespace DATG.Core.HallCirculationAndTransport

open DATG.Core.BilateralPolarization

noncomputable section

/-! ## Shared Helpers -/

section SharedHelpers

variable {V : Type}

lemma exists_offDiag_step_of_relPow {A : V → V → Prop} (hr : ∀ i, A i i) :
    ∀ m : ℕ, 1 ≤ m → ∀ {i y : V}, RelPow A m i y → i ≠ y →
      CompRel (OffDiag A) (RelPow A (m - 1)) i y := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro i y h1 hne
    exact ⟨y, ⟨(relPow_one i y).mp h1, hne⟩, rfl⟩
  | succ k hk ih =>
    intro i y hky hne
    obtain ⟨j, hij, hjy⟩ := (relPow_comp_left k i y).mpr hky
    by_cases he : i = j
    · subst he
      obtain ⟨x, hix, hxy⟩ := ih hjy hne
      exact ⟨x, hix, relPow_mono hr (by omega) hxy⟩
    · exact ⟨j, ⟨hij, he⟩, hjy⟩

lemma offDiag_relPow_iff {q : ℕ} (hq : 2 ≤ q) {A : V → V → Prop}
    (hr : ∀ i, A i i) (hns : NoShortReturn q A) {i y : V} :
    OffDiag (RelPow A q) i y ↔ CompRel (OffDiag A) (RelPow A (q - 1)) i y := by
  constructor
  · rintro ⟨hAq, hne⟩
    exact exists_offDiag_step_of_relPow hr q (by omega) hAq hne
  · rintro ⟨j, ⟨hij, hne⟩, hjy⟩
    have hAq : RelPow A q i y := by
      have h1 : RelPow A ((q - 1) + 1) i y :=
        (relPow_comp_left (q - 1) i y).mp ⟨j, hij, hjy⟩
      rwa [Nat.sub_add_cancel (by omega)] at h1
    refine ⟨hAq, ?_⟩
    rintro rfl
    exact hne (hns i j hij hjy)

lemma cRel_relPow {A : V → V → Prop} (m : ℕ) (i k : V) :
    CRel A (RelPow A m) i k ↔ RelPow A (m + 1) i k := by
  constructor
  · rintro (h | h)
    · exact (relPow_comp_left m i k).mp h
    · exact h
  · intro h
    exact Or.inr h

lemma mem_strictImage [Fintype V] {A : V → V → Prop} {Z : Finset V} {y : V} :
    y ∈ strictImage A Z ↔ ∃ x ∈ Z, OffDiag A x y :=
  image_mem_iff

lemma exits_eq_strictImage_sdiff [Fintype V] [DecidableEq V] {A : V → V → Prop} (Z : Finset V) :
    exits A Z = strictImage A Z \ Z := by
  ext y
  simp only [exits, mem_sdiff, image_mem_iff, mem_strictImage, OffDiag]
  constructor
  · rintro ⟨⟨x, hx, hxy⟩, hyn⟩
    exact ⟨⟨x, hx, hxy, fun h => hyn (h ▸ hx)⟩, hyn⟩
  · rintro ⟨⟨x, hx, hxy, _⟩, hyn⟩
    exact ⟨⟨x, hx, hxy⟩, hyn⟩

lemma exits_singleton_eq_strictImage [Fintype V] [DecidableEq V] {A : V → V → Prop} (v : V) :
    exits A {v} = strictImage A {v} := by
  ext y
  simp only [exits, mem_sdiff, image_mem_iff, mem_strictImage, mem_singleton, OffDiag]
  constructor
  · rintro ⟨⟨x, rfl, hxy⟩, hne⟩
    exact ⟨x, rfl, hxy, Ne.symm hne⟩
  · rintro ⟨x, rfl, hxy, hne⟩
    exact ⟨⟨x, rfl, hxy⟩, Ne.symm hne⟩

private lemma p_w_submodular_hc [Fintype V] [DecidableEq V] (q : ℕ) (A : V → V → Prop)
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (X Y : Finset V) :
    p_w q A w (X ∩ Y) + p_w q A w (X ∪ Y) ≤ p_w q A w X + p_w q A w Y := by
  unfold p_w
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  have him : (∑ i ∈ relImage (RelPow A d) (X ∩ Y), w i) +
      (∑ i ∈ relImage (RelPow A d) (X ∪ Y), w i) ≤
      (∑ i ∈ relImage (RelPow A d) X, w i) + ∑ i ∈ relImage (RelPow A d) Y, w i := by
    rw [relImage_union_eq, add_comm,
      ← sum_union_inter (s₁ := relImage (RelPow A d) X) (s₂ := relImage (RelPow A d) Y)]
    exact add_le_add_right (sum_le_sum_of_subset_of_nonneg
      (subset_inter (relImage_subset_mono inter_subset_left)
        (relImage_subset_mono inter_subset_right)) fun i _ _ => hw i) _
  have hmod := sum_union_inter (s₁ := X) (s₂ := Y) (f := w)
  linarith

private lemma charge_mod_hc [Fintype V] [DecidableEq V] (π : V × V × V → ℝ) (i : V)
    (X Y : Finset V) :
    charge π i (X ∩ Y) + charge π i (X ∪ Y) = charge π i X + charge π i Y := by
  unfold charge
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases h1 : i = t.1 <;> by_cases h2 : i = t.2.1 <;>
    by_cases hx1 : t.2.1 ∈ X <;> by_cases hy1 : t.2.1 ∈ Y <;>
    by_cases hx2 : t.2.2 ∈ X <;> by_cases hy2 : t.2.2 ∈ Y <;>
    simp [h1, h2, hx1, hy1, hx2, hy2] <;> ring

private lemma discrete_threshold_eq_hc {S : Finset ℝ} (h0 : (0 : ℝ) ∈ S)
    (hnn : ∀ z ∈ S, 0 ≤ z) {z : ℝ} (hz : z ∈ S) :
    let s := S.orderEmbOfFin rfl
    ∑ r : Fin (S.card - 1),
      (s ⟨r.1 + 1, by omega⟩ - s ⟨r.1, by omega⟩) *
        (if s ⟨r.1 + 1, by omega⟩ ≤ z then (1 : ℝ) else 0) = z := by
  intro s
  have hpos : 0 < S.card := card_pos.mpr ⟨0, h0⟩
  have hs0 : s ⟨0, hpos⟩ = 0 := by
    have hmem : s ⟨0, hpos⟩ ∈ S := orderEmbOfFin_mem S rfl ⟨0, hpos⟩
    obtain ⟨k, hk⟩ : ∃ k : Fin S.card, s k = 0 := by
      have : (0 : ℝ) ∈ Set.range s := by
        rw [range_orderEmbOfFin]
        exact h0
      exact this
    have h0k : (⟨0, hpos⟩ : Fin S.card) ≤ k := Fin.le_iff_val_le_val.mpr (Nat.zero_le k.1)
    exact le_antisymm (hk ▸ s.monotone h0k) (hnn _ hmem)
  obtain ⟨k, hk⟩ : ∃ k : Fin S.card, s k = z := by
    have : z ∈ Set.range s := by
      rw [range_orderEmbOfFin]
      exact hz
    exact this
  subst hk
  have hiff : ∀ r : Fin (S.card - 1),
      s ⟨r.1 + 1, by omega⟩ ≤ s k ↔ r.1 < k.1 := fun r => by
    rw [s.le_iff_le]
    simp only [Fin.le_iff_val_le_val]
    omega
  simp_rw [hiff, mul_ite, mul_one, mul_zero]
  let f : ℕ → ℝ := fun n => if h : n < S.card then s ⟨n, h⟩ else 0
  have hfun : ∀ r : Fin (S.card - 1),
      (if r.1 < k.1 then s ⟨r.1 + 1, by omega⟩ - s ⟨r.1, by omega⟩ else 0) =
        (if r.1 < k.1 then f (r.1 + 1) - f r.1 else 0) := fun r => by
    simp only [f, show r.1 + 1 < S.card by omega, show r.1 < S.card by omega, ↓reduceDIte]
  simp_rw [hfun]
  rw [Fin.sum_univ_eq_sum_range (fun r => if r < k.1 then f (r + 1) - f r else 0) (S.card - 1)]
  rw [← sum_filter]
  have hfilt : (range (S.card - 1)).filter (fun r => r < k.1) = range k.1 := by
    ext r
    simp only [mem_filter, mem_range]
    omega
  rw [hfilt, sum_range_sub f k.1]
  simp only [f, k.isLt, hpos, ↓reduceDIte, hs0, sub_zero]

/-- Weighted Hall's theorem via compactness and Hahn–Banach separation. -/
theorem weighted_hall_transport {X Y : Type} [Fintype X] [Fintype Y]
    (E : X → Y → Prop) (a : X → ℝ) (b : Y → ℝ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y)
    (hsum : ∑ x, a x = ∑ y, b y)
    (hhall : ∀ S : Finset X, (∑ x ∈ S, a x) ≤
      ∑ y ∈ univ.filter (fun y => ∃ x ∈ S, E x y), b y) :
    ∃ M : X → Y → ℝ, (∀ x y, 0 ≤ M x y) ∧ (∀ x y, M x y ≠ 0 → E x y) ∧
      (∀ x, ∑ y, M x y = a x) ∧ (∀ y, ∑ x, M x y = b y) := by
  classical
  let W : ℝ := ∑ x, a x
  have hW_nn : 0 ≤ W := sum_nonneg fun x _ => ha x
  rcases hW_nn.eq_or_lt with hW0 | hWpos
  · have ha0 (x : X) : a x = 0 :=
      le_antisymm ((single_le_sum (fun x' _ => ha x') (mem_univ x)).trans_eq hW0.symm) (ha x)
    have hb0 (y : Y) : b y = 0 :=
      le_antisymm ((single_le_sum (fun y' _ => hb y') (mem_univ y)).trans_eq
        (hsum.symm.trans hW0.symm)) (hb y)
    exact ⟨fun _ _ => 0, fun _ _ => le_rfl, fun _ _ h => (h rfl).elim,
      fun x => by simp [ha0], fun y => by simp [hb0]⟩
  let I := {p : X × Y // E p.1 p.2}
  let L₁ : (I → ℝ) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun f x => ∑ e : I, if e.1.1 = x then f e else 0
      map_add' := fun f g => by ext x; simp [ite_add_zero, sum_add_distrib]
      map_smul' := fun r f => by ext x; simp [mul_sum, mul_ite] }
  let L₂ : (I → ℝ) →ₗ[ℝ] (Y → ℝ) :=
    { toFun := fun f y => ∑ e : I, if e.1.2 = y then f e else 0
      map_add' := fun f g => by ext y; simp [ite_add_zero, sum_add_distrib]
      map_smul' := fun r f => by ext y; simp [mul_sum, mul_ite] }
  let L : (I → ℝ) →ₗ[ℝ] ((X → ℝ) × (Y → ℝ)) := L₁.prod L₂
  let Δ : Set (I → ℝ) := Set.Icc (0 : I → ℝ) (fun _ => W) ∩ {f | ∑ e : I, f e = W}
  have hΔ_comp : IsCompact Δ :=
    isCompact_Icc.inter_right (isClosed_eq (by fun_prop) continuous_const)
  have hΔ_conv : Convex ℝ Δ := by
    refine (convex_Icc _ _).inter fun f hf g hg s t hs ht hst => ?_
    change ∑ e : I, (s * f e + t * g e) = W
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, hf, hg, ← add_mul, hst, one_mul]
  have hK_comp : IsCompact (L '' Δ) :=
    hΔ_comp.image (LinearMap.continuous_of_finiteDimensional L)
  have hK_conv : Convex ℝ (L '' Δ) := hΔ_conv.linear_image L
  have hmem : (a, b) ∈ L '' Δ := by
    by_contra hnot
    obtain ⟨φ, c, hsep1, hsep2⟩ :=
      geometric_hahn_banach_closed_point hK_conv hK_comp.isClosed hnot
    let u : X → ℝ := fun x => φ (Pi.single x 1, 0)
    let v : Y → ℝ := fun y => -φ (0, Pi.single y 1)
    have hφ (p : X → ℝ) (q : Y → ℝ) : φ (p, q) = (∑ x, p x * u x) - ∑ y, q y * v y := by
      have hp : (p, (0 : Y → ℝ)) = ∑ x : X, p x • (Pi.single x (1 : ℝ), (0 : Y → ℝ)) := by
        apply Prod.ext
        · funext x
          simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
        · funext y
          simp [Prod.snd_sum]
      have hq : ((0 : X → ℝ), q) = ∑ y : Y, q y • ((0 : X → ℝ), Pi.single y (1 : ℝ)) := by
        apply Prod.ext
        · funext x
          simp [Prod.fst_sum]
        · funext y
          simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
      have hsplit : (p, q) = (p, (0 : Y → ℝ)) + ((0 : X → ℝ), q) := by ext <;> simp
      rw [hsplit, map_add, hp, hq, map_sum, map_sum]
      simp only [map_smul, smul_eq_mul, u, v, mul_neg, sum_neg_distrib, sub_neg_eq_add]
    have hedge (x : X) (y : Y) (hxy : E x y) : W * (u x - v y) < c := by
      let e₀ : I := ⟨(x, y), hxy⟩
      let f : I → ℝ := Pi.single e₀ W
      have hfΔ : f ∈ Δ := by
        refine ⟨⟨fun e => ?_, fun e => ?_⟩, ?_⟩
        · change 0 ≤ (Pi.single e₀ W : I → ℝ) e
          by_cases he : e = e₀ <;> simp [he, hWpos.le]
        · change (Pi.single e₀ W : I → ℝ) e ≤ W
          by_cases he : e = e₀ <;> simp [he, hWpos.le]
        · change ∑ e : I, (Pi.single e₀ W : I → ℝ) e = W
          simp
      have hLf : L f = (Pi.single x W, Pi.single y W) := by
        apply Prod.ext
        · funext i
          change (∑ e : I, if e.1.1 = i then (Pi.single e₀ W : I → ℝ) e else 0) =
            (Pi.single x W : X → ℝ) i
          rw [sum_eq_single e₀]
          · by_cases hi : x = i
            · subst hi; simp [e₀]
            · simp [e₀, hi, Ne.symm hi]
          · intro e _ hne; simp [hne]
          · simp
        · funext i
          change (∑ e : I, if e.1.2 = i then (Pi.single e₀ W : I → ℝ) e else 0) =
            (Pi.single y W : Y → ℝ) i
          rw [sum_eq_single e₀]
          · by_cases hi : y = i
            · subst hi; simp [e₀]
            · simp [e₀, hi, Ne.symm hi]
          · intro e _ hne; simp [hne]
          · simp
      have hlt := hsep1 (L f) ⟨f, hfΔ, rfl⟩
      rw [hLf, hφ] at hlt
      simp only [Pi.single_apply, ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte] at hlt
      linarith
    let θ : ℝ := c / W
    let M₀ : ℝ := (∑ x, |u x|) + (∑ y, |v y|) + |θ| + 1
    let u' : X → ℝ := fun x => u x + M₀
    let v' : Y → ℝ := fun y => v y + θ + M₀
    have hu'_nn (x : X) : 0 ≤ u' x := by
      have h1 : |u x| ≤ ∑ x' : X, |u x'| :=
        single_le_sum (fun x' _ => abs_nonneg (u x')) (mem_univ x)
      have h2 : 0 ≤ ∑ y : Y, |v y| := sum_nonneg fun y _ => abs_nonneg (v y)
      have h3 : -|u x| ≤ u x := neg_abs_le (u x)
      have h4 : 0 ≤ |θ| := abs_nonneg θ
      dsimp only [u', M₀]
      linarith
    have hv'_nn (y : Y) : 0 ≤ v' y := by
      have h1 : |v y| ≤ ∑ y' : Y, |v y'| :=
        single_le_sum (fun y' _ => abs_nonneg (v y')) (mem_univ y)
      have h2 : 0 ≤ ∑ x : X, |u x| := sum_nonneg fun x _ => abs_nonneg (u x)
      have h3 : -|v y| ≤ v y := neg_abs_le (v y)
      have h4 : -|θ| ≤ θ := neg_abs_le θ
      dsimp only [v', M₀]
      linarith
    have hlt_edge (x : X) (y : Y) (hxy : E x y) : u' x < v' y := by
      have h1 := hedge x y hxy
      have h2 : u x - v y < θ := (lt_div_iff₀ hWpos).mpr (by linarith)
      dsimp only [u', v']
      linarith
    have hstrict : (∑ y, b y * v' y) < ∑ x, a x * u' x := by
      have h1 : (∑ x, a x * u' x) = (∑ x, a x * u x) + W * M₀ := by
        simp only [u', mul_add, sum_add_distrib, ← sum_mul, W]
      have h2 : (∑ y, b y * v' y) = (∑ y, b y * v y) + W * θ + W * M₀ := by
        have hbW : ∑ y, b y = W := hsum.symm
        simp only [v', mul_add, sum_add_distrib, ← sum_mul, hbW]
      have hWθ : W * θ = c := mul_div_cancel₀ c hWpos.ne'
      rw [hφ] at hsep2
      linarith
    let S : Finset ℝ := insert (0 : ℝ) (univ.image u' ∪ univ.image v')
    have h0S : (0 : ℝ) ∈ S := mem_insert_self _ _
    have hS_nn : ∀ z ∈ S, 0 ≤ z := by
      intro z hz
      simp only [S, mem_insert, mem_union, mem_image, mem_univ, true_and] at hz
      rcases hz with rfl | ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact le_rfl
      · exact hu'_nn x
      · exact hv'_nn y
    let s := S.orderEmbOfFin rfl
    have hle_sum : ∑ x, a x * u' x ≤ ∑ y, b y * v' y := by
      have hA : (∑ x, a x * u' x) =
          ∑ r : Fin (S.card - 1), (s ⟨r.1 + 1, by omega⟩ - s ⟨r.1, by omega⟩) *
            ∑ x ∈ univ.filter (fun x => s ⟨r.1 + 1, by omega⟩ ≤ u' x), a x := by
        have hx_tel (x : X) : u' x = ∑ r : Fin (S.card - 1),
            (s ⟨r.1 + 1, by omega⟩ - s ⟨r.1, by omega⟩) *
              (if s ⟨r.1 + 1, by omega⟩ ≤ u' x then (1 : ℝ) else 0) :=
          (discrete_threshold_eq_hc h0S hS_nn
            (mem_insert_of_mem (mem_union_left _ (mem_image.mpr ⟨x, mem_univ _, rfl⟩)))).symm
        conv_lhs => arg 2; ext x; rw [hx_tel x]
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_filter]
        refine sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
      have hB : (∑ y, b y * v' y) =
          ∑ r : Fin (S.card - 1), (s ⟨r.1 + 1, by omega⟩ - s ⟨r.1, by omega⟩) *
            ∑ y ∈ univ.filter (fun y => s ⟨r.1 + 1, by omega⟩ ≤ v' y), b y := by
        have hy_tel (y : Y) : v' y = ∑ r : Fin (S.card - 1),
            (s ⟨r.1 + 1, by omega⟩ - s ⟨r.1, by omega⟩) *
              (if s ⟨r.1 + 1, by omega⟩ ≤ v' y then (1 : ℝ) else 0) :=
          (discrete_threshold_eq_hc h0S hS_nn
            (mem_insert_of_mem (mem_union_right _ (mem_image.mpr ⟨y, mem_univ _, rfl⟩)))).symm
        conv_lhs => arg 2; ext y; rw [hy_tel y]
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_filter]
        refine sum_congr rfl fun y _ => ?_
        split_ifs <;> ring
      rw [hA, hB]
      refine sum_le_sum fun r _ => ?_
      have hdiff_nn : 0 ≤ s ⟨r.1 + 1, by omega⟩ - s ⟨r.1, by omega⟩ :=
        sub_nonneg.mpr (s.monotone (Fin.le_iff_val_le_val.mpr (Nat.le_succ _)))
      refine mul_le_mul_of_nonneg_left ?_ hdiff_nn
      let Sr := univ.filter (fun x : X => s ⟨r.1 + 1, by omega⟩ ≤ u' x)
      let Tr := univ.filter (fun y : Y => s ⟨r.1 + 1, by omega⟩ ≤ v' y)
      have hsub : univ.filter (fun y : Y => ∃ x ∈ Sr, E x y) ⊆ Tr := by
        intro y hy
        obtain ⟨x, hxSr, hxy⟩ := (mem_filter.mp hy).2
        have hxu : s ⟨r.1 + 1, by omega⟩ ≤ u' x := (mem_filter.mp hxSr).2
        exact mem_filter.mpr ⟨mem_univ _, hxu.trans (hlt_edge x y hxy).le⟩
      exact (hhall Sr).trans (sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => hb y)
    linarith
  obtain ⟨f, hfΔ, hLf⟩ := hmem
  let M : X → Y → ℝ := fun x y => if h : E x y then f ⟨(x, y), h⟩ else 0
  have hL1 : ∀ x, L₁ f x = a x := fun x => congrFun (congrArg Prod.fst hLf) x
  have hL2 : ∀ y, L₂ f y = b y := fun y => congrFun (congrArg Prod.snd hLf) y
  refine ⟨M, fun x y => ?_, fun x y hne => ?_, fun x => ?_, fun y => ?_⟩
  · dsimp only [M]
    split_ifs with h
    · exact hfΔ.1.1 ⟨(x, y), h⟩
    · exact le_rfl
  · dsimp only [M] at hne
    split_ifs at hne with h
    · exact h
    · exact (hne rfl).elim
  · rw [← hL1 x]
    change (∑ y : Y, M x y) = ∑ e : I, if e.1.1 = x then f e else 0
    have hsplit : (∑ y : Y, M x y) = ∑ y ∈ univ.filter (fun y => E x y), M x y := by
      symm
      refine sum_subset (subset_univ _) fun y _ hno => ?_
      have hne : ¬ E x y := fun h => hno (mem_filter.mpr ⟨mem_univ y, h⟩)
      simp [M, hne]
    rw [hsplit, ← sum_filter]
    refine sum_bij (fun y hy => (⟨(x, y), (mem_filter.mp hy).2⟩ : I))
      (fun _ _ => mem_filter.mpr ⟨mem_univ _, rfl⟩)
      (fun _ _ _ _ he => congrArg (fun e : I => e.1.2) he)
      (fun e he => ⟨e.1.2, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2 ▸ e.2⟩,
        Subtype.ext (Prod.ext ((mem_filter.mp he).2).symm rfl)⟩)
      (fun y hy => by simp [M, (mem_filter.mp hy).2])
  · rw [← hL2 y]
    change (∑ x : X, M x y) = ∑ e : I, if e.1.2 = y then f e else 0
    have hsplit : (∑ x : X, M x y) = ∑ x ∈ univ.filter (fun x => E x y), M x y := by
      symm
      refine sum_subset (subset_univ _) fun x _ hno => ?_
      have hne : ¬ E x y := fun h => hno (mem_filter.mpr ⟨mem_univ x, h⟩)
      simp [M, hne]
    rw [hsplit, ← sum_filter]
    refine sum_bij (fun x hx => (⟨(x, y), (mem_filter.mp hx).2⟩ : I))
      (fun _ _ => mem_filter.mpr ⟨mem_univ _, rfl⟩)
      (fun _ _ _ _ he => congrArg (fun e : I => e.1.1) he)
      (fun e he => ⟨e.1.1, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp he).2 ▸ e.2⟩,
        Subtype.ext (Prod.ext rfl ((mem_filter.mp he).2).symm)⟩)
      (fun x hx => by simp [M, (mem_filter.mp hx).2])

end SharedHelpers

/-! ## Section 1: Weighted-Hall Circulation Foundations & All-`q` Shifted Absorption–Expansion (`q ≥ 2`) -/

section HallCircFoundations

variable {V : Type} [Fintype V]

/-- **Forward-Closed / SCC Hereditary Weakness (All `q`):**
For any reflexive relation `A` and any forward-closed set `S` (`relImage A S ⊆ S`):
1. The restriction `A|_S` satisfies `deficit q A|_S w|_S X = deficit q A w X` for every `X ⊆ S`;
2. The complement `A|_{V \ S}` satisfies `deficit q A|_{V \ S} w|_{V \ S} Y = deficit q A w (Y ∪ S)`
   for every `Y ⊆ V \ S`;
3. Consequently `Weak q A w` implies both `Weak q A|_S w|_S` and `Weak q A|_{V \ S} w|_{V \ S}`. -/
theorem scc_hereditary_weakness [DecidableEq V] {q : ℕ} {A : V → V → Prop}
    (hr : ∀ i, A i i) (w : V → ℝ) {S : Finset V} (hS : relImage A S ⊆ S) :
    let AS : S → S → Prop := fun a b => A a.1 b.1
    let wS : S → ℝ := fun a => w a.1
    let AC : {x : V // x ∉ S} → {x : V // x ∉ S} → Prop := fun a b => A a.1 b.1
    let wC : {x : V // x ∉ S} → ℝ := fun a => w a.1
    let embS : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let embC : {x : V // x ∉ S} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    (∀ X : Finset S, deficit q AS wS X = deficit q A w (X.map embS)) ∧
    (∀ Y : Finset {x : V // x ∉ S}, deficit q AC wC Y = deficit q A w (Y.map embC ∪ S)) ∧
    (Weak q A w → Weak q AS wS ∧ Weak q AC wC) := by
  intro AS wS AC wC embS embC
  have hS_pow : ∀ d u v, u ∈ S → RelPow A d u v → v ∈ S := by
    intro d
    induction d with
    | zero =>
      intro u v hu huv
      change u = v at huv
      exact huv ▸ hu
    | succ d ih =>
      intro u v hu ⟨x, hux, hxv⟩
      exact hS (image_mem_iff.mpr ⟨x, ih u x hu hux, hxv⟩)
  have hAS_pow : ∀ d (a b : S), RelPow AS d a b ↔ RelPow A d a.1 b.1 := by
    intro d
    induction d with
    | zero =>
      intro a b
      exact Subtype.ext_iff
    | succ d ih =>
      intro a b
      constructor
      · rintro ⟨x, hax, hxb⟩
        exact ⟨x.1, (ih a x).mp hax, hxb⟩
      · rintro ⟨x, hax, hxb⟩
        have hx : x ∈ S := hS_pow d a.1 x a.2 hax
        exact ⟨⟨x, hx⟩, (ih a ⟨x, hx⟩).mpr hax, hxb⟩
  have hAC_to_A : ∀ d (a b : {x : V // x ∉ S}), RelPow AC d a b → RelPow A d a.1 b.1 := by
    intro d
    induction d with
    | zero =>
      intro a b h
      exact congrArg Subtype.val h
    | succ d ih =>
      intro a b ⟨x, hax, hxb⟩
      exact ⟨x.1, ih a x hax, hxb⟩
  have hA_to_AC : ∀ d u v, RelPow A d u v → (hv : v ∉ S) →
      ∃ hu : u ∉ S, RelPow AC d ⟨u, hu⟩ ⟨v, hv⟩ := by
    intro d
    induction d with
    | zero =>
      intro u v huv hv
      change u = v at huv
      subst huv
      exact ⟨hv, rfl⟩
    | succ d ih =>
      intro u v ⟨x, hux, hxv⟩ hv
      have hx : x ∉ S := fun hxS => hv (hS (image_mem_iff.mpr ⟨x, hxS, hxv⟩))
      obtain ⟨hu, huxC⟩ := ih u x hux hx
      exact ⟨hu, ⟨⟨x, hx⟩, huxC, hxv⟩⟩
  have hImgS (d : ℕ) (X : Finset S) :
      relImage (RelPow A d) (X.map embS) = (relImage (RelPow AS d) X).map embS := by
    ext v
    simp only [image_mem_iff, mem_map, embS, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨u, ⟨a, ha, rfl⟩, huv⟩
      have hv : v ∈ S := hS_pow d a.1 v a.2 huv
      exact ⟨⟨v, hv⟩, ⟨a, ha, (hAS_pow d a ⟨v, hv⟩).mpr huv⟩, rfl⟩
    · rintro ⟨b, ⟨a, ha, hab⟩, rfl⟩
      exact ⟨a.1, ⟨a, ha, rfl⟩, (hAS_pow d a b).mp hab⟩
  have hImgC (d : ℕ) (Y : Finset {x : V // x ∉ S}) :
      relImage (RelPow A d) (Y.map embC ∪ S) = (relImage (RelPow AC d) Y).map embC ∪ S := by
    ext v
    simp only [image_mem_iff, mem_union, mem_map, embC, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨u, ⟨a, ha, rfl⟩ | huS, huv⟩
      · by_cases hv : v ∈ S
        · exact Or.inr hv
        · obtain ⟨_, hac⟩ := hA_to_AC d a.1 v huv hv
          exact Or.inl ⟨⟨v, hv⟩, ⟨a, ha, hac⟩, rfl⟩
      · exact Or.inr (hS_pow d u v huS huv)
    · rintro (⟨b, ⟨a, ha, hab⟩, rfl⟩ | hvS)
      · exact ⟨a.1, Or.inl ⟨a, ha, rfl⟩, hAC_to_A d a b hab⟩
      · exact ⟨v, Or.inr hvS, relPow_refl hr d v⟩
  have hdefS (X : Finset S) : deficit q AS wS X = deficit q A w (X.map embS) := by
    unfold deficit
    have h1 : relImage (RelPow A 1) (X.map embS) = (relImage (RelPow AS 1) X).map embS :=
      hImgS 1 X
    rw [relImage_one, relImage_one] at h1
    rw [h1, hImgS q X, sum_map, sum_map, sum_map]
    rfl
  have hdefC (Y : Finset {x : V // x ∉ S}) :
      deficit q AC wC Y = deficit q A w (Y.map embC ∪ S) := by
    have hdisj (Z : Finset {x : V // x ∉ S}) : Disjoint (Z.map embC) S :=
      disjoint_left.mpr fun v hv hvS => by
        obtain ⟨a, _, rfl⟩ := mem_map.mp hv
        exact a.2 hvS
    have h1 : relImage (RelPow A 1) (Y.map embC ∪ S) =
        (relImage (RelPow AC 1) Y).map embC ∪ S := hImgC 1 Y
    rw [relImage_one, relImage_one] at h1
    unfold deficit
    rw [h1, hImgC q Y, sum_union (hdisj _), sum_union (hdisj _), sum_union (hdisj _),
      sum_map, sum_map, sum_map]
    dsimp only [wC, embC, Function.Embedding.coeFn_mk]
    ring
  refine ⟨hdefS, hdefC, fun hweak => ⟨fun X => ?_, fun Y => ?_⟩⟩
  · rw [hdefS]; exact hweak _
  · rw [hdefC]; exact hweak _

/-- Reflexive digraph `G_q = C_{q+1}^{(1)} ⇒ {v} ⇒ C_{q+1}^{(2)}` on `Fin (2 * q + 3)`. -/
def gqRel (q : ℕ) (x y : Fin (2 * q + 3)) : Prop :=
  x = y ∨
  (x.1 < q + 1 ∧ y.1 < q + 1 ∧ y.1 = (x.1 + 1) % (q + 1)) ∨
  (x.1 < q + 1 ∧ y.1 = q + 1) ∨
  (x.1 = q + 1 ∧ q + 1 < y.1) ∨
  (q + 1 < x.1 ∧ q + 1 < y.1 ∧ y.1 - (q + 2) = (x.1 - (q + 2) + 1) % (q + 1))

/-- Positive vertex weights on `G_q`: `2 * q + 2` at the bridge vertex `q + 1` and `1`
on both `(q + 1)`-cycles. -/
def gqWeight (q : ℕ) (x : Fin (2 * q + 3)) : ℝ :=
  if x.1 = q + 1 then (2 * (q : ℝ) + 2) else 1

/-- The bridge vertex `v = q + 1` of `G_q`. -/
def gqBridge (q : ℕ) : Fin (2 * q + 3) :=
  ⟨q + 1, by omega⟩

private lemma cycle_has_exit {n : ℕ} (hn : 1 ≤ n) {S : Finset (Fin n)}
    (hne : S.Nonempty) (hproper : S ≠ univ) :
    ∃ a ∈ S, (⟨(a.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∉ S := by
  by_contra hno
  push Not at hno
  obtain ⟨a₀, ha₀⟩ := hne
  have hwalk : ∀ k : ℕ, (⟨(a₀.1 + k) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) ∈ S := by
    intro k
    induction k with
    | zero =>
      have heq : (⟨(a₀.1 + 0) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = a₀ := by
        apply Fin.ext
        simpa using Nat.mod_eq_of_lt a₀.2
      rwa [heq]
    | succ k ih =>
      have hstep := hno _ ih
      have heq : (⟨((a₀.1 + k) % n + 1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) =
          ⟨(a₀.1 + (k + 1)) % n, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext
        simp only
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      rwa [← heq]
  apply hproper
  ext b
  simp only [mem_univ, iff_true]
  have hb := hwalk (b.1 + (n - a₀.1))
  have heq : (⟨(a₀.1 + (b.1 + (n - a₀.1))) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = b := by
    apply Fin.ext
    simp only
    have hsum : a₀.1 + (b.1 + (n - a₀.1)) = b.1 + n := by have := a₀.2; omega
    rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt b.2]
  rwa [← heq]

/-- **All-`q` Non-Strongly-Connected Counterexample to Weighted-Hall Circulation:**
For every `q ≥ 2`, `G_q = C_{q+1}^{(1)} ⇒ {v} ⇒ C_{q+1}^{(2)}` on `Fin (2 * q + 3)` is
reflexive, `NoShortReturn q` (girth `q + 1 > q`), has positive weights `w > 0`, satisfies
`Weak q`, yet strictly violates Hall circulation at `{v}`:
`w(strictImage A {v}) = q + 1 < 2 * q + 2 = w v`. -/
theorem non_sc_hall_circ_counterexample {q : ℕ} (hq : 2 ≤ q) :
    (∀ x, gqRel q x x) ∧
    NoShortReturn q (gqRel q) ∧
    (∀ x, 0 < gqWeight q x) ∧
    Weak q (gqRel q) (gqWeight q) ∧
    ∑ u ∈ strictImage (gqRel q) {gqBridge q}, gqWeight q u < gqWeight q (gqBridge q) := by
  classical
  let A := gqRel q
  let w := gqWeight q
  let v := gqBridge q
  have hrefl : ∀ x, A x x := fun _ => Or.inl rfl
  let part (x : Fin (2 * q + 3)) : ℕ :=
    if x.1 < q + 1 then 0 else if x.1 = q + 1 then 1 else 2
  have hpart_step : ∀ x y, A x y → part x ≤ part y := by
    intro x y hxy
    rcases hxy with rfl | ⟨hx, hy, _⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy, _⟩
    · exact le_rfl
    · dsimp only [part]; split_ifs; omega
    · dsimp only [part]; split_ifs <;> omega
    · dsimp only [part]; split_ifs <;> omega
    · dsimp only [part]; split_ifs <;> omega
  have hpart_pow : ∀ m x y, RelPow A m x y → part x ≤ part y := by
    intro m
    induction m with
    | zero => intro x y h; change x = y at h; subst h; exact le_rfl
    | succ m ih => intro x y ⟨z, hxz, hzy⟩; exact (ih x z hxz).trans (hpart_step z y hzy)
  have hwalk0 : ∀ m x y, x.1 < q + 1 → y.1 < q + 1 → RelPow A m x y →
      ∃ k ≤ m, y.1 = (x.1 + k) % (q + 1) := by
    intro m
    induction m with
    | zero =>
      intro x y hx _ hxy
      change x = y at hxy; subst hxy
      exact ⟨0, le_rfl, (Nat.mod_eq_of_lt hx).symm⟩
    | succ m ih =>
      intro x y hx hy ⟨z, hxz, hzy⟩
      have hpz : part z = 0 := by
        have h1 : part x ≤ part z := hpart_pow m x z hxz
        have h2 : part z ≤ part y := hpart_step z y hzy
        have hpx : part x = 0 := by dsimp only [part]; split_ifs; omega
        have hpy : part y = 0 := by dsimp only [part]; split_ifs; omega
        omega
      have hz : z.1 < q + 1 := by
        dsimp only [part] at hpz
        split_ifs at hpz with h1 h2; omega
      obtain ⟨k, hkm, hzk⟩ := ih x z hx hz hxz
      rcases hzy with rfl | ⟨_, _, hstep⟩ | ⟨_, hbad⟩ | ⟨hbad, _⟩ | ⟨hbad, _, _⟩
      · exact ⟨k, by omega, hzk⟩
      · refine ⟨k + 1, by omega, ?_⟩
        rw [hstep, hzk, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
      · omega
      · omega
      · omega
  have hwalk2 : ∀ m x y, q + 1 < x.1 → q + 1 < y.1 → RelPow A m x y →
      ∃ k ≤ m, y.1 - (q + 2) = (x.1 - (q + 2) + k) % (q + 1) := by
    intro m
    induction m with
    | zero =>
      intro x y hx _ hxy
      change x = y at hxy; subst hxy
      exact ⟨0, le_rfl, (Nat.mod_eq_of_lt (by omega)).symm⟩
    | succ m ih =>
      intro x y hx hy ⟨z, hxz, hzy⟩
      have hpz : part z = 2 := by
        have h1 : part x ≤ part z := hpart_pow m x z hxz
        have h2 : part z ≤ part y := hpart_step z y hzy
        have hpx : part x = 2 := by dsimp only [part]; split_ifs <;> omega
        have hpy : part y = 2 := by dsimp only [part]; split_ifs <;> omega
        omega
      have hz : q + 1 < z.1 := by
        dsimp only [part] at hpz
        split_ifs at hpz with h1 h2 <;> omega
      obtain ⟨k, hkm, hzk⟩ := ih x z hx hz hxz
      rcases hzy with rfl | ⟨hbad, _, _⟩ | ⟨hbad, _⟩ | ⟨hbad, _⟩ | ⟨_, _, hstep⟩
      · exact ⟨k, by omega, hzk⟩
      · omega
      · omega
      · omega
      · refine ⟨k + 1, by omega, ?_⟩
        rw [hstep, hzk, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hcq : NoShortReturn q A := by
    intro i j hij hji
    have hp_eq : part i = part j := le_antisymm (hpart_step i j hij) (hpart_pow (q - 1) j i hji)
    rcases hij with rfl | ⟨hi, hj, hstep⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj, hstep⟩
    · rfl
    · obtain ⟨k, hkm, hret⟩ := hwalk0 (q - 1) j i hj hi hji
      rw [hstep, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc] at hret
      have hbad : (i.1 + (1 + k)) % (q + 1) ≠ i.1 := by
        have h1k : 1 ≤ 1 + k ∧ 1 + k < q + 1 := by omega
        by_cases hlt : i.1 + (1 + k) < q + 1
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have hsub : i.1 + (1 + k) - (q + 1) < q + 1 := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]; omega
      exact (hbad hret.symm).elim
    · dsimp only [part] at hp_eq; split_ifs at hp_eq; omega
    · dsimp only [part] at hp_eq; split_ifs at hp_eq <;> omega
    · obtain ⟨k, hkm, hret⟩ := hwalk2 (q - 1) j i hj hi hji
      rw [hstep, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc] at hret
      have hbad : (i.1 - (q + 2) + (1 + k)) % (q + 1) ≠ i.1 - (q + 2) := by
        have hr : i.1 - (q + 2) < q + 1 := by omega
        by_cases hlt : i.1 - (q + 2) + (1 + k) < q + 1
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have hsub : i.1 - (q + 2) + (1 + k) - (q + 1) < q + 1 := by omega
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hsub]; omega
      exact (hbad hret.symm).elim
  have hw_pos : ∀ x, 0 < w x := by
    intro x
    dsimp only [w, gqWeight]
    split_ifs <;> positivity
  let C1 : Finset (Fin (2 * q + 3)) := univ.filter fun x => x.1 < q + 1
  let C2 : Finset (Fin (2 * q + 3)) := univ.filter fun x => q + 1 < x.1
  have hC1_card : C1.card = q + 1 := by
    let f1 : Fin (q + 1) ↪ Fin (2 * q + 3) :=
      ⟨fun r : Fin (q + 1) => (⟨r.1, by omega⟩ : Fin (2 * q + 3)),
        fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 * q + 3) → ℕ) h)⟩
    have heq : C1 = (univ : Finset (Fin (q + 1))).map f1 := by
      ext x
      simp only [C1, mem_filter, mem_univ, true_and, mem_map]
      exact ⟨fun hx => ⟨⟨x.1, hx⟩, Fin.ext rfl⟩, by rintro ⟨r, rfl⟩; exact r.2⟩
    rw [heq, card_map, card_univ, Fintype.card_fin]
  have hC2_card : C2.card = q + 1 := by
    let f2 : Fin (q + 1) ↪ Fin (2 * q + 3) :=
      ⟨fun r : Fin (q + 1) => (⟨q + 2 + r.1, by omega⟩ : Fin (2 * q + 3)),
        fun a b h => Fin.ext (by have hv := congrArg Fin.val h; dsimp at hv; omega)⟩
    have heq : C2 = (univ : Finset (Fin (q + 1))).map f2 := by
      ext x
      simp only [C2, mem_filter, mem_univ, true_and, mem_map]
      refine ⟨fun hx => ⟨⟨x.1 - (q + 2), by omega⟩, Fin.ext ?_⟩, ?_⟩
      · change q + 2 + (x.1 - (q + 2)) = x.1; omega
      · rintro ⟨r, rfl⟩; change q + 1 < q + 2 + r.1; omega
    rw [heq, card_map, card_univ, Fintype.card_fin]
  have hC1_w (S : Finset (Fin (2 * q + 3))) (hS : S ⊆ C1) : ∑ x ∈ S, w x = (S.card : ℝ) := by
    have h1 (x : Fin (2 * q + 3)) (hx : x ∈ S) : w x = 1 := by
      have hx1 : x.1 < q + 1 := (mem_filter.mp (hS hx)).2
      simp [w, gqWeight, show x.1 ≠ q + 1 by omega]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
  have hC2_w (S : Finset (Fin (2 * q + 3))) (hS : S ⊆ C2) : ∑ x ∈ S, w x = (S.card : ℝ) := by
    have h1 (x : Fin (2 * q + 3)) (hx : x ∈ S) : w x = 1 := by
      have hx2 : q + 1 < x.1 := (mem_filter.mp (hS hx)).2
      simp [w, gqWeight, show x.1 ≠ q + 1 by omega]
    rw [sum_congr rfl h1, sum_const, nsmul_eq_mul, mul_one]
  have hC1_exit : ∀ X : Finset (Fin (2 * q + 3)),
      (X ∩ C1).Nonempty → X ∩ C1 ≠ C1 → ∃ y ∈ C1 \ X, y ∈ exits A X := by
    intro X hne hprop
    let S : Finset (Fin (q + 1)) := univ.filter fun r => (⟨r.1, by omega⟩ : Fin (2 * q + 3)) ∈ X
    have hSne : S.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨hxX, hxC⟩ := mem_inter.mp hx
      have hx1 : x.1 < q + 1 := (mem_filter.mp hxC).2
      exact ⟨⟨x.1, hx1⟩, mem_filter.mpr ⟨mem_univ _, by simpa using hxX⟩⟩
    have hSprop : S ≠ univ := by
      intro hall
      apply hprop
      ext x
      simp only [mem_inter, C1, mem_filter, mem_univ, true_and]
      refine ⟨fun h => h.2, fun hx => ⟨?_, hx⟩⟩
      have hmem : (⟨x.1, hx⟩ : Fin (q + 1)) ∈ S := hall ▸ mem_univ _
      simpa using (mem_filter.mp hmem).2
    obtain ⟨a, haS, haNot⟩ := cycle_has_exit (by omega : 1 ≤ q + 1) hSne hSprop
    have hmod_lt : (a.1 + 1) % (q + 1) < q + 1 := Nat.mod_lt _ (by omega)
    let x : Fin (2 * q + 3) := ⟨a.1, by omega⟩
    let y : Fin (2 * q + 3) := ⟨(a.1 + 1) % (q + 1), by omega⟩
    have hxX : x ∈ X := (mem_filter.mp haS).2
    have hyNotX : y ∉ X := fun hyX => haNot (mem_filter.mpr ⟨mem_univ _, hyX⟩)
    have hxy : A x y := Or.inr (Or.inl ⟨a.2, hmod_lt, rfl⟩)
    refine ⟨y, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hmod_lt⟩, hyNotX⟩,
      mem_sdiff.mpr ⟨image_mem_iff.mpr ⟨x, hxX, hxy⟩, hyNotX⟩⟩
  have hC2_exit : ∀ X : Finset (Fin (2 * q + 3)),
      (X ∩ C2).Nonempty → X ∩ C2 ≠ C2 → ∃ y ∈ C2 \ X, y ∈ exits A X := by
    intro X hne hprop
    let S : Finset (Fin (q + 1)) :=
      univ.filter fun r => (⟨q + 2 + r.1, by omega⟩ : Fin (2 * q + 3)) ∈ X
    have hSne : S.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨hxX, hxC⟩ := mem_inter.mp hx
      have hx2 : q + 1 < x.1 := (mem_filter.mp hxC).2
      refine ⟨⟨x.1 - (q + 2), by omega⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
      convert hxX using 1
      apply Fin.ext; dsimp; omega
    have hSprop : S ≠ univ := by
      intro hall
      apply hprop
      ext x
      simp only [mem_inter, C2, mem_filter, mem_univ, true_and]
      refine ⟨fun h => h.2, fun hx => ⟨?_, hx⟩⟩
      have hmem : (⟨x.1 - (q + 2), by omega⟩ : Fin (q + 1)) ∈ S := hall ▸ mem_univ _
      have hmemX := (mem_filter.mp hmem).2
      convert hmemX using 1
      apply Fin.ext; dsimp; omega
    obtain ⟨a, haS, haNot⟩ := cycle_has_exit (by omega : 1 ≤ q + 1) hSne hSprop
    have hmod_lt : (a.1 + 1) % (q + 1) < q + 1 := Nat.mod_lt _ (by omega)
    let x : Fin (2 * q + 3) := ⟨q + 2 + a.1, by omega⟩
    let y : Fin (2 * q + 3) := ⟨q + 2 + (a.1 + 1) % (q + 1), by omega⟩
    have hxX : x ∈ X := (mem_filter.mp haS).2
    have hyNotX : y ∉ X := fun hyX => haNot (mem_filter.mpr ⟨mem_univ _, hyX⟩)
    have hxy : A x y :=
      Or.inr (Or.inr (Or.inr (Or.inr ⟨by dsimp [x]; omega, by dsimp [y]; omega, by
        dsimp [x, y]
        rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]⟩)))
    refine ⟨y, mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by dsimp [y]; omega⟩, hyNotX⟩,
      mem_sdiff.mpr ⟨image_mem_iff.mpr ⟨x, hxX, hxy⟩, hyNotX⟩⟩
  have hweak : Weak q A w := by
    intro X
    rw [deficit_eq_exits hrefl]
    have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    by_cases hX1 : (X ∩ C1).Nonempty
    · by_cases hvX : v ∈ X
      · have hC2_sub_ex1 : C2 \ X ⊆ exits A X := by
          intro y hy
          obtain ⟨hyC2, hyNotX⟩ := mem_sdiff.mp hy
          have hy2 : q + 1 < y.1 := (mem_filter.mp hyC2).2
          exact mem_sdiff.mpr ⟨image_mem_iff.mpr
            ⟨v, hvX, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hy2⟩)))⟩, hyNotX⟩
        have hexq_sub : exits (RelPow A q) X ⊆ (C1 \ X) ∪ (C2 \ X) := by
          intro y hy
          obtain ⟨_, hyNotX⟩ := mem_sdiff.mp hy
          by_cases h1 : y.1 < q + 1
          · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, h1⟩, hyNotX⟩)
          · by_cases h2 : y.1 = q + 1
            · exact (hyNotX ((Fin.ext h2 : y = v).symm ▸ hvX)).elim
            · exact mem_union_right _
                (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, by omega⟩, hyNotX⟩)
        by_cases hX1_full : X ∩ C1 = C1
        · have hC1_empty : C1 \ X = ∅ := by
            ext y
            simp only [mem_sdiff, notMem_empty, iff_false, not_and, not_not]
            intro hyC1
            exact (mem_inter.mp (hX1_full.symm ▸ hyC1)).1
          rw [hC1_empty, empty_union] at hexq_sub
          have hle1 := sum_le_sum_of_subset_of_nonneg hexq_sub fun y _ _ => (hw_pos y).le
          have hle2 := sum_le_sum_of_subset_of_nonneg hC2_sub_ex1 fun y _ _ => (hw_pos y).le
          have hnn : 0 ≤ ∑ y ∈ C2 \ X, w y := sum_nonneg fun y _ => (hw_pos y).le
          nlinarith
        · obtain ⟨y₁, hy₁C1, hy₁ex⟩ := hC1_exit X hX1 hX1_full
          have hy₁_notC2 : y₁ ∉ C2 \ X := fun h => by
            have h1 := (mem_filter.mp (mem_sdiff.mp hy₁C1).1).2
            have h2 := (mem_filter.mp (mem_sdiff.mp h).1).2
            omega
          have hsub_ex1 : insert y₁ (C2 \ X) ⊆ exits A X :=
            insert_subset_iff.mpr ⟨hy₁ex, hC2_sub_ex1⟩
          have hex1_ge : 1 + ∑ y ∈ C2 \ X, w y ≤ ∑ y ∈ exits A X, w y := by
            have h1 := sum_le_sum_of_subset_of_nonneg hsub_ex1 fun y _ _ => (hw_pos y).le
            rw [sum_insert hy₁_notC2] at h1
            have hwy1 : w y₁ = 1 := by
              have hlt := (mem_filter.mp (mem_sdiff.mp hy₁C1).1).2
              simp [w, gqWeight, show y₁.1 ≠ q + 1 by omega]
            linarith
          have hdisj12 : Disjoint (C1 \ X) (C2 \ X) :=
            disjoint_left.mpr fun y h1 h2 => by
              have ha := (mem_filter.mp (mem_sdiff.mp h1).1).2
              have hb := (mem_filter.mp (mem_sdiff.mp h2).1).2
              omega
          have hC1_card_le : (C1 \ X).card ≤ q := by
            have h1 := card_sdiff_add_card_inter C1 X
            rw [inter_comm] at h1
            have hpos : 1 ≤ (X ∩ C1).card := card_pos.mpr hX1
            omega
          have hexq_le : ∑ y ∈ exits (RelPow A q) X, w y ≤ (q : ℝ) + ∑ y ∈ C2 \ X, w y := by
            have h1 := sum_le_sum_of_subset_of_nonneg hexq_sub fun y _ _ => (hw_pos y).le
            rw [sum_union hdisj12, hC1_w (C1 \ X) sdiff_subset] at h1
            have hcast : ((C1 \ X).card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hC1_card_le
            linarith
          have hnn : 0 ≤ ∑ y ∈ C2 \ X, w y := sum_nonneg fun y _ => (hw_pos y).le
          nlinarith
      · have ⟨x₀, hx₀⟩ := hX1
        obtain ⟨hx₀X, hx₀C1⟩ := mem_inter.mp hx₀
        have hv_ex1 : v ∈ exits A X :=
          mem_sdiff.mpr ⟨image_mem_iff.mpr
            ⟨x₀, hx₀X, Or.inr (Or.inr (Or.inl ⟨(mem_filter.mp hx₀C1).2, rfl⟩))⟩, hvX⟩
        have hwv : w v = 2 * (q : ℝ) + 2 := by simp [w, gqWeight, v, gqBridge]
        by_cases hX1_full : X ∩ C1 = C1
        · have hexq_sub : exits (RelPow A q) X ⊆ insert v C2 := by
            intro y hy
            obtain ⟨_, hyNotX⟩ := mem_sdiff.mp hy
            by_cases h1 : y.1 < q + 1
            · have hyC1 : y ∈ C1 := mem_filter.mpr ⟨mem_univ _, h1⟩
              exact (hyNotX (mem_inter.mp (hX1_full.symm ▸ hyC1)).1).elim
            · by_cases h2 : y.1 = q + 1
              · exact mem_insert.mpr (Or.inl (Fin.ext h2))
              · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, by omega⟩)
          have hv_notC2 : v ∉ C2 := by simp [C2, v, gqBridge]
          have hex1_ge : 2 * (q : ℝ) + 2 ≤ ∑ y ∈ exits A X, w y := by
            have h1 := single_le_sum (fun y _ => (hw_pos y).le) hv_ex1
            linarith
          have hexq_le : ∑ y ∈ exits (RelPow A q) X, w y ≤ 3 * (q : ℝ) + 3 := by
            have h1 := sum_le_sum_of_subset_of_nonneg hexq_sub fun y _ _ => (hw_pos y).le
            rw [sum_insert hv_notC2, hwv, hC2_w C2 Subset.rfl, hC2_card] at h1
            push_cast at h1
            linarith
          nlinarith
        · obtain ⟨y₁, hy₁C1, hy₁ex⟩ := hC1_exit X hX1 hX1_full
          have hne_vy : v ≠ y₁ := fun he => by
            have h1 := (mem_filter.mp (mem_sdiff.mp hy₁C1).1).2
            rw [← he] at h1
            dsimp [v, gqBridge] at h1
            omega
          have hex1_ge : 2 * (q : ℝ) + 3 ≤ ∑ y ∈ exits A X, w y := by
            have hsub : ({v, y₁} : Finset (Fin (2 * q + 3))) ⊆ exits A X :=
              insert_subset_iff.mpr ⟨hv_ex1, singleton_subset_iff.mpr hy₁ex⟩
            have h1 := sum_le_sum_of_subset_of_nonneg hsub fun y _ _ => (hw_pos y).le
            rw [sum_pair hne_vy, hwv] at h1
            have hwy1 : w y₁ = 1 := by
              have hlt := (mem_filter.mp (mem_sdiff.mp hy₁C1).1).2
              simp [w, gqWeight, show y₁.1 ≠ q + 1 by omega]
            linarith
          have htot_w : ∑ y : Fin (2 * q + 3), w y = 4 * (q : ℝ) + 4 := by
            have hdisj1 : Disjoint C1 C2 := disjoint_left.mpr fun y h1 h2 => by
              have ha := (mem_filter.mp h1).2
              have hb := (mem_filter.mp h2).2
              omega
            have hv_not12 : v ∉ C1 ∪ C2 := by simp [C1, C2, v, gqBridge]
            have hcov : insert v (C1 ∪ C2) = univ := by
              ext y
              simp only [mem_insert, mem_union, C1, C2, mem_filter, mem_univ, true_and, iff_true]
              by_cases h1 : y.1 < q + 1
              · exact Or.inr (Or.inl h1)
              · by_cases h2 : y.1 = q + 1
                · exact Or.inl (Fin.ext h2)
                · exact Or.inr (Or.inr (by omega))
            rw [← hcov, sum_insert hv_not12, sum_union hdisj1, hwv,
              hC1_w C1 Subset.rfl, hC2_w C2 Subset.rfl, hC1_card, hC2_card]
            push_cast; ring
          have hexq_sub : exits (RelPow A q) X ⊆ univ.erase x₀ :=
            fun y hy => mem_erase.mpr ⟨fun he => (mem_sdiff.mp hy).2 (he ▸ hx₀X), mem_univ y⟩
          have hexq_le : ∑ y ∈ exits (RelPow A q) X, w y ≤ 4 * (q : ℝ) + 3 := by
            have h1 := sum_le_sum_of_subset_of_nonneg hexq_sub fun y _ _ => (hw_pos y).le
            have h2 := sum_erase_add (univ : Finset (Fin (2 * q + 3))) w (mem_univ x₀)
            have hwx0 : w x₀ = 1 := by
              have hlt := (mem_filter.mp hx₀C1).2
              simp [w, gqWeight, show x₀.1 ≠ q + 1 by omega]
            linarith
          nlinarith
    · have hX1_empty : ∀ x ∈ X, ¬ x.1 < q + 1 := fun x hx hx1 =>
        hX1 ⟨x, mem_inter.mpr ⟨hx, mem_filter.mpr ⟨mem_univ _, hx1⟩⟩⟩
      by_cases hvX : v ∈ X
      · have hC2_sub_ex1 : C2 \ X ⊆ exits A X := by
          intro y hy
          obtain ⟨hyC2, hyNotX⟩ := mem_sdiff.mp hy
          exact mem_sdiff.mpr ⟨image_mem_iff.mpr
            ⟨v, hvX, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, (mem_filter.mp hyC2).2⟩)))⟩, hyNotX⟩
        have hexq_sub_C2 : exits (RelPow A q) X ⊆ C2 \ X := by
          intro y hy
          obtain ⟨hyImg, hyNotX⟩ := mem_sdiff.mp hy
          obtain ⟨x, hxX, hxy⟩ := image_mem_iff.mp hyImg
          have hpx : 1 ≤ part x := by
            have hnx := hX1_empty x hxX
            dsimp only [part]; simp [hnx]; split_ifs <;> omega
          have hpy : 1 ≤ part y := hpx.trans (hpart_pow q x y hxy)
          have hy2 : q + 1 < y.1 := by
            have hyne : y.1 ≠ q + 1 := fun h => hyNotX ((Fin.ext h : y = v).symm ▸ hvX)
            dsimp only [part] at hpy
            split_ifs at hpy <;> omega
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy2⟩, hyNotX⟩
        have hle1 := sum_le_sum_of_subset_of_nonneg hexq_sub_C2 fun y _ _ => (hw_pos y).le
        have hle2 := sum_le_sum_of_subset_of_nonneg hC2_sub_ex1 fun y _ _ => (hw_pos y).le
        have hnn : 0 ≤ ∑ y ∈ C2 \ X, w y := sum_nonneg fun y _ => (hw_pos y).le
        nlinarith
      · have hX_sub_C2 : X ⊆ C2 := by
          intro x hx
          have hnx := hX1_empty x hx
          have hnev : x.1 ≠ q + 1 := fun h => hvX ((Fin.ext h : x = v) ▸ hx)
          exact mem_filter.mpr ⟨mem_univ _, by omega⟩
        have hexq_sub : exits (RelPow A q) X ⊆ C2 \ X := by
          intro y hy
          obtain ⟨hyImg, hyNotX⟩ := mem_sdiff.mp hy
          obtain ⟨x, hxX, hxy⟩ := image_mem_iff.mp hyImg
          have hx2 : q + 1 < x.1 := (mem_filter.mp (hX_sub_C2 hxX)).2
          have hpx : part x = 2 := by dsimp only [part]; split_ifs <;> omega
          have hpy : 2 ≤ part y := hpx ▸ hpart_pow q x y hxy
          have hy2 : q + 1 < y.1 := by
            dsimp only [part] at hpy
            split_ifs at hpy <;> omega
          exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hy2⟩, hyNotX⟩
        rcases X.eq_empty_or_nonempty with rfl | hXne
        · simp [exits, relImage]
        · by_cases hX_full : X = C2
          · have hC2_empty : C2 \ X = ∅ := by simp [hX_full]
            rw [hC2_empty] at hexq_sub
            have heq0 : exits (RelPow A q) X = ∅ := subset_empty.mp hexq_sub
            rw [heq0, sum_empty, sub_zero]
            exact mul_nonneg (by positivity) (sum_nonneg fun y _ => (hw_pos y).le)
          · have hXC2 : X ∩ C2 = X := inter_eq_left.mpr hX_sub_C2
            obtain ⟨y₂, hy₂C2, hy₂ex⟩ := hC2_exit X (hXC2.symm ▸ hXne) (hXC2.symm ▸ hX_full)
            have hex1_ge : 1 ≤ ∑ y ∈ exits A X, w y := by
              have h1 := single_le_sum (fun y _ => (hw_pos y).le) hy₂ex
              have hwy2 : w y₂ = 1 := by
                have hgt := (mem_filter.mp (mem_sdiff.mp hy₂C2).1).2
                simp [w, gqWeight, show y₂.1 ≠ q + 1 by omega]
              linarith
            have hC2_le : (C2 \ X).card ≤ q := by
              have h1 := card_sdiff_add_card_inter C2 X
              rw [inter_comm, hXC2] at h1
              have hpos : 1 ≤ X.card := card_pos.mpr hXne
              omega
            have hexq_le : ∑ y ∈ exits (RelPow A q) X, w y ≤ (q : ℝ) := by
              have h1 := sum_le_sum_of_subset_of_nonneg hexq_sub fun y _ _ => (hw_pos y).le
              rw [hC2_w (C2 \ X) sdiff_subset] at h1
              have hcast : ((C2 \ X).card : ℝ) ≤ (q : ℝ) := by exact_mod_cast hC2_le
              linarith
            nlinarith
  have hstrict_v : strictImage A {v} = C2 := by
    ext y
    simp only [mem_strictImage, mem_singleton, OffDiag, C2, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x, rfl, hxy, hne⟩
      rcases hxy with rfl | ⟨hbad, _, _⟩ | ⟨hbad, _⟩ | ⟨_, hy2⟩ | ⟨hbad, _, _⟩
      · exact (hne rfl).elim
      · dsimp [v, gqBridge] at hbad; omega
      · dsimp [v, gqBridge] at hbad; omega
      · exact hy2
      · dsimp [v, gqBridge] at hbad; omega
    · intro hy2
      refine ⟨v, rfl, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hy2⟩))), fun he => ?_⟩
      rw [← he] at hy2
      dsimp [v, gqBridge] at hy2
      omega
  refine ⟨hrefl, hcq, hw_pos, hweak, ?_⟩
  change ∑ u ∈ strictImage A {v}, w u < w v
  rw [hstrict_v, hC2_w C2 Subset.rfl, hC2_card]
  have hwv : w v = 2 * (q : ℝ) + 2 := by simp [w, gqWeight, v, gqBridge]
  rw [hwv]
  push_cast
  linarith

private lemma strictImage_nonempty_of_sc {A : V → V → Prop}
    (sc : ∀ u v, Relation.ReflTransGen A u v) (hcard : 2 ≤ Fintype.card V)
    {Z : Finset V} (hZ : Z.Nonempty) : (strictImage A Z).Nonempty := by
  obtain ⟨z, hz⟩ := hZ
  have hex : ∃ y : V, y ≠ z := by
    by_contra hno
    push Not at hno
    have hsub : (univ : Finset V) ⊆ {z} := fun y _ => mem_singleton.mpr (hno y)
    have hle := card_le_card hsub
    simp only [card_univ, card_singleton] at hle
    omega
  obtain ⟨y, hyz⟩ := hex
  have hstep : ∀ u : V, Relation.ReflTransGen A z u → u ≠ z → ∃ x, OffDiag A z x := by
    intro u hp
    induction hp with
    | refl => intro h; exact (h rfl).elim
    | @tail a b _ hab ih =>
      intro hbz
      by_cases haz : a = z
      · subst haz; exact ⟨b, hab, Ne.symm hbz⟩
      · exact ih haz
  obtain ⟨x, hzx⟩ := hstep y (sc z y) hyz
  exact ⟨x, mem_strictImage.mpr ⟨z, hz, hzx⟩⟩

private lemma relImage_pow_univ_of_sc {A : V → V → Prop} (hr : ∀ i, A i i)
    (sc : ∀ u v, Relation.ReflTransGen A u v) {Y₀ : Finset V} (hY₀ : Y₀.Nonempty) :
    relImage (RelPow A (Fintype.card V)) Y₀ = univ := by
  classical
  let Y (t : ℕ) : Finset V := relImage (RelPow A t) Y₀
  have hstep (t : ℕ) : Y (t + 1) = relImage A (Y t) := relImage_succ A t Y₀
  have hmono (t : ℕ) : Y t ⊆ Y (t + 1) := by
    rw [hstep]
    exact subset_relImage_of_refl hr (Y t)
  have hclosed (t : ℕ) (heq : Y (t + 1) = Y t) : Y t = univ := by
    obtain ⟨y₀, hy₀⟩ := hY₀
    have hy₀_sub : ∀ s, Y 0 ⊆ Y s := by
      intro s
      induction s with
      | zero => exact Subset.rfl
      | succ s ih => exact ih.trans (hmono s)
    have hy₀t : y₀ ∈ Y t := hy₀_sub t (by simpa [Y, relImage_zero] using hy₀)
    ext v
    simp only [mem_univ, iff_true]
    have hreach : ∀ u, Relation.ReflTransGen A y₀ u → u ∈ Y t := by
      intro u hp
      induction hp with
      | refl => exact hy₀t
      | @tail a b _ hab ih =>
        rw [← heq, hstep]
        exact image_mem_iff.mpr ⟨a, ih, hab⟩
    exact hreach v (sc y₀ v)
  by_contra hne
  have hlt_all : ∀ t < Fintype.card V, (Y t).card < (Y (t + 1)).card := by
    intro t ht
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hmono t, fun heq => hne ?_⟩)
    have htop : Y t = univ := hclosed t heq.symm
    have hsub : Y t ⊆ Y (Fintype.card V) := by
      have hle : ∀ d, Y t ⊆ Y (t + d) := by
        intro d
        induction d with
        | zero => exact Subset.rfl
        | succ d ih => exact ih.trans (hmono (t + d))
      simpa [Nat.add_sub_of_le (Nat.le_of_lt ht)] using hle (Fintype.card V - t)
    exact Subset.antisymm (subset_univ _) (htop ▸ hsub)
  have hgrow : ∀ t ≤ Fintype.card V, (Y 0).card + t ≤ (Y t).card := by
    intro t ht
    induction t with
    | zero => simp
    | succ s ih =>
      have h1 := ih (by omega)
      have h2 := hlt_all s (by omega)
      omega
  have hY0_pos : 1 ≤ (Y 0).card := by
    rw [show Y 0 = Y₀ by simp [Y, relImage_zero]]
    exact card_pos.mpr hY₀
  have h1 := hgrow (Fintype.card V) le_rfl
  have h2 : (Y (Fintype.card V)).card ≤ Fintype.card V := card_le_univ _
  omega

private lemma absorption_relImage [DecidableEq V] {A : V → V → Prop} (hr : ∀ i, A i i)
    {Z Y₀ K : Finset V} (hY : strictImage A Z ⊆ Y₀) (hK : K ⊆ Z) :
    ∀ d : ℕ, 1 ≤ d → relImage (RelPow A d) (Y₀ ∪ K) = relImage (RelPow A d) Y₀ ∪ K := by
  have h1 : ∀ Y' : Finset V, strictImage A Z ⊆ Y' →
      relImage A (Y' ∪ K) = relImage A Y' ∪ K := by
    intro Y' hY'
    ext v
    simp only [image_mem_iff, mem_union]
    constructor
    · rintro ⟨u, huY | huK, huv⟩
      · exact Or.inl ⟨u, huY, huv⟩
      · by_cases heq : u = v
        · exact Or.inr (heq ▸ huK)
        · exact Or.inl ⟨v, hY' (mem_strictImage.mpr ⟨u, hK huK, huv, heq⟩), hr v⟩
    · rintro (⟨u, huY, huv⟩ | hvK)
      · exact ⟨u, Or.inl huY, huv⟩
      · exact ⟨v, Or.inr hvK, hr v⟩
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    rw [relImage_one, relImage_one]
    exact h1 Y₀ hY
  | succ k hk ih =>
    rw [relImage_succ, relImage_succ, ih]
    exact h1 _ (hY.trans (subset_relImage_of_refl (relPow_refl hr k) Y₀))

/-- **All-`q` Universal Absorption & Potential Telescoping Law:**
On any finite strongly connected reflexive digraph `A` (`2 ≤ |V|`) with `Weak q A w` (`q ≥ 2`),
every nonempty subset `Z : Finset V` satisfies
`(q - 1) * w(Z \ strictImage A Z) ≤ p_w q A w (strictImage A Z)`. -/
theorem universal_absorption_law [DecidableEq V] {q : ℕ} (hq : 2 ≤ q)
    {A : V → V → Prop} (hr : ∀ i, A i i)
    (sc : ∀ u v, Relation.ReflTransGen A u v) (hcard : 2 ≤ Fintype.card V)
    {w : V → ℝ} (weak : Weak q A w) {Z : Finset V} (hZ : Z.Nonempty) :
    ((q : ℝ) - 1) * ∑ v ∈ Z \ strictImage A Z, w v ≤ p_w q A w (strictImage A Z) := by
  let Y₀ := strictImage A Z
  have hY₀_ne : Y₀.Nonempty := strictImage_nonempty_of_sc sc hcard hZ
  let Y (t : ℕ) : Finset V := relImage (RelPow A t) Y₀
  have hY_pow (t d : ℕ) : relImage (RelPow A d) (Y t) = Y (t + d) := by
    dsimp only [Y]
    rw [← relImage_comp_eq]
    have hcomp : CompRel (RelPow A t) (RelPow A d) = RelPow A (t + d) := by
      ext u v; exact (relPow_add t d u v).symm
    rw [hcomp]
  have hY_mono : ∀ a b, a ≤ b → Y a ⊆ Y b := fun a b hab => by
    intro v hv
    obtain ⟨u, hu, huv⟩ := image_mem_iff.mp hv
    exact image_mem_iff.mpr ⟨u, hu, relPow_mono hr hab huv⟩
  let H (t : ℕ) : Finset V := (Y (t + 1) \ Y t) ∩ Z
  let Yt (t : ℕ) : Finset V := Y t ∪ H t
  have hstep_ineq (t : ℕ) :
      ((q : ℝ) - 1) * ∑ v ∈ H t, w v ≤ p_w q A w (Y t) - p_w q A w (Y (t + 1)) := by
    have hdisj : Disjoint (Y t) (H t) :=
      disjoint_left.mpr fun v hv1 hv2 => (mem_sdiff.mp (mem_inter.mp hv2).1).2 hv1
    have hYt_pow (d : ℕ) (hd : 1 ≤ d) : relImage (RelPow A d) (Yt t) = Y (t + d) := by
      have habs := absorption_relImage hr (Y₀ := Y t) (K := H t)
        (subset_relImage_of_refl (relPow_refl hr t) Y₀) inter_subset_right d hd
      rw [habs, hY_pow t d]
      refine union_eq_left.mpr fun v hv => ?_
      exact hY_mono (t + 1) (t + d) (by omega) (mem_sdiff.mp (mem_inter.mp hv).1).1
    have hYt_img1 : relImage A (Yt t) = Y (t + 1) := by
      rw [← relImage_one, hYt_pow 1 le_rfl]
    have hp_Yt : p_w q A w (Yt t) = p_w q A w (Y t) - ((q : ℝ) - 1) * ∑ v ∈ H t, w v := by
      unfold p_w
      have hrange : range q = insert 0 (Icc 1 (q - 1)) := by
        ext d; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hrange, sum_insert (by simp only [mem_Icc]; omega),
        sum_insert (by simp only [mem_Icc]; omega),
        relImage_zero, relImage_zero, sub_self, sub_self, zero_add, zero_add]
      have hcongr : ∑ d ∈ Icc 1 (q - 1),
          ((∑ v ∈ relImage (RelPow A d) (Yt t), w v) - ∑ v ∈ Yt t, w v) =
          ∑ d ∈ Icc 1 (q - 1),
            (((∑ v ∈ relImage (RelPow A d) (Y t), w v) - ∑ v ∈ Y t, w v) -
              ∑ v ∈ H t, w v) := by
        refine sum_congr rfl fun d hd => ?_
        have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
        rw [hYt_pow d hd1, hY_pow t d, sum_union hdisj]
        ring
      rw [hcongr, sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard_eq : ((q - 1 + 1 - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        have hnat : q - 1 + 1 - 1 = q - 1 := by omega
        rw [hnat, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      rw [hcard_eq]
    have hweak_t := weak (Yt t)
    rw [← potential_difference, hYt_img1, hp_Yt] at hweak_t
    linarith
  let N := Fintype.card V
  have hYN : Y N = univ := relImage_pow_univ_of_sc hr sc hY₀_ne
  have hp_univ : p_w q A w univ = 0 := by
    unfold p_w
    refine sum_eq_zero fun d _ => ?_
    have huniv : relImage (RelPow A d) univ = univ :=
      Subset.antisymm (subset_univ _) (subset_relImage_of_refl (relPow_refl hr d) univ)
    rw [huniv, sub_self]
  have hpw : ((range N : Finset ℕ) : Set ℕ).PairwiseDisjoint H := by
    intro a ha b hb hab
    wlog hlt : a < b generalizing a b
    · exact (this hb ha hab.symm (by omega)).symm
    refine disjoint_left.mpr fun v hv1 hv2 => ?_
    have h1 : v ∈ Y (a + 1) := (mem_sdiff.mp (mem_inter.mp hv1).1).1
    have h2 : v ∉ Y b := (mem_sdiff.mp (mem_inter.mp hv2).1).2
    exact h2 (hY_mono (a + 1) b (by omega) h1)
  have hbiU : (range N).biUnion H = Z \ Y₀ := by
    ext v
    simp only [mem_biUnion, mem_range, mem_sdiff, H, mem_inter]
    constructor
    · rintro ⟨t, _, ⟨_, hvt⟩, hvZ⟩
      refine ⟨hvZ, fun hv0 => hvt (hY_mono 0 t (Nat.zero_le t) ?_)⟩
      simpa [Y, relImage_zero] using hv0
    · rintro ⟨hvZ, hvNot0⟩
      have hex : ∃ t, v ∈ Y t := ⟨N, hYN ▸ mem_univ v⟩
      let t₀ := Nat.find hex
      have ht₀_mem : v ∈ Y t₀ := Nat.find_spec hex
      have ht₀_pos : 0 < t₀ := by
        by_contra h0
        have heq0 : t₀ = 0 := by omega
        rw [heq0] at ht₀_mem
        exact hvNot0 (by simpa [Y, relImage_zero] using ht₀_mem)
      have ht₀_le : t₀ ≤ N := Nat.find_min' hex (hYN ▸ mem_univ v)
      have hprev : v ∉ Y (t₀ - 1) := Nat.find_min hex (by omega)
      refine ⟨t₀ - 1, by omega, ⟨?_, hprev⟩, hvZ⟩
      rwa [show t₀ - 1 + 1 = t₀ by omega]
  have hsum_le := sum_le_sum (s := range N) fun t _ => hstep_ineq t
  rw [← mul_sum, ← sum_biUnion hpw, hbiU] at hsum_le
  have htel : ∑ t ∈ range N, (p_w q A w (Y t) - p_w q A w (Y (t + 1))) =
      p_w q A w (Y 0) - p_w q A w (Y N) := by
    have h1 := sum_range_sub' (fun t => p_w q A w (Y t)) N
    linarith
  rw [htel, hYN, hp_univ, sub_zero] at hsum_le
  simpa [Y, relImage_zero] using hsum_le

/-- **All-`q` Unconditional Singleton Weighted-Hall Lower Bound:**
On any strongly connected reflexive `NoShortReturn q A` digraph (`2 ≤ q`, `2 ≤ |V|`) with
nonnegative weak weights `w`, every vertex `v` satisfies
`w v / (q - 1) ≤ ∑ u ∈ strictImage A {v}, w u`. -/
theorem singleton_hall_circ_lower_bound {q : ℕ} (hq : 2 ≤ q)
    {A : V → V → Prop} (hr : ∀ i, A i i) (hcq : NoShortReturn q A)
    (sc : ∀ u v, Relation.ReflTransGen A u v) (hcard : 2 ≤ Fintype.card V)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (weak : Weak q A w) (v : V) :
    w v / ((q : ℝ) - 1) ≤ ∑ u ∈ strictImage A {v}, w u := by
  classical
  let Y₀ := strictImage A {v}
  have hv_notY0 : v ∉ Y₀ := by
    intro hv
    obtain ⟨x, hx, _, hne⟩ := mem_strictImage.mp hv
    exact hne (mem_singleton.mp hx)
  have hexq : exits (RelPow A q) {v} = relImage (RelPow A (q - 1)) Y₀ := by
    ext y
    simp only [exits, mem_sdiff, image_mem_iff, mem_singleton, Y₀, mem_strictImage]
    constructor
    · rintro ⟨⟨x, rfl, hxy⟩, hne⟩
      obtain ⟨u, hvu, huy⟩ := (offDiag_relPow_iff hq hr hcq).mp ⟨hxy, Ne.symm hne⟩
      exact ⟨u, ⟨x, rfl, hvu⟩, huy⟩
    · rintro ⟨u, ⟨x, rfl, hxu⟩, huy⟩
      obtain ⟨hAq, hne⟩ := (offDiag_relPow_iff hq hr hcq).mpr ⟨u, hxu, huy⟩
      exact ⟨⟨x, rfl, hAq⟩, Ne.symm hne⟩
  have hweak_v := weak {v}
  rw [deficit_eq_exits hr, exits_singleton_eq_strictImage, hexq] at hweak_v
  have hp_le : p_w q A w Y₀ ≤ ((q : ℝ) - 1) * (((q : ℝ) - 1) * ∑ u ∈ Y₀, w u) := by
    unfold p_w
    have hrange : range q = insert 0 (Icc 1 (q - 1)) := by
      ext d; simp only [mem_range, mem_insert, mem_Icc]; omega
    rw [hrange, sum_insert (by simp only [mem_Icc]; omega), relImage_zero, sub_self, zero_add]
    calc
      ∑ d ∈ Icc 1 (q - 1), ((∑ u ∈ relImage (RelPow A d) Y₀, w u) - ∑ u ∈ Y₀, w u)
          ≤ ∑ _d ∈ Icc 1 (q - 1), (((q : ℝ) - 1) * ∑ u ∈ Y₀, w u) := by
            refine sum_le_sum fun d hd => ?_
            have hdq : d ≤ q - 1 := (mem_Icc.mp hd).2
            have hsub : relImage (RelPow A d) Y₀ ⊆ relImage (RelPow A (q - 1)) Y₀ := fun y hy => by
              obtain ⟨x, hx, hxy⟩ := image_mem_iff.mp hy
              exact image_mem_iff.mpr ⟨x, hx, relPow_mono hr hdq hxy⟩
            have hle := sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hw u
            linarith
      _ = ((q : ℝ) - 1) * (((q : ℝ) - 1) * ∑ u ∈ Y₀, w u) := by
            rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hcard_eq : ((q - 1 + 1 - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
              have hnat : q - 1 + 1 - 1 = q - 1 := by omega
              rw [hnat, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
            rw [hcard_eq]
  have habs := universal_absorption_law hq hr sc hcard weak (singleton_nonempty v)
  have hsdiff : ({v} : Finset V) \ Y₀ = {v} := by
    ext x
    simp only [mem_sdiff, mem_singleton]
    exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hv_notY0⟩⟩
  rw [hsdiff, sum_singleton] at habs
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  rw [div_le_iff₀ hq1_pos]
  nlinarith

private lemma p_w_two_eq [DecidableEq V] {A : V → V → Prop} (hr : ∀ i, A i i)
    (w : V → ℝ) (X : Finset V) :
    p_w 2 A w X = ∑ u ∈ exits A X, w u := by
  unfold p_w
  rw [sum_range_succ, sum_range_succ, sum_range_zero, relImage_zero, relImage_one,
    sub_self, zero_add, zero_add, exits, sum_sdiff_eq_sub (subset_relImage_of_refl hr X)]

/-- **Exact `q = 2` Single-Root & Shifted-Image Hall Circulation:**
On any strongly connected reflexive oriented (`NoShortReturn 2`) digraph `A` (`2 ≤ |V|`) with
nonnegative `Weak 2 A w`:
1. Every `Z : Finset V` satisfies `w(Z \ relImage A (strictImage A Z)) ≤ w(strictImage A Z \ Z)`;
2. Every `Z : Finset V` with `(Z \ strictImage A Z).card ≤ 1` satisfies
   `w(Z) ≤ w(strictImage A Z)`. -/
theorem q2_single_root_hall_circ [DecidableEq V]
    {A : V → V → Prop} (hr : ∀ i, A i i) (hcq : NoShortReturn 2 A)
    (sc : ∀ u v, Relation.ReflTransGen A u v) (hcard : 2 ≤ Fintype.card V)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (weak : Weak 2 A w) :
    (∀ Z : Finset V,
      ∑ u ∈ Z \ relImage A (strictImage A Z), w u ≤ ∑ u ∈ strictImage A Z \ Z, w u) ∧
    (∀ Z : Finset V, (Z \ strictImage A Z).card ≤ 1 →
      ∑ u ∈ Z, w u ≤ ∑ u ∈ strictImage A Z, w u) := by
  have hp_step : ∀ X : Finset V, p_w 2 A w (relImage A X) ≤ p_w 2 A w X := fun X => by
    have h := weak X
    rw [← potential_difference] at h
    linarith
  have hp_iter : ∀ (X : Finset V) (t : ℕ), p_w 2 A w (relImage (RelPow A t) X) ≤ p_w 2 A w X := by
    intro X t
    induction t with
    | zero => rw [relImage_zero]
    | succ t ih => rw [relImage_succ]; exact (hp_step _).trans ih
  constructor
  · intro Z
    rcases Z.eq_empty_or_nonempty with rfl | hZ
    · simp [strictImage, relImage]
    let Y₀ := strictImage A Z
    have hY₀_ne : Y₀.Nonempty := strictImage_nonempty_of_sc sc hcard hZ
    let Y (t : ℕ) : Finset V := relImage (RelPow A t) Y₀
    let I₀ := Z \ Y₀
    have hY_pow (t d : ℕ) : relImage (RelPow A d) (Y t) = Y (t + d) := by
      dsimp only [Y]
      rw [← relImage_comp_eq]
      have hcomp : CompRel (RelPow A t) (RelPow A d) = RelPow A (t + d) := by
        ext u v; exact (relPow_add t d u v).symm
      rw [hcomp]
    have hY_mono : ∀ a b, a ≤ b → Y a ⊆ Y b := fun a b hab v hv => by
      obtain ⟨u, hu, huv⟩ := image_mem_iff.mp hv
      exact image_mem_iff.mpr ⟨u, hu, relPow_mono hr hab huv⟩
    have hZA_eq : relImage A Z = Y₀ ∪ I₀ := by
      ext v
      simp only [image_mem_iff, mem_union, Y₀, I₀, mem_sdiff, mem_strictImage, OffDiag]
      constructor
      · rintro ⟨u, huZ, huv⟩
        by_cases hv : ∃ x ∈ Z, A x v ∧ x ≠ v
        · exact Or.inl hv
        · by_cases heq : u = v
          · exact Or.inr ⟨heq ▸ huZ, hv⟩
          · exact (hv ⟨u, huZ, huv, heq⟩).elim
      · rintro (⟨u, huZ, huv, _⟩ | ⟨hvZ, _⟩)
        · exact ⟨u, huZ, huv⟩
        · exact ⟨v, hvZ, hr v⟩
    have hZA2_eq : relImage A (relImage A Z) = Y 1 ∪ I₀ := by
      rw [hZA_eq, ← relImage_one, absorption_relImage hr Subset.rfl sdiff_subset 1 le_rfl]
    let H (t : ℕ) : Finset V := (Y (t + 1) \ Y t) ∩ Z
    have hY0_abs : relImage A (Y 0 ∪ H 0) = Y 1 := by
      rw [← relImage_one, absorption_relImage hr
        (by rw [show Y 0 = Y₀ by simp [Y, relImage_zero]]) inter_subset_right 1 le_rfl,
        hY_pow 0 1]
      exact union_eq_left.mpr fun v hv => (mem_sdiff.mp (mem_inter.mp hv).1).1
    have hex_ZA : exits A (relImage A Z) = exits A (Y 0 ∪ H 0) := by
      rw [exits, exits, hZA2_eq, hZA_eq, hY0_abs]
      ext v
      simp only [mem_sdiff, mem_union, H, mem_inter, Y, relImage_zero, I₀]
      tauto
    have hstep1 : p_w 2 A w (Y 1) ≤ ∑ u ∈ strictImage A Z \ Z, w u := by
      calc
        p_w 2 A w (Y 1) = p_w 2 A w (relImage A (Y 0 ∪ H 0)) := by rw [hY0_abs]
        _ ≤ p_w 2 A w (Y 0 ∪ H 0) := hp_step _
        _ = p_w 2 A w (relImage A Z) := by rw [p_w_two_eq hr, p_w_two_eq hr, hex_ZA]
        _ ≤ p_w 2 A w Z := hp_step Z
        _ = ∑ u ∈ strictImage A Z \ Z, w u := by rw [p_w_two_eq hr, exits_eq_strictImage_sdiff]
    let N := Fintype.card V
    have hYN : Y N = univ := relImage_pow_univ_of_sc hr sc hY₀_ne
    have hstep_t (t : ℕ) : ∑ u ∈ H t, w u ≤ p_w 2 A w (Y t) - p_w 2 A w (Y (t + 1)) := by
      have hdisj : Disjoint (Y t) (H t) :=
        disjoint_left.mpr fun v hv1 hv2 => (mem_sdiff.mp (mem_inter.mp hv2).1).2 hv1
      have hYt_img : relImage A (Y t ∪ H t) = Y (t + 1) := by
        rw [← relImage_one, absorption_relImage hr
          (subset_relImage_of_refl (relPow_refl hr t) Y₀) inter_subset_right 1 le_rfl,
          hY_pow t 1]
        exact union_eq_left.mpr fun v hv => (mem_sdiff.mp (mem_inter.mp hv).1).1
      have hp_eq : p_w 2 A w (Y t ∪ H t) = p_w 2 A w (Y t) - ∑ u ∈ H t, w u := by
        rw [p_w_two_eq hr, p_w_two_eq hr, exits, exits, hYt_img,
          sum_sdiff_eq_sub (subset_relImage_of_refl hr (Y t) |>.trans (by
            rw [← relImage_succ])),
          sum_sdiff_eq_sub (by rw [← hYt_img]; exact subset_relImage_of_refl hr _),
          sum_union hdisj, ← relImage_succ]
        ring
      have hle := hp_step (Y t ∪ H t)
      rw [hYt_img, hp_eq] at hle
      linarith
    have hpw : ((Ico 1 N : Finset ℕ) : Set ℕ).PairwiseDisjoint H := by
      intro a ha b hb hab
      wlog hlt : a < b generalizing a b
      · exact (this hb ha hab.symm (by omega)).symm
      refine disjoint_left.mpr fun v hv1 hv2 => ?_
      exact (mem_sdiff.mp (mem_inter.mp hv2).1).2
        (hY_mono (a + 1) b (by omega) (mem_sdiff.mp (mem_inter.mp hv1).1).1)
    have hbiU : (Ico 1 N).biUnion H = Z \ Y 1 := by
      ext v
      simp only [mem_biUnion, mem_Ico, mem_sdiff, H, mem_inter]
      constructor
      · rintro ⟨t, ⟨ht1, _⟩, ⟨_, hvt⟩, hvZ⟩
        exact ⟨hvZ, fun hv1 => hvt (hY_mono 1 t ht1 hv1)⟩
      · rintro ⟨hvZ, hvNot1⟩
        have hex : ∃ t, v ∈ Y t := ⟨N, hYN ▸ mem_univ v⟩
        let t₀ := Nat.find hex
        have ht₀_mem : v ∈ Y t₀ := Nat.find_spec hex
        have ht₀_ge2 : 2 ≤ t₀ := by
          by_contra hlt
          have hle1 : t₀ ≤ 1 := by omega
          exact hvNot1 (hY_mono t₀ 1 hle1 ht₀_mem)
        have ht₀_le : t₀ ≤ N := Nat.find_min' hex (hYN ▸ mem_univ v)
        have hprev : v ∉ Y (t₀ - 1) := Nat.find_min hex (by omega)
        refine ⟨t₀ - 1, ⟨by omega, by omega⟩, ⟨?_, hprev⟩, hvZ⟩
        rwa [show t₀ - 1 + 1 = t₀ by omega]
    have hsum_le := sum_le_sum (s := Ico 1 N) fun t _ => hstep_t t
    rw [← sum_biUnion hpw, hbiU] at hsum_le
    have htel : ∑ t ∈ Ico 1 N, (p_w 2 A w (Y t) - p_w 2 A w (Y (t + 1))) =
        p_w 2 A w (Y 1) - p_w 2 A w (Y N) := by
      have h1 := sum_Ico_sub (f := fun t => p_w 2 A w (Y t)) (by omega : 1 ≤ N)
      have h2 : ∑ t ∈ Ico 1 N, (p_w 2 A w (Y t) - p_w 2 A w (Y (t + 1))) =
          -(∑ t ∈ Ico 1 N, (p_w 2 A w (Y (t + 1)) - p_w 2 A w (Y t))) := by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun _ _ => by ring
      rw [h2, h1]
      ring
    have hp_univ : p_w 2 A w univ = 0 := by
      rw [p_w_two_eq hr, exits]
      have : relImage A univ = univ :=
        Subset.antisymm (subset_univ _) (subset_relImage_of_refl hr univ)
      simp [this]
    rw [htel, hYN, hp_univ, sub_zero] at hsum_le
    have hY1_eq : Y 1 = relImage A (strictImage A Z) := by
      dsimp only [Y, Y₀]; rw [relImage_one]
    rw [hY1_eq] at hsum_le hstep1
    linarith
  · intro Z hRcard
    let R := Z \ strictImage A Z
    let I := Z ∩ strictImage A Z
    have hdiff : (∑ u ∈ strictImage A Z, w u) - ∑ u ∈ Z, w u =
        (∑ u ∈ exits A Z, w u) - ∑ u ∈ R, w u := by
      have h1 : (∑ u ∈ strictImage A Z \ Z, w u) + ∑ u ∈ strictImage A Z ∩ Z, w u =
          ∑ u ∈ strictImage A Z, w u := by
        rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
      have h2 : (∑ u ∈ Z \ strictImage A Z, w u) + ∑ u ∈ Z ∩ strictImage A Z, w u =
          ∑ u ∈ Z, w u := by
        rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
      rw [inter_comm] at h1
      rw [exits_eq_strictImage_sdiff]
      dsimp only [R]
      linarith
    rcases R.eq_empty_or_nonempty with hRe | hRne
    · have hnn : 0 ≤ ∑ u ∈ exits A Z, w u := sum_nonneg fun u _ => hw u
      rw [hRe, sum_empty] at hdiff
      linarith
    · have hR1 : R.card = 1 := le_antisymm hRcard (card_pos.mpr hRne)
      obtain ⟨r, hrR⟩ := card_eq_one.mp hR1
      have hr_mem : r ∈ R := hrR ▸ mem_singleton_self r
      have hr_notS : r ∉ strictImage A Z := (mem_sdiff.mp hr_mem).2
      rcases I.eq_empty_or_nonempty with hIe | hIne
      · have hZ_eq : Z = {r} := by
          have h1 := sdiff_union_inter Z (strictImage A Z)
          change R ∪ I = Z at h1
          rw [hrR, hIe, union_empty] at h1
          exact h1.symm
        rw [hZ_eq, sum_singleton]
        have hsing := singleton_hall_circ_lower_bound (by omega : 2 ≤ 2) hr hcq sc hcard hw weak r
        norm_num at hsing
        exact hsing
      · have hr_not_imgI : r ∉ relImage A I := by
          intro hmem
          obtain ⟨u, huI, hur⟩ := image_mem_iff.mp hmem
          obtain ⟨huZ, huS⟩ := mem_inter.mp huI
          have hne : u ≠ r := fun he => hr_notS (he ▸ huS)
          exact hr_notS (mem_strictImage.mpr ⟨u, huZ, hur, hne⟩)
        have hexI_sub : exits A I ⊆ exits A Z := by
          intro v hv
          obtain ⟨hvImg, hvNotI⟩ := mem_sdiff.mp hv
          have hvImgZ : v ∈ relImage A Z := relImage_subset_mono inter_subset_left hvImg
          refine mem_sdiff.mpr ⟨hvImgZ, fun hvZ => ?_⟩
          have hvR : v ∈ R :=
            mem_sdiff.mpr ⟨hvZ, fun hvS => hvNotI (mem_inter.mpr ⟨hvZ, hvS⟩)⟩
          rw [hrR, mem_singleton] at hvR
          exact hr_not_imgI (hvR ▸ hvImg)
        have hpI_le_Z : p_w 2 A w I ≤ p_w 2 A w Z := by
          rw [p_w_two_eq hr, p_w_two_eq hr]
          exact sum_le_sum_of_subset_of_nonneg hexI_sub fun u _ _ => hw u
        have hIN : relImage (RelPow A (Fintype.card V)) I = univ :=
          relImage_pow_univ_of_sc hr sc hIne
        have hexT : ∃ t, r ∈ relImage (RelPow A t) I := ⟨Fintype.card V, hIN ▸ mem_univ r⟩
        let T := Nat.find hexT
        have hT_mem : r ∈ relImage (RelPow A T) I := Nat.find_spec hexT
        have hT_ge2 : 2 ≤ T := by
          by_contra hlt
          rcases (show T = 0 ∨ T = 1 by omega) with h0 | h1
          · rw [h0, relImage_zero] at hT_mem
            exact hr_not_imgI (subset_relImage_of_refl hr I hT_mem)
          · rw [h1, relImage_one] at hT_mem
            exact hr_not_imgI hT_mem
        have hprev : r ∉ relImage (RelPow A (T - 1)) I := Nat.find_min hexT (by omega)
        have hr_ex : r ∈ exits A (relImage (RelPow A (T - 1)) I) := by
          refine mem_sdiff.mpr ⟨?_, hprev⟩
          rw [← relImage_succ, show T - 1 + 1 = T by omega]
          exact hT_mem
        have hwr_le : w r ≤ p_w 2 A w (relImage (RelPow A (T - 1)) I) := by
          rw [p_w_two_eq hr]
          exact single_le_sum (fun u _ => hw u) hr_ex
        have hle := hwr_le.trans ((hp_iter I (T - 1)).trans hpI_le_Z)
        rw [p_w_two_eq hr] at hle
        rw [hrR, sum_singleton] at hdiff
        linarith

private def markovWalkWeight (P : V → V → ℝ) (π : V → ℝ) :
    ∀ m : ℕ, (Fin (m + 1) → V) → ℝ
  | m, x => π (x 0) * ∏ t : Fin m, P (x t.castSucc) (x t.succ)

omit [Fintype V] in
private lemma markovWalkWeight_nonneg {P : V → V → ℝ} (hP_nn : ∀ u v, 0 ≤ P u v)
    {π : V → ℝ} (hπ_nn : ∀ v, 0 ≤ π v) (m : ℕ) (x : Fin (m + 1) → V) :
    0 ≤ markovWalkWeight P π m x :=
  mul_nonneg (hπ_nn (x 0)) (prod_nonneg fun _t _ => hP_nn _ _)

private lemma markovWalkWeight_marginal {P : V → V → ℝ} (hP_row : ∀ u, ∑ v : V, P u v = 1)
    {π : V → ℝ} (hπ_stat : ∀ v, ∑ u : V, π u * P u v = π v) :
    ∀ (m : ℕ) (k : Fin (m + 1)) (f : V → ℝ),
      ∑ x : Fin (m + 1) → V, markovWalkWeight P π m x * f (x k) = ∑ v : V, π v * f v := by
  intro m
  induction m with
  | zero =>
    intro k f
    have hk : k = 0 := Fin.eq_zero k
    subst hk
    let e0 : V ≃ (Fin 1 → V) :=
      { toFun := fun v _ => v
        invFun := fun x => x 0
        left_inv := fun _ => rfl
        right_inv := fun x => funext fun i => by rw [Fin.eq_zero i] }
    rw [← Fintype.sum_equiv e0 (fun v => π v * f v)
      (fun x => markovWalkWeight P π 0 x * f (x 0))]
    intro v
    simp [markovWalkWeight, e0]
  | succ m ih =>
    intro k f
    refine Fin.cases ?_ ?_ k
    · let eEnd : (Fin (m + 1) → V) × V ≃ (Fin (m + 2) → V) :=
        { toFun := fun p => Fin.snoc (α := fun _ => V) p.1 p.2
          invFun := fun x => (Fin.init x, x (Fin.last (m + 1)))
          left_inv := fun ⟨y, v⟩ => Prod.ext (by simp) (by simp)
          right_inv := fun x => Fin.snoc_init_self x }
      rw [← Fintype.sum_equiv eEnd
        (fun p => markovWalkWeight P π (m + 1) (eEnd p) * f (eEnd p 0))
        (fun x => markovWalkWeight P π (m + 1) x * f (x 0)) (fun _ => rfl)]
      rw [Fintype.sum_prod_type]
      have hterm (y : Fin (m + 1) → V) (v : V) :
          markovWalkWeight P π (m + 1) (eEnd (y, v)) * f (eEnd (y, v) 0) =
            (markovWalkWeight P π m y * f (y 0)) * P (y (Fin.last m)) v := by
        dsimp only [markovWalkWeight, eEnd, Equiv.coe_fn_mk]
        rw [Fin.prod_univ_castSucc]
        have h0 : Fin.snoc (α := fun _ => V) y v (0 : Fin (m + 2)) = y 0 := by
          have : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
          rw [this, Fin.snoc_castSucc]
        have hprod : ∏ t : Fin m, P (Fin.snoc (α := fun _ => V) y v t.castSucc.castSucc)
            (Fin.snoc (α := fun _ => V) y v t.castSucc.succ) =
            ∏ t : Fin m, P (y t.castSucc) (y t.succ) := by
          refine prod_congr rfl fun t _ => ?_
          have h1 : Fin.snoc (α := fun _ => V) y v t.castSucc.castSucc = y t.castSucc :=
            Fin.snoc_castSucc _ _ _
          have h2 : t.castSucc.succ = t.succ.castSucc := rfl
          rw [h1, h2, Fin.snoc_castSucc]
        have hlast1 : Fin.snoc (α := fun _ => V) y v (Fin.last m).castSucc = y (Fin.last m) :=
          Fin.snoc_castSucc _ _ _
        have hlast2 : (Fin.last m).succ = Fin.last (m + 1) := rfl
        rw [h0, hprod, hlast1, hlast2, Fin.snoc_last]
        ring
      simp_rw [hterm, ← mul_sum, hP_row, mul_one]
      exact ih 0 f
    · intro k'
      let eStart : V × (Fin (m + 1) → V) ≃ (Fin (m + 2) → V) :=
        { toFun := fun p => Fin.cons (α := fun _ => V) p.1 p.2
          invFun := fun x => (x 0, Fin.tail x)
          left_inv := fun ⟨u, y⟩ => Prod.ext (by simp) (by simp)
          right_inv := fun x => Fin.cons_self_tail x }
      rw [← Fintype.sum_equiv eStart
        (fun p => markovWalkWeight P π (m + 1) (eStart p) * f (eStart p k'.succ))
        (fun x => markovWalkWeight P π (m + 1) x * f (x k'.succ)) (fun _ => rfl)]
      rw [Fintype.sum_prod_type, sum_comm]
      have hterm (u : V) (y : Fin (m + 1) → V) :
          markovWalkWeight P π (m + 1) (eStart (u, y)) * f (eStart (u, y) k'.succ) =
            (π u * P u (y 0)) * ((∏ t : Fin m, P (y t.castSucc) (y t.succ)) * f (y k')) := by
        dsimp only [markovWalkWeight, eStart, Equiv.coe_fn_mk]
        rw [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
        have h0c : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
        rw [h0c, Fin.cons_zero, Fin.cons_succ]
        have hprod : ∏ t : Fin m,
            P (Fin.cons (α := fun _ => V) u y t.succ.castSucc)
              (Fin.cons (α := fun _ => V) u y t.succ.succ) =
            ∏ t : Fin m, P (y t.castSucc) (y t.succ) := by
          refine prod_congr rfl fun t _ => ?_
          have h1 : t.succ.castSucc = t.castSucc.succ := rfl
          rw [h1, Fin.cons_succ, Fin.cons_succ]
        rw [hprod]
        ring
      simp_rw [hterm, ← sum_mul, hπ_stat]
      have hrew (y : Fin (m + 1) → V) :
          π (y 0) * ((∏ t : Fin m, P (y t.castSucc) (y t.succ)) * f (y k')) =
            markovWalkWeight P π m y * f (y k') := by
        dsimp only [markovWalkWeight]; ring
      simp_rw [hrew]
      exact ih k' f

/-- **All-`q` Stationary-Markov Hall Circulation from Singleton Weakness Alone:**
For every `q ≥ 2`, every reflexive `NoShortReturn q A` digraph `A`, every nonnegative `w`
satisfying singleton weakness `∀ v, 0 ≤ deficit q A w {v}`, and every Markov kernel `P`
supported on `OffDiag A` with stationary measure `π ≥ 0`,
`∑ v, π v * w v ≤ ∑ v, π v * w(strictImage A {v})`. -/
theorem stationary_markov_hall_circ_of_singleton_weak {q : ℕ} (hq : 2 ≤ q)
    {A : V → V → Prop} (hr : ∀ i, A i i) (hcq : NoShortReturn q A)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hsing : ∀ v : V, 0 ≤ deficit q A w {v})
    {P : V → V → ℝ} (hP_nn : ∀ u v, 0 ≤ P u v)
    (hP_supp : ∀ u v, P u v ≠ 0 → OffDiag A u v)
    (hP_row : ∀ u, ∑ v : V, P u v = 1)
    {π : V → ℝ} (hπ_nn : ∀ v, 0 ≤ π v)
    (hπ_stat : ∀ v, ∑ u : V, π u * P u v = π v) :
    ∑ v : V, π v * w v ≤ ∑ v : V, π v * ∑ u ∈ strictImage A {v}, w u := by
  classical
  have hwalk_bound (x : Fin (q + 1) → V) (hne : markovWalkWeight P π q x ≠ 0) :
      ∑ t : Fin q, w (x t.succ) ≤ ∑ u ∈ exits (RelPow A q) {x 0}, w u := by
    have hstep : ∀ t : Fin q, OffDiag A (x t.castSucc) (x t.succ) := by
      intro t
      apply hP_supp
      intro h0
      apply hne
      dsimp only [markovWalkWeight]
      rw [prod_eq_zero (mem_univ t) h0, mul_zero]
    have hreach : ∀ (a b : Fin (q + 1)), a.1 ≤ b.1 → RelPow A (b.1 - a.1) (x a) (x b) := by
      intro a b hab
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
      induction d generalizing b with
      | zero =>
        have hba : a = b := Fin.ext (by omega)
        subst hba
        simp [RelPow]
      | succ d ih =>
        let b' : Fin (q + 1) := ⟨a.1 + d, by omega⟩
        have h1 : RelPow A (b'.1 - a.1) (x a) (x b') :=
          ih b' (by dsimp [b']; omega) (by dsimp [b'])
        have h2 : OffDiag A (x b') (x b) := by
          have hs := hstep ⟨a.1 + d, by omega⟩
          have hc1 : (⟨a.1 + d, by omega⟩ : Fin q).castSucc = b' := Fin.ext rfl
          have hc2 : (⟨a.1 + d, by omega⟩ : Fin q).succ = b := Fin.ext (by dsimp; omega)
          rwa [hc1, hc2] at hs
        have h3 : RelPow A (b'.1 - a.1 + 1) (x a) (x b) := ⟨x b', h1, h2.1⟩
        rwa [show b'.1 - a.1 + 1 = b.1 - a.1 by dsimp [b']; omega] at h3
    have hdistinct : ∀ (a b : Fin (q + 1)), a.1 < b.1 → x a ≠ x b := by
      intro a b hab heq
      let a' : Fin (q + 1) := ⟨a.1 + 1, by omega⟩
      have h1 : OffDiag A (x a) (x a') := by
        have hs := hstep ⟨a.1, by omega⟩
        have hc1 : (⟨a.1, by omega⟩ : Fin q).castSucc = a := Fin.ext rfl
        have hc2 : (⟨a.1, by omega⟩ : Fin q).succ = a' := Fin.ext rfl
        rwa [hc1, hc2] at hs
      have h2 : RelPow A (b.1 - a'.1) (x a') (x b) := hreach a' b (by dsimp [a']; omega)
      have hret : RelPow A (q - 1) (x a') (x a) :=
        heq ▸ relPow_mono hr (by dsimp [a']; omega) h2
      exact h1.2 (hcq (x a) (x a') h1.1 hret)
    have hinj : Injective (fun t : Fin q => x t.succ) := by
      intro t₁ t₂ h12
      by_contra hne'
      rcases lt_or_gt_of_ne (fun h => hne' (Fin.ext h)) with hlt | hgt
      · exact hdistinct t₁.succ t₂.succ (by simp [hlt]) h12
      · exact hdistinct t₂.succ t₁.succ (by simp [hgt]) h12.symm
    have hsub : (univ : Finset (Fin q)).image (fun t : Fin q => x t.succ) ⊆
        exits (RelPow A q) {x 0} := by
      intro u hu
      obtain ⟨t, _, rfl⟩ := mem_image.mp hu
      have h0t : (0 : Fin (q + 1)).1 < t.succ.1 := by simp
      refine mem_sdiff.mpr ⟨image_mem_iff.mpr ⟨x 0, mem_singleton_self _, ?_⟩, ?_⟩
      · exact relPow_mono hr (by simp) (hreach 0 t.succ (Nat.zero_le _))
      · rw [mem_singleton]
        exact (hdistinct 0 t.succ h0t).symm
    rw [← sum_image (fun a _ b _ h => hinj h)]
    exact sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hw u
  have hLHS : (q : ℝ) * ∑ v : V, π v * w v =
      ∑ x : Fin (q + 1) → V, markovWalkWeight P π q x * ∑ t : Fin q, w (x t.succ) := by
    calc
      (q : ℝ) * ∑ v : V, π v * w v = ∑ _t : Fin q, ∑ v : V, π v * w v := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑ t : Fin q, ∑ x : Fin (q + 1) → V, markovWalkWeight P π q x * w (x t.succ) :=
        sum_congr rfl fun t _ => (markovWalkWeight_marginal hP_row hπ_stat q t.succ w).symm
      _ = ∑ x : Fin (q + 1) → V, ∑ t : Fin q, markovWalkWeight P π q x * w (x t.succ) := sum_comm
      _ = ∑ x : Fin (q + 1) → V, markovWalkWeight P π q x * ∑ t : Fin q, w (x t.succ) :=
        sum_congr rfl fun x _ => (mul_sum _ _ _).symm
  have hmid : ∑ x : Fin (q + 1) → V, markovWalkWeight P π q x * ∑ t : Fin q, w (x t.succ) ≤
      ∑ x : Fin (q + 1) → V,
        markovWalkWeight P π q x * ∑ u ∈ exits (RelPow A q) {x 0}, w u := by
    refine sum_le_sum fun x _ => ?_
    by_cases h0 : markovWalkWeight P π q x = 0
    · simp [h0]
    · exact mul_le_mul_of_nonneg_left (hwalk_bound x h0) (markovWalkWeight_nonneg hP_nn hπ_nn q x)
  have hRHS_eq : ∑ x : Fin (q + 1) → V,
      markovWalkWeight P π q x * ∑ u ∈ exits (RelPow A q) {x 0}, w u =
      ∑ v : V, π v * ∑ u ∈ exits (RelPow A q) {v}, w u :=
    markovWalkWeight_marginal hP_row hπ_stat q 0 (fun v => ∑ u ∈ exits (RelPow A q) {v}, w u)
  have hRHS_le : ∑ v : V, π v * ∑ u ∈ exits (RelPow A q) {v}, w u ≤
      (q : ℝ) * ∑ v : V, π v * ∑ u ∈ strictImage A {v}, w u := by
    rw [mul_sum]
    refine sum_le_sum fun v _ => ?_
    have hv := hsing v
    rw [deficit_eq_exits hr, exits_singleton_eq_strictImage] at hv
    have hmul := mul_le_mul_of_nonneg_left (show ∑ u ∈ exits (RelPow A q) {v}, w u ≤
      (q : ℝ) * ∑ u ∈ strictImage A {v}, w u by linarith) (hπ_nn v)
    linarith
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hcomb : (q : ℝ) * ∑ v : V, π v * w v ≤
      (q : ℝ) * ∑ v : V, π v * ∑ u ∈ strictImage A {v}, w u := by
    linarith
  exact le_of_mul_le_mul_left hcomb hq_pos

/-- **All-`q` Shifted Absorption–Expansion Packing Theorem (`SAE-q`, Neon #7 Theorem 2.1):**
For every `2 ≤ q`, every strongly connected reflexive `NoShortReturn q A` digraph (`2 ≤ |V|`),
every nonnegative weak weight `w` (`Weak q A w`), and every subset `Z : Finset V` with
`B = strictImage A Z` and `R = Z \ B`:
`(q - 1) * w(R) ≤ (q - 1) * w(B \ Z) + ∑_{d ∈ Icc 1 (q - 2)} w(B A^d \ B)`.
At `q = 2`, the second sum vanishes and this reduces verbatim to full weighted-Hall circulation
`w(Z) ≤ w(strictImage A Z)`. -/
theorem shifted_absorption_expansion_all_q [DecidableEq V] {q : ℕ} (hq : 2 ≤ q)
    {A : V → V → Prop} (hr : ∀ i, A i i) (hcq : NoShortReturn q A)
    (sc : ∀ u v, Relation.ReflTransGen A u v) (hcard : 2 ≤ Fintype.card V)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (weak : Weak q A w) (Z : Finset V) :
    let B := strictImage A Z
    let R := Z \ B
    ((q : ℝ) - 1) * (∑ v ∈ R, w v) ≤
      ((q : ℝ) - 1) * (∑ v ∈ B \ Z, w v) +
        ∑ d ∈ Icc 1 (q - 2), ∑ v ∈ relImage (RelPow A d) B \ B, w v := by
  intro B R
  let I := Z ∩ B
  have hq1_nn : (0 : ℝ) ≤ (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  rcases R.eq_empty_or_nonempty with hRe | hRne
  · rw [hRe, sum_empty, mul_zero]
    exact add_nonneg (mul_nonneg hq1_nn (sum_nonneg fun v _ => hw v))
      (sum_nonneg fun d _ => sum_nonneg fun v _ => hw v)
  -- Unified initialization `(X₀, V₀, c₀)` for Case 1 (`I.Nonempty`) and Case 2 (`I = ∅`).
  have hinit : ∃ (X₀ : Finset V) (V₀ : ℕ → Finset V) (c₀ : ℝ),
      X₀.Nonempty ∧ Disjoint X₀ R ∧
      V₀ 1 ⊆ B \ Z ∧
      (∀ d ∈ Icc 2 (q - 1), V₀ d ⊆ relImage (RelPow A (d - 1)) B \ I) ∧
      (∀ d ∈ Icc 1 (q - 1), V₀ d ⊆ relImage (RelPow A d) X₀) ∧
      (∀ d ∈ Icc 1 (q - 1), I ⊆ relImage (RelPow A d) X₀) ∧
      0 ≤ c₀ ∧
      (∑ d ∈ Icc 1 (q - 1), ∑ v ∈ V₀ d, w v) = p_w q A w X₀ + c₀ := by
    rcases I.eq_empty_or_nonempty with hIe | hIne
    · obtain ⟨r₀, hr₀R⟩ := hRne
      have hr₀Z : r₀ ∈ Z := (mem_sdiff.mp hr₀R).1
      let X₀ := strictImage A {r₀}
      let V₀ (d : ℕ) : Finset V := relImage (RelPow A d) {r₀} \ {r₀}
      have hX₀_ne : X₀.Nonempty := strictImage_nonempty_of_sc sc hcard (singleton_nonempty r₀)
      have hX₀_sub_B : X₀ ⊆ B := fun y hy => by
        obtain ⟨x, hx, hxy⟩ := mem_strictImage.mp hy
        exact mem_strictImage.mpr ⟨x, mem_singleton.mp hx ▸ hr₀Z, hxy⟩
      have hdisj : Disjoint X₀ R :=
        disjoint_left.mpr fun v hv1 hv2 => (mem_sdiff.mp hv2).2 (hX₀_sub_B hv1)
      have hX₀_sub_BZ : X₀ ⊆ B \ Z := fun v hv =>
        mem_sdiff.mpr ⟨hX₀_sub_B hv, fun hvZ => by
          have : v ∈ I := mem_inter.mpr ⟨hvZ, hX₀_sub_B hv⟩
          rw [hIe] at this
          exact notMem_empty v this⟩
      have hV0_1 : V₀ 1 = X₀ := by
        dsimp only [V₀, X₀]
        rw [relImage_one]
        exact exits_singleton_eq_strictImage r₀
      have hV0_sub_X0 : ∀ d : ℕ, 1 ≤ d → V₀ d ⊆ relImage (RelPow A (d - 1)) X₀ := by
        intro d hd v hv
        obtain ⟨hvImg, hvNe⟩ := mem_sdiff.mp hv
        obtain ⟨x, hx, hxv⟩ := image_mem_iff.mp hvImg
        rw [mem_singleton.mp hx] at hxv
        have hne : r₀ ≠ v := fun he => hvNe (mem_singleton.mpr he.symm)
        obtain ⟨u, hru, huv⟩ := exists_offDiag_step_of_relPow hr d hd hxv hne
        exact image_mem_iff.mpr ⟨u, mem_strictImage.mpr ⟨r₀, mem_singleton_self r₀, hru⟩, huv⟩
      have hr₀_notX₀ : r₀ ∉ X₀ := fun h => by
        obtain ⟨x, hx, _, hne⟩ := mem_strictImage.mp h
        exact hne (mem_singleton.mp hx)
      have hr₀_notImg (d : ℕ) (hd : d ≤ q - 1) : r₀ ∉ relImage (RelPow A d) X₀ := by
        intro hmem
        obtain ⟨u, huX₀, hur⟩ := image_mem_iff.mp hmem
        obtain ⟨x, hx, hxu, hne⟩ := mem_strictImage.mp huX₀
        rw [mem_singleton.mp hx] at hxu hne
        exact hne (hcq r₀ u hxu (relPow_mono hr hd hur))
      have himg1 : relImage A {r₀} = insert r₀ X₀ := by
        ext v
        simp only [image_mem_iff, mem_singleton, mem_insert, X₀, mem_strictImage, OffDiag]
        constructor
        · rintro ⟨x, rfl, hxv⟩
          by_cases heq : v = x
          · exact Or.inl heq
          · exact Or.inr ⟨x, rfl, hxv, Ne.symm heq⟩
        · rintro (rfl | ⟨x, rfl, hxv, _⟩)
          · exact ⟨v, rfl, hr v⟩
          · exact ⟨x, rfl, hxv⟩
      have himg_d (d : ℕ) (hd : 1 ≤ d) :
          relImage (RelPow A d) (relImage A {r₀}) = insert r₀ (relImage (RelPow A d) X₀) := by
        rw [himg1]
        ext v
        simp only [image_mem_iff, mem_insert]
        constructor
        · rintro ⟨u, rfl | huX₀, huv⟩
          · by_cases heq : v = u
            · exact Or.inl heq
            · right
              have hvV : v ∈ V₀ d := mem_sdiff.mpr
                ⟨image_mem_iff.mpr ⟨u, mem_singleton_self u, huv⟩,
                  fun h => heq (mem_singleton.mp h)⟩
              have hv1 := hV0_sub_X0 d hd hvV
              obtain ⟨x, hx, hxv⟩ := image_mem_iff.mp hv1
              exact ⟨x, hx, relPow_mono hr (by omega) hxv⟩
          · exact Or.inr ⟨u, huX₀, huv⟩
        · rintro (rfl | ⟨u, huX₀, huv⟩)
          · exact ⟨v, Or.inl rfl, relPow_refl hr d v⟩
          · exact ⟨u, Or.inr huX₀, huv⟩
      have hp_eq : p_w q A w (relImage A {r₀}) = p_w q A w X₀ := by
        unfold p_w
        have hrange : range q = insert 0 (Icc 1 (q - 1)) := by
          ext d; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hrange, sum_insert (by simp only [mem_Icc]; omega),
          sum_insert (by simp only [mem_Icc]; omega),
          relImage_zero, relImage_zero, sub_self, sub_self, zero_add, zero_add]
        refine sum_congr rfl fun d hd => ?_
        obtain ⟨hd1, hdq⟩ := mem_Icc.mp hd
        rw [himg_d d hd1, himg1, sum_insert (hr₀_notImg d hdq), sum_insert hr₀_notX₀]
        ring
      have hsum_V0 : (∑ d ∈ Icc 1 (q - 1), ∑ v ∈ V₀ d, w v) =
          p_w q A w X₀ + deficit q A w {r₀} := by
        have hpd := potential_difference q A w {r₀}
        rw [hp_eq] at hpd
        have hp_r0 : p_w q A w {r₀} = ∑ d ∈ Icc 1 (q - 1), ∑ v ∈ V₀ d, w v := by
          unfold p_w
          have hrange : range q = insert 0 (Icc 1 (q - 1)) := by
            ext d; simp only [mem_range, mem_insert, mem_Icc]; omega
          rw [hrange, sum_insert (by simp only [mem_Icc]; omega), relImage_zero, sub_self, zero_add]
          refine sum_congr rfl fun d _ => ?_
          dsimp only [V₀]
          rw [sum_sdiff_eq_sub (subset_relImage_of_refl (relPow_refl hr d) {r₀})]
        linarith
      refine ⟨X₀, V₀, deficit q A w {r₀}, hX₀_ne, hdisj, hV0_1 ▸ hX₀_sub_BZ, ?_, ?_, ?_,
        weak {r₀}, hsum_V0⟩
      · intro d hd v hv
        rw [hIe, sdiff_empty]
        exact relImage_subset_mono hX₀_sub_B (hV0_sub_X0 d (by have := (mem_Icc.mp hd).1; omega) hv)
      · intro d hd v hv
        obtain ⟨x, hx, hxv⟩ := image_mem_iff.mp (hV0_sub_X0 d (mem_Icc.mp hd).1 hv)
        exact image_mem_iff.mpr ⟨x, hx, relPow_mono hr (by omega) hxv⟩
      · intro d _; rw [hIe]; exact empty_subset _
    · let V₀ (d : ℕ) : Finset V := relImage (RelPow A d) I \ I
      have hdisj : Disjoint I R :=
        disjoint_left.mpr fun v hv1 hv2 => (mem_sdiff.mp hv2).2 (mem_inter.mp hv1).2
      have hV0_1 : V₀ 1 ⊆ B \ Z := by
        intro v hv
        obtain ⟨hvImg, hvNotI⟩ := mem_sdiff.mp hv
        rw [relImage_one] at hvImg
        obtain ⟨u, huI, huv⟩ := image_mem_iff.mp hvImg
        have hne : u ≠ v := fun h => hvNotI (h ▸ huI)
        have hvB : v ∈ B := mem_strictImage.mpr ⟨u, (mem_inter.mp huI).1, huv, hne⟩
        exact mem_sdiff.mpr ⟨hvB, fun hvZ => hvNotI (mem_inter.mpr ⟨hvZ, hvB⟩)⟩
      have hV0_d : ∀ d ∈ Icc 2 (q - 1), V₀ d ⊆ relImage (RelPow A (d - 1)) B \ I := by
        intro d hd v hv
        obtain ⟨hvImg, hvNotI⟩ := mem_sdiff.mp hv
        obtain ⟨u, huI, huv⟩ := image_mem_iff.mp hvImg
        have hne : u ≠ v := fun h => hvNotI (h ▸ huI)
        obtain ⟨x, hux, hxv⟩ :=
          exists_offDiag_step_of_relPow hr d (by have := (mem_Icc.mp hd).1; omega) huv hne
        have hxB : x ∈ B := mem_strictImage.mpr ⟨u, (mem_inter.mp huI).1, hux⟩
        exact mem_sdiff.mpr ⟨image_mem_iff.mpr ⟨x, hxB, hxv⟩, hvNotI⟩
      have hsum_V0 : (∑ d ∈ Icc 1 (q - 1), ∑ v ∈ V₀ d, w v) = p_w q A w I + 0 := by
        rw [add_zero]
        unfold p_w
        have hrange : range q = insert 0 (Icc 1 (q - 1)) := by
          ext d; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hrange, sum_insert (by simp only [mem_Icc]; omega), relImage_zero, sub_self, zero_add]
        refine sum_congr rfl fun d _ => ?_
        dsimp only [V₀]
        rw [sum_sdiff_eq_sub (subset_relImage_of_refl (relPow_refl hr d) I)]
      exact ⟨I, V₀, 0, hIne, hdisj, hV0_1, hV0_d, fun _ _ => sdiff_subset,
        fun d _ => subset_relImage_of_refl (relPow_refl hr d) I, le_rfl, hsum_V0⟩
  obtain ⟨X₀, V₀, c₀, hX₀_ne, hdisj_X0_R, hV0_1, hV0_d, hV0_sub_img, hI_sub_img, hc₀_nn, hV0_eq⟩ :=
    hinit
  -- Recursive absorption–expansion tower `X t`, `D t`, `E t d`.
  let step (S : Finset V) : Finset V := relImage A (S ∪ (relImage A S \ S) ∩ R)
  let X (t : ℕ) : Finset V := step^[t] X₀
  let D (t : ℕ) : Finset V := (relImage A (X t) \ X t) ∩ R
  let E (t d : ℕ) : Finset V := relImage (RelPow A d) (D t) \ relImage (RelPow A d) (X t)
  have hX_succ (t : ℕ) : X (t + 1) = relImage A (X t ∪ D t) := iterate_succ_apply' step t X₀
  have hXD_pow (t d : ℕ) :
      relImage (RelPow A d) (X t ∪ D t) = relImage (RelPow A d) (X t) ∪ E t d := by
    rw [relImage_union_eq]
    dsimp only [E]
    rw [union_sdiff_self_eq_union]
  have hX_expand (t : ℕ) : X (t + 1) = relImage A (X t) ∪ E t 1 := by
    rw [hX_succ t, ← relImage_one, hXD_pow t 1, relImage_one]
  have hX_img_sub (t : ℕ) : relImage A (X t) ⊆ X (t + 1) := by
    rw [hX_expand t]; exact subset_union_left
  have hX_mono : ∀ a b, a ≤ b → X a ⊆ X b := by
    intro a b hab
    induction hab with
    | refl => exact Subset.rfl
    | @step k _ ih => exact ih.trans ((subset_relImage_of_refl hr (X k)).trans (hX_img_sub k))
  have hpow_sub (t : ℕ) : relImage (RelPow A t) X₀ ⊆ X t := by
    induction t with
    | zero => simp [X, relImage_zero]
    | succ t ih =>
      rw [relImage_succ]
      exact (relImage_subset_mono ih).trans (hX_img_sub t)
  let T := Fintype.card V
  have hXT : X T = univ :=
    Subset.antisymm (subset_univ _) (relImage_pow_univ_of_sc hr sc hX₀_ne ▸ hpow_sub T)
  have hp_XT : p_w q A w (X T) = 0 := by
    rw [hXT]
    unfold p_w
    refine sum_eq_zero fun d _ => ?_
    have huniv : relImage (RelPow A d) univ = univ :=
      Subset.antisymm (subset_univ _) (subset_relImage_of_refl (relPow_refl hr d) univ)
    rw [huniv, sub_self]
  -- Each `E t d` (`1 ≤ d ≤ q - 1`) lies in `B A^{d - 1} \ I`, and `E t 1 ⊆ B \ Z`.
  have hE_sub_Bd (t d : ℕ) (hd : 1 ≤ d) : E t d ⊆ relImage (RelPow A (d - 1)) B := by
    intro v hv
    obtain ⟨hvD, hvNotX⟩ := mem_sdiff.mp hv
    obtain ⟨u, huD, huv⟩ := image_mem_iff.mp hvD
    have hu_in_XtAd : u ∈ relImage (RelPow A d) (X t) := by
      have hu1 : u ∈ relImage A (X t) := (mem_sdiff.mp (mem_inter.mp huD).1).1
      obtain ⟨x, hx, hxu⟩ := image_mem_iff.mp hu1
      exact image_mem_iff.mpr ⟨x, hx, relPow_mono hr hd ((relPow_one x u).mpr hxu)⟩
    have hne : u ≠ v := fun he => hvNotX (he ▸ hu_in_XtAd)
    obtain ⟨y, huy, hyv⟩ := exists_offDiag_step_of_relPow hr d hd huv hne
    have hyB : y ∈ B := mem_strictImage.mpr ⟨u, (mem_sdiff.mp (mem_inter.mp huD).2).1, huy⟩
    exact image_mem_iff.mpr ⟨y, hyB, hyv⟩
  have hE_disj_I (t d : ℕ) (hd : d ∈ Icc 1 (q - 1)) : Disjoint (E t d) I := by
    refine disjoint_left.mpr fun v hvE hvI => (mem_sdiff.mp hvE).2 ?_
    exact relImage_subset_mono (hX_mono 0 t (Nat.zero_le t)) (hI_sub_img d hd hvI)
  have hE_1_sub (t : ℕ) : E t 1 ⊆ B \ Z := by
    intro v hv
    have hvB : v ∈ B := by
      have h1 := hE_sub_Bd t 1 le_rfl hv
      simpa [relImage_zero] using h1
    refine mem_sdiff.mpr ⟨hvB, fun hvZ => ?_⟩
    exact disjoint_left.mp (hE_disj_I t 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)) hv
      (mem_inter.mpr ⟨hvZ, hvB⟩)
  have hE_d_sub (t d : ℕ) (hd : d ∈ Icc 2 (q - 1)) :
      E t d ⊆ relImage (RelPow A (d - 1)) B \ I := fun v hv =>
    mem_sdiff.mpr ⟨hE_sub_Bd t d (by have := (mem_Icc.mp hd).1; omega) hv,
      disjoint_left.mp (hE_disj_I t d (mem_Icc.mpr ⟨by have := (mem_Icc.mp hd).1; omega,
        (mem_Icc.mp hd).2⟩)) hv⟩
  -- Exact partition `(range T).biUnion D = R`.
  have hD_pw : ((range T : Finset ℕ) : Set ℕ).PairwiseDisjoint D := by
    intro a ha b hb hab
    wlog hlt : a < b generalizing a b
    · exact (this hb ha hab.symm (by omega)).symm
    refine disjoint_left.mpr fun v hv1 hv2 => ?_
    have h1 : v ∈ X (a + 1) := hX_img_sub a (mem_sdiff.mp (mem_inter.mp hv1).1).1
    have h2 : v ∉ X b := (mem_sdiff.mp (mem_inter.mp hv2).1).2
    exact h2 (hX_mono (a + 1) b (by omega) h1)
  have hD_union : (range T).biUnion D = R := by
    ext r
    simp only [mem_biUnion, mem_range, D, mem_inter, mem_sdiff]
    constructor
    · rintro ⟨_, _, _, hrR⟩; exact hrR
    · intro hrR
      have hex : ∃ t, r ∈ X t := ⟨T, hXT ▸ mem_univ r⟩
      let t₁ := Nat.find hex
      have ht₁_mem : r ∈ X t₁ := Nat.find_spec hex
      have ht₁_pos : 0 < t₁ := by
        by_contra h0
        have heq0 : t₁ = 0 := by omega
        rw [heq0] at ht₁_mem
        exact disjoint_left.mp hdisj_X0_R ht₁_mem hrR
      have ht₁_le : t₁ ≤ T := Nat.find_min' hex (hXT ▸ mem_univ r)
      have hprev : r ∉ X (t₁ - 1) := Nat.find_min hex (by omega)
      have hr_exp : r ∈ relImage A (X (t₁ - 1)) ∪ E (t₁ - 1) 1 := by
        rw [← hX_expand (t₁ - 1), show t₁ - 1 + 1 = t₁ by omega]
        exact ht₁_mem
      have hr_notE : r ∉ E (t₁ - 1) 1 := fun hE =>
        (mem_sdiff.mp hrR).2 (mem_sdiff.mp (hE_1_sub (t₁ - 1) hE)).1
      have hr_img : r ∈ relImage A (X (t₁ - 1)) := (mem_union.mp hr_exp).resolve_right hr_notE
      exact ⟨t₁ - 1, by omega, ⟨hr_img, hprev⟩, hrR⟩
  -- One-step shifted absorption–expansion identity.
  have hstep_eq (t : ℕ) :
      p_w q A w (X t) - p_w q A w (X (t + 1)) + ∑ d ∈ Icc 1 (q - 1), ∑ v ∈ E t d, w v =
        ((q : ℝ) - 1) * (∑ v ∈ D t, w v) + deficit q A w (X t ∪ D t) := by
    have hdisj_XD : Disjoint (X t) (D t) :=
      disjoint_left.mpr fun v hvX hvD => (mem_sdiff.mp (mem_inter.mp hvD).1).2 hvX
    have hp_XD : p_w q A w (X t ∪ D t) =
        p_w q A w (X t) - ((q : ℝ) - 1) * (∑ v ∈ D t, w v) +
          ∑ d ∈ Icc 1 (q - 1), ∑ v ∈ E t d, w v := by
      unfold p_w
      have hrange : range q = insert 0 (Icc 1 (q - 1)) := by
        ext d; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hrange, sum_insert (by simp only [mem_Icc]; omega),
        sum_insert (by simp only [mem_Icc]; omega),
        relImage_zero, relImage_zero, sub_self, sub_self, zero_add, zero_add]
      have hcongr : ∑ d ∈ Icc 1 (q - 1),
          ((∑ v ∈ relImage (RelPow A d) (X t ∪ D t), w v) - ∑ v ∈ X t ∪ D t, w v) =
          ∑ d ∈ Icc 1 (q - 1),
            (((∑ v ∈ relImage (RelPow A d) (X t), w v) - ∑ v ∈ X t, w v) -
              (∑ v ∈ D t, w v) + ∑ v ∈ E t d, w v) := by
        refine sum_congr rfl fun d _ => ?_
        rw [hXD_pow t d, sum_union disjoint_sdiff_self_right, sum_union hdisj_XD]
        ring
      rw [hcongr, sum_add_distrib, sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard_eq : ((q - 1 + 1 - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        have hnat : q - 1 + 1 - 1 = q - 1 := by omega
        rw [hnat, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      rw [hcard_eq]
    have hpd := potential_difference q A w (X t ∪ D t)
    rw [← hX_succ t, hp_XD] at hpd
    linarith
  -- Pairwise disjoint packing for each shell `d ∈ Icc 1 (q - 1)`.
  have hE_pw (d : ℕ) (hd : 1 ≤ d) : ((range T : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun t => E t d) := by
    intro a ha b hb hab
    wlog hlt : a < b generalizing a b
    · exact (this hb ha hab.symm (by omega)).symm
    refine disjoint_left.mpr fun v hv1 hv2 => (mem_sdiff.mp hv2).2 ?_
    have hv_img : v ∈ relImage (RelPow A d) (X a ∪ D a) := by
      rw [hXD_pow a d]; exact mem_union_right _ hv1
    have hstep_d : relImage (RelPow A d) (X a ∪ D a) = relImage (RelPow A (d - 1)) (X (a + 1)) := by
      rw [hX_succ a, ← relImage_comp_eq]
      congr 1
      ext u y
      have h1 := relPow_comp_left (A := A) (d - 1) u y
      rw [Nat.sub_add_cancel hd] at h1
      exact h1.symm
    rw [hstep_d] at hv_img
    have hv_b := relImage_subset_mono (hX_mono (a + 1) b (by omega)) hv_img
    obtain ⟨x, hx, hxv⟩ := image_mem_iff.mp hv_b
    exact image_mem_iff.mpr ⟨x, hx, relPow_mono hr (by omega) hxv⟩
  have hdisj_V0_E (d : ℕ) (hd : d ∈ Icc 1 (q - 1)) :
      Disjoint (V₀ d) ((range T).biUnion fun t => E t d) := by
    refine disjoint_left.mpr fun v hvV hvE => ?_
    obtain ⟨t, _, hvEt⟩ := mem_biUnion.mp hvE
    exact (mem_sdiff.mp hvEt).2
      (relImage_subset_mono (hX_mono 0 t (Nat.zero_le t)) (hV0_sub_img d hd hvV))
  have hpack_1 : (∑ v ∈ V₀ 1, w v) + ∑ t ∈ range T, ∑ v ∈ E t 1, w v ≤ ∑ v ∈ B \ Z, w v := by
    have hsub : V₀ 1 ∪ (range T).biUnion (fun t => E t 1) ⊆ B \ Z :=
      union_subset hV0_1 (biUnion_subset.mpr fun t _ => hE_1_sub t)
    have hle := sum_le_sum_of_subset_of_nonneg hsub fun v _ _ => hw v
    rwa [sum_union (hdisj_V0_E 1 (mem_Icc.mpr ⟨le_rfl, by omega⟩)),
      sum_biUnion (hE_pw 1 le_rfl)] at hle
  have hpack_d (d : ℕ) (hd : d ∈ Icc 2 (q - 1)) :
      (∑ v ∈ V₀ d, w v) + ∑ t ∈ range T, ∑ v ∈ E t d, w v ≤
        (∑ v ∈ B \ Z, w v) + ∑ v ∈ relImage (RelPow A (d - 1)) B \ B, w v := by
    have hsub1 : V₀ d ∪ (range T).biUnion (fun t => E t d) ⊆ relImage (RelPow A (d - 1)) B \ I :=
      union_subset (hV0_d d hd) (biUnion_subset.mpr fun t _ => hE_d_sub t d hd)
    have hsub2 : relImage (RelPow A (d - 1)) B \ I ⊆
        (B \ Z) ∪ (relImage (RelPow A (d - 1)) B \ B) := by
      intro v hv
      obtain ⟨hvImg, hvNotI⟩ := mem_sdiff.mp hv
      by_cases hvB : v ∈ B
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hvB, fun hvZ => hvNotI (mem_inter.mpr ⟨hvZ, hvB⟩)⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hvImg, hvB⟩)
    have hdisj_BB : Disjoint (B \ Z) (relImage (RelPow A (d - 1)) B \ B) :=
      disjoint_left.mpr fun v h1 h2 => (mem_sdiff.mp h2).2 (mem_sdiff.mp h1).1
    have hle := sum_le_sum_of_subset_of_nonneg (hsub1.trans hsub2) fun v _ _ => hw v
    rw [sum_union (hdisj_V0_E d (mem_Icc.mpr ⟨by have := (mem_Icc.mp hd).1; omega,
        (mem_Icc.mp hd).2⟩)),
      sum_biUnion (hE_pw d (by have := (mem_Icc.mp hd).1; omega)),
      sum_union hdisj_BB] at hle
    exact hle
  -- Sum packing bounds over `d ∈ Icc 1 (q - 1)`.
  have hpack_total : (∑ d ∈ Icc 1 (q - 1), ∑ v ∈ V₀ d, w v) +
      ∑ t ∈ range T, ∑ d ∈ Icc 1 (q - 1), ∑ v ∈ E t d, w v ≤
      ((q : ℝ) - 1) * (∑ v ∈ B \ Z, w v) +
        ∑ d ∈ Icc 1 (q - 2), ∑ v ∈ relImage (RelPow A d) B \ B, w v := by
    rw [sum_comm (s := range T), ← sum_add_distrib]
    have hIcc_split : Icc 1 (q - 1) = insert 1 (Icc 2 (q - 1)) := by
      ext d; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc_split, sum_insert (by simp only [mem_Icc]; omega)]
    have hrest : ∑ d ∈ Icc 2 (q - 1), ((∑ v ∈ V₀ d, w v) + ∑ t ∈ range T, ∑ v ∈ E t d, w v) ≤
        ∑ d ∈ Icc 2 (q - 1), ((∑ v ∈ B \ Z, w v) + ∑ v ∈ relImage (RelPow A (d - 1)) B \ B, w v) :=
      sum_le_sum hpack_d
    have hshift : ∑ d ∈ Icc 2 (q - 1), ∑ v ∈ relImage (RelPow A (d - 1)) B \ B, w v =
        ∑ s ∈ Icc 1 (q - 2), ∑ v ∈ relImage (RelPow A s) B \ B, w v := by
      refine sum_bij (fun d _ => d - 1) (fun d hd => ?_) (fun a ha b hb he => ?_)
        (fun s hs => ?_) (fun _ _ => rfl)
      · rw [mem_Icc] at hd ⊢; omega
      · rw [mem_Icc] at ha hb; omega
      · rw [mem_Icc] at hs
        exact ⟨s + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hcard_cast : ((q - 1 + 1 - 2 : ℕ) : ℝ) = (q : ℝ) - 2 := by
      have hnat : q - 1 + 1 - 2 = q - 2 := by omega
      rw [hnat, Nat.cast_sub hq]
      norm_num
    have hrest_rhs :
        ∑ d ∈ Icc 2 (q - 1), ((∑ v ∈ B \ Z, w v) + ∑ v ∈ relImage (RelPow A (d - 1)) B \ B, w v) =
        ((q : ℝ) - 2) * (∑ v ∈ B \ Z, w v) +
          ∑ s ∈ Icc 1 (q - 2), ∑ v ∈ relImage (RelPow A s) B \ B, w v := by
      rw [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, hshift, hcard_cast]
    linarith [hpack_1, hrest, hrest_rhs]
  -- Telescope the step identity over `t ∈ range T`.
  have hsum_step : p_w q A w X₀ + ∑ t ∈ range T, ∑ d ∈ Icc 1 (q - 1), ∑ v ∈ E t d, w v =
      ((q : ℝ) - 1) * (∑ v ∈ R, w v) + ∑ t ∈ range T, deficit q A w (X t ∪ D t) := by
    have h1 := sum_congr rfl fun t (_ : t ∈ range T) => hstep_eq t
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← sum_biUnion hD_pw, hD_union] at h1
    have htel : ∑ t ∈ range T, (p_w q A w (X t) - p_w q A w (X (t + 1))) =
        p_w q A w (X 0) - p_w q A w (X T) := by
      have hsub := sum_range_sub' (fun t => p_w q A w (X t)) T
      linarith
    rw [htel, hp_XT, sub_zero] at h1
    exact h1
  have hdef_nn : 0 ≤ ∑ t ∈ range T, deficit q A w (X t ∪ D t) :=
    sum_nonneg fun t _ => weak _
  linarith

/-- **Unrestricted Weighted-Hall Circulation at `q = 2`:**
On any finite strongly connected reflexive oriented (`NoShortReturn 2`) digraph `A` (`2 ≤ |V|`)
with nonnegative `Weak 2 A w`, EVERY subset `Z : Finset V` satisfies
`∑ u ∈ Z, w u ≤ ∑ u ∈ strictImage A Z, w u` (direct `q = 2` specialization of
`shifted_absorption_expansion_all_q`). -/
theorem q2_hall_circ_unconditional {A : V → V → Prop}
    (hr : ∀ i, A i i) (hcq : NoShortReturn 2 A)
    (sc : ∀ u v, Relation.ReflTransGen A u v) (hcard : 2 ≤ Fintype.card V)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (weak : Weak 2 A w) (Z : Finset V) :
    ∑ u ∈ Z, w u ≤ ∑ u ∈ strictImage A Z, w u := by
  classical
  have hsae := shifted_absorption_expansion_all_q (q := 2) le_rfl hr hcq sc hcard hw weak Z
  dsimp only at hsae
  have hempty : Icc 1 (2 - 2) = ∅ := by decide
  rw [hempty, sum_empty, add_zero] at hsae
  have h1 : (∑ u ∈ strictImage A Z \ Z, w u) + ∑ u ∈ strictImage A Z ∩ Z, w u =
      ∑ u ∈ strictImage A Z, w u := by
    rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  have h2 : (∑ u ∈ Z \ strictImage A Z, w u) + ∑ u ∈ Z ∩ strictImage A Z, w u =
      ∑ u ∈ Z, w u := by
    rw [← sum_union (disjoint_sdiff_inter _ _), sdiff_union_inter]
  rw [inter_comm] at h1
  norm_num at hsae
  linarith

end HallCircFoundations

/-! ## Section 2: Arbitrary-Height Layered Forward Mass, Internal-Closure Reduction, & All-`q`, All-`l` Markov-Transport Conflict Prices -/

section LayeredTransportAndPrices

variable {V : Type} [Fintype V]

/-- Vertex `u` is an internal sink of its layer in `ZMod l` if it has no proper internal
out-neighbor. -/
def isInternalSinkL {l : ℕ} (A : V → V → Prop) (layer : V → ZMod l) (u : V) : Prop :=
  ∀ v, layer v = layer u → A u v → v = u

/-- The vertex set of layer `c : ZMod l`. -/
def layerSetL {l : ℕ} (layer : V → ZMod l) (c : ZMod l) : Finset V := by
  classical
  exact univ.filter fun u => layer u = c

/-- One-step forward targets `J(Z)` in the next layer. -/
def fwdL {l : ℕ} (A : V → V → Prop) (layer : V → ZMod l) (Z : Finset V) : Finset V := by
  classical
  exact univ.filter fun v => ∃ u ∈ Z, A u v ∧ layer v = layer u + 1

/-- One-step internal exits from `Z` within its layer. -/
def intExitsL {l : ℕ} (A : V → V → Prop) (layer : V → ZMod l) (Z : Finset V) : Finset V := by
  classical
  exact univ.filter fun v => v ∉ Z ∧ ∃ u ∈ Z, A u v ∧ layer v = layer u

/-- Proper internal in-neighbors `A_int^-(i)` of vertex `i` inside its layer. -/
def intInNbrL {l : ℕ} (A : V → V → Prop) (layer : V → ZMod l) (i : V) : Finset V := by
  classical
  exact univ.filter fun u => OffDiag A u i ∧ layer u = layer i

/-- Internal transitive closure `T_j = (A[layer (layer j)])^*_j` of vertex `j` within its layer. -/
def internalClosureL {l : ℕ} (A : V → V → Prop) (layer : V → ZMod l) (j : V) : Finset V := by
  classical
  exact univ.filter fun u => Relation.ReflTransGen (fun x y => A x y ∧ layer y = layer x) j u

/-- Internal reachability preorder `T` on height-`≤ 2` layered digraphs:
`T u v ↔ A u v ∧ layer v = layer u`. -/
def layerPreorder {l : ℕ} (A : V → V → Prop) (layer : V → ZMod l) (u v : V) : Prop :=
  A u v ∧ layer v = layer u

/-- `t`-fold composition of a Markov transition kernel `P`. -/
def markovPow (P : V → V → ℝ) : ℕ → V → V → ℝ
  | 0 => fun u v => by classical exact if u = v then 1 else 0
  | t + 1 => fun u v => ∑ x : V, markovPow P t u x * P x v

/-- Arbitrary-height cyclic `l`-layered reflexive digraph family (`2 ≤ q`, `q + 1 ≤ l`):
nonempty cyclic layers in `ZMod l`, arcs either internal or advancing one layer, arbitrary
finite internal DAGs (no height-2 cap), and internal sinks hitting the full next layer. -/
structure CyclicLayeredDAG (q l : ℕ) (A : V → V → Prop) (layer : V → ZMod l) : Prop where
  hq : 2 ≤ q
  hl : q + 1 ≤ l
  refl : ∀ i, A i i
  layer_nonempty : ∀ c : ZMod l, ∃ u : V, layer u = c
  edge_layer : ∀ u v, A u v → layer v = layer u ∨ layer v = layer u + 1
  internal_acyclic : ∀ u, ¬ Relation.TransGen (fun x y => OffDiag A x y ∧ layer y = layer x) u u
  sink_hits_next : ∀ u v, isInternalSinkL A layer u → layer v = layer u + 1 → A u v

/-- The all-`q`, all-`l`, arbitrary incomplete height-`≤ 2` cyclic layered family:
`3 ≤ q`, `q + 1 ≤ l`, nonempty layers in `ZMod l`, every arc either internal or advancing one
layer, internal height `≤ 2` with ARBITRARY source-to-sink incidence, and every internal sink
hitting the full next layer. -/
structure CyclicLayeredHeight2 (q l : ℕ) (A : V → V → Prop) (layer : V → ZMod l) : Prop where
  hq : 3 ≤ q
  hl : q + 1 ≤ l
  refl : ∀ i, A i i
  layer_nonempty : ∀ c : ZMod l, ∃ u : V, layer u = c
  edge_layer : ∀ u v, A u v → layer v = layer u ∨ layer v = layer u + 1
  internal_height_two : ∀ u v x, layer v = layer u → layer x = layer u →
    OffDiag A u v → ¬ OffDiag A v x
  sink_hits_next : ∀ u v, isInternalSinkL A layer u → layer v = layer u + 1 → A u v

private lemma mem_layerSetL {l : ℕ} {layer : V → ZMod l} {c : ZMod l} {u : V} :
    u ∈ layerSetL layer c ↔ layer u = c := by
  classical simp [layerSetL]

private lemma mem_fwdL {l : ℕ} {A : V → V → Prop} {layer : V → ZMod l} {Z : Finset V} {v : V} :
    v ∈ fwdL A layer Z ↔ ∃ u ∈ Z, A u v ∧ layer v = layer u + 1 := by
  classical simp [fwdL]

private lemma mem_intExitsL {l : ℕ} {A : V → V → Prop} {layer : V → ZMod l} {Z : Finset V} {v : V} :
    v ∈ intExitsL A layer Z ↔ v ∉ Z ∧ ∃ u ∈ Z, A u v ∧ layer v = layer u := by
  classical simp [intExitsL]

private lemma mem_intInNbrL {l : ℕ} {A : V → V → Prop} {layer : V → ZMod l} {i u : V} :
    u ∈ intInNbrL A layer i ↔ OffDiag A u i ∧ layer u = layer i := by
  classical simp [intInNbrL]

private lemma mem_internalClosureL {l : ℕ} {A : V → V → Prop} {layer : V → ZMod l} {j u : V} :
    u ∈ internalClosureL A layer j ↔
      Relation.ReflTransGen (fun x y => A x y ∧ layer y = layer x) j u := by
  classical simp [internalClosureL]

private lemma zmod_natCast_inj {l a b : ℕ} [NeZero l] (ha : a < l) (hb : b < l)
    (heq : (a : ZMod l) = (b : ZMod l)) : a = b := by
  have hv := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hv
  exact hv

private lemma zmod_add_nat_ne {l a b : ℕ} [NeZero l] {c : ZMod l} (ha : a < l) (hb : b < l)
    (hne : a ≠ b) : c + (a : ZMod l) ≠ c + (b : ZMod l) := fun he =>
  hne (zmod_natCast_inj ha hb (add_left_cancel he))

private lemma zmod_add_nat_ne_self {l a : ℕ} [NeZero l] {c : ZMod l} (ha0 : 0 < a) (hal : a < l) :
    c + (a : ZMod l) ≠ c := by
  intro he
  have h1 : c + (a : ZMod l) = c + ((0 : ℕ) : ZMod l) := by simpa using he
  exact (by omega : a ≠ 0) (zmod_natCast_inj hal (by omega) (add_left_cancel h1))

private lemma layerSetL_disjoint {l : ℕ} {layer : V → ZMod l} {c₁ c₂ : ZMod l} (hne : c₁ ≠ c₂) :
    Disjoint (layerSetL layer c₁) (layerSetL layer c₂) :=
  disjoint_left.mpr fun _ h1 h2 => hne ((mem_layerSetL.mp h1).symm.trans (mem_layerSetL.mp h2))

private lemma fwdL_subset_next {l : ℕ} {A : V → V → Prop} {layer : V → ZMod l}
    {c : ZMod l} {Z : Finset V} (hZ : Z ⊆ layerSetL layer c) :
    fwdL A layer Z ⊆ layerSetL layer (c + 1) := by
  intro v hv
  obtain ⟨u, huZ, _, hlv⟩ := mem_fwdL.mp hv
  rw [mem_layerSetL, hlv, mem_layerSetL.mp (hZ huZ)]

private lemma fwdL_iter_subset {l : ℕ} {A : V → V → Prop} {layer : V → ZMod l}
    {c : ZMod l} {Z : Finset V} (hZ : Z ⊆ layerSetL layer c) :
    ∀ t : ℕ, (fwdL A layer)^[t] Z ⊆ layerSetL layer (c + (t : ZMod l))
  | 0 => by simpa using hZ
  | t + 1 => by
    rw [iterate_succ_apply']
    have h1 := fwdL_subset_next (A := A) (fwdL_iter_subset (A := A) hZ t)
    simpa [Nat.cast_add, add_assoc] using h1

private lemma fwdL_mono {l : ℕ} {A : V → V → Prop} {layer : V → ZMod l}
    {Z₁ Z₂ : Finset V} (h : Z₁ ⊆ Z₂) : fwdL A layer Z₁ ⊆ fwdL A layer Z₂ := by
  intro v hv
  obtain ⟨u, hu, huv, hlv⟩ := mem_fwdL.mp hv
  exact mem_fwdL.mpr ⟨u, h hu, huv, hlv⟩

private lemma fwdL_iter_mono {l : ℕ} {A : V → V → Prop} {layer : V → ZMod l}
    {Z₁ Z₂ : Finset V} (h : Z₁ ⊆ Z₂) :
    ∀ t : ℕ, (fwdL A layer)^[t] Z₁ ⊆ (fwdL A layer)^[t] Z₂
  | 0 => h
  | t + 1 => by
    rw [iterate_succ_apply', iterate_succ_apply']
    exact fwdL_mono (fwdL_iter_mono h t)

private lemma fwdL_iter_relPow {l : ℕ} {A : V → V → Prop} {layer : V → ZMod l} {Z : Finset V} :
    ∀ t : ℕ, ∀ v ∈ (fwdL A layer)^[t] Z, ∃ u ∈ Z, RelPow A t u v
  | 0, v, hv => ⟨v, hv, rfl⟩
  | t + 1, v, hv => by
    rw [iterate_succ_apply'] at hv
    obtain ⟨x, hx, hxv, _⟩ := mem_fwdL.mp hv
    obtain ⟨u, huZ, hux⟩ := fwdL_iter_relPow t x hx
    exact ⟨u, huZ, ⟨x, hux, hxv⟩⟩

private lemma CyclicLayeredDAG.exists_maximal_in_layer {q l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (h : CyclicLayeredDAG q l A layer) {c : ZMod l}
    {S : Finset V} (hS : S ⊆ layerSetL layer c) (hSne : S.Nonempty) :
    ∃ u ∈ S, ∀ v ∈ S, A u v → v = u := by
  classical
  let intArc (x y : V) : Prop := OffDiag A x y ∧ layer y = layer x
  let reach (u : V) : Finset V := univ.filter fun v => Relation.TransGen intArc u v
  obtain ⟨u₀, hu₀S, hmin⟩ := exists_min_image S (fun u => (reach u).card) hSne
  refine ⟨u₀, hu₀S, fun v hvS huv => ?_⟩
  by_contra hne
  have hlu : layer v = layer u₀ :=
    (mem_layerSetL.mp (hS hvS)).trans (mem_layerSetL.mp (hS hu₀S)).symm
  have harc : intArc u₀ v := ⟨⟨huv, Ne.symm hne⟩, hlu⟩
  have hsub : reach v ⊆ reach u₀ := fun x hx =>
    mem_filter.mpr ⟨mem_univ _, Relation.TransGen.head harc (mem_filter.mp hx).2⟩
  have hv_in : v ∈ reach u₀ := mem_filter.mpr ⟨mem_univ _, Relation.TransGen.single harc⟩
  have hv_not : v ∉ reach v := fun hv => h.internal_acyclic v (mem_filter.mp hv).2
  have hlt : (reach v).card < (reach u₀).card :=
    card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => hv_not (he ▸ hv_in)⟩)
  exact not_lt_of_ge (hmin v hvS) hlt

omit [Fintype V] in
private lemma CyclicLayeredDAG.exists_sink_in_layer [Finite V] {q l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (h : CyclicLayeredDAG q l A layer) (c : ZMod l) :
    ∃ s, layer s = c ∧ isInternalSinkL A layer s := by
  let := Fintype.ofFinite V
  obtain ⟨u, hu⟩ := h.layer_nonempty c
  have hne : (layerSetL layer c).Nonempty := ⟨u, mem_layerSetL.mpr hu⟩
  obtain ⟨s, hs, hmax⟩ := h.exists_maximal_in_layer Subset.rfl hne
  have hls : layer s = c := mem_layerSetL.mp hs
  exact ⟨s, hls, fun v hlv hsv => hmax v (mem_layerSetL.mpr (hlv.trans hls)) hsv⟩

private lemma CyclicLayeredDAG.relImage_layer_one [DecidableEq V] {q l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (h : CyclicLayeredDAG q l A layer) (c : ZMod l) :
    relImage A (layerSetL layer c) = layerSetL layer c ∪ layerSetL layer (c + 1) := by
  ext v
  simp only [image_mem_iff, mem_union, mem_layerSetL]
  constructor
  · rintro ⟨u, rfl, huv⟩; exact h.edge_layer u v huv
  · rintro (rfl | hl)
    · exact ⟨v, rfl, h.refl v⟩
    · obtain ⟨s, hls, hs⟩ := h.exists_sink_in_layer c
      exact ⟨s, hls, h.sink_hits_next s v hs (hl.trans (by rw [hls]))⟩

private lemma CyclicLayeredDAG.relImage_layer_pow [DecidableEq V] {q l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (h : CyclicLayeredDAG q l A layer) (c : ZMod l) :
    ∀ d : ℕ, relImage (RelPow A d) (layerSetL layer c) =
      (range (d + 1)).biUnion fun t => layerSetL layer (c + (t : ZMod l)) := by
  intro d
  induction d with
  | zero =>
    ext v; simp [image_mem_iff, RelPow, mem_layerSetL]
  | succ d ih =>
    rw [relImage_succ, ih]
    ext v
    simp only [image_mem_iff, mem_biUnion, mem_range, mem_layerSetL]
    constructor
    · rintro ⟨u, ⟨t, ht, hlu⟩, huv⟩
      rcases h.edge_layer u v huv with hsame | hnext
      · exact ⟨t, by omega, hsame.trans hlu⟩
      · exact ⟨t + 1, by omega, by rw [hnext, hlu, Nat.cast_succ, add_assoc]⟩
    · rintro ⟨t, ht, hlv⟩
      by_cases ht0 : t = 0
      · subst ht0; exact ⟨v, ⟨0, by omega, by simpa using hlv⟩, h.refl v⟩
      · obtain ⟨s, hls, hs⟩ := h.exists_sink_in_layer (c + ((t - 1 : ℕ) : ZMod l))
        refine ⟨s, ⟨t - 1, by omega, hls⟩, h.sink_hits_next s v hs ?_⟩
        rw [hlv, hls, add_assoc]
        have : ((t - 1 : ℕ) : ZMod l) + 1 = (t : ZMod l) := by
          simpa only [Nat.cast_add, Nat.cast_one] using
            congrArg (Nat.cast : ℕ → ZMod l) (show t - 1 + 1 = t by omega)
        rw [this]

private lemma CyclicLayeredDAG.exits_split [DecidableEq V] {q l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (h : CyclicLayeredDAG q l A layer)
    {c : ZMod l} {Z : Finset V} (hZ : Z ⊆ layerSetL layer c) :
    exits A Z = intExitsL A layer Z ∪ fwdL A layer Z ∧
      Disjoint (intExitsL A layer Z) (fwdL A layer Z) := by
  have : NeZero l := ⟨by have := h.hq; have := h.hl; omega⟩
  have h1ne0 : c + (1 : ZMod l) ≠ c := by
    simpa using zmod_add_nat_ne_self (l := l) (c := c) (a := 1) (by omega)
      (by have := h.hq; have := h.hl; omega)
  have hdisj : Disjoint (intExitsL A layer Z) (fwdL A layer Z) := by
    refine disjoint_left.mpr fun v hv1 hv2 => ?_
    obtain ⟨_, u₁, hu₁, _, hl₁⟩ := mem_intExitsL.mp hv1
    obtain ⟨u₂, hu₂, _, hl₂⟩ := mem_fwdL.mp hv2
    have h1 : layer v = c := hl₁.trans (mem_layerSetL.mp (hZ hu₁))
    have h2 : layer v = c + 1 := by rw [hl₂, mem_layerSetL.mp (hZ hu₂)]
    exact h1ne0 (h2.symm.trans h1)
  refine ⟨?_, hdisj⟩
  ext v
  simp only [exits, mem_sdiff, image_mem_iff, mem_union, mem_intExitsL, mem_fwdL]
  constructor
  · rintro ⟨⟨u, huZ, huv⟩, hvnZ⟩
    rcases h.edge_layer u v huv with hsame | hnext
    · exact Or.inl ⟨hvnZ, u, huZ, huv, hsame⟩
    · exact Or.inr ⟨u, huZ, huv, hnext⟩
  · rintro (⟨hvnZ, u, huZ, huv, _⟩ | ⟨u, huZ, huv, hnext⟩)
    · exact ⟨⟨u, huZ, huv⟩, hvnZ⟩
    · refine ⟨⟨u, huZ, huv⟩, fun hvZ => ?_⟩
      have h1 : layer v = c := mem_layerSetL.mp (hZ hvZ)
      have h2 : layer v = c + 1 := by rw [hnext, mem_layerSetL.mp (hZ huZ)]
      exact h1ne0 (h2.symm.trans h1)

private lemma CyclicLayeredDAG.equal_layer_masses {q l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (h : CyclicLayeredDAG q l A layer)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) (weak : Weak q A w) :
    ∃ m : ℝ, 0 < m ∧ ∀ c : ZMod l, ∑ v ∈ layerSetL layer c, w v = m := by
  classical
  have : NeZero l := ⟨by have := h.hq; have := h.hl; omega⟩
  have hq2 := h.hq
  have hlq := h.hl
  let M (c : ZMod l) : ℝ := ∑ v ∈ layerSetL layer c, w v
  have hlayer_ineq (c : ZMod l) :
      0 ≤ (q : ℝ) * M (c + 1) - ∑ t ∈ Icc 1 q, M (c + (t : ZMod l)) := by
    have hd := weak (layerSetL layer c)
    rw [deficit_eq_exits h.refl] at hd
    have hex1 : exits A (layerSetL layer c) = layerSetL layer (c + 1) := by
      rw [exits, h.relImage_layer_one]
      have hne : c ≠ c + 1 := by
        simpa using (zmod_add_nat_ne_self (l := l) (c := c) (a := 1) (by omega) (by omega)).symm
      exact union_sdiff_cancel_left (layerSetL_disjoint hne)
    have hexq : exits (RelPow A q) (layerSetL layer c) =
        (Icc 1 q).biUnion fun t => layerSetL layer (c + (t : ZMod l)) := by
      rw [exits, h.relImage_layer_pow]
      ext v
      simp only [mem_sdiff, mem_biUnion, mem_range, mem_Icc, mem_layerSetL]
      constructor
      · rintro ⟨⟨t, ht, hlv⟩, hvn⟩
        have ht0 : t ≠ 0 := by rintro rfl; exact hvn (by simpa using hlv)
        exact ⟨t, ⟨by omega, by omega⟩, hlv⟩
      · rintro ⟨t, ⟨ht1, htq⟩, hlv⟩
        refine ⟨⟨t, by omega, hlv⟩, fun hvc => ?_⟩
        exact zmod_add_nat_ne_self (l := l) (c := c) (a := t) (by omega) (by omega)
          (hlv.symm.trans hvc)
    have hpw : ((Icc 1 q : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun t => layerSetL layer (c + (t : ZMod l))) := by
      intro a ha b hb hab
      rw [mem_coe, mem_Icc] at ha hb
      exact layerSetL_disjoint (zmod_add_nat_ne (by omega) (by omega) hab)
    rw [hex1, hexq, sum_biUnion hpw] at hd
    exact hd
  have hlayer_eq (c : ZMod l) :
      (q : ℝ) * M (c + 1) = ∑ t ∈ Icc 1 q, M (c + (t : ZMod l)) := by
    have hsum0 : ∑ c : ZMod l,
        ((q : ℝ) * M (c + 1) - ∑ t ∈ Icc 1 q, M (c + (t : ZMod l))) = 0 := by
      rw [sum_sub_distrib, ← mul_sum, sum_comm]
      have hshift (a : ZMod l) : ∑ c : ZMod l, M (c + a) = ∑ c : ZMod l, M c :=
        Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl
      simp_rw [hshift, sum_const, Nat.card_Icc]
      rw [show q + 1 - 1 = q by omega, nsmul_eq_mul, sub_self]
    have hle : (q : ℝ) * M (c + 1) - ∑ t ∈ Icc 1 q, M (c + (t : ZMod l)) ≤ 0 := by
      have h1 := single_le_sum (s := (univ : Finset (ZMod l)))
        (fun c' _ => hlayer_ineq c') (mem_univ c)
      linarith
    linarith [hlayer_ineq c]
  obtain ⟨c₀, _, hc₀_max⟩ := exists_max_image (univ : Finset (ZMod l)) M univ_nonempty
  have hstep_max (c : ZMod l) (hc : M c = M c₀) : M (c + 1) = M c₀ := by
    have heq := hlayer_eq (c - 1)
    have hc1 : c - 1 + 1 = c := sub_add_cancel c 1
    rw [hc1, hc] at heq
    have hsplit : ∑ t ∈ Icc 1 q, M (c - 1 + (t : ZMod l)) =
        M c + ∑ t ∈ Icc 2 q, M (c - 1 + (t : ZMod l)) := by
      have hIcc : Icc 1 q = insert 1 (Icc 2 q) := by
        ext t; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp)]
      simp [hc1]
    rw [hsplit, hc] at heq
    have hsum_eq : ∑ t ∈ Icc 2 q, (M c₀ - M (c - 1 + (t : ZMod l))) = 0 := by
      rw [sum_sub_distrib, sum_const, Nat.card_Icc]
      have hcard : ((q + 1 - 2 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]; push_cast; ring
      rw [nsmul_eq_mul, hcard]
      linarith
    have h2mem : 2 ∈ Icc 2 q := mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hterm_le : M c₀ - M (c - 1 + ((2 : ℕ) : ZMod l)) ≤ 0 := by
      have h1 := single_le_sum (s := Icc 2 q)
        (f := fun t : ℕ => M c₀ - M (c - 1 + (t : ZMod l)))
        (fun t _ => sub_nonneg.mpr (hc₀_max (c - 1 + (t : ZMod l)) (mem_univ _))) h2mem
      linarith
    have h2eq : c - 1 + ((2 : ℕ) : ZMod l) = c + 1 := by push_cast; ring
    rw [h2eq] at hterm_le
    linarith [hc₀_max (c + 1) (mem_univ _)]
  have hM_eq_nat : ∀ k : ℕ, M (c₀ + (k : ZMod l)) = M c₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact hstep_max _ ih
  have hM_const : ∀ c : ZMod l, M c = M c₀ := by
    intro c
    have h1 := hM_eq_nat (c - c₀).val
    simpa [ZMod.natCast_zmod_val] using h1
  obtain ⟨u₀, hu₀⟩ := h.layer_nonempty c₀
  have hm_pos : 0 < M c₀ := sum_pos (fun v _ => hw v) ⟨u₀, mem_layerSetL.mpr hu₀⟩
  exact ⟨M c₀, hm_pos, hM_const⟩

/-- **Unconditional Forward-Arc Nonemptiness (All `q ≥ 2`, Arbitrary Height):**
On any `CyclicLayeredDAG q l A layer` (`2 ≤ q`, `q + 1 ≤ l`, arbitrary finite internal DAG
height) with positive weak weights `w > 0`, EVERY vertex `v : V` has at least one forward arc
to the next layer (`(fwdL A layer {v}).Nonempty`). -/
theorem arbitrary_height_forward_nonempty {q l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (h : CyclicLayeredDAG q l A layer)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) (weak : Weak q A w) (v : V) :
    (fwdL A layer {v}).Nonempty := by
  classical
  have : NeZero l := ⟨by have := h.hq; have := h.hl; omega⟩
  have hq2 := h.hq
  have hlq := h.hl
  obtain ⟨m, _, hmass⟩ := h.equal_layer_masses hw weak
  by_contra hempty
  rw [not_nonempty_iff_eq_empty] at hempty
  let c := layer v
  obtain ⟨s, hls, hs_sink⟩ := h.exists_sink_in_layer (c - 1)
  have hs_notC : s ∉ layerSetL layer c := fun hsC => by
    have h1 : c - 1 = c := hls.symm.trans (mem_layerSetL.mp hsC)
    have h2 : (c - 1) + ((1 : ℕ) : ZMod l) = c - 1 := by simpa [sub_add_cancel] using h1.symm
    exact zmod_add_nat_ne_self (l := l) (c := c - 1) (a := 1) (by omega) (by omega) h2
  let X : Finset V := {s, v}
  have hXA : relImage A X = insert s (layerSetL layer c) := by
    ext y
    simp only [image_mem_iff, X, mem_insert, mem_singleton, mem_layerSetL]
    constructor
    · rintro ⟨x, rfl | rfl, hxy⟩
      · rcases h.edge_layer x y hxy with hsame | hnext
        · exact Or.inl (hs_sink y hsame hxy)
        · exact Or.inr (by rw [hnext, hls, sub_add_cancel])
      · rcases h.edge_layer x y hxy with hsame | hnext
        · exact Or.inr hsame
        · have hyf : y ∈ fwdL A layer {x} := mem_fwdL.mpr ⟨x, mem_singleton_self x, hxy, hnext⟩
          rw [hempty] at hyf
          exact (notMem_empty y hyf).elim
    · rintro (rfl | hly)
      · exact ⟨y, Or.inl rfl, h.refl y⟩
      · exact ⟨s, Or.inl rfl, h.sink_hits_next s y hs_sink (by rw [hly, hls, sub_add_cancel])⟩
  have hex1 : exits A X = (layerSetL layer c).erase v := by
    rw [exits, hXA]
    ext y
    simp only [mem_sdiff, mem_insert, mem_singleton, X, mem_erase]
    constructor
    · rintro ⟨rfl | hyC, hnot⟩
      · exact (hnot (Or.inl rfl)).elim
      · exact ⟨fun h => hnot (Or.inr h), hyC⟩
    · rintro ⟨hyv, hyC⟩
      refine ⟨Or.inr hyC, ?_⟩
      rintro (rfl | rfl)
      · exact hs_notC hyC
      · exact hyv rfl
  have hex1_w : ∑ y ∈ exits A X, w y = m - w v := by
    rw [hex1]
    have hvC : v ∈ layerSetL layer c := mem_layerSetL.mpr rfl
    have h1 := sum_erase_add (layerSetL layer c) w hvC
    rw [hmass c] at h1
    linarith
  have hlayer_sub_Aq : (range q).biUnion (fun t => layerSetL layer (c + (t : ZMod l))) ⊆
      relImage (RelPow A q) X := by
    rw [show q = (q - 1) + 1 by omega, ← h.relImage_layer_pow c (q - 1)]
    have hcomp : RelPow A ((q - 1) + 1) = CompRel A (RelPow A (q - 1)) := by
      ext a b; exact (relPow_comp_left (q - 1) a b).symm
    rw [hcomp, relImage_comp_eq, hXA]
    exact relImage_subset_mono (subset_insert s _)
  let U := (layerSetL layer c).erase v ∪
    (Icc 1 (q - 1)).biUnion (fun t => layerSetL layer (c + (t : ZMod l)))
  have hU_sub_exq : U ⊆ exits (RelPow A q) X := by
    intro y hy
    rcases mem_union.mp hy with hy0 | hyRest
    · obtain ⟨hyv, hyC⟩ := mem_erase.mp hy0
      refine mem_sdiff.mpr ⟨hlayer_sub_Aq (mem_biUnion.mpr ⟨0, mem_range.mpr (by omega),
        by simpa using hyC⟩), ?_⟩
      simp only [X, mem_insert, mem_singleton]
      rintro (rfl | rfl)
      · exact hs_notC hyC
      · exact hyv rfl
    · obtain ⟨t, ht, hyCt⟩ := mem_biUnion.mp hyRest
      rw [mem_Icc] at ht
      refine mem_sdiff.mpr ⟨hlayer_sub_Aq (mem_biUnion.mpr ⟨t, mem_range.mpr (by omega), hyCt⟩), ?_⟩
      simp only [X, mem_insert, mem_singleton]
      rintro (rfl | rfl)
      · have h1 : c - 1 = c + (t : ZMod l) := hls.symm.trans (mem_layerSetL.mp hyCt)
        have h2 : (c - 1) + ((t + 1 : ℕ) : ZMod l) = c - 1 := by
          calc
            (c - 1) + ((t + 1 : ℕ) : ZMod l) = (c - 1 + 1) + (t : ZMod l) := by push_cast; ring
            _ = c + (t : ZMod l) := by rw [sub_add_cancel]
            _ = c - 1 := h1.symm
        exact zmod_add_nat_ne_self (l := l) (c := c - 1) (a := t + 1)
          (by omega) (by omega) h2
      · exact zmod_add_nat_ne_self (l := l) (c := c) (a := t) (by omega) (by omega)
          (mem_layerSetL.mp hyCt).symm
  have hpw : ((Icc 1 (q - 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun t => layerSetL layer (c + (t : ZMod l))) := by
    intro a ha b hb hab
    rw [mem_coe, mem_Icc] at ha hb
    exact layerSetL_disjoint (zmod_add_nat_ne (by omega) (by omega) hab)
  have hdisj_U : Disjoint ((layerSetL layer c).erase v)
      ((Icc 1 (q - 1)).biUnion fun t => layerSetL layer (c + (t : ZMod l))) := by
    refine disjoint_left.mpr fun y hy1 hy2 => ?_
    obtain ⟨t, ht, hyCt⟩ := mem_biUnion.mp hy2
    rw [mem_Icc] at ht
    exact zmod_add_nat_ne_self (l := l) (c := c) (a := t) (by omega) (by omega)
      ((mem_layerSetL.mp hyCt).symm.trans (mem_layerSetL.mp (mem_of_mem_erase hy1)))
  have hexq_ge : (q : ℝ) * m - w v ≤ ∑ y ∈ exits (RelPow A q) X, w y := by
    have h1 := sum_le_sum_of_subset_of_nonneg hU_sub_exq fun y _ _ => (hw y).le
    rw [sum_union hdisj_U, sum_biUnion hpw] at h1
    have hcongr : ∑ t ∈ Icc 1 (q - 1), ∑ y ∈ layerSetL layer (c + (t : ZMod l)), w y =
        ((q : ℝ) - 1) * m := by
      have h2 := sum_congr rfl fun t (_ : t ∈ Icc 1 (q - 1)) => hmass (c + (t : ZMod l))
      rw [h2, sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : ((q - 1 + 1 - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [show q - 1 + 1 - 1 = q - 1 by omega, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
      rw [hcard]
    have herase : ∑ y ∈ (layerSetL layer c).erase v, w y = m - w v := by
      rw [← hex1, hex1_w]
    linarith
  have hweakX := weak X
  rw [deficit_eq_exits h.refl, hex1_w] at hweakX
  have hq_real : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq2
  have hwv : 0 < w v := hw v
  nlinarith

/-- **Unconditional Arbitrary-Height Layered Forward Mass Lemma (All `q ≥ 2`, All `l ≥ q + 1`,
Arbitrary Internal DAG Height):**
For any `CyclicLayeredDAG q l A layer` and positive `Weak q A w`:
1. All `l` layers have equal mass `m > 0`;
2. Every vertex `v` and every nonempty layer subset `Z` has nonempty forward image `J(Z)`;
3. Every layer subset `Z` satisfies `w(Z) ≤ w(J(Z))`;
4. Every nonempty `Z ⊆ layerSetL layer c` satisfies the exact refined slack bound
   `w(layerSetL layer c \ (Z ∪ intExitsL A layer Z)) ≤ w(J(Z)) - w(Z)`. -/
theorem arbitrary_height_layered_forward_mass [DecidableEq V] {q l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (h : CyclicLayeredDAG q l A layer)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) (weak : Weak q A w) :
    (∃ m : ℝ, 0 < m ∧ ∀ c : ZMod l, ∑ v ∈ layerSetL layer c, w v = m) ∧
    (∀ v : V, (fwdL A layer {v}).Nonempty) ∧
    (∀ c : ZMod l, ∀ Z ⊆ layerSetL layer c, Z.Nonempty → (fwdL A layer Z).Nonempty) ∧
    (∀ c : ZMod l, ∀ Z ⊆ layerSetL layer c, ∑ v ∈ Z, w v ≤ ∑ v ∈ fwdL A layer Z, w v) ∧
    (∀ c : ZMod l, ∀ Z ⊆ layerSetL layer c, Z.Nonempty →
      ∑ v ∈ layerSetL layer c \ (Z ∪ intExitsL A layer Z), w v ≤
        ∑ v ∈ fwdL A layer Z, w v - ∑ v ∈ Z, w v) := by
  have : NeZero l := ⟨by have := h.hq; have := h.hl; omega⟩
  have hq2 := h.hq
  have hlq := h.hl
  obtain ⟨m, hm_pos, hmass⟩ := h.equal_layer_masses hw weak
  have hfwd_v : ∀ v : V, (fwdL A layer {v}).Nonempty :=
    arbitrary_height_forward_nonempty h hw weak
  have hfwd_ne : ∀ c : ZMod l, ∀ Z ⊆ layerSetL layer c, Z.Nonempty → (fwdL A layer Z).Nonempty := by
    intro _ Z _ ⟨u, huZ⟩
    obtain ⟨v, hv⟩ := hfwd_v u
    obtain ⟨x, hx, hxv, hlv⟩ := mem_fwdL.mp hv
    rw [mem_singleton.mp hx] at hxv hlv
    exact ⟨v, mem_fwdL.mpr ⟨u, huZ, hxv, hlv⟩⟩
  have hslack : ∀ c : ZMod l, ∀ Z ⊆ layerSetL layer c, Z.Nonempty →
      ∑ v ∈ layerSetL layer c \ (Z ∪ intExitsL A layer Z), w v ≤
        ∑ v ∈ fwdL A layer Z, w v - ∑ v ∈ Z, w v := by
    intro c Z hZ hZne
    let Zt (t : ℕ) : Finset V := (fwdL A layer)^[t] Z
    have hZt_sub (t : ℕ) : Zt t ⊆ layerSetL layer (c + (t : ZMod l)) :=
      fwdL_iter_subset hZ t
    have hZt_ne : ∀ t : ℕ, (Zt t).Nonempty := by
      intro t
      induction t with
      | zero => exact hZne
      | succ t ih =>
        rw [show Zt (t + 1) = fwdL A layer (Zt t) from iterate_succ_apply' _ t Z]
        exact hfwd_ne _ (Zt t) (hZt_sub t) ih
    let z (t : ℕ) : ℝ := ∑ v ∈ Zt t, w v
    let b (t : ℕ) : ℝ := ∑ v ∈ intExitsL A layer (Zt t), w v
    let hv (t : ℕ) : ℝ :=
      ∑ v ∈ layerSetL layer (c + (t : ZMod l)) \ (Zt t ∪ intExitsL A layer (Zt t)), w v
    let g (t : ℕ) : ℝ := z (t + 1) - z t - hv t
    have hhv_nn (t : ℕ) : 0 ≤ hv t := sum_nonneg fun v _ => (hw v).le
    have hdisj_ZI (t : ℕ) : Disjoint (Zt t) (intExitsL A layer (Zt t)) :=
      disjoint_left.mpr fun v hvZ hvI => (mem_intExitsL.mp hvI).1 hvZ
    have hZI_sub (t : ℕ) :
        Zt t ∪ intExitsL A layer (Zt t) ⊆ layerSetL layer (c + (t : ZMod l)) := by
      refine union_subset (hZt_sub t) fun v hvI => ?_
      obtain ⟨_, u, hu, _, hlu⟩ := mem_intExitsL.mp hvI
      exact mem_layerSetL.mpr (hlu.trans (mem_layerSetL.mp (hZt_sub t hu)))
    have hb_eq (t : ℕ) : b t = m - z t - hv t := by
      have h1 := sum_sdiff_eq_sub (f := w) (hZI_sub t)
      rw [sum_union (hdisj_ZI t), hmass] at h1
      dsimp only [hv, z, b]
      linarith
    have htel_z (t : ℕ) :
        ∑ d ∈ Icc 1 (q - 1), (z (t + d + 1) - z (t + d)) = z (t + q) - z (t + 1) := by
      have h1 : Icc 1 (q - 1) = Ico 1 q := by ext d; simp only [mem_Icc, mem_Ico]; omega
      rw [h1]
      have h2 := sum_Ico_sub (f := fun s => z (t + s)) (by omega : 1 ≤ q)
      simpa [Nat.add_assoc] using h2
    have hstep_rec (t : ℕ) :
        ((∑ d ∈ Icc 1 (q - 1), g (t + d)) < ((q : ℝ) - 1) * g t) ∨
        ((∑ d ∈ Icc 1 (q - 1), (g (t + d) + hv (t + d))) ≤ ((q : ℝ) - 1) * g t) := by
      let S := Zt t ∪ intExitsL A layer (Zt t)
      have hweak_t := weak (Zt t)
      rw [deficit_eq_exits h.refl] at hweak_t
      obtain ⟨hex_eq, hex_disj⟩ := h.exits_split (hZt_sub t)
      have hex1_w : ∑ v ∈ exits A (Zt t), w v = b t + z (t + 1) := by
        rw [hex_eq, sum_union hex_disj]
        dsimp only [b, z, Zt]
        rw [iterate_succ_apply']
      rw [hex1_w] at hweak_t
      have hZtq_sub : Zt (t + q) ⊆ exits (RelPow A q) (Zt t) := by
        intro y hy
        have hy' : y ∈ (fwdL A layer)^[q] (Zt t) := by
          simpa [Zt, Function.iterate_add_apply, Nat.add_comm] using hy
        obtain ⟨x, hx, hxy⟩ := fwdL_iter_relPow q y hy'
        refine mem_sdiff.mpr ⟨image_mem_iff.mpr ⟨x, hx, hxy⟩, fun hyZt => ?_⟩
        have h1 := mem_layerSetL.mp (hZt_sub (t + q) hy)
        have h2 := mem_layerSetL.mp (hZt_sub t hyZt)
        rw [Nat.cast_add, ← add_assoc] at h1
        exact zmod_add_nat_ne_self (l := l) (c := c + (t : ZMod l)) (a := q)
          (by omega) (by omega) (h1.symm.trans h2)
      by_cases hsink : ∃ s ∈ S, isInternalSinkL A layer s
      · right
        obtain ⟨s, hsS, hs_sink⟩ := hsink
        have hs_img : s ∈ relImage A (Zt t) := by
          rcases mem_union.mp hsS with hsZ | hsI
          · exact subset_relImage_of_refl h.refl (Zt t) hsZ
          · obtain ⟨_, u, hu, hus, _⟩ := mem_intExitsL.mp hsI
            exact image_mem_iff.mpr ⟨u, hu, hus⟩
        have hls : layer s = c + (t : ZMod l) := mem_layerSetL.mp (hZI_sub t hsS)
        have hfull_sub : (Icc 1 (q - 1)).biUnion
            (fun d => layerSetL layer (c + (t : ZMod l) + (d : ZMod l))) ⊆
            exits (RelPow A q) (Zt t) := by
          have h1_sub : layerSetL layer (c + (t : ZMod l) + 1) ⊆ relImage (RelPow A 2) (Zt t) := by
            intro y hy
            obtain ⟨u, hu, hus⟩ := image_mem_iff.mp hs_img
            have hsy : A s y :=
              h.sink_hits_next s y hs_sink ((mem_layerSetL.mp hy).trans (by rw [hls]))
            exact image_mem_iff.mpr ⟨u, hu, ⟨s, (relPow_one u s).mpr hus, hsy⟩⟩
          intro y hy
          obtain ⟨d, hd, hyCd⟩ := mem_biUnion.mp hy
          rw [mem_Icc] at hd
          have hy_img : y ∈ relImage (RelPow A q) (Zt t) := by
            have h1 : y ∈ relImage (RelPow A (d - 1)) (layerSetL layer (c + (t : ZMod l) + 1)) := by
              rw [h.relImage_layer_pow]
              refine mem_biUnion.mpr ⟨d - 1, mem_range.mpr (by omega), ?_⟩
              rw [add_assoc]
              have : (1 : ZMod l) + ((d - 1 : ℕ) : ZMod l) = (d : ZMod l) := by
                simpa only [Nat.cast_add, Nat.cast_one] using
                  congrArg (Nat.cast : ℕ → ZMod l) (show 1 + (d - 1) = d by omega)
              rwa [this]
            have h2 := relImage_subset_mono h1_sub h1
            rw [← relImage_comp_eq] at h2
            obtain ⟨x, hx, ⟨a, hxa, hay⟩⟩ := image_mem_iff.mp h2
            exact image_mem_iff.mpr ⟨x, hx, relPow_mono h.refl (show 2 + (d - 1) ≤ q by omega)
              (relPow_trans hxa hay)⟩
          refine mem_sdiff.mpr ⟨hy_img, fun hyZt => ?_⟩
          exact zmod_add_nat_ne_self (l := l) (c := c + (t : ZMod l)) (a := d)
            (by omega) (by omega)
            ((mem_layerSetL.mp hyCd).symm.trans (mem_layerSetL.mp (hZt_sub t hyZt)))
        have hI_sub_exq : intExitsL A layer (Zt t) ⊆ exits (RelPow A q) (Zt t) := by
          intro y hy
          obtain ⟨hyNot, u, hu, huy, _⟩ := mem_intExitsL.mp hy
          exact mem_sdiff.mpr ⟨image_mem_iff.mpr ⟨u, hu,
            relPow_mono h.refl (by omega : 1 ≤ q) ((relPow_one u y).mpr huy)⟩, hyNot⟩
        let U := intExitsL A layer (Zt t) ∪
          (Icc 1 (q - 1)).biUnion (fun d => layerSetL layer (c + (t : ZMod l) + (d : ZMod l))) ∪
          Zt (t + q)
        have hU_sub : U ⊆ exits (RelPow A q) (Zt t) :=
          union_subset (union_subset hI_sub_exq hfull_sub) hZtq_sub
        have hpw : ((Icc 1 (q - 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
            (fun d => layerSetL layer (c + (t : ZMod l) + (d : ZMod l))) := by
          intro d₁ hd₁ d₂ hd₂ hne
          rw [mem_coe, mem_Icc] at hd₁ hd₂
          exact layerSetL_disjoint (zmod_add_nat_ne (by omega) (by omega) hne)
        have hdisj1 : Disjoint (intExitsL A layer (Zt t))
            ((Icc 1 (q - 1)).biUnion
              fun d => layerSetL layer (c + (t : ZMod l) + (d : ZMod l))) := by
          refine disjoint_left.mpr fun y hy1 hy2 => ?_
          obtain ⟨d, hd, hyCd⟩ := mem_biUnion.mp hy2
          rw [mem_Icc] at hd
          have hly1 : layer y = c + (t : ZMod l) :=
            mem_layerSetL.mp (hZI_sub t (mem_union_right _ hy1))
          exact zmod_add_nat_ne_self (l := l) (c := c + (t : ZMod l)) (a := d)
            (by omega) (by omega) ((mem_layerSetL.mp hyCd).symm.trans hly1)
        have hdisj2 : Disjoint (intExitsL A layer (Zt t) ∪
            (Icc 1 (q - 1)).biUnion fun d => layerSetL layer (c + (t : ZMod l) + (d : ZMod l)))
            (Zt (t + q)) := by
          refine disjoint_union_left.mpr ⟨?_, ?_⟩
          · refine disjoint_left.mpr fun y hy1 hy2 => ?_
            have hly1 : layer y = c + (t : ZMod l) :=
              mem_layerSetL.mp (hZI_sub t (mem_union_right _ hy1))
            have hly2 : layer y = c + (t : ZMod l) + (q : ZMod l) := by
              simpa [Nat.cast_add, add_assoc] using mem_layerSetL.mp (hZt_sub (t + q) hy2)
            exact zmod_add_nat_ne_self (l := l) (c := c + (t : ZMod l)) (a := q)
              (by omega) (by omega) (hly2.symm.trans hly1)
          · refine disjoint_left.mpr fun y hy1 hy2 => ?_
            obtain ⟨d, hd, hyCd⟩ := mem_biUnion.mp hy1
            rw [mem_Icc] at hd
            have hly2 : layer y = c + (t : ZMod l) + (q : ZMod l) := by
              simpa [Nat.cast_add, add_assoc] using mem_layerSetL.mp (hZt_sub (t + q) hy2)
            exact zmod_add_nat_ne (l := l) (c := c + (t : ZMod l)) (a := d) (b := q)
              (by omega) (by omega) (by omega) ((mem_layerSetL.mp hyCd).symm.trans hly2)
        have hexq_ge : b t + ((q : ℝ) - 1) * m + z (t + q) ≤
            ∑ y ∈ exits (RelPow A q) (Zt t), w y := by
          have h1 := sum_le_sum_of_subset_of_nonneg hU_sub fun y _ _ => (hw y).le
          rw [sum_union hdisj2, sum_union hdisj1, sum_biUnion hpw] at h1
          have hcongr : ∑ d ∈ Icc 1 (q - 1),
              ∑ y ∈ layerSetL layer (c + (t : ZMod l) + (d : ZMod l)), w y = ((q : ℝ) - 1) * m := by
            rw [sum_congr rfl fun d _ => hmass _, sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hcard : ((q - 1 + 1 - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
              rw [show q - 1 + 1 - 1 = q - 1 by omega, Nat.cast_sub (by omega : 1 ≤ q),
                Nat.cast_one]
            rw [hcard]
          dsimp only [b, z]
          linarith
        have hsum_gh : ∑ d ∈ Icc 1 (q - 1), (g (t + d) + hv (t + d)) = z (t + q) - z (t + 1) := by
          have h1 : ∀ d ∈ Icc 1 (q - 1), g (t + d) + hv (t + d) = z (t + d + 1) - z (t + d) := by
            intro d _; dsimp only [g]; ring
          rw [sum_congr rfl h1, htel_z t]
        have hbt := hb_eq t
        dsimp only [g] at hsum_gh ⊢
        nlinarith
      · left
        have hSne : S.Nonempty := (hZt_ne t).mono subset_union_left
        obtain ⟨u₀, hu₀S, hmax⟩ := h.exists_maximal_in_layer (hZI_sub t) hSne
        have hnot_sink : ¬ isInternalSinkL A layer u₀ := fun hs' => hsink ⟨u₀, hu₀S, hs'⟩
        unfold isInternalSinkL at hnot_sink
        push Not at hnot_sink
        obtain ⟨v₀, hlv₀, hu₀v₀, hne_v0⟩ := hnot_sink
        have hv₀_notS : v₀ ∉ S := fun hv₀S => hne_v0 (hmax v₀ hv₀S hu₀v₀)
        have hv₀_layer : v₀ ∈ layerSetL layer (c + (t : ZMod l)) :=
          mem_layerSetL.mpr (hlv₀.trans (mem_layerSetL.mp (hZI_sub t hu₀S)))
        have hu₀_img : u₀ ∈ relImage A (Zt t) := by
          rcases mem_union.mp hu₀S with huZ | huI
          · exact subset_relImage_of_refl h.refl (Zt t) huZ
          · obtain ⟨_, a, ha, hau, _⟩ := mem_intExitsL.mp huI
            exact image_mem_iff.mpr ⟨a, ha, hau⟩
        have hv₀_exq : v₀ ∈ exits (RelPow A q) (Zt t) := by
          obtain ⟨a, ha, hau⟩ := image_mem_iff.mp hu₀_img
          have hav : RelPow A 2 a v₀ := ⟨u₀, (relPow_one a u₀).mpr hau, hu₀v₀⟩
          exact mem_sdiff.mpr ⟨image_mem_iff.mpr ⟨a, ha, relPow_mono h.refl hq2 hav⟩,
            fun hvZ => hv₀_notS (mem_union_left _ hvZ)⟩
        have hI_sub_exq : intExitsL A layer (Zt t) ⊆ exits (RelPow A q) (Zt t) := by
          intro y hy
          obtain ⟨hyNot, a, ha, hay, _⟩ := mem_intExitsL.mp hy
          exact mem_sdiff.mpr ⟨image_mem_iff.mpr ⟨a, ha,
            relPow_mono h.refl (by omega : 1 ≤ q) ((relPow_one a y).mpr hay)⟩, hyNot⟩
        let Sd (d : ℕ) : Finset V := Zt (t + d) ∪ intExitsL A layer (Zt (t + d))
        have hSd_sub_layer (d : ℕ) : Sd d ⊆ layerSetL layer (c + (t : ZMod l) + (d : ZMod l)) := by
          have h1 := hZI_sub (t + d)
          simpa [Sd, Nat.cast_add, add_assoc] using h1
        have hSd_sub_exq : (Icc 1 (q - 1)).biUnion Sd ⊆ exits (RelPow A q) (Zt t) := by
          intro y hy
          obtain ⟨d, hd, hySd⟩ := mem_biUnion.mp hy
          rw [mem_Icc] at hd
          have hy_img1 : y ∈ relImage A (Zt (t + d)) := by
            rcases mem_union.mp hySd with hyZ | hyI
            · exact subset_relImage_of_refl h.refl _ hyZ
            · obtain ⟨_, a, ha, hay, _⟩ := mem_intExitsL.mp hyI
              exact image_mem_iff.mpr ⟨a, ha, hay⟩
          obtain ⟨x, hx, hxy⟩ := image_mem_iff.mp hy_img1
          have hx' : x ∈ (fwdL A layer)^[d] (Zt t) := by
            dsimp only [Zt] at hx ⊢
            rwa [Nat.add_comm t d, Function.iterate_add_apply] at hx
          obtain ⟨a, ha, hax⟩ := fwdL_iter_relPow d x hx'
          refine mem_sdiff.mpr ⟨image_mem_iff.mpr ⟨a, ha,
            relPow_mono h.refl (show d + 1 ≤ q by omega) ⟨x, hax, hxy⟩⟩, fun hyZt => ?_⟩
          exact zmod_add_nat_ne_self (l := l) (c := c + (t : ZMod l)) (a := d)
            (by omega) (by omega)
            ((mem_layerSetL.mp (hSd_sub_layer d hySd)).symm.trans
              (mem_layerSetL.mp (hZt_sub t hyZt)))
        let U := insert v₀ (intExitsL A layer (Zt t)) ∪ (Icc 1 (q - 1)).biUnion Sd ∪ Zt (t + q)
        have hU_sub : U ⊆ exits (RelPow A q) (Zt t) :=
          union_subset (union_subset (insert_subset_iff.mpr ⟨hv₀_exq, hI_sub_exq⟩) hSd_sub_exq)
            hZtq_sub
        have hv₀_notI : v₀ ∉ intExitsL A layer (Zt t) := fun hI => hv₀_notS (mem_union_right _ hI)
        have hpw : ((Icc 1 (q - 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint Sd := by
          intro d₁ hd₁ d₂ hd₂ hne
          rw [mem_coe, mem_Icc] at hd₁ hd₂
          exact (layerSetL_disjoint (zmod_add_nat_ne (by omega) (by omega) hne)).mono
            (hSd_sub_layer d₁) (hSd_sub_layer d₂)
        have h0_sub_layer : insert v₀ (intExitsL A layer (Zt t)) ⊆
            layerSetL layer (c + (t : ZMod l)) :=
          insert_subset_iff.mpr ⟨hv₀_layer, subset_union_right.trans (hZI_sub t)⟩
        have hdisj1 :
            Disjoint (insert v₀ (intExitsL A layer (Zt t))) ((Icc 1 (q - 1)).biUnion Sd) := by
          refine disjoint_left.mpr fun y hy1 hy2 => ?_
          obtain ⟨d, hd, hySd⟩ := mem_biUnion.mp hy2
          rw [mem_Icc] at hd
          exact zmod_add_nat_ne_self (l := l) (c := c + (t : ZMod l)) (a := d)
            (by omega) (by omega)
            ((mem_layerSetL.mp (hSd_sub_layer d hySd)).symm.trans
              (mem_layerSetL.mp (h0_sub_layer hy1)))
        have hdisj2 : Disjoint (insert v₀ (intExitsL A layer (Zt t)) ∪ (Icc 1 (q - 1)).biUnion Sd)
            (Zt (t + q)) := by
          refine disjoint_union_left.mpr ⟨?_, ?_⟩
          · refine disjoint_left.mpr fun y hy1 hy2 => ?_
            have hly2 : layer y = c + (t : ZMod l) + (q : ZMod l) := by
              simpa [Nat.cast_add, add_assoc] using mem_layerSetL.mp (hZt_sub (t + q) hy2)
            exact zmod_add_nat_ne_self (l := l) (c := c + (t : ZMod l)) (a := q)
              (by omega) (by omega) (hly2.symm.trans (mem_layerSetL.mp (h0_sub_layer hy1)))
          · refine disjoint_left.mpr fun y hy1 hy2 => ?_
            obtain ⟨d, hd, hySd⟩ := mem_biUnion.mp hy1
            rw [mem_Icc] at hd
            have hly2 : layer y = c + (t : ZMod l) + (q : ZMod l) := by
              simpa [Nat.cast_add, add_assoc] using mem_layerSetL.mp (hZt_sub (t + q) hy2)
            exact zmod_add_nat_ne (l := l) (c := c + (t : ZMod l)) (a := d) (b := q)
              (by omega) (by omega) (by omega)
              ((mem_layerSetL.mp (hSd_sub_layer d hySd)).symm.trans hly2)
        have hSd_w (d : ℕ) : ∑ y ∈ Sd d, w y = m - hv (t + d) := by
          have h1 := hb_eq (t + d)
          rw [show Sd d = Zt (t + d) ∪ intExitsL A layer (Zt (t + d)) from rfl,
            sum_union (hdisj_ZI (t + d))]
          dsimp only [z, b] at h1
          linarith
        have hexq_ge : w v₀ + b t + (∑ d ∈ Icc 1 (q - 1), (m - hv (t + d))) + z (t + q) ≤
            ∑ y ∈ exits (RelPow A q) (Zt t), w y := by
          have h1 := sum_le_sum_of_subset_of_nonneg hU_sub fun y _ _ => (hw y).le
          rw [sum_union hdisj2, sum_union hdisj1, sum_insert hv₀_notI, sum_biUnion hpw] at h1
          simp_rw [hSd_w] at h1
          dsimp only [b, z]
          linarith
        have hsum_m : ∑ d ∈ Icc 1 (q - 1), (m - hv (t + d)) =
            ((q : ℝ) - 1) * m - ∑ d ∈ Icc 1 (q - 1), hv (t + d) := by
          rw [sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul]
          have hcard : ((q - 1 + 1 - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
            rw [show q - 1 + 1 - 1 = q - 1 by omega, Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
          rw [hcard]
        have hsum_g : ∑ d ∈ Icc 1 (q - 1), g (t + d) =
            (z (t + q) - z (t + 1)) - ∑ d ∈ Icc 1 (q - 1), hv (t + d) := by
          have h1 : ∀ d ∈ Icc 1 (q - 1), g (t + d) = (z (t + d + 1) - z (t + d)) - hv (t + d) := by
            intro d _; dsimp only [g]
          rw [sum_congr rfl h1, sum_sub_distrib, htel_z t]
        have hbt := hb_eq t
        have hwv0 : 0 < w v₀ := hw v₀
        dsimp only [g] at hsum_g ⊢
        nlinarith
    have hperiod : ∃ a b : ℕ, a < b ∧ Zt a = Zt b := by
      let M := Fintype.card (Finset V)
      have hcard_lt : Fintype.card (Finset V) < Fintype.card (Fin (M + 1)) := by
        simp [M]
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (M + 1) => Zt k.1)
        hcard_lt
      rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
      · exact ⟨i.1, j.1, hlt, heq⟩
      · exact ⟨j.1, i.1, hgt, heq.symm⟩
    obtain ⟨a, b₀, hab, hZ_ab⟩ := hperiod
    have hZ_shift : ∀ s, a ≤ s → Zt (s + (b₀ - a)) = Zt s := by
      intro s hs
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
      have hrew : a + d + (b₀ - a) = d + b₀ := by omega
      have hrew2 : a + d = d + a := by omega
      rw [hrew, hrew2]
      dsimp only [Zt] at hZ_ab ⊢
      rw [Function.iterate_add_apply, Function.iterate_add_apply, hZ_ab]
    have hg_periodic : ∀ s, a ≤ s → g (s + (b₀ - a)) = g s := by
      intro s hs
      have h1 : Zt (s + (b₀ - a)) = Zt s := hZ_shift s hs
      have h2 : Zt (s + (b₀ - a) + 1) = Zt (s + 1) := by
        rw [show s + (b₀ - a) + 1 = (s + 1) + (b₀ - a) by omega]
        exact hZ_shift (s + 1) (by omega)
      have hlayer_eq : c + ((s + (b₀ - a) : ℕ) : ZMod l) = c + (s : ZMod l) := by
        obtain ⟨u, hu⟩ := hZt_ne s
        have h1' := mem_layerSetL.mp (hZt_sub s hu)
        have h2' := mem_layerSetL.mp (hZt_sub (s + (b₀ - a)) (h1.symm ▸ hu))
        exact h2'.symm.trans h1'
      dsimp only [g, z, hv]
      rw [h1, h2, hlayer_eq]
    have hne_rb : (range b₀).Nonempty := ⟨0, mem_range.mpr (by omega)⟩
    obtain ⟨t₀, _, ht₀_min⟩ := exists_min_image (range b₀) g hne_rb
    have hglobal_min : ∀ s : ℕ, g t₀ ≤ g s := by
      intro s
      by_cases hs : s < b₀
      · exact ht₀_min s (mem_range.mpr hs)
      · have hP : 0 < b₀ - a := by omega
        let r := a + (s - a) % (b₀ - a)
        have hr_lt : r < b₀ := by
          have := Nat.mod_lt (s - a) hP
          omega
        have hs_eq : s = r + ((s - a) / (b₀ - a)) * (b₀ - a) := by
          have hdiv := Nat.mod_add_div (s - a) (b₀ - a)
          have hmul : (b₀ - a) * ((s - a) / (b₀ - a)) = ((s - a) / (b₀ - a)) * (b₀ - a) :=
            mul_comm _ _
          dsimp only [r]
          omega
        have hg_eq : g s = g r := by
          rw [hs_eq]
          generalize (s - a) / (b₀ - a) = k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Nat.succ_mul, ← Nat.add_assoc, hg_periodic _ (by omega), ih]
        rw [hg_eq]
        exact ht₀_min r (mem_range.mpr hr_lt)
    have hmin_prop (s : ℕ) (hs : g s = g t₀) : g (s + 1) = g t₀ ∧ hv (s + 1) = 0 := by
      have hsum_ge : ((q : ℝ) - 1) * g t₀ ≤ ∑ d ∈ Icc 1 (q - 1), g (s + d) := by
        calc
          ((q : ℝ) - 1) * g t₀ = ∑ _d ∈ Icc 1 (q - 1), g t₀ := by
            rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
            have hcard : ((q - 1 + 1 - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
              rw [show q - 1 + 1 - 1 = q - 1 by omega, Nat.cast_sub (by omega : 1 ≤ q),
                Nat.cast_one]
            rw [hcard]
          _ ≤ ∑ d ∈ Icc 1 (q - 1), g (s + d) := sum_le_sum fun d _ => hglobal_min (s + d)
      rcases hstep_rec s with hlt | hle
      · rw [hs] at hlt; linarith
      · rw [hs] at hle
        have h1mem : 1 ∈ Icc 1 (q - 1) := mem_Icc.mpr ⟨le_rfl, by omega⟩
        have hdiff_sum : ∑ d ∈ Icc 1 (q - 1), ((g (s + d) - g t₀) + hv (s + d)) ≤ 0 := by
          have hrew : ∑ d ∈ Icc 1 (q - 1), ((g (s + d) - g t₀) + hv (s + d)) =
              (∑ d ∈ Icc 1 (q - 1), (g (s + d) + hv (s + d))) - ((q : ℝ) - 1) * g t₀ := by
            have hconst : ∑ _d ∈ Icc 1 (q - 1), g t₀ = ((q : ℝ) - 1) * g t₀ := by
              rw [sum_const, Nat.card_Icc, nsmul_eq_mul]
              have hcard : ((q - 1 + 1 - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
                rw [show q - 1 + 1 - 1 = q - 1 by omega, Nat.cast_sub (by omega : 1 ≤ q),
                  Nat.cast_one]
              rw [hcard]
            rw [← hconst, ← sum_sub_distrib]
            refine sum_congr rfl fun d _ => by ring
          linarith
        have hterm_nn (d : ℕ) (_ : d ∈ Icc 1 (q - 1)) : 0 ≤ (g (s + d) - g t₀) + hv (s + d) :=
          add_nonneg (sub_nonneg.mpr (hglobal_min (s + d))) (hhv_nn (s + d))
        have h1_le : (g (s + 1) - g t₀) + hv (s + 1) ≤ 0 :=
          (single_le_sum hterm_nn h1mem).trans hdiff_sum
        have hg1 := hglobal_min (s + 1)
        have hhv1 := hhv_nn (s + 1)
        exact ⟨by linarith, by linarith⟩
    have hall_min : ∀ k : ℕ, g (t₀ + 1 + k) = g t₀ ∧ hv (t₀ + 1 + k) = 0 := by
      intro k
      induction k with
      | zero => exact hmin_prop t₀ rfl
      | succ k ih =>
        have h1 := hmin_prop (t₀ + 1 + k) ih.1
        simpa [Nat.add_assoc] using h1
    let s₁ := t₀ + 1 + a
    let P := b₀ - a
    have hsum_P : (P : ℝ) * g t₀ = 0 := by
      have h1 : ∑ k ∈ range P, g (s₁ + k) = (P : ℝ) * g t₀ := by
        have hc : ∀ k ∈ range P, g (s₁ + k) = g t₀ := fun k _ => by
          dsimp only [s₁]; rw [Nat.add_assoc]; exact (hall_min (a + k)).1
        rw [sum_congr rfl hc, sum_const, card_range, nsmul_eq_mul]
      have h2 : ∑ k ∈ range P, g (s₁ + k) = z (s₁ + P) - z s₁ := by
        have hc : ∀ k ∈ range P, g (s₁ + k) = z (s₁ + (k + 1)) - z (s₁ + k) := fun k _ => by
          have hhv0 : hv (s₁ + k) = 0 := by
            dsimp only [s₁]; rw [Nat.add_assoc]; exact (hall_min (a + k)).2
          dsimp only [g]
          rw [hhv0, sub_zero, Nat.add_assoc]
        rw [sum_congr rfl hc]
        simpa [Nat.add_zero] using sum_range_sub (fun k => z (s₁ + k)) P
      have hper : z (s₁ + P) = z s₁ := by
        dsimp only [z, P]
        rw [hZ_shift s₁ (by dsimp [s₁]; omega)]
      linarith
    have hP_pos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast (by dsimp [P]; omega : 0 < P)
    have hgt0_eq : g t₀ = 0 := by nlinarith
    have hg0 : 0 ≤ g 0 := hgt0_eq ▸ hglobal_min 0
    simpa [g, z, hv, Zt] using hg0
  refine ⟨⟨m, hm_pos, hmass⟩, hfwd_v, hfwd_ne, fun c Z hZ => ?_, hslack⟩
  rcases Z.eq_empty_or_nonempty with rfl | hZne
  · simp [fwdL]
  · have h1 := hslack c Z hZ hZne
    have hnn : 0 ≤ ∑ v ∈ layerSetL layer c \ (Z ∪ intExitsL A layer Z), w v :=
      sum_nonneg fun v _ => (hw v).le
    linarith

/-- **`q = 2` Unconditional Arbitrary-Height Layered Forward Mass:**
Specialization of `arbitrary_height_layered_forward_mass` to `q = 2` (`3 ≤ l`, arbitrary finite
internal DAG height `h ≥ 1`, zero forward-arc assumption). -/
theorem q2_arbitrary_height_unconditional [DecidableEq V] {l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (h : CyclicLayeredDAG 2 l A layer)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) (weak : Weak 2 A w) :
    (∃ m : ℝ, 0 < m ∧ ∀ c : ZMod l, ∑ v ∈ layerSetL layer c, w v = m) ∧
    (∀ v : V, (fwdL A layer {v}).Nonempty) ∧
    (∀ c : ZMod l, ∀ Z ⊆ layerSetL layer c, Z.Nonempty → (fwdL A layer Z).Nonempty) ∧
    (∀ c : ZMod l, ∀ Z ⊆ layerSetL layer c, ∑ v ∈ Z, w v ≤ ∑ v ∈ fwdL A layer Z, w v) ∧
    (∀ c : ZMod l, ∀ Z ⊆ layerSetL layer c, Z.Nonempty →
      ∑ v ∈ layerSetL layer c \ (Z ∪ intExitsL A layer Z), w v ≤
        ∑ v ∈ fwdL A layer Z, w v - ∑ v ∈ Z, w v) :=
  arbitrary_height_layered_forward_mass h hw weak

/-- **Arbitrary-Height Internal-Closure Reduction Lemma (Neon #7 Theorem 3.2, All `q ≥ 2`,
All `l ≥ q + 1`, Any Height `h ≥ 1`):**
For any `CyclicLayeredDAG q l A layer`, positive `Weak q A w`, vertex `j ∈ layerSetL layer c`,
and `K = K₀ ∪ K₁` with `relSet A j ∩ layerSetL layer c ⊆ K₀ ⊆ internalClosureL A layer j`
and `fwdL A layer {j} ⊆ K₁ ⊆ layerSetL layer (c + 1)`, setting `T_j = internalClosureL A layer j`
and `K̃ = T_j ∪ K₁`:
1. Every shell `d ∈ Icc 1 (q - 1)` satisfies
   `w(K̃ A^d \ K̃) ≤ w(K A^d \ K)`;
2. Consequently `p_w q A w K̃ ≤ p_w q A w K`. -/
theorem arbitrary_height_internal_closure_reduction [DecidableEq V] {q l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (h : CyclicLayeredDAG q l A layer)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) (weak : Weak q A w)
    {c : ZMod l} {j : V} (hj : j ∈ layerSetL layer c)
    {K₀ K₁ : Finset V}
    (hK0_lo : relSet A j ∩ layerSetL layer c ⊆ K₀)
    (hK0_hi : K₀ ⊆ internalClosureL A layer j)
    (_hK1_lo : fwdL A layer {j} ⊆ K₁)
    (hK1_hi : K₁ ⊆ layerSetL layer (c + 1)) :
    let Tj := internalClosureL A layer j
    let K := K₀ ∪ K₁
    let Ktilde := Tj ∪ K₁
    (∀ d ∈ Icc 1 (q - 1),
      ∑ v ∈ relImage (RelPow A d) Ktilde \ Ktilde, w v ≤
        ∑ v ∈ relImage (RelPow A d) K \ K, w v) ∧
    p_w q A w Ktilde ≤ p_w q A w K := by
  have : NeZero l := ⟨by have := h.hq; have := h.hl; omega⟩
  have hq2 := h.hq
  have hlq := h.hl
  have hlj : layer j = c := mem_layerSetL.mp hj
  intro Tj K Ktilde
  obtain ⟨⟨m, _, hmass⟩, _, _, hfwd_ge, hfwd_slack⟩ :=
    arbitrary_height_layered_forward_mass h hw weak
  -- Basic layer-advance helpers for `RelPow A d`.
  have hpow_adv : ∀ d : ℕ, ∀ u v : V, RelPow A d u v →
      ∃ a ≤ d, layer v = layer u + (a : ZMod l) := by
    intro d
    induction d with
    | zero =>
      intro u v h0; change u = v at h0; subst h0
      exact ⟨0, le_rfl, by simp⟩
    | succ d ih =>
      rintro u v ⟨x, hux, hxv⟩
      obtain ⟨a, had, hlx⟩ := ih u x hux
      rcases h.edge_layer x v hxv with hsame | hnext
      · exact ⟨a, by omega, hsame.trans hlx⟩
      · exact ⟨a + 1, by omega, by rw [hnext, hlx, Nat.cast_succ, add_assoc]⟩
  have hpow_exact_fwd : ∀ d : ℕ, d < l → ∀ u v : V,
      RelPow A d u v → layer v = layer u + (d : ZMod l) → v ∈ (fwdL A layer)^[d] {u} := by
    intro d
    induction d with
    | zero =>
      intro _ u v h0 _; change u = v at h0; subst h0; simp
    | succ d ih =>
      rintro hdl u v ⟨x, hux, hxv⟩ hlv
      obtain ⟨a, had, hlx⟩ := hpow_adv d u x hux
      rcases h.edge_layer x v hxv with hsame | hnext
      · exfalso
        have heq : layer u + (a : ZMod l) = layer u + ((d + 1 : ℕ) : ZMod l) := by
          rw [← hlx, ← hsame, hlv]
        have := zmod_natCast_inj (by omega : a < l) hdl (add_left_cancel heq)
        omega
      · have ha : a = d := by
          have heq : layer u + ((a + 1 : ℕ) : ZMod l) = layer u + ((d + 1 : ℕ) : ZMod l) := by
            rw [Nat.cast_succ, ← add_assoc, ← hlx, ← hnext, hlv]
          have := zmod_natCast_inj (by omega : a + 1 < l) hdl (add_left_cancel heq)
          omega
        subst ha
        rw [iterate_succ_apply']
        exact mem_fwdL.mpr ⟨x, ih (by omega) u x hux hlx, hxv, hnext⟩
  -- `Tj` properties: lies in layer `c`, internally forward-closed, contains a sink of layer `c`.
  have hTj_sub : Tj ⊆ layerSetL layer c := by
    have hpath : ∀ u : V, Relation.ReflTransGen (fun x y => A x y ∧ layer y = layer x) j u →
        layer u = layer j := by
      intro u hp
      induction hp with
      | refl => rfl
      | @tail x y _ hxy ih => exact hxy.2.trans ih
    intro u hu
    rw [mem_layerSetL, ← hlj]
    exact hpath u (mem_internalClosureL.mp hu)
  have hTj_closed : ∀ u ∈ Tj, ∀ v, A u v → layer v = c → v ∈ Tj := by
    intro u hu v huv hlv
    have hlu : layer u = c := mem_layerSetL.mp (hTj_sub hu)
    exact mem_internalClosureL.mpr ((mem_internalClosureL.mp hu).tail ⟨huv, hlv.trans hlu.symm⟩)
  have hj_Tj : j ∈ Tj := mem_internalClosureL.mpr Relation.ReflTransGen.refl
  have hj_K0 : j ∈ K₀ := hK0_lo (mem_inter.mpr ⟨mem_relSet.mpr (h.refl j), hj⟩)
  have hK0_sub : K₀ ⊆ layerSetL layer c := hK0_hi.trans hTj_sub
  have hTj_sink : ∃ s ∈ Tj, isInternalSinkL A layer s := by
    obtain ⟨s, hsTj, hmax⟩ := h.exists_maximal_in_layer hTj_sub ⟨j, hj_Tj⟩
    refine ⟨s, hsTj, fun v hlv hsv => ?_⟩
    have hlc : layer v = c := hlv.trans (mem_layerSetL.mp (hTj_sub hsTj))
    exact hmax v (hTj_closed s hsTj v hsv hlc) hsv
  obtain ⟨s₀, hs₀Tj, hs₀_sink⟩ := hTj_sink
  have hls₀ : layer s₀ = c := mem_layerSetL.mp (hTj_sub hs₀Tj)
  -- Iterated forward mass monotonicity for any `t ≥ 1`.
  have hfwd_iter_ge : ∀ t : ℕ, ∀ c' : ZMod l, ∀ Z ⊆ layerSetL layer c',
      ∑ v ∈ Z, w v ≤ ∑ v ∈ (fwdL A layer)^[t] Z, w v := by
    intro t
    induction t with
    | zero => intro _ _ _; exact le_rfl
    | succ t ih =>
      intro c' Z hZ
      rw [iterate_succ_apply']
      exact (ih c' Z hZ).trans (hfwd_ge _ _ (fwdL_iter_subset hZ t))
  -- Internal shells `Vs s = relImage (RelPow A s) K₀ ∩ layerSetL layer c`.
  let Vs (s : ℕ) : Finset V := relImage (RelPow A s) K₀ ∩ layerSetL layer c
  have hVs_sub (s : ℕ) : Vs s ⊆ layerSetL layer c := inter_subset_right
  have hVs_zero : Vs 0 = K₀ := by
    dsimp only [Vs]; rw [relImage_zero]; exact inter_eq_left.mpr hK0_sub
  have hVs_mono : ∀ a b, a ≤ b → Vs a ⊆ Vs b := fun a b hab v hv => by
    obtain ⟨hvImg, hvC⟩ := mem_inter.mp hv
    obtain ⟨u, hu, huv⟩ := image_mem_iff.mp hvImg
    exact mem_inter.mpr ⟨image_mem_iff.mpr ⟨u, hu, relPow_mono h.refl hab huv⟩, hvC⟩
  have hVs_ne (s : ℕ) : (Vs s).Nonempty := ⟨j, hVs_mono 0 s (Nat.zero_le s) (hVs_zero.symm ▸ hj_K0)⟩
  have hVs_step (s : ℕ) (hsl : s + 1 < l) :
      Vs (s + 1) = Vs s ∪ intExitsL A layer (Vs s) := by
    ext v
    simp only [Vs, mem_inter, mem_union, mem_intExitsL, image_mem_iff, mem_layerSetL]
    constructor
    · rintro ⟨⟨u, huK0, ⟨x, hux, hxv⟩⟩, hlv⟩
      have hlu : layer u = c := mem_layerSetL.mp (hK0_sub huK0)
      obtain ⟨a, has, hlx⟩ := hpow_adv s u x hux
      rcases h.edge_layer x v hxv with hsame | hnext
      · have ha0 : a = 0 := by
          have heq : c + (a : ZMod l) = c + ((0 : ℕ) : ZMod l) := by
            simpa [hlu, ← hsame, hlv] using hlx.symm
          exact zmod_natCast_inj (by omega) (by omega) (add_left_cancel heq)
        subst ha0
        have hlxc : layer x = c := by simpa [hlu] using hlx
        by_cases hvVs : (∃ y ∈ K₀, RelPow A s y v) ∧ layer v = c
        · exact Or.inl hvVs
        · exact Or.inr ⟨hvVs, x, ⟨⟨u, huK0, hux⟩, hlxc⟩, hxv, hlv.trans hlxc.symm⟩
      · exfalso
        have heq : c + ((a + 1 : ℕ) : ZMod l) = c := by
          calc c + ((a + 1 : ℕ) : ZMod l) = layer u + (a : ZMod l) + 1 := by
                rw [← hlu, Nat.cast_succ, add_assoc]
            _ = layer x + 1 := by rw [← hlx]
            _ = layer v := hnext.symm
            _ = c := hlv
        exact zmod_add_nat_ne_self (l := l) (c := c) (a := a + 1) (by omega) (by omega) heq
    · rintro (⟨⟨u, huK0, hux⟩, hlv⟩ | ⟨_, x, ⟨⟨u, huK0, hux⟩, hlx⟩, hxv, hlvx⟩)
      · exact ⟨⟨u, huK0, relPow_mono_step h.refl hux⟩, hlv⟩
      · exact ⟨⟨u, huK0, ⟨x, hux, hxv⟩⟩, hlvx.trans hlx⟩
  -- Layer decomposition helper.
  have hlayer_sum (X : Finset V) :
      ∑ u ∈ X, w u = ∑ r ∈ range l, ∑ u ∈ X ∩ layerSetL layer (c + (r : ZMod l)), w u := by
    have hpart : X = (range l).biUnion fun r => X ∩ layerSetL layer (c + (r : ZMod l)) := by
      ext u
      simp only [mem_biUnion, mem_range, mem_inter, mem_layerSetL]
      constructor
      · intro hu
        refine ⟨(layer u - c).val, ZMod.val_lt _, hu, ?_⟩
        rw [ZMod.natCast_zmod_val]; abel
      · rintro ⟨_, _, hu, _⟩; exact hu
    have hpw : ((range l : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun r => X ∩ layerSetL layer (c + (r : ZMod l))) := by
      intro a ha b hb hab
      rw [mem_coe, mem_range] at ha hb
      exact (layerSetL_disjoint (zmod_add_nat_ne ha hb hab)).mono
        inter_subset_right inter_subset_right
    conv_lhs => rw [hpart]
    rw [sum_biUnion hpw]
  -- Core shell-by-shell inequality for `d ∈ Icc 1 (q - 1)`.
  have hshell (d : ℕ) (hd : d ∈ Icc 1 (q - 1)) :
      ∑ v ∈ relImage (RelPow A d) Ktilde \ Ktilde, w v ≤
        ∑ v ∈ relImage (RelPow A d) K \ K, w v := by
    obtain ⟨hd1, hdq⟩ := mem_Icc.mp hd
    -- Compute each layer slice of `relImage (RelPow A d) Ktilde \ Ktilde` and lower-bound `K`.
    let gK (r : ℕ) : ℝ :=
      ∑ v ∈ (relImage (RelPow A d) K \ K) ∩ layerSetL layer (c + (r : ZMod l)), w v
    let gT (r : ℕ) : ℝ :=
      ∑ v ∈ (relImage (RelPow A d) Ktilde \ Ktilde) ∩ layerSetL layer (c + (r : ZMod l)), w v
    -- Layer 0 (`r = 0`): `gT 0 = 0`, `gK 0 = w(Vs d) - w(Vs 0)`.
    have hgT0 : gT 0 = 0 := by
      have hempty : (relImage (RelPow A d) Ktilde \ Ktilde) ∩
          layerSetL layer (c + ((0 : ℕ) : ZMod l)) = ∅ := by
        ext v
        simp only [mem_inter, mem_sdiff, image_mem_iff, mem_layerSetL, Nat.cast_zero, add_zero,
          notMem_empty, iff_false, not_and]
        rintro ⟨⟨u, huKt, huv⟩, hvnKt⟩ hlv
        exfalso
        rcases mem_union.mp huKt with huTj | huK1
        · have hstep_in : ∀ s : ℕ, s < l → ∀ x y : V,
              x ∈ Tj → RelPow A s x y → layer y = c → y ∈ Tj := by
            intro s
            induction s with
            | zero => intro _ x y hx h0 _; change x = y at h0; exact h0 ▸ hx
            | succ s ih =>
              rintro hsl x y hx ⟨z, hxz, hzy⟩ hly
              obtain ⟨a, has, hlz⟩ := hpow_adv s x z hxz
              have hlx : layer x = c := mem_layerSetL.mp (hTj_sub hx)
              rcases h.edge_layer z y hzy with hsame | hnext
              · have ha0 : a = 0 := by
                  have heq : c + (a : ZMod l) = c + ((0 : ℕ) : ZMod l) := by
                    simpa [hlx, ← hsame, hly] using hlz.symm
                  exact zmod_natCast_inj (by omega) (by omega) (add_left_cancel heq)
                subst ha0
                have hlzc : layer z = c := by simpa [hlx] using hlz
                exact hTj_closed z (ih (by omega) x z hx hxz hlzc) y hzy hly
              · exfalso
                have heq : c + ((a + 1 : ℕ) : ZMod l) = c := by
                  calc c + ((a + 1 : ℕ) : ZMod l) = layer x + (a : ZMod l) + 1 := by
                        rw [← hlx, Nat.cast_succ, add_assoc]
                    _ = layer z + 1 := by rw [← hlz]
                    _ = layer y := hnext.symm
                    _ = c := hly
                exact zmod_add_nat_ne_self (l := l) (c := c) (a := a + 1) (by omega) (by omega) heq
          exact hvnKt (mem_union_left _ (hstep_in d (by omega) u v huTj huv hlv))
        · obtain ⟨a, had, hlv'⟩ := hpow_adv d u v huv
          have hlu : layer u = c + 1 := mem_layerSetL.mp (hK1_hi huK1)
          have heq : c + ((1 + a : ℕ) : ZMod l) = c := by
            rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← hlu, ← hlv', hlv]
          exact zmod_add_nat_ne_self (l := l) (c := c) (a := 1 + a) (by omega) (by omega) heq
      dsimp only [gT]; rw [hempty, sum_empty]
    have hgK0 : gK 0 = (∑ v ∈ Vs d, w v) - ∑ v ∈ Vs 0, w v := by
      have hset : (relImage (RelPow A d) K \ K) ∩
          layerSetL layer (c + ((0 : ℕ) : ZMod l)) = Vs d \ Vs 0 := by
        ext v
        simp only [mem_inter, mem_sdiff, image_mem_iff, mem_layerSetL, Nat.cast_zero, add_zero,
          Vs, hVs_zero]
        constructor
        · rintro ⟨⟨⟨u, huK, huv⟩, hvnK⟩, hlv⟩
          refine ⟨⟨?_, hlv⟩, fun hvK0 => hvnK (mem_union_left _ hvK0)⟩
          rcases mem_union.mp huK with huK0 | huK1
          · exact ⟨u, huK0, huv⟩
          · exfalso
            obtain ⟨a, had, hlv'⟩ := hpow_adv d u v huv
            have hlu : layer u = c + 1 := mem_layerSetL.mp (hK1_hi huK1)
            have heq : c + ((1 + a : ℕ) : ZMod l) = c := by
              rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← hlu, ← hlv', hlv]
            exact zmod_add_nat_ne_self (l := l) (c := c) (a := 1 + a) (by omega) (by omega) heq
        · rintro ⟨⟨⟨u, huK0, huv⟩, hlv⟩, hvnK0⟩
          refine ⟨⟨⟨u, mem_union_left _ huK0, huv⟩, fun hvK => ?_⟩, hlv⟩
          rcases mem_union.mp hvK with hv0 | hv1
          · exact hvnK0 hv0
          · have h1 := mem_layerSetL.mp (hK1_hi hv1)
            exact zmod_add_nat_ne_self (l := l) (c := c) (a := 1) (by omega) (by omega)
              (by simpa [hlv] using h1.symm)
      dsimp only [gK]
      rw [hset, sum_sdiff_eq_sub (hVs_mono 0 d (Nat.zero_le d))]
    -- Layers `r ∈ Icc 1 d`: `gT r ≤ gK r + (w(Vs (d - r + 1)) - w(Vs (d - r)))`.
    have hg_mid (r : ℕ) (hr_mem : r ∈ Icc 1 d) :
        gT r ≤ gK r + ((∑ v ∈ Vs (d - r + 1), w v) - ∑ v ∈ Vs (d - r), w v) := by
      obtain ⟨hr1, hrd⟩ := mem_Icc.mp hr_mem
      have hfwd_sub_K : (fwdL A layer)^[r] (Vs (d - r)) ⊆
          relImage (RelPow A d) K ∩ layerSetL layer (c + (r : ZMod l)) := by
        intro v hv
        refine mem_inter.mpr ⟨?_, fwdL_iter_subset (hVs_sub (d - r)) r hv⟩
        obtain ⟨x, hxV, hxv⟩ := fwdL_iter_relPow r v hv
        obtain ⟨u, huK0, hux⟩ := image_mem_iff.mp (mem_inter.mp hxV).1
        have hsum : d - r + r = d := by omega
        exact image_mem_iff.mpr ⟨u, mem_union_left _ huK0, hsum ▸ relPow_trans hux hxv⟩
      have hfwd_lb : m - ((∑ v ∈ Vs (d - r + 1), w v) - ∑ v ∈ Vs (d - r), w v) ≤
          ∑ v ∈ (fwdL A layer)^[r] (Vs (d - r)), w v := by
        have h1 : ∑ v ∈ fwdL A layer (Vs (d - r)), w v ≤
            ∑ v ∈ (fwdL A layer)^[r] (Vs (d - r)), w v := by
          have hiter : (fwdL A layer)^[r] (Vs (d - r)) =
              (fwdL A layer)^[r - 1] (fwdL A layer (Vs (d - r))) := by
            rw [← iterate_succ_apply (fwdL A layer) (r - 1) (Vs (d - r)),
              show (r - 1).succ = r by omega]
          rw [hiter]
          exact hfwd_iter_ge (r - 1) (c + 1) _ (fwdL_subset_next (hVs_sub (d - r)))
        have hsl := hfwd_slack c (Vs (d - r)) (hVs_sub (d - r)) (hVs_ne (d - r))
        rw [← hVs_step (d - r) (by omega), sum_sdiff_eq_sub (hVs_sub (d - r + 1)), hmass c] at hsl
        linarith
      have hK_layer_ge : m - ((∑ v ∈ Vs (d - r + 1), w v) - ∑ v ∈ Vs (d - r), w v) ≤
          ∑ v ∈ relImage (RelPow A d) K ∩ layerSetL layer (c + (r : ZMod l)), w v :=
        hfwd_lb.trans (sum_le_sum_of_subset_of_nonneg hfwd_sub_K fun v _ _ => (hw v).le)
      by_cases hr1' : r = 1
      · subst hr1'
        have hT_sub : (relImage (RelPow A d) Ktilde \ Ktilde) ∩
            layerSetL layer (c + ((1 : ℕ) : ZMod l)) ⊆ layerSetL layer (c + 1) \ K₁ := by
          intro v hv
          obtain ⟨hvDiff, hv1⟩ := mem_inter.mp hv
          obtain ⟨_, hvnKt⟩ := mem_sdiff.mp hvDiff
          exact mem_sdiff.mpr ⟨by simpa using hv1, fun hvK1 => hvnKt (mem_union_right _ hvK1)⟩
        have hK_slice : (relImage (RelPow A d) K \ K) ∩
            layerSetL layer (c + ((1 : ℕ) : ZMod l)) =
            (relImage (RelPow A d) K ∩ layerSetL layer (c + ((1 : ℕ) : ZMod l))) \ K₁ := by
          ext v
          simp only [mem_inter, mem_sdiff, mem_layerSetL, Nat.cast_one]
          constructor
          · rintro ⟨⟨hvImg, hvnK⟩, hv1⟩
            exact ⟨⟨hvImg, hv1⟩, fun hvK1 => hvnK (mem_union_right _ hvK1)⟩
          · rintro ⟨⟨hvImg, hv1⟩, hvnK1⟩
            refine ⟨⟨hvImg, fun hvK => ?_⟩, hv1⟩
            rcases mem_union.mp hvK with hv0 | hvK1
            · exact zmod_add_nat_ne_self (l := l) (c := c) (a := 1) (by omega) (by omega)
                (by simpa [mem_layerSetL.mp (hK0_sub hv0)] using hv1.symm)
            · exact hvnK1 hvK1
        have hK1_sub : K₁ ⊆ relImage (RelPow A d) K ∩ layerSetL layer (c + ((1 : ℕ) : ZMod l)) :=
          subset_inter (subset_union_right.trans (subset_relImage_of_refl (relPow_refl h.refl d) K))
            (by simpa using hK1_hi)
        have hgT_le : gT 1 ≤ m - ∑ v ∈ K₁, w v := by
          have hle := sum_le_sum_of_subset_of_nonneg hT_sub fun v _ _ => (hw v).le
          rw [sum_sdiff_eq_sub hK1_hi, hmass (c + 1)] at hle
          exact hle
        have hgK_eq : gK 1 = (∑ v ∈ relImage (RelPow A d) K ∩
            layerSetL layer (c + ((1 : ℕ) : ZMod l)), w v) - ∑ v ∈ K₁, w v := by
          dsimp only [gK]; rw [hK_slice, sum_sdiff_eq_sub hK1_sub]
        linarith
      · have hK_disj : ∀ v ∈ layerSetL layer (c + (r : ZMod l)), v ∉ K := by
          intro v hvr hvK
          have hlv := mem_layerSetL.mp hvr
          rcases mem_union.mp hvK with hv0 | hv1
          · exact zmod_add_nat_ne_self (l := l) (c := c) (a := r) (by omega) (by omega)
              (hlv.symm.trans (mem_layerSetL.mp (hK0_sub hv0)))
          · exact zmod_add_nat_ne (l := l) (c := c) (a := r) (b := 1) (by omega) (by omega)
              (by omega) (by simpa using hlv.symm.trans (mem_layerSetL.mp (hK1_hi hv1)))
        have hK_eq : (relImage (RelPow A d) K \ K) ∩ layerSetL layer (c + (r : ZMod l)) =
            relImage (RelPow A d) K ∩ layerSetL layer (c + (r : ZMod l)) := by
          ext v; simp only [mem_inter, mem_sdiff]
          exact ⟨fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨h1, hK_disj v h2⟩, h2⟩⟩
        have hgT_le : gT r ≤ m := by
          have hle := sum_le_sum_of_subset_of_nonneg (inter_subset_right :
            (relImage (RelPow A d) Ktilde \ Ktilde) ∩ layerSetL layer (c + (r : ZMod l)) ⊆
              layerSetL layer (c + (r : ZMod l))) fun v _ _ => (hw v).le
          rwa [hmass] at hle
        have hgK_eq : gK r = ∑ v ∈ relImage (RelPow A d) K ∩
            layerSetL layer (c + (r : ZMod l)), w v := by
          dsimp only [gK]; rw [hK_eq]
        linarith
    -- Layer `r = d + 1`: `gT (d + 1) = gK (d + 1)`.
    have hg_top : gT (d + 1) = gK (d + 1) := by
      have hslice_eq : (relImage (RelPow A d) Ktilde \ Ktilde) ∩
            layerSetL layer (c + ((d + 1 : ℕ) : ZMod l)) =
          (relImage (RelPow A d) K \ K) ∩
            layerSetL layer (c + ((d + 1 : ℕ) : ZMod l)) := by
        have hnot_in (S₀ : Finset V) (hS₀ : S₀ ⊆ layerSetL layer c) (v : V)
            (hv : layer v = c + ((d + 1 : ℕ) : ZMod l)) : v ∉ S₀ ∪ K₁ := by
          intro hU
          rcases mem_union.mp hU with h0 | h1
          · exact zmod_add_nat_ne_self (l := l) (c := c) (a := d + 1) (by omega) (by omega)
              (hv.symm.trans (mem_layerSetL.mp (hS₀ h0)))
          · exact zmod_add_nat_ne (l := l) (c := c) (a := d + 1) (b := 1) (by omega) (by omega)
              (by omega) (by simpa using hv.symm.trans (mem_layerSetL.mp (hK1_hi h1)))
        have hreach_only_K1 (S₀ : Finset V) (hS₀ : S₀ ⊆ layerSetL layer c) (v : V)
            (hv : layer v = c + ((d + 1 : ℕ) : ZMod l)) :
            v ∈ relImage (RelPow A d) (S₀ ∪ K₁) ↔ v ∈ relImage (RelPow A d) K₁ := by
          constructor
          · intro hmem
            obtain ⟨u, huU, huv⟩ := image_mem_iff.mp hmem
            rcases mem_union.mp huU with hu0 | hu1
            · exfalso
              obtain ⟨a, had, hlv'⟩ := hpow_adv d u v huv
              have hlu : layer u = c := mem_layerSetL.mp (hS₀ hu0)
              have heq : c + (a : ZMod l) = c + ((d + 1 : ℕ) : ZMod l) := by
                calc c + (a : ZMod l) = layer u + (a : ZMod l) := by rw [hlu]
                  _ = layer v := hlv'.symm
                  _ = c + ((d + 1 : ℕ) : ZMod l) := hv
              exact (by omega : a ≠ d + 1)
                (zmod_natCast_inj (by omega) (by omega) (add_left_cancel heq))
            · exact image_mem_iff.mpr ⟨u, hu1, huv⟩
          · exact fun hmem => relImage_subset_mono subset_union_right hmem
        ext v
        simp only [mem_inter, mem_sdiff, mem_layerSetL]
        constructor
        · rintro ⟨⟨hvImg, _⟩, hlv⟩
          exact ⟨⟨(hreach_only_K1 K₀ hK0_sub v hlv).mpr
            ((hreach_only_K1 Tj hTj_sub v hlv).mp hvImg), hnot_in K₀ hK0_sub v hlv⟩, hlv⟩
        · rintro ⟨⟨hvImg, _⟩, hlv⟩
          exact ⟨⟨(hreach_only_K1 Tj hTj_sub v hlv).mpr
            ((hreach_only_K1 K₀ hK0_sub v hlv).mp hvImg), hnot_in Tj hTj_sub v hlv⟩, hlv⟩
      dsimp only [gT, gK]; rw [hslice_eq]
    -- Layers `r ∈ Icc (d + 2) (l - 1)`: `gT r = 0 ≤ gK r`.
    have hg_hi (r : ℕ) (hr_mem : r ∈ Icc (d + 2) (l - 1)) : gT r ≤ gK r := by
      obtain ⟨hr_lo, hr_hi⟩ := mem_Icc.mp hr_mem
      have hempty : (relImage (RelPow A d) Ktilde \ Ktilde) ∩
          layerSetL layer (c + (r : ZMod l)) = ∅ := by
        ext v
        simp only [mem_inter, mem_sdiff, image_mem_iff, mem_layerSetL, notMem_empty, iff_false,
          not_and]
        rintro ⟨⟨u, huKt, huv⟩, _⟩ hlv
        obtain ⟨a, had, hlv'⟩ := hpow_adv d u v huv
        rcases mem_union.mp huKt with hu0 | hu1
        · have hlu : layer u = c := mem_layerSetL.mp (hTj_sub hu0)
          have heq : c + (a : ZMod l) = c + (r : ZMod l) := by
            calc c + (a : ZMod l) = layer u + (a : ZMod l) := by rw [hlu]
              _ = layer v := hlv'.symm
              _ = c + (r : ZMod l) := hlv
          exact (by omega : a ≠ r) (zmod_natCast_inj (by omega) (by omega) (add_left_cancel heq))
        · have hlu : layer u = c + 1 := mem_layerSetL.mp (hK1_hi hu1)
          have heq : c + ((1 + a : ℕ) : ZMod l) = c + (r : ZMod l) := by
            rw [Nat.cast_add, Nat.cast_one, ← add_assoc, ← hlu, ← hlv', hlv]
          exact (by omega : 1 + a ≠ r)
            (zmod_natCast_inj (by omega) (by omega) (add_left_cancel heq))
      dsimp only [gT, gK]
      rw [hempty, sum_empty]
      exact sum_nonneg fun v _ => (hw v).le
    -- Assemble all layers `r ∈ range l`.
    rw [hlayer_sum (relImage (RelPow A d) Ktilde \ Ktilde),
      hlayer_sum (relImage (RelPow A d) K \ K)]
    change ∑ r ∈ range l, gT r ≤ ∑ r ∈ range l, gK r
    have hsplit : range l = insert 0 (insert (d + 1) (Icc 1 d ∪ Icc (d + 2) (l - 1))) := by
      ext r; simp only [mem_range, mem_insert, mem_union, mem_Icc]; omega
    have hnot0 : 0 ∉ insert (d + 1) (Icc 1 d ∪ Icc (d + 2) (l - 1)) := by
      simp only [mem_insert, mem_union, mem_Icc]; omega
    have hnotd1 : d + 1 ∉ Icc 1 d ∪ Icc (d + 2) (l - 1) := by
      simp only [mem_union, mem_Icc]; omega
    have hdisj_mh : Disjoint (Icc 1 d) (Icc (d + 2) (l - 1)) :=
      disjoint_left.mpr fun r h1 h2 => by rw [mem_Icc] at h1 h2; omega
    rw [hsplit, sum_insert hnot0, sum_insert hnotd1, sum_union hdisj_mh,
      sum_insert hnot0, sum_insert hnotd1, sum_union hdisj_mh]
    have hsum_mid : ∑ r ∈ Icc 1 d, gT r ≤
        (∑ r ∈ Icc 1 d, gK r) +
          ∑ r ∈ Icc 1 d, ((∑ v ∈ Vs (d - r + 1), w v) - ∑ v ∈ Vs (d - r), w v) := by
      rw [← sum_add_distrib]
      exact sum_le_sum hg_mid
    have htel_Vs : ∑ r ∈ Icc 1 d, ((∑ v ∈ Vs (d - r + 1), w v) - ∑ v ∈ Vs (d - r), w v) =
        (∑ v ∈ Vs d, w v) - ∑ v ∈ Vs 0, w v := by
      have hrev : ∑ r ∈ Icc 1 d, ((∑ v ∈ Vs (d - r + 1), w v) - ∑ v ∈ Vs (d - r), w v) =
          ∑ s ∈ range d, ((∑ v ∈ Vs (s + 1), w v) - ∑ v ∈ Vs s, w v) := by
        refine sum_bij (fun r _ => d - r) (fun r hr => ?_) (fun a ha b hb he => ?_)
          (fun s hs => ?_) (fun _ _ => rfl)
        · rw [mem_Icc] at hr; rw [mem_range]; omega
        · rw [mem_Icc] at ha hb; omega
        · rw [mem_range] at hs
          exact ⟨d - s, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      rw [hrev]
      exact sum_range_sub (fun s => ∑ v ∈ Vs s, w v) d
    have hsum_hi : ∑ r ∈ Icc (d + 2) (l - 1), gT r ≤ ∑ r ∈ Icc (d + 2) (l - 1), gK r :=
      sum_le_sum hg_hi
    linarith
  refine ⟨hshell, ?_⟩
  unfold p_w
  have hrange : range q = insert 0 (Icc 1 (q - 1)) := by
    ext d; simp only [mem_range, mem_insert, mem_Icc]; omega
  rw [hrange, sum_insert (by simp only [mem_Icc]; omega),
    sum_insert (by simp only [mem_Icc]; omega),
    relImage_zero, relImage_zero, sub_self, sub_self, zero_add, zero_add]
  refine sum_le_sum fun d hd => ?_
  rw [← sum_sdiff_eq_sub (subset_relImage_of_refl (relPow_refl h.refl d) Ktilde),
    ← sum_sdiff_eq_sub (subset_relImage_of_refl (relPow_refl h.refl d) K)]
  exact hshell d hd

omit [Fintype V] in
private lemma CyclicLayeredHeight2.exists_sink_child {q l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (h : CyclicLayeredHeight2 q l A layer) (u : V) :
    ∃ s, A u s ∧ layer s = layer u ∧ isInternalSinkL A layer s := by
  by_cases hs : isInternalSinkL A layer u
  · exact ⟨u, h.refl u, rfl, hs⟩
  · unfold isInternalSinkL at hs
    push Not at hs
    obtain ⟨s, hls, hus, hne⟩ := hs
    refine ⟨s, hus, hls, fun x hlx hsx => ?_⟩
    by_contra hxs
    exact h.internal_height_two u s x hls (hlx.trans hls) ⟨hus, hne.symm⟩ ⟨hsx, Ne.symm hxs⟩

omit [Fintype V] in
private lemma CyclicLayeredHeight2.exists_sink_in_layer {q l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (h : CyclicLayeredHeight2 q l A layer) (c : ZMod l) :
    ∃ s, layer s = c ∧ isInternalSinkL A layer s := by
  obtain ⟨u, rfl⟩ := h.layer_nonempty c
  obtain ⟨s, _, hls, hs⟩ := h.exists_sink_child u
  exact ⟨s, hls, hs⟩

omit [Fintype V] in
private lemma CyclicLayeredHeight2.reach_forward_steps {q l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (h : CyclicLayeredHeight2 q l A layer) :
    ∀ d : ℕ, 1 ≤ d → ∀ u v : V, layer v = layer u + (d : ZMod l) → RelPow A (d + 1) u v := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    intro u v hlv
    obtain ⟨s, hus, hls, hs⟩ := h.exists_sink_child u
    have hlv' : layer v = layer s + 1 := by simpa [hls] using hlv
    exact ⟨s, (relPow_one u s).mpr hus, h.sink_hits_next s v hs hlv'⟩
  | succ k hk ih =>
    intro u v hlv
    obtain ⟨s, hls, hs⟩ := h.exists_sink_in_layer (layer u + (k : ZMod l))
    have hus : RelPow A (k + 1) u s := ih u s hls
    have hsv : A s v := h.sink_hits_next s v hs (by
      rw [hlv, hls, Nat.cast_succ, add_assoc])
    exact ⟨s, hus, hsv⟩

private lemma CyclicLayeredHeight2.relImage_layer_one [DecidableEq V] {q l : ℕ}
    {A : V → V → Prop} {layer : V → ZMod l} (h : CyclicLayeredHeight2 q l A layer) (c : ZMod l) :
    relImage A (layerSetL layer c) = layerSetL layer c ∪ layerSetL layer (c + 1) := by
  ext v
  simp only [image_mem_iff, mem_union, mem_layerSetL]
  constructor
  · rintro ⟨u, rfl, huv⟩
    exact h.edge_layer u v huv
  · rintro (rfl | hl)
    · exact ⟨v, rfl, h.refl v⟩
    · obtain ⟨s, hls, hs⟩ := h.exists_sink_in_layer c
      exact ⟨s, hls, h.sink_hits_next s v hs (hl.trans (by rw [hls]))⟩

private lemma CyclicLayeredHeight2.relImage_layer_pow [DecidableEq V] {q l : ℕ}
    {A : V → V → Prop} {layer : V → ZMod l} (h : CyclicLayeredHeight2 q l A layer) (c : ZMod l) :
    ∀ d : ℕ, relImage (RelPow A d) (layerSetL layer c) =
      (range (d + 1)).biUnion fun t => layerSetL layer (c + (t : ZMod l)) := by
  intro d
  induction d with
  | zero =>
    ext v
    simp [image_mem_iff, RelPow, mem_layerSetL]
  | succ d ih =>
    have hcomp : RelPow A (d + 1) = CompRel (RelPow A d) A := rfl
    rw [hcomp, relImage_comp_eq, ih]
    ext v
    simp only [image_mem_iff, mem_biUnion, mem_range, mem_layerSetL]
    constructor
    · rintro ⟨u, ⟨t, ht, hlu⟩, huv⟩
      rcases h.edge_layer u v huv with hsame | hnext
      · exact ⟨t, by omega, hsame.trans hlu⟩
      · exact ⟨t + 1, by omega, by rw [hnext, hlu, Nat.cast_succ, add_assoc]⟩
    · rintro ⟨t, ht, hlv⟩
      by_cases ht0 : t = 0
      · subst ht0
        exact ⟨v, ⟨0, by omega, by simpa using hlv⟩, h.refl v⟩
      · obtain ⟨s, hls, hs⟩ := h.exists_sink_in_layer (c + ((t - 1 : ℕ) : ZMod l))
        refine ⟨s, ⟨t - 1, by omega, hls⟩, h.sink_hits_next s v hs ?_⟩
        rw [hlv, hls, add_assoc]
        have : ((t - 1 : ℕ) : ZMod l) + 1 = (t : ZMod l) := by
          simpa only [Nat.cast_add, Nat.cast_one] using
            congrArg (Nat.cast : ℕ → ZMod l) (show t - 1 + 1 = t by omega)
        rw [this]

private lemma CyclicLayeredHeight2.exits_split [DecidableEq V] {q l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (h : CyclicLayeredHeight2 q l A layer)
    {c : ZMod l} {Z : Finset V} (hZ : Z ⊆ layerSetL layer c) :
    exits A Z = intExitsL A layer Z ∪ fwdL A layer Z ∧
      Disjoint (intExitsL A layer Z) (fwdL A layer Z) := by
  have : NeZero l := ⟨by have := h.hq; have := h.hl; omega⟩
  have h1ne0 : c + (1 : ZMod l) ≠ c := by
    have := zmod_add_nat_ne_self (l := l) (c := c) (a := 1) (by omega)
      (by have := h.hq; have := h.hl; omega)
    simpa using this
  have hdisj : Disjoint (intExitsL A layer Z) (fwdL A layer Z) := by
    refine disjoint_left.mpr fun v hv1 hv2 => ?_
    obtain ⟨_, u₁, hu₁, _, hl₁⟩ := mem_intExitsL.mp hv1
    obtain ⟨u₂, hu₂, _, hl₂⟩ := mem_fwdL.mp hv2
    have h1 : layer v = c := hl₁.trans (mem_layerSetL.mp (hZ hu₁))
    have h2 : layer v = c + 1 := by rw [hl₂, mem_layerSetL.mp (hZ hu₂)]
    exact h1ne0 (h2.symm.trans h1)
  refine ⟨?_, hdisj⟩
  ext v
  simp only [exits, mem_sdiff, image_mem_iff, mem_union, mem_intExitsL, mem_fwdL]
  constructor
  · rintro ⟨⟨u, huZ, huv⟩, hvnZ⟩
    rcases h.edge_layer u v huv with hsame | hnext
    · exact Or.inl ⟨hvnZ, u, huZ, huv, hsame⟩
    · exact Or.inr ⟨u, huZ, huv, hnext⟩
  · rintro (⟨hvnZ, u, huZ, huv, _⟩ | ⟨u, huZ, huv, hnext⟩)
    · exact ⟨⟨u, huZ, huv⟩, hvnZ⟩
    · refine ⟨⟨u, huZ, huv⟩, fun hvZ => ?_⟩
      have h1 : layer v = c := mem_layerSetL.mp (hZ hvZ)
      have h2 : layer v = c + 1 := by rw [hnext, mem_layerSetL.mp (hZ huZ)]
      exact h1ne0 (h2.symm.trans h1)

/-- **Generalized Forward Mass Lemma (All `q ≥ 3`, All `l ≥ q + 1`, Arbitrary Height-`≤ 2`
Internal DAGs):**
For any positive weak weighting `w` (`Weak q A w`), all `l` layers have equal mass `m > 0`,
every nonempty layer subset `Z` has nonempty forward image `J(Z)`, every layer subset satisfies
`w(J(Z)) ≥ w(Z)`, and every nonempty `Z ⊆ layerSetL layer c` satisfies the refined slack bound
`w(J(Z)) - w(Z) ≥ w(layerSetL layer c \ (Z ∪ intExitsL A layer Z)) ≥ 0`. -/
theorem general_forward_mass_lemma [DecidableEq V] {q l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (h : CyclicLayeredHeight2 q l A layer)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) (weak : Weak q A w) :
    (∃ m : ℝ, 0 < m ∧ ∀ c : ZMod l, ∑ v ∈ layerSetL layer c, w v = m) ∧
    (∀ c : ZMod l, ∀ Z ⊆ layerSetL layer c, Z.Nonempty → (fwdL A layer Z).Nonempty) ∧
    (∀ c : ZMod l, ∀ Z ⊆ layerSetL layer c, ∑ v ∈ Z, w v ≤ ∑ v ∈ fwdL A layer Z, w v) ∧
    (∀ c : ZMod l, ∀ Z ⊆ layerSetL layer c, Z.Nonempty →
      ∑ v ∈ layerSetL layer c \ (Z ∪ intExitsL A layer Z), w v ≤
        ∑ v ∈ fwdL A layer Z, w v - ∑ v ∈ Z, w v) := by
  have : NeZero l := ⟨by have := h.hq; have := h.hl; omega⟩
  have hq3 := h.hq
  have hlq := h.hl
  let M (c : ZMod l) : ℝ := ∑ v ∈ layerSetL layer c, w v
  have hlayer_ineq (c : ZMod l) :
      0 ≤ (q : ℝ) * M (c + 1) - ∑ t ∈ Icc 1 q, M (c + (t : ZMod l)) := by
    have hd := weak (layerSetL layer c)
    rw [deficit_eq_exits h.refl] at hd
    have hex1 : exits A (layerSetL layer c) = layerSetL layer (c + 1) := by
      rw [exits, h.relImage_layer_one]
      have hne : c ≠ c + 1 := by
        simpa using (zmod_add_nat_ne_self (l := l) (c := c) (a := 1) (by omega) (by omega)).symm
      exact union_sdiff_cancel_left (layerSetL_disjoint hne)
    have hexq : exits (RelPow A q) (layerSetL layer c) =
        (Icc 1 q).biUnion fun t => layerSetL layer (c + (t : ZMod l)) := by
      rw [exits, h.relImage_layer_pow]
      ext v
      simp only [mem_sdiff, mem_biUnion, mem_range, mem_Icc, mem_layerSetL]
      constructor
      · rintro ⟨⟨t, ht, hlv⟩, hvn⟩
        have ht0 : t ≠ 0 := by rintro rfl; exact hvn (by simpa using hlv)
        exact ⟨t, ⟨by omega, by omega⟩, hlv⟩
      · rintro ⟨t, ⟨ht1, htq⟩, hlv⟩
        refine ⟨⟨t, by omega, hlv⟩, fun hvc => ?_⟩
        exact zmod_add_nat_ne_self (l := l) (c := c) (a := t) (by omega) (by omega)
          (hlv.symm.trans hvc)
    have hpw : ((Icc 1 q : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun t => layerSetL layer (c + (t : ZMod l))) := by
      intro a ha b hb hab
      rw [mem_coe, mem_Icc] at ha hb
      exact layerSetL_disjoint (zmod_add_nat_ne (by omega) (by omega) hab)
    rw [hex1, hexq, sum_biUnion hpw] at hd
    exact hd
  have hlayer_eq (c : ZMod l) :
      (q : ℝ) * M (c + 1) = ∑ t ∈ Icc 1 q, M (c + (t : ZMod l)) := by
    have hsum0 : ∑ c : ZMod l,
        ((q : ℝ) * M (c + 1) - ∑ t ∈ Icc 1 q, M (c + (t : ZMod l))) = 0 := by
      rw [sum_sub_distrib, ← mul_sum, sum_comm]
      have hshift (a : ZMod l) : ∑ c : ZMod l, M (c + a) = ∑ c : ZMod l, M c :=
        Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl
      simp_rw [hshift, sum_const, Nat.card_Icc]
      have hcard : q + 1 - 1 = q := by omega
      rw [hcard, nsmul_eq_mul, sub_self]
    have hle : (q : ℝ) * M (c + 1) - ∑ t ∈ Icc 1 q, M (c + (t : ZMod l)) ≤ 0 := by
      have h1 := single_le_sum (s := (univ : Finset (ZMod l)))
        (fun c' _ => hlayer_ineq c') (mem_univ c)
      linarith
    linarith [hlayer_ineq c]
  obtain ⟨c₀, _, hc₀_max⟩ := exists_max_image (univ : Finset (ZMod l)) M univ_nonempty
  have hstep_max (c : ZMod l) (hc : M c = M c₀) : M (c + 1) = M c₀ := by
    have heq := hlayer_eq (c - 1)
    have hc1 : c - 1 + 1 = c := sub_add_cancel c 1
    rw [hc1, hc] at heq
    have hsplit : ∑ t ∈ Icc 1 q, M (c - 1 + (t : ZMod l)) =
        M c + ∑ t ∈ Icc 2 q, M (c - 1 + (t : ZMod l)) := by
      have hIcc : Icc 1 q = insert 1 (Icc 2 q) := by
        ext t; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp)]
      simp [hc1]
    rw [hsplit, hc] at heq
    have hsum_eq : ∑ t ∈ Icc 2 q, (M c₀ - M (c - 1 + (t : ZMod l))) = 0 := by
      rw [sum_sub_distrib, sum_const, Nat.card_Icc]
      have hcard : ((q + 1 - 2 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]; push_cast; ring
      rw [nsmul_eq_mul, hcard]
      linarith
    have h2mem : 2 ∈ Icc 2 q := mem_Icc.mpr ⟨le_rfl, by omega⟩
    have hterm_le : M c₀ - M (c - 1 + ((2 : ℕ) : ZMod l)) ≤ 0 := by
      have h1 := single_le_sum (s := Icc 2 q)
        (f := fun t : ℕ => M c₀ - M (c - 1 + (t : ZMod l)))
        (fun t _ => sub_nonneg.mpr (hc₀_max (c - 1 + (t : ZMod l)) (mem_univ _))) h2mem
      linarith
    have h2eq : c - 1 + ((2 : ℕ) : ZMod l) = c + 1 := by push_cast; ring
    rw [h2eq] at hterm_le
    linarith [hc₀_max (c + 1) (mem_univ _)]
  have hM_eq_nat : ∀ k : ℕ, M (c₀ + (k : ZMod l)) = M c₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.cast_succ, ← add_assoc]; exact hstep_max _ ih
  have hM_eq (c : ZMod l) : M c = M c₀ := by
    have heq : c = c₀ + (((c - c₀).val : ℕ) : ZMod l) := by
      rw [ZMod.natCast_zmod_val]; abel
    rw [heq]
    exact hM_eq_nat (c - c₀).val
  let m : ℝ := M c₀
  have hm_pos : 0 < m := by
    obtain ⟨u, hu⟩ := h.layer_nonempty c₀
    exact sum_pos' (fun v _ => (hw v).le) ⟨u, mem_layerSetL.mpr hu, hw u⟩
  have hfwd_ne : ∀ c : ZMod l, ∀ Z ⊆ layerSetL layer c, Z.Nonempty → (fwdL A layer Z).Nonempty := by
    intro c Z hZ ⟨z, hz⟩
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have hzc : layer z = c := mem_layerSetL.mp (hZ hz)
    have hex1 : exits A Z = intExitsL A layer Z := by
      rw [(h.exits_split hZ).1, hne, union_empty]
    let fullLayers : Finset V := (Icc 1 (q - 1)).biUnion fun d => layerSetL layer (c + (d : ZMod l))
    have hsubq : intExitsL A layer Z ∪ fullLayers ⊆ exits (RelPow A q) Z := by
      intro v hv
      simp only [mem_union, fullLayers, mem_biUnion, mem_Icc, mem_layerSetL] at hv
      refine mem_sdiff.mpr ⟨image_mem_iff.mpr ?_, ?_⟩
      · rcases hv with hvI | ⟨d, ⟨hd1, hdq⟩, hlv⟩
        · obtain ⟨_, u, huZ, huv, _⟩ := mem_intExitsL.mp hvI
          exact ⟨u, huZ, relPow_mono h.refl (by omega : 1 ≤ q) ((relPow_one u v).mpr huv)⟩
        · have hreach := h.reach_forward_steps d hd1 z v (by rw [hlv, hzc])
          exact ⟨z, hz, relPow_mono h.refl (by omega : d + 1 ≤ q) hreach⟩
      · intro hvZ
        have hvc : layer v = c := mem_layerSetL.mp (hZ hvZ)
        rcases hv with hvI | ⟨d, ⟨hd1, hdq⟩, hlv⟩
        · exact (mem_intExitsL.mp hvI).1 hvZ
        · exact zmod_add_nat_ne_self (l := l) (c := c) (a := d) (by omega) (by omega)
            (hlv.symm.trans hvc)
    have hint_sub : intExitsL A layer Z ⊆ layerSetL layer c := by
      intro v hv
      obtain ⟨_, u, huZ, _, hl⟩ := mem_intExitsL.mp hv
      exact mem_layerSetL.mpr (hl.trans (mem_layerSetL.mp (hZ huZ)))
    have hdisj_IF : Disjoint (intExitsL A layer Z) fullLayers := by
      refine disjoint_left.mpr fun v hvI hvF => ?_
      have hvc := mem_layerSetL.mp (hint_sub hvI)
      obtain ⟨d, hd, hvd⟩ := mem_biUnion.mp hvF
      rw [mem_Icc] at hd
      exact zmod_add_nat_ne_self (l := l) (c := c) (a := d) (by omega) (by omega)
        ((mem_layerSetL.mp hvd).symm.trans hvc)
    have hpw : ((Icc 1 (q - 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun d => layerSetL layer (c + (d : ZMod l))) := by
      intro a ha b hb hab
      rw [mem_coe, mem_Icc] at ha hb
      exact layerSetL_disjoint (zmod_add_nat_ne (by omega) (by omega) hab)
    have hsum_full : ∑ v ∈ fullLayers, w v = ((q : ℝ) - 1) * m := by
      rw [sum_biUnion hpw]
      have hcongr : ∑ d ∈ Icc 1 (q - 1), ∑ v ∈ layerSetL layer (c + (d : ZMod l)), w v =
          ∑ _d ∈ Icc 1 (q - 1), m :=
        sum_congr rfl fun d _ => hM_eq _
      rw [hcongr, sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : ((q - 1 + 1 - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [show q - 1 + 1 - 1 = q - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcard]
    have hsumq : (∑ v ∈ intExitsL A layer Z, w v) + ((q : ℝ) - 1) * m ≤
        ∑ v ∈ exits (RelPow A q) Z, w v := by
      have hle := sum_le_sum_of_subset_of_nonneg hsubq fun v _ _ => (hw v).le
      rw [sum_union hdisj_IF, hsum_full] at hle
      exact hle
    have hb_lt : ∑ v ∈ intExitsL A layer Z, w v < m := by
      have hdisj_Z : Disjoint Z (intExitsL A layer Z) :=
        disjoint_left.mpr fun v hvZ hvI => (mem_intExitsL.mp hvI).1 hvZ
      have hsub_c : Z ∪ intExitsL A layer Z ⊆ layerSetL layer c := union_subset hZ hint_sub
      have hle := sum_le_sum_of_subset_of_nonneg hsub_c fun v _ _ => (hw v).le
      rw [sum_union hdisj_Z] at hle
      have hZpos : 0 < ∑ v ∈ Z, w v := sum_pos' (fun v _ => (hw v).le) ⟨z, hz, hw z⟩
      change _ ≤ M c at hle
      rw [hM_eq c] at hle
      linarith
    have hd := weak Z
    rw [deficit_eq_exits h.refl, hex1] at hd
    have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
      have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
      linarith
    nlinarith
  have hdrift : ∀ c : ZMod l, ∀ Z ⊆ layerSetL layer c, Z.Nonempty →
      let J1 := fwdL A layer Z
      let Jq := (fwdL A layer)^[q] Z
      let hZ_miss := ∑ v ∈ layerSetL layer c \ (Z ∪ intExitsL A layer Z), w v
      ((q : ℝ) - 1) * ((∑ v ∈ J1, w v) - ∑ v ∈ Z, w v) ≥
        ((∑ v ∈ Jq, w v) - ∑ v ∈ J1, w v) + ((q : ℝ) - 1) * hZ_miss := by
    intro c Z hZ ⟨z, hz⟩ J1 Jq hZ_miss
    have hzc : layer z = c := mem_layerSetL.mp (hZ hz)
    have hJq_sub : Jq ⊆ layerSetL layer (c + (q : ZMod l)) := fwdL_iter_subset hZ q
    have hint_sub : intExitsL A layer Z ⊆ layerSetL layer c := by
      intro v hv
      obtain ⟨_, u, huZ, _, hl⟩ := mem_intExitsL.mp hv
      exact mem_layerSetL.mpr (hl.trans (mem_layerSetL.mp (hZ huZ)))
    let fullLayers : Finset V := (Icc 1 (q - 1)).biUnion fun d => layerSetL layer (c + (d : ZMod l))
    have hsubq : intExitsL A layer Z ∪ fullLayers ∪ Jq ⊆ exits (RelPow A q) Z := by
      intro v hv
      simp only [mem_union, fullLayers, mem_biUnion, mem_Icc, mem_layerSetL] at hv
      refine mem_sdiff.mpr ⟨image_mem_iff.mpr ?_, ?_⟩
      · rcases hv with (hvI | ⟨d, ⟨hd1, hdq⟩, hlv⟩) | hvJq
        · obtain ⟨_, u, huZ, huv, _⟩ := mem_intExitsL.mp hvI
          exact ⟨u, huZ, relPow_mono h.refl (by omega : 1 ≤ q) ((relPow_one u v).mpr huv)⟩
        · have hreach := h.reach_forward_steps d hd1 z v (by rw [hlv, hzc])
          exact ⟨z, hz, relPow_mono h.refl (by omega : d + 1 ≤ q) hreach⟩
        · exact fwdL_iter_relPow q v hvJq
      · intro hvZ
        have hvc : layer v = c := mem_layerSetL.mp (hZ hvZ)
        rcases hv with (hvI | ⟨d, ⟨hd1, hdq⟩, hlv⟩) | hvJq
        · exact (mem_intExitsL.mp hvI).1 hvZ
        · exact zmod_add_nat_ne_self (l := l) (c := c) (a := d) (by omega) (by omega)
            (hlv.symm.trans hvc)
        · exact zmod_add_nat_ne_self (l := l) (c := c) (a := q) (by omega) (by omega)
            ((mem_layerSetL.mp (hJq_sub hvJq)).symm.trans hvc)
    have hdisj_IF : Disjoint (intExitsL A layer Z) fullLayers := by
      refine disjoint_left.mpr fun v hvI hvF => ?_
      have hvc := mem_layerSetL.mp (hint_sub hvI)
      obtain ⟨d, hd, hvd⟩ := mem_biUnion.mp hvF
      rw [mem_Icc] at hd
      exact zmod_add_nat_ne_self (l := l) (c := c) (a := d) (by omega) (by omega)
        ((mem_layerSetL.mp hvd).symm.trans hvc)
    have hdisj_IFJ : Disjoint (intExitsL A layer Z ∪ fullLayers) Jq := by
      refine disjoint_union_left.mpr ⟨?_, ?_⟩
      · exact (layerSetL_disjoint
          (zmod_add_nat_ne_self (l := l) (c := c) (a := q) (by omega) (by omega)).symm).mono
          hint_sub hJq_sub
      · refine disjoint_left.mpr fun v hvF hvJ => ?_
        obtain ⟨d, hd, hvd⟩ := mem_biUnion.mp hvF
        rw [mem_Icc] at hd
        exact zmod_add_nat_ne (l := l) (c := c) (by omega) (by omega) (by omega : d ≠ q)
          ((mem_layerSetL.mp hvd).symm.trans (mem_layerSetL.mp (hJq_sub hvJ)))
    have hpw : ((Icc 1 (q - 1) : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun d => layerSetL layer (c + (d : ZMod l))) := by
      intro a ha b hb hab
      rw [mem_coe, mem_Icc] at ha hb
      exact layerSetL_disjoint (zmod_add_nat_ne (by omega) (by omega) hab)
    have hsum_full : ∑ v ∈ fullLayers, w v = ((q : ℝ) - 1) * m := by
      rw [sum_biUnion hpw]
      have hcongr : ∑ d ∈ Icc 1 (q - 1), ∑ v ∈ layerSetL layer (c + (d : ZMod l)), w v =
          ∑ _d ∈ Icc 1 (q - 1), m :=
        sum_congr rfl fun d _ => hM_eq _
      rw [hcongr, sum_const, Nat.card_Icc, nsmul_eq_mul]
      have hcard : ((q - 1 + 1 - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [show q - 1 + 1 - 1 = q - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcard]
    have hsumq : (∑ v ∈ intExitsL A layer Z, w v) + ((q : ℝ) - 1) * m + (∑ v ∈ Jq, w v) ≤
        ∑ v ∈ exits (RelPow A q) Z, w v := by
      have hle := sum_le_sum_of_subset_of_nonneg hsubq fun v _ _ => (hw v).le
      rw [sum_union hdisj_IFJ, sum_union hdisj_IF, hsum_full] at hle
      exact hle
    have hsplit_c : (∑ v ∈ Z, w v) + (∑ v ∈ intExitsL A layer Z, w v) + hZ_miss = m := by
      have hdisj_Z : Disjoint Z (intExitsL A layer Z) :=
        disjoint_left.mpr fun v hvZ hvI => (mem_intExitsL.mp hvI).1 hvZ
      have hsub_c : Z ∪ intExitsL A layer Z ⊆ layerSetL layer c := union_subset hZ hint_sub
      have hsd := sum_sdiff hsub_c (f := w)
      rw [sum_union hdisj_Z] at hsd
      change hZ_miss + ((∑ v ∈ Z, w v) + ∑ v ∈ intExitsL A layer Z, w v) = M c at hsd
      rw [hM_eq c] at hsd
      linarith
    have hd := weak Z
    rw [deficit_eq_exits h.refl, (h.exits_split hZ).1, sum_union (h.exits_split hZ).2] at hd
    have hbd : (q : ℝ) * (m - (∑ v ∈ Z, w v) - hZ_miss + ∑ v ∈ J1, w v) ≥
        (m - (∑ v ∈ Z, w v) - hZ_miss) + ((q : ℝ) - 1) * m + ∑ v ∈ Jq, w v := by
      have : ∑ v ∈ intExitsL A layer Z, w v = m - (∑ v ∈ Z, w v) - hZ_miss := by linarith
      rw [this] at hd hsumq
      linarith
    linarith
  have hfwd_ge : ∀ c : ZMod l, ∀ Z ⊆ layerSetL layer c,
      ∑ v ∈ Z, w v ≤ ∑ v ∈ fwdL A layer Z, w v := by
    let P : Finset (Finset V) := univ.filter fun S =>
      S.Nonempty ∧ ∃ c : ZMod l, S ⊆ layerSetL layer c
    have hPne : P.Nonempty := by
      obtain ⟨u, hu⟩ := h.layer_nonempty 0
      exact ⟨{u}, mem_filter.mpr ⟨mem_univ _, singleton_nonempty u, 0,
        singleton_subset_iff.mpr (mem_layerSetL.mpr hu)⟩⟩
    let δ (S : Finset V) : ℝ := (∑ v ∈ fwdL A layer S, w v) - ∑ v ∈ S, w v
    obtain ⟨S₀, hS₀P, hS₀_min⟩ := exists_min_image P δ hPne
    let μ : ℝ := δ S₀
    have hPstep : ∀ S ∈ P, fwdL A layer S ∈ P := by
      intro S hSP
      obtain ⟨hSne, c, hSc⟩ := (mem_filter.mp hSP).2
      exact mem_filter.mpr ⟨mem_univ _, hfwd_ne c S hSc hSne, c + 1, fwdL_subset_next hSc⟩
    have hPiter (S : Finset V) (hSP : S ∈ P) (t : ℕ) : (fwdL A layer)^[t] S ∈ P := by
      induction t with
      | zero => exact hSP
      | succ t ih => rw [iterate_succ_apply']; exact hPstep _ ih
    have hsum_drift (S : Finset V) (hSP : S ∈ P) :
        ((q : ℝ) - 1) * δ S ≥ ∑ t ∈ range (q - 1), δ ((fwdL A layer)^[t + 1] S) := by
      obtain ⟨hSne, c, hSc⟩ := (mem_filter.mp hSP).2
      have hmiss_nn : 0 ≤ ∑ v ∈ layerSetL layer c \ (S ∪ intExitsL A layer S), w v :=
        sum_nonneg fun v _ => (hw v).le
      have hdr := hdrift c S hSc hSne
      have htel : ∑ t ∈ range (q - 1), δ ((fwdL A layer)^[t + 1] S) =
          (∑ v ∈ (fwdL A layer)^[q] S, w v) - ∑ v ∈ fwdL A layer S, w v := by
        have hfun (t : ℕ) : δ ((fwdL A layer)^[t + 1] S) =
            (∑ v ∈ (fwdL A layer)^[t + 2] S, w v) - ∑ v ∈ (fwdL A layer)^[t + 1] S, w v := by
          dsimp only [δ]
          rw [← iterate_succ_apply' (fwdL A layer) (t + 1) S]
        simp_rw [hfun]
        rw [sum_range_sub (fun t => ∑ v ∈ (fwdL A layer)^[t + 1] S, w v) (q - 1)]
        have hq1 : q - 1 + 1 = q := by omega
        rw [hq1, iterate_one]
      rw [htel]
      have hq1_nn : (0 : ℝ) ≤ (q : ℝ) - 1 := by
        have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        linarith
      dsimp only [δ] at hdr ⊢
      nlinarith
    have hstep_min (S : Finset V) (hSP : S ∈ P) (hSμ : δ S = μ) : δ (fwdL A layer S) = μ := by
      have hle := hsum_drift S hSP
      rw [hSμ] at hle
      have hdiff_sum : ∑ t ∈ range (q - 1), (δ ((fwdL A layer)^[t + 1] S) - μ) ≤ 0 := by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
          Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        linarith
      have h0mem : 0 ∈ range (q - 1) := mem_range.mpr (by omega)
      have h0le : δ ((fwdL A layer)^[0 + 1] S) - μ ≤ 0 :=
        (single_le_sum (fun t _ => sub_nonneg.mpr (hS₀_min _ (hPiter S hSP (t + 1)))) h0mem).trans
          hdiff_sum
      have h0ge : μ ≤ δ (fwdL A layer S) := hS₀_min _ (hPstep S hSP)
      simp only [zero_add, iterate_one] at h0le
      linarith
    have hconst : ∀ t : ℕ, δ ((fwdL A layer)^[t] S₀) = μ := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        rw [iterate_succ_apply']
        exact hstep_min _ (hPiter S₀ hS₀P t) ih
    have hμ_nn : 0 ≤ μ := by
      by_contra hlt
      push Not at hlt
      have hmass (t : ℕ) :
          ∑ v ∈ (fwdL A layer)^[t] S₀, w v = (∑ v ∈ S₀, w v) + (t : ℝ) * μ := by
        induction t with
        | zero => simp
        | succ t ih =>
          have hc := hconst t
          dsimp only [δ] at hc
          rw [iterate_succ_apply', Nat.cast_succ]
          linarith
      obtain ⟨N, hN⟩ := exists_nat_gt ((∑ v ∈ S₀, w v) / (-μ))
      have hneg : (∑ v ∈ S₀, w v) + (N : ℝ) * μ < 0 := by
        have h1 := (div_lt_iff₀ (neg_pos.mpr hlt)).mp hN
        linarith
      have hnn : 0 ≤ ∑ v ∈ (fwdL A layer)^[N] S₀, w v := sum_nonneg fun v _ => (hw v).le
      rw [hmass N] at hnn
      linarith
    intro c Z hZ
    rcases Z.eq_empty_or_nonempty with rfl | hZne
    · have : fwdL A layer ∅ = ∅ := by ext v; simp [mem_fwdL]
      simp [this]
    · have hZP : Z ∈ P := mem_filter.mpr ⟨mem_univ _, hZne, c, hZ⟩
      have hle := hS₀_min Z hZP
      dsimp only [δ] at hle
      linarith
  refine ⟨⟨m, hm_pos, hM_eq⟩, hfwd_ne, hfwd_ge, fun c Z hZ hZne => ?_⟩
  have hdr := hdrift c Z hZ hZne
  have hmono : ∀ t : ℕ, ∑ v ∈ fwdL A layer Z, w v ≤ ∑ v ∈ (fwdL A layer)^[t + 1] Z, w v := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [iterate_succ_apply']
      exact ih.trans (hfwd_ge _ _ (fwdL_iter_subset hZ (t + 1)))
  have hqge : ∑ v ∈ fwdL A layer Z, w v ≤ ∑ v ∈ (fwdL A layer)^[q] Z, w v := by
    have h1 := hmono (q - 1)
    rwa [show q - 1 + 1 = q by omega] at h1
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
    linarith
  nlinarith

/-- **All-`q`, All-`l`, Arbitrary Incomplete Height-`≤ 2` Markov-Transport Conflict-Price Theorem:**
For every `CyclicLayeredHeight2 q l A layer` (`3 ≤ q`, `q + 1 ≤ l`, arbitrary internal
source-to-sink incidence) and every positive weak weighting `w` (`Weak q A w`), setting
`T = layerPreorder A layer` and `H = CompRel T A`:
1. `T` is a tight `AdmissiblePreorder q A T`, `CrossCompatible q A H H`, and `residual A H = T`.
2. There exist consecutive weighted-Hall forward transports `M` and Markov transition kernels
   `P u v = M u v / w u` whose `(q - 2)`-fold transport `Mpow (q - 2)` and `(q - 1)`-fold kernel
   `Ppow (q - 1)` define the closed-form fractional eligibility price
   `π (i, j, k) = θ i j * w j * Mpow (q - 2) k i` (`θ i j = 1` on nonsinks,
   `1 - ∑_{y ∈ A_int^-(i)} Ppow (q - 1) j y` on sinks).
3. `PriceCertificateQ q A T w w π b` and `PriceCertificateQ q A H w w π b` hold; hence `H` and `T`
   attain the exact minimum over `FractionalQ q A` and `CrossCompatible q A`, `CrossResExist q A w`
   holds, and `Φ_w(H) = Φ_w(T) = (l * q * (q - 1) / 2) * m^2`. -/
theorem all_q_all_l_markov_transport_prices [DecidableEq V] {q l : ℕ} {A : V → V → Prop}
    {layer : V → ZMod l} (h : CyclicLayeredHeight2 q l A layer)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) (weak : Weak q A w) :
    let T := layerPreorder A layer
    let H := CompRel T A
    ∃ m : ℝ, 0 < m ∧ (∀ c : ZMod l, ∑ v ∈ layerSetL layer c, w v = m) ∧
      AdmissiblePreorder q A T ∧
      CrossCompatible q A H H ∧
      residual A H = T ∧
      (∀ i, deficit q A w (relSet T i) = 0) ∧
      phiQ q A w w H = phiQ q A w w T ∧
      phiQ q A w w H = ((l : ℝ) * (q : ℝ) * ((q : ℝ) - 1) / 2) * m ^ 2 ∧
      CrossResExist q A w ∧
      ∃ M : V → V → ℝ,
        (∀ u v, 0 ≤ M u v) ∧
        (∀ u v, M u v ≠ 0 → A u v ∧ layer v = layer u + 1) ∧
        (∀ u, ∑ v, M u v = w u) ∧
        (∀ v, ∑ u, M u v = w v) ∧
        let P : V → V → ℝ := fun u v => M u v / w u
        let Pq1 := markovPow P (q - 1)
        let Mq2 : V → V → ℝ := fun k i => w k * markovPow P (q - 2) k i
        let θ : V → V → ℝ := fun i j =>
          if isInternalSinkL A layer i then
            1 - ∑ y ∈ intInNbrL A layer i, Pq1 j y
          else 1
        let π : V × V × V → ℝ := fun t =>
          if layer t.1 = layer t.2.1 + ((q - 1 : ℕ) : ZMod l) ∧
              perp (RelPow A (q - 1)) t.1 t.2.1 then
            θ t.1 t.2.1 * w t.2.1 * Mq2 t.2.2 t.1
          else 0
        ∃ b : V → ℝ,
          PriceCertificateQ q A T w w π b ∧
          PriceCertificateQ q A H w w π b ∧
          (∀ K L, CrossCompatible q A K L →
            2 * phiQ q A w w H ≤ phiQ q A w w K + phiQ q A w w L) ∧
          (∀ x, FractionalQ q A x → phiQ q A w w H ≤ fractionalCostQ q A w w x) := by
  classical
  have : NeZero l := ⟨by have := h.hq; have := h.hl; omega⟩
  have hq3 := h.hq
  have hlq := h.hl
  intro T H
  obtain ⟨⟨m, hm_pos, hlayer_mass⟩, hfwd_ne, hfwd_ge, hfwd_slack⟩ :=
    general_forward_mass_lemma h hw weak
  have hfwd_iter_ge : ∀ t : ℕ, ∀ c : ZMod l, ∀ Z ⊆ layerSetL layer c,
      ∑ v ∈ Z, w v ≤ ∑ v ∈ (fwdL A layer)^[t] Z, w v := by
    intro t
    induction t with
    | zero => intro c Z _; exact le_rfl
    | succ t ih =>
      intro c Z hZ
      rw [iterate_succ_apply']
      exact (ih c Z hZ).trans (hfwd_ge _ _ (fwdL_iter_subset hZ t))
  have hT_refl : ∀ i, T i i := fun i => ⟨h.refl i, rfl⟩
  have hT_trans : ∀ i j k, T i j → T j k → T i k := by
    rintro i j k ⟨hij, hlj⟩ ⟨hjk, hlk⟩
    by_cases h1 : i = j
    · subst h1; exact ⟨hjk, hlk⟩
    · by_cases h2 : j = k
      · subst h2; exact ⟨hij, hlj⟩
      · exact (h.internal_height_two i j k hlj (hlk.trans hlj) ⟨hij, h1⟩ ⟨hjk, h2⟩).elim
  have hH_iff (u v : V) : H u v ↔ T u v ∨ layer v = layer u + 1 := by
    constructor
    · rintro ⟨x, ⟨hux, hlx⟩, hxv⟩
      rcases h.edge_layer x v hxv with hsame | hnext
      · exact Or.inl (hT_trans u x v ⟨hux, hlx⟩ ⟨hxv, hsame⟩)
      · exact Or.inr (hnext.trans (congrArg (· + 1) hlx))
    · rintro (huv | hnext)
      · exact ⟨v, huv, h.refl v⟩
      · obtain ⟨s, hus, hls, hs⟩ := h.exists_sink_child u
        exact ⟨s, ⟨hus, hls⟩, h.sink_hits_next s v hs (hnext.trans (by rw [hls]))⟩
  have hH_step (u v : V) (huv : H u v) :
      ∃ d : ℕ, d ≤ 1 ∧ layer v = layer u + (d : ZMod l) := by
    rcases (hH_iff u v).mp huv with ⟨_, hl⟩ | hl
    · exact ⟨0, by omega, by simpa using hl⟩
    · exact ⟨1, by omega, by simpa using hl⟩
  have hH_pow_step : ∀ k : ℕ, ∀ u v : V, RelPow H k u v →
      ∃ d : ℕ, d ≤ k ∧ layer v = layer u + (d : ZMod l) := by
    intro k
    induction k with
    | zero => intro u v h0; exact ⟨0, by omega, by simpa [RelPow] using congrArg layer h0.symm⟩
    | succ k ih =>
      rintro u v ⟨x, hux, hxv⟩
      obtain ⟨d₁, hd₁, hl₁⟩ := ih u x hux
      obtain ⟨d₂, hd₂, hl₂⟩ := hH_step x v hxv
      exact ⟨d₁ + d₂, by omega, by rw [hl₂, hl₁, Nat.cast_add, add_assoc]⟩
  have hT_of_H_same {u v : V} (huv : H u v) (hl : layer v = layer u) : T u v := by
    rcases (hH_iff u v).mp huv with hT | hnext
    · exact hT
    · exact (zmod_add_nat_ne_self (l := l) (c := layer u) (a := 1) (by omega) (by omega)
        (by simpa [hl] using hnext.symm)).elim
  have hT_of_Hpow_same :
      ∀ k : ℕ, k < l → ∀ u v : V, RelPow H k u v → layer v = layer u → T u v := by
    intro k
    induction k with
    | zero => intro _ u v h0 _; change u = v at h0; subst h0; exact hT_refl u
    | succ k ih =>
      rintro hkl u v ⟨x, hux, hxv⟩ hlv
      obtain ⟨a, ha, hla⟩ := hH_pow_step k u x hux
      obtain ⟨b, hb, hlb⟩ := hH_step x v hxv
      have hsum : layer u = layer u + ((a + b : ℕ) : ZMod l) := by
        rw [Nat.cast_add, ← add_assoc, ← hla, ← hlb, hlv]
      have hab : a + b = 0 := by
        by_contra hne
        exact zmod_add_nat_ne_self (l := l) (c := layer u) (a := a + b)
          (by omega) (by omega) hsum.symm
      have hlx : layer x = layer u := by rw [hla, show a = 0 by omega]; simp
      have hlvx : layer v = layer x := by rw [hlb, show b = 0 by omega]; simp
      exact hT_trans u x v (ih (by omega) u x hux hlx) (hT_of_H_same hxv hlvx)
  have hT_antisymm {u v : V} (huv : T u v) (hvu : T v u) : u = v := by
    by_contra hne
    exact h.internal_height_two u v u huv.2 rfl ⟨huv.1, hne⟩ ⟨hvu.1, Ne.symm hne⟩
  have hH_cqFree : NoShortReturn q H := by
    intro i j hij hji
    obtain ⟨d₁, hd₁, hl₁⟩ := hH_step i j hij
    obtain ⟨d₂, hd₂, hl₂⟩ := hH_pow_step (q - 1) j i hji
    have hsum : layer i = layer i + ((d₁ + d₂ : ℕ) : ZMod l) := by
      rw [Nat.cast_add, ← add_assoc, ← hl₁, ← hl₂]
    have hd0 : d₁ + d₂ = 0 := by
      by_contra hne
      exact zmod_add_nat_ne_self (l := l) (c := layer i) (a := d₁ + d₂)
        (by omega) (by omega) hsum.symm
    have hlj : layer j = layer i := by rw [hl₁, show d₁ = 0 by omega]; simp
    have hTij : T i j := hT_of_H_same hij hlj
    have hTji : T j i := hT_of_Hpow_same (q - 1) (by omega) j i hji hlj.symm
    exact hT_antisymm hTij hTji
  have hA_sub_H : ∀ u v, A u v → H u v := fun u v huv => ⟨u, hT_refl u, huv⟩
  have hT_pre : AdmissiblePreorder q A T := ⟨hT_refl, hT_trans, hH_cqFree⟩
  have hH_cc : CrossCompatible q A H H := by
    have hfree : ∀ i j k, H i j → H j k → RelPow A (q - 2) k i → i = j ∧ j = k := by
      intro i j k hij hjk hki
      have hkiH : RelPow H (q - 2) k i := relPow_sub_of_sub hA_sub_H (q - 2) k i hki
      have hjiH : RelPow H (q - 1) j i := by
        have h1 : RelPow H ((q - 2) + 1) j i := (relPow_comp_left (q - 2) j i).mp ⟨k, hjk, hkiH⟩
        rwa [show q - 2 + 1 = q - 1 by omega] at h1
      have hkjH : RelPow H (q - 1) k j := by
        have h1 : RelPow H ((q - 2) + 1) k j := ⟨i, hkiH, hij⟩
        rwa [show q - 2 + 1 = q - 1 by omega] at h1
      exact ⟨hH_cqFree i j hij hjiH, hH_cqFree j k hjk hkjH⟩
    have hup : ∀ i j, H i j → perp (RelPow A (q - 1)) i j := by
      intro i j hij
      by_cases he : i = j
      · exact Or.inl he
      · exact Or.inr fun hji => he (hH_cqFree i j hij (relPow_sub_of_sub hA_sub_H (q - 1) j i hji))
    exact ⟨hA_sub_H, hA_sub_H, hup, hup, hfree, hfree⟩
  have hres_eq : residual A H = T := by
    ext x y
    constructor
    · intro hxy
      have hHxy : H x y := hxy x (h.refl x)
      obtain ⟨s, hls, hs⟩ := h.exists_sink_in_layer (layer x - 1)
      have hsx : A s x := h.sink_hits_next s x hs (by rw [hls]; ring)
      have hHsy : H s y := hxy s hsx
      rcases (hH_iff x y).mp hHxy with hTxy | hnext
      · exact hTxy
      · exfalso
        rcases (hH_iff s y).mp hHsy with ⟨_, hly⟩ | hly
        · have h2 : layer s + ((2 : ℕ) : ZMod l) = layer s := by
            calc
              layer s + ((2 : ℕ) : ZMod l) = (layer x - 1) + 2 := by rw [hls]; norm_num
              _ = layer x + 1 := by ring
              _ = layer y := hnext.symm
              _ = layer s := hly
          exact zmod_add_nat_ne_self (l := l) (c := layer s) (a := 2) (by omega) (by omega) h2
        · have h1 : layer x + ((1 : ℕ) : ZMod l) = layer x := by
            calc
              layer x + ((1 : ℕ) : ZMod l) = layer y := by simpa using hnext.symm
              _ = layer s + 1 := hly
              _ = (layer x - 1) + 1 := by rw [hls]
              _ = layer x := by ring
          exact zmod_add_nat_ne_self (l := l) (c := layer x) (a := 1) (by omega) (by omega) h1
    · intro hTxy u hux
      rw [hH_iff]
      rcases h.edge_layer u x hux with hsame | hnext
      · exact Or.inl (hT_trans u x y ⟨hux, hsame⟩ hTxy)
      · exact Or.inr (hTxy.2.trans hnext)
  have hTi_sub (i : V) : relSet T i ⊆ layerSetL layer (layer i) := fun v hv =>
    mem_layerSetL.mpr (mem_relSet.mp hv).2
  have hHi_eq (i : V) : relSet H i = relSet T i ∪ layerSetL layer (layer i + 1) := by
    ext v; simp [mem_relSet, mem_union, mem_layerSetL, hH_iff]
  have hTi_img1 (i : V) :
      relImage A (relSet T i) = relSet T i ∪ layerSetL layer (layer i + 1) := by
    rw [← relSet_comp_eq]; exact hHi_eq i
  have hTi_img_pow (i : V) : ∀ d : ℕ,
      relImage (RelPow A d) (relSet T i) =
        relSet T i ∪ (Icc 1 d).biUnion fun s => layerSetL layer (layer i + (s : ZMod l)) := by
    intro d
    induction d with
    | zero =>
      ext v; simp [image_mem_iff, RelPow, mem_relSet]
    | succ d ih =>
      have hcomp : RelPow A (d + 1) = CompRel (RelPow A d) A := rfl
      rw [hcomp, relImage_comp_eq, ih, relImage_union_eq, hTi_img1]
      ext v
      simp only [image_mem_iff, mem_union, mem_biUnion, mem_Icc, mem_layerSetL]
      constructor
      · rintro ((hvT | hv1) | ⟨u, ⟨s, ⟨hs1, hsd⟩, hlu⟩, huv⟩)
        · exact Or.inl hvT
        · exact Or.inr ⟨1, ⟨le_rfl, by omega⟩, by simpa using hv1⟩
        · rcases h.edge_layer u v huv with hsame | hnext
          · exact Or.inr ⟨s, ⟨hs1, by omega⟩, hsame.trans hlu⟩
          · exact Or.inr ⟨s + 1, ⟨by omega, by omega⟩, by rw [hnext, hlu, Nat.cast_succ, add_assoc]⟩
      · rintro (hvT | ⟨s, ⟨hs1, hsd⟩, hlv⟩)
        · exact Or.inl (Or.inl hvT)
        · by_cases hs1' : s = 1
          · subst hs1'
            exact Or.inl (Or.inr (by simpa using hlv))
          · obtain ⟨u, hlu, hu_sink⟩ :=
              h.exists_sink_in_layer (layer i + ((s - 1 : ℕ) : ZMod l))
            refine Or.inr ⟨u, ⟨s - 1, ⟨by omega, by omega⟩, hlu⟩,
              h.sink_hits_next u v hu_sink ?_⟩
            rw [hlv, hlu, add_assoc]
            have : ((s - 1 : ℕ) : ZMod l) + 1 = (s : ZMod l) := by
              simpa only [Nat.cast_add, Nat.cast_one] using
                congrArg (Nat.cast : ℕ → ZMod l) (show s - 1 + 1 = s by omega)
            rw [this]
  have hHi_img_pow (i : V) (d : ℕ) (_hd : 1 ≤ d) :
      relImage (RelPow A d) (relSet H i) =
        relSet T i ∪ (Icc 1 (d + 1)).biUnion fun s => layerSetL layer (layer i + (s : ZMod l)) := by
    have hcomp : relImage (RelPow A d) (relSet H i) = relImage (RelPow A (d + 1)) (relSet T i) := by
      rw [hHi_eq, ← hTi_img1, ← relImage_comp_eq]
      congr 1; ext u v; exact relPow_comp_left d u v
    rw [hcomp, hTi_img_pow]
  have hsum_range_nat (n : ℕ) : ∑ d ∈ range n, (d : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring
  have hT_bd (i : V) (d : ℕ) (hd : d ≤ q) :
      (∑ v ∈ relImage (RelPow A d) (relSet T i), w v) - ∑ v ∈ relSet T i, w v = (d : ℝ) * m := by
    rw [hTi_img_pow i d]
    have hdisj : Disjoint (relSet T i)
        ((Icc 1 d).biUnion fun s => layerSetL layer (layer i + (s : ZMod l))) := by
      refine disjoint_left.mpr fun v hvT hvU => ?_
      have hvi := mem_layerSetL.mp (hTi_sub i hvT)
      obtain ⟨s, hs, hvs⟩ := mem_biUnion.mp hvU
      rw [mem_Icc] at hs
      exact zmod_add_nat_ne_self (l := l) (c := layer i) (a := s) (by omega) (by omega)
        ((mem_layerSetL.mp hvs).symm.trans hvi)
    have hpw : ((Icc 1 d : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun s => layerSetL layer (layer i + (s : ZMod l))) := by
      intro a ha b hb hab
      rw [mem_coe, mem_Icc] at ha hb
      exact layerSetL_disjoint (zmod_add_nat_ne (by omega) (by omega) hab)
    rw [sum_union hdisj, sum_biUnion hpw, add_sub_cancel_left]
    have hcongr : ∑ s ∈ Icc 1 d, ∑ v ∈ layerSetL layer (layer i + (s : ZMod l)), w v =
        ∑ _s ∈ Icc 1 d, m := sum_congr rfl fun s _ => hlayer_mass _
    rw [hcongr, sum_const, Nat.card_Icc, nsmul_eq_mul, show d + 1 - 1 = d by omega]
  have hpot_T (i : V) : p_w q A w (relSet T i) = ((q : ℝ) * ((q : ℝ) - 1) / 2) * m := by
    unfold p_w
    have hcongr : ∑ d ∈ range q,
        ((∑ v ∈ relImage (RelPow A d) (relSet T i), w v) - ∑ v ∈ relSet T i, w v) =
        ∑ d ∈ range q, (d : ℝ) * m :=
      sum_congr rfl fun d hd => hT_bd i d (by rw [mem_range] at hd; omega)
    rw [hcongr, ← sum_mul, hsum_range_nat]
  have hpot_H (i : V) : p_w q A w (relSet H i) = ((q : ℝ) * ((q : ℝ) - 1) / 2) * m := by
    have hT_tight_i : deficit q A w (relSet T i) = 0 := by
      unfold deficit
      have h1 := hT_bd i 1 (by omega)
      have heq1 : RelPow A 1 = A := funext fun u => funext fun v => propext (relPow_one u v)
      rw [heq1] at h1
      rw [h1, hT_bd i q le_rfl]
      simp
    have hdiff := potential_difference q A w (relSet T i)
    rw [hTi_img1, ← hHi_eq, hT_tight_i] at hdiff
    linarith [hpot_T i]
  have hT_tight (i : V) : deficit q A w (relSet T i) = 0 := by
    rw [← potential_difference, hTi_img1, ← hHi_eq, hpot_T, hpot_H, sub_self]
  have hsum_w : ∑ i : V, w i = (l : ℝ) * m := by
    have hpart : (univ : Finset V) = (univ : Finset (ZMod l)).biUnion (layerSetL layer) := by
      ext v; simp [mem_layerSetL]
    have hpw : ((univ : Finset (ZMod l)) : Set (ZMod l)).PairwiseDisjoint (layerSetL layer) :=
      fun _ _ _ _ hne => layerSetL_disjoint hne
    conv_lhs => rw [hpart]
    rw [sum_biUnion hpw]
    have hcongr : ∑ c : ZMod l, ∑ v ∈ layerSetL layer c, w v = ∑ _c : ZMod l, m :=
      sum_congr rfl fun c _ => hlayer_mass c
    rw [hcongr, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hphi_H_val : phiQ q A w w H = ((l : ℝ) * (q : ℝ) * ((q : ℝ) - 1) / 2) * m ^ 2 := by
    unfold phiQ
    simp_rw [hpot_H]
    rw [← sum_mul, hsum_w]
    ring
  have hphi_eq : phiQ q A w w H = phiQ q A w w T := by
    unfold phiQ
    exact sum_congr rfl fun i _ => by rw [hpot_H i, hpot_T i]
  -- Construct weighted-Hall forward transport `M` between consecutive layers.
  have hex_Mc (c : ZMod l) :
      ∃ Mc : ↥(layerSetL layer c) → ↥(layerSetL layer (c + 1)) → ℝ,
        (∀ k i, 0 ≤ Mc k i) ∧ (∀ k i, Mc k i ≠ 0 → A k.1 i.1) ∧
        (∀ k, ∑ i, Mc k i = w k.1) ∧ (∀ i, ∑ k, Mc k i = w i.1) := by
    apply weighted_hall_transport
      (fun (k : ↥(layerSetL layer c)) (i : ↥(layerSetL layer (c + 1))) => A k.1 i.1)
      (fun k => w k.1) (fun i => w i.1)
    · exact fun k => (hw k.1).le
    · exact fun i => (hw i.1).le
    · rw [sum_coe_sort, sum_coe_sort, hlayer_mass c, hlayer_mass (c + 1)]
    · intro S
      let Z : Finset V := S.map (Function.Embedding.subtype _)
      have hZ_sub : Z ⊆ layerSetL layer c := fun u hu => by
        obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp hu; exact k.2
      have hS_sum : (∑ k ∈ S, w k.1) = ∑ u ∈ Z, w u := by simp [Z]
      have hN_sum : (∑ i ∈ univ.filter (fun i : ↥(layerSetL layer (c + 1)) =>
            ∃ k ∈ S, A k.1 i.1), w i.1) = ∑ v ∈ fwdL A layer Z, w v := by
        refine sum_bij (fun i _ => i.1) ?_ (fun _ _ _ _ he => Subtype.ext he) ?_ (fun _ _ => rfl)
        · intro i hi
          obtain ⟨k, hkS, hki⟩ := (mem_filter.mp hi).2
          exact mem_fwdL.mpr ⟨k.1, Finset.mem_map.mpr ⟨k, hkS, rfl⟩, hki,
            (mem_layerSetL.mp i.2).trans (congrArg (· + 1) (mem_layerSetL.mp k.2).symm)⟩
        · intro v hv
          obtain ⟨u, huZ, huv, _⟩ := mem_fwdL.mp hv
          obtain ⟨k, hkS, rfl⟩ := Finset.mem_map.mp huZ
          have hlv : v ∈ layerSetL layer (c + 1) := fwdL_subset_next hZ_sub hv
          exact ⟨⟨v, hlv⟩, mem_filter.mpr ⟨mem_univ _, k, hkS, huv⟩, rfl⟩
      rw [hS_sum, hN_sum]
      exact hfwd_ge c Z hZ_sub
  choose Mc hMc_nn hMc_supp hMc_out hMc_in using hex_Mc
  let M : V → V → ℝ := fun u v =>
    if h1 : layer v = layer u + 1 then
      Mc (layer u) ⟨u, mem_layerSetL.mpr rfl⟩ ⟨v, mem_layerSetL.mpr h1⟩
    else 0
  have hM_nn (u v : V) : 0 ≤ M u v := by
    dsimp only [M]; split_ifs with h1; exact hMc_nn _ _ _; exact le_rfl
  have hM_supp (u v : V) (hne : M u v ≠ 0) : A u v ∧ layer v = layer u + 1 := by
    dsimp only [M] at hne
    split_ifs at hne with h1
    · exact ⟨hMc_supp _ _ _ hne, h1⟩
    · exact (hne rfl).elim
  have hM_out (u : V) : ∑ v, M u v = w u := by
    rw [← hMc_out (layer u) ⟨u, mem_layerSetL.mpr rfl⟩]
    rw [← sum_filter_add_sum_filter_not univ (fun v : V => layer v = layer u + 1)]
    have hzero : ∑ v ∈ univ.filter (fun v : V => ¬ layer v = layer u + 1), M u v = 0 :=
      sum_eq_zero fun v hv => by simp [M, (mem_filter.mp hv).2]
    rw [hzero, add_zero]
    refine sum_bij (fun v hv => ⟨v, mem_layerSetL.mpr (mem_filter.mp hv).2⟩)
      (fun _ _ => mem_univ _) (fun _ _ _ _ he => congrArg Subtype.val he)
      (fun v _ => ⟨v.1, mem_filter.mpr ⟨mem_univ _, mem_layerSetL.mp v.2⟩, Subtype.ext rfl⟩)
      (fun v hv => by simp [M, (mem_filter.mp hv).2])
  have hM_in (v : V) : ∑ u, M u v = w v := by
    have hcv : v ∈ layerSetL layer ((layer v - 1) + 1) := mem_layerSetL.mpr (by ring)
    rw [← hMc_in (layer v - 1) ⟨v, hcv⟩]
    rw [← sum_filter_add_sum_filter_not univ (fun u : V => layer u = layer v - 1)]
    have hzero : ∑ u ∈ univ.filter (fun u : V => ¬ layer u = layer v - 1), M u v = 0 := by
      refine sum_eq_zero fun u hu => ?_
      have hne : layer v ≠ layer u + 1 := fun he => (mem_filter.mp hu).2 (by rw [he]; ring)
      simp [M, hne]
    rw [hzero, add_zero]
    refine sum_bij (fun u hu => ⟨u, mem_layerSetL.mpr (mem_filter.mp hu).2⟩)
      (fun _ _ => mem_univ _) (fun _ _ _ _ he => congrArg Subtype.val he)
      (fun u _ => ⟨u.1, mem_filter.mpr ⟨mem_univ _, mem_layerSetL.mp u.2⟩, Subtype.ext rfl⟩)
      (fun u hu => ?_)
    have hMc_eq (c₁ c₂ : ZMod l) (hc : c₁ = c₂) (a₁ : ↥(layerSetL layer c₁))
        (a₂ : ↥(layerSetL layer c₂)) (ha : a₁.1 = a₂.1)
        (b₁ : ↥(layerSetL layer (c₁ + 1))) (b₂ : ↥(layerSetL layer (c₂ + 1))) (hb : b₁.1 = b₂.1) :
        Mc c₁ a₁ b₁ = Mc c₂ a₂ b₂ := by
      subst hc; rw [Subtype.ext ha, Subtype.ext hb]
    have hlu : layer u = layer v - 1 := (mem_filter.mp hu).2
    have hlv : layer v = layer u + 1 := by rw [hlu]; ring
    dsimp only [M]
    simp only [hlv, ↓reduceDIte]
    exact hMc_eq _ _ hlu _ _ rfl _ _ rfl
  let P : V → V → ℝ := fun u v => M u v / w u
  have hP_nn (u v : V) : 0 ≤ P u v := div_nonneg (hM_nn u v) (hw u).le
  have hP_row (u : V) : ∑ v, P u v = 1 := by
    dsimp only [P]; rw [← sum_div, hM_out u, div_self (hw u).ne']
  have hP_stat (v : V) : ∑ u, w u * P u v = w v := by
    have hterm (u : V) : w u * P u v = M u v := mul_div_cancel₀ _ (hw u).ne'
    simp_rw [hterm, hM_in v]
  have hP_supp (u v : V) (hne : P u v ≠ 0) : A u v ∧ layer v = layer u + 1 :=
    hM_supp u v (fun hz => hne (by simp [P, hz]))
  have hPpow_nn : ∀ t u v, 0 ≤ markovPow P t u v := by
    intro t
    induction t with
    | zero => intro u v; dsimp [markovPow]; split_ifs <;> norm_num
    | succ t ih => intro u v; exact sum_nonneg fun x _ => mul_nonneg (ih u x) (hP_nn x v)
  have hPpow_row : ∀ t u, ∑ v, markovPow P t u v = 1 := by
    intro t
    induction t with
    | zero =>
      intro u
      rw [sum_eq_single u]
      · simp [markovPow]
      · intro v _ hvu; simp [markovPow, Ne.symm hvu]
      · simp
    | succ t ih =>
      intro u
      simp only [markovPow]
      rw [sum_comm]
      have hterm (x : V) : ∑ v, markovPow P t u x * P x v = markovPow P t u x := by
        rw [← mul_sum, hP_row x, mul_one]
      simp_rw [hterm, ih u]
  have hPpow_stat : ∀ t v, ∑ u, w u * markovPow P t u v = w v := by
    intro t
    induction t with
    | zero =>
      intro v
      rw [sum_eq_single v]
      · simp [markovPow]
      · intro u _ huv; simp [markovPow, huv]
      · simp
    | succ t ih =>
      intro v
      simp only [markovPow, mul_sum]
      rw [sum_comm]
      have hterm (x : V) : ∑ u, w u * (markovPow P t u x * P x v) = w x * P x v := by
        have : ∑ u, w u * (markovPow P t u x * P x v) =
            (∑ u, w u * markovPow P t u x) * P x v := by
          rw [sum_mul]; exact sum_congr rfl fun u _ => by ring
        rw [this, ih x]
      simp_rw [hterm, hP_stat v]
  have hPpow_supp : ∀ t u v, markovPow P t u v ≠ 0 → v ∈ (fwdL A layer)^[t] {u} := by
    intro t
    induction t with
    | zero =>
      intro u v hne
      simp only [markovPow, iterate_zero, id_eq, mem_singleton] at hne ⊢
      by_contra hvu
      exact hne (by simp [Ne.symm hvu])
    | succ t ih =>
      intro u v hne
      rw [iterate_succ_apply']
      have hex : ∃ x : V, markovPow P t u x * P x v ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (sum_eq_zero fun x _ => hall x)
      obtain ⟨x, hx⟩ := hex
      have hx1 : x ∈ (fwdL A layer)^[t] {u} := ih u x (left_ne_zero_of_mul hx)
      obtain ⟨hxv, hlv⟩ := hP_supp x v (right_ne_zero_of_mul hx)
      exact mem_fwdL.mpr ⟨x, hx1, hxv, hlv⟩
  have hPpow_layer (t : ℕ) (u v : V) (hne : markovPow P t u v ≠ 0) :
      layer v = layer u + (t : ZMod l) := by
    have hv := hPpow_supp t u v hne
    have hsub := fwdL_iter_subset (A := A) (layer := layer) (c := layer u)
      (Z := {u}) (singleton_subset_iff.mpr (mem_layerSetL.mpr rfl)) t hv
    exact mem_layerSetL.mp hsub
  have hPpow_relPow (t : ℕ) (u v : V) (hne : markovPow P t u v ≠ 0) : RelPow A t u v := by
    obtain ⟨x, hx, hxv⟩ := fwdL_iter_relPow t v (hPpow_supp t u v hne)
    rwa [mem_singleton.mp hx] at hxv
  let Pq1 := markovPow P (q - 1)
  let Mq2 : V → V → ℝ := fun k i => w k * markovPow P (q - 2) k i
  let θ : V → V → ℝ := fun i j =>
    if isInternalSinkL A layer i then
      1 - ∑ y ∈ intInNbrL A layer i, Pq1 j y
    else 1
  let cond (i j : V) : Prop :=
    layer i = layer j + ((q - 1 : ℕ) : ZMod l) ∧ perp (RelPow A (q - 1)) i j
  let π : V × V × V → ℝ := fun t =>
    if cond t.1 t.2.1 then θ t.1 t.2.1 * w t.2.1 * Mq2 t.2.2 t.1 else 0
  let b (i : V) : ℝ := w i * p_w q A w (relSet H i) + charge π i (relSet H i)
  have hMq2_nn (k i : V) : 0 ≤ Mq2 k i := mul_nonneg (hw k).le (hPpow_nn (q - 2) k i)
  have hMq2_out (k : V) : ∑ i, Mq2 k i = w k := by
    dsimp only [Mq2]; rw [← mul_sum, hPpow_row (q - 2) k, mul_one]
  have hMq2_in (i : V) : ∑ k, Mq2 k i = w i := hPpow_stat (q - 2) i
  have hMq2_supp (k i : V) (hne : Mq2 k i ≠ 0) :
      i ∈ (fwdL A layer)^[q - 2] {k} ∧ RelPow A (q - 2) k i ∧
        layer i = layer k + ((q - 2 : ℕ) : ZMod l) := by
    have hpne : markovPow P (q - 2) k i ≠ 0 := right_ne_zero_of_mul hne
    exact ⟨hPpow_supp (q - 2) k i hpne, hPpow_relPow (q - 2) k i hpne,
      hPpow_layer (q - 2) k i hpne⟩
  have hθ_bounds (i j : V) : 0 ≤ θ i j ∧ θ i j ≤ 1 := by
    dsimp only [θ]
    split_ifs
    · have hsum_nn : 0 ≤ ∑ y ∈ intInNbrL A layer i, Pq1 j y :=
        sum_nonneg fun y _ => hPpow_nn (q - 1) j y
      have hsum_le : ∑ y ∈ intInNbrL A layer i, Pq1 j y ≤ 1 := by
        calc
          ∑ y ∈ intInNbrL A layer i, Pq1 j y ≤ ∑ y : V, Pq1 j y :=
            sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => hPpow_nn (q - 1) j y
          _ = 1 := hPpow_row (q - 1) j
      exact ⟨by linarith, by linarith⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hπ_nn (t : V × V × V) : 0 ≤ π t := by
    dsimp only [π]
    split_ifs
    · exact mul_nonneg (mul_nonneg (hθ_bounds _ _).1 (hw _).le) (hMq2_nn _ _)
    · exact le_rfl
  have hπ_supp (t : V × V × V) (hne : π t ≠ 0) : ConflictQ q A t := by
    obtain ⟨i, j, k⟩ := t
    dsimp only [π] at hne
    split_ifs at hne with hc
    · have hMne : Mq2 k i ≠ 0 := right_ne_zero_of_mul hne
      have hki : RelPow A (q - 2) k i := (hMq2_supp k i hMne).2.1
      have hij : i ≠ j := fun he => by
        rw [he] at hc
        exact zmod_add_nat_ne_self (l := l) (c := layer j) (a := q - 1)
          (by omega) (by omega) hc.1.symm
      exact ⟨hki, fun ⟨h1, _⟩ => hij h1⟩
    · exact (hne rfl).elim
  have hcond_notH {i j : V} (hc : cond i j) : ¬ H i j := by
    intro hij
    rcases (hH_iff i j).mp hij with ⟨_, hlj⟩ | hlj
    · have h1 := hc.1
      rw [hlj] at h1
      exact zmod_add_nat_ne_self (l := l) (c := layer i) (a := q - 1)
        (by omega) (by omega) h1.symm
    · have hq0 : layer i + (q : ZMod l) = layer i := by
        calc
          layer i + (q : ZMod l) = layer i + (1 + ((q - 1 : ℕ) : ZMod l)) := by
            congr 1
            simpa only [Nat.cast_add, Nat.cast_one] using
              congrArg (Nat.cast : ℕ → ZMod l) (show q = 1 + (q - 1) by omega)
          _ = (layer i + 1) + ((q - 1 : ℕ) : ZMod l) := by ring
          _ = layer j + ((q - 1 : ℕ) : ZMod l) := by rw [hlj]
          _ = layer i := hc.1.symm
      exact zmod_add_nat_ne_self (l := l) (c := layer i) (a := q) (by omega) (by omega) hq0
  have hcond_layer_k {i j k : V} (hc : cond i j) (hMne : Mq2 k i ≠ 0) :
      layer k = layer j + 1 := by
    have hli : layer i = layer k + ((q - 2 : ℕ) : ZMod l) := (hMq2_supp k i hMne).2.2
    have hq1 : ((q - 1 : ℕ) : ZMod l) = 1 + ((q - 2 : ℕ) : ZMod l) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        congrArg (Nat.cast : ℕ → ZMod l) (show q - 1 = 1 + (q - 2) by omega)
    have heq : layer k + ((q - 2 : ℕ) : ZMod l) = (layer j + 1) + ((q - 2 : ℕ) : ZMod l) := by
      rw [← hli, hc.1, hq1, add_assoc]
    exact add_right_cancel heq
  have hcharge_H : ∑ i, charge π i (relSet H i) = ∑ t, π t := by
    unfold charge
    rw [sum_comm]
    refine sum_congr rfl fun ⟨i, j, k⟩ _ => ?_
    rw [sum_add_distrib]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte, mem_relSet]
    by_cases hne : π (i, j, k) = 0
    · simp [hne]
    · have hc : cond i j := by by_contra hno; exact hne (by simp [π, hno])
      have hMne : Mq2 k i ≠ 0 := by
        dsimp only [π] at hne; simp only [hc, ↓reduceIte] at hne; exact right_ne_zero_of_mul hne
      have hnotHij : ¬ H i j := hcond_notH hc
      have hHjk : H j k := (hH_iff j k).mpr (Or.inr (hcond_layer_k hc hMne))
      simp [hnotHij, hHjk]
  -- Upward comparison (`H_i ⊆ L ⊆ U_i`).
  have hupward (i : V) (L : Finset V) (hHL : relSet H i ⊆ L)
      (hLU : L ⊆ relSet (perp (RelPow A (q - 1))) i) :
      b i ≤ w i * p_w q A w L + charge π i L := by
    let c := layer i
    let rIdx : ℕ := l - (q - 1)
    have hrIdx_zmod : c + (rIdx : ZMod l) = c - ((q - 1 : ℕ) : ZMod l) := by
      have h1 : (rIdx : ZMod l) + ((q - 1 : ℕ) : ZMod l) = 0 := by
        rw [← Nat.cast_add, show rIdx + (q - 1) = l by omega, ZMod.natCast_self]
      calc
        c + (rIdx : ZMod l) = c + (rIdx : ZMod l) + ((q - 1 : ℕ) : ZMod l) -
            ((q - 1 : ℕ) : ZMod l) := by ring
        _ = c + ((rIdx : ZMod l) + ((q - 1 : ℕ) : ZMod l)) - ((q - 1 : ℕ) : ZMod l) := by ring
        _ = c - ((q - 1 : ℕ) : ZMod l) := by rw [h1, add_zero]
    have hno_tail (u : V) (huL : u ∈ L) (s : ℕ) (hs1 : rIdx + 1 ≤ s) (hs2 : s < l) :
        layer u ≠ c + (s : ZMod l) := by
      intro hl
      have hperp := mem_relSet.mp (hLU huL)
      have hne : i ≠ u := fun he => by
        rw [← he] at hl
        exact zmod_add_nat_ne_self (l := l) (c := c) (a := s) (by omega) hs2 hl.symm
      have hls : layer i = layer u + ((l - s : ℕ) : ZMod l) := by
        rw [hl, add_assoc, ← Nat.cast_add, show s + (l - s) = l by omega, ZMod.natCast_self,
          add_zero]
      have hreach := h.reach_forward_steps (l - s) (by omega) u i hls
      exact (hperp.resolve_left hne) (relPow_mono h.refl (by omega : l - s + 1 ≤ q - 1) hreach)
    let E (s : ℕ) : Finset V := L ∩ layerSetL layer (c + (s : ZMod l))
    have hE_sub (s : ℕ) : E s ⊆ layerSetL layer (c + (s : ZMod l)) := inter_subset_right
    have hE_empty (s : ℕ) (hs1 : rIdx + 1 ≤ s) (hs2 : s < l) : E s = ∅ := by
      ext u
      simp only [E, mem_inter, mem_layerSetL, notMem_empty, iff_false, not_and]
      intro huL
      exact hno_tail u huL s hs1 hs2
    have hlayer_sum (X : Finset V) :
        ∑ u ∈ X, w u = ∑ s ∈ range l, ∑ u ∈ X ∩ layerSetL layer (c + (s : ZMod l)), w u := by
      have hpart : X = (range l).biUnion fun s => X ∩ layerSetL layer (c + (s : ZMod l)) := by
        ext u
        simp only [mem_biUnion, mem_range, mem_inter, mem_layerSetL]
        constructor
        · intro hu
          refine ⟨(layer u - c).val, ZMod.val_lt _, hu, ?_⟩
          rw [ZMod.natCast_zmod_val]; abel
        · rintro ⟨_, _, hu, _⟩; exact hu
      have hpw : ((range l : Finset ℕ) : Set ℕ).PairwiseDisjoint
          (fun s => X ∩ layerSetL layer (c + (s : ZMod l))) := by
        intro a ha b hb hab
        rw [mem_coe, mem_range] at ha hb
        exact (layerSetL_disjoint (zmod_add_nat_ne ha hb hab)).mono
          inter_subset_right inter_subset_right
      conv_lhs => rw [hpart]
      rw [sum_biUnion hpw]
    have hbd_lower (d : ℕ) (hd1 : 1 ≤ d) (hdq : d ≤ q - 1) :
        (d : ℝ) * m - (∑ s ∈ Icc (l - d) (l - 1), ∑ u ∈ E s, w u) +
            ((∑ u ∈ (relImage (RelPow A d) L ∩ layerSetL layer c), w u) -
              ∑ u ∈ L ∩ layerSetL layer c, w u) ≤
          (∑ u ∈ relImage (RelPow A d) L, w u) - ∑ u ∈ L, w u := by
      rw [hlayer_sum (relImage (RelPow A d) L), hlayer_sum L, ← sum_sub_distrib]
      let g (s : ℕ) : ℝ :=
        (∑ u ∈ relImage (RelPow A d) L ∩ layerSetL layer (c + (s : ZMod l)), w u) -
          ∑ u ∈ L ∩ layerSetL layer (c + (s : ZMod l)), w u
      have hsplit_range : range l = insert 0 (insert 1 (Icc 2 (d + 1) ∪ Icc (d + 2) (l - 1))) := by
        ext s; simp only [mem_range, mem_insert, mem_union, mem_Icc]; omega
      have hg1 : 0 ≤ g 1 := by
        have hsub : L ∩ layerSetL layer (c + ((1 : ℕ) : ZMod l)) ⊆
            relImage (RelPow A d) L ∩ layerSetL layer (c + ((1 : ℕ) : ZMod l)) :=
          subset_inter (inter_subset_left.trans (subset_relImage_of_refl (relPow_refl h.refl d) L))
            inter_subset_right
        exact sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => (hw u).le)
      have hg_mid (s : ℕ) (hs : s ∈ Icc 2 (d + 1)) : m - ∑ u ∈ E s, w u ≤ g s := by
        rw [mem_Icc] at hs
        have hfull : relImage (RelPow A d) L ∩ layerSetL layer (c + (s : ZMod l)) =
            layerSetL layer (c + (s : ZMod l)) := by
          refine inter_eq_right.mpr fun v hv => ?_
          have hv_img : v ∈ relImage (RelPow A d) (relSet H i) := by
            rw [hHi_img_pow i d hd1]
            exact mem_union_right _ (mem_biUnion.mpr ⟨s, mem_Icc.mpr ⟨by omega, hs.2⟩, hv⟩)
          exact relImage_subset_mono hHL hv_img
        dsimp only [g, E]
        rw [hfull, hlayer_mass]
      have hg_hi (s : ℕ) (hs : s ∈ Icc (d + 2) (l - 1)) :
          (∑ u ∈ E (s - d), w u) - ∑ u ∈ E s, w u ≤ g s := by
        rw [mem_Icc] at hs
        have hsub : (fwdL A layer)^[d] (E (s - d)) ⊆
            relImage (RelPow A d) L ∩ layerSetL layer (c + (s : ZMod l)) := by
          intro v hv
          refine mem_inter.mpr ⟨?_, ?_⟩
          · obtain ⟨u, huE, huv⟩ := fwdL_iter_relPow d v hv
            exact image_mem_iff.mpr ⟨u, (mem_inter.mp huE).1, huv⟩
          · have h1 := fwdL_iter_subset (hE_sub (s - d)) d hv
            rwa [add_assoc, ← Nat.cast_add, show s - d + d = s by omega] at h1
        have hle1 : ∑ u ∈ E (s - d), w u ≤ ∑ u ∈ (fwdL A layer)^[d] (E (s - d)), w u :=
          hfwd_iter_ge d _ _ (hE_sub (s - d))
        have hle2 := sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => (hw u).le
        dsimp only [g, E]
        linarith
      have htel_sum : (∑ s ∈ Icc 2 (d + 1), (m - ∑ u ∈ E s, w u)) +
          (∑ s ∈ Icc (d + 2) (l - 1), ((∑ u ∈ E (s - d), w u) - ∑ u ∈ E s, w u)) =
          (d : ℝ) * m - ∑ s ∈ Icc (l - d) (l - 1), ∑ u ∈ E s, w u := by
        rw [sum_sub_distrib, sum_sub_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul,
          show d + 1 + 1 - 2 = d by omega]
        have hshift : ∑ s ∈ Icc (d + 2) (l - 1), ∑ u ∈ E (s - d), w u =
            ∑ u ∈ Icc 2 (l - 1 - d), ∑ x ∈ E u, w x := by
          refine sum_bij (fun s _ => s - d) (fun s hs => ?_) (fun a ha b hb he => ?_)
            (fun u hu => ?_) (fun _ _ => rfl)
          · rw [mem_Icc] at hs ⊢; omega
          · rw [mem_Icc] at ha hb; omega
          · rw [mem_Icc] at hu
            exact ⟨u + d, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        have hjoin1 : (∑ s ∈ Icc 2 (d + 1), ∑ u ∈ E s, w u) +
            ∑ s ∈ Icc (d + 2) (l - 1), ∑ u ∈ E s, w u =
            ∑ s ∈ Icc 2 (l - 1), ∑ u ∈ E s, w u := by
          rw [← sum_union (disjoint_left.mpr fun s h1 h2 => by
            rw [mem_Icc] at h1 h2; omega)]
          refine sum_congr ?_ fun _ _ => rfl
          ext s; simp only [mem_union, mem_Icc]; omega
        have hjoin2 : (∑ s ∈ Icc 2 (l - 1 - d), ∑ u ∈ E s, w u) +
            ∑ s ∈ Icc (l - d) (l - 1), ∑ u ∈ E s, w u =
            ∑ s ∈ Icc 2 (l - 1), ∑ u ∈ E s, w u := by
          rw [← sum_union (disjoint_left.mpr fun s h1 h2 => by
            rw [mem_Icc] at h1 h2; omega)]
          refine sum_congr ?_ fun _ _ => rfl
          ext s; simp only [mem_union, mem_Icc]; omega
        rw [hshift]
        linarith
      have hdisj_mid : Disjoint (Icc 2 (d + 1)) (Icc (d + 2) (l - 1)) :=
        disjoint_left.mpr fun s h1 h2 => by rw [mem_Icc] at h1 h2; omega
      have hnot0 : 0 ∉ insert 1 (Icc 2 (d + 1) ∪ Icc (d + 2) (l - 1)) := by
        simp only [mem_insert, mem_union, mem_Icc]; omega
      have hnot1 : 1 ∉ Icc 2 (d + 1) ∪ Icc (d + 2) (l - 1) := by
        simp only [mem_union, mem_Icc]; omega
      change _ ≤ ∑ s ∈ range l, g s
      rw [hsplit_range, sum_insert hnot0, sum_insert hnot1, sum_union hdisj_mid]
      have hmid_le : ∑ s ∈ Icc 2 (d + 1), (m - ∑ u ∈ E s, w u) ≤ ∑ s ∈ Icc 2 (d + 1), g s :=
        sum_le_sum hg_mid
      have hhi_le : ∑ s ∈ Icc (d + 2) (l - 1), ((∑ u ∈ E (s - d), w u) - ∑ u ∈ E s, w u) ≤
          ∑ s ∈ Icc (d + 2) (l - 1), g s := sum_le_sum hg_hi
      have hg0 : g 0 = (∑ u ∈ relImage (RelPow A d) L ∩ layerSetL layer c, w u) -
          ∑ u ∈ L ∩ layerSetL layer c, w u := by simp [g]
      linarith
    have hpot_L : p_w q A w (relSet H i) - (∑ u ∈ E rIdx, w u) +
        ∑ u ∈ (fwdL A layer)^[q - 1] (E rIdx) \ (L ∩ layerSetL layer c), w u ≤ p_w q A w L := by
      rw [hpot_H i]
      unfold p_w
      have hrange_split : range q = insert 0 (insert (q - 1) (Icc 1 (q - 2))) := by
        ext d; simp only [mem_range, mem_insert, mem_Icc]; omega
      have h0_term : (∑ u ∈ relImage (RelPow A 0) L, w u) - ∑ u ∈ L, w u = 0 := by
        rw [relImage_zero, sub_self]
      have hmid_term (d : ℕ) (hd : d ∈ Icc 1 (q - 2)) :
          (d : ℝ) * m ≤ (∑ u ∈ relImage (RelPow A d) L, w u) - ∑ u ∈ L, w u := by
        rw [mem_Icc] at hd
        have hb := hbd_lower d hd.1 (by omega)
        have htail0 : ∑ s ∈ Icc (l - d) (l - 1), ∑ u ∈ E s, w u = 0 :=
          sum_eq_zero fun s hs => by
            rw [mem_Icc] at hs
            rw [hE_empty s (by omega) (by omega), sum_empty]
        have h0nn : 0 ≤ (∑ u ∈ relImage (RelPow A d) L ∩ layerSetL layer c, w u) -
            ∑ u ∈ L ∩ layerSetL layer c, w u :=
          sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg
            (subset_inter
              (inter_subset_left.trans (subset_relImage_of_refl (relPow_refl h.refl d) L))
              inter_subset_right)
            fun u _ _ => (hw u).le)
        linarith
      have hlast_term : ((q - 1 : ℕ) : ℝ) * m - (∑ u ∈ E rIdx, w u) +
          ∑ u ∈ (fwdL A layer)^[q - 1] (E rIdx) \ (L ∩ layerSetL layer c), w u ≤
          (∑ u ∈ relImage (RelPow A (q - 1)) L, w u) - ∑ u ∈ L, w u := by
        have hb := hbd_lower (q - 1) (by omega) le_rfl
        have htail : ∑ s ∈ Icc (l - (q - 1)) (l - 1), ∑ u ∈ E s, w u = ∑ u ∈ E rIdx, w u := by
          have hIcc : Icc (l - (q - 1)) (l - 1) = insert rIdx (Icc (rIdx + 1) (l - 1)) := by
            ext s; simp only [mem_Icc, mem_insert, rIdx]; omega
          rw [hIcc, sum_insert (by simp only [mem_Icc]; omega)]
          have hrest : ∑ s ∈ Icc (rIdx + 1) (l - 1), ∑ u ∈ E s, w u = 0 :=
            sum_eq_zero fun s hs => by
              rw [mem_Icc] at hs
              rw [hE_empty s hs.1 (by omega), sum_empty]
          rw [hrest, add_zero]
        have hsub0 : (L ∩ layerSetL layer c) ∪
            ((fwdL A layer)^[q - 1] (E rIdx) \ (L ∩ layerSetL layer c)) ⊆
            relImage (RelPow A (q - 1)) L ∩ layerSetL layer c := by
          intro v hv
          rcases mem_union.mp hv with hv1 | hv2
          · exact mem_inter.mpr ⟨subset_relImage_of_refl (relPow_refl h.refl (q - 1)) L
              (mem_inter.mp hv1).1, (mem_inter.mp hv1).2⟩
          · have hvJ := (mem_sdiff.mp hv2).1
            refine mem_inter.mpr ⟨?_, ?_⟩
            · obtain ⟨u, huE, huv⟩ := fwdL_iter_relPow (q - 1) v hvJ
              exact image_mem_iff.mpr ⟨u, (mem_inter.mp huE).1, huv⟩
            · have h1 := fwdL_iter_subset (hE_sub rIdx) (q - 1) hvJ
              rwa [add_assoc, ← Nat.cast_add, show rIdx + (q - 1) = l by omega,
                ZMod.natCast_self, add_zero] at h1
        have hle0 := sum_le_sum_of_subset_of_nonneg hsub0 fun u _ _ => (hw u).le
        rw [sum_union disjoint_sdiff_self_right] at hle0
        linarith
      rw [hrange_split, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
        sum_insert (by simp only [mem_Icc]; omega), h0_term, zero_add]
      have hmid_sum : ∑ d ∈ Icc 1 (q - 2), (d : ℝ) * m ≤
          ∑ d ∈ Icc 1 (q - 2),
            ((∑ u ∈ relImage (RelPow A d) L, w u) - ∑ u ∈ L, w u) := sum_le_sum hmid_term
      have hsum_d : ((q - 1 : ℕ) : ℝ) * m + ∑ d ∈ Icc 1 (q - 2), (d : ℝ) * m =
          ((q : ℝ) * ((q : ℝ) - 1) / 2) * m := by
        rw [← sum_mul]
        have h1 : ((q - 1 : ℕ) : ℝ) + ∑ d ∈ Icc 1 (q - 2), (d : ℝ) =
            ∑ d ∈ range q, (d : ℝ) := by
          rw [hrange_split, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
            sum_insert (by simp only [mem_Icc]; omega)]
          simp
        rw [← add_mul, h1, hsum_range_nat]
      linarith
    have hchg_diff : charge π i L - charge π i (relSet H i) =
        w i * ∑ j ∈ E rIdx, θ i j * w j := by
      unfold charge
      rw [← sum_sub_distrib]
      have hterm (t : V × V × V) :
          ((if i = t.1 then if t.2.1 ∈ L then π t else 0 else 0) +
            (if i = t.2.1 then if t.2.2 ∈ L then π t else 0 else 0)) -
          ((if i = t.1 then if t.2.1 ∈ relSet H i then π t else 0 else 0) +
            (if i = t.2.1 then if t.2.2 ∈ relSet H i then π t else 0 else 0)) =
          if i = t.1 ∧ t.2.1 ∈ E rIdx then θ i t.2.1 * w t.2.1 * Mq2 t.2.2 i else 0 := by
        obtain ⟨a, j, k⟩ := t
        have hsec : (if i = j then if k ∈ L then π (a, j, k) else 0 else 0) =
            (if i = j then if k ∈ relSet H i then π (a, j, k) else 0 else 0) := by
          by_cases hij : i = j
          · subst hij
            by_cases hπ0 : π (a, i, k) = 0
            · simp [hπ0]
            · have hc : cond a i := by by_contra hno; exact hπ0 (by simp [π, hno])
              have hMne : Mq2 k a ≠ 0 := by
                dsimp only [π] at hπ0; simp only [hc, ↓reduceIte] at hπ0
                exact right_ne_zero_of_mul hπ0
              have hkH : k ∈ relSet H i :=
                mem_relSet.mpr ((hH_iff i k).mpr (Or.inr (hcond_layer_k hc hMne)))
              simp [hkH, hHL hkH]
          · simp [hij]
        have hcancel (x y z : ℝ) : (x + z) - (y + z) = x - y := by ring
        rw [hsec, hcancel]
        by_cases hia : i = a
        · subst hia
          by_cases hjE : j ∈ E rIdx
          · have hjL : j ∈ L := (mem_inter.mp hjE).1
            have hjl : layer i = layer j + ((q - 1 : ℕ) : ZMod l) := by
              have h1 := mem_layerSetL.mp (mem_inter.mp hjE).2
              rw [h1, hrIdx_zmod]; ring
            have hjU : perp (RelPow A (q - 1)) i j := mem_relSet.mp (hLU hjL)
            have hcond : cond i j := ⟨hjl, hjU⟩
            have hjnotH : j ∉ relSet H i := fun hjH => hcond_notH hcond (mem_relSet.mp hjH)
            simp [hjL, hjnotH, hjE, π, hcond]
          · by_cases hjL : j ∈ L
            · by_cases hc : cond i j
              · exfalso
                have hjl : layer j = c + (rIdx : ZMod l) := by
                  rw [hrIdx_zmod]; dsimp only [c]; rw [hc.1]; ring
                exact hjE (mem_inter.mpr ⟨hjL, mem_layerSetL.mpr hjl⟩)
              · simp [hjL, hjE, π, hc]
            · have hjnotH : j ∉ relSet H i := fun h' => hjL (hHL h')
              simp [hjL, hjnotH, hjE]
        · simp [hia]
      simp_rw [hterm]
      simp_rw [Fintype.sum_prod_type]
      simp only [ite_and]
      rw [sum_eq_single i]
      · simp only [↓reduceIte]
        rw [mul_sum, show (∑ j ∈ E rIdx, w i * (θ i j * w j)) =
            ∑ j : V, if j ∈ E rIdx then w i * (θ i j * w j) else 0 by simp]
        refine sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ E rIdx
        · simp only [hj, ↓reduceIte, ← mul_sum, hMq2_in i]; ring
        · simp [hj]
      · intro a _ hne; simp [Ne.symm hne]
      · simp
    have hθ_cover : (∑ j ∈ E rIdx, w j) - (∑ j ∈ E rIdx, θ i j * w j) ≤
        ∑ u ∈ (fwdL A layer)^[q - 1] (E rIdx) \ (L ∩ layerSetL layer c), w u := by
      by_cases hsink : isInternalSinkL A layer i
      · have hsub_in : (fwdL A layer)^[q - 1] (E rIdx) ∩ intInNbrL A layer i ⊆
            (fwdL A layer)^[q - 1] (E rIdx) \ (L ∩ layerSetL layer c) := by
          intro y hy
          obtain ⟨hyJ, hyIn⟩ := mem_inter.mp hy
          obtain ⟨hyi, _⟩ := mem_intInNbrL.mp hyIn
          refine mem_sdiff.mpr ⟨hyJ, fun hyL => ?_⟩
          have hperp := mem_relSet.mp (hLU (mem_inter.mp hyL).1)
          have hret : RelPow A (q - 1) y i :=
            relPow_mono h.refl (by omega : 1 ≤ q - 1) ((relPow_one y i).mpr hyi.1)
          exact (hperp.resolve_left hyi.2.symm) hret
        have hLHS : (∑ j ∈ E rIdx, w j) - (∑ j ∈ E rIdx, θ i j * w j) =
            ∑ j ∈ E rIdx, ∑ y ∈ intInNbrL A layer i, w j * Pq1 j y := by
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun j _ => ?_
          dsimp only [θ]
          simp only [hsink, ↓reduceIte]
          rw [sub_mul, one_mul, sub_sub_cancel, mul_comm, mul_sum]
        rw [hLHS, sum_comm]
        have hrestrict : ∑ y ∈ intInNbrL A layer i, ∑ j ∈ E rIdx, w j * Pq1 j y =
            ∑ y ∈ (fwdL A layer)^[q - 1] (E rIdx) ∩ intInNbrL A layer i,
              ∑ j ∈ E rIdx, w j * Pq1 j y := by
          symm
          refine sum_subset inter_subset_right fun y hyIn hyNot => ?_
          refine sum_eq_zero fun j hjE => ?_
          by_contra hne
          have hpne : Pq1 j y ≠ 0 := right_ne_zero_of_mul hne
          have hyJ : y ∈ (fwdL A layer)^[q - 1] (E rIdx) :=
            fwdL_iter_mono (singleton_subset_iff.mpr hjE) (q - 1) (hPpow_supp (q - 1) j y hpne)
          exact hyNot (mem_inter.mpr ⟨hyJ, hyIn⟩)
        rw [hrestrict]
        calc
          ∑ y ∈ (fwdL A layer)^[q - 1] (E rIdx) ∩ intInNbrL A layer i,
              ∑ j ∈ E rIdx, w j * Pq1 j y
              ≤ ∑ y ∈ (fwdL A layer)^[q - 1] (E rIdx) ∩ intInNbrL A layer i, w y := by
                refine sum_le_sum fun y _ => ?_
                rw [← hPpow_stat (q - 1) y]
                exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
                  fun j _ _ => mul_nonneg (hw j).le (hPpow_nn (q - 1) j y)
          _ ≤ ∑ u ∈ (fwdL A layer)^[q - 1] (E rIdx) \ (L ∩ layerSetL layer c), w u :=
                sum_le_sum_of_subset_of_nonneg hsub_in fun u _ _ => (hw u).le
      · have h0 : (∑ j ∈ E rIdx, w j) - (∑ j ∈ E rIdx, θ i j * w j) = 0 := by
          have : ∀ j ∈ E rIdx, θ i j * w j = w j := fun j _ => by simp [θ, hsink]
          rw [sum_congr rfl this, sub_self]
        rw [h0]
        exact sum_nonneg fun u _ => (hw u).le
    dsimp only [b]
    have hmul := mul_le_mul_of_nonneg_left (by linarith : p_w q A w (relSet H i) -
      ∑ j ∈ E rIdx, θ i j * w j ≤ p_w q A w L) (hw i).le
    linarith
  -- Downward comparison (`A_j ⊆ S ⊆ H_j`).
  have hdownward (j : V) (S : Finset V) (hAS : relSet A j ⊆ S) (hSH : S ⊆ relSet H j) :
      b j ≤ w j * p_w q A w S + charge π j S := by
    let cj := layer j
    let L : Finset V := S ∩ layerSetL layer (cj + 1)
    have hL_sub : L ⊆ layerSetL layer (cj + 1) := inter_subset_right
    have hTj_sub_S : relSet T j ⊆ S := fun u hu => hAS (mem_relSet.mpr (mem_relSet.mp hu).1)
    have hS_eq : S = relSet T j ∪ L := by
      ext u
      simp only [mem_union, L, mem_inter, mem_layerSetL]
      constructor
      · intro huS
        have huH := hSH huS
        rw [hHi_eq] at huH
        rcases mem_union.mp huH with huT | hu1
        · exact Or.inl huT
        · exact Or.inr ⟨huS, mem_layerSetL.mp hu1⟩
      · rintro (huT | ⟨huS, _⟩)
        · exact hTj_sub_S huT
        · exact huS
    have hfwdj_sub : fwdL A layer {j} ⊆ L := by
      intro k hk
      obtain ⟨u, hu, huk, hlk⟩ := mem_fwdL.mp hk
      rw [mem_singleton.mp hu] at huk hlk
      exact mem_inter.mpr ⟨hAS (mem_relSet.mpr huk), mem_layerSetL.mpr hlk⟩
    let Ld (d : ℕ) : Finset V := (fwdL A layer)^[d] L
    let ad (d : ℕ) : ℝ := ∑ u ∈ Ld d, w u
    have hLd_sub (d : ℕ) : Ld d ⊆ layerSetL layer (cj + ((d + 1 : ℕ) : ZMod l)) := by
      have h1 := fwdL_iter_subset (A := A) hL_sub d
      rwa [add_assoc, show (1 : ZMod l) + (d : ZMod l) = ((d + 1 : ℕ) : ZMod l) by
        push_cast; ring] at h1
    have had_ge (d : ℕ) : ad 0 ≤ ad d := hfwd_iter_ge d (cj + 1) L hL_sub
    have hS_img_pow : ∀ d : ℕ, 1 ≤ d →
        relImage (RelPow A d) S =
          relSet T j ∪ (Icc 1 d).biUnion (fun s => layerSetL layer (cj + (s : ZMod l))) ∪
            Ld d := by
      intro d hd
      induction d, hd using Nat.le_induction with
      | base =>
        have h1 : RelPow A 1 = A := funext fun u => funext fun v => propext (relPow_one u v)
        rw [h1, hS_eq, relImage_union_eq, hTi_img1]
        ext v
        simp only [mem_union, mem_biUnion, mem_Icc, image_mem_iff, Ld, iterate_one, mem_fwdL,
          mem_layerSetL]
        constructor
        · rintro ((hvT | hv1) | ⟨u, huL, huv⟩)
          · exact Or.inl (Or.inl hvT)
          · exact Or.inl (Or.inr ⟨1, ⟨le_rfl, le_rfl⟩, by simpa using hv1⟩)
          · rcases h.edge_layer u v huv with hsame | hnext
            · exact Or.inl (Or.inr ⟨1, ⟨le_rfl, le_rfl⟩, by
                simpa using hsame.trans (mem_layerSetL.mp (hL_sub huL))⟩)
            · exact Or.inr ⟨u, huL, huv, hnext⟩
        · rintro ((hvT | ⟨s, ⟨hs1, hs2⟩, hlv⟩) | ⟨u, huL, huv, _⟩)
          · exact Or.inl (Or.inl hvT)
          · have hs : s = 1 := by omega
            subst hs; exact Or.inl (Or.inr (by simpa using hlv))
          · exact Or.inr ⟨u, huL, huv⟩
      | succ k hk ih =>
        have hcomp : RelPow A (k + 1) = CompRel (RelPow A k) A := rfl
        rw [hcomp, relImage_comp_eq, ih, relImage_union_eq, relImage_union_eq, hTi_img1]
        ext v
        simp only [mem_union, mem_biUnion, mem_Icc, image_mem_iff, Ld, iterate_succ_apply',
          mem_fwdL, mem_layerSetL]
        constructor
        · rintro (((hvT | hv1) | ⟨u, ⟨s, ⟨hs1, hsk⟩, hlu⟩, huv⟩) | ⟨u, huLk, huv⟩)
          · exact Or.inl (Or.inl hvT)
          · exact Or.inl (Or.inr ⟨1, ⟨le_rfl, by omega⟩, by simpa using hv1⟩)
          · rcases h.edge_layer u v huv with hsame | hnext
            · exact Or.inl (Or.inr ⟨s, ⟨hs1, by omega⟩, hsame.trans hlu⟩)
            · exact Or.inl (Or.inr ⟨s + 1, ⟨by omega, by omega⟩,
                by rw [hnext, hlu, Nat.cast_succ, add_assoc]⟩)
          · rcases h.edge_layer u v huv with hsame | hnext
            · exact Or.inl (Or.inr ⟨k + 1, ⟨by omega, le_rfl⟩,
                hsame.trans (mem_layerSetL.mp (hLd_sub k huLk))⟩)
            · exact Or.inr ⟨u, huLk, huv, hnext⟩
        · rintro ((hvT | ⟨s, ⟨hs1, hsk⟩, hlv⟩) | ⟨u, huLk, huv, _⟩)
          · exact Or.inl (Or.inl (Or.inl hvT))
          · by_cases hs1' : s = 1
            · subst hs1'; exact Or.inl (Or.inl (Or.inr (by simpa using hlv)))
            · obtain ⟨u, hlu, hu_sink⟩ := h.exists_sink_in_layer (cj + ((s - 1 : ℕ) : ZMod l))
              refine Or.inl (Or.inr ⟨u, ⟨s - 1, ⟨by omega, by omega⟩, hlu⟩,
                h.sink_hits_next u v hu_sink ?_⟩)
              rw [hlv, hlu, add_assoc]
              have : ((s - 1 : ℕ) : ZMod l) + 1 = (s : ZMod l) := by
                simpa only [Nat.cast_add, Nat.cast_one] using
                  congrArg (Nat.cast : ℕ → ZMod l) (show s - 1 + 1 = s by omega)
              rw [this]
          · exact Or.inr ⟨u, huLk, huv⟩
    have hpot_diff : p_w q A w S - p_w q A w (relSet H j) =
        ∑ d ∈ Icc 1 (q - 1), (ad d - ad 0) := by
      have hS_mass : ∑ u ∈ S, w u = (∑ u ∈ relSet T j, w u) + ad 0 := by
        have hne : layer j ≠ cj + 1 := by
          simpa [cj] using (zmod_add_nat_ne_self (l := l) (c := cj) (a := 1)
            (by omega) (by omega)).symm
        rw [hS_eq, sum_union ((layerSetL_disjoint hne).mono (hTi_sub j) hL_sub)]
        rfl
      have hS_bd (d : ℕ) (hd1 : 1 ≤ d) (hdq : d ≤ q - 1) :
          (∑ u ∈ relImage (RelPow A d) S, w u) - ∑ u ∈ S, w u = (d : ℝ) * m + (ad d - ad 0) := by
        rw [hS_img_pow d hd1]
        have hd_T_U : Disjoint (relSet T j)
            ((Icc 1 d).biUnion fun s => layerSetL layer (cj + (s : ZMod l))) := by
          refine disjoint_left.mpr fun v hvT hvU => ?_
          have hvj := mem_layerSetL.mp (hTi_sub j hvT)
          obtain ⟨s, hs, hvs⟩ := mem_biUnion.mp hvU
          rw [mem_Icc] at hs
          exact zmod_add_nat_ne_self (l := l) (c := cj) (a := s) (by omega) (by omega)
            ((mem_layerSetL.mp hvs).symm.trans hvj)
        have hd_TU_Ld : Disjoint
            (relSet T j ∪ (Icc 1 d).biUnion fun s => layerSetL layer (cj + (s : ZMod l)))
            (Ld d) := by
          refine disjoint_union_left.mpr ⟨?_, ?_⟩
          · exact (layerSetL_disjoint (zmod_add_nat_ne_self (l := l) (c := cj) (a := d + 1)
              (by omega) (by omega)).symm).mono (hTi_sub j) (hLd_sub d)
          · refine disjoint_left.mpr fun v hvU hvL => ?_
            obtain ⟨s, hs, hvs⟩ := mem_biUnion.mp hvU
            rw [mem_Icc] at hs
            exact zmod_add_nat_ne (l := l) (c := cj) (by omega) (by omega) (by omega : s ≠ d + 1)
              ((mem_layerSetL.mp hvs).symm.trans (mem_layerSetL.mp (hLd_sub d hvL)))
        have hpw : ((Icc 1 d : Finset ℕ) : Set ℕ).PairwiseDisjoint
            (fun s => layerSetL layer (cj + (s : ZMod l))) := by
          intro a ha b hb hab
          rw [mem_coe, mem_Icc] at ha hb
          exact layerSetL_disjoint (zmod_add_nat_ne (by omega) (by omega) hab)
        rw [sum_union hd_TU_Ld, sum_union hd_T_U, sum_biUnion hpw, hS_mass]
        have hcongr : ∑ s ∈ Icc 1 d, ∑ v ∈ layerSetL layer (cj + (s : ZMod l)), w v =
            ∑ _s ∈ Icc 1 d, m := sum_congr rfl fun s _ => hlayer_mass _
        rw [hcongr, sum_const, Nat.card_Icc, nsmul_eq_mul, show d + 1 - 1 = d by omega]
        dsimp only [ad]
        ring
      rw [hpot_H j]
      unfold p_w
      have hrange : range q = insert 0 (Icc 1 (q - 1)) := by
        ext d; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hrange, sum_insert (by simp only [mem_Icc]; omega), relImage_zero, sub_self, zero_add]
      have hcongr : ∑ d ∈ Icc 1 (q - 1),
          ((∑ u ∈ relImage (RelPow A d) S, w u) - ∑ u ∈ S, w u) =
          ∑ d ∈ Icc 1 (q - 1), ((d : ℝ) * m + (ad d - ad 0)) :=
        sum_congr rfl fun d hd => hS_bd d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
      rw [hcongr, sum_add_distrib, ← sum_mul]
      have hsum_d : ∑ d ∈ Icc 1 (q - 1), (d : ℝ) = (q : ℝ) * ((q : ℝ) - 1) / 2 := by
        rw [← hsum_range_nat q, hrange, sum_insert (by simp only [mem_Icc]; omega)]
        simp
      rw [hsum_d]
      ring
    let c0 : ZMod l := cj + ((q - 1 : ℕ) : ZMod l)
    have hchg_loss_le : charge π j (relSet H j) - charge π j S ≤
        w j * ∑ k ∈ layerSetL layer (cj + 1) \ L, ∑ i ∈ layerSetL layer c0, θ i j * Mq2 k i := by
      have hchg_eq : charge π j (relSet H j) - charge π j S =
          ∑ k ∈ layerSetL layer (cj + 1) \ L, ∑ i : V, π (i, j, k) := by
        unfold charge
        rw [← sum_sub_distrib]
        have hterm (t : V × V × V) :
            ((if j = t.1 then if t.2.1 ∈ relSet H j then π t else 0 else 0) +
              (if j = t.2.1 then if t.2.2 ∈ relSet H j then π t else 0 else 0)) -
            ((if j = t.1 then if t.2.1 ∈ S then π t else 0 else 0) +
              (if j = t.2.1 then if t.2.2 ∈ S then π t else 0 else 0)) =
            if j = t.2.1 ∧ t.2.2 ∈ layerSetL layer (cj + 1) \ L then π t else 0 := by
          obtain ⟨i, u, k⟩ := t
          have hzero_fst (X : Finset V) (hXH : X ⊆ relSet H j) :
              (if j = i then if u ∈ X then π (i, u, k) else 0 else 0) = 0 := by
            by_cases hji : j = i
            · subst hji
              by_cases hπ0 : π (j, u, k) = 0
              · simp [hπ0]
              · have hc : cond j u := by by_contra hno; exact hπ0 (by simp [π, hno])
                have hu_notX : u ∉ X := fun huX => hcond_notH hc (mem_relSet.mp (hXH huX))
                simp [hu_notX]
            · simp [hji]
          rw [hzero_fst _ Subset.rfl, hzero_fst S hSH, zero_add, zero_add]
          by_cases hju : j = u
          · subst hju
            by_cases hk : k ∈ layerSetL layer (cj + 1) \ L
            · have hk1 : k ∈ layerSetL layer (cj + 1) := (mem_sdiff.mp hk).1
              have hkH : k ∈ relSet H j := by rw [hHi_eq]; exact mem_union_right _ hk1
              have hknotS : k ∉ S := fun hkS => (mem_sdiff.mp hk).2 (mem_inter.mpr ⟨hkS, hk1⟩)
              simp [hk, hkH, hknotS]
            · by_cases hπ0 : π (i, j, k) = 0
              · simp [hk, hπ0]
              · have hc : cond i j := by by_contra hno; exact hπ0 (by simp [π, hno])
                have hMne : Mq2 k i ≠ 0 := by
                  dsimp only [π] at hπ0; simp only [hc, ↓reduceIte] at hπ0
                  exact right_ne_zero_of_mul hπ0
                have hk1 : k ∈ layerSetL layer (cj + 1) :=
                  mem_layerSetL.mpr (hcond_layer_k hc hMne)
                have hkL : k ∈ L := by
                  by_contra hno; exact hk (mem_sdiff.mpr ⟨hk1, hno⟩)
                have hkS : k ∈ S := (mem_inter.mp hkL).1
                have hkH : k ∈ relSet H j := hSH hkS
                simp [hk, hkH, hkS]
          · simp [hju]
        simp_rw [hterm, Fintype.sum_prod_type]
        simp only [ite_and]
        conv_lhs =>
          arg 2; ext i
          rw [sum_eq_single j (fun u _ hne => by simp [Ne.symm hne]) (by simp)]
        simp only [↓reduceIte]
        rw [sum_comm]
        rw [show (∑ k : V, ∑ i : V, if k ∈ layerSetL layer (cj + 1) \ L then π (i, j, k) else 0) =
            ∑ k : V, if k ∈ layerSetL layer (cj + 1) \ L then ∑ i : V, π (i, j, k) else 0 from
          sum_congr rfl fun k _ => by split_ifs <;> simp]
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ => rfl
        ext k; simp
      rw [hchg_eq, mul_sum]
      refine sum_le_sum fun k _ => ?_
      rw [mul_sum]
      have hsupp_i : ∑ i : V, π (i, j, k) = ∑ i ∈ layerSetL layer c0, π (i, j, k) := by
        symm
        refine sum_subset (subset_univ _) fun i _ hiNot => ?_
        by_contra hne
        have hc : cond i j := by by_contra hno; exact hne (by simp [π, hno])
        exact hiNot (mem_layerSetL.mpr hc.1)
      rw [hsupp_i]
      refine sum_le_sum fun i _ => ?_
      dsimp only [π]
      split_ifs
      · linarith
      · exact mul_nonneg (hw j).le (mul_nonneg (hθ_bounds i j).1 (hMq2_nn k i))
    have htrans_le :
        ∑ k ∈ layerSetL layer (cj + 1) \ L, ∑ i ∈ layerSetL layer c0, θ i j * Mq2 k i ≤
          ∑ d ∈ Icc 1 (q - 1), (ad d - ad 0) := by
      by_cases hsink_hit : ∃ d ∈ range (q - 1), ∃ s ∈ Ld d, isInternalSinkL A layer s
      · obtain ⟨d₀, hd₀, s₀, hs₀, hs₀_sink⟩ := hsink_hit
        rw [mem_range] at hd₀
        have hfull_step : ∀ t : ℕ, d₀ + 1 ≤ t →
            Ld t = layerSetL layer (cj + ((t + 1 : ℕ) : ZMod l)) := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base =>
            refine Subset.antisymm (hLd_sub (d₀ + 1)) fun v hv => ?_
            rw [show Ld (d₀ + 1) = fwdL A layer (Ld d₀) from iterate_succ_apply' _ d₀ L]
            have hls₀ : layer s₀ = cj + ((d₀ + 1 : ℕ) : ZMod l) :=
              mem_layerSetL.mp (hLd_sub d₀ hs₀)
            have hlv : layer v = layer s₀ + 1 := by
              rw [mem_layerSetL.mp hv, hls₀]; push_cast; ring
            exact mem_fwdL.mpr ⟨s₀, hs₀, h.sink_hits_next s₀ v hs₀_sink hlv, hlv⟩
          | succ k hk ih =>
            refine Subset.antisymm (hLd_sub (k + 1)) fun v hv => ?_
            rw [show Ld (k + 1) = fwdL A layer (Ld k) from iterate_succ_apply' _ k L]
            obtain ⟨s, hls, hs_sink⟩ := h.exists_sink_in_layer (cj + ((k + 1 : ℕ) : ZMod l))
            have hsLk : s ∈ Ld k := by rw [ih]; exact mem_layerSetL.mpr hls
            have hlv : layer v = layer s + 1 := by
              rw [mem_layerSetL.mp hv, hls]; push_cast; ring
            exact mem_fwdL.mpr ⟨s, hsLk, h.sink_hits_next s v hs_sink hlv, hlv⟩
        have haq1 : ad (q - 1) = m := by
          dsimp only [ad]
          rw [hfull_step (q - 1) (by omega), hlayer_mass]
        have hLHS_le : ∑ k ∈ layerSetL layer (cj + 1) \ L,
            ∑ i ∈ layerSetL layer c0, θ i j * Mq2 k i ≤ m - ad 0 := by
          calc
            ∑ k ∈ layerSetL layer (cj + 1) \ L, ∑ i ∈ layerSetL layer c0, θ i j * Mq2 k i
                ≤ ∑ k ∈ layerSetL layer (cj + 1) \ L, ∑ i ∈ layerSetL layer c0, Mq2 k i :=
                  sum_le_sum fun k _ => sum_le_sum fun i _ =>
                    mul_le_of_le_one_left (hMq2_nn k i) (hθ_bounds i j).2
            _ ≤ ∑ k ∈ layerSetL layer (cj + 1) \ L, ∑ i : V, Mq2 k i :=
                  sum_le_sum fun k _ => sum_le_sum_of_subset_of_nonneg (subset_univ _)
                    fun i _ _ => hMq2_nn k i
            _ = ∑ k ∈ layerSetL layer (cj + 1) \ L, w k :=
                  sum_congr rfl fun k _ => hMq2_out k
            _ = m - ad 0 := by rw [sum_sdiff_eq_sub hL_sub, hlayer_mass]; rfl
        have hRHS_ge : m - ad 0 ≤ ∑ d ∈ Icc 1 (q - 1), (ad d - ad 0) := by
          rw [← haq1]
          exact single_le_sum (fun d _ => sub_nonneg.mpr (had_ge d))
            (mem_Icc.mpr ⟨by omega, le_rfl⟩)
        exact hLHS_le.trans hRHS_ge
      · push Not at hsink_hit
        have hL0_ns : ∀ u ∈ L, ¬ isInternalSinkL A layer u :=
          hsink_hit 0 (mem_range.mpr (by omega))
        have hLq2_ns : ∀ u ∈ Ld (q - 2), ¬ isInternalSinkL A layer u :=
          hsink_hit (q - 2) (mem_range.mpr (by omega))
        let Z0 : Finset V := (fwdL A layer)^[q - 1] {j}
        have hZ0_sub_Lq2 : Z0 ⊆ Ld (q - 2) := by
          have h1 : Z0 = (fwdL A layer)^[q - 2] (fwdL A layer {j}) := by
            dsimp only [Z0]
            rw [← iterate_succ_apply (fwdL A layer) (q - 2) {j},
              show (q - 2).succ = q - 1 by omega]
          rw [h1]
          exact fwdL_iter_mono hfwdj_sub (q - 2)
        have hLq2_sub_c0 : Ld (q - 2) ⊆ layerSetL layer c0 := by
          have h1 := hLd_sub (q - 2)
          rwa [show q - 2 + 1 = q - 1 by omega] at h1
        have ha0_le_Z0 : ad 0 ≤ ∑ y ∈ Z0, w y := by
          let J1j : Finset V := fwdL A layer {j}
          have hJ1j_sub : J1j ⊆ layerSetL layer (cj + 1) := hfwdj_sub.trans hL_sub
          have hJ1j_ne : J1j.Nonempty :=
            hfwd_ne cj {j} (singleton_subset_iff.mpr (mem_layerSetL.mpr rfl)) (singleton_nonempty j)
          have hmiss : L \ J1j ⊆ layerSetL layer (cj + 1) \ (J1j ∪ intExitsL A layer J1j) := by
            intro u hu
            obtain ⟨huL, huNotJ⟩ := mem_sdiff.mp hu
            refine mem_sdiff.mpr ⟨hL_sub huL, fun hU => ?_⟩
            rcases mem_union.mp hU with h1 | h2
            · exact huNotJ h1
            · obtain ⟨_, x, hxJ, hxu, hlu⟩ := mem_intExitsL.mp h2
              have hne : x ≠ u := fun he => huNotJ (he ▸ hxJ)
              apply hL0_ns u huL
              intro v hlv huv
              by_contra hvu
              exact h.internal_height_two x u v hlu (hlv.trans hlu) ⟨hxu, hne⟩ ⟨huv, Ne.symm hvu⟩
          have hslack := hfwd_slack (cj + 1) J1j hJ1j_sub hJ1j_ne
          have hle1 : ∑ u ∈ L \ J1j, w u ≤ ∑ u ∈ fwdL A layer J1j, w u - ∑ u ∈ J1j, w u :=
            (sum_le_sum_of_subset_of_nonneg hmiss fun u _ _ => (hw u).le).trans hslack
          have hL_split : ∑ u ∈ L \ J1j, w u = ad 0 - ∑ u ∈ J1j, w u :=
            sum_sdiff_eq_sub hfwdj_sub
          have hJ2j_ge : ad 0 ≤ ∑ u ∈ fwdL A layer J1j, w u := by linarith
          have hJ2j_sub : fwdL A layer J1j ⊆ layerSetL layer (cj + 1 + 1) :=
            fwdL_subset_next hJ1j_sub
          have hZ0_eq : Z0 = (fwdL A layer)^[q - 3] (fwdL A layer J1j) := by
            dsimp only [Z0, J1j]
            rw [← iterate_succ_apply (fwdL A layer) (q - 3) (fwdL A layer {j}),
              ← iterate_succ_apply (fwdL A layer) (q - 3).succ {j},
              show (q - 3).succ.succ = q - 1 by omega]
          rw [hZ0_eq]
          exact hJ2j_ge.trans (hfwd_iter_ge (q - 3) (cj + 1 + 1) (fwdL A layer J1j) hJ2j_sub)
        let N_out : Finset V :=
          (layerSetL layer c0 \ Ld (q - 2)).filter fun i => ¬ isInternalSinkL A layer i
        let S_miss (y : V) : Finset V :=
          (layerSetL layer c0).filter fun i => isInternalSinkL A layer i ∧ ¬ A y i
        have hpointwise (y : V) (hyZ0 : y ∈ Z0) :
            (∑ i ∈ N_out, w i) + (∑ i ∈ S_miss y, w i) ≤ ad (q - 1) - ad 0 := by
          have hyLq2 : y ∈ Ld (q - 2) := hZ0_sub_Lq2 hyZ0
          have hyc0 : y ∈ layerSetL layer c0 := hLq2_sub_c0 hyLq2
          have hy_ns : ¬ isInternalSinkL A layer y := hLq2_ns y hyLq2
          have hdisj1 : Disjoint (Z0.erase y) N_out :=
            disjoint_left.mpr fun i h1 h2 =>
              (mem_sdiff.mp (mem_filter.mp h2).1).2 (hZ0_sub_Lq2 (mem_of_mem_erase h1))
          have hdisj2 : Disjoint (Z0.erase y ∪ N_out) (S_miss y) := by
            refine disjoint_union_left.mpr ⟨?_, ?_⟩
            · exact disjoint_left.mpr fun i h1 h2 =>
                hLq2_ns i (hZ0_sub_Lq2 (mem_of_mem_erase h1)) (mem_filter.mp h2).2.1
            · exact disjoint_left.mpr fun i h1 h2 =>
                (mem_filter.mp h1).2 (mem_filter.mp h2).2.1
          have hsub_miss : (Z0.erase y ∪ N_out) ∪ S_miss y ⊆
              layerSetL layer c0 \ ({y} ∪ intExitsL A layer {y}) := by
            intro i hi
            have hnot_int : ∀ x, x ∈ intExitsL A layer {y} → isInternalSinkL A layer x ∧ A y x := by
              intro x hx
              obtain ⟨hxne, u, hu, hux, hlx⟩ := mem_intExitsL.mp hx
              rw [mem_singleton.mp hu] at hux hlx
              have hyx : y ≠ x := fun he => hxne (mem_singleton.mpr he.symm)
              refine ⟨fun v hlv hxv => ?_, hux⟩
              by_contra hvx
              exact h.internal_height_two y x v hlx (hlv.trans hlx) ⟨hux, hyx⟩ ⟨hxv, Ne.symm hvx⟩
            rcases mem_union.mp hi with h1 | h3
            · rcases mem_union.mp h1 with hZ | hN
              · refine mem_sdiff.mpr ⟨hLq2_sub_c0 (hZ0_sub_Lq2 (mem_of_mem_erase hZ)), fun hU => ?_⟩
                rcases mem_union.mp hU with hEq | hInt
                · exact (mem_erase.mp hZ).1 (mem_singleton.mp hEq)
                · exact hLq2_ns i (hZ0_sub_Lq2 (mem_of_mem_erase hZ)) (hnot_int i hInt).1
              · refine mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_filter.mp hN).1).1, fun hU => ?_⟩
                rcases mem_union.mp hU with hEq | hInt
                · exact (mem_sdiff.mp (mem_filter.mp hN).1).2 ((mem_singleton.mp hEq) ▸ hyLq2)
                · exact (mem_filter.mp hN).2 (hnot_int i hInt).1
            · refine mem_sdiff.mpr ⟨(mem_filter.mp h3).1, fun hU => ?_⟩
              rcases mem_union.mp hU with hEq | hInt
              · exact hy_ns ((mem_singleton.mp hEq) ▸ (mem_filter.mp h3).2.1)
              · exact (mem_filter.mp h3).2.2 (hnot_int i hInt).2
          have hle1 := sum_le_sum_of_subset_of_nonneg hsub_miss fun i _ _ => (hw i).le
          rw [sum_union hdisj2, sum_union hdisj1] at hle1
          have hslack := hfwd_slack c0 {y} (singleton_subset_iff.mpr hyc0) (singleton_nonempty y)
          have hfy_sub : fwdL A layer {y} ⊆ Ld (q - 1) := by
            rw [show Ld (q - 1) = fwdL A layer (Ld (q - 2)) by
              dsimp only [Ld]
              rw [← iterate_succ_apply' (fwdL A layer) (q - 2) L,
                show (q - 2).succ = q - 1 by omega]]
            exact fwdL_mono (singleton_subset_iff.mpr hyLq2)
          have hfy_le : ∑ u ∈ fwdL A layer {y}, w u ≤ ad (q - 1) :=
            sum_le_sum_of_subset_of_nonneg hfy_sub fun u _ _ => (hw u).le
          have herase : (∑ i ∈ Z0.erase y, w i) + w y = ∑ i ∈ Z0, w i :=
            sum_erase_add Z0 w hyZ0
          simp only [sum_singleton] at hslack
          linarith
        have hsplit_c0 : ∑ k ∈ layerSetL layer (cj + 1) \ L,
            ∑ i ∈ layerSetL layer c0, θ i j * Mq2 k i =
            (∑ k ∈ layerSetL layer (cj + 1) \ L, ∑ i ∈ Ld (q - 2), θ i j * Mq2 k i) +
            (∑ k ∈ layerSetL layer (cj + 1) \ L,
              ∑ i ∈ layerSetL layer c0 \ Ld (q - 2), θ i j * Mq2 k i) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun k _ => ?_
          rw [← sum_union disjoint_sdiff_self_right, union_sdiff_of_subset hLq2_sub_c0]
        have hpart1 : ∑ k ∈ layerSetL layer (cj + 1) \ L, ∑ i ∈ Ld (q - 2), θ i j * Mq2 k i ≤
            ad (q - 2) - ad 0 := by
          have hle1 : ∑ k ∈ layerSetL layer (cj + 1) \ L, ∑ i ∈ Ld (q - 2), θ i j * Mq2 k i ≤
              ∑ k ∈ layerSetL layer (cj + 1) \ L, ∑ i ∈ Ld (q - 2), Mq2 k i :=
            sum_le_sum fun k _ => sum_le_sum fun i _ =>
              mul_le_of_le_one_left (hMq2_nn k i) (hθ_bounds i j).2
          have htot : ∑ k ∈ layerSetL layer (cj + 1), ∑ i ∈ Ld (q - 2), Mq2 k i = ad (q - 2) := by
            rw [sum_comm]
            refine sum_congr rfl fun i hi => ?_
            have hli : layer i = c0 := mem_layerSetL.mp (hLq2_sub_c0 hi)
            rw [← hMq2_in i]
            refine sum_subset (subset_univ _) fun k _ hkNot => ?_
            by_contra hne
            have hlk : layer i = layer k + ((q - 2 : ℕ) : ZMod l) := (hMq2_supp k i hne).2.2
            have hq1 : ((q - 1 : ℕ) : ZMod l) = 1 + ((q - 2 : ℕ) : ZMod l) := by
              simpa only [Nat.cast_add, Nat.cast_one] using
                congrArg (Nat.cast : ℕ → ZMod l) (show q - 1 = 1 + (q - 2) by omega)
            have heq : layer k + ((q - 2 : ℕ) : ZMod l) =
                (cj + 1) + ((q - 2 : ℕ) : ZMod l) := by
              rw [← hlk, hli]; dsimp only [c0]; rw [hq1, add_assoc]
            exact hkNot (mem_layerSetL.mpr (add_right_cancel heq))
          have hLpart : ∑ k ∈ L, ∑ i ∈ Ld (q - 2), Mq2 k i = ad 0 := by
            refine sum_congr rfl fun k hkL => ?_
            rw [← hMq2_out k]
            refine sum_subset (subset_univ _) fun i _ hiNot => ?_
            by_contra hne
            have hiJ : i ∈ (fwdL A layer)^[q - 2] {k} := (hMq2_supp k i hne).1
            exact hiNot (fwdL_iter_mono (singleton_subset_iff.mpr hkL) (q - 2) hiJ)
          have hsd := sum_sdiff hL_sub (f := fun k => ∑ i ∈ Ld (q - 2), Mq2 k i)
          linarith
        have hpart2 : ∑ k ∈ layerSetL layer (cj + 1) \ L,
            ∑ i ∈ layerSetL layer c0 \ Ld (q - 2), θ i j * Mq2 k i ≤ ad (q - 1) - ad 0 := by
          have hle1 : ∑ k ∈ layerSetL layer (cj + 1) \ L,
              ∑ i ∈ layerSetL layer c0 \ Ld (q - 2), θ i j * Mq2 k i ≤
              ∑ i ∈ layerSetL layer c0 \ Ld (q - 2), θ i j * w i := by
            rw [sum_comm]
            refine sum_le_sum fun i _ => ?_
            rw [← mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (hθ_bounds i j).1
            rw [← hMq2_in i]
            exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun k _ _ => hMq2_nn k i
          have hPq1_Z0 : ∑ y ∈ Z0, Pq1 j y = 1 := by
            rw [← hPpow_row (q - 1) j]
            refine sum_subset (subset_univ _) fun y _ hyNot => ?_
            by_contra hne
            exact hyNot (hPpow_supp (q - 1) j y hne)
          let S_all : Finset V :=
            (layerSetL layer c0).filter fun i => isInternalSinkL A layer i
          have hrest_eq : layerSetL layer c0 \ Ld (q - 2) = N_out ∪ S_all := by
            ext i
            simp only [N_out, S_all, mem_union, mem_filter, mem_sdiff]
            constructor
            · rintro ⟨hic0, hiNot⟩
              by_cases his : isInternalSinkL A layer i
              · exact Or.inr ⟨hic0, his⟩
              · exact Or.inl ⟨⟨hic0, hiNot⟩, his⟩
            · rintro (⟨⟨hic0, hiNot⟩, _⟩ | ⟨hic0, his⟩)
              · exact ⟨hic0, hiNot⟩
              · exact ⟨hic0, fun hiL => hLq2_ns i hiL his⟩
          have hdisj_NS : Disjoint N_out S_all :=
            disjoint_left.mpr fun i h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
          have hsum_N : ∑ i ∈ N_out, θ i j * w i =
              ∑ y ∈ Z0, Pq1 j y * ∑ i ∈ N_out, w i := by
            rw [← sum_mul, hPq1_Z0, one_mul]
            refine sum_congr rfl fun i hi => ?_
            simp [θ, (mem_filter.mp hi).2]
          have hsum_S : ∑ i ∈ S_all, θ i j * w i =
              ∑ y ∈ Z0, Pq1 j y * ∑ i ∈ S_miss y, w i := by
            have hθ_sink (i : V) (hi : i ∈ S_all) :
                θ i j = ∑ y ∈ Z0, if ¬ A y i then Pq1 j y else 0 := by
              obtain ⟨hic0, his⟩ := mem_filter.mp hi
              dsimp only [θ]
              simp only [his, ↓reduceIte]
              have hin_eq : ∑ y ∈ intInNbrL A layer i, Pq1 j y =
                  ∑ y ∈ Z0, if A y i then Pq1 j y else 0 := by
                have h1 : ∑ y ∈ intInNbrL A layer i, Pq1 j y =
                    ∑ y ∈ Z0 ∩ intInNbrL A layer i, Pq1 j y := by
                  symm
                  refine sum_subset inter_subset_right fun y _ hyNot => ?_
                  by_contra hne
                  exact hyNot (mem_inter.mpr ⟨hPpow_supp (q - 1) j y hne, ‹_›⟩)
                rw [h1, ← sum_filter]
                refine sum_congr ?_ fun _ _ => rfl
                ext y
                simp only [mem_inter, mem_intInNbrL, OffDiag, mem_filter]
                constructor
                · rintro ⟨hyZ0, ⟨hyi, _⟩, _⟩; exact ⟨hyZ0, hyi⟩
                · rintro ⟨hyZ0, hyi⟩
                  have hne : y ≠ i := fun he => hLq2_ns y (hZ0_sub_Lq2 hyZ0) (he ▸ his)
                  have hly : layer y = layer i :=
                    (mem_layerSetL.mp (hLq2_sub_c0 (hZ0_sub_Lq2 hyZ0))).trans
                      (mem_layerSetL.mp hic0).symm
                  exact ⟨hyZ0, ⟨hyi, hne⟩, hly⟩
              rw [hin_eq, ← hPq1_Z0, ← sum_sub_distrib]
              refine sum_congr rfl fun y _ => ?_
              split_ifs <;> ring
            calc
              ∑ i ∈ S_all, θ i j * w i
                  = ∑ i ∈ S_all, (∑ y ∈ Z0, if ¬ A y i then Pq1 j y else 0) * w i :=
                    sum_congr rfl fun i hi => by rw [hθ_sink i hi]
              _ = ∑ y ∈ Z0, ∑ i ∈ S_all, (if ¬ A y i then Pq1 j y else 0) * w i := by
                    simp_rw [sum_mul]; rw [sum_comm]
              _ = ∑ y ∈ Z0, Pq1 j y * ∑ i ∈ S_miss y, w i := by
                    refine sum_congr rfl fun y _ => ?_
                    have hSm : S_miss y = S_all.filter (fun i => ¬ A y i) := by
                      ext i; simp only [S_miss, S_all, mem_filter]; tauto
                    conv_rhs => rw [hSm, sum_filter, mul_sum]
                    refine sum_congr rfl fun i _ => ?_
                    split_ifs <;> ring
          have hle2 : ∑ i ∈ layerSetL layer c0 \ Ld (q - 2), θ i j * w i ≤ ad (q - 1) - ad 0 := by
            rw [hrest_eq, sum_union hdisj_NS, hsum_N, hsum_S, ← sum_add_distrib]
            calc
              ∑ y ∈ Z0, (Pq1 j y * (∑ i ∈ N_out, w i) + Pq1 j y * ∑ i ∈ S_miss y, w i)
                  = ∑ y ∈ Z0, Pq1 j y * ((∑ i ∈ N_out, w i) + ∑ i ∈ S_miss y, w i) :=
                    sum_congr rfl fun y _ => by ring
              _ ≤ ∑ y ∈ Z0, Pq1 j y * (ad (q - 1) - ad 0) :=
                    sum_le_sum fun y hy =>
                      mul_le_mul_of_nonneg_left (hpointwise y hy) (hPpow_nn (q - 1) j y)
              _ = ad (q - 1) - ad 0 := by rw [← sum_mul, hPq1_Z0, one_mul]
          exact hle1.trans hle2
        have hpair_le : (ad (q - 2) - ad 0) + (ad (q - 1) - ad 0) ≤
            ∑ d ∈ Icc 1 (q - 1), (ad d - ad 0) := by
          have hsub_pair : ({q - 2, q - 1} : Finset ℕ) ⊆ Icc 1 (q - 1) := by
            intro d hd
            simp only [mem_insert, mem_singleton] at hd
            rw [mem_Icc]; omega
          have hle := sum_le_sum_of_subset_of_nonneg hsub_pair
            (f := fun d => ad d - ad 0) (fun d _ _ => sub_nonneg.mpr (had_ge d))
          rw [sum_pair (by omega : q - 2 ≠ q - 1)] at hle
          exact hle
        linarith
    dsimp only [b]
    have hpot_w : w j * p_w q A w S - w j * p_w q A w (relSet H j) =
        w j * ∑ d ∈ Icc 1 (q - 1), (ad d - ad 0) := by
      rw [← mul_sub, hpot_diff]
    have hmul := mul_le_mul_of_nonneg_left htrans_le (hw j).le
    linarith
  have hrow_box (i : V) (L : Finset V) (hL : BoxQ q A i L) :
      b i ≤ w i * p_w q A w L + charge π i L := by
    have hHbox : BoxQ q A i (relSet H i) :=
      ⟨relSet_mono hH_cc.containsK i, relSet_mono hH_cc.upperK i⟩
    have hup := hupward i (L ∪ relSet H i) subset_union_right (union_subset hL.2 hHbox.2)
    have hdn := hdownward i (L ∩ relSet H i) (subset_inter hL.1 hHbox.1) inter_subset_right
    have hsub := p_w_submodular_hc q A (fun v => (hw v).le) L (relSet H i)
    have hmul := mul_le_mul_of_nonneg_left hsub (hw i).le
    have hmod := charge_mod_hc π i L (relSet H i)
    dsimp only [b] at hup hdn ⊢
    linarith
  have hcomp_H : phiQ q A w w H ≤ (∑ i, b i) - ∑ t, π t := by
    dsimp only [b]
    rw [sum_add_distrib, hcharge_H, add_sub_cancel_right]
    rfl
  have hcertT : PriceCertificateQ q A T w w π b := ⟨hw, hπ_nn, hπ_supp, hrow_box, hphi_eq ▸ hcomp_H⟩
  have hcertH : PriceCertificateQ q A H w w π b := ⟨hw, hπ_nn, hπ_supp, hrow_box, hcomp_H⟩
  have hcc_opt : ∀ K L, CrossCompatible q A K L →
      2 * phiQ q A w w H ≤ phiQ q A w w K + phiQ q A w w L := fun K L hKL =>
    crossCompatible_of_priceCertificateQ (fun v => (hw v).le) hcertH hKL
  have hfrac_opt : ∀ x, FractionalQ q A x → phiQ q A w w H ≤ fractionalCostQ q A w w x :=
    fun x hx => fractionalQ_of_priceCertificateQ hcertH hx
  have hcrossRes : CrossResExist q A w :=
    ⟨w, H, H, hw, hH_cc, fun K L hKL => by linarith [hcc_opt K L hKL],
      by rw [hres_eq, hphi_eq]⟩
  exact ⟨m, hm_pos, hlayer_mass, hT_pre, hH_cc, hres_eq, hT_tight, hphi_eq, hphi_H_val,
    hcrossRes, M, hM_nn, hM_supp, hM_out, hM_in, b, hcertT, hcertH, hcc_opt, hfrac_opt⟩

end LayeredTransportAndPrices

/-! ## Section 3: Circular-Labelling Super-Orbits, Coordinatewise Cut Obstructions, Bipartite Circulation Impossibility, & Spectral-Trace `C_3`-Free Identity -/

section SuperOrbitsCutsAndSpectral

variable {V : Type} [Fintype V]

/-- A cyclic cover in which every arc stays in its layer or advances one layer. -/
structure SuperOrbit [DecidableEq V] {l : ℕ} [NeZero l] (A : V → V → Prop)
    (P : ZMod l → Finset V) : Prop where
  inhabited : ∀ t, (P t).Nonempty
  step : ∀ t, relImage A (P t) ⊆ P t ∪ P (t + 1)
  sep : ∀ t, Disjoint (P t) (P (t + 1))

/-- The set of cyclic indices `t : ZMod l` at which vertex `i` appears in `P t`. -/
def times {l : ℕ} [NeZero l] (P : ZMod l → Finset V) (i : V) : Finset (ZMod l) :=
  univ.filter fun t => i ∈ P t

omit [Fintype V] in
private lemma times_mem {l : ℕ} [NeZero l] {P : ZMod l → Finset V} (i : V) (t : ZMod l) :
    t ∈ times P i ↔ i ∈ P t := by
  simp [times]

omit [Fintype V] in
private def advance {l : ℕ} [NeZero l] (P : ZMod l → Finset V) (j : V) (t : ZMod l) : ZMod l :=
  if j ∈ P t then t else t + 1

private lemma superOrbit_move [DecidableEq V] {l : ℕ} [NeZero l] {A : V → V → Prop}
    {P : ZMod l → Finset V} (h : SuperOrbit A P) (i j : V) (e : A i j) :
    Set.MapsTo (advance P j) ↑(times P i) ↑(times P j) ∧
    Set.InjOn (advance P j) ↑(times P i) := by
  constructor
  · intro t ht
    have hi := (times_mem i t).mp ht
    change advance P j t ∈ times P j
    rw [times_mem]
    unfold advance
    split_ifs with hj
    · exact hj
    exact (mem_union.mp (h.step t (image_mem_iff.mpr ⟨i, hi, e⟩))).resolve_left hj
  · intro a ha b hb eq
    have ha' := (times_mem i a).mp ha
    have hb' := (times_mem i b).mp hb
    unfold advance at eq
    split_ifs at eq
    · exact eq
    · exact (disjoint_left.mp (h.sep b) hb' (eq ▸ ha')).elim
    · exact (disjoint_left.mp (h.sep a) ha' (eq.symm ▸ hb')).elim
    · exact add_right_cancel eq

omit [Fintype V] in
private lemma monotone_path_hc {α : Type} [Preorder α] {A : V → V → Prop} {f : V → α}
    (hf : ∀ i j, A i j → f i ≤ f j) {i j} (h : Relation.ReflTransGen A i j) :
    f i ≤ f j := by
  induction h with
  | refl => exact le_rfl
  | tail _ h ih => exact ih.trans (hf _ _ h)

/-- Strong connectivity makes every advance injection bijective, forcing constant occurrence
multiplicity `m > 0` across all vertices and exact total weighted mass `m * ∑ w`. -/
theorem superOrbit_const_multiplicity [DecidableEq V] {l : ℕ} [NeZero l] {A : V → V → Prop}
    {P : ZMod l → Finset V} (h : SuperOrbit A P)
    (sc : ∀ i j, Relation.ReflTransGen A i j) :
    ∃ m : ℕ, 0 < m ∧ (∀ i, (times P i).card = m) ∧
      ∀ w : V → ℝ, (∑ t, ∑ i ∈ P t, w i) = (m : ℝ) * ∑ i, w i := by
  have le (i j : V) (hij : A i j) : (times P i).card ≤ (times P j).card :=
    card_le_card_of_injOn _ (superOrbit_move h i j hij).1 (superOrbit_move h i j hij).2
  obtain ⟨x, hx⟩ := h.inhabited 0
  have eq (i : V) : (times P i).card = (times P x).card :=
    le_antisymm (monotone_path_hc (f := fun a => (times P a).card) le (sc i x))
      (monotone_path_hc (f := fun a => (times P a).card) le (sc x i))
  refine ⟨_, card_pos.mpr ⟨0, (times_mem x 0).mpr hx⟩, eq, fun w => ?_⟩
  calc
    (∑ t, ∑ i ∈ P t, w i) = ∑ t, ∑ i : V, if i ∈ P t then w i else 0 := by simp
    _ = ∑ i : V, ∑ _t ∈ times P i, w i := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [times, sum_filter]
      refine sum_congr rfl fun t _ => by split_ifs <;> rfl
    _ = _ := by simp [eq, mul_sum]

/-- Explicit circular-labelling slot family: vertex `v` occupies slots
`⌊(j * b + (p v).val) / a⌋ mod b` for `0 ≤ j < a`. -/
def circularSlots {b : ℕ} (a : ℕ) (p : V → ZMod b) (t : ZMod b) : Finset V := by
  classical
  exact univ.filter fun v => ∃ j : Fin a, (((j.1 * b + (p v).val) / a : ℕ) : ZMod b) = t

private lemma mem_circularSlots {b : ℕ} {a : ℕ} {p : V → ZMod b} {t : ZMod b} {v : V} :
    v ∈ circularSlots a p t ↔ ∃ j : Fin a, (((j.1 * b + (p v).val) / a : ℕ) : ZMod b) = t := by
  classical simp [circularSlots]

/-- On a strongly connected digraph `A`, any nonconstant circular labelling `p : V → ZMod b`
(`2 ≤ b`, `1 ≤ a`, `2 * a ≤ b`) with forward arc increments `≤ a` produces a `SuperOrbit` of
exact constant multiplicity `a`. -/
theorem superOrbit_of_circular_labelling [DecidableEq V] {A : V → V → Prop}
    (sc : ∀ u v, Relation.ReflTransGen A u v)
    {a b : ℕ} [NeZero b] (hb2 : 2 ≤ b) (ha1 : 1 ≤ a) (hab : 2 * a ≤ b)
    (p : V → ZMod b) (hnc : ∃ u v, p u ≠ p v)
    (hinc : ∀ u v, A u v → (p v - p u).val ≤ a) :
    SuperOrbit A (circularSlots a p) ∧
      ∀ v : V, (times (circularSlots a p) v).card = a := by
  have : Fact (1 < b) := ⟨hb2⟩
  let slot (v : V) (j : ℕ) : ℕ := (j * b + (p v).val) / a
  have hslot_shift (v : V) (j : ℕ) : slot v (j + a) = slot v j + b := by
    dsimp only [slot]
    rw [add_mul, add_right_comm, Nat.add_mul_div_left _ _ ha1]
  have hslot_mod (v : V) (j : ℕ) :
      ((slot v j : ℕ) : ZMod b) = ((slot v (j % a) : ℕ) : ZMod b) := by
    have hdiv : ∀ q r : ℕ, ((slot v (r + a * q) : ℕ) : ZMod b) = ((slot v r : ℕ) : ZMod b) := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, ← Nat.add_assoc, hslot_shift, Nat.cast_add, ZMod.natCast_self,
          add_zero, ih]
    conv_lhs => rw [← Nat.mod_add_div j a]
    exact hdiv (j / a) (j % a)
  have hslot_gap (v : V) (j : ℕ) : slot v j + 2 ≤ slot v (j + 1) := by
    dsimp only [slot]
    have h1 : j * b + (p v).val + 2 * a ≤ (j + 1) * b + (p v).val := by
      rw [add_mul, one_mul]; omega
    have h2 : (j * b + (p v).val) / a + 2 = (j * b + (p v).val + 2 * a) / a := by
      rw [mul_comm 2 a, Nat.add_mul_div_left _ _ ha1]
    rw [h2]
    exact Nat.div_le_div_right h1
  have hslot_mono (v : V) {j₁ j₂ : ℕ} (hle : j₁ ≤ j₂) :
      slot v j₁ + 2 * (j₂ - j₁) ≤ slot v j₂ := by
    induction hle with
    | refl => simp
    | @step m hle ih =>
      have hstep := hslot_gap v m
      change slot v j₁ + 2 * (m + 1 - j₁) ≤ slot v (m + 1)
      omega
  have hslot_diff (v : V) {j₁ j₂ : ℕ} (h1 : j₁ < a) (h2 : j₂ < a) (hne : j₁ ≠ j₂) :
      ((slot v j₂ : ℕ) : ZMod b) ≠ ((slot v j₁ : ℕ) : ZMod b) ∧
      ((slot v j₂ : ℕ) : ZMod b) ≠ ((slot v j₁ : ℕ) : ZMod b) + 1 := by
    have hrange (x y : ℕ) (hxy : x < y) (hy : y < x + a) :
        2 ≤ slot v y - slot v x ∧ slot v y - slot v x ≤ b - 2 := by
      have hlo := hslot_mono v (Nat.le_of_lt hxy)
      have hhi := hslot_mono v (Nat.le_of_lt hy)
      rw [hslot_shift] at hhi
      omega
    have hof_val {d : ℕ} (hlo : 2 ≤ d) (hhi : d ≤ b - 2)
        (hsub : (((slot v j₂ : ℕ) : ZMod b) - ((slot v j₁ : ℕ) : ZMod b)).val = d) :
        ((slot v j₂ : ℕ) : ZMod b) ≠ ((slot v j₁ : ℕ) : ZMod b) ∧
        ((slot v j₂ : ℕ) : ZMod b) ≠ ((slot v j₁ : ℕ) : ZMod b) + 1 := by
      constructor
      · intro heq; rw [heq, sub_self, ZMod.val_zero] at hsub; omega
      · intro heq; rw [heq, add_sub_cancel_left, ZMod.val_one] at hsub; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨hlo, hhi⟩ := hrange j₁ j₂ hlt (by omega)
      refine hof_val hlo hhi ?_
      have hle : slot v j₁ ≤ slot v j₂ := by omega
      rw [← Nat.cast_sub hle, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    · obtain ⟨hlo, hhi⟩ := hrange j₁ (j₂ + a) (by omega) (by omega)
      refine hof_val hlo hhi ?_
      have hle : slot v j₁ ≤ slot v (j₂ + a) := by omega
      have heqc : ((slot v (j₂ + a) : ℕ) : ZMod b) = ((slot v j₂ : ℕ) : ZMod b) := by
        rw [hslot_shift, Nat.cast_add, ZMod.natCast_self, add_zero]
      rw [← heqc, ← Nat.cast_sub hle, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  let carry (u v : V) : ℕ := if (p u).val + (p v - p u).val < b then 0 else 1
  have hcarry_eq (u v : V) (huv : A u v) :
      (p v).val + carry u v * b = (p u).val + (p v - p u).val := by
    have hdu : (p v - p u).val ≤ a := hinc u v huv
    have hpu : (p u).val < b := ZMod.val_lt _
    have hpv : p v = (((p u).val + (p v - p u).val : ℕ) : ZMod b) := by
      push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]; abel
    have hval : (p v).val = ((p u).val + (p v - p u).val) % b := by
      conv_lhs => rw [hpv]; rw [ZMod.val_natCast]
    dsimp only [carry]
    split_ifs with hlt
    · rw [hval, Nat.mod_eq_of_lt hlt]; omega
    · have hlt2 : (p u).val + (p v - p u).val - b < b := by omega
      have hmod : ((p u).val + (p v - p u).val) % b = (p u).val + (p v - p u).val - b := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt2]
      rw [hval, hmod]; omega
  have harc_step (u v : V) (huv : A u v) (j : ℕ) :
      slot u j ≤ slot v (j + carry u v) ∧ slot v (j + carry u v) ≤ slot u j + 1 := by
    have hdu : (p v - p u).val ≤ a := hinc u v huv
    have hnum : (j + carry u v) * b + (p v).val = j * b + (p u).val + (p v - p u).val := by
      rw [add_mul]; have := hcarry_eq u v huv; omega
    dsimp only [slot]
    rw [hnum]
    constructor
    · exact Nat.div_le_div_right (by omega)
    · have h1 : (j * b + (p u).val + (p v - p u).val) / a ≤
          (j * b + (p u).val + a) / a := Nat.div_le_div_right (by omega)
      have h2 : (j * b + (p u).val + a) / a = (j * b + (p u).val) / a + 1 :=
        Nat.add_div_right (j * b + (p u).val) ha1
      omega
  have hwalk : ∀ u v : V, Relation.ReflTransGen A u v →
      ∃ k : ℕ, (p u).val ≤ (p v).val + k * b ∧
        ∀ j N : ℕ, slot u j ≤ N → N ≤ slot v (j + k) →
          ∃ w : V, ∃ m : ℕ, slot w m = N := by
    intro u v hp
    induction hp with
    | refl =>
      refine ⟨0, by simp, fun j N hlo hhi => ?_⟩
      simp only [add_zero] at hhi
      exact ⟨u, j, by omega⟩
    | @tail x y _ hxy ih =>
      obtain ⟨k, hkn, hcov⟩ := ih
      refine ⟨k + carry x y, ?_, ?_⟩
      · have hceq := hcarry_eq x y hxy
        rw [add_mul]; omega
      · intro j N hlo hhi
        obtain ⟨hs1, hs2⟩ := harc_step x y hxy (j + k)
        rw [← Nat.add_assoc] at hhi
        by_cases hle : N ≤ slot x (j + k)
        · exact hcov j N hlo hle
        · exact ⟨y, j + k + carry x y, by omega⟩
  have hpos_arc : ∃ x y : V, A x y ∧ 0 < (p y - p x).val := by
    obtain ⟨u₀, v₀, hne⟩ := hnc
    have hstep : ∀ u v : V, Relation.ReflTransGen A u v → p u ≠ p v →
        ∃ x y : V, A x y ∧ 0 < (p y - p x).val := by
      intro u v hp
      induction hp with
      | refl => intro h; exact (h rfl).elim
      | @tail x y _ hxy ih =>
        intro huy
        by_cases hpx : p u = p x
        · refine ⟨x, y, hxy, ?_⟩
          rw [Nat.pos_iff_ne_zero, ne_eq, ZMod.val_eq_zero, sub_eq_zero]
          intro hpy
          exact huy (hpx.trans hpy.symm)
        · exact ih hpx
    exact hstep u₀ v₀ (sc u₀ v₀) hne
  have hclosed_pos : ∃ x : V, ∃ K : ℕ, 1 ≤ K ∧
      ∀ j N : ℕ, slot x j ≤ N → N ≤ slot x (j + K) →
        ∃ w : V, ∃ m : ℕ, slot w m = N := by
    obtain ⟨x, y, hxy, hpos⟩ := hpos_arc
    obtain ⟨k, hkn, hcov⟩ := hwalk y x (sc y x)
    have hcar : 1 ≤ carry x y + k := by
      have h1 := hcarry_eq x y hxy
      have h2 : (carry x y + k) * b = carry x y * b + k * b := add_mul _ _ _
      by_contra hlt
      have hz : carry x y + k = 0 := by omega
      rw [hz, zero_mul] at h2
      omega
    refine ⟨x, carry x y + k, hcar, fun j N hlo hhi => ?_⟩
    obtain ⟨hs1, hs2⟩ := harc_step x y hxy j
    by_cases hle : N ≤ slot y (j + carry x y)
    · by_cases h0 : N = slot x j
      · exact ⟨x, j, h0.symm⟩
      · exact ⟨y, j + carry x y, by omega⟩
    · rw [← Nat.add_assoc] at hhi
      exact hcov (j + carry x y) N (by omega) hhi
  have hinhab : ∀ t : ZMod b, (circularSlots a p t).Nonempty := by
    obtain ⟨x, K, hK, hcov⟩ := hclosed_pos
    have hrep : ∀ r : ℕ, ∀ j N : ℕ, slot x j ≤ N → N ≤ slot x (j + r * K) →
        ∃ w : V, ∃ m : ℕ, slot w m = N := by
      intro r
      induction r with
      | zero =>
        intro j N hlo hhi
        simp only [zero_mul, add_zero] at hhi
        exact ⟨x, j, by omega⟩
      | succ r ih =>
        intro j N hlo hhi
        by_cases hle : N ≤ slot x (j + r * K)
        · exact ih j N hlo hle
        · have hrew : j + (r + 1) * K = (j + r * K) + K := by ring
          rw [hrew] at hhi
          exact hcov (j + r * K) N (by omega) hhi
    intro t
    let N := slot x 0 + (t - ((slot x 0 : ℕ) : ZMod b)).val
    have hN_lo : slot x 0 ≤ N := Nat.le_add_right _ _
    have hN_hi : N ≤ slot x (0 + a * K) := by
      have h1 : slot x 0 + b ≤ slot x (0 + a * K) := by
        have hstep : slot x (0 + a) ≤ slot x (0 + a * K) := by
          have := hslot_mono x (show 0 + a ≤ 0 + a * K by
            have : a * 1 ≤ a * K := Nat.mul_le_mul_left a hK; omega)
          omega
        rw [hslot_shift] at hstep
        exact hstep
      have hlt : (t - ((slot x 0 : ℕ) : ZMod b)).val < b := ZMod.val_lt _
      omega
    obtain ⟨w, m, hwm⟩ := hrep a 0 N hN_lo hN_hi
    refine ⟨w, mem_circularSlots.mpr ⟨⟨m % a, Nat.mod_lt m ha1⟩, ?_⟩⟩
    change ((slot w (m % a) : ℕ) : ZMod b) = t
    rw [← hslot_mod, hwm]
    dsimp only [N]
    push_cast; simp
  refine ⟨⟨hinhab, ?_, ?_⟩, ?_⟩
  · intro t v hv
    obtain ⟨u, hu, huv⟩ := image_mem_iff.mp hv
    obtain ⟨j, hj⟩ := mem_circularSlots.mp hu
    obtain ⟨hs1, hs2⟩ := harc_step u v huv j.1
    have hmem : v ∈ circularSlots a p (((slot v (j.1 + carry u v) : ℕ) : ZMod b)) := by
      refine mem_circularSlots.mpr ⟨⟨(j.1 + carry u v) % a, Nat.mod_lt _ ha1⟩, ?_⟩
      exact (hslot_mod v (j.1 + carry u v)).symm
    rcases (show slot v (j.1 + carry u v) = slot u j.1 ∨
        slot v (j.1 + carry u v) = slot u j.1 + 1 by omega) with heq | heq
    · rw [heq] at hmem; exact mem_union_left _ (hj ▸ hmem)
    · rw [heq, Nat.cast_add, Nat.cast_one] at hmem; exact mem_union_right _ (hj ▸ hmem)
  · intro t
    refine disjoint_left.mpr fun v hv1 hv2 => ?_
    obtain ⟨j₁, hj₁⟩ := mem_circularSlots.mp hv1
    obtain ⟨j₂, hj₂⟩ := mem_circularSlots.mp hv2
    by_cases heq : j₁.1 = j₂.1
    · have ht : t = t + 1 := hj₁.symm.trans (by rw [heq]; exact hj₂)
      have h01 := congrArg (· - t) ht
      simp at h01
    · exact (hslot_diff v j₁.2 j₂.2 heq).2 (hj₂.trans (congrArg (· + 1) hj₁.symm))
  · intro v
    have heq : times (circularSlots a p) v =
        (univ : Finset (Fin a)).image (fun j : Fin a => ((slot v j.1 : ℕ) : ZMod b)) := by
      ext t
      simp only [times, mem_filter, mem_univ, true_and, mem_circularSlots, mem_image]
      rfl
    rw [heq, card_image_of_injective]
    · simp
    · intro j₁ j₂ h12
      by_contra hne
      exact (hslot_diff v j₁.2 j₂.2 (fun h => hne (Fin.ext h))).1 h12.symm

/-- Tight arcs for a circular labelling `p : V → ZMod l` with maximum forward increment `m`. -/
def tightArc {l : ℕ} (A : V → V → Prop) (p : V → ZMod l) (m : ℕ) (u v : V) : Prop :=
  A u v ∧ (p v - p u).val = m

/-- Vertices reachable from a tight directed cycle `c : ZMod g → V` via tight arcs. -/
def tightReach {l g : ℕ} (A : V → V → Prop) (p : V → ZMod l) (m : ℕ) (c : ZMod g → V) :
    Finset V := by
  classical
  exact univ.filter fun u => ∃ t : ZMod g, Relation.ReflTransGen (tightArc A p m) (c t) u

/-- Phase fibers `R j = {u ∈ tightReach | p u = j}` of the tight-reachable region. -/
def tightPhase {l g : ℕ} (A : V → V → Prop) (p : V → ZMod l) (m : ℕ) (c : ZMod g → V)
    (j : ZMod l) : Finset V := by
  classical
  exact (tightReach A p m c).filter fun u => p u = j

/-- **Coordinatewise Directed-Cut Obstruction (All `q ≥ 2`):**
Given a circular labelling `p : V → ZMod l` with forward increments `≤ m`, `1 ≤ m`, `q * m < l`,
and a tight directed cycle `c : ZMod g → V` (all increments equal to `m`), the phase fibers
`R j = tightPhase A p m c j` are all proper subsets of `univ`, at least one is nonempty, and
every vertex `v : V` satisfies the coordinatewise directed-cut inequality
`q * ∑ j, 1_{v ∈ exits A (R j)} ≤ ∑ j, 1_{v ∈ exits (RelPow A q) (R j)}`. -/
theorem coordinatewise_cut_obstruction [DecidableEq V] {q l m g : ℕ} [NeZero l]
    (hq : 2 ≤ q) (hm : 1 ≤ m) (hl : q * m < l)
    {A : V → V → Prop} (hr : ∀ i, A i i)
    (p : V → ZMod l) (hinc : ∀ u v, A u v → (p v - p u).val ≤ m)
    (c : ZMod g → V) (hc : ∀ t : ZMod g, tightArc A p m (c t) (c (t + 1))) :
    let R := tightPhase A p m c
    (∃ j : ZMod l, (R j).Nonempty) ∧
    (∀ j : ZMod l, R j ⊂ univ) ∧
    ∀ v : V,
      q * (∑ j : ZMod l, if v ∈ exits A (R j) then 1 else 0) ≤
        ∑ j : ZMod l, if v ∈ exits (RelPow A q) (R j) then 1 else 0 := by
  intro R
  let K := tightReach A p m c
  have hmemK : ∀ u, u ∈ K ↔ ∃ t : ZMod g, Relation.ReflTransGen (tightArc A p m) (c t) u := by
    intro u; classical simp [K, tightReach]
  have hmemR : ∀ j u, u ∈ R j ↔ u ∈ K ∧ p u = j := by
    intro j u; classical simp [R, tightPhase, K]
  have hcK : ∀ t : ZMod g, c t ∈ K := fun t => (hmemK _).mpr ⟨t, .refl⟩
  have hpred : ∀ u ∈ K, ∃ x ∈ K, tightArc A p m x u := by
    intro u hu
    obtain ⟨t, ht⟩ := (hmemK u).mp hu
    rcases Relation.ReflTransGen.cases_tail ht with rfl | ⟨x, htx, hxu⟩
    · refine ⟨c (t - 1), hcK (t - 1), ?_⟩
      simpa using hc (t - 1)
    · exact ⟨x, (hmemK x).mpr ⟨t, htx⟩, hxu⟩
  have hclosed : ∀ u ∈ K, ∀ v, tightArc A p m u v → v ∈ K := by
    intro u hu v huv
    obtain ⟨t, ht⟩ := (hmemK u).mp hu
    exact (hmemK v).mpr ⟨t, ht.tail huv⟩
  have hback : ∀ r : ℕ, ∀ u ∈ K, ∃ x ∈ K,
      RelPow A r x u ∧ p x = p u - ((r * m : ℕ) : ZMod l) := by
    intro r
    induction r with
    | zero => intro u hu; exact ⟨u, hu, rfl, by simp⟩
    | succ r ih =>
      intro u hu
      obtain ⟨y, hyK, hyu⟩ := hpred u hu
      obtain ⟨x, hxK, hxy, hpx⟩ := ih y hyK
      have hpy : p y = p u - (m : ZMod l) := by
        have hv : p u - p y = (m : ZMod l) := by rw [← hyu.2, ZMod.natCast_zmod_val]
        calc
          p y = p u - (p u - p y) := by abel
          _ = p u - (m : ZMod l) := by rw [hv]
      refine ⟨x, hxK, ⟨y, hxy, hyu.1⟩, ?_⟩
      rw [hpx, hpy, add_mul, one_mul, Nat.cast_add]; abel
  have hne : ∃ j : ZMod l, (R j).Nonempty :=
    ⟨p (c 0), c 0, (hmemR _ _).mpr ⟨hcK 0, rfl⟩⟩
  have hprop : ∀ j : ZMod l, R j ⊂ univ := by
    intro j
    refine Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq => ?_⟩
    have h0 : p (c 0) = j := ((hmemR j (c 0)).mp (heq ▸ mem_univ (c 0))).2
    have h1 : p (c 1) = j := ((hmemR j (c 1)).mp (heq ▸ mem_univ (c 1))).2
    have hstep := (hc 0).2
    rw [zero_add, h1, h0, sub_self, ZMod.val_zero] at hstep
    omega
  refine ⟨hne, hprop, fun v => ?_⟩
  let JT := univ.filter fun j : ZMod l => v ∈ exits A (R j)
  let JD := univ.filter fun j : ZMod l => v ∈ exits (RelPow A q) (R j)
  have hcardT : (∑ j : ZMod l, if v ∈ exits A (R j) then 1 else 0) = JT.card := by simp [JT]
  have hcardD : (∑ j : ZMod l, if v ∈ exits (RelPow A q) (R j) then 1 else 0) = JD.card := by
    simp [JD]
  rw [hcardT, hcardD]
  let φ : Fin q × ZMod l → ZMod l := fun z => z.2 - ((z.1.1 * m : ℕ) : ZMod l)
  have hdisp : ∀ j ∈ JT, (p v - j).val ≤ m ∧
      (v ∈ K → 1 ≤ (p v - j).val) ∧ (v ∉ K → (p v - j).val < m) := by
    intro j hj
    have hvex : v ∈ exits A (R j) := (mem_filter.mp hj).2
    obtain ⟨hvimg, hvnR⟩ := mem_sdiff.mp hvex
    obtain ⟨u, huR, huv⟩ := image_mem_iff.mp hvimg
    obtain ⟨huK, hpu⟩ := (hmemR j u).mp huR
    have hle : (p v - j).val ≤ m := hpu ▸ hinc u v huv
    refine ⟨hle, fun hvK => ?_, fun hvnK => ?_⟩
    · have hne' : p v ≠ j := fun h => hvnR ((hmemR j v).mpr ⟨hvK, h⟩)
      have hnz : (p v - j).val ≠ 0 := by
        rw [ne_eq, ZMod.val_eq_zero, sub_eq_zero]; exact hne'
      omega
    · by_contra hge
      have heq : (p v - p u).val = m := by rw [hpu]; omega
      exact hvnK (hclosed u huK v ⟨huv, heq⟩)
  have hmaps : Set.MapsTo φ ↑((univ : Finset (Fin q)) ×ˢ JT) ↑JD := by
    rintro ⟨r, j⟩ hmem
    have hj : j ∈ JT := (mem_product.mp hmem).2
    have hvex : v ∈ exits A (R j) := (mem_filter.mp hj).2
    obtain ⟨hvimg, _⟩ := mem_sdiff.mp hvex
    obtain ⟨u, huR, huv⟩ := image_mem_iff.mp hvimg
    obtain ⟨huK, hpu⟩ := (hmemR j u).mp huR
    obtain ⟨x, hxK, hxu, hpx⟩ := hback r.1 u huK
    have hxR : x ∈ R (φ (r, j)) := (hmemR _ _).mpr ⟨hxK, hpu ▸ hpx⟩
    have hxv : RelPow A q x v :=
      relPow_mono hr (show r.1 + 1 ≤ q by omega) ⟨u, hxu, huv⟩
    refine mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨image_mem_iff.mpr ⟨x, hxR, hxv⟩, ?_⟩⟩
    intro hvR
    obtain ⟨hvK, hpv⟩ := (hmemR _ _).mp hvR
    obtain ⟨hle, hpos, _⟩ := hdisp j hj
    have ha := hpos hvK
    have hsub : p v - φ (r, j) = (p v - j) + ((r.1 * m : ℕ) : ZMod l) := by dsimp only [φ]; abel
    have hsum_lt : (p v - j).val + r.1 * m < l := by
      have : r.1 * m ≤ (q - 1) * m := Nat.mul_le_mul_right m (by omega)
      have : m + (q - 1) * m = q * m := by
        have := Nat.sub_add_cancel (show 1 ≤ q by omega)
        calc m + (q - 1) * m = (1 + (q - 1)) * m := by ring
          _ = q * m := by rw [add_comm, this]
      omega
    have hval : (p v - φ (r, j)).val = (p v - j).val + r.1 * m := by
      rw [hsub]
      have h1 : (p v - j) + ((r.1 * m : ℕ) : ZMod l) =
          (((p v - j).val + r.1 * m : ℕ) : ZMod l) := by push_cast; simp
      rw [h1, ZMod.val_natCast, Nat.mod_eq_of_lt hsum_lt]
    have hval0 : 0 = (p v - j).val + r.1 * m := by
      calc 0 = (p v - φ (r, j)).val := by rw [hpv, sub_self, ZMod.val_zero]
        _ = (p v - j).val + r.1 * m := hval
    have hzero : (p v - j).val = 0 := (Nat.add_eq_zero_iff.mp hval0.symm).1
    omega
  have hinj : Set.InjOn φ ↑((univ : Finset (Fin q)) ×ˢ JT) := by
    rintro ⟨r₁, j₁⟩ h1 ⟨r₂, j₂⟩ h2 heq
    have hj₁ : j₁ ∈ JT := (mem_product.mp h1).2
    have hj₂ : j₂ ∈ JT := (mem_product.mp h2).2
    obtain ⟨hle₁, hpos₁, hlt₁⟩ := hdisp j₁ hj₁
    obtain ⟨hle₂, hpos₂, hlt₂⟩ := hdisp j₂ hj₂
    have hbound (r : Fin q) (a : ℕ) (ha : a ≤ m) : a + r.1 * m < l := by
      have : r.1 * m ≤ (q - 1) * m := Nat.mul_le_mul_right m (by omega)
      have : m + (q - 1) * m = q * m := by
        have := Nat.sub_add_cancel (show 1 ≤ q by omega)
        calc m + (q - 1) * m = (1 + (q - 1)) * m := by ring
          _ = q * m := by rw [add_comm, this]
      omega
    have hval_eq : (p v - j₁).val + r₁.1 * m = (p v - j₂).val + r₂.1 * m := by
      have hsub : p v - φ (r₁, j₁) = p v - φ (r₂, j₂) := congrArg (p v - ·) heq
      have hcast (r : Fin q) (j : ZMod l) (hle : (p v - j).val ≤ m) :
          (p v - φ (r, j)).val = (p v - j).val + r.1 * m := by
        have h1' : p v - φ (r, j) = (((p v - j).val + r.1 * m : ℕ) : ZMod l) := by
          dsimp only [φ]; push_cast; simp only [ZMod.natCast_zmod_val]; abel
        rw [h1', ZMod.val_natCast, Nat.mod_eq_of_lt (hbound r _ hle)]
      rw [← hcast r₁ j₁ hle₁, ← hcast r₂ j₂ hle₂, hsub]
    have hr_eq : r₁.1 = r₂.1 := by
      by_cases hvK : v ∈ K
      · have h1' := hpos₁ hvK; have h2' := hpos₂ hvK
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have : (r₁.1 + 1) * m ≤ r₂.1 * m := Nat.mul_le_mul_right m hlt
          rw [add_mul, one_mul] at this; omega
        · have : (r₂.1 + 1) * m ≤ r₁.1 * m := Nat.mul_le_mul_right m hgt
          rw [add_mul, one_mul] at this; omega
      · have h1' := hlt₁ hvK; have h2' := hlt₂ hvK
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have : (r₁.1 + 1) * m ≤ r₂.1 * m := Nat.mul_le_mul_right m hlt
          rw [add_mul, one_mul] at this; omega
        · have : (r₂.1 + 1) * m ≤ r₁.1 * m := Nat.mul_le_mul_right m hgt
          rw [add_mul, one_mul] at this; omega
    have ha_eq : (p v - j₁).val = (p v - j₂).val := by rw [hr_eq] at hval_eq; omega
    have hj_eq : j₁ = j₂ := by
      have hsub : p v - j₁ = p v - j₂ := ZMod.val_injective l ha_eq
      calc j₁ = p v - (p v - j₁) := by abel
        _ = p v - (p v - j₂) := by rw [hsub]
        _ = j₂ := by abel
    exact Prod.ext (Fin.ext hr_eq) hj_eq
  have hle := card_le_card_of_injOn φ hmaps hinj
  simpa [card_product] using hle

/-- Shell boundary vector `Δ_q(S)_v = q * 1_{v ∈ exits A S} - 1_{v ∈ exits (A^q) S}`. -/
def boundary [DecidableEq V] (q : ℕ) (A : V → V → Prop) (S : Finset V) (j : V) : ℝ :=
  (if j ∈ exits A S then q else 0 : ℝ) - if j ∈ exits (RelPow A q) S then 1 else 0

/-- Alias for the shell boundary cut vector `boundary q A S`. -/
def cutVec [DecidableEq V] (q : ℕ) (A : V → V → Prop) (S : Finset V) (v : V) : ℝ :=
  boundary q A S v

/-- **Bipartite Eulerian Marginal Balance:**
On any bipartite partition `V = L ⊔ R`, any Eulerian circulation `f` supported on cross-edges
has equal total marginal mass on `L` and `R`; when normalized to sum to `1`, both parts carry
exact mass `1 / 2`. -/
theorem bipartite_eulerian_marginals_balanced [DecidableEq V]
    {L R : Finset V} (hdisj : Disjoint L R) (hcov : L ∪ R = univ)
    {f : V → V → ℝ}
    (hbip : ∀ u v, f u v ≠ 0 → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L))
    (heuler : ∀ u, ∑ v : V, f u v = ∑ v : V, f v u) :
    let lam : V → ℝ := fun u => ∑ v : V, f u v
    (∑ u ∈ L, lam u) = ∑ v ∈ R, lam v ∧
    (∑ u : V, lam u = 1 → (∑ u ∈ L, lam u) = 1 / 2 ∧ (∑ v ∈ R, lam v) = 1 / 2) := by
  intro lam
  have hL_eq : ∑ u ∈ L, lam u = ∑ u ∈ L, ∑ v ∈ R, f u v := by
    refine sum_congr rfl fun u hu => ?_
    symm
    refine sum_subset (subset_univ _) fun v _ hvNotR => ?_
    by_contra hne
    rcases hbip u v hne with ⟨_, hvR⟩ | ⟨huR, _⟩
    · exact hvNotR hvR
    · exact disjoint_left.mp hdisj hu huR
  have hR_eq : ∑ v ∈ R, lam v = ∑ u ∈ L, ∑ v ∈ R, f u v := by
    calc
      ∑ v ∈ R, lam v = ∑ v ∈ R, ∑ u : V, f u v := sum_congr rfl fun v _ => heuler v
      _ = ∑ v ∈ R, ∑ u ∈ L, f u v := by
        refine sum_congr rfl fun v hv => ?_
        symm
        refine sum_subset (subset_univ _) fun u _ huNotL => ?_
        by_contra hne
        rcases hbip u v hne with ⟨huL, _⟩ | ⟨_, hvL⟩
        · exact huNotL huL
        · exact disjoint_right.mp hdisj hv hvL
      _ = ∑ u ∈ L, ∑ v ∈ R, f u v := sum_comm
  have hbal : ∑ u ∈ L, lam u = ∑ v ∈ R, lam v := hL_eq.trans hR_eq.symm
  refine ⟨hbal, fun htot => ?_⟩
  have hsplit : (∑ u ∈ L, lam u) + ∑ v ∈ R, lam v = 1 := by
    rw [← sum_union hdisj, hcov, htot]
  constructor <;> linarith

/-- Proper arcs of the `2m`-vertex bipartite family `H_{2m}`:
matching arcs `inl i → inr i` and anti-matching arcs `inr i → inl j` (`i ≠ j`). -/
def h2mAdj (m : ℕ) : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → Prop
  | Sum.inl i, Sum.inr j => i = j
  | Sum.inr i, Sum.inl j => i ≠ j
  | _, _ => False

/-- Closed adjacency relation of `H_{2m}`. -/
def h2mRel (m : ℕ) (x y : Fin m ⊕ Fin m) : Prop :=
  x = y ∨ h2mAdj m x y

/-- **Infinite-Family Bipartite Circulation-Flux Impossibility on `H_{2m}`:**
For every `m ≥ 3`, `H_{2m}` is reflexive, `NoShortReturn 3`, of diameter `≤ 3`, and EVERY
normalized Eulerian circulation marginal `p` satisfies
`∑_{i : Fin m} (p^T Δ_3)_{a_i} = (m - 2) / 2 > 0`,
hence `∃ v, (m - 2) / (2 * m) ≤ ∑ u, p u * cutVec 3 (h2mRel m) {u} v`. -/
theorem h2m_bipartite_circulation_impossibility {m : ℕ} (hm : 3 ≤ m) :
    (∀ x, h2mRel m x x) ∧
    NoShortReturn 3 (h2mRel m) ∧
    (∀ x y, RelPow (h2mRel m) 3 x y) ∧
    ∀ f : (Fin m ⊕ Fin m) → (Fin m ⊕ Fin m) → ℝ,
      (∀ u v, f u v ≠ 0 → h2mAdj m u v) →
      (∀ u, ∑ v, f u v = ∑ v, f v u) →
      let p : (Fin m ⊕ Fin m) → ℝ := fun u => ∑ v, f u v
      (∑ u, p u = 1) →
      (∑ i : Fin m, ∑ u : Fin m ⊕ Fin m, p u * cutVec 3 (h2mRel m) {u} (Sum.inl i)) =
        ((m : ℝ) - 2) / 2 ∧
      ∃ v : Fin m ⊕ Fin m,
        ((m : ℝ) - 2) / (2 * (m : ℝ)) ≤ ∑ u : Fin m ⊕ Fin m, p u * cutVec 3 (h2mRel m) {u} v := by
  have hrefl : ∀ x, h2mRel m x x := fun _ => Or.inl rfl
  classical
  have hcq : NoShortReturn 3 (h2mRel m) := by
    intro x y hxy ⟨z, hyz, hzx⟩
    replace hyz := (relPow_one y z).mp hyz
    rcases x with i | i <;> rcases y with j | j <;> rcases z with k | k <;>
      simp only [h2mRel, h2mAdj, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, or_false] at *
    all_goals grind
  have hdiam : ∀ x y, RelPow (h2mRel m) 3 x y := by
    intro x y
    rcases x with i | i <;> rcases y with j | j
    · by_cases hij : i = j
      · subst hij; exact relPow_refl hrefl 3 _
      · exact ⟨Sum.inl j, ⟨Sum.inr i, (relPow_one _ _).mpr (Or.inr rfl), Or.inr hij⟩, hrefl _⟩
    · by_cases hij : i = j
      · subst hij
        exact relPow_mono hrefl (by decide : 1 ≤ 3) ((relPow_one _ _).mpr (Or.inr rfl))
      · exact ⟨Sum.inl j, ⟨Sum.inr i, (relPow_one _ _).mpr (Or.inr rfl), Or.inr hij⟩, Or.inr rfl⟩
    · by_cases hij : i = j
      · subst hij
        let k : Fin m := ⟨(i.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
        have hik : i ≠ k := fun he => by
          have hv := congrArg Fin.val he
          dsimp only [k] at hv
          have hi := i.isLt
          by_cases h1 : i.1 + 1 < m
          · rw [Nat.mod_eq_of_lt h1] at hv; omega
          · have h2 : i.1 + 1 = m := by omega
            rw [h2, Nat.mod_self] at hv; omega
        exact ⟨Sum.inr k, ⟨Sum.inl k, (relPow_one _ _).mpr (Or.inr hik), Or.inr rfl⟩,
          Or.inr hik.symm⟩
      · exact relPow_mono hrefl (by decide : 1 ≤ 3) ((relPow_one _ _).mpr (Or.inr hij))
    · by_cases hij : i = j
      · subst hij; exact relPow_refl hrefl 3 _
      · exact ⟨Sum.inr j, ⟨Sum.inl j, (relPow_one _ _).mpr (Or.inr hij), Or.inr rfl⟩, hrefl _⟩
  refine ⟨hrefl, hcq, hdiam, ?_⟩
  intro f hsupp heuler p hp_sum
  let L : Finset (Fin m ⊕ Fin m) := univ.image Sum.inl
  let R : Finset (Fin m ⊕ Fin m) := univ.image Sum.inr
  have hdisj : Disjoint L R := disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨_, _, rfl⟩ := mem_image.mp h1
    obtain ⟨_, _, h⟩ := mem_image.mp h2
    cases h
  have hcov : L ∪ R = univ := by
    ext x
    simp only [mem_union, mem_image, mem_univ, true_and, iff_true, L, R]
    rcases x with i | i
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr ⟨i, rfl⟩
  have hbip : ∀ u v, f u v ≠ 0 → (u ∈ L ∧ v ∈ R) ∨ (u ∈ R ∧ v ∈ L) := by
    intro u v hne
    have hadj := hsupp u v hne
    rcases u with i | i <;> rcases v with j | j <;> simp only [h2mAdj] at hadj
    · exact Or.inl ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩
    · exact Or.inr ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, mem_image.mpr ⟨j, mem_univ _, rfl⟩⟩
  have hbal := (bipartite_eulerian_marginals_balanced hdisj hcov hbip heuler).2 hp_sum
  have hpL : ∑ i : Fin m, p (Sum.inl i) = 1 / 2 := by
    have h1 := hbal.1
    rw [sum_image (fun _ _ _ _ he => Sum.inl.inj he)] at h1
    exact h1
  have hpR : ∑ i : Fin m, p (Sum.inr i) = 1 / 2 := by
    have h1 := hbal.2
    rw [sum_image (fun _ _ _ _ he => Sum.inr.inj he)] at h1
    exact h1
  have hcol (i : Fin m) :
      ∑ u : Fin m ⊕ Fin m, p u * cutVec 3 (h2mRel m) {u} (Sum.inl i) =
        3 * ((1 / 2 : ℝ) - p (Sum.inr i)) + p (Sum.inl i) - 1 := by
    have hsing (u : Fin m ⊕ Fin m) :
        cutVec 3 (h2mRel m) {u} (Sum.inl i) =
          if OffDiag (h2mRel m) u (Sum.inl i) then (2 : ℝ)
          else if u = Sum.inl i then 0 else -1 := by
      unfold cutVec boundary
      have hmem1 : Sum.inl i ∈ exits (h2mRel m) {u} ↔ OffDiag (h2mRel m) u (Sum.inl i) := by
        simp only [exits, mem_sdiff, image_mem_iff, mem_singleton, OffDiag]
        exact ⟨fun ⟨⟨_, rfl, h1⟩, h2⟩ => ⟨h1, Ne.symm h2⟩,
          fun ⟨h1, h2⟩ => ⟨⟨u, rfl, h1⟩, Ne.symm h2⟩⟩
      have hmem3 : Sum.inl i ∈ exits (RelPow (h2mRel m) 3) {u} ↔ u ≠ Sum.inl i := by
        simp only [exits, mem_sdiff, image_mem_iff, mem_singleton]
        exact ⟨fun ⟨_, h2⟩ => Ne.symm h2, fun h => ⟨⟨u, rfl, hdiam u _⟩, Ne.symm h⟩⟩
      by_cases h1 : OffDiag (h2mRel m) u (Sum.inl i)
      · simp only [hmem1, hmem3, h1, h1.2, ne_eq, not_false_eq_true, ↓reduceIte]; norm_num
      · by_cases h2 : u = Sum.inl i
        · subst h2
          have hno : ¬ OffDiag (h2mRel m) (Sum.inl i) (Sum.inl i) := fun h => h.2 rfl
          simp [hmem1, hmem3, hno]
        · simp [hmem1, hmem3, h1, h2]
    simp_rw [hsing, Fintype.sum_sum_type]
    have hLpart : ∑ j : Fin m, p (Sum.inl j) *
        (if OffDiag (h2mRel m) (Sum.inl j) (Sum.inl i) then (2 : ℝ)
          else if (Sum.inl j : Fin m ⊕ Fin m) = Sum.inl i then 0 else -1) =
        p (Sum.inl i) - ∑ j : Fin m, p (Sum.inl j) := by
      have hterm (j : Fin m) : p (Sum.inl j) *
          (if OffDiag (h2mRel m) (Sum.inl j) (Sum.inl i) then (2 : ℝ)
            else if (Sum.inl j : Fin m ⊕ Fin m) = Sum.inl i then 0 else -1) =
          (if j = i then p (Sum.inl j) else 0) - p (Sum.inl j) := by
        have hno : ¬ OffDiag (h2mRel m) (Sum.inl j) (Sum.inl i) := by
          simp [OffDiag, h2mRel, h2mAdj]
        by_cases hji : j = i
        · subst hji; simp [OffDiag]
        · simp [hno, hji]
      simp only [hterm, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
    have hRpart : ∑ j : Fin m, p (Sum.inr j) *
        (if OffDiag (h2mRel m) (Sum.inr j) (Sum.inl i) then (2 : ℝ)
          else if (Sum.inr j : Fin m ⊕ Fin m) = Sum.inl i then 0 else -1) =
        3 * ((∑ j : Fin m, p (Sum.inr j)) - p (Sum.inr i)) - ∑ j : Fin m, p (Sum.inr j) := by
      have hterm (j : Fin m) : p (Sum.inr j) *
          (if OffDiag (h2mRel m) (Sum.inr j) (Sum.inl i) then (2 : ℝ)
            else if (Sum.inr j : Fin m ⊕ Fin m) = Sum.inl i then 0 else -1) =
          3 * (if j ≠ i then p (Sum.inr j) else 0) - p (Sum.inr j) := by
        by_cases hji : j = i
        · subst hji
          have hno : ¬ OffDiag (h2mRel m) (Sum.inr j) (Sum.inl j) := by
            simp [OffDiag, h2mRel, h2mAdj]
          simp [hno]
        · have hyes : OffDiag (h2mRel m) (Sum.inr j) (Sum.inl i) := by
            simp [OffDiag, h2mRel, h2mAdj, hji]
          simp only [hyes, ne_eq, hji, not_false_eq_true, ↓reduceIte]; ring
      have hsub_i : (∑ j : Fin m, if j ≠ i then p (Sum.inr j) else 0) =
          (∑ j : Fin m, p (Sum.inr j)) - p (Sum.inr i) := by
        have h1 : (∑ j : Fin m, if j ≠ i then p (Sum.inr j) else 0) +
            (∑ j : Fin m, if j = i then p (Sum.inr j) else 0) = ∑ j : Fin m, p (Sum.inr j) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j _ => by by_cases hji : j = i <;> simp [hji]
        simp only [sum_ite_eq', mem_univ, ↓reduceIte] at h1
        linarith
      simp_rw [hterm, sum_sub_distrib, ← mul_sum, hsub_i]
    rw [hLpart, hRpart, hpL, hpR]
    ring
  have hsumA : (∑ i : Fin m, ∑ u : Fin m ⊕ Fin m, p u * cutVec 3 (h2mRel m) {u} (Sum.inl i)) =
      ((m : ℝ) - 2) / 2 := by
    simp_rw [hcol, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_sub_distrib, hpL, hpR,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine ⟨hsumA, ?_⟩
  by_contra hlt
  push Not at hlt
  have hsum_lt : ∑ i : Fin m, ∑ u : Fin m ⊕ Fin m, p u * cutVec 3 (h2mRel m) {u} (Sum.inl i) <
      ∑ _i : Fin m, ((m : ℝ) - 2) / (2 * (m : ℝ)) :=
    sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩) fun i _ => hlt (Sum.inl i)
  rw [hsumA, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hmul_eq : (m : ℝ) * (((m : ℝ) - 2) / (2 * (m : ℝ))) = ((m : ℝ) - 2) / 2 := by
    field_simp [hm_pos.ne']
  linarith

/-- Proper arcs of the 6-vertex bipartite graph `G6_bip`:
`0 → {3, 4}`, `1 → {4, 5}`, `2 → {5, 3}`, `3 → 1`, `4 → 2`, `5 → 0`. -/
def D6_bip (u v : Fin 6) : Prop :=
  (u = 0 ∧ (v = 3 ∨ v = 4)) ∨ (u = 1 ∧ (v = 4 ∨ v = 5)) ∨ (u = 2 ∧ (v = 5 ∨ v = 3)) ∨
  (u = 3 ∧ v = 1) ∨ (u = 4 ∧ v = 2) ∨ (u = 5 ∧ v = 0)

instance : DecidableRel D6_bip := fun u v => by unfold D6_bip; infer_instance

/-- Closed adjacency relation of `G6_bip`. -/
def A6_bip (u v : Fin 6) : Prop := u = v ∨ D6_bip u v

instance : DecidableRel A6_bip := fun u v => by unfold A6_bip; infer_instance

/-- Positive weight vector `w = ![1, 1, 1, 2, 2, 2]` on `G6_bip`. -/
def w6_bip : Fin 6 → ℝ := ![1, 1, 1, 2, 2, 2]

/-- Left part `{0, 1, 2}` of `G6_bip`. -/
def L6_bip : Finset (Fin 6) := {0, 1, 2}

/-- Right part `{3, 4, 5}` of `G6_bip`. -/
def R6_bip : Finset (Fin 6) := {3, 4, 5}

private lemma A6_bip_sq_iff (u v : Fin 6) :
    RelPow A6_bip 2 u v ↔ ∃ k : Fin 6, A6_bip u k ∧ A6_bip k v := by
  constructor
  · rintro ⟨k, huk, hkv⟩; exact ⟨k, (relPow_one u k).mp huk, hkv⟩
  · rintro ⟨k, huk, hkv⟩; exact ⟨k, (relPow_one u k).mpr huk, hkv⟩

private lemma A6_bip_cube_univ (u v : Fin 6) : RelPow A6_bip 3 u v := by
  have hiff : RelPow A6_bip 3 u v ↔ ∃ a b : Fin 6, A6_bip u a ∧ A6_bip a b ∧ A6_bip b v := by
    constructor
    · rintro ⟨b, hab, hbv⟩
      obtain ⟨a, hua, hab'⟩ := (A6_bip_sq_iff u b).mp hab
      exact ⟨a, b, hua, hab', hbv⟩
    · rintro ⟨a, b, hua, hab, hbv⟩
      exact ⟨b, (A6_bip_sq_iff u b).mpr ⟨a, hua, hab⟩, hbv⟩
  rw [hiff]
  clear hiff
  revert u v
  decide

/-- **Refutation of Eulerian-Support Bilateral Payoff Negativity on `G6_bip`:**
`G6_bip` is reflexive, `NoShortReturn 3`, compatible with `B' = A6_bip^2`, and at
`w = ![1,1,1,2,2,2]` the bilateral payoff against `B' = A^2` equals `+2` on `L6_bip` and `-1` on
`R6_bip`. Consequently, EVERY normalized Eulerian circulation marginal `p` on `G6_bip` satisfies
`p(L) = p(R) = 1/2` and `∑ x, p x * binaryBilateralPayoff A (A^2) w x = 1/2 > 0`. -/
theorem g6_bip_refutes_euler_support :
    (∀ u, A6_bip u u) ∧
    NoShortReturn 3 A6_bip ∧
    Compatible A6_bip (RelPow A6_bip 2) ∧
    (∀ x : Fin 6, binaryBilateralPayoff A6_bip (RelPow A6_bip 2) w6_bip x =
      if x ∈ L6_bip then (2 : ℝ) else -1) ∧
    ∀ f : Fin 6 → Fin 6 → ℝ,
      (∀ u v, f u v ≠ 0 → D6_bip u v) →
      (∀ u, ∑ v : Fin 6, f u v = ∑ v : Fin 6, f v u) →
      let p : Fin 6 → ℝ := fun u => ∑ v : Fin 6, f u v
      (∑ u : Fin 6, p u = 1) →
      (∑ u ∈ L6_bip, p u = 1 / 2) ∧
      (∑ v ∈ R6_bip, p v = 1 / 2) ∧
      (∑ x : Fin 6, p x * binaryBilateralPayoff A6_bip (RelPow A6_bip 2) w6_bip x) = 1 / 2 := by
  have hrefl : ∀ u, A6_bip u u := fun _ => Or.inl rfl
  have hcq : NoShortReturn 3 A6_bip := by
    intro u v huv hvu
    rw [A6_bip_sq_iff] at hvu
    revert u v huv hvu
    decide
  have hcompat : Compatible A6_bip (RelPow A6_bip 2) :=
    ⟨hrefl, relPow_refl hrefl 2, hcq⟩
  have hpay (x : Fin 6) : binaryBilateralPayoff A6_bip (RelPow A6_bip 2) w6_bip x =
      if x ∈ L6_bip then (2 : ℝ) else -1 := by
    have hCRel (u v : Fin 6) : CRel A6_bip (RelPow A6_bip 2) u v ↔ True := by
      rw [cRel_relPow]
      exact iff_true_intro (A6_bip_cube_univ u v)
    have heq1 : relSet (OffDiag A6_bip) x = univ.filter fun y => A6_bip x y ∧ x ≠ y := by
      ext y; simp [mem_relSet, OffDiag]
    have heq2 : relSet (OffDiag (RelPow A6_bip 2)) x =
        univ.filter fun y => (∃ k : Fin 6, A6_bip x k ∧ A6_bip k y) ∧ x ≠ y := by
      ext y; simp [mem_relSet, OffDiag, A6_bip_sq_iff]
    have heq3 : relSet (OffDiag (CRel A6_bip (RelPow A6_bip 2))) x =
        univ.filter fun y => x ≠ y := by
      ext y; simp [mem_relSet, OffDiag, hCRel]
    unfold binaryBilateralPayoff
    rw [heq1, heq2, heq3]
    fin_cases x <;>
      simp [Finset.sum_filter, Fin.sum_univ_six, w6_bip, L6_bip, A6_bip, D6_bip] <;> norm_num
  refine ⟨hrefl, hcq, hcompat, hpay, ?_⟩
  intro f hsupp heuler p hp_sum
  have hdisj : Disjoint L6_bip R6_bip := by decide
  have hcov : L6_bip ∪ R6_bip = univ := by decide
  have hbip_D : ∀ u v : Fin 6, D6_bip u v →
      (u ∈ L6_bip ∧ v ∈ R6_bip) ∨ (u ∈ R6_bip ∧ v ∈ L6_bip) := by decide
  have hbip : ∀ u v, f u v ≠ 0 → (u ∈ L6_bip ∧ v ∈ R6_bip) ∨ (u ∈ R6_bip ∧ v ∈ L6_bip) :=
    fun u v hne => hbip_D u v (hsupp u v hne)
  obtain ⟨hpL, hpR⟩ := (bipartite_eulerian_marginals_balanced hdisj hcov hbip heuler).2 hp_sum
  refine ⟨hpL, hpR, ?_⟩
  simp_rw [hpay]
  rw [← hcov, sum_union hdisj]
  have hLsum : (∑ x ∈ L6_bip, p x * (if x ∈ L6_bip then (2 : ℝ) else -1)) =
      2 * ∑ x ∈ L6_bip, p x := by
    rw [mul_sum]
    refine sum_congr rfl fun x hx => by simp [hx]; ring
  have hRsum : (∑ x ∈ R6_bip, p x * (if x ∈ L6_bip then (2 : ℝ) else -1)) = -∑ x ∈ R6_bip, p x := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun x hx => ?_
    have hnot : x ∉ L6_bip := disjoint_right.mp hdisj hx
    simp [hnot]
  rw [hLsum, hRsum, hpL, hpR]
  norm_num

/-- **Weighted Spectral-Trace `C_3`-Free Identity (Matrix Trace Form):**
For any finite `C_3`-free digraph `D` and any vertex weight `μ : V → ℝ`, setting
`Dhat_{ij} = √(μ_i) √(μ_j) D_{ij}`, `S = Dhat + Dhatᵀ`, and `B = Dhat - Dhatᵀ`, we have
`tr(Dhat^3) = 0` and the exact spectral-trace identity `tr(S^3) = 3 * tr(Bᵀ * S * B)`. -/
theorem weighted_spectral_trace_c3_free [DecidableEq V]
    {D : V → V → Prop} (hc3 : ∀ x y z, D x y → D y z → ¬ D z x)
    (μ : V → ℝ) :
    let Dhat : Matrix V V ℝ :=
      Matrix.of fun i j => Real.sqrt (μ i) * Real.sqrt (μ j) * (if D i j then 1 else 0)
    let S : Matrix V V ℝ := Dhat + Dhatᵀ
    let B : Matrix V V ℝ := Dhat - Dhatᵀ
    (Dhat ^ 3).trace = 0 ∧ (S ^ 3).trace = 3 * (Bᵀ * S * B).trace := by
  intro Dhat S B
  have hD3 : (Dhat ^ 3).trace = 0 := by
    have hpow : Dhat ^ 3 = Dhat * Dhat * Dhat := by
      rw [pow_succ, pow_succ, pow_one]
    rw [hpow, Matrix.trace]
    refine sum_eq_zero fun x _ => ?_
    simp only [Matrix.diag_apply, Matrix.mul_apply, sum_mul]
    refine sum_eq_zero fun z _ => sum_eq_zero fun y _ => ?_
    dsimp only [Dhat, Matrix.of_apply]
    by_cases hxy : D x y
    · by_cases hyz : D y z
      · have hzx : ¬ D z x := hc3 x y z hxy hyz
        simp [hxy, hyz, hzx]
      · simp [hyz]
    · simp [hxy]
  refine ⟨hD3, ?_⟩
  have hS_sym : Sᵀ = S := by
    dsimp only [S]
    rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have hB_skew : Bᵀ = -B := by
    dsimp only [B]
    rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
  have htr_SSB : (S * S * B).trace = 0 := by
    have h1 : (S * S * B).trace = ((S * S * B)ᵀ).trace := (Matrix.trace_transpose _).symm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hS_sym, hB_skew,
      Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm B (S * S)] at h1
    linarith
  have htr_SBS : (S * B * S).trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, htr_SSB]
  have htr_BSS : (B * S * S).trace = 0 := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, htr_SSB]
  have htr_B3 : (B * B * B).trace = 0 := by
    have h1 : (B * B * B).trace = ((B * B * B)ᵀ).trace := (Matrix.trace_transpose _).symm
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hB_skew] at h1
    simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.trace_neg, ← Matrix.mul_assoc] at h1
    linarith
  have htr_BSB : (B * S * B).trace = -(Bᵀ * S * B).trace := by
    rw [hB_skew, Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, neg_neg]
  have htr_SBB : (S * B * B).trace = -(Bᵀ * S * B).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, htr_BSB]
  have htr_BBS : (B * B * S).trace = -(Bᵀ * S * B).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, htr_SBB]
  have h2D : (2 : ℝ) • Dhat = S + B := by
    ext i j
    simp only [S, B, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hexp : ((2 : ℝ) • Dhat) ^ 3 =
      S ^ 3 + S * S * B + S * B * S + B * S * S +
      S * B * B + B * S * B + B * B * S + B * B * B := by
    rw [h2D, pow_succ, pow_succ, pow_one, pow_succ, pow_succ, pow_one]
    noncomm_ring
  have hlhs : (((2 : ℝ) • Dhat) ^ 3).trace = 0 := by
    rw [smul_pow, Matrix.trace_smul, hD3, smul_zero]
  have hrhs : (((2 : ℝ) • Dhat) ^ 3).trace = (S ^ 3).trace - 3 * (Bᵀ * S * B).trace := by
    rw [hexp]
    simp only [Matrix.trace_add, htr_SSB, htr_SBS, htr_BSS, htr_SBB, htr_BSB, htr_BBS, htr_B3]
    ring
  linarith

/-- **Weighted Spectral-Trace `C_3`-Free Identity (Triple-Sum Form):**
For any finite `C_3`-free digraph `D` and ANY vertex weight `μ : V → ℝ` (no sign restriction),
letting `s x y = D x y + D y x` and `b x y = D x y - D y x`,
`∑ x y z, μ x μ y μ z s_{xy} s_{yz} s_{zx} = 3 ∑ z, μ z ∑ x y, μ x μ y b_{xz} s_{xy} b_{yz}`. -/
theorem weighted_spectral_sum_c3_free
    {D : V → V → Prop} (hc3 : ∀ x y z, D x y → D y z → ¬ D z x) (μ : V → ℝ) :
    let d : V → V → ℝ := fun x y => if D x y then 1 else 0
    let s : V → V → ℝ := fun x y => d x y + d y x
    let b : V → V → ℝ := fun x y => d x y - d y x
    (∑ x, ∑ y, ∑ z, μ x * μ y * μ z * s x y * s y z * s z x) =
      3 * ∑ z, μ z * ∑ x, ∑ y, μ x * μ y * b x z * s x y * b y z := by
  intro d s b
  have hs_sym (x y : V) : s x y = s y x := add_comm _ _
  have hb_skew (x y : V) : b x y = -b y x := by dsimp only [b]; ring
  have hD3 : ∑ x, ∑ y, ∑ z, μ x * μ y * μ z * (8 * d x y * d y z * d z x) = 0 := by
    refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => sum_eq_zero fun z _ => ?_
    dsimp only [d]
    by_cases hxy : D x y
    · by_cases hyz : D y z
      · have hzx : ¬ D z x := hc3 x y z hxy hyz
        simp [hxy, hyz, hzx]
      · simp [hyz]
    · simp [hxy]
  have hcyc (f : V → V → V → ℝ) :
      (∑ x, ∑ y, ∑ z, f x y z) = ∑ x, ∑ y, ∑ z, f z x y := by
    calc
      ∑ x, ∑ y, ∑ z, f x y z = ∑ y, ∑ x, ∑ z, f x y z := sum_comm
      _ = ∑ y, ∑ z, ∑ x, f x y z := sum_congr rfl fun _ _ => sum_comm
      _ = ∑ x, ∑ y, ∑ z, f z x y := rfl
  have hswap_zero {f : V → V → V → ℝ}
      (hneg : ∀ x y z, f x z y = -f x y z) :
      ∑ x, ∑ y, ∑ z, f x y z = 0 := by
    have h1 : ∑ x, ∑ y, ∑ z, f x y z = ∑ x, ∑ y, ∑ z, f x z y :=
      sum_congr rfl fun x _ => sum_comm
    have h2 : ∑ x, ∑ y, ∑ z, f x z y = -(∑ x, ∑ y, ∑ z, f x y z) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun z _ => hneg x y z
    linarith
  have hssb : ∑ x, ∑ y, ∑ z, μ x * μ y * μ z * s x y * b y z * s z x = 0 :=
    hswap_zero fun x y z => by rw [hs_sym x z, hs_sym y x, hb_skew z y]; ring
  have hsb_s : ∑ x, ∑ y, ∑ z, μ x * μ y * μ z * b x y * s y z * s z x = 0 := by
    rw [hcyc, hcyc]
    have heq : ∑ x, ∑ y, ∑ z, μ y * μ z * μ x * b y z * s z x * s x y =
        ∑ x, ∑ y, ∑ z, μ x * μ y * μ z * s x y * b y z * s z x :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
    rw [heq, hssb]
  have hss_b : ∑ x, ∑ y, ∑ z, μ x * μ y * μ z * s x y * s y z * b z x = 0 := by
    rw [hcyc]
    have heq : ∑ x, ∑ y, ∑ z, μ z * μ x * μ y * s z x * s x y * b y z =
        ∑ x, ∑ y, ∑ z, μ x * μ y * μ z * s x y * b y z * s z x :=
      sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
    rw [heq, hssb]
  have hbbb : ∑ x, ∑ y, ∑ z, μ x * μ y * μ z * b x y * b y z * b z x = 0 :=
    hswap_zero fun x y z => by rw [hb_skew x z, hb_skew z y, hb_skew y x]; ring
  have hQ : ∑ x, ∑ y, ∑ z, μ x * μ y * μ z * s x y * b y z * b z x =
      -(∑ z, μ z * ∑ x, ∑ y, μ x * μ y * b x z * s x y * b y z) := by
    rw [hcyc, hcyc, ← sum_neg_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun y _ => by rw [hb_skew z x]; ring
  have hQ2 : ∑ x, ∑ y, ∑ z, μ x * μ y * μ z * b x y * s y z * b z x =
      ∑ x, ∑ y, ∑ z, μ x * μ y * μ z * s x y * b y z * b z x := by
    rw [hcyc]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  have hQ3 : ∑ x, ∑ y, ∑ z, μ x * μ y * μ z * b x y * b y z * s z x =
      ∑ x, ∑ y, ∑ z, μ x * μ y * μ z * s x y * b y z * b z x := by
    rw [hcyc, hcyc]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring
  have hpoint (x y z : V) :
      μ x * μ y * μ z * (8 * d x y * d y z * d z x) =
      μ x * μ y * μ z * s x y * s y z * s z x +
      μ x * μ y * μ z * s x y * s y z * b z x +
      μ x * μ y * μ z * s x y * b y z * s z x +
      μ x * μ y * μ z * b x y * s y z * s z x +
      μ x * μ y * μ z * s x y * b y z * b z x +
      μ x * μ y * μ z * b x y * s y z * b z x +
      μ x * μ y * μ z * b x y * b y z * s z x +
      μ x * μ y * μ z * b x y * b y z * b z x := by
    dsimp only [s, b]; ring
  simp_rw [hpoint, sum_add_distrib] at hD3
  rw [hss_b, hssb, hsb_s, hQ2, hQ3, hbbb, hQ] at hD3
  linarith

end SuperOrbitsCutsAndSpectral

/-! ## Kernel Axiom Audit -/

section AxiomAudit

/--
info: 'DATG.Core.HallCirculationAndTransport.scc_hereditary_weakness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms scc_hereditary_weakness

/--
info: 'DATG.Core.HallCirculationAndTransport.non_sc_hall_circ_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms non_sc_hall_circ_counterexample

/--
info: 'DATG.Core.HallCirculationAndTransport.universal_absorption_law' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms universal_absorption_law

/--
info: 'DATG.Core.HallCirculationAndTransport.singleton_hall_circ_lower_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms singleton_hall_circ_lower_bound

/--
info: 'DATG.Core.HallCirculationAndTransport.q2_single_root_hall_circ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms q2_single_root_hall_circ

/--
info: 'DATG.Core.HallCirculationAndTransport.stationary_markov_hall_circ_of_singleton_weak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms stationary_markov_hall_circ_of_singleton_weak

/--
info: 'DATG.Core.HallCirculationAndTransport.shifted_absorption_expansion_all_q' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms shifted_absorption_expansion_all_q

/--
info: 'DATG.Core.HallCirculationAndTransport.q2_hall_circ_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms q2_hall_circ_unconditional

/--
info: 'DATG.Core.HallCirculationAndTransport.arbitrary_height_forward_nonempty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms arbitrary_height_forward_nonempty

/--
info: 'DATG.Core.HallCirculationAndTransport.arbitrary_height_layered_forward_mass' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms arbitrary_height_layered_forward_mass

/--
info: 'DATG.Core.HallCirculationAndTransport.q2_arbitrary_height_unconditional' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms q2_arbitrary_height_unconditional

/--
info: 'DATG.Core.HallCirculationAndTransport.arbitrary_height_internal_closure_reduction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms arbitrary_height_internal_closure_reduction

/--
info: 'DATG.Core.HallCirculationAndTransport.general_forward_mass_lemma' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms general_forward_mass_lemma

/--
info: 'DATG.Core.HallCirculationAndTransport.all_q_all_l_markov_transport_prices' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms all_q_all_l_markov_transport_prices

/--
info: 'DATG.Core.HallCirculationAndTransport.superOrbit_const_multiplicity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms superOrbit_const_multiplicity

/--
info: 'DATG.Core.HallCirculationAndTransport.superOrbit_of_circular_labelling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms superOrbit_of_circular_labelling

/--
info: 'DATG.Core.HallCirculationAndTransport.coordinatewise_cut_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms coordinatewise_cut_obstruction

/--
info: 'DATG.Core.HallCirculationAndTransport.bipartite_eulerian_marginals_balanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms bipartite_eulerian_marginals_balanced

/--
info: 'DATG.Core.HallCirculationAndTransport.h2m_bipartite_circulation_impossibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms h2m_bipartite_circulation_impossibility

/--
info: 'DATG.Core.HallCirculationAndTransport.g6_bip_refutes_euler_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms g6_bip_refutes_euler_support

/--
info: 'DATG.Core.HallCirculationAndTransport.weighted_spectral_trace_c3_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms weighted_spectral_trace_c3_free

/--
info: 'DATG.Core.HallCirculationAndTransport.weighted_spectral_sum_c3_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms weighted_spectral_sum_c3_free

end AxiomAudit

end

end DATG.Core.HallCirculationAndTransport

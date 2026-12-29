/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.PlanarDuality
import DATG.Core.MapContraction
import DATG.Core.SignedTransshipment
import Mathlib.Tactic

/-!
# DATG.Core.Discharging — Charge Ledgers, Pure-Kernel Ring-Word Certification & Planar Map Reducibility

Pure, maximum-generality combinatorial-map discharging compiler, pure-kernel cyclic ring-word
certifier, high-degree cyclic slot-shift amortization engine, and homomorphism-hereditary planar
combinatorial-map reducibility API:

1. **Layer 1 — `ChargeLedger` (Exact Rational & Scaled-Integer Charge Conservation + Unified
   `(a, b)`-Euler Vertex–Face Ledger):**
   - `finalChargeOfFlow`, `flowOfSend`, `finalChargeOfSend` (polymorphic over any `[AddCommGroup R]`,
     with explicit `ℚ` and `ℤ` specializations).
   - `sum_finalCharge_eq_sum_initCharge` for arbitrary skew-symmetric flows
     (`∀ u v, flow u v + flow v u = 0`), `sum_finalChargeOfSend_eq`, `bipartite_charge_conservation`,
     and discharging contradiction templates (`exists_neg_finalCharge_of_sum_neg`,
     `discharging_false_of_sum_neg`).
   - Unified `(a, b)`-Euler vertex–face ledger `euler_ab_ledger` on any finite `CombMap`:
     `∑ v, ((a - b) * deg v - 2 * a) + ∑ f, (b * faceDeg f - 2 * a) = -2 * a * χ(M)`
     (and `= -4 * a * C(M) ≤ -4 * a` on nonempty planar maps for `0 ≤ a`), specializing cleanly to
     `triangulation_deg_sub_six_sum` (`∑ v, (deg v - 6) = -6 * χ(M) ≤ -12`),
     `euler_triangulation_sum_deg_sub_six`, `euler_discharging_six`, `euler_discharging_four`, and
     girth-`g` planar edge bounds (`girth_planar_edge_bound`).

2. **Layer 2 — `RingWordAutomaton` (Pure-Kernel `decide +kernel` Cyclic Ring-Word Certifier +
   High-Degree Cyclic Slot-Shift Telescoping):**
   - Length-indexed finite-alphabet cyclic words `RingWord B d`, structural Boolean enumerator
     `checkAllRingWords`, counting enumerator `countAllRingWords`, and sound reflection theorems
     `ringWord_budget_certify` and `finalScaledCharge_nonneg_of_checkAllRingWords`.
   - Exact 3-bucket (`{5, 6, ≥7}`) ring-word certificate for `d ∈ {5, 6, 7}` with the 4-slot
     consecutive-5 flank rule `hasConsec5Flanks`, verified purely in the Lean kernel by
     `decide +kernel` (`1,014` total words passing: `57` at `d = 5`, `94` at `d = 6`, `863` at
     `d = 7`, with exact minimum scaled final charge `0` attained on all three degrees).
   - Pure algebraic cyclic slot-shift telescoping `cyclic_shift_telescope_eq` and
     `cyclic_shift_amortize_le`, immediately yielding the all-`d ≥ 8` donor bound
     `24 * (d - 6) ≥ 6 * d` (`highDeg_donor_finalCharge_nonneg`) with zero case enumeration.

3. **Layer 3 — `PlanarReducibility` (Homomorphism-Hereditary Planar `CombMap` Minor, Surgery &
   Vacated-Disk API Built on `PlanarDuality` and `MapContraction`):**
   - Generic homomorphism-hereditary graph predicate `IsHomHereditary P` (closed under graph
     homomorphisms `G →g H`, with instances for `H₀`-homomorphisms and graph isomorphisms).
   - Combinatorial-map bijection transport (`combMapTransport`), orientation-reversing mirror map
     (`revMap`, preserving planarity, simplicity, and `toSimpleGraph` while reversing cyclic
     vertex rings), and planar map simplification (`simplify_planar_map`, `simplify_planar_map_hom`).
   - Iterative planar dart-list contraction (`contract_dartList_planar`) and vacated-disk quotient
     (`planar_vacatedDisk_quotient`, `planar_vacatedDisk_homHereditary`) built directly on
     `MapContraction.contractEdge`.
   - Triangulation cyclic ring-step identities (`triangulation_ring_step`), neighborhood-to-ring
     summation (`sum_neighbors_eq_ring_sum`), and algebraic Jordan separating-cycle duality
     (`simple_dicycle_dual_dicut_separation`).
-/

namespace DATG.Core.Discharging

open scoped BigOperators Classical
open DATG.Core.PlanarDuality
open DATG.Core.MapContraction

/-! ## Section 1 (Layer 1): Charge Ledgers & Unified `(a, b)`-Euler Vertex–Face Identity -/

section ChargeLedger

/-- Final charge at vertex `v` after applying a pairwise flow `flow u v` (net charge entering `v`
from `u`). -/
def finalChargeOfFlow {V R : Type*} [Fintype V] [AddCommGroup R]
    (init : V → R) (flow : V → V → R) (v : V) : R :=
  init v + ∑ u : V, flow u v

/-- Skew-symmetric flow induced by a directional transfer rule `send u v` (charge sent from `u`
to `v`). -/
def flowOfSend {V R : Type*} [AddCommGroup R] (send : V → V → R) (u v : V) : R :=
  send u v - send v u

/-- Final charge at vertex `v` under a directional transfer rule `send u v` (what `u` sends to `v`).
Works over any additive commutative group `R`, in particular `ℚ` and `ℤ`. -/
def finalChargeOfSend {V R : Type*} [Fintype V] [AddCommGroup R]
    (init : V → R) (send : V → V → R) (v : V) : R :=
  init v + (∑ u : V, send u v) - (∑ u : V, send v u)

/-- Exact-rational specialization of `finalChargeOfSend`. -/
abbrev finalChargeOfSendRat {V : Type*} [Fintype V]
    (init : V → ℚ) (send : V → V → ℚ) (v : V) : ℚ :=
  finalChargeOfSend init send v

/-- Scaled-integer specialization of `finalChargeOfSend`. -/
abbrev finalChargeOfSendInt {V : Type*} [Fintype V]
    (init : V → ℤ) (send : V → V → ℤ) (v : V) : ℤ :=
  finalChargeOfSend init send v

lemma flowOfSend_skew {V R : Type*} [AddCommGroup R] (send : V → V → R) (u v : V) :
    flowOfSend send u v + flowOfSend send v u = 0 := by
  unfold flowOfSend
  abel

lemma finalChargeOfSend_eq_finalChargeOfFlow {V R : Type*} [Fintype V] [AddCommGroup R]
    (init : V → R) (send : V → V → R) (v : V) :
    finalChargeOfSend init send v = finalChargeOfFlow init (flowOfSend send) v := by
  unfold finalChargeOfSend finalChargeOfFlow flowOfSend
  rw [Finset.sum_sub_distrib]
  abel

/-- Any skew-symmetric pairwise flow (`flow u v + flow v u = 0`) sums to zero over `V × V`
provided the additive group has no 2-torsion (`x + x = 0 → x = 0`). -/
theorem sum_skew_flow_eq_zero {V R : Type*} [Fintype V] [AddCommGroup R]
    (flow : V → V → R) (hskew : ∀ u v : V, flow u v + flow v u = 0)
    (htors : ∀ x : R, x + x = 0 → x = 0) :
    ∑ v : V, ∑ u : V, flow u v = 0 := by
  apply htors
  calc
    (∑ v : V, ∑ u : V, flow u v) + (∑ v : V, ∑ u : V, flow u v)
        = (∑ v : V, ∑ u : V, flow u v) + (∑ v : V, ∑ u : V, flow v u) := by
          congr 1
          exact Finset.sum_comm
    _ = ∑ v : V, ∑ u : V, (flow u v + flow v u) := by
          simp only [Finset.sum_add_distrib]
    _ = ∑ _v : V, ∑ _u : V, (0 : R) := by
          refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => hskew u v
    _ = 0 := by simp

private lemma eq_zero_of_add_self_eq_zero {R : Type*} [AddCommGroup R] [LinearOrder R]
    [IsOrderedAddMonoid R] {x : R} (hx : x + x = 0) : x = 0 := by
  rcases lt_trichotomy x 0 with hlt | heq | hgt
  · have hneg : x + x < 0 := by simpa using add_lt_add hlt hlt
    exact absurd hx (ne_of_lt hneg)
  · exact heq
  · have hpos : 0 < x + x := by simpa using add_lt_add hgt hgt
    exact absurd hx (ne_of_gt hpos)

/-- **Skew-Symmetric Charge Conservation:**
For ANY linearly ordered additive commutative group `R` (e.g., `ℚ`, `ℤ`, `ℝ`) and ANY
skew-symmetric flow `flow u v + flow v u = 0`, the total final charge equals the total initial
charge. -/
theorem sum_finalCharge_eq_sum_initCharge {V R : Type*} [Fintype V]
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (init : V → R) (flow : V → V → R)
    (hskew : ∀ u v : V, flow u v + flow v u = 0) :
    ∑ v : V, finalChargeOfFlow init flow v = ∑ v : V, init v := by
  unfold finalChargeOfFlow
  rw [Finset.sum_add_distrib,
    sum_skew_flow_eq_zero flow hskew (fun _ hx => eq_zero_of_add_self_eq_zero hx), add_zero]

/-- Rational specialization of skew-symmetric charge conservation. -/
theorem sum_finalCharge_eq_sum_initCharge_rat {V : Type*} [Fintype V]
    (init : V → ℚ) (flow : V → V → ℚ)
    (hskew : ∀ u v : V, flow u v + flow v u = 0) :
    ∑ v : V, finalChargeOfFlow init flow v = ∑ v : V, init v :=
  sum_finalCharge_eq_sum_initCharge init flow hskew

/-- Scaled-integer specialization of skew-symmetric charge conservation. -/
theorem sum_finalCharge_eq_sum_initCharge_int {V : Type*} [Fintype V]
    (init : V → ℤ) (flow : V → V → ℤ)
    (hskew : ∀ u v : V, flow u v + flow v u = 0) :
    ∑ v : V, finalChargeOfFlow init flow v = ∑ v : V, init v :=
  sum_finalCharge_eq_sum_initCharge init flow hskew

/-- **Directional-Send Charge Conservation (Arbitrary `AddCommGroup`):**
Total final charge equals total initial charge without dividing by `2` or assuming torsion-freeness. -/
theorem sum_finalChargeOfSend_eq {V R : Type*} [Fintype V] [AddCommGroup R]
    (init : V → R) (send : V → V → R) :
    ∑ v : V, finalChargeOfSend init send v = ∑ v : V, init v := by
  unfold finalChargeOfSend
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hswap : (∑ v : V, ∑ u : V, send u v) = ∑ v : V, ∑ u : V, send v u := Finset.sum_comm
  rw [hswap]
  abel

/-- Rational specialization of `sum_finalChargeOfSend_eq`. -/
theorem sum_finalChargeOfSend_rat {V : Type*} [Fintype V]
    (init : V → ℚ) (send : V → V → ℚ) :
    ∑ v : V, finalChargeOfSendRat init send v = ∑ v : V, init v :=
  sum_finalChargeOfSend_eq init send

/-- Scaled-integer specialization of `sum_finalChargeOfSend_eq`. -/
theorem sum_finalChargeOfSend_int {V : Type*} [Fintype V]
    (init : V → ℤ) (send : V → V → ℤ) :
    ∑ v : V, finalChargeOfSendInt init send v = ∑ v : V, init v :=
  sum_finalChargeOfSend_eq init send

/-- Scaling a directional charge rule by an integer factor `scale` scales the final charge
linearly at every vertex. -/
theorem finalChargeOfSend_scale_int {V : Type*} [Fintype V]
    (scale : ℤ) (init : V → ℤ) (send : V → V → ℤ) (v : V) :
    finalChargeOfSend (fun x => scale * init x) (fun u w => scale * send u w) v =
      scale * finalChargeOfSend init send v := by
  unfold finalChargeOfSend
  simp only [← Finset.mul_sum]
  ring

/-- Lifting a scaled-integer charge rule into `ℚ`: if `0 ≤ finalChargeOfSend initZ sendZ v` with
`0 < scale`, then the unscaled rational final charge is nonnegative. -/
theorem finalChargeOfSend_rat_nonneg_of_scaled_int {V : Type*} [Fintype V]
    {scale : ℤ} (hpos : 0 < scale)
    (initQ : V → ℚ) (sendQ : V → V → ℚ)
    (initZ : V → ℤ) (sendZ : V → V → ℤ)
    (hinit : ∀ x, (scale : ℚ) * initQ x = (initZ x : ℚ))
    (hsend : ∀ u w, (scale : ℚ) * sendQ u w = (sendZ u w : ℚ))
    (v : V) (hnn : 0 ≤ finalChargeOfSend initZ sendZ v) :
    0 ≤ finalChargeOfSend initQ sendQ v := by
  have hscale_pos : (0 : ℚ) < (scale : ℚ) := by exact_mod_cast hpos
  have hmul : (scale : ℚ) * finalChargeOfSend initQ sendQ v =
      ((finalChargeOfSend initZ sendZ v : ℤ) : ℚ) := by
    unfold finalChargeOfSend
    simp only [Int.cast_sub, Int.cast_add, Int.cast_sum]
    rw [mul_sub, mul_add, hinit v, Finset.mul_sum, Finset.mul_sum]
    congr 1
    · congr 1
      exact Finset.sum_congr rfl fun u _ => hsend u v
    · exact Finset.sum_congr rfl fun u _ => hsend v u
  have hnnQ : (0 : ℚ) ≤ ((finalChargeOfSend initZ sendZ v : ℤ) : ℚ) := by exact_mod_cast hnn
  nlinarith

/-- **Discharging Witness Principle (Skew-Symmetric Flow):**
If the total initial charge is strictly negative, then some vertex ends with strictly negative
final charge. -/
theorem exists_neg_finalCharge_of_sum_neg {V R : Type*} [Fintype V]
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (init : V → R) (flow : V → V → R)
    (hskew : ∀ u v : V, flow u v + flow v u = 0)
    (hneg : ∑ v : V, init v < 0) :
    ∃ v : V, finalChargeOfFlow init flow v < 0 := by
  by_contra h
  push Not at h
  have hnn : 0 ≤ ∑ v : V, finalChargeOfFlow init flow v :=
    Finset.sum_nonneg fun v _ => h v
  rw [sum_finalCharge_eq_sum_initCharge init flow hskew] at hnn
  exact not_lt_of_ge hnn hneg

/-- **Discharging Contradiction Template (Directional Send):**
If total initial charge is strictly negative yet every vertex has nonnegative final charge,
derive `False`. -/
theorem discharging_false_of_sum_neg {V R : Type*} [Fintype V]
    [AddCommGroup R] [LinearOrder R] [IsOrderedAddMonoid R]
    (init : V → R) (send : V → V → R)
    (hneg : ∑ v : V, init v < 0)
    (hnn : ∀ v : V, 0 ≤ finalChargeOfSend init send v) :
    False := by
  have hsum_nn : 0 ≤ ∑ v : V, finalChargeOfSend init send v :=
    Finset.sum_nonneg fun v _ => hnn v
  rw [sum_finalChargeOfSend_eq init send] at hsum_nn
  exact not_lt_of_ge hsum_nn hneg

/-- **Bipartite Vertex–Face Charge Conservation:**
Arbitrary transfers `sendVF` (vertices to faces) and `sendFV` (faces to vertices) preserve the
combined total charge across `V` and `F`. -/
theorem bipartite_charge_conservation {V F R : Type*} [Fintype V] [Fintype F] [AddCommGroup R]
    (initV : V → R) (initF : F → R) (sendVF : V → F → R) (sendFV : F → V → R) :
    (∑ v : V, (initV v + (∑ f : F, sendFV f v) - ∑ f : F, sendVF v f)) +
    (∑ f : F, (initF f + (∑ v : V, sendVF v f) - ∑ v : V, sendFV f v)) =
    (∑ v : V, initV v) + (∑ f : F, initF f) := by
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ f : F, ∑ v : V, sendVF v f) = ∑ v : V, ∑ f : F, sendVF v f := Finset.sum_comm
  have h2 : (∑ f : F, ∑ v : V, sendFV f v) = ∑ v : V, ∑ f : F, sendFV f v := Finset.sum_comm
  rw [h1, h2]
  abel

/-! ### Unified `(a, b)`-Euler Vertex–Face Ledger -/

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- **Unified `(a, b)`-Euler Vertex–Face Ledger (All Genera & Components, `ℤ`):**
On ANY finite combinatorial map `M` and ANY integers `a, b : ℤ`,
`∑ v, ((a - b) * deg(v) - 2 * a) + ∑ f, (b * faceDeg(f) - 2 * a) = -2 * a * χ(M)`. -/
theorem euler_ab_ledger (M : CombMap D) (a b : ℤ) :
    (∑ v : M.Vertex, ((a - b) * (M.vertexDeg v : ℤ) - 2 * a)) +
    (∑ f : M.Face, (b * (M.faceDeg f : ℤ) - 2 * a)) =
      -2 * a * M.eulerChar := by
  have hV : ∑ v : M.Vertex, (M.vertexDeg v : ℤ) = 2 * (M.numEdges : ℤ) := by
    exact_mod_cast M.sum_vertex_deg_eq_two_edges
  have hF : ∑ f : M.Face, (M.faceDeg f : ℤ) = 2 * (M.numEdges : ℤ) := by
    exact_mod_cast M.sum_face_deg_eq_two_edges
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, hV, hF]
  unfold CombMap.eulerChar
  change ((a - b) * (2 * (M.numEdges : ℤ)) - (M.numVertices : ℤ) * (2 * a)) +
    (b * (2 * (M.numEdges : ℤ)) - (M.numFaces : ℤ) * (2 * a)) =
    -2 * a * ((M.numVertices : ℤ) - (M.numEdges : ℤ) + (M.numFaces : ℤ))
  ring

/-- **Unified `(a, b)`-Euler Vertex–Face Ledger (Exact Rational Form, `ℚ`):** -/
theorem euler_ab_ledger_rat (M : CombMap D) (a b : ℚ) :
    (∑ v : M.Vertex, ((a - b) * (M.vertexDeg v : ℚ) - 2 * a)) +
    (∑ f : M.Face, (b * (M.faceDeg f : ℚ) - 2 * a)) =
      -2 * a * (M.eulerChar : ℚ) := by
  have hV : ∑ v : M.Vertex, (M.vertexDeg v : ℚ) = 2 * (M.numEdges : ℚ) := by
    exact_mod_cast M.sum_vertex_deg_eq_two_edges
  have hF : ∑ f : M.Face, (M.faceDeg f : ℚ) = 2 * (M.numEdges : ℚ) := by
    exact_mod_cast M.sum_face_deg_eq_two_edges
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, hV, hF]
  unfold CombMap.eulerChar
  push_cast
  change ((a - b) * (2 * (M.numEdges : ℚ)) - (M.numVertices : ℚ) * (2 * a)) +
    (b * (2 * (M.numEdges : ℚ)) - (M.numFaces : ℚ) * (2 * a)) =
    -2 * a * ((M.numVertices : ℚ) - (M.numEdges : ℚ) + (M.numFaces : ℚ))
  ring

/-- Planar `(a, b)`-Euler vertex–face ledger: on any planar map `M` (`χ(M) = 2 * C(M)`),
the total `(a, b)`-charge equals `-4 * a * C(M)`. -/
theorem euler_ab_ledger_planar (M : CombMap D) (hP : M.IsPlanarMap) (a b : ℤ) :
    (∑ v : M.Vertex, ((a - b) * (M.vertexDeg v : ℤ) - 2 * a)) +
    (∑ f : M.Face, (b * (M.faceDeg f : ℤ) - 2 * a)) =
      -4 * a * (M.numComps : ℤ) := by
  rw [euler_ab_ledger M a b, hP]
  ring

/-- On any nonempty planar map `M` with `0 ≤ a`, the total `(a, b)`-charge is at most `-4 * a`. -/
theorem euler_ab_ledger_planar_le (M : CombMap D) (hne : Nonempty D) (hP : M.IsPlanarMap)
    {a : ℤ} (ha : 0 ≤ a) (b : ℤ) :
    (∑ v : M.Vertex, ((a - b) * (M.vertexDeg v : ℤ) - 2 * a)) +
    (∑ f : M.Face, (b * (M.faceDeg f : ℤ) - 2 * a)) ≤ -4 * a := by
  obtain ⟨d₀⟩ := hne
  have hC : (1 : ℤ) ≤ (M.numComps : ℤ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
  rw [euler_ab_ledger_planar M hP a b]
  nlinarith

/-- On any connected planar map `M` (`C(M) = 1`), the total `(a, b)`-charge equals `-4 * a`. -/
theorem euler_ab_ledger_connected_planar (M : CombMap D) (hconn : M.numComps = 1)
    (hP : M.IsPlanarMap) (a b : ℤ) :
    (∑ v : M.Vertex, ((a - b) * (M.vertexDeg v : ℤ) - 2 * a)) +
    (∑ f : M.Face, (b * (M.faceDeg f : ℤ) - 2 * a)) = -4 * a := by
  rw [euler_ab_ledger_planar M hP a b, hconn]
  ring

/-- **Triangulation Vertex-Charge Identity (All Genera & Components):**
In any triangulation (`∀ f, faceDeg f = 3`), `∑ v, (deg v - 6) = -6 * χ(M)`. -/
theorem triangulation_deg_sub_six_sum (M : CombMap D)
    (hface3 : ∀ f : M.Face, M.faceDeg f = 3) :
    ∑ v : M.Vertex, ((M.vertexDeg v : ℤ) - 6) = -6 * M.eulerChar := by
  have h := euler_ab_ledger M 3 2
  have hf0 : ∑ f : M.Face, (2 * (M.faceDeg f : ℤ) - 2 * 3) = 0 :=
    Finset.sum_eq_zero fun f _ => by rw [hface3 f]; norm_num
  rw [hf0, add_zero] at h
  convert h using 1
  · refine Finset.sum_congr rfl fun v _ => by ring
  · ring

/-- On any nonempty planar triangulation, `∑ v, (deg v - 6) ≤ -12`. -/
theorem triangulation_deg_sub_six_sum_planar_le (M : CombMap D) (hne : Nonempty D)
    (hP : M.IsPlanarMap) (hface3 : ∀ f : M.Face, M.faceDeg f = 3) :
    ∑ v : M.Vertex, ((M.vertexDeg v : ℤ) - 6) ≤ -12 := by
  obtain ⟨d₀⟩ := hne
  have hC : (1 : ℤ) ≤ (M.numComps : ℤ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨M.compOf d₀⟩
  rw [triangulation_deg_sub_six_sum M hface3, hP]
  linarith

/-- On any connected planar triangulation, `∑ v, (deg v - 6) = -12`. -/
theorem euler_triangulation_sum_deg_sub_six (M : CombMap D) (hconn : M.numComps = 1)
    (hP : M.IsPlanarMap) (hface3 : ∀ f : M.Face, M.faceDeg f = 3) :
    ∑ v : M.Vertex, ((M.vertexDeg v : ℤ) - 6) = -12 := by
  rw [triangulation_deg_sub_six_sum M hface3, hP, hconn]
  norm_num

/-- Scaled-integer triangulation vertex-charge identity (`-12 * scale`, e.g. `-288` at `scale = 24`). -/
theorem triangulation_scaled_charge_sum (M : CombMap D) (hconn : M.numComps = 1)
    (hP : M.IsPlanarMap) (hface3 : ∀ f : M.Face, M.faceDeg f = 3) (scale : ℤ) :
    ∑ v : M.Vertex, scale * ((M.vertexDeg v : ℤ) - 6) = -12 * scale := by
  rw [← Finset.mul_sum, euler_triangulation_sum_deg_sub_six M hconn hP hface3]
  ring

/-- Specialization `(a, b) = (3, 2)` of `euler_ab_ledger`: classic 6-charge Euler discharging
identity `∑ v, (6 - deg v) + ∑ f, (6 - 2 * faceDeg f) = 12`. -/
theorem euler_discharging_six (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) :
    (∑ v : M.Vertex, (6 - (M.vertexDeg v : ℤ))) +
    (∑ f : M.Face, (6 - 2 * (M.faceDeg f : ℤ))) = 12 := by
  have h := euler_ab_ledger_connected_planar M hconn hP 3 2
  have hv : ∑ v : M.Vertex, (6 - (M.vertexDeg v : ℤ)) =
      - ∑ v : M.Vertex, (((3 : ℤ) - 2) * (M.vertexDeg v : ℤ) - 2 * 3) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hf : ∑ f : M.Face, (6 - 2 * (M.faceDeg f : ℤ)) =
      - ∑ f : M.Face, ((2 : ℤ) * (M.faceDeg f : ℤ) - 2 * 3) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [hv, hf]
  linarith

/-- Specialization `(a, b) = (2, 1)` of `euler_ab_ledger`: classic 4-charge Euler discharging
identity `∑ v, (4 - deg v) + ∑ f, (4 - faceDeg f) = 8`. -/
theorem euler_discharging_four (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap) :
    (∑ v : M.Vertex, (4 - (M.vertexDeg v : ℤ))) +
    (∑ f : M.Face, (4 - (M.faceDeg f : ℤ))) = 8 := by
  have h := euler_ab_ledger_connected_planar M hconn hP 2 1
  have hv : ∑ v : M.Vertex, (4 - (M.vertexDeg v : ℤ)) =
      - ∑ v : M.Vertex, (((2 : ℤ) - 1) * (M.vertexDeg v : ℤ) - 2 * 2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hf : ∑ f : M.Face, (4 - (M.faceDeg f : ℤ)) =
      - ∑ f : M.Face, ((1 : ℤ) * (M.faceDeg f : ℤ) - 2 * 2) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun f _ => by ring
  rw [hv, hf]
  linarith

/-- Specialization `(a, b) = (g, 2)` of `euler_ab_ledger`: girth-`g` planar vertex-charge inequality
`∑ v, ((g - 2) * deg v - 2 * g) ≤ -4 * g`. -/
theorem girth_planar_vertex_charge_le (M : CombMap D) (hconn : M.numComps = 1)
    (hP : M.IsPlanarMap) {g : ℕ} (hface : ∀ f : M.Face, g ≤ M.faceDeg f) :
    ∑ v : M.Vertex, (((g : ℤ) - 2) * (M.vertexDeg v : ℤ) - 2 * (g : ℤ)) ≤ -4 * (g : ℤ) := by
  have h := euler_ab_ledger_connected_planar M hconn hP (g : ℤ) 2
  have hf_nn : 0 ≤ ∑ f : M.Face, ((2 : ℤ) * (M.faceDeg f : ℤ) - 2 * (g : ℤ)) :=
    Finset.sum_nonneg fun f _ => by
      have hg : (g : ℤ) ≤ (M.faceDeg f : ℤ) := by exact_mod_cast hface f
      linarith
  linarith

/-- **Girth-`g` Planar Edge Bound via `(g, 2)`-Ledger:**
In any connected planar map with all face degrees `≥ g`, `(g - 2) * E ≤ g * (V - 2)`. -/
theorem girth_planar_edge_bound (M : CombMap D) (hconn : M.numComps = 1)
    (hP : M.IsPlanarMap) {g : ℕ} (hface : ∀ f : M.Face, g ≤ M.faceDeg f) :
    ((g : ℤ) - 2) * (M.numEdges : ℤ) ≤ (g : ℤ) * ((M.numVertices : ℤ) - 2) := by
  have h := girth_planar_vertex_charge_le M hconn hP hface
  have hV : ∑ v : M.Vertex, (M.vertexDeg v : ℤ) = 2 * (M.numEdges : ℤ) := by
    exact_mod_cast M.sum_vertex_deg_eq_two_edges
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, hV] at h
  change ((g : ℤ) - 2) * (2 * (M.numEdges : ℤ)) - (M.numVertices : ℤ) * (2 * (g : ℤ)) ≤
    -4 * (g : ℤ) at h
  linarith

end ChargeLedger

/-! ## Section 2 (Layer 2): Pure-Kernel Ring-Word Automaton & Cyclic Slot-Shift Amortization -/

section RingWordAutomaton

/-- Length-indexed cyclic degree-bucket word over a finite alphabet `Fin B`.
Its inductive structure reduces directly inside the Lean kernel without `Fintype` overhead. -/
inductive RingWord (B : ℕ) : ℕ → Type
  | nil : RingWord B 0
  | cons : {d : ℕ} → Fin B → RingWord B d → RingWord B (d + 1)
  deriving DecidableEq

/-- Index into a `RingWord B d` at slot `k : Fin d`. -/
def RingWord.get {B : ℕ} : {d : ℕ} → RingWord B d → Fin d → Fin B
  | _ + 1, .cons a _, ⟨0, _⟩ => a
  | _ + 1, .cons _ w, ⟨k + 1, hk⟩ => w.get ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Build a `RingWord B d` from any function `Fin d → Fin B`. -/
def RingWord.ofFn {B : ℕ} : {d : ℕ} → (Fin d → Fin B) → RingWord B d
  | 0, _ => .nil
  | _ + 1, f => .cons (f ⟨0, Nat.zero_lt_succ _⟩)
      (RingWord.ofFn fun k => f ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)

@[simp]
theorem RingWord.get_ofFn {B : ℕ} :
    ∀ {d : ℕ} (f : Fin d → Fin B) (k : Fin d), (RingWord.ofFn f).get k = f k
  | 0, _, k => Fin.elim0 k
  | _ + 1, _, ⟨0, _⟩ => rfl
  | d + 1, f, ⟨k + 1, hk⟩ =>
    RingWord.get_ofFn (d := d) (fun j => f ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
      ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem RingWord.ofFn_get {B : ℕ} :
    ∀ {d : ℕ} (w : RingWord B d), RingWord.ofFn w.get = w
  | 0, .nil => rfl
  | _ + 1, .cons a w => by
    change RingWord.cons a (RingWord.ofFn w.get) = RingWord.cons a w
    rw [RingWord.ofFn_get w]

/-- Structural universal Boolean quantifier over `Fin n`. -/
def allFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ && allFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

theorem allFin_eq_true_iff :
    ∀ {n : ℕ} {f : Fin n → Bool}, allFin n f = true ↔ ∀ i : Fin n, f i = true
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | n + 1, f => by
    simp only [allFin, Bool.and_eq_true, allFin_eq_true_iff (n := n)]
    constructor
    · rintro ⟨hlast, hrest⟩ ⟨k, hk⟩
      by_cases hkn : k = n
      · subst hkn; exact hlast
      · exact hrest ⟨k, by omega⟩
    · intro hall
      exact ⟨hall ⟨n, Nat.lt_succ_self n⟩, fun i => hall ⟨i.1, Nat.lt_succ_of_lt i.2⟩⟩

/-- Structural existential Boolean quantifier over `Fin n`. -/
def anyFin : (n : ℕ) → (Fin n → Bool) → Bool
  | 0, _ => false
  | n + 1, f => f ⟨n, Nat.lt_succ_self n⟩ || anyFin n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)

theorem anyFin_eq_true_iff :
    ∀ {n : ℕ} {f : Fin n → Bool}, anyFin n f = true ↔ ∃ i : Fin n, f i = true
  | 0, _ => ⟨fun h => Bool.noConfusion h, fun ⟨i, _⟩ => Fin.elim0 i⟩
  | n + 1, f => by
    simp only [anyFin, Bool.or_eq_true, anyFin_eq_true_iff (n := n)]
    constructor
    · rintro (hlast | ⟨i, hi⟩)
      · exact ⟨⟨n, Nat.lt_succ_self n⟩, hlast⟩
      · exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, hi⟩
    · rintro ⟨⟨k, hk⟩, hfk⟩
      by_cases hkn : k = n
      · subst hkn; exact Or.inl hfk
      · exact Or.inr ⟨⟨k, by omega⟩, hfk⟩

/-- Kernel-reducible integer sum over `Fin n`. -/
def sumFinInt : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n + 1, f => sumFinInt n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFinInt_eq_sum :
    ∀ {n : ℕ} (f : Fin n → ℤ), sumFinInt n f = ∑ i : Fin n, f i
  | 0, _ => rfl
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    simp only [sumFinInt, Fin.last]
    rw [sumFinInt_eq_sum (n := n)]
    rfl

/-- Kernel-reducible natural-number sum over `Fin n`. -/
def sumFinNat : (n : ℕ) → (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, f => sumFinNat n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n, Nat.lt_succ_self n⟩

/-- Exhaustive pure-kernel Boolean verifier over all `B ^ d` words in `RingWord B d`. -/
def checkAllRingWords : {d : ℕ} → (B : ℕ) → (RingWord B d → Bool) → Bool
  | 0, _, P => P .nil
  | _ + 1, B, P => allFin B fun b => checkAllRingWords B fun w => P (.cons b w)

theorem checkAllRingWords_eq_true_iff :
    ∀ {d B : ℕ} {P : RingWord B d → Bool},
      checkAllRingWords B P = true ↔ ∀ w : RingWord B d, P w = true
  | 0, _, _ => ⟨fun h w => by cases w; exact h, fun h => h .nil⟩
  | d + 1, B, P => by
    simp only [checkAllRingWords, allFin_eq_true_iff, checkAllRingWords_eq_true_iff (d := d)]
    constructor
    · intro h w
      cases w with
      | cons a rest => exact h a rest
    · intro h a rest
      exact h (.cons a rest)

/-- Exhaustive pure-kernel counter of words in `RingWord B d` satisfying `P`. -/
def countAllRingWords : {d : ℕ} → (B : ℕ) → (RingWord B d → Bool) → ℕ
  | 0, _, P => if P .nil then 1 else 0
  | _ + 1, B, P => sumFinNat B fun b => countAllRingWords B fun w => P (.cons b w)

/-- **Generic Ring-Word Budget Reflection Lemma:**
Given any certified nonnegative lower bound `minFinalScaled` on all admissible ring words `w`,
any actual vertex charge dominated below by `minFinalScaled w₀` is nonnegative. -/
theorem ringWord_budget_certify {B d : ℕ}
    (admissible : (Fin d → Fin B) → Bool)
    (minFinalScaled : (Fin d → Fin B) → ℤ)
    (hcert : ∀ w : Fin d → Fin B, admissible w = true → 0 ≤ minFinalScaled w)
    (w₀ : Fin d → Fin B) (hadm : admissible w₀ = true)
    {actual : ℤ} (hbound : minFinalScaled w₀ ≤ actual) :
    0 ≤ actual :=
  le_trans (hcert w₀ hadm) hbound

/-- **Pure-Kernel Soundness Theorem for `checkAllRingWords`:**
If `checkAllRingWords` returns `true` for the implication `admissible w → 0 ≤ minFinalScaled w`,
then EVERY `w : Fin d → Fin B` satisfying `admissible (RingWord.ofFn w) = true` has
`0 ≤ minFinalScaled (RingWord.ofFn w)`. -/
theorem forall_ringWord_nonneg_of_checkAllRingWords {B d : ℕ}
    (admissible : RingWord B d → Bool)
    (minFinalScaled : RingWord B d → ℤ)
    (hcheck : checkAllRingWords B (fun w => !admissible w || decide (0 ≤ minFinalScaled w)) = true) :
    ∀ w : Fin d → Fin B, admissible (RingWord.ofFn w) = true →
      0 ≤ minFinalScaled (RingWord.ofFn w) := by
  intro w hadm
  have hall := (checkAllRingWords_eq_true_iff.mp hcheck) (RingWord.ofFn w)
  simp only [hadm, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hall
  exact hall

/-- **Direct Reflection Theorem from `checkAllRingWords` to an Actual Scaled Charge:** -/
theorem finalScaledCharge_nonneg_of_checkAllRingWords {B d : ℕ}
    (admissible : RingWord B d → Bool)
    (minFinalScaled : RingWord B d → ℤ)
    (hcheck : checkAllRingWords B (fun w => !admissible w || decide (0 ≤ minFinalScaled w)) = true)
    (w : Fin d → Fin B) (hadm : admissible (RingWord.ofFn w) = true)
    {actual : ℤ} (hbound : minFinalScaled (RingWord.ofFn w) ≤ actual) :
    0 ≤ actual :=
  le_trans (forall_ringWord_nonneg_of_checkAllRingWords admissible minFinalScaled hcheck w hadm) hbound

/-- Canonical 3-bucket degree classifier (`0 ↔ ≤ 5`, `1 ↔ 6`, `2 ↔ ≥ 7`). -/
def bucket3 (n : ℕ) : Fin 3 :=
  if n ≤ 5 then 0 else if n == 6 then 1 else 2

/-- Extract the cyclic neighbor degree-bucket word around a base dart `d₀` of a `CombMap`. -/
noncomputable def ringWordOf {D : Type*} [Fintype D] [DecidableEq D] {B : ℕ}
    (M : CombMap D) (bucket : ℕ → Fin B) (d₀ : D) :
    Fin (M.vertexDeg (M.vertOf d₀)) → Fin B :=
  fun k => bucket (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₀))))

/-- Fixed-length cyclic neighbor degree-bucket word around a base dart `d₀` of degree `d`. -/
noncomputable def ringWordOfDeg {D : Type*} [Fintype D] [DecidableEq D] {B d : ℕ}
    (M : CombMap D) (bucket : ℕ → Fin B) (d₀ : D) : Fin d → Fin B :=
  fun k => bucket (M.vertexDeg (M.vertOf (M.α ((M.σ ^ k.1) d₀))))

/-! ### Exact 3-Bucket (`{5, 6, ≥7}`) Pure-Kernel Certificate for `d ∈ {5, 6, 7}` -/

/-- Boolean nonconsecutivity predicate on a `d`-cycle (`i ≠ j`, `i + 1 ≢ j`, `j + 1 ≢ i (mod d)`). -/
def isNonConsec (d i j : ℕ) : Bool :=
  i != j && (i + 1) % d != j && (j + 1) % d != i

/-- 4-slot consecutive-5 flank rule (`hconsec5_flanks`): whenever two consecutive neighbors on a
`d`-ring both lie in bucket `0` (degree `5`), both outer flanking slots must lie in bucket `2`
(degree `≥ 7`). -/
def hasConsec5Flanks {d : ℕ} (hd : 0 < d) (w : RingWord 3 d) : Bool :=
  allFin d fun k =>
    let kNext : Fin d := ⟨(k.1 + 1) % d, Nat.mod_lt _ hd⟩
    let kPrev : Fin d := ⟨(k.1 + d - 1) % d, Nat.mod_lt _ hd⟩
    let kNext2 : Fin d := ⟨(k.1 + 2) % d, Nat.mod_lt _ hd⟩
    !(w.get k == 0 && w.get kNext == 0) || (w.get kPrev == 2 && w.get kNext2 == 2)

/-- Pairwise nonconsecutive `(0, ≤ 1)` exclusion (for `d ∈ {5, 6}`): no two nonconsecutive slots
have buckets `0` and `≤ 1` (equivalently `≠ 2`). -/
def noNonConsecPair0Le1 {d : ℕ} (w : RingWord 3 d) : Bool :=
  allFin d fun i =>
    allFin d fun j =>
      !(isNonConsec d i.1 j.1 && w.get i == 0 && w.get j != 2)

/-- Fast 7-rotation encoding of pairwise nonconsecutive `(0, 0, ≤ 1)` exclusion on a 7-ring:
every pairwise nonconsecutive triple in `Fin 7` is a cyclic shift `{r, r+2, r+4}`. -/
def noNonConsecTriple7 (w : RingWord 3 7) : Bool :=
  allFin 7 fun r =>
    let a := w.get r
    let b := w.get ⟨(r.1 + 2) % 7, Nat.mod_lt _ (by omega)⟩
    let c := w.get ⟨(r.1 + 4) % 7, Nat.mod_lt _ (by omega)⟩
    !((a == 0 && b == 0 && c != 2) ||
      (a == 0 && c == 0 && b != 2) ||
      (b == 0 && c == 0 && a != 2))

/-- Exact equivalence between the 7-rotation triple check and universal nonconsecutive triples
on `Fin 7` (certified by `decide +kernel` over `7^3 = 343` index triples). -/
theorem fin7_nonconsec_triple_iff (i j k : Fin 7) :
    (isNonConsec 7 i.1 j.1 = true ∧ isNonConsec 7 i.1 k.1 = true ∧ isNonConsec 7 j.1 k.1 = true) ↔
    ∃ r : Fin 7,
      let r2 : Fin 7 := ⟨(r.1 + 2) % 7, Nat.mod_lt _ (by omega)⟩
      let r4 : Fin 7 := ⟨(r.1 + 4) % 7, Nat.mod_lt _ (by omega)⟩
      (i = r ∧ j = r2 ∧ k = r4) ∨ (i = r ∧ j = r4 ∧ k = r2) ∨
      (i = r2 ∧ j = r ∧ k = r4) ∨ (i = r2 ∧ j = r4 ∧ k = r) ∨
      (i = r4 ∧ j = r ∧ k = r2) ∨ (i = r4 ∧ j = r2 ∧ k = r) := by
  revert i j k
  decide +kernel

/-- Admissibility predicate for 3-bucket ring words of degree `5`. -/
def admissible3Deg5 (w : RingWord 3 5) : Bool :=
  hasConsec5Flanks (by omega) w && noNonConsecPair0Le1 w

/-- Admissibility predicate for 3-bucket ring words of degree `6`. -/
def admissible3Deg6 (w : RingWord 3 6) : Bool :=
  hasConsec5Flanks (by omega) w && noNonConsecPair0Le1 w

/-- Admissibility predicate for 3-bucket ring words of degree `7`. -/
def admissible3Deg7 (w : RingWord 3 7) : Bool :=
  hasConsec5Flanks (by omega) w && noNonConsecTriple7 w

/-- Cyclic shift detector for the `(0, 0, 2, 2, 2)` bonus-transfer configuration on a 5-ring. -/
def hasBonusShift5 (w : RingWord 3 5) : Bool :=
  anyFin 5 fun s =>
    w.get s == 0 &&
    w.get ⟨(s.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ == 0 &&
    w.get ⟨(s.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩ == 2 &&
    w.get ⟨(s.1 + 3) % 5, Nat.mod_lt _ (by omega)⟩ == 2 &&
    w.get ⟨(s.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩ == 2

/-- Guaranteed scaled (`× 24`) minimum final charge of a degree-`5` vertex from its 3-bucket ring
word (`init = -24`, receives `+6` from every `≥ 6` neighbor plus `+6` on a `(0,0,2,2,2)` shift). -/
def minFinalScaled3Deg5 (w : RingWord 3 5) : ℤ :=
  -24 + sumFinInt 5 (fun k => if w.get k != 0 then 6 else 0) +
    (if hasBonusShift5 w then 6 else 0)

/-- Guaranteed scaled (`× 24`) minimum final charge of a degree-`6` vertex from its 3-bucket ring
word (`init = 0`, sends `6` to each `5`-neighbor, receives `3` from each `≥ 7`-neighbor). -/
def minFinalScaled3Deg6 (w : RingWord 3 6) : ℤ :=
  sumFinInt 6 fun k =>
    if w.get k == 0 then -6 else if w.get k == 2 then 3 else 0

/-- Guaranteed scaled (`× 24`) minimum final charge of a degree-`7` vertex from its 3-bucket ring
word (`init = 24`, sends at most `12` to a `5`-neighbor flanked on both sides by `≥ 7`-neighbors,
at most `6` to any other `5`-neighbor, and at most `3` to each `6`-neighbor). -/
def minFinalScaled3Deg7 (w : RingWord 3 7) : ℤ :=
  24 - sumFinInt 7 fun k =>
    if w.get k == 0 then
      if w.get ⟨(k.1 + 6) % 7, Nat.mod_lt _ (by omega)⟩ == 2 &&
         w.get ⟨(k.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ == 2 then 12 else 6
    else if w.get k == 1 then 3 else 0

/-- **Pure-Kernel Certificate (`d = 5`, `243` words, `57` passing):** -/
theorem cert_checkAll_ringWord3_deg5 :
    checkAllRingWords 3
      (fun w : RingWord 3 5 => !admissible3Deg5 w || decide (0 ≤ minFinalScaled3Deg5 w)) = true := by
  decide +kernel

/-- **Pure-Kernel Certificate (`d = 6`, `729` words, `94` passing):** -/
theorem cert_checkAll_ringWord3_deg6 :
    checkAllRingWords 3
      (fun w : RingWord 3 6 => !admissible3Deg6 w || decide (0 ≤ minFinalScaled3Deg6 w)) = true := by
  decide +kernel

/-- **Pure-Kernel Certificate (`d = 7`, `2,187` words, `863` passing):** -/
theorem cert_checkAll_ringWord3_deg7 :
    checkAllRingWords 3
      (fun w : RingWord 3 7 => !admissible3Deg7 w || decide (0 ≤ minFinalScaled3Deg7 w)) = true := by
  decide +kernel

/-- **Pure-Kernel Exact Word-Count Certificate (`{5: 57, 6: 94, 7: 863}`, total `1,014`):** -/
theorem cert_admissible_counts_deg567 :
    countAllRingWords 3 admissible3Deg5 = 57 ∧
    countAllRingWords 3 admissible3Deg6 = 94 ∧
    countAllRingWords 3 admissible3Deg7 = 863 := by
  decide +kernel

/-- Total count of passing 3-bucket ring words across `d ∈ {5, 6, 7}` equals `1,014`. -/
theorem cert_admissible_total_1014 :
    countAllRingWords 3 admissible3Deg5 +
    countAllRingWords 3 admissible3Deg6 +
    countAllRingWords 3 admissible3Deg7 = 1014 := by
  obtain ⟨h5, h6, h7⟩ := cert_admissible_counts_deg567
  omega

/-- Every passing degree-`5` ring word has nonnegative scaled final charge `0 ≤ minFinalScaled3Deg5`. -/
theorem ringWord3_deg5_nonneg (w : Fin 5 → Fin 3)
    (hadm : admissible3Deg5 (RingWord.ofFn w) = true) :
    0 ≤ minFinalScaled3Deg5 (RingWord.ofFn w) :=
  forall_ringWord_nonneg_of_checkAllRingWords admissible3Deg5 minFinalScaled3Deg5
    cert_checkAll_ringWord3_deg5 w hadm

/-- Every passing degree-`6` ring word has nonnegative scaled final charge `0 ≤ minFinalScaled3Deg6`. -/
theorem ringWord3_deg6_nonneg (w : Fin 6 → Fin 3)
    (hadm : admissible3Deg6 (RingWord.ofFn w) = true) :
    0 ≤ minFinalScaled3Deg6 (RingWord.ofFn w) :=
  forall_ringWord_nonneg_of_checkAllRingWords admissible3Deg6 minFinalScaled3Deg6
    cert_checkAll_ringWord3_deg6 w hadm

/-- Every passing degree-`7` ring word has nonnegative scaled final charge `0 ≤ minFinalScaled3Deg7`. -/
theorem ringWord3_deg7_nonneg (w : Fin 7 → Fin 3)
    (hadm : admissible3Deg7 (RingWord.ofFn w) = true) :
    0 ≤ minFinalScaled3Deg7 (RingWord.ofFn w) :=
  forall_ringWord_nonneg_of_checkAllRingWords admissible3Deg7 minFinalScaled3Deg7
    cert_checkAll_ringWord3_deg7 w hadm

/-- Exact sharpness on `d = 5`: `(0, 0, 2, 2, 2)` passes and attains scaled final charge `0`. -/
theorem ringWord3_deg5_min_attained :
    ∃ w : RingWord 3 5, admissible3Deg5 w = true ∧ minFinalScaled3Deg5 w = 0 :=
  ⟨.cons 0 (.cons 0 (.cons 2 (.cons 2 (.cons 2 .nil)))), by decide +kernel⟩

/-- Exact sharpness on `d = 6`: `(0, 0, 2, 2, 2, 2)` passes and attains scaled final charge `0`. -/
theorem ringWord3_deg6_min_attained :
    ∃ w : RingWord 3 6, admissible3Deg6 w = true ∧ minFinalScaled3Deg6 w = 0 :=
  ⟨.cons 0 (.cons 0 (.cons 2 (.cons 2 (.cons 2 (.cons 2 .nil))))), by decide +kernel⟩

/-- Exact sharpness on `d = 7`: `(0, 2, 0, 2, 2, 2, 2)` passes and attains scaled final charge `0`. -/
theorem ringWord3_deg7_min_attained :
    ∃ w : RingWord 3 7, admissible3Deg7 w = true ∧ minFinalScaled3Deg7 w = 0 :=
  ⟨.cons 0 (.cons 2 (.cons 0 (.cons 2 (.cons 2 (.cons 2 (.cons 2 .nil)))))), by decide +kernel⟩

/-- Propositional bridge for `hasConsec5Flanks` on `RingWord.ofFn w`. -/
theorem hasConsec5Flanks_of_hyp {d : ℕ} (hd : 0 < d) (w : Fin d → Fin 3)
    (hflanks : ∀ k : Fin d, w k = 0 → w ⟨(k.1 + 1) % d, Nat.mod_lt _ hd⟩ = 0 →
      w ⟨(k.1 + d - 1) % d, Nat.mod_lt _ hd⟩ = 2 ∧ w ⟨(k.1 + 2) % d, Nat.mod_lt _ hd⟩ = 2) :
    hasConsec5Flanks hd (RingWord.ofFn w) = true := by
  unfold hasConsec5Flanks
  rw [allFin_eq_true_iff]
  intro k
  simp only [RingWord.get_ofFn, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    Bool.and_eq_true, beq_eq_false_iff_ne, beq_iff_eq]
  by_cases h0 : w k = 0
  · by_cases h1 : w ⟨(k.1 + 1) % d, Nat.mod_lt _ hd⟩ = 0
    · exact Or.inr (hflanks k h0 h1)
    · exact Or.inl (Or.inr h1)
  · exact Or.inl (Or.inl h0)

/-- Propositional bridge for `admissible3Deg5` from geometric flank & nonconsecutive hypotheses. -/
theorem admissible3Deg5_of_hyp (w : Fin 5 → Fin 3)
    (hflanks : ∀ k : Fin 5, w k = 0 → w ⟨(k.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ = 0 →
      w ⟨(k.1 + 4) % 5, Nat.mod_lt _ (by omega)⟩ = 2 ∧
      w ⟨(k.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩ = 2)
    (hpair : ∀ i j : Fin 5, isNonConsec 5 i.1 j.1 = true → w i = 0 → w j = 2) :
    admissible3Deg5 (RingWord.ofFn w) = true := by
  unfold admissible3Deg5 noNonConsecPair0Le1
  rw [Bool.and_eq_true]
  refine ⟨hasConsec5Flanks_of_hyp (by omega) w hflanks, ?_⟩
  rw [allFin_eq_true_iff]
  intro i
  rw [allFin_eq_true_iff]
  intro j
  simp only [RingWord.get_ofFn, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, bne_eq_false_iff_eq]
  by_cases hnc : isNonConsec 5 i.1 j.1 = true
  · by_cases hi : w i = 0
    · exact Or.inr (hpair i j hnc hi)
    · exact Or.inl (Or.inr hi)
  · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr hnc))

/-- Propositional bridge for `admissible3Deg6` from geometric flank & nonconsecutive hypotheses. -/
theorem admissible3Deg6_of_hyp (w : Fin 6 → Fin 3)
    (hflanks : ∀ k : Fin 6, w k = 0 → w ⟨(k.1 + 1) % 6, Nat.mod_lt _ (by omega)⟩ = 0 →
      w ⟨(k.1 + 5) % 6, Nat.mod_lt _ (by omega)⟩ = 2 ∧
      w ⟨(k.1 + 2) % 6, Nat.mod_lt _ (by omega)⟩ = 2)
    (hpair : ∀ i j : Fin 6, isNonConsec 6 i.1 j.1 = true → w i = 0 → w j = 2) :
    admissible3Deg6 (RingWord.ofFn w) = true := by
  unfold admissible3Deg6 noNonConsecPair0Le1
  rw [Bool.and_eq_true]
  refine ⟨hasConsec5Flanks_of_hyp (by omega) w hflanks, ?_⟩
  rw [allFin_eq_true_iff]
  intro i
  rw [allFin_eq_true_iff]
  intro j
  simp only [RingWord.get_ofFn, Bool.not_eq_true', Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, bne_eq_false_iff_eq]
  by_cases hnc : isNonConsec 6 i.1 j.1 = true
  · by_cases hi : w i = 0
    · exact Or.inr (hpair i j hnc hi)
    · exact Or.inl (Or.inr hi)
  · exact Or.inl (Or.inl (Bool.eq_false_iff.mpr hnc))

/-- Propositional bridge for `admissible3Deg7` from geometric flank & pairwise nonconsecutive
triple hypotheses. -/
theorem admissible3Deg7_of_hyp (w : Fin 7 → Fin 3)
    (hflanks : ∀ k : Fin 7, w k = 0 → w ⟨(k.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ = 0 →
      w ⟨(k.1 + 6) % 7, Nat.mod_lt _ (by omega)⟩ = 2 ∧
      w ⟨(k.1 + 2) % 7, Nat.mod_lt _ (by omega)⟩ = 2)
    (htriple : ∀ i j k : Fin 7,
      isNonConsec 7 i.1 j.1 = true → isNonConsec 7 i.1 k.1 = true → isNonConsec 7 j.1 k.1 = true →
      w i = 0 → w j = 0 → w k = 2) :
    admissible3Deg7 (RingWord.ofFn w) = true := by
  unfold admissible3Deg7 noNonConsecTriple7
  rw [Bool.and_eq_true]
  refine ⟨hasConsec5Flanks_of_hyp (by omega) w hflanks, ?_⟩
  rw [allFin_eq_true_iff]
  intro r
  let r2 : Fin 7 := ⟨(r.1 + 2) % 7, Nat.mod_lt _ (by omega)⟩
  let r4 : Fin 7 := ⟨(r.1 + 4) % 7, Nat.mod_lt _ (by omega)⟩
  have hnc_r : isNonConsec 7 r.1 r2.1 = true ∧ isNonConsec 7 r.1 r4.1 = true ∧
      isNonConsec 7 r2.1 r4.1 = true :=
    (fin7_nonconsec_triple_iff r r2 r4).mpr ⟨r, Or.inl ⟨rfl, rfl, rfl⟩⟩
  have hnc_sym : ∀ a b : Fin 7, isNonConsec 7 a.1 b.1 = true → isNonConsec 7 b.1 a.1 = true := by
    intro a b h
    unfold isNonConsec at h ⊢
    simp only [Bool.and_eq_true, bne_iff_ne] at h ⊢
    exact ⟨⟨h.1.1.symm, h.2⟩, h.1.2⟩
  simp only [RingWord.get_ofFn, Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    beq_eq_false_iff_ne, bne_eq_false_iff_eq]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_cases h1 : w r = 0
    · by_cases h2 : w r2 = 0
      · exact Or.inr (htriple r r2 r4 hnc_r.1 hnc_r.2.1 hnc_r.2.2 h1 h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  · by_cases h1 : w r = 0
    · by_cases h2 : w r4 = 0
      · exact Or.inr (htriple r r4 r2 hnc_r.2.1 hnc_r.1 (hnc_sym _ _ hnc_r.2.2) h1 h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  · by_cases h1 : w r2 = 0
    · by_cases h2 : w r4 = 0
      · exact Or.inr (htriple r2 r4 r hnc_r.2.2 (hnc_sym _ _ hnc_r.1) (hnc_sym _ _ hnc_r.2.1) h1 h2)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)

/-! ### Cyclic Slot-Shift Telescoping & High-Degree Donor Bound (`d ≥ 8`) -/

/-- The cyclic predecessor bijection `k ↦ (k + m - 1) % m` on `Fin m` (`m ≥ 1`). -/
def cyclicPrevEquiv {m : ℕ} (hm : 1 ≤ m) : Fin m ≃ Fin m where
  toFun k := ⟨(k.1 + m - 1) % m, Nat.mod_lt _ hm⟩
  invFun k := ⟨(k.1 + 1) % m, Nat.mod_lt _ hm⟩
  left_inv k := Fin.ext (by
    dsimp only
    by_cases hk0 : k.1 = 0
    · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m),
        Nat.sub_add_cancel hm, Nat.mod_self]
    · have h1 : (k.1 + m - 1) % m = k.1 - 1 := by
        have hsub : k.1 + m - 1 = (k.1 - 1) + m := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt k.2])
  right_inv k := Fin.ext (by
    dsimp only
    by_cases hklast : k.1 + 1 = m
    · rw [hklast, Nat.mod_self, Nat.zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : k.1 + 1 < m)]
      have hsub : k.1 + 1 + m - 1 = k.1 + m := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt k.2])

/-- **Pure Algebraic Cyclic Slot-Shift Telescoping Identity:**
For any `m ≥ 1`, any `s, c : Fin m → R` over an `[AddCommGroup R]`,
`∑ k : Fin m, s k = ∑ k : Fin m, (s k - c k + c ((k + m - 1) % m))`. -/
theorem cyclic_shift_telescope_eq {m : ℕ} (hm : 1 ≤ m) {R : Type*} [AddCommGroup R]
    (s c : Fin m → R) :
    ∑ k : Fin m, s k =
      ∑ k : Fin m, (s k - c k + c ⟨(k.1 + m - 1) % m, Nat.mod_lt _ hm⟩) := by
  have hshift : ∑ k : Fin m, c ⟨(k.1 + m - 1) % m, Nat.mod_lt _ hm⟩ = ∑ k : Fin m, c k :=
    Fintype.sum_equiv (cyclicPrevEquiv hm) _ _ (fun _ => rfl)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hshift]
  abel

/-- **Cyclic Slot-Shift Amortization Theorem (Integer Form):**
If `s k - c k + c ((k + m - 1) % m) ≤ cap` for all `k : Fin m` (`m ≥ 1`), then
`∑ k : Fin m, s k ≤ cap * m`. -/
theorem cyclic_shift_amortize_le {m : ℕ} (hm : 1 ≤ m)
    (s c : Fin m → ℤ) (cap : ℤ)
    (hpt : ∀ k : Fin m, s k - c k + c ⟨(k.1 + m - 1) % m, Nat.mod_lt _ hm⟩ ≤ cap) :
    ∑ k : Fin m, s k ≤ cap * (m : ℤ) := by
  rw [cyclic_shift_telescope_eq hm s c]
  calc
    ∑ k : Fin m, (s k - c k + c ⟨(k.1 + m - 1) % m, Nat.mod_lt _ hm⟩)
        ≤ ∑ _k : Fin m, cap := Finset.sum_le_sum fun k _ => hpt k
    _ = cap * (m : ℤ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **Cyclic Slot-Shift Amortization Theorem (Exact Rational Form):** -/
theorem cyclic_shift_amortize_le_rat {m : ℕ} (hm : 1 ≤ m)
    (s c : Fin m → ℚ) (cap : ℚ)
    (hpt : ∀ k : Fin m, s k - c k + c ⟨(k.1 + m - 1) % m, Nat.mod_lt _ hm⟩ ≤ cap) :
    ∑ k : Fin m, s k ≤ cap * (m : ℚ) := by
  rw [cyclic_shift_telescope_eq hm s c]
  calc
    ∑ k : Fin m, (s k - c k + c ⟨(k.1 + m - 1) % m, Nat.mod_lt _ hm⟩)
        ≤ ∑ _k : Fin m, cap := Finset.sum_le_sum fun k _ => hpt k
    _ = cap * (m : ℚ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

/-- **Universal Per-Slot Outgoing Bound (`≤ 6 * m`) via Cyclic Slot-Shift Amortization:**
Whenever every bonus recipient (`+6` extra, total `12`) lies in bucket `0` and forces its cyclic
successor to lie in bucket `2` (outgoing `0`), setting `c k = 6` on bonus slots amortizes every
slot to `≤ 6` and bounds total outgoing transfer by `6 * m`. -/
theorem highDeg_donor_amortize_le {m : ℕ} (hm : 1 ≤ m)
    (b : Fin m → Fin 3) (isBonus : Fin m → Bool) (s : Fin m → ℤ)
    (hbon_b : ∀ k : Fin m, isBonus k = true → b k = 0)
    (hbon_next : ∀ k : Fin m, isBonus k = true →
      b ⟨(k.1 + 1) % m, Nat.mod_lt _ hm⟩ = 2)
    (hs_le : ∀ k : Fin m,
      s k ≤ if b k = 0 then (if isBonus k then 12 else 6)
            else if b k = 1 then 3 else 0) :
    ∑ k : Fin m, s k ≤ 6 * (m : ℤ) := by
  let c : Fin m → ℤ := fun k => if isBonus k then 6 else 0
  refine cyclic_shift_amortize_le hm s c 6 fun k => ?_
  let prevK : Fin m := ⟨(k.1 + m - 1) % m, Nat.mod_lt _ hm⟩
  have hnext_prev : (⟨(prevK.1 + 1) % m, Nat.mod_lt _ hm⟩ : Fin m) = k :=
    (cyclicPrevEquiv hm).left_inv k
  have hsk := hs_le k
  by_cases hp : isBonus prevK = true
  · have hbk2 : b k = 2 := by
      have h := hbon_next prevK hp
      rwa [hnext_prev] at h
    have hnb : isBonus k = false := by
      cases hbk : isBonus k
      · rfl
      · exfalso
        have h0 := hbon_b k hbk
        rw [hbk2] at h0
        exact absurd h0 (by decide)
    have hsk0 : s k ≤ 0 := by
      simpa [hbk2] using hsk
    have hc_prev : c ⟨(k.1 + m - 1) % m, Nat.mod_lt _ hm⟩ = 6 := by
      change (if isBonus prevK then (6 : ℤ) else 0) = 6
      rw [hp]; rfl
    have hc_cur : c k = 0 := by
      change (if isBonus k then (6 : ℤ) else 0) = 0
      rw [hnb]; rfl
    rw [hc_prev, hc_cur]
    omega
  · have hpF : isBonus prevK = false := Bool.eq_false_iff.mpr hp
    have hc_prev : c ⟨(k.1 + m - 1) % m, Nat.mod_lt _ hm⟩ = 0 := by
      change (if isBonus prevK then (6 : ℤ) else 0) = 0
      rw [hpF]; rfl
    rw [hc_prev]
    dsimp only [c]
    cases hbk : isBonus k
    · rw [hbk] at hsk
      simp only [Bool.false_eq_true, ↓reduceIte] at hsk ⊢
      split_ifs at hsk <;> omega
    · have h0 := hbon_b k hbk
      rw [hbk] at hsk
      simp only [h0, ↓reduceIte] at hsk ⊢
      omega

/-- **All-`d ≥ 8` High-Degree Donor Bound (`24 * (d - 6) ≥ 6 * d`) with Zero Enumeration:** -/
theorem highDeg_donor_finalCharge_nonneg {m : ℕ} (hm : 8 ≤ m)
    (b : Fin m → Fin 3) (isBonus : Fin m → Bool) (s : Fin m → ℤ)
    (hbon_b : ∀ k : Fin m, isBonus k = true → b k = 0)
    (hbon_next : ∀ k : Fin m, isBonus k = true →
      b ⟨(k.1 + 1) % m, Nat.mod_lt _ (by omega)⟩ = 2)
    (hs_le : ∀ k : Fin m,
      s k ≤ if b k = 0 then (if isBonus k then 12 else 6)
            else if b k = 1 then 3 else 0) :
    0 ≤ 24 * ((m : ℤ) - 6) - ∑ k : Fin m, s k := by
  have hout := highDeg_donor_amortize_le (by omega) b isBonus s hbon_b hbon_next hs_le
  omega

end RingWordAutomaton

/-! ## Section 3 (Layer 3): Homomorphism-Hereditary Planar `CombMap` Surgery & Vacated-Disk API -/

section PlanarReducibility

/-- Simple-graph homomorphism (`RelHom G.Adj H.Adj`), definitionally equal to `SimpleGraph.Hom`. -/
abbrev GraphHom {U W : Type*} (G : SimpleGraph U) (H : SimpleGraph W) := RelHom G.Adj H.Adj

/-- Simple-graph isomorphism (`RelIso G.Adj H.Adj`), definitionally equal to `SimpleGraph.Iso`. -/
abbrev GraphIso {U W : Type*} (G : SimpleGraph U) (H : SimpleGraph W) := RelIso G.Adj H.Adj

/-- Induced simple graph on a vertex subset `s : Set V`. -/
def inducedSubgraph {V : Type*} (G : SimpleGraph V) (s : Set V) : SimpleGraph s where
  Adj u v := G.Adj u.1 v.1
  symm := ⟨fun _ _ h => G.symm.symm _ _ h⟩
  loopless := ⟨fun _ h => G.loopless.irrefl _ h⟩

/-- **Homomorphism-Hereditary Graph Predicate:**
A graph property `P` is homomorphism-hereditary if `P H` pulls back to `P G` along every graph
homomorphism `GraphHom G H` (`RelHom G.Adj H.Adj`). Examples include proper `k`-colorability,
`b`-fold `a`-colorability, circular colorability, and any `H₀`-homomorphism target. -/
class IsHomHereditary.{u} (P : ∀ {V : Type u}, SimpleGraph V → Prop) : Prop where
  of_hom : ∀ {U W : Type u} {G : SimpleGraph U} {H : SimpleGraph W},
    GraphHom G H → P H → P G

/-- Transfer a homomorphism-hereditary property across a graph isomorphism in both directions. -/
theorem IsHomHereditary.of_iso.{u} {P : ∀ {V : Type u}, SimpleGraph V → Prop} [IsHomHereditary P]
    {U W : Type u} {G : SimpleGraph U} {H : SimpleGraph W} (e : GraphIso G H) :
    P G ↔ P H :=
  ⟨IsHomHereditary.of_hom ⟨e.symm, fun h => e.symm.map_rel_iff.mpr h⟩,
   IsHomHereditary.of_hom ⟨e, fun h => e.map_rel_iff.mpr h⟩⟩

/-- Every target-graph homomorphism property `G ↦ Nonempty (GraphHom G H₀)` is
homomorphism-hereditary. -/
instance isHomHereditary_nonempty_hom.{u} {W₀ : Type u} (H₀ : SimpleGraph W₀) :
    IsHomHereditary (fun {V : Type u} (G : SimpleGraph V) => Nonempty (GraphHom G H₀)) where
  of_hom f h := h.map fun g => g.comp f

/-- Induced subgraphs inherit every homomorphism-hereditary property. -/
theorem IsHomHereditary.of_induce.{u} {P : ∀ {V : Type u}, SimpleGraph V → Prop} [IsHomHereditary P]
    {V : Type u} {G : SimpleGraph V} (s : Set V) (hG : P G) :
    P (inducedSubgraph G s) :=
  IsHomHereditary.of_hom ⟨Subtype.val, fun h => h⟩ hG

/-! ### Permutation-Orbit Enumeration, Map Transport & Mirror Reflection (`revMap`) -/

/-- Exact cyclic-orbit power enumeration: for any permutation `π` on a finite type `α` and element
`a : α`, `k ↦ (π ^ k.1) a` is a bijection from `Fin (orbitSize π (orbitOf π a))` onto the orbit
of `a`, with `(π ^ m) a = a`. -/
theorem orbit_pow_bijection {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) (a : α) :
    let m := orbitSize π (orbitOf π a)
    Function.Injective (fun k : Fin m => (π ^ k.1) a) ∧
    (π ^ m) a = a ∧
    (∀ x : α, orbitOf π x = orbitOf π a ↔ ∃ k : Fin m, (π ^ k.1) a = x) := by
  intro m
  have hex_pos : ∃ p : ℕ, 0 < p ∧ (π ^ p) a = a := by
    obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (π ^ k) a)
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · refine ⟨j - i, by omega, (π ^ i).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      exact heq.symm
    · refine ⟨i - j, by omega, (π ^ j).injective ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
      exact heq
  let p := Nat.find hex_pos
  have hp_pos : 0 < p := (Nat.find_spec hex_pos).1
  have hp_fix : (π ^ p) a = a := (Nat.find_spec hex_pos).2
  have hp_inj : Function.Injective (fun k : Fin p => (π ^ k.1) a) := by
    intro i j hij
    by_contra hne
    have hval : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · have hfix : (π ^ (j.1 - i.1)) a = a := (π ^ i.1).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
        exact hij.symm)
      exact Nat.find_min hex_pos (by omega : j.1 - i.1 < p) ⟨by omega, hfix⟩
    · have hfix : (π ^ (i.1 - j.1)) a = a := (π ^ j.1).injective (by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
        exact hij)
      exact Nat.find_min hex_pos (by omega : i.1 - j.1 < p) ⟨by omega, hfix⟩
  have hpow_mod : ∀ n : ℕ, (π ^ n) a = (π ^ (n % p)) a := by
    intro n
    have hq : ∀ q : ℕ, (π ^ (p * q)) a = a := fun q => by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hp_fix, ih]
    conv_lhs => rw [← Nat.div_add_mod n p, add_comm]
    rw [pow_add, Equiv.Perm.mul_apply, hq (n / p)]
  have hmem_iff : ∀ x : α, orbitOf π x = orbitOf π a ↔ ∃ k : Fin p, (π ^ k.1) a = x := by
    intro x
    rw [orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
    constructor
    · rintro ⟨n, hn⟩
      have h1 : (π ^ (p - n % p)) ((π ^ n) x) = (π ^ (p - n % p)) a := congrArg _ hn
      have h2 : (π ^ (p - n % p)) ((π ^ n) x) = x := by
        rw [← Equiv.Perm.mul_apply, ← pow_add]
        have hmul : ∃ q, p - n % p + n = p * q := ⟨n / p + 1, by
          have hdm := Nat.div_add_mod n p
          have hml := Nat.mod_lt n hp_pos
          rw [Nat.mul_succ]
          omega⟩
        rcases hmul with ⟨q, hq⟩
        rw [hq]
        have hinv : ∀ k : ℕ, (π ^ k) a = a → (π ^ k) x = x := fun k hk => by
          have hcomm := congrArg (π ^ k) hn.symm
          rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm k n, pow_add, Equiv.Perm.mul_apply] at hcomm
          exact (π ^ n).injective (by rw [← hcomm, hk, hn])
        have hqp : ∀ q : ℕ, (π ^ (p * q)) a = a := fun q => by
          induction q with
          | zero => simp
          | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hp_fix, ih]
        exact hinv (p * q) (hqp q)
      refine ⟨⟨(p - n % p) % p, Nat.mod_lt _ hp_pos⟩, ?_⟩
      rw [← hpow_mod, ← h1, h2]
    · rintro ⟨k, rfl⟩
      refine ⟨p - k.1, ?_⟩
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (le_of_lt k.2), hp_fix]
  have hm_eq : m = p := by
    have hset : Finset.univ.filter (fun x : α => orbitOf π x = orbitOf π a) =
        Finset.univ.image (fun k : Fin p => (π ^ k.1) a) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, hmem_iff]
    dsimp only [m, orbitSize]
    rw [hset, Finset.card_image_of_injective _ hp_inj, Finset.card_univ, Fintype.card_fin]
  rw [hm_eq]
  exact ⟨hp_inj, hp_fix, hmem_iff⟩

/-- Transport a combinatorial map `M : CombMap D₁` along any dart bijection `e : D₁ ≃ D₂`. -/
def combMapTransport {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂] (M : CombMap D₁) (e : D₁ ≃ D₂) : CombMap D₂ where
  α := e.symm.trans (M.α.trans e)
  σ := e.symm.trans (M.σ.trans e)
  α_invol x := by simp [M.α_invol]
  α_ne x h := M.α_ne (e.symm x) (e.injective (by simpa using h))

/-- Transporting a `CombMap` along `e : D₁ ≃ D₂` preserves `V, E, F, C`, planarity, simplicity,
and induces a graph isomorphism `GraphIso M.toSimpleGraph (combMapTransport M e).toSimpleGraph`. -/
theorem combMapTransport_props {D₁ D₂ : Type*} [Fintype D₁] [DecidableEq D₁]
    [Fintype D₂] [DecidableEq D₂] (M : CombMap D₁) (e : D₁ ≃ D₂) :
    let M' := combMapTransport M e
    M'.numVertices = M.numVertices ∧
    M'.numEdges = M.numEdges ∧
    M'.numFaces = M.numFaces ∧
    M'.numComps = M.numComps ∧
    (M'.IsPlanarMap ↔ M.IsPlanarMap) ∧
    (M'.IsSimpleMap ↔ M.IsSimpleMap) ∧
    Nonempty (GraphIso M.toSimpleGraph M'.toSimpleGraph) := by
  intro M'
  have hφ_eq : M'.φ = e.symm.trans (M.φ.trans e) := by
    ext x
    have hinv : M'.σ⁻¹ = e.symm.trans (M.σ⁻¹.trans e) :=
      (eq_inv_of_mul_eq_one_right (by ext z; simp [M', combMapTransport])).symm
    change M'.σ⁻¹ (M'.α x) = e (M.σ⁻¹ (M.α (e.symm x)))
    rw [hinv]
    simp [M', combMapTransport]
  have hV : M'.numVertices = M.numVertices := numOrbits_conj_equiv e M.σ
  have hE : M'.numEdges = M.numEdges := numOrbits_conj_equiv e M.α
  have hF : M'.numFaces = M.numFaces := by
    unfold CombMap.numFaces
    rw [hφ_eq]
    exact numOrbits_conj_equiv e M.φ
  have hsc : ∀ x y : D₁, M'.σ.SameCycle (e x) (e y) ↔ M.σ.SameCycle x y := fun x y => by
    simp only [sameCycle_iff_exists_nat_pow]
    have hpow : ∀ n : ℕ, (M'.σ ^ n) (e x) = e ((M.σ ^ n) x) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
        simp [M', combMapTransport]
    constructor <;> rintro ⟨n, hn⟩
    · exact ⟨n, e.injective ((hpow n).symm.trans hn)⟩
    · exact ⟨n, (hpow n).trans (congrArg e hn)⟩
  have hvert : ∀ x y : D₁, M'.vertOf (e x) = M'.vertOf (e y) ↔ M.vertOf x = M.vertOf y := fun x y => by
    simp only [CombMap.vertOf, orbitOf_eq_iff]
    exact hsc x y
  have hC : M'.numComps = M.numComps := Fintype.card_congr
    { toFun := Quotient.lift (fun x => M.compOf (e.symm x)) fun x y h => M.compOf_eq_iff.mpr (by
        induction h with
        | rel u v huv =>
          rcases huv with rfl | rfl
          · simpa [M', combMapTransport] using M.compRel_σ (e.symm u)
          · simpa [M', combMapTransport] using M.compRel_α (e.symm u)
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
      invFun := Quotient.lift (fun x => M'.compOf (e x)) fun x y h => M'.compOf_eq_iff.mpr (by
        induction h with
        | rel u v huv =>
          rcases huv with rfl | rfl
          · simpa [M', combMapTransport] using M'.compRel_σ (e u)
          · simpa [M', combMapTransport] using M'.compRel_α (e u)
        | refl _ => exact Relation.EqvGen.refl _
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2)
      left_inv := fun c => by
        obtain ⟨x, rfl⟩ := M'.compOf_surjective c
        change M'.compOf (e (e.symm x)) = M'.compOf x
        simp
      right_inv := fun c => by
        obtain ⟨x, rfl⟩ := M.compOf_surjective c
        change M.compOf (e.symm (e x)) = M.compOf x
        simp }
  have hP_iff : M'.IsPlanarMap ↔ M.IsPlanarMap := by
    unfold CombMap.IsPlanarMap CombMap.eulerChar
    rw [hV, hE, hF, hC]
  have hS_iff : M'.IsSimpleMap ↔ M.IsSimpleMap := by
    constructor
    · rintro ⟨hnl, hnp⟩
      refine ⟨fun d h => hnl (e d) (by simpa [M', combMapTransport] using (hvert d (M.α d)).mpr h),
        fun d₁ d₂ h1 h2 => ?_⟩
      exact e.injective (hnp (e d₁) (e d₂) ((hvert d₁ d₂).mpr h1)
        (by simpa [M', combMapTransport] using (hvert (M.α d₁) (M.α d₂)).mpr h2))
    · rintro ⟨hnl, hnp⟩
      refine ⟨fun x h => hnl (e.symm x)
        ((hvert (e.symm x) (M.α (e.symm x))).mp (by simpa [M', combMapTransport] using h)),
        fun x y h1 h2 => ?_⟩
      have heq := hnp (e.symm x) (e.symm y)
        ((hvert (e.symm x) (e.symm y)).mp (by simpa using h1))
        ((hvert (M.α (e.symm x)) (M.α (e.symm y))).mp (by simpa [M', combMapTransport] using h2))
      exact e.symm.injective heq
  let ι : M.Vertex ≃ M'.Vertex :=
    { toFun := Quotient.lift (fun x => M'.vertOf (e x)) fun x y h => (hvert x y).mpr (orbitOf_eq_iff.mpr h)
      invFun := Quotient.lift (fun x => M.vertOf (e.symm x)) fun x y h =>
        (hvert (e.symm x) (e.symm y)).mp (by
          have h' : M'.vertOf x = M'.vertOf y := orbitOf_eq_iff.mpr h
          simpa using h')
      left_inv := fun v => by
        obtain ⟨x, rfl⟩ := orbitOf_surjective M.σ v
        change M.vertOf (e.symm (e x)) = M.vertOf x
        simp
      right_inv := fun v => by
        obtain ⟨x, rfl⟩ := orbitOf_surjective M'.σ v
        change M'.vertOf (e (e.symm x)) = M'.vertOf x
        simp }
  have hadj_iff : ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v ↔ M'.toSimpleGraph.Adj (ι u) (ι v) := by
    intro u v
    constructor
    · rintro ⟨hne, d, rfl, rfl⟩
      refine ⟨fun h => hne (ι.injective h), e d, rfl, ?_⟩
      have hαd : M'.α (e d) = e (M.α d) := by simp [M', combMapTransport]
      rw [hαd]; rfl
    · rintro ⟨hne, x, h1, h2⟩
      refine ⟨fun h => hne (congrArg ι h), e.symm x, ?_, ?_⟩
      · exact ι.injective (by change M'.vertOf (e (e.symm x)) = ι u; simpa using h1)
      · exact ι.injective (by change M'.vertOf (e (M.α (e.symm x))) = ι v; simpa [M', combMapTransport] using h2)
  exact ⟨hV, hE, hF, hC, hP_iff, hS_iff, ⟨⟨ι, fun {u v} => (hadj_iff u v).symm⟩⟩⟩

/-- **Orientation-Reversing Mirror Map (`revMap M`):**
Replaces the vertex rotation `M.σ` by `M.σ⁻¹` while keeping `M.α`, reversing cyclic rings around
every vertex while preserving planarity, simplicity, invariants, and underlying simple graph. -/
def revMap {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) : CombMap D where
  α := M.α
  σ := M.σ⁻¹
  α_invol := M.α_invol
  α_ne := M.α_ne

/-- `revMap` is an involution on combinatorial maps. -/
theorem revMap_invol {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) :
    revMap (revMap M) = M := by
  cases M
  simp [revMap]

private lemma perm_apply_inv_local {α : Type*} (f : Equiv.Perm α) (x : α) : f (f⁻¹ x) = x :=
  f.apply_symm_apply x

private lemma perm_inv_apply_local {α : Type*} (f : Equiv.Perm α) (x : α) : f⁻¹ (f x) = x :=
  f.symm_apply_apply x

/-- Complete invariant package for the mirror reflection `revMap M`:
preserves `V, E, F, C`, `IsPlanarMap`, `IsSimpleMap`, vertex orbits, vertex degrees, and produces
an explicit graph isomorphism `GraphIso M.toSimpleGraph (revMap M).toSimpleGraph`. -/
theorem revMap_props {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) :
    let Mr := revMap M
    Mr.numVertices = M.numVertices ∧
    Mr.numEdges = M.numEdges ∧
    Mr.numFaces = M.numFaces ∧
    Mr.numComps = M.numComps ∧
    (Mr.IsPlanarMap ↔ M.IsPlanarMap) ∧
    (Mr.IsSimpleMap ↔ M.IsSimpleMap) ∧
    (∀ x y : D, Mr.vertOf x = Mr.vertOf y ↔ M.vertOf x = M.vertOf y) ∧
    (∀ d : D, Mr.vertexDeg (Mr.vertOf d) = M.vertexDeg (M.vertOf d)) ∧
    Nonempty (GraphIso M.toSimpleGraph Mr.toSimpleGraph) := by
  intro Mr
  have hsc : ∀ x y : D, Mr.σ.SameCycle x y ↔ M.σ.SameCycle x y := fun x y => by
    change M.σ⁻¹.SameCycle x y ↔ M.σ.SameCycle x y
    constructor <;> rintro ⟨n, hn⟩
    · refine ⟨-n, ?_⟩; rwa [zpow_neg, ← inv_zpow]
    · refine ⟨-n, ?_⟩; rwa [zpow_neg, ← inv_zpow, inv_inv]
  have hvert : ∀ x y : D, Mr.vertOf x = Mr.vertOf y ↔ M.vertOf x = M.vertOf y := fun x y => by
    simp only [CombMap.vertOf, orbitOf_eq_iff]
    exact hsc x y
  have hV : Mr.numVertices = M.numVertices := numOrbits_inv M.σ
  have hE : Mr.numEdges = M.numEdges := rfl
  have hφ_conj : Mr.φ = M.α * M.φ⁻¹ * M.α⁻¹ := by
    ext x
    have hαinv : M.α⁻¹ = M.α := M.α_inv
    have hφinv : M.φ⁻¹ = M.α * M.σ :=
      (eq_inv_of_mul_eq_one_right (by ext z; change M.σ⁻¹ (M.α (M.α (M.σ z))) = z; simp [M.α_invol])).symm
    rw [hαinv, hφinv]
    change M.σ (M.α x) = M.α (M.α (M.σ (M.α x)))
    simp [M.α_invol]
  have hF : Mr.numFaces = M.numFaces := by
    unfold CombMap.numFaces
    rw [hφ_conj, numOrbits_conj, numOrbits_inv]
  have hcomp_iff : ∀ x y : D, Mr.compRel x y ↔ M.compRel x y := fun x y => by
    constructor
    · intro h
      induction h with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · have hstep : M.compRel (M.σ⁻¹ u) u := by
            have h := M.compRel_σ (M.σ⁻¹ u)
            rwa [perm_apply_inv_local] at h
          exact Relation.EqvGen.symm _ _ hstep
        · exact M.compRel_α u
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    · intro h
      induction h with
      | rel u v huv =>
        rcases huv with rfl | rfl
        · have hstep : Mr.compRel (M.σ u) u := by
            have h := Mr.compRel_σ (M.σ u)
            change Mr.compRel (M.σ u) (M.σ⁻¹ (M.σ u)) at h
            rwa [perm_inv_apply_local] at h
          exact Relation.EqvGen.symm _ _ hstep
        · exact Mr.compRel_α u
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hC : Mr.numComps = M.numComps := Fintype.card_congr
    { toFun := Quotient.lift (fun x => M.compOf x) fun x y h => M.compOf_eq_iff.mpr ((hcomp_iff x y).mp h)
      invFun := Quotient.lift (fun x => Mr.compOf x) fun x y h => Mr.compOf_eq_iff.mpr ((hcomp_iff x y).mpr h)
      left_inv := fun c => by obtain ⟨x, rfl⟩ := Mr.compOf_surjective c; rfl
      right_inv := fun c => by obtain ⟨x, rfl⟩ := M.compOf_surjective c; rfl }
  have hP_iff : Mr.IsPlanarMap ↔ M.IsPlanarMap := by
    unfold CombMap.IsPlanarMap CombMap.eulerChar
    rw [hV, hE, hF, hC]
  have hS_iff : Mr.IsSimpleMap ↔ M.IsSimpleMap := by
    constructor
    · rintro ⟨hnl, hnp⟩
      exact ⟨fun d h => hnl d ((hvert d (M.α d)).mpr h),
        fun d₁ d₂ h1 h2 => hnp d₁ d₂ ((hvert d₁ d₂).mpr h1) ((hvert (M.α d₁) (M.α d₂)).mpr h2)⟩
    · rintro ⟨hnl, hnp⟩
      exact ⟨fun d h => hnl d ((hvert d (M.α d)).mp h),
        fun d₁ d₂ h1 h2 => hnp d₁ d₂ ((hvert d₁ d₂).mp h1) ((hvert (M.α d₁) (M.α d₂)).mp h2)⟩
  have hdeg : ∀ d : D, Mr.vertexDeg (Mr.vertOf d) = M.vertexDeg (M.vertOf d) := fun d => by
    unfold CombMap.vertexDeg orbitSize
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hvert x d
  let ι : M.Vertex ≃ Mr.Vertex :=
    { toFun := Quotient.lift (fun x => Mr.vertOf x) fun x y h => (hvert x y).mpr (orbitOf_eq_iff.mpr h)
      invFun := Quotient.lift (fun x => M.vertOf x) fun x y h => (hvert x y).mp (orbitOf_eq_iff.mpr h)
      left_inv := fun v => by obtain ⟨x, rfl⟩ := orbitOf_surjective M.σ v; rfl
      right_inv := fun v => by obtain ⟨x, rfl⟩ := orbitOf_surjective Mr.σ v; rfl }
  have hadj_iff : ∀ u v : M.Vertex, M.toSimpleGraph.Adj u v ↔ Mr.toSimpleGraph.Adj (ι u) (ι v) := by
    intro u v
    constructor
    · rintro ⟨hne, d, h1, h2⟩
      exact ⟨fun h => hne (ι.injective h), d, by rw [← h1]; rfl, by rw [← h2]; rfl⟩
    · rintro ⟨hne, d, h1, h2⟩
      exact ⟨fun h => hne (congrArg ι h), d, ι.injective h1, ι.injective h2⟩
  exact ⟨hV, hE, hF, hC, hP_iff, hS_iff, hvert, hdeg, ⟨⟨ι, fun {u v} => (hadj_iff u v).symm⟩⟩⟩

/-- Planarity equivalence for the mirror map `revMap M`. -/
theorem revMap_isPlanar_iff {D : Type*} [Fintype D] [DecidableEq D] (M : CombMap D) :
    (revMap M).IsPlanarMap ↔ M.IsPlanarMap :=
  (revMap_props M).2.2.2.2.1

/-- Any homomorphism-hereditary graph property is preserved under mirror reflection `revMap M`. -/
theorem revMap_homHereditary_iff.{u} {D : Type u} [Fintype D] [DecidableEq D]
    (P : ∀ {V : Type u}, SimpleGraph V → Prop) [IsHomHereditary P] (M : CombMap D) :
    P (revMap M).toSimpleGraph ↔ P M.toSimpleGraph := by
  obtain ⟨iso⟩ := (revMap_props M).2.2.2.2.2.2.2.2
  exact (IsHomHereditary.of_iso iso).symm

/-- Reversing cyclic vertex rings: rotating `k ≤ deg(v)` steps in `revMap M` equals rotating
`deg(v) - k` steps in `M`. -/
theorem revMap_sigma_pow_eq {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) (k : ℕ) (hk : k ≤ M.vertexDeg (M.vertOf d₀)) :
    ((revMap M).σ ^ k) d₀ = (M.σ ^ (M.vertexDeg (M.vertOf d₀) - k)) d₀ := by
  have horb := orbit_pow_bijection M.σ d₀
  have hfix : (M.σ ^ M.vertexDeg (M.vertOf d₀)) d₀ = d₀ := horb.2.1
  apply (M.σ ^ k).injective
  have hL_all : ∀ j : ℕ, (M.σ ^ j) ((M.σ⁻¹ ^ j) d₀) = d₀ := fun j => by
    induction j with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        perm_apply_inv_local, ih]
  have hL : (M.σ ^ k) (((revMap M).σ ^ k) d₀) = d₀ := hL_all k
  have hR : (M.σ ^ k) ((M.σ ^ (M.vertexDeg (M.vertOf d₀) - k)) d₀) = d₀ := by
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hk, hfix]
  exact hL.trans hR.symm

/-! ### Planar Map Simplification (`simplify_planar_map`) -/

private lemma simplify_planar_map_aux :
    ∀ (m : ℕ) {D : Type} [Fintype D] [DecidableEq D] (M : CombMap D),
      Fintype.card D = m → M.IsPlanarMap →
      ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap D')
        (ι : M'.Vertex → M.Vertex),
        M'.IsPlanarMap ∧ M'.IsSimpleMap ∧ M'.numVertices ≤ M.numVertices ∧
        Function.Injective ι ∧
        (∀ u' v' : M'.Vertex, M'.toSimpleGraph.Adj u' v' ↔ M.toSimpleGraph.Adj (ι u') (ι v')) ∧
        (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v →
          ∃ u' v' : M'.Vertex, ι u' = u ∧ ι v' = v) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro D _ _ M hm hP
    by_cases hS : M.IsSimpleMap
    · exact ⟨D, inferInstance, inferInstance, M, id, hP, hS, le_rfl, Function.injective_id,
        fun _ _ => Iff.rfl, fun u v _ => ⟨u, v, rfl, rfl⟩⟩
    · have hdel_vle : ∀ d₀ : D, (M.deleteEdge d₀).numVertices ≤ M.numVertices := fun d₀ => by
        have hdrop := numOrbits_spliceOutPair M.σ (M.α_ne d₀).symm
        change (M.numVertices : ℤ) - ((M.deleteEdge d₀).numVertices : ℤ) = _ at hdrop
        split_ifs at hdrop <;> omega
      have hdel_step : ∀ d₀ : D,
          (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v →
            ∃ x : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀}, M.vertOf x.1 = u ∧ M.vertOf (M.α x.1) = v) →
          ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap D')
            (ι : M'.Vertex → M.Vertex),
            M'.IsPlanarMap ∧ M'.IsSimpleMap ∧ M'.numVertices ≤ M.numVertices ∧
            Function.Injective ι ∧
            (∀ u' v' : M'.Vertex, M'.toSimpleGraph.Adj u' v' ↔ M.toSimpleGraph.Adj (ι u') (ι v')) ∧
            (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v →
              ∃ u' v' : M'.Vertex, ι u' = u ∧ ι v' = v) := by
        intro d₀ hkeep
        have hcard_lt : Fintype.card {d : D // d ≠ d₀ ∧ d ≠ M.α d₀} < m := by
          have := M.deleteEdge_card d₀
          omega
        obtain ⟨D', hF', hDec', M', ι', hP', hS', hV', hι'_inj, hι'_adj, hι'_cov⟩ :=
          ih _ hcard_lt (M.deleteEdge d₀) rfl (M.isPlanarMap_deleteEdge hP d₀)
        let j : (M.deleteEdge d₀).Vertex → M.Vertex :=
          Quotient.lift (fun x => M.vertOf x.1) fun x y h =>
            (M.deleteEdge_vertOf_eq_iff d₀ x y).mp (orbitOf_eq_iff.mpr h)
        have hj_inj : Function.Injective j := fun v₁ v₂ h => by
          obtain ⟨x₁, rfl⟩ := orbitOf_surjective (M.deleteEdge d₀).σ v₁
          obtain ⟨x₂, rfl⟩ := orbitOf_surjective (M.deleteEdge d₀).σ v₂
          exact (M.deleteEdge_vertOf_eq_iff d₀ x₁ x₂).mpr h
        have hj_adj : ∀ a b : (M.deleteEdge d₀).Vertex,
            (M.deleteEdge d₀).toSimpleGraph.Adj a b ↔ M.toSimpleGraph.Adj (j a) (j b) := by
          intro a b
          constructor
          · rintro ⟨hne, x, rfl, rfl⟩
            exact ⟨fun h => hne (hj_inj h), x.1, rfl, rfl⟩
          · intro hadj
            obtain ⟨x, hxa, hxb⟩ := hkeep (j a) (j b) hadj
            have h1 : (M.deleteEdge d₀).vertOf x = a := hj_inj hxa
            have h2 : (M.deleteEdge d₀).vertOf ((M.deleteEdge d₀).α x) = b := hj_inj hxb
            exact ⟨fun h => hadj.1 (congrArg j h), x, h1, h2⟩
        have hj_mk : ∀ z : {d : D // d ≠ d₀ ∧ d ≠ M.α d₀},
            j ((M.deleteEdge d₀).vertOf z) = M.vertOf z.1 := fun _ => rfl
        refine ⟨D', hF', hDec', M', j ∘ ι', hP', hS', hV'.trans (hdel_vle d₀),
          hj_inj.comp hι'_inj, fun u' v' => (hι'_adj u' v').trans (hj_adj _ _),
          fun u v hadj => ?_⟩
        obtain ⟨x, hxu, hxv⟩ := hkeep u v hadj
        have hdel_adj : (M.deleteEdge d₀).toSimpleGraph.Adj
            ((M.deleteEdge d₀).vertOf x) ((M.deleteEdge d₀).vertOf ((M.deleteEdge d₀).α x)) := by
          rw [hj_adj, hj_mk, hj_mk]
          change M.toSimpleGraph.Adj (M.vertOf x.1) (M.vertOf (M.α x.1))
          rw [hxu, hxv]
          exact hadj
        obtain ⟨u', v', hu', hv'⟩ := hι'_cov _ _ hdel_adj
        exact ⟨u', v',
          by rw [Function.comp_apply, hu', hj_mk, hxu],
          by rw [Function.comp_apply, hv', hj_mk]; exact hxv⟩
      by_cases hloop : ∃ d₀ : D, M.vertOf d₀ = M.vertOf (M.α d₀)
      · obtain ⟨d₀, hloop0⟩ := hloop
        refine hdel_step d₀ fun u v ⟨hne, d, hdu, hdv⟩ => ?_
        have hd0 : d ≠ d₀ := fun h => hne (by subst h; exact hdu.symm.trans (hloop0.trans hdv))
        have hd1 : d ≠ M.α d₀ := fun h =>
          hne (by subst h; rw [M.α_invol] at hdv; exact hdu.symm.trans (hloop0.symm.trans hdv))
        exact ⟨⟨d, hd0, hd1⟩, hdu, hdv⟩
      · push Not at hloop
        have hpar : ∃ d₁ d₂ : D, d₁ ≠ d₂ ∧ M.vertOf d₁ = M.vertOf d₂ ∧
            M.vertOf (M.α d₁) = M.vertOf (M.α d₂) := by
          by_contra hnone
          push Not at hnone
          exact hS ⟨hloop, fun d₁ d₂ h1 h2 => by by_contra hne; exact hnone d₁ d₂ hne h1 h2⟩
        obtain ⟨d₁, d₂, hne12, h1, h2⟩ := hpar
        refine hdel_step d₁ fun u v ⟨_, d, hdu, hdv⟩ => ?_
        have hd2_ne_α1 : d₂ ≠ M.α d₁ := fun h => hloop d₁ (h1.trans (by rw [h]))
        by_cases hdd1 : d = d₁
        · subst hdd1
          exact ⟨⟨d₂, hne12.symm, hd2_ne_α1⟩, h1.symm.trans hdu, h2.symm.trans hdv⟩
        · by_cases hdd1' : d = M.α d₁
          · subst hdd1'
            have hα2_ne_1 : M.α d₂ ≠ d₁ := fun h => hloop d₂ (by rw [h]; exact h1.symm)
            have hα2_ne_α1 : M.α d₂ ≠ M.α d₁ := fun h => hne12 (M.α.injective h).symm
            exact ⟨⟨M.α d₂, hα2_ne_1, hα2_ne_α1⟩, h2.symm.trans hdu,
              by rw [M.α_invol] at hdv ⊢; exact h1.symm.trans hdv⟩
          · exact ⟨⟨d, hdd1, hdd1'⟩, hdu, hdv⟩

/-- **Planar Map Simplification (`simplify_planar_map`):**
Deleting all loops and parallel edges from any planar `CombMap M` produces a simple planar
`CombMap M'` with `M'.numVertices ≤ M.numVertices` whose underlying simple graph embeds
isomorphically onto the non-isolated core of `M.toSimpleGraph` (covering every edge of `M`). -/
theorem simplify_planar_map {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) :
    ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap D')
      (ι : M'.Vertex → M.Vertex),
      M'.IsPlanarMap ∧ M'.IsSimpleMap ∧ M'.numVertices ≤ M.numVertices ∧
      Function.Injective ι ∧
      (∀ u' v' : M'.Vertex, M'.toSimpleGraph.Adj u' v' ↔ M.toSimpleGraph.Adj (ι u') (ι v')) ∧
      (∀ u v : M.Vertex, M.toSimpleGraph.Adj u v →
        ∃ u' v' : M'.Vertex, ι u' = u ∧ ι v' = v) :=
  simplify_planar_map_aux (Fintype.card D) M rfl hP

/-- **Planar Map Simplification with Graph Homomorphism:**
Whenever `M.toSimpleGraph` has at least one edge, `simplify_planar_map` yields a simple planar
`CombMap M'` with `M'.numVertices ≤ M.numVertices` and an explicit homomorphism
`GraphHom M.toSimpleGraph M'.toSimpleGraph` (transferring every `[IsHomHereditary P]` from `M'`
to `M`). -/
theorem simplify_planar_map_hom {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap)
    (hedge : ∃ u v : M.Vertex, M.toSimpleGraph.Adj u v) :
    ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap D'),
      M'.IsPlanarMap ∧ M'.IsSimpleMap ∧ M'.numVertices ≤ M.numVertices ∧
      Nonempty (GraphHom M.toSimpleGraph M'.toSimpleGraph) := by
  obtain ⟨D', hF', hDec', M', ι, hP', hS', hV', hι_inj, hι_adj, hι_cov⟩ :=
    simplify_planar_map M hP
  obtain ⟨u₀, v₀, h₀⟩ := hedge
  obtain ⟨w₀, _, _, _⟩ := hι_cov u₀ v₀ h₀
  let φFn : M.Vertex → M'.Vertex := fun v =>
    if h : ∃ v' : M'.Vertex, ι v' = v then h.choose else w₀
  have hφ_eq : ∀ v' : M'.Vertex, φFn (ι v') = v' := fun v' => by
    have hex : ∃ x : M'.Vertex, ι x = ι v' := ⟨v', rfl⟩
    simp only [φFn, hex, ↓reduceDIte]
    exact hι_inj hex.choose_spec
  refine ⟨D', hF', hDec', M', hP', hS', hV', ⟨⟨φFn, fun {u v} hadj => ?_⟩⟩⟩
  obtain ⟨u', v', rfl, rfl⟩ := hι_cov u v hadj
  rw [hφ_eq u', hφ_eq v']
  exact (hι_adj u' v').mpr hadj

/-- Dichotomy form of `simplify_planar_map`: either `M.toSimpleGraph` is edgeless (`⊥`) or it maps
homomorphically into a simple planar `CombMap M'` on at most as many vertices. -/
theorem simplify_planar_map_or_edgeless {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap) :
    M.toSimpleGraph = ⊥ ∨
    ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap D'),
      M'.IsPlanarMap ∧ M'.IsSimpleMap ∧ M'.numVertices ≤ M.numVertices ∧
      Nonempty (GraphHom M.toSimpleGraph M'.toSimpleGraph) := by
  by_cases hedge : ∃ u v : M.Vertex, M.toSimpleGraph.Adj u v
  · exact Or.inr (simplify_planar_map_hom M hP hedge)
  · left
    ext u v
    simp only [SimpleGraph.bot_adj, iff_false]
    exact fun h => hedge ⟨u, v, h⟩

/-! ### Iterative Dart-List Contraction & Planar Vacated-Disk Quotient -/

/-- Vertex equivalence relation generated by identifying the endpoints of every dart in `es`. -/
def dartListEqv {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (es : List D) : M.Vertex → M.Vertex → Prop :=
  Relation.EqvGen fun a b => ∃ d ∈ es, a = M.vertOf d ∧ b = M.vertOf (M.α d)

private lemma eqvGen_mono_local {α : Type*} {R₁ R₂ : α → α → Prop}
    (himp : ∀ u v, R₁ u v → R₂ u v) {x y : α} (h : Relation.EqvGen R₁ x y) :
    Relation.EqvGen R₂ x y := by
  induction h with
  | rel _ _ hr => exact Relation.EqvGen.rel _ _ (himp _ _ hr)
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

private lemma eqvGen_false_eq_local {α : Type*} {R : α → α → Prop}
    (hfalse : ∀ u v, ¬ R u v) {x y : α} (h : Relation.EqvGen R x y) : x = y := by
  induction h with
  | rel u v hr => exact False.elim (hfalse u v hr)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

private lemma eqvGen_add_edge_iff_local {α : Type*} (R : α → α → Prop) (a b x y : α) :
    Relation.EqvGen (fun u v => R u v ∨ (u = a ∧ v = b)) x y ↔
      Relation.EqvGen R x y ∨
      ((Relation.EqvGen R x a ∨ Relation.EqvGen R x b) ∧
       (Relation.EqvGen R y a ∨ Relation.EqvGen R y b)) := by
  let R' : α → α → Prop := fun u v => R u v ∨ (u = a ∧ v = b)
  constructor
  · intro h
    induction h with
    | rel u v huv =>
      rcases huv with hR | ⟨rfl, rfl⟩
      · exact Or.inl (Relation.EqvGen.rel u v hR)
      · exact Or.inr ⟨Or.inl (Relation.EqvGen.refl _), Or.inr (Relation.EqvGen.refl _)⟩
    | refl u => exact Or.inl (Relation.EqvGen.refl u)
    | symm _ _ _ ih =>
      rcases ih with h | ⟨h1, h2⟩
      · exact Or.inl (Relation.EqvGen.symm _ _ h)
      · exact Or.inr ⟨h2, h1⟩
    | trans _ _ _ _ _ ih1 ih2 =>
      rcases ih1 with h1 | ⟨hx, hz⟩ <;> rcases ih2 with h2 | ⟨hz', hy⟩
      · exact Or.inl (Relation.EqvGen.trans _ _ _ h1 h2)
      · exact Or.inr ⟨hz'.imp (fun h => Relation.EqvGen.trans _ _ _ h1 h)
          (fun h => Relation.EqvGen.trans _ _ _ h1 h), hy⟩
      · exact Or.inr ⟨hx, hz.imp (fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h)
          (fun h => Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h)⟩
      · exact Or.inr ⟨hx, hy⟩
  · have hmono : ∀ u v, Relation.EqvGen R u v → Relation.EqvGen R' u v := fun u v h =>
      eqvGen_mono_local (fun _ _ hr => Or.inl hr) h
    have hab : Relation.EqvGen R' a b := Relation.EqvGen.rel a b (Or.inr ⟨rfl, rfl⟩)
    rintro (h | ⟨hx, hy⟩)
    · exact hmono _ _ h
    · rcases hx with hxa | hxb <;> rcases hy with hya | hyb
      · exact Relation.EqvGen.trans _ _ _ (hmono _ _ hxa) (Relation.EqvGen.symm _ _ (hmono _ _ hya))
      · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ (hmono _ _ hxa) hab)
          (Relation.EqvGen.symm _ _ (hmono _ _ hyb))
      · exact Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.trans _ _ _ (hmono _ _ hxb) (Relation.EqvGen.symm _ _ hab))
          (Relation.EqvGen.symm _ _ (hmono _ _ hya))
      · exact Relation.EqvGen.trans _ _ _ (hmono _ _ hxb) (Relation.EqvGen.symm _ _ (hmono _ _ hyb))

/-- **Iterative Planar Dart-List Contraction (`contract_dartList_planar`):**
Built directly on `MapContraction.contractEdge`, contracts (or deletes if already a loop) an
arbitrary list of darts `es` in a planar submap `M₀` embedded in `M`, preserving planarity and
merging vertex orbits by the exact equivalence relation generated by `es`. -/
theorem contract_dartList_planar {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (es : List D) :
    ∀ {D₀ : Type} [Fintype D₀] [DecidableEq D₀] (M₀ : CombMap D₀) (emb : D₀ → D)
      (R : M.Vertex → M.Vertex → Prop),
      M₀.IsPlanarMap →
      Function.Injective emb →
      (∀ x : D₀, emb (M₀.α x) = M.α (emb x)) →
      (∀ x y : D₀, M₀.vertOf x = M₀.vertOf y ↔
        Relation.EqvGen R (M.vertOf (emb x)) (M.vertOf (emb y))) →
      (∀ d ∈ es, (∃ x : D₀, emb x = d) ∨ Relation.EqvGen R (M.vertOf d) (M.vertOf (M.α d))) →
      ∃ (D₁ : Type) (_ : Fintype D₁) (_ : DecidableEq D₁) (M₁ : CombMap D₁) (emb₁ : D₁ → D),
        M₁.IsPlanarMap ∧
        Function.Injective emb₁ ∧
        (∀ x : D₁, emb₁ (M₁.α x) = M.α (emb₁ x)) ∧
        (∀ d : D, (∃ x : D₀, emb x = d) → d ∉ es → M.α d ∉ es → ∃ y : D₁, emb₁ y = d) ∧
        (∀ y : D₁, ∃ x : D₀, emb x = emb₁ y) ∧
        (∀ y : D₁, emb₁ y ∉ es ∧ M.α (emb₁ y) ∉ es) ∧
        (∀ x y : D₁, M₁.vertOf x = M₁.vertOf y ↔
          Relation.EqvGen (fun u v => R u v ∨ ∃ d ∈ es, u = M.vertOf d ∧ v = M.vertOf (M.α d))
            (M.vertOf (emb₁ x)) (M.vertOf (emb₁ y))) := by
  induction es with
  | nil =>
    intro D₀ _ _ M₀ emb R hP hinj hα hV _
    refine ⟨D₀, inferInstance, inferInstance, M₀, emb, hP, hinj, hα,
      fun d h _ _ => h, fun y => ⟨y, rfl⟩,
      fun y => ⟨List.not_mem_nil, List.not_mem_nil⟩, fun x y => ?_⟩
    rw [hV x y]
    have hReq :
        (fun u v => R u v ∨ ∃ d ∈ ([] : List D), u = M.vertOf d ∧ v = M.vertOf (M.α d)) = R := by
      ext u v; simp
    rw [hReq]
  | cons d₀ rest ih =>
    intro D₀ _ _ M₀ emb R hP hinj hα hV hcov
    let R' : M.Vertex → M.Vertex → Prop :=
      fun u v => R u v ∨ (u = M.vertOf d₀ ∧ v = M.vertOf (M.α d₀))
    have hEqv_combine : ∀ u v : M.Vertex,
        Relation.EqvGen (fun a b => R' a b ∨ ∃ d ∈ rest, a = M.vertOf d ∧ b = M.vertOf (M.α d)) u v ↔
        Relation.EqvGen (fun a b => R a b ∨ ∃ d ∈ d₀ :: rest, a = M.vertOf d ∧ b = M.vertOf (M.α d)) u v := by
      intro u v
      have hrel :
          (fun a b => R' a b ∨ ∃ d ∈ rest, a = M.vertOf d ∧ b = M.vertOf (M.α d)) =
          (fun a b => R a b ∨ ∃ d ∈ d₀ :: rest, a = M.vertOf d ∧ b = M.vertOf (M.α d)) := by
        ext a b
        simp only [R', List.mem_cons]
        constructor
        · rintro ((hR | ⟨rfl, rfl⟩) | ⟨d, hd, rfl, rfl⟩)
          · exact Or.inl hR
          · exact Or.inr ⟨d₀, Or.inl rfl, rfl, rfl⟩
          · exact Or.inr ⟨d, Or.inr hd, rfl, rfl⟩
        · rintro (hR | ⟨d, rfl | hd, rfl, rfl⟩)
          · exact Or.inl (Or.inl hR)
          · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr ⟨d, hd, rfl, rfl⟩
      rw [hrel]
    by_cases hex : ∃ x₀ : D₀, emb x₀ = d₀
    · obtain ⟨x₀, hx₀⟩ := hex
      have hαx₀ : emb (M₀.α x₀) = M.α d₀ := (hα x₀).trans (congrArg M.α hx₀)
      let D' := {x : D₀ // x ≠ x₀ ∧ x ≠ M₀.α x₀}
      let emb' : D' → D := fun z => emb z.1
      have hinj' : Function.Injective emb' := fun a b h => Subtype.ext (hinj h)
      have hstep_map : ∃ M' : CombMap D',
          M'.IsPlanarMap ∧
          (∀ z : D', emb' (M'.α z) = M.α (emb' z)) ∧
          (∀ x y : D', M'.vertOf x = M'.vertOf y ↔
            Relation.EqvGen R' (M.vertOf (emb' x)) (M.vertOf (emb' y))) := by
        by_cases hloop : M₀.vertOf x₀ = M₀.vertOf (M₀.α x₀)
        · refine ⟨M₀.deleteEdge x₀, M₀.isPlanarMap_deleteEdge hP x₀, fun z => hα z.1, fun x y => ?_⟩
          rw [M₀.deleteEdge_vertOf_eq_iff x₀ x y, hV x.1 y.1, eqvGen_add_edge_iff_local]
          have hR0 : Relation.EqvGen R (M.vertOf d₀) (M.vertOf (M.α d₀)) := by
            rw [← hαx₀, ← hx₀]
            exact (hV x₀ (M₀.α x₀)).mp hloop
          constructor
          · exact Or.inl
          · rintro (h | ⟨hx, hy⟩)
            · exact h
            · rcases hx with h1 | h1 <;> rcases hy with h2 | h2
              · exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
              · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 hR0)
                  (Relation.EqvGen.symm _ _ h2)
              · exact Relation.EqvGen.trans _ _ _
                  (Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ hR0))
                  (Relation.EqvGen.symm _ _ h2)
              · exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
        · refine ⟨contractEdge M₀ x₀, planar_contractEdge_isPlanar hP x₀, fun z => hα z.1, fun x y => ?_⟩
          rw [contractEdge_vertOf_eq_iff hloop x y, hV x.1 y.1, hV x.1 x₀, hV x.1 (M₀.α x₀),
            hV y.1 x₀, hV y.1 (M₀.α x₀), hx₀, hαx₀, eqvGen_add_edge_iff_local]
      obtain ⟨M', hP', hα', hV'⟩ := hstep_map
      have hcov' : ∀ d ∈ rest,
          (∃ z : D', emb' z = d) ∨ Relation.EqvGen R' (M.vertOf d) (M.vertOf (M.α d)) := by
        intro d hd
        rcases hcov d (List.mem_cons_of_mem d₀ hd) with ⟨x, hxd⟩ | hR
        · by_cases h1 : x = x₀
          · right; subst h1; subst hxd
            exact Relation.EqvGen.rel _ _
              (Or.inr ⟨congrArg M.vertOf hx₀, congrArg (fun z => M.vertOf (M.α z)) hx₀⟩)
          · by_cases h2 : x = M₀.α x₀
            · right; subst h2
              have hda : d = M.α d₀ := hxd.symm.trans hαx₀
              have h1' : M.vertOf d = M.vertOf (M.α d₀) := congrArg M.vertOf hda
              have h2' : M.vertOf (M.α d) = M.vertOf d₀ := by rw [hda, M.α_invol]
              rw [h1', h2']
              exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨rfl, rfl⟩))
            · exact Or.inl ⟨⟨x, h1, h2⟩, hxd⟩
        · exact Or.inr (eqvGen_mono_local (fun _ _ hr => Or.inl hr) hR)
      obtain ⟨D₁, hF₁, hDec₁, M₁, emb₁, hP₁, hinj₁, hα₁, hkeep₁, hsub₁, havoid₁, hV₁⟩ :=
        ih M' emb' R' hP' hinj' hα' hV' hcov'
      refine ⟨D₁, hF₁, hDec₁, M₁, emb₁, hP₁, hinj₁, hα₁, ?_, ?_, ?_,
        fun x y => (hV₁ x y).trans (hEqv_combine _ _)⟩
      · intro d ⟨x, hxd⟩ hnot hαnot
        have hx1 : x ≠ x₀ := fun h =>
          hnot (List.mem_cons.mpr (Or.inl (hxd.symm.trans ((congrArg emb h).trans hx₀))))
        have hx2 : x ≠ M₀.α x₀ := fun h =>
          hαnot (List.mem_cons.mpr (Or.inl (by rw [← hxd, h, hαx₀, M.α_invol])))
        exact hkeep₁ d ⟨⟨x, hx1, hx2⟩, hxd⟩
          (fun h => hnot (List.mem_cons_of_mem d₀ h))
          (fun h => hαnot (List.mem_cons_of_mem d₀ h))
      · intro y
        rcases hsub₁ y with ⟨z, hz⟩
        exact ⟨z.1, hz⟩
      · intro y
        rcases hsub₁ y with ⟨z, hz⟩
        have hne0 : emb₁ y ≠ d₀ := fun h => z.2.1 (hinj (hz.trans (h.trans hx₀.symm)))
        have hne1 : M.α (emb₁ y) ≠ d₀ := fun h => z.2.2 (hinj (hz.trans (by
          have : emb₁ y = M.α d₀ := by rw [← h, M.α_invol]
          exact this.trans hαx₀.symm)))
        exact ⟨fun h => (List.mem_cons.mp h).elim hne0 (havoid₁ y).1,
          fun h => (List.mem_cons.mp h).elim hne1 (havoid₁ y).2⟩
    · have hR0 : Relation.EqvGen R (M.vertOf d₀) (M.vertOf (M.α d₀)) :=
        (hcov d₀ List.mem_cons_self).resolve_left hex
      have hV' : ∀ x y : D₀, M₀.vertOf x = M₀.vertOf y ↔
          Relation.EqvGen R' (M.vertOf (emb x)) (M.vertOf (emb y)) := by
        intro x y
        rw [hV x y, eqvGen_add_edge_iff_local]
        constructor
        · exact Or.inl
        · rintro (h | ⟨hx, hy⟩)
          · exact h
          · rcases hx with h1 | h1 <;> rcases hy with h2 | h2
            · exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
            · exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 hR0)
                (Relation.EqvGen.symm _ _ h2)
            · exact Relation.EqvGen.trans _ _ _
                (Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ hR0))
                (Relation.EqvGen.symm _ _ h2)
            · exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.symm _ _ h2)
      have hcov' : ∀ d ∈ rest,
          (∃ x : D₀, emb x = d) ∨ Relation.EqvGen R' (M.vertOf d) (M.vertOf (M.α d)) := fun d hd =>
        (hcov d (List.mem_cons_of_mem d₀ hd)).imp id (eqvGen_mono_local fun _ _ hr => Or.inl hr)
      obtain ⟨D₁, hF₁, hDec₁, M₁, emb₁, hP₁, hinj₁, hα₁, hkeep₁, hsub₁, havoid₁, hV₁⟩ :=
        ih M₀ emb R' hP hinj hα hV' hcov'
      refine ⟨D₁, hF₁, hDec₁, M₁, emb₁, hP₁, hinj₁, hα₁, ?_, hsub₁, ?_,
        fun x y => (hV₁ x y).trans (hEqv_combine _ _)⟩
      · intro d hd hnot hαnot
        exact hkeep₁ d hd
          (fun h => hnot (List.mem_cons_of_mem d₀ h))
          (fun h => hαnot (List.mem_cons_of_mem d₀ h))
      · intro y
        rcases hsub₁ y with ⟨x, hx⟩
        have hne0 : emb₁ y ≠ d₀ := fun h => hex ⟨x, hx.trans h⟩
        have hne1 : M.α (emb₁ y) ≠ d₀ := fun h => hex ⟨M₀.α x, (hα x).trans (by rw [hx, h])⟩
        exact ⟨fun h => (List.mem_cons.mp h).elim hne0 (havoid₁ y).1,
          fun h => (List.mem_cons.mp h).elim hne1 (havoid₁ y).2⟩

/-- The canonical 1-vertex, 1-edge, 2-face planar single-loop combinatorial map on `Bool`. -/
def singleLoopMap : CombMap Bool where
  α :=
    { toFun := fun b => !b
      invFun := fun b => !b
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  σ :=
    { toFun := fun b => !b
      invFun := fun b => !b
      left_inv := Bool.not_not
      right_inv := Bool.not_not }
  α_invol := Bool.not_not
  α_ne b := by cases b <;> decide

private lemma singleLoopMap_numVertices : singleLoopMap.numVertices = 1 := by
  have hsub : Subsingleton singleLoopMap.Vertex := ⟨fun u v => by
    obtain ⟨a, rfl⟩ := orbitOf_surjective singleLoopMap.σ u
    obtain ⟨b, rfl⟩ := orbitOf_surjective singleLoopMap.σ v
    apply orbitOf_eq_iff.mpr
    rw [sameCycle_iff_exists_nat_pow]
    cases a <;> cases b
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩⟩
  let _ : Unique singleLoopMap.Vertex := ⟨⟨singleLoopMap.vertOf false⟩, fun _ => hsub.elim _ _⟩
  change Fintype.card singleLoopMap.Vertex = 1
  exact Fintype.card_unique

private lemma singleLoopMap_isPlanar : singleLoopMap.IsPlanarMap := by
  have hV : singleLoopMap.numVertices = 1 := singleLoopMap_numVertices
  have hE : singleLoopMap.numEdges = 1 := by
    have := singleLoopMap.two_mul_numEdges_eq_card
    simp at this
    omega
  have hφ_id : singleLoopMap.φ = 1 := by
    ext b; cases b <;> rfl
  have hF : singleLoopMap.numFaces = 2 := by
    unfold CombMap.numFaces numOrbits
    rw [hφ_id]
    have hcard : Fintype.card (Orbit (1 : Equiv.Perm Bool)) = Fintype.card Bool :=
      Fintype.card_congr
        { toFun := Quotient.lift id fun a b h => by
            obtain ⟨k, hk⟩ := h
            simpa using hk
          invFun := orbitOf (1 : Equiv.Perm Bool)
          left_inv := fun q => by
            obtain ⟨b, rfl⟩ := orbitOf_surjective (1 : Equiv.Perm Bool) q; rfl
          right_inv := fun _ => rfl }
    rw [hcard]
    simp
  have hC : singleLoopMap.numComps = 1 := by
    have hsub : Subsingleton singleLoopMap.Comp := ⟨fun c₁ c₂ => by
      obtain ⟨a, rfl⟩ := singleLoopMap.compOf_surjective c₁
      obtain ⟨b, rfl⟩ := singleLoopMap.compOf_surjective c₂
      cases a <;> cases b
      · rfl
      · exact singleLoopMap.compOf_eq_iff.mpr (singleLoopMap.compRel_α false)
      · exact (singleLoopMap.compOf_eq_iff.mpr (singleLoopMap.compRel_α false)).symm
      · rfl⟩
    let _ : Unique singleLoopMap.Comp := ⟨⟨singleLoopMap.compOf false⟩, fun _ => hsub.elim _ _⟩
    exact Fintype.card_unique
  unfold CombMap.IsPlanarMap CombMap.eulerChar
  rw [hV, hE, hF, hC]
  norm_num

/-- **Planar Vacated-Disk Quotient (`planar_vacatedDisk_quotient`):**
Deleting a nonempty vertex set `Del` from a planar `CombMap M` and contracting a dart list `es`
touching `Del` whose induced equivalence classes on `V \ Del` are independent in `M.toSimpleGraph`
yields a strictly smaller planar `CombMap M'` (`M'.numVertices ≤ M.numVertices - Del.card`)
together with a quotient graph homomorphism
`π : GraphHom (inducedSubgraph M.toSimpleGraph {v : M.Vertex | v ∉ Del}) M'.toSimpleGraph`
identifying all `dartListEqv M es`-equivalent vertices outside `Del`. -/
theorem planar_vacatedDisk_quotient {D : Type} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hP : M.IsPlanarMap)
    (Del : Finset M.Vertex) (hDel_ne : Del.Nonempty) (es : List D)
    (hes_in : ∀ d ∈ es, M.vertOf d ∈ Del ∨ M.vertOf (M.α d) ∈ Del)
    (hindep : ∀ x y : M.Vertex, x ∉ Del → y ∉ Del →
      dartListEqv M es x y → ¬ M.toSimpleGraph.Adj x y) :
    ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap D')
      (π : GraphHom (inducedSubgraph M.toSimpleGraph {v : M.Vertex | v ∉ Del}) M'.toSimpleGraph),
      M'.IsPlanarMap ∧
      M'.numVertices ≤ M.numVertices - Del.card ∧
      M'.numVertices < M.numVertices ∧
      (∀ a b : {v : M.Vertex // v ∉ Del}, M.toSimpleGraph.Adj a.1 b.1 →
        M'.toSimpleGraph.Adj (π a) (π b)) ∧
      (∀ a b : {v : M.Vertex // v ∉ Del}, dartListEqv M es a.1 b.1 → π a = π b) := by
  let KeepSet : Finset D := es.toFinset ∪ es.toFinset.image M.α
  let DelDarts : Finset D := Finset.univ.filter fun d =>
    (M.vertOf d ∈ Del ∨ M.vertOf (M.α d) ∈ Del) ∧ d ∉ KeepSet
  have hDel_α : ∀ d ∈ DelDarts, M.α d ∈ DelDarts := fun d hd => by
    rcases Finset.mem_filter.mp hd with ⟨_, htouch, hnotK⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun hK => hnotK ?_⟩
    · rw [M.α_invol]; exact htouch.symm
    · rcases Finset.mem_union.mp hK with h1 | h2
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨M.α d, h1, M.α_invol d⟩)
      · rcases Finset.mem_image.mp h2 with ⟨z, hz, hEq⟩
        exact Finset.mem_union_left _ (by rwa [M.α.injective hEq] at hz)
  obtain ⟨M₀, hP₀, hV₀, hα₀⟩ :=
    CombMap.deleteEdgeSet_planar_submap DelDarts.card M DelDarts rfl hDel_α hP
  let R₀ : M.Vertex → M.Vertex → Prop := fun _ _ => False
  have hV₀' : ∀ x y : {d : D // d ∉ DelDarts},
      M₀.vertOf x = M₀.vertOf y ↔ Relation.EqvGen R₀ (M.vertOf x.1) (M.vertOf y.1) := fun x y => by
    rw [hV₀ x y]
    exact ⟨fun h => h ▸ Relation.EqvGen.refl _, eqvGen_false_eq_local fun _ _ hf => hf⟩
  have hcov₀ : ∀ d ∈ es,
      (∃ x : {d : D // d ∉ DelDarts}, x.1 = d) ∨
      Relation.EqvGen R₀ (M.vertOf d) (M.vertOf (M.α d)) := fun d hd =>
    Or.inl ⟨⟨d, fun hdel => (Finset.mem_filter.mp hdel).2.2
      (Finset.mem_union_left _ (List.mem_toFinset.mpr hd))⟩, rfl⟩
  obtain ⟨D₁, hF₁, hDec₁, M₁, emb₁, hP₁, hinj₁, hα₁, hkeep₁, hsub₁, havoid₁, hV₁⟩ :=
    contract_dartList_planar M es M₀ Subtype.val R₀ hP₀ Subtype.val_injective hα₀ hV₀' hcov₀
  have hEqv_iff : ∀ x y : D₁,
      M₁.vertOf x = M₁.vertOf y ↔ dartListEqv M es (M.vertOf (emb₁ x)) (M.vertOf (emb₁ y)) := by
    intro x y
    rw [hV₁ x y]
    unfold dartListEqv
    have hrel : (fun u v => R₀ u v ∨ ∃ d ∈ es, u = M.vertOf d ∧ v = M.vertOf (M.α d)) =
        (fun u v => ∃ d ∈ es, u = M.vertOf d ∧ v = M.vertOf (M.α d)) := by
      ext u v; simp [R₀]
    rw [hrel]
  have hout_Del : ∀ y : D₁, M.vertOf (emb₁ y) ∉ Del := by
    intro y hmem
    rcases hsub₁ y with ⟨x, hx⟩
    have hnotD : emb₁ y ∉ DelDarts := hx ▸ x.2
    have hK : emb₁ y ∈ KeepSet := by
      by_contra hnotK
      exact hnotD (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl hmem, hnotK⟩)
    rcases Finset.mem_union.mp hK with h1 | h2
    · exact (havoid₁ y).1 (List.mem_toFinset.mp h1)
    · rcases Finset.mem_image.mp h2 with ⟨z, hz, hEq⟩
      have hαz : M.α (emb₁ y) = z := by rw [← hEq, M.α_invol]
      exact (havoid₁ y).2 (hαz ▸ List.mem_toFinset.mp hz)
  have hcard_compl : Fintype.card {v : M.Vertex // v ∉ Del} = M.numVertices - Del.card := by
    have h1 := Fintype.card_subtype_compl (p := fun v : M.Vertex => v ∈ Del)
    have h2 : Fintype.card {v : M.Vertex // v ∈ Del} = Del.card := Fintype.card_coe Del
    have hVcard : Fintype.card M.Vertex = M.numVertices := rfl
    have hle : Del.card ≤ M.numVertices := Finset.card_le_univ Del
    change Fintype.card {v : M.Vertex // ¬ v ∈ Del} = M.numVertices - Del.card
    omega
  have hDel_pos : 1 ≤ Del.card := Finset.card_pos.mpr hDel_ne
  have hDel_le : Del.card ≤ M.numVertices := Finset.card_le_univ Del
  have hV₁_le : M₁.numVertices ≤ M.numVertices - Del.card := by
    let g : M₁.Vertex → {v : M.Vertex // v ∉ Del} := fun w =>
      let y := (orbitOf_surjective M₁.σ w).choose
      ⟨M.vertOf (emb₁ y), hout_Del y⟩
    have hg_inj : Function.Injective g := by
      intro w₁ w₂ hEq
      have h1 := (orbitOf_surjective M₁.σ w₁).choose_spec
      have h2 := (orbitOf_surjective M₁.σ w₂).choose_spec
      have hvEq : M.vertOf (emb₁ (orbitOf_surjective M₁.σ w₁).choose) =
          M.vertOf (emb₁ (orbitOf_surjective M₁.σ w₂).choose) := congrArg Subtype.val hEq
      have hmEq : M₁.vertOf (orbitOf_surjective M₁.σ w₁).choose =
          M₁.vertOf (orbitOf_surjective M₁.σ w₂).choose :=
        (hEqv_iff _ _).mpr (hvEq ▸ Relation.EqvGen.refl _)
      exact h1.symm.trans (hmEq.trans h2)
    rw [← hcard_compl]
    exact Fintype.card_le_of_injective g hg_inj
  have hsurv_edge : ∀ a b : {v : M.Vertex // v ∉ Del}, M.toSimpleGraph.Adj a.1 b.1 →
      ∃ y : D₁, M.vertOf (emb₁ y) = a.1 ∧ M.vertOf (emb₁ (M₁.α y)) = b.1 := by
    rintro a b ⟨_, d, hda, hdb⟩
    have hdNotDel : d ∉ DelDarts := fun h => by
      rcases (Finset.mem_filter.mp h).2.1 with h1 | h2
      · exact a.2 (hda ▸ h1)
      · exact b.2 (hdb ▸ h2)
    have hdNotEs : d ∉ es := fun h =>
      (hes_in d h).elim (fun h1 => a.2 (hda ▸ h1)) (fun h2 => b.2 (hdb ▸ h2))
    have hαdNotEs : M.α d ∉ es := fun h =>
      (hes_in (M.α d) h).elim (fun h1 => b.2 (hdb ▸ h1))
        (fun h2 => a.2 (by rw [M.α_invol] at h2; exact hda ▸ h2))
    obtain ⟨y, hy⟩ := hkeep₁ d ⟨⟨d, hdNotDel⟩, rfl⟩ hdNotEs hαdNotEs
    exact ⟨y, hy.symm ▸ hda, by rw [hα₁ y, hy, hdb]⟩
  by_cases hD1 : Nonempty D₁
  · obtain ⟨y₀⟩ := hD1
    let πFn : {v : M.Vertex // v ∉ Del} → M₁.Vertex := fun a =>
      if h : ∃ y : D₁, dartListEqv M es a.1 (M.vertOf (emb₁ y)) then M₁.vertOf h.choose
      else M₁.vertOf y₀
    have hπ_eqv : ∀ a b : {v : M.Vertex // v ∉ Del}, dartListEqv M es a.1 b.1 → πFn a = πFn b := by
      intro a b hab
      have hex_iff : (∃ y : D₁, dartListEqv M es a.1 (M.vertOf (emb₁ y))) ↔
          (∃ y : D₁, dartListEqv M es b.1 (M.vertOf (emb₁ y))) :=
        ⟨fun ⟨y, hy⟩ => ⟨y, Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hab) hy⟩,
         fun ⟨y, hy⟩ => ⟨y, Relation.EqvGen.trans _ _ _ hab hy⟩⟩
      by_cases ha : ∃ y : D₁, dartListEqv M es a.1 (M.vertOf (emb₁ y))
      · have hb : ∃ y : D₁, dartListEqv M es b.1 (M.vertOf (emb₁ y)) := hex_iff.mp ha
        simp only [πFn, ha, hb, ↓reduceDIte]
        exact (hEqv_iff _ _).mpr (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ ha.choose_spec) (Relation.EqvGen.trans _ _ _ hab hb.choose_spec))
      · have hb : ¬ ∃ y : D₁, dartListEqv M es b.1 (M.vertOf (emb₁ y)) := fun h => ha (hex_iff.mpr h)
        simp only [πFn, ha, hb, ↓reduceDIte]
    have hπ_adj : ∀ a b : {v : M.Vertex // v ∉ Del},
        M.toSimpleGraph.Adj a.1 b.1 → M₁.toSimpleGraph.Adj (πFn a) (πFn b) := by
      intro a b hadj
      obtain ⟨y, hya, hyb⟩ := hsurv_edge a b hadj
      have ha_ex : ∃ z : D₁, dartListEqv M es a.1 (M.vertOf (emb₁ z)) :=
        ⟨y, by rw [hya]; exact Relation.EqvGen.refl _⟩
      have hb_ex : ∃ z : D₁, dartListEqv M es b.1 (M.vertOf (emb₁ z)) :=
        ⟨M₁.α y, by rw [hyb]; exact Relation.EqvGen.refl _⟩
      have hπa : πFn a = M₁.vertOf y := by
        simp only [πFn, ha_ex, ↓reduceDIte]
        exact (hEqv_iff _ _).mpr (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ ha_ex.choose_spec) (by rw [hya]; exact Relation.EqvGen.refl _))
      have hπb : πFn b = M₁.vertOf (M₁.α y) := by
        simp only [πFn, hb_ex, ↓reduceDIte]
        exact (hEqv_iff _ _).mpr (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.symm _ _ hb_ex.choose_spec) (by rw [hyb]; exact Relation.EqvGen.refl _))
      rw [hπa, hπb]
      have hne : M₁.vertOf y ≠ M₁.vertOf (M₁.α y) := fun hEq =>
        hindep a.1 b.1 a.2 b.2 (hya ▸ hyb ▸ (hEqv_iff y (M₁.α y)).mp hEq) hadj
      exact ⟨hne, y, rfl, rfl⟩
    let πHom : GraphHom (inducedSubgraph M.toSimpleGraph {v : M.Vertex | v ∉ Del}) M₁.toSimpleGraph :=
      ⟨πFn, fun {a b} hadj => hπ_adj a b hadj⟩
    exact ⟨D₁, hF₁, hDec₁, M₁, πHom, hP₁, hV₁_le, by omega, hπ_adj, hπ_eqv⟩
  · rw [not_nonempty_iff] at hD1
    by_cases hRem : Nonempty {v : M.Vertex // v ∉ Del}
    · have hRem_pos : 1 ≤ M.numVertices - Del.card := by
        rw [← hcard_compl]
        exact Fintype.card_pos_iff.mpr hRem
      have hno_adj : ∀ a b : {v : M.Vertex // v ∉ Del}, ¬ M.toSimpleGraph.Adj a.1 b.1 := by
        intro a b hadj
        obtain ⟨y, _, _⟩ := hsurv_edge a b hadj
        exact IsEmpty.false y
      let πFn : {v : M.Vertex // v ∉ Del} → singleLoopMap.Vertex := fun _ => singleLoopMap.vertOf false
      let πHom : GraphHom (inducedSubgraph M.toSimpleGraph {v : M.Vertex | v ∉ Del})
          singleLoopMap.toSimpleGraph :=
        ⟨πFn, fun {a b} hadj => False.elim (hno_adj a b hadj)⟩
      refine ⟨Bool, inferInstance, inferInstance, singleLoopMap, πHom, singleLoopMap_isPlanar,
        ?_, ?_, fun a b hadj => False.elim (hno_adj a b hadj), fun _ _ _ => rfl⟩
      · rw [singleLoopMap_numVertices]; exact hRem_pos
      · rw [singleLoopMap_numVertices]; omega
    · rw [not_nonempty_iff] at hRem
      let πFn : {v : M.Vertex // v ∉ Del} → M₁.Vertex := fun a => False.elim (hRem.false a)
      let πHom : GraphHom (inducedSubgraph M.toSimpleGraph {v : M.Vertex | v ∉ Del})
          M₁.toSimpleGraph :=
        ⟨πFn, fun {a _} _ => False.elim (hRem.false ⟨a.1, a.2⟩)⟩
      exact ⟨D₁, hF₁, hDec₁, M₁, πHom, hP₁, hV₁_le, by omega,
        fun a _ _ => False.elim (hRem.false a), fun a _ _ => False.elim (hRem.false a)⟩

/-- **Homomorphism-Hereditary Vacated-Disk Reduction (`planar_vacatedDisk_homHereditary`):**
Combines `planar_vacatedDisk_quotient` with an inductive hypothesis on strictly smaller planar
maps to deduce `P (inducedSubgraph M.toSimpleGraph {v | v ∉ Del})` and expose the quotient
homomorphism `π` collapsing all `dartListEqv M es`-equivalent rim vertices for ANY
`[IsHomHereditary P]`. -/
theorem planar_vacatedDisk_homHereditary {D : Type} [Fintype D] [DecidableEq D]
    (P : ∀ {V : Type}, SimpleGraph V → Prop) [IsHomHereditary P]
    (M : CombMap D) (hP : M.IsPlanarMap)
    (ihV : ∀ {D' : Type} [Fintype D'] [DecidableEq D'] (M' : CombMap D'),
      M'.IsPlanarMap → M'.numVertices < M.numVertices → P M'.toSimpleGraph)
    (Del : Finset M.Vertex) (hDel_ne : Del.Nonempty) (es : List D)
    (hes_in : ∀ d ∈ es, M.vertOf d ∈ Del ∨ M.vertOf (M.α d) ∈ Del)
    (hindep : ∀ x y : M.Vertex, x ∉ Del → y ∉ Del →
      dartListEqv M es x y → ¬ M.toSimpleGraph.Adj x y) :
    ∃ (D' : Type) (_ : Fintype D') (_ : DecidableEq D') (M' : CombMap D')
      (π : GraphHom (inducedSubgraph M.toSimpleGraph {v : M.Vertex | v ∉ Del}) M'.toSimpleGraph),
      M'.IsPlanarMap ∧
      M'.numVertices ≤ M.numVertices - Del.card ∧
      P (inducedSubgraph M.toSimpleGraph {v : M.Vertex | v ∉ Del}) ∧
      P M'.toSimpleGraph ∧
      (∀ a b : {v : M.Vertex // v ∉ Del}, dartListEqv M es a.1 b.1 → π a = π b) := by
  obtain ⟨D', hF', hDec', M', π, hP', hV_le, hV_lt, _, hπ_eqv⟩ :=
    planar_vacatedDisk_quotient M hP Del hDel_ne es hes_in hindep
  have hPM' : P M'.toSimpleGraph := ihV M' hP' hV_lt
  exact ⟨D', hF', hDec', M', π, hP', hV_le, IsHomHereditary.of_hom π hPM', hPM', hπ_eqv⟩

/-! ### Triangulation Ring Identities, Ring Summation & Jordan Separation -/

/-- Around any vertex of degree `m ≥ 1`, rotating `m - 1` steps equals `σ⁻¹`. -/
theorem sigma_pow_deg_sub_one {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d) = m) (hm1 : 1 ≤ m) :
    (M.σ ^ (m - 1)) d = M.σ⁻¹ d := by
  have hfix : (M.σ ^ m) d = d := by
    have := (orbit_pow_bijection M.σ d).2.1
    change (M.σ ^ M.vertexDeg (M.vertOf d)) d = d at this
    rwa [hm] at this
  exact M.σ.injective (by
    rw [perm_apply_inv_local, ← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hm1, hfix])

/-- Cyclic modular shift for iterates of `M.σ` around a vertex of degree `m`. -/
theorem sigma_pow_shift {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (d₀ : D) {m : ℕ} (hm : M.vertexDeg (M.vertOf d₀) = m) (a b : ℕ) :
    (M.σ ^ b) ((M.σ ^ a) d₀) = (M.σ ^ ((a + b) % m)) d₀ := by
  have hfix : (M.σ ^ m) d₀ = d₀ := by
    have := (orbit_pow_bijection M.σ d₀).2.1
    change (M.σ ^ M.vertexDeg (M.vertOf d₀)) d₀ = d₀ at this
    rwa [hm] at this
  have hq : ∀ q : ℕ, (M.σ ^ (m * q)) d₀ = d₀ := fun q => by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hfix, ih]
  rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm b a]
  conv_lhs => rw [← Nat.div_add_mod (a + b) m, add_comm]
  rw [pow_add, Equiv.Perm.mul_apply, hq ((a + b) / m)]

/-- In any triangulation (`∀ f, M.faceDeg f = 3`), the face permutation satisfies `φ³ = 1`. -/
theorem triangulation_phi_cubed {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hface3 : ∀ f : M.Face, M.faceDeg f = 3) (d : D) :
    M.φ (M.φ (M.φ d)) = d := by
  have horb := orbit_pow_bijection M.φ d
  have h3 : orbitSize M.φ (orbitOf M.φ d) = 3 := hface3 (M.faceOf d)
  have hpow := horb.2.1
  rw [h3] at hpow
  simpa [pow_succ', Equiv.Perm.mul_apply] using hpow

/-- **Triangulation Cyclic Ring-Step Identities (`triangulation_ring_step`):**
In any simple triangulation (`M.φ³ = 1`), for EVERY dart `d : D` from `v = vertOf d` to
`u = vertOf (α d)`:
1. `M.vertOf (M.α (M.σ⁻¹ (M.α d))) = M.vertOf (M.α (M.σ d))` (clockwise successor around `v` is
   `σ⁻¹ (α d)` around `u`);
2. `M.vertOf (M.α (M.σ (M.α d))) = M.vertOf (M.α (M.σ⁻¹ d))` (predecessor around `v` is
   `σ (α d)` around `u`);
3. `M.toSimpleGraph.Adj (M.vertOf (M.α d)) (M.vertOf (M.α (M.σ d)))` (consecutive neighbors on
   every vertex's cyclic ring are adjacent across a facial triangle!). -/
theorem triangulation_ring_step {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) (hφ3 : ∀ d : D, M.φ (M.φ (M.φ d)) = d) (d : D) :
    M.vertOf (M.α (M.σ⁻¹ (M.α d))) = M.vertOf (M.α (M.σ d)) ∧
    M.vertOf (M.α (M.σ (M.α d))) = M.vertOf (M.α (M.σ⁻¹ d)) ∧
    M.toSimpleGraph.Adj (M.vertOf (M.α d)) (M.vertOf (M.α (M.σ d))) := by
  have hφ2 : ∀ x : D, M.φ (M.φ x) = M.α (M.σ x) := fun x => by
    have h1 := hφ3 x
    have h2 : M.σ (M.φ (M.φ (M.φ x))) = M.σ x := congrArg M.σ h1
    rw [CombMap.φ_apply, perm_apply_inv_local] at h2
    exact M.α.injective (by rw [h2, M.α_invol])
  have h1 : M.vertOf (M.α (M.σ⁻¹ (M.α d))) = M.vertOf (M.α (M.σ d)) := by
    have hφd : M.φ d = M.σ⁻¹ (M.α d) := CombMap.φ_apply M d
    rw [← hφd]
    have hnext : M.vertOf (M.φ (M.φ d)) = M.vertOf (M.α (M.φ d)) := by
      rw [CombMap.φ_apply]
      exact (M.vertOf_σ (M.σ⁻¹ (M.α (M.φ d)))).symm.trans (by rw [perm_apply_inv_local])
    rw [← hnext, hφ2 d]
  have h2 : M.vertOf (M.α (M.σ (M.α d))) = M.vertOf (M.α (M.σ⁻¹ d)) := by
    have hαφ : M.α (M.φ (M.σ⁻¹ d)) = M.σ (M.α d) := by
      have h := hφ2 (M.σ⁻¹ d)
      rw [perm_apply_inv_local] at h
      have h' : M.σ (M.φ (M.φ (M.σ⁻¹ d))) = M.σ (M.α d) := congrArg M.σ h
      rw [CombMap.φ_apply, perm_apply_inv_local] at h'
      exact h'
    rw [← hαφ, M.α_invol, CombMap.φ_apply]
    exact (M.vertOf_σ (M.σ⁻¹ (M.α (M.σ⁻¹ d)))).symm.trans (by rw [perm_apply_inv_local])
  have hadj : M.toSimpleGraph.Adj (M.vertOf (M.α d)) (M.vertOf (M.α (M.σ d))) := by
    rw [M.toSimpleGraph_adj_iff_of_simple hS]
    refine ⟨M.σ⁻¹ (M.α d), ?_, h1⟩
    exact (M.vertOf_σ (M.σ⁻¹ (M.α d))).symm.trans (by rw [perm_apply_inv_local])
  exact ⟨h1, h2, hadj⟩

/-- Convenience wrapper for `triangulation_ring_step` taking `∀ f, M.faceDeg f = 3`. -/
theorem triangulation_ring_step_of_faceDeg {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hS : M.IsSimpleMap) (hface3 : ∀ f : M.Face, M.faceDeg f = 3) (d : D) :
    M.vertOf (M.α (M.σ⁻¹ (M.α d))) = M.vertOf (M.α (M.σ d)) ∧
    M.vertOf (M.α (M.σ (M.α d))) = M.vertOf (M.α (M.σ⁻¹ d)) ∧
    M.toSimpleGraph.Adj (M.vertOf (M.α d)) (M.vertOf (M.α (M.σ d))) :=
  triangulation_ring_step M hS (triangulation_phi_cubed M hface3) d

/-- **Neighborhood-to-Cyclic-Ring Summation Identity:**
In any simple `CombMap M`, any sum over `M.Vertex` of a function `g` vanishing off the neighbors
of `v = M.vertOf d₀` equals the cyclic ring sum over `Fin (M.vertexDeg v)`. -/
theorem sum_neighbors_eq_ring_sum {D R : Type*} [Fintype D] [DecidableEq D] [AddCommMonoid R]
    (M : CombMap D) (hS : M.IsSimpleMap) (d₀ : D) {m : ℕ}
    (hm : M.vertexDeg (M.vertOf d₀) = m) (g : M.Vertex → R)
    (hzero : ∀ w : M.Vertex, ¬ M.toSimpleGraph.Adj (M.vertOf d₀) w → g w = 0) :
    ∑ w : M.Vertex, g w = ∑ k : Fin m, g (M.vertOf (M.α ((M.σ ^ k.1) d₀))) := by
  have horb := orbit_pow_bijection M.σ d₀
  have hmem : ∀ k : Fin m, M.vertOf ((M.σ ^ k.1) d₀) = M.vertOf d₀ := fun k =>
    (horb.2.2 _).mpr ⟨⟨k.1, by change k.1 < M.vertexDeg (M.vertOf d₀); rw [hm]; exact k.2⟩, rfl⟩
  have hinj : Function.Injective (fun k : Fin m => (M.σ ^ k.1) d₀) := fun i j h => by
    have h2 := horb.1
      (a₁ := ⟨i.1, by change i.1 < M.vertexDeg (M.vertOf d₀); rw [hm]; exact i.2⟩)
      (a₂ := ⟨j.1, by change j.1 < M.vertexDeg (M.vertOf d₀); rw [hm]; exact j.2⟩) h
    exact Fin.ext (by simpa using congrArg Fin.val h2)
  let N : Finset M.Vertex := Finset.univ.filter (fun w => M.toSimpleGraph.Adj (M.vertOf d₀) w)
  rw [← Finset.sum_subset (Finset.subset_univ N)
    (fun w _ hw => hzero w (fun ha => hw (Finset.mem_filter.mpr ⟨Finset.mem_univ w, ha⟩)))]
  symm
  refine Finset.sum_nbij (fun k : Fin m => M.vertOf (M.α ((M.σ ^ k.1) d₀))) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (M.toSimpleGraph_adj_iff_of_simple hS).mpr ⟨(M.σ ^ k.1) d₀, hmem k, rfl⟩⟩
  · intro i _ j _ h
    exact hinj (hS.2 _ _ ((hmem i).trans (hmem j).symm) h)
  · intro w hw
    obtain ⟨d, hdv, hdw⟩ :=
      (M.toSimpleGraph_adj_iff_of_simple hS).mp (Finset.mem_filter.mp (Finset.mem_coe.mp hw)).2
    obtain ⟨k, hk⟩ := (horb.2.2 d).mp hdv
    have hkm : k.1 < m := by
      have := k.2
      change k.1 < M.vertexDeg (M.vertOf d₀) at this
      omega
    refine ⟨⟨k.1, hkm⟩, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    dsimp only
    rw [hk, hdw]

/-- **Universal Algebraic Jordan-Curve Separation (`simple_dicycle_dual_dicut_separation`):**
For ANY connected planar combinatorial map `M` and ANY simple cycle `c : Fin m → D` (`m ≥ 1`,
distinct vertices, no opposite cycle darts), planar cut–cycle duality produces a face shore
`U : Finset M.Face` placing `faceOf (c k)` inside `U`, `faceOf (α (c k))` outside `U`, constant
across every non-cycle edge and around every non-cycle vertex, so no edge of `M.toSimpleGraph`
crosses between `U` and `Uᶜ` outside the cycle vertices. -/
theorem simple_dicycle_dual_dicut_separation {D : Type*} [Fintype D] [DecidableEq D]
    (M : CombMap D) (hconn : M.numComps = 1) (hP : M.IsPlanarMap)
    {m : ℕ} (hm : 1 ≤ m) (c : Fin m → D)
    (hc_step : ∀ k : Fin m,
      M.vertOf (M.α (c k)) = M.vertOf (c ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩))
    (hc_inj : Function.Injective (fun k => M.vertOf (c k)))
    (hc_no_opp : ∀ i j : Fin m, c i ≠ M.α (c j)) :
    ∃ U : Finset M.Face,
      (∀ k : Fin m, M.faceOf (c k) ∈ U ∧ M.faceOf (M.α (c k)) ∉ U) ∧
      (∀ x : D, (∀ k : Fin m, x ≠ c k) → (∀ k : Fin m, M.α x ≠ c k) →
        (M.faceOf x ∈ U ↔ M.faceOf (M.α x) ∈ U)) ∧
      (∀ x y : D, M.vertOf x = M.vertOf y → (∀ k : Fin m, M.vertOf x ≠ M.vertOf (c k)) →
        (M.faceOf x ∈ U ↔ M.faceOf y ∈ U)) ∧
      (∀ x y : D, (∀ k : Fin m, M.vertOf x ≠ M.vertOf (c k)) →
        (∀ k : Fin m, M.vertOf y ≠ M.vertOf (c k)) →
        M.faceOf x ∈ U → M.faceOf y ∉ U →
        M.vertOf x ≠ M.vertOf y ∧ ¬ M.toSimpleGraph.Adj (M.vertOf x) (M.vertOf y)) := by
  let C_raw : Finset D := Finset.univ.image c
  let idx : D ≃ Fin (Fintype.card D) := Fintype.equivFin D
  let dirFn : D → Bool := fun x =>
    if x ∈ C_raw then true
    else if M.α x ∈ C_raw then false
    else decide (idx x < idx (M.α x))
  have hdir_α : ∀ x : D, dirFn (M.α x) = !dirFn x := fun x => by
    dsimp only [dirFn]
    by_cases hx : x ∈ C_raw
    · have hαx : M.α x ∉ C_raw := fun h => by
        rcases Finset.mem_image.mp hx with ⟨i, _, hi⟩
        rcases Finset.mem_image.mp h with ⟨j, _, hj⟩
        exact hc_no_opp j i (hj.trans (by rw [← hi]))
      simp [hx, hαx, M.α_invol]
    · by_cases hαx : M.α x ∈ C_raw
      · simp [hx, hαx]
      · simp only [hx, hαx, M.α_invol, ↓reduceIte]
        have hne : idx x ≠ idx (M.α x) := fun h => M.α_ne x (idx.injective h).symm
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [hlt, not_lt.mpr (le_of_lt hlt)]
        · simp [hgt, not_lt.mpr (le_of_lt hgt)]
  let M_or : OrientedCombMap D := { toCombMap := M, dir := dirFn, dir_α := hdir_α }
  have hc_dir : ∀ k : Fin m, M_or.dir (c k) = true := fun k => by
    change dirFn (c k) = true
    simp [dirFn, C_raw]
  let cycFwd : Fin m → M_or.FwdDarts := fun k => ⟨c k, hc_dir k⟩
  let C : Finset M_or.FwdDarts := Finset.univ.image cycFwd
  have hC_ne : C.Nonempty := ⟨cycFwd ⟨0, by omega⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have hout_eq : ∀ k : Fin m, C.filter (fun e => M_or.src e = M.vertOf (c k)) = {cycFwd k} := fun k => by
    ext e
    simp only [C, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, hsrc⟩; exact congrArg cycFwd (hc_inj hsrc)
    · rintro rfl; exact ⟨⟨k, rfl⟩, rfl⟩
  have hin_eq : ∀ k : Fin m, C.filter (fun e => M_or.tgt e = M.vertOf (c k)) =
      {cycFwd ⟨(k.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩} := fun k => by
    let p : Fin m := ⟨(k.val + m - 1) % m, Nat.mod_lt _ (by omega)⟩
    have hp_next : (⟨(p.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k :=
      (cyclicPrevEquiv hm).left_inv k
    ext e
    simp only [C, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨j, rfl⟩, htgt⟩
      have hj : (⟨(j.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k :=
        hc_inj ((hc_step j).symm.trans htgt)
      have hjp : j = p := by
        have h1 := congrArg (cyclicPrevEquiv hm) hj
        simpa [cyclicPrevEquiv, p] using ((cyclicPrevEquiv hm).right_inv j).symm.trans h1
      exact congrArg cycFwd hjp
    · rintro rfl
      refine ⟨⟨p, rfl⟩, ?_⟩
      change M.vertOf (M.α (c p)) = M.vertOf (c k)
      rw [hc_step p, hp_next]
  have hC_dicyc : M_or.IsDicycle C := by
    refine ⟨hC_ne, fun v => ?_⟩
    by_cases hv : ∃ k : Fin m, M.vertOf (c k) = v
    · rcases hv with ⟨k, rfl⟩
      unfold OrientedCombMap.outDegC OrientedCombMap.inDegC
      rw [hout_eq k, hin_eq k, Finset.card_singleton, Finset.card_singleton]
    · push Not at hv
      have h1 : C.filter (fun e => M_or.src e = v) = ∅ := by
        ext e
        simp only [C, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨k, rfl⟩, hsrc⟩; exact hv k hsrc
      have h2 : C.filter (fun e => M_or.tgt e = v) = ∅ := by
        ext e
        simp only [C, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨k, rfl⟩, htgt⟩
        exact hv ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩ ((hc_step k).symm.trans htgt)
      unfold OrientedCombMap.outDegC OrientedCombMap.inDegC
      rw [h1, h2]
  have hC_out1 : ∀ v : M.Vertex, M_or.outDegC C v ≤ 1 := fun v => by
    by_cases hv : ∃ k : Fin m, M.vertOf (c k) = v
    · rcases hv with ⟨k, rfl⟩
      unfold OrientedCombMap.outDegC
      rw [hout_eq k]; simp
    · push Not at hv
      have h1 : C.filter (fun e => M_or.src e = v) = ∅ := by
        ext e
        simp only [C, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨⟨k, rfl⟩, hsrc⟩; exact hv k hsrc
      unfold OrientedCombMap.outDegC
      rw [h1]; simp
  have hC_min : ∀ C' : Finset M_or.FwdDarts, C' ⊆ C → M_or.IsDicycle C' → C' = C := by
    intro C' hsub ⟨hC'ne, hC'bal⟩
    obtain ⟨e₀, he₀C'⟩ := hC'ne
    obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp (hsub he₀C')
    have hreach : ∀ t : ℕ, cycFwd ⟨(k₀.val + t) % m, Nat.mod_lt _ (by omega)⟩ ∈ C' := fun t => by
      induction t with
      | zero =>
        have h0 : (⟨(k₀.val + 0) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = k₀ :=
          Fin.ext (by simp [Nat.mod_eq_of_lt k₀.2])
        rw [h0, hk₀]; exact he₀C'
      | succ t iht =>
        let kt : Fin m := ⟨(k₀.val + t) % m, Nat.mod_lt _ (by omega)⟩
        let kn : Fin m := ⟨(k₀.val + (t + 1)) % m, Nat.mod_lt _ (by omega)⟩
        have hstep_idx : (⟨(kt.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = kn := by
          apply Fin.ext; dsimp only [kt, kn]; rw [Nat.mod_add_mod, add_assoc]
        have hin_pos : 0 < M_or.inDegC C' (M.vertOf (c kn)) := Finset.card_pos.mpr
          ⟨cycFwd kt, Finset.mem_filter.mpr
            ⟨iht, (hc_step kt).trans (congrArg (fun z => M.vertOf (c z)) hstep_idx)⟩⟩
        have hout_pos : 0 < M_or.outDegC C' (M.vertOf (c kn)) := by rw [hC'bal]; exact hin_pos
        obtain ⟨e', he'⟩ := Finset.card_pos.mp hout_pos
        rcases Finset.mem_filter.mp he' with ⟨he'C', he'src⟩
        have he'_mem : e' ∈ C.filter (fun e => M_or.src e = M.vertOf (c kn)) :=
          Finset.mem_filter.mpr ⟨hsub he'C', he'src⟩
        rw [hout_eq kn, Finset.mem_singleton] at he'_mem
        rwa [← he'_mem]
    refine Finset.Subset.antisymm hsub fun e he => ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp he
    have hr := hreach ((j.val + m - k₀.val) % m)
    have hj_eq : (⟨(k₀.val + (j.val + m - k₀.val) % m) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j := by
      apply Fin.ext; dsimp only
      have hk0 := k₀.2; have hj := j.2
      rw [Nat.add_mod_mod, show k₀.val + (j.val + m - k₀.val) = j.val + m by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hj]
    rwa [hj_eq] at hr
  obtain ⟨U, hU_shore, hU_out⟩ :=
    M_or.exists_dual_dicut_of_simple_dicycle hconn hP ⟨hC_dicyc, hC_out1, hC_min⟩
  have hcyc_side : ∀ k : Fin m, M.faceOf (c k) ∈ U ∧ M.faceOf (M.α (c k)) ∉ U := fun k => by
    have hmem : cycFwd k ∈ M_or.dualOutDarts U := by
      rw [hU_out]; exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    exact (Finset.mem_filter.mp hmem).2
  have hwall : ∀ x : D, (∀ k : Fin m, x ≠ c k) → (∀ k : Fin m, M.α x ≠ c k) →
      (M.faceOf x ∈ U ↔ M.faceOf (M.α x) ∈ U) := by
    intro x hx hαx
    have hfwd_wall : ∀ e : M_or.FwdDarts, (∀ k : Fin m, e.1 ≠ c k) →
        (M.faceOf e.1 ∈ U ↔ M.faceOf (M.α e.1) ∈ U) := fun e he => by
      have hnot_out : e ∉ M_or.dualOutDarts U := by
        rw [hU_out]; intro hm
        rcases Finset.mem_image.mp hm with ⟨k, _, hk⟩
        exact he k (congrArg Subtype.val hk.symm)
      have hnot_in : e ∉ M_or.dualInDarts U := by rw [hU_shore.2.2]; exact Finset.notMem_empty e
      simp only [OrientedCombMap.dualOutDarts, OrientedCombMap.dualInDarts,
        Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hnot_out hnot_in
      exact ⟨hnot_out, fun hα => by by_contra hxU; exact hnot_in hxU hα⟩
    cases hd : M_or.dir x
    · have hα_dir : M_or.dir (M.α x) = true := by rw [M_or.dir_α, hd]; rfl
      have h := hfwd_wall ⟨M.α x, hα_dir⟩ hαx
      simpa [M.α_invol] using h.symm
    · exact hfwd_wall ⟨x, hd⟩ hx
  have hnot_C : ∀ x : D, (∀ k : Fin m, M.vertOf x ≠ M.vertOf (c k)) →
      (∀ k : Fin m, x ≠ c k) ∧ (∀ k : Fin m, M.α x ≠ c k) := fun x hx =>
    ⟨fun k h => hx k (congrArg M.vertOf h),
     fun k h => hx ⟨(k.val + 1) % m, Nat.mod_lt _ (by omega)⟩
       ((congrArg M.vertOf (by rw [← M.α_invol x, h])).trans (hc_step k))⟩
  have hrot : ∀ x y : D, M.vertOf x = M.vertOf y →
      (∀ k : Fin m, M.vertOf x ≠ M.vertOf (c k)) →
      (M.faceOf x ∈ U ↔ M.faceOf y ∈ U) := by
    intro x y hxy hxnot
    obtain ⟨r, hr⟩ := (sameCycle_iff_exists_nat_pow M.σ x y).mp (orbitOf_eq_iff.mp hxy)
    subst hr; clear hxy
    induction r with
    | zero => simp
    | succ r ihr =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      let z := (M.σ ^ r) x
      have hz_vert : M.vertOf z = M.vertOf x :=
        orbitOf_eq_iff.mpr ((sameCycle_iff_exists_nat_pow M.σ x z).mpr ⟨r, rfl⟩).symm
      have hzσ_vert : M.vertOf (M.σ z) = M.vertOf x := (M.vertOf_σ z).trans hz_vert
      have hnc := hnot_C (M.σ z) (fun k => hzσ_vert.symm ▸ hxnot k)
      have hstep : M.faceOf (M.σ z) ∈ U ↔ M.faceOf z ∈ U := by
        rw [hwall (M.σ z) hnc.1 hnc.2, M.faceOf_α_σ z]
      exact ihr.trans hstep.symm
  refine ⟨U, hcyc_side, hwall, hrot,
    fun x y hxnot hynot hxU hyU =>
      ⟨fun hveq => hyU ((hrot x y hveq hxnot).mp hxU), ?_⟩⟩
  rintro ⟨_, d, hdx, hdy⟩
  have hd_in : M.faceOf d ∈ U := (hrot x d hdx.symm hxnot).mp hxU
  have hnc := hnot_C d (fun k => hdx.symm ▸ hxnot k)
  have hαd_in : M.faceOf (M.α d) ∈ U := (hwall d hnc.1 hnc.2).mp hd_in
  exact hyU ((hrot (M.α d) y hdy (fun k => hdy.symm ▸ hynot k)).mp hαd_in)

end PlanarReducibility

end DATG.Core.Discharging

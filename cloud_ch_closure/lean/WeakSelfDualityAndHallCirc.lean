/-
Copyright (c) 2027 Directed Arithmetic Tensor Geometry (DATG) Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: DATG Project
-/
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Weak Self-Duality (`Weak-SD`), SCC-Isolation, Transpose Duality, and `Hall-Circ` Independence

This self-contained, pure-Mathlib Lean 4.35.0 module formalizes all Wave-4 Mission 3 verdicts
and structural theorems across six sections:

1. **Self-Dual Supply-Demand Balance & Instant All-`q` Weak-SD Obstruction:**
   - `WeakSelfDualityAndHallCirc.selfDual_supply_eq_demand` and
     `WeakSelfDualityAndHallCirc.selfDual_univCFZ_nested_chain_eq`: exact supply-demand balance
     and all-`q` nested-chain identity
     `∑ i, w i * univCFZRow A.rel w (uniformNestedZ A q) i = (1 / (q - 1)) * ∑ i, w i * f_q({i})`.
   - `WeakSelfDualityAndHallCirc.weakSD_obstruction_of_pos_singleton` and
     `WeakSelfDualityAndHallCirc.weakSD_obstruction_M_of_pos_singleton`: any strictly positive
     `Weak q A w` instance with even one vertex `i₀` satisfying `f_q({i₀}) > 0` refutes
     `w / W ∈ P_univ(A, w)` (and for `q = 3`, refutes `w / W` closing `Statement (M)`).

2. **All-`q` SC Doubly-Weak + `Hall-Circ` Refutation Family `G_{q+2} = C_{q+1}[1^q, T_2]`:**
   - For every `q ≥ 3`, `gq2 q` on `Fin (q + 2)` with `w = [2^q, 1, 1]` is strongly connected,
     has directed girth `> q`, satisfies `DoublyWeak q` and `HallCirc`, yet fails `Weak-SD`
     via the 1-arc compatible relation `B = Δ ∪ {(u, v)}` with `∑ i, w i * cfzRow = +1 > 0`.

3. **Prime SC Tight-Singleton `M_3 w = 0` Refutation (`A6_31` on `Fin 6`):**
   - `a6_31` with `w = ![2, 4, 4, 3, 1, 2]` is `C_3`-free, strongly connected, prime,
     `Weak 3`, satisfies `M_3 w = 0` identically and `HallCirc`, yet `w / W` fails BOTH
     `P_univ` (1-arc `{(4, 3)}`, `+1 > 0`) and `Statement (M)` (1-arc `{(4, 0)}`, `+1 > 0`).

4. **Unconditional SCC-Isolation Theorem & Sharpness Witness `C4_src0`:**
   - `WeakSelfDualityAndHallCirc.scc_isolation_of_selfDual_univCFZ`: for ALL reflexive `A` and
     ALL `w > 0`, `w / W ∈ P_univ(A, w)` forces zero arcs from `V \ S` into every out-closed
     subset `S`, hence every weakly connected component is strongly connected.
   - `WeakSelfDualityAndHallCirc.c4Src0_sharpness_witness`: unweighted `C4_src0` on `Fin 5`
     has `Weak 3`, `M_3 w = 0`, `w / W ∉ P_univ`, yet `w / W` closes `Statement (M)`.

5. **Exact Transpose-Weight Duality for `Statement (M)` (and `P_univ`):**
   - `WeakSelfDualityAndHallCirc.shell_bijection_transpose`,
     `WeakSelfDualityAndHallCirc.statementM_transpose_sum_eq`, and
     `WeakSelfDualityAndHallCirc.statementM_transpose_duality`: exact pointwise identity
     `∑ i, p i * payoff A w z i = ∑ i, w i * payoff A.transpose p (z ∘ Prod.swap) i` for
     all `C_3`-free `A`.

6. **Exact Two-Way Independence Between `w / W ∈ P_univ(A, w)` and `Hall-Circ(A, w)`:**
   - `WeakSelfDualityAndHallCirc.w_in_Puniv_not_implies_hallCirc`: certified on `C_3`
     (`w = ![2, 1, 1]`) and unweighted SC `C_3`-free `A5_1 = C_4[1, 1, I_2, 1]`.
   - `WeakSelfDualityAndHallCirc.hallCirc_not_implies_w_in_Puniv_or_M`: certified on
     unweighted SC `C_3`-free `A5_2 = C_4[1, 1, 1, T_2]` and the all-`q` family `G_{q+2}`.
-/

namespace WeakSelfDualityAndHallCirc

open Finset
open scoped BigOperators

/-! ## Section 1: Core Definitions, Self-Dual Balance & Instant All-`q` Obstruction -/

section CoreAndObstruction

/-- A reflexive binary relation on a vertex type `V`. -/
structure ReflRel (V : Type*) where
  /-- The underlying binary relation. -/
  rel : V → V → Prop
  /-- Reflexivity: every vertex relates to itself. -/
  refl : ∀ v : V, rel v v

/-- The transpose (converse) of a reflexive relation. -/
def ReflRel.transpose {V : Type*} (A : ReflRel V) : ReflRel V where
  rel u v := A.rel v u
  refl v := A.refl v

/-- Compatibility of a reflexive relation `B` with `A`: `B` is reflexive and `A ∩ Bᵀ ⊆ Δ`. -/
def IsCompat {V : Type*} (A B : V → V → Prop) : Prop :=
  (∀ v : V, B v v) ∧ ∀ u v : V, A u v → B v u → u = v

/-- Composition `R₁ ∘ R₂` of two binary relations. -/
def relComp {V : Type*} (R₁ R₂ : V → V → Prop) (u v : V) : Prop :=
  ∃ x : V, R₁ u x ∧ R₂ x v

/-- The `k`-th relational power `A^k` of a binary relation `A`. -/
def relPow {V : Type*} (A : V → V → Prop) : ℕ → V → V → Prop
  | 0 => Eq
  | k + 1 => fun u v => ∃ x : V, relPow A k u x ∧ A x v

/-- Directed reachability `u ↝ v` in a reflexive relation `A`. -/
def Reachable {V : Type*} (A : ReflRel V) (u v : V) : Prop :=
  ∃ k : ℕ, relPow A.rel k u v

/-- Strong connectivity: every vertex can reach every other vertex. -/
def StronglyConnected {V : Type*} (A : ReflRel V) : Prop :=
  ∀ u v : V, Reachable A u v

/-- Directed girth strictly greater than `q`: no closed strict walk of length `1 ≤ m ≤ q`. -/
def HasDirectedGirthGt {V : Type*} (A : ReflRel V) (q : ℕ) : Prop :=
  ∀ (m : ℕ) (_ : NeZero m), m ≤ q →
    ¬ ∃ c : Fin m → V, ∀ t : Fin m, c t ≠ c (t + 1) ∧ A.rel (c t) (c (t + 1))

/-- `C_3`-freeness: every closed directed 3-walk collapses to a single vertex. -/
def IsC3Free {V : Type*} (A : ReflRel V) : Prop :=
  ∀ u v w : V, A.rel u v → A.rel v w → A.rel w u → u = v ∧ v = w

/-- Primality (module-freeness): `A` has no nontrivial module `M` with `2 ≤ |M| < |V|`. -/
def IsPrime {V : Type*} [Fintype V] (A : ReflRel V) : Prop :=
  ∀ M : Finset V, 2 ≤ M.card → M.card < Fintype.card V →
    ¬ (∀ u ∈ M, ∀ v ∈ M, ∀ x : V, x ∉ M →
      (A.rel u x ↔ A.rel v x) ∧ (A.rel x u ↔ A.rel x v))

open Classical in
/-- Strict out-neighborhood `{j ≠ i | R i j}` of `i` under relation `R`. -/
noncomputable def strictOut {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ R i j)

open Classical in
/-- Exact distance-`k` shell `N_k(i) = A^k(i) \ A^{k-1}(i)` (with `N_0(i) = {i}`). -/
noncomputable def shell {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (k : ℕ) (i : V) : Finset V :=
  match k with
  | 0 => {i}
  | m + 1 => Finset.univ.filter (fun u => relPow A (m + 1) i u ∧ ¬ relPow A m i u)

open Classical in
/-- Compatible out-neighbors of `i`: `{j ≠ i | ¬ A j i}`. -/
noncomputable def compatEdges {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ ¬ A j i)

open Classical in
/-- Set of all compatible directed pairs `E_compat(A) = {(a, b) | a ≠ b ∧ ¬ A b a}`. -/
noncomputable def compatPairs {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun e => e.1 ≠ e.2 ∧ ¬ A e.2 e.1)

open Classical in
/-- Set of non-arcs `N_non(A) = {(i, k) | ¬ A i k}` of a relation `A`. -/
noncomputable def nonArcs {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun ik => ¬ A ik.1 ik.2)

open Classical in
/-- Two-sided covering edge neighborhood `Γ^A_{i, k}` of a non-arc `(i, k)`. -/
noncomputable def univGamma {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i k : V) : Finset (V × V) :=
  (Finset.univ ×ˢ Finset.univ).filter (fun e =>
    e.1 ≠ e.2 ∧ ¬ A e.2 e.1 ∧ ((A i e.1 ∧ e.2 = k) ∨ (e.1 = i ∧ A e.2 k)))

open Classical in
/-- Universal Coupled CFZ fractional row payoff at vertex `i`. -/
noncomputable def univCFZRow {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ compatEdges A i, w j * z (i, j)) -
    ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k),
      w k * (if h : (univGamma A i k).Nonempty then (univGamma A i k).sup' h z else 0)

open Classical in
/-- Binary indicator `1_{B°}` of the strict edges of a relation `B`. -/
noncomputable def indicatorB {V : Type*} (B : V → V → Prop) (e : V × V) : ℝ :=
  if e.1 ≠ e.2 ∧ B e.1 e.2 then (1 : ℝ) else 0

open Classical in
/-- Binary CFZ row payoff `w(B°(i)) - w(((AB ∪ BA) \ A)(i))` for a compatible relation `B`. -/
noncomputable def cfzRow {V : Type*} [Fintype V] [DecidableEq V]
    (A B : V → V → Prop) (w : V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ strictOut B i, w j) -
    ∑ k ∈ Finset.univ.filter (fun k => ¬ A i k ∧ (relComp A B i k ∨ relComp B A i k)), w k

/-- Membership `p ∈ P_univ(A, w)` in the fractional universal CFZ dual cone:
every `z ∈ [0, 1]^{V×V}` has nonpositive `p`-weighted `univCFZRow` sum. -/
def InPUniv {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ) : Prop :=
  ∀ z : V × V → ℝ, (∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1) →
    ∑ i : V, p i * univCFZRow A.rel w z i ≤ 0

/-- Binary universal CFZ dual condition: every compatible reflexive `B` has nonpositive
`p`-weighted `cfzRow` sum. -/
def BinaryPUniv {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ) : Prop :=
  ∀ B : V → V → Prop, IsCompat A.rel B → ∑ i : V, p i * cfzRow A.rel B w i ≤ 0

/-- A bipartite Hall-flow certificate `f` for `(A, w, p)` on the covering graph `Γ^A`. -/
structure HallFlowCert {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ) where
  /-- Nonnegative flow from supply non-arc `(i, k)` to demand compatible edge `(a, b)`. -/
  f : (V × V) → (V × V) → ℝ
  /-- Every flow value is nonnegative. -/
  f_nonneg : ∀ ik e : V × V, 0 ≤ f ik e
  /-- Supply bound at every non-arc `(i, k)`. -/
  supply_le : ∀ i k : V, ¬ A.rel i k →
    ∑ e ∈ univGamma A.rel i k, f (i, k) e ≤ p i * w k
  /-- Demand satisfaction at every compatible edge `(a, b)`. -/
  demand_ge : ∀ a b : V, a ≠ b → ¬ A.rel b a →
    p a * w b ≤
      ∑ ik ∈ (nonArcs A.rel).filter (fun ik => (a, b) ∈ univGamma A.rel ik.1 ik.2),
        f ik (a, b)

open Classical in
/-- Strict distance-1 out-neighborhood `N_i = A°(i)`. -/
noncomputable def N {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ A.rel i j)

open Classical in
/-- Strict distance-2 shell `S_i = (A^2)°(i) \ A°(i)`. -/
noncomputable def S {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (i : V) : Finset V :=
  Finset.univ.filter (fun j => j ≠ i ∧ ¬ A.rel i j ∧ ∃ u ∈ N A i, A.rel u j)

open Classical in
/-- Strict distance-3 shell `T_i = (A^3)°(i) \ (A^2)°(i)`. -/
noncomputable def T {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (i : V) : Finset V :=
  Finset.univ.filter (fun k => k ≠ i ∧ k ∉ N A i ∧ k ∉ S A i ∧ ∃ j ∈ S A i, A.rel j k)

open Classical in
/-- Two-sided covering `S`-edge set `Γ_{i, k}` for `k ∈ T_i` in Statement `(M)`. -/
noncomputable def Gamma {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (i k : V) : Finset (V × V) :=
  ((S A i).filter (fun j => A.rel j k)).image (fun j => (i, j)) ∪
    ((N A i).filter (fun j => k ∈ S A j)).image (fun j => (j, k))

/-- Statement `(M)` concave piecewise-linear fractional row payoff. -/
noncomputable def payoff {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) (z : V × V → ℝ) (i : V) : ℝ :=
  (∑ j ∈ N A i, w j) - (∑ j ∈ S A i, w j) + (∑ j ∈ S A i, w j * z (i, j)) -
    ∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z else 0)

/-- Dual closure of Statement `(M)` by row weighting `p`: every `z ∈ [0, 1]^{V×V}` has
nonpositive `p`-weighted `payoff` sum. -/
def ClosesM {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ) : Prop :=
  ∀ z : V × V → ℝ, (∀ e : V × V, 0 ≤ z e ∧ z e ≤ 1) →
    ∑ i : V, p i * payoff A w z i ≤ 0

open Classical in
/-- Strict 1-step out-boundary `XA \ X` of a vertex subset `X`. -/
noncomputable def outBdry {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (X : Finset V) : Finset V :=
  Finset.univ.filter (fun y => y ∉ X ∧ ∃ x ∈ X, A.rel x y)

open Classical in
/-- Strict `q`-step out-boundary `XA^q \ X` of a vertex subset `X`. -/
noncomputable def powBdry {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (A : ReflRel V) (X : Finset V) : Finset V :=
  Finset.univ.filter (fun y => y ∉ X ∧ ∃ x ∈ X, relPow A.rel q x y)

/-- The `q`-weakness margin `f_q(X) = q * w(XA \ X) - w(XA^q \ X)`. -/
noncomputable def weakMargin {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (A : ReflRel V) (w : V → ℝ) (X : Finset V) : ℝ :=
  (q : ℝ) * (∑ y ∈ outBdry A X, w y) - ∑ y ∈ powBdry q A X, w y

/-- `Weak(q, A, w)`: every subset `X ⊆ V` satisfies `f_q(X) ≥ 0`. -/
def Weak {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (A : ReflRel V) (w : V → ℝ) : Prop :=
  ∀ X : Finset V, 0 ≤ weakMargin q A w X

/-- `DoublyWeak(q, A, w)`: both `(A, w)` and `(Aᵀ, w)` satisfy `Weak(q)`. -/
def DoublyWeak {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (A : ReflRel V) (w : V → ℝ) : Prop :=
  Weak q A w ∧ Weak q A.transpose w

open Classical in
/-- Strict out-image `Z A° = {v | ∃ u ∈ Z, u ≠ v ∧ A u v}` of a subset `Z`. -/
noncomputable def strictImg {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (Z : Finset V) : Finset V :=
  Finset.univ.filter (fun v => ∃ u ∈ Z, u ≠ v ∧ A.rel u v)

/-- `Hall-Circ(A, w)`: Hall's circulation condition `w(Z) ≤ w(Z A°)` for all `Z ⊆ V`. -/
def HallCirc {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) : Prop :=
  ∀ Z : Finset V, ∑ u ∈ Z, w u ≤ ∑ v ∈ strictImg A Z, w v

/-- Existence of a nonnegative Eulerian circulation on strict arcs of `A` with marginals `w`. -/
def HasEulerCirc {V : Type*} [Fintype V]
    (A : ReflRel V) (w : V → ℝ) : Prop :=
  ∃ c : V → V → ℝ,
    (∀ u v, 0 ≤ c u v) ∧
    (∀ u v, ¬ (u ≠ v ∧ A.rel u v) → c u v = 0) ∧
    (∀ u, ∑ v : V, c u v = w u) ∧
    (∀ v, ∑ u : V, c u v = w v)

/-- The nested-chain fractional vector `z^(α)(u, v) = ∑_{r : Fin (q - 1)} α_r 1_{A^{r+1}}(u, v)`. -/
noncomputable def nestedChainZ {V : Type*} (A : V → V → Prop) (q : ℕ)
    (α : Fin (q - 1) → ℝ) (e : V × V) : ℝ :=
  open Classical in
  ∑ r : Fin (q - 1), α r * (if relPow A (r.1 + 1) e.1 e.2 then (1 : ℝ) else 0)

/-- The uniform nested-chain vector `z^(q) = nestedChainZ A q (fun _ => 1 / (q - 1))`. -/
noncomputable def uniformNestedZ {V : Type*} (A : ReflRel V) (q : ℕ) : V × V → ℝ :=
  nestedChainZ A.rel q (fun _ => (1 : ℝ) / ((q : ℝ) - 1))

/-! ### Basic Relational, Membership, Bridge, and Sufficiency Lemmas -/

private lemma mem_strictOut {V : Type*} [Fintype V] [DecidableEq V]
    {R : V → V → Prop} {i j : V} :
    j ∈ strictOut R i ↔ j ≠ i ∧ R i j := by
  classical simp [strictOut]

private lemma mem_outBdry {V : Type*} [Fintype V] [DecidableEq V]
    {A : ReflRel V} {X : Finset V} {y : V} :
    y ∈ outBdry A X ↔ y ∉ X ∧ ∃ x ∈ X, A.rel x y := by
  classical simp [outBdry]

private lemma mem_powBdry {V : Type*} [Fintype V] [DecidableEq V]
    {q : ℕ} {A : ReflRel V} {X : Finset V} {y : V} :
    y ∈ powBdry q A X ↔ y ∉ X ∧ ∃ x ∈ X, relPow A.rel q x y := by
  classical simp [powBdry]

private lemma mem_strictImg {V : Type*} [Fintype V] [DecidableEq V]
    {A : ReflRel V} {Z : Finset V} {v : V} :
    v ∈ strictImg A Z ↔ ∃ u ∈ Z, u ≠ v ∧ A.rel u v := by
  classical simp [strictImg]

private lemma mem_nonArcs {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → Prop} {ik : V × V} :
    ik ∈ nonArcs A ↔ ¬ A ik.1 ik.2 := by
  classical simp [nonArcs]

private lemma mem_univGamma {V : Type*} [Fintype V] [DecidableEq V]
    {A : V → V → Prop} {i k : V} {e : V × V} :
    e ∈ univGamma A i k ↔
      e.1 ≠ e.2 ∧ ¬ A e.2 e.1 ∧ ((A i e.1 ∧ e.2 = k) ∨ (e.1 = i ∧ A e.2 k)) := by
  classical simp [univGamma]

private lemma mem_N {V : Type*} [Fintype V] [DecidableEq V]
    {A : ReflRel V} {i j : V} :
    j ∈ N A i ↔ j ≠ i ∧ A.rel i j := by
  classical simp [N]

private lemma mem_S {V : Type*} [Fintype V] [DecidableEq V]
    {A : ReflRel V} {i j : V} :
    j ∈ S A i ↔ j ≠ i ∧ ¬ A.rel i j ∧ ∃ u ∈ N A i, A.rel u j := by
  classical simp [S]

private lemma mem_T {V : Type*} [Fintype V] [DecidableEq V]
    {A : ReflRel V} {i k : V} :
    k ∈ T A i ↔ k ≠ i ∧ k ∉ N A i ∧ k ∉ S A i ∧ ∃ j ∈ S A i, A.rel j k := by
  classical simp [T]

private lemma mem_Gamma {V : Type*} [Fintype V] [DecidableEq V]
    {A : ReflRel V} {i k : V} {e : V × V} :
    e ∈ Gamma A i k ↔
      (∃ j ∈ S A i, A.rel j k ∧ (i, j) = e) ∨ (∃ u ∈ N A i, k ∈ S A u ∧ (u, k) = e) := by
  classical simp [Gamma, and_assoc]

private lemma sum_eq_sum_ite_mem {V : Type*} [Fintype V]
    (s : Finset V) (f : V → ℝ) (P : V → Prop) [DecidablePred P]
    (hiff : ∀ x : V, x ∈ s ↔ P x) :
    ∑ x ∈ s, f x = ∑ x : V, if P x then f x else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp [hiff x]

private lemma relPow_refl {V : Type*} (A : ReflRel V) : ∀ k : ℕ, ∀ u : V, relPow A.rel k u u
  | 0, _ => rfl
  | k + 1, u => ⟨u, relPow_refl A k u, A.refl u⟩

private lemma relPow_one_iff {V : Type*} (A : V → V → Prop) (u v : V) :
    relPow A 1 u v ↔ A u v := by
  constructor
  · rintro ⟨x, rfl, h⟩
    exact h
  · intro h
    exact ⟨u, rfl, h⟩

private lemma relPow_mono {V : Type*} (A : ReflRel V) {k m : ℕ} (hkm : k ≤ m) {u v : V}
    (h : relPow A.rel k u v) : relPow A.rel m u v := by
  induction hkm with
  | refl => exact h
  | step _ ih => exact ⟨v, ih, A.refl v⟩

private lemma relPow_add {V : Type*} (A : V → V → Prop) (a : ℕ) :
    ∀ b : ℕ, ∀ u v : V,
      relPow A (a + b) u v ↔ ∃ x : V, relPow A a u x ∧ relPow A b x v
  | 0, u, v => by
    simp only [Nat.add_zero, relPow]
    exact ⟨fun h => ⟨v, h, rfl⟩, fun ⟨x, hx, hxv⟩ => hxv ▸ hx⟩
  | b + 1, u, v => by
    change (∃ y : V, relPow A (a + b) u y ∧ A y v) ↔
      ∃ x : V, relPow A a u x ∧ ∃ y : V, relPow A b x y ∧ A y v
    constructor
    · rintro ⟨y, hy, hyv⟩
      obtain ⟨x, hux, hxy⟩ := (relPow_add A a b u y).mp hy
      exact ⟨x, hux, y, hxy, hyv⟩
    · rintro ⟨x, hux, y, hxy, hyv⟩
      exact ⟨y, (relPow_add A a b u y).mpr ⟨x, hux, hxy⟩, hyv⟩

private lemma relPow_succ_left {V : Type*} (A : V → V → Prop) (k : ℕ) (u v : V) :
    relPow A (k + 1) u v ↔ ∃ x : V, A u x ∧ relPow A k x v := by
  have h := relPow_add A 1 k u v
  rw [Nat.add_comm] at h
  rw [h]
  simp only [relPow_one_iff]

private lemma reachable_refl {V : Type*} (A : ReflRel V) (u : V) : Reachable A u u :=
  ⟨0, rfl⟩

private lemma reachable_trans {V : Type*} (A : ReflRel V) {u v w : V}
    (h1 : Reachable A u v) (h2 : Reachable A v w) : Reachable A u w := by
  rcases h1 with ⟨k₁, hk₁⟩
  rcases h2 with ⟨k₂, hk₂⟩
  exact ⟨k₁ + k₂, (relPow_add A.rel k₁ k₂ u w).mpr ⟨v, hk₁, hk₂⟩⟩

private lemma isC3Free_antisymm {V : Type*} {A : ReflRel V} (hC3 : IsC3Free A)
    {u v : V} (huv : A.rel u v) (hvu : A.rel v u) : u = v :=
  (hC3 u v u huv hvu (A.refl u)).1

private lemma isC3Free_transpose {V : Type*} {A : ReflRel V} (hC3 : IsC3Free A) :
    IsC3Free A.transpose := by
  intro u v w huv hvw hwu
  have h := hC3 w v u hvw huv hwu
  exact ⟨h.2.symm, h.1.symm⟩

private lemma nonneg_dite_sup' {α : Type*} {s : Finset α} {z : α → ℝ} (hz : ∀ e, 0 ≤ z e) :
    0 ≤ if h : s.Nonempty then s.sup' h z else 0 := by
  by_cases hne : s.Nonempty
  · rw [dite_eq_left hne]
    obtain ⟨e, he⟩ := hne
    exact le_trans (hz e) (Finset.le_sup' z he)
  · rw [dite_eq_right hne]

private lemma le_dite_sup' {α : Type*} {s : Finset α} {z : α → ℝ} {e : α} (he : e ∈ s) :
    z e ≤ if h : s.Nonempty then s.sup' h z else 0 := by
  have hne : s.Nonempty := ⟨e, he⟩
  rw [dite_eq_left hne]
  exact Finset.le_sup' z he

private lemma indicatorB_mem_Icc {V : Type*} (B : V → V → Prop) (e : V × V) :
    0 ≤ indicatorB B e ∧ indicatorB B e ≤ 1 := by
  classical
  simp only [indicatorB]
  split_ifs <;> norm_num

open Classical in
private lemma dite_sup'_indicatorB {V : Type*} (G : Finset (V × V)) (B : V → V → Prop) :
    (if h : G.Nonempty then G.sup' h (indicatorB B) else 0) =
      if ∃ e ∈ G, e.1 ≠ e.2 ∧ B e.1 e.2 then (1 : ℝ) else 0 := by
  by_cases h1 : ∃ e ∈ G, e.1 ≠ e.2 ∧ B e.1 e.2
  · obtain ⟨e₀, he₀, hne, hB⟩ := h1
    have hG : G.Nonempty := ⟨e₀, he₀⟩
    rw [dite_eq_left hG, ite_eq_left ⟨e₀, he₀, hne, hB⟩]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le hG _ (fun e _ => (indicatorB_mem_Icc B e).2)
    · have hv : indicatorB B e₀ = 1 := by simp [indicatorB, hne, hB]
      exact hv ▸ Finset.le_sup' (indicatorB B) he₀
  · rw [ite_eq_right h1]
    by_cases hG : G.Nonempty
    · rw [dite_eq_left hG]
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le hG _ (fun e he => ?_)
        have hn : ¬ (e.1 ≠ e.2 ∧ B e.1 e.2) := fun h => h1 ⟨e, he, h⟩
        simp [indicatorB, hn]
      · obtain ⟨e₀, he₀⟩ := hG
        exact le_trans (indicatorB_mem_Icc B e₀).1 (Finset.le_sup' (indicatorB B) he₀)
    · rw [dite_eq_right hG]

/-- **Binary CFZ Bridge (`univCFZRow_indicator_eq_cfzRow`):** for any compatible reflexive
relation `B`, evaluating `univCFZRow` at `indicatorB B` equals `cfzRow A.rel B w i`. -/
theorem univCFZRow_indicator_eq_cfzRow {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) {B : V → V → Prop} (hB : IsCompat A.rel B) (w : V → ℝ) (i : V) :
    univCFZRow A.rel w (indicatorB B) i = cfzRow A.rel B w i := by
  classical
  simp only [univCFZRow, cfzRow]
  have hpos :
      ∑ j ∈ compatEdges A.rel i, w j * indicatorB B (i, j) =
        ∑ j ∈ strictOut B i, w j := by
    simp only [compatEdges, strictOut, indicatorB, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hji : j ≠ i
    · have hij : i ≠ j := hji.symm
      by_cases hBij : B i j
      · have hnAji : ¬ A.rel j i := fun hAji => hji (hB.2 j i hAji hBij)
        simp [hji, hij, hBij, hnAji]
      · simp [hji, hij, hBij]
    · simp [hji]
  have hneg :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          w k * (if h : (univGamma A.rel i k).Nonempty then
            (univGamma A.rel i k).sup' h (indicatorB B) else 0) =
        ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧
            (relComp A.rel B i k ∨ relComp B A.rel i k)), w k := by
    simp only [Finset.sum_filter]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hnik : ¬ A.rel i k
    · rw [ite_eq_left hnik, dite_sup'_indicatorB]
      have hiff :
          (∃ e ∈ univGamma A.rel i k, e.1 ≠ e.2 ∧ B e.1 e.2) ↔
            (relComp A.rel B i k ∨ relComp B A.rel i k) := by
        constructor
        · rintro ⟨⟨a, b⟩, he, _, hBab⟩
          have he' := mem_univGamma.mp he
          rcases he'.2.2 with ⟨hAia, rfl⟩ | ⟨rfl, hAbk⟩
          · exact Or.inl ⟨a, hAia, hBab⟩
          · exact Or.inr ⟨b, hBab, hAbk⟩
        · rintro (⟨a, hAia, hBak⟩ | ⟨b, hBib, hAbk⟩)
          · have hak : a ≠ k := by rintro rfl; exact hnik hAia
            have hnAka : ¬ A.rel k a := fun hAka => hak.symm (hB.2 k a hAka hBak)
            exact ⟨(a, k), mem_univGamma.mpr ⟨hak, hnAka, Or.inl ⟨hAia, rfl⟩⟩, hak, hBak⟩
          · have hib : i ≠ b := by rintro rfl; exact hnik hAbk
            have hnAbi : ¬ A.rel b i := fun hAbi => hib.symm (hB.2 b i hAbi hBib)
            exact ⟨(i, b), mem_univGamma.mpr ⟨hib, hnAbi, Or.inr ⟨rfl, hAbk⟩⟩, hib, hBib⟩
      by_cases hc : relComp A.rel B i k ∨ relComp B A.rel i k
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left ⟨hnik, hc⟩, mul_one]
      · rw [ite_eq_right (fun h => hc (hiff.mp h)), ite_eq_right (fun h => hc h.2), mul_zero]
    · simp [hnik]
  rw [hpos, hneg]

private lemma inPUniv_implies_binaryPUniv {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ) (h : InPUniv A w p) : BinaryPUniv A w p := by
  intro B hB
  have hz := h (indicatorB B) (indicatorB_mem_Icc B)
  have heq :
      ∑ i : V, p i * univCFZRow A.rel w (indicatorB B) i =
        ∑ i : V, p i * cfzRow A.rel B w i :=
    Finset.sum_congr rfl (fun i _ => by rw [univCFZRow_indicator_eq_cfzRow A hB w i])
  linarith

private lemma inPUniv_scale_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ) {c : ℝ} (hc : 0 < c) :
    InPUniv A w (fun i => p i / c) ↔ InPUniv A w p := by
  have hsum : ∀ z : V × V → ℝ,
      ∑ i : V, (p i / c) * univCFZRow A.rel w z i =
        (∑ i : V, p i * univCFZRow A.rel w z i) / c := by
    intro z
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  constructor
  · intro h z hz
    have hle := h z hz
    rw [hsum, div_le_iff₀ hc, zero_mul] at hle
    exact hle
  · intro h z hz
    rw [hsum]
    exact div_nonpos_of_nonpos_of_nonneg (h z hz) hc.le

private lemma closesM_scale_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ) {c : ℝ} (hc : 0 < c) :
    ClosesM A w (fun i => p i / c) ↔ ClosesM A w p := by
  have hsum : ∀ z : V × V → ℝ,
      ∑ i : V, (p i / c) * payoff A w z i =
        (∑ i : V, p i * payoff A w z i) / c := by
    intro z
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  constructor
  · intro h z hz
    have hle := h z hz
    rw [hsum, div_le_iff₀ hc, zero_mul] at hle
    exact hle
  · intro h z hz
    rw [hsum]
    exact div_nonpos_of_nonpos_of_nonneg (h z hz) hc.le

/-- **Hall-Flow Sufficiency (`hallFlowCert_implies_inPUniv`):** any `HallFlowCert A w p`
certifies `InPUniv A w p` (and hence `BinaryPUniv A w p`). -/
theorem hallFlowCert_implies_inPUniv {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w p : V → ℝ) (cert : HallFlowCert A w p) :
    InPUniv A w p := by
  classical
  intro z hz
  let M : V → V → ℝ := fun i k =>
    if h : (univGamma A.rel i k).Nonempty then (univGamma A.rel i k).sup' h z else 0
  have h_pos :
      ∑ i : V, p i * (∑ j ∈ compatEdges A.rel i, w j * z (i, j)) =
        ∑ e ∈ compatPairs A.rel, (p e.1 * w e.2) * z e := by
    calc
      ∑ i : V, p i * (∑ j ∈ compatEdges A.rel i, w j * z (i, j))
          = ∑ i : V, ∑ j : V,
              if j ≠ i ∧ ¬ A.rel j i then (p i * w j) * z (i, j) else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum, compatEdges, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs <;> ring
      _ = ∑ e ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
            if e.1 ≠ e.2 ∧ ¬ A.rel e.2 e.1 then (p e.1 * w e.2) * z e else 0 := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        by_cases hji : j ≠ i
        · have hij : i ≠ j := hji.symm
          simp [hji, hij]
        · have hij : ¬ i ≠ j := fun h => hji h.symm
          simp [hji, hij]
      _ = ∑ e ∈ compatPairs A.rel, (p e.1 * w e.2) * z e := by
        rw [compatPairs, Finset.sum_filter]
  have h_neg :
      ∑ i : V, p i * (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), w k * M i k) =
        ∑ ik ∈ nonArcs A.rel, (p ik.1 * w ik.2) * M ik.1 ik.2 := by
    calc
      ∑ i : V, p i * (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), w k * M i k)
          = ∑ i : V, ∑ k : V, if ¬ A.rel i k then (p i * w k) * M i k else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        split_ifs <;> ring
      _ = ∑ ik ∈ (Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V),
            if ¬ A.rel ik.1 ik.2 then (p ik.1 * w ik.2) * M ik.1 ik.2 else 0 := by
        rw [Finset.sum_product]
      _ = ∑ ik ∈ nonArcs A.rel, (p ik.1 * w ik.2) * M ik.1 ik.2 := by
        rw [nonArcs, Finset.sum_filter]
  have h_dem :
      ∑ e ∈ compatPairs A.rel, (p e.1 * w e.2) * z e ≤
        ∑ ik ∈ nonArcs A.rel, ∑ e ∈ univGamma A.rel ik.1 ik.2, cert.f ik e * z e := by
    calc
      ∑ e ∈ compatPairs A.rel, (p e.1 * w e.2) * z e
          ≤ ∑ e ∈ compatPairs A.rel,
              (∑ ik ∈ (nonArcs A.rel).filter (fun ik => e ∈ univGamma A.rel ik.1 ik.2),
                cert.f ik e) * z e := by
        refine Finset.sum_le_sum (fun e he => ?_)
        have he' := (Finset.mem_filter.mp he).2
        exact mul_le_mul_of_nonneg_right (cert.demand_ge e.1 e.2 he'.1 he'.2) (hz e).1
      _ = ∑ e ∈ compatPairs A.rel, ∑ ik ∈ nonArcs A.rel,
            if e ∈ univGamma A.rel ik.1 ik.2 then cert.f ik e * z e else 0 := by
        refine Finset.sum_congr rfl (fun e _ => ?_)
        rw [Finset.sum_mul, Finset.sum_filter]
      _ = ∑ ik ∈ nonArcs A.rel, ∑ e ∈ compatPairs A.rel,
            if e ∈ univGamma A.rel ik.1 ik.2 then cert.f ik e * z e else 0 := Finset.sum_comm
      _ = ∑ ik ∈ nonArcs A.rel, ∑ e ∈ univGamma A.rel ik.1 ik.2, cert.f ik e * z e := by
        refine Finset.sum_congr rfl (fun ik _ => ?_)
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext e
        simp only [Finset.mem_filter, compatPairs, univGamma, Finset.mem_product,
          Finset.mem_univ, true_and]
        tauto
  have h_sup :
      ∑ ik ∈ nonArcs A.rel, ∑ e ∈ univGamma A.rel ik.1 ik.2, cert.f ik e * z e ≤
        ∑ ik ∈ nonArcs A.rel, (p ik.1 * w ik.2) * M ik.1 ik.2 := by
    refine Finset.sum_le_sum (fun ik hik => ?_)
    have hnik : ¬ A.rel ik.1 ik.2 := (Finset.mem_filter.mp hik).2
    calc
      ∑ e ∈ univGamma A.rel ik.1 ik.2, cert.f ik e * z e
          ≤ ∑ e ∈ univGamma A.rel ik.1 ik.2, cert.f ik e * M ik.1 ik.2 := by
        refine Finset.sum_le_sum (fun e he => ?_)
        exact mul_le_mul_of_nonneg_left (le_dite_sup' he) (cert.f_nonneg ik e)
      _ = (∑ e ∈ univGamma A.rel ik.1 ik.2, cert.f ik e) * M ik.1 ik.2 :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ (p ik.1 * w ik.2) * M ik.1 ik.2 :=
        mul_le_mul_of_nonneg_right (cert.supply_le ik.1 ik.2 hnik)
          (nonneg_dite_sup' (fun e => (hz e).1))
  have h_expand :
      ∑ i : V, p i * univCFZRow A.rel w z i =
        (∑ i : V, p i * (∑ j ∈ compatEdges A.rel i, w j * z (i, j))) -
          ∑ i : V, p i * (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k), w k * M i k) := by
    simp only [univCFZRow, M, mul_sub, Finset.sum_sub_distrib]
  linarith

/-- **Eulerian Circulation Sufficiency (`hasEulerCirc_implies_hallCirc`):** any nonnegative
circulation on strict arcs of `A` with marginals `w` certifies `HallCirc A w`. -/
theorem hasEulerCirc_implies_hallCirc {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) (hc : HasEulerCirc A w) :
    HallCirc A w := by
  classical
  rcases hc with ⟨c, hc_nonneg, hc_supp, hc_out, hc_in⟩
  intro Z
  calc
    ∑ u ∈ Z, w u
        = ∑ u ∈ Z, ∑ v : V, c u v :=
      Finset.sum_congr rfl (fun u _ => (hc_out u).symm)
    _ = ∑ u ∈ Z, ∑ v ∈ strictImg A Z, c u v := by
      refine Finset.sum_congr rfl (fun u hu => ?_)
      symm
      refine Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => ?_)
      have hna : ¬ (u ≠ v ∧ A.rel u v) := fun h => hv (mem_strictImg.mpr ⟨u, hu, h⟩)
      exact hc_supp u v hna
    _ = ∑ v ∈ strictImg A Z, ∑ u ∈ Z, c u v := Finset.sum_comm
    _ ≤ ∑ v ∈ strictImg A Z, ∑ u : V, c u v := by
      refine Finset.sum_le_sum (fun v _ => ?_)
      exact Finset.sum_le_univ_sum_of_nonneg (fun u => hc_nonneg u v)
    _ = ∑ v ∈ strictImg A Z, w v :=
      Finset.sum_congr rfl (fun v _ => hc_in v)

/-- **Self-Dual Supply-Demand Balance (`selfDual_supply_eq_demand`):** for every finite
reflexive relation `A` and weight vector `w`, total compatible demand equals total non-arc
supply identically at `p = w`. -/
theorem selfDual_supply_eq_demand {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) :
    ∑ e ∈ compatPairs A.rel, w e.1 * w e.2 = ∑ ik ∈ nonArcs A.rel, w ik.1 * w ik.2 := by
  classical
  refine Finset.sum_equiv (Equiv.prodComm V V) ?_ ?_
  · intro e
    simp only [compatPairs, nonArcs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      true_and, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    exact ⟨fun h => h.2, fun h => ⟨fun heq => h (heq ▸ A.refl e.1), h⟩⟩
  · intro e _
    simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap]
    ring

/-! ### All-`q` Nested-Chain Identity and Instant Obstruction Lemma -/

private lemma nestedChainZ_mem_Icc {V : Type*} (A : V → V → Prop) (q : ℕ)
    (α : Fin (q - 1) → ℝ) (hα_nonneg : ∀ r : Fin (q - 1), 0 ≤ α r)
    (hα_sum : ∑ r : Fin (q - 1), α r = 1) (e : V × V) :
    0 ≤ nestedChainZ A q α e ∧ nestedChainZ A q α e ≤ 1 := by
  classical
  simp only [nestedChainZ]
  constructor
  · refine Finset.sum_nonneg (fun r _ => mul_nonneg (hα_nonneg r) ?_)
    split_ifs <;> norm_num
  · calc
      ∑ r : Fin (q - 1), α r * (if relPow A (r.1 + 1) e.1 e.2 then (1 : ℝ) else 0)
          ≤ ∑ r : Fin (q - 1), α r := by
        refine Finset.sum_le_sum (fun r _ => ?_)
        split_ifs
        · simp
        · simp [hα_nonneg r]
      _ = 1 := hα_sum

private lemma shell_one_eq_strictOut {V : Type*} [Fintype V] [DecidableEq V]
    (A : V → V → Prop) (i : V) :
    shell A 1 i = strictOut A i := by
  ext u
  simp only [shell, strictOut, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [relPow_one_iff]
  simp only [relPow]
  exact ⟨fun ⟨h1, h2⟩ => ⟨Ne.symm h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, Ne.symm h1⟩⟩

/-- **Exact All-`q` Nested-Chain Identity (`univCFZRow_nested_chain_eq`):**
for `q ≥ 2`, directed girth `> q`, and any simplex vector `α` on `Fin (q - 1)`,
`univCFZRow` evaluated at `nestedChainZ A.rel q α` equals the exact shell difference
`w(N_1(i)) - ∑ r, α r * w(N_{r+2}(i))`. -/
theorem univCFZRow_nested_chain_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (hgirth : IsCompat A.rel (relPow A.rel (q - 1)))
    (w : V → ℝ) (α : Fin (q - 1) → ℝ)
    (hα_nonneg : ∀ r : Fin (q - 1), 0 ≤ α r)
    (hα_sum : ∑ r : Fin (q - 1), α r = 1) (i : V) :
    univCFZRow A.rel w (nestedChainZ A.rel q α) i =
      (∑ j ∈ shell A.rel 1 i, w j) -
        ∑ r : Fin (q - 1), α r * ∑ k ∈ shell A.rel (r.1 + 2) i, w k := by
  classical
  have hfirst :
      ∑ j ∈ compatEdges A.rel i, w j * nestedChainZ A.rel q α (i, j) =
        ∑ r : Fin (q - 1), α r * ∑ j ∈ strictOut (relPow A.rel (r.1 + 1)) i, w j := by
    calc
      ∑ j ∈ compatEdges A.rel i, w j * nestedChainZ A.rel q α (i, j)
          = ∑ j ∈ compatEdges A.rel i,
              ∑ r : Fin (q - 1),
                α r * (if relPow A.rel (r.1 + 1) i j then w j else 0) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        simp only [nestedChainZ, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        split_ifs <;> ring
      _ = ∑ r : Fin (q - 1),
            ∑ j ∈ compatEdges A.rel i,
              α r * (if relPow A.rel (r.1 + 1) i j then w j else 0) := Finset.sum_comm
      _ = ∑ r : Fin (q - 1), α r * ∑ j ∈ strictOut (relPow A.rel (r.1 + 1)) i, w j := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [← Finset.mul_sum]
        congr 1
        simp only [compatEdges, strictOut, Finset.sum_filter]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases hji : j ≠ i
        · by_cases hr : relPow A.rel (r.1 + 1) i j
          · have hq1 : relPow A.rel (q - 1) i j := relPow_mono A (by omega) hr
            have hnAji : ¬ A.rel j i := fun hAji => hji (hgirth.2 j i hAji hq1)
            simp [hji, hr, hnAji]
          · simp [hji, hr]
        · simp [hji]
  have hsup :
      ∀ k : V, ¬ A.rel i k →
        (if h : (univGamma A.rel i k).Nonempty then
          (univGamma A.rel i k).sup' h (nestedChainZ A.rel q α) else 0) =
        ∑ r : Fin (q - 1), α r * (if relPow A.rel (r.1 + 2) i k then (1 : ℝ) else 0) := by
    intro k hnik
    let rhs : ℝ :=
      ∑ r : Fin (q - 1), α r * (if relPow A.rel (r.1 + 2) i k then (1 : ℝ) else 0)
    have hrhs_nonneg : 0 ≤ rhs := by
      refine Finset.sum_nonneg (fun r _ => mul_nonneg (hα_nonneg r) ?_)
      split_ifs <;> norm_num
    have hle :
        (if h : (univGamma A.rel i k).Nonempty then
          (univGamma A.rel i k).sup' h (nestedChainZ A.rel q α) else 0) ≤ rhs := by
      by_cases hne : (univGamma A.rel i k).Nonempty
      · rw [dite_eq_left hne]
        refine Finset.sup'_le hne _ (fun e he => ?_)
        have he' := mem_univGamma.mp he
        refine Finset.sum_le_sum (fun r _ => ?_)
        refine mul_le_mul_of_nonneg_left ?_ (hα_nonneg r)
        by_cases hr : relPow A.rel (r.1 + 1) e.1 e.2
        · have hr2 : relPow A.rel (r.1 + 2) i k := by
            rcases he'.2.2 with ⟨hAie, rfl⟩ | ⟨rfl, hAek⟩
            · exact (relPow_succ_left A.rel (r.1 + 1) i e.2).mpr ⟨e.1, hAie, hr⟩
            · exact ⟨e.2, hr, hAek⟩
          simp [hr, hr2]
        · split_ifs <;> norm_num
      · rw [dite_eq_right hne]
        exact hrhs_nonneg
    have hge :
        rhs ≤ if h : (univGamma A.rel i k).Nonempty then
          (univGamma A.rel i k).sup' h (nestedChainZ A.rel q α) else 0 := by
      by_cases hq_reach : relPow A.rel q i k
      · have hex : ∃ m : ℕ, relPow A.rel m i k := ⟨q, hq_reach⟩
        let m : ℕ := Nat.find hex
        have hm_reach : relPow A.rel m i k := Nat.find_spec hex
        have hm_le_q : m ≤ q := Nat.find_min' hex hq_reach
        have hm_ne_0 : m ≠ 0 := by
          intro h0
          rw [h0] at hm_reach
          exact hnik (hm_reach ▸ A.refl i)
        have hm_ne_1 : m ≠ 1 := by
          intro h1
          rw [h1, relPow_one_iff] at hm_reach
          exact hnik hm_reach
        have hm_eq : m = (m - 1) + 1 := by omega
        rw [hm_eq] at hm_reach
        obtain ⟨v, hiv, hvk⟩ := hm_reach
        have hiv_ne : i ≠ v := by rintro rfl; exact hnik hvk
        have hnAvi : ¬ A.rel v i := by
          intro hAvi
          have hvq : relPow A.rel (q - 1) i v := relPow_mono A (by omega) hiv
          exact hiv_ne.symm (hgirth.2 v i hAvi hvq)
        have he_mem : (i, v) ∈ univGamma A.rel i k :=
          mem_univGamma.mpr ⟨hiv_ne, hnAvi, Or.inr ⟨rfl, hvk⟩⟩
        have hrhs_le_iv : rhs ≤ nestedChainZ A.rel q α (i, v) := by
          refine Finset.sum_le_sum (fun r _ => ?_)
          refine mul_le_mul_of_nonneg_left ?_ (hα_nonneg r)
          by_cases hr2 : relPow A.rel (r.1 + 2) i k
          · have hm_le_r2 : m ≤ r.1 + 2 := Nat.find_min' hex hr2
            have hr1 : relPow A.rel (r.1 + 1) i v := relPow_mono A (by omega) hiv
            simp [hr2, hr1]
          · split_ifs <;> norm_num
        exact le_trans hrhs_le_iv (le_dite_sup' he_mem)
      · have hrhs_zero : rhs = 0 := by
          refine Finset.sum_eq_zero (fun r _ => ?_)
          have hnr : ¬ relPow A.rel (r.1 + 2) i k :=
            fun h => hq_reach (relPow_mono A (by omega) h)
          simp [hnr]
        rw [hrhs_zero]
        exact nonneg_dite_sup' (fun e => (nestedChainZ_mem_Icc A.rel q α hα_nonneg hα_sum e).1)
    exact le_antisymm hle hge
  have hsecond :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          w k * (if h : (univGamma A.rel i k).Nonempty then
            (univGamma A.rel i k).sup' h (nestedChainZ A.rel q α) else 0) =
        ∑ r : Fin (q - 1),
          α r * ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ relPow A.rel (r.1 + 2) i k),
            w k := by
    calc
      ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
          w k * (if h : (univGamma A.rel i k).Nonempty then
            (univGamma A.rel i k).sup' h (nestedChainZ A.rel q α) else 0)
          = ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
              ∑ r : Fin (q - 1),
                α r * (if relPow A.rel (r.1 + 2) i k then w k else 0) := by
        refine Finset.sum_congr rfl (fun k hk => ?_)
        rw [hsup k (Finset.mem_filter.mp hk).2, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r _ => ?_)
        split_ifs <;> ring
      _ = ∑ r : Fin (q - 1),
            ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k),
              α r * (if relPow A.rel (r.1 + 2) i k then w k else 0) := Finset.sum_comm
      _ = ∑ r : Fin (q - 1),
            α r * ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ relPow A.rel (r.1 + 2) i k),
              w k := by
        refine Finset.sum_congr rfl (fun r _ => ?_)
        rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.filter_filter]
  have hdiff :
      ∀ r : Fin (q - 1),
        (∑ j ∈ strictOut (relPow A.rel (r.1 + 1)) i, w j) -
          (∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ relPow A.rel (r.1 + 2) i k), w k) =
        (∑ j ∈ shell A.rel 1 i, w j) - (∑ k ∈ shell A.rel (r.1 + 2) i, w k) := by
    intro r
    have hdec1 :
        ∑ u ∈ strictOut (relPow A.rel (r.1 + 2)) i, w u =
          (∑ j ∈ shell A.rel 1 i, w j) +
            ∑ k ∈ Finset.univ.filter (fun k => ¬ A.rel i k ∧ relPow A.rel (r.1 + 2) i k),
              w k := by
      rw [shell_one_eq_strictOut]
      simp only [strictOut, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hAu : A.rel i u
      · have hreach : relPow A.rel (r.1 + 2) i u :=
          relPow_mono A (by omega) ((relPow_one_iff A.rel i u).mpr hAu)
        by_cases hui : u ≠ i <;> simp [hAu, hreach, hui]
      · have hui : u ≠ i := fun h => hAu (h ▸ A.refl i)
        by_cases hreach : relPow A.rel (r.1 + 2) i u <;> simp [hAu, hreach, hui]
    have hdec2 :
        ∑ u ∈ strictOut (relPow A.rel (r.1 + 2)) i, w u =
          (∑ j ∈ strictOut (relPow A.rel (r.1 + 1)) i, w j) +
            ∑ k ∈ shell A.rel (r.1 + 2) i, w k := by
      simp only [strictOut, shell, Finset.sum_filter, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun u _ => ?_)
      by_cases hr1 : relPow A.rel (r.1 + 1) i u
      · have hr2 : relPow A.rel (r.1 + 2) i u := relPow_mono A (by omega) hr1
        by_cases hui : u ≠ i <;> simp [hr1, hr2, hui]
      · have hui : u ≠ i := fun h => hr1 (h ▸ relPow_refl A (r.1 + 1) i)
        by_cases hr2 : relPow A.rel (r.1 + 2) i u <;> simp [hr1, hr2, hui]
    linarith
  have hcomb :
      univCFZRow A.rel w (nestedChainZ A.rel q α) i =
        ∑ r : Fin (q - 1),
          α r * ((∑ j ∈ shell A.rel 1 i, w j) - ∑ k ∈ shell A.rel (r.1 + 2) i, w k) := by
    simp only [univCFZRow]
    rw [hfirst, hsecond, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [← mul_sub, hdiff r]
  rw [hcomb]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hα_sum, one_mul]

private lemma sum_shells_eq_strictOut_relPow {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) (i : V) :
    ∀ m : ℕ, 1 ≤ m →
      (∑ j ∈ shell A.rel 1 i, w j) +
          (∑ r : Fin (m - 1), ∑ k ∈ shell A.rel (r.1 + 2) i, w k) =
        ∑ u ∈ strictOut (relPow A.rel m) i, w u := by
  intro m hm
  induction m with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [show (1 : ℕ) - 1 = 0 by rfl, Fin.sum_univ_zero, add_zero, shell_one_eq_strictOut]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext u
      simp [mem_strictOut, relPow_one_iff]
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1
      have hsplit :
          ∑ r : Fin (k + 1), ∑ j ∈ shell A.rel (r.1 + 2) i, w j =
            (∑ r : Fin k, ∑ j ∈ shell A.rel (r.1 + 2) i, w j) +
              ∑ j ∈ shell A.rel (k + 2) i, w j := by
        rw [Fin.sum_univ_castSucc]
        rfl
      have hsub1 : k + 1 + 1 - 1 = k + 1 := by omega
      have hsub2 : k + 1 - 1 = k := by omega
      rw [hsub1, hsplit]
      rw [hsub2] at hih
      have hstep :
          (∑ u ∈ strictOut (relPow A.rel (k + 1)) i, w u) +
              (∑ j ∈ shell A.rel (k + 2) i, w j) =
            ∑ u ∈ strictOut (relPow A.rel (k + 2)) i, w u := by
        simp only [strictOut, shell, Finset.sum_filter, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases hr1 : relPow A.rel (k + 1) i u
        · have hr2 : relPow A.rel (k + 2) i u := relPow_mono A (by omega) hr1
          by_cases hui : u ≠ i <;> simp [hr1, hr2, hui]
        · have hui : u ≠ i := fun h => hr1 (h ▸ relPow_refl A (k + 1) i)
          by_cases hr2 : relPow A.rel (k + 2) i u <;> simp [hr1, hr2, hui]
      linarith

private lemma outBdry_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (i : V) :
    outBdry A {i} = strictOut A.rel i := by
  ext y
  simp [mem_outBdry, mem_strictOut]

private lemma powBdry_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (q : ℕ) (A : ReflRel V) (i : V) :
    powBdry q A {i} = strictOut (relPow A.rel q) i := by
  ext y
  simp [mem_powBdry, mem_strictOut]

private lemma uniformNestedZ_mem_Icc {V : Type*} (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (e : V × V) :
    0 ≤ uniformNestedZ A q e ∧ uniformNestedZ A q e ≤ 1 := by
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  refine nestedChainZ_mem_Icc A.rel q (fun _ => (1 : ℝ) / ((q : ℝ) - 1)) ?_ ?_ e
  · intro _
    exact div_nonneg zero_le_one hq1.le
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hcast]
    have hne : (q : ℝ) - 1 ≠ 0 := ne_of_gt hq1
    field_simp [hne]

/-- **Self-Dual Nested-Chain Identity (`selfDual_univCFZ_nested_chain_eq`):**
for `q ≥ 2` and directed girth `> q`,
`∑ i, w i * univCFZRow A.rel w (uniformNestedZ A q) i = (1 / (q - 1)) * ∑ i, w i * f_q({i})`. -/
theorem selfDual_univCFZ_nested_chain_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (hgirth : IsCompat A.rel (relPow A.rel (q - 1))) (w : V → ℝ) :
    ∑ i : V, w i * univCFZRow A.rel w (uniformNestedZ A q) i =
      (1 / ((q : ℝ) - 1)) * ∑ i : V, w i * weakMargin q A w {i} := by
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hq1_ne : (q : ℝ) - 1 ≠ 0 := ne_of_gt hq1_pos
  have hα_nonneg : ∀ _ : Fin (q - 1), 0 ≤ (1 : ℝ) / ((q : ℝ) - 1) :=
    fun _ => div_nonneg zero_le_one hq1_pos.le
  have hα_sum : ∑ _ : Fin (q - 1), (1 : ℝ) / ((q : ℝ) - 1) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
    rw [hcast]
    field_simp [hq1_ne]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have hrow := univCFZRow_nested_chain_eq A hq hgirth w (fun _ => (1 : ℝ) / ((q : ℝ) - 1))
    hα_nonneg hα_sum i
  change w i * univCFZRow A.rel w (nestedChainZ A.rel q (fun _ => (1 : ℝ) / ((q : ℝ) - 1))) i = _
  rw [hrow, ← Finset.mul_sum]
  have hsh := sum_shells_eq_strictOut_relPow A w i q (by omega)
  have hwm :
      weakMargin q A w {i} =
        (q : ℝ) * (∑ j ∈ shell A.rel 1 i, w j) - ∑ u ∈ strictOut (relPow A.rel q) i, w u := by
    simp only [weakMargin, outBdry_singleton, powBdry_singleton, shell_one_eq_strictOut]
  rw [hwm, ← hsh]
  field_simp [hq1_ne]
  ring

private lemma gamma_nonempty_of_mem_T {V : Type*} [Fintype V] [DecidableEq V]
    {A : ReflRel V} {i k : V} (hk : k ∈ T A i) :
    (Gamma A i k).Nonempty := by
  rcases (mem_T.mp hk).2.2.2 with ⟨j, hjS, hjk⟩
  exact ⟨(i, j), mem_Gamma.mpr (Or.inl ⟨j, hjS, hjk, rfl⟩)⟩

/-- **Half-Point Identity for Statement `(M)` (`payoff_half_eq_half_weakMargin`):**
for any `C_3`-free reflexive `A`, evaluating `payoff` at `z ≡ 1/2` equals half of `f_3({i})`. -/
theorem payoff_half_eq_half_weakMargin {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (hC3 : IsC3Free A) (w : V → ℝ) (i : V) :
    payoff A w (fun _ => (1 / 2 : ℝ)) i = (1 / 2 : ℝ) * weakMargin 3 A w {i} := by
  classical
  have hdisjNS : Disjoint (N A i) (S A i) := by
    rw [Finset.disjoint_left]
    intro j hjN hjS
    exact (mem_S.mp hjS).2.1 (mem_N.mp hjN).2
  have hdisjNT : Disjoint (N A i) (T A i) := by
    rw [Finset.disjoint_left]
    intro j hjN hjT
    exact (mem_T.mp hjT).2.1 hjN
  have hdisjST : Disjoint (S A i) (T A i) := by
    rw [Finset.disjoint_left]
    intro j hjS hjT
    exact (mem_T.mp hjT).2.2.1 hjS
  have hpow3 : N A i ∪ S A i ∪ T A i = strictOut (relPow A.rel 3) i := by
    ext k
    simp only [Finset.mem_union, mem_strictOut]
    constructor
    · rintro ((hkN | hkS) | hkT)
      · rcases mem_N.mp hkN with ⟨hki, hik⟩
        exact ⟨hki, relPow_mono A (by omega : 1 ≤ 3) ((relPow_one_iff A.rel i k).mpr hik)⟩
      · rcases mem_S.mp hkS with ⟨hki, _, u, huN, huk⟩
        exact ⟨hki, ⟨u, ⟨i, ⟨i, rfl, A.refl i⟩, (mem_N.mp huN).2⟩, huk⟩⟩
      · rcases mem_T.mp hkT with ⟨hki, _, _, j, hjS, hjk⟩
        rcases mem_S.mp hjS with ⟨_, _, u, huN, huj⟩
        exact ⟨hki, ⟨j, ⟨u, ⟨i, rfl, (mem_N.mp huN).2⟩, huj⟩, hjk⟩⟩
    · rintro ⟨hki, ⟨v, ⟨u, ⟨x, rfl, hiu⟩, huv⟩, hvk⟩⟩
      by_cases hkN : k ∈ N A i
      · exact Or.inl (Or.inl hkN)
      · by_cases hkS : k ∈ S A i
        · exact Or.inl (Or.inr hkS)
        · refine Or.inr (mem_T.mpr ⟨hki, hkN, hkS, ?_⟩)
          have hik : ¬ A.rel i k := fun h => hkN (mem_N.mpr ⟨hki, h⟩)
          have hvi : v ≠ i := by rintro rfl; exact hik hvk
          have hiv : ¬ A.rel i v := fun h =>
            hkS (mem_S.mpr ⟨hki, hik, v, mem_N.mpr ⟨hvi, h⟩, hvk⟩)
          have hui : u ≠ i := by rintro rfl; exact hiv huv
          exact ⟨v, mem_S.mpr ⟨hvi, hiv, u, mem_N.mpr ⟨hui, hiu⟩, huv⟩, hvk⟩
  have hT_sum :
      ∑ k ∈ T A i, w k * (if h : (Gamma A i k).Nonempty then
          (Gamma A i k).sup' h (fun _ => (1 / 2 : ℝ)) else 0) =
        (1 / 2 : ℝ) * ∑ k ∈ T A i, w k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hne := gamma_nonempty_of_mem_T hk
    rw [dite_eq_left hne, Finset.sup'_const]
    ring
  have hS_sum : ∑ j ∈ S A i, w j * (1 / 2 : ℝ) = (1 / 2 : ℝ) * ∑ j ∈ S A i, w j := by
    rw [← Finset.sum_mul]
    ring
  have hR_sum :
      ∑ u ∈ strictOut (relPow A.rel 3) i, w u =
        (∑ j ∈ N A i, w j) + (∑ j ∈ S A i, w j) + ∑ k ∈ T A i, w k := by
    rw [← hpow3, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisjNT, hdisjST⟩),
      Finset.sum_union hdisjNS]
  have hN_eq : outBdry A {i} = N A i := by
    rw [outBdry_singleton]
    rfl
  have hwm :
      weakMargin 3 A w {i} =
        3 * (∑ j ∈ N A i, w j) - ∑ u ∈ strictOut (relPow A.rel 3) i, w u := by
    simp only [weakMargin, hN_eq, powBdry_singleton, Nat.cast_ofNat]
  have _ := hC3
  simp only [payoff, hT_sum, hS_sum, hwm, hR_sum]
  ring

/-- **Instant All-`q` Weak-SD Obstruction (`weakSD_obstruction_of_pos_singleton`):**
if `q ≥ 2`, `A` has directed girth `> q`, `w > 0`, `Weak q A w` holds, and there is even a
single vertex `i₀` with `f_q({i₀}) > 0`, then `w / W ∉ P_univ(A, w)` (and no self-dual
`HallFlowCert A w w` exists). -/
theorem weakSD_obstruction_of_pos_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) {q : ℕ} (hq : 2 ≤ q)
    (hgirth : IsCompat A.rel (relPow A.rel (q - 1)))
    (w : V → ℝ) (hw_pos : ∀ i : V, 0 < w i)
    (hweak : Weak q A w) (hpos : ∃ i₀ : V, 0 < weakMargin q A w {i₀}) :
    0 < ∑ i : V, w i * univCFZRow A.rel w (uniformNestedZ A q) i ∧
      ¬ InPUniv A w w ∧
      ¬ InPUniv A w (fun i => w i / ∑ j : V, w j) ∧
      ¬ Nonempty (HallFlowCert A w w) := by
  obtain ⟨i₀, hi₀⟩ := hpos
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hsum_pos : 0 < ∑ i : V, w i * weakMargin q A w {i} := by
    have hterm : 0 < w i₀ * weakMargin q A w {i₀} := mul_pos (hw_pos i₀) hi₀
    have hle : w i₀ * weakMargin q A w {i₀} ≤ ∑ i : V, w i * weakMargin q A w {i} :=
      Finset.single_le_sum
        (fun i _ => mul_nonneg (hw_pos i).le (hweak {i})) (Finset.mem_univ i₀)
    linarith
  have hval_pos : 0 < ∑ i : V, w i * univCFZRow A.rel w (uniformNestedZ A q) i := by
    rw [selfDual_univCFZ_nested_chain_eq A hq hgirth w]
    exact mul_pos (div_pos zero_lt_one hq1_pos) hsum_pos
  have hnot_w : ¬ InPUniv A w w := by
    intro hP
    have hle := hP (uniformNestedZ A q) (uniformNestedZ_mem_Icc A hq)
    linarith
  have hW_pos : 0 < ∑ j : V, w j := by
    have hle : w i₀ ≤ ∑ j : V, w j :=
      Finset.single_le_sum (fun j _ => (hw_pos j).le) (Finset.mem_univ i₀)
    linarith [hw_pos i₀]
  have hnot_norm : ¬ InPUniv A w (fun i => w i / ∑ j : V, w j) := by
    rwa [inPUniv_scale_iff A w w hW_pos]
  have hnot_cert : ¬ Nonempty (HallFlowCert A w w) := by
    rintro ⟨cert⟩
    exact hnot_w (hallFlowCert_implies_inPUniv A w w cert)
  exact ⟨hval_pos, hnot_w, hnot_norm, hnot_cert⟩

/-- **Instant `q = 3` Statement `(M)` Obstruction (`weakSD_obstruction_M_of_pos_singleton`):**
if `A` is `C_3`-free, `w > 0`, `Weak 3 A w` holds, and `∃ i₀, 0 < f_3({i₀})`, then `w / W`
fails to close Statement `(M)` (already witnessed at `z ≡ 1/2`). -/
theorem weakSD_obstruction_M_of_pos_singleton {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (hC3 : IsC3Free A)
    (w : V → ℝ) (hw_pos : ∀ i : V, 0 < w i)
    (hweak : Weak 3 A w) (hpos : ∃ i₀ : V, 0 < weakMargin 3 A w {i₀}) :
    0 < ∑ i : V, w i * payoff A w (fun _ => (1 / 2 : ℝ)) i ∧
      ¬ ClosesM A w w ∧
      ¬ ClosesM A w (fun i => w i / ∑ j : V, w j) := by
  obtain ⟨i₀, hi₀⟩ := hpos
  have hsum_pos : 0 < ∑ i : V, w i * weakMargin 3 A w {i} := by
    have hterm : 0 < w i₀ * weakMargin 3 A w {i₀} := mul_pos (hw_pos i₀) hi₀
    have hle : w i₀ * weakMargin 3 A w {i₀} ≤ ∑ i : V, w i * weakMargin 3 A w {i} :=
      Finset.single_le_sum
        (fun i _ => mul_nonneg (hw_pos i).le (hweak {i})) (Finset.mem_univ i₀)
    linarith
  have hval_eq :
      ∑ i : V, w i * payoff A w (fun _ => (1 / 2 : ℝ)) i =
        (1 / 2 : ℝ) * ∑ i : V, w i * weakMargin 3 A w {i} := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [payoff_half_eq_half_weakMargin A hC3 w i]
    ring
  have hval_pos : 0 < ∑ i : V, w i * payoff A w (fun _ => (1 / 2 : ℝ)) i := by
    rw [hval_eq]
    linarith
  have hnot_w : ¬ ClosesM A w w := by
    intro hM
    have hle := hM (fun _ => (1 / 2 : ℝ)) (fun _ => by constructor <;> norm_num)
    linarith
  have hW_pos : 0 < ∑ j : V, w j := by
    have hle : w i₀ ≤ ∑ j : V, w j :=
      Finset.single_le_sum (fun j _ => (hw_pos j).le) (Finset.mem_univ i₀)
    linarith [hw_pos i₀]
  have hnot_norm : ¬ ClosesM A w (fun i => w i / ∑ j : V, w j) := by
    rwa [closesM_scale_iff A w w hW_pos]
  exact ⟨hval_pos, hnot_w, hnot_norm⟩

end CoreAndObstruction

/-! ## Section 2: All-`q` SC Doubly-Weak + `Hall-Circ` Refutation Family `G_{q+2}` (`q ≥ 3`) -/

section AllQFamily

/-- The reflexive relation `G_{q+2} = C_{q+1}[1^q, T_2]` on `Fin (q + 2)`:
cycle `0 → 1 → ⋯ → q - 1 → {q, q + 1} → 0` with internal arc `q → q + 1`. -/
def gq2 (q : ℕ) : ReflRel (Fin (q + 2)) where
  rel x y :=
    x = y ∨
    (x.val + 1 < q ∧ y.val = x.val + 1) ∨
    (x.val = q - 1 ∧ (y.val = q ∨ y.val = q + 1)) ∨
    (x.val = q ∧ y.val = q + 1) ∨
    ((x.val = q ∨ x.val = q + 1) ∧ y.val = 0)
  refl _ := Or.inl rfl

/-- The integer weight vector `w = [2^q, 1, 1]` on `Fin (q + 2)` (`W = 2q + 2`). -/
def gq2W (q : ℕ) (i : Fin (q + 2)) : ℝ :=
  if i.val < q then (2 : ℝ) else 1

/-- The 1-arc absorbed compatible relation `B = Δ ∪ {(q, q + 1)}` on `Fin (q + 2)`. -/
def gq2BadB (q : ℕ) (x y : Fin (q + 2)) : Prop :=
  x = y ∨ (x.val = q ∧ y.val = q + 1)

private def gq2Proj (q : ℕ) (x : Fin (q + 2)) : ℕ :=
  if x.val < q then x.val else q

private lemma gq2Proj_lt (q : ℕ) (x : Fin (q + 2)) : gq2Proj q x < q + 1 := by
  simp only [gq2Proj]
  split_ifs <;> omega

private lemma add_mod_left_eq (a b m : ℕ) : (a + b) % m = (a % m + b) % m := by
  rw [Nat.add_mod a b m, Nat.add_mod (a % m) b m, Nat.mod_mod a m]

private lemma mod_add_eq_self_imp_zero {m a b : ℕ} (ha : a < m) (hb : b < m)
    (h : (a + b) % m = a) : b = 0 := by
  by_cases hab : a + b < m
  · rw [Nat.mod_eq_of_lt hab] at h
    omega
  · have hlt : a + b - m < m := by omega
    have hmod : (a + b) % m = a + b - m := by
      have hsub : a + b = (a + b - m) + m := by omega
      conv_lhs => rw [hsub]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    omega

private lemma gq2_step_proj {q : ℕ} (hq : 3 ≤ q) {x y : Fin (q + 2)}
    (h : (gq2 q).rel x y) :
    (gq2Proj q y = gq2Proj q x ∧ (x = y ∨ (x.val = q ∧ y.val = q + 1))) ∨
    gq2Proj q y = (gq2Proj q x + 1) % (q + 1) := by
  rcases h with rfl | ⟨hx1, hy1⟩ | ⟨hx2, hy2 | hy2⟩ | ⟨hx3, hy3⟩ | ⟨hx4 | hx4, hy4⟩
  · exact Or.inl ⟨rfl, Or.inl rfl⟩
  · right
    have hxlt : x.val < q := by omega
    have hylt : y.val < q := by omega
    rw [gq2Proj, gq2Proj, ite_eq_left hxlt, ite_eq_left hylt, hy1, Nat.mod_eq_of_lt (by omega)]
  · right
    have hxlt : x.val < q := by omega
    have hyn : ¬ y.val < q := by omega
    rw [gq2Proj, gq2Proj, ite_eq_left hxlt, ite_eq_right hyn, hx2,
      show q - 1 + 1 = q by omega, Nat.mod_eq_of_lt (by omega)]
  · right
    have hxlt : x.val < q := by omega
    have hyn : ¬ y.val < q := by omega
    rw [gq2Proj, gq2Proj, ite_eq_left hxlt, ite_eq_right hyn, hx2,
      show q - 1 + 1 = q by omega, Nat.mod_eq_of_lt (by omega)]
  · left
    have hxn : ¬ x.val < q := by omega
    have hyn : ¬ y.val < q := by omega
    rw [gq2Proj, gq2Proj, ite_eq_right hxn, ite_eq_right hyn]
    exact ⟨rfl, Or.inr ⟨hx3, hy3⟩⟩
  · right
    have hxn : ¬ x.val < q := by omega
    have hylt : y.val < q := by omega
    rw [gq2Proj, gq2Proj, ite_eq_right hxn, ite_eq_left hylt, hy4, Nat.mod_self]
  · right
    have hxn : ¬ x.val < q := by omega
    have hylt : y.val < q := by omega
    rw [gq2Proj, gq2Proj, ite_eq_right hxn, ite_eq_left hylt, hy4, Nat.mod_self]

private lemma gq2_relPow_proj {q : ℕ} (hq : 3 ≤ q) :
    ∀ k : ℕ, ∀ x y : Fin (q + 2), relPow (gq2 q).rel k x y →
      ∃ d : ℕ, d ≤ k ∧
        (gq2Proj q x + d) % (q + 1) = gq2Proj q y ∧
        (d = 0 → x = y ∨ (x.val = q ∧ y.val = q + 1))
  | 0, x, y, h => by
    cases h
    exact ⟨0, le_refl 0, by rw [Nat.add_zero, Nat.mod_eq_of_lt (gq2Proj_lt q x)],
      fun _ => Or.inl rfl⟩
  | k + 1, x, y, ⟨z, hxz, hzy⟩ => by
    obtain ⟨d, hdk, hmod, hd0⟩ := gq2_relPow_proj hq k x z hxz
    rcases gq2_step_proj hq hzy with ⟨hpeq, hzy0⟩ | hpstep
    · refine ⟨d, by omega, by rw [hpeq, hmod], fun hd => ?_⟩
      rcases hd0 hd with rfl | ⟨hxq, hzq1⟩
      · exact hzy0
      · rcases hzy0 with rfl | ⟨hzq, _⟩
        · exact Or.inr ⟨hxq, hzq1⟩
        · omega
    · refine ⟨d + 1, by omega, ?_, fun h => by omega⟩
      calc
        (gq2Proj q x + (d + 1)) % (q + 1)
            = ((gq2Proj q x + d) + 1) % (q + 1) := by ring_nf
        _ = ((gq2Proj q x + d) % (q + 1) + 1) % (q + 1) := add_mod_left_eq _ 1 (q + 1)
        _ = (gq2Proj q z + 1) % (q + 1) := by rw [hmod]
        _ = gq2Proj q y := hpstep.symm

private lemma gq2_not_relPow_q_v_u {q : ℕ} (hq : 3 ≤ q) :
    ¬ relPow (gq2 q).rel q ⟨q + 1, by omega⟩ ⟨q, by omega⟩ := by
  intro h
  obtain ⟨d, hdq, hmod, hd0⟩ := gq2_relPow_proj hq q ⟨q + 1, by omega⟩ ⟨q, by omega⟩ h
  have hpv : gq2Proj q ⟨q + 1, by omega⟩ = q := by simp [gq2Proj]
  have hpu : gq2Proj q ⟨q, by omega⟩ = q := by simp [gq2Proj]
  rw [hpv, hpu] at hmod
  have hd_zero : d = 0 := mod_add_eq_self_imp_zero (by omega) (by omega) hmod
  rcases hd0 hd_zero with heq | ⟨h1, _⟩
  · have := congrArg Fin.val heq
    simp at this
  · simp at h1

private lemma gq2_walk_chain {q : ℕ} (a b : ℕ) (hab : a ≤ b) (hbq : b < q) :
    relPow (gq2 q).rel (b - a) ⟨a, by omega⟩ ⟨b, by omega⟩ := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    exact rfl
  | succ b ih =>
    by_cases hle : a ≤ b
    · have hprev := ih hle (by omega)
      have hsub : b + 1 - a = (b - a) + 1 := by omega
      rw [hsub]
      refine ⟨⟨b, by omega⟩, hprev, ?_⟩
      exact Or.inr (Or.inl ⟨by omega, rfl⟩)
    · have ha : a = b + 1 := by omega
      subst ha
      simp only [Nat.sub_self]
      exact rfl

/-- **Strong Connectivity of `G_{q+2}` (`gq2_stronglyConnected`):** for every `q ≥ 3`,
`G_{q+2}` is strongly connected. -/
theorem gq2_stronglyConnected {q : ℕ} (hq : 3 ≤ q) :
    StronglyConnected (gq2 q) := by
  have h0_to_all : ∀ y : Fin (q + 2), Reachable (gq2 q) ⟨0, by omega⟩ y := by
    intro y
    have hy_lt : y.val < q + 2 := y.isLt
    by_cases hy : y.val < q
    · have h := gq2_walk_chain (q := q) 0 y.val (Nat.zero_le _) hy
      exact ⟨y.val - 0, by simpa using h⟩
    · have h1 := gq2_walk_chain (q := q) 0 (q - 1) (Nat.zero_le _) (by omega)
      have hstep : (gq2 q).rel ⟨q - 1, by omega⟩ y :=
        Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
      exact ⟨(q - 1 - 0) + 1, ⟨⟨q - 1, by omega⟩, h1, hstep⟩⟩
  have hall_to_0 : ∀ x : Fin (q + 2), Reachable (gq2 q) x ⟨0, by omega⟩ := by
    intro x
    have hx_lt : x.val < q + 2 := x.isLt
    by_cases hx : x.val < q
    · have h1 := gq2_walk_chain (q := q) x.val (q - 1) (by omega) (by omega)
      have h2 : (gq2 q).rel ⟨q - 1, by omega⟩ ⟨q, by omega⟩ :=
        Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))
      have h3 : (gq2 q).rel ⟨q, by omega⟩ ⟨0, by omega⟩ :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)))
      exact ⟨(q - 1 - x.val) + 1 + 1, ⟨⟨q, by omega⟩, ⟨⟨q - 1, by omega⟩, h1, h2⟩, h3⟩⟩
    · have hstep : (gq2 q).rel x ⟨0, by omega⟩ :=
        Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, rfl⟩)))
      exact ⟨1, (relPow_one_iff _ _ _).mpr hstep⟩
  intro u v
  exact reachable_trans (gq2 q) (hall_to_0 u) (h0_to_all v)

private lemma fin_add_one_val_lt {m : ℕ} [NeZero m] (t : Fin m) (ht : t.val + 1 < m) :
    (t + 1 : Fin m).val = t.val + 1 := by
  have hm : 1 < m := by omega
  change (t.val + (1 % m)) % m = t.val + 1
  rw [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt ht]

private lemma fin_add_one_eq_zero {m : ℕ} [NeZero m] (t : Fin m) (ht : t.val + 1 = m) :
    (t + 1 : Fin m) = 0 := by
  apply Fin.ext
  by_cases hm1 : m = 1
  · subst hm1
    change (t.val + (1 % 1)) % 1 = 0
    simp
  · have hm : 1 < m := by omega
    change (t.val + (1 % m)) % m = 0
    rw [Nat.mod_eq_of_lt hm, ht, Nat.mod_self]

/-- **Directed Girth `> q` of `G_{q+2}` (`gq2_girth_gt`):** for every `q ≥ 3`, `G_{q+2}`
satisfies both `IsCompat (gq2 q).rel (relPow (gq2 q).rel (q - 1))` and
`HasDirectedGirthGt (gq2 q) q`. -/
theorem gq2_girth_gt {q : ℕ} (hq : 3 ≤ q) :
    IsCompat (gq2 q).rel (relPow (gq2 q).rel (q - 1)) ∧ HasDirectedGirthGt (gq2 q) q := by
  have hcompat : IsCompat (gq2 q).rel (relPow (gq2 q).rel (q - 1)) := by
    refine ⟨relPow_refl (gq2 q) (q - 1), ?_⟩
    intro u v huv hvu
    obtain ⟨d, hd, hmod, hd0⟩ := gq2_relPow_proj hq (q - 1) v u hvu
    rcases gq2_step_proj hq huv with ⟨hpeq, huveq | ⟨huq, hvq1⟩⟩ | hpstep
    · exact huveq
    · rw [hpeq] at hmod
      have hd_zero : d = 0 := mod_add_eq_self_imp_zero (gq2Proj_lt q u) (by omega) hmod
      rcases hd0 hd_zero with h | ⟨hvq, _⟩
      · exact h.symm
      · omega
    · have hmod2 : (gq2Proj q u + (d + 1)) % (q + 1) = gq2Proj q u := by
        calc
          (gq2Proj q u + (d + 1)) % (q + 1)
              = ((gq2Proj q u + 1) + d) % (q + 1) := by ring_nf
          _ = ((gq2Proj q u + 1) % (q + 1) + d) % (q + 1) := add_mod_left_eq _ d (q + 1)
          _ = (gq2Proj q v + d) % (q + 1) := by rw [hpstep]
          _ = gq2Proj q u := hmod
      have hd1_zero : d + 1 = 0 := mod_add_eq_self_imp_zero (gq2Proj_lt q u) (by omega) hmod2
      omega
  refine ⟨hcompat, ?_⟩
  intro m hm hmq ⟨c, hc⟩
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hm1 : m = 1
  · subst hm1
    have h0 := (hc 0).1
    have h1 : (0 + 1 : Fin 1) = 0 := Subsingleton.elim _ _
    rw [h1] at h0
    exact h0 rfl
  · have hstep0 := hc 0
    have hwalk_back : ∀ k : ℕ, k ≤ m - 1 →
        relPow (gq2 q).rel k (c (0 + 1)) (c ⟨(1 + k) % m, Nat.mod_lt (1 + k) hm_pos⟩) := by
      intro k
      induction k with
      | zero =>
        intro _
        have heq : (⟨(1 + 0) % m, Nat.mod_lt (1 + 0) hm_pos⟩ : Fin m) = (0 + 1 : Fin m) := by
          apply Fin.ext
          have h1lt : 1 < m := by omega
          simp [Nat.mod_eq_of_lt h1lt]
        rw [heq]
        exact rfl
      | succ k ih =>
        intro hkm
        have hprev := ih (by omega)
        have h1k_lt : 1 + k < m := by omega
        have hidx : (⟨(1 + k) % m, Nat.mod_lt (1 + k) hm_pos⟩ : Fin m) = ⟨1 + k, h1k_lt⟩ :=
          Fin.ext (Nat.mod_eq_of_lt h1k_lt)
        rw [hidx] at hprev
        have hstep := (hc ⟨1 + k, h1k_lt⟩).2
        by_cases hlast : 1 + k + 1 = m
        · have hzero : (⟨1 + k, h1k_lt⟩ + 1 : Fin m) = 0 :=
            fin_add_one_eq_zero ⟨1 + k, h1k_lt⟩ hlast
          rw [hzero] at hstep
          have hmod0 : (⟨(1 + (k + 1)) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = 0 := by
            apply Fin.ext
            change (1 + (k + 1)) % m = 0
            rw [show 1 + (k + 1) = m by omega, Nat.mod_self]
          rw [hmod0]
          exact ⟨c ⟨1 + k, h1k_lt⟩, hprev, hstep⟩
        · have h1k1_lt : 1 + k + 1 < m := by omega
          have hnext : (⟨1 + k, h1k_lt⟩ + 1 : Fin m) = ⟨1 + k + 1, h1k1_lt⟩ :=
            Fin.ext (fin_add_one_val_lt ⟨1 + k, h1k_lt⟩ h1k1_lt)
          rw [hnext] at hstep
          have hmodk : (⟨(1 + (k + 1)) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) =
              ⟨1 + k + 1, h1k1_lt⟩ := by
            apply Fin.ext
            change (1 + (k + 1)) % m = 1 + k + 1
            rw [show 1 + (k + 1) = 1 + k + 1 by omega, Nat.mod_eq_of_lt h1k1_lt]
          rw [hmodk]
          exact ⟨c ⟨1 + k, h1k_lt⟩, hprev, hstep⟩
    have hback := hwalk_back (m - 1) (le_refl _)
    have hmod0 : (⟨(1 + (m - 1)) % m, Nat.mod_lt _ hm_pos⟩ : Fin m) = 0 := by
      apply Fin.ext
      change (1 + (m - 1)) % m = 0
      rw [show 1 + (m - 1) = m by omega, Nat.mod_self]
    rw [hmod0] at hback
    have hback_q1 : relPow (gq2 q).rel (q - 1) (c (0 + 1)) (c 0) :=
      relPow_mono (gq2 q) (by omega) hback
    exact hstep0.1 (hcompat.2 (c 0) (c (0 + 1)) hstep0.2 hback_q1)

private lemma gq2W_nonneg (q : ℕ) (i : Fin (q + 2)) : 0 ≤ gq2W q i := by
  simp only [gq2W]
  split_ifs <;> norm_num

private lemma gq2W_pos (q : ℕ) (i : Fin (q + 2)) : 0 < gq2W q i := by
  simp only [gq2W]
  split_ifs <;> norm_num

private lemma gq2W_sum_univ (q : ℕ) :
    ∑ i : Fin (q + 2), gq2W q i = 2 * (q : ℝ) + 2 := by
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hq_part : ∑ i : Fin q, gq2W q i.castSucc.castSucc = 2 * (q : ℝ) := by
    have hconst : ∀ i : Fin q, gq2W q i.castSucc.castSucc = (2 : ℝ) := by
      intro i
      simp [gq2W, i.isLt]
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hu : gq2W q (Fin.last q).castSucc = 1 := by simp [gq2W]
  have hv : gq2W q (Fin.last (q + 1)) = 1 := by simp [gq2W]
  rw [hq_part, hu, hv]
  ring

private lemma gq2_weak {q : ℕ} (hq : 3 ≤ q) : Weak q (gq2 q) (gq2W q) := by
  classical
  intro X
  have hqR : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  let u : Fin (q + 2) := ⟨q, by omega⟩
  let v : Fin (q + 2) := ⟨q + 1, by omega⟩
  let z0 : Fin (q + 2) := ⟨0, by omega⟩
  let qm1 : Fin (q + 2) := ⟨q - 1, by omega⟩
  have hpow_le_compl :
      ∑ y ∈ powBdry q (gq2 q) X, gq2W q y ≤ (2 * (q : ℝ) + 2) - ∑ x ∈ X, gq2W q x := by
    have hsub : powBdry q (gq2 q) X ⊆ Finset.univ \ X := by
      intro y hy
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, (mem_powBdry.mp hy).1⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => gq2W_nonneg q i)
    have hsdiff :
        (∑ y ∈ Finset.univ \ X, gq2W q y) + ∑ x ∈ X, gq2W q x = 2 * (q : ℝ) + 2 := by
      rw [Finset.sum_sdiff (Finset.subset_univ X), gq2W_sum_univ q]
    linarith
  by_cases hX_empty : X = ∅
  · subst hX_empty
    simp [weakMargin, outBdry, powBdry]
  by_cases hX_univ : X = Finset.univ
  · subst hX_univ
    simp [weakMargin, outBdry, powBdry]
  by_cases hex_in : ∃ i : Fin (q + 2), i.val < q ∧ i ∈ X
  · by_cases hex_out : ∃ j : Fin (q + 2), j.val < q ∧ j ∉ X
    · obtain ⟨i, hi_lt, hiX⟩ := hex_in
      obtain ⟨j, hj_lt, hjX⟩ := hex_out
      have hX_ge2 : (2 : ℝ) ≤ ∑ x ∈ X, gq2W q x := by
        have h1 : gq2W q i ≤ ∑ x ∈ X, gq2W q x :=
          Finset.single_le_sum (fun x _ => gq2W_nonneg q x) hiX
        have hwi : gq2W q i = 2 := by simp [gq2W, hi_lt]
        linarith
      have hout_ge2 : (2 : ℝ) ≤ ∑ y ∈ outBdry (gq2 q) X, gq2W q y := by
        by_cases hjump : ∃ (a : ℕ) (ha : a + 1 < q),
            (⟨a, by omega⟩ : Fin (q + 2)) ∈ X ∧ (⟨a + 1, by omega⟩ : Fin (q + 2)) ∉ X
        · obtain ⟨a, ha1, haX, ha1X⟩ := hjump
          have hmem : (⟨a + 1, by omega⟩ : Fin (q + 2)) ∈ outBdry (gq2 q) X :=
            mem_outBdry.mpr ⟨ha1X, ⟨a, by omega⟩, haX, Or.inr (Or.inl ⟨ha1, rfl⟩)⟩
          have hle := Finset.single_le_sum (fun y _ => gq2W_nonneg q y) hmem
          have hw : gq2W q ⟨a + 1, by omega⟩ = 2 := by simp [gq2W, ha1]
          linarith
        · push Not at hjump
          have hup : ∀ (k : ℕ) (_ : i.val ≤ k) (hkq : k < q),
              (⟨k, by omega⟩ : Fin (q + 2)) ∈ X := by
            intro k hik hkq
            induction k with
            | zero =>
              have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by change i.val = 0; omega)
              exact hi0 ▸ hiX
            | succ k ih =>
              by_cases hle : i.val ≤ k
              · exact hjump k hkq (ih hle (by omega))
              · have hi_eq : i = ⟨k + 1, by omega⟩ := Fin.ext (by simp; omega)
                exact hi_eq ▸ hiX
          have hqm1X : qm1 ∈ X := hup (q - 1) (by omega) (by omega)
          have hz0_notX : z0 ∉ X := by
            intro hz0X
            have hall : ∀ (k : ℕ) (hkq : k < q), (⟨k, by omega⟩ : Fin (q + 2)) ∈ X := by
              intro k hkq
              induction k with
              | zero => exact hz0X
              | succ k ih => exact hjump k hkq (ih (by omega))
            exact hjX (hall j.val hj_lt)
          by_cases huvX : u ∈ X ∨ v ∈ X
          · have hz0_out : z0 ∈ outBdry (gq2 q) X := by
              refine mem_outBdry.mpr ⟨hz0_notX, ?_⟩
              rcases huvX with huX | hvX
              · exact ⟨u, huX, Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)))⟩
              · exact ⟨v, hvX, Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩)))⟩
            have hle := Finset.single_le_sum (fun y _ => gq2W_nonneg q y) hz0_out
            have hw : gq2W q z0 = 2 := by simp [gq2W, z0, show 0 < q by omega]
            linarith
          · push Not at huvX
            have hu_out : u ∈ outBdry (gq2 q) X :=
              mem_outBdry.mpr ⟨huvX.1, qm1, hqm1X, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
            have hv_out : v ∈ outBdry (gq2 q) X :=
              mem_outBdry.mpr ⟨huvX.2, qm1, hqm1X, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))⟩
            have huv_ne : u ≠ v := by
              intro h; have := congrArg Fin.val h; simp [u, v] at this
            have hsub : ({u, v} : Finset (Fin (q + 2))) ⊆ outBdry (gq2 q) X := by
              intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact hu_out
              · rw [Finset.mem_singleton.mp hy']; exact hv_out
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun y _ _ => gq2W_nonneg q y)
            rw [Finset.sum_pair huv_ne] at hle
            have hwu : gq2W q u = 1 := by simp [gq2W, u]
            have hwv : gq2W q v = 1 := by simp [gq2W, v]
            linarith
      simp only [weakMargin]
      nlinarith
    · push Not at hex_out
      have hqm1X : qm1 ∈ X := hex_out qm1 (by simp [qm1]; omega)
      by_cases huX : u ∈ X
      · have hv_notX : v ∉ X := by
          intro hvX
          apply hX_univ
          ext y
          simp only [Finset.mem_univ, iff_true]
          have hy_lt : y.val < q + 2 := y.isLt
          by_cases hylt : y.val < q
          · exact hex_out y hylt
          · have hcases : y = u ∨ y = v := by
              rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hylt) with h | h
              · exact Or.inl (Fin.ext h.symm)
              · exact Or.inr (Fin.ext (by simp [v]; omega))
            rcases hcases with rfl | rfl <;> assumption
        have hv_out : v ∈ outBdry (gq2 q) X :=
          mem_outBdry.mpr ⟨hv_notX, qm1, hqm1X, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))⟩
        have hout_ge1 : (1 : ℝ) ≤ ∑ y ∈ outBdry (gq2 q) X, gq2W q y := by
          have hle := Finset.single_le_sum (fun y _ => gq2W_nonneg q y) hv_out
          have hwv : gq2W q v = 1 := by simp [gq2W, v]
          linarith
        have hpow_le1 : ∑ y ∈ powBdry q (gq2 q) X, gq2W q y ≤ 1 := by
          have hsub : powBdry q (gq2 q) X ⊆ {v} := by
            intro y hy
            have hy_lt : y.val < q + 2 := y.isLt
            have hy_notX : y ∉ X := (mem_powBdry.mp hy).1
            have hy_nlt : ¬ y.val < q := fun h => hy_notX (hex_out y h)
            have hy_neu : y.val ≠ q := fun h => hy_notX ((Fin.ext h : y = u) ▸ huX)
            exact Finset.mem_singleton.mpr (Fin.ext (by simp [v]; omega))
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun y _ _ => gq2W_nonneg q y)
          simp only [Finset.sum_singleton, gq2W, v, show ¬ q + 1 < q by omega, ↓reduceIte] at hle
          exact hle
        simp only [weakMargin]
        nlinarith
      · by_cases hvX : v ∈ X
        · have hu_out : u ∈ outBdry (gq2 q) X :=
            mem_outBdry.mpr ⟨huX, qm1, hqm1X, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
          have hout_ge1 : (1 : ℝ) ≤ ∑ y ∈ outBdry (gq2 q) X, gq2W q y := by
            have hle := Finset.single_le_sum (fun y _ => gq2W_nonneg q y) hu_out
            have hwu : gq2W q u = 1 := by simp [gq2W, u]
            linarith
          have hpow_le1 : ∑ y ∈ powBdry q (gq2 q) X, gq2W q y ≤ 1 := by
            have hsub : powBdry q (gq2 q) X ⊆ {u} := by
              intro y hy
              have hy_lt : y.val < q + 2 := y.isLt
              have hy_notX : y ∉ X := (mem_powBdry.mp hy).1
              have hy_nlt : ¬ y.val < q := fun h => hy_notX (hex_out y h)
              have hy_nev : y.val ≠ q + 1 := fun h => hy_notX ((Fin.ext h : y = v) ▸ hvX)
              exact Finset.mem_singleton.mpr (Fin.ext (by simp [u]; omega))
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun y _ _ => gq2W_nonneg q y)
            simp only [Finset.sum_singleton, gq2W, u, lt_irrefl, ↓reduceIte] at hle
            exact hle
          simp only [weakMargin]
          nlinarith
        · have hu_out : u ∈ outBdry (gq2 q) X :=
            mem_outBdry.mpr ⟨huX, qm1, hqm1X, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩))⟩
          have hv_out : v ∈ outBdry (gq2 q) X :=
            mem_outBdry.mpr ⟨hvX, qm1, hqm1X, Or.inr (Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩))⟩
          have huv_ne : u ≠ v := by
            intro h; have := congrArg Fin.val h; simp [u, v] at this
          have hout_ge2 : (2 : ℝ) ≤ ∑ y ∈ outBdry (gq2 q) X, gq2W q y := by
            have hsub : ({u, v} : Finset (Fin (q + 2))) ⊆ outBdry (gq2 q) X := by
              intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hy'
              · exact hu_out
              · rw [Finset.mem_singleton.mp hy']; exact hv_out
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun y _ _ => gq2W_nonneg q y)
            rw [Finset.sum_pair huv_ne] at hle
            have hwu : gq2W q u = 1 := by simp [gq2W, u]
            have hwv : gq2W q v = 1 := by simp [gq2W, v]
            linarith
          have hpow_le2 : ∑ y ∈ powBdry q (gq2 q) X, gq2W q y ≤ 2 := by
            have hsub : powBdry q (gq2 q) X ⊆ {u, v} := by
              intro y hy
              have hy_lt : y.val < q + 2 := y.isLt
              have hy_notX : y ∉ X := (mem_powBdry.mp hy).1
              have hy_nlt : ¬ y.val < q := fun h => hy_notX (hex_out y h)
              rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hy_nlt) with h | h
              · have hyu : y = u := Fin.ext h.symm
                rw [hyu]; exact Finset.mem_insert_self u {v}
              · have hyv : y = v := Fin.ext (by simp [v]; omega)
                rw [hyv]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
            have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun y _ _ => gq2W_nonneg q y)
            rw [Finset.sum_pair huv_ne] at hle
            have hwu : gq2W q u = 1 := by simp [gq2W, u]
            have hwv : gq2W q v = 1 := by simp [gq2W, v]
            linarith
          simp only [weakMargin]
          nlinarith
  · push Not at hex_in
    have hz0_notX : z0 ∉ X := hex_in z0 (by simp [z0]; omega)
    have huv_ne : u ≠ v := by
      intro h; have := congrArg Fin.val h; simp [u, v] at this
    by_cases huX : u ∈ X
    · by_cases hvX : v ∈ X
      · have hz0_out : z0 ∈ outBdry (gq2 q) X :=
          mem_outBdry.mpr ⟨hz0_notX, u, huX,
            Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)))⟩
        have hout_ge2 : (2 : ℝ) ≤ ∑ y ∈ outBdry (gq2 q) X, gq2W q y := by
          have hle := Finset.single_le_sum (fun y _ => gq2W_nonneg q y) hz0_out
          have hw : gq2W q z0 = 2 := by simp [gq2W, z0, show 0 < q by omega]
          linarith
        have hX_ge2 : (2 : ℝ) ≤ ∑ x ∈ X, gq2W q x := by
          have hsub : ({u, v} : Finset (Fin (q + 2))) ⊆ X := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact huX
            · rw [Finset.mem_singleton.mp hy']; exact hvX
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun y _ _ => gq2W_nonneg q y)
          rw [Finset.sum_pair huv_ne] at hle
          have hwu : gq2W q u = 1 := by simp [gq2W, u]
          have hwv : gq2W q v = 1 := by simp [gq2W, v]
          linarith
        simp only [weakMargin]
        nlinarith
      · have hz0_out : z0 ∈ outBdry (gq2 q) X :=
          mem_outBdry.mpr ⟨hz0_notX, u, huX,
            Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩)))⟩
        have hv_out : v ∈ outBdry (gq2 q) X :=
          mem_outBdry.mpr ⟨hvX, u, huX, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
        have hz0v_ne : z0 ≠ v := by
          intro h; have := congrArg Fin.val h; simp [z0, v] at this
        have hout_ge3 : (3 : ℝ) ≤ ∑ y ∈ outBdry (gq2 q) X, gq2W q y := by
          have hsub : ({z0, v} : Finset (Fin (q + 2))) ⊆ outBdry (gq2 q) X := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact hz0_out
            · rw [Finset.mem_singleton.mp hy']; exact hv_out
          have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun y _ _ => gq2W_nonneg q y)
          rw [Finset.sum_pair hz0v_ne] at hle
          have hw0 : gq2W q z0 = 2 := by simp [gq2W, z0, show 0 < q by omega]
          have hwv : gq2W q v = 1 := by simp [gq2W, v]
          linarith
        have hX_ge1 : (1 : ℝ) ≤ ∑ x ∈ X, gq2W q x := by
          have hle := Finset.single_le_sum (fun x _ => gq2W_nonneg q x) huX
          have hwu : gq2W q u = 1 := by simp [gq2W, u]
          linarith
        simp only [weakMargin]
        nlinarith
    · have hvX : v ∈ X := by
        obtain ⟨x, hxX⟩ := Finset.nonempty_iff_ne_empty.mpr hX_empty
        have hx_lt : x.val < q + 2 := x.isLt
        have hx_nlt : ¬ x.val < q := fun h => hex_in x h hxX
        have hx_neu : x.val ≠ q := fun h => huX ((Fin.ext h : x = u) ▸ hxX)
        have hx_eq : x = v := Fin.ext (by simp [v]; omega)
        exact hx_eq ▸ hxX
      have hX_eq_v : X = {v} := by
        ext x
        simp only [Finset.mem_singleton]
        constructor
        · intro hxX
          have hx_lt : x.val < q + 2 := x.isLt
          have hx_nlt : ¬ x.val < q := fun h => hex_in x h hxX
          have hx_neu : x.val ≠ q := fun h => huX ((Fin.ext h : x = u) ▸ hxX)
          exact Fin.ext (by simp [v]; omega)
        · rintro rfl; exact hvX
      have hz0_out : z0 ∈ outBdry (gq2 q) X :=
        mem_outBdry.mpr ⟨hz0_notX, v, hvX,
          Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩)))⟩
      have hout_ge2 : (2 : ℝ) ≤ ∑ y ∈ outBdry (gq2 q) X, gq2W q y := by
        have hle := Finset.single_le_sum (fun y _ => gq2W_nonneg q y) hz0_out
        have hw0 : gq2W q z0 = 2 := by simp [gq2W, z0, show 0 < q by omega]
        linarith
      have hpow_le2q : ∑ y ∈ powBdry q (gq2 q) X, gq2W q y ≤ 2 * (q : ℝ) := by
        have hsub : powBdry q (gq2 q) X ⊆ Finset.univ \ {u, v} := by
          intro y hy
          have hy' := mem_powBdry.mp hy
          rw [hX_eq_v] at hy'
          rcases hy' with ⟨hyv, x, hx_mem, hreach⟩
          rw [Finset.mem_singleton] at hyv hx_mem
          subst hx_mem
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, ?_⟩
          intro hyuv
          rcases Finset.mem_insert.mp hyuv with rfl | hy'
          · exact gq2_not_relPow_q_v_u hq hreach
          · exact hyv (Finset.mem_singleton.mp hy')
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun y _ _ => gq2W_nonneg q y)
        have hsdiff :
            (∑ y ∈ Finset.univ \ {u, v}, gq2W q y) + ∑ y ∈ ({u, v} : Finset (Fin (q + 2))),
              gq2W q y = 2 * (q : ℝ) + 2 := by
          rw [Finset.sum_sdiff (Finset.subset_univ _), gq2W_sum_univ q]
        rw [Finset.sum_pair huv_ne] at hsdiff
        have hwu : gq2W q u = 1 := by simp [gq2W, u]
        have hwv : gq2W q v = 1 := by simp [gq2W, v]
        linarith
      simp only [weakMargin]
      nlinarith

private def gq2RevFun (q : ℕ) (x : Fin (q + 2)) : Fin (q + 2) :=
  if h : x.val < q then ⟨q - 1 - x.val, by omega⟩
  else if x.val = q then ⟨q + 1, by omega⟩
  else ⟨q, by omega⟩

private lemma gq2RevFun_val_lt {q : ℕ} {x : Fin (q + 2)} (hx : x.val < q) :
    (gq2RevFun q x).val = q - 1 - x.val := by
  simp [gq2RevFun, dite_eq_left hx]

private lemma gq2RevFun_val_eq_q {q : ℕ} {x : Fin (q + 2)} (hx : x.val = q) :
    (gq2RevFun q x).val = q + 1 := by
  have h1 : ¬ x.val < q := by omega
  simp [gq2RevFun, dite_eq_right h1, ite_eq_left hx]

private lemma gq2RevFun_val_eq_q1 {q : ℕ} {x : Fin (q + 2)} (hx : x.val = q + 1) :
    (gq2RevFun q x).val = q := by
  have h1 : ¬ x.val < q := by omega
  have h2 : ¬ x.val = q := by omega
  simp [gq2RevFun, dite_eq_right h1, ite_eq_right h2]

private lemma gq2RevFun_invol (q : ℕ) (x : Fin (q + 2)) :
    gq2RevFun q (gq2RevFun q x) = x := by
  have hx_lt : x.val < q + 2 := x.isLt
  apply Fin.ext
  by_cases h1 : x.val < q
  · have h2 : (gq2RevFun q x).val = q - 1 - x.val := gq2RevFun_val_lt h1
    rw [gq2RevFun_val_lt (by omega), h2]
    omega
  · by_cases h2 : x.val = q
    · rw [gq2RevFun_val_eq_q1 (gq2RevFun_val_eq_q h2)]
      omega
    · have h3 : x.val = q + 1 := by omega
      rw [gq2RevFun_val_eq_q (gq2RevFun_val_eq_q1 h3)]
      omega

private def gq2RevEquiv (q : ℕ) : Fin (q + 2) ≃ Fin (q + 2) where
  toFun := gq2RevFun q
  invFun := gq2RevFun q
  left_inv := gq2RevFun_invol q
  right_inv := gq2RevFun_invol q

private lemma gq2RevFun_rel_iff {q : ℕ} (hq : 3 ≤ q) (x y : Fin (q + 2)) :
    (gq2 q).transpose.rel x y ↔ (gq2 q).rel (gq2RevFun q x) (gq2RevFun q y) := by
  have hfwd : ∀ a b : Fin (q + 2),
      (gq2 q).rel b a → (gq2 q).rel (gq2RevFun q a) (gq2RevFun q b) := by
    intro a b hba
    rcases hba with rfl | ⟨hb1, ha1⟩ | ⟨hb2, ha2 | ha2⟩ | ⟨hb3, ha3⟩ | ⟨hb4 | hb4, ha4⟩
    · exact Or.inl rfl
    · right; left
      rw [gq2RevFun_val_lt (by omega), gq2RevFun_val_lt (by omega)]
      omega
    · right; right; right; right
      rw [gq2RevFun_val_eq_q ha2, gq2RevFun_val_lt (by omega)]
      exact ⟨Or.inr rfl, by omega⟩
    · right; right; right; right
      rw [gq2RevFun_val_eq_q1 ha2, gq2RevFun_val_lt (by omega)]
      exact ⟨Or.inl rfl, by omega⟩
    · right; right; right; left
      rw [gq2RevFun_val_eq_q1 ha3, gq2RevFun_val_eq_q hb3]
      exact ⟨rfl, rfl⟩
    · right; right; left
      rw [gq2RevFun_val_lt (by omega), gq2RevFun_val_eq_q hb4]
      exact ⟨by omega, Or.inr rfl⟩
    · right; right; left
      rw [gq2RevFun_val_lt (by omega), gq2RevFun_val_eq_q1 hb4]
      exact ⟨by omega, Or.inl rfl⟩
  constructor
  · exact hfwd x y
  · intro h
    have h2 := hfwd (gq2RevFun q y) (gq2RevFun q x) h
    rwa [gq2RevFun_invol, gq2RevFun_invol] at h2

private lemma gq2RevFun_relPow_iff {q : ℕ} (hq : 3 ≤ q) :
    ∀ k : ℕ, ∀ x y : Fin (q + 2),
      relPow (gq2 q).transpose.rel k x y ↔
        relPow (gq2 q).rel k (gq2RevFun q x) (gq2RevFun q y)
  | 0, x, y => by
    simp only [relPow]
    exact ⟨fun h => h ▸ rfl, fun h => (gq2RevEquiv q).injective h⟩
  | k + 1, x, y => by
    constructor
    · rintro ⟨z, hxz, hzy⟩
      exact ⟨gq2RevFun q z, (gq2RevFun_relPow_iff hq k x z).mp hxz,
        (gq2RevFun_rel_iff hq z y).mp hzy⟩
    · rintro ⟨z', hxz', hz'y⟩
      let z := gq2RevFun q z'
      have hz' : gq2RevFun q z = z' := gq2RevFun_invol q z'
      rw [← hz'] at hxz' hz'y
      exact ⟨z, (gq2RevFun_relPow_iff hq k x z).mpr hxz',
        (gq2RevFun_rel_iff hq z y).mpr hz'y⟩

private lemma gq2W_revFun (q : ℕ) (x : Fin (q + 2)) : gq2W q (gq2RevFun q x) = gq2W q x := by
  have hx_lt : x.val < q + 2 := x.isLt
  unfold gq2W
  by_cases h1 : x.val < q
  · rw [gq2RevFun_val_lt h1, ite_eq_left h1, ite_eq_left (by omega)]
  · by_cases h2 : x.val = q
    · rw [gq2RevFun_val_eq_q h2, ite_eq_right h1, ite_eq_right (by omega)]
    · have h3 : x.val = q + 1 := by omega
      rw [gq2RevFun_val_eq_q1 h3, ite_eq_right h1, ite_eq_right (by omega)]

/-- **Doubly-Weakness of `G_{q+2}` (`gq2_doublyWeak`):** for every `q ≥ 3`,
`(G_{q+2}, [2^q, 1, 1])` satisfies `DoublyWeak q` (both forward and transpose). -/
theorem gq2_doublyWeak {q : ℕ} (hq : 3 ≤ q) : DoublyWeak q (gq2 q) (gq2W q) := by
  classical
  refine ⟨gq2_weak hq, ?_⟩
  intro X
  let e := gq2RevEquiv q
  let Y : Finset (Fin (q + 2)) := X.map e.toEmbedding
  have hY : 0 ≤ weakMargin q (gq2 q) (gq2W q) Y := gq2_weak hq Y
  have hout :
      ∑ y ∈ outBdry (gq2 q).transpose X, gq2W q y =
        ∑ y ∈ outBdry (gq2 q) Y, gq2W q y := by
    refine Finset.sum_equiv e ?_ ?_
    · intro y
      simp only [mem_outBdry, Y, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hyX, x, hxX, hxy⟩
        refine ⟨fun ⟨x', hx'X, hEq⟩ => hyX (e.injective hEq ▸ hx'X),
          e x, ⟨x, hxX, rfl⟩, (gq2RevFun_rel_iff hq x y).mp hxy⟩
      · rintro ⟨hyY, x', ⟨x, hxX, rfl⟩, hxy⟩
        refine ⟨fun hyX => hyY ⟨y, hyX, rfl⟩,
          x, hxX, (gq2RevFun_rel_iff hq x y).mpr hxy⟩
    · intro y _
      exact (gq2W_revFun q y).symm
  have hpow :
      ∑ y ∈ powBdry q (gq2 q).transpose X, gq2W q y =
        ∑ y ∈ powBdry q (gq2 q) Y, gq2W q y := by
    refine Finset.sum_equiv e ?_ ?_
    · intro y
      simp only [mem_powBdry, Y, Finset.mem_map, Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨hyX, x, hxX, hxy⟩
        refine ⟨fun ⟨x', hx'X, hEq⟩ => hyX (e.injective hEq ▸ hx'X),
          e x, ⟨x, hxX, rfl⟩, (gq2RevFun_relPow_iff hq q x y).mp hxy⟩
      · rintro ⟨hyY, x', ⟨x, hxX, rfl⟩, hxy⟩
        refine ⟨fun hyX => hyY ⟨y, hyX, rfl⟩,
          x, hxX, (gq2RevFun_relPow_iff hq q x y).mpr hxy⟩
    · intro y _
      exact (gq2W_revFun q y).symm
  simp only [weakMargin] at hY ⊢
  rw [hout, hpow]
  exact hY

/-- **`Hall-Circ` Holds on `G_{q+2}` (`gq2_hallCirc`):** for every `q ≥ 3`,
`(G_{q+2}, [2^q, 1, 1])` admits an explicit Eulerian circulation (flow `2` along
`0 → ⋯ → q - 1`, flow `1` on `(q - 1) → {u, v} → 0`) and hence satisfies `HallCirc`. -/
theorem gq2_hallCirc {q : ℕ} (hq : 3 ≤ q) : HallCirc (gq2 q) (gq2W q) := by
  classical
  refine hasEulerCirc_implies_hallCirc (gq2 q) (gq2W q) ?_
  let c : Fin (q + 2) → Fin (q + 2) → ℝ := fun x y =>
    if x.val + 1 < q ∧ y.val = x.val + 1 then (2 : ℝ)
    else if x.val = q - 1 ∧ (y.val = q ∨ y.val = q + 1) then 1
    else if (x.val = q ∨ x.val = q + 1) ∧ y.val = 0 then 1
    else 0
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro x y
    simp only [c]
    split_ifs <;> norm_num
  · intro x y hna
    simp only [c]
    split_ifs with h1 h2 h3
    · exfalso
      exact hna ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inr (Or.inl h1)⟩
    · exfalso
      exact hna ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inr (Or.inr (Or.inl h2))⟩
    · exfalso
      exact hna ⟨fun heq => by have := congrArg Fin.val heq; omega,
        Or.inr (Or.inr (Or.inr (Or.inr h3)))⟩
    · rfl
  · intro x
    have hx_lt : x.val < q + 2 := x.isLt
    by_cases hx1 : x.val + 1 < q
    · let y0 : Fin (q + 2) := ⟨x.val + 1, by omega⟩
      rw [Finset.sum_eq_single y0]
      · simp only [c, gq2W, y0, hx1, true_and, ↓reduceIte, show x.val < q by omega]
      · intro y _ hyne
        have hval : y.val ≠ x.val + 1 := fun h => hyne (Fin.ext h)
        simp only [c]
        split_ifs with h1 h2 h3
        · exact False.elim (hval h1.2)
        · omega
        · omega
        · rfl
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · by_cases hx2 : x.val = q - 1
      · let u : Fin (q + 2) := ⟨q, by omega⟩
        let v : Fin (q + 2) := ⟨q + 1, by omega⟩
        have huv : u ≠ v := by intro h; have := congrArg Fin.val h; simp [u, v] at this
        have hsum : ∑ y : Fin (q + 2), c x y = c x u + c x v := by
          rw [← Finset.sum_pair huv (f := fun y => c x y)]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) (fun y _ hy => ?_)
          have hyu : y.val ≠ q := fun h => by
            apply hy; rw [show y = u from Fin.ext h]; exact Finset.mem_insert_self u {v}
          have hyv : y.val ≠ q + 1 := fun h => by
            apply hy; rw [show y = v from Fin.ext h]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
          simp only [c]
          split_ifs with h1 h2 h3
          · omega
          · omega
          · omega
          · rfl
        rw [hsum]
        have hcu : c x u = 1 := by
          have hnot1 : ¬ (x.val + 1 < q ∧ u.val = x.val + 1) := by dsimp [u]; omega
          have h2 : x.val = q - 1 ∧ (u.val = q ∨ u.val = q + 1) := ⟨hx2, Or.inl rfl⟩
          simp only [c, ite_eq_right hnot1, ite_eq_left h2]
        have hcv : c x v = 1 := by
          have hnot1 : ¬ (x.val + 1 < q ∧ v.val = x.val + 1) := by dsimp [v]; omega
          have h2 : x.val = q - 1 ∧ (v.val = q ∨ v.val = q + 1) := ⟨hx2, Or.inr rfl⟩
          simp only [c, ite_eq_right hnot1, ite_eq_left h2]
        have hwx : gq2W q x = 2 := by simp [gq2W]; omega
        linarith
      · let z0 : Fin (q + 2) := ⟨0, by omega⟩
        rw [Finset.sum_eq_single z0]
        · have hxuv : x.val = q ∨ x.val = q + 1 := by omega
          have hxn : ¬ x.val < q := by omega
          have hnot1 : ¬ (x.val + 1 < q ∧ z0.val = x.val + 1) := by omega
          have hnot2 : ¬ (x.val = q - 1 ∧ (z0.val = q ∨ z0.val = q + 1)) := by omega
          have h3 : (x.val = q ∨ x.val = q + 1) ∧ z0.val = 0 := ⟨hxuv, rfl⟩
          simp only [c, gq2W, ite_eq_right hxn, ite_eq_right hnot1, ite_eq_right hnot2,
            ite_eq_left h3]
        · intro y _ hyne
          have hy0 : y.val ≠ 0 := fun h => hyne (Fin.ext h)
          simp only [c]
          split_ifs with h1 h2 h3
          · omega
          · omega
          · omega
          · rfl
        · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro y
    have hy_lt : y.val < q + 2 := y.isLt
    by_cases hy0 : y.val = 0
    · let u : Fin (q + 2) := ⟨q, by omega⟩
      let v : Fin (q + 2) := ⟨q + 1, by omega⟩
      have huv : u ≠ v := by intro h; have := congrArg Fin.val h; simp [u, v] at this
      have hsum : ∑ x : Fin (q + 2), c x y = c u y + c v y := by
        rw [← Finset.sum_pair huv (f := fun x => c x y)]
        symm
        refine Finset.sum_subset (Finset.subset_univ _) (fun x _ hx => ?_)
        have hxu : x.val ≠ q := fun h => by
          apply hx; rw [show x = u from Fin.ext h]; exact Finset.mem_insert_self u {v}
        have hxv : x.val ≠ q + 1 := fun h => by
          apply hx; rw [show x = v from Fin.ext h]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        simp only [c]
        split_ifs with h1 h2 h3
        · omega
        · omega
        · omega
        · rfl
      rw [hsum]
      have hcu : c u y = 1 := by
        have hnot1 : ¬ (u.val + 1 < q ∧ y.val = u.val + 1) := by dsimp [u]; omega
        have hnot2 : ¬ (u.val = q - 1 ∧ (y.val = q ∨ y.val = q + 1)) := by dsimp [u]; omega
        have h3 : (u.val = q ∨ u.val = q + 1) ∧ y.val = 0 := ⟨Or.inl rfl, hy0⟩
        simp only [c, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left h3]
      have hcv : c v y = 1 := by
        have hnot1 : ¬ (v.val + 1 < q ∧ y.val = v.val + 1) := by dsimp [v]; omega
        have hnot2 : ¬ (v.val = q - 1 ∧ (y.val = q ∨ y.val = q + 1)) := by dsimp [v]; omega
        have h3 : (v.val = q ∨ v.val = q + 1) ∧ y.val = 0 := ⟨Or.inr rfl, hy0⟩
        simp only [c, ite_eq_right hnot1, ite_eq_right hnot2, ite_eq_left h3]
      have hwy : gq2W q y = 2 := by simp [gq2W, hy0]; omega
      linarith
    · by_cases hylt : y.val < q
      · let x0 : Fin (q + 2) := ⟨y.val - 1, by omega⟩
        rw [Finset.sum_eq_single x0]
        · have h1 : x0.val + 1 < q ∧ y.val = x0.val + 1 := by dsimp [x0]; omega
          simp only [c, gq2W, ite_eq_left hylt, ite_eq_left h1]
        · intro x _ hxne
          have hxv : x.val ≠ y.val - 1 := fun h => hxne (Fin.ext h)
          simp only [c]
          split_ifs with h1 h2 h3
          · omega
          · omega
          · omega
          · rfl
        · intro h; exact False.elim (h (Finset.mem_univ _))
      · let x0 : Fin (q + 2) := ⟨q - 1, by omega⟩
        rw [Finset.sum_eq_single x0]
        · have hnot1 : ¬ (x0.val + 1 < q ∧ y.val = x0.val + 1) := by dsimp [x0]; omega
          have h2 : x0.val = q - 1 ∧ (y.val = q ∨ y.val = q + 1) := by dsimp [x0]; omega
          simp only [c, gq2W, ite_eq_right hylt, ite_eq_right hnot1, ite_eq_left h2]
        · intro x _ hxne
          have hxv : x.val ≠ q - 1 := fun h => hxne (Fin.ext h)
          simp only [c]
          split_ifs with h1 h2 h3
          · omega
          · omega
          · omega
          · rfl
        · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma gq2_badB_isCompat {q : ℕ} (hq : 3 ≤ q) :
    IsCompat (gq2 q).rel (gq2BadB q) := by
  refine ⟨fun v => Or.inl rfl, ?_⟩
  intro x y hxy hByx
  rcases hByx with h | ⟨hyq, hxq1⟩
  · exact h.symm
  · rcases hxy with h | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
    · exact h
    all_goals omega

private lemma gq2_badB_cfzRow_eq {q : ℕ} (hq : 3 ≤ q) (w : Fin (q + 2) → ℝ)
    (i : Fin (q + 2)) :
    cfzRow (gq2 q).rel (gq2BadB q) w i =
      if i.val = q then w ⟨q + 1, by omega⟩ else 0 := by
  classical
  have habsorb :
      ∀ k : Fin (q + 2),
        ¬ (¬ (gq2 q).rel i k ∧
          (relComp (gq2 q).rel (gq2BadB q) i k ∨ relComp (gq2BadB q) (gq2 q).rel i k)) := by
    intro k ⟨hnik, hcomp⟩
    rcases hcomp with ⟨a, hAia, hBak⟩ | ⟨b, hBib, hAbk⟩
    · rcases hBak with rfl | ⟨haq, hkq1⟩
      · exact hnik hAia
      · rcases hAia with rfl | ⟨_, _⟩ | ⟨hi, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
        · exact hnik (Or.inr (Or.inr (Or.inr (Or.inl ⟨haq, hkq1⟩))))
        · omega
        · exact hnik (Or.inr (Or.inr (Or.inl ⟨hi, Or.inr hkq1⟩)))
        · omega
        · omega
    · rcases hBib with rfl | ⟨hiq, hbq1⟩
      · exact hnik hAbk
      · rcases hAbk with rfl | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, hk0⟩
        · exact hnik (Or.inr (Or.inr (Or.inr (Or.inl ⟨hiq, hbq1⟩))))
        · omega
        · omega
        · omega
        · exact hnik (Or.inr (Or.inr (Or.inr (Or.inr ⟨Or.inl hiq, hk0⟩))))
  have hneg0 :
      ∑ k ∈ Finset.univ.filter (fun k => ¬ (gq2 q).rel i k ∧
          (relComp (gq2 q).rel (gq2BadB q) i k ∨ relComp (gq2BadB q) (gq2 q).rel i k)),
        w k = 0 := by
    refine Finset.sum_eq_zero (fun k hk => ?_)
    exact False.elim (habsorb k (Finset.mem_filter.mp hk).2)
  simp only [cfzRow, hneg0, sub_zero]
  by_cases hiq : i.val = q
  · rw [ite_eq_left hiq]
    have hst : strictOut (gq2BadB q) i = {⟨q + 1, by omega⟩} := by
      ext j
      rw [mem_strictOut, Finset.mem_singleton]
      constructor
      · rintro ⟨hji, rfl | ⟨_, hjq1⟩⟩
        · exact False.elim (hji rfl)
        · exact Fin.ext hjq1
      · rintro rfl
        exact ⟨fun h => by have := congrArg Fin.val h; simp at this; omega, Or.inr ⟨hiq, rfl⟩⟩
    rw [hst, Finset.sum_singleton]
  · rw [ite_eq_right hiq]
    have hst : strictOut (gq2BadB q) i = ∅ := by
      ext j
      rw [mem_strictOut]
      simp only [Finset.notMem_empty, iff_false]
      rintro ⟨hji, rfl | ⟨h, _⟩⟩
      · exact hji rfl
      · exact hiq h
    rw [hst, Finset.sum_empty]

/-- **1-Arc Absorbed Weak-SD Refutation on `G_{q+2}` (`gq2_refutes_weakSD`):** for every
`q ≥ 3`, the single-arc compatible relation `gq2BadB q = Δ ∪ {(q, q + 1)}` yields exact
weighted sum `∑ i, w i * cfzRow = +1 > 0`, refuting `w / W ∈ P_univ(G_{q+2}, w)`. -/
theorem gq2_refutes_weakSD {q : ℕ} (hq : 3 ≤ q) :
    IsCompat (gq2 q).rel (gq2BadB q) ∧
      ∑ i : Fin (q + 2), gq2W q i * cfzRow (gq2 q).rel (gq2BadB q) (gq2W q) i = 1 ∧
      ¬ BinaryPUniv (gq2 q) (gq2W q) (gq2W q) ∧
      ¬ InPUniv (gq2 q) (gq2W q) (gq2W q) ∧
      ¬ InPUniv (gq2 q) (gq2W q) (fun i => gq2W q i / ∑ j : Fin (q + 2), gq2W q j) ∧
      ¬ Nonempty (HallFlowCert (gq2 q) (gq2W q) (gq2W q)) := by
  have hcompat := gq2_badB_isCompat hq
  have hsum :
      ∑ i : Fin (q + 2), gq2W q i * cfzRow (gq2 q).rel (gq2BadB q) (gq2W q) i = 1 := by
    let u : Fin (q + 2) := ⟨q, by omega⟩
    rw [Finset.sum_eq_single u]
    · rw [gq2_badB_cfzRow_eq hq]
      simp [u, gq2W]
    · intro i _ hiu
      rw [gq2_badB_cfzRow_eq hq]
      have hne : i.val ≠ q := fun h => hiu (Fin.ext h)
      simp [hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hnot_bin : ¬ BinaryPUniv (gq2 q) (gq2W q) (gq2W q) := by
    intro hB
    have := hB (gq2BadB q) hcompat
    linarith
  have hnot_in : ¬ InPUniv (gq2 q) (gq2W q) (gq2W q) :=
    fun h => hnot_bin (inPUniv_implies_binaryPUniv _ _ _ h)
  have hW_pos : 0 < ∑ j : Fin (q + 2), gq2W q j := by
    rw [gq2W_sum_univ]
    positivity
  have hnot_norm :
      ¬ InPUniv (gq2 q) (gq2W q) (fun i => gq2W q i / ∑ j : Fin (q + 2), gq2W q j) := by
    rwa [inPUniv_scale_iff _ _ _ hW_pos]
  have hnot_cert : ¬ Nonempty (HallFlowCert (gq2 q) (gq2W q) (gq2W q)) := by
    rintro ⟨cert⟩
    exact hnot_in (hallFlowCert_implies_inPUniv _ _ _ cert)
  exact ⟨hcompat, hsum, hnot_bin, hnot_in, hnot_norm, hnot_cert⟩

/-- **Master All-`q` Doubly-Weak + `Hall-Circ` Refutation (`gq2_master_refutation`):**
bundles all seven certified properties of `G_{q+2} = C_{q+1}[1^q, T_2]` for every `q ≥ 3`. -/
theorem gq2_master_refutation (q : ℕ) (hq : 3 ≤ q) :
    StronglyConnected (gq2 q) ∧
      HasDirectedGirthGt (gq2 q) q ∧
      DoublyWeak q (gq2 q) (gq2W q) ∧
      HallCirc (gq2 q) (gq2W q) ∧
      (∀ i : Fin (q + 2), 0 < gq2W q i) ∧
      ∑ i : Fin (q + 2), gq2W q i * cfzRow (gq2 q).rel (gq2BadB q) (gq2W q) i = 1 ∧
      ¬ InPUniv (gq2 q) (gq2W q) (fun i => gq2W q i / ∑ j : Fin (q + 2), gq2W q j) := by
  have hg := gq2_girth_gt hq
  have hr := gq2_refutes_weakSD hq
  exact ⟨gq2_stronglyConnected hq, hg.2, gq2_doublyWeak hq, gq2_hallCirc hq,
    gq2W_pos q, hr.2.1, hr.2.2.2.2.1⟩

end AllQFamily

/-! ## Section 3: Prime SC Tight-Singleton `M_3 w = 0` Refutation (`A6_31`, `Fin 6`) -/

section TightSingletonA631

private lemma testBit_bit_add_two_mul_zero (p : Prop) [Decidable p] (m : ℕ) :
    Nat.testBit ((if p then 1 else 0) + 2 * m) 0 = decide p := by
  by_cases hp : p
  · simp only [ite_eq_left hp, decide_eq_true_eq.mpr hp, Nat.testBit_zero]
    have : (1 + 2 * m) % 2 = 1 := by omega
    simp [this]
  · simp only [ite_eq_right hp, decide_eq_false_iff_not.mpr hp, zero_add, Nat.testBit_zero]
    have : (2 * m) % 2 = 0 := by omega
    simp [this]

private lemma testBit_bit_add_two_mul_succ (p : Prop) [Decidable p] (m k : ℕ) :
    Nat.testBit ((if p then 1 else 0) + 2 * m) (k + 1) = Nat.testBit m k := by
  by_cases hp : p
  · simp only [ite_eq_left hp]
    rw [Nat.testBit_succ, show (1 + 2 * m) / 2 = m by omega]
  · simp only [ite_eq_right hp, zero_add]
    rw [Nat.testBit_succ, show (2 * m) / 2 = m by omega]

/-- Boolean reflexive adjacency matrix of `A6_31` on `Fin 6`. -/
def a6_31Adj (u v : Fin 6) : Bool :=
  u == v ||
    (u == 0 && v == 1) ||
    (u == 1 && v == 2) ||
    (u == 2 && (v == 3 || v == 4)) ||
    (u == 3 && (v == 0 || v == 5)) ||
    (u == 4 && (v == 3 || v == 5)) ||
    (u == 5 && v == 1)

/-- The reflexive relation `A6_31` on `Fin 6`. -/
def a6_31 : ReflRel (Fin 6) where
  rel u v := a6_31Adj u v = true
  refl v := by fin_cases v <;> decide

/-- Integer weights `w = ![2, 4, 4, 3, 1, 2]` (`W = 16`) on `A6_31`. -/
def a6_31W : Fin 6 → ℝ :=
  ![2, 4, 4, 3, 1, 2]

private def a6_31WNat : Fin 6 → ℕ :=
  ![2, 4, 4, 3, 1, 2]

private lemma a6_31W_eq_natCast (i : Fin 6) : a6_31W i = (a6_31WNat i : ℝ) := by
  fin_cases i <;> simp [a6_31W, a6_31WNat]

/-- 1-arc compatible relation `Δ ∪ {(4, 3)}` refuting `w / W ∈ P_univ(A6_31, w)`. -/
def a6_31BadB (u v : Fin 6) : Prop :=
  u = v ∨ (u = 4 ∧ v = 3)

/-- 1-arc indicator `1_{(4, 0)}` refuting `w / W` closing `Statement (M)` on `A6_31`. -/
def a6_31BadZM (e : Fin 6 × Fin 6) : ℝ :=
  if e = (4, 0) then (1 : ℝ) else 0

private def boolPow6 (adj : Fin 6 → Fin 6 → Bool) : ℕ → Fin 6 → Fin 6 → Bool
  | 0 => fun u v => u == v
  | k + 1 => fun u v => decide (∃ x : Fin 6, boolPow6 adj k u x = true ∧ adj x v = true)

private lemma relPow_a6_31_iff :
    ∀ k : ℕ, ∀ u v : Fin 6, relPow a6_31.rel k u v ↔ boolPow6 a6_31Adj k u v = true
  | 0, u, v => by simp [relPow, boolPow6]
  | k + 1, u, v => by
    simp only [relPow, boolPow6, decide_eq_true_eq, a6_31]
    exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, (relPow_a6_31_iff k u x).mp h1, h2⟩,
      fun ⟨x, h1, h2⟩ => ⟨x, (relPow_a6_31_iff k u x).mpr h1, h2⟩⟩

private def a6_31Pow3 (u v : Fin 6) : Bool :=
  boolPow6 a6_31Adj 3 u v

private def a6_31SBool (i j : Fin 6) : Bool :=
  decide (j ≠ i ∧ a6_31Adj i j = false ∧
    ∃ u : Fin 6, u ≠ i ∧ a6_31Adj i u = true ∧ a6_31Adj u j = true)

private def maskMem6 (m : Fin 64) (i : Fin 6) : Bool :=
  Nat.testBit m.val i.val

private def maskCard6 (m : Fin 64) : ℕ :=
  ∑ i : Fin 6, if maskMem6 m i then 1 else 0

private def a6_31IsNontrivialModule (m : Fin 64) : Bool :=
  let c := maskCard6 m
  decide (2 ≤ c ∧ c < 6 ∧
    ∀ u v x : Fin 6, maskMem6 m u = true → maskMem6 m v = true → maskMem6 m x = false →
      a6_31Adj u x = a6_31Adj v x ∧ a6_31Adj x u = a6_31Adj x v)

private def a6_31WeakCheck (m : Fin 64) : Bool :=
  let wOut := ∑ y : Fin 6,
    if maskMem6 m y = false ∧ ∃ x : Fin 6, maskMem6 m x = true ∧ a6_31Adj x y = true then
      a6_31WNat y
    else 0
  let wPow := ∑ y : Fin 6,
    if maskMem6 m y = false ∧ ∃ x : Fin 6, maskMem6 m x = true ∧ a6_31Pow3 x y = true then
      a6_31WNat y
    else 0
  decide (wPow ≤ 3 * wOut)

private lemma finset_to_mask6 (X : Finset (Fin 6)) :
    ∃ m : Fin 64, ∀ i : Fin 6, (i ∈ X) ↔ maskMem6 m i = true := by
  let b : Fin 6 → ℕ := fun i => if i ∈ X then 1 else 0
  have hb : ∀ i : Fin 6, b i ≤ 1 := fun i => by simp only [b]; split_ifs <;> omega
  let val : ℕ := b 0 + 2 * (b 1 + 2 * (b 2 + 2 * (b 3 + 2 * (b 4 + 2 * b 5))))
  have hval_lt : val < 64 := by
    have h0 := hb 0; have h1 := hb 1; have h2 := hb 2
    have h3 := hb 3; have h4 := hb 4; have h5 := hb 5
    omega
  refine ⟨⟨val, hval_lt⟩, fun i => ?_⟩
  have hbit : Nat.testBit val i.val = decide (i ∈ X) := by
    fin_cases i
    · change Nat.testBit val 0 = decide ((0 : Fin 6) ∈ X)
      simp only [val, b]
      rw [testBit_bit_add_two_mul_zero]
    · change Nat.testBit val 1 = decide ((1 : Fin 6) ∈ X)
      simp only [val, b]
      rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_zero]
    · change Nat.testBit val 2 = decide ((2 : Fin 6) ∈ X)
      simp only [val, b]
      rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
        testBit_bit_add_two_mul_zero]
    · change Nat.testBit val 3 = decide ((3 : Fin 6) ∈ X)
      simp only [val, b]
      rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
        testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_zero]
    · change Nat.testBit val 4 = decide ((4 : Fin 6) ∈ X)
      simp only [val, b]
      rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
        testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
        testBit_bit_add_two_mul_zero]
    · change Nat.testBit val 5 = decide ((5 : Fin 6) ∈ X)
      simp only [val, b]
      rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
        testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
        testBit_bit_add_two_mul_succ]
      have h5 := testBit_bit_add_two_mul_zero ((5 : Fin 6) ∈ X) 0
      simpa using h5
  simp [maskMem6, hbit]

private lemma a6_31_c3_bool :
    ∀ u v w : Fin 6,
      (a6_31Adj u v && a6_31Adj v w && a6_31Adj w u) = true → u = v ∧ v = w := by
  decide

private lemma a6_31_reach6_bool :
    ∀ u v : Fin 6, boolPow6 a6_31Adj 6 u v = true := by
  decide

private lemma a6_31_no_module_bool :
    ∀ m : Fin 64, a6_31IsNontrivialModule m = false := by
  decide

private lemma a6_31_weak_bool :
    ∀ m : Fin 64, a6_31WeakCheck m = true := by
  decide

private lemma a6_31_M3_nat :
    ∀ i : Fin 6,
      3 * (∑ y : Fin 6, if y ≠ i ∧ a6_31Adj i y = true then a6_31WNat y else 0) =
        ∑ y : Fin 6, if y ≠ i ∧ a6_31Pow3 i y = true then a6_31WNat y else 0 := by
  decide

private lemma a6_31_payoff_int :
    ∀ i : Fin 6,
      (∑ j : Fin 6, if j ≠ i ∧ a6_31Adj i j = true then (a6_31WNat j : ℤ) else 0) -
      (∑ j : Fin 6, if a6_31SBool i j = true then (a6_31WNat j : ℤ) else 0) +
      (∑ j : Fin 6, if a6_31SBool i j = true ∧ (i, j) = (4, 0) then (a6_31WNat j : ℤ) else 0) =
      if i = 4 then (1 : ℤ) else 0 := by
  decide

/-- **Structure of `A6_31` (`a6_31_structure`):** `A6_31` is `C_3`-free, strongly connected,
prime (module-free), and has strictly positive weights `a6_31W`. -/
theorem a6_31_structure :
    IsC3Free a6_31 ∧ StronglyConnected a6_31 ∧ IsPrime a6_31 ∧ (∀ i : Fin 6, 0 < a6_31W i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u v w huv hvw hwu
    exact a6_31_c3_bool u v w (by simp [a6_31] at huv hvw hwu; simp [huv, hvw, hwu])
  · intro u v
    exact ⟨6, (relPow_a6_31_iff 6 u v).mpr (a6_31_reach6_bool u v)⟩
  · intro M hM2 hM6 hmod
    obtain ⟨m, hm⟩ := finset_to_mask6 M
    have hcard : maskCard6 m = M.card := by
      simp only [maskCard6, Finset.card_eq_sum_ones]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext i
      simp [hm i]
    have htrue : a6_31IsNontrivialModule m = true := by
      simp only [a6_31IsNontrivialModule, hcard, decide_eq_true_eq]
      refine ⟨hM2, hM6, fun u v x hu hv hx => ?_⟩
      have huM : u ∈ M := (hm u).mpr hu
      have hvM : v ∈ M := (hm v).mpr hv
      have hxM : x ∉ M := fun h => by rw [(hm x).mp h] at hx; exact Bool.noConfusion hx
      have h := hmod u huM v hvM x hxM
      exact ⟨Bool.eq_iff_iff.mpr h.1, Bool.eq_iff_iff.mpr h.2⟩
    rw [a6_31_no_module_bool m] at htrue
    exact Bool.noConfusion htrue
  · intro i
    fin_cases i <;> simp [a6_31W]

/-- **Tight-Singleton Weakness of `A6_31` (`a6_31_weak_and_M3_zero`):** `(A6_31, w)` satisfies
`Weak 3` across all `64` subsets AND `M_3 w = 0` identically on all `6` vertices. -/
theorem a6_31_weak_and_M3_zero :
    Weak 3 a6_31 a6_31W ∧ (∀ i : Fin 6, weakMargin 3 a6_31 a6_31W {i} = 0) := by
  classical
  constructor
  · intro X
    obtain ⟨m, hm⟩ := finset_to_mask6 X
    have hchk := a6_31_weak_bool m
    simp only [a6_31WeakCheck, decide_eq_true_eq] at hchk
    have hout_eq :
        ∑ y ∈ outBdry a6_31 X, a6_31W y =
          ((∑ y : Fin 6,
            if maskMem6 m y = false ∧ ∃ x : Fin 6, maskMem6 m x = true ∧ a6_31Adj x y = true then
              a6_31WNat y else 0 : ℕ) : ℝ) := by
      rw [sum_eq_sum_ite_mem (outBdry a6_31 X) a6_31W
        (fun y => maskMem6 m y = false ∧ ∃ x : Fin 6, maskMem6 m x = true ∧ a6_31Adj x y = true)]
      · rw [Nat.cast_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        split_ifs
        · exact a6_31W_eq_natCast y
        · simp
      · intro y
        rw [mem_outBdry]
        simp only [Bool.eq_false_iff, ne_eq, ← hm, a6_31]
    have hpow_eq :
        ∑ y ∈ powBdry 3 a6_31 X, a6_31W y =
          ((∑ y : Fin 6,
            if maskMem6 m y = false ∧ ∃ x : Fin 6, maskMem6 m x = true ∧ a6_31Pow3 x y = true then
              a6_31WNat y else 0 : ℕ) : ℝ) := by
      rw [sum_eq_sum_ite_mem (powBdry 3 a6_31 X) a6_31W
        (fun y => maskMem6 m y = false ∧ ∃ x : Fin 6, maskMem6 m x = true ∧ a6_31Pow3 x y = true)]
      · rw [Nat.cast_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        split_ifs
        · exact a6_31W_eq_natCast y
        · simp
      · intro y
        rw [mem_powBdry]
        simp only [Bool.eq_false_iff, ne_eq, ← hm, a6_31Pow3, ← relPow_a6_31_iff]
    simp only [weakMargin, Nat.cast_ofNat, hout_eq, hpow_eq]
    have hchkR :
        ((∑ y : Fin 6,
            if maskMem6 m y = false ∧ ∃ x : Fin 6, maskMem6 m x = true ∧ a6_31Pow3 x y = true then
              a6_31WNat y else 0 : ℕ) : ℝ) ≤
        3 * ((∑ y : Fin 6,
            if maskMem6 m y = false ∧ ∃ x : Fin 6, maskMem6 m x = true ∧ a6_31Adj x y = true then
              a6_31WNat y else 0 : ℕ) : ℝ) := by
      exact_mod_cast hchk
    linarith
  · intro i
    have h1 :
        ∑ y ∈ outBdry a6_31 {i}, a6_31W y =
          ((∑ y : Fin 6, if y ≠ i ∧ a6_31Adj i y = true then a6_31WNat y else 0 : ℕ) : ℝ) := by
      rw [outBdry_singleton,
        sum_eq_sum_ite_mem (strictOut a6_31.rel i) a6_31W (fun y => y ≠ i ∧ a6_31Adj i y = true)]
      · rw [Nat.cast_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        split_ifs
        · exact a6_31W_eq_natCast y
        · simp
      · intro y
        rw [mem_strictOut]
        rfl
    have h3 :
        ∑ y ∈ powBdry 3 a6_31 {i}, a6_31W y =
          ((∑ y : Fin 6, if y ≠ i ∧ a6_31Pow3 i y = true then a6_31WNat y else 0 : ℕ) : ℝ) := by
      rw [powBdry_singleton,
        sum_eq_sum_ite_mem (strictOut (relPow a6_31.rel 3) i) a6_31W
          (fun y => y ≠ i ∧ a6_31Pow3 i y = true)]
      · rw [Nat.cast_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        split_ifs
        · exact a6_31W_eq_natCast y
        · simp
      · intro y
        rw [mem_strictOut, a6_31Pow3, relPow_a6_31_iff]
    simp only [weakMargin, Nat.cast_ofNat, h1, h3]
    have hM3R :
        3 * ((∑ y : Fin 6, if y ≠ i ∧ a6_31Adj i y = true then a6_31WNat y else 0 : ℕ) : ℝ) =
          ((∑ y : Fin 6, if y ≠ i ∧ a6_31Pow3 i y = true then a6_31WNat y else 0 : ℕ) : ℝ) := by
      exact_mod_cast a6_31_M3_nat i
    linarith

/-- **`Hall-Circ` Holds on `A6_31` (`a6_31_hallCirc`):** certified by the explicit integer
Eulerian circulation `(0,1)↦2, (1,2)↦4, (2,3)↦3, (2,4)↦1, (3,0)↦2, (3,5)↦1, (4,5)↦1, (5,1)↦2`. -/
theorem a6_31_hallCirc : HallCirc a6_31 a6_31W := by
  refine hasEulerCirc_implies_hallCirc a6_31 a6_31W ?_
  let c : Fin 6 → Fin 6 → ℝ := fun u v =>
    if u = 0 ∧ v = 1 then 2
    else if u = 1 ∧ v = 2 then 4
    else if u = 2 ∧ v = 3 then 3
    else if u = 2 ∧ v = 4 then 1
    else if u = 3 ∧ v = 0 then 2
    else if u = 3 ∧ v = 5 then 1
    else if u = 4 ∧ v = 5 then 1
    else if u = 5 ∧ v = 1 then 2
    else 0
  refine ⟨c, ?_, ?_, ?_, ?_⟩
  · intro u v
    fin_cases u <;> fin_cases v <;> simp [c]
  · intro u v hna
    fin_cases u <;> fin_cases v <;>
      simp [c, a6_31, a6_31Adj] at hna ⊢
  · intro u
    fin_cases u <;> simp [c, a6_31W, Fin.sum_univ_six] <;> norm_num
  · intro v
    fin_cases v <;> simp [c, a6_31W, Fin.sum_univ_six] <;> norm_num

private lemma mem_S_a6_31_iff (i j : Fin 6) : j ∈ S a6_31 i ↔ a6_31SBool i j = true := by
  rw [mem_S, a6_31SBool, decide_eq_true_eq]
  simp only [mem_N, a6_31, Bool.eq_false_iff, ne_eq, and_assoc]

private lemma a6_31_notMem_gamma_40 (i k : Fin 6) (hk : k ∈ T a6_31 i) :
    ((4 : Fin 6), (0 : Fin 6)) ∉ Gamma a6_31 i k := by
  intro hmem
  rcases mem_Gamma.mp hmem with ⟨j, hjS, hjk, hEq⟩ | ⟨u, huN, hkSu, hEq⟩
  · have hi4 : i = 4 := (Prod.mk.inj hEq).1
    have hj0 : j = 0 := (Prod.mk.inj hEq).2
    subst hi4; subst hj0
    rcases mem_T.mp hk with ⟨hk4, hkN, hkS, _⟩
    have hjk' : a6_31Adj 0 k = true := hjk
    have hk_cases : k = 0 ∨ k = 1 := by
      fin_cases k <;> simp [a6_31Adj] at hjk' ⊢
    rcases hk_cases with rfl | rfl
    · exact hkS ((mem_S_a6_31_iff 4 0).mpr (by decide))
    · exact hkS ((mem_S_a6_31_iff 4 1).mpr (by decide))
  · have hu4 : u = 4 := (Prod.mk.inj hEq).1
    have hk0 : k = 0 := (Prod.mk.inj hEq).2
    subst hu4; subst hk0
    have huN' := mem_N.mp huN
    have hi2 : i = 2 := by
      fin_cases i <;> simp [a6_31, a6_31Adj] at huN' ⊢
    subst hi2
    exact (mem_T.mp hk).2.2.1 ((mem_S_a6_31_iff 2 0).mpr (by decide))

/-- **Non-`z^(3)` 1-Arc Refutation of Both `P_univ` and Statement `(M)` on `A6_31`
(`a6_31_refutes_Puniv_and_M`):** even with `M_3 w = 0` identically and `HallCirc = True`,
`w / W` fails `P_univ` at the 1-arc `{(4, 3)}` (`+1 > 0`) AND fails Statement `(M)` at the
1-arc `{(4, 0)}` (`+1 > 0`). -/
theorem a6_31_refutes_Puniv_and_M :
    IsCompat a6_31.rel a6_31BadB ∧
      ∑ i : Fin 6, a6_31W i * cfzRow a6_31.rel a6_31BadB a6_31W i = 1 ∧
      ¬ InPUniv a6_31 a6_31W a6_31W ∧
      ¬ InPUniv a6_31 a6_31W (fun i => a6_31W i / ∑ j : Fin 6, a6_31W j) ∧
      (∀ e : Fin 6 × Fin 6, 0 ≤ a6_31BadZM e ∧ a6_31BadZM e ≤ 1) ∧
      ∑ i : Fin 6, a6_31W i * payoff a6_31 a6_31W a6_31BadZM i = 1 ∧
      ¬ ClosesM a6_31 a6_31W a6_31W ∧
      ¬ ClosesM a6_31 a6_31W (fun i => a6_31W i / ∑ j : Fin 6, a6_31W j) := by
  classical
  have hcompat : IsCompat a6_31.rel a6_31BadB := by
    refine ⟨fun v => Or.inl rfl, ?_⟩
    intro u v huv hBvu
    rcases hBvu with h | ⟨rfl, rfl⟩
    · exact h.symm
    · simp [a6_31, a6_31Adj] at huv
  have hcfz_row :
      ∀ i : Fin 6, cfzRow a6_31.rel a6_31BadB a6_31W i = if i = 4 then (1 : ℝ) else 0 := by
    intro i
    have hcomp_iff : ∀ k : Fin 6,
        (¬ a6_31.rel i k ∧
          (relComp a6_31.rel a6_31BadB i k ∨ relComp a6_31BadB a6_31.rel i k)) ↔
        (i = 4 ∧ k = 0) := by
      intro k
      constructor
      · rintro ⟨hnik, ⟨a, hAia, rfl | ⟨rfl, rfl⟩⟩ | ⟨b, rfl | ⟨rfl, rfl⟩, hAbk⟩⟩
        · exact False.elim (hnik hAia)
        · fin_cases i <;> simp [a6_31, a6_31Adj] at hAia hnik
        · exact False.elim (hnik hAbk)
        · fin_cases k <;> simp [a6_31, a6_31Adj] at hAbk hnik ⊢
      · rintro ⟨rfl, rfl⟩
        exact ⟨by simp [a6_31, a6_31Adj], Or.inr ⟨3, Or.inr ⟨rfl, rfl⟩, rfl⟩⟩
    have hpos :
        ∑ j ∈ strictOut a6_31BadB i, a6_31W j =
          ∑ j : Fin 6, if j ≠ i ∧ a6_31BadB i j then a6_31W j else 0 :=
      sum_eq_sum_ite_mem _ _ _ (fun j => mem_strictOut)
    have hneg :
        ∑ k ∈ Finset.univ.filter (fun k => ¬ a6_31.rel i k ∧
            (relComp a6_31.rel a6_31BadB i k ∨ relComp a6_31BadB a6_31.rel i k)), a6_31W k =
          ∑ k : Fin 6, if i = 4 ∧ k = 0 then a6_31W k else 0 :=
      sum_eq_sum_ite_mem _ _ _ (fun k => by simp [hcomp_iff k])
    simp only [cfzRow, hpos, hneg]
    fin_cases i <;> simp [Fin.sum_univ_six, a6_31BadB, a6_31W]
    norm_num
  have hcfz_sum : ∑ i : Fin 6, a6_31W i * cfzRow a6_31.rel a6_31BadB a6_31W i = 1 := by
    simp_rw [hcfz_row]
    simp only [Fin.sum_univ_six, a6_31W]
    norm_num
  have hnot_puniv : ¬ InPUniv a6_31 a6_31W a6_31W := by
    intro hP
    have hle := inPUniv_implies_binaryPUniv a6_31 a6_31W a6_31W hP a6_31BadB hcompat
    linarith
  have hW_pos : 0 < ∑ j : Fin 6, a6_31W j := by
    simp only [Fin.sum_univ_six, a6_31W]
    norm_num
  have hnot_puniv_norm :
      ¬ InPUniv a6_31 a6_31W (fun i => a6_31W i / ∑ j : Fin 6, a6_31W j) := by
    rwa [inPUniv_scale_iff _ _ _ hW_pos]
  have hzM_Icc : ∀ e : Fin 6 × Fin 6, 0 ≤ a6_31BadZM e ∧ a6_31BadZM e ≤ 1 := by
    intro e
    simp only [a6_31BadZM]
    split_ifs <;> norm_num
  have hpayoff_eval :
      ∀ i : Fin 6, payoff a6_31 a6_31W a6_31BadZM i = if i = 4 then (1 : ℝ) else 0 := by
    intro i
    have hT0 :
        ∑ k ∈ T a6_31 i,
          a6_31W k * (if h : (Gamma a6_31 i k).Nonempty then
            (Gamma a6_31 i k).sup' h a6_31BadZM else 0) = 0 := by
      refine Finset.sum_eq_zero (fun k hk => ?_)
      have hsup0 :
          (if h : (Gamma a6_31 i k).Nonempty then
            (Gamma a6_31 i k).sup' h a6_31BadZM else 0) = 0 := by
        by_cases hne : (Gamma a6_31 i k).Nonempty
        · rw [dite_eq_left hne]
          refine le_antisymm ?_ ?_
          · refine Finset.sup'_le hne _ (fun e he => ?_)
            have hne40 : e ≠ (4, 0) := fun h => a6_31_notMem_gamma_40 i k hk (h ▸ he)
            simp [a6_31BadZM, hne40]
          · obtain ⟨e, he⟩ := hne
            exact le_trans (hzM_Icc e).1 (Finset.le_sup' a6_31BadZM he)
        · rw [dite_eq_right hne]
      rw [hsup0, mul_zero]
    have hN_eq :
        ∑ j ∈ N a6_31 i, a6_31W j =
          ((∑ j : Fin 6,
            if j ≠ i ∧ a6_31Adj i j = true then (a6_31WNat j : ℤ) else 0 : ℤ) : ℝ) := by
      rw [sum_eq_sum_ite_mem (N a6_31 i) a6_31W (fun j => j ≠ i ∧ a6_31Adj i j = true)
        (fun j => mem_N)]
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs
      · simp [a6_31W_eq_natCast]
      · simp
    have hS_eq :
        ∑ j ∈ S a6_31 i, a6_31W j =
          ((∑ j : Fin 6, if a6_31SBool i j = true then (a6_31WNat j : ℤ) else 0 : ℤ) : ℝ) := by
      rw [sum_eq_sum_ite_mem (S a6_31 i) a6_31W (fun j => a6_31SBool i j = true)
        (fun j => mem_S_a6_31_iff i j)]
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      split_ifs
      · simp [a6_31W_eq_natCast]
      · simp
    have hSz_eq :
        ∑ j ∈ S a6_31 i, a6_31W j * a6_31BadZM (i, j) =
          ((∑ j : Fin 6, if a6_31SBool i j = true ∧ (i, j) = (4, 0)
              then (a6_31WNat j : ℤ) else 0 : ℤ) : ℝ) := by
      rw [sum_eq_sum_ite_mem (S a6_31 i) (fun j => a6_31W j * a6_31BadZM (i, j))
        (fun j => a6_31SBool i j = true) (fun j => mem_S_a6_31_iff i j)]
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp only [a6_31BadZM]
      by_cases h1 : a6_31SBool i j = true <;> by_cases h2 : (i, j) = (4, 0) <;>
        simp [h1, h2, a6_31W_eq_natCast]
    have hintR :
        ((∑ j : Fin 6, if j ≠ i ∧ a6_31Adj i j = true then (a6_31WNat j : ℤ) else 0 : ℤ) : ℝ) -
        ((∑ j : Fin 6, if a6_31SBool i j = true then (a6_31WNat j : ℤ) else 0 : ℤ) : ℝ) +
        ((∑ j : Fin 6, if a6_31SBool i j = true ∧ (i, j) = (4, 0)
            then (a6_31WNat j : ℤ) else 0 : ℤ) : ℝ) =
        if i = 4 then (1 : ℝ) else 0 := by
      have hcast := congrArg (Int.cast (R := ℝ)) (a6_31_payoff_int i)
      simp only [Int.cast_add, Int.cast_sub] at hcast
      rw [hcast]
      split_ifs <;> norm_num
    rw [payoff, hT0, sub_zero, hN_eq, hS_eq, hSz_eq]
    exact hintR
  have hM_sum : ∑ i : Fin 6, a6_31W i * payoff a6_31 a6_31W a6_31BadZM i = 1 := by
    simp_rw [hpayoff_eval]
    simp only [Fin.sum_univ_six, a6_31W]
    norm_num
  have hnot_M : ¬ ClosesM a6_31 a6_31W a6_31W := by
    intro hM
    have hle := hM a6_31BadZM hzM_Icc
    linarith
  have hnot_M_norm :
      ¬ ClosesM a6_31 a6_31W (fun i => a6_31W i / ∑ j : Fin 6, a6_31W j) := by
    rwa [closesM_scale_iff _ _ _ hW_pos]
  exact ⟨hcompat, hcfz_sum, hnot_puniv, hnot_puniv_norm, hzM_Icc, hM_sum, hnot_M, hnot_M_norm⟩

end TightSingletonA631

/-! ## Section 4: Unconditional SCC-Isolation Theorem & Sharpness Witness `C4_src0` -/

section SCCIsolation

/-- A vertex subset `S` is out-closed under `A` (`S A = S`) if no arc leaves `S`. -/
def IsOutClosed {V : Type*} (A : ReflRel V) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v : V, A.rel u v → v ∈ S

/-- **Unconditional SCC-Isolation Theorem (`scc_isolation_of_selfDual_univCFZ`):**
for EVERY finite reflexive relation `A` and EVERY strictly positive weight vector `w > 0`,
if `BinaryPUniv A w w` holds (`∀ B ∈ B(A), ∑ i, w i * cfzRow A B w i ≤ 0`), then:
1. every out-closed subset `S` has zero incoming arcs from `V \ S`,
2. every arc `u → v` has a directed return path `v ↝ u`, and
3. reachability is symmetric (`Reachable A u v ↔ Reachable A v u`, i.e., every weakly
   connected component is strongly connected). -/
theorem scc_isolation_of_selfDual_univCFZ {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) (hw_pos : ∀ i : V, 0 < w i)
    (hbin : BinaryPUniv A w w) :
    (∀ S : Finset V, IsOutClosed A S → ∀ u : V, u ∉ S → ∀ v ∈ S, ¬ A.rel u v) ∧
      (∀ u v : V, A.rel u v → Reachable A v u) ∧
      (∀ u v : V, Reachable A u v ↔ Reachable A v u) := by
  classical
  have hcut :
      ∀ S : Finset V, IsOutClosed A S → ∀ u : V, u ∉ S → ∀ v ∈ S, ¬ A.rel u v := by
    intro S hS
    let B : V → V → Prop := fun x y => x = y ∨ (x ∉ S ∧ y ∈ S)
    have hB_compat : IsCompat A.rel B := by
      refine ⟨fun v => Or.inl rfl, ?_⟩
      intro x y hAxy hByx
      rcases hByx with h | ⟨hyS, hxS⟩
      · exact h.symm
      · exact False.elim (hyS (hS x hxS y hAxy))
    have hrow :
        ∀ i : V,
          cfzRow A.rel B w i =
            if i ∉ S then ∑ k ∈ S.filter (fun k => A.rel i k), w k else 0 := by
      intro i
      by_cases hiS : i ∈ S
      · rw [ite_eq_right (not_not.mpr hiS)]
        have hst : strictOut B i = ∅ := by
          ext j
          rw [mem_strictOut]
          simp only [B, Finset.notMem_empty, iff_false]
          rintro ⟨hji, rfl | ⟨hi, _⟩⟩
          · exact hji rfl
          · exact hi hiS
        have hneg :
            Finset.univ.filter (fun k => ¬ A.rel i k ∧
              (relComp A.rel B i k ∨ relComp B A.rel i k)) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
          rintro ⟨hnik, ⟨a, hAia, rfl | ⟨haS, _⟩⟩ | ⟨b, rfl | ⟨hi, _⟩, hAbk⟩⟩
          · exact hnik hAia
          · exact haS (hS i hiS a hAia)
          · exact hnik hAbk
          · exact hi hiS
        simp [cfzRow, hst, hneg]
      · rw [ite_eq_left hiS]
        have hst : strictOut B i = S := by
          ext j
          rw [mem_strictOut]
          constructor
          · rintro ⟨hji, rfl | ⟨_, hjS⟩⟩
            · exact False.elim (hji rfl)
            · exact hjS
          · intro hjS
            exact ⟨fun h => hiS (h ▸ hjS), Or.inr ⟨hiS, hjS⟩⟩
        have hneg :
            Finset.univ.filter (fun k => ¬ A.rel i k ∧
              (relComp A.rel B i k ∨ relComp B A.rel i k)) =
            S.filter (fun k => ¬ A.rel i k) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hnik, ⟨a, hAia, rfl | ⟨_, hkS⟩⟩ | ⟨b, rfl | ⟨_, hbS⟩, hAbk⟩⟩
            · exact False.elim (hnik hAia)
            · exact ⟨hkS, hnik⟩
            · exact False.elim (hnik hAbk)
            · exact ⟨hS b hbS k hAbk, hnik⟩
          · rintro ⟨hkS, hnik⟩
            exact ⟨hnik, Or.inl ⟨i, A.refl i, Or.inr ⟨hiS, hkS⟩⟩⟩
        simp only [cfzRow, hst, hneg]
        have hpart := (Finset.sum_filter_add_sum_filter_not S (fun k => A.rel i k) w).symm
        linarith
    have hsum_le := hbin B hB_compat
    have hsum_eq :
        ∑ i : V, w i * cfzRow A.rel B w i =
          ∑ i ∈ Finset.univ.filter (fun i => i ∉ S),
            w i * ∑ k ∈ S.filter (fun k => A.rel i k), w k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [hrow i]
      split_ifs <;> ring
    rw [hsum_eq] at hsum_le
    intro u huS v hvS hAuv
    have hterm_pos : 0 < w u * ∑ k ∈ S.filter (fun k => A.rel u k), w k := by
      have hinner_pos : 0 < ∑ k ∈ S.filter (fun k => A.rel u k), w k := by
        have hv_mem : v ∈ S.filter (fun k => A.rel u k) := Finset.mem_filter.mpr ⟨hvS, hAuv⟩
        have hle := Finset.single_le_sum (fun k _ => (hw_pos k).le) hv_mem
        linarith [hw_pos v]
      exact mul_pos (hw_pos u) hinner_pos
    have hall_nonneg :
        ∀ i ∈ Finset.univ.filter (fun i => i ∉ S),
          0 ≤ w i * ∑ k ∈ S.filter (fun k => A.rel i k), w k := by
      intro i _
      exact mul_nonneg (hw_pos i).le (Finset.sum_nonneg (fun k _ => (hw_pos k).le))
    have hle := Finset.single_le_sum hall_nonneg
      (Finset.mem_filter.mpr ⟨Finset.mem_univ u, huS⟩)
    linarith
  have harc_ret : ∀ u v : V, A.rel u v → Reachable A v u := by
    intro u v hAuv
    let S : Finset V := Finset.univ.filter (fun x => Reachable A v x)
    have hS : IsOutClosed A S := by
      intro x hxS y hAxy
      have hvx : Reachable A v x := (Finset.mem_filter.mp hxS).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y,
        reachable_trans A hvx ⟨1, (relPow_one_iff _ _ _).mpr hAxy⟩⟩
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ v, reachable_refl A v⟩
    by_contra hnot
    have hu_notS : u ∉ S := fun huS => hnot (Finset.mem_filter.mp huS).2
    exact hcut S hS u hu_notS v hvS hAuv
  have hsymm : ∀ u v : V, Reachable A u v ↔ Reachable A v u := by
    have hrev : ∀ k : ℕ, ∀ u v : V, relPow A.rel k u v → Reachable A v u := by
      intro k
      induction k with
      | zero =>
        intro u v h
        cases h
        exact reachable_refl A u
      | succ k ih =>
        intro u v ⟨x, hux, hxv⟩
        exact reachable_trans A (harc_ret x v hxv) (ih u x hux)
    intro u v
    exact ⟨fun ⟨k, hk⟩ => hrev k u v hk, fun ⟨k, hk⟩ => hrev k v u hk⟩
  exact ⟨hcut, harc_ret, hsymm⟩

/-- **SCC-Isolation from `InPUniv` (`scc_isolation_of_inPUniv`):** specialization of
`scc_isolation_of_selfDual_univCFZ` to `w / W ∈ P_univ(A, w)` (and `HallFlowCert A w w`). -/
theorem scc_isolation_of_inPUniv {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (w : V → ℝ) (hw_pos : ∀ i : V, 0 < w i)
    (hP : InPUniv A w (fun i => w i / ∑ j : V, w j)) :
    (∀ S : Finset V, IsOutClosed A S → ∀ u : V, u ∉ S → ∀ v ∈ S, ¬ A.rel u v) ∧
      (∀ u v : V, A.rel u v → Reachable A v u) ∧
      (∀ u v : V, Reachable A u v ↔ Reachable A v u) := by
  by_cases hne : Nonempty V
  · obtain ⟨v₀⟩ := hne
    have hW_pos : 0 < ∑ j : V, w j := by
      have hle := Finset.single_le_sum (fun j _ => (hw_pos j).le) (Finset.mem_univ v₀)
      linarith [hw_pos v₀]
    rw [inPUniv_scale_iff A w w hW_pos] at hP
    exact scc_isolation_of_selfDual_univCFZ A w hw_pos (inPUniv_implies_binaryPUniv A w w hP)
  · refine ⟨fun S _ u _ v _ => False.elim (hne ⟨u⟩),
      fun u _ _ => False.elim (hne ⟨u⟩), fun u _ => False.elim (hne ⟨u⟩)⟩

/-- Boolean reflexive adjacency of `C4_src0 = C_4 + src(4 → 0)` on `Fin 5`. -/
def c4Src0Adj (u v : Fin 5) : Bool :=
  u == v ||
    (u == 0 && v == 1) ||
    (u == 1 && v == 2) ||
    (u == 2 && v == 3) ||
    (u == 3 && v == 0) ||
    (u == 4 && v == 0)

/-- The sharpness witness `C4_src0` on `Fin 5` (`0 → 1 → 2 → 3 → 0`, `4 → 0`). -/
def c4Src0 : ReflRel (Fin 5) where
  rel u v := c4Src0Adj u v = true
  refl v := by fin_cases v <;> decide

private def boolPow5 (adj : Fin 5 → Fin 5 → Bool) : ℕ → Fin 5 → Fin 5 → Bool
  | 0 => fun u v => u == v
  | k + 1 => fun u v => decide (∃ x : Fin 5, boolPow5 adj k u x = true ∧ adj x v = true)

private lemma relPow_c4Src0_iff :
    ∀ k : ℕ, ∀ u v : Fin 5, relPow c4Src0.rel k u v ↔ boolPow5 c4Src0Adj k u v = true
  | 0, u, v => by simp [relPow, boolPow5]
  | k + 1, u, v => by
    simp only [relPow, boolPow5, decide_eq_true_eq, c4Src0]
    exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, (relPow_c4Src0_iff k u x).mp h1, h2⟩,
      fun ⟨x, h1, h2⟩ => ⟨x, (relPow_c4Src0_iff k u x).mpr h1, h2⟩⟩

private def c4Src0Pow3 (u v : Fin 5) : Bool :=
  boolPow5 c4Src0Adj 3 u v

private def maskMem5 (m : Fin 32) (i : Fin 5) : Bool :=
  Nat.testBit m.val i.val

private def c4Src0WeakCheck (m : Fin 32) : Bool :=
  let cOut := ∑ y : Fin 5,
    if maskMem5 m y = false ∧ ∃ x : Fin 5, maskMem5 m x = true ∧ c4Src0Adj x y = true then
      (1 : ℕ) else 0
  let cPow := ∑ y : Fin 5,
    if maskMem5 m y = false ∧ ∃ x : Fin 5, maskMem5 m x = true ∧ c4Src0Pow3 x y = true then
      (1 : ℕ) else 0
  decide (cPow ≤ 3 * cOut)

private lemma finset_to_mask5 (X : Finset (Fin 5)) :
    ∃ m : Fin 32, ∀ i : Fin 5, (i ∈ X) ↔ maskMem5 m i = true := by
  let b : Fin 5 → ℕ := fun i => if i ∈ X then 1 else 0
  have hb : ∀ i : Fin 5, b i ≤ 1 := fun i => by simp only [b]; split_ifs <;> omega
  let val : ℕ := b 0 + 2 * (b 1 + 2 * (b 2 + 2 * (b 3 + 2 * b 4)))
  have hval_lt : val < 32 := by
    have h0 := hb 0; have h1 := hb 1; have h2 := hb 2; have h3 := hb 3; have h4 := hb 4
    omega
  refine ⟨⟨val, hval_lt⟩, fun i => ?_⟩
  have hbit : Nat.testBit val i.val = decide (i ∈ X) := by
    fin_cases i
    · change Nat.testBit val 0 = decide ((0 : Fin 5) ∈ X)
      simp only [val, b]
      rw [testBit_bit_add_two_mul_zero]
    · change Nat.testBit val 1 = decide ((1 : Fin 5) ∈ X)
      simp only [val, b]
      rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_zero]
    · change Nat.testBit val 2 = decide ((2 : Fin 5) ∈ X)
      simp only [val, b]
      rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
        testBit_bit_add_two_mul_zero]
    · change Nat.testBit val 3 = decide ((3 : Fin 5) ∈ X)
      simp only [val, b]
      rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
        testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_zero]
    · change Nat.testBit val 4 = decide ((4 : Fin 5) ∈ X)
      simp only [val, b]
      rw [testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ,
        testBit_bit_add_two_mul_succ, testBit_bit_add_two_mul_succ]
      have h4 := testBit_bit_add_two_mul_zero ((4 : Fin 5) ∈ X) 0
      simpa using h4
  simp [maskMem5, hbit]

private lemma c4Src0_c3_bool :
    ∀ u v w : Fin 5,
      (c4Src0Adj u v && c4Src0Adj v w && c4Src0Adj w u) = true → u = v ∧ v = w := by
  decide

private lemma c4Src0_weak_bool :
    ∀ m : Fin 32, c4Src0WeakCheck m = true := by
  decide

private lemma c4Src0_M3_nat :
    ∀ i : Fin 5,
      3 * (∑ y : Fin 5, if y ≠ i ∧ c4Src0Adj i y = true then (1 : ℕ) else 0) =
        ∑ y : Fin 5, if y ≠ i ∧ c4Src0Pow3 i y = true then (1 : ℕ) else 0 := by
  decide

private def c4Src0NOf : Fin 5 → Fin 5 := ![1, 2, 3, 0, 0]
private def c4Src0SOf : Fin 5 → Fin 5 := ![2, 3, 0, 1, 1]
private def c4Src0TOf : Fin 5 → Fin 5 := ![3, 0, 1, 2, 2]

private lemma c4Src0_N_bool :
    ∀ i j : Fin 5, (j ≠ i ∧ c4Src0Adj i j = true) ↔ j = c4Src0NOf i := by
  decide

private lemma c4Src0_S_bool :
    ∀ i j : Fin 5,
      (j ≠ i ∧ c4Src0Adj i j ≠ true ∧ c4Src0Adj (c4Src0NOf i) j = true) ↔ j = c4Src0SOf i := by
  decide

private lemma c4Src0_T_bool :
    ∀ i k : Fin 5,
      (k ≠ i ∧ k ≠ c4Src0NOf i ∧ k ≠ c4Src0SOf i ∧ c4Src0Adj (c4Src0SOf i) k = true) ↔
        k = c4Src0TOf i := by
  decide

private lemma c4Src0_ST_arc : ∀ i : Fin 5, c4Src0Adj (c4Src0SOf i) (c4Src0TOf i) = true := by
  decide

/-- **Sharpness Witness for SCC-Isolation (`c4Src0_sharpness_witness`):**
on unweighted `C4_src0` (`Fin 5`, `w = 1^5`), `C_3`-freeness, `Weak 3`, and `M_3 w = 0` all
hold, `w / W ∉ P_univ` (by SCC-Isolation on `{0, 1, 2, 3}`), YET `w / W` closes Statement `(M)`. -/
theorem c4Src0_sharpness_witness :
    IsC3Free c4Src0 ∧
      Weak 3 c4Src0 (fun _ => (1 : ℝ)) ∧
      (∀ i : Fin 5, weakMargin 3 c4Src0 (fun _ => (1 : ℝ)) {i} = 0) ∧
      ¬ BinaryPUniv c4Src0 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) ∧
      ¬ InPUniv c4Src0 (fun _ => (1 : ℝ))
        (fun _ => (1 : ℝ) / ∑ _ : Fin 5, (1 : ℝ)) ∧
      ClosesM c4Src0 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) ∧
      ClosesM c4Src0 (fun _ => (1 : ℝ))
        (fun _ => (1 : ℝ) / ∑ _ : Fin 5, (1 : ℝ)) := by
  classical
  have hC3 : IsC3Free c4Src0 := by
    intro u v w huv hvw hwu
    exact c4Src0_c3_bool u v w (by simp [c4Src0] at huv hvw hwu; simp [huv, hvw, hwu])
  have hweak : Weak 3 c4Src0 (fun _ => (1 : ℝ)) := by
    intro X
    obtain ⟨m, hm⟩ := finset_to_mask5 X
    have hchk := c4Src0_weak_bool m
    simp only [c4Src0WeakCheck, decide_eq_true_eq] at hchk
    have hout_eq :
        ∑ y ∈ outBdry c4Src0 X, (1 : ℝ) =
          ((∑ y : Fin 5,
            if maskMem5 m y = false ∧ ∃ x : Fin 5, maskMem5 m x = true ∧ c4Src0Adj x y = true then
              (1 : ℕ) else 0 : ℕ) : ℝ) := by
      rw [sum_eq_sum_ite_mem (outBdry c4Src0 X) (fun _ => (1 : ℝ))
        (fun y => maskMem5 m y = false ∧ ∃ x : Fin 5, maskMem5 m x = true ∧ c4Src0Adj x y = true)]
      · rw [Nat.cast_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        split_ifs <;> simp
      · intro y
        rw [mem_outBdry]
        simp only [Bool.eq_false_iff, ne_eq, ← hm, c4Src0]
    have hpow_eq :
        ∑ y ∈ powBdry 3 c4Src0 X, (1 : ℝ) =
          ((∑ y : Fin 5,
            if maskMem5 m y = false ∧ ∃ x : Fin 5, maskMem5 m x = true ∧ c4Src0Pow3 x y = true then
              (1 : ℕ) else 0 : ℕ) : ℝ) := by
      rw [sum_eq_sum_ite_mem (powBdry 3 c4Src0 X) (fun _ => (1 : ℝ))
        (fun y => maskMem5 m y = false ∧ ∃ x : Fin 5, maskMem5 m x = true ∧ c4Src0Pow3 x y = true)]
      · rw [Nat.cast_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        split_ifs <;> simp
      · intro y
        rw [mem_powBdry]
        simp only [Bool.eq_false_iff, ne_eq, ← hm, c4Src0Pow3, ← relPow_c4Src0_iff]
    simp only [weakMargin, Nat.cast_ofNat, hout_eq, hpow_eq]
    have hchkR :
        ((∑ y : Fin 5,
            if maskMem5 m y = false ∧ ∃ x : Fin 5, maskMem5 m x = true ∧ c4Src0Pow3 x y = true then
              (1 : ℕ) else 0 : ℕ) : ℝ) ≤
        3 * ((∑ y : Fin 5,
            if maskMem5 m y = false ∧ ∃ x : Fin 5, maskMem5 m x = true ∧ c4Src0Adj x y = true then
              (1 : ℕ) else 0 : ℕ) : ℝ) := by
      exact_mod_cast hchk
    linarith
  have hM3_zero : ∀ i : Fin 5, weakMargin 3 c4Src0 (fun _ => (1 : ℝ)) {i} = 0 := by
    intro i
    have h1 :
        ∑ y ∈ outBdry c4Src0 {i}, (1 : ℝ) =
          ((∑ y : Fin 5, if y ≠ i ∧ c4Src0Adj i y = true then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      rw [outBdry_singleton,
        sum_eq_sum_ite_mem (strictOut c4Src0.rel i) (fun _ => (1 : ℝ))
          (fun y => y ≠ i ∧ c4Src0Adj i y = true)]
      · rw [Nat.cast_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        split_ifs <;> simp
      · intro y
        rw [mem_strictOut]
        rfl
    have h3 :
        ∑ y ∈ powBdry 3 c4Src0 {i}, (1 : ℝ) =
          ((∑ y : Fin 5, if y ≠ i ∧ c4Src0Pow3 i y = true then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      rw [powBdry_singleton,
        sum_eq_sum_ite_mem (strictOut (relPow c4Src0.rel 3) i) (fun _ => (1 : ℝ))
          (fun y => y ≠ i ∧ c4Src0Pow3 i y = true)]
      · rw [Nat.cast_sum]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        split_ifs <;> simp
      · intro y
        rw [mem_strictOut, c4Src0Pow3, relPow_c4Src0_iff]
    simp only [weakMargin, Nat.cast_ofNat, h1, h3]
    have hM3R :
        3 * ((∑ y : Fin 5, if y ≠ i ∧ c4Src0Adj i y = true then (1 : ℕ) else 0 : ℕ) : ℝ) =
          ((∑ y : Fin 5, if y ≠ i ∧ c4Src0Pow3 i y = true then (1 : ℕ) else 0 : ℕ) : ℝ) := by
      exact_mod_cast c4Src0_M3_nat i
    linarith
  have hnot_bin : ¬ BinaryPUniv c4Src0 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) := by
    intro hB
    have hiso := (scc_isolation_of_selfDual_univCFZ c4Src0 (fun _ => (1 : ℝ))
      (fun _ => zero_lt_one) hB).1
    let S0 : Finset (Fin 5) := {0, 1, 2, 3}
    have hS0 : IsOutClosed c4Src0 S0 := by
      intro u hu v huv
      fin_cases u <;> fin_cases v <;> simp [S0, c4Src0, c4Src0Adj] at hu huv ⊢
    exact hiso S0 hS0 4 (by simp [S0]) 0 (by simp [S0]) rfl
  have hW_pos : (0 : ℝ) < ∑ _ : Fin 5, (1 : ℝ) := by norm_num
  have hnot_in_norm :
      ¬ InPUniv c4Src0 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / ∑ _ : Fin 5, (1 : ℝ)) := by
    rw [inPUniv_scale_iff _ _ _ hW_pos]
    exact fun h => hnot_bin (inPUniv_implies_binaryPUniv _ _ _ h)
  have hrow_le : ∀ z : Fin 5 × Fin 5 → ℝ, ∀ i : Fin 5,
      payoff c4Src0 (fun _ => (1 : ℝ)) z i ≤ 0 := by
    intro z i
    have hN : N c4Src0 i = {c4Src0NOf i} := by
      ext j
      rw [mem_N, Finset.mem_singleton]
      exact c4Src0_N_bool i j
    have hS : S c4Src0 i = {c4Src0SOf i} := by
      ext j
      rw [mem_S, hN, Finset.mem_singleton]
      simp only [Finset.mem_singleton, exists_eq_left, c4Src0]
      exact c4Src0_S_bool i j
    have hT : T c4Src0 i = {c4Src0TOf i} := by
      ext k
      rw [mem_T, hN, hS, Finset.mem_singleton]
      simp only [Finset.mem_singleton, exists_eq_left, c4Src0]
      exact c4Src0_T_bool i k
    have hmem : (i, c4Src0SOf i) ∈ Gamma c4Src0 i (c4Src0TOf i) :=
      mem_Gamma.mpr (Or.inl ⟨c4Src0SOf i, by rw [hS]; exact Finset.mem_singleton_self _,
        c4Src0_ST_arc i, rfl⟩)
    have hle := le_dite_sup' (z := z) hmem
    simp only [payoff, hN, hS, hT, Finset.sum_singleton, one_mul]
    linarith
  have hclosesM : ClosesM c4Src0 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) := by
    intro z _
    calc
      ∑ i : Fin 5, (1 : ℝ) * payoff c4Src0 (fun _ => (1 : ℝ)) z i
          ≤ ∑ _ : Fin 5, (0 : ℝ) :=
        Finset.sum_le_sum (fun i _ => by rw [one_mul]; exact hrow_le z i)
      _ = 0 := by simp
  have hclosesM_norm :
      ClosesM c4Src0 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / ∑ _ : Fin 5, (1 : ℝ)) := by
    rwa [closesM_scale_iff _ _ _ hW_pos]
  exact ⟨hC3, hweak, hM3_zero, hnot_bin, hnot_in_norm, hclosesM, hclosesM_norm⟩

end SCCIsolation

/-! ## Section 5: Exact Transpose-Weight Duality for Statement `(M)` (and `P_univ`) -/

section TransposeDuality

/-- **Exact Shell & Covering-Graph Bijection Under Transpose (`shell_bijection_transpose`):**
for any reflexive `C_3`-free relation `A`, the swap `(x, y) ↦ (y, x)` identifies
`N(A) ↔ N(Aᵀ)`, `S(A) ↔ S(Aᵀ)`, `T(A) ↔ T(Aᵀ)`, and `Γ_A(i, k) ↔ Γ_{Aᵀ}(k, i)` for `k ∈ T_i`. -/
theorem shell_bijection_transpose {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (hC3 : IsC3Free A) :
    (∀ i j : V, j ∈ N A i ↔ i ∈ N A.transpose j) ∧
      (∀ i j : V, j ∈ S A i ↔ i ∈ S A.transpose j) ∧
      (∀ i k : V, k ∈ T A i ↔ i ∈ T A.transpose k) ∧
      (∀ i k : V, k ∈ T A i → ∀ e : V × V, e ∈ Gamma A i k ↔ e.swap ∈ Gamma A.transpose k i) := by
  have hN : ∀ i j : V, j ∈ N A i ↔ i ∈ N A.transpose j := by
    intro i j
    rw [mem_N, mem_N]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
  have hS : ∀ i j : V, j ∈ S A i ↔ i ∈ S A.transpose j := by
    intro i j
    rw [mem_S, mem_S]
    constructor
    · rintro ⟨hji, hnij, u, huN, huj⟩
      rcases mem_N.mp huN with ⟨_, hiu⟩
      have huj_ne : u ≠ j := by rintro rfl; exact hnij hiu
      exact ⟨hji.symm, hnij, u, mem_N.mpr ⟨huj_ne, huj⟩, hiu⟩
    · rintro ⟨hij, hnij, u, huN, hiuA⟩
      rcases mem_N.mp huN with ⟨_, hujA⟩
      have hui_ne : u ≠ i := by rintro rfl; exact hnij hujA
      exact ⟨hij.symm, hnij, u, mem_N.mpr ⟨hui_ne, hiuA⟩, hujA⟩
  have hT_fwd : ∀ (R : ReflRel V), IsC3Free R → ∀ i k : V, k ∈ T R i → i ∈ T R.transpose k := by
    intro R hR i k hk
    have hNR : ∀ a b : V, b ∈ N R a ↔ a ∈ N R.transpose b := by
      intro a b
      rw [mem_N, mem_N]
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
    have hSR : ∀ a b : V, b ∈ S R a ↔ a ∈ S R.transpose b := by
      intro a b
      rw [mem_S, mem_S]
      constructor
      · rintro ⟨hba, hnab, u, huN, hub⟩
        rcases mem_N.mp huN with ⟨_, hau⟩
        have hub_ne : u ≠ b := by rintro rfl; exact hnab hau
        exact ⟨hba.symm, hnab, u, mem_N.mpr ⟨hub_ne, hub⟩, hau⟩
      · rintro ⟨hab, hnab, u, huN, hauR⟩
        rcases mem_N.mp huN with ⟨_, hubR⟩
        have hua_ne : u ≠ a := by rintro rfl; exact hnab hubR
        exact ⟨hab.symm, hnab, u, mem_N.mpr ⟨hua_ne, hauR⟩, hubR⟩
    rcases mem_T.mp hk with ⟨hki, hkN, hkS, j, hjS, hjk⟩
    have hiNT : i ∉ N R.transpose k := fun h => hkN ((hNR i k).mpr h)
    have hiST : i ∉ S R.transpose k := fun h => hkS ((hSR i k).mpr h)
    rcases mem_S.mp hjS with ⟨_, hnij, u, huN, huj⟩
    rcases mem_N.mp huN with ⟨_, hiu⟩
    have hju_ne : j ≠ u := by rintro rfl; exact hnij hiu
    have hku_ne : k ≠ u := by rintro rfl; exact hju_ne (isC3Free_antisymm hR huj hjk).symm
    have hnik : ¬ R.rel i k := fun h => hkN (mem_N.mpr ⟨hki, h⟩)
    have hnuk : ¬ R.rel u k := fun h => hkS (mem_S.mpr ⟨hki, hnik, u, huN, h⟩)
    have hkSu : k ∈ S R u := mem_S.mpr ⟨hku_ne, hnuk, j, mem_N.mpr ⟨hju_ne, huj⟩, hjk⟩
    exact mem_T.mpr ⟨hki.symm, hiNT, hiST, u, (hSR u k).mp hkSu, hiu⟩
  have hT : ∀ i k : V, k ∈ T A i ↔ i ∈ T A.transpose k :=
    fun i k => ⟨hT_fwd A hC3 i k, hT_fwd A.transpose (isC3Free_transpose hC3) k i⟩
  have hGamma :
      ∀ i k : V, k ∈ T A i → ∀ e : V × V, e ∈ Gamma A i k ↔ e.swap ∈ Gamma A.transpose k i := by
    intro i k hk ⟨a, b⟩
    rw [mem_Gamma, mem_Gamma]
    simp only [Prod.swap_prod_mk, Prod.mk.injEq, ReflRel.transpose]
    have hkT' := mem_T.mp hk
    constructor
    · rintro (⟨j, hjS, hjk, rfl, rfl⟩ | ⟨u, huN, hkSu, rfl, rfl⟩)
      · right
        have hjk_ne : j ≠ k := by rintro rfl; exact hkT'.2.2.1 hjS
        have hjNk : j ∈ N A.transpose k := (hN j k).mp (mem_N.mpr ⟨hjk_ne.symm, hjk⟩)
        exact ⟨j, hjNk, (hS i j).mp hjS, rfl, rfl⟩
      · left
        exact ⟨u, (hS u k).mp hkSu, (mem_N.mp huN).2, rfl, rfl⟩
    · rintro (⟨u, huSk, hiu, rfl, rfl⟩ | ⟨j, hjNk, hiSj, rfl, rfl⟩)
      · right
        have hkSu : k ∈ S A u := (hS u k).mpr huSk
        have hui_ne : u ≠ i := by rintro rfl; exact hkT'.2.2.1 hkSu
        exact ⟨u, mem_N.mpr ⟨hui_ne, hiu⟩, hkSu, rfl, rfl⟩
      · left
        exact ⟨j, (hS i j).mpr hiSj, (mem_N.mp hjNk).2, rfl, rfl⟩
  exact ⟨hN, hS, hT, hGamma⟩

private lemma sup'_equiv_swap {V : Type*}
    {G₁ G₂ : Finset (V × V)} (hiff : ∀ e : V × V, e ∈ G₁ ↔ e.swap ∈ G₂)
    (z : V × V → ℝ) :
    (if h : G₁.Nonempty then G₁.sup' h z else 0) =
      (if h : G₂.Nonempty then G₂.sup' h (fun e => z e.swap) else 0) := by
  by_cases h1 : G₁.Nonempty
  · obtain ⟨e₀, he₀⟩ := h1
    have h2 : G₂.Nonempty := ⟨e₀.swap, (hiff e₀).mp he₀⟩
    rw [dite_eq_left ⟨e₀, he₀⟩, dite_eq_left h2]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ (fun e he => ?_)
      have hswap : e.swap ∈ G₂ := (hiff e).mp he
      have hle : z e.swap.swap ≤ G₂.sup' h2 (fun e' => z e'.swap) :=
        Finset.le_sup' (fun e' => z e'.swap) hswap
      simpa using hle
    · refine Finset.sup'_le _ _ (fun e he => ?_)
      have hswap : e.swap ∈ G₁ := (hiff e.swap).mpr (by simpa using he)
      exact Finset.le_sup' z hswap
  · have h2 : ¬ G₂.Nonempty := by
      rintro ⟨e, he⟩
      exact h1 ⟨e.swap, (hiff e.swap).mpr (by simpa using he)⟩
    rw [dite_eq_right h1, dite_eq_right h2]

/-- **Pointwise Transpose-Weight Identity for Statement `(M)` (`statementM_transpose_sum_eq`):**
for every `C_3`-free reflexive `A`, any weight vectors `w, p`, and any `z : V × V → ℝ`,
`∑ i, p i * payoff A w z i = ∑ i, w i * payoff A.transpose p (fun e => z e.swap) i`. -/
theorem statementM_transpose_sum_eq {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (hC3 : IsC3Free A) (w p : V → ℝ) (z : V × V → ℝ) :
    ∑ i : V, p i * payoff A w z i =
      ∑ i : V, w i * payoff A.transpose p (fun e => z e.swap) i := by
  classical
  obtain ⟨hN, hS, hT, hGamma⟩ := shell_bijection_transpose A hC3
  have htermN :
      ∑ i : V, p i * (∑ j ∈ N A i, w j) =
        ∑ j : V, w j * (∑ i ∈ N A.transpose j, p i) := by
    calc
      ∑ i : V, p i * (∑ j ∈ N A i, w j)
          = ∑ i : V, ∑ j : V, if j ∈ N A i then p i * w j else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum, sum_eq_sum_ite_mem (N A i) (fun j => p i * w j)
          (fun j => j ∈ N A i) (fun _ => Iff.rfl)]
      _ = ∑ j : V, ∑ i : V, if i ∈ N A.transpose j then w j * p i else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
        by_cases h : j ∈ N A i
        · rw [ite_eq_left h, ite_eq_left ((hN i j).mp h)]; ring
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hN i j).mpr h'))]
      _ = ∑ j : V, w j * (∑ i ∈ N A.transpose j, p i) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum, sum_eq_sum_ite_mem (N A.transpose j) (fun i => w j * p i)
          (fun i => i ∈ N A.transpose j) (fun _ => Iff.rfl)]
  have htermS :
      ∑ i : V, p i * (∑ j ∈ S A i, w j) =
        ∑ j : V, w j * (∑ i ∈ S A.transpose j, p i) := by
    calc
      ∑ i : V, p i * (∑ j ∈ S A i, w j)
          = ∑ i : V, ∑ j : V, if j ∈ S A i then p i * w j else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum, sum_eq_sum_ite_mem (S A i) (fun j => p i * w j)
          (fun j => j ∈ S A i) (fun _ => Iff.rfl)]
      _ = ∑ j : V, ∑ i : V, if i ∈ S A.transpose j then w j * p i else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
        by_cases h : j ∈ S A i
        · rw [ite_eq_left h, ite_eq_left ((hS i j).mp h)]; ring
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hS i j).mpr h'))]
      _ = ∑ j : V, w j * (∑ i ∈ S A.transpose j, p i) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum, sum_eq_sum_ite_mem (S A.transpose j) (fun i => w j * p i)
          (fun i => i ∈ S A.transpose j) (fun _ => Iff.rfl)]
  have htermSz :
      ∑ i : V, p i * (∑ j ∈ S A i, w j * z (i, j)) =
        ∑ j : V, w j * (∑ i ∈ S A.transpose j, p i * z (j, i).swap) := by
    calc
      ∑ i : V, p i * (∑ j ∈ S A i, w j * z (i, j))
          = ∑ i : V, ∑ j : V, if j ∈ S A i then p i * (w j * z (i, j)) else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum, sum_eq_sum_ite_mem (S A i) (fun j => p i * (w j * z (i, j)))
          (fun j => j ∈ S A i) (fun _ => Iff.rfl)]
      _ = ∑ j : V, ∑ i : V, if i ∈ S A.transpose j then w j * (p i * z (j, i).swap) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => ?_))
        by_cases h : j ∈ S A i
        · rw [ite_eq_left h, ite_eq_left ((hS i j).mp h)]
          simp only [Prod.swap_prod_mk]
          ring
        · rw [ite_eq_right h, ite_eq_right (fun h' => h ((hS i j).mpr h'))]
      _ = ∑ j : V, w j * (∑ i ∈ S A.transpose j, p i * z (j, i).swap) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [Finset.mul_sum, sum_eq_sum_ite_mem (S A.transpose j)
          (fun i => w j * (p i * z (j, i).swap))
          (fun i => i ∈ S A.transpose j) (fun _ => Iff.rfl)]
  have htermT :
      ∑ i : V, p i * (∑ k ∈ T A i,
          w k * (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z else 0)) =
        ∑ k : V, w k * (∑ i ∈ T A.transpose k,
          p i * (if h : (Gamma A.transpose k i).Nonempty then
            (Gamma A.transpose k i).sup' h (fun e => z e.swap) else 0)) := by
    calc
      ∑ i : V, p i * (∑ k ∈ T A i,
          w k * (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z else 0))
          = ∑ i : V, ∑ k : V,
              if k ∈ T A i then
                p i * (w k * (if h : (Gamma A i k).Nonempty then (Gamma A i k).sup' h z else 0))
              else 0 := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.mul_sum, sum_eq_sum_ite_mem (T A i)
          (fun k => p i * (w k * (if h : (Gamma A i k).Nonempty then
            (Gamma A i k).sup' h z else 0)))
          (fun k => k ∈ T A i) (fun _ => Iff.rfl)]
      _ = ∑ k : V, ∑ i : V,
            if i ∈ T A.transpose k then
              w k * (p i * (if h : (Gamma A.transpose k i).Nonempty then
                (Gamma A.transpose k i).sup' h (fun e => z e.swap) else 0))
            else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
        by_cases hk : k ∈ T A i
        · have hi : i ∈ T A.transpose k := (hT i k).mp hk
          rw [ite_eq_left hk, ite_eq_left hi, sup'_equiv_swap (hGamma i k hk) z]
          ring
        · have hi : i ∉ T A.transpose k := fun h => hk ((hT i k).mpr h)
          rw [ite_eq_right hk, ite_eq_right hi]
      _ = ∑ k : V, w k * (∑ i ∈ T A.transpose k,
            p i * (if h : (Gamma A.transpose k i).Nonempty then
              (Gamma A.transpose k i).sup' h (fun e => z e.swap) else 0)) := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum, sum_eq_sum_ite_mem (T A.transpose k)
          (fun i => w k * (p i * (if h : (Gamma A.transpose k i).Nonempty then
            (Gamma A.transpose k i).sup' h (fun e => z e.swap) else 0)))
          (fun i => i ∈ T A.transpose k) (fun _ => Iff.rfl)]
  simp only [payoff, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  linarith

/-- **Exact Transpose-Weight Duality for Statement `(M)` (`statementM_transpose_duality`):**
for any `C_3`-free reflexive `A` and any weight vectors `w, p`, the Statement `(M)` weighted
closure condition (and every upper bound `≤ c` over `[0, 1]^{V×V}`) on `(A, w, p)` is
equivalent to that on `(Aᵀ, p, w)`. In particular, `ClosesM A w w ↔ ClosesM A.transpose w w`. -/
theorem statementM_transpose_duality {V : Type*} [Fintype V] [DecidableEq V]
    (A : ReflRel V) (hC3 : IsC3Free A) (w p : V → ℝ) :
    (ClosesM A w p ↔ ClosesM A.transpose p w) ∧
      (∀ c : ℝ,
        (∀ z : V × V → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) → ∑ i : V, p i * payoff A w z i ≤ c) ↔
        (∀ z' : V × V → ℝ, (∀ e, 0 ≤ z' e ∧ z' e ≤ 1) →
          ∑ i : V, w i * payoff A.transpose p z' i ≤ c)) := by
  have hbound :
      ∀ c : ℝ,
        (∀ z : V × V → ℝ, (∀ e, 0 ≤ z e ∧ z e ≤ 1) → ∑ i : V, p i * payoff A w z i ≤ c) ↔
        (∀ z' : V × V → ℝ, (∀ e, 0 ≤ z' e ∧ z' e ≤ 1) →
          ∑ i : V, w i * payoff A.transpose p z' i ≤ c) := by
    intro c
    constructor
    · intro h z' hz'
      have hswap := h (fun e => z' e.swap) (fun e => hz' e.swap)
      rw [statementM_transpose_sum_eq A hC3 w p (fun e => z' e.swap)] at hswap
      simpa using hswap
    · intro h z hz
      rw [statementM_transpose_sum_eq A hC3 w p z]
      exact h (fun e => z e.swap) (fun e => hz e.swap)
  exact ⟨hbound 0, hbound⟩

end TransposeDuality

/-! ## Section 6: Exact Two-Way Independence of `w / W ∈ P_univ(A, w)` and `Hall-Circ(A, w)` -/

section Independence

/-- Boolean reflexive adjacency of the directed 3-cycle `C_3` on `Fin 3`. -/
def c3Adj (u v : Fin 3) : Bool :=
  u == v || (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 0)

/-- The directed 3-cycle `C_3` as a reflexive relation on `Fin 3`. -/
def c3Rel : ReflRel (Fin 3) where
  rel u v := c3Adj u v = true
  refl v := by fin_cases v <;> decide

/-- Weight vector `w = ![2, 1, 1]` on `C_3`. -/
def c3W : Fin 3 → ℝ :=
  ![2, 1, 1]

private def boolPow3 (adj : Fin 3 → Fin 3 → Bool) : ℕ → Fin 3 → Fin 3 → Bool
  | 0 => fun u v => u == v
  | k + 1 => fun u v => decide (∃ x : Fin 3, boolPow3 adj k u x = true ∧ adj x v = true)

private lemma relPow_c3_iff :
    ∀ k : ℕ, ∀ u v : Fin 3, relPow c3Rel.rel k u v ↔ boolPow3 c3Adj k u v = true
  | 0, u, v => by simp [relPow, boolPow3]
  | k + 1, u, v => by
    simp only [relPow, boolPow3, decide_eq_true_eq, c3Rel]
    exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, (relPow_c3_iff k u x).mp h1, h2⟩,
      fun ⟨x, h1, h2⟩ => ⟨x, (relPow_c3_iff k u x).mpr h1, h2⟩⟩

private lemma c3_reach2_bool : ∀ u v : Fin 3, boolPow3 c3Adj 2 u v = true := by
  decide

private lemma c3_img0_bool : ∀ v : Fin 3, ((0 : Fin 3) ≠ v ∧ c3Adj 0 v = true) ↔ v = 1 := by
  decide

/-- **Minimal Tournament Separation (`c3_w_in_Puniv_and_not_hallCirc`):**
on `C_3` with `w = ![2, 1, 1]`, `w / W ∈ P_univ(C_3, w)` holds (explicit 4-entry
`HallFlowCert`), YET `HallCirc(C_3, w)` fails at `Z = {0}` (`2 > 1`). -/
theorem c3_w_in_Puniv_and_not_hallCirc :
    StronglyConnected c3Rel ∧
      (∀ i : Fin 3, 0 < c3W i) ∧
      Nonempty (HallFlowCert c3Rel c3W c3W) ∧
      InPUniv c3Rel c3W (fun i => c3W i / ∑ j : Fin 3, c3W j) ∧
      ¬ HallCirc c3Rel c3W := by
  classical
  have hsc : StronglyConnected c3Rel := fun u v =>
    ⟨2, (relPow_c3_iff 2 u v).mpr (c3_reach2_bool u v)⟩
  have hw_pos : ∀ i : Fin 3, 0 < c3W i := by
    intro i; fin_cases i <;> simp [c3W]
  let f : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → ℝ := fun ik e =>
    if ik = (0, 2) ∧ e = (0, 1) then 2
    else if ik = (1, 0) ∧ e = (1, 2) then 1
    else if ik = (1, 0) ∧ e = (2, 0) then 1
    else if ik = (2, 1) ∧ e = (2, 0) then 1
    else 0
  have hcert : HallFlowCert c3Rel c3W c3W := {
    f := f
    f_nonneg := fun ik e => by
      simp only [f]
      split_ifs <;> norm_num
    supply_le := fun i k hnik => by
      have hrewrite :
          ∑ e ∈ univGamma c3Rel.rel i k, f (i, k) e =
            ∑ a : Fin 3, ∑ b : Fin 3,
              if a ≠ b ∧ ¬ c3Rel.rel b a ∧ ((c3Rel.rel i a ∧ b = k) ∨ (a = i ∧ c3Rel.rel b k))
              then f (i, k) (a, b) else 0 := by
        rw [sum_eq_sum_ite_mem (univGamma c3Rel.rel i k) (fun e => f (i, k) e)
          (fun e => e.1 ≠ e.2 ∧ ¬ c3Rel.rel e.2 e.1 ∧
            ((c3Rel.rel i e.1 ∧ e.2 = k) ∨ (e.1 = i ∧ c3Rel.rel e.2 k)))
          (fun e => mem_univGamma), Fintype.sum_prod_type]
      rw [hrewrite]
      fin_cases i <;> fin_cases k <;>
        simp [c3Rel, c3Adj] at hnik <;>
        simp [Fin.sum_univ_three, f, c3Rel, c3Adj, c3W]
      norm_num
    demand_ge := fun a b hab hnba => by
      have hrewrite :
          ∑ ik ∈ (nonArcs c3Rel.rel).filter (fun ik => (a, b) ∈ univGamma c3Rel.rel ik.1 ik.2),
              f ik (a, b) =
            ∑ i : Fin 3, ∑ k : Fin 3,
              if ¬ c3Rel.rel i k ∧ a ≠ b ∧ ¬ c3Rel.rel b a ∧
                  ((c3Rel.rel i a ∧ b = k) ∨ (a = i ∧ c3Rel.rel b k)) then
                f (i, k) (a, b) else 0 := by
        rw [sum_eq_sum_ite_mem
          ((nonArcs c3Rel.rel).filter (fun ik => (a, b) ∈ univGamma c3Rel.rel ik.1 ik.2))
          (fun ik => f ik (a, b))
          (fun ik => ¬ c3Rel.rel ik.1 ik.2 ∧ a ≠ b ∧ ¬ c3Rel.rel b a ∧
            ((c3Rel.rel ik.1 a ∧ b = ik.2) ∨ (a = ik.1 ∧ c3Rel.rel b ik.2)))
          (fun ik => by rw [Finset.mem_filter, mem_nonArcs, mem_univGamma]),
          Fintype.sum_prod_type]
      rw [hrewrite]
      fin_cases a <;> fin_cases b <;>
        simp [c3Rel, c3Adj] at hab hnba <;>
        simp [Fin.sum_univ_three, f, c3Rel, c3Adj, c3W]
      norm_num
  }
  have hW_pos : 0 < ∑ j : Fin 3, c3W j := by
    simp only [Fin.sum_univ_three, c3W]; norm_num
  have hP : InPUniv c3Rel c3W (fun i => c3W i / ∑ j : Fin 3, c3W j) :=
    (inPUniv_scale_iff c3Rel c3W c3W hW_pos).mpr (hallFlowCert_implies_inPUniv c3Rel c3W c3W hcert)
  have hnotHC : ¬ HallCirc c3Rel c3W := by
    intro hHC
    have hZ := hHC {(0 : Fin 3)}
    have himg : strictImg c3Rel {(0 : Fin 3)} = {(1 : Fin 3)} := by
      ext v
      rw [mem_strictImg, Finset.mem_singleton]
      simp only [Finset.mem_singleton, exists_eq_left, c3Rel]
      exact c3_img0_bool v
    rw [himg, Finset.sum_singleton, Finset.sum_singleton] at hZ
    simp [c3W] at hZ
  exact ⟨hsc, hw_pos, ⟨hcert⟩, hP, hnotHC⟩

/-- Boolean reflexive adjacency of unweighted SC `C_3`-free `A5_1 = C_4[1, 1, I_2, 1]` on `Fin 5`:
`0 → 1 → {2, 4} → 3 → 0`. -/
def a5_1Adj (u v : Fin 5) : Bool :=
  u == v ||
    (u == 0 && v == 1) ||
    (u == 1 && (v == 2 || v == 4)) ||
    (u == 2 && v == 3) ||
    (u == 3 && v == 0) ||
    (u == 4 && v == 3)

/-- The reflexive relation `A5_1 = C_4[1, 1, I_2, 1]` on `Fin 5`. -/
def a5_1 : ReflRel (Fin 5) where
  rel u v := a5_1Adj u v = true
  refl v := by fin_cases v <;> decide

private def a5_1Match (ik : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  match ik with
  | (0, 2) => (0, 1)
  | (0, 3) => (0, 2)
  | (3, 4) => (0, 4)
  | (1, 3) => (1, 2)
  | (1, 0) => (1, 3)
  | (0, 4) => (1, 4)
  | (2, 1) => (2, 0)
  | (2, 0) => (2, 3)
  | (2, 4) => (2, 4)
  | (3, 1) => (3, 0)
  | (3, 2) => (3, 1)
  | (4, 1) => (4, 0)
  | (4, 2) => (4, 2)
  | (4, 0) => (4, 3)
  | _ => (0, 0)

private def a5_1Inv (e : Fin 5 × Fin 5) : Fin 5 × Fin 5 :=
  match e with
  | (0, 1) => (0, 2)
  | (0, 2) => (0, 3)
  | (0, 4) => (3, 4)
  | (1, 2) => (1, 3)
  | (1, 3) => (1, 0)
  | (1, 4) => (0, 4)
  | (2, 0) => (2, 1)
  | (2, 3) => (2, 0)
  | (2, 4) => (2, 4)
  | (3, 0) => (3, 1)
  | (3, 1) => (3, 2)
  | (4, 0) => (4, 1)
  | (4, 2) => (4, 2)
  | (4, 3) => (4, 0)
  | _ => (0, 0)

private lemma a5_1_c3_bool :
    ∀ u v w : Fin 5,
      (a5_1Adj u v && a5_1Adj v w && a5_1Adj w u) = true → u = v ∧ v = w := by
  decide

private lemma a5_1_reach5_bool :
    ∀ u v : Fin 5, boolPow5 a5_1Adj 5 u v = true := by
  decide

private lemma relPow_a5_1_iff :
    ∀ k : ℕ, ∀ u v : Fin 5, relPow a5_1.rel k u v ↔ boolPow5 a5_1Adj k u v = true
  | 0, u, v => by simp [relPow, boolPow5]
  | k + 1, u, v => by
    simp only [relPow, boolPow5, decide_eq_true_eq, a5_1]
    exact ⟨fun ⟨x, h1, h2⟩ => ⟨x, (relPow_a5_1_iff k u x).mp h1, h2⟩,
      fun ⟨x, h1, h2⟩ => ⟨x, (relPow_a5_1_iff k u x).mpr h1, h2⟩⟩

private lemma a5_1_match_valid_bool :
    ∀ a b : Fin 5, a ≠ b → a5_1Adj b a = false →
      let ik := a5_1Inv (a, b)
      a5_1Adj ik.1 ik.2 = false ∧
        a5_1Match ik = (a, b) ∧
        ((a5_1Adj ik.1 a = true && b == ik.2) ||
          (a == ik.1 && a5_1Adj b ik.2 = true)) = true := by
  decide

private lemma a5_1_img24_bool :
    ∀ v : Fin 5,
      (((2 : Fin 5) ≠ v ∧ a5_1Adj 2 v = true) ∨ ((4 : Fin 5) ≠ v ∧ a5_1Adj 4 v = true)) ↔
        v = 3 := by
  decide

/-- **Unweighted SC `C_3`-Free Separation (`a5_1_w_in_Puniv_and_not_hallCirc`):**
on unweighted `A5_1 = C_4[1, 1, I_2, 1]` (`Fin 5`, `w = 1^5`), `A5_1` is `C_3`-free and
strongly connected, `w / W ∈ P_univ(A5_1, w)` holds (explicit 14-pair bijection Hall-flow),
YET `HallCirc(A5_1, w)` fails at `Z = {2, 4}` (`2 > 1`). -/
theorem a5_1_w_in_Puniv_and_not_hallCirc :
    IsC3Free a5_1 ∧
      StronglyConnected a5_1 ∧
      Nonempty (HallFlowCert a5_1 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))) ∧
      InPUniv a5_1 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / ∑ _ : Fin 5, (1 : ℝ)) ∧
      ¬ HallCirc a5_1 (fun _ => (1 : ℝ)) := by
  classical
  have hC3 : IsC3Free a5_1 := by
    intro u v w huv hvw hwu
    exact a5_1_c3_bool u v w (by simp [a5_1] at huv hvw hwu; simp [huv, hvw, hwu])
  have hsc : StronglyConnected a5_1 := by
    intro u v
    exact ⟨5, (relPow_a5_1_iff 5 u v).mpr (a5_1_reach5_bool u v)⟩
  let f : (Fin 5 × Fin 5) → (Fin 5 × Fin 5) → ℝ := fun ik e =>
    if e = a5_1Match ik then (1 : ℝ) else 0
  have hcert : HallFlowCert a5_1 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) := {
    f := f
    f_nonneg := fun ik e => by
      simp only [f]
      split_ifs <;> norm_num
    supply_le := fun i k _ => by
      simp only [f, Finset.sum_ite_eq', mul_one]
      split_ifs <;> norm_num
    demand_ge := fun a b hab hnba => by
      have hnba_f : a5_1Adj b a = false := Bool.eq_false_iff.mpr hnba
      obtain ⟨hnik, hmeq, hcov⟩ := a5_1_match_valid_bool a b hab hnba_f
      let ik₀ : Fin 5 × Fin 5 := a5_1Inv (a, b)
      have hik₀_mem :
          ik₀ ∈ (nonArcs a5_1.rel).filter (fun ik => (a, b) ∈ univGamma a5_1.rel ik.1 ik.2) := by
        rw [Finset.mem_filter, mem_nonArcs, mem_univGamma]
        have hnik' : ¬ a5_1.rel ik₀.1 ik₀.2 := by dsimp only [a5_1, ik₀]; rw [hnik]; decide
        have hcov' :
            (a5_1.rel ik₀.1 a ∧ b = ik₀.2) ∨ (a = ik₀.1 ∧ a5_1.rel b ik₀.2) := by
          simpa [a5_1, ik₀, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] using hcov
        exact ⟨hnik', hab, hnba, hcov'⟩
      have hle := Finset.single_le_sum (f := fun ik => f ik (a, b))
        (fun ik _ => by simp only [f]; split_ifs <;> norm_num) hik₀_mem
      have hval : f ik₀ (a, b) = 1 := by dsimp only [f, ik₀]; rw [ite_eq_left hmeq.symm]
      linarith
  }
  have hW_pos : (0 : ℝ) < ∑ _ : Fin 5, (1 : ℝ) := by norm_num
  have hP : InPUniv a5_1 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / ∑ _ : Fin 5, (1 : ℝ)) :=
    (inPUniv_scale_iff _ _ _ hW_pos).mpr (hallFlowCert_implies_inPUniv _ _ _ hcert)
  have hnotHC : ¬ HallCirc a5_1 (fun _ => (1 : ℝ)) := by
    intro hHC
    have hZ := hHC ({(2 : Fin 5), (4 : Fin 5)} : Finset (Fin 5))
    have himg : strictImg a5_1 ({(2 : Fin 5), (4 : Fin 5)} : Finset (Fin 5)) = {(3 : Fin 5)} := by
      ext v
      rw [mem_strictImg, Finset.mem_singleton]
      simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left, a5_1]
      exact a5_1_img24_bool v
    rw [himg, Finset.sum_singleton, Finset.sum_pair (by decide)] at hZ
    linarith
  exact ⟨hC3, hsc, ⟨hcert⟩, hP, hnotHC⟩

/-- **Direction 1 of Two-Way Independence (`w_in_Puniv_not_implies_hallCirc`):**
`w / W ∈ P_univ(A, w)` does NOT imply `Hall-Circ(A, w)` — witnessed on BOTH the 3-vertex
tournament `C_3` (`w = ![2, 1, 1]`) and the unweighted strongly connected `C_3`-free 5-vertex
digraph `A5_1 = C_4[1, 1, I_2, 1]` (`w = 1^5`). -/
theorem w_in_Puniv_not_implies_hallCirc :
    (∃ (A : ReflRel (Fin 3)) (w : Fin 3 → ℝ),
      StronglyConnected A ∧ (∀ i, 0 < w i) ∧
        InPUniv A w (fun i => w i / ∑ j, w j) ∧ ¬ HallCirc A w) ∧
    (∃ A : ReflRel (Fin 5),
      IsC3Free A ∧ StronglyConnected A ∧
        InPUniv A (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / ∑ _ : Fin 5, (1 : ℝ)) ∧
        ¬ HallCirc A (fun _ => (1 : ℝ))) := by
  refine ⟨⟨c3Rel, c3W, c3_w_in_Puniv_and_not_hallCirc.1, c3_w_in_Puniv_and_not_hallCirc.2.1,
      c3_w_in_Puniv_and_not_hallCirc.2.2.2.1, c3_w_in_Puniv_and_not_hallCirc.2.2.2.2⟩,
    ⟨a5_1, a5_1_w_in_Puniv_and_not_hallCirc.1, a5_1_w_in_Puniv_and_not_hallCirc.2.1,
      a5_1_w_in_Puniv_and_not_hallCirc.2.2.2.1, a5_1_w_in_Puniv_and_not_hallCirc.2.2.2.2⟩⟩

/-- Unweighted SC `C_3`-free `A5_2 = C_4[1, 1, 1, T_2] = G_5` on `Fin 5`. -/
abbrev a5_2 : ReflRel (Fin 5) := gq2 3

private def a5_2Adj (u v : Fin 5) : Bool :=
  u == v ||
    (u == 0 && v == 1) ||
    (u == 1 && v == 2) ||
    (u == 2 && (v == 3 || v == 4)) ||
    (u == 3 && (v == 4 || v == 0)) ||
    (u == 4 && v == 0)

private lemma a5_2_rel_iff (u v : Fin 5) : a5_2.rel u v ↔ a5_2Adj u v = true := by
  fin_cases u <;> fin_cases v <;> simp [a5_2, gq2, a5_2Adj]

private def a5_2SBool (i j : Fin 5) : Bool :=
  decide (j ≠ i ∧ a5_2Adj i j = false ∧
    ∃ u : Fin 5, u ≠ i ∧ a5_2Adj i u = true ∧ a5_2Adj u j = true)

private lemma a5_2_payoff0_sum_int :
    (∑ i : Fin 5,
      ((∑ j : Fin 5, if j ≠ i ∧ a5_2Adj i j = true then (1 : ℤ) else 0) -
       (∑ j : Fin 5, if a5_2SBool i j = true then (1 : ℤ) else 0))) = 1 := by
  decide

/-- **Unweighted SC `C_3`-Free Refutation (`a5_2_hallCirc_and_not_Puniv_or_M`):**
on unweighted `A5_2 = C_4[1, 1, 1, T_2]` (`Fin 5`, `w = 1^5`), `A5_2` is `C_3`-free,
strongly connected, and satisfies `HallCirc` (via the 5-cycle `0 → 1 → 2 → 3 → 4 → 0`),
YET `w / W` fails BOTH `P_univ` (1-arc `{(3, 4)}`, `+1 > 0`) AND Statement `(M)` (`z ≡ 0`,
`+1 > 0`). -/
theorem a5_2_hallCirc_and_not_Puniv_or_M :
    IsC3Free a5_2 ∧
      StronglyConnected a5_2 ∧
      HallCirc a5_2 (fun _ => (1 : ℝ)) ∧
      ¬ InPUniv a5_2 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / ∑ _ : Fin 5, (1 : ℝ)) ∧
      ¬ ClosesM a5_2 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / ∑ _ : Fin 5, (1 : ℝ)) := by
  classical
  have hC3 : IsC3Free a5_2 := by
    have hcompat := (gq2_girth_gt (q := 3) (by omega)).1
    intro u v w huv hvw hwu
    have hv_to_u : relPow a5_2.rel 2 v u := ⟨w, (relPow_one_iff _ _ _).mpr hvw, hwu⟩
    have huv_eq : u = v := hcompat.2 u v huv hv_to_u
    subst huv_eq
    have hw_to_u : relPow a5_2.rel 2 w u := ⟨u, (relPow_one_iff _ _ _).mpr hwu, a5_2.refl u⟩
    have hvw_eq : u = w := hcompat.2 u w hvw hw_to_u
    exact ⟨rfl, hvw_eq⟩
  have hsc : StronglyConnected a5_2 := gq2_stronglyConnected (q := 3) (by omega)
  have hHC : HallCirc a5_2 (fun _ => (1 : ℝ)) := by
    refine hasEulerCirc_implies_hallCirc a5_2 (fun _ => (1 : ℝ)) ?_
    let c : Fin 5 → Fin 5 → ℝ := fun u v =>
      if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨
         (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 0) then 1 else 0
    refine ⟨c, ?_, ?_, ?_, ?_⟩
    · intro u v
      simp only [c]
      split_ifs <;> norm_num
    · intro u v hna
      fin_cases u <;> fin_cases v <;> simp [c, a5_2, gq2] at hna ⊢
    · intro u
      fin_cases u <;> simp [c]
    · intro v
      fin_cases v <;> simp [c]
  have hW_pos : (0 : ℝ) < ∑ _ : Fin 5, (1 : ℝ) := by norm_num
  have hnot_P :
      ¬ InPUniv a5_2 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / ∑ _ : Fin 5, (1 : ℝ)) := by
    rw [inPUniv_scale_iff _ _ _ hW_pos]
    intro hP
    have hle := inPUniv_implies_binaryPUniv a5_2 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ))
      hP (gq2BadB 3) (gq2_badB_isCompat (q := 3) (by omega))
    have hsum :
        ∑ i : Fin 5, (1 : ℝ) * cfzRow a5_2.rel (gq2BadB 3) (fun _ => (1 : ℝ)) i = 1 := by
      have hrow : ∀ i : Fin 5,
          cfzRow a5_2.rel (gq2BadB 3) (fun _ => (1 : ℝ)) i = if i.val = 3 then (1 : ℝ) else 0 :=
        fun i => gq2_badB_cfzRow_eq (q := 3) (by omega) (fun _ => (1 : ℝ)) i
      simp_rw [hrow]
      rw [Fin.sum_univ_five]
      norm_num
    linarith
  have hnot_M :
      ¬ ClosesM a5_2 (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / ∑ _ : Fin 5, (1 : ℝ)) := by
    rw [closesM_scale_iff _ _ _ hW_pos]
    intro hM
    have hle := hM (fun _ => (0 : ℝ)) (fun _ => by constructor <;> norm_num)
    have hS_iff : ∀ i j : Fin 5, j ∈ S a5_2 i ↔ a5_2SBool i j = true := by
      intro i j
      rw [mem_S, a5_2SBool, decide_eq_true_eq]
      simp only [mem_N, a5_2_rel_iff, Bool.eq_false_iff, ne_eq, and_assoc]
    have hpay0 :
        ∀ i : Fin 5, payoff a5_2 (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) i =
          (((∑ j : Fin 5, if j ≠ i ∧ a5_2Adj i j = true then (1 : ℤ) else 0) -
            (∑ j : Fin 5, if a5_2SBool i j = true then (1 : ℤ) else 0) : ℤ) : ℝ) := by
      intro i
      have hT0 :
          ∑ k ∈ T a5_2 i, (1 : ℝ) * (if h : (Gamma a5_2 i k).Nonempty then
            (Gamma a5_2 i k).sup' h (fun _ => (0 : ℝ)) else 0) = 0 := by
        refine Finset.sum_eq_zero (fun k _ => ?_)
        split_ifs with hne
        · rw [Finset.sup'_const, mul_zero]
        · rw [mul_zero]
      have hN_eq :
          ∑ j ∈ N a5_2 i, (1 : ℝ) =
            ((∑ j : Fin 5, if j ≠ i ∧ a5_2Adj i j = true then (1 : ℤ) else 0 : ℤ) : ℝ) := by
        rw [sum_eq_sum_ite_mem (N a5_2 i) (fun _ => (1 : ℝ))
          (fun j => j ≠ i ∧ a5_2Adj i j = true) (fun j => by rw [mem_N, a5_2_rel_iff])]
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs <;> simp
      have hS_eq :
          ∑ j ∈ S a5_2 i, (1 : ℝ) =
            ((∑ j : Fin 5, if a5_2SBool i j = true then (1 : ℤ) else 0 : ℤ) : ℝ) := by
        rw [sum_eq_sum_ite_mem (S a5_2 i) (fun _ => (1 : ℝ))
          (fun j => a5_2SBool i j = true) (fun j => hS_iff i j)]
        rw [Int.cast_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        split_ifs <;> simp
      simp only [payoff, mul_zero, Finset.sum_const_zero, add_zero, hT0, sub_zero,
        hN_eq, hS_eq, Int.cast_sub]
    have hsum :
        ∑ i : Fin 5, (1 : ℝ) * payoff a5_2 (fun _ => (1 : ℝ)) (fun _ => (0 : ℝ)) i = 1 := by
      simp_rw [one_mul, hpay0]
      rw [← Int.cast_sum]
      exact_mod_cast a5_2_payoff0_sum_int
    linarith
  exact ⟨hC3, hsc, hHC, hnot_P, hnot_M⟩

/-- **Direction 2 of Two-Way Independence (`hallCirc_not_implies_w_in_Puniv_or_M`):**
`Hall-Circ(A, w)` does NOT imply `w / W ∈ P_univ(A, w)` OR `w / W` closing Statement `(M)` —
witnessed on the unweighted SC `C_3`-free 5-vertex digraph `A5_2 = C_4[1, 1, 1, T_2]` AND
on the entire all-`q` infinite SC Doubly-Weak family `G_{q+2}` (`q ≥ 3`). -/
theorem hallCirc_not_implies_w_in_Puniv_or_M :
    (∃ A : ReflRel (Fin 5),
      IsC3Free A ∧ StronglyConnected A ∧
        HallCirc A (fun _ => (1 : ℝ)) ∧
        ¬ InPUniv A (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / ∑ _ : Fin 5, (1 : ℝ)) ∧
        ¬ ClosesM A (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ) / ∑ _ : Fin 5, (1 : ℝ))) ∧
    (∀ q : ℕ, 3 ≤ q →
      StronglyConnected (gq2 q) ∧ HasDirectedGirthGt (gq2 q) q ∧
        DoublyWeak q (gq2 q) (gq2W q) ∧ HallCirc (gq2 q) (gq2W q) ∧
        ¬ InPUniv (gq2 q) (gq2W q) (fun i => gq2W q i / ∑ j, gq2W q j)) := by
  refine ⟨⟨a5_2, a5_2_hallCirc_and_not_Puniv_or_M⟩, fun q hq => ?_⟩
  have hm := gq2_master_refutation q hq
  exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.2.2⟩

end Independence

end WeakSelfDualityAndHallCirc

/-! ## Section 7: Complete Axiom Audit -/

section AxiomChecks

/--
info: 'WeakSelfDualityAndHallCirc.univCFZRow_indicator_eq_cfzRow' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.univCFZRow_indicator_eq_cfzRow

/--
info: 'WeakSelfDualityAndHallCirc.hallFlowCert_implies_inPUniv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.hallFlowCert_implies_inPUniv

/--
info: 'WeakSelfDualityAndHallCirc.hasEulerCirc_implies_hallCirc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.hasEulerCirc_implies_hallCirc

/--
info: 'WeakSelfDualityAndHallCirc.selfDual_supply_eq_demand' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.selfDual_supply_eq_demand

/--
info: 'WeakSelfDualityAndHallCirc.univCFZRow_nested_chain_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.univCFZRow_nested_chain_eq

/--
info: 'WeakSelfDualityAndHallCirc.selfDual_univCFZ_nested_chain_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.selfDual_univCFZ_nested_chain_eq

/--
info: 'WeakSelfDualityAndHallCirc.payoff_half_eq_half_weakMargin' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.payoff_half_eq_half_weakMargin

/--
info: 'WeakSelfDualityAndHallCirc.weakSD_obstruction_of_pos_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.weakSD_obstruction_of_pos_singleton

/--
info: 'WeakSelfDualityAndHallCirc.weakSD_obstruction_M_of_pos_singleton' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.weakSD_obstruction_M_of_pos_singleton

/--
info: 'WeakSelfDualityAndHallCirc.gq2_stronglyConnected' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.gq2_stronglyConnected

/--
info: 'WeakSelfDualityAndHallCirc.gq2_girth_gt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.gq2_girth_gt

/--
info: 'WeakSelfDualityAndHallCirc.gq2_doublyWeak' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.gq2_doublyWeak

/--
info: 'WeakSelfDualityAndHallCirc.gq2_hallCirc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.gq2_hallCirc

/--
info: 'WeakSelfDualityAndHallCirc.gq2_refutes_weakSD' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.gq2_refutes_weakSD

/--
info: 'WeakSelfDualityAndHallCirc.gq2_master_refutation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.gq2_master_refutation

/--
info: 'WeakSelfDualityAndHallCirc.a6_31_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.a6_31_structure

/--
info: 'WeakSelfDualityAndHallCirc.a6_31_weak_and_M3_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.a6_31_weak_and_M3_zero

/--
info: 'WeakSelfDualityAndHallCirc.a6_31_hallCirc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.a6_31_hallCirc

/--
info: 'WeakSelfDualityAndHallCirc.a6_31_refutes_Puniv_and_M' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.a6_31_refutes_Puniv_and_M

/--
info: 'WeakSelfDualityAndHallCirc.scc_isolation_of_selfDual_univCFZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.scc_isolation_of_selfDual_univCFZ

/--
info: 'WeakSelfDualityAndHallCirc.scc_isolation_of_inPUniv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.scc_isolation_of_inPUniv

/--
info: 'WeakSelfDualityAndHallCirc.c4Src0_sharpness_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.c4Src0_sharpness_witness

/--
info: 'WeakSelfDualityAndHallCirc.shell_bijection_transpose' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.shell_bijection_transpose

/--
info: 'WeakSelfDualityAndHallCirc.statementM_transpose_sum_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.statementM_transpose_sum_eq

/--
info: 'WeakSelfDualityAndHallCirc.statementM_transpose_duality' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.statementM_transpose_duality

/--
info: 'WeakSelfDualityAndHallCirc.c3_w_in_Puniv_and_not_hallCirc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.c3_w_in_Puniv_and_not_hallCirc

/--
info: 'WeakSelfDualityAndHallCirc.a5_1_w_in_Puniv_and_not_hallCirc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.a5_1_w_in_Puniv_and_not_hallCirc

/--
info: 'WeakSelfDualityAndHallCirc.w_in_Puniv_not_implies_hallCirc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.w_in_Puniv_not_implies_hallCirc

/--
info: 'WeakSelfDualityAndHallCirc.a5_2_hallCirc_and_not_Puniv_or_M' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.a5_2_hallCirc_and_not_Puniv_or_M

/--
info: 'WeakSelfDualityAndHallCirc.hallCirc_not_implies_w_in_Puniv_or_M' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms WeakSelfDualityAndHallCirc.hallCirc_not_implies_w_in_Puniv_or_M

end AxiomChecks

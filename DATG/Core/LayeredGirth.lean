import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.ENat.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic
import DATG.Core.Coverage
import DATG.Core.GaloisResidual

/-!
# LayeredGirth — Weighted Directed Distance Layers, Directed Girth, and Contraction Bounds

This module develops a self-contained, weighted and unweighted directed distance-layer engine
over `DATG.Core.Coverage.Digraph`, bridging directly to `DATG.Core.GaloisResidual`:

1. **Directed Walks, Distance Layers, Balls, and Directed Girth:**
   `HasDirWalk`, `dirDist : ℕ∞`, `outLayer`, `inLayer`, `outBall`, `inBall`, `dirGirth : ℕ∞`,
   `NoShortDirCycle ↔ DATG.Core.GaloisResidual.QFree`, triangle inequality, one-step arc
   Lipschitz law, pairwise layer disjointness, cumulative weighted sums, and the girth-layer
   no-back-arc / half-ball disjointness theorems.
2. **Weighted Root-Averaged Layer Growth Duality:**
   Exact out-ball / in-ball and out-layer / in-layer weighted double-counting identities, plus
   the punctured half-ball overlap lemma.
3. **Exact Small-Outdegree and High-Girth / Small-Degree Theorems:**
   Exact `r = 1` (unweighted and weighted), Shen's (2000) high-girth out-degree deficit theorem
   `r * (g - 1) + 1 ≤ |V| + outDeficit G r` for `g ≥ 2 * r - 1`, exact `r = 2` girth bound
   `2 * g ≤ |V| + 1` (and weighted threshold corollary), and the quadratic high-girth threshold
   `2 * r ^ 2 - 3 * r + 1 ≤ |V|`.
4. **Vertex-Transitive Exact Global Girth Theorem:**
   Hamidoune's (1981) exact bound `r * q < |V|` for every finite vertex-transitive loopless
   digraph of minimum out-degree `r ≥ 1`, proved by symmetric atom uncrossing.
5. **Weighted Layer Contraction and Global Girth Bounds:**
   Weighted factor-`2` and sharper exponential layer bounds, weighted in-ball contraction,
   weighted blow-up lifting, additive-constant global girth bounds, and linear weight lower
   bounds under `QFree`.
6. **Multi-Layer Overlap and Shell-Contraction Bridges to `DATG.Core.GaloisResidual`.**
-/

namespace DATG.Core.LayeredGirth

open scoped BigOperators Classical
open DATG.Core.Coverage DATG.Core.GaloisResidual

/-! ## Section 1: Directed Walks, Distances, Layers, Balls, Weights, and Directed Girth -/

section BasicDefs

variable {V : Type*} (G : Digraph V)

/-- Existence of a directed walk of exact length `k` from `u` to `v` in `G`. -/
abbrev HasDirWalk (u v : V) (k : ℕ) : Prop := ReachIn G k u v

/-- A digraph has no directed cycle of length in `{1, ..., q}`. -/
def NoShortDirCycle (q : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ q → ¬ HasCycleOfLen G m

lemma noShortDirCycle_iff_qFree (q : ℕ) :
    NoShortDirCycle G q ↔ QFree G q := Iff.rfl

/-- Shortest directed distance from `u` to `v`, valued in `ℕ∞` (`⊤` when unreachable). -/
noncomputable def dirDist (u v : V) : ℕ∞ :=
  if h : ∃ k : ℕ, HasDirWalk G u v k then (Nat.find h : ℕ∞) else ⊤

/-- Directed girth of `G` valued in `ℕ∞` (`⊤` when `G` has no directed cycle of length `≥ 1`). -/
noncomputable def dirGirth : ℕ∞ :=
  if h : ∃ m : ℕ, 1 ≤ m ∧ HasCycleOfLen G m then (Nat.find h : ℕ∞) else ⊤

lemma hasDirWalk_zero_iff (u v : V) : HasDirWalk G u v 0 ↔ u = v := Iff.rfl

lemma hasDirWalk_succ_iff (u v : V) (k : ℕ) :
    HasDirWalk G u v (k + 1) ↔ ∃ w, G.adj u w ∧ HasDirWalk G w v k := Iff.rfl

lemma hasDirWalk_one_iff (u v : V) : HasDirWalk G u v 1 ↔ G.adj u v := by
  constructor
  · rintro ⟨w, huw, hwv⟩
    change w = v at hwv
    exact hwv ▸ huw
  · intro huv
    exact ⟨v, huv, rfl⟩

lemma hasDirWalk_trans {k₁ k₂ : ℕ} {u v w : V}
    (h₁ : HasDirWalk G u v k₁) (h₂ : HasDirWalk G v w k₂) :
    HasDirWalk G u w (k₁ + k₂) :=
  reachIn_trans h₁ h₂

lemma hasDirWalk_snoc {k : ℕ} {u v w : V}
    (h₁ : HasDirWalk G u v k) (h₂ : G.adj v w) :
    HasDirWalk G u w (k + 1) :=
  hasDirWalk_trans G h₁ ((hasDirWalk_one_iff G v w).2 h₂)

lemma hasDirWalk_succ_iff_snoc (u v : V) (k : ℕ) :
    HasDirWalk G u v (k + 1) ↔ ∃ w, HasDirWalk G u w k ∧ G.adj w v := by
  induction k generalizing u with
  | zero =>
    constructor
    · intro h
      exact ⟨u, rfl, (hasDirWalk_one_iff G u v).1 h⟩
    · rintro ⟨w, huw, hwv⟩
      change u = w at huw
      exact (hasDirWalk_one_iff G u v).2 (huw ▸ hwv)
  | succ k ih =>
    constructor
    · rintro ⟨x, hux, hxv⟩
      rcases (ih x).1 hxv with ⟨w, hxw, hwv⟩
      exact ⟨w, ⟨x, hux, hxw⟩, hwv⟩
    · rintro ⟨w, ⟨x, hux, hxw⟩, hwv⟩
      exact ⟨x, hux, (ih x).2 ⟨w, hxw, hwv⟩⟩

lemma hasDirWalk_op_iff (u v : V) (k : ℕ) :
    HasDirWalk G.op u v k ↔ HasDirWalk G v u k := by
  induction k generalizing u v with
  | zero =>
    exact eq_comm
  | succ k ih =>
    rw [hasDirWalk_succ_iff, hasDirWalk_succ_iff_snoc]
    constructor
    · rintro ⟨w, huw, hwv⟩
      exact ⟨w, (ih w v).1 hwv, huw⟩
    · rintro ⟨w, hvw, hwu⟩
      exact ⟨w, hwu, (ih w v).2 hvw⟩

lemma hasCycleOfLen_op_iff (m : ℕ) :
    HasCycleOfLen G.op m ↔ HasCycleOfLen G m := by
  unfold HasCycleOfLen
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, (hasDirWalk_op_iff G v v m).1 hv⟩
  · rintro ⟨v, hv⟩
    exact ⟨v, (hasDirWalk_op_iff G v v m).2 hv⟩

lemma qFree_op_iff (q : ℕ) : QFree G.op q ↔ QFree G q := by
  unfold QFree
  constructor <;> intro h m hm hmq hcyc
  · exact h m hm hmq ((hasCycleOfLen_op_iff G m).2 hcyc)
  · exact h m hm hmq ((hasCycleOfLen_op_iff G m).1 hcyc)

lemma hasDirWalk_map {W : Type*} {H : Digraph W} (f : V → W)
    (hf : ∀ x y, G.adj x y → H.adj (f x) (f y)) {u v : V} {k : ℕ}
    (h : HasDirWalk G u v k) : HasDirWalk H (f u) (f v) k := by
  induction k generalizing u with
  | zero =>
    change u = v at h
    exact congrArg f h
  | succ k ih =>
    rcases h with ⟨x, hux, hxv⟩
    exact ⟨f x, hf u x hux, ih hxv⟩

lemma hasCycleOfLen_map {W : Type*} {H : Digraph W} (f : V → W)
    (hf : ∀ x y, G.adj x y → H.adj (f x) (f y)) {m : ℕ}
    (h : HasCycleOfLen G m) : HasCycleOfLen H m := by
  rcases h with ⟨v, hv⟩
  exact ⟨f v, hasDirWalk_map G f hf hv⟩

lemma qFree_of_hom {W : Type*} {H : Digraph W} (f : V → W)
    (hf : ∀ x y, G.adj x y → H.adj (f x) (f y)) {q : ℕ} (hH : QFree H q) :
    QFree G q := by
  intro m hm hmq hcyc
  exact hH m hm hmq (hasCycleOfLen_map G f hf hcyc)

lemma dirDist_le_of_hasDirWalk {u v : V} {k : ℕ} (h : HasDirWalk G u v k) :
    dirDist G u v ≤ (k : ℕ∞) := by
  unfold dirDist
  have hex : ∃ n : ℕ, HasDirWalk G u v n := ⟨k, h⟩
  rw [dite_eq_left hex]
  exact_mod_cast Nat.find_min' hex h

lemma dirDist_le_coe_iff {u v : V} {k : ℕ} :
    dirDist G u v ≤ (k : ℕ∞) ↔ ReachLe G k u v := by
  constructor
  · intro h
    unfold dirDist at h
    by_cases hex : ∃ n : ℕ, HasDirWalk G u v n
    · rw [dite_eq_left hex] at h
      have hle : Nat.find hex ≤ k := by exact_mod_cast h
      exact ⟨Nat.find hex, hle, Nat.find_spec hex⟩
    · rw [dite_eq_right hex] at h
      exact absurd h (by simp)
  · rintro ⟨m, hmk, hm⟩
    exact le_trans (dirDist_le_of_hasDirWalk G hm) (by exact_mod_cast hmk)

lemma dirDist_eq_coe_iff {u v : V} {k : ℕ} :
    dirDist G u v = (k : ℕ∞) ↔
      HasDirWalk G u v k ∧ ∀ m < k, ¬ HasDirWalk G u v m := by
  unfold dirDist
  constructor
  · intro h
    by_cases hex : ∃ n : ℕ, HasDirWalk G u v n
    · rw [dite_eq_left hex] at h
      have hEq : Nat.find hex = k := by exact_mod_cast h
      refine ⟨hEq ▸ Nat.find_spec hex, ?_⟩
      intro m hm
      exact Nat.find_min hex (hEq.symm ▸ hm)
    · rw [dite_eq_right hex] at h
      exact absurd h (by simp)
  · rintro ⟨hk, hmin⟩
    have hex : ∃ n : ℕ, HasDirWalk G u v n := ⟨k, hk⟩
    rw [dite_eq_left hex]
    have hEq : Nat.find hex = k := by
      apply le_antisymm
      · exact Nat.find_min' hex hk
      · by_contra hlt
        push Not at hlt
        exact hmin (Nat.find hex) hlt (Nat.find_spec hex)
    exact congrArg (Nat.cast : ℕ → ℕ∞) hEq

lemma dirDist_self (u : V) : dirDist G u u = 0 := by
  rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, dirDist_eq_coe_iff]
  exact ⟨rfl, fun m hm => absurd hm (Nat.not_lt_zero m)⟩

lemma dirDist_eq_zero_iff (u v : V) : dirDist G u v = 0 ↔ u = v := by
  rw [show (0 : ℕ∞) = ((0 : ℕ) : ℕ∞) from rfl, dirDist_eq_coe_iff]
  constructor
  · rintro ⟨h, _⟩
    exact h
  · intro h
    exact ⟨h, fun m hm => absurd hm (Nat.not_lt_zero m)⟩

lemma dirDist_eq_one_iff (u v : V) : dirDist G u v = 1 ↔ G.adj u v := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, dirDist_eq_coe_iff]
  constructor
  · rintro ⟨h1, _⟩
    exact (hasDirWalk_one_iff G u v).1 h1
  · intro huv
    refine ⟨(hasDirWalk_one_iff G u v).2 huv, ?_⟩
    intro m hm
    have hm0 : m = 0 := Nat.lt_one_iff.mp hm
    subst hm0
    intro heq
    change u = v at heq
    exact G.loopless u (heq ▸ huv)

/-- Triangle inequality for directed shortest-path distance in `ℕ∞`. -/
theorem dirDist_triangle (u v w : V) :
    dirDist G u w ≤ dirDist G u v + dirDist G v w := by
  cases huv : dirDist G u v with
  | top => simp
  | coe a =>
    cases hvw : dirDist G v w with
    | top => simp
    | coe b =>
      have ha : HasDirWalk G u v a := ((dirDist_eq_coe_iff G).1 huv).1
      have hb : HasDirWalk G v w b := ((dirDist_eq_coe_iff G).1 hvw).1
      have hab : HasDirWalk G u w (a + b) := hasDirWalk_trans G ha hb
      have hle := dirDist_le_of_hasDirWalk G hab
      simpa [Nat.cast_add] using hle

/-- One-step Lipschitz arc law for directed distance. -/
theorem dirDist_adj_le (u x y : V) (hxy : G.adj x y) :
    dirDist G u y ≤ dirDist G u x + 1 := by
  have h1 : dirDist G x y = 1 := (dirDist_eq_one_iff G x y).2 hxy
  simpa [h1] using dirDist_triangle G u x y

/-- Distance reversal duality between `G.op` and `G`. -/
theorem dirDist_op (u v : V) : dirDist G.op u v = dirDist G v u := by
  unfold dirDist
  have heq : (∃ k : ℕ, HasDirWalk G.op u v k) ↔ (∃ k : ℕ, HasDirWalk G v u k) :=
    exists_congr (fun k => hasDirWalk_op_iff G u v k)
  by_cases h1 : ∃ k : ℕ, HasDirWalk G.op u v k
  · have h2 : ∃ k : ℕ, HasDirWalk G v u k := heq.1 h1
    rw [dite_eq_left h1, dite_eq_left h2]
    have hfind : Nat.find h1 = Nat.find h2 := by
      apply le_antisymm
      · exact Nat.find_min' h1 ((hasDirWalk_op_iff G u v _).2 (Nat.find_spec h2))
      · exact Nat.find_min' h2 ((hasDirWalk_op_iff G u v _).1 (Nat.find_spec h1))
    exact congrArg (Nat.cast : ℕ → ℕ∞) hfind
  · have h2 : ¬ ∃ k : ℕ, HasDirWalk G v u k := fun h => h1 (heq.2 h)
    rw [dite_eq_right h1, dite_eq_right h2]

lemma dirGirth_le_of_hasCycleOfLen {m : ℕ} (hm : 1 ≤ m) (h : HasCycleOfLen G m) :
    dirGirth G ≤ (m : ℕ∞) := by
  unfold dirGirth
  have hex : ∃ k : ℕ, 1 ≤ k ∧ HasCycleOfLen G k := ⟨m, hm, h⟩
  rw [dite_eq_left hex]
  exact_mod_cast Nat.find_min' hex ⟨hm, h⟩

lemma dirGirth_le_coe_iff {k : ℕ} :
    dirGirth G ≤ (k : ℕ∞) ↔ ∃ m : ℕ, 1 ≤ m ∧ m ≤ k ∧ HasCycleOfLen G m := by
  constructor
  · intro h
    unfold dirGirth at h
    by_cases hex : ∃ m : ℕ, 1 ≤ m ∧ HasCycleOfLen G m
    · rw [dite_eq_left hex] at h
      have hle : Nat.find hex ≤ k := by exact_mod_cast h
      exact ⟨Nat.find hex, (Nat.find_spec hex).1, hle, (Nat.find_spec hex).2⟩
    · rw [dite_eq_right hex] at h
      exact absurd h (by simp)
  · rintro ⟨m, hm1, hmk, hm⟩
    exact le_trans (dirGirth_le_of_hasCycleOfLen G hm1 hm) (by exact_mod_cast hmk)

lemma qFree_iff_lt_dirGirth (q : ℕ) :
    QFree G q ↔ (q : ℕ∞) < dirGirth G := by
  constructor
  · intro hq
    by_contra hle
    rw [not_lt] at hle
    rcases (dirGirth_le_coe_iff G).1 hle with ⟨m, hm1, hmq, hm⟩
    exact hq m hm1 hmq hm
  · intro hlt m hm hmq hcyc
    have hle : dirGirth G ≤ (q : ℕ∞) :=
      le_trans (dirGirth_le_of_hasCycleOfLen G hm hcyc) (by exact_mod_cast hmq)
    exact not_lt_of_ge hle hlt

lemma dirGirth_le_of_hom {W : Type*} {H : Digraph W} (f : V → W)
    (hf : ∀ x y, G.adj x y → H.adj (f x) (f y)) :
    dirGirth H ≤ dirGirth G := by
  unfold dirGirth
  by_cases hG : ∃ m : ℕ, 1 ≤ m ∧ HasCycleOfLen G m
  · have hspec := Nat.find_spec hG
    have hH : ∃ m : ℕ, 1 ≤ m ∧ HasCycleOfLen H m :=
      ⟨Nat.find hG, hspec.1, hasCycleOfLen_map G f hf hspec.2⟩
    rw [dite_eq_left hH, dite_eq_left hG]
    exact_mod_cast Nat.find_min' hH ⟨hspec.1, hasCycleOfLen_map G f hf hspec.2⟩
  · rw [dite_eq_right hG]
    exact le_top

lemma hasCycleOfLen_one_false : ¬ HasCycleOfLen G 1 := by
  rintro ⟨v, hv⟩
  exact G.loopless v ((hasDirWalk_one_iff G v v).1 hv)

lemma two_le_of_hasCycleOfLen {m : ℕ} (hm1 : 1 ≤ m) (h : HasCycleOfLen G m) : 2 ≤ m := by
  by_contra hlt
  have hm : m = 1 := by omega
  subst hm
  exact hasCycleOfLen_one_false G h

/-- Girth-Layer No-Back-Arc Lemma: in a `QFree G q` digraph, no arc `(x, y)` can close a walk
`u ⇝ x → y ⇝ u` of total length at most `q`. -/
theorem no_back_arc_of_qFree {q : ℕ} (hQ : QFree G q) {u x y : V}
    (hdist : dirDist G u x + 1 + dirDist G y u ≤ (q : ℕ∞)) :
    ¬ G.adj x y := by
  intro hxy
  cases hux : dirDist G u x with
  | top =>
    rw [hux] at hdist
    simp at hdist
  | coe a =>
    cases hyu : dirDist G y u with
    | top =>
      rw [hux, hyu] at hdist
      simp at hdist
    | coe b =>
      rw [hux, hyu] at hdist
      have hle : a + 1 + b ≤ q := by
        have h' : ((a + 1 + b : ℕ) : ℕ∞) ≤ (q : ℕ∞) := by
          simpa [Nat.cast_add] using hdist
        exact_mod_cast h'
      have ha : HasDirWalk G u x a := ((dirDist_eq_coe_iff G).1 hux).1
      have hb : HasDirWalk G y u b := ((dirDist_eq_coe_iff G).1 hyu).1
      have hcyc : HasDirWalk G u u (a + 1 + b) :=
        hasDirWalk_trans G (hasDirWalk_snoc G ha hxy) hb
      exact hQ (a + 1 + b) (by omega) hle ⟨u, hcyc⟩

end BasicDefs

section FiniteLayers

variable {V : Type*} [Fintype V] (G : Digraph V)

/-- Vertices at exact shortest directed distance `k` from `u`. -/
noncomputable def outLayer (u : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => dirDist G u v = (k : ℕ∞))

/-- Vertices at exact shortest directed distance `k` to `u`. -/
noncomputable def inLayer (u : V) (k : ℕ) : Finset V :=
  Finset.univ.filter (fun v => dirDist G v u = (k : ℕ∞))

/-- Cumulative out-ball of radius `m` around `u`. -/
noncomputable def outBall (u : V) (m : ℕ) : Finset V :=
  Finset.univ.filter (fun v => dirDist G u v ≤ (m : ℕ∞))

/-- Cumulative in-ball of radius `m` around `u`. -/
noncomputable def inBall (u : V) (m : ℕ) : Finset V :=
  Finset.univ.filter (fun v => dirDist G v u ≤ (m : ℕ∞))

/-- Unweighted out-degree of `v` in `G`. -/
noncomputable def outDeg (v : V) : ℕ := (G.outN {v}).card

/-- Unweighted in-degree of `v` in `G`. -/
noncomputable def inDeg (v : V) : ℕ := (G.inN {v}).card

/-- Real vertex weight sum of a finite vertex set `S`. -/
def wSet (w : V → ℝ) (S : Finset V) : ℝ := ∑ v ∈ S, w v

/-- Weighted out-degree of `v`: `∑_{y ∈ N⁺(v)} w(y)`. -/
noncomputable def wOutDeg (w : V → ℝ) (v : V) : ℝ := wSet w (G.outN {v})

/-- Weighted in-degree of `v`: `∑_{x ∈ N⁻(v)} w(x)`. -/
noncomputable def wInDeg (w : V → ℝ) (v : V) : ℝ := wSet w (G.inN {v})

/-- Total weight of all vertices in `V`. -/
def totalWeight (w : V → ℝ) : ℝ := wSet w Finset.univ

lemma mem_outLayer {u v : V} {k : ℕ} :
    v ∈ outLayer G u k ↔ dirDist G u v = (k : ℕ∞) := by
  simp [outLayer]

lemma mem_inLayer {u v : V} {k : ℕ} :
    v ∈ inLayer G u k ↔ dirDist G v u = (k : ℕ∞) := by
  simp [inLayer]

lemma mem_outBall {u v : V} {m : ℕ} :
    v ∈ outBall G u m ↔ dirDist G u v ≤ (m : ℕ∞) := by
  simp [outBall]

lemma mem_inBall {u v : V} {m : ℕ} :
    v ∈ inBall G u m ↔ dirDist G v u ≤ (m : ℕ∞) := by
  simp [inBall]

lemma inLayer_eq_outLayer_op (u : V) (k : ℕ) :
    inLayer G u k = outLayer G.op u k := by
  ext v
  simp [mem_inLayer, mem_outLayer, dirDist_op]

lemma inBall_eq_outBall_op (u : V) (m : ℕ) :
    inBall G u m = outBall G.op u m := by
  ext v
  simp [mem_inBall, mem_outBall, dirDist_op]

lemma outLayer_zero (u : V) : outLayer G u 0 = {u} := by
  ext v
  rw [mem_outLayer, Finset.mem_singleton]
  simpa [eq_comm] using dirDist_eq_zero_iff G u v

lemma inLayer_zero (u : V) : inLayer G u 0 = {u} := by
  ext v
  rw [mem_inLayer, Finset.mem_singleton]
  exact dirDist_eq_zero_iff G v u

lemma outBall_zero (u : V) : outBall G u 0 = {u} := by
  ext v
  rw [mem_outBall, Finset.mem_singleton, Nat.cast_zero, le_zero_iff]
  simpa [eq_comm] using dirDist_eq_zero_iff G u v

lemma inBall_zero (u : V) : inBall G u 0 = {u} := by
  ext v
  rw [mem_inBall, Finset.mem_singleton, Nat.cast_zero, le_zero_iff]
  exact dirDist_eq_zero_iff G v u

lemma outLayer_one (u : V) : outLayer G u 1 = G.outN {u} := by
  ext v
  simp [mem_outLayer, Digraph.mem_outN, dirDist_eq_one_iff]

lemma inLayer_one (u : V) : inLayer G u 1 = G.inN {u} := by
  ext v
  simp [mem_inLayer, Digraph.mem_inN, dirDist_eq_one_iff]

lemma outBall_one (u : V) : outBall G u 1 = closedOutPt G u := by
  ext v
  rw [mem_outBall, dirDist_le_coe_iff, reachLe_one_iff]
  simp [closedOutPt, closedOut, Digraph.mem_outN, eq_comm]

lemma outBall_mono (u : V) {a b : ℕ} (hab : a ≤ b) :
    outBall G u a ⊆ outBall G u b := by
  intro v hv
  rw [mem_outBall] at hv ⊢
  exact le_trans hv (by exact_mod_cast hab)

lemma inBall_mono (u : V) {a b : ℕ} (hab : a ≤ b) :
    inBall G u a ⊆ inBall G u b := by
  intro v hv
  rw [mem_inBall] at hv ⊢
  exact le_trans hv (by exact_mod_cast hab)

lemma self_mem_outBall (u : V) (m : ℕ) : u ∈ outBall G u m := by
  rw [mem_outBall, dirDist_self]
  exact zero_le

lemma self_mem_inBall (u : V) (m : ℕ) : u ∈ inBall G u m := by
  rw [mem_inBall, dirDist_self]
  exact zero_le

lemma outLayer_subset_outBall (u : V) {k m : ℕ} (hkm : k ≤ m) :
    outLayer G u k ⊆ outBall G u m := by
  intro v hv
  rw [mem_outLayer] at hv
  rw [mem_outBall, hv]
  exact_mod_cast hkm

lemma outLayer_disjoint (u : V) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (outLayer G u j) (outLayer G u k) := by
  rw [Finset.disjoint_left]
  intro v hvj hvk
  rw [mem_outLayer] at hvj hvk
  have h : (j : ℕ∞) = (k : ℕ∞) := hvj.symm.trans hvk
  exact hjk (by exact_mod_cast h)

lemma inLayer_disjoint (u : V) {j k : ℕ} (hjk : j ≠ k) :
    Disjoint (inLayer G u j) (inLayer G u k) := by
  simpa [inLayer_eq_outLayer_op] using outLayer_disjoint G.op u hjk

lemma outBall_eq_biUnion_outLayer (u : V) (m : ℕ) :
    outBall G u m = (Finset.range (m + 1)).biUnion (fun k => outLayer G u k) := by
  ext v
  simp only [mem_outBall, Finset.mem_biUnion, Finset.mem_range, mem_outLayer]
  constructor
  · intro hv
    cases hd : dirDist G u v with
    | top =>
      rw [hd] at hv
      simp at hv
    | coe k =>
      rw [hd] at hv
      have hkm : k ≤ m := by exact_mod_cast hv
      exact ⟨k, Nat.lt_succ_of_le hkm, rfl⟩
  · rintro ⟨k, hkm, hk⟩
    rw [hk]
    exact_mod_cast Nat.lt_succ_iff.mp hkm

lemma outBall_succ_eq_union (u : V) (m : ℕ) :
    outBall G u (m + 1) = outBall G u m ∪ outLayer G u (m + 1) := by
  rw [outBall_eq_biUnion_outLayer, Finset.range_add_one, Finset.biUnion_insert,
    ← outBall_eq_biUnion_outLayer, Finset.union_comm]

lemma disjoint_outBall_outLayer_succ (u : V) (m : ℕ) :
    Disjoint (outBall G u m) (outLayer G u (m + 1)) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [mem_outBall] at hv1
  rw [mem_outLayer] at hv2
  rw [hv2] at hv1
  have : m + 1 ≤ m := by exact_mod_cast hv1
  omega

/-- Cumulative weighted sum law: the total weight of `outBall G u m` is the sum of the weights
of the pairwise-disjoint layers `outLayer G u k` for `k ≤ m`. -/
theorem wSet_outBall_eq_sum_outLayer (w : V → ℝ) (u : V) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), wSet w (outLayer G u k) = wSet w (outBall G u m) := by
  unfold wSet
  rw [outBall_eq_biUnion_outLayer, Finset.sum_biUnion]
  intro j _ k _ hjk
  exact outLayer_disjoint G u hjk

lemma card_outBall_eq_sum_outLayer (u : V) (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (outLayer G u k).card = (outBall G u m).card := by
  rw [outBall_eq_biUnion_outLayer, Finset.card_biUnion]
  intro j _ k _ hjk
  exact outLayer_disjoint G u hjk

lemma wSet_outBall_succ (w : V → ℝ) (u : V) (m : ℕ) :
    wSet w (outBall G u (m + 1)) = wSet w (outBall G u m) + wSet w (outLayer G u (m + 1)) := by
  unfold wSet
  rw [outBall_succ_eq_union, Finset.sum_union (disjoint_outBall_outLayer_succ G u m)]

lemma card_outBall_succ (u : V) (m : ℕ) :
    (outBall G u (m + 1)).card = (outBall G u m).card + (outLayer G u (m + 1)).card := by
  rw [outBall_succ_eq_union, Finset.card_union_of_disjoint (disjoint_outBall_outLayer_succ G u m)]

lemma outLayer_succ_has_pred {u v : V} {k : ℕ} (hv : v ∈ outLayer G u (k + 1)) :
    ∃ x ∈ outLayer G u k, G.adj x v := by
  rw [mem_outLayer, dirDist_eq_coe_iff] at hv
  rcases (hasDirWalk_succ_iff_snoc G u v k).1 hv.1 with ⟨x, hux, hxv⟩
  refine ⟨x, ?_, hxv⟩
  rw [mem_outLayer, dirDist_eq_coe_iff]
  refine ⟨hux, ?_⟩
  intro m hm hmx
  exact hv.2 (m + 1) (Nat.add_lt_add_right hm 1) (hasDirWalk_snoc G hmx hxv)

/-- The exterior out-boundary of `outBall G u k` is precisely `outLayer G u (k + 1)`. -/
theorem outBoundary_outBall_eq_outLayer (u : V) (k : ℕ) :
    outBoundary G (outBall G u k) = outLayer G u (k + 1) := by
  ext v
  rw [outBoundary_eq_outN_sdiff, Finset.mem_sdiff, Digraph.mem_outN, mem_outBall, mem_outLayer]
  constructor
  · rintro ⟨⟨x, hx, hxv⟩, hvnot⟩
    rw [mem_outBall] at hx
    have hle : dirDist G u v ≤ ((k + 1 : ℕ) : ℕ∞) := by
      have h1 := dirDist_adj_le G u x v hxv
      have h2 : dirDist G u x + 1 ≤ (k : ℕ∞) + 1 := add_le_add_left hx 1
      simpa [Nat.cast_add] using le_trans h1 h2
    have hlt : (k : ℕ∞) < dirDist G u v := lt_of_not_ge hvnot
    cases hd : dirDist G u v with
    | top =>
      rw [hd] at hle
      simp at hle
    | coe m =>
      rw [hd] at hle hlt
      have hm1 : m ≤ k + 1 := by exact_mod_cast hle
      have hm2 : k < m := by exact_mod_cast hlt
      have : m = k + 1 := by omega
      exact congrArg (Nat.cast : ℕ → ℕ∞) this
  · intro hv
    rcases outLayer_succ_has_pred G ((mem_outLayer G).2 hv) with ⟨x, hx, hxv⟩
    refine ⟨⟨x, outLayer_subset_outBall G u le_rfl hx, hxv⟩, ?_⟩
    rw [hv]
    intro hle
    have : k + 1 ≤ k := by exact_mod_cast hle
    omega

lemma closedOut_outBall_eq_succ (u : V) (k : ℕ) :
    closedOut G (outBall G u k) = outBall G u (k + 1) := by
  ext v
  rw [closedOut, Finset.mem_union, outBall_succ_eq_union, Finset.mem_union,
    ← outBoundary_outBall_eq_outLayer, outBoundary_eq_outN_sdiff, Finset.mem_sdiff]
  tauto

lemma outN_subset_outBall_succ {u x : V} {k : ℕ} (hx : x ∈ outBall G u k) :
    G.outN {x} ⊆ outBall G u (k + 1) := by
  intro y hy
  rw [Digraph.mem_outN] at hy
  rcases hy with ⟨z, hz, hzy⟩
  rw [Finset.mem_singleton] at hz
  subst hz
  rw [mem_outBall] at hx ⊢
  have h1 := dirDist_adj_le G u z y hzy
  have h2 : dirDist G u z + 1 ≤ (k : ℕ∞) + 1 := add_le_add_left hx 1
  simpa [Nat.cast_add] using le_trans h1 h2

lemma outBall_eq_reachBall (u : V) (m : ℕ) :
    outBall G u m = reachBall G m {u} := by
  ext v
  simp [mem_outBall, mem_reachBall, dirDist_le_coe_iff]

lemma outBall_sdiff_one_eq_qOutShell (u : V) (q : ℕ) :
    outBall G u q \ outBall G u 1 = qOutShell G q u := by
  rw [outBall_eq_reachBall, outBall_one]
  rfl

/-- No vertex in `outLayer G u k` (`k < q`) can send an arc back to `u` in a `QFree G q`
digraph (at `k = 0`, this simply excludes a self-loop at `u`). -/
theorem no_arc_outLayer_to_root_of_lt {q k : ℕ} (hQ : QFree G q)
    (hkq : k < q) {u x : V} (hx : x ∈ outLayer G u k) :
    ¬ G.adj x u := by
  rw [mem_outLayer] at hx
  apply no_back_arc_of_qFree G hQ (u := u)
  rw [hx, dirDist_self, add_zero]
  have : k + 1 ≤ q := Nat.succ_le_of_lt hkq
  exact_mod_cast this

/-- No vertex in `outLayer G u k` (`1 ≤ k < q`) can send an arc back to `u` in a `QFree G q`
digraph (backward-compatible wrapper for `no_arc_outLayer_to_root_of_lt`). -/
theorem no_arc_outLayer_to_root_of_qFree {q k : ℕ} (hQ : QFree G q)
    (_hk1 : 1 ≤ k) (hkq : k < q) {u x : V} (hx : x ∈ outLayer G u k) :
    ¬ G.adj x u :=
  no_arc_outLayer_to_root_of_lt G hQ hkq hx

/-- No vertex in `outBall G u (q - 1)` can send an arc to `u` in a `QFree G q` digraph
(`1 ≤ q`). -/
lemma no_arc_outBall_to_root_of_qFree {q : ℕ} (hQ : QFree G q) (hq : 1 ≤ q)
    {u x : V} (hx : x ∈ outBall G u (q - 1)) : ¬ G.adj x u := by
  rw [mem_outBall] at hx
  apply no_back_arc_of_qFree G hQ (u := u)
  rw [dirDist_self, add_zero]
  have h1 : dirDist G u x + 1 ≤ ((q - 1 : ℕ) : ℕ∞) + 1 := add_le_add_left hx 1
  have h2 : ((q - 1 : ℕ) : ℕ∞) + 1 = (q : ℕ∞) := by
    have : q - 1 + 1 = q := Nat.sub_add_cancel hq
    exact_mod_cast this
  exact h2 ▸ h1

/-- Half-Ball Disjointness: if `QFree G q` and `a + b ≤ q`, then `outBall G u a` and
`inBall G u b` intersect ONLY at `{u}`. -/
theorem outBall_inter_inBall_eq_singleton {q a b : ℕ} (hQ : QFree G q) (hab : a + b ≤ q)
    (u : V) :
    outBall G u a ∩ inBall G u b = {u} := by
  ext v
  simp only [Finset.mem_inter, mem_outBall, mem_inBall, Finset.mem_singleton]
  constructor
  · rintro ⟨huv, hvu⟩
    by_contra hne
    cases hd1 : dirDist G u v with
    | top =>
      rw [hd1] at huv
      simp at huv
    | coe d1 =>
      cases hd2 : dirDist G v u with
      | top =>
        rw [hd2] at hvu
        simp at hvu
      | coe d2 =>
        rw [hd1] at huv
        rw [hd2] at hvu
        have hd1a : d1 ≤ a := by exact_mod_cast huv
        have hd2b : d2 ≤ b := by exact_mod_cast hvu
        have hpos : 1 ≤ d1 + d2 := by
          by_contra h0
          have hd10 : d1 = 0 := by omega
          subst hd10
          exact hne ((dirDist_eq_zero_iff G u v).1 hd1).symm
        have hw1 : HasDirWalk G u v d1 := ((dirDist_eq_coe_iff G).1 hd1).1
        have hw2 : HasDirWalk G v u d2 := ((dirDist_eq_coe_iff G).1 hd2).1
        exact hQ (d1 + d2) hpos (by omega) ⟨u, hasDirWalk_trans G hw1 hw2⟩
  · rintro rfl
    exact ⟨by rw [dirDist_self]; exact zero_le, by rw [dirDist_self]; exact zero_le⟩

lemma disjoint_outBall_sdiff_inBall_sdiff {q a b : ℕ} (hQ : QFree G q) (hab : a + b ≤ q)
    (u : V) :
    Disjoint (outBall G u a \ {u}) (inBall G u b \ {u}) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hv1 hv2
  have hmem : v ∈ outBall G u a ∩ inBall G u b := Finset.mem_inter.2 ⟨hv1.1, hv2.1⟩
  rw [outBall_inter_inBall_eq_singleton G hQ hab u, Finset.mem_singleton] at hmem
  exact hv1.2 hmem

lemma card_outBall_add_card_inBall_le {q a b : ℕ} (hQ : QFree G q) (hab : a + b ≤ q)
    (u : V) :
    (outBall G u a).card + (inBall G u b).card ≤ Fintype.card V + 1 := by
  have h1 := Finset.card_union_add_card_inter (outBall G u a) (inBall G u b)
  rw [outBall_inter_inBall_eq_singleton G hQ hab u, Finset.card_singleton] at h1
  have hu : (outBall G u a ∪ inBall G u b).card ≤ Fintype.card V :=
    Finset.card_le_univ _
  omega

lemma wSet_outBall_add_wSet_inBall_le {q a b : ℕ} (hQ : QFree G q) (hab : a + b ≤ q)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (u : V) :
    wSet w (outBall G u a) + wSet w (inBall G u b) ≤ totalWeight w + w u := by
  unfold totalWeight wSet
  have h1 := Finset.sum_union_inter (s₁ := outBall G u a) (s₂ := inBall G u b) (f := w)
  rw [outBall_inter_inBall_eq_singleton G hQ hab u, Finset.sum_singleton] at h1
  have hu : ∑ v ∈ outBall G u a ∪ inBall G u b, w v ≤ ∑ v ∈ Finset.univ, w v :=
    Finset.sum_le_univ_sum_of_nonneg hw
  linarith

/-! ## Section 2: Weighted Root-Averaged Layer Growth Duality -/

/-- Exact weighted double-counting duality between out-balls and in-balls of radius `k`:
`∑ u, w u * w(outBall G u k) = ∑ v, w v * w(inBall G v k)`. -/
theorem weighted_outBall_inBall_duality (w : V → ℝ) (k : ℕ) :
    ∑ u : V, w u * wSet w (outBall G u k) = ∑ v : V, w v * wSet w (inBall G v k) := by
  unfold wSet outBall inBall
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : dirDist G u v ≤ (k : ℕ∞) <;> simp [h, mul_comm]

/-- Exact weighted double-counting duality between out-layers and in-layers at distance `k`. -/
theorem weighted_outLayer_inLayer_duality (w : V → ℝ) (k : ℕ) :
    ∑ u : V, w u * wSet w (outLayer G u k) = ∑ v : V, w v * wSet w (inLayer G v k) := by
  unfold wSet outLayer inLayer
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
  by_cases h : dirDist G u v = (k : ℕ∞) <;> simp [h, mul_comm]

/-- Exact punctured weighted double-counting duality (excluding the root `u`). -/
theorem weighted_punctured_outBall_inBall_duality (w : V → ℝ) (k : ℕ) :
    ∑ u : V, w u * wSet w (outBall G u k \ {u}) =
      ∑ v : V, w v * wSet w (inBall G v k \ {v}) := by
  have h1 : ∀ u : V, wSet w (outBall G u k \ {u}) = wSet w (outBall G u k) - w u := by
    intro u
    unfold wSet
    have hu : u ∈ outBall G u k := self_mem_outBall G u k
    rw [Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.2 hu), Finset.sum_singleton]
  have h2 : ∀ v : V, wSet w (inBall G v k \ {v}) = wSet w (inBall G v k) - w v := by
    intro v
    unfold wSet
    have hv : v ∈ inBall G v k := self_mem_inBall G v k
    rw [Finset.sum_sdiff_eq_sub (Finset.singleton_subset_iff.2 hv), Finset.sum_singleton]
  simp_rw [h1, h2, mul_sub, Finset.sum_sub_distrib, weighted_outBall_inBall_duality]

/-- Unweighted specialization (`w ≡ 1`) of out-ball / in-ball double-counting duality. -/
theorem card_outBall_inBall_duality (k : ℕ) :
    ∑ u : V, (outBall G u k).card = ∑ v : V, (inBall G v k).card := by
  have h := weighted_outBall_inBall_duality G (fun _ => (1 : ℝ)) k
  have h' : (∑ u : V, ((outBall G u k).card : ℝ)) = ∑ v : V, ((inBall G v k).card : ℝ) := by
    simpa [wSet] using h
  exact_mod_cast h'

/-- Weighted handshaking identity: `∑ u, w u * wOutDeg G w u = ∑ v, w v * wInDeg G w v`. -/
theorem weighted_outDeg_inDeg_duality (w : V → ℝ) :
    ∑ u : V, w u * wOutDeg G w u = ∑ v : V, w v * wInDeg G w v := by
  have h := weighted_outLayer_inLayer_duality G w 1
  simpa [wOutDeg, wInDeg, outLayer_one, inLayer_one] using h

/-- Weighted Punctured Half-Ball Overlap Lemma: if `totalWeight w > 0` and every vertex with
positive weight has punctured `k₁`-out-ball of weight `> A` and punctured `k₂`-out-ball of weight
`> B` with `A + B ≥ W`, then `G` cannot be `QFree G (k₁ + k₂)`. -/
theorem not_qFree_of_punctured_outBall_gt {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (hW : 0 < totalWeight w) {k₁ k₂ : ℕ} {A B : ℝ}
    (hA : ∀ u, 0 < w u → A < wSet w (outBall G u k₁ \ {u}))
    (hB : ∀ u, 0 < w u → B < wSet w (outBall G u k₂ \ {u}))
    (hAB : totalWeight w ≤ A + B) :
    ¬ QFree G (k₁ + k₂) := by
  intro hQ
  have hsum_le :
      ∑ u : V, w u * (wSet w (outBall G u k₁ \ {u}) + wSet w (inBall G u k₂ \ {u})) ≤
        totalWeight w * totalWeight w := by
    calc
      ∑ u : V, w u * (wSet w (outBall G u k₁ \ {u}) + wSet w (inBall G u k₂ \ {u}))
          ≤ ∑ u : V, w u * totalWeight w := by
            refine Finset.sum_le_sum fun u _ => ?_
            have hdisj := disjoint_outBall_sdiff_inBall_sdiff G hQ le_rfl u
            have hle :
                wSet w (outBall G u k₁ \ {u}) + wSet w (inBall G u k₂ \ {u}) ≤ totalWeight w := by
              unfold wSet totalWeight
              rw [← Finset.sum_union hdisj]
              exact Finset.sum_le_univ_sum_of_nonneg hw
            exact mul_le_mul_of_nonneg_left hle (hw u)
      _ = totalWeight w * totalWeight w := by
            rw [← Finset.sum_mul]; rfl
  have hsum_eq :
      ∑ u : V, w u * (wSet w (outBall G u k₁ \ {u}) + wSet w (inBall G u k₂ \ {u})) =
        ∑ u : V, w u * (wSet w (outBall G u k₁ \ {u}) + wSet w (outBall G u k₂ \ {u})) := by
    simp_rw [mul_add, Finset.sum_add_distrib, weighted_punctured_outBall_inBall_duality]
  have hsum_gt :
      totalWeight w * (A + B) <
        ∑ u : V, w u * (wSet w (outBall G u k₁ \ {u}) + wSet w (outBall G u k₂ \ {u})) := by
    have hpos_ex : ∃ u₀ : V, 0 < w u₀ := by
      by_contra hall
      push Not at hall
      have h0 : totalWeight w ≤ 0 := Finset.sum_nonpos fun v _ => hall v
      linarith
    rcases hpos_ex with ⟨u₀, hu₀⟩
    have hterm_le : ∀ u ∈ (Finset.univ : Finset V),
        w u * (A + B) ≤
          w u * (wSet w (outBall G u k₁ \ {u}) + wSet w (outBall G u k₂ \ {u})) := by
      intro u _
      rcases eq_or_lt_of_le (hw u) with hu0 | hupos
      · rw [← hu0]; simp
      · exact mul_le_mul_of_nonneg_left (le_of_lt (add_lt_add (hA u hupos) (hB u hupos))) (hw u)
    have hterm_lt :
        w u₀ * (A + B) <
          w u₀ * (wSet w (outBall G u₀ k₁ \ {u₀}) + wSet w (outBall G u₀ k₂ \ {u₀})) :=
      mul_lt_mul_of_pos_left (add_lt_add (hA u₀ hu₀) (hB u₀ hu₀)) hu₀
    have hlt := Finset.sum_lt_sum hterm_le ⟨u₀, Finset.mem_univ u₀, hterm_lt⟩
    simpa [totalWeight, wSet, Finset.sum_mul] using hlt
  have hWW : totalWeight w * totalWeight w ≤ totalWeight w * (A + B) :=
    mul_le_mul_of_nonneg_left hAB (le_of_lt hW)
  linarith

end FiniteLayers

/-! ## Section 3: Exact Small-Outdegree (`r = 1`, `r = 2`) and High-Girth Deficit Theorems -/

section SmallDegreeAndShen

variable {V : Type*} [Fintype V]

lemma sinkFree_iff_one_le_outDeg (G : Digraph V) :
    G.SinkFree ↔ ∀ v : V, 1 ≤ outDeg G v := by
  constructor
  · intro hSF v
    rcases hSF v with ⟨w, hvw⟩
    exact Finset.card_pos.2 ⟨w, G.mem_outN.2 ⟨v, Finset.mem_singleton_self v, hvw⟩⟩
  · intro hdeg v
    rcases Finset.card_pos.1 (hdeg v) with ⟨w, hw⟩
    rcases G.mem_outN.1 hw with ⟨z, hz, hzw⟩
    rw [Finset.mem_singleton] at hz
    exact ⟨w, hz ▸ hzw⟩

/-- **Exact `r = 1` Global Girth Theorem:** Every nonempty finite loopless digraph with minimum
out-degree `≥ 1` (i.e., `SinkFree`) contains a directed cycle of length `1 ≤ m ≤ |V|`. -/
theorem exists_cycle_le_card_of_sinkFree [Nonempty V] (G : Digraph V) (hSF : G.SinkFree) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card V ∧ HasCycleOfLen G m := by
  let v₀ : V := Classical.arbitrary V
  let step : V → V := fun v => Classical.choose (hSF v)
  have hstep : ∀ v : V, G.adj v (step v) := fun v => Classical.choose_spec (hSF v)
  let seq : ℕ → V := fun k => step^[k] v₀
  have hwalk : ∀ a d : ℕ, HasDirWalk G (seq a) (seq (a + d)) d := by
    intro a d
    induction d generalizing a with
    | zero =>
      simp [seq, HasDirWalk, ReachIn]
    | succ d ih =>
      have hadj : G.adj (seq a) (seq (a + 1)) := by
        simpa [seq, Function.iterate_succ_apply'] using hstep (seq a)
      have hrest : HasDirWalk G (seq (a + 1)) (seq (a + (d + 1))) d := by
        simpa [Nat.add_assoc, Nat.add_comm 1 d] using ih (a + 1)
      exact ⟨seq (a + 1), hadj, hrest⟩
  have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by
    simp
  rcases Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (Fintype.card V + 1) => seq i.val) hlt
    with ⟨i, j, hij, heq⟩
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt' | hgt'
  · refine ⟨j.val - i.val, by omega, by omega, seq i.val, ?_⟩
    have hw := hwalk i.val (j.val - i.val)
    have hadd : i.val + (j.val - i.val) = j.val := by omega
    rw [hadd, ← heq] at hw
    exact hw
  · refine ⟨i.val - j.val, by omega, by omega, seq j.val, ?_⟩
    have hw := hwalk j.val (i.val - j.val)
    have hadd : j.val + (i.val - j.val) = i.val := by omega
    rw [hadd, heq] at hw
    exact hw

theorem dirGirth_le_card_of_sinkFree [Nonempty V] (G : Digraph V) (hSF : G.SinkFree) :
    dirGirth G ≤ (Fintype.card V : ℕ∞) := by
  rcases exists_cycle_le_card_of_sinkFree G hSF with ⟨m, hm1, hmle, hcyc⟩
  exact le_trans (dirGirth_le_of_hasCycleOfLen G hm1 hcyc) (by exact_mod_cast hmle)

theorem qFree_lt_card_of_sinkFree [Nonempty V] (G : Digraph V) (hSF : G.SinkFree)
    {q : ℕ} (hQ : QFree G q) : q < Fintype.card V := by
  by_contra hge
  push Not at hge
  rcases exists_cycle_le_card_of_sinkFree G hSF with ⟨m, hm1, hmle, hcyc⟩
  exact hQ m hm1 (le_trans hmle hge) hcyc

/-- **Weighted `r = 1` Global Girth Theorem:** For any finite loopless digraph with nonnegative
vertex weights `w` of positive total weight such that every vertex of positive weight has positive
weighted out-degree, there exists a directed cycle of length at most `|{v | 0 < w v}| ≤ |V|`. -/
theorem weighted_exists_cycle_of_pos_wOutDeg (G : Digraph V) {w : V → ℝ}
    (hW : 0 < totalWeight w)
    (hdeg : ∀ v, 0 < w v → 0 < wOutDeg G w v) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ (Finset.univ.filter (fun v => 0 < w v)).card ∧
      m ≤ Fintype.card V ∧ HasCycleOfLen G m := by
  set S : Finset V := Finset.univ.filter (fun v => 0 < w v) with hSdef
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have h0 : totalWeight w ≤ 0 := by
      refine Finset.sum_nonpos fun v _ => ?_
      by_contra hpos
      push Not at hpos
      have hv : v ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ v, hpos⟩
      rw [hemp] at hv
      exact Finset.notMem_empty v hv
    linarith
  have : Nonempty {v : V // v ∈ S} := ⟨⟨hSne.choose, hSne.choose_spec⟩⟩
  have hSF : (G.induce S).SinkFree := by
    intro ⟨u, hu⟩
    have hu_pos : 0 < w u := (Finset.mem_filter.1 hu).2
    have hout_pos : 0 < wOutDeg G w u := hdeg u hu_pos
    have hex : ∃ y ∈ G.outN {u}, 0 < w y := by
      by_contra hno
      push Not at hno
      have hle : wOutDeg G w u ≤ 0 := Finset.sum_nonpos fun y hy => hno y hy
      linarith
    rcases hex with ⟨y, hy, hy_pos⟩
    rcases G.mem_outN.1 hy with ⟨z, hz, hzy⟩
    rw [Finset.mem_singleton] at hz
    refine ⟨⟨y, Finset.mem_filter.2 ⟨Finset.mem_univ y, hy_pos⟩⟩, ?_⟩
    exact hz ▸ hzy
  rcases exists_cycle_le_card_of_sinkFree (G.induce S) hSF with ⟨m, hm1, hmS, hcyc⟩
  have hcardS : Fintype.card {v : V // v ∈ S} = S.card := Fintype.card_coe S
  rw [hcardS] at hmS
  refine ⟨m, hm1, hmS, le_trans hmS (Finset.card_le_univ S), ?_⟩
  exact hasCycleOfLen_map (G.induce S) Subtype.val (fun _ _ h => h) hcyc

/-- Total out-degree deficit below `r`: `outDeficit G r = ∑ v, (r - outDeg G v)`. -/
noncomputable def outDeficit (G : Digraph V) (r : ℕ) : ℕ :=
  ∑ v : V, (r - outDeg G v)

lemma outDeficit_eq_zero_iff (G : Digraph V) (r : ℕ) :
    outDeficit G r = 0 ↔ ∀ v : V, r ≤ outDeg G v := by
  unfold outDeficit
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h v
    have hv := h v (Finset.mem_univ v)
    omega
  · intro h v _
    have hv := h v
    omega

lemma outDeg_comap_equiv {W : Type*} [Fintype W] (G : Digraph W) (e : V ≃ W) (v : V) :
    outDeg (G.comap e) v = outDeg G (e v) := by
  unfold outDeg
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    rcases (G.comap e).mem_outN.1 hx with ⟨z, hz, hzx⟩
    rw [Finset.mem_singleton] at hz
    subst hz
    exact G.mem_outN.2 ⟨e z, Finset.mem_singleton_self _, hzx⟩
  · intro x₁ _ x₂ _ h
    exact e.injective h
  · intro y hy
    rcases G.mem_outN.1 hy with ⟨z, hz, hzy⟩
    rw [Finset.mem_singleton] at hz
    subst hz
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    refine (G.comap e).mem_outN.2 ⟨v, Finset.mem_singleton_self _, ?_⟩
    simpa [Digraph.comap] using hzy

lemma outDeficit_comap_equiv {W : Type*} [Fintype W] (G : Digraph W) (e : V ≃ W) (r : ℕ) :
    outDeficit (G.comap e) r = outDeficit G r := by
  unfold outDeficit
  rw [← e.sum_comp (fun w => r - outDeg G w)]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [outDeg_comap_equiv]

omit [Fintype V] in
lemma sinkFree_comap_equiv {W : Type*} (G : Digraph W) (e : V ≃ W) :
    (G.comap e).SinkFree ↔ G.SinkFree := by
  constructor
  · intro h w
    rcases h (e.symm w) with ⟨x, hx⟩
    exact ⟨e x, by simpa [Digraph.comap] using hx⟩
  · intro h v
    rcases h (e v) with ⟨y, hy⟩
    exact ⟨e.symm y, by simpa [Digraph.comap] using hy⟩

omit [Fintype V] in
lemma qFree_comap_equiv {W : Type*} (G : Digraph W) (e : V ≃ W) (q : ℕ) :
    QFree (G.comap e) q ↔ QFree G q := by
  constructor
  · intro h
    exact qFree_of_hom G e.symm (fun x y hxy => by simpa [Digraph.comap] using hxy) h
  · intro h
    exact qFree_of_hom (G.comap e) e (fun _ _ hxy => hxy) h

private lemma card_induce_outDeg_eq_of_isOutClosed (G : Digraph V) {S : Finset V}
    (hS : G.IsOutClosed S) (u : {v : V // v ∈ S}) :
    outDeg (G.induce S) u = outDeg G u.val := by
  unfold outDeg
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro x hx
    rcases (G.induce S).mem_outN.1 hx with ⟨z, hz, hzx⟩
    rw [Finset.mem_singleton] at hz
    subst hz
    exact G.mem_outN.2 ⟨z.val, Finset.mem_singleton_self _, hzx⟩
  · intro x₁ _ x₂ _ h
    exact Subtype.ext h
  · intro y hy
    rcases G.mem_outN.1 hy with ⟨z, hz, hzy⟩
    rw [Finset.mem_singleton] at hz
    subst hz
    have hyS : y ∈ S := hS u.val u.property y hzy
    refine ⟨⟨y, hyS⟩, ?_, rfl⟩
    exact (G.induce S).mem_outN.2 ⟨u, Finset.mem_singleton_self _, hzy⟩

private lemma shen_ab_bound {a b r : ℕ} (ha : 1 ≤ a) (hab : a + b ≤ 2 * r + 1) :
    (a - 1) * b ≤ r * r := by
  have h1 : (a - 1) + b ≤ 2 * r := by omega
  have h2 : (4 : ℤ) * (((a - 1 : ℕ) : ℤ) * (b : ℤ)) ≤
      (((a - 1 : ℕ) : ℤ) + (b : ℤ)) * (((a - 1 : ℕ) : ℤ) + (b : ℤ)) := by
    nlinarith [sq_nonneg (((a - 1 : ℕ) : ℤ) - (b : ℤ))]
  have h3 : (((a - 1 : ℕ) : ℤ) + (b : ℤ)) ≤ (2 * r : ℕ) := by exact_mod_cast h1
  have h4 : (4 : ℤ) * (((a - 1 : ℕ) : ℤ) * (b : ℤ)) ≤ (4 : ℤ) * ((r : ℤ) * (r : ℤ)) := by
    nlinarith
  exact_mod_cast (show ((a - 1 : ℕ) : ℤ) * (b : ℤ) ≤ (r : ℤ) * (r : ℤ) by linarith)

/-- Vertex-cloning step for Shen's (2000) deficit reduction: given an arc `u → v` with
`outDeg G u < R` and `R ≤ outDeg G v`, cloning `v` with unique in-neighbor `u` preserves `SinkFree`
and `QFree`, increases vertex count by `1`, and strictly decreases `outDeficit G R` by `1`. -/
private lemma shen_clone_step {n R q : ℕ} (G : Digraph (Fin n)) (hSF : G.SinkFree)
    (hQ : QFree G q) {u v : Fin n} (huv : G.adj u v) (hu : outDeg G u < R)
    (hv : R ≤ outDeg G v) :
    ∃ G' : Digraph (Fin (n + 1)),
      G'.SinkFree ∧ QFree G' q ∧ outDeficit G' R + 1 = outDeficit G R := by
  let π : Fin (n + 1) → Fin n := fun x =>
    if hx : x.val < n then ⟨x.val, hx⟩ else v
  let G' : Digraph (Fin (n + 1)) :=
    { adj := fun x y =>
        if x = Fin.last n then
          ∃ hy : y.val < n, G.adj v ⟨y.val, hy⟩
        else if y = Fin.last n then
          x = u.castSucc
        else
          G.adj (π x) (π y)
      loopless := by
        intro x hx
        by_cases hxl : x = Fin.last n
        · rw [ite_eq_left hxl] at hx
          rcases hx with ⟨h, _⟩
          rw [hxl] at h
          simp at h
        · rw [ite_eq_right hxl, ite_eq_right hxl] at hx
          exact G.loopless (π x) hx }
  have hπ_hom : ∀ x y : Fin (n + 1), G'.adj x y → G.adj (π x) (π y) := by
    intro x y hxy
    dsimp [G'] at hxy
    by_cases hxl : x = Fin.last n
    · rw [ite_eq_left hxl] at hxy
      rcases hxy with ⟨hy, hadj⟩
      have hπx : π x = v := by simp [π, hxl]
      have hπy : π y = ⟨y.val, hy⟩ := by simp [π, hy]
      rw [hπx, hπy]
      exact hadj
    · rw [ite_eq_right hxl] at hxy
      by_cases hyl : y = Fin.last n
      · rw [ite_eq_left hyl] at hxy
        subst hxy
        have hπx : π u.castSucc = u := by simp [π, u.isLt]
        have hπy : π y = v := by simp [π, hyl]
        rw [hπx, hπy]
        exact huv
      · rw [ite_eq_right hyl] at hxy
        exact hxy
  have hQ' : QFree G' q := qFree_of_hom G' π hπ_hom hQ
  have hout_last : outDeg G' (Fin.last n) = outDeg G v := by
    unfold outDeg
    refine Finset.card_bij (fun y _ => π y) ?_ ?_ ?_
    · intro y hy
      rcases G'.mem_outN.1 hy with ⟨z, hz, hzy⟩
      rw [Finset.mem_singleton] at hz
      subst hz
      have hadj := hπ_hom (Fin.last n) y hzy
      have hπl : π (Fin.last n) = v := by simp [π]
      rw [hπl] at hadj
      exact G.mem_outN.2 ⟨v, Finset.mem_singleton_self v, hadj⟩
    · intro y₁ hy₁ y₂ hy₂ hEq
      rcases G'.mem_outN.1 hy₁ with ⟨z₁, hz₁, hzy₁⟩
      rcases G'.mem_outN.1 hy₂ with ⟨z₂, hz₂, hzy₂⟩
      rw [Finset.mem_singleton] at hz₁ hz₂
      subst hz₁; subst hz₂
      dsimp [G'] at hzy₁ hzy₂
      rw [ite_eq_left rfl] at hzy₁ hzy₂
      rcases hzy₁ with ⟨h1, _⟩
      rcases hzy₂ with ⟨h2, _⟩
      simp [π, h1, h2] at hEq
      exact Fin.ext hEq
    · intro w hw
      rcases G.mem_outN.1 hw with ⟨z, hz, hzw⟩
      rw [Finset.mem_singleton] at hz
      subst hz
      refine ⟨w.castSucc, ?_, by simp [π, w.isLt]⟩
      refine G'.mem_outN.2 ⟨Fin.last n, Finset.mem_singleton_self _, ?_⟩
      dsimp [G']
      rw [ite_eq_left rfl]
      exact ⟨w.isLt, hzw⟩
  have hout_cast_ne : ∀ x : Fin n, x ≠ u → outDeg G' x.castSucc = outDeg G x := by
    intro x hxu
    unfold outDeg
    refine Finset.card_bij (fun y _ => π y) ?_ ?_ ?_
    · intro y hy
      rcases G'.mem_outN.1 hy with ⟨z, hz, hzy⟩
      rw [Finset.mem_singleton] at hz
      subst hz
      have hadj := hπ_hom x.castSucc y hzy
      have hπx : π x.castSucc = x := by simp [π, x.isLt]
      rw [hπx] at hadj
      exact G.mem_outN.2 ⟨x, Finset.mem_singleton_self x, hadj⟩
    · intro y₁ hy₁ y₂ hy₂ hEq
      rcases G'.mem_outN.1 hy₁ with ⟨z₁, hz₁, hzy₁⟩
      rcases G'.mem_outN.1 hy₂ with ⟨z₂, hz₂, hzy₂⟩
      rw [Finset.mem_singleton] at hz₁ hz₂
      subst hz₁; subst hz₂
      have hxl : x.castSucc ≠ Fin.last n := Fin.castSucc_ne_last x
      dsimp [G'] at hzy₁ hzy₂
      rw [ite_eq_right hxl] at hzy₁ hzy₂
      have hy₁l : y₁ ≠ Fin.last n := by
        intro h
        rw [ite_eq_left h] at hzy₁
        exact hxu (Fin.castSucc_injective n hzy₁)
      have hy₂l : y₂ ≠ Fin.last n := by
        intro h
        rw [ite_eq_left h] at hzy₂
        exact hxu (Fin.castSucc_injective n hzy₂)
      have h1 : y₁.val < n := Fin.val_lt_last hy₁l
      have h2 : y₂.val < n := Fin.val_lt_last hy₂l
      simp [π, h1, h2] at hEq
      exact Fin.ext hEq
    · intro w hw
      rcases G.mem_outN.1 hw with ⟨z, hz, hzw⟩
      rw [Finset.mem_singleton] at hz
      have hxw : G.adj x w := hz ▸ hzw
      refine ⟨w.castSucc, ?_, by simp [π, w.isLt]⟩
      refine G'.mem_outN.2 ⟨x.castSucc, Finset.mem_singleton_self _, ?_⟩
      dsimp [G']
      rw [ite_eq_right (Fin.castSucc_ne_last x), ite_eq_right (Fin.castSucc_ne_last w)]
      simpa [π, x.isLt, w.isLt] using hxw
  have hout_u : outDeg G' u.castSucc = outDeg G u + 1 := by
    have hset :
        G'.outN {u.castSucc} =
          insert (Fin.last n) ((G.outN {u}).image Fin.castSucc) := by
      ext y
      simp only [Digraph.mem_outN, Finset.mem_singleton, exists_eq_left,
        Finset.mem_insert, Finset.mem_image]
      dsimp [G']
      rw [ite_eq_right (Fin.castSucc_ne_last u)]
      by_cases hyl : y = Fin.last n
      · subst hyl
        simp
      · rw [ite_eq_right hyl]
        have hy_lt : y.val < n := Fin.val_lt_last hyl
        constructor
        · intro hadj
          right
          refine ⟨⟨y.val, hy_lt⟩, ?_, Fin.ext rfl⟩
          simpa [π, u.isLt, hy_lt] using hadj
        · rintro (h | ⟨w, hw, rfl⟩)
          · exact absurd h hyl
          · simpa [π, u.isLt, w.isLt] using hw
    unfold outDeg
    rw [hset, Finset.card_insert_of_notMem,
      Finset.card_image_of_injective _ (Fin.castSucc_injective n)]
    simp [Fin.castSucc_ne_last]
  have hSF' : G'.SinkFree := by
    rw [sinkFree_iff_one_le_outDeg]
    intro x
    by_cases hxl : x = Fin.last n
    · rw [hxl, hout_last]; omega
    · have hx_lt : x.val < n := Fin.val_lt_last hxl
      have hx_eq : x = (⟨x.val, hx_lt⟩ : Fin n).castSucc := Fin.ext rfl
      rw [hx_eq]
      by_cases hxu : (⟨x.val, hx_lt⟩ : Fin n) = u
      · rw [hxu, hout_u]; omega
      · rw [hout_cast_ne _ hxu]
        exact (sinkFree_iff_one_le_outDeg G).1 hSF _
  have hdef' : outDeficit G' R + 1 = outDeficit G R := by
    unfold outDeficit
    rw [Fin.sum_univ_castSucc, hout_last]
    have hlast0 : R - outDeg G v = 0 := by omega
    rw [hlast0, add_zero]
    have hu_mem : u ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ u
    rw [← Finset.add_sum_erase _ _ hu_mem]
    conv_rhs => rw [← Finset.add_sum_erase _ _ hu_mem]
    have herase :
        ∑ x ∈ Finset.univ.erase u, (R - outDeg G' x.castSucc) =
          ∑ x ∈ Finset.univ.erase u, (R - outDeg G x) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [hout_cast_ne x (Finset.ne_of_mem_erase hx)]
    rw [herase, hout_u]
    omega
  exact ⟨G', hSF', hQ', hdef'⟩

/-- Induced-ball deficit bound for Shen's growth step: inducing on `U = outBall G u (j + 1) \ {u}`
when `j + 2 ≤ g - 1` and `|outLayer G u (j + 2)| < R` yields a sink-free `QFree (g - 1)` digraph
with `outDeficit (G.induce U) R ≤ |outLayer G u (j + 1)| * |outLayer G u (j + 2)|`. -/
private lemma shen_induce_ball_step {n R g j : ℕ} (G : Digraph (Fin n))
    (hdegR : ∀ v : Fin n, R ≤ outDeg G v) (hQ : QFree G (g - 1))
    (hj : j + 2 ≤ g - 1) (u : Fin n)
    (hb : (outLayer G u (j + 2)).card < R) :
    let U : Finset (Fin n) := (outBall G u (j + 1)).filter (fun v => v ≠ u)
    U.card + 1 = (outBall G u (j + 1)).card ∧
      (G.induce U).SinkFree ∧
      QFree (G.induce U) (g - 1) ∧
      outDeficit (G.induce U) R ≤ (outLayer G u (j + 1)).card * (outLayer G u (j + 2)).card := by
  intro U
  set a := (outLayer G u (j + 1)).card
  set b := (outLayer G u (j + 2)).card
  have hu_mem : u ∈ outBall G u (j + 1) := self_mem_outBall G u (j + 1)
  have hU_eq : U = (outBall G u (j + 1)).erase u := by
    ext x
    simp [U, Finset.mem_erase, and_comm]
  have hU_card : U.card + 1 = (outBall G u (j + 1)).card := by
    rw [hU_eq, Finset.card_erase_of_mem hu_mem]
    have : 1 ≤ (outBall G u (j + 1)).card := Finset.card_pos.2 ⟨u, hu_mem⟩
    omega
  have hdeg_ind : ∀ x : {v : Fin n // v ∈ U},
      (x.val ∈ outBall G u j → R ≤ outDeg (G.induce U) x) ∧
      (x.val ∈ outLayer G u (j + 1) → R - b ≤ outDeg (G.induce U) x) := by
    intro ⟨x, hxU⟩
    have hxB1 : x ∈ outBall G u (j + 1) := (Finset.mem_filter.1 hxU).1
    constructor
    · intro hxBj
      have hsub : G.outN {x} ⊆ U := by
        intro y hy
        have hyB1 : y ∈ outBall G u (j + 1) := outN_subset_outBall_succ G hxBj hy
        refine Finset.mem_filter.2 ⟨hyB1, ?_⟩
        intro hyu
        rcases G.mem_outN.1 hy with ⟨z, hz, hzy⟩
        rw [Finset.mem_singleton] at hz
        have hxu : G.adj x u := hz ▸ (hyu ▸ hzy)
        exact no_arc_outBall_to_root_of_qFree G hQ (by omega)
          (outBall_mono G u (by omega) hxBj) hxu
      have hcard_le : (G.outN {x}).card ≤ outDeg (G.induce U) ⟨x, hxU⟩ := by
        unfold outDeg
        refine Finset.card_le_card_of_injOn (fun y =>
          if hy : y ∈ U then ⟨y, hy⟩ else ⟨x, hxU⟩) ?_ ?_
        · intro y hy
          have hyU : y ∈ U := hsub hy
          dsimp only
          rw [dite_eq_left hyU]
          rcases G.mem_outN.1 hy with ⟨z, hz, hzy⟩
          rw [Finset.mem_singleton] at hz
          subst hz
          exact (G.induce U).mem_outN.2 ⟨⟨z, hxU⟩, Finset.mem_singleton_self _, hzy⟩
        · intro y₁ hy₁ y₂ hy₂ hEq
          dsimp only at hEq
          rw [dite_eq_left (hsub hy₁), dite_eq_left (hsub hy₂)] at hEq
          exact congrArg Subtype.val hEq
      exact le_trans (hdegR x) hcard_le
    · intro _hxL
      have hsub : (G.outN {x}).filter (fun y => y ∉ outLayer G u (j + 2)) ⊆ U := by
        intro y hy
        rcases Finset.mem_filter.1 hy with ⟨hyN, hyNotL⟩
        have hyB2 : y ∈ outBall G u (j + 2) := outN_subset_outBall_succ G hxB1 hyN
        have hyB1 : y ∈ outBall G u (j + 1) := by
          rw [mem_outBall] at hyB2 ⊢
          rw [mem_outLayer] at hyNotL
          cases hd : dirDist G u y with
          | top => rw [hd] at hyB2; simp at hyB2
          | coe m =>
            rw [hd] at hyB2 hyNotL
            have hm1 : m ≤ j + 2 := by exact_mod_cast hyB2
            have hm2 : m ≠ j + 2 := fun h => hyNotL (congrArg (Nat.cast : ℕ → ℕ∞) h)
            exact_mod_cast (show m ≤ j + 1 by omega)
        refine Finset.mem_filter.2 ⟨hyB1, ?_⟩
        intro hyu
        rcases G.mem_outN.1 hyN with ⟨z, hz, hzy⟩
        rw [Finset.mem_singleton] at hz
        have hxu : G.adj x u := hz ▸ (hyu ▸ hzy)
        exact no_arc_outBall_to_root_of_qFree G hQ (by omega)
          (outBall_mono G u (by omega) hxB1) hxu
      have hcard_diff :
          (G.outN {x}).card - b ≤
            ((G.outN {x}).filter (fun y => y ∉ outLayer G u (j + 2))).card := by
        have hdisj : Disjoint ((G.outN {x}).filter (fun y => y ∈ outLayer G u (j + 2)))
            ((G.outN {x}).filter (fun y => y ∉ outLayer G u (j + 2))) := by
          rw [Finset.disjoint_left]
          intro y h1 h2
          exact (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
        have hunion :
            (G.outN {x}).filter (fun y => y ∈ outLayer G u (j + 2)) ∪
              (G.outN {x}).filter (fun y => y ∉ outLayer G u (j + 2)) = G.outN {x} := by
          ext y
          simp only [Finset.mem_union, Finset.mem_filter]
          tauto
        have h1 :
            ((G.outN {x}).filter (fun y => y ∈ outLayer G u (j + 2))).card +
              ((G.outN {x}).filter (fun y => y ∉ outLayer G u (j + 2))).card =
              (G.outN {x}).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have h2 : ((G.outN {x}).filter (fun y => y ∈ outLayer G u (j + 2))).card ≤ b :=
          Finset.card_le_card fun y hy => (Finset.mem_filter.1 hy).2
        omega
      have hcard_le :
          ((G.outN {x}).filter (fun y => y ∉ outLayer G u (j + 2))).card ≤
            outDeg (G.induce U) ⟨x, hxU⟩ := by
        unfold outDeg
        refine Finset.card_le_card_of_injOn (fun y =>
          if hy : y ∈ U then ⟨y, hy⟩ else ⟨x, hxU⟩) ?_ ?_
        · intro y hy
          have hyU : y ∈ U := hsub hy
          dsimp only
          rw [dite_eq_left hyU]
          rcases (Finset.mem_filter.1 hy) with ⟨hyN, _⟩
          rcases G.mem_outN.1 hyN with ⟨z, hz, hzy⟩
          rw [Finset.mem_singleton] at hz
          subst hz
          exact (G.induce U).mem_outN.2 ⟨⟨z, hxU⟩, Finset.mem_singleton_self _, hzy⟩
        · intro y₁ hy₁ y₂ hy₂ hEq
          dsimp only at hEq
          rw [dite_eq_left (hsub hy₁), dite_eq_left (hsub hy₂)] at hEq
          exact congrArg Subtype.val hEq
      have hxR := hdegR x
      unfold outDeg at hxR
      omega
  have hSF_ind : (G.induce U).SinkFree := by
    rw [sinkFree_iff_one_le_outDeg]
    intro x
    have hxB1 : x.val ∈ outBall G u (j + 1) := (Finset.mem_filter.1 x.property).1
    have hxU' : x.val ∈ outBall G u j ∨ x.val ∈ outLayer G u (j + 1) := by
      simp only [outBall_succ_eq_union, Finset.mem_union] at hxB1
      exact hxB1
    rcases hxU' with h1 | h2
    · have := (hdeg_ind x).1 h1; omega
    · have := (hdeg_ind x).2 h2; omega
  have hQ_ind : QFree (G.induce U) (g - 1) :=
    qFree_of_hom (G.induce U) Subtype.val (fun _ _ h => h) hQ
  have hdef_ind : outDeficit (G.induce U) R ≤ a * b := by
    unfold outDeficit
    have hterm : ∀ x : {v : Fin n // v ∈ U},
        R - outDeg (G.induce U) x ≤
          if x.val ∈ outLayer G u (j + 1) then b else 0 := by
      intro x
      by_cases hxL : x.val ∈ outLayer G u (j + 1)
      · rw [ite_eq_left hxL]
        have := (hdeg_ind x).2 hxL
        omega
      · rw [ite_eq_right hxL]
        have hxB1 : x.val ∈ outBall G u (j + 1) := (Finset.mem_filter.1 x.property).1
        have hxBj : x.val ∈ outBall G u j := by
          simp only [outBall_succ_eq_union, Finset.mem_union] at hxB1
          exact hxB1.resolve_right hxL
        have := (hdeg_ind x).1 hxBj
        omega
    calc
      ∑ x : {v : Fin n // v ∈ U}, (R - outDeg (G.induce U) x)
          ≤ ∑ x : {v : Fin n // v ∈ U},
              (if x.val ∈ outLayer G u (j + 1) then b else 0) :=
            Finset.sum_le_sum fun x _ => hterm x
      _ = ∑ x ∈ U, (if x ∈ outLayer G u (j + 1) then b else 0) := by
            simpa using Finset.sum_coe_sort U (fun x => if x ∈ outLayer G u (j + 1) then b else 0)
      _ = (U.filter (fun x => x ∈ outLayer G u (j + 1))).card * b := by
            rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul]
      _ ≤ a * b :=
            Nat.mul_le_mul_right b (Finset.card_le_card fun x hx =>
              (Finset.mem_filter.1 hx).2)
  exact ⟨hU_card, hSF_ind, hQ_ind, hdef_ind⟩

/-- Internal `Fin n` core for Shen's (2000) high-girth out-degree deficit theorem. -/
private theorem shen_fin_deficit_bound :
    ∀ r : ℕ, 1 ≤ r →
      ∀ n : ℕ, 0 < n → ∀ (G : Digraph (Fin n)) (g : ℕ),
        2 * r - 1 ≤ g → G.SinkFree → QFree G (g - 1) →
        r * (g - 1) + 1 ≤ n + outDeficit G r := by
  intro r hr
  induction r with
  | zero => omega
  | succ r ih =>
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · -- Base case `r = 1`: `g ≤ n ≤ n + outDeficit G 1`
      intro n hn G g _hg hSF hQ
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hlt := qFree_lt_card_of_sinkFree G hSF hQ
      rw [Fintype.card_fin] at hlt
      omega
    · -- Inductive step `R := r + 1 ≥ 2`
      set R := r + 1 with hRdef
      have hih : ∀ n : ℕ, 0 < n → ∀ (G : Digraph (Fin n)) (g : ℕ),
          2 * r - 1 ≤ g → G.SinkFree → QFree G (g - 1) →
          r * (g - 1) + 1 ≤ n + outDeficit G r := ih hrpos
      -- Proof by contradiction with lexicographically minimal `(n + outDeficit G R, outDeficit G R)`
      intro n0 hn0 G0 g0 hg0 hSF0 hQ0
      by_contra hbad0
      push Not at hbad0
      let HasBadSum (M : ℕ) : Prop :=
        ∃ n > 0, ∃ (G : Digraph (Fin n)) (g : ℕ),
          2 * R - 1 ≤ g ∧ G.SinkFree ∧ QFree G (g - 1) ∧
          n + outDeficit G R = M ∧ M < R * (g - 1) + 1
      have hexM : ∃ M : ℕ, HasBadSum M :=
        ⟨n0 + outDeficit G0 R, n0, hn0, G0, g0, hg0, hSF0, hQ0, rfl, hbad0⟩
      let M₀ : ℕ := Nat.find hexM
      have hM₀_spec : HasBadSum M₀ := Nat.find_spec hexM
      have hM₀_min : ∀ M < M₀, ¬ HasBadSum M := fun M hlt => Nat.find_min hexM hlt
      let HasBadDef (t : ℕ) : Prop :=
        ∃ n > 0, ∃ (G : Digraph (Fin n)) (g : ℕ),
          2 * R - 1 ≤ g ∧ G.SinkFree ∧ QFree G (g - 1) ∧
          n + outDeficit G R = M₀ ∧ outDeficit G R = t ∧ M₀ < R * (g - 1) + 1
      have hexT : ∃ t : ℕ, HasBadDef t := by
        rcases hM₀_spec with ⟨n, hn, G, g, hg, hSF, hQ, hsum, hlt⟩
        exact ⟨outDeficit G R, n, hn, G, g, hg, hSF, hQ, hsum, rfl, hlt⟩
      let t₀ : ℕ := Nat.find hexT
      have ht₀_min : ∀ t < t₀, ¬ HasBadDef t := fun t hlt => Nat.find_min hexT hlt
      rcases Nat.find_spec hexT with ⟨n, hn, G, g, hg, hSF, hQ, hsum, htdef, hMlt⟩
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      -- Claim 1: `outDeficit G R = 0`
      have ht0 : outDeficit G R = 0 := by
        by_contra htpos
        have ht_gt : 0 < outDeficit G R := Nat.pos_of_ne_zero htpos
        set S : Finset (Fin n) := Finset.univ.filter (fun v => outDeg G v < R) with hSdef
        have hSne : S.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          have hall : ∀ v : Fin n, R ≤ outDeg G v := by
            intro v
            by_contra hlt
            push Not at hlt
            have hv : v ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ v, hlt⟩
            rw [hemp] at hv
            exact Finset.notMem_empty v hv
          rw [(outDeficit_eq_zero_iff G R).2 hall] at ht_gt
          exact lt_irrefl 0 ht_gt
        by_cases hclosed : G.IsOutClosed S
        · -- Case 1a: `S` is out-closed; restrict to `G[S]` and apply `r = 1` + IH at `r = R - 1`
          let eS : Fin S.card ≃ {v : Fin n // v ∈ S} :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
          let H : Digraph (Fin S.card) := (G.induce S).comap eS
          have hSpos : 0 < S.card := Finset.card_pos.2 hSne
          have hH_SF_ind : (G.induce S).SinkFree := by
            intro ⟨u, hu⟩
            rcases hSF u with ⟨w, huw⟩
            exact ⟨⟨w, hclosed u hu w huw⟩, huw⟩
          have hH_SF : H.SinkFree := (sinkFree_comap_equiv (G.induce S) eS).2 hH_SF_ind
          have hH_Q_ind : QFree (G.induce S) (g - 1) :=
            qFree_of_hom (G.induce S) Subtype.val (fun _ _ h => h) hQ
          have hH_Q : QFree H (g - 1) := (qFree_comap_equiv (G.induce S) eS (g - 1)).2 hH_Q_ind
          have hH_ih := hih S.card hSpos H g (by omega) hH_SF hH_Q
          have : Nonempty (Fin S.card) := ⟨⟨0, hSpos⟩⟩
          have hH_g : g ≤ S.card := by
            have hlt := qFree_lt_card_of_sinkFree H hH_SF hH_Q
            rw [Fintype.card_fin] at hlt
            omega
          have hdef_H : outDeficit H r = outDeficit (G.induce S) r :=
            outDeficit_comap_equiv (G.induce S) eS r
          have hdef_split : S.card + outDeficit (G.induce S) r ≤ outDeficit G R := by
            have hsub : ∑ v ∈ S, (R - outDeg G v) ≤ outDeficit G R :=
              Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
            have hattach :
                ∑ v ∈ S, (R - outDeg G v) =
                  ∑ u : {v : Fin n // v ∈ S}, (1 + (r - outDeg (G.induce S) u)) := by
              rw [← Finset.sum_coe_sort S (fun v => R - outDeg G v)]
              refine Finset.sum_congr rfl fun u _ => ?_
              rw [card_induce_outDeg_eq_of_isOutClosed G hclosed u]
              have hu_lt : outDeg G u.val < R := (Finset.mem_filter.1 u.property).2
              omega
            rw [hattach, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
              Fintype.card_coe, smul_eq_mul, mul_one] at hsub
            exact hsub
          have hSn : S.card ≤ n := by
            simpa [Fintype.card_fin] using Finset.card_le_univ S
          have hmul : R * (g - 1) = r * (g - 1) + (g - 1) := by
            rw [hRdef]; ring
          omega
        · -- Case 1b: `S` is not out-closed; clone `v ∉ S` via `shen_clone_step`
          have hex_uv : ∃ u ∈ S, ∃ v, G.adj u v ∧ v ∉ S := by
            unfold Digraph.IsOutClosed at hclosed
            push Not at hclosed
            exact hclosed
          rcases hex_uv with ⟨u, huS, v, huv, hvS⟩
          have hu_lt : outDeg G u < R := (Finset.mem_filter.1 huS).2
          have hv_ge : R ≤ outDeg G v := by
            by_contra hlt
            push Not at hlt
            exact hvS (Finset.mem_filter.2 ⟨Finset.mem_univ v, hlt⟩)
          rcases shen_clone_step G hSF hQ huv hu_lt hv_ge with ⟨G', hSF', hQ', hdef'⟩
          have hlt_t : outDeficit G' R < t₀ := by omega
          exact ht₀_min (outDeficit G' R) hlt_t
            ⟨n + 1, by omega, G', g, hg, hSF', hQ', by omega, rfl, hMlt⟩
      -- Claim 2: `∀ v, R ≤ outDeg G v`, `n < R * (g - 1) + 1`, and `(R - 1) * (g - 1) + 1 ≤ n`
      have hdegR : ∀ v : Fin n, R ≤ outDeg G v := (outDeficit_eq_zero_iff G R).1 ht0
      have hn_lt : n < R * (g - 1) + 1 := by omega
      have hdef_r0 : outDeficit G r = 0 :=
        (outDeficit_eq_zero_iff G r).2 (fun v => by have := hdegR v; omega)
      have hn_ge : r * (g - 1) + 1 ≤ n := by
        have h := hih n hn G g (by omega) hSF hQ
        omega
      -- Threshold `F` and key inequality `(F - 2) + r^2 < n`
      set F : ℕ := if 2 * R ≤ g then (n + R + 2) / 2 else (n + 3) / 2 with hFdef
      have hF_key : F - 2 + r * r < n := by
        by_cases h2R : 2 * R ≤ g
        · rw [ite_eq_left h2R] at hFdef
          have h1 : 2 * (F - 2) ≤ n + R - 2 := by omega
          have h2 : r * (2 * R - 1) + 1 ≤ n := by
            have : r * (2 * R - 1) ≤ r * (g - 1) := Nat.mul_le_mul_left r (by omega)
            omega
          have h3 : 2 * (r * r) + R ≤ r * (2 * R - 1) + 1 := by
            have : r * (2 * R - 1) + 1 = 2 * (r * r) + (r + 1) := by
              have : 2 * R - 1 = 2 * r + 1 := by omega
              rw [this]; ring
            omega
          omega
        · rw [ite_eq_right h2R] at hFdef
          have hg_eq : g = 2 * R - 1 := by omega
          have h1 : 2 * (F - 2) ≤ n - 1 := by omega
          have h2 : 2 * (r * r) + 1 ≤ n := by
            have : r * (g - 1) = 2 * (r * r) := by
              have : g - 1 = 2 * r := by omega
              rw [this]; ring
            omega
          omega
      -- Claim 3: Out-ball growth `1 + i * R ≤ |outBall G u i| ∨ F ≤ |outBall G u i|` for `i ≤ g - 1`
      have hgrowth : ∀ (u : Fin n) (i : ℕ), i ≤ g - 1 →
          1 + i * R ≤ (outBall G u i).card ∨ F ≤ (outBall G u i).card := by
        intro u i
        induction i using Nat.strong_induction_on with
        | h i ihi =>
          intro hi
          rcases i with _ | _ | j
          · left
            rw [outBall_zero, Finset.card_singleton]
            simp
          · left
            have h1 : (outBall G u 1).card = 1 + (outLayer G u 1).card := by
              rw [card_outBall_succ, outBall_zero, Finset.card_singleton]
            rw [h1, outLayer_one]
            have := hdegR u
            unfold outDeg at this
            omega
          · -- `i = j + 2 ≤ g - 1`
            by_cases hF : F ≤ (outBall G u (j + 2)).card
            · exact Or.inr hF
            · left
              push Not at hF
              have hBj_lt : (outBall G u j).card < F :=
                lt_of_le_of_lt (Finset.card_le_card (outBall_mono G u (by omega))) hF
              have hBj1_lt : (outBall G u (j + 1)).card < F :=
                lt_of_le_of_lt (Finset.card_le_card (outBall_mono G u (by omega))) hF
              have hBj : 1 + j * R ≤ (outBall G u j).card := by
                rcases ihi j (by omega) (by omega) with h | h
                · exact h
                · exact absurd h (not_le_of_gt hBj_lt)
              have hBj1 : 1 + (j + 1) * R ≤ (outBall G u (j + 1)).card := by
                rcases ihi (j + 1) (by omega) (by omega) with h | h
                · exact h
                · exact absurd h (not_le_of_gt hBj1_lt)
              by_contra hlt_B2
              push Not at hlt_B2
              set a := (outLayer G u (j + 1)).card with ha_def
              set b := (outLayer G u (j + 2)).card with hb_def
              have hcard1 : (outBall G u (j + 1)).card = (outBall G u j).card + a :=
                card_outBall_succ G u j
              have hcard2 : (outBall G u (j + 2)).card = (outBall G u (j + 1)).card + b :=
                card_outBall_succ G u (j + 1)
              have hcard2' : (outBall G u (j + 1 + 1)).card = (outBall G u (j + 1)).card + b :=
                hcard2
              have hb_lt : b < R := by
                have : (j + 1 + 1) * R = (j + 1) * R + R := by ring
                omega
              have hab_le : a + b ≤ 2 * r + 1 := by
                have : (j + 1 + 1) * R = j * R + 2 * R := by ring
                omega
              set U : Finset (Fin n) := (outBall G u (j + 1)).filter (fun v => v ≠ u) with hU_def
              rcases shen_induce_ball_step G hdegR hQ hi u hb_lt with
                ⟨hU_card, hH_SF_ind, hH_Q_ind, hdef_ind⟩
              change U.card + 1 = (outBall G u (j + 1)).card at hU_card
              have h1R : 1 ≤ (j + 1) * R := Nat.mul_pos (Nat.succ_pos j) (by omega)
              have hU_pos : 0 < U.card := by omega
              let eU : Fin U.card ≃ {v : Fin n // v ∈ U} :=
                (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
              let H : Digraph (Fin U.card) := (G.induce U).comap eU
              have hH_SF : H.SinkFree := (sinkFree_comap_equiv (G.induce U) eU).2 hH_SF_ind
              have hH_Q : QFree H (g - 1) :=
                (qFree_comap_equiv (G.induce U) eU (g - 1)).2 hH_Q_ind
              have hdef_H : outDeficit H R ≤ a * b := by
                rw [outDeficit_comap_equiv (G.induce U) eU R]
                exact hdef_ind
              have hUH_lt : U.card + outDeficit H R < M₀ := by
                have hsq : U.card + outDeficit H R ≤ F - 2 + r * r := by
                  rcases Nat.eq_zero_or_pos a with ha0 | hapos
                  · rw [ha0, zero_mul] at hdef_H
                    omega
                  · have hab1 : (a - 1) * b ≤ r * r := shen_ab_bound hapos hab_le
                    have hmul_sub : a * b = (a - 1) * b + b := by
                      have : a = (a - 1) + 1 := by omega
                      conv_lhs => rw [this]
                      ring
                    omega
                omega
              exact hM₀_min (U.card + outDeficit H R) hUH_lt
                ⟨U.card, hU_pos, H, g, hg, hH_SF, hH_Q, rfl, lt_trans hUH_lt hMlt⟩
      -- Claim 4: Half-ball overlap contradiction at `k₁ = g / 2`, `k₂ = (g - 1) / 2`
      set k₁ : ℕ := g / 2
      set k₂ : ℕ := (g - 1) / 2
      have hk_sum : k₁ + k₂ = g - 1 := by omega
      have hB1_all : ∀ u : Fin n, min (1 + k₁ * R) F ≤ (outBall G u k₁).card := by
        intro u
        rcases hgrowth u k₁ (by omega) with h | h
        · exact le_trans (min_le_left _ _) h
        · exact le_trans (min_le_right _ _) h
      have hB2_all : ∀ u : Fin n, min (1 + k₂ * R) F ≤ (outBall G u k₂).card := by
        intro u
        rcases hgrowth u k₂ (by omega) with h | h
        · exact le_trans (min_le_left _ _) h
        · exact le_trans (min_le_right _ _) h
      have hex_v0 : ∃ v₀ : Fin n, min (1 + k₂ * R) F ≤ (inBall G v₀ k₂).card := by
        by_contra hno
        push Not at hno
        have hlt_sum :
            ∑ v : Fin n, (inBall G v k₂).card < ∑ _v : Fin n, min (1 + k₂ * R) F := by
          refine Finset.sum_lt_sum (fun v _ => le_of_lt (hno v))
            ⟨⟨0, hn⟩, Finset.mem_univ _, hno ⟨0, hn⟩⟩
        have hge_sum :
            ∑ _u : Fin n, min (1 + k₂ * R) F ≤ ∑ u : Fin n, (outBall G u k₂).card :=
          Finset.sum_le_sum fun u _ => hB2_all u
        rw [card_outBall_inBall_duality G k₂] at hge_sum
        omega
      rcases hex_v0 with ⟨v₀, hv₀⟩
      have hover :
          min (1 + k₁ * R) F + min (1 + k₂ * R) F ≤ n + 1 := by
        have h1 := hB1_all v₀
        have h2 := card_outBall_add_card_inBall_le G hQ (a := k₁) (b := k₂) (by omega) v₀
        rw [Fintype.card_fin] at h2
        omega
      have hk_le : k₂ ≤ k₁ := by omega
      have hbranch1 : n + 1 < (1 + k₁ * R) + (1 + k₂ * R) := by
        have : (k₁ + k₂) * R = k₁ * R + k₂ * R := Nat.add_mul k₁ k₂ R
        rw [hk_sum] at this
        have : (g - 1) * R = R * (g - 1) := Nat.mul_comm _ _
        omega
      have hbranch2 : n + 1 < F + F := by
        by_cases h2R : 2 * R ≤ g
        · rw [ite_eq_left h2R] at hFdef; omega
        · rw [ite_eq_right h2R] at hFdef; omega
      have hbranch3 : n + 1 < F + (1 + k₂ * R) := by
        by_cases h2R : 2 * R ≤ g
        · rw [ite_eq_left h2R] at hFdef
          have h2F : n + R + 1 ≤ 2 * F := by omega
          have h2k2 : g - 2 ≤ 2 * k₂ := by omega
          have hmul : (g - 2) * R ≤ 2 * (k₂ * R) := by
            calc
              (g - 2) * R ≤ (2 * k₂) * R := Nat.mul_le_mul_right R h2k2
              _ = 2 * (k₂ * R) := by ring
          have hgr : (g - 1) * R = (g - 2) * R + R := by
            have : g - 1 = (g - 2) + 1 := by omega
            conv_lhs => rw [this]
            ring
          have hcomm : R * (g - 1) = (g - 1) * R := Nat.mul_comm _ _
          omega
        · rw [ite_eq_right h2R] at hFdef
          have hg_eq : g = 2 * R - 1 := by omega
          have hk2_eq : k₂ = R - 1 := by omega
          have h2F : n + 2 ≤ 2 * F := by omega
          have hmul : R * (g - 1) = 2 * (k₂ * R) := by
            have : g - 1 = 2 * (R - 1) := by omega
            rw [this, hk2_eq]; ring
          omega
      have hbranch4 : n + 1 < (1 + k₁ * R) + F := by
        have : k₂ * R ≤ k₁ * R := Nat.mul_le_mul_right R hk_le
        omega
      rcases min_cases (1 + k₁ * R) F with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases min_cases (1 + k₂ * R) F with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        omega

/-- **Shen (2000) High-Girth Out-Degree Deficit Theorem:**
For every finite nonempty loopless digraph `G` with `G.SinkFree`, every `r ≥ 1`, and every
`g ≥ 2 * r - 1` such that `QFree G (g - 1)`,
`r * (g - 1) + 1 ≤ |V| + outDeficit G r`. -/
theorem shen_high_girth_deficit_bound [Nonempty V] (G : Digraph V) {r g : ℕ}
    (hr : 1 ≤ r) (hg : 2 * r - 1 ≤ g) (hSF : G.SinkFree) (hQ : QFree G (g - 1)) :
    r * (g - 1) + 1 ≤ Fintype.card V + outDeficit G r := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have h := shen_fin_deficit_bound r hr (Fintype.card V) Fintype.card_pos (G.comap e) g hg
    ((sinkFree_comap_equiv G e).2 hSF) ((qFree_comap_equiv G e (g - 1)).2 hQ)
  rwa [outDeficit_comap_equiv G e r] at h

/-- **Exact High-Girth / Small-Degree Threshold Theorem (Shen 2000):**
Every nonempty finite loopless digraph with minimum out-degree `≥ r` (`r ≥ 1`) satisfies
`QFree G q → 2 * r - 2 ≤ q → r * q + 1 ≤ |V|`. -/
theorem high_girth_qFree_exact_bound [Nonempty V] (G : Digraph V) {r q : ℕ}
    (hr : 1 ≤ r) (hdeg : ∀ v : V, r ≤ outDeg G v) (hq : 2 * r - 2 ≤ q) (hQ : QFree G q) :
    r * q + 1 ≤ Fintype.card V := by
  have hSF : G.SinkFree := (sinkFree_iff_one_le_outDeg G).2 (fun v => le_trans hr (hdeg v))
  have h := shen_high_girth_deficit_bound G (r := r) (g := q + 1) hr (by omega) hSF (by simpa using hQ)
  rw [(outDeficit_eq_zero_iff G r).2 hdeg, add_zero] at h
  simpa using h

/-- **Exact High-Girth Max Bound:** Every nonempty finite loopless digraph with minimum out-degree
`≥ r` (`r ≥ 1`) contains a directed cycle of length at most `max ⌈|V| / r⌉ (2 * r - 2)`
(expressed integrally as `1 ≤ m ∧ (r * (m - 1) < |V| ∨ m ≤ 2 * r - 2)`). -/
theorem high_girth_max_bound [Nonempty V] (G : Digraph V) {r : ℕ}
    (hr : 1 ≤ r) (hdeg : ∀ v : V, r ≤ outDeg G v) :
    ∃ m : ℕ, 1 ≤ m ∧ (r * (m - 1) < Fintype.card V ∨ m ≤ 2 * r - 2) ∧ HasCycleOfLen G m := by
  have hSF : G.SinkFree := (sinkFree_iff_one_le_outDeg G).2 (fun v => le_trans hr (hdeg v))
  have hex : ∃ m : ℕ, 1 ≤ m ∧ HasCycleOfLen G m := by
    rcases exists_cycle_le_card_of_sinkFree G hSF with ⟨m, hm1, _, hcyc⟩
    exact ⟨m, hm1, hcyc⟩
  let m₀ := Nat.find hex
  have hm₀_spec := Nat.find_spec hex
  have hQ : QFree G (m₀ - 1) := by
    intro k hk1 hklt hcyc
    exact Nat.find_min hex (by omega) ⟨hk1, hcyc⟩
  refine ⟨m₀, hm₀_spec.1, ?_, hm₀_spec.2⟩
  by_cases hle : m₀ ≤ 2 * r - 2
  · exact Or.inr hle
  · left
    have h := high_girth_qFree_exact_bound G hr hdeg (by omega) hQ
    omega

/-- **Exact Quadratic Small-Degree Threshold Theorem (Shen 2000):**
If `r ≥ 1` and `2 * r ^ 2 - 3 * r + 1 ≤ |V|` with minimum out-degree `≥ r`, then `G` contains a
directed cycle of length `m` satisfying the exact bound `r * (m - 1) < |V|` (`m ≤ ⌈|V| / r⌉`). -/
theorem high_girth_quadratic_threshold [Nonempty V] (G : Digraph V) {r : ℕ}
    (hr : 1 ≤ r) (hdeg : ∀ v : V, r ≤ outDeg G v)
    (hn : 2 * r ^ 2 - 3 * r + 1 ≤ Fintype.card V) :
    ∃ m : ℕ, 1 ≤ m ∧ r * (m - 1) < Fintype.card V ∧ HasCycleOfLen G m := by
  rcases high_girth_max_bound G hr hdeg with ⟨m, hm1, hcase, hcyc⟩
  refine ⟨m, hm1, ?_, hcyc⟩
  rcases hcase with hlt | hle
  · exact hlt
  · have h1 : r * (m - 1) ≤ r * (2 * r - 3) := Nat.mul_le_mul_left r (by omega)
    have h2 : r * (2 * r - 3) < 2 * r ^ 2 - 3 * r + 1 := by
      rcases Nat.eq_or_lt_of_le hr with rfl | hr2
      · norm_num
      · have hsq : r * (2 * r - 3) + 3 * r = 2 * r ^ 2 := by
          have : 2 * r - 3 + 3 = 2 * r := by omega
          calc
            r * (2 * r - 3) + 3 * r = r * (2 * r - 3 + 3) := by ring
            _ = r * (2 * r) := by rw [this]
            _ = 2 * r ^ 2 := by ring
        omega
    omega

/-- **Exact Minimum Out-Degree `r = 2` Forbidden-Cycle Bound:**
Every nonempty finite loopless digraph with `∀ v, 2 ≤ outDeg G v` and `QFree G q` satisfies
`2 * q + 1 ≤ |V|` for ALL `q : ℕ`. -/
theorem exact_minOutDeg_two_qFree_bound [Nonempty V] (G : Digraph V)
    (hdeg : ∀ v : V, 2 ≤ outDeg G v) {q : ℕ} (hQ : QFree G q) :
    2 * q + 1 ≤ Fintype.card V := by
  rcases q with _ | _ | q'
  · have : 0 < Fintype.card V := Fintype.card_pos
    omega
  · -- `q = 1`: loopless + `outDeg ≥ 2` gives `|V| ≥ 3`
    let u : V := Classical.arbitrary V
    have hsub : G.outN {u} ⊆ Finset.univ.erase u := by
      intro y hy
      rcases G.mem_outN.1 hy with ⟨z, hz, hzy⟩
      rw [Finset.mem_singleton] at hz
      have huy : G.adj u y := hz ▸ hzy
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ y⟩
      intro hyu
      exact G.loopless u (hyu ▸ huy)
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hcard
    have hu := hdeg u
    unfold outDeg at hu
    omega
  · -- `q ≥ 2`: immediate specialization of `high_girth_qFree_exact_bound` at `r = 2` (`2 * 2 - 2 = 2`)
    exact high_girth_qFree_exact_bound G (r := 2) (by omega) hdeg (by omega) hQ

/-- **Exact Minimum Out-Degree `r = 2` Girth Theorem:**
Every nonempty finite loopless digraph with minimum out-degree `≥ 2` contains a directed cycle
of length `1 ≤ m` satisfying `2 * m ≤ |V| + 1` (equivalently `m ≤ ⌈|V| / 2⌉`). -/
theorem exact_minOutDeg_two_girth_bound [Nonempty V] (G : Digraph V)
    (hdeg : ∀ v : V, 2 ≤ outDeg G v) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 * m ≤ Fintype.card V + 1 ∧ HasCycleOfLen G m := by
  have hSF : G.SinkFree := (sinkFree_iff_one_le_outDeg G).2 (fun v => by have := hdeg v; omega)
  have hex : ∃ m : ℕ, 1 ≤ m ∧ HasCycleOfLen G m := by
    rcases exists_cycle_le_card_of_sinkFree G hSF with ⟨m, hm1, _, hcyc⟩
    exact ⟨m, hm1, hcyc⟩
  let m₀ := Nat.find hex
  have hm₀ := Nat.find_spec hex
  have hQ : QFree G (m₀ - 1) := by
    intro k hk1 hklt hcyc
    exact Nat.find_min hex (by omega) ⟨hk1, hcyc⟩
  have hcard := exact_minOutDeg_two_qFree_bound G hdeg hQ
  refine ⟨m₀, hm₀.1, by omega, hm₀.2⟩

/-- **Weighted `r = 2` Threshold Girth Corollary:**
If `w : V → ℝ` has `0 ≤ w v ≤ M` for all `v` (`0 < M`) and every vertex has weighted out-degree
strictly exceeding `M` (in particular if `wOutDeg G w v ≥ 2 * M`), then every vertex has at least
`2` out-neighbors, hence `G` contains a directed cycle of length `1 ≤ m` with `2 * m ≤ |V| + 1`. -/
theorem weighted_minOutDeg_two_threshold_girth_bound [Nonempty V] (G : Digraph V)
    {w : V → ℝ} {M : ℝ} (hM : 0 < M) (hw_le : ∀ v, w v ≤ M)
    (hdeg : ∀ v, M < wOutDeg G w v) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 * m ≤ Fintype.card V + 1 ∧ HasCycleOfLen G m := by
  apply exact_minOutDeg_two_girth_bound G
  intro v
  by_contra hlt
  push Not at hlt
  have hsum : wOutDeg G w v ≤ ((outDeg G v : ℕ) : ℝ) * M := by
    unfold wOutDeg wSet outDeg
    calc
      ∑ y ∈ G.outN {v}, w y ≤ ∑ _y ∈ G.outN {v}, M := Finset.sum_le_sum fun y _ => hw_le y
      _ = ((G.outN {v}).card : ℝ) * M := by simp
  have hcast : ((outDeg G v : ℕ) : ℝ) ≤ 1 := by
    exact_mod_cast (show outDeg G v ≤ 1 by omega)
  have hmul : ((outDeg G v : ℕ) : ℝ) * M ≤ 1 * M :=
    mul_le_mul_of_nonneg_right hcast (le_of_lt hM)
  linarith [hdeg v]

end SmallDegreeAndShen

/-! ## Section 4: Vertex-Transitive Exact Global Girth Theorem (Hamidoune 1981) -/

section VertexTransitive

/-- Isomorphism between two digraphs `G` and `H`. -/
structure DigraphIso {V W : Type*} (G : Digraph V) (H : Digraph W) where
  toEquiv : V ≃ W
  map_adj : ∀ u v : V, G.adj u v ↔ H.adj (toEquiv u) (toEquiv v)

/-- Inverse of a digraph isomorphism. -/
def DigraphIso.symm {V W : Type*} {G : Digraph V} {H : Digraph W} (φ : DigraphIso G H) :
    DigraphIso H G where
  toEquiv := φ.toEquiv.symm
  map_adj := fun u v => by
    have h := φ.map_adj (φ.toEquiv.symm u) (φ.toEquiv.symm v)
    simpa using h.symm

/-- Composition of digraph isomorphisms. -/
def DigraphIso.trans {U V W : Type*} {G : Digraph U} {H : Digraph V} {K : Digraph W}
    (φ : DigraphIso G H) (ψ : DigraphIso H K) : DigraphIso G K where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_adj := fun u v => (φ.map_adj u v).trans (ψ.map_adj (φ.toEquiv u) (φ.toEquiv v))

/-- Reversal of a digraph isomorphism. -/
def DigraphIso.op {V W : Type*} {G : Digraph V} {H : Digraph W} (φ : DigraphIso G H) :
    DigraphIso G.op H.op where
  toEquiv := φ.toEquiv
  map_adj := fun u v => φ.map_adj v u

/-- A digraph is vertex-transitive if its automorphism group acts transitively on vertices. -/
def IsVertexTransitive {V : Type*} (G : Digraph V) : Prop :=
  ∀ u v : V, ∃ φ : DigraphIso G G, φ.toEquiv u = v

lemma isVertexTransitive_op {V : Type*} {G : Digraph V} (hVT : IsVertexTransitive G) :
    IsVertexTransitive G.op := by
  intro u v
  rcases hVT u v with ⟨φ, hφ⟩
  exact ⟨φ.op, hφ⟩

lemma isVertexTransitive_comap {V W : Type*} {G : Digraph W} (e : V ≃ W)
    (hVT : IsVertexTransitive G) : IsVertexTransitive (G.comap e) := by
  intro u v
  rcases hVT (e u) (e v) with ⟨φ, hφ⟩
  refine ⟨{
    toEquiv := (e.trans φ.toEquiv).trans e.symm
    map_adj := fun x y => by
      simpa [Digraph.comap] using φ.map_adj (e x) (e y)
  }, ?_⟩
  simp [hφ]

lemma isOriented_op {V : Type*} {G : Digraph V} (hO : IsOriented G) : IsOriented G.op :=
  fun u v huv hvu => hO v u huv hvu

lemma isOriented_comap {V W : Type*} {G : Digraph W} (e : V ≃ W) (hO : IsOriented G) :
    IsOriented (G.comap e) :=
  fun u v huv hvu => hO (e u) (e v) huv hvu

lemma isOriented_induce {V : Type*} [Fintype V] {G : Digraph V} (S : Finset V)
    (hO : IsOriented G) : IsOriented (G.induce S) :=
  fun u v huv hvu => hO u.val v.val huv hvu

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma outDeg_map_iso {W : Type*} [Fintype W] {G : Digraph V} {H : Digraph W}
    (φ : DigraphIso G H) (u : V) :
    outDeg H (φ.toEquiv u) = outDeg G u := by
  unfold outDeg
  refine Finset.card_bij (fun y _ => φ.toEquiv.symm y) ?_ ?_ ?_
  · intro y hy
    rcases H.mem_outN.1 hy with ⟨z, hz, hzy⟩
    rw [Finset.mem_singleton] at hz
    have huy : H.adj (φ.toEquiv u) y := hz ▸ hzy
    refine G.mem_outN.2 ⟨u, Finset.mem_singleton_self u, ?_⟩
    exact (φ.map_adj u (φ.toEquiv.symm y)).2 (by simpa using huy)
  · intro y₁ _ y₂ _ h
    exact φ.toEquiv.symm.injective h
  · intro x hx
    rcases G.mem_outN.1 hx with ⟨z, hz, hzx⟩
    rw [Finset.mem_singleton] at hz
    have hux : G.adj u x := hz ▸ hzx
    refine ⟨φ.toEquiv x, ?_, φ.toEquiv.symm_apply_apply x⟩
    exact H.mem_outN.2 ⟨φ.toEquiv u, Finset.mem_singleton_self _, (φ.map_adj u x).1 hux⟩

omit [DecidableEq V] in
lemma inDeg_eq_outDeg_op (G : Digraph V) (u : V) : inDeg G u = outDeg G.op u := by
  unfold inDeg outDeg
  congr 1

omit [DecidableEq V] in
lemma vertexTransitive_outDeg_eq {G : Digraph V} (hVT : IsVertexTransitive G) (u v : V) :
    outDeg G u = outDeg G v := by
  rcases hVT u v with ⟨φ, hφ⟩
  rw [← hφ, outDeg_map_iso]

omit [DecidableEq V] in
lemma vertexTransitive_inDeg_eq_outDeg {G : Digraph V} (hVT : IsVertexTransitive G) (u : V) :
    inDeg G u = outDeg G u := by
  have hsum : ∑ x : V, (outDeg G x : ℝ) = ∑ y : V, (inDeg G y : ℝ) := by
    have h := weighted_outDeg_inDeg_duality G (fun _ => (1 : ℝ))
    simpa [wOutDeg, wInDeg, wSet, outDeg, inDeg] using h
  have hsumN : ∑ x : V, outDeg G x = ∑ y : V, inDeg G y := by exact_mod_cast hsum
  have hout : ∑ x : V, outDeg G x = Fintype.card V * outDeg G u := by
    have : ∀ x ∈ (Finset.univ : Finset V), outDeg G x = outDeg G u :=
      fun x _ => vertexTransitive_outDeg_eq hVT x u
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hin : ∑ y : V, inDeg G y = Fintype.card V * inDeg G u := by
    have hVTo : IsVertexTransitive G.op := isVertexTransitive_op hVT
    have : ∀ y ∈ (Finset.univ : Finset V), inDeg G y = inDeg G u := by
      intro y _
      rw [inDeg_eq_outDeg_op, inDeg_eq_outDeg_op]
      exact vertexTransitive_outDeg_eq hVTo y u
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.2 ⟨u⟩
  rw [hout, hin] at hsumN
  exact (Nat.mul_left_cancel hpos hsumN).symm

lemma closedOut_image_iso {G : Digraph V} (φ : DigraphIso G G) (X : Finset V) :
    closedOut G (X.image φ.toEquiv) = (closedOut G X).image φ.toEquiv := by
  ext y
  simp only [closedOut, Finset.mem_union, Finset.mem_image, Digraph.mem_outN]
  constructor
  · rintro (⟨x, hx, rfl⟩ | ⟨z, ⟨x, hx, rfl⟩, hzy⟩)
    · exact ⟨x, Or.inl hx, rfl⟩
    · refine ⟨φ.toEquiv.symm y, Or.inr ⟨x, hx, ?_⟩, φ.toEquiv.apply_symm_apply y⟩
      exact (φ.map_adj x (φ.toEquiv.symm y)).2 (by simpa using hzy)
  · rintro ⟨w, hw | ⟨x, hx, hxw⟩, rfl⟩
    · exact Or.inl ⟨w, hw, rfl⟩
    · exact Or.inr ⟨φ.toEquiv x, ⟨x, hx, rfl⟩, (φ.map_adj x w).1 hxw⟩

lemma outBoundary_image_iso {G : Digraph V} (φ : DigraphIso G G) (X : Finset V) :
    outBoundary G (X.image φ.toEquiv) = (outBoundary G X).image φ.toEquiv := by
  ext y
  simp only [outBoundary, Finset.mem_sdiff, Finset.mem_image, closedOut_image_iso]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hnot⟩
    exact ⟨w, ⟨hw, fun hwX => hnot ⟨w, hwX, rfl⟩⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hwX⟩, rfl⟩
    refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro ⟨x, hx, hEq⟩
    exact hwX (φ.toEquiv.injective hEq ▸ hx)

lemma expansion_image_iso {G : Digraph V} (φ : DigraphIso G G) (X : Finset V) :
    expansion G (X.image φ.toEquiv) = expansion G X := by
  unfold expansion
  rw [outBoundary_image_iso, Finset.card_image_of_injective _ φ.toEquiv.injective]

lemma card_closedOut_eq_add_expansion (G : Digraph V) (X : Finset V) :
    (closedOut G X).card = X.card + expansion G X := by
  have h := sum_closedOut_eq_add_weightedExpansion G (fun _ => 1) X
  simpa [weightedExpansion_ones] using h

/-- A positive fragment of `G` is a nonempty vertex set whose closed out-neighborhood is proper. -/
def IsPosFrag (G : Digraph V) (A : Finset V) : Prop :=
  A.Nonempty ∧ closedOut G A ≠ Finset.univ

lemma isPosFrag_image_iso {G : Digraph V} (φ : DigraphIso G G) {A : Finset V}
    (hA : IsPosFrag G A) : IsPosFrag G (A.image φ.toEquiv) := by
  refine ⟨hA.1.image _, ?_⟩
  rw [closedOut_image_iso]
  intro hEq
  apply hA.2
  ext x
  simp only [Finset.mem_univ, iff_true]
  have hx : φ.toEquiv x ∈ (closedOut G A).image φ.toEquiv := by rw [hEq]; exact Finset.mem_univ _
  rcases Finset.mem_image.1 hx with ⟨y, hy, hyx⟩
  exact φ.toEquiv.injective hyx ▸ hy

/-- Complement duality between positive fragments of `G` and positive fragments of `G.op`. -/
lemma compl_closedOut_op_frag (G : Digraph V) {A : Finset V} (hA : IsPosFrag G A) :
    let A' := Finset.univ \ closedOut G A
    IsPosFrag G.op A' ∧
      closedOut G.op A' ⊆ Finset.univ \ A ∧
      outBoundary G.op A' ⊆ outBoundary G A ∧
      expansion G.op A' ≤ expansion G A ∧
      A'.card + A.card + expansion G A = Fintype.card V := by
  intro A'
  have hAne : A'.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hA.2
    ext x
    simp only [Finset.mem_univ, iff_true]
    by_contra hx
    have hx' : x ∈ A' := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hx⟩
    rw [hemp] at hx'
    exact Finset.notMem_empty x hx'
  have hcl_sub : closedOut G.op A' ⊆ Finset.univ \ A := by
    intro y hy
    refine Finset.mem_sdiff.2 ⟨Finset.mem_univ y, ?_⟩
    intro hyA
    simp only [closedOut, Finset.mem_union, Digraph.mem_outN] at hy
    rcases hy with hy' | ⟨x, hx', hxy⟩
    · exact (Finset.mem_sdiff.1 hy').2 (Finset.mem_union_left _ hyA)
    · have hyx : G.adj y x := hxy
      exact (Finset.mem_sdiff.1 hx').2
        (Finset.mem_union_right _ (G.mem_outN.2 ⟨y, hyA, hyx⟩))
  have hfrag' : IsPosFrag G.op A' := by
    refine ⟨hAne, ?_⟩
    intro hEq
    rcases hA.1 with ⟨a, ha⟩
    have ha_mem : a ∈ closedOut G.op A' := by rw [hEq]; exact Finset.mem_univ a
    exact (Finset.mem_sdiff.1 (hcl_sub ha_mem)).2 ha
  have hbd_sub : outBoundary G.op A' ⊆ outBoundary G A := by
    intro y hy
    have hycl : y ∈ closedOut G.op A' := (Finset.mem_sdiff.1 hy).1
    have hynot : y ∉ A' := (Finset.mem_sdiff.1 hy).2
    have hyA : y ∉ A := (Finset.mem_sdiff.1 (hcl_sub hycl)).2
    have hyclG : y ∈ closedOut G A := by
      by_contra hnot
      exact hynot (Finset.mem_sdiff.2 ⟨Finset.mem_univ y, hnot⟩)
    exact Finset.mem_sdiff.2 ⟨hyclG, hyA⟩
  have hcard : A'.card + A.card + expansion G A = Fintype.card V := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (closedOut G A))
    change A'.card + (closedOut G A).card = Finset.univ.card at h1
    rw [Finset.card_univ, card_closedOut_eq_add_expansion G A] at h1
    omega
  exact ⟨hfrag', hcl_sub, hbd_sub, Finset.card_le_card hbd_sub, hcard⟩

/-- Atom Disjointness Lemma: in any digraph with minimum fragment expansion `κ`, any positive
`κ`-atom `A` satisfying `2 * |A| ≤ |V| - κ` is either disjoint from or equal to its translate
`A.image φ` under any automorphism `φ` (no global vertex-transitivity hypothesis required). -/
private lemma atom_disjoint_or_eq {G : Digraph V} {κ : ℕ}
    (hmin : ∀ B : Finset V, IsPosFrag G B → κ ≤ expansion G B)
    {A : Finset V} (hA_frag : IsPosFrag G A) (hA_exp : expansion G A = κ)
    (hA_min : ∀ B : Finset V, IsPosFrag G B → expansion G B = κ → A.card ≤ B.card)
    (hsmall : 2 * A.card ≤ Fintype.card V - κ) (φ : DigraphIso G G) :
    Disjoint A (A.image φ.toEquiv) ∨ A.image φ.toEquiv = A := by
  set A' := A.image φ.toEquiv with hA'def
  by_cases hdisj : Disjoint A A'
  · exact Or.inl hdisj
  · right
    rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨w, hwA, hwA'⟩
    have hinter_ne : (A ∩ A').Nonempty := ⟨w, Finset.mem_inter.2 ⟨hwA, hwA'⟩⟩
    have hA'_card : A'.card = A.card := Finset.card_image_of_injective A φ.toEquiv.injective
    have hA'_exp : expansion G A' = κ := by
      rw [hA'def, expansion_image_iso, hA_exp]
    have hunion_exp : κ ≤ expansion G (A ∪ A') := by
      by_cases hall : closedOut G (A ∪ A') = Finset.univ
      · have hcl : (A ∪ A').card + expansion G (A ∪ A') = Fintype.card V := by
          rw [← card_closedOut_eq_add_expansion, hall, Finset.card_univ]
        have hu := Finset.card_union_add_card_inter A A'
        have hi : 1 ≤ (A ∩ A').card := Finset.card_pos.2 hinter_ne
        omega
      · exact hmin (A ∪ A') ⟨hA_frag.1.mono Finset.subset_union_left, hall⟩
    have hsub := expansion_submodular G A A'
    have hinter_frag : IsPosFrag G (A ∩ A') := by
      refine ⟨hinter_ne, ?_⟩
      intro hall
      apply hA_frag.2
      apply Finset.eq_univ_of_forall
      intro x
      have hx : x ∈ closedOut G (A ∩ A') := by rw [hall]; exact Finset.mem_univ x
      have hmono : closedOut G (A ∩ A') ⊆ closedOut G A := by
        intro y hy
        simp only [closedOut, Finset.mem_union, Digraph.mem_outN] at hy ⊢
        rcases hy with hy1 | ⟨z, hz, hzy⟩
        · exact Or.inl (Finset.mem_inter.1 hy1).1
        · exact Or.inr ⟨z, (Finset.mem_inter.1 hz).1, hzy⟩
      exact hmono hx
    have hinter_ge : κ ≤ expansion G (A ∩ A') := hmin (A ∩ A') hinter_frag
    have hinter_eq : expansion G (A ∩ A') = κ := by omega
    have hcard_le : A.card ≤ (A ∩ A').card := hA_min (A ∩ A') hinter_frag hinter_eq
    have hsub1 : A ∩ A' ⊆ A := Finset.inter_subset_left
    have hsub2 : A ∩ A' ⊆ A' := Finset.inter_subset_right
    have heq1 : A ∩ A' = A := Finset.eq_of_subset_of_card_le hsub1 hcard_le
    have heq2 : A ∩ A' = A' := Finset.eq_of_subset_of_card_le hsub2 (by omega)
    exact heq2.symm.trans heq1

/-- Atom Structure & Divisibility Lemma: a positive `κ`-atom `A` (`1 ≤ κ`, `2 * |A| ≤ |V| - κ`)
in an oriented `d`-regular vertex-transitive digraph induces an oriented, vertex-transitive,
`dA`-regular digraph satisfying `|A| < |V|`, `2 * dA + 1 ≤ |A|`, and `|A| ≤ κ` (in fact
`|A| ∣ κ`). -/
private lemma atom_induce_structure {G : Digraph V} (hVT : IsVertexTransitive G)
    (hO : IsOriented G) {d κ : ℕ} (hdeg : ∀ v : V, outDeg G v = d)
    (hκ1 : 1 ≤ κ) (hmin : ∀ B : Finset V, IsPosFrag G B → κ ≤ expansion G B)
    {A : Finset V} (hA_frag : IsPosFrag G A) (hA_exp : expansion G A = κ)
    (hA_min : ∀ B : Finset V, IsPosFrag G B → expansion G B = κ → A.card ≤ B.card)
    (hsmall : 2 * A.card ≤ Fintype.card V - κ) :
    A.card < Fintype.card V ∧
      IsVertexTransitive (G.induce A) ∧
      IsOriented (G.induce A) ∧
      ∃ dA : ℕ, (∀ x : {v : V // v ∈ A}, outDeg (G.induce A) x = dA) ∧
        2 * dA + 1 ≤ A.card ∧ A.card ≤ κ ∧ dA ≤ d := by
  have hlt_card : A.card < Fintype.card V := by
    have h1 := card_closedOut_eq_add_expansion G A
    have h2 : (closedOut G A).card ≤ Fintype.card V := Finset.card_le_univ _
    omega
  have hVT_A : IsVertexTransitive (G.induce A) := by
    intro ⟨x, hx⟩ ⟨y, hy⟩
    rcases hVT x y with ⟨φ, hφ⟩
    have hEq : A.image φ.toEquiv = A := by
      rcases atom_disjoint_or_eq hmin hA_frag hA_exp hA_min hsmall φ with hdisj | hEq
      · exfalso
        exact (Finset.disjoint_left.1 hdisj hy) (Finset.mem_image.2 ⟨x, hx, hφ⟩)
      · exact hEq
    have hmem : ∀ z : V, z ∈ A → φ.toEquiv z ∈ A := by
      intro z hz
      rw [← hEq]
      exact Finset.mem_image.2 ⟨z, hz, rfl⟩
    have hmem_inv : ∀ z : V, z ∈ A → φ.toEquiv.symm z ∈ A := by
      intro z hz
      have hz' : z ∈ A.image φ.toEquiv := by rwa [hEq]
      rcases Finset.mem_image.1 hz' with ⟨w, hw, hwz⟩
      have : φ.toEquiv.symm z = w := by rw [← hwz]; simp
      exact this ▸ hw
    refine ⟨{
      toEquiv :=
        { toFun := fun z => ⟨φ.toEquiv z.val, hmem z.val z.property⟩
          invFun := fun z => ⟨φ.toEquiv.symm z.val, hmem_inv z.val z.property⟩
          left_inv := fun z => Subtype.ext (φ.toEquiv.symm_apply_apply z.val)
          right_inv := fun z => Subtype.ext (φ.toEquiv.apply_symm_apply z.val) }
      map_adj := fun z₁ z₂ => φ.map_adj z₁.val z₂.val
    }, Subtype.ext hφ⟩
  have hO_A : IsOriented (G.induce A) := isOriented_induce A hO
  rcases hA_frag.1 with ⟨u₀, hu₀⟩
  set dA := outDeg (G.induce A) ⟨u₀, hu₀⟩
  have hdeg_A : ∀ x : {v : V // v ∈ A}, outDeg (G.induce A) x = dA :=
    fun x => vertexTransitive_outDeg_eq hVT_A x ⟨u₀, hu₀⟩
  have h2dA : 2 * dA + 1 ≤ A.card := by
    let x₀ : {v : V // v ∈ A} := ⟨u₀, hu₀⟩
    have hdisj_io : Disjoint ((G.induce A).outN {x₀}) ((G.induce A).inN {x₀}) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases (G.induce A).mem_outN.1 hy1 with ⟨z₁, hz₁, hz₁y⟩
      rcases (G.induce A).mem_inN.1 hy2 with ⟨z₂, hz₂, hyz₂⟩
      rw [Finset.mem_singleton] at hz₁ hz₂
      exact hO_A x₀ y (hz₁ ▸ hz₁y) (hz₂ ▸ hyz₂)
    have hsub : (G.induce A).outN {x₀} ∪ (G.induce A).inN {x₀} ⊆ Finset.univ.erase x₀ := by
      intro y hy
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ y⟩
      rintro rfl
      rcases Finset.mem_union.1 hy with h1 | h2
      · rcases (G.induce A).mem_outN.1 h1 with ⟨z, hz, hzy⟩
        rw [Finset.mem_singleton] at hz
        exact (G.induce A).loopless x₀ (hz ▸ hzy)
      · rcases (G.induce A).mem_inN.1 h2 with ⟨z, hz, hyz⟩
        rw [Finset.mem_singleton] at hz
        exact (G.induce A).loopless x₀ (hz ▸ hyz)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj_io,
      Finset.card_erase_of_mem (Finset.mem_univ x₀), Finset.card_univ, Fintype.card_coe] at hle
    have hin_eq : ((G.induce A).inN {x₀}).card = dA :=
      vertexTransitive_inDeg_eq_outDeg hVT_A x₀
    have hposA : 1 ≤ A.card := Finset.card_pos.2 ⟨u₀, hu₀⟩
    change dA + ((G.induce A).inN {x₀}).card ≤ A.card - 1 at hle
    omega
  have hdA_le : dA ≤ d := by
    rw [← hdeg u₀]
    unfold dA outDeg
    refine Finset.card_le_card_of_injOn Subtype.val ?_ (fun _ _ _ _ h => Subtype.ext h)
    intro y hy
    rcases (G.induce A).mem_outN.1 hy with ⟨z, hz, hzy⟩
    rw [Finset.mem_singleton] at hz
    have hAdj : G.adj u₀ y.val := by
      have : (G.induce A).adj ⟨u₀, hu₀⟩ y := hz ▸ hzy
      exact this
    exact G.mem_outN.2 ⟨u₀, Finset.mem_singleton_self u₀, hAdj⟩
  -- Prove `A.card ≤ κ` via the imprimitivity block partition `ℬ`
  let φv : V → DigraphIso G G := fun v => Classical.choose (hVT u₀ v)
  have hφv : ∀ v : V, (φv v).toEquiv u₀ = v := fun v => Classical.choose_spec (hVT u₀ v)
  let block : V → Finset V := fun v => A.image (φv v).toEquiv
  have hmem_block : ∀ v : V, v ∈ block v := fun v =>
    Finset.mem_image.2 ⟨u₀, hu₀, hφv v⟩
  have hblock_disj_or_eq : ∀ v w : V, Disjoint (block v) (block w) ∨ block v = block w := by
    intro v w
    let ψ := (φv w).trans (φv v).symm
    rcases atom_disjoint_or_eq hmin hA_frag hA_exp hA_min hsmall ψ with hdisj | hEq
    · left
      rw [Finset.disjoint_left]
      intro x hxv hxw
      rcases Finset.mem_image.1 hxv with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.1 hxw with ⟨a₂, ha₂, hEqx⟩
      have ha₁_mem : a₁ ∈ A.image ψ.toEquiv := by
        refine Finset.mem_image.2 ⟨a₂, ha₂, ?_⟩
        change (φv v).toEquiv.symm ((φv w).toEquiv a₂) = a₁
        rw [hEqx]
        simp
      exact Finset.disjoint_left.1 hdisj ha₁ ha₁_mem
    · right
      have himg : (A.image ψ.toEquiv).image (φv v).toEquiv = A.image (φv w).toEquiv := by
        ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
          exact ⟨a, ha, by simp [ψ, DigraphIso.trans, DigraphIso.symm]⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨ψ.toEquiv a, ⟨a, ha, rfl⟩, by simp [ψ, DigraphIso.trans, DigraphIso.symm]⟩
      rw [hEq] at himg
      exact himg
  have hblock_image : ∀ (v : V) (ψ : DigraphIso G G),
      (block v).image ψ.toEquiv = block (ψ.toEquiv v) := by
    intro v ψ
    let χ := (φv v).trans ψ
    let η := χ.trans (φv (ψ.toEquiv v)).symm
    have hmem_u₀ : u₀ ∈ A.image η.toEquiv := by
      refine Finset.mem_image.2 ⟨u₀, hu₀, ?_⟩
      change (φv (ψ.toEquiv v)).toEquiv.symm (ψ.toEquiv ((φv v).toEquiv u₀)) = u₀
      rw [hφv v]
      have := hφv (ψ.toEquiv v)
      exact (φv (ψ.toEquiv v)).toEquiv.symm_apply_eq.2 this.symm
    have hEq : A.image η.toEquiv = A := by
      rcases atom_disjoint_or_eq hmin hA_frag hA_exp hA_min hsmall η with hdisj | hEq
      · exact absurd hmem_u₀ (Finset.disjoint_left.1 hdisj hu₀)
      · exact hEq
    ext x
    simp only [block, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      have h1 : η.toEquiv a ∈ A := by rw [← hEq]; exact Finset.mem_image.2 ⟨a, ha, rfl⟩
      refine ⟨η.toEquiv a, h1, ?_⟩
      change (φv (ψ.toEquiv v)).toEquiv ((φv (ψ.toEquiv v)).toEquiv.symm (ψ.toEquiv ((φv v).toEquiv a))) = _
      simp
    · rintro ⟨a, ha, rfl⟩
      have h1 : a ∈ A.image η.toEquiv := by rwa [hEq]
      rcases Finset.mem_image.1 h1 with ⟨b, hb, hba⟩
      refine ⟨(φv v).toEquiv b, ⟨b, hb, rfl⟩, ?_⟩
      rw [← hba]
      change ψ.toEquiv ((φv v).toEquiv b) =
        (φv (ψ.toEquiv v)).toEquiv ((φv (ψ.toEquiv v)).toEquiv.symm (ψ.toEquiv ((φv v).toEquiv b)))
      simp
  set ℬ : Finset (Finset V) := Finset.univ.image block
  have hℬ_card_eq : ∀ B ∈ ℬ, B.card = A.card := by
    intro B hB
    rcases Finset.mem_image.1 hB with ⟨v, _, rfl⟩
    exact Finset.card_image_of_injective A (φv v).toEquiv.injective
  have hℬ_exp_eq : ∀ B ∈ ℬ, expansion G B = κ := by
    intro B hB
    rcases Finset.mem_image.1 hB with ⟨v, _, rfl⟩
    rw [expansion_image_iso, hA_exp]
  have hℬ_part : Fintype.card V = ℬ.card * A.card := by
    have hunion : ℬ.biUnion id = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact ⟨block v, Finset.mem_image.2 ⟨v, Finset.mem_univ v, rfl⟩, hmem_block v⟩
    have hdisj : Set.PairwiseDisjoint (ℬ : Set (Finset V)) id := by
      intro B₁ hB₁ B₂ hB₂ hne
      rcases Finset.mem_image.1 hB₁ with ⟨v, _, rfl⟩
      rcases Finset.mem_image.1 hB₂ with ⟨w, _, rfl⟩
      exact (hblock_disj_or_eq v w).resolve_right hne
    have hc := Finset.card_biUnion hdisj
    rw [hunion, Finset.card_univ] at hc
    dsimp only [id] at hc
    rw [hc, Finset.sum_congr rfl (fun B hB => hℬ_card_eq B hB), Finset.sum_const, smul_eq_mul]
  have hcount : ℬ.card * κ =
      ∑ y : V, (ℬ.filter (fun B => y ∈ outBoundary G B)).card := by
    calc
      ℬ.card * κ = ∑ B ∈ ℬ, (outBoundary G B).card := by
        rw [← smul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_congr rfl fun B hB => (hℬ_exp_eq B hB).symm
      _ = ∑ B ∈ ℬ, ∑ y : V, if y ∈ outBoundary G B then 1 else 0 := by
        refine Finset.sum_congr rfl fun B _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
        congr 1
        ext y
        simp
      _ = ∑ y : V, ∑ B ∈ ℬ, if y ∈ outBoundary G B then 1 else 0 := Finset.sum_comm
      _ = ∑ y : V, (ℬ.filter (fun B => y ∈ outBoundary G B)).card := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_boole, Nat.cast_id]
  let c : ℕ := (ℬ.filter (fun B => u₀ ∈ outBoundary G B)).card
  have hc_const : ∀ y : V, (ℬ.filter (fun B => y ∈ outBoundary G B)).card = c := by
    intro y
    rcases hVT u₀ y with ⟨ψ, hψ⟩
    refine (Finset.card_bij (fun B _ => B.image ψ.toEquiv) ?_ ?_ ?_).symm
    · intro B hB
      rcases Finset.mem_filter.1 hB with ⟨hBℬ, huB⟩
      rcases Finset.mem_image.1 hBℬ with ⟨v, _, rfl⟩
      refine Finset.mem_filter.2 ⟨?_, ?_⟩
      · rw [hblock_image v ψ]
        exact Finset.mem_image.2 ⟨ψ.toEquiv v, Finset.mem_univ _, rfl⟩
      · rw [outBoundary_image_iso]
        exact Finset.mem_image.2 ⟨u₀, huB, hψ⟩
    · intro B₁ _ B₂ _ hEq
      ext x
      have hx : ψ.toEquiv x ∈ B₁.image ψ.toEquiv ↔ ψ.toEquiv x ∈ B₂.image ψ.toEquiv := by
        rw [hEq]
      simpa [Finset.mem_image, ψ.toEquiv.injective.eq_iff] using hx
    · intro B hB
      rcases Finset.mem_filter.1 hB with ⟨hBℬ, hyB⟩
      rcases Finset.mem_image.1 hBℬ with ⟨v, _, rfl⟩
      refine ⟨(block v).image ψ.symm.toEquiv, ?_, ?_⟩
      · refine Finset.mem_filter.2 ⟨?_, ?_⟩
        · rw [hblock_image v ψ.symm]
          exact Finset.mem_image.2 ⟨ψ.symm.toEquiv v, Finset.mem_univ _, rfl⟩
        · rw [outBoundary_image_iso]
          refine Finset.mem_image.2 ⟨y, hyB, ?_⟩
          change ψ.toEquiv.symm y = u₀
          exact ψ.toEquiv.symm_apply_eq.2 hψ.symm
      · ext x
        simp [DigraphIso.symm]
  have hdiv : ℬ.card * κ = ℬ.card * (A.card * c) := by
    calc
      ℬ.card * κ = ∑ y : V, (ℬ.filter (fun B => y ∈ outBoundary G B)).card := hcount
      _ = ∑ _y : V, c := Finset.sum_congr rfl fun y _ => hc_const y
      _ = Fintype.card V * c := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
      _ = (ℬ.card * A.card) * c := by rw [hℬ_part]
      _ = ℬ.card * (A.card * c) := by ring
  have hℬ_pos : 0 < ℬ.card := Finset.card_pos.2
    ⟨block u₀, Finset.mem_image.2 ⟨u₀, Finset.mem_univ u₀, rfl⟩⟩
  have hκ_eq : κ = A.card * c := Nat.mul_left_cancel hℬ_pos hdiv
  have hc_pos : 1 ≤ c := by
    by_contra hc0
    have hc_eq : c = 0 := by omega
    rw [hc_eq, mul_zero] at hκ_eq
    omega
  have hA_le_κ : A.card ≤ κ := by
    rw [hκ_eq]
    exact Nat.le_mul_of_pos_right A.card hc_pos
  exact ⟨hlt_card, hVT_A, hO_A, dA, hdeg_A, h2dA, hA_le_κ, hdA_le⟩

private lemma card_outN_sdiff_eq {G : Digraph V} {A : Finset V} {d dA : ℕ}
    (u : V) (hu : u ∈ A) (hG : outDeg G u = d) (hA : outDeg (G.induce A) ⟨u, hu⟩ = dA) :
    (G.outN {u} \ A).card = d - dA := by
  have hinter : (G.outN {u} ∩ A).card = dA := by
    rw [← hA]
    unfold outDeg
    refine (Finset.card_bij (fun y _ => y.val) ?_ ?_ ?_).symm
    · intro y hy
      rcases (G.induce A).mem_outN.1 hy with ⟨z, hz, hzy⟩
      rw [Finset.mem_singleton] at hz
      have hadj : G.adj u y.val := by
        have : (G.induce A).adj ⟨u, hu⟩ y := hz ▸ hzy
        exact this
      exact Finset.mem_inter.2 ⟨G.mem_outN.2 ⟨u, Finset.mem_singleton_self u, hadj⟩, y.property⟩
    · intro y₁ _ y₂ _ h
      exact Subtype.ext h
    · intro y hy
      rcases Finset.mem_inter.1 hy with ⟨hyN, hyA⟩
      rcases G.mem_outN.1 hyN with ⟨z, hz, hzy⟩
      rw [Finset.mem_singleton] at hz
      refine ⟨⟨y, hyA⟩, ?_, rfl⟩
      exact (G.induce A).mem_outN.2 ⟨⟨u, hu⟩, Finset.mem_singleton_self _, hz ▸ hzy⟩
  have hsplit := Finset.card_sdiff_add_card_inter (G.outN {u}) A
  unfold outDeg at hG
  omega

/-- **Hamidoune (1981) Vertex-Transitive Oriented Expansion Theorem (Fin core):**
In any finite oriented `d`-regular vertex-transitive digraph `G`, every set `X` containing
`closedOutPt G u` whose closed out-neighborhood is disjoint from `G.inN {u}` satisfies
`d ≤ expansion G X`. -/
private theorem vertexTransitive_oriented_expansion_fin :
    ∀ n : ℕ, ∀ (G : Digraph (Fin n)) (d : ℕ),
      IsVertexTransitive G → IsOriented G → (∀ v, outDeg G v = d) →
      ∀ (u : Fin n) (X : Finset (Fin n)),
        closedOutPt G u ⊆ X → Disjoint (closedOut G X) (G.inN {u}) →
        d ≤ expansion G X := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G d hVT hO hdeg u X huX hdisjX
    rcases Nat.eq_zero_or_pos d with rfl | hdpos
    · exact Nat.zero_le _
    have hin_card : (G.inN {u}).card = d := by
      have := vertexTransitive_inDeg_eq_outDeg hVT u
      unfold inDeg at this
      rw [this, hdeg u]
    have hX_frag : IsPosFrag G X := by
      refine ⟨⟨u, huX (Finset.mem_union_left _ (Finset.mem_singleton_self u))⟩, ?_⟩
      intro hall
      rcases Finset.card_pos.1 (show 0 < (G.inN {u}).card by omega) with ⟨w, hw⟩
      exact Finset.disjoint_left.1 hdisjX (by rw [hall]; exact Finset.mem_univ w) hw
    have hexK : ∃ k : ℕ, ∃ A : Finset (Fin n), IsPosFrag G A ∧ expansion G A = k :=
      ⟨expansion G X, X, hX_frag, rfl⟩
    let κ : ℕ := Nat.find hexK
    have hκ_min : ∀ A : Finset (Fin n), IsPosFrag G A → κ ≤ expansion G A :=
      fun A hA => Nat.find_min' hexK ⟨A, hA, rfl⟩
    -- Case 1: `κ = 0` (nonempty proper out-closed set exists)
    rcases Nat.eq_zero_or_pos κ with hκ0 | hκ1
    · have hexS : ∃ s : ℕ, ∃ S : Finset (Fin n), IsPosFrag G S ∧ expansion G S = 0 ∧ S.card = s := by
        rcases Nat.find_spec hexK with ⟨S, hS, hSe⟩
        exact ⟨S.card, S, hS, by omega, rfl⟩
      let s₀ := Nat.find hexS
      rcases Nat.find_spec hexS with ⟨S₁, hS₁_frag, hS₁_exp, hS₁_card⟩
      rcases hS₁_frag.1 with ⟨v₁, hv₁⟩
      rcases hVT v₁ u with ⟨φ₀, hφ₀⟩
      set S := S₁.image φ₀.toEquiv with hSdef
      have huS : u ∈ S := Finset.mem_image.2 ⟨v₁, hv₁, hφ₀⟩
      have hS_frag : IsPosFrag G S := isPosFrag_image_iso φ₀ hS₁_frag
      have hS_exp : expansion G S = 0 := by rw [hSdef, expansion_image_iso, hS₁_exp]
      have hS_card : S.card = s₀ := by
        rw [hSdef, Finset.card_image_of_injective _ φ₀.toEquiv.injective, hS₁_card]
      have hS_closed : G.IsOutClosed S := by
        intro x hx y hxy
        by_contra hynot
        have hybd : y ∈ outBoundary G S :=
          Finset.mem_sdiff.2 ⟨Finset.mem_union_right _ (G.mem_outN.2 ⟨x, hx, hxy⟩), hynot⟩
        have hpos : 0 < expansion G S := Finset.card_pos.2 ⟨y, hybd⟩
        omega
      have hS_lt : S.card < n := by
        have h1 := card_closedOut_eq_add_expansion G S
        have h2 : (closedOut G S).card < Fintype.card (Fin n) :=
          Finset.card_lt_card (Finset.ssubset_univ_iff.2 hS_frag.2)
        rw [Fintype.card_fin] at h2
        omega
      have hS_VT : IsVertexTransitive (G.induce S) := by
        intro ⟨x, hx⟩ ⟨y, hy⟩
        rcases hVT x y with ⟨φ, hφ⟩
        have hEq : S.image φ.toEquiv = S := by
          set S' := S.image φ.toEquiv
          have hinter_ne : (S ∩ S').Nonempty := ⟨y, Finset.mem_inter.2 ⟨hy, Finset.mem_image.2 ⟨x, hx, hφ⟩⟩⟩
          have hinter_exp : expansion G (S ∩ S') = 0 := by
            have hsub := expansion_submodular G S S'
            have hS'_exp : expansion G S' = 0 := by rw [expansion_image_iso, hS_exp]
            omega
          have hinter_frag : IsPosFrag G (S ∩ S') := by
            refine ⟨hinter_ne, ?_⟩
            intro hall
            apply hS_frag.2
            apply Finset.eq_univ_of_forall
            intro z
            have hz : z ∈ closedOut G (S ∩ S') := by rw [hall]; exact Finset.mem_univ z
            simp only [closedOut, Finset.mem_union, Digraph.mem_outN] at hz ⊢
            rcases hz with h1 | ⟨w, hw, hwz⟩
            · exact Or.inl (Finset.mem_inter.1 h1).1
            · exact Or.inr ⟨w, (Finset.mem_inter.1 hw).1, hwz⟩
          have hle : s₀ ≤ (S ∩ S').card := Nat.find_min' hexS ⟨S ∩ S', hinter_frag, hinter_exp, rfl⟩
          have hS'card : S'.card = S.card := Finset.card_image_of_injective _ φ.toEquiv.injective
          have h1 : S ∩ S' = S := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          have h2 : S ∩ S' = S' := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
          exact h2.symm.trans h1
        have hmem : ∀ z : Fin n, z ∈ S → φ.toEquiv z ∈ S := by
          intro z hz; rw [← hEq]; exact Finset.mem_image.2 ⟨z, hz, rfl⟩
        have hmem_inv : ∀ z : Fin n, z ∈ S → φ.toEquiv.symm z ∈ S := by
          intro z hz
          have hz' : z ∈ S.image φ.toEquiv := by rwa [hEq]
          rcases Finset.mem_image.1 hz' with ⟨w, hw, hwz⟩
          have : φ.toEquiv.symm z = w := by rw [← hwz]; simp
          exact this ▸ hw
        refine ⟨{
          toEquiv :=
            { toFun := fun z => ⟨φ.toEquiv z.val, hmem z.val z.property⟩
              invFun := fun z => ⟨φ.toEquiv.symm z.val, hmem_inv z.val z.property⟩
              left_inv := fun z => Subtype.ext (φ.toEquiv.symm_apply_apply z.val)
              right_inv := fun z => Subtype.ext (φ.toEquiv.apply_symm_apply z.val) }
          map_adj := fun z₁ z₂ => φ.map_adj z₁.val z₂.val
        }, Subtype.ext hφ⟩
      let eS : Fin S.card ≃ {v : Fin n // v ∈ S} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let H : Digraph (Fin S.card) := (G.induce S).comap eS
      let uS : Fin S.card := eS.symm ⟨u, huS⟩
      let XS : Finset (Fin S.card) := Finset.univ.filter (fun z => (eS z).val ∈ X)
      have hH_deg : ∀ z : Fin S.card, outDeg H z = d := by
        intro z
        rw [outDeg_comap_equiv, card_induce_outDeg_eq_of_isOutClosed G hS_closed, hdeg]
      have hH_cl : closedOutPt H uS ⊆ XS := by
        intro z hz
        refine Finset.mem_filter.2 ⟨Finset.mem_univ z, huX ?_⟩
        simp only [closedOutPt, closedOut, Finset.mem_union, Finset.mem_singleton,
          Digraph.mem_outN] at hz ⊢
        rcases hz with rfl | ⟨w, rfl, hwz⟩
        · left; simp [uS]
        · right
          refine ⟨u, rfl, ?_⟩
          have h1 : (G.induce S).adj ⟨u, huS⟩ (eS z) := by
            have : (G.induce S).adj (eS uS) (eS z) := hwz
            simpa [uS] using this
          exact h1
      have hH_disj : Disjoint (closedOut H XS) (H.inN {uS}) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases H.mem_inN.1 hz2 with ⟨w, hw, hzw⟩
        rw [Finset.mem_singleton] at hw
        have hzu : G.adj (eS z).val u := by
          have : (G.induce S).adj (eS z) ⟨u, huS⟩ := by
            have : H.adj z uS := hw ▸ hzw
            simpa [H, Digraph.comap, uS] using this
          exact this
        have hz_in : (eS z).val ∈ G.inN {u} := G.mem_inN.2 ⟨u, Finset.mem_singleton_self u, hzu⟩
        have hz_cl : (eS z).val ∈ closedOut G X := by
          simp only [closedOut, Finset.mem_union, Digraph.mem_outN] at hz1 ⊢
          rcases hz1 with h1 | ⟨y, hy, hyz⟩
          · exact Or.inl (Finset.mem_filter.1 h1).2
          · exact Or.inr ⟨(eS y).val, (Finset.mem_filter.1 hy).2, hyz⟩
        exact Finset.disjoint_left.1 hdisjX hz_cl hz_in
      have hih_S := ih S.card hS_lt H d (isVertexTransitive_comap eS hS_VT)
        (isOriented_comap eS (isOriented_induce S hO)) hH_deg uS XS hH_cl hH_disj
      have hexp_le : expansion H XS ≤ expansion G X := by
        unfold expansion
        refine Finset.card_le_card_of_injOn (fun z => (eS z).val) ?_
          (fun _ _ _ _ h => eS.injective (Subtype.ext h))
        intro z hz
        rcases Finset.mem_sdiff.1 hz with ⟨hzcl, hznot⟩
        refine Finset.mem_sdiff.2 ⟨?_, fun hmem => hznot (Finset.mem_filter.2 ⟨Finset.mem_univ z, hmem⟩)⟩
        simp only [closedOut, Finset.mem_union, Digraph.mem_outN] at hzcl ⊢
        rcases hzcl with h1 | ⟨y, hy, hyz⟩
        · exact Or.inl (Finset.mem_filter.1 h1).2
        · exact Or.inr ⟨(eS y).val, (Finset.mem_filter.1 hy).2, hyz⟩
      exact le_trans hih_S hexp_le
    -- Case 2: `d ≤ κ`
    by_cases hdk : d ≤ κ
    · exact le_trans hdk (hκ_min X hX_frag)
    -- Case 3: `1 ≤ κ < d`
    have hκlt : κ < d := lt_of_not_ge hdk
    -- Complement duality shows `κ` is also the minimum expansion of `G.op`-fragments
    have hκ_min_op : ∀ B : Finset (Fin n), IsPosFrag G.op B → κ ≤ expansion G.op B := by
      intro B hB
      rcases compl_closedOut_op_frag G.op hB with ⟨hB'_frag, _, _, hB'_exp, _⟩
      exact le_trans (hκ_min _ hB'_frag) hB'_exp
    have hexAp : ∃ s : ℕ, ∃ A : Finset (Fin n), IsPosFrag G A ∧ expansion G A = κ ∧ A.card = s := by
      rcases Nat.find_spec hexK with ⟨A, hA, hAe⟩
      exact ⟨A.card, A, hA, hAe, rfl⟩
    have hexAm : ∃ s : ℕ, ∃ B : Finset (Fin n), IsPosFrag G.op B ∧ expansion G.op B = κ ∧ B.card = s := by
      rcases Nat.find_spec hexK with ⟨A, hA, hAe⟩
      rcases compl_closedOut_op_frag G hA with ⟨hA'_frag, _, _, hA'_exp, _⟩
      have hge := hκ_min_op _ hA'_frag
      exact ⟨_, _, hA'_frag, by omega, rfl⟩
    let aP : ℕ := Nat.find hexAp
    let aM : ℕ := Nat.find hexAm
    have haPM : aP + aM ≤ n - κ := by
      rcases Nat.find_spec hexAp with ⟨A, hA, hAe, hAc⟩
      rcases compl_closedOut_op_frag G hA with ⟨hA'_frag, _, _, hA'_exp, hcard⟩
      have hA'_eq : expansion G.op (Finset.univ \ closedOut G A) = κ := by
        have := hκ_min_op _ hA'_frag; omega
      have haM_le : aM ≤ (Finset.univ \ closedOut G A).card :=
        Nat.find_min' hexAm ⟨_, hA'_frag, hA'_eq, rfl⟩
      rw [Fintype.card_fin] at hcard
      omega
    -- Subcase 3a: `aP ≤ aM` (`2 * aP ≤ n - κ`)
    by_cases hPM : aP ≤ aM
    · rcases Nat.find_spec hexAp with ⟨A₁, hA₁_frag, hA₁_exp, hA₁_card⟩
      rcases hA₁_frag.1 with ⟨v₁, hv₁⟩
      rcases hVT v₁ u with ⟨φ₀, hφ₀⟩
      set A := A₁.image φ₀.toEquiv with hAdef
      have huA : u ∈ A := Finset.mem_image.2 ⟨v₁, hv₁, hφ₀⟩
      have hA_frag : IsPosFrag G A := isPosFrag_image_iso φ₀ hA₁_frag
      have hA_exp : expansion G A = κ := by rw [hAdef, expansion_image_iso, hA₁_exp]
      have hA_card : A.card = aP := by
        rw [hAdef, Finset.card_image_of_injective _ φ₀.toEquiv.injective, hA₁_card]
      have hA_min : ∀ B : Finset (Fin n), IsPosFrag G B → expansion G B = κ → A.card ≤ B.card :=
        fun B hB hBe => hA_card ▸ Nat.find_min' hexAp ⟨B, hB, hBe, rfl⟩
      have hsmall : 2 * A.card ≤ Fintype.card (Fin n) - κ := by
        rw [Fintype.card_fin]; omega
      rcases atom_induce_structure hVT hO hdeg hκ1 hκ_min hA_frag hA_exp hA_min hsmall with
        ⟨hA_lt, hVT_A, hO_A, dA, hdeg_A, h2dA, hA_le_κ, hdA_le⟩
      rw [Fintype.card_fin] at hA_lt
      have hout_out : (G.outN {u} \ A).card = d - dA :=
        card_outN_sdiff_eq u huA (hdeg u) (hdeg_A ⟨u, huA⟩)
      have hin_out : (G.inN {u} \ A).card = d - dA := by
        have h1 : outDeg G.op u = d := by
          rw [← inDeg_eq_outDeg_op, vertexTransitive_inDeg_eq_outDeg hVT, hdeg u]
        have h2 : outDeg (G.op.induce A) ⟨u, huA⟩ = dA := by
          change outDeg (G.induce A).op ⟨u, huA⟩ = dA
          rw [← inDeg_eq_outDeg_op, vertexTransitive_inDeg_eq_outDeg hVT_A, hdeg_A ⟨u, huA⟩]
        have h3 := card_outN_sdiff_eq (G := G.op) u huA h1 h2
        have hset : G.op.outN {u} = G.inN {u} := by
          ext y; simp [Digraph.mem_outN, Digraph.mem_inN, Digraph.op]
        rwa [hset] at h3
      -- Show `closedOut G (X ∪ A) ≠ Finset.univ`
      have hunion_ne : closedOut G (X ∪ A) ≠ Finset.univ := by
        intro hall
        have hin_sub : G.inN {u} \ A ⊆ outBoundary G A := by
          intro y hy
          rcases Finset.mem_sdiff.1 hy with ⟨hyin, hynotA⟩
          have hycl : y ∈ closedOut G (X ∪ A) := by rw [hall]; exact Finset.mem_univ y
          have hycl_or : y ∈ closedOut G X ∨ y ∈ closedOut G A := by
            simp only [closedOut, Finset.mem_union, Digraph.mem_outN] at hycl ⊢
            rcases hycl with (h | h) | ⟨z, hz, hzy⟩
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
            · rcases hz with hzX | hzA
              · exact Or.inl (Or.inr ⟨z, hzX, hzy⟩)
              · exact Or.inr (Or.inr ⟨z, hzA, hzy⟩)
          have hyclA : y ∈ closedOut G A :=
            hycl_or.resolve_left (fun h => Finset.disjoint_left.1 hdisjX h hyin)
          exact Finset.mem_sdiff.2 ⟨hyclA, hynotA⟩
        have hout_sub : G.outN {u} \ A ⊆ outBoundary G A := by
          intro y hy
          rcases Finset.mem_sdiff.1 hy with ⟨hyout, hynotA⟩
          rcases G.mem_outN.1 hyout with ⟨z, hz, hzy⟩
          rw [Finset.mem_singleton] at hz
          exact Finset.mem_sdiff.2
            ⟨Finset.mem_union_right _ (G.mem_outN.2 ⟨u, huA, hz ▸ hzy⟩), hynotA⟩
        have hdisj_oi : Disjoint (G.outN {u} \ A) (G.inN {u} \ A) := by
          rw [Finset.disjoint_left]
          intro y h1 h2
          rcases G.mem_outN.1 (Finset.mem_sdiff.1 h1).1 with ⟨z₁, hz₁, hz₁y⟩
          rcases G.mem_inN.1 (Finset.mem_sdiff.1 h2).1 with ⟨z₂, hz₂, hyz₂⟩
          rw [Finset.mem_singleton] at hz₁ hz₂
          exact hO u y (hz₁ ▸ hz₁y) (hz₂ ▸ hyz₂)
        have hle := Finset.card_le_card (Finset.union_subset hout_sub hin_sub)
        rw [Finset.card_union_of_disjoint hdisj_oi, hout_out, hin_out] at hle
        change (d - dA) + (d - dA) ≤ expansion G A at hle
        omega
      have hunion_exp : κ ≤ expansion G (X ∪ A) :=
        hκ_min (X ∪ A) ⟨hX_frag.1.mono Finset.subset_union_left, hunion_ne⟩
      have hsub := expansion_submodular G X A
      have hinter_le : expansion G (X ∩ A) ≤ expansion G X := by omega
      -- Bound `expansion G (X ∩ A)` by IH inside `A` + `G.outN {u} \ A` outside `A`
      let eA : Fin A.card ≃ {v : Fin n // v ∈ A} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
      let H : Digraph (Fin A.card) := (G.induce A).comap eA
      let uA : Fin A.card := eA.symm ⟨u, huA⟩
      let XA : Finset (Fin A.card) := Finset.univ.filter (fun z => (eA z).val ∈ X)
      have hH_cl : closedOutPt H uA ⊆ XA := by
        intro z hz
        refine Finset.mem_filter.2 ⟨Finset.mem_univ z, huX ?_⟩
        simp only [closedOutPt, closedOut, Finset.mem_union, Finset.mem_singleton,
          Digraph.mem_outN] at hz ⊢
        rcases hz with rfl | ⟨w, rfl, hwz⟩
        · left; simp [uA]
        · right
          refine ⟨u, rfl, ?_⟩
          have h1 : (G.induce A).adj ⟨u, huA⟩ (eA z) := by
            have : (G.induce A).adj (eA uA) (eA z) := hwz
            simpa [uA] using this
          exact h1
      have hH_disj : Disjoint (closedOut H XA) (H.inN {uA}) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases H.mem_inN.1 hz2 with ⟨w, hw, hzw⟩
        rw [Finset.mem_singleton] at hw
        have hzu : G.adj (eA z).val u := by
          have : (G.induce A).adj (eA z) ⟨u, huA⟩ := by
            have : H.adj z uA := hw ▸ hzw
            simpa [H, Digraph.comap, uA] using this
          exact this
        have hz_in : (eA z).val ∈ G.inN {u} := G.mem_inN.2 ⟨u, Finset.mem_singleton_self u, hzu⟩
        have hz_cl : (eA z).val ∈ closedOut G X := by
          simp only [closedOut, Finset.mem_union, Digraph.mem_outN] at hz1 ⊢
          rcases hz1 with h1 | ⟨y, hy, hyz⟩
          · exact Or.inl (Finset.mem_filter.1 h1).2
          · exact Or.inr ⟨(eA y).val, (Finset.mem_filter.1 hy).2, hyz⟩
        exact Finset.disjoint_left.1 hdisjX hz_cl hz_in
      have hih_A : dA ≤ expansion H XA :=
        ih A.card hA_lt H dA (isVertexTransitive_comap eA hVT_A)
          (isOriented_comap eA hO_A) (fun z => by rw [outDeg_comap_equiv, hdeg_A]) uA XA hH_cl hH_disj
      have hbd_in : (outBoundary H XA).image (fun z => (eA z).val) ⊆ outBoundary G (X ∩ A) ∩ A := by
        intro y hy
        rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_sdiff.1 hz with ⟨hzcl, hznot⟩
        refine Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨?_, ?_⟩, (eA z).property⟩
        · simp only [closedOut, Finset.mem_union, Digraph.mem_outN] at hzcl ⊢
          rcases hzcl with h1 | ⟨w, hw, hwz⟩
          · exact Or.inl (Finset.mem_inter.2 ⟨(Finset.mem_filter.1 h1).2, (eA z).property⟩)
          · exact Or.inr ⟨(eA w).val,
              Finset.mem_inter.2 ⟨(Finset.mem_filter.1 hw).2, (eA w).property⟩, hwz⟩
        · intro hmem
          exact hznot (Finset.mem_filter.2 ⟨Finset.mem_univ z, (Finset.mem_inter.1 hmem).1⟩)
      have hbd_out : G.outN {u} \ A ⊆ outBoundary G (X ∩ A) \ A := by
        intro y hy
        rcases Finset.mem_sdiff.1 hy with ⟨hyout, hynotA⟩
        rcases G.mem_outN.1 hyout with ⟨z, hz, hzy⟩
        rw [Finset.mem_singleton] at hz
        have huXA : u ∈ X ∩ A :=
          Finset.mem_inter.2 ⟨huX (Finset.mem_union_left _ (Finset.mem_singleton_self u)), huA⟩
        refine Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨?_, ?_⟩, hynotA⟩
        · exact Finset.mem_union_right _ (G.mem_outN.2 ⟨u, huXA, hz ▸ hzy⟩)
        · intro hmem; exact hynotA (Finset.mem_inter.1 hmem).2
      have hsplit := Finset.card_sdiff_add_card_inter (outBoundary G (X ∩ A)) A
      have h1 : dA ≤ (outBoundary G (X ∩ A) ∩ A).card := by
        have hinj : Function.Injective (fun z : Fin A.card => (eA z).val) :=
          fun _ _ h => eA.injective (Subtype.ext h)
        have := Finset.card_le_card hbd_in
        rw [Finset.card_image_of_injective _ hinj] at this
        exact le_trans hih_A this
      have h2 : d - dA ≤ (outBoundary G (X ∩ A) \ A).card := by
        rw [← hout_out]; exact Finset.card_le_card hbd_out
      change (outBoundary G (X ∩ A)).card ≤ expansion G X at hinter_le
      omega
    -- Subcase 3b: `aM < aP` (`2 * aM ≤ n - κ`), dual argument using a negative `κ`-atom `B`
    · rcases Nat.find_spec hexAm with ⟨B₁, hB₁_frag, hB₁_exp, hB₁_card⟩
      rcases hB₁_frag.1 with ⟨v₁, hv₁⟩
      rcases hVT v₁ u with ⟨φ₀, hφ₀⟩
      set B := B₁.image φ₀.toEquiv with hBdef
      have huB : u ∈ B := Finset.mem_image.2 ⟨v₁, hv₁, hφ₀⟩
      have hB_frag : IsPosFrag G.op B := isPosFrag_image_iso φ₀.op hB₁_frag
      have hB_exp : expansion G.op B = κ := by
        rw [hBdef]
        exact (expansion_image_iso φ₀.op B₁).trans hB₁_exp
      have hB_card : B.card = aM := by
        rw [hBdef, Finset.card_image_of_injective _ φ₀.toEquiv.injective, hB₁_card]
      have hB_min : ∀ C : Finset (Fin n), IsPosFrag G.op C → expansion G.op C = κ → B.card ≤ C.card :=
        fun C hC hCe => hB_card ▸ Nat.find_min' hexAm ⟨C, hC, hCe, rfl⟩
      have hsmall : 2 * B.card ≤ Fintype.card (Fin n) - κ := by
        rw [Fintype.card_fin]; omega
      have hdeg_op : ∀ v : Fin n, outDeg G.op v = d := by
        intro v
        rw [← inDeg_eq_outDeg_op, vertexTransitive_inDeg_eq_outDeg hVT, hdeg v]
      rcases atom_induce_structure (isVertexTransitive_op hVT) (isOriented_op hO) hdeg_op
        hκ1 hκ_min_op hB_frag hB_exp hB_min hsmall with
        ⟨hB_lt, hVT_Bop, hO_Bop, dB, hdeg_Bop, h2dB, hB_le_κ, hdB_le⟩
      rw [Fintype.card_fin] at hB_lt
      have hVT_B : IsVertexTransitive (G.induce B) := isVertexTransitive_op hVT_Bop
      have hO_B : IsOriented (G.induce B) := isOriented_op hO_Bop
      have hdeg_B : ∀ x : {v : Fin n // v ∈ B}, outDeg (G.induce B) x = dB := by
        intro x
        have h1 : outDeg (G.induce B) x = inDeg (G.induce B) x :=
          (vertexTransitive_inDeg_eq_outDeg hVT_B x).symm
        rw [h1, inDeg_eq_outDeg_op]
        exact hdeg_Bop x
      have hout_out : (G.outN {u} \ B).card = d - dB :=
        card_outN_sdiff_eq u huB (hdeg u) (hdeg_B ⟨u, huB⟩)
      have hin_out : (G.inN {u} \ B).card = d - dB := by
        have h3 := card_outN_sdiff_eq (G := G.op) u huB (hdeg_op u) (hdeg_Bop ⟨u, huB⟩)
        have hset : G.op.outN {u} = G.inN {u} := by
          ext y; simp [Digraph.mem_outN, Digraph.mem_inN, Digraph.op]
        rwa [hset] at h3
      -- `1 ≤ dB` since `G.inN {u} \ B ⊆ outBoundary G.op B` has size `d - dB ≤ κ < d`
      have hdB_pos : 1 ≤ dB := by
        have hin_sub : G.inN {u} \ B ⊆ outBoundary G.op B := by
          intro y hy
          rcases Finset.mem_sdiff.1 hy with ⟨hyin, hynotB⟩
          rcases G.mem_inN.1 hyin with ⟨z, hz, hyz⟩
          rw [Finset.mem_singleton] at hz
          exact Finset.mem_sdiff.2
            ⟨Finset.mem_union_right _ (G.op.mem_outN.2 ⟨u, huB, hz ▸ hyz⟩), hynotB⟩
        have hle := Finset.card_le_card hin_sub
        rw [hin_out] at hle
        change d - dB ≤ expansion G.op B at hle
        omega
      -- Complement `Y := univ \ closedOut G X`
      set Y : Finset (Fin n) := Finset.univ \ closedOut G X with hYdef
      rcases compl_closedOut_op_frag G hX_frag with ⟨hY_frag, hY_cl_sub, _, hY_exp_le, _⟩
      change IsPosFrag G.op Y at hY_frag
      change closedOut G.op Y ⊆ Finset.univ \ X at hY_cl_sub
      change expansion G.op Y ≤ expansion G X at hY_exp_le
      have hin_sub_Y : G.inN {u} ⊆ Y := by
        intro y hy
        exact Finset.mem_sdiff.2 ⟨Finset.mem_univ y, fun hcl => Finset.disjoint_left.1 hdisjX hcl hy⟩
      -- Show `closedOut G.op (Y ∪ B) ≠ Finset.univ`
      have hunion_ne : closedOut G.op (Y ∪ B) ≠ Finset.univ := by
        intro hall
        have hout_sub : G.outN {u} \ B ⊆ outBoundary G.op B := by
          intro y hy
          rcases Finset.mem_sdiff.1 hy with ⟨hyout, hynotB⟩
          have hyX : y ∈ X := huX (Finset.mem_union_right _ hyout)
          have hycl : y ∈ closedOut G.op (Y ∪ B) := by rw [hall]; exact Finset.mem_univ y
          have hycl_or : y ∈ closedOut G.op Y ∨ y ∈ closedOut G.op B := by
            simp only [closedOut, Finset.mem_union, Digraph.mem_outN] at hycl ⊢
            rcases hycl with (h | h) | ⟨z, hz, hzy⟩
            · exact Or.inl (Or.inl h)
            · exact Or.inr (Or.inl h)
            · rcases hz with hzY | hzB
              · exact Or.inl (Or.inr ⟨z, hzY, hzy⟩)
              · exact Or.inr (Or.inr ⟨z, hzB, hzy⟩)
          have hyclB : y ∈ closedOut G.op B :=
            hycl_or.resolve_left (fun h => (Finset.mem_sdiff.1 (hY_cl_sub h)).2 hyX)
          exact Finset.mem_sdiff.2 ⟨hyclB, hynotB⟩
        have hin_sub : G.inN {u} \ B ⊆ outBoundary G.op B := by
          intro y hy
          rcases Finset.mem_sdiff.1 hy with ⟨hyin, hynotB⟩
          rcases G.mem_inN.1 hyin with ⟨z, hz, hyz⟩
          rw [Finset.mem_singleton] at hz
          exact Finset.mem_sdiff.2
            ⟨Finset.mem_union_right _ (G.op.mem_outN.2 ⟨u, huB, hz ▸ hyz⟩), hynotB⟩
        have hdisj_oi : Disjoint (G.outN {u} \ B) (G.inN {u} \ B) := by
          rw [Finset.disjoint_left]
          intro y h1 h2
          rcases G.mem_outN.1 (Finset.mem_sdiff.1 h1).1 with ⟨z₁, hz₁, hz₁y⟩
          rcases G.mem_inN.1 (Finset.mem_sdiff.1 h2).1 with ⟨z₂, hz₂, hyz₂⟩
          rw [Finset.mem_singleton] at hz₁ hz₂
          exact hO u y (hz₁ ▸ hz₁y) (hz₂ ▸ hyz₂)
        have hle := Finset.card_le_card (Finset.union_subset hout_sub hin_sub)
        rw [Finset.card_union_of_disjoint hdisj_oi, hout_out, hin_out] at hle
        change (d - dB) + (d - dB) ≤ expansion G.op B at hle
        omega
      have hunion_exp : κ ≤ expansion G.op (Y ∪ B) :=
        hκ_min_op (Y ∪ B) ⟨hY_frag.1.mono Finset.subset_union_left, hunion_ne⟩
      have hsub := expansion_submodular G.op Y B
      have hinter_le : expansion G.op (Y ∩ B) ≤ expansion G X := by omega
      -- Pick `v ∈ G.inN {u} ∩ B ⊆ Y ∩ B` (exists since `1 ≤ dB`)
      have hex_v : ∃ v : Fin n, v ∈ G.inN {u} ∧ v ∈ B := by
        have hpos_inB : 0 < ((G.induce B).inN {⟨u, huB⟩}).card := by
          have := vertexTransitive_inDeg_eq_outDeg hVT_B ⟨u, huB⟩
          unfold inDeg at this
          rw [this, hdeg_B ⟨u, huB⟩]
          omega
        rcases Finset.card_pos.1 hpos_inB with ⟨⟨v, hvB⟩, hvin⟩
        rcases (G.induce B).mem_inN.1 hvin with ⟨z, hz, hvz⟩
        rw [Finset.mem_singleton] at hz
        have hvu : G.adj v u := by
          have : (G.induce B).adj ⟨v, hvB⟩ ⟨u, huB⟩ := hz ▸ hvz
          exact this
        exact ⟨v, G.mem_inN.2 ⟨u, Finset.mem_singleton_self u, hvu⟩, hvB⟩
      rcases hex_v with ⟨v, hvin, hvB⟩
      have hvYB : v ∈ Y ∩ B := Finset.mem_inter.2 ⟨hin_sub_Y hvin, hvB⟩
      have hv_in_out : (G.inN {v} \ B).card = d - dB := by
        have h3 := card_outN_sdiff_eq (G := G.op) v hvB (hdeg_op v) (hdeg_Bop ⟨v, hvB⟩)
        have hset : G.op.outN {v} = G.inN {v} := by
          ext y; simp [Digraph.mem_outN, Digraph.mem_inN, Digraph.op]
        rwa [hset] at h3
      have hbd_out : G.inN {v} \ B ⊆ outBoundary G.op (Y ∩ B) \ B := by
        intro y hy
        rcases Finset.mem_sdiff.1 hy with ⟨hyin, hynotB⟩
        rcases G.mem_inN.1 hyin with ⟨z, hz, hyz⟩
        rw [Finset.mem_singleton] at hz
        refine Finset.mem_sdiff.2 ⟨Finset.mem_sdiff.2 ⟨?_, ?_⟩, hynotB⟩
        · exact Finset.mem_union_right _ (G.op.mem_outN.2 ⟨v, hvYB, hz ▸ hyz⟩)
        · intro hmem; exact hynotB (Finset.mem_inter.1 hmem).2
      -- Inside `B`: apply IH to `X_B := univ \ closedOut H.op Y_B` on `H = G.induce B`
      let eB : Fin B.card ≃ {v : Fin n // v ∈ B} :=
        (Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm
      let H : Digraph (Fin B.card) := (G.induce B).comap eB
      let uB : Fin B.card := eB.symm ⟨u, huB⟩
      let YB : Finset (Fin B.card) := Finset.univ.filter (fun z => (eB z).val ∈ Y)
      let XB : Finset (Fin B.card) := Finset.univ \ closedOut H.op YB
      have hYB_frag : IsPosFrag H.op YB := by
        refine ⟨⟨eB.symm ⟨v, hvB⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa using hin_sub_Y hvin⟩⟩, ?_⟩
        intro hall
        have hu_mem : uB ∈ closedOut H.op YB := by rw [hall]; exact Finset.mem_univ uB
        have hu_clG : u ∈ closedOut G.op Y := by
          simp only [closedOut, Finset.mem_union, Digraph.mem_outN] at hu_mem ⊢
          rcases hu_mem with h1 | ⟨w, hw, hwu⟩
          · exact Or.inl (by simpa [uB] using (Finset.mem_filter.1 h1).2)
          · refine Or.inr ⟨(eB w).val, (Finset.mem_filter.1 hw).2, ?_⟩
            have h1 : (G.induce B).adj ⟨u, huB⟩ (eB w) := by
              have : H.op.adj w uB := hwu
              simpa [H, Digraph.comap, Digraph.op, uB] using this
            exact h1
        have huX0 : u ∈ X := huX (Finset.mem_union_left _ (Finset.mem_singleton_self u))
        exact (Finset.mem_sdiff.1 (hY_cl_sub hu_clG)).2 huX0
      rcases compl_closedOut_op_frag H.op hYB_frag with ⟨_, _, _hXB_bd_sub, hXB_exp_le, _⟩
      have hH_cl : closedOutPt H uB ⊆ XB := by
        intro z hz
        refine Finset.mem_sdiff.2 ⟨Finset.mem_univ z, fun hzcl => ?_⟩
        have hzX : (eB z).val ∈ X := by
          apply huX
          simp only [closedOutPt, closedOut, Finset.mem_union, Finset.mem_singleton,
            Digraph.mem_outN] at hz ⊢
          rcases hz with rfl | ⟨w, rfl, hwz⟩
          · left; simp [uB]
          · right
            refine ⟨u, rfl, ?_⟩
            have h1 : (G.induce B).adj ⟨u, huB⟩ (eB z) := by
              have : (G.induce B).adj (eB uB) (eB z) := hwz
              simpa [uB] using this
            exact h1
        have hz_clG : (eB z).val ∈ closedOut G.op Y := by
          simp only [closedOut, Finset.mem_union, Digraph.mem_outN] at hzcl ⊢
          rcases hzcl with h1 | ⟨w, hw, hwz⟩
          · exact Or.inl (Finset.mem_filter.1 h1).2
          · exact Or.inr ⟨(eB w).val, (Finset.mem_filter.1 hw).2, hwz⟩
        exact (Finset.mem_sdiff.1 (hY_cl_sub hz_clG)).2 hzX
      have hH_disj : Disjoint (closedOut H XB) (H.inN {uB}) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases H.mem_inN.1 hz2 with ⟨w, hw, hzw⟩
        rw [Finset.mem_singleton] at hw
        have hzu : G.adj (eB z).val u := by
          have : (G.induce B).adj (eB z) ⟨u, huB⟩ := by
            have : H.adj z uB := hw ▸ hzw
            simpa [H, Digraph.comap, uB] using this
          exact this
        have hzY : z ∈ YB :=
          Finset.mem_filter.2 ⟨Finset.mem_univ z, hin_sub_Y (G.mem_inN.2 ⟨u, Finset.mem_singleton_self u, hzu⟩)⟩
        simp only [closedOut, Finset.mem_union, Digraph.mem_outN] at hz1
        rcases hz1 with h1 | ⟨x, hx, hxz⟩
        · exact (Finset.mem_sdiff.1 h1).2 (Finset.mem_union_left _ hzY)
        · exact (Finset.mem_sdiff.1 hx).2
            (Finset.mem_union_right _ (H.op.mem_outN.2 ⟨z, hzY, hxz⟩))
      have hih_B : dB ≤ expansion H XB :=
        ih B.card hB_lt H dB (isVertexTransitive_comap eB hVT_B)
          (isOriented_comap eB hO_B) (fun z => by rw [outDeg_comap_equiv, hdeg_B]) uB XB hH_cl hH_disj
      have hYB_bd_in : (outBoundary H.op YB).image (fun z => (eB z).val) ⊆
          outBoundary G.op (Y ∩ B) ∩ B := by
        intro y hy
        rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_sdiff.1 hz with ⟨hzcl, hznot⟩
        refine Finset.mem_inter.2 ⟨Finset.mem_sdiff.2 ⟨?_, ?_⟩, (eB z).property⟩
        · simp only [closedOut, Finset.mem_union, Digraph.mem_outN] at hzcl ⊢
          rcases hzcl with h1 | ⟨w, hw, hwz⟩
          · exact Or.inl (Finset.mem_inter.2 ⟨(Finset.mem_filter.1 h1).2, (eB z).property⟩)
          · exact Or.inr ⟨(eB w).val,
              Finset.mem_inter.2 ⟨(Finset.mem_filter.1 hw).2, (eB w).property⟩, hwz⟩
        · intro hmem
          exact hznot (Finset.mem_filter.2 ⟨Finset.mem_univ z, (Finset.mem_inter.1 hmem).1⟩)
      have hsplit := Finset.card_sdiff_add_card_inter (outBoundary G.op (Y ∩ B)) B
      have h1 : dB ≤ (outBoundary G.op (Y ∩ B) ∩ B).card := by
        have hinj : Function.Injective (fun z : Fin B.card => (eB z).val) :=
          fun _ _ h => eB.injective (Subtype.ext h)
        have hle := Finset.card_le_card hYB_bd_in
        rw [Finset.card_image_of_injective _ hinj] at hle
        exact le_trans (le_trans hih_B hXB_exp_le) hle
      have h2 : d - dB ≤ (outBoundary G.op (Y ∩ B) \ B).card := by
        rw [← hv_in_out]; exact Finset.card_le_card hbd_out
      change (outBoundary G.op (Y ∩ B)).card ≤ expansion G X at hinter_le
      omega

/-- **Hamidoune (1981) Vertex-Transitive Oriented Expansion Theorem:**
For every finite oriented vertex-transitive digraph `G`, every `u : V`, and every `X : Finset V`
with `closedOutPt G u ⊆ X` and `Disjoint (closedOut G X) (G.inN {u})`,
`outDeg G u ≤ expansion G X`. -/
theorem vertexTransitive_oriented_expansion {G : Digraph V} (hVT : IsVertexTransitive G)
    (hO : IsOriented G) (u : V) (X : Finset V)
    (huX : closedOutPt G u ⊆ X) (hdisj : Disjoint (closedOut G X) (G.inN {u})) :
    outDeg G u ≤ expansion G X := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let H : Digraph (Fin (Fintype.card V)) := G.comap e
  let u' : Fin (Fintype.card V) := e.symm u
  let X' : Finset (Fin (Fintype.card V)) := X.map e.symm.toEmbedding
  have hdeg : ∀ v : Fin (Fintype.card V), outDeg H v = outDeg G u := by
    intro v
    rw [outDeg_comap_equiv]
    exact vertexTransitive_outDeg_eq hVT (e v) u
  have hcl' : closedOutPt H u' ⊆ X' := by
    intro z hz
    refine Finset.mem_map.2 ⟨e z, huX ?_, e.symm_apply_apply z⟩
    simp only [closedOutPt, closedOut, Finset.mem_union, Finset.mem_singleton,
      Digraph.mem_outN] at hz ⊢
    rcases hz with rfl | ⟨w, rfl, hwz⟩
    · left; simp [u']
    · right; exact ⟨u, rfl, by simpa [H, Digraph.comap, u'] using hwz⟩
  have hdisj' : Disjoint (closedOut H X') (H.inN {u'}) := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases H.mem_inN.1 hz2 with ⟨w, hw, hzw⟩
    rw [Finset.mem_singleton] at hw
    subst hw
    have hzu : G.adj (e z) u := by simpa [H, Digraph.comap, u'] using hzw
    have hzin : e z ∈ G.inN {u} := G.mem_inN.2 ⟨u, Finset.mem_singleton_self u, hzu⟩
    have hzcl : e z ∈ closedOut G X := by
      simp only [closedOut, Finset.mem_union, Digraph.mem_outN] at hz1 ⊢
      rcases hz1 with h1 | ⟨y, hy, hyz⟩
      · rcases Finset.mem_map.1 h1 with ⟨x, hx, hxz⟩
        have : e z = x := by rw [← hxz]; simp
        exact Or.inl (this ▸ hx)
      · rcases Finset.mem_map.1 hy with ⟨x, hx, hxy⟩
        have hxe : e y = x := by rw [← hxy]; simp
        exact Or.inr ⟨x, hx, hxe ▸ hyz⟩
    exact Finset.disjoint_left.1 hdisj hzcl hzin
  have hih := vertexTransitive_oriented_expansion_fin (Fintype.card V) H (outDeg G u)
    (isVertexTransitive_comap e hVT) (isOriented_comap e hO) hdeg u' X' hcl' hdisj'
  have hexp_eq : expansion H X' ≤ expansion G X := by
    unfold expansion
    refine Finset.card_le_card_of_injOn e ?_ (fun _ _ _ _ h => e.injective h)
    intro z hz
    rcases Finset.mem_sdiff.1 hz with ⟨hzcl, hznot⟩
    refine Finset.mem_sdiff.2 ⟨?_, fun hmem => hznot (Finset.mem_map.2 ⟨e z, hmem, e.symm_apply_apply z⟩)⟩
    simp only [closedOut, Finset.mem_union, Digraph.mem_outN] at hzcl ⊢
    rcases hzcl with h1 | ⟨y, hy, hyz⟩
    · rcases Finset.mem_map.1 h1 with ⟨x, hx, hxz⟩
      have : e z = x := by rw [← hxz]; simp
      exact Or.inl (this ▸ hx)
    · rcases Finset.mem_map.1 hy with ⟨x, hx, hxy⟩
      have hxe : e y = x := by rw [← hxy]; simp
      exact Or.inr ⟨x, hx, hxe ▸ hyz⟩
  exact le_trans hih hexp_eq

/-- **Hamidoune (1981) Vertex-Transitive Exact Forbidden-Cycle Bound:**
Every nonempty finite vertex-transitive loopless digraph `G` with minimum out-degree `≥ r`
(`r ≥ 1`) and `QFree G q` satisfies the exact inequality `r * q + 1 ≤ |V|` (i.e., `r * q < |V|`)
for ALL `r ≥ 1` and ALL `q : ℕ`. -/
theorem hamidoune_vertex_transitive_qFree_bound [Nonempty V] {G : Digraph V}
    (hVT : IsVertexTransitive G) {r q : ℕ} (hr : 1 ≤ r)
    (hdeg : ∀ v : V, r ≤ outDeg G v) (hQ : QFree G q) :
    r * q + 1 ≤ Fintype.card V := by
  let u : V := Classical.arbitrary V
  set d := outDeg G u
  have hrd : r ≤ d := hdeg u
  rcases q with _ | _ | q'
  · have : 1 ≤ Fintype.card V := Fintype.card_pos
    omega
  · -- `q = 1`: loopless gives `d + 1 ≤ |V|`
    have hsub : G.outN {u} ⊆ Finset.univ.erase u := by
      intro y hy
      rcases G.mem_outN.1 hy with ⟨z, hz, hzy⟩
      rw [Finset.mem_singleton] at hz
      have huy : G.adj u y := hz ▸ hzy
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ y⟩
      intro hyu
      exact G.loopless u (hyu ▸ huy)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hle
    have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
    change d ≤ Fintype.card V - 1 at hle
    omega
  · -- `q = q' + 2 ≥ 2`: `IsOriented G`, and each layer `1 .. q - 1` grows by at least `d`
    set q₀ := q' + 2
    have hO : IsOriented G := isOriented_of_qFree (by omega) hQ
    have hball : ∀ k : ℕ, 1 ≤ k → k ≤ q₀ - 1 → 1 + k * d ≤ (outBall G u k).card := by
      intro k hk1 hkq
      induction k with
      | zero => omega
      | succ k ihk =>
        rcases Nat.eq_zero_or_pos k with rfl | hkpos
        · rw [card_outBall_succ, outBall_zero, Finset.card_singleton, outLayer_one]
          change 1 + 1 * d ≤ 1 + d
          omega
        · have hprev := ihk hkpos (by omega)
          have hcl_sub : closedOutPt G u ⊆ outBall G u k := by
            intro y hy
            have hy1 : y ∈ outBall G u 1 := by
              rw [outBall_one]
              simpa [closedOutPt, closedOut, Finset.mem_union, Digraph.mem_outN] using hy
            exact outBall_mono G u hkpos hy1
          have hdisj : Disjoint (closedOut G (outBall G u k)) (G.inN {u}) := by
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            have hy1' : y ∈ outBall G u (k + 1) := by
              rw [← closedOut_outBall_eq_succ]
              simpa [closedOut, Finset.mem_union, Digraph.mem_outN] using hy1
            rcases G.mem_inN.1 hy2 with ⟨z, hz, hzy⟩
            rw [Finset.mem_singleton] at hz
            have hyu : G.adj y u := hz ▸ hzy
            rw [mem_outBall] at hy1'
            exact no_back_arc_of_qFree G hQ (u := u) (x := y) (y := u) (by
              rw [dirDist_self, add_zero]
              have h1 : dirDist G u y + 1 ≤ ((k + 1 : ℕ) : ℕ∞) + 1 := add_le_add_left hy1' 1
              have h2 : ((k + 1 : ℕ) : ℕ∞) + 1 ≤ (q₀ : ℕ∞) := by
                exact_mod_cast (show k + 1 + 1 ≤ q₀ by omega)
              exact le_trans h1 h2) hyu
          have hexp : d ≤ expansion G (outBall G u k) :=
            vertexTransitive_oriented_expansion hVT hO u (outBall G u k) hcl_sub hdisj
          have hlayer : (outLayer G u (k + 1)).card = expansion G (outBall G u k) := by
            unfold expansion
            congr 1
            rw [← outBoundary_outBall_eq_outLayer]
            ext y
            simp [outBoundary, closedOut, Finset.mem_sdiff, Finset.mem_union, Digraph.mem_outN]
          rw [card_outBall_succ, hlayer]
          have hmul : (k + 1) * d = k * d + d := by ring
          omega
    have hq1 := hball (q₀ - 1) (by omega) le_rfl
    have hin_card : (inBall G u 1).card = 1 + d := by
      have h1 : (outBall G.op u 1).card = 1 + (outLayer G.op u 1).card := by
        rw [card_outBall_succ, outBall_zero, Finset.card_singleton]
      rw [inBall_eq_outBall_op, h1, ← inLayer_eq_outLayer_op, inLayer_one]
      have := vertexTransitive_inDeg_eq_outDeg hVT u
      unfold inDeg at this
      rw [this]
    have hover := card_outBall_add_card_inBall_le G hQ (a := q₀ - 1) (b := 1) (by omega) u
    have hmul : d * q₀ = (q₀ - 1) * d + d := by
      have : q₀ = (q₀ - 1) + 1 := by omega
      conv_lhs => rw [this]
      ring
    have hrq : r * q₀ ≤ d * q₀ := Nat.mul_le_mul_right q₀ hrd
    have _ := hr
    omega

/-- **Hamidoune (1981) Vertex-Transitive Exact Global Girth Theorem:**
Every nonempty finite vertex-transitive loopless digraph with minimum out-degree `≥ r` (`r ≥ 1`)
contains a directed cycle of length `1 ≤ m` satisfying `r * (m - 1) < |V|` (`m ≤ ⌈|V| / r⌉`). -/
theorem hamidoune_vertex_transitive_girth_bound [Nonempty V] {G : Digraph V}
    (hVT : IsVertexTransitive G) {r : ℕ} (hr : 1 ≤ r)
    (hdeg : ∀ v : V, r ≤ outDeg G v) :
    ∃ m : ℕ, 1 ≤ m ∧ r * (m - 1) < Fintype.card V ∧ HasCycleOfLen G m := by
  have hSF : G.SinkFree := (sinkFree_iff_one_le_outDeg G).2 (fun v => le_trans hr (hdeg v))
  have hex : ∃ m : ℕ, 1 ≤ m ∧ HasCycleOfLen G m := by
    rcases exists_cycle_le_card_of_sinkFree G hSF with ⟨m, hm1, _, hcyc⟩
    exact ⟨m, hm1, hcyc⟩
  let m₀ := Nat.find hex
  have hm₀ := Nat.find_spec hex
  have hQ : QFree G (m₀ - 1) := by
    intro k hk1 hklt hcyc
    exact Nat.find_min hex (by omega) ⟨hk1, hcyc⟩
  have hbound := hamidoune_vertex_transitive_qFree_bound hVT hr hdeg hQ
  refine ⟨m₀, hm₀.1, by omega, hm₀.2⟩

end VertexTransitive

/-! ## Section 5: Weighted Layer Contraction and Global Girth Bounds -/

section WeightedContraction

variable {V : Type*} [Fintype V]

omit [Fintype V] in
lemma wSet_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (S : Finset V) : 0 ≤ wSet w S :=
  Finset.sum_nonneg fun v _ => hw v

omit [Fintype V] in
lemma wSet_mono {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {S T : Finset V} (hST : S ⊆ T) :
    wSet w S ≤ wSet w T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun v _ _ => hw v

lemma wSet_le_totalWeight {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (S : Finset V) :
    wSet w S ≤ totalWeight w :=
  wSet_mono hw (Finset.subset_univ S)

omit [Fintype V] in
lemma wSet_union_le {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (S T : Finset V) :
    wSet w (S ∪ T) ≤ wSet w S + wSet w T := by
  unfold wSet
  have h := Finset.sum_union_inter (s₁ := S) (s₂ := T) (f := w)
  have hi : 0 ≤ ∑ v ∈ S ∩ T, w v := Finset.sum_nonneg fun v _ => hw v
  linarith

omit [Fintype V] in
lemma wSet_sdiff_add_wSet_inter [DecidableEq V] (w : V → ℝ) (S T : Finset V) :
    wSet w (S \ T) + wSet w (S ∩ T) = wSet w S := by
  unfold wSet
  rw [← Finset.sum_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]

lemma exists_pos_weight_with_wInDeg_ge (G : Digraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : 0 < totalWeight w) {r : ℝ}
    (hdeg : ∀ v, 0 < w v → r ≤ wOutDeg G w v) :
    ∃ u : V, 0 < w u ∧ r ≤ wInDeg G w u := by
  by_contra hno
  push Not at hno
  have hpos_ex : ∃ u₀ : V, 0 < w u₀ := by
    by_contra hall
    push Not at hall
    have h0 : totalWeight w ≤ 0 := Finset.sum_nonpos fun v _ => hall v
    linarith
  rcases hpos_ex with ⟨u₀, hu₀⟩
  have hlt : ∑ v : V, w v * wInDeg G w v < totalWeight w * r := by
    have hle : ∀ v ∈ (Finset.univ : Finset V), w v * wInDeg G w v ≤ w v * r := by
      intro v _
      rcases eq_or_lt_of_le (hw v) with hv0 | hvpos
      · rw [← hv0]; simp
      · exact mul_le_mul_of_nonneg_left (le_of_lt (hno v hvpos)) (hw v)
    have hst : w u₀ * wInDeg G w u₀ < w u₀ * r :=
      mul_lt_mul_of_pos_left (hno u₀ hu₀) hu₀
    have hsum := Finset.sum_lt_sum hle ⟨u₀, Finset.mem_univ u₀, hst⟩
    simpa [totalWeight, wSet, Finset.sum_mul] using hsum
  have hge : totalWeight w * r ≤ ∑ u : V, w u * wOutDeg G w u := by
    have hle : ∀ u ∈ (Finset.univ : Finset V), w u * r ≤ w u * wOutDeg G w u := by
      intro u _
      rcases eq_or_lt_of_le (hw u) with hu0 | hupos
      · rw [← hu0]; simp
      · exact mul_le_mul_of_nonneg_left (hdeg u hupos) (hw u)
    have hsum := Finset.sum_le_sum hle
    simpa [totalWeight, wSet, Finset.sum_mul] using hsum
  rw [weighted_outDeg_inDeg_duality G w] at hge
  linarith

/-- Helper: split a directed walk in a shortcut digraph at its first non-original arc. -/
private lemma walk_split_shortcut {W : Type*} (G : Digraph W) (P Q : W → Prop)
    (G' : Digraph W) (hG' : ∀ x y, G'.adj x y ↔ G.adj x y ∨ (P x ∧ Q y)) :
    ∀ {m : ℕ} {a b : W}, HasDirWalk G' a b m →
      HasDirWalk G a b m ∨
        ∃ (p s : ℕ) (x y : W), p + 1 + s = m ∧
          HasDirWalk G a x p ∧ P x ∧ Q y ∧ HasDirWalk G' y b s := by
  intro m
  induction m with
  | zero =>
    intro a b h
    exact Or.inl h
  | succ m ih =>
    intro a b h
    rcases h with ⟨z, haz, hzb⟩
    by_cases hold : G.adj a z
    · rcases ih hzb with hrest | ⟨p, s, x, y, hlen, w1, hPx, hQy, w2⟩
      · exact Or.inl ⟨z, hold, hrest⟩
      · exact Or.inr ⟨p + 1, s, x, y, by omega, ⟨z, hold, w1⟩, hPx, hQy, w2⟩
    · have hnew : P a ∧ Q z := ((hG' a z).1 haz).resolve_left hold
      exact Or.inr ⟨0, m, a, z, by omega, rfl, hnew.1, hnew.2, hzb⟩

/-- **Weighted `inBall` Contraction Lemma (General Radius `d`):**
Given a finite loopless `QFree G q` digraph with nonnegative weights `w`, weighted out-degree
`≥ r > 0` on positive-weight vertices, a vertex `u` with `0 < w u`, and radius `d` with
`d + 2 ≤ q`, deleting `A = inBall G u d` and shortcutting `N⁻(A) \ A` to `G.outN {u}` produces
a finite loopless digraph `G'` on `V' = {v : V // v ∉ A}` with:
- `QFree G' (q - (d + 1))`,
- weighted out-degree `≥ r` on all positive-weight vertices of `V'`,
- `0 < totalWeight w'` and `totalWeight w' + wSet w A = totalWeight w`. -/
theorem weighted_inBall_contraction_step (G : Digraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {r : ℝ} (hr : 0 < r)
    (hdeg : ∀ v, 0 < w v → r ≤ wOutDeg G w v)
    {q d : ℕ} (hQ : QFree G q) (hdq : d + 2 ≤ q) {u : V} (hu : 0 < w u) :
    ∃ (m : ℕ) (G' : Digraph (Fin m)) (w' : Fin m → ℝ),
      (∀ z : Fin m, 0 ≤ w' z) ∧
      QFree G' (q - (d + 1)) ∧
      (∀ x : Fin m, 0 < w' x → r ≤ wOutDeg G' w' x) ∧
      0 < totalWeight w' ∧
      totalWeight w' + wSet w (inBall G u d) = totalWeight w := by
  set A := inBall G u d
  let V' := {v : V // v ∉ A}
  let hitsA : V → Prop := fun x => ∃ a ∈ A, G.adj x a
  have hloopless : ∀ x : V', ¬ (G.adj x.val x.val ∨ (hitsA x.val ∧ G.adj u x.val)) := by
    intro x hx
    rcases hx with hself | ⟨⟨a, haA, hxa⟩, hux⟩
    · exact G.loopless x.val hself
    · rw [mem_inBall] at haA
      have hux1 : dirDist G u x.val ≤ 1 := by
        rw [(dirDist_eq_one_iff G u x.val).2 hux]
      exact no_back_arc_of_qFree G hQ (u := u) (x := x.val) (y := a) (by
        have h1 : dirDist G u x.val + 1 + dirDist G a u ≤ (1 : ℕ∞) + 1 + (d : ℕ∞) :=
          add_le_add (add_le_add_left hux1 1) haA
        have h2 : (1 : ℕ∞) + 1 + (d : ℕ∞) ≤ (q : ℕ∞) := by
          exact_mod_cast (show 1 + 1 + d ≤ q by omega)
        exact le_trans h1 h2) hxa
  let G' : Digraph V' :=
    { adj := fun x y => G.adj x.val y.val ∨ (hitsA x.val ∧ G.adj u y.val)
      loopless := hloopless }
  have hout_disj_A : ∀ y : V, G.adj u y → y ∉ A := by
    intro y huy hyA
    rw [mem_inBall] at hyA
    exact no_back_arc_of_qFree G hQ (u := u) (x := u) (y := y) (by
      rw [dirDist_self, zero_add]
      have h1 : (1 : ℕ∞) + dirDist G y u ≤ 1 + (d : ℕ∞) := add_le_add_right hyA 1
      have h2 : (1 : ℕ∞) + (d : ℕ∞) ≤ (q : ℕ∞) := by
        exact_mod_cast (show 1 + d ≤ q by omega)
      exact le_trans h1 h2) huy
  -- Weighted out-degree preservation on `V'`
  have hdeg' : ∀ x : V', 0 < w x.val → r ≤ wOutDeg G' (fun z => w z.val) x := by
    intro x hxpos
    by_cases hhit : hitsA x.val
    · have hle : wOutDeg G w u ≤ wOutDeg G' (fun z => w z.val) x := by
        unfold wOutDeg wSet
        have hinj :
            ∑ y ∈ G.outN {u}, w y =
              ∑ z ∈ (G.outN {u}).attach.image (fun y =>
                (⟨y.val, hout_disj_A y.val (by
                  rcases G.mem_outN.1 y.property with ⟨v, hv, hvy⟩
                  rw [Finset.mem_singleton] at hv
                  exact hv ▸ hvy)⟩ : V')), w z.val := by
          rw [Finset.sum_image]
          · simpa using (Finset.sum_attach (G.outN {u}) w).symm
          · intro a _ b _ hEq
            dsimp only at hEq
            exact Subtype.ext (Subtype.mk.inj hEq)
        rw [hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => hw z.val)
        intro z hz
        rcases Finset.mem_image.1 hz with ⟨⟨y, hyN⟩, _, rfl⟩
        rcases G.mem_outN.1 hyN with ⟨v, hv, hvy⟩
        rw [Finset.mem_singleton] at hv
        exact G'.mem_outN.2 ⟨x, Finset.mem_singleton_self x, Or.inr ⟨hhit, hv ▸ hvy⟩⟩
      exact le_trans (hdeg u hu) hle
    · have hle : wOutDeg G w x.val ≤ wOutDeg G' (fun z => w z.val) x := by
        unfold wOutDeg wSet
        have hnotA : ∀ y ∈ G.outN {x.val}, y ∉ A := by
          intro y hy hyA
          rcases G.mem_outN.1 hy with ⟨v, hv, hvy⟩
          rw [Finset.mem_singleton] at hv
          exact hhit ⟨y, hyA, hv ▸ hvy⟩
        have hinj :
            ∑ y ∈ G.outN {x.val}, w y =
              ∑ z ∈ (G.outN {x.val}).attach.image (fun y =>
                (⟨y.val, hnotA y.val y.property⟩ : V')), w z.val := by
          rw [Finset.sum_image]
          · simpa using (Finset.sum_attach (G.outN {x.val}) w).symm
          · intro a _ b _ hEq
            dsimp only at hEq
            exact Subtype.ext (Subtype.mk.inj hEq)
        rw [hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => hw z.val)
        intro z hz
        rcases Finset.mem_image.1 hz with ⟨⟨y, hyN⟩, _, rfl⟩
        rcases G.mem_outN.1 hyN with ⟨v, hv, hvy⟩
        rw [Finset.mem_singleton] at hv
        exact G'.mem_outN.2 ⟨x, Finset.mem_singleton_self x, Or.inl (hv ▸ hvy)⟩
      exact le_trans (hdeg x.val hxpos) hle
  -- Total weight split and positivity
  have hsum_split : totalWeight (fun z : V' => w z.val) + wSet w A = totalWeight w := by
    unfold totalWeight wSet
    have h1 :
        ∑ z : V', w z.val = ∑ v ∈ Finset.univ.filter (fun v => v ∉ A), w v := by
      have heq :
          (Finset.univ : Finset V').image Subtype.val = Finset.univ.filter (fun v => v ∉ A) := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
        constructor
        · rintro ⟨⟨x, hx⟩, rfl⟩; exact hx
        · intro hv; exact ⟨⟨v, hv⟩, rfl⟩
      rw [← heq, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
    have h2 : ∑ v ∈ Finset.univ.filter (fun v => v ∈ A), w v = ∑ v ∈ A, w v := by
      congr 1; ext v; simp
    rw [h1, ← h2, add_comm]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ (fun v => v ∈ A) w
  have hW'_pos : 0 < totalWeight (fun z : V' => w z.val) := by
    have hsub : G.outN {u} ⊆ Finset.univ.filter (fun v => v ∉ A) := by
      intro y hy
      rcases G.mem_outN.1 hy with ⟨v, hv, hvy⟩
      rw [Finset.mem_singleton] at hv
      exact Finset.mem_filter.2 ⟨Finset.mem_univ y, hout_disj_A y (hv ▸ hvy)⟩
    have hle : wOutDeg G w u ≤ totalWeight (fun z : V' => w z.val) := by
      have h1 :
          totalWeight (fun z : V' => w z.val) =
            ∑ v ∈ Finset.univ.filter (fun v => v ∉ A), w v := by
        unfold totalWeight wSet
        have heq :
            (Finset.univ : Finset V').image Subtype.val = Finset.univ.filter (fun v => v ∉ A) := by
          ext v
          simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
          constructor
          · rintro ⟨⟨x, hx⟩, rfl⟩; exact hx
          · intro hv; exact ⟨⟨v, hv⟩, rfl⟩
        rw [← heq, Finset.sum_image (fun _ _ _ _ h => Subtype.ext h)]
      rw [h1]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => hw v)
    linarith [hdeg u hu]
  -- `QFree G' (q - (d + 1))` via shortest closed walk splitting
  have hQ' : QFree G' (q - (d + 1)) := by
    by_contra hnot
    unfold QFree at hnot
    push Not at hnot
    rcases hnot with ⟨ℓ0, hℓ0_1, hℓ0_le, hcyc0⟩
    have hex : ∃ ℓ : ℕ, 1 ≤ ℓ ∧ HasCycleOfLen G' ℓ := ⟨ℓ0, hℓ0_1, hcyc0⟩
    let ℓ := Nat.find hex
    have hℓ_spec := Nat.find_spec hex
    have hℓ_le : ℓ ≤ q - (d + 1) := le_trans (Nat.find_min' hex ⟨hℓ0_1, hcyc0⟩) hℓ0_le
    rcases hℓ_spec.2 with ⟨c, hwc⟩
    let Gsub : Digraph V' :=
      { adj := fun x y => G.adj x.val y.val
        loopless := fun x => G.loopless x.val }
    have hG'_iff : ∀ x y : V', G'.adj x y ↔ Gsub.adj x y ∨ (hitsA x.val ∧ G.adj u y.val) :=
      fun _ _ => Iff.rfl
    rcases walk_split_shortcut Gsub (fun x => hitsA x.val) (fun y => G.adj u y.val) G' hG'_iff hwc
      with hold | ⟨p, s, x, y, hlen, w1, hhitx, huy, w2⟩
    · exact hQ ℓ hℓ_spec.1 (by omega)
        ⟨c.val, hasDirWalk_map Gsub Subtype.val (fun _ _ h => h) hold⟩
    · rcases walk_split_shortcut Gsub (fun x => hitsA x.val) (fun y => G.adj u y.val) G' hG'_iff w2
        with hrest | ⟨p', s', _x', y', hlen', _w2a, _hhitx', huy', w2b⟩
      · rcases hhitx with ⟨a, haA, hxa⟩
        rw [mem_inBall, dirDist_le_coe_iff] at haA
        rcases haA with ⟨k, hkd, hkau⟩
        have wyx : HasDirWalk G y.val x.val (s + p) :=
          hasDirWalk_trans G
            (hasDirWalk_map Gsub Subtype.val (fun _ _ h => h) hrest)
            (hasDirWalk_map Gsub Subtype.val (fun _ _ h => h) w1)
        have wloop : HasDirWalk G u u (1 + (s + p) + 1 + k) :=
          hasDirWalk_trans G
            (hasDirWalk_snoc G (hasDirWalk_trans G ((hasDirWalk_one_iff G u y.val).2 huy) wyx) hxa)
            hkau
        exact hQ (1 + (s + p) + 1 + k) (by omega) (by omega) ⟨u, wloop⟩
      · have hxy' : G'.adj x y' := Or.inr ⟨hhitx, huy'⟩
        have w1' : HasDirWalk G' c x p :=
          hasDirWalk_map Gsub id (fun _ _ h => Or.inl h) w1
        have wshort : HasDirWalk G' y' y' (s' + p + 1) :=
          hasDirWalk_snoc G' (hasDirWalk_trans G' w2b w1') hxy'
        exact Nat.find_min hex (by omega) ⟨by omega, y', wshort⟩
  -- Transport cleanly to `Fin m` via `Fintype.equivFin`
  let e : Fin (Fintype.card V') ≃ V' := (Fintype.equivFin V').symm
  let H : Digraph (Fin (Fintype.card V')) := G'.comap e
  let wH : Fin (Fintype.card V') → ℝ := fun z => w (e z).val
  have hWH : totalWeight wH = totalWeight (fun z : V' => w z.val) := by
    unfold totalWeight wSet
    exact e.sum_comp (fun z : V' => w z.val)
  have hdegH : ∀ z : Fin (Fintype.card V'), 0 < wH z → r ≤ wOutDeg H wH z := by
    intro z hz
    have hEq : wOutDeg H wH z = wOutDeg G' (fun x => w x.val) (e z) := by
      unfold wOutDeg wSet
      refine Finset.sum_bij (fun y _ => e y) ?_ ?_ ?_ ?_
      · intro y hy
        rcases H.mem_outN.1 hy with ⟨x, hx, hxy⟩
        rw [Finset.mem_singleton] at hx
        exact G'.mem_outN.2 ⟨e z, Finset.mem_singleton_self _, hx ▸ hxy⟩
      · intro y₁ _ y₂ _ h; exact e.injective h
      · intro y hy
        rcases G'.mem_outN.1 hy with ⟨x, hx, hxy⟩
        rw [Finset.mem_singleton] at hx
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        refine H.mem_outN.2 ⟨z, Finset.mem_singleton_self z, ?_⟩
        simpa [H, Digraph.comap] using (hx ▸ hxy)
      · intro y _; rfl
    rw [hEq]
    exact hdeg' (e z) hz
  exact ⟨Fintype.card V', H, wH, fun z => hw (e z).val, (qFree_comap_equiv G' e _).2 hQ',
    hdegH, hWH ▸ hW'_pos, hWH.symm ▸ hsum_split⟩

/-- Internal `Fin n` core for the Weighted Factor-2 Bound (`(q + 1) * r ≤ 2 * W`). -/
private theorem weighted_factor_two_fin :
    ∀ q : ℕ, ∀ (n : ℕ) (G : Digraph (Fin n)) (w : Fin n → ℝ) (r : ℝ),
      (∀ v, 0 ≤ w v) → 0 < totalWeight w → 0 < r →
      (∀ v, 0 < w v → r ≤ wOutDeg G w v) → QFree G q →
      ((q : ℝ) + 1) * r ≤ 2 * totalWeight w := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro n G w r hw hW hr hdeg hQ
    rcases q with _ | _ | _ | q'
    · -- `q = 0`: `r ≤ W ≤ 2 * W`
      have hpos_ex : ∃ u : Fin n, 0 < w u := by
        by_contra hall; push Not at hall
        have : totalWeight w ≤ 0 := by
          unfold totalWeight wSet; exact Finset.sum_nonpos fun v _ => hall v
        linarith
      rcases hpos_ex with ⟨u, hu⟩
      have h1 : r ≤ totalWeight w := le_trans (hdeg u hu) (wSet_le_totalWeight hw _)
      simp only [Nat.cast_zero, zero_add, one_mul]
      linarith
    · -- `q = 1`: `2 * r ≤ 2 * W`
      have hpos_ex : ∃ u : Fin n, 0 < w u := by
        by_contra hall; push Not at hall
        have : totalWeight w ≤ 0 := by
          unfold totalWeight wSet; exact Finset.sum_nonpos fun v _ => hall v
        linarith
      rcases hpos_ex with ⟨u, hu⟩
      have h1 : r ≤ totalWeight w := le_trans (hdeg u hu) (wSet_le_totalWeight hw _)
      push_cast
      linarith
    · -- `q = 2` (oriented): `2 * r ≤ W`, hence `3 * r ≤ 2 * W`
      have h2r : 2 * r ≤ totalWeight w := by
        have hO : IsOriented G := (qFree_two_iff_isOriented G).1 hQ
        have hsum_le :
            ∑ u : Fin n, w u * (wOutDeg G w u + wInDeg G w u) ≤ totalWeight w * totalWeight w := by
          calc
            ∑ u : Fin n, w u * (wOutDeg G w u + wInDeg G w u)
                ≤ ∑ u : Fin n, w u * totalWeight w := by
                  refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ (hw u)
                  have hdisj : Disjoint (G.outN {u}) (G.inN {u}) := by
                    rw [Finset.disjoint_left]
                    intro y hy1 hy2
                    rcases G.mem_outN.1 hy1 with ⟨z₁, hz₁, hz₁y⟩
                    rcases G.mem_inN.1 hy2 with ⟨z₂, hz₂, hyz₂⟩
                    rw [Finset.mem_singleton] at hz₁ hz₂
                    exact hO u y (hz₁ ▸ hz₁y) (hz₂ ▸ hyz₂)
                  unfold wOutDeg wInDeg wSet totalWeight
                  rw [← Finset.sum_union hdisj]
                  exact Finset.sum_le_univ_sum_of_nonneg hw
            _ = totalWeight w * totalWeight w := by rw [← Finset.sum_mul]; rfl
        have hsum_ge :
            2 * totalWeight w * r ≤ ∑ u : Fin n, w u * (wOutDeg G w u + wInDeg G w u) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← weighted_outDeg_inDeg_duality G w]
          have h1 : totalWeight w * r ≤ ∑ u : Fin n, w u * wOutDeg G w u := by
            have hle : ∀ u ∈ (Finset.univ : Finset (Fin n)), w u * r ≤ w u * wOutDeg G w u := by
              intro u _
              rcases eq_or_lt_of_le (hw u) with hu0 | hupos
              · rw [← hu0]; simp
              · exact mul_le_mul_of_nonneg_left (hdeg u hupos) (hw u)
            simpa [totalWeight, wSet, Finset.sum_mul] using Finset.sum_le_sum hle
          linarith
        nlinarith
      norm_num
      linarith
    · -- `q = q' + 3 ≥ 3`: contract `inBall G u 1` at `u` with `wInDeg G w u ≥ r`
      rcases exists_pos_weight_with_wInDeg_ge G hw hW hdeg with ⟨u, hu, hu_in⟩
      rcases weighted_inBall_contraction_step G hw hr hdeg hQ (d := 1) (by omega) hu with
        ⟨m, H, wH, hwH, hQH, hdegH, hWH, hsum⟩
      have hih := ih (q' + 1) (by omega) m H wH r hwH hWH hr hdegH (by simpa using hQH)
      have hwA : r ≤ wSet w (inBall G u 1) := by
        have hsub : G.inN {u} ⊆ inBall G u 1 := by
          rw [← inLayer_one, inLayer_eq_outLayer_op, inBall_eq_outBall_op]
          exact outLayer_subset_outBall G.op u (k := 1) (m := 1) le_rfl
        exact le_trans hu_in (wSet_mono hw hsub)
      push_cast at hih ⊢
      linarith

/-- **Weighted Chvátal–Szemerédi Factor-2 Forbidden-Cycle Bound:**
For ANY finite loopless digraph `G`, ANY nonnegative vertex weights `w : V → ℝ` with positive
total weight `W > 0`, and ANY `r > 0` such that `∀ v, 0 < w v → r ≤ wOutDeg G w v`:
`QFree G q → ((q : ℝ) + 1) * r ≤ 2 * W`. -/
theorem weighted_factor_two_qFree_bound (G : Digraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : 0 < totalWeight w) {r : ℝ} (hr : 0 < r)
    (hdeg : ∀ v, 0 < w v → r ≤ wOutDeg G w v) {q : ℕ} (hQ : QFree G q) :
    ((q : ℝ) + 1) * r ≤ 2 * totalWeight w := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let H := G.comap e
  let wH : Fin (Fintype.card V) → ℝ := fun z => w (e z)
  have hWH : totalWeight wH = totalWeight w := by
    unfold totalWeight wSet; exact e.sum_comp w
  have hdegH : ∀ z, 0 < wH z → r ≤ wOutDeg H wH z := by
    intro z hz
    have hEq : wOutDeg H wH z = wOutDeg G w (e z) := by
      unfold wOutDeg wSet
      refine Finset.sum_bij (fun y _ => e y) ?_ ?_ ?_ ?_
      · intro y hy
        rcases H.mem_outN.1 hy with ⟨x, hx, hxy⟩
        rw [Finset.mem_singleton] at hx
        exact G.mem_outN.2 ⟨e z, Finset.mem_singleton_self _, hx ▸ hxy⟩
      · intro y₁ _ y₂ _ h; exact e.injective h
      · intro y hy
        rcases G.mem_outN.1 hy with ⟨x, hx, hxy⟩
        rw [Finset.mem_singleton] at hx
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        refine H.mem_outN.2 ⟨z, Finset.mem_singleton_self z, ?_⟩
        simpa [H, Digraph.comap] using (hx ▸ hxy)
      · intro y _; rfl
    rw [hEq]; exact hdeg (e z) hz
  have h := weighted_factor_two_fin q (Fintype.card V) H wH r (fun z => hw (e z))
    (hWH ▸ hW) hr hdegH ((qFree_comap_equiv G e q).2 hQ)
  rwa [hWH] at h

/-- **Weighted Chvátal–Szemerédi Factor-2 Global Girth Theorem:**
Every finite loopless digraph with nonnegative vertex weights `w` (`W = totalWeight w > 0`) and
`∀ v, 0 < w v → r ≤ wOutDeg G w v` (`r > 0`) contains a directed cycle of length `1 ≤ m`
satisfying `(m : ℝ) ≤ 2 * W / r`. -/
theorem weighted_factor_two_girth_bound (G : Digraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : 0 < totalWeight w) {r : ℝ} (hr : 0 < r)
    (hdeg : ∀ v, 0 < w v → r ≤ wOutDeg G w v) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ 2 * totalWeight w / r ∧ HasCycleOfLen G m := by
  have hex : ∃ m : ℕ, 1 ≤ m ∧ HasCycleOfLen G m := by
    rcases weighted_exists_cycle_of_pos_wOutDeg G hW
      (fun v hv => lt_of_lt_of_le hr (hdeg v hv)) with ⟨m, hm1, _, _, hcyc⟩
    exact ⟨m, hm1, hcyc⟩
  let m₀ := Nat.find hex
  have hm₀ := Nat.find_spec hex
  have hQ : QFree G (m₀ - 1) := by
    intro k hk1 hklt hcyc
    exact Nat.find_min hex (by omega) ⟨hk1, hcyc⟩
  have hbound := weighted_factor_two_qFree_bound G hw hW hr hdeg hQ
  have hcast : ((m₀ - 1 : ℕ) : ℝ) + 1 = (m₀ : ℝ) := by
    have : m₀ - 1 + 1 = m₀ := Nat.sub_add_cancel hm₀.1
    exact_mod_cast this
  rw [hcast] at hbound
  refine ⟨m₀, hm₀.1, (le_div_iff₀ hr).2 hbound, hm₀.2⟩

/-- **Weighted Layer Growth Floor:** In any `QFree G q` digraph with nonnegative weights `w`
and `∀ v, 0 < w v → r ≤ wOutDeg G w v`, every vertex `u` with `0 < w u` and every `i` with
`1 ≤ i` and `i + 1 ≤ q` satisfies
`r - 2 * w(outBall G u i \ {u}) / (q + 1) ≤ w(outLayer G u (i + 1))`. -/
theorem weighted_outLayer_growth_floor (G : Digraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {r : ℝ} (hr : 0 < r)
    (hdeg : ∀ v, 0 < w v → r ≤ wOutDeg G w v)
    {q i : ℕ} (hQ : QFree G q) (hi1 : 1 ≤ i) (hiq : i + 1 ≤ q) {u : V} (hu : 0 < w u) :
    r - 2 * wSet w (outBall G u i \ {u}) / ((q : ℝ) + 1) ≤
      wSet w (outLayer G u (i + 1)) := by
  set a := wSet w (outLayer G u (i + 1))
  set b := wSet w (outBall G u i \ {u})
  have hqpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  by_cases har : r ≤ a
  · have hb0 : 0 ≤ b := wSet_nonneg hw _
    have hdiv : 0 ≤ 2 * b / ((q : ℝ) + 1) := by positivity
    linarith
  · push Not at har
    set r' := r - a
    have hr' : 0 < r' := by linarith
    set U : Finset V := outBall G u i \ {u}
    have hQ_U : QFree (G.induce U) q :=
      qFree_of_hom (G.induce U) Subtype.val (fun _ _ h => h) hQ
    have hW_U : totalWeight (fun z : {v : V // v ∈ U} => w z.val) = b := by
      unfold totalWeight wSet
      exact Finset.sum_coe_sort U w
    have hW_U_pos : 0 < totalWeight (fun z : {v : V // v ∈ U} => w z.val) := by
      rw [hW_U]
      have hsub : G.outN {u} ⊆ U := by
        intro y hy
        have hy1 : y ∈ outLayer G u 1 := by rwa [outLayer_one]
        have hyB : y ∈ outBall G u i := outLayer_subset_outBall G u hi1 hy1
        refine Finset.mem_sdiff.2 ⟨hyB, ?_⟩
        rw [Finset.mem_singleton]
        rintro rfl
        rcases G.mem_outN.1 hy with ⟨z, hz, hzy⟩
        rw [Finset.mem_singleton] at hz
        exact G.loopless y (hz ▸ hzy)
      have := le_trans (hdeg u hu) (wSet_mono hw hsub)
      linarith
    have hdeg_U : ∀ x : {v : V // v ∈ U}, 0 < w x.val →
        r' ≤ wOutDeg (G.induce U) (fun z => w z.val) x := by
      intro ⟨x, hxU⟩ hxpos
      have hxB : x ∈ outBall G u i := (Finset.mem_sdiff.1 hxU).1
      have hsub : G.outN {x} \ outLayer G u (i + 1) ⊆ U := by
        intro y hy
        rcases Finset.mem_sdiff.1 hy with ⟨hyN, hyNotL⟩
        have hyB1 : y ∈ outBall G u (i + 1) := outN_subset_outBall_succ G hxB hyN
        have hyBi : y ∈ outBall G u i := by
          rw [outBall_succ_eq_union, Finset.mem_union] at hyB1
          exact hyB1.resolve_right hyNotL
        refine Finset.mem_sdiff.2 ⟨hyBi, ?_⟩
        rw [Finset.mem_singleton]
        intro hyu
        rcases G.mem_outN.1 hyN with ⟨z, hz, hzy⟩
        rw [Finset.mem_singleton] at hz
        have hxu : G.adj x u := hz ▸ (hyu ▸ hzy)
        exact no_arc_outBall_to_root_of_qFree G hQ (by omega)
          (outBall_mono G u (by omega) hxB) hxu
      have h1 : wOutDeg G w x - a ≤ wSet w (G.outN {x} \ outLayer G u (i + 1)) := by
        have hsp := wSet_sdiff_add_wSet_inter w (G.outN {x}) (outLayer G u (i + 1))
        have hinter : wSet w (G.outN {x} ∩ outLayer G u (i + 1)) ≤ a :=
          wSet_mono hw Finset.inter_subset_right
        unfold wOutDeg
        linarith
      have h2 : wSet w (G.outN {x} \ outLayer G u (i + 1)) ≤
          wOutDeg (G.induce U) (fun z => w z.val) ⟨x, hxU⟩ := by
        unfold wOutDeg wSet
        have hinj :
            ∑ y ∈ G.outN {x} \ outLayer G u (i + 1), w y =
              ∑ z ∈ (G.outN {x} \ outLayer G u (i + 1)).attach.image (fun y =>
                (⟨y.val, hsub y.property⟩ : {v : V // v ∈ U})), w z.val := by
          rw [Finset.sum_image]
          · simpa using (Finset.sum_attach (G.outN {x} \ outLayer G u (i + 1)) w).symm
          · intro a₁ _ b₁ _ hEq
            dsimp only at hEq
            exact Subtype.ext (Subtype.mk.inj hEq)
        rw [hinj]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => hw z.val)
        intro z hz
        rcases Finset.mem_image.1 hz with ⟨⟨y, hy⟩, _, rfl⟩
        rcases (G.mem_outN.1 (Finset.mem_sdiff.1 hy).1) with ⟨v, hv, hvy⟩
        rw [Finset.mem_singleton] at hv
        exact (G.induce U).mem_outN.2 ⟨⟨x, hxU⟩, Finset.mem_singleton_self _, hv ▸ hvy⟩
      linarith [hdeg x hxpos]
    have hcs := weighted_factor_two_qFree_bound (G.induce U) (fun z => hw z.val) hW_U_pos
      hr' hdeg_U hQ_U
    rw [hW_U] at hcs
    have hdiv : r' ≤ 2 * b / ((q : ℝ) + 1) := (le_div_iff₀ hqpos).2 (by linarith)
    linarith

/-- **Weighted `d`-Step Out-Ball Lower Bound:** For any `u` with `0 < w u` and any `d` with
`d ≤ q`, `d * r - 2 * d ^ 2 * r / (q + 1) ≤ w(outBall G u d)`. -/
lemma weighted_outBall_quad_lower_bound (G : Digraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) {r : ℝ} (hr : 0 < r)
    (hdeg : ∀ v, 0 < w v → r ≤ wOutDeg G w v)
    {q d : ℕ} (hQ : QFree G q) (hdq : d ≤ q) {u : V} (hu : 0 < w u) :
    (d : ℝ) * r - 2 * (d : ℝ) ^ 2 * r / ((q : ℝ) + 1) ≤ wSet w (outBall G u d) := by
  have hqpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  by_cases hbig : (d : ℝ) * r ≤ wSet w (outBall G u d \ {u})
  · have hmono : wSet w (outBall G u d \ {u}) ≤ wSet w (outBall G u d) :=
      wSet_mono hw Finset.sdiff_subset
    have hsub : 0 ≤ 2 * (d : ℝ) ^ 2 * r / ((q : ℝ) + 1) := by positivity
    linarith
  · push Not at hbig
    -- For every `k < d`, `w(outBall G u k \ {u}) ≤ w(outBall G u d \ {u}) < d * r`
    have hstep : ∀ k : ℕ, k < d →
        r - 2 * ((d : ℝ) * r) / ((q : ℝ) + 1) ≤ wSet w (outLayer G u (k + 1)) := by
      intro k hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [outLayer_one]
        have h1 : r ≤ wSet w (G.outN {u}) := hdeg u hu
        have h2 : 0 ≤ 2 * ((d : ℝ) * r) / ((q : ℝ) + 1) := by positivity
        linarith
      · have hfl := weighted_outLayer_growth_floor G hw hr hdeg hQ hkpos (by omega) hu
        have hbm : wSet w (outBall G u k \ {u}) ≤ (d : ℝ) * r := by
          have hsub : outBall G u k \ {u} ⊆ outBall G u d \ {u} :=
            Finset.sdiff_subset_sdiff (outBall_mono G u (by omega)) subset_rfl
          exact le_trans (wSet_mono hw hsub) (le_of_lt hbig)
        have hdiv :
            2 * wSet w (outBall G u k \ {u}) / ((q : ℝ) + 1) ≤
              2 * ((d : ℝ) * r) / ((q : ℝ) + 1) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hqpos)
        linarith
    have hsum :
        (d : ℝ) * (r - 2 * ((d : ℝ) * r) / ((q : ℝ) + 1)) ≤
          ∑ k ∈ Finset.range d, wSet w (outLayer G u (k + 1)) := by
      calc
        (d : ℝ) * (r - 2 * ((d : ℝ) * r) / ((q : ℝ) + 1))
            = ∑ _k ∈ Finset.range d, (r - 2 * ((d : ℝ) * r) / ((q : ℝ) + 1)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range d, wSet w (outLayer G u (k + 1)) :=
              Finset.sum_le_sum fun k hk => hstep k (Finset.mem_range.1 hk)
    have hball :
        ∑ k ∈ Finset.range d, wSet w (outLayer G u (k + 1)) ≤ wSet w (outBall G u d) := by
      rw [← wSet_outBall_eq_sum_outLayer G w u d, Finset.sum_range_succ']
      have h0 : 0 ≤ wSet w (outLayer G u 0) := wSet_nonneg hw _
      linarith
    have halg :
        (d : ℝ) * (r - 2 * ((d : ℝ) * r) / ((q : ℝ) + 1)) =
          (d : ℝ) * r - 2 * (d : ℝ) ^ 2 * r / ((q : ℝ) + 1) := by
      ring
    linarith

/-- Helper: algebraic step for adaptive-radius `d = Nat.sqrt q` contraction. -/
private lemma sqrt_step_ineq {q : ℕ} (hq : 37 ≤ q) :
    let d := Nat.sqrt q
    ((q - (d + 1) : ℕ) : ℝ) - 6 * Real.sqrt ((q - (d + 1) : ℕ) : ℝ) +
      ((d : ℝ) - 2 * (d : ℝ) ^ 2 / ((q : ℝ) + 1)) ≥ (q : ℝ) - 6 * Real.sqrt (q : ℝ) := by
  intro d
  have hd_le_sq : d * d ≤ q := Nat.sqrt_le q
  have hq_lt_succ : q < (d + 1) * (d + 1) := Nat.lt_succ_sqrt q
  have hd6 : 6 ≤ d := by
    have : 6 * 6 ≤ q := by omega
    exact (Nat.le_sqrt.2 this)
  have hd2q : d + 2 ≤ q := by nlinarith
  have hcast_sub : ((q - (d + 1) : ℕ) : ℝ) = (q : ℝ) - ((d : ℝ) + 1) := by
    have : d + 1 ≤ q := by omega
    rw [Nat.cast_sub this]
    push_cast
    ring
  rw [hcast_sub]
  set x : ℝ := Real.sqrt (q : ℝ)
  set y : ℝ := Real.sqrt ((q : ℝ) - ((d : ℝ) + 1))
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hsub_nonneg : (0 : ℝ) ≤ (q : ℝ) - ((d : ℝ) + 1) := by
    have : (d : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast (show d + 1 ≤ q by omega)
    linarith
  have hx_sq : x ^ 2 = (q : ℝ) := Real.sq_sqrt (le_of_lt hq_pos)
  have hy_sq : y ^ 2 = (q : ℝ) - ((d : ℝ) + 1) := Real.sq_sqrt hsub_nonneg
  have hx_pos : 0 < x := Real.sqrt_pos.2 hq_pos
  have hy_le_x : y ≤ x := Real.sqrt_le_sqrt (by linarith)
  have hxy_pos : 0 < x + y := by linarith [Real.sqrt_nonneg ((q : ℝ) - ((d : ℝ) + 1))]
  have hdiff : x - y = ((d : ℝ) + 1) / (x + y) := by
    rw [eq_div_iff (ne_of_gt hxy_pos)]
    nlinarith [hx_sq, hy_sq]
  have hdiff_ge : ((d : ℝ) + 1) / (2 * x) ≤ x - y := by
    rw [hdiff]
    exact div_le_div_of_nonneg_left (by positivity) hxy_pos (by linarith)
  have hdx : x < (d : ℝ) + 1 := by
    have h1 : (q : ℝ) < ((d : ℝ) + 1) ^ 2 := by
      have : (q : ℝ) < ((d + 1 : ℕ) : ℝ) * ((d + 1 : ℕ) : ℝ) := by exact_mod_cast hq_lt_succ
      push_cast at this
      nlinarith
    have h2 : Real.sqrt (q : ℝ) < Real.sqrt (((d : ℝ) + 1) ^ 2) :=
      Real.sqrt_lt_sqrt (le_of_lt hq_pos) h1
    rwa [Real.sqrt_sq (by positivity)] at h2
  have h3_le : (3 : ℝ) ≤ 6 * (x - y) := by
    have h1 : (1 : ℝ) / 2 ≤ ((d : ℝ) + 1) / (2 * x) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith)]
      linarith
    linarith
  have h2d_le : 2 * (d : ℝ) ^ 2 / ((q : ℝ) + 1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hdsq : (d : ℝ) ^ 2 ≤ (q : ℝ) := by
      have : (d : ℝ) * (d : ℝ) ≤ (q : ℝ) := by exact_mod_cast hd_le_sq
      nlinarith
    linarith
  linarith

/-- Internal `Fin n` core for the Exact-Slope-1 Sublinear Weighted Girth Bound. -/
private theorem weighted_slope_one_fin :
    ∀ q : ℕ, ∀ (n : ℕ) (G : Digraph (Fin n)) (w : Fin n → ℝ) (r : ℝ),
      (∀ v, 0 ≤ w v) → 0 < totalWeight w → 0 < r →
      (∀ v, 0 < w v → r ≤ wOutDeg G w v) → QFree G q →
      ((q : ℝ) - 6 * Real.sqrt (q : ℝ)) * r ≤ totalWeight w := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    intro n G w r hw hW hr hdeg hQ
    by_cases hq36 : q ≤ 36
    · -- For `q ≤ 36`, `q ≤ 6 * √q`, so LHS ≤ 0 < totalWeight w
      have hsq : (q : ℝ) ≤ 6 * Real.sqrt (q : ℝ) := by
        have h1 : (q : ℝ) ≤ 36 := by exact_mod_cast hq36
        have h2 : (q : ℝ) ^ 2 ≤ (6 * Real.sqrt (q : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg q)]
          nlinarith
        nlinarith [Real.sqrt_nonneg (q : ℝ)]
      have hneg : ((q : ℝ) - 6 * Real.sqrt (q : ℝ)) * r ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hr)
      linarith
    · have hq37 : 37 ≤ q := by omega
      set d := Nat.sqrt q with hd_def
      have hd_le_sq : d * d ≤ q := Nat.sqrt_le q
      have hd6 : 6 ≤ d := Nat.le_sqrt.2 (by omega)
      have hd2q : d + 2 ≤ q := by nlinarith
      -- Average out-ball lower bound transfers via duality to an in-ball of weight ≥ M
      set M : ℝ := (d : ℝ) * r - 2 * (d : ℝ) ^ 2 * r / ((q : ℝ) + 1)
      have hex_u : ∃ u : Fin n, 0 < w u ∧ M ≤ wSet w (inBall G u d) := by
        by_contra hno
        push Not at hno
        have hpos_ex : ∃ u₀ : Fin n, 0 < w u₀ := by
          by_contra hall; push Not at hall
          have : totalWeight w ≤ 0 := by
            unfold totalWeight wSet; exact Finset.sum_nonpos fun v _ => hall v
          linarith
        rcases hpos_ex with ⟨u₀, hu₀⟩
        have hlt : ∑ v : Fin n, w v * wSet w (inBall G v d) < totalWeight w * M := by
          have hle : ∀ v ∈ (Finset.univ : Finset (Fin n)),
              w v * wSet w (inBall G v d) ≤ w v * M := by
            intro v _
            rcases eq_or_lt_of_le (hw v) with hv0 | hvpos
            · rw [← hv0]; simp
            · exact mul_le_mul_of_nonneg_left (le_of_lt (hno v hvpos)) (hw v)
          have hst : w u₀ * wSet w (inBall G u₀ d) < w u₀ * M :=
            mul_lt_mul_of_pos_left (hno u₀ hu₀) hu₀
          simpa [totalWeight, wSet, Finset.sum_mul] using
            Finset.sum_lt_sum hle ⟨u₀, Finset.mem_univ u₀, hst⟩
        have hge : totalWeight w * M ≤ ∑ u : Fin n, w u * wSet w (outBall G u d) := by
          have hle : ∀ u ∈ (Finset.univ : Finset (Fin n)),
              w u * M ≤ w u * wSet w (outBall G u d) := by
            intro u _
            rcases eq_or_lt_of_le (hw u) with hu0 | hupos
            · rw [← hu0]; simp
            · exact mul_le_mul_of_nonneg_left
                (weighted_outBall_quad_lower_bound G hw hr hdeg hQ (by omega) hupos) (hw u)
          simpa [totalWeight, wSet, Finset.sum_mul] using Finset.sum_le_sum hle
        rw [weighted_outBall_inBall_duality G w d] at hge
        linarith
      rcases hex_u with ⟨u, hu, hu_in⟩
      rcases weighted_inBall_contraction_step G hw hr hdeg hQ hd2q hu with
        ⟨m, H, wH, hwH, hQH, hdegH, hWH, hsum⟩
      have hih := ih (q - (d + 1)) (by omega) m H wH r hwH hWH hr hdegH hQH
      have hstep := sqrt_step_ineq hq37
      have hstep_mul := mul_le_mul_of_nonneg_right hstep (le_of_lt hr)
      have hM_eq : ((d : ℝ) - 2 * (d : ℝ) ^ 2 / ((q : ℝ) + 1)) * r = M := by
        unfold M; ring
      nlinarith

/-- **Exact-Slope-1 Weighted Global Forbidden-Cycle Bound:**
For EVERY finite loopless digraph `G`, EVERY nonnegative real vertex weighting `w : V → ℝ`
(`W = totalWeight w > 0`), and EVERY `r > 0` with `∀ v, 0 < w v → r ≤ wOutDeg G w v`:
`QFree G q → ((q : ℝ) - 6 * Real.sqrt q) * r ≤ W`. -/
theorem weighted_slope_one_qFree_bound (G : Digraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : 0 < totalWeight w) {r : ℝ} (hr : 0 < r)
    (hdeg : ∀ v, 0 < w v → r ≤ wOutDeg G w v) {q : ℕ} (hQ : QFree G q) :
    ((q : ℝ) - 6 * Real.sqrt (q : ℝ)) * r ≤ totalWeight w := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let H := G.comap e
  let wH : Fin (Fintype.card V) → ℝ := fun z => w (e z)
  have hWH : totalWeight wH = totalWeight w := by
    unfold totalWeight wSet; exact e.sum_comp w
  have hdegH : ∀ z, 0 < wH z → r ≤ wOutDeg H wH z := by
    intro z hz
    have hEq : wOutDeg H wH z = wOutDeg G w (e z) := by
      unfold wOutDeg wSet
      refine Finset.sum_bij (fun y _ => e y) ?_ ?_ ?_ ?_
      · intro y hy
        rcases H.mem_outN.1 hy with ⟨x, hx, hxy⟩
        rw [Finset.mem_singleton] at hx
        exact G.mem_outN.2 ⟨e z, Finset.mem_singleton_self _, hx ▸ hxy⟩
      · intro y₁ _ y₂ _ h; exact e.injective h
      · intro y hy
        rcases G.mem_outN.1 hy with ⟨x, hx, hxy⟩
        rw [Finset.mem_singleton] at hx
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        refine H.mem_outN.2 ⟨z, Finset.mem_singleton_self z, ?_⟩
        simpa [H, Digraph.comap] using (hx ▸ hxy)
      · intro y _; rfl
    rw [hEq]; exact hdeg (e z) hz
  have h := weighted_slope_one_fin q (Fintype.card V) H wH r (fun z => hw (e z))
    (hWH ▸ hW) hr hdegH ((qFree_comap_equiv G e q).2 hQ)
  rwa [hWH] at h

/-- **Exact-Slope-1 Weighted Global Girth Theorem:**
Every finite loopless digraph with nonnegative vertex weights `w` (`W = totalWeight w > 0`)
and `∀ v, 0 < w v → r ≤ wOutDeg G w v` (`r > 0`) contains a directed cycle of length `1 ≤ m`
satisfying `(m : ℝ) ≤ W / r + 6 * Real.sqrt (W / r) + 37`. -/
theorem weighted_slope_one_girth_bound (G : Digraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : 0 < totalWeight w) {r : ℝ} (hr : 0 < r)
    (hdeg : ∀ v, 0 < w v → r ≤ wOutDeg G w v) :
    ∃ m : ℕ, 1 ≤ m ∧
      (m : ℝ) ≤ totalWeight w / r + 6 * Real.sqrt (totalWeight w / r) + 37 ∧
      HasCycleOfLen G m := by
  have hex : ∃ m : ℕ, 1 ≤ m ∧ HasCycleOfLen G m := by
    rcases weighted_exists_cycle_of_pos_wOutDeg G hW
      (fun v hv => lt_of_lt_of_le hr (hdeg v hv)) with ⟨m, hm1, _, _, hcyc⟩
    exact ⟨m, hm1, hcyc⟩
  let m₀ := Nat.find hex
  have hm₀ := Nat.find_spec hex
  have hQ : QFree G (m₀ - 1) := by
    intro k hk1 hklt hcyc
    exact Nat.find_min hex (by omega) ⟨hk1, hcyc⟩
  have hbound := weighted_slope_one_qFree_bound G hw hW hr hdeg hQ
  set q : ℝ := ((m₀ - 1 : ℕ) : ℝ)
  set lam : ℝ := totalWeight w / r
  have hq_nonneg : 0 ≤ q := Nat.cast_nonneg _
  have hlam_nonneg : 0 ≤ lam := div_nonneg (le_of_lt hW) (le_of_lt hr)
  have hq_le : q - 6 * Real.sqrt q ≤ lam := (le_div_iff₀ hr).2 hbound
  have hsqrt_le : Real.sqrt q ≤ Real.sqrt lam + 6 := by
    have hsq1 : (Real.sqrt q - 3) ^ 2 ≤ lam + 9 := by
      nlinarith [Real.sq_sqrt hq_nonneg]
    have hsq2 : lam + 9 ≤ (Real.sqrt lam + 3) ^ 2 := by
      nlinarith [Real.sq_sqrt hlam_nonneg, Real.sqrt_nonneg lam]
    nlinarith [Real.sqrt_nonneg lam]
  have hm_cast : (m₀ : ℝ) = q + 1 := by
    have : m₀ = m₀ - 1 + 1 := (Nat.sub_add_cancel hm₀.1).symm
    change (m₀ : ℝ) = ((m₀ - 1 : ℕ) : ℝ) + 1
    exact_mod_cast this
  refine ⟨m₀, hm₀.1, ?_, hm₀.2⟩
  linarith

/-- **Arbitrary-`(1 + δ)` Weighted Global Girth Bound:**
For every `δ > 0`, every finite loopless digraph with nonnegative weights `w` (`W > 0`) and
`∀ v, 0 < w v → r ≤ wOutDeg G w v` (`r > 0`) contains a directed cycle of length `1 ≤ m`
satisfying `(m : ℝ) ≤ (1 + δ) * (W / r) + 9 * (1 + δ) ^ 2 / δ + 1`. -/
theorem weighted_one_plus_eps_girth_bound (G : Digraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : 0 < totalWeight w) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hdeg : ∀ v, 0 < w v → r ≤ wOutDeg G w v) :
    ∃ m : ℕ, 1 ≤ m ∧
      (m : ℝ) ≤ (1 + δ) * (totalWeight w / r) + 9 * (1 + δ) ^ 2 / δ + 1 ∧
      HasCycleOfLen G m := by
  have hex : ∃ m : ℕ, 1 ≤ m ∧ HasCycleOfLen G m := by
    rcases weighted_exists_cycle_of_pos_wOutDeg G hW
      (fun v hv => lt_of_lt_of_le hr (hdeg v hv)) with ⟨m, hm1, _, _, hcyc⟩
    exact ⟨m, hm1, hcyc⟩
  let m₀ := Nat.find hex
  have hm₀ := Nat.find_spec hex
  have hQ : QFree G (m₀ - 1) := by
    intro k hk1 hklt hcyc
    exact Nat.find_min hex (by omega) ⟨hk1, hcyc⟩
  have hbound := weighted_slope_one_qFree_bound G hw hW hr hdeg hQ
  set q : ℝ := ((m₀ - 1 : ℕ) : ℝ)
  set lam : ℝ := totalWeight w / r
  have hq_nonneg : 0 ≤ q := Nat.cast_nonneg _
  have hq_le : q - 6 * Real.sqrt q ≤ lam := (le_div_iff₀ hr).2 hbound
  set eps : ℝ := δ / (1 + δ)
  have heps_pos : 0 < eps := div_pos hδ (by linarith)
  have h1meps : 1 - eps = 1 / (1 + δ) := by
    unfold eps; field_simp; ring
  have hamgm : 6 * Real.sqrt q ≤ eps * q + 9 / eps := by
    have hsq : 0 ≤ (eps * Real.sqrt q - 3) ^ 2 := sq_nonneg _
    have hmul : 6 * eps * Real.sqrt q ≤ eps ^ 2 * q + 9 := by
      nlinarith [Real.sq_sqrt hq_nonneg]
    have hdiv := div_le_div_of_nonneg_right hmul (le_of_lt heps_pos)
    have hlhs : 6 * eps * Real.sqrt q / eps = 6 * Real.sqrt q := by field_simp
    have hrhs : (eps ^ 2 * q + 9) / eps = eps * q + 9 / eps := by field_simp
    linarith
  have hlin : (1 - eps) * q ≤ lam + 9 / eps := by linarith
  rw [h1meps] at hlin
  have hq_final : q ≤ (1 + δ) * lam + 9 * (1 + δ) ^ 2 / δ := by
    have hmul := mul_le_mul_of_nonneg_left hlin (by linarith : (0 : ℝ) ≤ 1 + δ)
    have h1 : (1 + δ) * (1 / (1 + δ) * q) = q := by field_simp
    have h2 : (1 + δ) * (lam + 9 / eps) = (1 + δ) * lam + 9 * (1 + δ) ^ 2 / δ := by
      unfold eps; field_simp
    linarith
  have hm_cast : (m₀ : ℝ) = q + 1 := by
    have : m₀ = m₀ - 1 + 1 := (Nat.sub_add_cancel hm₀.1).symm
    change (m₀ : ℝ) = ((m₀ - 1 : ℕ) : ℝ) + 1
    exact_mod_cast this
  refine ⟨m₀, hm₀.1, ?_, hm₀.2⟩
  linarith

/-- Internal strong induction on support cardinality for the Weighted Exponential Layer Bound
`5 * q * r ≤ 7 * W + 5 * r` (`g ≤ (7 / 5) * W / r + 2`). -/
private theorem weighted_exponential_layer_fin :
    ∀ s : ℕ, ∀ (n : ℕ) (G : Digraph (Fin n)) (w : Fin n → ℝ) (r : ℝ) (q : ℕ),
      (Finset.univ.filter (fun v : Fin n => 0 < w v)).card = s →
      (∀ v, 0 ≤ w v) → 0 < totalWeight w → 0 < r →
      (∀ v, 0 < w v → r ≤ wOutDeg G w v) → QFree G q →
      (5 : ℝ) * (q : ℝ) * r ≤ 7 * totalWeight w + 5 * r := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro n G w r q hs hw hW hr hdeg hQ
    by_cases hq2 : q ≤ 2
    · have h1 := weighted_factor_two_qFree_bound G hw hW hr hdeg hQ
      have hq_le : (q : ℝ) ≤ 2 := by exact_mod_cast hq2
      nlinarith
    · have hq3 : 3 ≤ q := by omega
      by_contra hbad
      push Not at hbad
      set M : ℝ := (5 : ℝ) / 7 * ((q : ℝ) - 1)
      have hM_ge : (1 : ℝ) < M := by
        have : (3 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq3
        unfold M; linarith
      have hW_lt : totalWeight w < M * r := by unfold M; linarith
      -- Step 1: layer recurrence `M * r - b_{i+1} ≤ (1 - 1 / M) * (M * r - b_i)` for `i ≤ q - 1`
      have hlayer_rec : ∀ u : Fin n, 0 < w u → ∀ i : ℕ, i + 1 ≤ q →
          M * r - wSet w (outBall G u (i + 1) \ {u}) ≤
            (1 - 1 / M) * (M * r - wSet w (outBall G u i \ {u})) := by
        intro u hu i hiq
        have hsucc :
            wSet w (outBall G u (i + 1) \ {u}) =
              wSet w (outBall G u i \ {u}) + wSet w (outLayer G u (i + 1)) := by
          have hdisj : Disjoint (outBall G u i \ {u}) (outLayer G u (i + 1)) :=
            Finset.disjoint_of_subset_left Finset.sdiff_subset (disjoint_outBall_outLayer_succ G u i)
          have hunion : outBall G u (i + 1) \ {u} = (outBall G u i \ {u}) ∪ outLayer G u (i + 1) := by
            ext y
            simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_union]
            constructor
            · rintro ⟨hyB1, hyne⟩
              by_cases hyL : y ∈ outLayer G u (i + 1)
              · exact Or.inr hyL
              · left
                refine ⟨?_, hyne⟩
                rw [mem_outBall] at hyB1 ⊢
                rw [mem_outLayer] at hyL
                cases hd : dirDist G u y with
                | top => rw [hd] at hyB1; simp at hyB1
                | coe m =>
                  rw [hd] at hyB1 hyL
                  have hm1 : m ≤ i + 1 := by exact_mod_cast hyB1
                  have hm2 : m ≠ i + 1 := fun h => hyL (congrArg (Nat.cast : ℕ → ℕ∞) h)
                  exact_mod_cast (show m ≤ i by omega)
            · rintro (⟨h1, hyne⟩ | h2)
              · exact ⟨outBall_mono G u (Nat.le_succ i) h1, hyne⟩
              · refine ⟨outLayer_subset_outBall G u le_rfl h2, ?_⟩
                rintro rfl
                rw [mem_outLayer, dirDist_self] at h2
                have : (0 : ℕ) = i + 1 := by exact_mod_cast h2
                omega
          unfold wSet
          rw [hunion, Finset.sum_union hdisj]
        have hfloor : r - wSet w (outBall G u i \ {u}) / M ≤ wSet w (outLayer G u (i + 1)) := by
          rcases Nat.eq_zero_or_pos i with rfl | hipos
          · rw [outLayer_one, outBall_zero, Finset.sdiff_self]
            have h0 : wSet w (∅ : Finset (Fin n)) = 0 := by simp [wSet]
            rw [h0, zero_div, sub_zero]
            exact hdeg u hu
          · set a := wSet w (outLayer G u (i + 1))
            set b := wSet w (outBall G u i \ {u})
            by_cases har : r ≤ a
            · have : 0 ≤ b / M := div_nonneg (wSet_nonneg hw _) (by linarith)
              linarith
            · push Not at har
              set r' := r - a
              have hr' : 0 < r' := by linarith
              set U : Finset (Fin n) := outBall G u i \ {u}
              let eU : Fin U.card ≃ {v : Fin n // v ∈ U} :=
                (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
              let H := (G.induce U).comap eU
              let wH : Fin U.card → ℝ := fun z => w (eU z).val
              have hWH : totalWeight wH = b := by
                unfold totalWeight wSet
                rw [eU.sum_comp (fun z : {v : Fin n // v ∈ U} => w z.val)]
                exact Finset.sum_coe_sort U w
              have hWH_pos : 0 < totalWeight wH := by
                rw [hWH]
                have hsub : G.outN {u} ⊆ U := by
                  intro y hy
                  have hy1 : y ∈ outLayer G u 1 := by rwa [outLayer_one]
                  refine Finset.mem_sdiff.2 ⟨outLayer_subset_outBall G u hipos hy1, ?_⟩
                  rw [Finset.mem_singleton]
                  intro hyu
                  rcases G.mem_outN.1 hy with ⟨z, hz, hzy⟩
                  rw [Finset.mem_singleton] at hz
                  have huy : G.adj u y := hz ▸ hzy
                  exact G.loopless u (hyu ▸ huy)
                linarith [le_trans (hdeg u hu) (wSet_mono hw hsub)]
              have hsupp_lt : (Finset.univ.filter (fun z : Fin U.card => 0 < wH z)).card < s := by
                rw [← hs]
                have hcard_eq :
                    (Finset.univ.filter (fun z : Fin U.card => 0 < wH z)).card =
                      ((Finset.univ.filter (fun z : Fin U.card => 0 < wH z)).image
                        (fun z => (eU z).val)).card :=
                  (Finset.card_image_of_injective _
                    (fun _ _ hEq => eU.injective (Subtype.ext hEq))).symm
                rw [hcard_eq]
                refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩)
                · intro y hy
                  rcases Finset.mem_image.1 hy with ⟨z, hz, rfl⟩
                  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hz).2⟩
                · intro hEq
                  have hu_mem : u ∈ (Finset.univ.filter (fun z : Fin U.card => 0 < wH z)).image
                      (fun z => (eU z).val) := by
                    rw [hEq]
                    exact Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩
                  rcases Finset.mem_image.1 hu_mem with ⟨z, _, hzu⟩
                  have hnot : (eU z).val ∉ ({u} : Finset (Fin n)) := (Finset.mem_sdiff.1 (eU z).property).2
                  exact hnot (Finset.mem_singleton.2 hzu)
              have hdegH : ∀ z : Fin U.card, 0 < wH z → r' ≤ wOutDeg H wH z := by
                intro z hzpos
                have hsub : G.outN {(eU z).val} \ outLayer G u (i + 1) ⊆ U := by
                  intro y hy
                  rcases Finset.mem_sdiff.1 hy with ⟨hyN, hyNotL⟩
                  have hxB : (eU z).val ∈ outBall G u i := (Finset.mem_sdiff.1 (eU z).property).1
                  have hyB1 : y ∈ outBall G u (i + 1) := outN_subset_outBall_succ G hxB hyN
                  have hyBi : y ∈ outBall G u i := by
                    rw [mem_outBall] at hyB1 ⊢
                    rw [mem_outLayer] at hyNotL
                    cases hd : dirDist G u y with
                    | top => rw [hd] at hyB1; simp at hyB1
                    | coe m =>
                      rw [hd] at hyB1 hyNotL
                      have hm1 : m ≤ i + 1 := by exact_mod_cast hyB1
                      have hm2 : m ≠ i + 1 := fun h => hyNotL (congrArg (Nat.cast : ℕ → ℕ∞) h)
                      exact_mod_cast (show m ≤ i by omega)
                  refine Finset.mem_sdiff.2 ⟨hyBi, ?_⟩
                  rw [Finset.mem_singleton]
                  intro hyu
                  rcases G.mem_outN.1 hyN with ⟨v, hv, hvy⟩
                  rw [Finset.mem_singleton] at hv
                  have hxu : G.adj (eU z).val u := hv ▸ (hyu ▸ hvy)
                  exact no_arc_outBall_to_root_of_qFree G hQ (by omega)
                    (outBall_mono G u (by omega) hxB) hxu
                have h1 : wOutDeg G w (eU z).val - a ≤
                    wSet w (G.outN {(eU z).val} \ outLayer G u (i + 1)) := by
                  have hsp := wSet_sdiff_add_wSet_inter w (G.outN {(eU z).val}) (outLayer G u (i + 1))
                  have hinter : wSet w (G.outN {(eU z).val} ∩ outLayer G u (i + 1)) ≤ a :=
                    wSet_mono hw Finset.inter_subset_right
                  unfold wOutDeg; linarith
                have h2 : wSet w (G.outN {(eU z).val} \ outLayer G u (i + 1)) ≤ wOutDeg H wH z := by
                  unfold wOutDeg wSet
                  have hinj :
                      ∑ y ∈ G.outN {(eU z).val} \ outLayer G u (i + 1), w y =
                        ∑ x ∈ (G.outN {(eU z).val} \ outLayer G u (i + 1)).attach.image
                          (fun y => eU.symm ⟨y.val, hsub y.property⟩), wH x := by
                    rw [Finset.sum_image]
                    · simpa [wH] using (Finset.sum_attach
                        (G.outN {(eU z).val} \ outLayer G u (i + 1)) w).symm
                    · intro a₁ _ b₁ _ hEq
                      dsimp only at hEq
                      have hsubEq := eU.symm.injective hEq
                      exact Subtype.ext (Subtype.mk.inj hsubEq)
                  rw [hinj]
                  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun x _ _ => hw (eU x).val)
                  intro x hx
                  rcases Finset.mem_image.1 hx with ⟨⟨y, hy⟩, _, rfl⟩
                  rcases G.mem_outN.1 (Finset.mem_sdiff.1 hy).1 with ⟨v, hv, hvy⟩
                  rw [Finset.mem_singleton] at hv
                  refine H.mem_outN.2 ⟨z, Finset.mem_singleton_self z, ?_⟩
                  change G.adj (eU z).val (eU (eU.symm ⟨y, hsub hy⟩)).val
                  simpa using (hv ▸ hvy)
                linarith [hdeg (eU z).val hzpos]
              have hQH : QFree H q :=
                (qFree_comap_equiv (G.induce U) eU q).2
                  (qFree_of_hom (G.induce U) Subtype.val (fun _ _ h => h) hQ)
              have hih := ih _ hsupp_lt U.card H wH r' q rfl (fun z => hw (eU z).val)
                hWH_pos hr' hdegH hQH
              rw [hWH] at hih
              have hM_eq : M * r' ≤ b := by
                unfold M; linarith
              have hdiv : r' ≤ b / M := (le_div_iff₀ (by linarith)).2 (by linarith)
              linarith
        rw [hsucc]
        have hM_ne : M ≠ 0 := ne_of_gt (by linarith)
        have : (1 - 1 / M) * (M * r - wSet w (outBall G u i \ {u})) =
            M * r - wSet w (outBall G u i \ {u}) - (r - wSet w (outBall G u i \ {u}) / M) := by
          field_simp
        linarith
      -- Step 2: iterate recurrence to `k := q / 2`
      have hiter : ∀ u : Fin n, 0 < w u → ∀ k : ℕ, k ≤ q →
          M * r - wSet w (outBall G u k \ {u}) ≤ (1 - 1 / M) ^ k * (M * r) := by
        intro u hu k
        induction k with
        | zero =>
          intro _
          rw [outBall_zero, Finset.sdiff_self]
          have h0 : wSet w (∅ : Finset (Fin n)) = 0 := by simp [wSet]
          rw [h0, pow_zero, one_mul, sub_zero]
        | succ k ihk =>
          intro hk
          have h1 := hlayer_rec u hu k hk
          have h2 := ihk (by omega)
          have hnonneg : (0 : ℝ) ≤ 1 - 1 / M := by
            have : 1 / M ≤ 1 := (div_le_one (by linarith)).2 (le_of_lt hM_ge)
            linarith
          have h3 := mul_le_mul_of_nonneg_left h2 hnonneg
          rw [pow_succ']
          linarith
      -- Step 3: `(1 - 1 / M)^(q / 2) ≤ exp (-7 / 10) < 1 / 2`
      set k : ℕ := q / 2
      have hexp_lt : (1 - 1 / M) ^ k < (1 : ℝ) / 2 := by
        have h1m : 1 - 1 / M ≤ Real.exp (- (1 / M)) := by
          have := Real.add_one_le_exp (- (1 / M))
          linarith
        have hnonneg : (0 : ℝ) ≤ 1 - 1 / M := by
          have : 1 / M ≤ 1 := (div_le_one (by linarith)).2 (le_of_lt hM_ge)
          linarith
        have hpow : (1 - 1 / M) ^ k ≤ Real.exp (- (1 / M)) ^ k :=
          pow_le_pow_left₀ hnonneg h1m k
        rw [← Real.exp_nat_mul] at hpow
        have hkM : (7 : ℝ) / 10 ≤ (k : ℝ) * (1 / M) := by
          have hk_ge : ((q : ℝ) - 1) / 2 ≤ (k : ℝ) := by
            have : q - 1 ≤ 2 * k := by omega
            have hcast : ((q - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast this
            have hqsub : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
              rw [Nat.cast_sub (by omega)]; simp
            linarith
          have hM_pos : (0 : ℝ) < M := by linarith
          rw [mul_one_div, le_div_iff₀ hM_pos]
          unfold M
          linarith
        have hexp_mono : Real.exp ((k : ℝ) * - (1 / M)) ≤ Real.exp (- ((7 : ℝ) / 10)) := by
          apply Real.exp_le_exp.2
          linarith
        have hexp_half : Real.exp (- ((7 : ℝ) / 10)) < (1 : ℝ) / 2 := by
          rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num : (0 : ℝ) < 1 / 2)]
          have htay := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
          norm_num [Finset.sum_range_succ, Nat.factorial] at htay
          linarith
        linarith
      -- Step 4: Every `u` with `0 < w u` has `w(outBall G u k \ {u}) > W / 2`, contradicting overlap
      have hgt : ∀ u : Fin n, 0 < w u → totalWeight w / 2 < wSet w (outBall G u k \ {u}) := by
        intro u hu
        have h1 := hiter u hu k (by omega)
        have hMr_pos : 0 < M * r := mul_pos (by linarith) hr
        have h2 : (1 - 1 / M) ^ k * (M * r) < ((1 : ℝ) / 2) * (M * r) :=
          mul_lt_mul_of_pos_right hexp_lt hMr_pos
        linarith
      have hgt' : ∀ u : Fin n, 0 < w u →
          totalWeight w / 2 <
            wSet w (@SDiff.sdiff (Finset (Fin n)) (@Finset.instSDiff _ (Classical.decEq _))
              (outBall G u k) {u}) := by
        intro u hu
        have heq :
            @SDiff.sdiff (Finset (Fin n)) (@Finset.instSDiff _ (Classical.decEq _))
              (outBall G u k) {u} = outBall G u k \ {u} := by
          ext x; simp [Finset.mem_sdiff]
        rw [heq]; exact hgt u hu
      exact not_qFree_of_punctured_outBall_gt G hw hW (k₁ := k) (k₂ := k) hgt' hgt' (by linarith)
        (fun m hm1 hmk hcyc => hQ m hm1 (by omega) hcyc)

/-- **Weighted Exponential Layer-Contraction Forbidden-Cycle Bound:**
For every finite loopless digraph with nonnegative weights `w` (`W > 0`), `r > 0`, and
`∀ v, 0 < w v → r ≤ wOutDeg G w v`: `QFree G q → 5 * q * r ≤ 7 * W + 5 * r`. -/
theorem weighted_exponential_layer_qFree_bound (G : Digraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : 0 < totalWeight w) {r : ℝ} (hr : 0 < r)
    (hdeg : ∀ v, 0 < w v → r ≤ wOutDeg G w v) {q : ℕ} (hQ : QFree G q) :
    (5 : ℝ) * (q : ℝ) * r ≤ 7 * totalWeight w + 5 * r := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let H := G.comap e
  let wH : Fin (Fintype.card V) → ℝ := fun z => w (e z)
  have hWH : totalWeight wH = totalWeight w := by
    unfold totalWeight wSet; exact e.sum_comp w
  have hdegH : ∀ z, 0 < wH z → r ≤ wOutDeg H wH z := by
    intro z hz
    have hEq : wOutDeg H wH z = wOutDeg G w (e z) := by
      unfold wOutDeg wSet
      refine Finset.sum_bij (fun y _ => e y) ?_ ?_ ?_ ?_
      · intro y hy
        rcases H.mem_outN.1 hy with ⟨x, hx, hxy⟩
        rw [Finset.mem_singleton] at hx
        exact G.mem_outN.2 ⟨e z, Finset.mem_singleton_self _, hx ▸ hxy⟩
      · intro y₁ _ y₂ _ h; exact e.injective h
      · intro y hy
        rcases G.mem_outN.1 hy with ⟨x, hx, hxy⟩
        rw [Finset.mem_singleton] at hx
        refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
        refine H.mem_outN.2 ⟨z, Finset.mem_singleton_self z, ?_⟩
        simpa [H, Digraph.comap] using (hx ▸ hxy)
      · intro y _; rfl
    rw [hEq]; exact hdeg (e z) hz
  have h := weighted_exponential_layer_fin _ (Fintype.card V) H wH r q rfl
    (fun z => hw (e z)) (hWH ▸ hW) hr hdegH ((qFree_comap_equiv G e q).2 hQ)
  rwa [hWH] at h

/-- **Weighted `1.4 · W / r + 2` Global Girth Theorem:**
Every finite loopless digraph with nonnegative weights `w` (`W > 0`) and
`∀ v, 0 < w v → r ≤ wOutDeg G w v` (`r > 0`) contains a directed cycle of length `1 ≤ m`
satisfying `(m : ℝ) ≤ (7 / 5) * (W / r) + 2`. -/
theorem weighted_exponential_layer_girth_bound (G : Digraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) (hW : 0 < totalWeight w) {r : ℝ} (hr : 0 < r)
    (hdeg : ∀ v, 0 < w v → r ≤ wOutDeg G w v) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ (7 : ℝ) / 5 * (totalWeight w / r) + 2 ∧ HasCycleOfLen G m := by
  have hex : ∃ m : ℕ, 1 ≤ m ∧ HasCycleOfLen G m := by
    rcases weighted_exists_cycle_of_pos_wOutDeg G hW
      (fun v hv => lt_of_lt_of_le hr (hdeg v hv)) with ⟨m, hm1, _, _, hcyc⟩
    exact ⟨m, hm1, hcyc⟩
  let m₀ := Nat.find hex
  have hm₀ := Nat.find_spec hex
  have hQ : QFree G (m₀ - 1) := by
    intro k hk1 hklt hcyc
    exact Nat.find_min hex (by omega) ⟨hk1, hcyc⟩
  have hbound := weighted_exponential_layer_qFree_bound G hw hW hr hdeg hQ
  have hcast : ((m₀ - 1 : ℕ) : ℝ) + 1 = (m₀ : ℝ) := by
    have : m₀ - 1 + 1 = m₀ := Nat.sub_add_cancel hm₀.1
    exact_mod_cast this
  refine ⟨m₀, hm₀.1, ?_, hm₀.2⟩
  have hdiv : ((m₀ - 1 : ℕ) : ℝ) ≤ (7 : ℝ) / 5 * (totalWeight w / r) + 1 := by
    have hmul : ((m₀ - 1 : ℕ) : ℝ) * r ≤ ((7 : ℝ) / 5 * (totalWeight w / r) + 1) * r := by
      have : ((7 : ℝ) / 5 * (totalWeight w / r) + 1) * r = (7 : ℝ) / 5 * totalWeight w + r := by
        field_simp
      linarith
    exact le_of_mul_le_mul_right hmul hr
  linarith

/-- **Unweighted Corollaries (`w ≡ 1`):** Exact-slope-1 and `1.4`-factor global girth bounds
specialized in 3 lines to constant unit vertex weights. -/
theorem unweighted_factor_two_girth_bound [Nonempty V] (G : Digraph V) {r : ℕ}
    (hr : 1 ≤ r) (hdeg : ∀ v : V, r ≤ outDeg G v) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ 2 * (Fintype.card V : ℝ) / (r : ℝ) ∧ HasCycleOfLen G m := by
  have hW : (0 : ℝ) < totalWeight (fun _ : V => (1 : ℝ)) := by
    simp [totalWeight, wSet, Fintype.card_pos]
  have hrR : (0 : ℝ) < (r : ℝ) := by positivity
  have hdegR : ∀ v : V, (0 : ℝ) < (1 : ℝ) → (r : ℝ) ≤ wOutDeg G (fun _ => (1 : ℝ)) v := by
    intro v _
    simpa [wOutDeg, wSet, outDeg] using (Nat.cast_le (α := ℝ)).2 (hdeg v)
  simpa [totalWeight, wSet] using
    weighted_factor_two_girth_bound G (fun _ => zero_le_one) hW hrR hdegR

theorem unweighted_exponential_layer_girth_bound [Nonempty V] (G : Digraph V) {r : ℕ}
    (hr : 1 ≤ r) (hdeg : ∀ v : V, r ≤ outDeg G v) :
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ (7 : ℝ) / 5 * ((Fintype.card V : ℝ) / (r : ℝ)) + 2 ∧
      HasCycleOfLen G m := by
  have hW : (0 : ℝ) < totalWeight (fun _ : V => (1 : ℝ)) := by
    simp [totalWeight, wSet, Fintype.card_pos]
  have hrR : (0 : ℝ) < (r : ℝ) := by positivity
  have hdegR : ∀ v : V, (0 : ℝ) < (1 : ℝ) → (r : ℝ) ≤ wOutDeg G (fun _ => (1 : ℝ)) v := by
    intro v _
    simpa [wOutDeg, wSet, outDeg] using (Nat.cast_le (α := ℝ)).2 (hdeg v)
  simpa [totalWeight, wSet] using
    weighted_exponential_layer_girth_bound G (fun _ => zero_le_one) hW hrR hdegR

theorem unweighted_slope_one_girth_bound [Nonempty V] (G : Digraph V) {r : ℕ}
    (hr : 1 ≤ r) (hdeg : ∀ v : V, r ≤ outDeg G v) :
    ∃ m : ℕ, 1 ≤ m ∧
      (m : ℝ) ≤ (Fintype.card V : ℝ) / (r : ℝ) +
        6 * Real.sqrt ((Fintype.card V : ℝ) / (r : ℝ)) + 37 ∧
      HasCycleOfLen G m := by
  have hW : (0 : ℝ) < totalWeight (fun _ : V => (1 : ℝ)) := by
    simp [totalWeight, wSet, Fintype.card_pos]
  have hrR : (0 : ℝ) < (r : ℝ) := by positivity
  have hdegR : ∀ v : V, (0 : ℝ) < (1 : ℝ) → (r : ℝ) ≤ wOutDeg G (fun _ => (1 : ℝ)) v := by
    intro v _
    simpa [wOutDeg, wSet, outDeg] using (Nat.cast_le (α := ℝ)).2 (hdeg v)
  simpa [totalWeight, wSet] using
    weighted_slope_one_girth_bound G (fun _ => zero_le_one) hW hrR hdegR

/-- **Universal Weighted Blow-Up Lifting Theorem:**
Any unweighted additive-constant global girth bound (`∀ N R q, ... → q + 1 ≤ N / R + C`)
lifts with ZERO loss in the additive constant `C` to arbitrary finite nonnegative real vertex
weightings `w : V → ℝ` (`W = totalWeight w > 0`, `∀ v, r ≤ wOutDeg G w v`, `r > 0`). -/
theorem weighted_blowup_lifting {C : ℝ}
    (hunw : ∀ (N R q : ℕ) (H : Digraph (Fin N)),
      0 < N → 1 ≤ R → (∀ x : Fin N, R ≤ outDeg H x) → QFree H q →
      ((q : ℝ) + 1) ≤ (N : ℝ) / (R : ℝ) + C)
    (G : Digraph V) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (hW : 0 < totalWeight w)
    {r : ℝ} (hr : 0 < r) (hdeg : ∀ v, r ≤ wOutDeg G w v) {q : ℕ} (hQ : QFree G q) :
    ((q : ℝ) + 1) ≤ totalWeight w / r + C := by
  -- Prove `(q + 1) ≤ W / r + C + ε` for every `ε > 0` by integer blow-up `M v = ⌊K * w v⌋`
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set nV : ℕ := Fintype.card V
  have hK_exists : ∃ K : ℕ,
      (nV : ℝ) + 1 < (K : ℝ) * r ∧
      (nV : ℝ) + 1 < (K : ℝ) * totalWeight w ∧
      (nV : ℝ) * totalWeight w < ε * r * ((K : ℝ) * r - (nV : ℝ)) := by
    have hA : (0 : ℝ) < ε * r * r := by positivity
    let B : ℝ := max (((nV : ℝ) + 1) / r)
      (max (((nV : ℝ) + 1) / totalWeight w)
        (((nV : ℝ) * totalWeight w + ε * r * (nV : ℝ)) / (ε * r * r)))
    rcases exists_nat_gt B with ⟨K, hK⟩
    have hK1 : ((nV : ℝ) + 1) / r < (K : ℝ) := lt_of_le_of_lt (le_max_left _ _) hK
    have hK2 : ((nV : ℝ) + 1) / totalWeight w < (K : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) hK
    have hK3 : ((nV : ℝ) * totalWeight w + ε * r * (nV : ℝ)) / (ε * r * r) < (K : ℝ) :=
      lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) hK
    refine ⟨K, (div_lt_iff₀ hr).1 hK1, (div_lt_iff₀ hW).1 hK2, ?_⟩
    have hmul := (div_lt_iff₀ hA).1 hK3
    nlinarith
  rcases hK_exists with ⟨K, hKr, hKW, hKerr⟩
  let M : V → ℕ := fun v => Nat.floor ((K : ℝ) * w v)
  have hM_le : ∀ v : V, (M v : ℝ) ≤ (K : ℝ) * w v := fun v =>
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (hw v))
  have hM_gt : ∀ v : V, (K : ℝ) * w v - 1 < (M v : ℝ) := fun v => by
    have := Nat.lt_floor_add_one ((K : ℝ) * w v)
    linarith
  let W_typ := Σ v : V, Fin (M v)
  let G_blow : Digraph W_typ :=
    { adj := fun a b => G.adj a.1 b.1
      loopless := fun a => G.loopless a.1 }
  have hQ_blow : QFree G_blow q :=
    qFree_of_hom G_blow Sigma.fst (fun _ _ h => h) hQ
  set N : ℕ := Fintype.card W_typ
  have hN_eq : N = ∑ v : V, M v := by
    change Fintype.card (Σ v : V, Fin (M v)) = ∑ v : V, M v
    rw [Fintype.card_sigma]
    simp
  have hN_le : (N : ℝ) ≤ (K : ℝ) * totalWeight w := by
    rw [hN_eq, Nat.cast_sum]
    calc
      ∑ v : V, (M v : ℝ) ≤ ∑ v : V, (K : ℝ) * w v := Finset.sum_le_sum fun v _ => hM_le v
      _ = (K : ℝ) * totalWeight w := by rw [← Finset.mul_sum]; rfl
  have hN_gt : (K : ℝ) * totalWeight w - (nV : ℝ) < (N : ℝ) := by
    rw [hN_eq, Nat.cast_sum]
    have hsum : ∑ v : V, ((K : ℝ) * w v - 1) ≤ ∑ v : V, (M v : ℝ) :=
      Finset.sum_le_sum fun v _ => le_of_lt (hM_gt v)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at hsum
    change (K : ℝ) * totalWeight w - (nV : ℝ) ≤ ∑ v : V, (M v : ℝ) at hsum
    have hlt_all : (K : ℝ) * totalWeight w - (nV : ℝ) < ∑ v : V, (M v : ℝ) := by
      have hne : (Finset.univ : Finset V).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty] at hemp
        have : totalWeight w = 0 := by simp [totalWeight, wSet, hemp]
        linarith
      rcases hne with ⟨v₀, hv₀⟩
      have := Finset.sum_lt_sum (fun v _ => le_of_lt (hM_gt v)) ⟨v₀, hv₀, hM_gt v₀⟩
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one] at this
      exact this
    exact hlt_all
  have hN_pos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this
  set R : ℕ := Nat.ceil ((K : ℝ) * r - (nV : ℝ))
  have hR_ge1 : 1 ≤ R := by
    have hpos : (0 : ℝ) < (K : ℝ) * r - (nV : ℝ) := by linarith
    have : 0 < R := Nat.ceil_pos.2 hpos
    omega
  have hR_ge_real : (K : ℝ) * r - (nV : ℝ) ≤ (R : ℝ) := Nat.le_ceil _
  have hdeg_blow : ∀ x : W_typ, R ≤ outDeg G_blow x := by
    intro ⟨u, i⟩
    have hout_card : outDeg G_blow ⟨u, i⟩ = ∑ y ∈ G.outN {u}, M y := by
      unfold outDeg
      have hset : G_blow.outN {⟨u, i⟩} = (G.outN {u}).sigma (fun y => (Finset.univ : Finset (Fin (M y)))) := by
        ext ⟨y, j⟩
        rw [G_blow.mem_outN, Finset.mem_sigma]
        simp only [Finset.mem_singleton, exists_eq_left, Finset.mem_univ, and_true,
          G.mem_outN]
        rfl
      rw [hset, Finset.card_sigma]
      simp
    rw [hout_card]
    refine Nat.ceil_le.2 ?_
    rw [Nat.cast_sum]
    have hsum_le : ∑ y ∈ G.outN {u}, ((K : ℝ) * w y - 1) ≤ ∑ y ∈ G.outN {u}, (M y : ℝ) :=
      Finset.sum_le_sum fun y _ => le_of_lt (hM_gt y)
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_le
    have hcard_le : ((G.outN {u}).card : ℝ) ≤ (nV : ℝ) := by
      exact_mod_cast Finset.card_le_univ (G.outN {u})
    have hKr_le : (K : ℝ) * r ≤ (K : ℝ) * wOutDeg G w u :=
      mul_le_mul_of_nonneg_left (hdeg u) (Nat.cast_nonneg K)
    unfold wOutDeg wSet at hKr_le
    linarith
  let e : Fin N ≃ W_typ := (Fintype.equivFin W_typ).symm
  let H : Digraph (Fin N) := G_blow.comap e
  have hdeg_H : ∀ x : Fin N, R ≤ outDeg H x := by
    intro x
    rw [outDeg_comap_equiv]
    exact hdeg_blow (e x)
  have hQH : QFree H q := (qFree_comap_equiv G_blow e q).2 hQ_blow
  have hbound := hunw N R q H hN_pos hR_ge1 hdeg_H hQH
  have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
  have hden_pos : (0 : ℝ) < (K : ℝ) * r - (nV : ℝ) := by linarith
  have hfrac : (N : ℝ) / (R : ℝ) ≤ totalWeight w / r + ε := by
    calc
      (N : ℝ) / (R : ℝ) ≤ ((K : ℝ) * totalWeight w) / ((K : ℝ) * r - (nV : ℝ)) :=
        div_le_div₀ (by positivity) hN_le hden_pos hR_ge_real
      _ ≤ totalWeight w / r + ε := by
        rw [div_le_iff₀ hden_pos]
        have : (totalWeight w / r + ε) * ((K : ℝ) * r - (nV : ℝ)) =
            (K : ℝ) * totalWeight w +
              (ε * r * ((K : ℝ) * r - (nV : ℝ)) - (nV : ℝ) * totalWeight w) / r := by
          field_simp; ring
        rw [this]
        have hpos_num : 0 ≤ (ε * r * ((K : ℝ) * r - (nV : ℝ)) - (nV : ℝ) * totalWeight w) / r :=
          div_nonneg (by linarith) (le_of_lt hr)
        linarith
  linarith

end WeightedContraction

/-! ## Section 6: Multi-Layer Powers and Shell-Contraction Bridges to `DATG.Core.GaloisResidual` -/

section GaloisBridges

variable {V : Type*} [Fintype V]

/-- The `t`-th directed distance power `G^{(t)}` of `G`: `u → v` iff `1 ≤ dirDist G u v ≤ t`. -/
noncomputable def digraphPower (G : Digraph V) (t : ℕ) : Digraph V where
  adj u v := 1 ≤ dirDist G u v ∧ dirDist G u v ≤ (t : ℕ∞)
  loopless := by
    intro v ⟨h1, _⟩
    rw [dirDist_self] at h1
    exact absurd h1 (by simp)

omit [Fintype V] in
lemma digraphPower_walk_to_walk (G : Digraph V) {t m : ℕ} {u v : V}
    (hw : HasDirWalk (digraphPower G t) u v m) :
    ∃ ℓ : ℕ, m ≤ ℓ ∧ ℓ ≤ m * t ∧ HasDirWalk G u v ℓ := by
  induction m generalizing u with
  | zero =>
    change u = v at hw
    exact ⟨0, le_rfl, by simp, hw⟩
  | succ m ih =>
    rcases hw with ⟨x, ⟨h1, hle⟩, hxv⟩
    rcases ih hxv with ⟨ℓ₂, hm₂, hle₂, hw₂⟩
    cases hd : dirDist G u x with
    | top =>
      rw [hd] at hle
      simp at hle
    | coe d =>
      rw [hd] at h1 hle
      have hd1 : 1 ≤ d := by exact_mod_cast h1
      have hdt : d ≤ t := by exact_mod_cast hle
      have hw₁ : HasDirWalk G u x d := ((dirDist_eq_coe_iff G).1 hd).1
      refine ⟨d + ℓ₂, by omega, ?_, hasDirWalk_trans G hw₁ hw₂⟩
      have : (m + 1) * t = t + m * t := by ring
      omega

omit [Fintype V] in
lemma digraphPower_adj_iff (G : Digraph V) (t : ℕ) (u v : V) :
    (digraphPower G t).adj u v ↔ u ≠ v ∧ ReachLe G t u v := by
  simp only [digraphPower, ← dirDist_le_coe_iff]
  constructor
  · rintro ⟨h1, hle⟩
    refine ⟨?_, hle⟩
    rintro rfl
    rw [dirDist_self] at h1
    exact absurd h1 (by simp)
  · rintro ⟨hne, hle⟩
    refine ⟨?_, hle⟩
    cases hd : dirDist G u v with
    | top => simp
    | coe d =>
      have hd0 : d ≠ 0 := by
        rintro rfl
        exact hne ((dirDist_eq_zero_iff G u v).1 hd)
      exact_mod_cast (show 1 ≤ d by omega)

omit [Fintype V] in
/-- **Hypothesis-Free Power-Girth Law:**
If `G` has no directed cycle of length `≤ q` and `s * t ≤ q`, then the `t`-th directed distance
power `digraphPower G t` has no directed cycle of length `≤ s` (no `1 ≤ t` or `1 ≤ s` assumption
needed). -/
theorem digraphPower_qFree_of_mul_le (G : Digraph V) {q s t : ℕ}
    (hQ : QFree G q) (hst : s * t ≤ q) :
    QFree (digraphPower G t) s := by
  intro m hm1 hms ⟨v, hcyc⟩
  rcases digraphPower_walk_to_walk G hcyc with ⟨ℓ, hℓ1, hℓle, hwalk⟩
  have hmt : m * t ≤ s * t := Nat.mul_le_mul_right t hms
  exact hQ ℓ (by omega) (by omega) ⟨v, hwalk⟩

omit [Fintype V] in
/-- Quotient form of the Power-Girth Law (no `1 ≤ t` hypothesis required):
`QFree G q → QFree (digraphPower G t) (q / t)`. -/
theorem digraphPower_qFree_div (G : Digraph V) {q t : ℕ} (hQ : QFree G q) :
    QFree (digraphPower G t) (q / t) :=
  digraphPower_qFree_of_mul_le G hQ (Nat.div_mul_le_self q t)

omit [Fintype V] in
/-- If `G` has no directed cycle of length `≤ q`, then `digraphPower G t` (`1 ≤ t`) has no
directed cycle of length `≤ q / t` (backward-compatible wrapper for `digraphPower_qFree_div`). -/
theorem digraphPower_qFree (G : Digraph V) {q t : ℕ} (hQ : QFree G q) (_ht : 1 ≤ t) :
    QFree (digraphPower G t) (q / t) :=
  digraphPower_qFree_div G hQ

omit [Fintype V] in
/-- Orientation inheritance of the `t`-th power without a positivity assumption on `t`:
`2 * t ≤ q → QFree G q → IsOriented (digraphPower G t)`. -/
theorem digraphPower_isOriented_of_two_mul_le (G : Digraph V) {q t : ℕ}
    (hQ : QFree G q) (h2t : 2 * t ≤ q) : IsOriented (digraphPower G t) :=
  (qFree_two_iff_isOriented _).1 (digraphPower_qFree_of_mul_le G hQ h2t)

omit [Fintype V] in
lemma digraphPower_isOriented (G : Digraph V) {q t : ℕ} (hQ : QFree G q)
    (_ht : 1 ≤ t) (h2t : 2 * t ≤ q) : IsOriented (digraphPower G t) :=
  digraphPower_isOriented_of_two_mul_le G hQ h2t

lemma digraphPower_outN_eq (G : Digraph V) (u : V) (t : ℕ) :
    (digraphPower G t).outN {u} = outBall G u t \ {u} := by
  ext v
  simp only [Digraph.mem_outN, Finset.mem_singleton, exists_eq_left,
    Finset.mem_sdiff, mem_outBall, digraphPower]
  constructor
  · rintro ⟨h1, hle⟩
    refine ⟨hle, ?_⟩
    rintro rfl
    rw [dirDist_self] at h1
    exact absurd h1 (by simp)
  · rintro ⟨hle, hne⟩
    refine ⟨?_, hle⟩
    cases hd : dirDist G u v with
    | top => simp
    | coe d =>
      have hd0 : d ≠ 0 := by
        rintro rfl
        exact hne ((dirDist_eq_zero_iff G u v).1 hd).symm
      exact_mod_cast (show 1 ≤ d by omega)

lemma digraphPower_secondOutN_eq (G : Digraph V) (u : V) {t : ℕ} (ht : 1 ≤ t) :
    secondOutN (digraphPower G t) u = outBall G u (2 * t) \ outBall G u t := by
  ext v
  simp only [mem_secondOutN, Finset.mem_sdiff, mem_outBall, digraphPower]
  constructor
  · rintro ⟨hne, hnot1, x, ⟨_, hux⟩, _, hxv⟩
    refine ⟨?_, ?_⟩
    · have htri := dirDist_triangle G u x v
      have hadd : dirDist G u x + dirDist G x v ≤ (t : ℕ∞) + (t : ℕ∞) := add_le_add hux hxv
      have h2 : (t : ℕ∞) + (t : ℕ∞) = ((2 * t : ℕ) : ℕ∞) := by
        have : t + t = 2 * t := by omega
        exact_mod_cast this
      exact le_trans htri (h2 ▸ hadd)
    · intro huv
      apply hnot1
      refine ⟨?_, huv⟩
      cases hd : dirDist G u v with
      | top => simp
      | coe d =>
        have hd0 : d ≠ 0 := by
          rintro rfl
          exact hne ((dirDist_eq_zero_iff G u v).1 hd).symm
        exact_mod_cast (show 1 ≤ d by omega)
  · rintro ⟨h2t, hnot_t⟩
    have hne : v ≠ u := by
      rintro rfl
      exact hnot_t (by rw [dirDist_self]; exact zero_le)
    refine ⟨hne, fun h => hnot_t h.2, ?_⟩
    cases hd : dirDist G u v with
    | top =>
      rw [hd, top_le_iff] at h2t
      exact False.elim (ENat.natCast_ne_top (2 * t) h2t)
    | coe d =>
      rw [hd] at h2t hnot_t
      have hd_le : d ≤ 2 * t := by exact_mod_cast h2t
      have hd_gt : t < d := by
        by_contra hle; push Not at hle
        exact hnot_t (by exact_mod_cast hle)
      have hwalk : HasDirWalk G u v d := ((dirDist_eq_coe_iff G).1 hd).1
      have hsplit : ∀ (a b : V) (m₁ m₂ : ℕ), HasDirWalk G a b (m₁ + m₂) →
          ∃ x : V, HasDirWalk G a x m₁ ∧ HasDirWalk G x b m₂ := by
        intro a b m₁ m₂
        induction m₁ generalizing a with
        | zero =>
          intro h; exact ⟨a, rfl, by simpa using h⟩
        | succ m₁ ih =>
          intro h
          rw [Nat.succ_add] at h
          rcases h with ⟨z, haz, hzb⟩
          rcases ih z hzb with ⟨x, hzx, hxb⟩
          exact ⟨x, ⟨z, haz, hzx⟩, hxb⟩
      have hdeq : t + (d - t) = d := by omega
      have hwalk' : HasDirWalk G u v (t + (d - t)) := by rwa [hdeq]
      rcases hsplit u v t (d - t) hwalk' with ⟨x, hux, hxv⟩
      have hux_le : dirDist G u x ≤ (t : ℕ∞) := dirDist_le_of_hasDirWalk G hux
      have hxv_le : dirDist G x v ≤ ((d - t : ℕ) : ℕ∞) := dirDist_le_of_hasDirWalk G hxv
      have hux_ge : 1 ≤ dirDist G u x := by
        by_contra hlt
        have hux0 : dirDist G u x = 0 := by
          cases h : dirDist G u x with
          | top => rw [h] at hlt; simp at hlt
          | coe k =>
            rw [h] at hlt
            have hk : ¬ 1 ≤ k := fun h1 => hlt (by exact_mod_cast h1)
            have hk0 : k = 0 := by omega
            exact congrArg (Nat.cast : ℕ → ℕ∞) hk0
        have hxu : u = x := (dirDist_eq_zero_iff G u x).1 hux0
        subst hxu
        have : dirDist G u v ≤ ((d - t : ℕ) : ℕ∞) := hxv_le
        rw [hd] at this
        have : d ≤ d - t := by exact_mod_cast this
        omega
      have hxv_ge : 1 ≤ dirDist G x v := by
        by_contra hlt
        have hxv0 : dirDist G x v = 0 := by
          cases h : dirDist G x v with
          | top => rw [h] at hlt; simp at hlt
          | coe k =>
            rw [h] at hlt
            have hk : ¬ 1 ≤ k := fun h1 => hlt (by exact_mod_cast h1)
            have hk0 : k = 0 := by omega
            exact congrArg (Nat.cast : ℕ → ℕ∞) hk0
        have hxv_eq : x = v := (dirDist_eq_zero_iff G x v).1 hxv0
        subst hxv_eq
        rw [hd] at hux_le
        exact hnot_t hux_le
      exact ⟨x, ⟨hux_ge, hux_le⟩, hxv_ge,
        le_trans hxv_le (by exact_mod_cast (show d - t ≤ t by omega))⟩

/-- **2-Step Weighted Layer Expansion Bridge (to `DATG.Core.GaloisResidual`):**
In any nonempty finite `QFree G 2` (oriented) digraph with nonnegative real vertex weights `w`,
there exists a vertex `u` with `w(outLayer G u 1) ≤ w(outLayer G u 2)`. -/
theorem exists_real_weighted_outLayer_two_ge_one [Nonempty V] (G : Digraph V)
    (hQ2 : QFree G 2) {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ u : V, wSet w (outLayer G u 1) ≤ wSet w (outLayer G u 2) := by
  have hO : IsOriented G := (qFree_two_iff_isOriented G).1 hQ2
  rcases exists_real_weighted_secondOutN_ge_outN (G := G) hO hw with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  have h1 : outLayer G u 1 = G.outN {u} := outLayer_one G u
  have h2 : outLayer G u 2 = secondOutN G u := by
    have hpow := digraphPower_secondOutN_eq G u (t := 1) le_rfl
    have hG1 : digraphPower G 1 = G := by
      apply Digraph.ext
      intro x y
      simp only [digraphPower]
      constructor
      · rintro ⟨h1, hle⟩
        exact (dirDist_eq_one_iff G x y).1 (le_antisymm hle h1)
      · intro hxy
        rw [(dirDist_eq_one_iff G x y).2 hxy]
        exact ⟨le_rfl, le_rfl⟩
    rw [hG1] at hpow
    rw [hpow]
    ext y
    simp only [mem_outLayer, Finset.mem_sdiff, mem_outBall]
    constructor
    · intro hy2
      rw [hy2]
      refine ⟨by norm_num, ?_⟩
      intro hle
      have : (2 : ℕ) ≤ 1 := by exact_mod_cast hle
      omega
    · rintro ⟨h2, hnot1⟩
      cases hd : dirDist G u y with
      | top => rw [hd] at h2; simp at h2
      | coe k =>
        rw [hd] at h2 hnot1
        have hk2 : k ≤ 2 := by exact_mod_cast h2
        have hk1 : ¬ k ≤ 1 := fun h => hnot1 (by exact_mod_cast h)
        have : k = 2 := by omega
        exact congrArg (Nat.cast : ℕ → ℕ∞) this
  rw [h1, h2]
  exact hu

/-- **Multi-Layer `t`-Step Weighted Ball Doubling Theorem (Bridge to `GaloisResidual`):**
In any nonempty finite `QFree G q` digraph with nonnegative real vertex weights `w`, for EVERY
step radius `t ≥ 1` with `2 * t ≤ q`, there exists a vertex `u` such that
`w(outBall G u t \ {u}) ≤ w(outBall G u (2 * t) \ outBall G u t)`, equivalently
`2 * w(outBall G u t \ {u}) ≤ w(outBall G u (2 * t) \ {u})`. -/
theorem exists_real_weighted_kStep_ball_doubling [Nonempty V] (G : Digraph V)
    {q t : ℕ} (hQ : QFree G q) (ht : 1 ≤ t) (h2t : 2 * t ≤ q)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∃ u : V,
      wSet w (outBall G u t \ {u}) ≤ wSet w (outBall G u (2 * t) \ outBall G u t) ∧
      2 * wSet w (outBall G u t \ {u}) ≤ wSet w (outBall G u (2 * t) \ {u}) := by
  have hO : IsOriented (digraphPower G t) := digraphPower_isOriented G hQ ht h2t
  rcases exists_real_weighted_secondOutN_ge_outN (G := digraphPower G t) hO hw with ⟨u, hu⟩
  rw [digraphPower_outN_eq G u t, digraphPower_secondOutN_eq G u ht] at hu
  refine ⟨u, hu, ?_⟩
  have hdisj : Disjoint (outBall G u t \ {u}) (outBall G u (2 * t) \ outBall G u t) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    exact (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1
  have hunion :
      (outBall G u t \ {u}) ∪ (outBall G u (2 * t) \ outBall G u t) =
        outBall G u (2 * t) \ {u} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro (⟨h1, hne⟩ | ⟨h2, hnot⟩)
      · exact ⟨outBall_mono G u (by omega) h1, hne⟩
      · refine ⟨h2, ?_⟩
        intro hxu
        subst hxu
        exact hnot (self_mem_outBall G x t)
    · rintro ⟨h2, hne⟩
      by_cases h1 : x ∈ outBall G u t
      · exact Or.inl ⟨h1, hne⟩
      · exact Or.inr ⟨h2, h1⟩
  have hsum :
      wSet w (outBall G u (2 * t) \ {u}) =
        wSet w (outBall G u t \ {u}) + wSet w (outBall G u (2 * t) \ outBall G u t) := by
    unfold wSet
    rw [← hunion, Finset.sum_union hdisj]
  unfold wSet at hsum ⊢
  linarith

/-- **All-`q` Weighted Shell-Contraction Bridge (to `DATG.Core.GaloisResidual`):**
Directly connects `outBall`, `outLayer`, and `NoShortDirCycle` to
`DATG.Core.GaloisResidual.allQ_weighted_shell_contraction`: in any nonempty finite `QFree G q`
digraph (`2 ≤ q`) with `ℕ`-weights `w`, either some vertex `u` satisfies
`(q - 1) * ∑ x ∈ outLayer G u 1, w x ≤ ∑ x ∈ outBall G u q \ outBall G u 1, w x`,
or there exists a positive-indegree `QFree G' q` digraph `G'` on `Fin n` (`0 < n`) and weight
`w'` such that EVERY nonempty proper subset `S` satisfies strict `q`-reach-boundary contraction
`∑ x ∈ reachBall G' q S \ closedOut G' S, w' x < (q - 1) * weightedExpansion G' w' S`. -/
theorem weighted_outBall_shell_contraction_bridge [Nonempty V] (G : Digraph V)
    {q : ℕ} (hq : 2 ≤ q) (hQ : QFree G q) (w : V → ℕ) :
    (∃ u : V, (q - 1) * ∑ x ∈ outLayer G u 1, w x ≤
        ∑ x ∈ outBall G u q \ outBall G u 1, w x) ∨
      ∃ (n : ℕ) (_ : 0 < n) (G' : Digraph (Fin n)) (w' : Fin n → ℕ),
        QFree G' q ∧ (∀ v : Fin n, ∃ u : Fin n, G'.adj u v) ∧
        ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
          ∑ y ∈ reachBall G' q S \ closedOut G' S, w' y <
            (q - 1) * weightedExpansion G' w' S := by
  by_cases hgood :
      ∃ u : V, (q - 1) * ∑ x ∈ outLayer G u 1, w x ≤
        ∑ x ∈ outBall G u q \ outBall G u 1, w x
  · exact Or.inl hgood
  · right
    have hce : WeightedQCounterexample G q w := by
      intro u
      push Not at hgood
      have hu := hgood u
      rwa [outLayer_one, outBall_sdiff_one_eq_qOutShell] at hu
    exact allQ_weighted_shell_contraction hq hQ hce

/-! ### Layered-Power Degree-Inheritance Framework -/

/-- Exact out-degree of `u` in `digraphPower G t`: equals the punctured `t`-out-ball cardinality
`|B_t^+(u) \ {u}|`. -/
lemma digraphPower_outDeg_eq (G : Digraph V) (u : V) (t : ℕ) :
    outDeg (digraphPower G t) u = (outBall G u t \ {u}).card := by
  unfold outDeg
  rw [digraphPower_outN_eq]

/-- Equivalent form `outDeg (digraphPower G t) u = |B_t^+(u)| - 1`. -/
lemma digraphPower_outDeg_eq_sub_one (G : Digraph V) (u : V) (t : ℕ) :
    outDeg (digraphPower G t) u = (outBall G u t).card - 1 := by
  rw [digraphPower_outDeg_eq, Finset.card_sdiff_of_subset
    (Finset.singleton_subset_iff.2 (self_mem_outBall G u t)), Finset.card_singleton]

/-- Exact sum of out-degrees in `digraphPower G t` (for average-out-degree inheritance). -/
lemma digraphPower_sum_outDeg_eq (G : Digraph V) (t : ℕ) :
    ∑ u : V, outDeg (digraphPower G t) u = ∑ u : V, (outBall G u t \ {u}).card :=
  Finset.sum_congr rfl fun u _ => digraphPower_outDeg_eq G u t

/-- Weighted out-degree of `u` in `digraphPower G t`: equals `w(B_t^+(u) \ {u})`. -/
lemma digraphPower_wOutDeg_eq (G : Digraph V) (w : V → ℝ) (u : V) (t : ℕ) :
    wOutDeg (digraphPower G t) w u = wSet w (outBall G u t \ {u}) := by
  unfold wOutDeg
  rw [digraphPower_outN_eq]

/-- Minimum punctured `t`-out-ball size `r_t(G) = min_v |B_t^+(v) \ {v}|` on nonempty digraphs. -/
noncomputable def minPuncturedOutBallCard [Nonempty V] (G : Digraph V) (t : ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty fun u : V => (outBall G u t \ {u}).card

lemma minPuncturedOutBallCard_le [Nonempty V] (G : Digraph V) (t : ℕ) (u : V) :
    minPuncturedOutBallCard G t ≤ (outBall G u t \ {u}).card :=
  Finset.inf'_le (fun v : V => (outBall G v t \ {v}).card) (Finset.mem_univ u)

lemma minPuncturedOutBallCard_le_outDeg [Nonempty V] (G : Digraph V) (t : ℕ) (u : V) :
    minPuncturedOutBallCard G t ≤ outDeg (digraphPower G t) u := by
  rw [digraphPower_outDeg_eq]
  exact minPuncturedOutBallCard_le G t u

lemma exists_eq_minPuncturedOutBallCard [Nonempty V] (G : Digraph V) (t : ℕ) :
    ∃ u : V, (outBall G u t \ {u}).card = minPuncturedOutBallCard G t := by
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun v : V => (outBall G v t \ {v}).card)
  exact ⟨u, hu.symm⟩

/-- **General Layered-Power Degree-Inheritance Lemma:**
If `G` is `QFree G q`, `s * t ≤ q`, and every vertex has punctured `t`-out-ball of size at least
`r`, then `digraphPower G t` is `QFree s` with minimum out-degree at least `r`, and consequently
inherits ANY girth–out-degree bound `P s r |V|` valid for all `QFree s` digraphs on `V`. -/
theorem layered_power_degree_inheritance (G : Digraph V) {q s t r : ℕ}
    (hQ : QFree G q) (hst : s * t ≤ q)
    (hball : ∀ u : V, r ≤ (outBall G u t \ {u}).card)
    {P : ℕ → ℕ → ℕ → Prop}
    (hbound : ∀ H : Digraph V, QFree H s → (∀ u : V, r ≤ outDeg H u) →
      P s r (Fintype.card V)) :
    P s r (Fintype.card V) :=
  hbound (digraphPower G t) (digraphPower_qFree_of_mul_le G hQ hst)
    (fun u => (digraphPower_outDeg_eq G u t).symm ▸ hball u)

/-- **Quotient-Radius Specialization (`s = q / t`, `r = r_t(G)`):**
Every nonempty `QFree G q` digraph immediately inherits any girth–out-degree bound `P (q / t) r_t |V|`
at radius `t`, where `r_t = min_v |B_t^+(v) \ {v}|`. -/
theorem layered_power_minBall_inheritance [Nonempty V] (G : Digraph V) {q t : ℕ}
    (hQ : QFree G q) {P : ℕ → ℕ → ℕ → Prop}
    (hbound : ∀ H : Digraph V, QFree H (q / t) →
      (∀ u : V, minPuncturedOutBallCard G t ≤ outDeg H u) →
      P (q / t) (minPuncturedOutBallCard G t) (Fintype.card V)) :
    P (q / t) (minPuncturedOutBallCard G t) (Fintype.card V) :=
  layered_power_degree_inheritance G hQ (Nat.div_mul_le_self q t)
    (minPuncturedOutBallCard_le G t) hbound

/-- **Average-Out-Degree Layered-Power Inheritance Lemma:**
If `G` is `QFree G q` and `s * t ≤ q`, then `digraphPower G t` inherits any girth–total-out-degree
bound `P s (∑_u |B_t^+(u) \ {u}|) |V|` valid for all `QFree s` digraphs on `V`. -/
theorem layered_power_avgOutDeg_inheritance (G : Digraph V) {q s t : ℕ}
    (hQ : QFree G q) (hst : s * t ≤ q)
    {P : ℕ → ℕ → ℕ → Prop}
    (hbound : ∀ H : Digraph V, QFree H s → P s (∑ u : V, outDeg H u) (Fintype.card V)) :
    P s (∑ u : V, (outBall G u t \ {u}).card) (Fintype.card V) := by
  rw [← digraphPower_sum_outDeg_eq G t]
  exact hbound (digraphPower G t) (digraphPower_qFree_of_mul_le G hQ hst)

end GaloisBridges

end DATG.Core.LayeredGirth

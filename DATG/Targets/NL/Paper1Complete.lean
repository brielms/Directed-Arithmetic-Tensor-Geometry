/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.HoleRotation
import DATG.Core.DirectedTreewidth
import DATG.Core.PlanarDuality
import DATG.Core.Coverage
import DATG.Targets.Tuza
import DATG.Targets.NL.PartialFourTrees
import Mathlib.Tactic

/-!
# DATG.Targets.NL.Paper1Complete — Remaining Analytic Theorems of Paper 1

Lean 4.35 certification of the analytic theorems of Paper 1 (`tab:audit`) plus Astra #121 upgrades:

1. **Ear-Attachable (including Outerplanar) `QFree(q)` Fractional Dichromatic Bound (`Paper 1 Thm 4.1(1)`):**
   - `IsEarAttachable` (with backward-compatible alias `IsOuterplanar`): inductive ear-attachable
     block-tree class containing all outerplanar graphs (and strictly larger, e.g. `K_{2,3} + ab`).
   - `earAttachable_qFree_hasUniformIndepFVS` & `earAttachable_qFree_vecChiF_le` (and legacy
     aliases `outerplanar_qFree_hasUniformIndepFVS` & `outerplanar_qFree_vecChiF_le`):
     Every finite ear-attachable digraph `D ∈ QFree(q)` (`q ≥ 2`, no directed cycle of length `≤ q`)
     admits an explicit probability distribution on independent feedback vertex sets with exact
     uniform marginal `1 / (q + 1)`, yielding `HasRandomDAG D (q / (q + 1))` and
     `D.HasFracAcyclicCover ((q + 1) / q)`.
2. **Exact `Ldim(O_D) ≤ 1` Classification & `vecChi ≤ 2` (`Paper 1 Thm 5.1`):**
   - `ldimLeOne_iff_freq_extreme`, `ldimLeOne_of_opidxLeOne`,
     `not_ldimLeOne_arbitrary_sources_counterexample`,
     `ldim_le_one_classification`, `ldim_le_one_two_dicolorable`, `opidx_le_one_two_dicolorable`.
3. **Planar `ν_{C₃} ≤ 3 ⇒ vecChiF ≤ 119 / 48` (`Astra #115 §2.2`, `Paper 1 Thm 5.1(2)(c)`):**
   - Pure-logic 6-vertex connected 4-DAG lemma (`sixVert_threeCoverArcs_exists_connected_fourDAG`,
     replacing the 435,185-case exhaustive check!) and `planar_nuC3_le_three_vecChiF_le_119_48`.
4. **`RingC4(2m)` Explicit Planar Triangulation Refutation (`Helium B6 Thm 2.2`):**
   - Concrete genus-0 simple 3-colorable planar triangulation `ringC4Map m` (`n = 8m + 2`,
     `E = 24m`, `F = 16m`, exact Eulerian partition into `4m` bichromatic `C₄`s + `m` bichromatic
     `C₈`s) and `ringC4_refutes_two_color_uniform` proving `P ≥ 5k / (8k + 4)` and
     `(3 - P) / 6 < 2 / 5` for every even `k = 2m ≥ 14` (attaining `≤ 139 / 348 < 2 / 5` at
     `k = 14, n = 58`).
5. **Sharp Order-`≤ 5` Fractional Dichromatic Bound `7 / 4` & Order-`6` `QR₇ - 0` Rigidity
   (`Astra #121 §1.3 #1`):**
   - `T5Star` (`C₃[1, C₃, 1]` on `Fin 5`) with `T5Star_vecChiF_eq_seven_fourths` (`vecChiF = 7 / 4`),
     explicit primal cover (`7/4`) and dual witness `(2, 1, 1, 1, 2)`, and `C₃`-lex isomorphism.
   - `oriented_card_le_five_vecChiF_le_seven_fourths`: sharp universal bound `vecChiF D ≤ 7 / 4 < 2`
     for every oriented graph on `≤ 5` vertices.
   - `QR7Minus0` on `Fin 6` with `QR7Minus0_vecChiF_eq_two` and `oriented_card_six_rigidity`:
     every oriented graph on `6` vertices has `vecChiF D ≤ 2`, with `vecChiF D = 2` iff `D ≃ QR₇ - 0`
     (and `vecChiF D ≤ 17 / 9 < 2` otherwise).
-/

namespace DATG.Targets.NL.Paper1Complete

open DATG.Core.HoleRotation
open DATG.Core.DirectedTreewidth
open DATG.Core.PlanarDuality
open DATG.Core.TotalUnimodularity
open DATG.Targets.Tuza
open DATG.Targets.NL.PartialFourTrees
open scoped BigOperators Classical

/-! ## Shared Acyclicity & Simple-Cycle Helpers -/

section CycleHelpers

/-- Extract a vertex-simple (`Nodup`) chain from reflexive-transitive reachability. -/
private lemma exists_simple_chain {V : Type*} [DecidableEq V] {R : V → V → Prop}
    {u v : V} (h : Relation.ReflTransGen R u v) :
    ∃ L : List V, L.Nodup ∧ L.head? = some u ∧ L.getLast? = some v ∧ L.IsChain R := by
  induction h with
  | refl =>
    exact ⟨[u], List.nodup_singleton u, rfl, rfl, List.isChain_singleton u⟩
  | @tail w z _ hwz ih =>
    obtain ⟨L, hnd, hhead, hlast, hch⟩ := ih
    by_cases hz : z ∈ L
    · obtain ⟨L₁, L₂, rfl⟩ := List.append_of_mem hz
      refine ⟨L₁ ++ [z], ?_, ?_, List.getLast?_concat, ?_⟩
      · have hsub : List.Sublist (L₁ ++ [z]) (L₁ ++ z :: L₂) := by
          rw [show L₁ ++ z :: L₂ = (L₁ ++ [z]) ++ L₂ by simp [List.append_assoc]]
          exact List.sublist_append_left (L₁ ++ [z]) L₂
        exact hnd.sublist hsub
      · cases L₁ with
        | nil => simpa using hhead
        | cons a t => simpa using hhead
      · have hch' : ((L₁ ++ [z]) ++ L₂).IsChain R := by simpa [List.append_assoc] using hch
        exact (List.isChain_append.mp hch').1
    · refine ⟨L ++ [z], ?_, ?_, List.getLast?_concat, ?_⟩
      · rw [List.nodup_append]
        refine ⟨hnd, List.nodup_singleton z, fun x hx y hy heq => ?_⟩
        rw [List.mem_singleton.mp hy] at heq
        exact hz (heq ▸ hx)
      · cases L with
        | nil => simp at hhead
        | cons a t => simpa using hhead
      · rw [List.isChain_append]
        refine ⟨hch, List.isChain_singleton z, fun a ha b hb => ?_⟩
        have ha' : a = w := Option.some.inj (ha.symm.trans hlast)
        have hb' : b = z := Option.some.inj (hb.symm.trans rfl)
        rw [ha', hb']; exact hwz

/-- Every non-acyclic subset `A` of a loopless digraph contains a vertex-simple (`Nodup`)
directed cycle of length `≥ 2`. -/
lemma exists_simple_dicycle_of_not_isAcyclic {V : Type*} [DecidableEq V]
    {D : Digraph V} {A : Finset V} (hnot : ¬ D.IsAcyclic A) :
    ∃ L : List V, 2 ≤ L.length ∧ L.Nodup ∧ (∀ x ∈ L, x ∈ A) ∧
      ∀ i : Fin L.length,
        D.adj (L[i.1]'i.2) (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega)))) := by
  unfold Digraph.IsAcyclic at hnot
  push Not at hnot
  obtain ⟨v, hv⟩ := hnot
  cases hv with
  | single hvv => exact absurd hvv.2.2 (D.loopless v)
  | @tail w _ hvw hwv =>
  obtain ⟨L, hnd, hhead, hlast, hch⟩ := exists_simple_chain (Relation.TransGen.to_reflTransGen hvw)
  have hne_vw : v ≠ w := fun h => D.loopless v (h ▸ hwv.2.2)
  have hne_nil : L ≠ [] := fun h => by rw [h] at hhead; simp at hhead
  have hlen2 : 2 ≤ L.length := by
    by_contra hlt
    have h1 : L.length = 1 := by
      have hpos : 0 < L.length := List.length_pos_of_ne_nil hne_nil
      omega
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp h1
    simp only [List.head?_cons, Option.some.injEq, List.getLast?_singleton] at hhead hlast
    exact hne_vw (hhead.symm.trans hlast)
  have hmemA : ∀ x ∈ L, x ∈ A := by
    intro x hx
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
    by_cases h0 : idx = 0
    · subst h0
      exact ((List.isChain_iff_getElem.mp hch) 0 (by omega)).1
    · have hst := (List.isChain_iff_getElem.mp hch) (idx - 1) (by omega)
      have heq : L[idx - 1 + 1]'(by omega) = L[idx]'hidx := by congr 1; omega
      rw [← heq]; exact hst.2.1
  have hL0 : L[0]'(by omega) = v := by
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hhead
    simp [ht]
  have hLlast : L[L.length - 1]'(by omega) = w := by
    have hgl : L.getLast hne_nil = w := by
      rw [List.getLast?_eq_some_getLast hne_nil] at hlast
      exact Option.some.inj hlast
    rw [← List.getLast_eq_getElem hne_nil]; exact hgl
  refine ⟨L, hlen2, hnd, hmemA, fun i => ?_⟩
  by_cases hlt : i.1 + 1 < L.length
  · have hmod : (i.1 + 1) % L.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
    have heq : L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[i.1 + 1]'hlt := by
      congr 1
    rw [heq]
    exact ((List.isChain_iff_getElem.mp hch) i.1 hlt).2.2
  · have hi_last : i.1 = L.length - 1 := by omega
    have hmod : (i.1 + 1) % L.length = 0 := by rw [hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
    have h1 : L[i.1]'i.2 = w := by
      calc L[i.1]'i.2 = L[L.length - 1]'(by omega) := by congr 1
        _ = w := hLlast
    have h2 : L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = v := by
      calc L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by congr 1
        _ = v := hL0
    rw [h1, h2]
    exact hwv.2.2

/-- Every directed cycle inside `A` refutes `D.IsAcyclic A`. -/
lemma not_isAcyclic_of_dicycle {V : Type*} {D : Digraph V} {A : Finset V}
    (L : List V) (hlen : 1 ≤ L.length) (hmem : ∀ x ∈ L, x ∈ A)
    (hcyc : ∀ i : Fin L.length,
      D.adj (L[i.1]'i.2) (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega))))) :
    ¬ D.IsAcyclic A := by
  intro hA
  have hreach : ∀ k : ℕ, 1 ≤ k → k ≤ L.length →
      Relation.TransGen (D.stepIn A) (L[0]'(by omega)) (L[k % L.length]'(Nat.mod_lt _ (by omega))) := by
    intro k hk1 hkle
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases hk0 : k = 0
      · subst hk0
        have hstep := hcyc ⟨0, by omega⟩
        exact Relation.TransGen.single ⟨hmem _ (List.getElem_mem _), hmem _ (List.getElem_mem _), hstep⟩
      · have hprev := ih (by omega) (by omega)
        have hkm : k % L.length = k := Nat.mod_eq_of_lt (by omega)
        have hstep := hcyc ⟨k, by omega⟩
        have hprev' : Relation.TransGen (D.stepIn A) (L[0]'(by omega)) (L[k]'(by omega)) := by
          have heq : L[k % L.length]'(Nat.mod_lt _ (by omega)) = L[k]'(by omega) := by congr 1
          rwa [heq] at hprev
        exact Relation.TransGen.tail hprev' ⟨hmem _ (List.getElem_mem _), hmem _ (List.getElem_mem _), hstep⟩
  have hloop := hreach L.length hlen le_rfl
  have h0 : L[L.length % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by
    congr 1; exact Nat.mod_self L.length
  rw [h0] at hloop
  exact hA (L[0]'(by omega)) hloop

/-- Inserting a source `s` (`∀ u ∈ A, ¬ D.adj u s`) preserves acyclicity. -/
lemma isAcyclic_insert_source {V : Type*} [DecidableEq V] {D : Digraph V} {A : Finset V} (s : V)
    (hsrc : ∀ u ∈ A, ¬ D.adj u s) (hA : D.IsAcyclic A) :
    D.IsAcyclic (insert s A) := by
  intro v hv
  have hno_to_s : ∀ {x y : V}, Relation.TransGen (D.stepIn (insert s A)) x y → y ≠ s := by
    intro x y h
    induction h with
    | single hxy =>
      intro hys
      rw [hys] at hxy
      rcases Finset.mem_insert.mp hxy.1 with hxs | hxA
      · exact D.loopless s (hxs ▸ hxy.2.2)
      · exact hsrc _ hxA hxy.2.2
    | tail _ hyz _ =>
      intro hzs
      rw [hzs] at hyz
      rcases Finset.mem_insert.mp hyz.1 with hys | hyA
      · exact D.loopless s (hys ▸ hyz.2.2)
      · exact hsrc _ hyA hyz.2.2
  have hvs : v ≠ s := hno_to_s hv
  have hstay : ∀ {x y : V}, Relation.TransGen (D.stepIn (insert s A)) x y → x ≠ s →
      Relation.TransGen (D.stepIn A) x y := by
    intro x y h hxne
    induction h with
    | single hxy =>
      have hyne : _ ≠ s := hno_to_s (Relation.TransGen.single hxy)
      exact Relation.TransGen.single
        ⟨(Finset.mem_insert.mp hxy.1).resolve_left hxne,
         (Finset.mem_insert.mp hxy.2.1).resolve_left hyne, hxy.2.2⟩
    | @tail b c hab hbc ih =>
      have hbne : b ≠ s := hno_to_s hab
      have hcne : c ≠ s := hno_to_s (Relation.TransGen.single hbc)
      exact Relation.TransGen.tail ih
        ⟨(Finset.mem_insert.mp hbc.1).resolve_left hbne,
         (Finset.mem_insert.mp hbc.2.1).resolve_left hcne, hbc.2.2⟩
  exact hA v (hstay hv hvs)

/-- Dual source lemma: inserting a sink preserves acyclicity. -/
lemma isAcyclic_insert_sink {V : Type*} [DecidableEq V] {D : Digraph V} {A : Finset V} (t : V)
    (hsnk : ∀ u ∈ A, ¬ D.adj t u) (hA : D.IsAcyclic A) :
    D.IsAcyclic (insert t A) := by
  rw [← Digraph.isAcyclic_rev_iff] at hA ⊢
  exact isAcyclic_insert_source (D := D.rev) t hsnk hA

/-- Every finite nonempty acyclic vertex subset has a sink. -/
lemma exists_sink_of_isAcyclic {V : Type*} [DecidableEq V] {D : Digraph V} {A : Finset V}
    (hne : A.Nonempty) (hA : D.IsAcyclic A) :
    ∃ t ∈ A, ∀ u ∈ A, ¬ D.adj t u := by
  by_contra hno
  push Not at hno
  have hstep : ∀ v ∈ A, ∃ u ∈ A, D.adj v u := hno
  obtain ⟨v₀, hv₀⟩ := hne
  let f : ℕ → V := fun n => Nat.rec v₀ (fun _ prev =>
    if h : prev ∈ A then (hstep prev h).choose else v₀) n
  have hf_mem : ∀ n : ℕ, f n ∈ A := fun n => by
    induction n with
    | zero => exact hv₀
    | succ n ih =>
      change (if h : f n ∈ A then (hstep (f n) h).choose else v₀) ∈ A
      rw [dite_eq_left ih]
      exact (hstep (f n) ih).choose_spec.1
  have hf_adj : ∀ n : ℕ, D.adj (f n) (f (n + 1)) := fun n => by
    change D.adj (f n) (if h : f n ∈ A then (hstep (f n) h).choose else v₀)
    rw [dite_eq_left (hf_mem n)]
    exact (hstep (f n) (hf_mem n)).choose_spec.2
  have hf_reach : ∀ a b : ℕ, a < b → Relation.TransGen (D.stepIn A) (f a) (f b) := by
    intro a b hab
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases heq : a = b
      · subst heq
        exact Relation.TransGen.single ⟨hf_mem a, hf_mem (a + 1), hf_adj a⟩
      · exact Relation.TransGen.tail (ih (by omega)) ⟨hf_mem b, hf_mem (b + 1), hf_adj b⟩
  let g : Fin (A.card + 1) → {x : V // x ∈ A} := fun i => ⟨f i.1, hf_mem i.1⟩
  have hnot_inj : ¬ Function.Injective g := fun hinj => by
    have hc := Fintype.card_le_of_injective g hinj
    simp only [Fintype.card_fin, Fintype.card_coe] at hc
    omega
  rw [Function.Injective] at hnot_inj
  push Not at hnot_inj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := hnot_inj
  have hfeq : f i.1 = f j.1 := congrArg Subtype.val hij_eq
  have hval_ne : i.1 ≠ j.1 := fun h => hij_ne (Fin.ext h)
  rcases lt_or_gt_of_ne hval_ne with hlt | hgt
  · exact hA (f i.1) (hfeq ▸ hf_reach i.1 j.1 hlt)
  · exact hA (f j.1) (hfeq.symm ▸ hf_reach j.1 i.1 hgt)

/-- Every finite nonempty acyclic vertex subset has a source. -/
lemma exists_source_of_isAcyclic {V : Type*} [DecidableEq V] {D : Digraph V} {A : Finset V}
    (hne : A.Nonempty) (hA : D.IsAcyclic A) :
    ∃ s ∈ A, ∀ u ∈ A, ¬ D.adj u s := by
  rw [← Digraph.isAcyclic_rev_iff] at hA
  exact exists_sink_of_isAcyclic (D := D.rev) hne hA

end CycleHelpers

/-! ## Section 1: Outerplanar `QFree(q)` Fractional Dichromatic Bound (`Paper 1 Thm 4.1(1)`) -/

section OuterplanarQFree

/-- A digraph `D` lies in `QFree(q)` iff every vertex-simple directed cycle has length `> q`
(i.e. `≥ q + 1`). In particular, `QFree D q` for `q ≥ 2` enforces `D.IsOriented`. -/
def QFree {V : Type*} (D : Digraph V) (q : ℕ) : Prop :=
  ∀ L : List V, 1 ≤ L.length → L.Nodup →
    (∀ i : Fin L.length,
      D.adj (L[i.1]'i.2) (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega))))) →
    q < L.length

lemma qFree_isOriented {V : Type*} {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQ : QFree D q) :
    D.IsOriented := by
  intro u v huv hvu
  have hne : u ≠ v := fun h => D.loopless u (h ▸ huv)
  have hgt := hQ [u, v] (by simp) (by simp [hne]) (fun i => by
    fin_cases i
    · simpa using huv
    · simpa using hvu)
  simp at hgt; omega

lemma qFree_induce {V : Type*} {D : Digraph V} {q : ℕ} (hQ : QFree D q) (P : V → Prop) :
    QFree (D.induce P) q := by
  intro L hlen hnd hcyc
  let L' : List V := L.map Subtype.val
  have hlen' : L'.length = L.length := List.length_map _
  have hnd' : L'.Nodup := hnd.map Subtype.val_injective
  have hgt := hQ L' (hlen'.symm ▸ hlen) hnd' (fun i => by
    have hi := hcyc ⟨i.1, hlen' ▸ i.2⟩
    have h1 : L'[i.1]'i.2 = (L[i.1]'(hlen' ▸ i.2)).1 := List.getElem_map _
    have hidx : (i.1 + 1) % L'.length = (i.1 + 1) % L.length := congrArg ((i.1 + 1) % ·) hlen'
    have hlt' : (i.1 + 1) % L.length < L'.length := by
      have := Nat.mod_lt (i.1 + 1) (by omega : 0 < L.length); omega
    have h2 : L'[(i.1 + 1) % L'.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega))) =
        (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega))).1 := by
      calc L'[(i.1 + 1) % L'.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega)))
          = L'[(i.1 + 1) % L.length]'hlt' := by congr 1
        _ = (L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega))).1 := List.getElem_map _
    rw [h1, h2]; exact hi)
  omega

/-- Probability distribution `μ` on independent feedback vertex sets of `D` with exact uniform
marginal `1 / (q + 1)` at every vertex. -/
def HasUniformIndepFVS {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) (q : ℕ) : Prop :=
  ∃ μ : Finset V → ℝ,
    (∀ F : Finset V, 0 ≤ μ F) ∧
    (∑ F : Finset V, μ F = 1) ∧
    (∀ F : Finset V, 0 < μ F →
      (∀ u ∈ F, ∀ v ∈ F, ¬ D.undirAdj u v) ∧ D.IsAcyclic (Finset.univ \ F)) ∧
    (∀ v : V, ∑ F ∈ Finset.univ.filter (fun F : Finset V => v ∈ F), μ F = 1 / ((q : ℝ) + 1))

/-- Every uniform `1 / (q + 1)` independent-FVS distribution yields a random induced DAG with
marginal `q / (q + 1)` and fractional acyclic cover of weight `(q + 1) / q`. -/
theorem hasRandomDAG_of_hasUniformIndepFVS {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 1 ≤ q) (h : HasUniformIndepFVS D q) :
    HasRandomDAG D ((q : ℝ) / ((q : ℝ) + 1)) ∧
    D.HasFracAcyclicCover (((q : ℝ) + 1) / (q : ℝ)) := by
  obtain ⟨μ, hnn, hsum, hsupp, hmarg⟩ := h
  let complE : Finset V ≃ Finset V :=
    { toFun := fun S => Finset.univ \ S
      invFun := fun S => Finset.univ \ S
      left_inv := fun S => by ext x; simp
      right_inv := fun S => by ext x; simp }
  let ν : Finset V → ℝ := fun A => μ (complE A)
  have hrand : HasRandomDAG D ((q : ℝ) / ((q : ℝ) + 1)) := by
    refine ⟨ν, fun A => hnn _, fun A hpos => ⟨Finset.subset_univ A, ?_⟩, ?_, ?_⟩
    · have hA := (hsupp (complE A) hpos).2
      rwa [show Finset.univ \ complE A = A from complE.left_inv A] at hA
    · simpa [ν] using (Equiv.sum_comp complE μ).trans hsum
    · intro v _
      have hpart : (∑ A : Finset V, if v ∈ A then ν A else 0) +
          (∑ F ∈ Finset.univ.filter (fun F : Finset V => v ∈ F), μ F) = 1 := by
        rw [Finset.sum_filter]
        have hcomp : ∑ A : Finset V, (if v ∈ A then ν A else 0) =
            ∑ F : Finset V, (if v ∉ F then μ F else 0) := by
          calc ∑ A : Finset V, (if v ∈ A then μ (complE A) else 0)
              = ∑ A : Finset V, (if v ∉ complE A then μ (complE A) else 0) :=
                  Finset.sum_congr rfl fun A _ => by simp [complE]
            _ = ∑ F : Finset V, (if v ∉ F then μ F else 0) :=
                  Equiv.sum_comp complE (fun F => if v ∉ F then μ F else 0)
        rw [hcomp, ← Finset.sum_add_distrib]
        calc ∑ F : Finset V, ((if v ∉ F then μ F else 0) + (if v ∈ F then μ F else 0))
            = ∑ F : Finset V, μ F := Finset.sum_congr rfl fun F _ => by by_cases hv : v ∈ F <;> simp [hv]
          _ = 1 := hsum
      rw [hmarg v] at hpart
      have hqpos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have hcalc : (1 : ℝ) - 1 / ((q : ℝ) + 1) = (q : ℝ) / ((q : ℝ) + 1) := by
        field_simp [ne_of_gt hqpos]; ring
      rw [← hcalc]
      have hval : (1 : ℝ) - 1 / ((q : ℝ) + 1) = ∑ A : Finset V, if v ∈ A then ν A else 0 := by linarith
      refine le_of_eq (hval.trans (Finset.sum_congr rfl fun A _ => ?_))
      by_cases hv : v ∈ A <;> simp [hv]
  refine ⟨hrand, ?_⟩
  have hpos : (0 : ℝ) < (q : ℝ) / ((q : ℝ) + 1) := by positivity
  have hcov := hasFracAcyclicCover_of_hasRandomDAG hpos hrand
  simpa [one_div_div] using hcov

/-- Inductive ear-attachable / block-tree class of finite simple graphs:
base `|V| ≤ 2`, disjoint unions, cut-vertex gluings, chordless cycles `C_n` (`n ≥ 3`), and
ear attachments along an existing edge `a — b` with an internal path `P` of degree-2 vertices.
Every finite simple outerplanar graph belongs to this class; conversely `IsEarAttachable` is
strictly broader (attaching three 1-vertex ears along the same edge `ab` yields `K_{2,3} + ab`,
which is non-outerplanar). -/
inductive IsEarAttachable : ∀ {V : Type u} [Fintype V] [DecidableEq V], SimpleGraph V → Prop
  | base {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
      Fintype.card V ≤ 2 → IsEarAttachable G
  | disjoint_union {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (S T : Finset V) (hdisj : Disjoint S T) (hun : S ∪ T = Finset.univ)
      (hno : ∀ u ∈ S, ∀ v ∈ T, ¬ G.Adj u v) :
      IsEarAttachable (G.induce {v : V | v ∈ S}) →
      IsEarAttachable (G.induce {v : V | v ∈ T}) →
      IsEarAttachable G
  | cut_vertex {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (S T : Finset V) (c : V) (hun : S ∪ T = Finset.univ) (hinter : S ∩ T = {c})
      (hno : ∀ u ∈ S.erase c, ∀ v ∈ T.erase c, ¬ G.Adj u v) :
      IsEarAttachable (G.induce {v : V | v ∈ S}) →
      IsEarAttachable (G.induce {v : V | v ∈ T}) →
      IsEarAttachable G
  | chordless_cycle {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (n : ℕ) (hn : 3 ≤ n) (e : Fin n ≃ V)
      (hadj : ∀ i j : Fin n, G.Adj (e i) (e j) ↔
        (i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1) :
      IsEarAttachable G
  | ear_attach {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      (P : List V) (a b : V) (hP_pos : 1 ≤ P.length) (hP_nd : P.Nodup)
      (haP : a ∉ P) (hbP : b ∉ P) (hab : G.Adj a b)
      (hsub : IsEarAttachable (G.induce {v : V | v ∉ P}))
      (hedge : ∀ x ∈ P, ∀ y : V,
        let Q : List V := a :: P ++ [b]
        G.Adj x y ↔ ∃ (i : ℕ) (hi : i + 1 < Q.length),
          (Q[i]'(by omega) = x ∧ Q[i + 1]'hi = y) ∨
          (Q[i]'(by omega) = y ∧ Q[i + 1]'hi = x)) :
      IsEarAttachable G

/-- Backward-compatible alias for `IsEarAttachable` (note that `IsEarAttachable` strictly contains
standard finite outerplanar graphs). -/
abbrev IsOuterplanar {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) : Prop :=
  IsEarAttachable G

/-- Helper: cyclic-shift independent set `S(k, s) = {e ((s + 2j) % n) | j < k}` on `C_n`. -/
private noncomputable def cycleShiftSet {V : Type*} [DecidableEq V] {n : ℕ} (hn : 1 ≤ n)
    (e : Fin n ≃ V) (k : ℕ) (s : Fin n) : Finset V :=
  (Finset.univ : Finset (Fin k)).image fun j => e ⟨(s.1 + 2 * j.1) % n, Nat.mod_lt _ (by omega)⟩

/-- Case 1 (`|V| ≤ 2`) of `outerplanar_qFree_hasUniformIndepFVS`. -/
private lemma outerplanar_case_base {W : Type*} [Fintype W] [DecidableEq W]
    {D : Digraph W} {q : ℕ} (hq : 2 ≤ q) (hcard : Fintype.card W ≤ 2) (hQD : QFree D q) :
    HasUniformIndepFVS D q := by
  have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hacyc_le2 : ∀ A : Finset W, D.IsAcyclic A := fun A => by
    by_contra hnot
    obtain ⟨L, hlen2, hnd, _, hcyc⟩ := exists_simple_dicycle_of_not_isAcyclic hnot
    have hgt := hQD L (by omega) hnd hcyc
    have hle : L.length ≤ Fintype.card W := by
      calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ Fintype.card W := Finset.card_le_univ _
    omega
  let p : ℝ := 1 / ((q : ℝ) + 1)
  let μ : Finset W → ℝ := fun F =>
    if F = ∅ then 1 - (Fintype.card W : ℝ) * p
    else if F.card = 1 then p
    else 0
  have hcard_le_q1 : (Fintype.card W : ℝ) * p ≤ 1 := by
    have hle : (Fintype.card W : ℝ) ≤ (q : ℝ) + 1 := by exact_mod_cast (by omega : Fintype.card W ≤ q + 1)
    dsimp only [p]; rw [mul_one_div, div_le_one hq1_pos]; exact hle
  have hsing_card : (Finset.univ.filter fun F : Finset W => F.card = 1).card = Fintype.card W := by
    refine Finset.card_bij (fun (F : Finset W) hF => (Finset.card_eq_one.mp (Finset.mem_filter.mp hF).2).choose)
      (fun _ _ => Finset.mem_univ _)
      (fun F₁ h1 F₂ h2 heq => by
        rw [(Finset.card_eq_one.mp (Finset.mem_filter.mp h1).2).choose_spec,
            (Finset.card_eq_one.mp (Finset.mem_filter.mp h2).2).choose_spec, heq])
      (fun v _ => ⟨{v}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_singleton v⟩, by
        have hspec := (Finset.card_eq_one.mp (Finset.card_singleton v)).choose_spec
        exact (Finset.singleton_injective hspec).symm⟩)
  refine ⟨μ, ?_, ?_, ?_, ?_⟩
  · intro F; dsimp only [μ]; split_ifs
    · linarith
    · positivity
    · exact le_rfl
  · have hsplit : ∑ F : Finset W, μ F =
        μ ∅ + ∑ F ∈ Finset.univ.filter (fun F : Finset W => F.card = 1), p := by
      rw [← Finset.add_sum_erase Finset.univ μ (Finset.mem_univ ∅)]
      congr 1
      have hsub : Finset.univ.filter (fun F : Finset W => F.card = 1) ⊆ Finset.univ.erase ∅ := by
        intro F hF
        refine Finset.mem_erase.mpr ⟨fun h0 => ?_, Finset.mem_univ F⟩
        have := (Finset.mem_filter.mp hF).2; rw [h0] at this; simp at this
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun F hF => ?_
        have h1 := (Finset.mem_filter.mp hF).2
        have hne0 : F ≠ ∅ := fun h0 => by rw [h0] at h1; simp at h1
        simp [μ, hne0, h1]
      · intro F hF hnot
        have hne0 := Finset.ne_of_mem_erase hF
        have hne1 : F.card ≠ 1 := fun h1 => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ F, h1⟩)
        simp [μ, hne0, hne1]
    rw [hsplit, Finset.sum_const, nsmul_eq_mul, hsing_card]
    simp only [μ, ite_true]; ring
  · intro F hpos
    refine ⟨fun u hu v hv => ?_, hacyc_le2 _⟩
    dsimp only [μ] at hpos
    split_ifs at hpos with h0 h1
    · subst h0; exact absurd hu (Finset.notMem_empty u)
    · have heq : u = v := Finset.card_le_one.mp (le_of_eq h1) u hu v hv
      subst heq; exact D.undirAdj_irrefl u
    · linarith
  · intro v
    have hsing : (Finset.univ.filter (fun F : Finset W => v ∈ F)).filter (fun F => F.card = 1) = {{v}} := by
      ext F; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hvF, h1⟩
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
        rw [Finset.mem_singleton.mp hvF]
      · rintro rfl; exact ⟨Finset.mem_singleton_self v, Finset.card_singleton v⟩
    have hsum_eq : ∑ F ∈ Finset.univ.filter (fun F : Finset W => v ∈ F), μ F = μ {v} := by
      rw [← Finset.sum_subset (show ({({v} : Finset W)} : Finset (Finset W)) ⊆
          Finset.univ.filter (fun F : Finset W => v ∈ F) from by simp)]
      · simp
      · intro F hF hne
        have hvF : v ∈ F := (Finset.mem_filter.mp hF).2
        have hne0 : F ≠ ∅ := fun h0 => by rw [h0] at hvF; exact Finset.notMem_empty v hvF
        have hne1 : F.card ≠ 1 := fun h1 => by
          have hmem : F ∈ ({({v} : Finset W)} : Finset (Finset W)) := by
            rw [← hsing]; exact Finset.mem_filter.mpr ⟨hF, h1⟩
          exact hne hmem
        simp [μ, hne0, hne1]
    rw [hsum_eq]
    have hne0 : ({v} : Finset W) ≠ ∅ := Finset.singleton_ne_empty v
    simp [μ, hne0, p]

/-- Case 2 (disjoint union) of `outerplanar_qFree_hasUniformIndepFVS`. -/
private lemma outerplanar_case_disjoint {W : Type*} [Fintype W] [DecidableEq W]
    {D : Digraph W} {q : ℕ} (S T : Finset W) (hdisj : Disjoint S T) (hun : S ∪ T = Finset.univ)
    (hnoD : ∀ u ∈ S, ∀ v ∈ T, ¬ D.undirAdj u v)
    (hS : HasUniformIndepFVS (D.induce (fun v : W => v ∈ S)) q)
    (hT : HasUniformIndepFVS (D.induce (fun v : W => v ∈ T)) q) :
    HasUniformIndepFVS D q := by
  let DS := D.induce (fun v : W => v ∈ S)
  let DT := D.induce (fun v : W => v ∈ T)
  obtain ⟨μS, hnnS, hsumS, hsuppS, hmargS⟩ := hS
  obtain ⟨μT, hnnT, hsumT, hsuppT, hmargT⟩ := hT
  let toS : Finset W → Finset {v : W // v ∈ S} := fun F => Finset.univ.filter (fun x => x.1 ∈ F)
  let toT : Finset W → Finset {v : W // v ∈ T} := fun F => Finset.univ.filter (fun x => x.1 ∈ F)
  let fromST : Finset {v : W // v ∈ S} × Finset {v : W // v ∈ T} → Finset W := fun p =>
    p.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ p.2.map ⟨Subtype.val, Subtype.val_injective⟩
  let eqv : Finset W ≃ Finset {v : W // v ∈ S} × Finset {v : W // v ∈ T} :=
    { toFun := fun F => (toS F, toT F)
      invFun := fromST
      left_inv := fun F => by
        ext v
        simp only [fromST, toS, toT, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
        · intro hvF
          rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ v) with hvS | hvT
          · exact Or.inl ⟨⟨v, hvS⟩, hvF, rfl⟩
          · exact Or.inr ⟨⟨v, hvT⟩, hvF, rfl⟩
      right_inv := fun ⟨FS, FT⟩ => by
        apply Prod.ext <;> ext x
        · simp only [toS, fromST, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · rintro (⟨y, hy, hyx⟩ | ⟨y, _, hyx⟩)
            · exact (Subtype.ext hyx) ▸ hy
            · exact absurd (hyx.symm ▸ y.2) (Finset.disjoint_left.mp hdisj x.2)
          · intro hx; exact Or.inl ⟨x, hx, rfl⟩
        · simp only [toT, fromST, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · rintro (⟨y, _, hyx⟩ | ⟨y, hy, hyx⟩)
            · exact absurd (hyx.symm ▸ y.2) (Finset.disjoint_right.mp hdisj x.2)
            · exact (Subtype.ext hyx) ▸ hy
          · intro hx; exact Or.inr ⟨x, hx, rfl⟩ }
  let μ : Finset W → ℝ := fun F => μS (toS F) * μT (toT F)
  refine ⟨μ, fun F => mul_nonneg (hnnS _) (hnnT _), ?_, ?_, ?_⟩
  · calc ∑ F : Finset W, μ F
        = ∑ p : Finset {v : W // v ∈ S} × Finset {v : W // v ∈ T}, μS p.1 * μT p.2 :=
            Equiv.sum_comp eqv (fun p => μS p.1 * μT p.2)
      _ = ∑ FS : Finset {v : W // v ∈ S}, ∑ FT : Finset {v : W // v ∈ T}, μS FS * μT FT :=
            Fintype.sum_prod_type _
      _ = (∑ FS, μS FS) * (∑ FT, μT FT) := (Fintype.sum_mul_sum μS μT).symm
      _ = 1 := by rw [hsumS, hsumT, mul_one]
  · intro F hpos
    have hposS : 0 < μS (toS F) := by
      by_contra h; have h0 : μS (toS F) = 0 := le_antisymm (not_lt.mp h) (hnnS _)
      simp [μ, h0] at hpos
    have hposT : 0 < μT (toT F) := by
      by_contra h; have h0 : μT (toT F) = 0 := le_antisymm (not_lt.mp h) (hnnT _)
      simp [μ, h0] at hpos
    obtain ⟨hindS, hacycS⟩ := hsuppS _ hposS
    obtain ⟨hindT, hacycT⟩ := hsuppT _ hposT
    refine ⟨fun u hu v hv hadj => ?_, ?_⟩
    · rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ u) with huS | huT <;>
      rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ v) with hvS | hvT
      · exact hindS ⟨u, huS⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
          ⟨v, hvS⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hadj
      · exact hnoD u huS v hvT hadj
      · exact hnoD v hvS u huT (D.undirAdj_symm hadj)
      · exact hindT ⟨u, huT⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
          ⟨v, hvT⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hadj
    · intro v hv
      rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ v) with hvS | hvT
      · have hstay : ∀ {a b : W}, Relation.TransGen (D.stepIn (Finset.univ \ F)) a b →
            (ha : a ∈ S) → ∃ hb : b ∈ S,
              Relation.TransGen (DS.stepIn (Finset.univ \ toS F)) ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b h
          induction h with
          | @single y hab =>
            intro haS
            have hbS : y ∈ S := by
              rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ y) with h | h
              · exact h
              · exact absurd (Or.inl hab.2.2) (hnoD a haS y h)
            refine ⟨hbS, Relation.TransGen.single ⟨?_, ?_, hab.2.2⟩⟩
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_sdiff.mp hab.1).2 (Finset.mem_filter.mp hm).2⟩
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_sdiff.mp hab.2.1).2 (Finset.mem_filter.mp hm).2⟩
          | @tail b c _ hbc ih =>
            intro haS
            obtain ⟨hbS, h1⟩ := ih haS
            have hcS : c ∈ S := by
              rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ c) with h | h
              · exact h
              · exact absurd (Or.inl hbc.2.2) (hnoD b hbS c h)
            exact ⟨hcS, Relation.TransGen.tail h1
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_sdiff.mp hbc.1).2 (Finset.mem_filter.mp hm).2⟩,
               Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_sdiff.mp hbc.2.1).2 (Finset.mem_filter.mp hm).2⟩,
               hbc.2.2⟩⟩
        exact hacycS ⟨v, hvS⟩ (hstay hv hvS).2
      · have hstay : ∀ {a b : W}, Relation.TransGen (D.stepIn (Finset.univ \ F)) a b →
            (ha : a ∈ T) → ∃ hb : b ∈ T,
              Relation.TransGen (DT.stepIn (Finset.univ \ toT F)) ⟨a, ha⟩ ⟨b, hb⟩ := by
          intro a b h
          induction h with
          | @single y hab =>
            intro haT
            have hbT : y ∈ T := by
              rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ y) with h | h
              · exact absurd (Or.inr hab.2.2) (hnoD y h a haT)
              · exact h
            refine ⟨hbT, Relation.TransGen.single ⟨?_, ?_, hab.2.2⟩⟩
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_sdiff.mp hab.1).2 (Finset.mem_filter.mp hm).2⟩
            · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_sdiff.mp hab.2.1).2 (Finset.mem_filter.mp hm).2⟩
          | @tail b c _ hbc ih =>
            intro haT
            obtain ⟨hbT, h1⟩ := ih haT
            have hcT : c ∈ T := by
              rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ c) with h | h
              · exact absurd (Or.inr hbc.2.2) (hnoD c h b hbT)
              · exact h
            exact ⟨hcT, Relation.TransGen.tail h1
              ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_sdiff.mp hbc.1).2 (Finset.mem_filter.mp hm).2⟩,
               Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_sdiff.mp hbc.2.1).2 (Finset.mem_filter.mp hm).2⟩,
               hbc.2.2⟩⟩
        exact hacycT ⟨v, hvT⟩ (hstay hv hvT).2
  · intro v
    rw [Finset.sum_filter]
    rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ v) with hvS | hvT
    · have h1 : (∑ F : Finset W, if v ∈ F then μ F else 0) =
          ∑ F : Finset W, (if (⟨v, hvS⟩ : {x // x ∈ S}) ∈ toS F then μS (toS F) else 0) * μT (toT F) :=
        Finset.sum_congr rfl fun F _ => by
          have hiff : (⟨v, hvS⟩ : {x // x ∈ S}) ∈ toS F ↔ v ∈ F := by simp [toS]
          by_cases hv : v ∈ F <;> simp [hv, hiff, μ]
      calc ∑ F : Finset W, (if v ∈ F then μ F else 0)
          = ∑ F : Finset W, (if (⟨v, hvS⟩ : {x // x ∈ S}) ∈ (eqv F).1 then μS (eqv F).1 else 0) * μT (eqv F).2 := h1
        _ = ∑ p : Finset {x // x ∈ S} × Finset {x // x ∈ T},
              (if (⟨v, hvS⟩ : {x // x ∈ S}) ∈ p.1 then μS p.1 else 0) * μT p.2 :=
            Equiv.sum_comp eqv (fun p => (if (⟨v, hvS⟩ : {x // x ∈ S}) ∈ p.1 then μS p.1 else 0) * μT p.2)
        _ = ∑ FS : Finset {x // x ∈ S}, ∑ FT : Finset {x // x ∈ T},
              (if (⟨v, hvS⟩ : {x // x ∈ S}) ∈ FS then μS FS else 0) * μT FT :=
            Fintype.sum_prod_type _
        _ = (∑ FS : Finset {x // x ∈ S}, if (⟨v, hvS⟩ : {x // x ∈ S}) ∈ FS then μS FS else 0) *
              (∑ FT : Finset {x // x ∈ T}, μT FT) := (Fintype.sum_mul_sum _ _).symm
        _ = 1 / ((q : ℝ) + 1) := by rw [← Finset.sum_filter, hmargS ⟨v, hvS⟩, hsumT, mul_one]
    · have h1 : (∑ F : Finset W, if v ∈ F then μ F else 0) =
          ∑ F : Finset W, μS (toS F) * (if (⟨v, hvT⟩ : {x // x ∈ T}) ∈ toT F then μT (toT F) else 0) :=
        Finset.sum_congr rfl fun F _ => by
          have hiff : (⟨v, hvT⟩ : {x // x ∈ T}) ∈ toT F ↔ v ∈ F := by simp [toT]
          by_cases hv : v ∈ F <;> simp [hv, hiff, μ]
      calc ∑ F : Finset W, (if v ∈ F then μ F else 0)
          = ∑ F : Finset W, μS (eqv F).1 * (if (⟨v, hvT⟩ : {x // x ∈ T}) ∈ (eqv F).2 then μT (eqv F).2 else 0) := h1
        _ = ∑ p : Finset {x // x ∈ S} × Finset {x // x ∈ T},
              μS p.1 * (if (⟨v, hvT⟩ : {x // x ∈ T}) ∈ p.2 then μT p.2 else 0) :=
            Equiv.sum_comp eqv (fun p => μS p.1 * (if (⟨v, hvT⟩ : {x // x ∈ T}) ∈ p.2 then μT p.2 else 0))
        _ = ∑ FS : Finset {x // x ∈ S}, ∑ FT : Finset {x // x ∈ T},
              μS FS * (if (⟨v, hvT⟩ : {x // x ∈ T}) ∈ FT then μT FT else 0) :=
            Fintype.sum_prod_type _
        _ = (∑ FS : Finset {x // x ∈ S}, μS FS) *
              (∑ FT : Finset {x // x ∈ T}, if (⟨v, hvT⟩ : {x // x ∈ T}) ∈ FT then μT FT else 0) :=
            (Fintype.sum_mul_sum _ _).symm
        _ = 1 / ((q : ℝ) + 1) := by rw [← Finset.sum_filter, hmargT ⟨v, hvT⟩, hsumS, one_mul]

/-- Case 3 (cut-vertex gluing) of `outerplanar_qFree_hasUniformIndepFVS`. -/
private lemma outerplanar_case_cutVertex {W : Type*} [Fintype W] [DecidableEq W]
    {D : Digraph W} {q : ℕ} (hq : 2 ≤ q) (S T : Finset W) (c : W)
    (hun : S ∪ T = Finset.univ) (hinter : S ∩ T = {c})
    (hnoD : ∀ u ∈ S.erase c, ∀ v ∈ T.erase c, ¬ D.undirAdj u v)
    (hS : HasUniformIndepFVS (D.induce (fun v : W => v ∈ S)) q)
    (hT : HasUniformIndepFVS (D.induce (fun v : W => v ∈ T)) q) :
    HasUniformIndepFVS D q := by
  have hcS : c ∈ S := (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self c)).1
  have hcT : c ∈ T := (Finset.mem_inter.mp (hinter.symm ▸ Finset.mem_singleton_self c)).2
  let DS := D.induce (fun v : W => v ∈ S)
  let DT := D.induce (fun v : W => v ∈ T)
  obtain ⟨μS, hnnS, hsumS, hsuppS, hmargS⟩ := hS
  obtain ⟨μT, hnnT, hsumT, hsuppT, hmargT⟩ := hT
  let cS : {v : W // v ∈ S} := ⟨c, hcS⟩
  let cT : {v : W // v ∈ T} := ⟨c, hcT⟩
  let p : ℝ := 1 / ((q : ℝ) + 1)
  have hp_pos : 0 < p := by positivity
  have h1mp_pos : 0 < 1 - p := by
    have : p = 1 / ((q : ℝ) + 1) := rfl
    have hq2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    rw [this, sub_pos, div_lt_one (by positivity)]; linarith
  let toS : Finset W → Finset {v : W // v ∈ S} := fun F => Finset.univ.filter (fun x => x.1 ∈ F)
  let toT : Finset W → Finset {v : W // v ∈ T} := fun F => Finset.univ.filter (fun x => x.1 ∈ F)
  let μ : Finset W → ℝ := fun F =>
    if c ∈ F then μS (toS F) * μT (toT F) / p
    else μS (toS F) * μT (toT F) / (1 - p)
  let AgreePair := {pr : Finset {v : W // v ∈ S} × Finset {v : W // v ∈ T} // (cS ∈ pr.1 ↔ cT ∈ pr.2)}
  let fromPair : AgreePair → Finset W := fun pr =>
    pr.1.1.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ pr.1.2.map ⟨Subtype.val, Subtype.val_injective⟩
  let eqvA : Finset W ≃ AgreePair :=
    { toFun := fun F => ⟨(toS F, toT F), by simp [toS, toT, cS, cT]⟩
      invFun := fromPair
      left_inv := fun F => by
        ext v
        simp only [fromPair, toS, toT, Finset.mem_union, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) <;> exact hx
        · intro hvF
          rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ v) with hvS | hvT
          · exact Or.inl ⟨⟨v, hvS⟩, hvF, rfl⟩
          · exact Or.inr ⟨⟨v, hvT⟩, hvF, rfl⟩
      right_inv := fun ⟨⟨FS, FT⟩, hagr⟩ => by
        apply Subtype.ext; apply Prod.ext <;> ext x
        · simp only [toS, fromPair, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · rintro (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
            · exact (Subtype.ext hyx) ▸ hy
            · have hx_inter : x.1 ∈ S ∩ T := Finset.mem_inter.mpr ⟨x.2, hyx ▸ y.2⟩
              rw [hinter, Finset.mem_singleton] at hx_inter
              have hxc : x = cS := Subtype.ext hx_inter
              have hyc : y = cT := Subtype.ext (hyx.trans hx_inter)
              rw [hxc]; exact hagr.mpr (hyc ▸ hy)
          · intro hx; exact Or.inl ⟨x, hx, rfl⟩
        · simp only [toT, fromPair, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk]
          constructor
          · rintro (⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩)
            · have hx_inter : x.1 ∈ S ∩ T := Finset.mem_inter.mpr ⟨hyx ▸ y.2, x.2⟩
              rw [hinter, Finset.mem_singleton] at hx_inter
              have hxc : x = cT := Subtype.ext hx_inter
              have hyc : y = cS := Subtype.ext (hyx.trans hx_inter)
              rw [hxc]; exact hagr.mp (hyc ▸ hy)
            · exact (Subtype.ext hyx) ▸ hy
          · intro hx; exact Or.inr ⟨x, hx, rfl⟩ }
  have hS_in : ∑ FS ∈ Finset.univ.filter (fun FS => cS ∈ FS), μS FS = p := hmargS cS
  have hT_in : ∑ FT ∈ Finset.univ.filter (fun FT => cT ∈ FT), μT FT = p := hmargT cT
  have hS_out : ∑ FS ∈ Finset.univ.filter (fun FS => cS ∉ FS), μS FS = 1 - p := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset {v : W // v ∈ S}))
      (fun FS => cS ∈ FS) μS
    rw [hS_in, hsumS] at h; linarith
  have hT_out : ∑ FT ∈ Finset.univ.filter (fun FT => cT ∉ FT), μT FT = 1 - p := by
    have h := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Finset {v : W // v ∈ T}))
      (fun FT => cT ∈ FT) μT
    rw [hT_in, hsumT] at h; linarith
  have hfactor : ∀ (gS : Finset {v : W // v ∈ S} → ℝ) (gT : Finset {v : W // v ∈ T} → ℝ),
      (∑ F : Finset W, gS (toS F) * gT (toT F) * (if c ∈ F then (1 / p) else (1 / (1 - p)))) =
        (∑ FS ∈ Finset.univ.filter (fun FS => cS ∈ FS), gS FS) *
          (∑ FT ∈ Finset.univ.filter (fun FT => cT ∈ FT), gT FT) / p +
        (∑ FS ∈ Finset.univ.filter (fun FS => cS ∉ FS), gS FS) *
          (∑ FT ∈ Finset.univ.filter (fun FT => cT ∉ FT), gT FT) / (1 - p) := by
    intro gS gT
    let fP : AgreePair → ℝ := fun pr =>
      gS pr.1.1 * gT pr.1.2 * (if cS ∈ pr.1.1 then 1 / p else 1 / (1 - p))
    have hrew : (∑ F : Finset W, gS (toS F) * gT (toT F) * (if c ∈ F then 1 / p else 1 / (1 - p))) =
        ∑ pr : AgreePair, fP pr := by
      calc _ = ∑ F : Finset W, fP (eqvA F) :=
            Finset.sum_congr rfl fun F _ => by simp [fP, eqvA, toS, cS]
        _ = ∑ pr : AgreePair, fP pr := Equiv.sum_comp eqvA fP
    rw [hrew, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun pr : AgreePair => cS ∈ pr.1.1)]
    congr 1
    · let F1 := Finset.univ.filter (fun FS : Finset {v : W // v ∈ S} => cS ∈ FS)
      let F2 := Finset.univ.filter (fun FT : Finset {v : W // v ∈ T} => cT ∈ FT)
      calc ∑ pr ∈ Finset.univ.filter (fun pr : AgreePair => cS ∈ pr.1.1), fP pr
          = ∑ q ∈ F1 ×ˢ F2, gS q.1 * gT q.2 * (1 / p) := by
            refine Finset.sum_nbij (fun pr => pr.1)
              (fun pr hpr => by
                have h1 : cS ∈ pr.1.1 := (Finset.mem_filter.mp hpr).2
                exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, pr.2.mp h1⟩⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun q hq => by
                obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
                have hc1 : cS ∈ q.1 := (Finset.mem_filter.mp h1).2
                have hc2 : cT ∈ q.2 := (Finset.mem_filter.mp h2).2
                exact ⟨⟨q, ⟨fun _ => hc2, fun _ => hc1⟩⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩, rfl⟩)
              (fun pr hpr => by
                have h1 : cS ∈ pr.1.1 := (Finset.mem_filter.mp hpr).2
                simp [fP, h1])
        _ = (∑ q ∈ F1 ×ˢ F2, gS q.1 * gT q.2) / p := by
            rw [← Finset.sum_mul, mul_one_div]
        _ = (∑ FS ∈ F1, gS FS) * (∑ FT ∈ F2, gT FT) / p := by
            rw [Finset.sum_product, Finset.sum_mul_sum]
    · let F1 := Finset.univ.filter (fun FS : Finset {v : W // v ∈ S} => cS ∉ FS)
      let F2 := Finset.univ.filter (fun FT : Finset {v : W // v ∈ T} => cT ∉ FT)
      calc ∑ pr ∈ Finset.univ.filter (fun pr : AgreePair => cS ∉ pr.1.1), fP pr
          = ∑ q ∈ F1 ×ˢ F2, gS q.1 * gT q.2 * (1 / (1 - p)) := by
            refine Finset.sum_nbij (fun pr => pr.1)
              (fun pr hpr => by
                have h1 : cS ∉ pr.1.1 := (Finset.mem_filter.mp hpr).2
                exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun h2 => h1 (pr.2.mpr h2)⟩⟩)
              (fun _ _ _ _ h => Subtype.ext h)
              (fun q hq => by
                obtain ⟨h1, h2⟩ := Finset.mem_product.mp hq
                have hc1 : cS ∉ q.1 := (Finset.mem_filter.mp h1).2
                have hc2 : cT ∉ q.2 := (Finset.mem_filter.mp h2).2
                exact ⟨⟨q, ⟨fun h => absurd h hc1, fun h => absurd h hc2⟩⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1⟩, rfl⟩)
              (fun pr hpr => by
                have h1 : cS ∉ pr.1.1 := (Finset.mem_filter.mp hpr).2
                simp [fP, h1])
        _ = (∑ q ∈ F1 ×ˢ F2, gS q.1 * gT q.2) / (1 - p) := by
            rw [← Finset.sum_mul, mul_one_div]
        _ = (∑ FS ∈ F1, gS FS) * (∑ FT ∈ F2, gT FT) / (1 - p) := by
            rw [Finset.sum_product, Finset.sum_mul_sum]
  have hμ_eq : ∀ F : Finset W, μ F = μS (toS F) * μT (toT F) * (if c ∈ F then 1 / p else 1 / (1 - p)) := by
    intro F; dsimp only [μ]; split_ifs <;> ring
  refine ⟨μ, fun F => by
      dsimp only [μ]; split_ifs
      · exact div_nonneg (mul_nonneg (hnnS _) (hnnT _)) (le_of_lt hp_pos)
      · exact div_nonneg (mul_nonneg (hnnS _) (hnnT _)) (le_of_lt h1mp_pos),
    ?_, ?_, ?_⟩
  · have hrew : ∑ F : Finset W, μ F =
        ∑ F : Finset W, μS (toS F) * μT (toT F) * (if c ∈ F then 1 / p else 1 / (1 - p)) :=
      Finset.sum_congr rfl fun F _ => hμ_eq F
    rw [hrew, hfactor μS μT, hS_in, hT_in, hS_out, hT_out]
    field_simp [ne_of_gt hp_pos, ne_of_gt h1mp_pos]; ring
  · intro F hpos
    have hposS : 0 < μS (toS F) := by
      by_contra h; have h0 : μS (toS F) = 0 := le_antisymm (not_lt.mp h) (hnnS _)
      simp [μ, h0] at hpos
    have hposT : 0 < μT (toT F) := by
      by_contra h; have h0 : μT (toT F) = 0 := le_antisymm (not_lt.mp h) (hnnT _)
      simp [μ, h0] at hpos
    obtain ⟨hindS, hacycS⟩ := hsuppS _ hposS
    obtain ⟨hindT, hacycT⟩ := hsuppT _ hposT
    refine ⟨fun u hu v hv hadj => ?_, ?_⟩
    · by_cases huc : u = c
      · subst huc
        rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ v) with hvS | hvT
        · exact hindS cS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
            ⟨v, hvS⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hadj
        · exact hindT cT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
            ⟨v, hvT⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hadj
      · by_cases hvc : v = c
        · subst hvc
          rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ u) with huS | huT
          · exact hindS ⟨u, huS⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
              cS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hadj
          · exact hindT ⟨u, huT⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
              cT (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hadj
        · rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ u) with huS | huT <;>
          rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ v) with hvS | hvT
          · exact hindS ⟨u, huS⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
              ⟨v, hvS⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hadj
          · exact hnoD u (Finset.mem_erase.mpr ⟨huc, huS⟩) v (Finset.mem_erase.mpr ⟨hvc, hvT⟩) hadj
          · exact hnoD v (Finset.mem_erase.mpr ⟨hvc, hvS⟩) u (Finset.mem_erase.mpr ⟨huc, huT⟩) (D.undirAdj_symm hadj)
          · exact hindT ⟨u, huT⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
              ⟨v, hvT⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩) hadj
    · by_contra hnot
      obtain ⟨L, hlen2, hnd, hmemA, hcyc⟩ := exists_simple_dicycle_of_not_isAcyclic hnot
      by_cases hallS : ∀ x ∈ L, x ∈ S
      · let LS : List {v : W // v ∈ S} := L.attach.map fun x => ⟨x.1, hallS x.1 x.2⟩
        have hLS_len : LS.length = L.length := by simp [LS]
        refine not_isAcyclic_of_dicycle (D := DS) (A := Finset.univ \ toS F) LS
          (by omega) (fun x hx => ?_) (fun i => ?_) hacycS
        · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
          have hyA := hmemA y.1 y.2
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_sdiff.mp hyA).2 (Finset.mem_filter.mp hm).2⟩
        · have hi := hcyc ⟨i.1, hLS_len ▸ i.2⟩
          have h1 : (LS[i.1]'i.2).1 = L[i.1]'(hLS_len ▸ i.2) := by simp [LS]
          have hidx : (i.1 + 1) % LS.length = (i.1 + 1) % L.length := congrArg ((i.1 + 1) % ·) hLS_len
          have hltS : (i.1 + 1) % L.length < LS.length := by
            have := Nat.mod_lt (i.1 + 1) (by omega : 0 < L.length); omega
          have h2 : (LS[(i.1 + 1) % LS.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega)))).1 =
              L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
            calc (LS[(i.1 + 1) % LS.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega)))).1
                = (LS[(i.1 + 1) % L.length]'hltS).1 := by congr 1; congr 1
              _ = L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by simp [LS]
          change D.adj (LS[i.1]'i.2).1 (LS[(i.1 + 1) % LS.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega)))).1
          rw [h1, h2]; exact hi
      · by_cases hallT : ∀ x ∈ L, x ∈ T
        · let LT : List {v : W // v ∈ T} := L.attach.map fun x => ⟨x.1, hallT x.1 x.2⟩
          have hLT_len : LT.length = L.length := by simp [LT]
          refine not_isAcyclic_of_dicycle (D := DT) (A := Finset.univ \ toT F) LT
            (by omega) (fun x hx => ?_) (fun i => ?_) hacycT
          · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
            have hyA := hmemA y.1 y.2
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => (Finset.mem_sdiff.mp hyA).2 (Finset.mem_filter.mp hm).2⟩
          · have hi := hcyc ⟨i.1, hLT_len ▸ i.2⟩
            have h1 : (LT[i.1]'i.2).1 = L[i.1]'(hLT_len ▸ i.2) := by simp [LT]
            have hidx : (i.1 + 1) % LT.length = (i.1 + 1) % L.length := congrArg ((i.1 + 1) % ·) hLT_len
            have hltT : (i.1 + 1) % L.length < LT.length := by
              have := Nat.mod_lt (i.1 + 1) (by omega : 0 < L.length); omega
            have h2 : (LT[(i.1 + 1) % LT.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega)))).1 =
                L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
              calc (LT[(i.1 + 1) % LT.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega)))).1
                  = (LT[(i.1 + 1) % L.length]'hltT).1 := by congr 1; congr 1
                _ = L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by simp [LT]
            change D.adj (LT[i.1]'i.2).1 (LT[(i.1 + 1) % LT.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega)))).1
            rw [h1, h2]; exact hi
        · push Not at hallS hallT
          obtain ⟨xT, hxT_L, hxT_notS⟩ := hallS
          obtain ⟨xS, hxS_L, hxS_notT⟩ := hallT
          have hxT_T : xT ∈ T := (Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ xT)).resolve_left hxT_notS
          have hxS_S : xS ∈ S := (Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ xS)).resolve_right hxS_notT
          obtain ⟨iS, hiS, hLiS⟩ := List.getElem_of_mem hxS_L
          obtain ⟨iT, hiT, hLiT⟩ := List.getElem_of_mem hxT_L
          have hexit : ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length),
              (P : W → Prop) → P (L[a]'ha) → ¬ P (L[b]'hb) →
              ∃ r : ℕ, r < L.length ∧
                P (L[(a + r) % L.length]'(Nat.mod_lt _ (by omega))) ∧
                ¬ P (L[(a + r + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
            intro a b ha hb P hPa hnotPb
            have hex_d : ∃ d : ℕ, d < L.length ∧ ¬ P (L[(a + d) % L.length]'(Nat.mod_lt _ (by omega))) := by
              refine ⟨(b + L.length - a) % L.length, Nat.mod_lt _ (by omega), ?_⟩
              have hmod : (a + (b + L.length - a) % L.length) % L.length = b := by
                rw [Nat.add_mod_mod, show a + (b + L.length - a) = b + L.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hb]
              have heq : L[(a + (b + L.length - a) % L.length) % L.length]'(Nat.mod_lt _ (by omega)) = L[b]'hb := by
                congr 1
              rwa [heq]
            let d := Nat.find hex_d
            have hd := Nat.find_spec hex_d
            have hd_lt : d < L.length := hd.1
            have hd_pos : 0 < d := by
              by_contra h0; have hd0 : d = 0 := by omega
              have hnot := hd.2
              have heq : L[(a + d) % L.length]'(Nat.mod_lt _ (by omega)) = L[a]'ha := by
                congr 1; rw [hd0, Nat.add_zero, Nat.mod_eq_of_lt ha]
              rw [heq] at hnot; exact hnot hPa
            refine ⟨d - 1, by omega, ?_, ?_⟩
            · by_contra hnot
              exact Nat.find_min hex_d (by omega : d - 1 < d) ⟨by omega, hnot⟩
            · have heq : L[(a + (d - 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
                  L[(a + d) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1; congr 1; omega
              rw [heq]; exact hd.2
          obtain ⟨r₁, hr1_lt, h1_in, h1_out⟩ :=
            hexit iS iT hiS hiT (fun v => v ∈ S.erase c)
              (Finset.mem_erase.mpr ⟨fun h => hxS_notT (hLiS ▸ (h ▸ hcT)), hLiS.symm ▸ hxS_S⟩)
              (fun h => hxT_notS (hLiT ▸ Finset.mem_of_mem_erase h))
          obtain ⟨r₂, hr2_lt, h2_in, h2_out⟩ :=
            hexit iT iS hiT hiS (fun v => v ∈ T.erase c)
              (Finset.mem_erase.mpr ⟨fun h => hxT_notS (hLiT ▸ (h ▸ hcS)), hLiT.symm ▸ hxT_T⟩)
              (fun h => hxS_notT (hLiS ▸ Finset.mem_of_mem_erase h))
          let j₁ : Fin L.length := ⟨(iS + r₁ + 1) % L.length, Nat.mod_lt _ (by omega)⟩
          let j₂ : Fin L.length := ⟨(iT + r₂ + 1) % L.length, Nat.mod_lt _ (by omega)⟩
          have hj1_c : L[j₁.1]'j₁.2 = c := by
            have hadj := hcyc ⟨(iS + r₁) % L.length, Nat.mod_lt _ (by omega)⟩
            have hidx : ((iS + r₁) % L.length + 1) % L.length = j₁.1 := by
              dsimp only [j₁]; rw [Nat.mod_add_mod]
            have hadj' : D.adj (L[(iS + r₁) % L.length]'(Nat.mod_lt _ (by omega))) (L[j₁.1]'j₁.2) := by
              have heq : L[((iS + r₁) % L.length + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[j₁.1]'j₁.2 := by
                congr 1
              rwa [heq] at hadj
            by_contra hne
            rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ (L[j₁.1]'j₁.2)) with hS' | hT'
            · exact h1_out (Finset.mem_erase.mpr ⟨hne, hS'⟩)
            · exact hnoD _ h1_in _ (Finset.mem_erase.mpr ⟨hne, hT'⟩) (Or.inl hadj')
          have hj2_c : L[j₂.1]'j₂.2 = c := by
            have hadj := hcyc ⟨(iT + r₂) % L.length, Nat.mod_lt _ (by omega)⟩
            have hidx : ((iT + r₂) % L.length + 1) % L.length = j₂.1 := by
              dsimp only [j₂]; rw [Nat.mod_add_mod]
            have hadj' : D.adj (L[(iT + r₂) % L.length]'(Nat.mod_lt _ (by omega))) (L[j₂.1]'j₂.2) := by
              have heq : L[((iT + r₂) % L.length + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[j₂.1]'j₂.2 := by
                congr 1
              rwa [heq] at hadj
            by_contra hne
            rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ (L[j₂.1]'j₂.2)) with hS' | hT'
            · exact hnoD _ (Finset.mem_erase.mpr ⟨hne, hS'⟩) _ h2_in (Or.inr hadj')
            · exact h2_out (Finset.mem_erase.mpr ⟨hne, hT'⟩)
          have hj_eq : j₁ = j₂ := (List.nodup_iff_injective_getElem.mp hnd) (hj1_c.trans hj2_c.symm)
          have hpred_eq : (iS + r₁) % L.length = (iT + r₂) % L.length := by
            have hval : (iS + r₁ + 1) % L.length = (iT + r₂ + 1) % L.length := congrArg Fin.val hj_eq
            have h1 := Nat.mod_lt (iS + r₁) (by omega : 0 < L.length)
            have h2 := Nat.mod_lt (iT + r₂) (by omega : 0 < L.length)
            rw [← Nat.mod_add_mod (iS + r₁), ← Nat.mod_add_mod (iT + r₂)] at hval
            by_cases ha : (iS + r₁) % L.length + 1 < L.length <;>
            by_cases hb : (iT + r₂) % L.length + 1 < L.length
            · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hval; omega
            · have hb' : (iT + r₂) % L.length + 1 = L.length := by omega
              rw [Nat.mod_eq_of_lt ha, hb', Nat.mod_self] at hval; omega
            · have ha' : (iS + r₁) % L.length + 1 = L.length := by omega
              rw [ha', Nat.mod_self, Nat.mod_eq_of_lt hb] at hval; omega
            · omega
          have hv_eq : L[(iS + r₁) % L.length]'(Nat.mod_lt _ (by omega)) =
              L[(iT + r₂) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
          rw [hv_eq] at h1_in
          have hmem_c : L[(iT + r₂) % L.length]'(Nat.mod_lt _ (by omega)) ∈ S ∩ T :=
            Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase h1_in, Finset.mem_of_mem_erase h2_in⟩
          rw [hinter, Finset.mem_singleton] at hmem_c
          exact (Finset.mem_erase.mp h1_in).1 hmem_c
  · intro v
    rw [Finset.sum_filter]
    rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ v) with hvS | hvT
    · let gS : Finset {x // x ∈ S} → ℝ := fun FS => if (⟨v, hvS⟩ : {x // x ∈ S}) ∈ FS then μS FS else 0
      have hrew : ∑ F : Finset W, (if v ∈ F then μ F else 0) =
          ∑ F : Finset W, gS (toS F) * μT (toT F) * (if c ∈ F then 1 / p else 1 / (1 - p)) :=
        Finset.sum_congr rfl fun F _ => by
          rw [hμ_eq F]
          have hiff : (⟨v, hvS⟩ : {x // x ∈ S}) ∈ toS F ↔ v ∈ F := by simp [toS]
          by_cases hv : v ∈ F <;> simp [gS, hiff, hv]
      rw [hrew, hfactor gS μT, hT_in, hT_out]
      have hsimp : (∑ FS ∈ Finset.univ.filter (fun FS => cS ∈ FS), gS FS) * p / p +
          (∑ FS ∈ Finset.univ.filter (fun FS => cS ∉ FS), gS FS) * (1 - p) / (1 - p) =
          ∑ FS : Finset {x // x ∈ S}, gS FS := by
        rw [mul_div_cancel_right₀ _ (ne_of_gt hp_pos), mul_div_cancel_right₀ _ (ne_of_gt h1mp_pos),
          Finset.sum_filter_add_sum_filter_not]
      rw [hsimp, ← Finset.sum_filter]
      exact hmargS ⟨v, hvS⟩
    · let gT : Finset {x // x ∈ T} → ℝ := fun FT => if (⟨v, hvT⟩ : {x // x ∈ T}) ∈ FT then μT FT else 0
      have hrew : ∑ F : Finset W, (if v ∈ F then μ F else 0) =
          ∑ F : Finset W, μS (toS F) * gT (toT F) * (if c ∈ F then 1 / p else 1 / (1 - p)) :=
        Finset.sum_congr rfl fun F _ => by
          rw [hμ_eq F]
          have hiff : (⟨v, hvT⟩ : {x // x ∈ T}) ∈ toT F ↔ v ∈ F := by simp [toT]
          by_cases hv : v ∈ F <;> simp [gT, hiff, hv]
      rw [hrew, hfactor μS gT, hS_in, hS_out]
      have hsimp : p * (∑ FT ∈ Finset.univ.filter (fun FT => cT ∈ FT), gT FT) / p +
          (1 - p) * (∑ FT ∈ Finset.univ.filter (fun FT => cT ∉ FT), gT FT) / (1 - p) =
          ∑ FT : Finset {x // x ∈ T}, gT FT := by
        rw [mul_div_cancel_left₀ _ (ne_of_gt hp_pos), mul_div_cancel_left₀ _ (ne_of_gt h1mp_pos),
          Finset.sum_filter_add_sum_filter_not]
      rw [hsimp, ← Finset.sum_filter]
      exact hmargT ⟨v, hvT⟩

/-- Case 4 (chordless cycle `C_n`) of `outerplanar_qFree_hasUniformIndepFVS`. -/
private lemma outerplanar_case_cycle {W : Type*} [Fintype W] [DecidableEq W]
    {D : Digraph W} {q n : ℕ} (hq : 2 ≤ q) (hn : 3 ≤ n) (e : Fin n ≃ W)
    (hadj : ∀ i j : Fin n, D.undirAdj (e i) (e j) ↔ (i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1)
    (hQD : QFree D q) :
    HasUniformIndepFVS D q := by
  have hn1 : 1 ≤ n := by omega
  have hOr := qFree_isOriented hq hQD
  let k₁ : ℕ := n / (q + 1)
  let r : ℕ := n % (q + 1)
  let k₂ : ℕ := k₁ + 1
  have hdiv : (q + 1) * k₁ + r = n := Nat.div_add_mod n (q + 1)
  have hr_lt : r < q + 1 := Nat.mod_lt n (by omega)
  let α : ℝ := (r : ℝ) / ((q : ℝ) + 1)
  have hα_nn : 0 ≤ α := by positivity
  have hα_le1 : α ≤ 1 := by
    dsimp only [α]; rw [div_le_one (by positivity)]; exact_mod_cast le_of_lt hr_lt
  have h2k1 : 2 * k₁ ≤ n := by nlinarith
  have h2k2 : 0 < r → 2 * k₂ ≤ n := fun hr => by
    by_cases hk0 : k₁ = 0
    · dsimp only [k₂]; omega
    · dsimp only [k₂]; nlinarith
  have hshift_indep : ∀ (k : ℕ), 2 * k ≤ n → ∀ (s : Fin n),
      ∀ u ∈ cycleShiftSet hn1 e k s, ∀ v ∈ cycleShiftSet hn1 e k s, ¬ D.undirAdj u v := by
    intro k h2k s u hu v hv huv
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j₂, _, rfl⟩ := Finset.mem_image.mp hv
    have hmod_step : ∀ a b : Fin k, ((s.1 + 2 * a.1) % n + 1) % n ≠ (s.1 + 2 * b.1) % n := by
      intro a b hEq
      rw [Nat.mod_add_mod] at hEq
      have ha2 : 2 * a.1 + 1 < n := by omega
      have hb2 : 2 * b.1 < n := by omega
      have hdiff : (2 * a.1 + 1) % n = (2 * b.1) % n := by
        have h1 : (s.1 + (2 * a.1 + 1)) % n = (s.1 + 2 * b.1) % n := by
          rwa [Nat.add_assoc] at hEq
        have h2 := congrArg (fun t => (t + (n - s.1)) % n) h1
        rw [Nat.mod_add_mod, Nat.mod_add_mod] at h2
        have hs_lt := s.2
        have hL : (s.1 + (2 * a.1 + 1) + (n - s.1)) % n = (2 * a.1 + 1) % n := by
          rw [show s.1 + (2 * a.1 + 1) + (n - s.1) = (2 * a.1 + 1) + n by omega, Nat.add_mod_right]
        have hR : (s.1 + 2 * b.1 + (n - s.1)) % n = (2 * b.1) % n := by
          rw [show s.1 + 2 * b.1 + (n - s.1) = 2 * b.1 + n by omega, Nat.add_mod_right]
        rw [hL, hR] at h2; exact h2
      rw [Nat.mod_eq_of_lt ha2, Nat.mod_eq_of_lt hb2] at hdiff
      omega
    rcases (hadj _ _).mp huv with h1 | h2
    · exact hmod_step j₁ j₂ h1
    · exact hmod_step j₂ j₁ h2
  have hshift_count : ∀ (k : ℕ), 2 * k ≤ n → ∀ v : W,
      (Finset.univ.filter fun s : Fin n => v ∈ cycleShiftSet hn1 e k s).card = k := by
    intro k h2k v
    let iv : Fin n := e.symm v
    have hv_eq : e iv = v := e.apply_symm_apply v
    refine (Finset.card_bij (fun (j : Fin k) _ =>
        (⟨(iv.1 + n - (2 * j.1) % n) % n, Nat.mod_lt _ (by omega)⟩ : Fin n))
      (fun j _ => by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩⟩
        rw [← hv_eq]; congr 1; apply Fin.ext; dsimp only
        have h2j_lt : (2 * j.1) % n < n := Nat.mod_lt _ (by omega)
        have hmul_div : n * (1 + 2 * j.1 / n) = n + n * (2 * j.1 / n) := by ring
        rw [Nat.mod_add_mod, show iv.1 + n - (2 * j.1) % n + 2 * j.1 =
            iv.1 + n - (2 * j.1) % n + ((2 * j.1) % n + n * (2 * j.1 / n)) by
              rw [Nat.mod_add_div],
          show iv.1 + n - (2 * j.1) % n + ((2 * j.1) % n + n * (2 * j.1 / n)) =
            iv.1 + n * (1 + 2 * j.1 / n) by omega,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt iv.2])
      (fun j₁ _ j₂ _ heq => by
        have hval := congrArg Fin.val heq
        dsimp only at hval
        have h1 : 2 * j₁.1 < n := by omega
        have h2 : 2 * j₂.1 < n := by omega
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval
        have hadd := congrArg (fun t => (t + (n - iv.1)) % n) hval
        rw [Nat.mod_add_mod, Nat.mod_add_mod] at hadd
        have hiv := iv.2
        have hL : (iv.1 + n - 2 * j₁.1 + (n - iv.1)) % n = (n - 2 * j₁.1) % n := by
          rw [show iv.1 + n - 2 * j₁.1 + (n - iv.1) = (n - 2 * j₁.1) + n by omega, Nat.add_mod_right]
        have hR : (iv.1 + n - 2 * j₂.1 + (n - iv.1)) % n = (n - 2 * j₂.1) % n := by
          rw [show iv.1 + n - 2 * j₂.1 + (n - iv.1) = (n - 2 * j₂.1) + n by omega, Nat.add_mod_right]
        rw [hL, hR] at hadd
        by_cases hz1 : j₁.1 = 0 <;> by_cases hz2 : j₂.1 = 0
        · exact Fin.ext (by omega)
        · rw [hz1, Nat.mul_zero, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hadd; omega
        · rw [hz2, Nat.mul_zero, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hadd; omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hadd
          exact Fin.ext (by omega))
      (fun s hs => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hs).2
        refine ⟨j, Finset.mem_univ j, Fin.ext ?_⟩
        dsimp only
        have hval : (s.1 + 2 * j.1) % n = iv.1 := congrArg Fin.val (e.injective (hj.trans hv_eq.symm))
        have h2j_lt : 2 * j.1 < n := by omega
        rw [Nat.mod_eq_of_lt h2j_lt, ← hval]
        have hs_lt := s.2
        by_cases hlt : s.1 + 2 * j.1 < n
        · rw [Nat.mod_eq_of_lt hlt, show s.1 + 2 * j.1 + n - 2 * j.1 = s.1 + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hs_lt]
        · have hsub : (s.1 + 2 * j.1) % n = s.1 + 2 * j.1 - n := by
            have : s.1 + 2 * j.1 = n + (s.1 + 2 * j.1 - n) := by omega
            conv_lhs => rw [this]
            rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [hsub, show s.1 + 2 * j.1 - n + n - 2 * j.1 = s.1 by omega, Nat.mod_eq_of_lt hs_lt])).symm.trans
      (by simp)
  have hcycle_acyc_of_nonempty : ∀ F : Finset W, F.Nonempty → D.IsAcyclic (Finset.univ \ F) := by
    intro F ⟨x₀, hx₀⟩
    by_contra hnot
    obtain ⟨L, hlen2, hnd, hmemA, hcyc⟩ := exists_simple_dicycle_of_not_isAcyclic hnot
    have hL_not_x0 : x₀ ∉ L := fun h => (Finset.mem_sdiff.mp (hmemA x₀ h)).2 hx₀
    let i0 := (e.symm x₀).1
    let pos : W → ℕ := fun v => ((e.symm v).1 + n - i0) % n
    have hpos_ne0 : ∀ v ∈ L, 0 < pos v := by
      intro v hv
      by_contra h0
      have hz : pos v = 0 := by omega
      have heq : (e.symm v).1 = i0 := by
        dsimp only [pos] at hz
        have hv_lt := (e.symm v).2
        have hi0_lt := (e.symm x₀).2
        by_cases hle : i0 ≤ (e.symm v).1
        · rw [show (e.symm v).1 + n - i0 = ((e.symm v).1 - i0) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hz; omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hz; omega
      exact hL_not_x0 (e.symm.injective (Fin.ext heq) ▸ hv)
    have hpos_step : ∀ v ∈ L, ∀ w ∈ L, D.adj v w → pos w = pos v + 1 ∨ pos v = pos w + 1 := by
      intro v hv w hw hvw
      have hG : D.undirAdj (e (e.symm v)) (e (e.symm w)) := by
        rw [e.apply_symm_apply, e.apply_symm_apply]; exact Or.inl hvw
      have hpv_pos := hpos_ne0 v hv
      have hpw_pos := hpos_ne0 w hw
      have hpv_lt : pos v < n := Nat.mod_lt _ (by omega)
      have hpw_lt : pos w < n := Nat.mod_lt _ (by omega)
      have hadd1 : ∀ a b : Fin n, (a.1 + 1) % n = b.1 →
          ((a.1 + n - i0) % n + 1) % n = (b.1 + n - i0) % n := by
        intro a b hab
        rw [Nat.mod_add_mod, ← hab]
        have ha := a.2; have hi := (e.symm x₀).2
        by_cases ha1 : a.1 + 1 < n
        · rw [Nat.mod_eq_of_lt ha1]; congr 1; omega
        · have ha' : a.1 = n - 1 := by omega
          rw [ha', show n - 1 + 1 = n by omega, Nat.mod_self, Nat.zero_add]
          rw [show n - 1 + n - i0 + 1 = (n - i0) + n by omega, Nat.add_mod_right]
      rcases (hadj (e.symm v) (e.symm w)).mp hG with h1 | h2
      · have h := hadd1 (e.symm v) (e.symm w) h1
        change (pos v + 1) % n = pos w at h
        by_cases hlt : pos v + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at h; exact Or.inl h.symm
        · have : pos v + 1 = n := by omega
          rw [this, Nat.mod_self] at h; omega
      · have h := hadd1 (e.symm w) (e.symm v) h2
        change (pos w + 1) % n = pos v at h
        by_cases hlt : pos w + 1 < n
        · rw [Nat.mod_eq_of_lt hlt] at h; exact Or.inr h.symm
        · have : pos w + 1 = n := by omega
          rw [this, Nat.mod_self] at h; omega
    have hlen3 : 3 ≤ L.length := by
      by_contra hlt
      have h2 : L.length = 2 := by omega
      have h01 := hcyc ⟨0, by omega⟩
      have h10 := hcyc ⟨1, by omega⟩
      have h10' : D.adj (L[1]'(by omega)) (L[0]'(by omega)) := by
        have hmod : (1 + 1) % L.length = 0 := by rw [h2]
        have heq : L[(1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by congr 1
        rwa [heq] at h10
      have h01' : D.adj (L[0]'(by omega)) (L[1]'(by omega)) := by
        have hmod : (0 + 1) % L.length = 1 := by rw [h2]
        have heq : L[(0 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[1]'(by omega) := by congr 1
        rwa [heq] at h01
      exact hOr _ _ h01' h10'
    obtain ⟨im, _, him_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin L.length))
      (fun i => pos (L[i.1]'i.2)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    let ip : Fin L.length := ⟨(im.1 + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩
    let inx : Fin L.length := ⟨(im.1 + 1) % L.length, Nat.mod_lt _ (by omega)⟩
    have hmax_p : pos (L[ip.1]'ip.2) ≤ pos (L[im.1]'im.2) := him_max ip (Finset.mem_univ ip)
    have hmax_n : pos (L[inx.1]'inx.2) ≤ pos (L[im.1]'im.2) := him_max inx (Finset.mem_univ inx)
    have hadj_p : D.adj (L[ip.1]'ip.2) (L[im.1]'im.2) := by
      have h := hcyc ip
      have hmod : (ip.1 + 1) % L.length = im.1 := by
        dsimp only [ip]; rw [Nat.mod_add_mod, show im.1 + L.length - 1 + 1 = im.1 + L.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt im.2]
      have heq : L[(ip.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[im.1]'im.2 := by congr 1
      rwa [heq] at h
    have hadj_n : D.adj (L[im.1]'im.2) (L[inx.1]'inx.2) := hcyc im
    have hp_eq : pos (L[ip.1]'ip.2) + 1 = pos (L[im.1]'im.2) := by
      rcases hpos_step _ (List.getElem_mem ip.2) _ (List.getElem_mem im.2) hadj_p with h | h <;> omega
    have hn_eq : pos (L[inx.1]'inx.2) + 1 = pos (L[im.1]'im.2) := by
      rcases hpos_step _ (List.getElem_mem im.2) _ (List.getElem_mem inx.2) hadj_n with h | h <;> omega
    have hpos_inj : Function.Injective pos := fun u v huv => by
      dsimp only [pos] at huv
      have hu_lt := (e.symm u).2; have hv_lt := (e.symm v).2; have hi_lt := (e.symm x₀).2
      have hadd := congrArg (fun t => (t + i0) % n) huv
      rw [Nat.mod_add_mod, Nat.mod_add_mod] at hadd
      have hL : ((e.symm u).1 + n - i0 + i0) % n = (e.symm u).1 := by
        rw [show (e.symm u).1 + n - i0 + i0 = (e.symm u).1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
      have hR : ((e.symm v).1 + n - i0 + i0) % n = (e.symm v).1 := by
        rw [show (e.symm v).1 + n - i0 + i0 = (e.symm v).1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hv_lt]
      rw [hL, hR] at hadd
      exact e.symm.injective (Fin.ext hadd)
    have hpeq : pos (L[ip.1]'ip.2) = pos (L[inx.1]'inx.2) := by omega
    have hip_eq_inx : ip = inx :=
      (List.nodup_iff_injective_getElem.mp hnd) (hpos_inj hpeq)
    have hval := congrArg Fin.val hip_eq_inx
    dsimp only [ip, inx] at hval
    have him_lt := im.2
    have h2 : (im.1 + 2) % L.length = im.1 := by
      have h := congrArg (fun t => (t + 1) % L.length) hval
      rw [Nat.mod_add_mod, Nat.mod_add_mod] at h
      rw [show im.1 + L.length - 1 + 1 = im.1 + L.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt him_lt] at h
      rw [show im.1 + 2 = im.1 + 1 + 1 by omega]; exact h.symm
    by_cases hlt2 : im.1 + 2 < L.length
    · rw [Nat.mod_eq_of_lt hlt2] at h2; omega
    · have hsub : (im.1 + 2) % L.length = im.1 + 2 - L.length := by
        have : im.1 + 2 = L.length + (im.1 + 2 - L.length) := by omega
        conv_lhs => rw [this]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [hsub] at h2; omega
  have hcycle_acyc_empty : n ≤ q → D.IsAcyclic Finset.univ := fun hnq => by
    by_contra hnot
    obtain ⟨L, hlen2, hnd, _, hcyc⟩ := exists_simple_dicycle_of_not_isAcyclic hnot
    have hgt := hQD L (by omega) hnd hcyc
    have hle : L.length ≤ n := by
      calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
        _ ≤ Fintype.card W := Finset.card_le_univ _
        _ = n := by rw [← Fintype.card_fin n]; exact Fintype.card_congr e.symm
    omega
  let μ : Finset W → ℝ := fun F =>
    ((Finset.univ.filter fun s : Fin n => cycleShiftSet hn1 e k₁ s = F).card : ℝ) * ((1 - α) / (n : ℝ)) +
    (if 0 < r then
      ((Finset.univ.filter fun s : Fin n => cycleShiftSet hn1 e k₂ s = F).card : ℝ) * (α / (n : ℝ))
     else 0)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine ⟨μ, ?_, ?_, ?_, ?_⟩
  · intro F; dsimp only [μ]
    have h1 : 0 ≤ ((Finset.univ.filter fun s : Fin n => cycleShiftSet hn1 e k₁ s = F).card : ℝ) * ((1 - α) / (n : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (le_of_lt hn_pos))
    split_ifs
    · exact add_nonneg h1 (mul_nonneg (Nat.cast_nonneg _) (div_nonneg hα_nn (le_of_lt hn_pos)))
    · linarith
  · have hsum_fib : ∀ (k : ℕ),
        (∑ F : Finset W, ((Finset.univ.filter fun s : Fin n => cycleShiftSet hn1 e k s = F).card : ℝ)) = (n : ℝ) := by
      intro k
      rw [← Nat.cast_sum]
      have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset (Finset W))) (f := cycleShiftSet hn1 e k) (fun _ _ => Finset.mem_univ _)
      simp only [Finset.card_univ, Fintype.card_fin] at h
      exact_mod_cast h.symm
    dsimp only [μ]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hsum_fib k₁]
    by_cases hr0 : 0 < r
    · simp only [hr0, ite_true, ← Finset.sum_mul, hsum_fib k₂]
      field_simp [ne_of_gt hn_pos]; ring
    · have hr_eq0 : r = 0 := by omega
      have hα0 : α = 0 := by simp [α, hr_eq0]
      simp only [hr0, ite_false, Finset.sum_const_zero, add_zero, hα0, sub_zero]
      field_simp [ne_of_gt hn_pos]
  · intro F hpos
    by_cases h1 : ∃ s : Fin n, cycleShiftSet hn1 e k₁ s = F
    · obtain ⟨s, rfl⟩ := h1
      refine ⟨hshift_indep k₁ h2k1 s, ?_⟩
      by_cases hk1_0 : k₁ = 0
      · have hnq : n ≤ q := by
          have := hdiv; rw [hk1_0, Nat.mul_zero, Nat.zero_add] at this; omega
        exact (hcycle_acyc_empty hnq).mono (Finset.sdiff_subset)
      · exact hcycle_acyc_of_nonempty _ ⟨e ⟨s.1 % n, Nat.mod_lt _ (by omega)⟩,
          Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩⟩
    · have hr0 : 0 < r := by
        by_contra hr_not
        have hfilt : (Finset.univ.filter fun s : Fin n => cycleShiftSet hn1 e k₁ s = F) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun s hs => h1 ⟨s, (Finset.mem_filter.mp hs).2⟩
        simp [μ, hfilt, hr_not] at hpos
      have h2 : ∃ s : Fin n, cycleShiftSet hn1 e k₂ s = F := by
        by_contra hno2
        have hf1 : (Finset.univ.filter fun s : Fin n => cycleShiftSet hn1 e k₁ s = F) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun s hs => h1 ⟨s, (Finset.mem_filter.mp hs).2⟩
        have hf2 : (Finset.univ.filter fun s : Fin n => cycleShiftSet hn1 e k₂ s = F) = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun s hs => hno2 ⟨s, (Finset.mem_filter.mp hs).2⟩
        simp [μ, hf1, hf2] at hpos
      obtain ⟨s, rfl⟩ := h2
      refine ⟨hshift_indep k₂ (h2k2 hr0) s, hcycle_acyc_of_nonempty _
        ⟨e ⟨s.1 % n, Nat.mod_lt _ (by omega)⟩,
          Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩⟩⟩
  · intro v
    have hfib_v : ∀ (k : ℕ), 2 * k ≤ n →
        (∑ F ∈ Finset.univ.filter (fun F : Finset W => v ∈ F),
          ((Finset.univ.filter fun s : Fin n => cycleShiftSet hn1 e k s = F).card : ℝ)) = (k : ℝ) := by
      intro k h2k
      rw [← Nat.cast_sum]
      have h := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter fun s : Fin n => v ∈ cycleShiftSet hn1 e k s)
        (t := Finset.univ.filter fun F : Finset W => v ∈ F)
        (f := cycleShiftSet hn1 e k)
        (fun s hs => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2⟩)
      have heq_f : ∀ F ∈ Finset.univ.filter (fun F : Finset W => v ∈ F),
          (Finset.univ.filter fun s : Fin n => cycleShiftSet hn1 e k s = F).card =
          ((Finset.univ.filter fun s : Fin n => v ∈ cycleShiftSet hn1 e k s).filter
            fun s => cycleShiftSet hn1 e k s = F).card := by
        intro F hF
        congr 1; ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hs => ⟨hs.symm ▸ (Finset.mem_filter.mp hF).2, hs⟩, fun hs => hs.2⟩
      rw [Finset.sum_congr rfl heq_f, ← h, hshift_count k h2k v]
    dsimp only [μ]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, hfib_v k₁ h2k1]
    have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hdivR : ((q : ℝ) + 1) * (k₁ : ℝ) + (r : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
    by_cases hr0 : 0 < r
    · simp only [hr0, ite_true, ← Finset.sum_mul, hfib_v k₂ (h2k2 hr0)]
      have hk2R : (k₂ : ℝ) = (k₁ : ℝ) + 1 := by exact_mod_cast rfl
      rw [hk2R]; dsimp only [α]
      field_simp [ne_of_gt hn_pos, ne_of_gt hq1_pos]; nlinarith
    · have hr_eq0 : r = 0 := by omega
      have hα0 : α = 0 := by simp [α, hr_eq0]
      have hrR : (r : ℝ) = 0 := by exact_mod_cast hr_eq0
      simp only [hr0, ite_false, Finset.sum_const_zero, add_zero, hα0, sub_zero]
      field_simp [ne_of_gt hn_pos, ne_of_gt hq1_pos]; nlinarith

/-- Acyclicity helper for Case 5 (leaf-face ear attachment): lifting an acyclic complement on `V \ P`
with an ear coloring `φ` that hits every directed cycle around `Q = a :: P ++ [b]` yields an acyclic
complement on `V`. -/
private lemma ear_lift_isAcyclic {W : Type*} [Fintype W] [DecidableEq W]
    {D : Digraph W} {q : ℕ} (hOr : D.IsOriented)
    (P : List W) (a b : W)
    (hP_pos : 1 ≤ P.length) (hP_nd : P.Nodup) (haP : a ∉ P) (hbP : b ∉ P)
    (hab : D.undirAdj a b)
    (hedge : ∀ x ∈ P, ∀ y : W,
      D.undirAdj x y ↔ ∃ (i : ℕ) (hi : i + 1 < (a :: P ++ [b]).length),
        ((a :: P ++ [b])[i]'(by omega) = x ∧ (a :: P ++ [b])[i + 1]'hi = y) ∨
        ((a :: P ++ [b])[i]'(by omega) = y ∧ (a :: P ++ [b])[i + 1]'hi = x))
    (φ : Fin P.length → Fin (q + 1))
    (hφ_hits :
      ((∀ i : Fin (a :: P ++ [b]).length,
          D.adj ((a :: P ++ [b])[i.1]'i.2)
            ((a :: P ++ [b])[(i.1 + 1) % (a :: P ++ [b]).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega))))) ∨
       (∀ i : Fin (a :: P ++ [b]).length,
          D.adj ((a :: P ++ [b])[(i.1 + 1) % (a :: P ++ [b]).length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega))))
            ((a :: P ++ [b])[i.1]'i.2))) →
      ∀ c : Fin (q + 1), 2 ≤ c.1 → ∃ i : Fin P.length, φ i = c)
    (F' : Finset {v : W // v ∉ P}) (c : Fin (q + 1))
    (hacyc' : (D.induce (fun v : W => v ∉ P)).IsAcyclic (Finset.univ \ F'))
    (hc2_of_out : (⟨a, haP⟩ : {v : W // v ∉ P}) ∉ F' → (⟨b, hbP⟩ : {v : W // v ∉ P}) ∉ F' → 2 ≤ c.1) :
    D.IsAcyclic (Finset.univ \
      (F'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
        (Finset.univ.filter fun i : Fin P.length => φ i = c).image (fun i => P[i.1]'i.2))) := by
  let D' := D.induce (fun v : W => v ∉ P)
  let a' : {v : W // v ∉ P} := ⟨a, haP⟩
  let b' : {v : W // v ∉ P} := ⟨b, hbP⟩
  have hab_ne : a ≠ b := fun h => D.undirAdj_irrefl a (h ▸ hab)
  let Q : List W := a :: P ++ [b]
  have hQ_len : Q.length = P.length + 2 := by simp [Q]
  have hQ_nd : Q.Nodup := by
    have h1 : (P ++ [b]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hP_nd, List.nodup_singleton b, fun x hx y hy heq => ?_⟩
      rw [List.mem_singleton.mp hy] at heq; exact hbP (heq ▸ hx)
    exact List.nodup_cons.mpr ⟨fun h => by
      rcases List.mem_append.mp h with h1 | h2
      · exact haP h1
      · exact hab_ne (List.mem_singleton.mp h2), h1⟩
  have hQ_0 : Q[0]'(by omega) = a := rfl
  have hQ_mid : ∀ (i : ℕ) (hi : i < P.length), Q[i + 1]'(by omega) = P[i]'hi := fun i hi => by
    simp [Q, List.getElem_append_left hi]
  have hQ_last : Q[P.length + 1]'(by omega) = b := by
    simp [Q, List.getElem_append_right (le_refl P.length)]
  have hQ_inj : ∀ i j : Fin Q.length, Q[i.1]'i.2 = Q[j.1]'j.2 → i = j :=
    List.nodup_iff_injective_getElem.mp hQ_nd
  let liftSet : Finset W := F'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪
    (Finset.univ.filter fun i : Fin P.length => φ i = c).image (fun i => P[i.1]'i.2)
  change D.IsAcyclic (Finset.univ \ liftSet)
  by_contra hnot
  obtain ⟨L, hlen2, hnd, hmemA, hcyc⟩ := exists_simple_dicycle_of_not_isAcyclic hnot
  have hlen3 : 3 ≤ L.length := by
    by_contra hlt
    have h2 : L.length = 2 := by omega
    have h01 := hcyc ⟨0, by omega⟩
    have h10 := hcyc ⟨1, by omega⟩
    have hmod01 : (0 + 1) % L.length = 1 := by rw [h2]
    have hmod10 : (1 + 1) % L.length = 0 := by rw [h2]
    have heq01 : L[(0 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[1]'(by omega) := by congr 1
    have heq10 : L[(1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by congr 1
    rw [heq01] at h01
    rw [heq10] at h10
    exact hOr _ _ h01 h10
  by_cases hdisjP : ∀ x ∈ L, x ∉ P
  · let L' : List {v : W // v ∉ P} := L.attach.map fun x => ⟨x.1, hdisjP x.1 x.2⟩
    have hL'_len : L'.length = L.length := by simp [L']
    refine not_isAcyclic_of_dicycle (D := D') (A := Finset.univ \ F') L'
      (by omega) (fun x hx => ?_) (fun i => ?_) hacyc'
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
      have hyA := (Finset.mem_sdiff.mp (hmemA y.1 y.2)).2
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hyF' => hyA ?_⟩
      exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨⟨y.1, hdisjP y.1 y.2⟩, hyF', rfl⟩)
    · have hi := hcyc ⟨i.1, hL'_len ▸ i.2⟩
      have h1 : (L'[i.1]'i.2).1 = L[i.1]'(hL'_len ▸ i.2) := by simp [L']
      have hidx : (i.1 + 1) % L'.length = (i.1 + 1) % L.length := congrArg ((i.1 + 1) % ·) hL'_len
      have hlt' : (i.1 + 1) % L.length < L'.length := by
        have := Nat.mod_lt (i.1 + 1) (by omega : 0 < L.length); omega
      have h2 : (L'[(i.1 + 1) % L'.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega)))).1 =
          L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
        calc (L'[(i.1 + 1) % L'.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega)))).1
            = (L'[(i.1 + 1) % L.length]'hlt').1 := by congr 1; congr 1
          _ = L[(i.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by simp [L']
      change D.adj (L'[i.1]'i.2).1 (L'[(i.1 + 1) % L'.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega)))).1
      rw [h1, h2]; exact hi
  · push Not at hdisjP
    obtain ⟨x₀, hx₀L, hx₀P⟩ := hdisjP
    have hnbr_Q : ∀ (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ P.length) (y : W),
        D.undirAdj (Q[t]'(by omega)) y → y = Q[t - 1]'(by omega) ∨ y = Q[t + 1]'(by omega) := by
      intro t ht1 ht2 y hadj
      have hQt_P : Q[t]'(by omega) ∈ P := by
        have : Q[t]'(by omega) = P[t - 1]'(by omega) := by
          calc Q[t]'(by omega) = Q[(t - 1) + 1]'(by omega) := by congr 1; omega
            _ = P[t - 1]'(by omega) := hQ_mid (t - 1) (by omega)
        rw [this]; exact List.getElem_mem _
      obtain ⟨idx, hidx, hpair⟩ := (hedge _ hQt_P y).mp hadj
      have hidx' : idx + 1 < Q.length := hidx
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have heq : idx = t := congrArg Fin.val (hQ_inj ⟨idx, by omega⟩ ⟨t, by omega⟩ h1)
        right; rw [← h2]; congr 1; omega
      · have heq : idx + 1 = t := congrArg Fin.val (hQ_inj ⟨idx + 1, hidx'⟩ ⟨t, by omega⟩ h2)
        left; rw [← h1]; congr 1; omega
    have hL_inj : ∀ i j : Fin L.length, L[i.1]'i.2 = L[j.1]'j.2 → i = j :=
      List.nodup_iff_injective_getElem.mp hnd
    obtain ⟨t₀_p, ht₀_p, hPt0⟩ := List.getElem_of_mem hx₀P
    obtain ⟨j₀, hj₀, hLj0⟩ := List.getElem_of_mem hx₀L
    have hL_j0_Q : L[j₀]'hj₀ = Q[t₀_p + 1]'(by omega) := hLj0.trans (hPt0.symm.trans (hQ_mid t₀_p ht₀_p).symm)
    have hstep_j0 : L[(j₀ + 1) % L.length]'(Nat.mod_lt _ (by omega)) = Q[t₀_p]'(by omega) ∨
        L[(j₀ + 1) % L.length]'(Nat.mod_lt _ (by omega)) = Q[t₀_p + 2]'(by omega) := by
      have hG : D.undirAdj (Q[t₀_p + 1]'(by omega)) (L[(j₀ + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
        rw [← hL_j0_Q]; exact Or.inl (hcyc ⟨j₀, hj₀⟩)
      simpa using hnbr_Q (t₀_p + 1) (by omega) (by omega) _ hG
    have hne_prev_next : ∀ j : Fin L.length,
        L[(j.1 + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) ≠
        L[(j.1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
      intro j h
      have heq := congrArg Fin.val (hL_inj ⟨(j.1 + L.length - 1) % L.length, Nat.mod_lt _ (by omega)⟩
        ⟨(j.1 + 1) % L.length, Nat.mod_lt _ (by omega)⟩ h)
      dsimp only at heq
      have h2 := congrArg (fun z => (z + 1) % L.length) heq
      rw [Nat.mod_add_mod, Nat.mod_add_mod, show j.1 + L.length - 1 + 1 = j.1 + L.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt j.2] at h2
      have hjlt := j.2
      by_cases hlt : j.1 + 2 < L.length
      · rw [show j.1 + 1 + 1 = j.1 + 2 by omega, Nat.mod_eq_of_lt hlt] at h2; omega
      · have hsub : (j.1 + 1 + 1) % L.length = j.1 + 2 - L.length := by
          have : j.1 + 1 + 1 = L.length + (j.1 + 2 - L.length) := by omega
          conv_lhs => rw [this]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at h2; omega
    have htrav : (∃ s : ℕ, s < L.length ∧
        ∀ (t : ℕ) (ht : t < Q.length), L[(s + t) % L.length]'(Nat.mod_lt _ (by omega)) = Q[t]'ht) ∨
      (∃ s : ℕ, s < L.length ∧
        ∀ (t : ℕ) (ht : t < Q.length), L[(s + t) % L.length]'(Nat.mod_lt _ (by omega)) =
          Q[Q.length - 1 - t]'(by omega)) := by
      rcases hstep_j0 with hback | hfwd
      · right
        have hup : ∀ (k : ℕ) (hk : k ≤ P.length - t₀_p),
            L[(j₀ + k * (L.length - 1)) % L.length]'(Nat.mod_lt _ (by omega)) = Q[t₀_p + 1 + k]'(by omega) ∧
            L[(j₀ + k * (L.length - 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) = Q[t₀_p + k]'(by omega) := by
          intro k hk
          induction k with
          | zero =>
            refine ⟨by simpa [Nat.mod_eq_of_lt hj₀] using hL_j0_Q, by simpa using hback⟩
          | succ k ihk =>
            obtain ⟨hcur, hnext⟩ := ihk (by omega)
            let idx : ℕ := (j₀ + k * (L.length - 1)) % L.length
            let prev : ℕ := (j₀ + (k + 1) * (L.length - 1)) % L.length
            have hprev_succ : (prev + 1) % L.length = idx := by
              dsimp only [prev, idx]
              rw [Nat.mod_add_mod,
                show j₀ + (k + 1) * (L.length - 1) + 1 = j₀ + k * (L.length - 1) + L.length by
                  have : (k + 1) * (L.length - 1) = k * (L.length - 1) + (L.length - 1) := by ring
                  omega,
                Nat.add_mod_right]
            have hprev_eq_pred : prev = (idx + L.length - 1) % L.length := by
              dsimp only [prev, idx]
              rw [show j₀ + (k + 1) * (L.length - 1) = j₀ + k * (L.length - 1) + (L.length - 1) by ring,
                ← Nat.mod_add_mod]
              congr 1; omega
            have hG : D.undirAdj (Q[t₀_p + 1 + k]'(by omega)) (L[prev]'(Nat.mod_lt _ (by omega))) := by
              rw [← hcur]; right
              have hc := hcyc ⟨prev, Nat.mod_lt _ (by omega)⟩
              have heq : L[(prev + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[idx]'(Nat.mod_lt _ (by omega)) := by
                congr 1
              rwa [heq] at hc
            have hne : L[prev]'(Nat.mod_lt _ (by omega)) ≠ Q[t₀_p + k]'(by omega) := by
              intro hEq
              apply hne_prev_next ⟨idx, Nat.mod_lt _ (by omega)⟩
              have h1 : L[(idx + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) =
                  L[prev]'(Nat.mod_lt _ (by omega)) := by congr 1; exact hprev_eq_pred.symm
              have h2 : L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) = Q[t₀_p + k]'(by omega) := by
                have : (idx + 1) % L.length = (j₀ + k * (L.length - 1) + 1) % L.length := by
                  dsimp only [idx]; rw [Nat.mod_add_mod]
                calc _ = L[(j₀ + k * (L.length - 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
                  _ = Q[t₀_p + k]'(by omega) := hnext
              rw [h1, h2]; exact hEq
            refine ⟨?_, ?_⟩
            · rcases hnbr_Q (t₀_p + 1 + k) (by omega) (by omega) _ hG with h1 | h2
              · have heq : Q[t₀_p + 1 + k - 1]'(by omega) = Q[t₀_p + k]'(by omega) := by congr 1; omega
                exact absurd (h1.trans heq) hne
              · have heq : Q[t₀_p + 1 + k + 1]'(by omega) = Q[t₀_p + 1 + (k + 1)]'(by omega) := rfl
                exact h2.trans heq
            · have hrew : (j₀ + (k + 1) * (L.length - 1) + 1) % L.length = idx := by
                rw [← Nat.mod_add_mod]; exact hprev_succ
              have heqL : L[(j₀ + (k + 1) * (L.length - 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
                  L[idx]'(Nat.mod_lt _ (by omega)) := by congr 1
              rw [heqL, hcur]; congr 1; omega
        let s : ℕ := (j₀ + (P.length - t₀_p) * (L.length - 1)) % L.length
        have hs_lt : s < L.length := Nat.mod_lt _ (by omega)
        obtain ⟨hs0, hs1⟩ := hup (P.length - t₀_p) le_rfl
        have hs0' : L[s]'hs_lt = Q[Q.length - 1]'(by omega) := by
          have heq : Q[t₀_p + 1 + (P.length - t₀_p)]'(by omega) = Q[Q.length - 1]'(by omega) := by congr 1; omega
          exact hs0.trans heq
        have hs1' : L[(s + 1) % L.length]'(Nat.mod_lt _ (by omega)) = Q[Q.length - 2]'(by omega) := by
          have hmod : (s + 1) % L.length = (j₀ + (P.length - t₀_p) * (L.length - 1) + 1) % L.length := by
            dsimp only [s]; rw [Nat.mod_add_mod]
          calc L[(s + 1) % L.length]'(Nat.mod_lt _ (by omega))
              = L[(j₀ + (P.length - t₀_p) * (L.length - 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
            _ = Q[t₀_p + (P.length - t₀_p)]'(by omega) := hs1
            _ = Q[Q.length - 2]'(by omega) := by congr 1; omega
        have hdown : ∀ (t : ℕ) (ht : t + 1 < Q.length),
            L[(s + t) % L.length]'(Nat.mod_lt _ (by omega)) = Q[Q.length - 1 - t]'(by omega) ∧
            L[(s + t + 1) % L.length]'(Nat.mod_lt _ (by omega)) = Q[Q.length - 2 - t]'(by omega) := by
          intro t ht
          induction t with
          | zero =>
            refine ⟨?_, by simpa using hs1'⟩
            have hmod : (s + 0) % L.length = s := by rw [Nat.add_zero, Nat.mod_eq_of_lt hs_lt]
            have heq : L[(s + 0) % L.length]'(Nat.mod_lt _ (by omega)) = L[s]'hs_lt := by congr 1
            rw [heq]; simpa using hs0'
          | succ t iht =>
            obtain ⟨hprev, hcur⟩ := iht (by omega)
            let idx : ℕ := (s + t + 1) % L.length
            have hmod_nxt : (idx + 1) % L.length = (s + (t + 1) + 1) % L.length := by
              dsimp only [idx]; rw [Nat.mod_add_mod, Nat.add_assoc s t 1]
            have hG : D.undirAdj (Q[Q.length - 2 - t]'(by omega))
                (L[(s + (t + 1) + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
              rw [← hcur]; left
              have hc := hcyc ⟨idx, Nat.mod_lt _ (by omega)⟩
              have heq : L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
                  L[(s + (t + 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
              rwa [heq] at hc
            have hne : L[(s + (t + 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) ≠
                Q[Q.length - 1 - t]'(by omega) := by
              intro hEq
              apply hne_prev_next ⟨idx, Nat.mod_lt _ (by omega)⟩
              have h1 : L[(idx + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) =
                  Q[Q.length - 1 - t]'(by omega) := by
                have hmod : (idx + L.length - 1) % L.length = (s + t) % L.length := by
                  dsimp only [idx]
                  rw [show (s + t + 1) % L.length + L.length - 1 = (s + t + 1) % L.length + (L.length - 1) by omega,
                    Nat.mod_add_mod, show s + t + 1 + (L.length - 1) = (s + t) + L.length by omega,
                    Nat.add_mod_right]
                calc _ = L[(s + t) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
                  _ = Q[Q.length - 1 - t]'(by omega) := hprev
              have h2 : L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
                  Q[Q.length - 1 - t]'(by omega) := by
                calc _ = L[(s + (t + 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
                  _ = Q[Q.length - 1 - t]'(by omega) := hEq
              exact h1.trans h2.symm
            refine ⟨?_, ?_⟩
            · have h1 : L[(s + (t + 1)) % L.length]'(Nat.mod_lt _ (by omega)) =
                  L[(s + t + 1) % L.length]'(Nat.mod_lt _ (by omega)) := rfl
              have h2 : Q[Q.length - 2 - t]'(by omega) = Q[Q.length - 1 - (t + 1)]'(by omega) := by congr 1; omega
              rw [h1, hcur, h2]
            · rcases hnbr_Q (Q.length - 2 - t) (by omega) (by omega) _ hG with h1 | h2
              · have heq : Q[Q.length - 2 - t - 1]'(by omega) = Q[Q.length - 2 - (t + 1)]'(by omega) := rfl
                exact h1.trans heq
              · have heq : Q[Q.length - 2 - t + 1]'(by omega) = Q[Q.length - 1 - t]'(by omega) := by congr 1; omega
                exact absurd (h2.trans heq) hne
        refine ⟨s, hs_lt, fun t ht => ?_⟩
        by_cases htl : t + 1 < Q.length
        · exact (hdown t htl).1
        · have hteq : t = Q.length - 1 := by omega
          have h := (hdown (Q.length - 2) (by omega)).2
          have h1 : L[(s + t) % L.length]'(Nat.mod_lt _ (by omega)) =
              L[(s + (Q.length - 2) + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1; congr 1; omega
          have h2 : Q[Q.length - 1 - t]'(by omega) = Q[Q.length - 2 - (Q.length - 2)]'(by omega) := by
            congr 1; omega
          rw [h1, h2]; exact h
      · left
        have hback_step : ∀ (k : ℕ) (hk : k ≤ t₀_p + 1),
            L[(j₀ + k * (L.length - 1)) % L.length]'(Nat.mod_lt _ (by omega)) = Q[t₀_p + 1 - k]'(by omega) ∧
            L[(j₀ + k * (L.length - 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) = Q[t₀_p + 2 - k]'(by omega) := by
          intro k hk
          induction k with
          | zero =>
            refine ⟨by simpa [Nat.mod_eq_of_lt hj₀] using hL_j0_Q, by simpa using hfwd⟩
          | succ k ihk =>
            obtain ⟨hcur, hnext⟩ := ihk (by omega)
            let idx : ℕ := (j₀ + k * (L.length - 1)) % L.length
            let prev : ℕ := (j₀ + (k + 1) * (L.length - 1)) % L.length
            have hprev_succ : (prev + 1) % L.length = idx := by
              dsimp only [prev, idx]
              rw [Nat.mod_add_mod,
                show j₀ + (k + 1) * (L.length - 1) + 1 = j₀ + k * (L.length - 1) + L.length by
                  have : (k + 1) * (L.length - 1) = k * (L.length - 1) + (L.length - 1) := by ring
                  omega,
                Nat.add_mod_right]
            have hprev_eq_pred : prev = (idx + L.length - 1) % L.length := by
              dsimp only [prev, idx]
              rw [show j₀ + (k + 1) * (L.length - 1) = j₀ + k * (L.length - 1) + (L.length - 1) by ring,
                ← Nat.mod_add_mod]
              congr 1; omega
            have hG : D.undirAdj (Q[t₀_p + 1 - k]'(by omega)) (L[prev]'(Nat.mod_lt _ (by omega))) := by
              rw [← hcur]; right
              have hc := hcyc ⟨prev, Nat.mod_lt _ (by omega)⟩
              have heq : L[(prev + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[idx]'(Nat.mod_lt _ (by omega)) := by
                congr 1
              rwa [heq] at hc
            have hne : L[prev]'(Nat.mod_lt _ (by omega)) ≠ Q[t₀_p + 2 - k]'(by omega) := by
              intro hEq
              apply hne_prev_next ⟨idx, Nat.mod_lt _ (by omega)⟩
              have h1 : L[(idx + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) =
                  L[prev]'(Nat.mod_lt _ (by omega)) := by congr 1; exact hprev_eq_pred.symm
              have h2 : L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) = Q[t₀_p + 2 - k]'(by omega) := by
                have : (idx + 1) % L.length = (j₀ + k * (L.length - 1) + 1) % L.length := by
                  dsimp only [idx]; rw [Nat.mod_add_mod]
                calc _ = L[(j₀ + k * (L.length - 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
                  _ = Q[t₀_p + 2 - k]'(by omega) := hnext
              rw [h1, h2]; exact hEq
            refine ⟨?_, ?_⟩
            · rcases hnbr_Q (t₀_p + 1 - k) (by omega) (by omega) _ hG with h1 | h2
              · have heq : Q[t₀_p + 1 - k - 1]'(by omega) = Q[t₀_p + 1 - (k + 1)]'(by omega) := rfl
                exact h1.trans heq
              · have heq : Q[t₀_p + 1 - k + 1]'(by omega) = Q[t₀_p + 2 - k]'(by omega) := by congr 1; omega
                exact absurd (h2.trans heq) hne
            · have hrew : (j₀ + (k + 1) * (L.length - 1) + 1) % L.length = idx := by
                rw [← Nat.mod_add_mod]; exact hprev_succ
              have heqL : L[(j₀ + (k + 1) * (L.length - 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
                  L[idx]'(Nat.mod_lt _ (by omega)) := by congr 1
              rw [heqL, hcur]; congr 1; omega
        let s : ℕ := (j₀ + (t₀_p + 1) * (L.length - 1)) % L.length
        have hs_lt : s < L.length := Nat.mod_lt _ (by omega)
        obtain ⟨hs0, hs1⟩ := hback_step (t₀_p + 1) le_rfl
        have hs0' : L[s]'hs_lt = Q[0]'(by omega) := by
          have heq : Q[t₀_p + 1 - (t₀_p + 1)]'(by omega) = Q[0]'(by omega) := by congr 1; omega
          exact hs0.trans heq
        have hs1' : L[(s + 1) % L.length]'(Nat.mod_lt _ (by omega)) = Q[1]'(by omega) := by
          have hmod : (s + 1) % L.length = (j₀ + (t₀_p + 1) * (L.length - 1) + 1) % L.length := by
            dsimp only [s]; rw [Nat.mod_add_mod]
          calc L[(s + 1) % L.length]'(Nat.mod_lt _ (by omega))
              = L[(j₀ + (t₀_p + 1) * (L.length - 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
            _ = Q[t₀_p + 2 - (t₀_p + 1)]'(by omega) := hs1
            _ = Q[1]'(by omega) := by congr 1; omega
        have hfwd_run : ∀ (t : ℕ) (ht : t + 1 < Q.length),
            L[(s + t) % L.length]'(Nat.mod_lt _ (by omega)) = Q[t]'(by omega) ∧
            L[(s + t + 1) % L.length]'(Nat.mod_lt _ (by omega)) = Q[t + 1]'(by omega) := by
          intro t ht
          induction t with
          | zero =>
            refine ⟨?_, by simpa using hs1'⟩
            have hmod : (s + 0) % L.length = s := by rw [Nat.add_zero, Nat.mod_eq_of_lt hs_lt]
            have heq : L[(s + 0) % L.length]'(Nat.mod_lt _ (by omega)) = L[s]'hs_lt := by congr 1
            rw [heq]; exact hs0'
          | succ t iht =>
            obtain ⟨hprev, hcur⟩ := iht (by omega)
            let idx : ℕ := (s + t + 1) % L.length
            have hmod_nxt : (idx + 1) % L.length = (s + (t + 1) + 1) % L.length := by
              dsimp only [idx]; rw [Nat.mod_add_mod, Nat.add_assoc s t 1]
            have hG : D.undirAdj (Q[t + 1]'(by omega))
                (L[(s + (t + 1) + 1) % L.length]'(Nat.mod_lt _ (by omega))) := by
              rw [← hcur]; left
              have hc := hcyc ⟨idx, Nat.mod_lt _ (by omega)⟩
              have heq : L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
                  L[(s + (t + 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
              rwa [heq] at hc
            have hne : L[(s + (t + 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) ≠ Q[t]'(by omega) := by
              intro hEq
              apply hne_prev_next ⟨idx, Nat.mod_lt _ (by omega)⟩
              have h1 : L[(idx + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) = Q[t]'(by omega) := by
                have hmod : (idx + L.length - 1) % L.length = (s + t) % L.length := by
                  dsimp only [idx]
                  rw [show (s + t + 1) % L.length + L.length - 1 = (s + t + 1) % L.length + (L.length - 1) by omega,
                    Nat.mod_add_mod, show s + t + 1 + (L.length - 1) = (s + t) + L.length by omega,
                    Nat.add_mod_right]
                calc _ = L[(s + t) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
                  _ = Q[t]'(by omega) := hprev
              have h2 : L[(idx + 1) % L.length]'(Nat.mod_lt _ (by omega)) = Q[t]'(by omega) := by
                calc _ = L[(s + (t + 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
                  _ = Q[t]'(by omega) := hEq
              exact h1.trans h2.symm
            refine ⟨?_, ?_⟩
            · have h1 : L[(s + (t + 1)) % L.length]'(Nat.mod_lt _ (by omega)) =
                  L[(s + t + 1) % L.length]'(Nat.mod_lt _ (by omega)) := rfl
              rw [h1]; exact hcur
            · rcases hnbr_Q (t + 1) (by omega) (by omega) _ hG with h1 | h2
              · have heq : Q[t + 1 - 1]'(by omega) = Q[t]'(by omega) := rfl
                exact absurd (h1.trans heq) hne
              · exact h2
        refine ⟨s, hs_lt, fun t ht => ?_⟩
        by_cases htl : t + 1 < Q.length
        · exact (hfwd_run t htl).1
        · have hteq : t = Q.length - 1 := by omega
          have h := (hfwd_run (Q.length - 2) (by omega)).2
          have h1 : L[(s + t) % L.length]'(Nat.mod_lt _ (by omega)) =
              L[(s + (Q.length - 2) + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1; congr 1; omega
          have h2 : Q[t]'ht = Q[Q.length - 2 + 1]'(by omega) := by congr 1; omega
          rw [h1, h2]; exact h
    have hQ_in_L : ∀ x ∈ Q, x ∈ L := by
      intro x hx
      obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hx
      rcases htrav with ⟨s, _, htr⟩ | ⟨s, _, htr⟩
      · rw [← htr t ht]; exact List.getElem_mem _
      · have := htr (Q.length - 1 - t) (by omega)
        have hQeq : Q[Q.length - 1 - (Q.length - 1 - t)]'(by omega) = Q[t]'ht := by congr 1; omega
        rw [← hQeq, ← this]; exact List.getElem_mem _
    have ha_notF : a' ∉ F' := fun haF =>
      (Finset.mem_sdiff.mp (hmemA a (hQ_in_L a (by simp [Q])))).2
        (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨a', haF, rfl⟩))
    have hb_notF : b' ∉ F' := fun hbF =>
      (Finset.mem_sdiff.mp (hmemA b (hQ_in_L b (by simp [Q])))).2
        (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨b', hbF, rfl⟩))
    have hc2 : 2 ≤ c.1 := hc2_of_out ha_notF hb_notF
    have hnot_dir : ¬ ((∀ i : Fin Q.length, D.adj (Q[i.1]'i.2) (Q[(i.1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega))))) ∨
        (∀ i : Fin Q.length, D.adj (Q[(i.1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega)))) (Q[i.1]'i.2))) := by
      intro hdir
      obtain ⟨i, hi⟩ := hφ_hits hdir c hc2
      have hPi_Q : P[i.1]'i.2 ∈ Q := by simp [Q, List.getElem_mem i.2]
      have hPi_not : P[i.1]'i.2 ∉ liftSet := (Finset.mem_sdiff.mp (hmemA _ (hQ_in_L _ hPi_Q))).2
      exact hPi_not (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩))
    have hL_ge_Q : Q.length ≤ L.length := by
      have hsub' : Q.toFinset ⊆ L.toFinset := fun x hx =>
        List.mem_toFinset.mpr (hQ_in_L x (List.mem_toFinset.mp hx))
      calc Q.length = Q.toFinset.card := (List.toFinset_card_of_nodup hQ_nd).symm
        _ ≤ L.toFinset.card := Finset.card_le_card hsub'
        _ = L.length := List.toFinset_card_of_nodup hnd
    have hshortcut : ∀ (u v : {x : W // x ∉ P}) (s : ℕ) (hs : s < L.length),
        D.adj u.1 v.1 →
        L[s]'hs = u.1 →
        L[(s + (Q.length - 1)) % L.length]'(Nat.mod_lt _ (by omega)) = v.1 →
        (∀ (t : ℕ) (ht : t < Q.length), L[(s + t) % L.length]'(Nat.mod_lt _ (by omega)) ∈ Q) →
        False := by
      intro u v s hs huv hLs hLv hsegQ
      have hL_gt_Q : Q.length < L.length := by
        by_contra hle
        have heqL : L.length = Q.length := by omega
        have hc := hcyc ⟨(s + (Q.length - 1)) % L.length, Nat.mod_lt _ (by omega)⟩
        have hmod : ((s + (Q.length - 1)) % L.length + 1) % L.length = s := by
          rw [Nat.mod_add_mod, show s + (Q.length - 1) + 1 = s + L.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hs]
        have hvu : D.adj v.1 u.1 := by
          rw [← hLv, ← hLs]
          have heq : L[((s + (Q.length - 1)) % L.length + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[s]'hs := by
            congr 1
          rwa [heq] at hc
        exact hOr u.1 v.1 huv hvu
      have hout_notP : ∀ (r : ℕ), Q.length ≤ r → r < L.length →
          L[(s + r) % L.length]'(Nat.mod_lt _ (by omega)) ∉ P := by
        intro r hr1 hr2 hmemP
        obtain ⟨i, hi, hPi⟩ := List.getElem_of_mem hmemP
        have hQ_mem : P[i]'hi ∈ Q := by simp [Q, List.getElem_mem hi]
        have hseg_eq : (Finset.univ.image fun t : Fin Q.length =>
            L[(s + t.1) % L.length]'(Nat.mod_lt _ (by omega))) = Q.toFinset := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx; obtain ⟨t', _, rfl⟩ := Finset.mem_image.mp hx
            exact List.mem_toFinset.mpr (hsegQ t'.1 t'.2)
          · rw [List.toFinset_card_of_nodup hQ_nd, Finset.card_image_of_injective]
            · simp
            · intro t₁ t₂ heq
              have h1 := congrArg Fin.val (hL_inj ⟨(s + t₁.1) % L.length, Nat.mod_lt _ (by omega)⟩
                ⟨(s + t₂.1) % L.length, Nat.mod_lt _ (by omega)⟩ heq)
              dsimp only at h1
              have hadd := congrArg (fun z => (z + (L.length - s)) % L.length) h1
              rw [Nat.mod_add_mod, Nat.mod_add_mod,
                show s + t₁.1 + (L.length - s) = t₁.1 + L.length by omega,
                show s + t₂.1 + (L.length - s) = t₂.1 + L.length by omega,
                Nat.add_mod_right, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hadd
              exact Fin.ext hadd
        have hmem_img : L[(s + r) % L.length]'(Nat.mod_lt _ (by omega)) ∈
            Finset.univ.image fun t' : Fin Q.length => L[(s + t'.1) % L.length]'(Nat.mod_lt _ (by omega)) := by
          rw [hseg_eq, List.mem_toFinset, ← hPi]; exact hQ_mem
        obtain ⟨t', _, ht'eq⟩ := Finset.mem_image.mp hmem_img
        have h1 := congrArg Fin.val (hL_inj ⟨(s + t'.1) % L.length, Nat.mod_lt _ (by omega)⟩
          ⟨(s + r) % L.length, Nat.mod_lt _ (by omega)⟩ ht'eq)
        dsimp only at h1
        have hadd := congrArg (fun z => (z + (L.length - s)) % L.length) h1
        rw [Nat.mod_add_mod, Nat.mod_add_mod,
          show s + t'.1 + (L.length - s) = t'.1 + L.length by omega,
          show s + r + (L.length - s) = r + L.length by omega,
          Nat.add_mod_right, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hr2] at hadd
        omega
      have hnotF' : ∀ (x : {z : W // z ∉ P}), x.1 ∈ L → x ∈ Finset.univ \ F' := fun x hxL => by
        have hnotLift := (Finset.mem_sdiff.mp (hmemA x.1 hxL)).2
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxF' =>
          hnotLift (Finset.mem_union_left _ (Finset.mem_map.mpr ⟨x, hxF', rfl⟩))⟩
      have hreach_ba : ∀ (d : ℕ), 1 ≤ d → d ≤ L.length - (Q.length - 1) →
          ∃ (hnotP : L[(s + (Q.length - 1) + d) % L.length]'(Nat.mod_lt _ (by omega)) ∉ P),
            Relation.TransGen (D'.stepIn (Finset.univ \ F')) v
              ⟨L[(s + (Q.length - 1) + d) % L.length]'(Nat.mod_lt _ (by omega)), hnotP⟩ := by
        intro d hd1 hdle
        induction d with
        | zero => omega
        | succ d ihd =>
          have hnotP_cur : L[(s + (Q.length - 1) + (d + 1)) % L.length]'(Nat.mod_lt _ (by omega)) ∉ P := by
            by_cases hlast : d + 1 = L.length - (Q.length - 1)
            · have hmod : (s + (Q.length - 1) + (d + 1)) % L.length = s := by
                rw [show s + (Q.length - 1) + (d + 1) = s + L.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hs]
              have heq : L[(s + (Q.length - 1) + (d + 1)) % L.length]'(Nat.mod_lt _ (by omega)) = u.1 := by
                calc _ = L[s]'hs := by congr 1
                  _ = u.1 := hLs
              rw [heq]; exact u.2
            · have hrew : (s + (Q.length - 1) + (d + 1)) % L.length =
                  (s + (Q.length - 1 + (d + 1))) % L.length := by congr 1; omega
              have heq : L[(s + (Q.length - 1) + (d + 1)) % L.length]'(Nat.mod_lt _ (by omega)) =
                  L[(s + (Q.length - 1 + (d + 1))) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
              rw [heq]; exact hout_notP (Q.length - 1 + (d + 1)) (by omega) (by omega)
          refine ⟨hnotP_cur, ?_⟩
          by_cases hd0 : d = 0
          · subst hd0
            have hc := hcyc ⟨(s + (Q.length - 1)) % L.length, Nat.mod_lt _ (by omega)⟩
            have hstep : D'.adj v ⟨L[(s + (Q.length - 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)), hnotP_cur⟩ := by
              change D.adj v.1 _; rw [← hLv]
              have hmod : ((s + (Q.length - 1)) % L.length + 1) % L.length = (s + (Q.length - 1) + 1) % L.length := by
                rw [Nat.mod_add_mod]
              have heq : L[((s + (Q.length - 1)) % L.length + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
                  L[(s + (Q.length - 1) + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
              rwa [heq] at hc
            exact Relation.TransGen.single
              ⟨hnotF' v (hLv ▸ List.getElem_mem _), hnotF' _ (List.getElem_mem _), hstep⟩
          · obtain ⟨hnotP_prev, hprev_reach⟩ := ihd (by omega) (by omega)
            have hc := hcyc ⟨(s + (Q.length - 1) + d) % L.length, Nat.mod_lt _ (by omega)⟩
            have hstep : D'.adj ⟨L[(s + (Q.length - 1) + d) % L.length]'(Nat.mod_lt _ (by omega)), hnotP_prev⟩
                ⟨L[(s + (Q.length - 1) + (d + 1)) % L.length]'(Nat.mod_lt _ (by omega)), hnotP_cur⟩ := by
              change D.adj _ _
              have hmod : ((s + (Q.length - 1) + d) % L.length + 1) % L.length =
                  (s + (Q.length - 1) + (d + 1)) % L.length := by rw [Nat.mod_add_mod, Nat.add_assoc]
              have heq : L[((s + (Q.length - 1) + d) % L.length + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
                  L[(s + (Q.length - 1) + (d + 1)) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
              rwa [heq] at hc
            exact Relation.TransGen.tail hprev_reach
              ⟨hnotF' _ (List.getElem_mem _), hnotF' _ (List.getElem_mem _), hstep⟩
      obtain ⟨hnotP_end, hreach_end⟩ := hreach_ba (L.length - (Q.length - 1)) (by omega) le_rfl
      have hend_eq : (⟨L[(s + (Q.length - 1) + (L.length - (Q.length - 1))) % L.length]'(Nat.mod_lt _ (by omega)),
          hnotP_end⟩ : {x : W // x ∉ P}) = u := by
        apply Subtype.ext; dsimp only
        have hmod : (s + (Q.length - 1) + (L.length - (Q.length - 1))) % L.length = s := by
          rw [show s + (Q.length - 1) + (L.length - (Q.length - 1)) = s + L.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hs]
        calc _ = L[s]'hs := by congr 1
          _ = u.1 := hLs
      rw [hend_eq] at hreach_end
      have huv_step : D'.stepIn (Finset.univ \ F') u v :=
        ⟨hnotF' u (hLs ▸ List.getElem_mem _), hnotF' v (hLv ▸ List.getElem_mem _), huv⟩
      exact hacyc' u (Relation.TransGen.trans (Relation.TransGen.single huv_step) hreach_end)
    rcases htrav with ⟨s, hs, htr⟩ | ⟨s, hs, htr⟩
    · have hab_dir : D.adj a b := by
        rcases hab with h1 | h2
        · exact h1
        · exfalso; apply hnot_dir; left; intro i
          by_cases hil : i.1 + 1 < Q.length
          · have hmod : (i.1 + 1) % Q.length = i.1 + 1 := Nat.mod_eq_of_lt hil
            have h1 := htr i.1 i.2
            have h2 := htr (i.1 + 1) hil
            have hc := hcyc ⟨(s + i.1) % L.length, Nat.mod_lt _ (by omega)⟩
            have hmod2 : ((s + i.1) % L.length + 1) % L.length = (s + (i.1 + 1)) % L.length := by
              rw [Nat.mod_add_mod, Nat.add_assoc]
            have heq2 : Q[(i.1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega))) = Q[i.1 + 1]'hil := by
              congr 1
            rw [heq2, ← h1, ← h2]
            have heqL : L[((s + i.1) % L.length + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
                L[(s + (i.1 + 1)) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
            rwa [heqL] at hc
          · have hi_last : i.1 = Q.length - 1 := by omega
            have hmod : (i.1 + 1) % Q.length = 0 := by
              rw [hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
            have heq1 : Q[i.1]'i.2 = b := by
              calc Q[i.1]'i.2 = Q[P.length + 1]'(by omega) := by congr 1; omega
                _ = b := hQ_last
            have heq2 : Q[(i.1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega))) = a := by
              calc _ = Q[0]'(by omega) := by congr 1
                _ = a := hQ_0
            rw [heq1, heq2]; exact h2
      exact hshortcut a' b' s hs hab_dir
        (by simpa [Nat.mod_eq_of_lt hs, hQ_0] using htr 0 (by omega))
        (by
          have h := htr (Q.length - 1) (by omega)
          rw [h]; calc Q[Q.length - 1]'(by omega) = Q[P.length + 1]'(by omega) := by congr 1; omega
            _ = b := hQ_last)
        (fun t ht => by rw [htr t ht]; exact List.getElem_mem ht)
    · have hba_dir : D.adj b a := by
        rcases hab with h1 | h2
        · exfalso; apply hnot_dir; right; intro i
          by_cases hil : i.1 + 1 < Q.length
          · have hmod : (i.1 + 1) % Q.length = i.1 + 1 := Nat.mod_eq_of_lt hil
            let t := Q.length - 2 - i.1
            have h1 := htr t (by omega)
            have h2 := htr (t + 1) (by omega)
            have hc := hcyc ⟨(s + t) % L.length, Nat.mod_lt _ (by omega)⟩
            have hmod2 : ((s + t) % L.length + 1) % L.length = (s + (t + 1)) % L.length := by
              rw [Nat.mod_add_mod, Nat.add_assoc]
            have hq1 : Q[(i.1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega))) =
                Q[Q.length - 1 - t]'(by omega) := by congr 1; rw [hmod]; omega
            have hq2 : Q[i.1]'i.2 = Q[Q.length - 1 - (t + 1)]'(by omega) := by congr 1; omega
            rw [hq1, hq2, ← h1, ← h2]
            have heqL : L[((s + t) % L.length + 1) % L.length]'(Nat.mod_lt _ (by omega)) =
                L[(s + (t + 1)) % L.length]'(Nat.mod_lt _ (by omega)) := by congr 1
            rwa [heqL] at hc
          · have hi_last : i.1 = Q.length - 1 := by omega
            have hmod : (i.1 + 1) % Q.length = 0 := by
              rw [hi_last, Nat.sub_add_cancel (by omega), Nat.mod_self]
            have heq1 : Q[(i.1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega))) = a := by
              calc _ = Q[0]'(by omega) := by congr 1
                _ = a := hQ_0
            have heq2 : Q[i.1]'i.2 = b := by
              calc Q[i.1]'i.2 = Q[P.length + 1]'(by omega) := by congr 1; omega
                _ = b := hQ_last
            rw [heq1, heq2]; exact h1
        · exact h2
      exact hshortcut b' a' s hs hba_dir
        (by
          have h := htr 0 (by omega)
          simp only [Nat.add_zero, Nat.mod_eq_of_lt hs, Nat.sub_zero] at h
          rw [h]; calc Q[Q.length - 1]'(by omega) = Q[P.length + 1]'(by omega) := by congr 1; omega
            _ = b := hQ_last)
        (by
          have h := htr (Q.length - 1) (by omega)
          rw [h]; simp only [Nat.sub_self, hQ_0]; rfl)
        (fun t ht => by rw [htr t ht]; exact List.getElem_mem _)

/-- Case 5 (leaf-face ear attachment) of `outerplanar_qFree_hasUniformIndepFVS`. -/
private lemma outerplanar_case_ear {W : Type*} [Fintype W] [DecidableEq W]
    {D : Digraph W} {q : ℕ} (hq : 2 ≤ q) (P : List W) (a b : W)
    (hP_pos : 1 ≤ P.length) (hP_nd : P.Nodup) (haP : a ∉ P) (hbP : b ∉ P)
    (hab : D.undirAdj a b)
    (hedge : ∀ x ∈ P, ∀ y : W,
      let Q : List W := a :: P ++ [b]
      D.undirAdj x y ↔ ∃ (i : ℕ) (hi : i + 1 < Q.length),
        (Q[i]'(by omega) = x ∧ Q[i + 1]'hi = y) ∨
        (Q[i]'(by omega) = y ∧ Q[i + 1]'hi = x))
    (hQD : QFree D q)
    (hsub : HasUniformIndepFVS (D.induce (fun v : W => v ∉ P)) q) :
    HasUniformIndepFVS D q := by
  have hOr := qFree_isOriented hq hQD
  let D' := D.induce (fun v : W => v ∉ P)
  obtain ⟨μ', hnn', hsum', hsupp', hmarg'⟩ := hsub
  let a' : {v : W // v ∉ P} := ⟨a, haP⟩
  let b' : {v : W // v ∉ P} := ⟨b, hbP⟩
  have hab' : D'.undirAdj a' b' := hab
  have hab_ne : a ≠ b := fun h => D.undirAdj_irrefl a (h ▸ hab)
  let Q : List W := a :: P ++ [b]
  have hQ_len : Q.length = P.length + 2 := by simp [Q]
  have hQ_nd : Q.Nodup := by
    have h1 : (P ++ [b]).Nodup := by
      rw [List.nodup_append]
      refine ⟨hP_nd, List.nodup_singleton b, fun x hx y hy heq => ?_⟩
      rw [List.mem_singleton.mp hy] at heq; exact hbP (heq ▸ hx)
    exact List.nodup_cons.mpr ⟨fun h => by
      rcases List.mem_append.mp h with h1 | h2
      · exact haP h1
      · exact hab_ne (List.mem_singleton.mp h2), h1⟩
  let Q_cyc_dir : Prop :=
    (∀ i : Fin Q.length, D.adj (Q[i.1]'i.2) (Q[(i.1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega))))) ∨
    (∀ i : Fin Q.length, D.adj (Q[(i.1 + 1) % Q.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega)))) (Q[i.1]'i.2))
  have hQ_len_ge : Q_cyc_dir → q - 1 ≤ P.length := by
    rintro (hfwd | hrev)
    · have hgt := hQD Q (by omega) hQ_nd hfwd
      omega
    · let Qr := Q.reverse
      have hQr_len : Qr.length = Q.length := List.length_reverse
      have hQr_nd : Qr.Nodup := List.nodup_reverse.mpr hQ_nd
      have hgt := hQD Qr (by omega) hQr_nd (fun i => by
        have hget : ∀ (j : ℕ) (hj : j < Qr.length),
            Qr[j]'hj = Q[Q.length - 1 - j]'(by omega) := fun j hj => List.getElem_reverse _
        rw [hget i.1 i.2, hget ((i.1 + 1) % Qr.length) (Nat.mod_lt _ (Nat.pos_of_ne_zero (by have := i.2; omega)))]
        by_cases hlt : i.1 + 1 < Qr.length
        · have hmod : (i.1 + 1) % Qr.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
          have hr := hrev ⟨Q.length - 1 - (i.1 + 1), by omega⟩
          have hidx1 : (Q.length - 1 - (i.1 + 1) + 1) % Q.length = Q.length - 1 - i.1 := by
            rw [show Q.length - 1 - (i.1 + 1) + 1 = Q.length - 1 - i.1 by omega,
              Nat.mod_eq_of_lt (by omega)]
          have heq1 : Q[(Q.length - 1 - (i.1 + 1) + 1) % Q.length]'(Nat.mod_lt _ (by omega)) =
              Q[Q.length - 1 - i.1]'(by omega) := by congr 1
          have heq2 : Q[Q.length - 1 - (i.1 + 1) % Qr.length]'(by omega) =
              Q[Q.length - 1 - (i.1 + 1)]'(by omega) := by congr 1; rw [hmod]
          rw [heq2, ← heq1]; exact hr
        · have hil : i.1 = Q.length - 1 := by omega
          have hmod : (i.1 + 1) % Qr.length = 0 := by
            rw [hil, hQr_len, Nat.sub_add_cancel (by omega), Nat.mod_self]
          have hr := hrev ⟨Q.length - 1, by omega⟩
          have hidx1 : (Q.length - 1 + 1) % Q.length = 0 := by
            rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
          have heq1 : Q[Q.length - 1 - i.1]'(by omega) =
              Q[(Q.length - 1 + 1) % Q.length]'(Nat.mod_lt _ (by omega)) := by
            congr 1; rw [hidx1, hil, Nat.sub_self]
          have heq2 : Q[Q.length - 1 - (i.1 + 1) % Qr.length]'(by omega) =
              Q[Q.length - 1]'(by omega) := by congr 1; rw [hmod, Nat.sub_zero]
          rw [heq1, heq2]; exact hr)
      omega
  let φ : Fin P.length → Fin (q + 1) := fun i =>
    if hdir : Q_cyc_dir then
      if h1 : i.1 < q - 1 then ⟨i.1 + 2, by omega⟩
      else if i.1 < P.length - 1 then
        if (i.1 - (q - 1)) % 2 = 0 then ⟨0, by omega⟩ else ⟨1, by omega⟩
      else
        if (P.length - 1 - (q - 1)) % 2 = 0 then ⟨0, by omega⟩ else ⟨2, by omega⟩
    else
      if i.1 % 2 = 0 then ⟨2, by omega⟩ else ⟨0, by omega⟩
  have hφ_0 : φ ⟨0, by omega⟩ ≠ ⟨0, by omega⟩ := by
    dsimp only [φ]
    by_cases hdir : Q_cyc_dir
    · have h0lt : 0 < q - 1 := by omega
      simp only [hdir, h0lt, dite_true]
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · simp only [hdir, dite_false, Nat.zero_mod, ite_true]
      intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hφ_last : φ ⟨P.length - 1, by omega⟩ ≠ ⟨1, by omega⟩ := by
    dsimp only [φ]
    by_cases hdir : Q_cyc_dir
    · simp only [hdir, dite_true]
      by_cases h1 : P.length - 1 < q - 1
      · simp only [h1, dite_true]
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · simp only [h1, dite_false, lt_irrefl, ite_false]
        by_cases hpar : (P.length - 1 - (q - 1)) % 2 = 0
        · simp only [hpar, ite_true]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
        · simp only [hpar, ite_false]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · simp only [hdir, dite_false]
      by_cases hpar : (P.length - 1) % 2 = 0
      · simp only [hpar, ite_true]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · simp only [hpar, ite_false]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hφ_step : ∀ (i : ℕ) (hi : i + 1 < P.length),
      φ ⟨i, by omega⟩ ≠ φ ⟨i + 1, hi⟩ := by
    intro i hi
    dsimp only [φ]
    by_cases hdir : Q_cyc_dir
    · simp only [hdir, dite_true]
      by_cases h1 : i + 1 < q - 1
      · have h0 : i < q - 1 := by omega
        simp only [h0, h1, dite_true]
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · by_cases h0 : i < q - 1
        · simp only [h0, h1, dite_true, dite_false]
          by_cases h2 : i + 1 < P.length - 1
          · simp only [h2, ite_true]
            by_cases hp : (i + 1 - (q - 1)) % 2 = 0 <;>
              (simp only [hp, ite_true, ite_false]; intro h; have := congrArg Fin.val h; dsimp only at this; omega)
          · simp only [h2, ite_false]
            have hi_eq : i + 1 = P.length - 1 := by omega
            have hpar : (P.length - 1 - (q - 1)) % 2 = 0 := by omega
            simp only [hpar, ite_true]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
        · have hi_lt : i < P.length - 1 := by omega
          simp only [h0, h1, hi_lt, dite_false, ite_true]
          by_cases h2 : i + 1 < P.length - 1
          · simp only [h2, ite_true]
            by_cases ha : (i - (q - 1)) % 2 = 0
            · have hb : ¬ (i + 1 - (q - 1)) % 2 = 0 := by omega
              simp only [ha, hb, ite_true, ite_false]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
            · have hb : (i + 1 - (q - 1)) % 2 = 0 := by omega
              simp only [ha, hb, ite_true, ite_false]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
          · simp only [h2, ite_false]
            have hi_eq : i + 1 = P.length - 1 := by omega
            by_cases ha : (i - (q - 1)) % 2 = 0
            · have hb : ¬ (P.length - 1 - (q - 1)) % 2 = 0 := by omega
              simp only [ha, hb, ite_true, ite_false]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
            · have hb : (P.length - 1 - (q - 1)) % 2 = 0 := by omega
              simp only [ha, hb, ite_true, ite_false]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
    · simp only [hdir, dite_false]
      by_cases ha : i % 2 = 0
      · have hb : ¬ (i + 1) % 2 = 0 := by omega
        simp only [ha, hb, ite_true, ite_false]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
      · have hb : (i + 1) % 2 = 0 := by omega
        simp only [ha, hb, ite_true, ite_false]; intro h; have := congrArg Fin.val h; dsimp only at this; omega
  have hφ_hits : Q_cyc_dir → ∀ c : Fin (q + 1), 2 ≤ c.1 → ∃ i : Fin P.length, φ i = c := by
    intro hdir c hc2
    have hlen := hQ_len_ge hdir
    refine ⟨⟨c.1 - 2, by omega⟩, ?_⟩
    dsimp only [φ]
    have hlt : c.1 - 2 < q - 1 := by omega
    simp only [hdir, hlt, dite_true]
    apply Fin.ext; dsimp only; omega
  let pSet (c : Fin (q + 1)) : Finset W :=
    (Finset.univ.filter fun i : Fin P.length => φ i = c).image fun i => P[i.1]'i.2
  let liftF (F' : Finset {v : W // v ∉ P}) (c : Fin (q + 1)) : Finset W :=
    F'.map ⟨Subtype.val, Subtype.val_injective⟩ ∪ pSet c
  let wt (F' : Finset {v : W // v ∉ P}) (c : Fin (q + 1)) : ℝ :=
    if a' ∈ F' then (if c.1 = 0 then μ' F' else 0)
    else if b' ∈ F' then (if c.1 = 1 then μ' F' else 0)
    else if 2 ≤ c.1 then μ' F' / ((q : ℝ) - 1) else 0
  let μ : Finset W → ℝ := fun F =>
    ∑ F' : Finset {v : W // v ∉ P}, ∑ c : Fin (q + 1), if liftF F' c = F then wt F' c else 0
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    linarith
  have hwt_nn : ∀ F' c, 0 ≤ wt F' c := fun F' c => by
    dsimp only [wt]; split_ifs
    · exact hnn' F'
    · exact le_rfl
    · exact hnn' F'
    · exact le_rfl
    · exact div_nonneg (hnn' F') (le_of_lt hqm1_pos)
    · exact le_rfl
  have hwt_sum_c : ∀ F', ∑ c : Fin (q + 1), wt F' c = μ' F' := by
    intro F'; dsimp only [wt]
    by_cases ha : a' ∈ F'
    · simp only [ha, ite_true]
      have hfilt : (Finset.univ.filter fun c : Fin (q + 1) => c.1 = 0) = {⟨0, by omega⟩} := by
        ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
    · by_cases hb : b' ∈ F'
      · simp only [ha, hb, ite_false, ite_true]
        have hfilt : (Finset.univ.filter fun c : Fin (q + 1) => c.1 = 1) = {⟨1, by omega⟩} := by
          ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
        rw [← Finset.sum_filter, hfilt, Finset.sum_singleton]
      · simp only [ha, hb, ite_false]
        have hcard : (Finset.univ.filter fun c : Fin (q + 1) => 2 ≤ c.1).card = q - 1 := by
          have hcomp : (Finset.univ.filter fun c : Fin (q + 1) => ¬ 2 ≤ c.1) =
              {⟨0, by omega⟩, ⟨1, by omega⟩} := by
            ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, Fin.ext_iff]; omega
          have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (q + 1)))) (fun c => 2 ≤ c.1)
          rw [hcomp, Finset.card_pair (by intro h; have := congrArg Fin.val h; simp at this),
            Finset.card_univ, Fintype.card_fin] at htot
          omega
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
        have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
        rw [hcast, mul_div_cancel₀ _ (ne_of_gt hqm1_pos)]
  have hsum_push : ∀ (g : Finset W → ℝ),
      ∑ F : Finset W, g F * μ F =
        ∑ F' : Finset {v : W // v ∉ P}, ∑ c : Fin (q + 1), g (liftF F' c) * wt F' c := by
    intro g
    dsimp only [μ]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => by simp
  have hsum_c_total : ∀ c : Fin (q + 1), ∑ F' : Finset {v : W // v ∉ P}, wt F' c = 1 / ((q : ℝ) + 1) := by
    intro c
    have hdisj_ab : ∀ F', 0 < μ' F' → ¬ (a' ∈ F' ∧ b' ∈ F') := fun F' hpos ⟨ha, hb⟩ =>
      (hsupp' F' hpos).1 a' ha b' hb hab'
    have ha_marg : ∑ F' : Finset {v : W // v ∉ P}, (if a' ∈ F' then μ' F' else 0) = 1 / ((q : ℝ) + 1) := by
      rw [← Finset.sum_filter]; exact hmarg' a'
    have hb_marg : ∑ F' : Finset {v : W // v ∉ P}, (if a' ∉ F' ∧ b' ∈ F' then μ' F' else 0) = 1 / ((q : ℝ) + 1) := by
      calc _ = ∑ F' : Finset {v : W // v ∉ P}, (if b' ∈ F' then μ' F' else 0) :=
            Finset.sum_congr rfl fun F' _ => by
              by_cases ha : a' ∈ F' <;> by_cases hb : b' ∈ F' <;> simp [ha, hb]
              by_contra hne0
              have hpos : 0 < μ' F' := lt_of_le_of_ne (hnn' F') hne0
              exact hdisj_ab F' hpos ⟨ha, hb⟩
        _ = 1 / ((q : ℝ) + 1) := by rw [← Finset.sum_filter]; exact hmarg' b'
    have hout_marg : ∑ F' : Finset {v : W // v ∉ P}, (if a' ∉ F' ∧ b' ∉ F' then μ' F' else 0) =
        ((q : ℝ) - 1) / ((q : ℝ) + 1) := by
      have hpart : ∑ F' : Finset {v : W // v ∉ P},
          ((if a' ∈ F' then μ' F' else 0) +
           (if a' ∉ F' ∧ b' ∈ F' then μ' F' else 0) +
           (if a' ∉ F' ∧ b' ∉ F' then μ' F' else 0)) = 1 := by
        rw [← hsum']
        refine Finset.sum_congr rfl fun F' _ => by
          by_cases ha : a' ∈ F' <;> by_cases hb : b' ∈ F' <;> simp [ha, hb]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ha_marg, hb_marg] at hpart
      have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
      have hcalc : (1 : ℝ) - 1 / ((q : ℝ) + 1) - 1 / ((q : ℝ) + 1) = ((q : ℝ) - 1) / ((q : ℝ) + 1) := by
        field_simp [ne_of_gt hq1_pos]; ring
      rw [← hcalc]; linarith
    by_cases hc0 : c.1 = 0
    · have hrew : ∀ F', wt F' c = if a' ∈ F' then μ' F' else 0 := fun F' => by
        dsimp only [wt]; by_cases ha : a' ∈ F' <;> by_cases hb : b' ∈ F' <;> simp [ha, hb, hc0]
      simp_rw [hrew]; exact ha_marg
    · by_cases hc1 : c.1 = 1
      · have hrew : ∀ F', wt F' c = if a' ∉ F' ∧ b' ∈ F' then μ' F' else 0 := fun F' => by
          dsimp only [wt]; by_cases ha : a' ∈ F' <;> by_cases hb : b' ∈ F' <;> simp [ha, hb, hc1]
        simp_rw [hrew]; exact hb_marg
      · have hc2 : 2 ≤ c.1 := by omega
        have hrew : ∀ F', wt F' c = (if a' ∉ F' ∧ b' ∉ F' then μ' F' else 0) / ((q : ℝ) - 1) := fun F' => by
          dsimp only [wt]
          by_cases ha : a' ∈ F' <;> by_cases hb : b' ∈ F' <;> simp [ha, hb, hc0, hc1, hc2]
        simp_rw [hrew]
        rw [← Finset.sum_div, hout_marg, div_div, mul_comm ((q : ℝ) + 1), ← div_div,
          div_self (ne_of_gt hqm1_pos)]
  have hlift_good : ∀ F' c, 0 < wt F' c →
      (∀ u ∈ liftF F' c, ∀ v ∈ liftF F' c, ¬ D.undirAdj u v) ∧
      D.IsAcyclic (Finset.univ \ liftF F' c) := by
    intro F' c hpos
    have hμ'_pos : 0 < μ' F' := by
      by_contra h; have h0 : μ' F' = 0 := le_antisymm (not_lt.mp h) (hnn' F')
      dsimp only [wt] at hpos; split_ifs at hpos <;> simp [h0] at hpos
    obtain ⟨hind', hacyc'⟩ := hsupp' F' hμ'_pos
    have hca : a' ∈ F' → c.1 = 0 := fun ha => by
      dsimp only [wt] at hpos; simp only [ha, ite_true] at hpos
      by_contra hne; simp [hne] at hpos
    have hcb : b' ∈ F' → c.1 = 1 := fun hb => by
      have ha : a' ∉ F' := fun ha => hind' a' ha b' hb hab'
      dsimp only [wt] at hpos; simp only [ha, hb, ite_false, ite_true] at hpos
      by_contra hne; simp [hne] at hpos
    have hc2_of_out : a' ∉ F' → b' ∉ F' → 2 ≤ c.1 := fun ha hb => by
      dsimp only [wt] at hpos; simp only [ha, hb, ite_false] at hpos
      by_contra hlt; simp [hlt] at hpos
    have hQ_0 : Q[0]'(by omega) = a := rfl
    have hQ_mid : ∀ (i : ℕ) (hi : i < P.length), Q[i + 1]'(by omega) = P[i]'hi := fun i hi => by
      simp [Q, List.getElem_append_left hi]
    have hQ_last : Q[P.length + 1]'(by omega) = b := by
      simp [Q, List.getElem_append_right (le_refl P.length)]
    have hQ_inj : ∀ i j : Fin Q.length, Q[i.1]'i.2 = Q[j.1]'j.2 → i = j :=
      List.nodup_iff_injective_getElem.mp hQ_nd
    constructor
    · intro u hu v hv hadj
      rcases Finset.mem_union.mp hu with huF | huP <;> rcases Finset.mem_union.mp hv with hvF | hvP
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp huF
        obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hvF
        exact hind' x hx y hy hadj
      · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp huF
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hvP
        have hφj : φ j = c := (Finset.mem_filter.mp hj).2
        obtain ⟨idx, hidx, hpair⟩ := (hedge (P[j.1]'j.2) (List.getElem_mem j.2) x.1).mp (D.undirAdj_symm hadj)
        have hidx' : idx + 1 < Q.length := hidx
        have hx_notP : x.1 ∉ P := x.2
        rcases hpair with ⟨hP_eq, hx_eq⟩ | ⟨hx_eq, hP_eq⟩
        · have hidx_eq : idx = j.1 + 1 := congrArg Fin.val (hQ_inj ⟨idx, by omega⟩ ⟨j.1 + 1, by omega⟩
            (hP_eq.trans (hQ_mid j.1 j.2).symm))
          by_cases hjlast : j.1 + 1 < P.length
          · have : x.1 ∈ P := by
              rw [← hx_eq, show Q[idx + 1]'hidx' = Q[(j.1 + 1) + 1]'(by omega) by congr 1; omega,
                hQ_mid (j.1 + 1) hjlast]
              exact List.getElem_mem hjlast
            exact hx_notP this
          · have hj' : j.1 = P.length - 1 := by omega
            have hxb : x = b' := Subtype.ext (by
              rw [← hx_eq, show Q[idx + 1]'hidx' = Q[P.length + 1]'(by omega) by congr 1; omega, hQ_last])
            have hc1 : c.1 = 1 := hcb (hxb ▸ hx)
            exact hφ_last (by
              have : (⟨P.length - 1, by omega⟩ : Fin P.length) = j := Fin.ext hj'.symm
              rw [this, hφj]; exact Fin.ext hc1)
        · have hidx_eq : idx + 1 = j.1 + 1 := congrArg Fin.val (hQ_inj ⟨idx + 1, hidx'⟩ ⟨j.1 + 1, by omega⟩
            (hP_eq.trans (hQ_mid j.1 j.2).symm))
          by_cases hj0 : j.1 = 0
          · have hxa : x = a' := Subtype.ext (by
              rw [← hx_eq, show Q[idx]'(by omega) = Q[0]'(by omega) by congr 1; omega, hQ_0])
            have hc0 : c.1 = 0 := hca (hxa ▸ hx)
            exact hφ_0 (by
              have : (⟨0, by omega⟩ : Fin P.length) = j := Fin.ext hj0.symm
              rw [this, hφj]; exact Fin.ext hc0)
          · have : x.1 ∈ P := by
              rw [← hx_eq, show Q[idx]'(by omega) = Q[(j.1 - 1) + 1]'(by omega) by congr 1; omega,
                hQ_mid (j.1 - 1) (by omega)]
              exact List.getElem_mem (by omega)
            exact hx_notP this
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp huP
        obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hvF
        have hφj : φ j = c := (Finset.mem_filter.mp hj).2
        obtain ⟨idx, hidx, hpair⟩ := (hedge (P[j.1]'j.2) (List.getElem_mem j.2) x.1).mp hadj
        have hidx' : idx + 1 < Q.length := hidx
        have hx_notP : x.1 ∉ P := x.2
        rcases hpair with ⟨hP_eq, hx_eq⟩ | ⟨hx_eq, hP_eq⟩
        · have hidx_eq : idx = j.1 + 1 := congrArg Fin.val (hQ_inj ⟨idx, by omega⟩ ⟨j.1 + 1, by omega⟩
            (hP_eq.trans (hQ_mid j.1 j.2).symm))
          by_cases hjlast : j.1 + 1 < P.length
          · have : x.1 ∈ P := by
              rw [← hx_eq, show Q[idx + 1]'hidx' = Q[(j.1 + 1) + 1]'(by omega) by congr 1; omega,
                hQ_mid (j.1 + 1) hjlast]
              exact List.getElem_mem hjlast
            exact hx_notP this
          · have hj' : j.1 = P.length - 1 := by omega
            have hxb : x = b' := Subtype.ext (by
              rw [← hx_eq, show Q[idx + 1]'hidx' = Q[P.length + 1]'(by omega) by congr 1; omega, hQ_last])
            have hc1 : c.1 = 1 := hcb (hxb ▸ hx)
            exact hφ_last (by
              have : (⟨P.length - 1, by omega⟩ : Fin P.length) = j := Fin.ext hj'.symm
              rw [this, hφj]; exact Fin.ext hc1)
        · have hidx_eq : idx + 1 = j.1 + 1 := congrArg Fin.val (hQ_inj ⟨idx + 1, hidx'⟩ ⟨j.1 + 1, by omega⟩
            (hP_eq.trans (hQ_mid j.1 j.2).symm))
          by_cases hj0 : j.1 = 0
          · have hxa : x = a' := Subtype.ext (by
              rw [← hx_eq, show Q[idx]'(by omega) = Q[0]'(by omega) by congr 1; omega, hQ_0])
            have hc0 : c.1 = 0 := hca (hxa ▸ hx)
            exact hφ_0 (by
              have : (⟨0, by omega⟩ : Fin P.length) = j := Fin.ext hj0.symm
              rw [this, hφj]; exact Fin.ext hc0)
          · have : x.1 ∈ P := by
              rw [← hx_eq, show Q[idx]'(by omega) = Q[(j.1 - 1) + 1]'(by omega) by congr 1; omega,
                hQ_mid (j.1 - 1) (by omega)]
              exact List.getElem_mem (by omega)
            exact hx_notP this
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp huP
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hvP
        have hφi : φ i = c := (Finset.mem_filter.mp hi).2
        have hφj : φ j = c := (Finset.mem_filter.mp hj).2
        obtain ⟨idx, hidx, hpair⟩ := (hedge (P[i.1]'i.2) (List.getElem_mem i.2) (P[j.1]'j.2)).mp hadj
        have hidx' : idx + 1 < Q.length := hidx
        rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have hi_eq : idx = i.1 + 1 := congrArg Fin.val (hQ_inj ⟨idx, by omega⟩ ⟨i.1 + 1, by omega⟩
            (h1.trans (hQ_mid i.1 i.2).symm))
          have hj_eq : idx + 1 = j.1 + 1 := congrArg Fin.val (hQ_inj ⟨idx + 1, hidx'⟩ ⟨j.1 + 1, by omega⟩
            (h2.trans (hQ_mid j.1 j.2).symm))
          have hij : i.1 + 1 = j.1 := by omega
          exact hφ_step i.1 (by omega) (by
            have hjeq : (⟨i.1 + 1, by omega⟩ : Fin P.length) = j := Fin.ext hij
            rw [hjeq, hφj]; exact hφi)
        · have hj_eq : idx = j.1 + 1 := congrArg Fin.val (hQ_inj ⟨idx, by omega⟩ ⟨j.1 + 1, by omega⟩
            (h1.trans (hQ_mid j.1 j.2).symm))
          have hi_eq : idx + 1 = i.1 + 1 := congrArg Fin.val (hQ_inj ⟨idx + 1, hidx'⟩ ⟨i.1 + 1, by omega⟩
            (h2.trans (hQ_mid i.1 i.2).symm))
          have hji : j.1 + 1 = i.1 := by omega
          exact hφ_step j.1 (by omega) (by
            have hieq : (⟨j.1 + 1, by omega⟩ : Fin P.length) = i := Fin.ext hji
            rw [hieq, hφi]; exact hφj)
    · exact ear_lift_isAcyclic hOr P a b hP_pos hP_nd haP hbP hab hedge φ hφ_hits F' c hacyc' hc2_of_out
  refine ⟨μ, fun F => Finset.sum_nonneg fun F' _ => Finset.sum_nonneg fun c _ => by
      split_ifs; exact hwt_nn F' c; exact le_rfl, ?_, ?_, ?_⟩
  · calc ∑ F : Finset W, μ F
        = ∑ F : Finset W, (1 : ℝ) * μ F := by simp
      _ = ∑ F' : Finset {v : W // v ∉ P}, ∑ c : Fin (q + 1), (1 : ℝ) * wt F' c := hsum_push (fun _ => 1)
      _ = ∑ F' : Finset {v : W // v ∉ P}, μ' F' :=
            Finset.sum_congr rfl fun F' _ => by simp only [one_mul]; exact hwt_sum_c F'
      _ = 1 := hsum'
  · intro F hpos
    have hex : ∃ F' c, liftF F' c = F ∧ 0 < wt F' c := by
      by_contra hno; push Not at hno
      have h0 : μ F = 0 := Finset.sum_eq_zero fun F' _ => Finset.sum_eq_zero fun c _ => by
        split_ifs with heq
        · exact le_antisymm (hno F' c heq) (hwt_nn F' c)
        · rfl
      linarith
    obtain ⟨F', c, rfl, hwt_pos⟩ := hex
    exact hlift_good F' c hwt_pos
  · intro v
    rw [Finset.sum_filter]
    have hrew : ∑ F : Finset W, (if v ∈ F then μ F else 0) =
        ∑ F : Finset W, (if v ∈ F then (1 : ℝ) else 0) * μ F :=
      Finset.sum_congr rfl fun F _ => by split_ifs <;> simp
    rw [hrew, hsum_push (fun F => if v ∈ F then (1 : ℝ) else 0)]
    by_cases hvP : v ∈ P
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hvP
      have hmem_iff : ∀ F' c, P[i]'hi ∈ liftF F' c ↔ φ ⟨i, hi⟩ = c := fun F' c => by
        simp only [liftF, pSet, Finset.mem_union, Finset.mem_map, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro (⟨x, _, hx⟩ | ⟨j, hj, hji⟩)
          · exact absurd (hx ▸ List.getElem_mem hi) x.2
          · have heq : j = ⟨i, hi⟩ := (List.nodup_iff_injective_getElem.mp hP_nd) hji
            exact heq ▸ hj
        · intro hφ; exact Or.inr ⟨⟨i, hi⟩, hφ, rfl⟩
      calc ∑ F' : Finset {v : W // v ∉ P}, ∑ c : Fin (q + 1),
            (if P[i]'hi ∈ liftF F' c then (1 : ℝ) else 0) * wt F' c
          = ∑ F' : Finset {v : W // v ∉ P}, wt F' (φ ⟨i, hi⟩) :=
              Finset.sum_congr rfl fun F' _ => by
                simp_rw [hmem_iff]
                have hfilt : (Finset.univ.filter fun c : Fin (q + 1) => φ ⟨i, hi⟩ = c) = {φ ⟨i, hi⟩} := by
                  ext c; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]; exact eq_comm
                simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter, hfilt, Finset.sum_singleton]
        _ = 1 / ((q : ℝ) + 1) := hsum_c_total (φ ⟨i, hi⟩)
    · have hmem_iff : ∀ F' c, v ∈ liftF F' c ↔ (⟨v, hvP⟩ : {x : W // x ∉ P}) ∈ F' := fun F' c => by
        simp only [liftF, pSet, Finset.mem_union, Finset.mem_map, Finset.mem_image,
          Finset.mem_filter, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
        constructor
        · rintro (⟨x, hx, hxv⟩ | ⟨j, _, hjv⟩)
          · exact (Subtype.ext hxv : x = ⟨v, hvP⟩) ▸ hx
          · exact absurd (hjv ▸ List.getElem_mem j.2) hvP
        · intro hvF'; exact Or.inl ⟨⟨v, hvP⟩, hvF', rfl⟩
      calc ∑ F' : Finset {v : W // v ∉ P}, ∑ c : Fin (q + 1),
            (if v ∈ liftF F' c then (1 : ℝ) else 0) * wt F' c
          = ∑ F' : Finset {v : W // v ∉ P},
              (if (⟨v, hvP⟩ : {x : W // x ∉ P}) ∈ F' then (1 : ℝ) else 0) * (∑ c : Fin (q + 1), wt F' c) :=
              Finset.sum_congr rfl fun F' _ => by simp_rw [hmem_iff, ← Finset.mul_sum]
        _ = ∑ F' ∈ Finset.univ.filter (fun F' : Finset {x : W // x ∉ P} => (⟨v, hvP⟩ : {x : W // x ∉ P}) ∈ F'), μ' F' := by
              simp_rw [hwt_sum_c, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        _ = 1 / ((q : ℝ) + 1) := hmarg' ⟨v, hvP⟩

/-- **Paper 1 Theorem 4.1(1) (Ear-Attachable Independent-FVS Distribution Form):**
Every finite ear-attachable digraph `D ∈ QFree(q)` (`q ≥ 2`) admits an explicit probability
distribution on independent feedback vertex sets with exact uniform marginal `1 / (q + 1)`. -/
theorem earAttachable_qFree_hasUniformIndepFVS {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQ : QFree D q)
    (hO : IsEarAttachable (digraphUnderlying D)) :
    HasUniformIndepFVS D q := by
  have hmain : ∀ {W : Type u} [Fintype W] [DecidableEq W] (G : SimpleGraph W),
      IsEarAttachable G → ∀ (D : Digraph W), digraphUnderlying D = G → QFree D q →
      HasUniformIndepFVS D q := by
    intro W _ _ G hOG
    induction hOG with
    | @base W _ _ G hcard =>
      intro D _ hQD
      exact outerplanar_case_base hq hcard hQD
    | @disjoint_union W _ _ G S T hdisj hun hno hOS hOT ihS ihT =>
      intro D hDG hQD
      have hnoD : ∀ u ∈ S, ∀ v ∈ T, ¬ D.undirAdj u v := fun u hu v hv hadj =>
        hno u hu v hv (by change (digraphUnderlying D).Adj u v at hadj; rwa [hDG] at hadj)
      have hDS : digraphUnderlying (D.induce (fun v : W => v ∈ S)) = G.induce {v : W | v ∈ S} := by
        ext x y; change (digraphUnderlying D).Adj x.1 y.1 ↔ G.Adj x.1 y.1; rw [hDG]
      have hDT : digraphUnderlying (D.induce (fun v : W => v ∈ T)) = G.induce {v : W | v ∈ T} := by
        ext x y; change (digraphUnderlying D).Adj x.1 y.1 ↔ G.Adj x.1 y.1; rw [hDG]
      exact outerplanar_case_disjoint S T hdisj hun hnoD
        (ihS _ hDS (qFree_induce hQD _)) (ihT _ hDT (qFree_induce hQD _))
    | @cut_vertex W _ _ G S T c hun hinter hno hOS hOT ihS ihT =>
      intro D hDG hQD
      have hnoD : ∀ u ∈ S.erase c, ∀ v ∈ T.erase c, ¬ D.undirAdj u v := fun u hu v hv hadj =>
        hno u hu v hv (by change (digraphUnderlying D).Adj u v at hadj; rwa [hDG] at hadj)
      have hDS : digraphUnderlying (D.induce (fun v : W => v ∈ S)) = G.induce {v : W | v ∈ S} := by
        ext x y; change (digraphUnderlying D).Adj x.1 y.1 ↔ G.Adj x.1 y.1; rw [hDG]
      have hDT : digraphUnderlying (D.induce (fun v : W => v ∈ T)) = G.induce {v : W | v ∈ T} := by
        ext x y; change (digraphUnderlying D).Adj x.1 y.1 ↔ G.Adj x.1 y.1; rw [hDG]
      exact outerplanar_case_cutVertex hq S T c hun hinter hnoD
        (ihS _ hDS (qFree_induce hQD _)) (ihT _ hDT (qFree_induce hQD _))
    | @chordless_cycle W _ _ G n hn e hadj =>
      intro D hDG hQD
      have hadjD : ∀ i j : Fin n, D.undirAdj (e i) (e j) ↔ (i.1 + 1) % n = j.1 ∨ (j.1 + 1) % n = i.1 :=
        fun i j => by change (digraphUnderlying D).Adj (e i) (e j) ↔ _; rw [hDG]; exact hadj i j
      exact outerplanar_case_cycle hq hn e hadjD hQD
    | @ear_attach W _ _ G P a b hP_pos hP_nd haP hbP hab hsub hedge ih =>
      intro D hDG hQD
      have habD : D.undirAdj a b := by change (digraphUnderlying D).Adj a b; rwa [hDG]
      have hedgeD : ∀ x ∈ P, ∀ y : W,
          let Q : List W := a :: P ++ [b]
          D.undirAdj x y ↔ ∃ (i : ℕ) (hi : i + 1 < Q.length),
            (Q[i]'(by omega) = x ∧ Q[i + 1]'hi = y) ∨
            (Q[i]'(by omega) = y ∧ Q[i + 1]'hi = x) := fun x hx y => by
        change (digraphUnderlying D).Adj x y ↔ _; rw [hDG]; exact hedge x hx y
      have hD' : digraphUnderlying (D.induce (fun v : W => v ∉ P)) = G.induce {v : W | v ∉ P} := by
        ext x y; change (digraphUnderlying D).Adj x.1 y.1 ↔ G.Adj x.1 y.1; rw [hDG]
      exact outerplanar_case_ear hq P a b hP_pos hP_nd haP hbP habD hedgeD hQD
        (ih _ hD' (qFree_induce hQD _))
  exact hmain (digraphUnderlying D) hO D rfl hQ

/-- **Paper 1 Theorem 4.1(1) — Ear-Attachable `QFree(q)` Fractional Dichromatic Bound
(`vecChiF ≤ (q + 1) / q`):**
Every finite ear-attachable digraph `D ∈ QFree(q)` (`q ≥ 2`, no directed cycle of length `≤ q`)
admits a random induced DAG with marginal `q / (q + 1)` and `HasFracAcyclicCover D ((q + 1) / q)`. -/
theorem earAttachable_qFree_vecChiF_le {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQ : QFree D q)
    (hO : IsEarAttachable (digraphUnderlying D)) :
    HasRandomDAG D ((q : ℝ) / ((q : ℝ) + 1)) ∧
    D.HasFracAcyclicCover (((q : ℝ) + 1) / (q : ℝ)) :=
  hasRandomDAG_of_hasUniformIndepFVS (by omega) (earAttachable_qFree_hasUniformIndepFVS hq hQ hO)

/-- Backward-compatible alias for `earAttachable_qFree_hasUniformIndepFVS`. -/
theorem outerplanar_qFree_hasUniformIndepFVS {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQ : QFree D q)
    (hO : IsOuterplanar (digraphUnderlying D)) :
    HasUniformIndepFVS D q :=
  earAttachable_qFree_hasUniformIndepFVS hq hQ hO

/-- Backward-compatible alias for `earAttachable_qFree_vecChiF_le`. -/
theorem outerplanar_qFree_vecChiF_le {V : Type u} [Fintype V] [DecidableEq V]
    {D : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQ : QFree D q)
    (hO : IsOuterplanar (digraphUnderlying D)) :
    HasRandomDAG D ((q : ℝ) / ((q : ℝ) + 1)) ∧
    D.HasFracAcyclicCover (((q : ℝ) + 1) / (q : ℝ)) :=
  earAttachable_qFree_vecChiF_le hq hQ hO

end OuterplanarQFree

/-! ## Section 2: `Ldim(O_D) ≤ 1` Classification & `vecChi ≤ 2` (`Paper 1 Thm 5.1`) -/

section LdimLeOne

/-- Out-neighborhood set system `O_D = {O_D(x) : x ∈ V}`. -/
noncomputable def outSystem {V : Type*} [Fintype V] [DecidableEq V] (D : Digraph V) :
    Finset (Finset V) :=
  Finset.univ.image (fun x => D.outNbrs x)

/-- Shattered depth-2 Littlestone tree on a finite concept class `H ⊆ 2^V`. -/
def HasShatteredDepthTwoTree {V : Type*} (H : Finset (Finset V)) : Prop :=
  ∃ v v₀ v₁ : V, ∃ R₀₀ ∈ H, ∃ R₀₁ ∈ H, ∃ R₁₀ ∈ H, ∃ R₁₁ ∈ H,
    v ∉ R₀₀ ∧ v₀ ∉ R₀₀ ∧
    v ∉ R₀₁ ∧ v₀ ∈ R₀₁ ∧
    v ∈ R₁₀ ∧ v₁ ∉ R₁₀ ∧
    v ∈ R₁₁ ∧ v₁ ∈ R₁₁

/-- Littlestone dimension at most `1`: no shattered depth-2 Littlestone tree. -/
def LdimLeOne {V : Type*} (H : Finset (Finset V)) : Prop :=
  ¬ HasShatteredDepthTwoTree H

/-- Order-property (half-graph) index at most `1`: no `2 × 2` half-graph `[a_r → b_s] = [r ≤ s]`. -/
def OPidxLeOne {V : Type*} (D : Digraph V) : Prop :=
  ¬ ∃ a₁ a₂ b₁ b₂ : V, D.adj a₁ b₁ ∧ D.adj a₁ b₂ ∧ ¬ D.adj a₂ b₁ ∧ D.adj a₂ b₂

/-- Exact characterization of `Ldim ≤ 1`: every element `v` appears in at most `1` concept or is
absent from at most `1` concept. -/
theorem ldimLeOne_iff_freq_extreme {V : Type*} [DecidableEq V] (H : Finset (Finset V)) :
    LdimLeOne H ↔
      ∀ v : V, (H.filter (fun R => v ∈ R)).card ≤ 1 ∨ (H.filter (fun R => v ∉ R)).card ≤ 1 := by
  constructor
  · intro hL v
    by_contra hboth
    push Not at hboth
    obtain ⟨h1, h0⟩ := hboth
    obtain ⟨R₁, hR1, R₂, hR2, hne12⟩ := Finset.one_lt_card.mp h1
    obtain ⟨S₁, hS1, S₂, hS2, hneS⟩ := Finset.one_lt_card.mp h0
    have hdiff : ∀ A B : Finset V, A ≠ B → ∃ x : V, (x ∉ A ∧ x ∈ B) ∨ (x ∉ B ∧ x ∈ A) := by
      intro A B hne
      by_contra hno; push Not at hno
      apply hne; ext x
      exact ⟨fun hx => by by_contra hB; exact (hno x).2 hB hx,
             fun hx => by by_contra hA; exact (hno x).1 hA hx⟩
    obtain ⟨v₀, hv0⟩ := hdiff S₁ S₂ hneS
    obtain ⟨v₁, hv1⟩ := hdiff R₁ R₂ hne12
    rcases Finset.mem_filter.mp hS1 with ⟨hS1H, hS1v⟩
    rcases Finset.mem_filter.mp hS2 with ⟨hS2H, hS2v⟩
    rcases Finset.mem_filter.mp hR1 with ⟨hR1H, hR1v⟩
    rcases Finset.mem_filter.mp hR2 with ⟨hR2H, hR2v⟩
    rcases hv0 with ⟨h0a, h0b⟩ | ⟨h0a, h0b⟩ <;> rcases hv1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩
    · exact hL ⟨v, v₀, v₁, S₁, hS1H, S₂, hS2H, R₁, hR1H, R₂, hR2H, hS1v, h0a, hS2v, h0b, hR1v, h1a, hR2v, h1b⟩
    · exact hL ⟨v, v₀, v₁, S₁, hS1H, S₂, hS2H, R₂, hR2H, R₁, hR1H, hS1v, h0a, hS2v, h0b, hR2v, h1a, hR1v, h1b⟩
    · exact hL ⟨v, v₀, v₁, S₂, hS2H, S₁, hS1H, R₁, hR1H, R₂, hR2H, hS2v, h0a, hS1v, h0b, hR1v, h1a, hR2v, h1b⟩
    · exact hL ⟨v, v₀, v₁, S₂, hS2H, S₁, hS1H, R₂, hR2H, R₁, hR1H, hS2v, h0a, hS1v, h0b, hR2v, h1a, hR1v, h1b⟩
  · intro hall ⟨v, v₀, v₁, R₀₀, h00, R₀₁, h01, R₁₀, h10, R₁₁, h11, hv00, h00', hv01, h01', hv10, h10', hv11, h11'⟩
    have hne0 : R₀₀ ≠ R₀₁ := fun h => h00' (h ▸ h01')
    have hne1 : R₁₀ ≠ R₁₁ := fun h => h10' (h ▸ h11')
    have hc0 : 2 ≤ (H.filter (fun R => v ∉ R)).card := by
      calc 2 = ({R₀₀, R₀₁} : Finset (Finset V)).card := (Finset.card_pair hne0).symm
        _ ≤ (H.filter (fun R => v ∉ R)).card := Finset.card_le_card fun R hR => by
            rcases Finset.mem_insert.mp hR with rfl | h
            · exact Finset.mem_filter.mpr ⟨h00, hv00⟩
            · rw [Finset.mem_singleton.mp h]; exact Finset.mem_filter.mpr ⟨h01, hv01⟩
    have hc1 : 2 ≤ (H.filter (fun R => v ∈ R)).card := by
      calc 2 = ({R₁₀, R₁₁} : Finset (Finset V)).card := (Finset.card_pair hne1).symm
        _ ≤ (H.filter (fun R => v ∈ R)).card := Finset.card_le_card fun R hR => by
            rcases Finset.mem_insert.mp hR with rfl | h
            · exact Finset.mem_filter.mpr ⟨h10, hv10⟩
            · rw [Finset.mem_singleton.mp h]; exact Finset.mem_filter.mpr ⟨h11, hv11⟩
    rcases hall v with h | h <;> omega

/-- Half-graph index `OPidx(D) ≤ 1` immediately forces `Ldim(O_D) ≤ 1`. -/
theorem ldimLeOne_of_opidxLeOne {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOP : OPidxLeOne D) :
    LdimLeOne (outSystem D) := by
  rintro ⟨v, _, v₁, _, _, _, _, R₁₀, h10, R₁₁, h11, _, _, _, _, hv10, hv1_10, hv11, hv1_11⟩
  obtain ⟨a₂, _, rfl⟩ := Finset.mem_image.mp h10
  obtain ⟨a₁, _, rfl⟩ := Finset.mem_image.mp h11
  exact hOP ⟨a₁, a₂, v₁, v,
    (D.mem_outNbrsOn.mp hv1_11).2,
    (D.mem_outNbrsOn.mp hv11).2,
    fun h => hv1_10 (D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, h⟩),
    (D.mem_outNbrsOn.mp hv10).2⟩

/-- Regression counterexample (`Astra #121 §1.3 #4`): adding arbitrary sources (here three sources
with out-sets `{0}`, `{1}`, and `{0, 1}` over two isolated sinks `{0, 1}`) shatters `{0, 1}` and
therefore violates `Ldim(O_D) ≤ 1`, demonstrating why the exact class-membership criterion
(`D.adj u v ↔ inCls v = some (cls u)`) in `ldim_le_one_classification` is necessary. -/
theorem not_ldimLeOne_arbitrary_sources_counterexample :
    ∃ D : Digraph (Fin 5), D.IsOriented ∧ ¬ LdimLeOne (outSystem D) := by
  let D : Digraph (Fin 5) := {
    adj := fun u v =>
      (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 1) ∨ (u = 4 ∧ (v = 0 ∨ v = 1))
    loopless := fun v h => by fin_cases v <;> simp at h
  }
  refine ⟨D, fun u v huv hvu => by fin_cases u <;> fin_cases v <;> simp [D] at huv hvu, ?_⟩
  intro hL
  refine hL ⟨0, 1, 1, D.outNbrs 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩,
    D.outNbrs 3, Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩,
    D.outNbrs 2, Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩,
    D.outNbrs 4, Finset.mem_image.mpr ⟨4, Finset.mem_univ _, rfl⟩,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals simp [Digraph.outNbrs, Digraph.mem_outNbrsOn, D]

/-- **Paper 1 Theorem 5.1 (Exact `Ldim(O_D) ≤ 1` Structural Classification):**
A finite simple oriented graph `D` satisfies `Ldim(O_D) ≤ 1` if and only if `V` partitions as
`Y ⊔ Z` where:
1. `Y` consists of global sinks receiving arcs from every non-sink of `Z`; and
2. `D[Z]` satisfies the exact class-membership criterion: every `z ∈ Z` has an outgoing class
   `cls z : Fin k` and at most one incoming class `inCls z : Option (Fin k)` (`inCls z = none`
   for sources in `Z`), with `D.adj u v ↔ inCls v = some (cls u)` on `Z` and
   `inCls v = some i → G₀.adj i (cls v)` for an oriented base `G₀` on `Fin k`. -/
theorem ldim_le_one_classification {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented) :
    LdimLeOne (outSystem D) ↔
      ∃ (Y Z : Finset V), Disjoint Y Z ∧ Y ∪ Z = Finset.univ ∧
        (∀ y ∈ Y, ∀ w : V, ¬ D.adj y w) ∧
        (∀ z ∈ Z, (∃ w : V, D.adj z w) → ∀ y ∈ Y, D.adj z y) ∧
        ∃ (k : ℕ) (G₀ : Digraph (Fin k))
          (cls : {z : V // z ∈ Z} → Fin k) (inCls : {z : V // z ∈ Z} → Option (Fin k)),
          G₀.IsOriented ∧
          (∀ u v : {z : V // z ∈ Z}, D.adj u.1 v.1 ↔ inCls v = some (cls u)) ∧
          (∀ v : {z : V // z ∈ Z}, ∀ i : Fin k, inCls v = some i → G₀.adj i (cls v)) := by
  let H := outSystem D
  let k := H.card
  rw [ldimLeOne_iff_freq_extreme]
  constructor
  · intro hL
    have hmemH : ∀ x : V, D.outNbrs x ∈ H := fun x =>
      Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
    have hnot_self : ∀ v : V, v ∉ D.outNbrs v := fun v hv =>
      D.loopless v (D.mem_outNbrsOn.mp hv).2
    have hcompl_card : ∀ v : V,
        (H.filter (fun R => v ∈ R)).card + (H.filter (fun R => v ∉ R)).card = k := fun v =>
      Finset.card_filter_add_card_filter_not (s := H) (fun R => v ∈ R)
    have hnotin_pos : ∀ v : V, 1 ≤ (H.filter (fun R => v ∉ R)).card := fun v =>
      Finset.card_pos.mpr ⟨D.outNbrs v, Finset.mem_filter.mpr ⟨hmemH v, hnot_self v⟩⟩
    by_cases hk2 : k ≤ 2
    · have hno_two_nonempty : ∀ u v : V, D.outNbrs u ≠ ∅ → D.outNbrs v ≠ ∅ →
          D.outNbrs u = D.outNbrs v := by
        intro u v hu hv
        by_contra hne
        have hH_eq : H = {D.outNbrs u, D.outNbrs v} :=
          (Finset.eq_of_subset_of_card_le
            (fun R hR => by
              rcases Finset.mem_insert.mp hR with rfl | h
              · exact hmemH u
              · rw [Finset.mem_singleton.mp h]; exact hmemH v)
            (by rw [Finset.card_pair hne]; exact hk2)).symm
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hu
        obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hv
        have hx_out : D.outNbrs x = D.outNbrs v := by
          have hxH : D.outNbrs x ∈ ({D.outNbrs u, D.outNbrs v} : Finset (Finset V)) := hH_eq ▸ hmemH x
          rcases Finset.mem_insert.mp hxH with h | h
          · exact absurd (h ▸ hx) (hnot_self x)
          · exact Finset.mem_singleton.mp h
        have hy_out : D.outNbrs y = D.outNbrs u := by
          have hyH : D.outNbrs y ∈ ({D.outNbrs u, D.outNbrs v} : Finset (Finset V)) := hH_eq ▸ hmemH y
          rcases Finset.mem_insert.mp hyH with h | h
          · exact h
          · exact absurd ((Finset.mem_singleton.mp h) ▸ hy) (hnot_self y)
        exact hOr x y (D.mem_outNbrsOn.mp (hx_out.symm ▸ hy)).2
          (D.mem_outNbrsOn.mp (hy_out.symm ▸ hx)).2
      let Y : Finset V := Finset.univ.filter (fun y => ∃ x : V, D.adj x y)
      let Z : Finset V := Finset.univ \ Y
      have hY_sink : ∀ y ∈ Y, ∀ w : V, ¬ D.adj y w := by
        intro y hy w hyw
        obtain ⟨x, hxy⟩ := (Finset.mem_filter.mp hy).2
        have hne_x : D.outNbrs x ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨y, D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hxy⟩⟩
        have hne_y : D.outNbrs y ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨w, D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hyw⟩⟩
        have heq := hno_two_nonempty x y hne_x hne_y
        exact hnot_self y (heq ▸ D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hxy⟩)
      have hZ_no_arc : ∀ u v : {z : V // z ∈ Z}, ¬ D.adj u.1 v.1 := fun u v huv =>
        (Finset.mem_sdiff.mp v.2).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.1, huv⟩)
      refine ⟨Y, Z, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ Y),
        hY_sink, ?_, 1, ⟨fun _ _ => False, fun _ h => h⟩, fun _ => 0, fun _ => none,
        fun _ _ h => False.elim h, fun u v => ⟨fun h => absurd h (hZ_no_arc u v), fun h => by cases h⟩,
        fun _ _ h => by cases h⟩
      intro z _ ⟨w, hzw⟩ y hy
      obtain ⟨x, hxy⟩ := (Finset.mem_filter.mp hy).2
      have hne_z : D.outNbrs z ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨w, D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hzw⟩⟩
      have hne_x : D.outNbrs x ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨y, D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hxy⟩⟩
      have heq := hno_two_nonempty z x hne_z hne_x
      have hyx : y ∈ D.outNbrs x := D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hxy⟩
      have hyz : y ∈ D.outNbrs z := heq.symm ▸ hyx
      exact (D.mem_outNbrsOn.mp hyz).2
    · have hk3 : 3 ≤ k := by omega
      let Y : Finset V := Finset.univ.filter (fun v => (H.filter (fun R => v ∈ R)).card = k - 1)
      let Z : Finset V := Finset.univ \ Y
      have hY_all_other : ∀ y ∈ Y, ∀ R ∈ H, R ≠ D.outNbrs y → y ∈ R := by
        intro y hy R hRH hne
        have hnot_card : (H.filter (fun R' => y ∉ R')).card = 1 := by
          have hc := hcompl_card y
          have hyc := (Finset.mem_filter.mp hy).2
          omega
        have hsing : H.filter (fun R' => y ∉ R') = {D.outNbrs y} :=
          (Finset.eq_of_subset_of_card_le
            (fun R' hR' => by
              rw [Finset.mem_singleton.mp hR']
              exact Finset.mem_filter.mpr ⟨hmemH y, hnot_self y⟩)
            (by rw [hnot_card, Finset.card_singleton])).symm
        by_contra hnot
        have hmem : R ∈ H.filter (fun R' => y ∉ R') := Finset.mem_filter.mpr ⟨hRH, hnot⟩
        rw [hsing, Finset.mem_singleton] at hmem
        exact hne hmem
      have hY_sink : ∀ y ∈ Y, ∀ w : V, ¬ D.adj y w := by
        intro y hy w hyw
        have hne : D.outNbrs w ≠ D.outNbrs y := fun h =>
          hnot_self w (h ▸ D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hyw⟩)
        have hy_in := hY_all_other y hy (D.outNbrs w) (hmemH w) hne
        exact hOr y w hyw (D.mem_outNbrsOn.mp hy_in).2
      have hY_out_empty : ∀ y ∈ Y, D.outNbrs y = ∅ := fun y hy =>
        Finset.eq_empty_iff_forall_notMem.mpr fun w hw => hY_sink y hy w (D.mem_outNbrsOn.mp hw).2
      have hZ_to_Y : ∀ z ∈ Z, (∃ w : V, D.adj z w) → ∀ y ∈ Y, D.adj z y := by
        intro z _ ⟨w, hzw⟩ y hy
        have hne : D.outNbrs z ≠ D.outNbrs y := by
          rw [hY_out_empty y hy]
          exact Finset.nonempty_iff_ne_empty.mp ⟨w, D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hzw⟩⟩
        exact (D.mem_outNbrsOn.mp (hY_all_other y hy (D.outNbrs z) (hmemH z) hne)).2
      have hZ_mu_le1 : ∀ z ∈ Z, (H.filter (fun R => z ∈ R)).card ≤ 1 := by
        intro z hz
        have hne : (H.filter (fun R => z ∈ R)).card ≠ k - 1 := fun h =>
          (Finset.mem_sdiff.mp hz).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ z, h⟩)
        have hc := hcompl_card z
        have hp := hnotin_pos z
        have hLz : (H.filter (fun R => z ∈ R)).card ≤ 1 ∨ (H.filter (fun R => z ∉ R)).card ≤ 1 := hL z
        rcases hLz with h1 | h2
        · exact h1
        · omega
      let eqH : {R : Finset V // R ∈ H} ≃ Fin k :=
        (Fintype.equivFin {R : Finset V // R ∈ H}).trans (finCongr (Fintype.card_coe H))
      let cls : {z : V // z ∈ Z} → Fin k := fun z => eqH ⟨D.outNbrs z.1, hmemH z.1⟩
      let inCls : {z : V // z ∈ Z} → Option (Fin k) := fun z =>
        if h : ∃ i : Fin k, z.1 ∈ (eqH.symm i).1 then some h.choose else none
      have hinCls_eq : ∀ (v : {z : V // z ∈ Z}) (i : Fin k), inCls v = some i ↔ v.1 ∈ (eqH.symm i).1 := by
        intro v i
        constructor
        · intro h
          dsimp only [inCls] at h
          split_ifs at h with hex
          · exact (Option.some.inj h) ▸ hex.choose_spec
        · intro hvR
          have hex : ∃ i' : Fin k, v.1 ∈ (eqH.symm i').1 := ⟨i, hvR⟩
          dsimp only [inCls]; rw [dite_eq_left hex]
          congr 1; apply eqH.symm.injective; apply Subtype.ext
          exact Finset.card_le_one.mp (hZ_mu_le1 v.1 v.2)
            (eqH.symm hex.choose).1 (Finset.mem_filter.mpr ⟨(eqH.symm hex.choose).2, hex.choose_spec⟩)
            (eqH.symm i).1 (Finset.mem_filter.mpr ⟨(eqH.symm i).2, hvR⟩)
      let G₀ : Digraph (Fin k) :=
        { adj := fun i₁ i₂ => ∃ v : {z : V // z ∈ Z}, inCls v = some i₁ ∧ cls v = i₂
          loopless := fun i ⟨v, h1, h2⟩ => by
            have hvR : v.1 ∈ (eqH.symm i).1 := (hinCls_eq v i).mp h1
            have hR_eq : eqH.symm i = ⟨D.outNbrs v.1, hmemH v.1⟩ := by
              rw [← h2]; exact eqH.symm_apply_apply _
            exact hnot_self v.1 (by simpa [hR_eq] using hvR) }
      have hG0_or : G₀.IsOriented := by
        rintro i₁ i₂ ⟨v₁, hv1_in, hv1_cls⟩ ⟨v₂, hv2_in, hv2_cls⟩
        have h12 : D.adj v₁.1 v₂.1 := by
          have h := (hinCls_eq v₂ i₂).mp hv2_in
          have heq : eqH.symm i₂ = ⟨D.outNbrs v₁.1, hmemH v₁.1⟩ := by
            rw [← hv1_cls]; exact eqH.symm_apply_apply _
          have h' : v₂.1 ∈ D.outNbrsOn Finset.univ v₁.1 := by simpa [heq, Digraph.outNbrs] using h
          exact (D.mem_outNbrsOn.mp h').2
        have h21 : D.adj v₂.1 v₁.1 := by
          have h := (hinCls_eq v₁ i₁).mp hv1_in
          have heq : eqH.symm i₁ = ⟨D.outNbrs v₂.1, hmemH v₂.1⟩ := by
            rw [← hv2_cls]; exact eqH.symm_apply_apply _
          have h' : v₁.1 ∈ D.outNbrsOn Finset.univ v₂.1 := by simpa [heq, Digraph.outNbrs] using h
          exact (D.mem_outNbrsOn.mp h').2
        exact hOr v₁.1 v₂.1 h12 h21
      refine ⟨Y, Z, Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ Y),
        hY_sink, hZ_to_Y, k, G₀, cls, inCls, hG0_or, ?_, ?_⟩
      · intro u v
        rw [hinCls_eq v (cls u)]
        have heq : eqH.symm (cls u) = ⟨D.outNbrs u.1, hmemH u.1⟩ := eqH.symm_apply_apply _
        rw [heq]
        exact ⟨fun h => D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, h⟩, fun h => (D.mem_outNbrsOn.mp h).2⟩
      · intro v i hi
        exact ⟨v, hi, rfl⟩
  · rintro ⟨Y, Z, _, hun, hY_sink, hZ_to_Y, k₀, G₀, cls, inCls, _, hZ_adj, _⟩
    intro v
    rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ v) with hvY | hvZ
    · right
      have hsub : H.filter (fun R => v ∉ R) ⊆ {∅} := by
        intro R hR
        obtain ⟨hRH, hvnot⟩ := Finset.mem_filter.mp hR
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hRH
        rw [Finset.mem_singleton]
        by_contra hne
        obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hxw : D.adj x w := (D.mem_outNbrsOn.mp hw).2
        rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ x) with hxY | hxZ
        · exact hY_sink x hxY w hxw
        · exact hvnot (D.mem_outNbrsOn.mpr ⟨Finset.mem_univ _, hZ_to_Y x hxZ ⟨w, hxw⟩ v hvY⟩)
      exact (Finset.card_le_card hsub).trans (by simp)
    · left
      refine Finset.card_le_one.mpr fun R₁ hR1 R₂ hR2 => ?_
      obtain ⟨hR1H, hv1⟩ := Finset.mem_filter.mp hR1
      obtain ⟨hR2H, hv2⟩ := Finset.mem_filter.mp hR2
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp hR1H
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp hR2H
      have hu1v : D.adj u₁ v := (D.mem_outNbrsOn.mp hv1).2
      have hu2v : D.adj u₂ v := (D.mem_outNbrsOn.mp hv2).2
      have hu1Z : u₁ ∈ Z := (Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ u₁)).resolve_left
        (fun h => hY_sink u₁ h v hu1v)
      have hu2Z : u₂ ∈ Z := (Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ u₂)).resolve_left
        (fun h => hY_sink u₂ h v hu2v)
      have hcls_eq : cls ⟨u₁, hu1Z⟩ = cls ⟨u₂, hu2Z⟩ := by
        have h1 := (hZ_adj ⟨u₁, hu1Z⟩ ⟨v, hvZ⟩).mp hu1v
        have h2 := (hZ_adj ⟨u₂, hu2Z⟩ ⟨v, hvZ⟩).mp hu2v
        exact Option.some.inj (h1.symm.trans h2)
      ext w
      simp only [Digraph.outNbrs, Digraph.mem_outNbrsOn, Finset.mem_univ, true_and]
      rcases Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ w) with hwY | hwZ
      · exact ⟨fun _ => hZ_to_Y u₂ hu2Z ⟨v, hu2v⟩ w hwY, fun _ => hZ_to_Y u₁ hu1Z ⟨v, hu1v⟩ w hwY⟩
      · rw [hZ_adj ⟨u₁, hu1Z⟩ ⟨w, hwZ⟩, hZ_adj ⟨u₂, hu2Z⟩ ⟨w, hwZ⟩, hcls_eq]

/-- **Paper 1 Theorem 5.1 (Dichromatic Corollary):**
Every finite simple oriented graph `D` with `Ldim(O_D) ≤ 1` is `2`-dicolorable (`vecChi(D) ≤ 2`). -/
theorem ldim_le_one_two_dicolorable {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented) (hL : LdimLeOne (outSystem D)) :
    ∃ col : V → Fin 2, D.IsAcyclicColoring 2 col := by
  obtain ⟨Y, Z, _, hun, hY_sink, _, k, G₀, cls, inCls, _, hZ_adj, hG0_adj⟩ :=
    (ldim_le_one_classification hOr).mp hL
  let col : V → Fin 2 := fun v =>
    if hv : v ∈ Z then
      match inCls ⟨v, hv⟩ with
      | none => 0
      | some i => if (cls ⟨v, hv⟩).1 < i.1 then 1 else 0
    else 0
  refine ⟨col, fun c => ?_⟩
  fin_cases c
  · let rk0 : V → ℕ := fun v => if hv : v ∈ Z then (cls ⟨v, hv⟩).1 else k
    refine isAcyclic_of_rank_monotone rk0 ?_ ?_
    · intro u hu v hv huv
      have hcv : col v = 0 := (Finset.mem_filter.mp hv).2
      have huZ : u ∈ Z := (Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ u)).resolve_left
        (fun h => hY_sink u h v huv)
      by_cases hvZ : v ∈ Z
      · have hin := (hZ_adj ⟨u, huZ⟩ ⟨v, hvZ⟩).mp huv
        dsimp only [col] at hcv
        rw [dite_eq_left hvZ, hin] at hcv
        have hnotlt : ¬ (cls ⟨v, hvZ⟩).1 < (cls ⟨u, huZ⟩).1 := by
          intro hlt; simp [hlt] at hcv
        dsimp only [rk0]; rw [dite_eq_left huZ, dite_eq_left hvZ]; omega
      · dsimp only [rk0]; rw [dite_eq_left huZ, dite_eq_right hvZ]
        exact le_of_lt (cls ⟨u, huZ⟩).2
    · intro r
      refine Digraph.isAcyclic_of_isIndep fun u hu v hv huv => ?_
      have huZ : u ∈ Z := (Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ u)).resolve_left
        (fun h => hY_sink u h v huv)
      have hru : rk0 u = r := (Finset.mem_filter.mp hu).2
      have hrv : rk0 v = r := (Finset.mem_filter.mp hv).2
      by_cases hvZ : v ∈ Z
      · have hin := (hZ_adj ⟨u, huZ⟩ ⟨v, hvZ⟩).mp huv
        have hGadj := hG0_adj ⟨v, hvZ⟩ (cls ⟨u, huZ⟩) hin
        have hne : cls ⟨u, huZ⟩ ≠ cls ⟨v, hvZ⟩ := fun h => G₀.loopless _ (h ▸ hGadj)
        dsimp only [rk0] at hru hrv
        rw [dite_eq_left huZ] at hru; rw [dite_eq_left hvZ] at hrv
        exact hne (Fin.ext (hru.trans hrv.symm))
      · dsimp only [rk0] at hru hrv
        rw [dite_eq_left huZ] at hru; rw [dite_eq_right hvZ] at hrv
        have hlt := (cls ⟨u, huZ⟩).2; omega
  · let rk1 : V → ℕ := fun v => if hv : v ∈ Z then k - (cls ⟨v, hv⟩).1 else 0
    refine isAcyclic_of_rank_monotone rk1 ?_ ?_
    · intro u _ v hv huv
      have hcv : col v = 1 := (Finset.mem_filter.mp hv).2
      have huZ : u ∈ Z := (Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ u)).resolve_left
        (fun h => hY_sink u h v huv)
      have hvZ : v ∈ Z := by
        by_contra hnot; dsimp only [col] at hcv; rw [dite_eq_right hnot] at hcv
        exact absurd hcv (by decide)
      have hin := (hZ_adj ⟨u, huZ⟩ ⟨v, hvZ⟩).mp huv
      dsimp only [col] at hcv; rw [dite_eq_left hvZ, hin] at hcv
      have hlt : (cls ⟨v, hvZ⟩).1 < (cls ⟨u, huZ⟩).1 := by
        by_contra hge; simp [hge] at hcv
      dsimp only [rk1]; rw [dite_eq_left huZ, dite_eq_left hvZ]
      have := (cls ⟨u, huZ⟩).2; omega
    · intro r
      refine Digraph.isAcyclic_of_isIndep fun u hu v hv huv => ?_
      have hcv : col v = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).1).2
      have huZ : u ∈ Z := (Finset.mem_union.mp (hun.symm ▸ Finset.mem_univ u)).resolve_left
        (fun h => hY_sink u h v huv)
      have hvZ : v ∈ Z := by
        by_contra hnot; dsimp only [col] at hcv; rw [dite_eq_right hnot] at hcv
        exact absurd hcv (by decide)
      have hin := (hZ_adj ⟨u, huZ⟩ ⟨v, hvZ⟩).mp huv
      dsimp only [col] at hcv; rw [dite_eq_left hvZ, hin] at hcv
      have hlt : (cls ⟨v, hvZ⟩).1 < (cls ⟨u, huZ⟩).1 := by
        by_contra hge; simp [hge] at hcv
      have hru : rk1 u = r := (Finset.mem_filter.mp hu).2
      have hrv : rk1 v = r := (Finset.mem_filter.mp hv).2
      dsimp only [rk1] at hru hrv; rw [dite_eq_left huZ] at hru; rw [dite_eq_left hvZ] at hrv
      have := (cls ⟨u, huZ⟩).2; omega

/-- Corollary: `OPidx(D) ≤ 1 ⇒ vecChi(D) ≤ 2`. -/
theorem opidx_le_one_two_dicolorable {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented) (hOP : OPidxLeOne D) :
    ∃ col : V → Fin 2, D.IsAcyclicColoring 2 col :=
  ldim_le_one_two_dicolorable hOr (ldimLeOne_of_opidxLeOne hOP)

end LdimLeOne

/-! ## Section 3: Planar `ν_{C₃} ≤ 3 ⇒ vecChiF ≤ 119 / 48` (`Astra #115 §2.2`) -/

section PlanarNuThree119_48

/-- Any pair of vertices in an oriented digraph is acyclic. -/
private lemma isAcyclic_pair_or {V : Type*} [DecidableEq V] {D : Digraph V} (hOr : D.IsOriented)
    (x y : V) : D.IsAcyclic ({x, y} : Finset V) := by
  by_contra hnot
  obtain ⟨L, hlen2, hnd, hmem, hcyc⟩ := exists_simple_dicycle_of_not_isAcyclic hnot
  have hle2 : L.length ≤ 2 := by
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ ({x, y} : Finset V).card := Finset.card_le_card fun z hz => hmem z (List.mem_toFinset.mp hz)
      _ ≤ 2 := Finset.card_le_two
  have h2 : L.length = 2 := by omega
  have h01 := hcyc ⟨0, by omega⟩
  have h10 := hcyc ⟨1, by omega⟩
  have hmod01 : (0 + 1) % L.length = 1 := by rw [h2]
  have hmod10 : (1 + 1) % L.length = 0 := by rw [h2]
  have heq01 : L[(0 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[1]'(by omega) := by congr 1
  have heq10 : L[(1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by congr 1
  rw [heq01] at h01
  rw [heq10] at h10
  exact hOr _ _ h01 h10

/-- A triple `{x, y, z}` in an oriented digraph with a non-adjacent pair `(x, y)` is acyclic. -/
private lemma isAcyclic_triple_of_not_undirAdj {V : Type*} [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented) {x y z : V} (hno : ¬ D.undirAdj x y) :
    D.IsAcyclic ({x, y, z} : Finset V) := by
  by_contra hnot
  obtain ⟨L, hlen2, hnd, hmem, hcyc⟩ := exists_simple_dicycle_of_not_isAcyclic hnot
  have hlen3 : 3 ≤ L.length := by
    by_contra hlt
    have h2 : L.length = 2 := by omega
    have h01 := hcyc ⟨0, by omega⟩
    have h10 := hcyc ⟨1, by omega⟩
    have hmod01 : (0 + 1) % L.length = 1 := by rw [h2]
    have hmod10 : (1 + 1) % L.length = 0 := by rw [h2]
    have heq01 : L[(0 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[1]'(by omega) := by congr 1
    have heq10 : L[(1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by congr 1
    rw [heq01] at h01; rw [heq10] at h10
    exact hOr _ _ h01 h10
  have hsub : L.toFinset ⊆ ({x, y, z} : Finset V) := fun u hu => hmem u (List.mem_toFinset.mp hu)
  have hcard3 : ({x, y, z} : Finset V).card ≤ 3 := by
    calc ({x, y, z} : Finset V).card ≤ ({y, z} : Finset V).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right Finset.card_le_two 1
  have hLcard : L.toFinset.card = L.length := List.toFinset_card_of_nodup hnd
  have hle_sub : L.toFinset.card ≤ ({x, y, z} : Finset V).card := Finset.card_le_card hsub
  have heq_set : L.toFinset = {x, y, z} :=
    Finset.eq_of_subset_of_card_le hsub (by omega)
  have hL3 : L.length = 3 := by omega
  have hxL : x ∈ L := List.mem_toFinset.mp (heq_set.symm ▸ by simp)
  have hyL : y ∈ L := List.mem_toFinset.mp (heq_set.symm ▸ by simp)
  obtain ⟨ix, hix, hLx⟩ := List.getElem_of_mem hxL
  obtain ⟨iy, hiy, hLy⟩ := List.getElem_of_mem hyL
  have hne : ix ≠ iy := by
    intro heq
    have hxy : x = y := by rw [← hLx, ← hLy]; congr 1
    subst hxy
    have hcard2 : ({x, x, z} : Finset V).card ≤ 2 := by
      have : ({x, x, z} : Finset V) = {x, z} := by ext w; simp
      rw [this]; exact Finset.card_le_two
    have : 3 ≤ ({x, x, z} : Finset V).card := by rw [← heq_set, hLcard]; exact hlen3
    omega
  have hadj_step : ∀ i : ℕ, (hi : i < 3) →
      D.adj (L[i]'(by omega)) (L[(i + 1) % 3]'(by omega)) := fun i hi => by
    have hc := hcyc ⟨i, by omega⟩
    have hmod : (i + 1) % L.length = (i + 1) % 3 := by rw [hL3]
    have heq : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[(i + 1) % 3]'(by omega) := by congr 1
    rwa [heq] at hc
  have h01 := hadj_step 0 (by omega)
  have h12 := hadj_step 1 (by omega)
  have h20 := hadj_step 2 (by omega)
  have hix3 : ix = 0 ∨ ix = 1 ∨ ix = 2 := by omega
  have hiy3 : iy = 0 ∨ iy = 1 ∨ iy = 2 := by omega
  rcases hix3 with rfl | rfl | rfl <;> rcases hiy3 with rfl | rfl | rfl
  · exact hne rfl
  · exact hno (Or.inl (hLx ▸ hLy ▸ h01))
  · exact hno (Or.inr (hLx ▸ hLy ▸ h20))
  · exact hno (Or.inr (hLx ▸ hLy ▸ h01))
  · exact hne rfl
  · exact hno (Or.inl (hLx ▸ hLy ▸ h12))
  · exact hno (Or.inl (hLx ▸ hLy ▸ h20))
  · exact hno (Or.inr (hLx ▸ hLy ▸ h12))
  · exact hne rfl

/-- Any 4-vertex path `x₀ ~ y₁ ~ z₁ ~ x₂` with no chord edges is acyclic in any oriented digraph. -/
private lemma isAcyclic_fourPath {V : Type*} [DecidableEq V] {D : Digraph V} (hOr : D.IsOriented)
    {x₀ y₁ z₁ x₂ : V}
    (h1 : ¬ D.undirAdj x₀ z₁) (h2 : ¬ D.undirAdj x₀ x₂) (h3 : ¬ D.undirAdj y₁ x₂) :
    D.IsAcyclic ({x₀, y₁, z₁, x₂} : Finset V) := by
  by_contra hnot
  obtain ⟨L, hlen2, hnd, hmem, hcyc⟩ := exists_simple_dicycle_of_not_isAcyclic hnot
  have hlen3 : 3 ≤ L.length := by
    by_contra hlt
    have h2' : L.length = 2 := by omega
    have h01 := hcyc ⟨0, by omega⟩
    have h10 := hcyc ⟨1, by omega⟩
    have hmod01 : (0 + 1) % L.length = 1 := by rw [h2']
    have hmod10 : (1 + 1) % L.length = 0 := by rw [h2']
    have heq01 : L[(0 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[1]'(by omega) := by congr 1
    have heq10 : L[(1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by congr 1
    rw [heq01] at h01; rw [heq10] at h10
    exact hOr _ _ h01 h10
  have htwo_nbrs : ∀ v ∈ L, ∃ u₁ u₂ : V, u₁ ∈ ({x₀, y₁, z₁, x₂} : Finset V) ∧
      u₂ ∈ ({x₀, y₁, z₁, x₂} : Finset V) ∧ u₁ ≠ u₂ ∧ D.undirAdj v u₁ ∧ D.undirAdj v u₂ := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    let ip := (i + L.length - 1) % L.length
    let inx := (i + 1) % L.length
    refine ⟨L[ip]'(Nat.mod_lt _ (by omega)), L[inx]'(Nat.mod_lt _ (by omega)),
      hmem _ (List.getElem_mem _), hmem _ (List.getElem_mem _), ?_, ?_, Or.inl (hcyc ⟨i, hi⟩)⟩
    · intro heq
      have hidx := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd)
        (a₁ := ⟨ip, Nat.mod_lt _ (by omega)⟩) (a₂ := ⟨inx, Nat.mod_lt _ (by omega)⟩) heq)
      dsimp only [ip, inx] at hidx
      have hadd := congrArg (fun t => (t + 1) % L.length) hidx
      rw [Nat.mod_add_mod, Nat.mod_add_mod, show i + L.length - 1 + 1 = i + L.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi] at hadd
      by_cases hlt : i + 2 < L.length
      · rw [show i + 1 + 1 = i + 2 by omega, Nat.mod_eq_of_lt hlt] at hadd; omega
      · have hsub : (i + 1 + 1) % L.length = i + 2 - L.length := by
          have : i + 1 + 1 = L.length + (i + 2 - L.length) := by omega
          conv_lhs => rw [this]; rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        rw [hsub] at hadd; omega
    · right
      have hc := hcyc ⟨ip, Nat.mod_lt _ (by omega)⟩
      have hmod : (ip + 1) % L.length = i := by
        dsimp only [ip]; rw [Nat.mod_add_mod, show i + L.length - 1 + 1 = i + L.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      have heq : L[(ip + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[i]'hi := by congr 1
      rwa [heq] at hc
  have hx0_not : x₀ ∉ L := by
    intro hx0
    obtain ⟨u₁, u₂, hu1, hu2, hne, ha1, ha2⟩ := htwo_nbrs x₀ hx0
    have huniq : ∀ u ∈ ({x₀, y₁, z₁, x₂} : Finset V), D.undirAdj x₀ u → u = y₁ := by
      intro u hu ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu | hu
      · rw [hu] at ha; exact absurd ha (D.undirAdj_irrefl x₀)
      · exact hu
      · rw [hu] at ha; exact absurd ha h1
      · rw [hu] at ha; exact absurd ha h2
    exact hne ((huniq u₁ hu1 ha1).trans (huniq u₂ hu2 ha2).symm)
  have hx2_not : x₂ ∉ L := by
    intro hx2
    obtain ⟨u₁, u₂, hu1, hu2, hne, ha1, ha2⟩ := htwo_nbrs x₂ hx2
    have huniq : ∀ u ∈ ({x₀, y₁, z₁, x₂} : Finset V), D.undirAdj x₂ u → u = z₁ := by
      intro u hu ha
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu | hu | hu | hu
      · rw [hu] at ha; exact absurd (D.undirAdj_symm ha) h2
      · rw [hu] at ha; exact absurd (D.undirAdj_symm ha) h3
      · exact hu
      · rw [hu] at ha; exact absurd ha (D.undirAdj_irrefl x₂)
    exact hne ((huniq u₁ hu1 ha1).trans (huniq u₂ hu2 ha2).symm)
  have hsub2 : L.toFinset ⊆ ({y₁, z₁} : Finset V) := by
    intro v hv
    have hvL := List.mem_toFinset.mp hv
    have hv4 := hmem v hvL
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv4 ⊢
    rcases hv4 with rfl | rfl | rfl | rfl
    · exact absurd hvL hx0_not
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd hvL hx2_not
  have hle2 : L.length ≤ 2 := by
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ ≤ ({y₁, z₁} : Finset V).card := Finset.card_le_card hsub2
      _ ≤ 2 := Finset.card_le_two
  omega

/-- Helper for Case 2 of `sixVert_threeCoverArcs_exists_connected_fourDAG`:
if a connected crossing triple `{s, m, t}` has source `s` (HEAD `s' → s`), middle `m` (HEAD `m' → m`),
and sink `t` (TAIL `t → t'`), then some connected 4-set `T ∪ {v'}` (for a connected crossing triple `T`)
is acyclic! -/
private lemma sixVert_case2_head_contra {V : Type*} [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    {s s' m m' t t' : V}
    (hs_arc : D.adj s' s) (hm_arc : D.adj m' m) (ht_arc : D.adj t t')
    (hsrc_s : ∀ u ∈ ({s, m, t} : Finset V), ¬ D.adj u s)
    (hsnk_t : ∀ u ∈ ({s, m, t} : Finset V), ¬ D.adj t u)
    (hconn_T : ((digraphUnderlying D).induce {v : V | v ∈ ({s, m, t} : Finset V)}).Connected)
    (hno_3head : ¬ ((digraphUnderlying D).induce {v : V | v ∈ ({s, m, t'} : Finset V)}).Connected)
    (hno_3tail : ¬ ((digraphUnderlying D).induce {v : V | v ∈ ({s', m', t} : Finset V)}).Connected)
    (hnot_t' : ¬ D.IsAcyclic ({s, m, t, t'} : Finset V))
    (hnot_m' : ¬ D.IsAcyclic ({s, m, t, m'} : Finset V))
    (hnot_s' : ¬ D.IsAcyclic ({s, m, t, s'} : Finset V))
    (hT_acyc : D.IsAcyclic ({s, m, t} : Finset V)) :
    False := by
  -- Step 1: Since `{s, m, t, t'}` is not acyclic while `{s, m, t}` is, `t'` cannot be a sink in it.
  have ht'_out : D.adj t' s ∨ D.adj t' m := by
    by_contra hno
    push Not at hno
    apply hnot_t'
    have hset : ({s, m, t, t'} : Finset V) = insert t' ({s, m, t} : Finset V) := by
      ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset]
    refine isAcyclic_insert_sink t' (fun u hu => ?_) hT_acyc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu <;> rw [hu]
    · exact hno.1
    · exact hno.2
    · exact hOr t t' ht_arc
  -- Step 2: `¬ D.undirAdj s m`, else `{s, m, t'}` is a 3-HEAD connected crossing triple!
  have hno_sm : ¬ D.undirAdj s m := by
    intro hsm
    apply hno_3head
    refine @SimpleGraph.Connected.mk _ _ (fun u v => ?_) ⟨⟨s, by simp⟩⟩
    have hsm_r : ((digraphUnderlying D).induce {v : V | v ∈ ({s, m, t'} : Finset V)}).Reachable
        ⟨s, by simp⟩ ⟨m, by simp⟩ := SimpleGraph.Adj.reachable hsm
    have ht'_r : ((digraphUnderlying D).induce {v : V | v ∈ ({s, m, t'} : Finset V)}).Reachable
        ⟨s, by simp⟩ ⟨t', by simp⟩ := by
      rcases ht'_out with h | h
      · exact SimpleGraph.Adj.reachable (Or.inr h)
      · exact hsm_r.trans (SimpleGraph.Adj.reachable (Or.inr h))
    have hall : ∀ x : {v : V // v ∈ ({s, m, t'} : Finset V)},
        ((digraphUnderlying D).induce {v : V | v ∈ ({s, m, t'} : Finset V)}).Reachable ⟨s, by simp⟩ x := by
      rintro ⟨x, hx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact SimpleGraph.Reachable.refl _
      · exact hsm_r
      · exact ht'_r
    exact (hall u).symm.trans (hall v)
  -- Step 3: `t → m'`, else `t` is a sink of `{s, m, t, m'}` over acyclic `{s, m, m'}`!
  have htm' : D.adj t m' := by
    by_contra hno
    apply hnot_m'
    have hset : ({s, m, t, m'} : Finset V) = insert t ({s, m, m'} : Finset V) := by
      ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset]
    refine isAcyclic_insert_sink t (fun u hu => ?_) (isAcyclic_triple_of_not_undirAdj hOr hno_sm)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu <;> rw [hu]
    · exact hsnk_t s (by simp)
    · exact hsnk_t m (by simp)
    · exact hno
  -- Step 4: `t → s'`, else `t` is a sink of `{s, m, t, s'}` over acyclic `{s, m, s'}`!
  have hts' : D.adj t s' := by
    by_contra hno
    apply hnot_s'
    have hset : ({s, m, t, s'} : Finset V) = insert t ({s, m, s'} : Finset V) := by
      ext v; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
    rw [hset]
    refine isAcyclic_insert_sink t (fun u hu => ?_) (isAcyclic_triple_of_not_undirAdj hOr hno_sm)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with hu | hu | hu <;> rw [hu]
    · exact hsnk_t s (by simp)
    · exact hsnk_t m (by simp)
    · exact hno
  -- Step 5: `{s', m', t}` is a 3-TAIL connected crossing triple — contradiction!
  apply hno_3tail
  refine @SimpleGraph.Connected.mk _ _ (fun u v => ?_) ⟨⟨t, by simp⟩⟩
  have h1 : ((digraphUnderlying D).induce {v : V | v ∈ ({s', m', t} : Finset V)}).Reachable
      ⟨t, by simp⟩ ⟨s', by simp⟩ := SimpleGraph.Adj.reachable (Or.inl hts')
  have h2 : ((digraphUnderlying D).induce {v : V | v ∈ ({s', m', t} : Finset V)}).Reachable
      ⟨t, by simp⟩ ⟨m', by simp⟩ := SimpleGraph.Adj.reachable (Or.inl htm')
  have hall : ∀ x : {v : V // v ∈ ({s', m', t} : Finset V)},
      ((digraphUnderlying D).induce {v : V | v ∈ ({s', m', t} : Finset V)}).Reachable ⟨t, by simp⟩ x := by
    rintro ⟨x, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact SimpleGraph.Reachable.refl _
  exact (hall u).symm.trans (hall v)

/-- Fast linear-time 3-element Finset equality (avoids exponential `tauto`). -/
private lemma finset3_eq {α : Type*} [DecidableEq α] {a b c x y z : α}
    (ha : a = x ∨ a = y ∨ a = z) (hb : b = x ∨ b = y ∨ b = z) (hc : c = x ∨ c = y ∨ c = z)
    (hx : x = a ∨ x = b ∨ x = c) (hy : y = a ∨ y = b ∨ y = c) (hz : z = a ∨ z = b ∨ z = c) :
    ({a, b, c} : Finset α) = {x, y, z} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl) <;> assumption, by rintro (rfl | rfl | rfl) <;> assumption⟩

/-- Fast linear-time 4-element Finset equality (avoids exponential `tauto`). -/
private lemma finset4_eq {α : Type*} [DecidableEq α] {a b c d x y z w : α}
    (ha : a = x ∨ a = y ∨ a = z ∨ a = w) (hb : b = x ∨ b = y ∨ b = z ∨ b = w)
    (hc : c = x ∨ c = y ∨ c = z ∨ c = w) (hd : d = x ∨ d = y ∨ d = z ∨ d = w)
    (hx : x = a ∨ x = b ∨ x = c ∨ x = d) (hy : y = a ∨ y = b ∨ y = c ∨ y = d)
    (hz : z = a ∨ z = b ∨ z = c ∨ z = d) (hw : w = a ∨ w = b ∨ w = c ∨ w = d) :
    ({a, b, c, d} : Finset α) = {x, y, z, w} := by
  ext v; simp only [Finset.mem_insert, Finset.mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> assumption,
         by rintro (rfl | rfl | rfl | rfl) <;> assumption⟩

/-- Case 2 of `sixVert_threeCoverArcs_exists_connected_fourDAG`: when some crossing triple is connected. -/
private lemma sixVert_case2_has_conn_cross {V : Type*} [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    (a₁ b₁ a₂ b₂ a₃ b₃ : V)
    (hf6_inj : Function.Injective (![a₁, b₁, a₂, b₂, a₃, b₃] : Fin 6 → V))
    (h1 : D.adj a₁ b₁) (h2 : D.adj a₂ b₂) (h3 : D.adj a₃ b₃)
    (hnoCross : ∀ x₁ ∈ ({a₁, b₁} : Finset V), ∀ x₂ ∈ ({a₂, b₂} : Finset V), ∀ x₃ ∈ ({a₃, b₃} : Finset V),
      D.IsAcyclic ({x₁, x₂, x₃} : Finset V))
    (hex_cc : ∃ (x₀ : V) (_ : x₀ ∈ ({a₁, b₁} : Finset V)) (x₁ : V) (_ : x₁ ∈ ({a₂, b₂} : Finset V))
      (x₂ : V) (_ : x₂ ∈ ({a₃, b₃} : Finset V)),
      ((digraphUnderlying D).induce {v : V | v ∈ ({x₀, x₁, x₂} : Finset V)}).Connected) :
    ∃ R : Finset V, R ⊆ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset V) ∧ R.card = 4 ∧
      D.IsAcyclic R ∧ ((digraphUnderlying D).induce {v : V | v ∈ R}).Connected := by
  let f6 : Fin 6 → V := ![a₁, b₁, a₂, b₂, a₃, b₃]
  have hne6 : ∀ i j : Fin 6, i ≠ j → f6 i ≠ f6 j := fun i j hij h => hij (hf6_inj h)
  have hf6_memP : ∀ i : Fin 6, f6 i ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset V) := fun i => by
    fin_cases i <;> simp [f6]
  have hcard4_of_inj : ∀ i₁ i₂ i₃ i₄ : Fin 6,
      i₁ ≠ i₂ → i₁ ≠ i₃ → i₁ ≠ i₄ → i₂ ≠ i₃ → i₂ ≠ i₄ → i₃ ≠ i₄ →
      ({f6 i₁, f6 i₂, f6 i₃, f6 i₄} : Finset V).card = 4 := by
    intro i₁ i₂ i₃ i₄ h12 h13 h14 h23 h24 h34
    rw [Finset.card_insert_of_notMem (by simp [hne6 _ _ h12, hne6 _ _ h13, hne6 _ _ h14]),
      Finset.card_insert_of_notMem (by simp [hne6 _ _ h23, hne6 _ _ h24]),
      Finset.card_pair (hne6 _ _ h34)]
  by_contra hno4
  have hnot_ext : ∀ (i₀ i₁ i₂ : Fin 2),
      let u₀ := f6 ⟨i₀.1, by omega⟩
      let u₁ := f6 ⟨2 + i₁.1, by omega⟩
      let u₂ := f6 ⟨4 + i₂.1, by omega⟩
      ((digraphUnderlying D).induce {v : V | v ∈ ({u₀, u₁, u₂} : Finset V)}).Connected →
      ¬ D.IsAcyclic ({u₀, u₁, u₂, f6 ⟨1 - i₀.1, by omega⟩} : Finset V) ∧
      ¬ D.IsAcyclic ({u₀, u₁, u₂, f6 ⟨2 + (1 - i₁.1), by omega⟩} : Finset V) ∧
      ¬ D.IsAcyclic ({u₀, u₁, u₂, f6 ⟨4 + (1 - i₂.1), by omega⟩} : Finset V) := by
    intro i₀ i₁ i₂ u₀ u₁ u₂ hcT
    have hconn_add : ∀ (w w' : V), w ∈ ({u₀, u₁, u₂} : Finset V) → D.undirAdj w w' →
        ((digraphUnderlying D).induce {v : V | v ∈ ({u₀, u₁, u₂, w'} : Finset V)}).Connected := by
      intro w w' hw hadj
      have hsub34 : ∀ z : V, z ∈ ({u₀, u₁, u₂} : Finset V) → z ∈ ({u₀, u₁, u₂, w'} : Finset V) := fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl <;> simp
      have hlift : ∀ x y : {v : V // v ∈ ({u₀, u₁, u₂} : Finset V)},
          ((digraphUnderlying D).induce {v : V | v ∈ ({u₀, u₁, u₂, w'} : Finset V)}).Reachable
            ⟨x.1, hsub34 x.1 x.2⟩ ⟨y.1, hsub34 y.1 y.2⟩ := by
        intro x y
        obtain ⟨p⟩ := hcT.preconnected x y
        induction p with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hab _ ih =>
          have hab' : ((digraphUnderlying D).induce {v : V | v ∈ ({u₀, u₁, u₂, w'} : Finset V)}).Adj
              ⟨a.1, hsub34 a.1 a.2⟩ ⟨b.1, hsub34 b.1 b.2⟩ := hab
          exact hab'.reachable.trans ih
      refine @SimpleGraph.Connected.mk _ _ (fun x y => ?_) ⟨⟨w, hsub34 w hw⟩⟩
      have hto_w : ∀ z : {v : V // v ∈ ({u₀, u₁, u₂, w'} : Finset V)},
          ((digraphUnderlying D).induce {v : V | v ∈ ({u₀, u₁, u₂, w'} : Finset V)}).Reachable
            ⟨w, hsub34 w hw⟩ z := by
        rintro ⟨z, hz⟩
        by_cases hzw' : z = w'
        · subst hzw'; exact SimpleGraph.Adj.reachable hadj
        · have hzT : z ∈ ({u₀, u₁, u₂} : Finset V) := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl | rfl | h <;> first | simp | exact absurd h hzw'
          exact hlift ⟨w, hw⟩ ⟨z, hzT⟩
      exact (hto_w x).symm.trans (hto_w y)
    have hsubP : ∀ (j : Fin 6), ({u₀, u₁, u₂, f6 j} : Finset V) ⊆ {a₁, b₁, a₂, b₂, a₃, b₃} := fun j v hv => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl <;> exact hf6_memP _
    refine ⟨fun hA => hno4 ⟨_, hsubP _, ?_, hA, hconn_add u₀ _ (by simp) ?_⟩,
            fun hA => hno4 ⟨_, hsubP _, ?_, hA, hconn_add u₁ _ (by simp) ?_⟩,
            fun hA => hno4 ⟨_, hsubP _, ?_, hA, hconn_add u₂ _ (by simp) ?_⟩⟩
    · exact hcard4_of_inj _ _ _ _
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    · fin_cases i₀; exact Or.inl h1; exact Or.inr h1
    · exact hcard4_of_inj _ _ _ _
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    · fin_cases i₁; exact Or.inl h2; exact Or.inr h2
    · exact hcard4_of_inj _ _ _ _
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
        (by intro h; have := congrArg Fin.val h; dsimp only at this; omega)
    · fin_cases i₂; exact Or.inl h3; exact Or.inr h3
  have hsrc_head : ∀ (i₀ i₁ i₂ : Fin 2),
      let u₀ := f6 ⟨i₀.1, by omega⟩
      let u₁ := f6 ⟨2 + i₁.1, by omega⟩
      let u₂ := f6 ⟨4 + i₂.1, by omega⟩
      ((digraphUnderlying D).induce {v : V | v ∈ ({u₀, u₁, u₂} : Finset V)}).Connected →
      ((∀ w ∈ ({u₀, u₁, u₂} : Finset V), ¬ D.adj w u₀) → i₀ = 1) ∧
      ((∀ w ∈ ({u₀, u₁, u₂} : Finset V), ¬ D.adj w u₁) → i₁ = 1) ∧
      ((∀ w ∈ ({u₀, u₁, u₂} : Finset V), ¬ D.adj w u₂) → i₂ = 1) := by
    intro i₀ i₁ i₂ u₀ u₁ u₂ hcT
    obtain ⟨hn0, hn1, hn2⟩ := hnot_ext i₀ i₁ i₂ hcT
    have hu0m : u₀ ∈ ({a₁, b₁} : Finset V) := by fin_cases i₀ <;> simp [u₀, f6]
    have hu1m : u₁ ∈ ({a₂, b₂} : Finset V) := by fin_cases i₁ <;> simp [u₁, f6]
    have hu2m : u₂ ∈ ({a₃, b₃} : Finset V) := by fin_cases i₂ <;> simp [u₂, f6]
    refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
    · fin_cases i₀
      · exfalso; apply hn0
        have hset : ({u₀, u₁, u₂, f6 ⟨1 - 0, by omega⟩} : Finset V) =
            insert u₀ ({f6 ⟨1 - 0, by omega⟩, u₁, u₂} : Finset V) :=
          finset4_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        rw [hset]
        refine isAcyclic_insert_source u₀ (fun w hw => ?_) (hnoCross _ (by simp [f6]) _ hu1m _ hu2m)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw | hw | hw <;> rw [hw]
        · exact hOr a₁ b₁ h1
        · exact hs u₁ (by simp)
        · exact hs u₂ (by simp)
      · rfl
    · fin_cases i₁
      · exfalso; apply hn1
        have hset : ({u₀, u₁, u₂, f6 ⟨2 + (1 - 0), by omega⟩} : Finset V) =
            insert u₁ ({u₀, f6 ⟨2 + (1 - 0), by omega⟩, u₂} : Finset V) :=
          finset4_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        rw [hset]
        refine isAcyclic_insert_source u₁ (fun w hw => ?_) (hnoCross _ hu0m _ (by simp [f6]) _ hu2m)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw | hw | hw <;> rw [hw]
        · exact hs u₀ (by simp)
        · exact hOr a₂ b₂ h2
        · exact hs u₂ (by simp)
      · rfl
    · fin_cases i₂
      · exfalso; apply hn2
        have hset : ({u₀, u₁, u₂, f6 ⟨4 + (1 - 0), by omega⟩} : Finset V) =
            insert u₂ ({u₀, u₁, f6 ⟨4 + (1 - 0), by omega⟩} : Finset V) :=
          finset4_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        rw [hset]
        refine isAcyclic_insert_source u₂ (fun w hw => ?_) (hnoCross _ hu0m _ hu1m _ (by simp [f6]))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw | hw | hw <;> rw [hw]
        · exact hs u₀ (by simp)
        · exact hs u₁ (by simp)
        · exact hOr a₃ b₃ h3
      · rfl
  have hsnk_tail : ∀ (i₀ i₁ i₂ : Fin 2),
      let u₀ := f6 ⟨i₀.1, by omega⟩
      let u₁ := f6 ⟨2 + i₁.1, by omega⟩
      let u₂ := f6 ⟨4 + i₂.1, by omega⟩
      ((digraphUnderlying D).induce {v : V | v ∈ ({u₀, u₁, u₂} : Finset V)}).Connected →
      ((∀ w ∈ ({u₀, u₁, u₂} : Finset V), ¬ D.adj u₀ w) → i₀ = 0) ∧
      ((∀ w ∈ ({u₀, u₁, u₂} : Finset V), ¬ D.adj u₁ w) → i₁ = 0) ∧
      ((∀ w ∈ ({u₀, u₁, u₂} : Finset V), ¬ D.adj u₂ w) → i₂ = 0) := by
    intro i₀ i₁ i₂ u₀ u₁ u₂ hcT
    obtain ⟨hn0, hn1, hn2⟩ := hnot_ext i₀ i₁ i₂ hcT
    have hu0m : u₀ ∈ ({a₁, b₁} : Finset V) := by fin_cases i₀ <;> simp [u₀, f6]
    have hu1m : u₁ ∈ ({a₂, b₂} : Finset V) := by fin_cases i₁ <;> simp [u₁, f6]
    have hu2m : u₂ ∈ ({a₃, b₃} : Finset V) := by fin_cases i₂ <;> simp [u₂, f6]
    refine ⟨fun hs => ?_, fun hs => ?_, fun hs => ?_⟩
    · fin_cases i₀
      · rfl
      · exfalso; apply hn0
        have hset : ({u₀, u₁, u₂, f6 ⟨1 - 1, by omega⟩} : Finset V) =
            insert u₀ ({f6 ⟨1 - 1, by omega⟩, u₁, u₂} : Finset V) :=
          finset4_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        rw [hset]
        refine isAcyclic_insert_sink u₀ (fun w hw => ?_) (hnoCross _ (by simp [f6]) _ hu1m _ hu2m)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw | hw | hw <;> rw [hw]
        · exact hOr a₁ b₁ h1
        · exact hs u₁ (by simp)
        · exact hs u₂ (by simp)
    · fin_cases i₁
      · rfl
      · exfalso; apply hn1
        have hset : ({u₀, u₁, u₂, f6 ⟨2 + (1 - 1), by omega⟩} : Finset V) =
            insert u₁ ({u₀, f6 ⟨2 + (1 - 1), by omega⟩, u₂} : Finset V) :=
          finset4_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        rw [hset]
        refine isAcyclic_insert_sink u₁ (fun w hw => ?_) (hnoCross _ hu0m _ (by simp [f6]) _ hu2m)
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw | hw | hw <;> rw [hw]
        · exact hs u₀ (by simp)
        · exact hOr a₂ b₂ h2
        · exact hs u₂ (by simp)
    · fin_cases i₂
      · rfl
      · exfalso; apply hn2
        have hset : ({u₀, u₁, u₂, f6 ⟨4 + (1 - 1), by omega⟩} : Finset V) =
            insert u₂ ({u₀, u₁, f6 ⟨4 + (1 - 1), by omega⟩} : Finset V) :=
          finset4_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
        rw [hset]
        refine isAcyclic_insert_sink u₂ (fun w hw => ?_) (hnoCross _ hu0m _ hu1m _ (by simp [f6]))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw | hw | hw <;> rw [hw]
        · exact hs u₀ (by simp)
        · exact hs u₁ (by simp)
        · exact hOr a₃ b₃ h3
  have hno_bbb : ¬ ((digraphUnderlying D).induce {v : V | v ∈ ({b₁, b₂, b₃} : Finset V)}).Connected := by
    intro hc
    have hA := hnoCross b₁ (by simp) b₂ (by simp) b₃ (by simp)
    obtain ⟨t, ht, htsnk⟩ := exists_sink_of_isAcyclic (by simp : ({b₁, b₂, b₃} : Finset V).Nonempty) hA
    have hs := hsnk_tail 1 1 1 (by simpa [f6] using hc)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact absurd (hs.1 htsnk) (by decide)
    · exact absurd (hs.2.1 htsnk) (by decide)
    · exact absurd (hs.2.2 htsnk) (by decide)
  have hno_aaa : ¬ ((digraphUnderlying D).induce {v : V | v ∈ ({a₁, a₂, a₃} : Finset V)}).Connected := by
    intro hc
    have hA := hnoCross a₁ (by simp) a₂ (by simp) a₃ (by simp)
    obtain ⟨s, hs_m, hssrc⟩ := exists_source_of_isAcyclic (by simp : ({a₁, a₂, a₃} : Finset V).Nonempty) hA
    have hs := hsrc_head 0 0 0 (by simpa [f6] using hc)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs_m
    rcases hs_m with rfl | rfl | rfl
    · exact absurd (hs.1 hssrc) (by decide)
    · exact absurd (hs.2.1 hssrc) (by decide)
    · exact absurd (hs.2.2 hssrc) (by decide)
  obtain ⟨x₀, hx0, x₁, hx1, x₂, hx2, hcT⟩ := hex_cc
  have hmem_fin2 : ∀ (p q v : V), v ∈ ({p, q} : Finset V) → ∃ i : Fin 2, v = if i = 0 then p else q := by
    intro p q v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  obtain ⟨i₀, rfl⟩ := hmem_fin2 a₁ b₁ x₀ hx0
  obtain ⟨i₁, rfl⟩ := hmem_fin2 a₂ b₂ x₁ hx1
  obtain ⟨i₂, rfl⟩ := hmem_fin2 a₃ b₃ x₂ hx2
  have hf_eq : (if i₀ = 0 then a₁ else b₁) = f6 ⟨i₀.1, by omega⟩ ∧
      (if i₁ = 0 then a₂ else b₂) = f6 ⟨2 + i₁.1, by omega⟩ ∧
      (if i₂ = 0 then a₃ else b₃) = f6 ⟨4 + i₂.1, by omega⟩ := by
    fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> simp [f6]
  have hT_acyc := hnoCross _ hx0 _ hx1 _ hx2
  obtain ⟨s, hsT, hssrc⟩ := exists_source_of_isAcyclic (by simp : ({_, _, _} : Finset V).Nonempty) hT_acyc
  obtain ⟨t, htT, htsnk⟩ := exists_sink_of_isAcyclic (by simp : ({_, _, _} : Finset V).Nonempty) hT_acyc
  have hcT' : ((digraphUnderlying D).induce
      {v : V | v ∈ ({f6 ⟨i₀.1, by omega⟩, f6 ⟨2 + i₁.1, by omega⟩, f6 ⟨4 + i₂.1, by omega⟩} : Finset V)}).Connected := by
    have hset : ({if i₀ = 0 then a₁ else b₁, if i₁ = 0 then a₂ else b₂, if i₂ = 0 then a₃ else b₃} : Finset V) =
        {f6 ⟨i₀.1, by omega⟩, f6 ⟨2 + i₁.1, by omega⟩, f6 ⟨4 + i₂.1, by omega⟩} := by
      rw [hf_eq.1, hf_eq.2.1, hf_eq.2.2]
    exact hset ▸ hcT
  have hsh := hsrc_head i₀ i₁ i₂ hcT'
  have hst := hsnk_tail i₀ i₁ i₂ hcT'
  have hne_ext := hnot_ext i₀ i₁ i₂ hcT'
  have hset_conn_eq : ∀ {A B : Finset V}, A = B →
      ((digraphUnderlying D).induce {v : V | v ∈ A}).Connected →
      ((digraphUnderlying D).induce {v : V | v ∈ B}).Connected := by
    intro A B hAB h; subst hAB; exact h
  have hrev_conn : ∀ (A : Finset V),
      ((digraphUnderlying D).induce {v : V | v ∈ A}).Connected ↔
      ((digraphUnderlying D.rev).induce {v : V | v ∈ A}).Connected := fun A => by
    have heq : (digraphUnderlying D.rev) = digraphUnderlying D := by
      ext u v; change (D.adj v u ∨ D.adj u v) ↔ (D.adj u v ∨ D.adj v u); exact or_comm
    rw [heq]
  have hrev_or : D.rev.IsOriented := fun u v h1 h2 => hOr v u h1 h2
  have hcheck_src : ∀ (k : Fin 3),
      let u := ![f6 ⟨i₀.1, by omega⟩, f6 ⟨2 + i₁.1, by omega⟩, f6 ⟨4 + i₂.1, by omega⟩] k
      s = u → ![i₀, i₁, i₂] k = 1 := fun k hk => by
    fin_cases k
    · exact hsh.1 (by simpa [hf_eq.1, hf_eq.2.1, hf_eq.2.2, hk] using hssrc)
    · exact hsh.2.1 (by simpa [hf_eq.1, hf_eq.2.1, hf_eq.2.2, hk] using hssrc)
    · exact hsh.2.2 (by simpa [hf_eq.1, hf_eq.2.1, hf_eq.2.2, hk] using hssrc)
  have hcheck_snk : ∀ (k : Fin 3),
      let u := ![f6 ⟨i₀.1, by omega⟩, f6 ⟨2 + i₁.1, by omega⟩, f6 ⟨4 + i₂.1, by omega⟩] k
      t = u → ![i₀, i₁, i₂] k = 0 := fun k hk => by
    fin_cases k
    · exact hst.1 (by simpa [hf_eq.1, hf_eq.2.1, hf_eq.2.2, hk] using htsnk)
    · exact hst.2.1 (by simpa [hf_eq.1, hf_eq.2.1, hf_eq.2.2, hk] using htsnk)
    · exact hst.2.2 (by simpa [hf_eq.1, hf_eq.2.1, hf_eq.2.2, hk] using htsnk)
  have hclose_head : ∀ (uS uS' uM uM' uT uT' : V),
      D.adj uS' uS → D.adj uM' uM → D.adj uT uT' →
      ({uS, uM, uT} : Finset V) = {f6 ⟨i₀.1, by omega⟩, f6 ⟨2 + i₁.1, by omega⟩, f6 ⟨4 + i₂.1, by omega⟩} →
      ({uS, uM, uT'} : Finset V) = {b₁, b₂, b₃} →
      ({uS', uM', uT} : Finset V) = {a₁, a₂, a₃} →
      s = uS → t = uT →
      ¬ D.IsAcyclic ({uS, uM, uT, uT'} : Finset V) →
      ¬ D.IsAcyclic ({uS, uM, uT, uM'} : Finset V) →
      ¬ D.IsAcyclic ({uS, uM, uT, uS'} : Finset V) → False := by
    intro uS uS' uM uM' uT uT' hSa hMa hTa hEqT hEqB hEqA hs_eq ht_eq hnT hnM hnS
    exact sixVert_case2_head_contra hOr hSa hMa hTa
      (by rw [hEqT, ← hs_eq]; simpa [hf_eq.1, hf_eq.2.1, hf_eq.2.2] using hssrc)
      (by rw [hEqT, ← ht_eq]; simpa [hf_eq.1, hf_eq.2.1, hf_eq.2.2] using htsnk)
      (hset_conn_eq hEqT.symm hcT')
      (fun h => hno_bbb (hset_conn_eq hEqB h))
      (fun h => hno_aaa (hset_conn_eq hEqA h))
      hnT hnM hnS
      (by rw [hEqT]; simpa [hf_eq.1, hf_eq.2.1, hf_eq.2.2] using hT_acyc)
  have hclose_tail : ∀ (uS uS' uM uM' uT uT' : V),
      D.adj uS' uS → D.adj uM uM' → D.adj uT uT' →
      ({uT, uM, uS} : Finset V) = {f6 ⟨i₀.1, by omega⟩, f6 ⟨2 + i₁.1, by omega⟩, f6 ⟨4 + i₂.1, by omega⟩} →
      ({uT, uM, uS'} : Finset V) = {a₁, a₂, a₃} →
      ({uT', uM', uS} : Finset V) = {b₁, b₂, b₃} →
      s = uS → t = uT →
      ¬ D.IsAcyclic ({uT, uM, uS, uS'} : Finset V) →
      ¬ D.IsAcyclic ({uT, uM, uS, uM'} : Finset V) →
      ¬ D.IsAcyclic ({uT, uM, uS, uT'} : Finset V) → False := by
    intro uS uS' uM uM' uT uT' hSa hMa hTa hEqT hEqA hEqB hs_eq ht_eq hnS hnM hnT
    exact sixVert_case2_head_contra (D := D.rev) hrev_or hTa hMa hSa
      (by rw [hEqT, ← ht_eq]; simpa [Digraph.rev, hf_eq.1, hf_eq.2.1, hf_eq.2.2] using htsnk)
      (by rw [hEqT, ← hs_eq]; simpa [Digraph.rev, hf_eq.1, hf_eq.2.1, hf_eq.2.2] using hssrc)
      ((hrev_conn _).mp (hset_conn_eq hEqT.symm hcT'))
      (fun h => hno_aaa (hset_conn_eq hEqA ((hrev_conn _).mpr h)))
      (fun h => hno_bbb (hset_conn_eq hEqB ((hrev_conn _).mpr h)))
      (by rwa [Digraph.isAcyclic_rev_iff])
      (by rwa [Digraph.isAcyclic_rev_iff])
      (by rwa [Digraph.isAcyclic_rev_iff])
      (by rw [Digraph.isAcyclic_rev_iff, hEqT]; simpa [hf_eq.1, hf_eq.2.1, hf_eq.2.2] using hT_acyc)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hsT htT
  rw [hf_eq.1, hf_eq.2.1, hf_eq.2.2] at hsT htT
  fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂
  · exact hno_aaa (by simpa [f6] using hcT')
  · have hs2 : s = f6 5 := by
      rcases hsT with h | h | h
      · exact absurd (hcheck_src 0 h) (by decide)
      · exact absurd (hcheck_src 1 h) (by decide)
      · exact h
    rcases htT with ht0 | ht1 | ht2
    · exact hclose_tail b₃ a₃ a₂ b₂ a₁ b₁ h3 h2 h1
        (finset3_eq (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        hs2 ht0
        (by rw [finset4_eq (x := f6 0) (y := f6 2) (z := f6 5) (w := f6 4) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.2)
        (by rw [finset4_eq (x := f6 0) (y := f6 2) (z := f6 5) (w := f6 3) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.1)
        (by rw [finset4_eq (x := f6 0) (y := f6 2) (z := f6 5) (w := f6 1) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.1)
    · exact hclose_tail b₃ a₃ a₁ b₁ a₂ b₂ h3 h1 h2
        (finset3_eq (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        hs2 ht1
        (by rw [finset4_eq (x := f6 0) (y := f6 2) (z := f6 5) (w := f6 4) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.2)
        (by rw [finset4_eq (x := f6 0) (y := f6 2) (z := f6 5) (w := f6 1) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.1)
        (by rw [finset4_eq (x := f6 0) (y := f6 2) (z := f6 5) (w := f6 3) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.1)
    · exact absurd (hcheck_snk 2 ht2) (by decide)
  · have hs1 : s = f6 3 := by
      rcases hsT with h | h | h
      · exact absurd (hcheck_src 0 h) (by decide)
      · exact h
      · exact absurd (hcheck_src 2 h) (by decide)
    rcases htT with ht0 | ht1 | ht2
    · exact hclose_tail b₂ a₂ a₃ b₃ a₁ b₁ h2 h3 h1
        (finset3_eq (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        hs1 ht0
        (by rw [finset4_eq (x := f6 0) (y := f6 3) (z := f6 4) (w := f6 2) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.1)
        (by rw [finset4_eq (x := f6 0) (y := f6 3) (z := f6 4) (w := f6 5) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.2)
        (by rw [finset4_eq (x := f6 0) (y := f6 3) (z := f6 4) (w := f6 1) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.1)
    · exact absurd (hcheck_snk 1 ht1) (by decide)
    · exact hclose_tail b₂ a₂ a₁ b₁ a₃ b₃ h2 h1 h3
        (finset3_eq (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        hs1 ht2
        (by rw [finset4_eq (x := f6 0) (y := f6 3) (z := f6 4) (w := f6 2) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.1)
        (by rw [finset4_eq (x := f6 0) (y := f6 3) (z := f6 4) (w := f6 1) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.1)
        (by rw [finset4_eq (x := f6 0) (y := f6 3) (z := f6 4) (w := f6 5) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.2)
  · have ht0 : t = f6 0 := by
      rcases htT with h | h | h
      · exact h
      · exact absurd (hcheck_snk 1 h) (by decide)
      · exact absurd (hcheck_snk 2 h) (by decide)
    rcases hsT with hs0 | hs1 | hs2
    · exact absurd (hcheck_src 0 hs0) (by decide)
    · exact hclose_head b₂ a₂ b₃ a₃ a₁ b₁ h2 h3 h1
        (finset3_eq (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        hs1 ht0
        (by rw [finset4_eq (x := f6 0) (y := f6 3) (z := f6 5) (w := f6 1) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.1)
        (by rw [finset4_eq (x := f6 0) (y := f6 3) (z := f6 5) (w := f6 4) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.2)
        (by rw [finset4_eq (x := f6 0) (y := f6 3) (z := f6 5) (w := f6 2) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.1)
    · exact hclose_head b₃ a₃ b₂ a₂ a₁ b₁ h3 h2 h1
        (finset3_eq (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        hs2 ht0
        (by rw [finset4_eq (x := f6 0) (y := f6 3) (z := f6 5) (w := f6 1) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.1)
        (by rw [finset4_eq (x := f6 0) (y := f6 3) (z := f6 5) (w := f6 2) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.1)
        (by rw [finset4_eq (x := f6 0) (y := f6 3) (z := f6 5) (w := f6 4) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.2)
  · have hs0 : s = f6 1 := by
      rcases hsT with h | h | h
      · exact h
      · exact absurd (hcheck_src 1 h) (by decide)
      · exact absurd (hcheck_src 2 h) (by decide)
    rcases htT with ht0 | ht1 | ht2
    · exact absurd (hcheck_snk 0 ht0) (by decide)
    · exact hclose_tail b₁ a₁ a₃ b₃ a₂ b₂ h1 h3 h2
        (finset3_eq (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        hs0 ht1
        (by rw [finset4_eq (x := f6 1) (y := f6 2) (z := f6 4) (w := f6 0) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.1)
        (by rw [finset4_eq (x := f6 1) (y := f6 2) (z := f6 4) (w := f6 5) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.2)
        (by rw [finset4_eq (x := f6 1) (y := f6 2) (z := f6 4) (w := f6 3) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.1)
    · exact hclose_tail b₁ a₁ a₂ b₂ a₃ b₃ h1 h2 h3
        (finset3_eq (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        hs0 ht2
        (by rw [finset4_eq (x := f6 1) (y := f6 2) (z := f6 4) (w := f6 0) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.1)
        (by rw [finset4_eq (x := f6 1) (y := f6 2) (z := f6 4) (w := f6 3) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.1)
        (by rw [finset4_eq (x := f6 1) (y := f6 2) (z := f6 4) (w := f6 5) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.2)
  · have ht1 : t = f6 2 := by
      rcases htT with h | h | h
      · exact absurd (hcheck_snk 0 h) (by decide)
      · exact h
      · exact absurd (hcheck_snk 2 h) (by decide)
    rcases hsT with hs0 | hs1 | hs2
    · exact hclose_head b₁ a₁ b₃ a₃ a₂ b₂ h1 h3 h2
        (finset3_eq (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        hs0 ht1
        (by rw [finset4_eq (x := f6 1) (y := f6 2) (z := f6 5) (w := f6 3) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.1)
        (by rw [finset4_eq (x := f6 1) (y := f6 2) (z := f6 5) (w := f6 4) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.2)
        (by rw [finset4_eq (x := f6 1) (y := f6 2) (z := f6 5) (w := f6 0) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.1)
    · exact absurd (hcheck_src 1 hs1) (by decide)
    · exact hclose_head b₃ a₃ b₁ a₁ a₂ b₂ h3 h1 h2
        (finset3_eq (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        hs2 ht1
        (by rw [finset4_eq (x := f6 1) (y := f6 2) (z := f6 5) (w := f6 3) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.1)
        (by rw [finset4_eq (x := f6 1) (y := f6 2) (z := f6 5) (w := f6 0) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.1)
        (by rw [finset4_eq (x := f6 1) (y := f6 2) (z := f6 5) (w := f6 4) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.2)
  · have ht2 : t = f6 4 := by
      rcases htT with h | h | h
      · exact absurd (hcheck_snk 0 h) (by decide)
      · exact absurd (hcheck_snk 1 h) (by decide)
      · exact h
    rcases hsT with hs0 | hs1 | hs2
    · exact hclose_head b₁ a₁ b₂ a₂ a₃ b₃ h1 h2 h3
        (finset3_eq (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        hs0 ht2
        (by rw [finset4_eq (x := f6 1) (y := f6 3) (z := f6 4) (w := f6 5) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.2)
        (by rw [finset4_eq (x := f6 1) (y := f6 3) (z := f6 4) (w := f6 2) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.1)
        (by rw [finset4_eq (x := f6 1) (y := f6 3) (z := f6 4) (w := f6 0) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.1)
    · exact hclose_head b₂ a₂ b₁ a₁ a₃ b₃ h2 h1 h3
        (finset3_eq (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp))
        hs1 ht2
        (by rw [finset4_eq (x := f6 1) (y := f6 3) (z := f6 4) (w := f6 5) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.2)
        (by rw [finset4_eq (x := f6 1) (y := f6 3) (z := f6 4) (w := f6 0) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.1)
        (by rw [finset4_eq (x := f6 1) (y := f6 3) (z := f6 4) (w := f6 2) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6]) (by simp [f6])]; exact hne_ext.2.1)
    · exact absurd (hcheck_src 2 hs2) (by decide)
  · exact hno_bbb (by simpa [f6] using hcT')

/-- **Pure-Logic 6-Vertex Connected 4-DAG Lemma (replacing the 435,185-case search of Astra #115 §2.2):**
In ANY oriented graph on 6 distinct vertices formed by 3 disjoint cover arcs `a₁ → b₁`, `a₂ → b₂`,
`a₃ → b₃`, if the 6 vertices induce an undirected connected graph and NO crossing triple
`{x₁, x₂, x₃}` (`xᵢ ∈ {aᵢ, bᵢ}`) induces a directed triangle, then there exists a 4-vertex subset `R`
which is BOTH acyclic AND undirected-connected! -/
theorem sixVert_threeCoverArcs_exists_connected_fourDAG {V : Type*} [DecidableEq V]
    {D : Digraph V} (hOr : D.IsOriented)
    (a₁ b₁ a₂ b₂ a₃ b₃ : V)
    (hcard : ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset V).card = 6)
    (h1 : D.adj a₁ b₁) (h2 : D.adj a₂ b₂) (h3 : D.adj a₃ b₃)
    (hconn : ((digraphUnderlying D).induce {v : V | v ∈ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset V)}).Connected)
    (hnoCross : ∀ x₁ ∈ ({a₁, b₁} : Finset V), ∀ x₂ ∈ ({a₂, b₂} : Finset V), ∀ x₃ ∈ ({a₃, b₃} : Finset V),
      D.IsAcyclic ({x₁, x₂, x₃} : Finset V)) :
    ∃ R : Finset V, R ⊆ ({a₁, b₁, a₂, b₂, a₃, b₃} : Finset V) ∧ R.card = 4 ∧
      D.IsAcyclic R ∧ ((digraphUnderlying D).induce {v : V | v ∈ R}).Connected := by
  let P : Finset V := {a₁, b₁, a₂, b₂, a₃, b₃}
  let f6 : Fin 6 → V := ![a₁, b₁, a₂, b₂, a₃, b₃]
  have himg6 : Finset.univ.image f6 = P := by
    ext v; simp only [P, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ,
      Fin.isValue, Finset.mem_insert, Finset.mem_singleton, f6,
      Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro (h | h | h | h | h | h | ⟨i, _⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h.symm)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h.symm))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h.symm))))
      · exact Fin.elim0 i
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  have hf6_inj : Function.Injective f6 := by
    have hinj := Finset.injOn_of_card_image_eq (s := (Finset.univ : Finset (Fin 6))) (f := f6)
      (by rw [himg6, Finset.card_univ, Fintype.card_fin]; exact hcard)
    exact fun i j hij => hinj (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hne6 : ∀ i j : Fin 6, i ≠ j → f6 i ≠ f6 j := fun i j hij h => hij (hf6_inj h)
  let P0 : Finset V := {a₁, b₁}
  let P1 : Finset V := {a₂, b₂}
  let P2 : Finset V := {a₃, b₃}
  by_cases hex_cc : ∃ (x₀ : V) (_ : x₀ ∈ P0) (x₁ : V) (_ : x₁ ∈ P1) (x₂ : V) (_ : x₂ ∈ P2),
      ((digraphUnderlying D).induce {v : V | v ∈ ({x₀, x₁, x₂} : Finset V)}).Connected
  · exact sixVert_case2_has_conn_cross hOr a₁ b₁ a₂ b₂ a₃ b₃ hf6_inj h1 h2 h3 hnoCross hex_cc
  · -- **Case 1:** NO crossing triple is connected! Find a chordless 4-vertex path across the 3 pairs!
    push Not at hex_cc
    have hno_conn3 : ∀ x₀ ∈ P0, ∀ x₁ ∈ P1, ∀ x₂ ∈ P2,
        ¬ ((D.undirAdj x₀ x₁ ∧ D.undirAdj x₁ x₂) ∨
           (D.undirAdj x₀ x₂ ∧ D.undirAdj x₂ x₁) ∨
           (D.undirAdj x₁ x₀ ∧ D.undirAdj x₀ x₂)) := by
      intro x₀ hx0 x₁ hx1 x₂ hx2 h
      apply hex_cc x₀ hx0 x₁ hx1 x₂ hx2
      refine @SimpleGraph.Connected.mk _ _ (fun u v => ?_) ⟨⟨x₀, by simp⟩⟩
      have h01 : ∀ (a b c : V), ({a, b, c} : Finset V) = {x₀, x₁, x₂} →
          D.undirAdj a b → D.undirAdj b c →
          ∀ x y : {v : V // v ∈ ({x₀, x₁, x₂} : Finset V)},
            ((digraphUnderlying D).induce {v : V | v ∈ ({x₀, x₁, x₂} : Finset V)}).Reachable x y := by
        intro a b c heq hab hbc x y
        have hb : b ∈ ({x₀, x₁, x₂} : Finset V) := heq ▸ by simp
        have hto : ∀ z : {v : V // v ∈ ({x₀, x₁, x₂} : Finset V)},
            ((digraphUnderlying D).induce {v : V | v ∈ ({x₀, x₁, x₂} : Finset V)}).Reachable ⟨b, hb⟩ z := by
          rintro ⟨z, hz⟩
          rw [← heq] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact SimpleGraph.Adj.reachable (D.undirAdj_symm hab)
          · exact SimpleGraph.Reachable.refl _
          · exact SimpleGraph.Adj.reachable hbc
        exact (hto x).symm.trans (hto y)
      rcases h with ⟨h01a, h12a⟩ | ⟨h02a, h21a⟩ | ⟨h10a, h02a⟩
      · exact h01 x₀ x₁ x₂ rfl h01a h12a u v
      · exact h01 x₀ x₂ x₁ (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) h02a h21a u v
      · exact h01 x₁ x₀ x₂ (finset3_eq (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)) h10a h02a u v
    have hbuild_path : ∀ (A B C : Finset V) (uB vB : V),
        B = {uB, vB} → D.undirAdj uB vB →
        (∀ x ∈ A, ∀ y ∈ B, ∀ z ∈ C,
          ¬ ((D.undirAdj x y ∧ D.undirAdj y z) ∨
             (D.undirAdj x z ∧ D.undirAdj z y) ∨
             (D.undirAdj y x ∧ D.undirAdj x z))) →
        A ⊆ P → B ⊆ P → C ⊆ P →
        Disjoint A B → Disjoint A C → Disjoint B C → uB ≠ vB →
        (∃ x ∈ A, ∃ y ∈ B, D.undirAdj x y) →
        (∃ z ∈ B, ∃ w ∈ C, D.undirAdj z w) →
        ∃ R : Finset V, R ⊆ P ∧ R.card = 4 ∧ D.IsAcyclic R ∧
          ((digraphUnderlying D).induce {v : V | v ∈ R}).Connected := by
      intro A B C uB vB hB huvB hno3 hAP hBP hCP hAB hAC hBC hne_uv ⟨x, hxA, y, hyB, hxy⟩ ⟨z, hzB, w, hwC, hzw⟩
      have hyz_ne : y ≠ z := fun h => hno3 x hxA y hyB w hwC (Or.inl ⟨hxy, h ▸ hzw⟩)
      have hyz_adj : D.undirAdj y z := by
        rw [hB] at hyB hzB
        simp only [Finset.mem_insert, Finset.mem_singleton] at hyB hzB
        rcases hyB with rfl | rfl <;> rcases hzB with rfl | rfl
        · exact absurd rfl hyz_ne
        · exact huvB
        · exact D.undirAdj_symm huvB
        · exact absurd rfl hyz_ne
      have hno_xz : ¬ D.undirAdj x z := fun h => hno3 x hxA z hzB w hwC (Or.inl ⟨h, hzw⟩)
      have hno_xw : ¬ D.undirAdj x w := fun h => hno3 x hxA z hzB w hwC (Or.inr (Or.inl ⟨h, D.undirAdj_symm hzw⟩))
      have hno_yw : ¬ D.undirAdj y w := fun h => hno3 x hxA y hyB w hwC (Or.inl ⟨hxy, h⟩)
      have hne_xy : x ≠ y := fun h => Finset.disjoint_left.mp hAB hxA (h ▸ hyB)
      have hne_xz : x ≠ z := fun h => Finset.disjoint_left.mp hAB hxA (h ▸ hzB)
      have hne_xw : x ≠ w := fun h => Finset.disjoint_left.mp hAC hxA (h ▸ hwC)
      have hne_yw : y ≠ w := fun h => Finset.disjoint_left.mp hBC hyB (h ▸ hwC)
      have hne_zw : z ≠ w := fun h => Finset.disjoint_left.mp hBC hzB (h ▸ hwC)
      refine ⟨{x, y, z, w}, ?_, ?_, isAcyclic_fourPath hOr hno_xz hno_xw hno_yw, ?_⟩
      · intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · exact hAP hxA
        · exact hBP hyB
        · exact hBP hzB
        · exact hCP hwC
      · rw [Finset.card_insert_of_notMem (by simp [hne_xy, hne_xz, hne_xw]),
          Finset.card_insert_of_notMem (by simp [hyz_ne, hne_yw]), Finset.card_pair hne_zw]
      · refine @SimpleGraph.Connected.mk _ _ (fun u v => ?_) ⟨⟨x, by simp⟩⟩
        have hxy_r : ((digraphUnderlying D).induce {v : V | v ∈ ({x, y, z, w} : Finset V)}).Reachable
            ⟨x, by simp⟩ ⟨y, by simp⟩ := SimpleGraph.Adj.reachable hxy
        have hxz_r : ((digraphUnderlying D).induce {v : V | v ∈ ({x, y, z, w} : Finset V)}).Reachable
            ⟨x, by simp⟩ ⟨z, by simp⟩ := hxy_r.trans (SimpleGraph.Adj.reachable hyz_adj)
        have hxw_r : ((digraphUnderlying D).induce {v : V | v ∈ ({x, y, z, w} : Finset V)}).Reachable
            ⟨x, by simp⟩ ⟨w, by simp⟩ := hxz_r.trans (SimpleGraph.Adj.reachable hzw)
        have hall : ∀ q : {v : V // v ∈ ({x, y, z, w} : Finset V)},
            ((digraphUnderlying D).induce {v : V | v ∈ ({x, y, z, w} : Finset V)}).Reachable ⟨x, by simp⟩ q := by
          rintro ⟨q, hq⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · exact SimpleGraph.Reachable.refl _
          · exact hxy_r
          · exact hxz_r
          · exact hxw_r
        exact (hall u).symm.trans (hall v)
    have hcross_ex : ∀ (A B : Finset V), A ⊆ P → B ⊆ P → A.Nonempty → B.Nonempty →
        A ∪ B = P → Disjoint A B → ∃ u ∈ A, ∃ v ∈ B, D.undirAdj u v := by
      intro A B hAP hBP ⟨u₀, hu0⟩ ⟨v₀, hv0⟩ hun hdisj
      obtain ⟨p⟩ := hconn.preconnected ⟨u₀, hAP hu0⟩ ⟨v₀, hBP hv0⟩
      have hwalk : ∀ {a b : {v : V // v ∈ P}},
          ((digraphUnderlying D).induce {v : V | v ∈ P}).Walk a b →
          a.1 ∈ A → b.1 ∈ B → ∃ u ∈ A, ∃ v ∈ B, D.undirAdj u v := by
        intro a b q
        induction q with
        | nil => intro ha hb; exact absurd hb (Finset.disjoint_left.mp hdisj ha)
        | @cons x y z hxy _ ih =>
          intro hxA hzB
          by_cases hyA : y.1 ∈ A
          · exact ih hyA hzB
          · have hyB : y.1 ∈ B := (Finset.mem_union.mp (hun.symm ▸ y.2)).resolve_left hyA
            exact ⟨x.1, hxA, y.1, hyB, hxy⟩
      exact hwalk p hu0 hv0
    have hP0_sub : P0 ⊆ P := fun v hv => by
      simp only [P0, P, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl <;> simp
    have hP1_sub : P1 ⊆ P := fun v hv => by
      simp only [P1, P, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl <;> simp
    have hP2_sub : P2 ⊆ P := fun v hv => by
      simp only [P2, P, Finset.mem_insert, Finset.mem_singleton] at hv ⊢
      rcases hv with rfl | rfl <;> simp
    have hP_un : P0 ∪ (P1 ∪ P2) = P := by
      ext v; simp only [P, P0, P1, P2, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc]
    have hD01 : Disjoint P0 P1 := Finset.disjoint_left.mpr fun v h0 h1' => by
      simp only [P0, P1, Finset.mem_insert, Finset.mem_singleton] at h0 h1'
      rcases h0 with rfl | rfl <;> rcases h1' with h | h
      · exact hne6 0 2 (by decide) h
      · exact hne6 0 3 (by decide) h
      · exact hne6 1 2 (by decide) h
      · exact hne6 1 3 (by decide) h
    have hD02 : Disjoint P0 P2 := Finset.disjoint_left.mpr fun v h0 h2' => by
      simp only [P0, P2, Finset.mem_insert, Finset.mem_singleton] at h0 h2'
      rcases h0 with rfl | rfl <;> rcases h2' with h | h
      · exact hne6 0 4 (by decide) h
      · exact hne6 0 5 (by decide) h
      · exact hne6 1 4 (by decide) h
      · exact hne6 1 5 (by decide) h
    have hD12 : Disjoint P1 P2 := Finset.disjoint_left.mpr fun v h1' h2' => by
      simp only [P1, P2, Finset.mem_insert, Finset.mem_singleton] at h1' h2'
      rcases h1' with rfl | rfl <;> rcases h2' with h | h
      · exact hne6 2 4 (by decide) h
      · exact hne6 2 5 (by decide) h
      · exact hne6 3 4 (by decide) h
      · exact hne6 3 5 (by decide) h
    have he0 : ∃ x ∈ P0, ∃ y ∈ P1 ∪ P2, D.undirAdj x y :=
      hcross_ex P0 (P1 ∪ P2) hP0_sub (Finset.union_subset hP1_sub hP2_sub)
        ⟨a₁, by simp [P0]⟩ ⟨a₂, by simp [P1]⟩ hP_un
        (Finset.disjoint_union_right.mpr ⟨hD01, hD02⟩)
    have he1 : ∃ x ∈ P1, ∃ y ∈ P0 ∪ P2, D.undirAdj x y :=
      hcross_ex P1 (P0 ∪ P2) hP1_sub (Finset.union_subset hP0_sub hP2_sub)
        ⟨a₂, by simp [P1]⟩ ⟨a₁, by simp [P0]⟩
        (by rw [← hP_un, Finset.union_left_comm])
        (Finset.disjoint_union_right.mpr ⟨hD01.symm, hD12⟩)
    have he2 : ∃ x ∈ P2, ∃ y ∈ P0 ∪ P1, D.undirAdj x y :=
      hcross_ex P2 (P0 ∪ P1) hP2_sub (Finset.union_subset hP0_sub hP1_sub)
        ⟨a₃, by simp [P2]⟩ ⟨a₁, by simp [P0]⟩
        (by rw [← hP_un, Finset.union_comm P2, Finset.union_assoc])
        (Finset.disjoint_union_right.mpr ⟨hD02.symm, hD12.symm⟩)
    have hE01_or_02 : (∃ x ∈ P0, ∃ y ∈ P1, D.undirAdj x y) ∨ (∃ x ∈ P0, ∃ y ∈ P2, D.undirAdj x y) := by
      obtain ⟨x, hx, y, hy, hxy⟩ := he0
      rcases Finset.mem_union.mp hy with h | h
      · exact Or.inl ⟨x, hx, y, h, hxy⟩
      · exact Or.inr ⟨x, hx, y, h, hxy⟩
    have hE10_or_12 : (∃ x ∈ P0, ∃ y ∈ P1, D.undirAdj x y) ∨ (∃ x ∈ P1, ∃ y ∈ P2, D.undirAdj x y) := by
      obtain ⟨x, hx, y, hy, hxy⟩ := he1
      rcases Finset.mem_union.mp hy with h | h
      · exact Or.inl ⟨y, h, x, hx, D.undirAdj_symm hxy⟩
      · exact Or.inr ⟨x, hx, y, h, hxy⟩
    have hE20_or_21 : (∃ x ∈ P0, ∃ y ∈ P2, D.undirAdj x y) ∨ (∃ x ∈ P1, ∃ y ∈ P2, D.undirAdj x y) := by
      obtain ⟨x, hx, y, hy, hxy⟩ := he2
      rcases Finset.mem_union.mp hy with h | h
      · exact Or.inl ⟨y, h, x, hx, D.undirAdj_symm hxy⟩
      · exact Or.inr ⟨y, h, x, hx, D.undirAdj_symm hxy⟩
    rcases hE01_or_02 with h01 | h02
    · rcases hE20_or_21 with h02' | h12
      · -- `P0` bridges `P1` and `P2`!
        obtain ⟨x0, hx0, y1, hy1, hxy1⟩ := h01
        exact hbuild_path P1 P0 P2 a₁ b₁ rfl (Or.inl h1)
          (fun x hx y hy z hz h => hno_conn3 y hy x hx z hz (by
            rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inr (Or.inr ⟨a, b⟩)
            · exact Or.inr (Or.inl ⟨D.undirAdj_symm b, D.undirAdj_symm a⟩)
            · exact Or.inl ⟨a, b⟩))
          hP1_sub hP0_sub hP2_sub hD01.symm hD12 hD02 (hne6 0 1 (by decide))
          ⟨y1, hy1, x0, hx0, D.undirAdj_symm hxy1⟩ h02'
      · -- `P1` bridges `P0` and `P2`!
        exact hbuild_path P0 P1 P2 a₂ b₂ rfl (Or.inl h2) hno_conn3
          hP0_sub hP1_sub hP2_sub hD01 hD02 hD12 (hne6 2 3 (by decide)) h01 h12
    · rcases hE10_or_12 with h01 | h12
      · -- `P0` bridges `P1` and `P2`!
        obtain ⟨x0, hx0, y1, hy1, hxy1⟩ := h01
        exact hbuild_path P1 P0 P2 a₁ b₁ rfl (Or.inl h1)
          (fun x hx y hy z hz h => hno_conn3 y hy x hx z hz (by
            rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inr (Or.inr ⟨a, b⟩)
            · exact Or.inr (Or.inl ⟨D.undirAdj_symm b, D.undirAdj_symm a⟩)
            · exact Or.inl ⟨a, b⟩))
          hP1_sub hP0_sub hP2_sub hD01.symm hD12 hD02 (hne6 0 1 (by decide))
          ⟨y1, hy1, x0, hx0, D.undirAdj_symm hxy1⟩ h02
      · -- `P2` bridges `P0` and `P1`!
        obtain ⟨y1, hy1, z2, hz2, hyz⟩ := h12
        exact hbuild_path P0 P2 P1 a₃ b₃ rfl (Or.inl h3)
          (fun x hx y hy z hz h => hno_conn3 x hx z hz y hy (by
            rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
            · exact Or.inr (Or.inl ⟨a, b⟩)
            · exact Or.inl ⟨a, b⟩
            · exact Or.inr (Or.inr ⟨D.undirAdj_symm b, D.undirAdj_symm a⟩)))
          hP0_sub hP2_sub hP1_sub hD02 hD01 hD12.symm (hne6 4 5 (by decide))
          h02 ⟨z2, hz2, y1, hy1, D.undirAdj_symm hyz⟩

/-- **BFS Max-Distance Leaf Lemma:** Every connected finite simple graph on `S` with `|S| ≥ 2` has a
non-cut vertex `r ∈ S` whose deletion leaves `S.erase r` connected. -/
private lemma exists_noncut_vertex_of_connected {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (S : Finset V) (hcard : 2 ≤ S.card)
    (hconn : (G.induce {v : V | v ∈ S}).Connected) :
    ∃ r ∈ S, (G.induce {v : V | v ∈ S.erase r}).Connected := by
  let GS := G.induce {v : V | v ∈ S}
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v₀, hv₀⟩ := hSne
  let root : {v : V // v ∈ S} := ⟨v₀, hv₀⟩
  have hex_len : ∀ u : {v : V // v ∈ S}, ∃ n : ℕ, ∃ p : GS.Walk root u, p.length = n := fun u =>
    let ⟨p⟩ := hconn.preconnected root u; ⟨p.length, p, rfl⟩
  let dist : V → ℕ := fun v => if h : v ∈ S then Nat.find (hex_len ⟨v, h⟩) else 0
  have hdist_le : ∀ (u : {v : V // v ∈ S}) (p : GS.Walk root u), dist u.1 ≤ p.length := fun u p => by
    dsimp only [dist]; rw [dite_eq_left u.2]
    exact Nat.find_min' (hex_len u) ⟨p, rfl⟩
  have hdist_root : dist v₀ = 0 :=
    Nat.eq_zero_of_le_zero (hdist_le root SimpleGraph.Walk.nil)
  obtain ⟨r, hrS, hr_max⟩ := Finset.exists_max_image S dist ⟨v₀, hv₀⟩
  have hr_ne_root : r ≠ v₀ := by
    intro hrv
    obtain ⟨u, huS, hur⟩ := Finset.exists_mem_ne (by omega : 1 < S.card) v₀
    have hdu_pos : 1 ≤ dist u := by
      dsimp only [dist]; rw [dite_eq_left huS]
      obtain ⟨p, hp⟩ := Nat.find_spec (hex_len ⟨u, huS⟩)
      by_contra hlt
      have hp0 : p.length = 0 := by omega
      exact hur (congrArg Subtype.val (SimpleGraph.Walk.eq_of_length_eq_zero hp0)).symm
    have := hr_max u huS
    rw [hrv, hdist_root] at this
    omega
  refine ⟨r, hrS, ?_⟩
  let G' := G.induce {v : V | v ∈ S.erase r}
  have hv₀' : v₀ ∈ S.erase r := Finset.mem_erase.mpr ⟨hr_ne_root.symm, hv₀⟩
  have hreach_root : ∀ u : {v : V // v ∈ S.erase r}, G'.Reachable ⟨v₀, hv₀'⟩ u := by
    intro u
    have huS : u.1 ∈ S := Finset.mem_of_mem_erase u.2
    have hur : u.1 ≠ r := Finset.ne_of_mem_erase u.2
    obtain ⟨p, hp_len⟩ := Nat.find_spec (hex_len ⟨u.1, huS⟩)
    have hnot_r : (⟨r, hrS⟩ : {v : V // v ∈ S}) ∉ p.support := by
      intro hr_in
      let q := p.takeUntil ⟨r, hrS⟩ hr_in
      let tail := p.dropUntil ⟨r, hrS⟩ hr_in
      have hlen_sum : q.length + tail.length = p.length := by
        rw [← SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_spec]
      have htail_pos : 1 ≤ tail.length := by
        by_contra h0
        have hEq := SimpleGraph.Walk.eq_of_length_eq_zero (by omega : tail.length = 0)
        exact hur (congrArg Subtype.val hEq).symm
      have hqr : dist r ≤ q.length := hdist_le ⟨r, hrS⟩ q
      have hdu : dist u.1 = p.length := by
        dsimp only [dist]; rw [dite_eq_left huS]; exact hp_len.symm
      have hle := hr_max u.1 huS
      omega
    -- Lift the walk `p` (avoiding `r`) from `GS` into `G'`.
    have hlift : ∀ {x y : {v : V // v ∈ S}} (w : GS.Walk x y),
        (⟨r, hrS⟩ : {v : V // v ∈ S}) ∉ w.support →
        ∀ (hx : x.1 ∈ S.erase r) (hy : y.1 ∈ S.erase r), G'.Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
      intro x y w
      induction w with
      | nil => intro _ hx hy; exact SimpleGraph.Reachable.refl _
      | @cons a b c hab rest ih =>
        intro hnot ha hc
        have hbne : b.1 ≠ r := fun h => hnot (List.mem_cons_of_mem _
          (by have hbr : b = ⟨r, hrS⟩ := Subtype.ext h; rw [← hbr]; exact SimpleGraph.Walk.start_mem_support rest))
        have hb : b.1 ∈ S.erase r := Finset.mem_erase.mpr ⟨hbne, b.2⟩
        have hstep : G'.Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ := hab
        exact (SimpleGraph.Adj.reachable hstep).trans
          (ih (fun h => hnot (List.mem_cons_of_mem _ h)) hb hc)
    exact hlift p hnot_r hv₀' u.2
  exact @SimpleGraph.Connected.mk _ _ (fun x y => (hreach_root x).symm.trans (hreach_root y)) ⟨⟨v₀, hv₀'⟩⟩

/-- **Paper 1 Theorem 5.1(2)(c) / Astra #115 §2.2 — Planar `ν_{C₃} ≤ 3 ⇒ vecChiF ≤ 119 / 48`:**
For any finite oriented digraph `D` admitting a `PlanarTriangleSystem` with `ν_{C₃} ≤ 3`, satisfying
`LiMoharHypothesis D`, the planar common-reverse-path acyclicity property (`hB_acyc`), and the planar
connected-triple neighborhood treewidth-2 property (`hK4mf_nbr`), `D` admits a random induced DAG
with marginal `48 / 119` and `HasFracAcyclicCover D (119 / 48)` (strictly beating `5 / 2`). -/
theorem planar_nuC3_le_three_vecChiF_le_119_48 {V T A : Type*} [Fintype V] [Nonempty V] [DecidableEq V]
    [Fintype T] [Fintype A] [DecidableEq T] [DecidableEq A]
    {D : Digraph V} (hOr : D.IsOriented) (hLM : LiMoharHypothesis D)
    (hB_acyc : ∀ u v : V, D.adj u v →
      D.IsAcyclic (Finset.univ.filter fun z : V => D.adj v z ∧ D.adj z u))
    (hK4mf_nbr : ∀ H : Finset V, H.card = 3 →
      ((digraphUnderlying D).induce {v : V | v ∈ H}).Connected →
      IsPartialKTree ((digraphUnderlying D).induce {v : V | v ∉ H ∧ ∃ h ∈ H, D.undirAdj v h}) 2)
    (sys : PlanarTriangleSystem T A) (src dst : A → V)
    (harc : ∀ e : A, D.adj (src e) (dst e))
    (hnonempty : ∀ t : T, ∃ e : A, sys.mem t e)
    (hrep : ∀ u v w : V, D.adj u v → D.adj v w → D.adj w u →
      ∃ t : T, ∀ e : A, sys.mem t e →
        src e ∈ ({u, v, w} : Finset V) ∧ dst e ∈ ({u, v, w} : Finset V))
    (hnu : nuInt sys.incidenceMatrix (fun _ => 1) (fun _ => 1) ≤ 3) :
    HasRandomDAG D (48 / 119) ∧ D.HasFracAcyclicCover (119 / 48) := by
  -- Extract a triangle-hitting arc set `Ecov` of cardinality `≤ 3` via `PlanarTriangleSystem.weighted_minimax`.
  have hmin := sys.weighted_minimax (fun _ => 1) (fun _ => 1) (fun t _ => hnonempty t)
  obtain ⟨x, y, hx_cov, hy_pak, hxy_eq⟩ := hmin.1
  have hy_le_nu : ∑ t : T, 1 * y t ≤ nuInt sys.incidenceMatrix (fun _ => 1) (fun _ => 1) := by
    have hbdd : BddAbove {v : ℕ | ∃ y' : T → ℕ,
        IsIntPacking sys.incidenceMatrix (fun _ => 1) y' ∧ ∑ t : T, 1 * y' t = v} := by
      refine ⟨∑ e : A, 1 * x e, ?_⟩
      rintro _ ⟨y', hy', rfl⟩
      have hweak := weak_packing_covering_le (isFracCover_of_isIntCover hx_cov)
        (isFracPacking_of_isIntPacking hy')
      have hR : ((∑ t : T, 1 * y' t : ℕ) : ℝ) ≤ ((∑ e : A, 1 * x e : ℕ) : ℝ) := by simpa using hweak
      exact_mod_cast hR
    exact le_csSup hbdd ⟨y, hy_pak, rfl⟩
  have hx_sum_le : ∑ e : A, x e ≤ 3 := by
    have h1 : ∑ e : A, 1 * x e = ∑ e : A, x e := by simp
    rw [h1] at hxy_eq; omega
  let Ecov : Finset A := Finset.univ.filter (fun e : A => 0 < x e)
  have hEcov_card : Ecov.card ≤ 3 := by
    have h1 : Ecov.card ≤ ∑ e ∈ Ecov, x e := by
      calc Ecov.card = ∑ _e ∈ Ecov, (1 : ℕ) := by simp
        _ ≤ ∑ e ∈ Ecov, x e := Finset.sum_le_sum fun e he => (Finset.mem_filter.mp he).2
    have h2 : ∑ e ∈ Ecov, x e ≤ ∑ e : A, x e := Finset.sum_le_sum_of_subset (Finset.subset_univ Ecov)
    omega
  have hEcov_hit : ∀ u v w : V, D.adj u v → D.adj v w → D.adj w u →
      ∃ e ∈ Ecov, src e ∈ ({u, v, w} : Finset V) ∧ dst e ∈ ({u, v, w} : Finset V) := by
    intro u v w huv hvw hwu
    obtain ⟨t, ht⟩ := hrep u v w huv hvw hwu
    have hcov_t := hx_cov t
    have hex : ∃ e : A, sys.mem t e ∧ 0 < x e := by
      by_contra hno; push Not at hno
      have h0 : ∑ e : A, sys.incidenceMatrix t e * (x e : ℤ) = 0 :=
        Finset.sum_eq_zero fun e _ => by
          by_cases hm : sys.mem t e
          · have hx0 : x e = 0 := Nat.eq_zero_of_not_pos (by have := hno e hm; omega)
            simp [hx0]
          · simp [PlanarTriangleSystem.incidenceMatrix, hm]
      rw [h0] at hcov_t; exact absurd hcov_t (by norm_num)
    obtain ⟨e, hme, hpos⟩ := hex
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, hpos⟩, ht e hme⟩
  -- Helper: any 2-vertex triangle hit immediately yields `12 / 29 ≥ 48 / 119` via `twoVertex_triHit_29_12`!
  have h_of_twoHit : ∀ x₀ y₀ : V,
      (∀ u v w : V, D.adj u v → D.adj v w → D.adj w u →
        u = x₀ ∨ u = y₀ ∨ v = x₀ ∨ v = y₀ ∨ w = x₀ ∨ w = y₀) →
      HasRandomDAG D (48 / 119) ∧ D.HasFracAcyclicCover (119 / 48) := by
    intro x₀ y₀ hhit
    obtain ⟨⟨μ, hnn, hsupp, hsum, hmarg⟩, _⟩ :=
      twoVertex_triHit_29_12 hOr hLM hhit (fun u v _ huv => hB_acyc u v huv)
    have hrand : HasRandomDAG D (48 / 119) :=
      ⟨μ, hnn, hsupp, hsum, fun v hv => le_trans (by norm_num) (hmarg v hv)⟩
    refine ⟨hrand, ?_⟩
    have hf := hasFracAcyclicCover_of_hasRandomDAG (by norm_num : (0 : ℝ) < 48 / 119) hrand
    convert hf using 1; norm_num
  -- If `Ecov.card ≤ 2`, two vertices hit all directed triangles!
  by_cases hle2 : Ecov.card ≤ 2
  · obtain ⟨v₀⟩ := ‹Nonempty V›
    have hex2 : ∃ x₀ y₀ : V, ∀ e ∈ Ecov, src e = x₀ ∨ src e = y₀ := by
      have hcard_img : (Ecov.image src).card ≤ 2 := Finset.card_image_le.trans hle2
      by_cases h0 : (Ecov.image src).card = 0
      · exact ⟨v₀, v₀, fun e he => absurd (Finset.mem_image.mpr ⟨e, he, rfl⟩)
          (by rw [Finset.card_eq_zero.mp h0]; exact Finset.notMem_empty _)⟩
      by_cases h1 : (Ecov.image src).card = 1
      · obtain ⟨x₀, hx0⟩ := Finset.card_eq_one.mp h1
        exact ⟨x₀, x₀, fun e he => by
          have : src e ∈ ({x₀} : Finset V) := hx0 ▸ Finset.mem_image.mpr ⟨e, he, rfl⟩
          exact Or.inl (Finset.mem_singleton.mp this)⟩
      have h2 : (Ecov.image src).card = 2 := by omega
      obtain ⟨x₀, y₀, _, hxy⟩ := Finset.card_eq_two.mp h2
      exact ⟨x₀, y₀, fun e he => by
        have : src e ∈ ({x₀, y₀} : Finset V) := hxy ▸ Finset.mem_image.mpr ⟨e, he, rfl⟩
        exact Finset.mem_insert.mp this |>.imp id Finset.mem_singleton.mp⟩
    obtain ⟨x₀, y₀, hxy⟩ := hex2
    refine h_of_twoHit x₀ y₀ fun u v w huv hvw hwu => ?_
    obtain ⟨e, he, hsrc, _⟩ := hEcov_hit u v w huv hvw hwu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hsrc
    rcases hxy e he with h | h <;> rcases hsrc with h1 | h1 | h1
    · exact Or.inl (h1.symm.trans h)
    · exact Or.inr (Or.inr (Or.inl (h1.symm.trans h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h1.symm.trans h)))))
    · exact Or.inr (Or.inl (h1.symm.trans h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (h1.symm.trans h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (h1.symm.trans h)))))
  have hcard3 : Ecov.card = 3 := by omega
  obtain ⟨e₁, e₂, e₃, h12, h13, h23, hEcov_eq⟩ := Finset.card_eq_three.mp hcard3
  let a₁ := src e₁; let b₁ := dst e₁
  let a₂ := src e₂; let b₂ := dst e₂
  let a₃ := src e₃; let b₃ := dst e₃
  let P : Finset V := {a₁, b₁, a₂, b₂, a₃, b₃}
  -- If `P.card < 6`, then two arcs share a vertex, so 2 vertices hit all directed triangles!
  by_cases hP6 : P.card < 6
  · have hpair_ne : a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ a₃ ≠ b₃ :=
      ⟨fun h => D.loopless b₁ (by simpa [a₁, b₁, h] using harc e₁),
       fun h => D.loopless b₂ (by simpa [a₂, b₂, h] using harc e₂),
       fun h => D.loopless b₃ (by simpa [a₃, b₃, h] using harc e₃)⟩
    have hex_share : (∃ z : V, z ∈ ({a₁, b₁} : Finset V) ∧ z ∈ ({a₂, b₂} : Finset V)) ∨
        (∃ z : V, z ∈ ({a₁, b₁} : Finset V) ∧ z ∈ ({a₃, b₃} : Finset V)) ∨
        (∃ z : V, z ∈ ({a₂, b₂} : Finset V) ∧ z ∈ ({a₃, b₃} : Finset V)) := by
      by_contra hno; push Not at hno
      have hd12 : Disjoint ({a₁, b₁} : Finset V) ({a₂, b₂} : Finset V) :=
        Finset.disjoint_left.mpr hno.1
      have hd13 : Disjoint ({a₁, b₁} : Finset V) ({a₃, b₃} : Finset V) :=
        Finset.disjoint_left.mpr hno.2.1
      have hd23 : Disjoint ({a₂, b₂} : Finset V) ({a₃, b₃} : Finset V) :=
        Finset.disjoint_left.mpr hno.2.2
      have hP_eq : P = ({a₁, b₁} : Finset V) ∪ (({a₂, b₂} : Finset V) ∪ ({a₃, b₃} : Finset V)) := by
        ext v; simp only [P, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
      have hc : P.card = 6 := by
        rw [hP_eq, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
          Finset.card_union_of_disjoint hd23, Finset.card_pair hpair_ne.1,
          Finset.card_pair hpair_ne.2.1, Finset.card_pair hpair_ne.2.2]
      omega
    have hhit_share : ∀ (x₀ y₀ : V),
        (x₀ ∈ ({a₁, b₁} : Finset V) ∨ y₀ ∈ ({a₁, b₁} : Finset V)) →
        (x₀ ∈ ({a₂, b₂} : Finset V) ∨ y₀ ∈ ({a₂, b₂} : Finset V)) →
        (x₀ ∈ ({a₃, b₃} : Finset V) ∨ y₀ ∈ ({a₃, b₃} : Finset V)) →
        HasRandomDAG D (48 / 119) ∧ D.HasFracAcyclicCover (119 / 48) := by
      intro x₀ y₀ hp1 hp2 hp3
      refine h_of_twoHit x₀ y₀ fun u v w huv hvw hwu => ?_
      obtain ⟨e, he, hsrc, hdst⟩ := hEcov_hit u v w huv hvw hwu
      rw [hEcov_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
      have hmem : x₀ ∈ ({u, v, w} : Finset V) ∨ y₀ ∈ ({u, v, w} : Finset V) := by
        rcases he with rfl | rfl | rfl
        · rcases hp1 with h | h <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h <;>
            rcases h with rfl | rfl <;> [exact Or.inl hsrc; exact Or.inl hdst; exact Or.inr hsrc; exact Or.inr hdst]
        · rcases hp2 with h | h <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h <;>
            rcases h with rfl | rfl <;> [exact Or.inl hsrc; exact Or.inl hdst; exact Or.inr hsrc; exact Or.inr hdst]
        · rcases hp3 with h | h <;> simp only [Finset.mem_insert, Finset.mem_singleton] at h <;>
            rcases h with rfl | rfl <;> [exact Or.inl hsrc; exact Or.inl hdst; exact Or.inr hsrc; exact Or.inr hdst]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with (h | h | h) | (h | h | h) <;> simp [h]
    rcases hex_share with ⟨z, hz1, hz2⟩ | ⟨z, hz1, hz3⟩ | ⟨z, hz2, hz3⟩
    · exact hhit_share z a₃ (Or.inl hz1) (Or.inl hz2) (Or.inr (by simp))
    · exact hhit_share z a₂ (Or.inl hz1) (Or.inr (by simp)) (Or.inl hz3)
    · exact hhit_share z a₁ (Or.inr (by simp)) (Or.inl hz2) (Or.inl hz3)
  have hP_card : P.card = 6 := by
    have hle6 : P.card ≤ 6 := by
      calc P.card ≤ ({b₁, a₂, b₂, a₃, b₃} : Finset V).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({a₂, b₂, a₃, b₃} : Finset V).card + 1 + 1 := Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ ≤ ({b₂, a₃, b₃} : Finset V).card + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1
        _ ≤ ({a₃, b₃} : Finset V).card + 1 + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) 1) 1) 1
        _ ≤ 2 + 1 + 1 + 1 + 1 := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right Finset.card_le_two 1) 1) 1) 1
    omega
  -- Now all 6 endpoints of `e₁, e₂, e₃` are pairwise distinct!
  let P₁ : Finset V := {a₁, b₁}
  let P₂ : Finset V := {a₂, b₂}
  let P₃ : Finset V := {a₃, b₃}
  have hdisj_pairs : Disjoint P₁ P₂ ∧ Disjoint P₁ P₃ ∧ Disjoint P₂ P₃ ∧
      a₁ ≠ b₁ ∧ a₂ ≠ b₂ ∧ a₃ ≠ b₃ := by
    have hne1 : a₁ ≠ b₁ := fun h => D.loopless b₁ (by simpa [a₁, b₁, h] using harc e₁)
    have hne2 : a₂ ≠ b₂ := fun h => D.loopless b₂ (by simpa [a₂, b₂, h] using harc e₂)
    have hne3 : a₃ ≠ b₃ := fun h => D.loopless b₃ (by simpa [a₃, b₃, h] using harc e₃)
    have hP_un : P = P₁ ∪ (P₂ ∪ P₃) := by
      ext v; simp only [P, P₁, P₂, P₃, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
    have h12 : Disjoint P₁ P₂ := by
      by_contra hnot; rw [Finset.not_disjoint_iff] at hnot
      obtain ⟨z, hz1, hz2⟩ := hnot
      have hcard_u : (P₁ ∪ P₂).card ≤ 3 := by
        have := Finset.card_union_add_card_inter P₁ P₂
        have hpos : 1 ≤ (P₁ ∩ P₂).card := Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hz1, hz2⟩⟩
        rw [Finset.card_pair hne1, Finset.card_pair hne2] at this; omega
      have hP_le : P.card ≤ 5 := by
        have hP' : P = (P₁ ∪ P₂) ∪ P₃ := by rw [hP_un, Finset.union_assoc]
        calc P.card = ((P₁ ∪ P₂) ∪ P₃).card := by rw [hP']
          _ ≤ (P₁ ∪ P₂).card + P₃.card := Finset.card_union_le _ _
          _ ≤ 3 + 2 := Nat.add_le_add hcard_u Finset.card_le_two
      omega
    have h13 : Disjoint P₁ P₃ := by
      by_contra hnot; rw [Finset.not_disjoint_iff] at hnot
      obtain ⟨z, hz1, hz3⟩ := hnot
      have hcard_u : (P₁ ∪ P₃).card ≤ 3 := by
        have := Finset.card_union_add_card_inter P₁ P₃
        have hpos : 1 ≤ (P₁ ∩ P₃).card := Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hz1, hz3⟩⟩
        rw [Finset.card_pair hne1, Finset.card_pair hne3] at this; omega
      have hP_le : P.card ≤ 5 := by
        have hP' : P = (P₁ ∪ P₃) ∪ P₂ := by
          rw [hP_un, Finset.union_comm P₂ P₃, ← Finset.union_assoc]
        calc P.card = ((P₁ ∪ P₃) ∪ P₂).card := by rw [hP']
          _ ≤ (P₁ ∪ P₃).card + P₂.card := Finset.card_union_le _ _
          _ ≤ 3 + 2 := Nat.add_le_add hcard_u Finset.card_le_two
      omega
    have h23 : Disjoint P₂ P₃ := by
      by_contra hnot; rw [Finset.not_disjoint_iff] at hnot
      obtain ⟨z, hz2, hz3⟩ := hnot
      have hcard_u : (P₂ ∪ P₃).card ≤ 3 := by
        have := Finset.card_union_add_card_inter P₂ P₃
        have hpos : 1 ≤ (P₂ ∩ P₃).card := Finset.card_pos.mpr ⟨z, Finset.mem_inter.mpr ⟨hz2, hz3⟩⟩
        rw [Finset.card_pair hne2, Finset.card_pair hne3] at this; omega
      have hP_le : P.card ≤ 5 := by
        calc P.card = (P₁ ∪ (P₂ ∪ P₃)).card := by rw [hP_un]
          _ ≤ P₁.card + (P₂ ∪ P₃).card := Finset.card_union_le _ _
          _ ≤ 2 + 3 := Nat.add_le_add Finset.card_le_two hcard_u
      omega
    exact ⟨h12, h13, h23, hne1, hne2, hne3⟩
  have hrand : HasRandomDAG D (48 / 119) := by
    rw [hasRandomDAG_iff_weighted_stability D (by norm_num : (0 : ℝ) < 48 / 119)]
    intro w hw hsum
    let Acyc : Finset (Finset V) := Finset.univ.filter D.IsAcyclic
    have hAcyc_ne : Acyc.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, D.isAcyclic_empty⟩⟩
    let a : ℝ := Acyc.sup' hAcyc_ne (fun X => ∑ v ∈ X, w v)
    obtain ⟨Aopt, hAopt_mem, hAopt_eq⟩ := Finset.exists_mem_eq_sup' hAcyc_ne (fun X => ∑ v ∈ X, w v)
    have hle_a : ∀ X : Finset V, D.IsAcyclic X → ∑ v ∈ X, w v ≤ a := fun X hX =>
      Finset.le_sup' (fun S => ∑ v ∈ S, w v) (Finset.mem_filter.mpr ⟨Finset.mem_univ X, hX⟩)
    suffices ha_ge : (48 / 119 : ℝ) ≤ a by
      exact ⟨Aopt, (Finset.mem_filter.mp hAopt_mem).2, by linarith⟩
    -- Helper: if `U ⊆ univ` misses at least one vertex from each of 2 pairs, `HasOneVertexTriHitOn D U`.
    have h1hit_of_miss2 : ∀ (U : Finset V),
        ((∃ x ∈ P₁, x ∉ U) ∧ (∃ y ∈ P₂, y ∉ U)) ∨
        ((∃ x ∈ P₁, x ∉ U) ∧ (∃ y ∈ P₃, y ∉ U)) ∨
        ((∃ x ∈ P₂, x ∉ U) ∧ (∃ y ∈ P₃, y ∉ U)) →
        HasOneVertexTriHitOn D U := by
      intro U hmiss
      have hmiss_e : ∀ (e : A) (x : V), x ∈ ({src e, dst e} : Finset V) → x ∉ U →
          ∀ u ∈ U, ∀ v ∈ U, ∀ z ∈ U,
            ¬ (src e ∈ ({u, v, z} : Finset V) ∧ dst e ∈ ({u, v, z} : Finset V)) := by
        intro e x hx hxU u hu v hv z hz ⟨hs, hd⟩
        have hx3 : x ∈ ({u, v, z} : Finset V) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx3
        rcases hx3 with rfl | rfl | rfl <;> exact hxU ‹_›
      rcases hmiss with ⟨⟨x, hx1, hxU⟩, ⟨y, hy2, hyU⟩⟩ |
        ⟨⟨x, hx1, hxU⟩, ⟨y, hy3, hyU⟩⟩ | ⟨⟨x, hx2, hxU⟩, ⟨y, hy3, hyU⟩⟩
      · refine ⟨{a₃}, by simp, fun u hu v hv z hz huv hvz hzu => ?_⟩
        obtain ⟨e, he, hs, hd⟩ := hEcov_hit u v z huv hvz hzu
        rw [hEcov_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with he | he | he
        · rw [he] at hs hd; exact absurd ⟨hs, hd⟩ (hmiss_e e₁ x hx1 hxU u hu v hv z hz)
        · rw [he] at hs hd; exact absurd ⟨hs, hd⟩ (hmiss_e e₂ y hy2 hyU u hu v hv z hz)
        · rw [he] at hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
          rcases hs with h | h | h <;> simp [a₃, h]
      · refine ⟨{a₂}, by simp, fun u hu v hv z hz huv hvz hzu => ?_⟩
        obtain ⟨e, he, hs, hd⟩ := hEcov_hit u v z huv hvz hzu
        rw [hEcov_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with he | he | he
        · rw [he] at hs hd; exact absurd ⟨hs, hd⟩ (hmiss_e e₁ x hx1 hxU u hu v hv z hz)
        · rw [he] at hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
          rcases hs with h | h | h <;> simp [a₂, h]
        · rw [he] at hs hd; exact absurd ⟨hs, hd⟩ (hmiss_e e₃ y hy3 hyU u hu v hv z hz)
      · refine ⟨{a₁}, by simp, fun u hu v hv z hz huv hvz hzu => ?_⟩
        obtain ⟨e, he, hs, hd⟩ := hEcov_hit u v z huv hvz hzu
        rw [hEcov_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with he | he | he
        · rw [he] at hs
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs ⊢
          rcases hs with h | h | h <;> simp [a₁, h]
        · rw [he] at hs hd; exact absurd ⟨hs, hd⟩ (hmiss_e e₂ x hx2 hxU u hu v hv z hz)
        · rw [he] at hs hd; exact absurd ⟨hs, hd⟩ (hmiss_e e₃ y hy3 hyU u hu v hv z hz)
    -- Cross-pair lower bound: for any `u, v` from two distinct pairs, `w u + w v ≥ 1 - 2 * a`.
    have hcross_lb : ∀ u v : V,
        ((u ∈ P₁ ∧ v ∈ P₂) ∨ (u ∈ P₁ ∧ v ∈ P₃) ∨ (u ∈ P₂ ∧ v ∈ P₃)) →
        1 - 2 * a ≤ w u + w v := by
      intro u v huv
      have hne : u ≠ v := by
        rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact fun h => Finset.disjoint_left.mp hdisj_pairs.1 h1 (h ▸ h2)
        · exact fun h => Finset.disjoint_left.mp hdisj_pairs.2.1 h1 (h ▸ h2)
        · exact fun h => Finset.disjoint_left.mp hdisj_pairs.2.2.1 h1 (h ▸ h2)
      let U : Finset V := Finset.univ \ {u, v}
      have hhit : HasOneVertexTriHitOn D U := by
        apply h1hit_of_miss2 U
        rcases huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨⟨u, h1, by simp [U]⟩, ⟨v, h2, by simp [U]⟩⟩
        · exact Or.inr (Or.inl ⟨⟨u, h1, by simp [U]⟩, ⟨v, h2, by simp [U]⟩⟩)
        · exact Or.inr (Or.inr ⟨⟨u, h1, by simp [U]⟩, ⟨v, h2, by simp [U]⟩⟩)
      obtain ⟨S, _, hS, hwS⟩ := acyclic_weight_half_of_liMohar hLM hhit w hw
      have hU_sum : ∑ z ∈ U, w z = 1 - (w u + w v) := by
        have htot := Finset.sum_sdiff (Finset.subset_univ ({u, v} : Finset V)) (f := w)
        rw [Finset.sum_pair hne] at htot; dsimp only [U]; linarith
      have hSa := hle_a S hS
      linarith
    -- Every vertex of `P` has weight `≥ 1 - 7 / 3 * a`!
    have hmin_pt : ∀ v ∈ P, 1 - 7 / 3 * a ≤ w v := by
      let m₁ := if w a₁ ≤ w b₁ then a₁ else b₁
      let m₂ := if w a₂ ≤ w b₂ then a₂ else b₂
      let m₃ := if w a₃ ≤ w b₃ then a₃ else b₃
      have hm1_mem : m₁ ∈ P₁ := by dsimp only [m₁, P₁]; split_ifs <;> simp
      have hm2_mem : m₂ ∈ P₂ := by dsimp only [m₂, P₂]; split_ifs <;> simp
      have hm3_mem : m₃ ∈ P₃ := by dsimp only [m₃, P₃]; split_ifs <;> simp
      have hm1_le : ∀ x ∈ P₁, w m₁ ≤ w x := fun x hx => by
        simp only [P₁, Finset.mem_insert, Finset.mem_singleton] at hx
        dsimp only [m₁]; split_ifs with h <;> rcases hx with rfl | rfl <;> linarith
      have hm2_le : ∀ x ∈ P₂, w m₂ ≤ w x := fun x hx => by
        simp only [P₂, Finset.mem_insert, Finset.mem_singleton] at hx
        dsimp only [m₂]; split_ifs with h <;> rcases hx with rfl | rfl <;> linarith
      have hm3_le : ∀ x ∈ P₃, w m₃ ≤ w x := fun x hx => by
        simp only [P₃, Finset.mem_insert, Finset.mem_singleton] at hx
        dsimp only [m₃]; split_ifs with h <;> rcases hx with rfl | rfl <;> linarith
      have htri_bound : ∀ (p₁ q₁ p₂ q₂ : V) (t : ℝ),
          ({p₁, q₁, p₂, q₂} : Finset V).card = 4 →
          t ≤ w p₁ → t ≤ w q₁ → t ≤ w p₂ → t ≤ w q₂ → 3 * t ≤ a := by
        intro p₁ q₁ p₂ q₂ t hc4 h1' h2' h3' h4'
        have hdisj4 : p₁ ≠ q₁ ∧ p₁ ≠ p₂ ∧ p₁ ≠ q₂ ∧ q₁ ≠ p₂ ∧ q₁ ≠ q₂ ∧ p₂ ≠ q₂ := by
          have hsub_ne : ∀ x y : V, x ∈ ({p₁, q₁, p₂, q₂} : Finset V) → y ∈ ({p₁, q₁, p₂, q₂} : Finset V) →
              ({p₁, q₁, p₂, q₂} : Finset V).card = 4 → True := fun _ _ _ _ _ => trivial
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
          · have : ({p₁, p₁, p₂, q₂} : Finset V).card ≤ 3 := by
              have : ({p₁, p₁, p₂, q₂} : Finset V) = {p₁, p₂, q₂} := by ext z; simp
              rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
            omega
          · have : ({p₁, q₁, p₁, q₂} : Finset V).card ≤ 3 := by
              have : ({p₁, q₁, p₁, q₂} : Finset V) = {p₁, q₁, q₂} := by
                ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
              rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
            omega
          · have : ({p₁, q₁, p₂, p₁} : Finset V).card ≤ 3 := by
              have : ({p₁, q₁, p₂, p₁} : Finset V) = {p₁, q₁, p₂} := by
                ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
              rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
            omega
          · have : ({p₁, q₁, q₁, q₂} : Finset V).card ≤ 3 := by
              have : ({p₁, q₁, q₁, q₂} : Finset V) = {p₁, q₁, q₂} := by
                ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
              rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
            omega
          · have : ({p₁, q₁, p₂, q₁} : Finset V).card ≤ 3 := by
              have : ({p₁, q₁, p₂, q₁} : Finset V) = {p₁, q₁, p₂} := by
                ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
              rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
            omega
          · have : ({p₁, q₁, p₂, p₂} : Finset V).card ≤ 3 := by
              have : ({p₁, q₁, p₂, p₂} : Finset V) = {p₁, q₁, p₂} := by
                ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
                exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
              rw [this]; exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
            omega
        rcases four_vertices_has_acyclic_triple hOr p₁ q₁ p₂ q₂ with hT | hT | hT
        · have hsumT : ∑ z ∈ ({p₁, q₁, p₂} : Finset V), w z = w p₁ + w q₁ + w p₂ := by
            rw [Finset.sum_insert (by simp [hdisj4.1, hdisj4.2.1]), Finset.sum_pair hdisj4.2.2.2.1]; ring
          linarith [hle_a _ hT]
        · have hsumT : ∑ z ∈ ({p₁, q₁, q₂} : Finset V), w z = w p₁ + w q₁ + w q₂ := by
            rw [Finset.sum_insert (by simp [hdisj4.1, hdisj4.2.2.1]), Finset.sum_pair hdisj4.2.2.2.2.1]; ring
          linarith [hle_a _ hT]
        · have hsumT : ∑ z ∈ ({q₁, p₂, q₂} : Finset V), w z = w q₁ + w p₂ + w q₂ := by
            rw [Finset.sum_insert (by simp [hdisj4.2.2.2.1, hdisj4.2.2.2.2.1]), Finset.sum_pair hdisj4.2.2.2.2.2]; ring
          linarith [hle_a _ hT]
      have hc12 : ({a₁, b₁, a₂, b₂} : Finset V).card = 4 := by
        have : ({a₁, b₁, a₂, b₂} : Finset V) = P₁ ∪ P₂ := by
          ext z; simp only [P₁, P₂, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
        rw [this, Finset.card_union_of_disjoint hdisj_pairs.1, Finset.card_pair hdisj_pairs.2.2.2.1,
          Finset.card_pair hdisj_pairs.2.2.2.2.1]
      have hc13 : ({a₁, b₁, a₃, b₃} : Finset V).card = 4 := by
        have : ({a₁, b₁, a₃, b₃} : Finset V) = P₁ ∪ P₃ := by
          ext z; simp only [P₁, P₃, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
        rw [this, Finset.card_union_of_disjoint hdisj_pairs.2.1, Finset.card_pair hdisj_pairs.2.2.2.1,
          Finset.card_pair hdisj_pairs.2.2.2.2.2]
      have hc23 : ({a₂, b₂, a₃, b₃} : Finset V).card = 4 := by
        have : ({a₂, b₂, a₃, b₃} : Finset V) = P₂ ∪ P₃ := by
          ext z; simp only [P₂, P₃, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
        rw [this, Finset.card_union_of_disjoint hdisj_pairs.2.2.1, Finset.card_pair hdisj_pairs.2.2.2.2.1,
          Finset.card_pair hdisj_pairs.2.2.2.2.2]
      have h12_lb := hcross_lb m₁ m₂ (Or.inl ⟨hm1_mem, hm2_mem⟩)
      have h13_lb := hcross_lb m₁ m₃ (Or.inr (Or.inl ⟨hm1_mem, hm3_mem⟩))
      have h23_lb := hcross_lb m₂ m₃ (Or.inr (Or.inr ⟨hm2_mem, hm3_mem⟩))
      have hmin_ge : 1 - 7 / 3 * a ≤ min (w m₁) (min (w m₂) (w m₃)) := by
        have h_of_ord : ∀ (x y z : ℝ), (∀ (t : ℝ), t ≤ y → t ≤ z → 3 * t ≤ a) →
            1 - 2 * a ≤ x + y → 1 - 2 * a ≤ x + z → x ≤ y → x ≤ z → 1 - 7 / 3 * a ≤ x := by
          intro x y z h3 hxy hxz _ _
          rcases le_total y z with hyz | hzy
          · have := h3 y le_rfl hyz; linarith
          · have := h3 z hzy le_rfl; linarith
        rcases le_total (w m₁) (w m₂) with h12' | h21'
        · rcases le_total (w m₁) (w m₃) with h13' | h31'
          · rw [min_eq_left (le_min h12' h13')]
            exact h_of_ord (w m₁) (w m₂) (w m₃) (fun t ht2 ht3 =>
              htri_bound a₂ b₂ a₃ b₃ t hc23 (ht2.trans (hm2_le a₂ (by simp [P₂])))
                (ht2.trans (hm2_le b₂ (by simp [P₂]))) (ht3.trans (hm3_le a₃ (by simp [P₃])))
                (ht3.trans (hm3_le b₃ (by simp [P₃])))) h12_lb h13_lb h12' h13'
          · rw [min_eq_right (h31'.trans h12'), min_eq_right h31']
            exact h_of_ord (w m₃) (w m₁) (w m₂) (fun t ht1 ht2 =>
              htri_bound a₁ b₁ a₂ b₂ t hc12 (ht1.trans (hm1_le a₁ (by simp [P₁])))
                (ht1.trans (hm1_le b₁ (by simp [P₁]))) (ht2.trans (hm2_le a₂ (by simp [P₂])))
                (ht2.trans (hm2_le b₂ (by simp [P₂])))) (by linarith) (by linarith) h31' (h31'.trans h12')
        · rcases le_total (w m₂) (w m₃) with h23' | h32'
          · rw [min_eq_right (min_le_of_left_le h21'), min_eq_left h23']
            exact h_of_ord (w m₂) (w m₁) (w m₃) (fun t ht1 ht3 =>
              htri_bound a₁ b₁ a₃ b₃ t hc13 (ht1.trans (hm1_le a₁ (by simp [P₁])))
                (ht1.trans (hm1_le b₁ (by simp [P₁]))) (ht3.trans (hm3_le a₃ (by simp [P₃])))
                (ht3.trans (hm3_le b₃ (by simp [P₃])))) (by linarith) h23_lb h21' h23'
          · rw [min_eq_right (min_le_of_right_le (h32'.trans h21')), min_eq_right h32']
            exact h_of_ord (w m₃) (w m₁) (w m₂) (fun t ht1 ht2 =>
              htri_bound a₁ b₁ a₂ b₂ t hc12 (ht1.trans (hm1_le a₁ (by simp [P₁])))
                (ht1.trans (hm1_le b₁ (by simp [P₁]))) (ht2.trans (hm2_le a₂ (by simp [P₂])))
                (ht2.trans (hm2_le b₂ (by simp [P₂])))) (by linarith) (by linarith) (h32'.trans h21') h32'
      intro v hvP
      have hv_un : v ∈ P₁ ∨ v ∈ P₂ ∨ v ∈ P₃ := by
        simp only [P, P₁, P₂, P₃, Finset.mem_insert, Finset.mem_singleton, or_assoc] at hvP ⊢
        exact hvP
      rcases hv_un with h1 | h2 | h3
      · exact hmin_ge.trans ((min_le_left _ _).trans (hm1_le v h1))
      · exact hmin_ge.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (hm2_le v h2)))
      · exact hmin_ge.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (hm3_le v h3)))
    -- Every 4-element subset `R ⊆ P` has weight `≥ 2 - 4 * a`!
    have h4set_lb : ∀ R : Finset V, R ⊆ P → R.card = 4 → 2 - 4 * a ≤ ∑ v ∈ R, w v := by
      intro R hRP hR4
      have hP_un : P = P₁ ∪ (P₂ ∪ P₃) := by
        ext v; simp only [P, P₁, P₂, P₃, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
      have hR_part : R = (R ∩ P₁) ∪ ((R ∩ P₂) ∪ (R ∩ P₃)) := by
        ext v; simp only [Finset.mem_union, Finset.mem_inter]
        refine ⟨fun hv => ?_, fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
        have h1 := hP_un ▸ hRP hv
        simp only [Finset.mem_union] at h1
        rcases h1 with h | h | h
        · exact Or.inl ⟨hv, h⟩
        · exact Or.inr (Or.inl ⟨hv, h⟩)
        · exact Or.inr (Or.inr ⟨hv, h⟩)
      have hd12 : Disjoint (R ∩ P₁) (R ∩ P₂) := hdisj_pairs.1.mono Finset.inter_subset_right Finset.inter_subset_right
      have hd13 : Disjoint (R ∩ P₁) (R ∩ P₃) := hdisj_pairs.2.1.mono Finset.inter_subset_right Finset.inter_subset_right
      have hd23 : Disjoint (R ∩ P₂) (R ∩ P₃) := hdisj_pairs.2.2.1.mono Finset.inter_subset_right Finset.inter_subset_right
      have hsum_R : ∑ v ∈ R, w v = (∑ v ∈ R ∩ P₁, w v) + (∑ v ∈ R ∩ P₂, w v) + (∑ v ∈ R ∩ P₃, w v) := by
        conv_lhs => rw [hR_part]
        rw [Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩), Finset.sum_union hd23]; ring
      have hc_sum : (R ∩ P₁).card + (R ∩ P₂).card + (R ∩ P₃).card = 4 := by
        have h := congrArg Finset.card hR_part
        rw [hR4, Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
          Finset.card_union_of_disjoint hd23] at h; omega
      have hc1 : (R ∩ P₁).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
      have hc2 : (R ∩ P₂).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
      have hc3 : (R ∩ P₃).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
      have h2sum : ∀ (S : Finset V) (u v : V), u ≠ v → S ⊆ {u, v} → S.card = 2 →
          ∑ z ∈ S, w z = w u + w v := fun S u v huv hsub hc => by
        have heq : S = {u, v} := Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair huv, hc])
        rw [heq, Finset.sum_pair huv]
      have h1sum : ∀ (S : Finset V), S.card = 1 → ∃ u ∈ S, ∑ z ∈ S, w z = w u := fun S hc => by
        obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hc; exact ⟨u, by simp, by simp⟩
      have h0sum : ∀ (S : Finset V), S.card = 0 → ∑ z ∈ S, w z = 0 := fun S hc => by
        rw [Finset.card_eq_zero.mp hc]; simp
      rw [hsum_R]
      -- Case-split on the 6 possible size triples `(c1, c2, c3)` summing to 4 with `cᵢ ≤ 2`!
      by_cases h1_2 : (R ∩ P₁).card = 2
      · rw [h2sum _ a₁ b₁ hdisj_pairs.2.2.2.1 Finset.inter_subset_right h1_2]
        by_cases h2_2 : (R ∩ P₂).card = 2
        · rw [h2sum _ a₂ b₂ hdisj_pairs.2.2.2.2.1 Finset.inter_subset_right h2_2, h0sum _ (by omega)]
          linarith [hcross_lb a₁ a₂ (Or.inl ⟨by simp [P₁], by simp [P₂]⟩),
                    hcross_lb b₁ b₂ (Or.inl ⟨by simp [P₁], by simp [P₂]⟩)]
        · by_cases h3_2 : (R ∩ P₃).card = 2
          · rw [h0sum _ (by omega), h2sum _ a₃ b₃ hdisj_pairs.2.2.2.2.2 Finset.inter_subset_right h3_2]
            linarith [hcross_lb a₁ a₃ (Or.inr (Or.inl ⟨by simp [P₁], by simp [P₃]⟩)),
                      hcross_lb b₁ b₃ (Or.inr (Or.inl ⟨by simp [P₁], by simp [P₃]⟩))]
          · obtain ⟨u, hu, hsu⟩ := h1sum (R ∩ P₂) (by omega)
            obtain ⟨v, hv, hsv⟩ := h1sum (R ∩ P₃) (by omega)
            rw [hsu, hsv]
            linarith [hcross_lb a₁ u (Or.inl ⟨by simp [P₁], (Finset.mem_inter.mp hu).2⟩),
                      hcross_lb b₁ v (Or.inr (Or.inl ⟨by simp [P₁], (Finset.mem_inter.mp hv).2⟩))]
      · by_cases h2_2 : (R ∩ P₂).card = 2
        · rw [h2sum _ a₂ b₂ hdisj_pairs.2.2.2.2.1 Finset.inter_subset_right h2_2]
          by_cases h3_2 : (R ∩ P₃).card = 2
          · rw [h0sum _ (by omega), h2sum _ a₃ b₃ hdisj_pairs.2.2.2.2.2 Finset.inter_subset_right h3_2]
            linarith [hcross_lb a₂ a₃ (Or.inr (Or.inr ⟨by simp [P₂], by simp [P₃]⟩)),
                      hcross_lb b₂ b₃ (Or.inr (Or.inr ⟨by simp [P₂], by simp [P₃]⟩))]
          · obtain ⟨u, hu, hsu⟩ := h1sum (R ∩ P₁) (by omega)
            obtain ⟨v, hv, hsv⟩ := h1sum (R ∩ P₃) (by omega)
            rw [hsu, hsv]
            linarith [hcross_lb u a₂ (Or.inl ⟨(Finset.mem_inter.mp hu).2, by simp [P₂]⟩),
                      hcross_lb b₂ v (Or.inr (Or.inr ⟨by simp [P₂], (Finset.mem_inter.mp hv).2⟩))]
        · have h3_2 : (R ∩ P₃).card = 2 := by omega
          rw [h2sum _ a₃ b₃ hdisj_pairs.2.2.2.2.2 Finset.inter_subset_right h3_2]
          obtain ⟨u, hu, hsu⟩ := h1sum (R ∩ P₁) (by omega)
          obtain ⟨v, hv, hsv⟩ := h1sum (R ∩ P₂) (by omega)
          rw [hsu, hsv]
          linarith [hcross_lb u a₃ (Or.inr (Or.inl ⟨(Finset.mem_inter.mp hu).2, by simp [P₃]⟩)),
                    hcross_lb v b₃ (Or.inr (Or.inr ⟨(Finset.mem_inter.mp hv).2, by simp [P₃]⟩))]
    -- Branch on whether `P` is undirected-connected!
    by_cases hP_conn : ((digraphUnderlying D).induce {v : V | v ∈ P}).Connected
    · -- **Connected `P` case:** Apply `sixVert_threeCoverArcs_exists_connected_fourDAG`!
      have hnoCross : ∀ x₁ ∈ P₁, ∀ x₂ ∈ P₂, ∀ x₃ ∈ P₃, D.IsAcyclic ({x₁, x₂, x₃} : Finset V) := by
        intro x₁ hx1 x₂ hx2 x₃ hx3
        by_contra hnot
        obtain ⟨L, hlen2, hnd, hmem, hcyc⟩ := exists_simple_dicycle_of_not_isAcyclic hnot
        have hlen3 : 3 ≤ L.length := by
          by_contra hlt
          have h2' : L.length = 2 := by omega
          have h01 := hcyc ⟨0, by omega⟩; have h10 := hcyc ⟨1, by omega⟩
          have hmod01 : (0 + 1) % L.length = 1 := by rw [h2']
          have hmod10 : (1 + 1) % L.length = 0 := by rw [h2']
          have heq01 : L[(0 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[1]'(by omega) := by congr 1
          have heq10 : L[(1 + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[0]'(by omega) := by congr 1
          rw [heq01] at h01; rw [heq10] at h10; exact hOr _ _ h01 h10
        have hL3 : L.length = 3 := by
          have : L.length ≤ ({x₁, x₂, x₃} : Finset V).card := by
            rw [← List.toFinset_card_of_nodup hnd]
            exact Finset.card_le_card fun z hz => hmem z (List.mem_toFinset.mp hz)
          have hle3 : ({x₁, x₂, x₃} : Finset V).card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1)
          omega
        have hadj : ∀ i : ℕ, (hi : i < 3) → D.adj (L[i]'(by omega)) (L[(i + 1) % 3]'(by omega)) := fun i hi => by
          have hc := hcyc ⟨i, by omega⟩
          have hmod : (i + 1) % L.length = (i + 1) % 3 := by rw [hL3]
          have heq : L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) = L[(i + 1) % 3]'(by omega) := by congr 1
          rwa [heq] at hc
        obtain ⟨e, he, hsrc, hdst⟩ := hEcov_hit (L[0]'(by omega)) (L[1]'(by omega)) (L[2]'(by omega))
          (hadj 0 (by omega)) (hadj 1 (by omega)) (hadj 2 (by omega))
        have hsub3 : ({L[0]'(by omega), L[1]'(by omega), L[2]'(by omega)} : Finset V) ⊆ {x₁, x₂, x₃} := by
          intro v hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> exact hmem _ (List.getElem_mem _)
        have hs3 := hsub3 hsrc; have hd3 := hsub3 hdst
        rw [hEcov_eq, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with he | he | he
        · rw [he] at hs3 hd3
          have hs_eq : a₁ = x₁ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs3
            rcases hs3 with h | h | h
            · exact h
            · exact absurd (h ▸ hx2) (Finset.disjoint_left.mp hdisj_pairs.1 (by simp [P₁, a₁]))
            · exact absurd (h ▸ hx3) (Finset.disjoint_left.mp hdisj_pairs.2.1 (by simp [P₁, a₁]))
          have hd_eq : b₁ = x₁ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hd3
            rcases hd3 with h | h | h
            · exact h
            · exact absurd (h ▸ hx2) (Finset.disjoint_left.mp hdisj_pairs.1 (by simp [P₁, b₁]))
            · exact absurd (h ▸ hx3) (Finset.disjoint_left.mp hdisj_pairs.2.1 (by simp [P₁, b₁]))
          exact hdisj_pairs.2.2.2.1 (hs_eq.trans hd_eq.symm)
        · rw [he] at hs3 hd3
          have hs_eq : a₂ = x₂ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs3
            rcases hs3 with h | h | h
            · exact absurd (h ▸ hx1) (Finset.disjoint_right.mp hdisj_pairs.1 (by simp [P₂, a₂]))
            · exact h
            · exact absurd (h ▸ hx3) (Finset.disjoint_left.mp hdisj_pairs.2.2.1 (by simp [P₂, a₂]))
          have hd_eq : b₂ = x₂ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hd3
            rcases hd3 with h | h | h
            · exact absurd (h ▸ hx1) (Finset.disjoint_right.mp hdisj_pairs.1 (by simp [P₂, b₂]))
            · exact h
            · exact absurd (h ▸ hx3) (Finset.disjoint_left.mp hdisj_pairs.2.2.1 (by simp [P₂, b₂]))
          exact hdisj_pairs.2.2.2.2.1 (hs_eq.trans hd_eq.symm)
        · rw [he] at hs3 hd3
          have hs_eq : a₃ = x₃ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hs3
            rcases hs3 with h | h | h
            · exact absurd (h ▸ hx1) (Finset.disjoint_right.mp hdisj_pairs.2.1 (by simp [P₃, a₃]))
            · exact absurd (h ▸ hx2) (Finset.disjoint_right.mp hdisj_pairs.2.2.1 (by simp [P₃, a₃]))
            · exact h
          have hd_eq : b₃ = x₃ := by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hd3
            rcases hd3 with h | h | h
            · exact absurd (h ▸ hx1) (Finset.disjoint_right.mp hdisj_pairs.2.1 (by simp [P₃, b₃]))
            · exact absurd (h ▸ hx2) (Finset.disjoint_right.mp hdisj_pairs.2.2.1 (by simp [P₃, b₃]))
            · exact h
          exact hdisj_pairs.2.2.2.2.2 (hs_eq.trans hd_eq.symm)
      obtain ⟨R, hRP, hR4, hR_acyc, hR_conn⟩ :=
        sixVert_threeCoverArcs_exists_connected_fourDAG hOr a₁ b₁ a₂ b₂ a₃ b₃
          hP_card (harc e₁) (harc e₂) (harc e₃) hP_conn hnoCross
      obtain ⟨r, hrR, hH_conn⟩ :=
        exists_noncut_vertex_of_connected (digraphUnderlying D) R (by omega) hR_conn
      let H : Finset V := R.erase r
      have hH3 : H.card = 3 := by rw [Finset.card_erase_of_mem hrR, hR4]
      let N : Finset V := Finset.univ.filter fun v : V => v ∉ H ∧ ∃ h ∈ H, D.undirAdj v h
      let L : Finset V := Finset.univ.filter fun v : V => v ∉ R ∧ ∀ h ∈ H, ¬ D.undirAdj v h
      have hrN : r ∈ N := by
        have hHne : H.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨h₀, hh0⟩ := hHne
        obtain ⟨p⟩ := hR_conn.preconnected ⟨r, hrR⟩ ⟨h₀, Finset.mem_of_mem_erase hh0⟩
        have hex_nbr : ∃ h ∈ H, D.undirAdj r h := by
          cases p with
          | nil => exact absurd rfl (Finset.ne_of_mem_erase hh0)
          | @cons _ b _ hrb _ =>
            have hbr : b.1 ≠ r := fun h => D.undirAdj_irrefl r (h ▸ hrb)
            exact ⟨b.1, Finset.mem_erase.mpr ⟨hbr, b.2⟩, hrb⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, Finset.notMem_erase r R, hex_nbr⟩
      -- Partition `univ = H ⊔ N ⊔ L`, so `w(N) = 1 - z + w r - ℓ`!
      set z : ℝ := ∑ v ∈ R, w v
      set ℓ : ℝ := ∑ v ∈ L, w v
      have hN_sum : ∑ v ∈ N, w v = 1 - z + w r - ℓ := by
        have hH_sum : ∑ v ∈ H, w v = z - w r := by
          have := Finset.add_sum_erase R w hrR; dsimp only [H, z]; linarith
        have hdisj_HN : Disjoint H N := Finset.disjoint_left.mpr fun v hvH hvN =>
          (Finset.mem_filter.mp hvN).2.1 hvH
        have hdisj_HL : Disjoint H L := Finset.disjoint_left.mpr fun v hvH hvL =>
          (Finset.mem_filter.mp hvL).2.1 (Finset.mem_of_mem_erase hvH)
        have hdisj_NL : Disjoint N L := Finset.disjoint_left.mpr fun v hvN hvL => by
          obtain ⟨h, hh, hadj⟩ := (Finset.mem_filter.mp hvN).2.2
          exact (Finset.mem_filter.mp hvL).2.2 h hh hadj
        have hun : H ∪ (N ∪ L) = Finset.univ := by
          ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true]
          by_cases hvH : v ∈ H
          · exact Or.inl hvH
          · by_cases hex : ∃ h ∈ H, D.undirAdj v h
            · exact Or.inr (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvH, hex⟩))
            · push Not at hex
              have hvr : v ≠ r := fun h => by
                obtain ⟨h', hh', hadj⟩ := (Finset.mem_filter.mp hrN).2.2
                exact hex h' hh' (h ▸ hadj)
              have hvR : v ∉ R := fun h => hvH (Finset.mem_erase.mpr ⟨hvr, h⟩)
              exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvR, hex⟩))
        have htot : (∑ v ∈ H, w v) + (∑ v ∈ N, w v) + (∑ v ∈ L, w v) = 1 := by
          rw [← hsum, ← hun, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdisj_HN, hdisj_HL⟩),
            Finset.sum_union hdisj_NL]; ring
        linarith
      -- **Bound 1:** `N` induces a partial 2-tree, giving `(3 / 2) * a ≥ 1 - z + w r - ℓ`!
      have hbound_N : (2 / 3 : ℝ) * (∑ v ∈ N, w v) ≤ a := by
        let S_N : Set V := {v : V | v ∉ H ∧ ∃ h ∈ H, D.undirAdj v h}
        let DN := D.induce (fun v : V => v ∈ S_N)
        have hDN_or : DN.IsOriented := fun u v h1 h2 => hOr u.1 v.1 h1 h2
        have hDN_2 : IsPartialKTree (digraphUnderlying DN) 2 := hK4mf_nbr H hH3 hH_conn
        obtain ⟨⟨μN, hnnN, hsuppN, hsumN, hmargN⟩, _⟩ := partialTwoTree_vecChiF_le_three_halves hDN_or hDN_2
        have hlift_acyc : ∀ S : Finset {v : V // v ∈ S_N}, DN.IsAcyclic S →
            D.IsAcyclic (S.map ⟨Subtype.val, Subtype.val_injective⟩) := by
          intro S hS v hv
          have hdown : ∀ {x y : V}, Relation.TransGen (D.stepIn (S.map ⟨Subtype.val, Subtype.val_injective⟩)) x y →
              ∃ (hx : x ∈ S_N) (hy : y ∈ S_N), Relation.TransGen (DN.stepIn S) ⟨x, hx⟩ ⟨y, hy⟩ := by
            intro x y h
            induction h with
            | single hxy =>
              obtain ⟨x', hx', rfl⟩ := Finset.mem_map.mp hxy.1
              obtain ⟨y', hy', rfl⟩ := Finset.mem_map.mp hxy.2.1
              exact ⟨x'.2, y'.2, Relation.TransGen.single ⟨hx', hy', hxy.2.2⟩⟩
            | tail _ hbc ih =>
              obtain ⟨hx, hb, h1⟩ := ih
              obtain ⟨c', hc', rfl⟩ := Finset.mem_map.mp hbc.2.1
              obtain ⟨b', hb', hb_eq⟩ := Finset.mem_map.mp hbc.1
              have hb'_eq : (⟨_, hb⟩ : {v : V // v ∈ S_N}) = b' := Subtype.ext hb_eq.symm
              exact ⟨hx, c'.2, Relation.TransGen.tail h1 ⟨hb'_eq ▸ hb', hc', hbc.2.2⟩⟩
          obtain ⟨hvN, _, hloop⟩ := hdown hv
          exact hS ⟨v, hvN⟩ hloop
        have hsum_SN : ∑ v ∈ N, w v = ∑ u : {v : V // v ∈ S_N}, w u.1 := by
          have hN_eq : N = Finset.univ.filter (fun v : V => v ∈ S_N) := by ext v; simp [N, S_N]
          rw [hN_eq]
          exact Finset.sum_subtype (Finset.univ.filter (fun v : V => v ∈ S_N))
            (fun v => by simp) w
        have hexp : (2 / 3 : ℝ) * (∑ v ∈ N, w v) ≤
            ∑ S : Finset {v : V // v ∈ S_N}, μN S * (∑ u ∈ S, w u.1) := by
          have hrew : ∑ S : Finset {v : V // v ∈ S_N}, μN S * (∑ u ∈ S, w u.1) =
              ∑ u : {v : V // v ∈ S_N}, w u.1 * ∑ S : Finset {v : V // v ∈ S_N}, if u ∈ S then μN S else 0 := by
            calc ∑ S : Finset {v : V // v ∈ S_N}, μN S * (∑ u ∈ S, w u.1)
                = ∑ S : Finset {v : V // v ∈ S_N}, ∑ u : {v : V // v ∈ S_N}, if u ∈ S then μN S * w u.1 else 0 :=
                  Finset.sum_congr rfl fun S _ => by rw [Finset.mul_sum, ← Finset.sum_filter]; simp
              _ = ∑ u : {v : V // v ∈ S_N}, ∑ S : Finset {v : V // v ∈ S_N}, if u ∈ S then μN S * w u.1 else 0 :=
                  Finset.sum_comm
              _ = ∑ u : {v : V // v ∈ S_N}, w u.1 * ∑ S : Finset {v : V // v ∈ S_N}, if u ∈ S then μN S else 0 :=
                  Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
          rw [hrew, hsum_SN]
          calc (2 / 3 : ℝ) * ∑ u : {v : V // v ∈ S_N}, w u.1
              = ∑ u : {v : V // v ∈ S_N}, w u.1 * (2 / 3 : ℝ) := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
            _ ≤ ∑ u : {v : V // v ∈ S_N}, w u.1 * ∑ S : Finset {v : V // v ∈ S_N}, if u ∈ S then μN S else 0 :=
                Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left
                  ((hmargN u (Finset.mem_univ u)).trans (le_of_eq (Finset.sum_congr rfl fun S _ => by by_cases h : u ∈ S <;> simp [h])))
                  (hw u.1)
        have havg_le : ∑ S : Finset {v : V // v ∈ S_N}, μN S * (∑ u ∈ S, w u.1) ≤ a := by
          calc ∑ S : Finset {v : V // v ∈ S_N}, μN S * (∑ u ∈ S, w u.1)
              ≤ ∑ S : Finset {v : V // v ∈ S_N}, μN S * a := by
                refine Finset.sum_le_sum fun S _ => ?_
                by_cases hpos : 0 < μN S
                · refine mul_le_mul_of_nonneg_left ?_ (hnnN S)
                  have hS_acyc := hlift_acyc S (hsuppN S hpos).2
                  have hsum_map : ∑ v ∈ S.map ⟨Subtype.val, Subtype.val_injective⟩, w v = ∑ u ∈ S, w u.1 :=
                    Finset.sum_map S _ w
                  rw [← hsum_map]; exact hle_a _ hS_acyc
                · have h0 : μN S = 0 := le_antisymm (not_lt.mp hpos) (hnnN S)
                  simp [h0]
            _ = (∑ S : Finset {v : V // v ∈ S_N}, μN S) * a := (Finset.sum_mul ..).symm
            _ = a := by rw [hsumN, one_mul]
        exact hexp.trans havg_le
      -- **Bound 2:** `H` meets at least 2 of the 3 pairs, so `HasOneVertexTriHitOn D L`, giving `z + ℓ / 4 ≤ a`!
      have hL_hit : HasOneVertexTriHitOn D L := by
        apply h1hit_of_miss2 L
        have hHP : H ⊆ P := (Finset.erase_subset r R).trans hRP
        have hmiss_of_meet : ∀ (Pi : Finset V), (H ∩ Pi).Nonempty → ∃ x ∈ Pi, x ∉ L := by
          rintro Pi ⟨x, hx⟩
          obtain ⟨hxH, hxPi⟩ := Finset.mem_inter.mp hx
          exact ⟨x, hxPi, fun hxL => (Finset.mem_filter.mp hxL).2.1 (Finset.mem_of_mem_erase hxH)⟩
        have hH_part : H.card = (H ∩ P₁).card + (H ∩ P₂).card + (H ∩ P₃).card := by
          have hP_un : P = P₁ ∪ (P₂ ∪ P₃) := by
            ext v; simp only [P, P₁, P₂, P₃, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
          have hH_eq : H = (H ∩ P₁) ∪ ((H ∩ P₂) ∪ (H ∩ P₃)) := by
            ext v; simp only [Finset.mem_union, Finset.mem_inter]
            refine ⟨fun hv => ?_, fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
            have h1 := hP_un ▸ hHP hv
            simp only [Finset.mem_union] at h1
            rcases h1 with h | h | h
            · exact Or.inl ⟨hv, h⟩
            · exact Or.inr (Or.inl ⟨hv, h⟩)
            · exact Or.inr (Or.inr ⟨hv, h⟩)
          have hd12 := hdisj_pairs.1.mono (Finset.inter_subset_right (s₁ := H)) (Finset.inter_subset_right (s₁ := H))
          have hd13 := hdisj_pairs.2.1.mono (Finset.inter_subset_right (s₁ := H)) (Finset.inter_subset_right (s₁ := H))
          have hd23 := hdisj_pairs.2.2.1.mono (Finset.inter_subset_right (s₁ := H)) (Finset.inter_subset_right (s₁ := H))
          conv_lhs => rw [hH_eq]
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
            Finset.card_union_of_disjoint hd23]; omega
        have hc1 : (H ∩ P₁).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
        have hc2 : (H ∩ P₂).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
        have hc3 : (H ∩ P₃).card ≤ 2 := (Finset.card_le_card Finset.inter_subset_right).trans Finset.card_le_two
        by_cases h1ne : (H ∩ P₁).Nonempty
        · by_cases h2ne : (H ∩ P₂).Nonempty
          · exact Or.inl ⟨hmiss_of_meet P₁ h1ne, hmiss_of_meet P₂ h2ne⟩
          · have h3ne : (H ∩ P₃).Nonempty := Finset.card_pos.mp (by
              have : (H ∩ P₂).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h2ne); omega)
            exact Or.inr (Or.inl ⟨hmiss_of_meet P₁ h1ne, hmiss_of_meet P₃ h3ne⟩)
        · have h2ne : (H ∩ P₂).Nonempty := Finset.card_pos.mp (by
            have : (H ∩ P₁).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h1ne); omega)
          have h3ne : (H ∩ P₃).Nonempty := Finset.card_pos.mp (by
            have : (H ∩ P₁).card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp h1ne); omega)
          exact Or.inr (Or.inr ⟨hmiss_of_meet P₂ h2ne, hmiss_of_meet P₃ h3ne⟩)
      obtain ⟨AL, hAL_L, hAL_acyc, hAL_wt⟩ := acyclic_weight_half_of_liMohar hLM hL_hit w hw
      let AL1 : Finset V := AL.filter (fun v => ¬ D.adj v r)
      let AL2 : Finset V := AL.filter (fun v => ¬ D.adj r v)
      have hAL_cov : AL ⊆ AL1 ∪ AL2 := fun v hv => by
        by_cases hvr : D.adj v r
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, hOr v r hvr⟩)
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hvr⟩)
      have hAL_split : ∑ v ∈ AL, w v ≤ ∑ v ∈ AL1, w v + ∑ v ∈ AL2, w v := by
        calc ∑ v ∈ AL, w v ≤ ∑ v ∈ AL1 ∪ AL2, w v := Finset.sum_le_sum_of_subset_of_nonneg hAL_cov fun v _ _ => hw v
          _ ≤ ∑ v ∈ AL1, w v + ∑ v ∈ AL2, w v := by
              have := Finset.sum_union_inter (s₁ := AL1) (s₂ := AL2) (f := w)
              have hnn : 0 ≤ ∑ v ∈ AL1 ∩ AL2, w v := Finset.sum_nonneg fun v _ => hw v
              linarith
      have hdisj_R_AL : Disjoint R AL := Finset.disjoint_right.mpr fun v hvAL hvR =>
        (Finset.mem_filter.mp (hAL_L hvAL)).2.1 hvR
      have hacyc_R1 : D.IsAcyclic (R ∪ AL1) := by
        refine isAcyclic_of_rank_monotone (fun v => if v ∈ R then 0 else 1) ?_ ?_
        · intro u hu v hv huv
          by_cases huR : u ∈ R
          · simp only [huR, ite_true]; omega
          · have hu1 : u ∈ AL1 := (Finset.mem_union.mp hu).resolve_left huR
            have huL : u ∈ L := hAL_L (Finset.mem_filter.mp hu1).1
            by_cases hvR : v ∈ R
            · exfalso
              by_cases hvr : v = r
              · exact (Finset.mem_filter.mp hu1).2 (hvr ▸ huv)
              · exact (Finset.mem_filter.mp huL).2.2 v (Finset.mem_erase.mpr ⟨hvr, hvR⟩) (Or.inl huv)
            · simp [huR, hvR]
        · intro k
          have hsub : (R ∪ AL1).filter (fun v => (if v ∈ R then 0 else 1) = k) ⊆
              if k = 0 then R else AL1 := by
            intro v hv
            obtain ⟨hvU, hvk⟩ := Finset.mem_filter.mp hv
            by_cases hvR : v ∈ R
            · simp only [hvR, ite_true] at hvk; subst hvk; simp [hvR]
            · simp only [hvR, ite_false] at hvk; subst hvk
              simp only [one_ne_zero, ite_false]; exact (Finset.mem_union.mp hvU).resolve_left hvR
          refine (?_ : D.IsAcyclic _).mono hsub
          split_ifs
          · exact hR_acyc
          · exact hAL_acyc.mono (Finset.filter_subset _ _)
      have hacyc_R2 : D.IsAcyclic (R ∪ AL2) := by
        refine isAcyclic_of_rank_monotone (fun v => if v ∈ R then 1 else 0) ?_ ?_
        · intro u hu v hv huv
          by_cases huR : u ∈ R
          · by_cases hvR : v ∈ R
            · simp [huR, hvR]
            · exfalso
              have hv2 : v ∈ AL2 := (Finset.mem_union.mp hv).resolve_left hvR
              have hvL : v ∈ L := hAL_L (Finset.mem_filter.mp hv2).1
              by_cases hur : u = r
              · exact (Finset.mem_filter.mp hv2).2 (hur ▸ huv)
              · exact (Finset.mem_filter.mp hvL).2.2 u (Finset.mem_erase.mpr ⟨hur, huR⟩) (Or.inr huv)
          · simp only [huR, ite_false]; omega
        · intro k
          have hsub : (R ∪ AL2).filter (fun v => (if v ∈ R then 1 else 0) = k) ⊆
              if k = 1 then R else AL2 := by
            intro v hv
            obtain ⟨hvU, hvk⟩ := Finset.mem_filter.mp hv
            by_cases hvR : v ∈ R
            · simp only [hvR, ite_true] at hvk; subst hvk; simp [hvR]
            · simp only [hvR, ite_false] at hvk; subst hvk
              simp only [zero_ne_one, ite_false]; exact (Finset.mem_union.mp hvU).resolve_left hvR
          refine (?_ : D.IsAcyclic _).mono hsub
          split_ifs
          · exact hR_acyc
          · exact hAL_acyc.mono (Finset.filter_subset _ _)
      have hR1_le : z + ∑ v ∈ AL1, w v ≤ a := by
        have hdisj1 : Disjoint R AL1 := hdisj_R_AL.mono_right (Finset.filter_subset _ _)
        simpa [Finset.sum_union hdisj1, z] using hle_a (R ∪ AL1) hacyc_R1
      have hR2_le : z + ∑ v ∈ AL2, w v ≤ a := by
        have hdisj2 : Disjoint R AL2 := hdisj_R_AL.mono_right (Finset.filter_subset _ _)
        simpa [Finset.sum_union hdisj2, z] using hle_a (R ∪ AL2) hacyc_R2
      -- Combine all four inequalities: `z ≥ 2 - 4a`, `w r ≥ 1 - 7a/3`, `(3/2)a ≥ 1 - z + w r - ℓ`, `z + ℓ/4 ≤ a`!
      have hz_lb : 2 - 4 * a ≤ z := h4set_lb R hRP hR4
      have hr_lb : 1 - 7 / 3 * a ≤ w r := hmin_pt r (hRP hrR)
      linarith
    · -- **Disconnected `P` case:** Component sizes split as `(4, 2)` or `(2, 2, 2)`, giving a 5-vertex DAG in `P`!
      let GP := (digraphUnderlying D).induce {v : V | v ∈ P}
      have hnot_pre : ¬ GP.Preconnected := fun hp =>
        hP_conn (@SimpleGraph.Connected.mk _ _ hp ⟨⟨a₁, by simp [P]⟩⟩)
      rw [SimpleGraph.Preconnected] at hnot_pre
      push Not at hnot_pre
      obtain ⟨x₀, y₀, hno_reach⟩ := hnot_pre
      let C : Finset V := P.filter fun v => ∃ hv : v ∈ P, GP.Reachable x₀ ⟨v, hv⟩
      let C' : Finset V := P \ C
      have hno_cross : ∀ u ∈ C, ∀ v ∈ C', ¬ D.undirAdj u v := by
        intro u hu v hv huv
        obtain ⟨huP, _, hxu⟩ := Finset.mem_filter.mp hu
        have hvP : v ∈ P := (Finset.mem_sdiff.mp hv).1
        have hxv : GP.Reachable x₀ ⟨v, hvP⟩ := hxu.trans (SimpleGraph.Adj.reachable huv)
        exact (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨hvP, hvP, hxv⟩)
      have hpair_same : ∀ (u v : V), u ∈ P → v ∈ P → D.undirAdj u v → (u ∈ C ↔ v ∈ C) := fun u v huP hvP huv => by
        constructor <;> intro h
        · obtain ⟨_, _, hx⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨hvP, hvP, hx.trans (SimpleGraph.Adj.reachable huv)⟩
        · obtain ⟨_, _, hx⟩ := Finset.mem_filter.mp h
          exact Finset.mem_filter.mpr ⟨huP, huP, hx.trans (SimpleGraph.Adj.reachable (D.undirAdj_symm huv))⟩
      have hC_ne : C.Nonempty := ⟨x₀.1, Finset.mem_filter.mpr ⟨x₀.2, x₀.2, SimpleGraph.Reachable.refl _⟩⟩
      have hC'_ne : C'.Nonempty := ⟨y₀.1, Finset.mem_sdiff.mpr ⟨y₀.2, fun hyC =>
        hno_reach (Finset.mem_filter.mp hyC).2.2⟩⟩
      have hC_even : C.card = 2 ∨ C.card = 4 := by
        have hP_un : P = P₁ ∪ (P₂ ∪ P₃) := by
          ext v; simp only [P, P₁, P₂, P₃, Finset.mem_insert, Finset.mem_singleton, Finset.mem_union, or_assoc]
        have hC_part : C = (C ∩ P₁) ∪ ((C ∩ P₂) ∪ (C ∩ P₃)) := by
          ext v; simp only [Finset.mem_union, Finset.mem_inter]
          refine ⟨fun hv => ?_, fun h => by rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact h⟩
          have h1 := hP_un ▸ (Finset.mem_filter.mp hv).1
          simp only [Finset.mem_union] at h1
          rcases h1 with h | h | h
          · exact Or.inl ⟨hv, h⟩
          · exact Or.inr (Or.inl ⟨hv, h⟩)
          · exact Or.inr (Or.inr ⟨hv, h⟩)
        have hd12 := hdisj_pairs.1.mono (Finset.inter_subset_right (s₁ := C)) (Finset.inter_subset_right (s₁ := C))
        have hd13 := hdisj_pairs.2.1.mono (Finset.inter_subset_right (s₁ := C)) (Finset.inter_subset_right (s₁ := C))
        have hd23 := hdisj_pairs.2.2.1.mono (Finset.inter_subset_right (s₁ := C)) (Finset.inter_subset_right (s₁ := C))
        have hsum_c : C.card = (C ∩ P₁).card + (C ∩ P₂).card + (C ∩ P₃).card := by
          conv_lhs => rw [hC_part]
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
            Finset.card_union_of_disjoint hd23]; omega
        have hev_pair : ∀ (u v : V), u ∈ P → v ∈ P → u ≠ v → D.undirAdj u v →
            (C ∩ ({u, v} : Finset V)).card = 0 ∨ (C ∩ ({u, v} : Finset V)).card = 2 := by
          intro u v huP hvP huv hadj
          by_cases huC : u ∈ C
          · have hvC : v ∈ C := (hpair_same u v huP hvP hadj).mp huC
            have heq : C ∩ ({u, v} : Finset V) = {u, v} := by
              ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun h => h.2, fun h => ⟨by rcases h with rfl | rfl <;> assumption, h⟩⟩
            right; rw [heq, Finset.card_pair huv]
          · have hvC : v ∉ C := fun h => huC ((hpair_same u v huP hvP hadj).mpr h)
            have heq : C ∩ ({u, v} : Finset V) = ∅ := by
              ext z; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
              rintro ⟨hzC, rfl | rfl⟩ <;> [exact huC hzC; exact hvC hzC]
            left; rw [heq]; simp
        have h1e : (C ∩ P₁).card = 0 ∨ (C ∩ P₁).card = 2 :=
          hev_pair a₁ b₁ (by simp [P]) (by simp [P]) hdisj_pairs.2.2.2.1 (Or.inl (harc e₁))
        have h2e : (C ∩ P₂).card = 0 ∨ (C ∩ P₂).card = 2 :=
          hev_pair a₂ b₂ (by simp [P]) (by simp [P]) hdisj_pairs.2.2.2.2.1 (Or.inl (harc e₂))
        have h3e : (C ∩ P₃).card = 0 ∨ (C ∩ P₃).card = 2 :=
          hev_pair a₃ b₃ (by simp [P]) (by simp [P]) hdisj_pairs.2.2.2.2.2 (Or.inl (harc e₃))
        have hC_pos : 1 ≤ C.card := Finset.card_pos.mpr hC_ne
        have hC_lt : C.card < 6 := by
          have : C.card + C'.card = 6 := by
            rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _), hP_card]
          have hC'_pos : 1 ≤ C'.card := Finset.card_pos.mpr hC'_ne
          omega
        rcases h1e with h1' | h1' <;> rcases h2e with h2' | h2' <;> rcases h3e with h3' | h3' <;> omega
      -- Helper: from a `(4, 2)` disjoint split `A ⊔ B = P` with no cross edges, build a 5-vertex DAG in `P`!
      have h5dag_of_42 : ∀ (A B : Finset V), A ⊆ P → B ⊆ P → Disjoint A B → A.card = 4 → B.card = 2 →
          (∀ u ∈ A, ∀ v ∈ B, ¬ D.undirAdj u v) →
          ∃ S : Finset V, S ⊆ P ∧ S.card = 5 ∧ D.IsAcyclic S := by
        intro A B hAP hBP hdisj hA4 hB2 hno_ab
        obtain ⟨u₁, u₂, huv, rfl⟩ := Finset.card_eq_two.mp hB2
        obtain ⟨v₁, hv1A⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        have h3 : (A.erase v₁).card = 3 := by rw [Finset.card_erase_of_mem hv1A, hA4]
        obtain ⟨v₂, v₃, v₄, h23, h24, h34, hA_er⟩ := Finset.card_eq_three.mp h3
        have hA_eq : A = {v₁, v₂, v₃, v₄} := by
          rw [← Finset.insert_erase hv1A, hA_er]
        have h12 : v₁ ≠ v₂ := fun h => (Finset.notMem_erase v₁ A) (by rw [hA_er, h]; simp)
        have h13 : v₁ ≠ v₃ := fun h => (Finset.notMem_erase v₁ A) (by rw [hA_er, h]; simp)
        have h14 : v₁ ≠ v₄ := fun h => (Finset.notMem_erase v₁ A) (by rw [hA_er, h]; simp)
        have hT_ex : ∃ T : Finset V, T ⊆ A ∧ T.card = 3 ∧ D.IsAcyclic T := by
          rcases four_vertices_has_acyclic_triple hOr v₁ v₂ v₃ v₄ with hT | hT | hT
          · exact ⟨{v₁, v₂, v₃}, by rw [hA_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp,
              by rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23], hT⟩
          · exact ⟨{v₁, v₂, v₄}, by rw [hA_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp,
              by rw [Finset.card_insert_of_notMem (by simp [h12, h14]), Finset.card_pair h24], hT⟩
          · exact ⟨{v₂, v₃, v₄}, by rw [hA_eq]; intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp,
              by rw [Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34], hT⟩
        obtain ⟨T, hTA, hT3, hT_acyc⟩ := hT_ex
        have hdisj_TB : Disjoint T ({u₁, u₂} : Finset V) := hdisj.mono_left hTA
        refine ⟨T ∪ {u₁, u₂}, Finset.union_subset (hTA.trans hAP) hBP, ?_, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj_TB, hT3, Finset.card_pair huv]
        · refine isAcyclic_of_rank_monotone (fun v => if v ∈ T then 0 else 1) ?_ ?_
          · intro x hx y hy hxy
            by_cases hxT : x ∈ T
            · simp only [hxT, ite_true]; omega
            · have hxB : x ∈ ({u₁, u₂} : Finset V) := (Finset.mem_union.mp hx).resolve_left hxT
              by_cases hyT : y ∈ T
              · exact absurd (Or.inr hxy) (hno_ab y (hTA hyT) x hxB)
              · simp [hxT, hyT]
          · intro k
            have hsub : (T ∪ {u₁, u₂}).filter (fun v => (if v ∈ T then 0 else 1) = k) ⊆
                if k = 0 then T else {u₁, u₂} := by
              intro v hv
              obtain ⟨hvU, hvk⟩ := Finset.mem_filter.mp hv
              by_cases hvT : v ∈ T
              · simp only [hvT, ite_true] at hvk; subst hvk; simp [hvT]
              · simp only [hvT, ite_false] at hvk; subst hvk
                simp only [one_ne_zero, ite_false]; exact (Finset.mem_union.mp hvU).resolve_left hvT
            refine (?_ : D.IsAcyclic _).mono hsub
            split_ifs
            · exact hT_acyc
            · exact isAcyclic_pair_or hOr u₁ u₂
      have hC_sum6 : C.card + C'.card = 6 := by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.filter_subset _ _), hP_card]
      obtain ⟨S5, hS5P, hS5_card, hS5_acyc⟩ : ∃ S : Finset V, S ⊆ P ∧ S.card = 5 ∧ D.IsAcyclic S := by
        rcases hC_even with hC2 | hC4
        · exact h5dag_of_42 C' C Finset.sdiff_subset (Finset.filter_subset _ _)
            Finset.disjoint_sdiff.symm (by omega) hC2 (fun u hu v hv huv => hno_cross v hv u hu (D.undirAdj_symm huv))
        · exact h5dag_of_42 C C' (Finset.filter_subset _ _) Finset.sdiff_subset
            Finset.disjoint_sdiff hC4 (by omega) hno_cross
      obtain ⟨x5, hx5⟩ := Finset.card_pos.mp (by omega : 0 < S5.card)
      have h4lb := h4set_lb (S5.erase x5) ((Finset.erase_subset x5 S5).trans hS5P)
        (by rw [Finset.card_erase_of_mem hx5, hS5_card])
      have hx5_lb := hmin_pt x5 (hS5P hx5)
      have hS5_sum : ∑ v ∈ S5, w v = w x5 + ∑ v ∈ S5.erase x5, w v := (Finset.add_sum_erase S5 w hx5).symm
      have hS5_le := hle_a S5 hS5_acyc
      linarith
  refine ⟨hrand, ?_⟩
  have hfrac := hasFracAcyclicCover_of_hasRandomDAG (by norm_num : (0 : ℝ) < 48 / 119) hrand
  convert hfrac using 1
  norm_num

end PlanarNuThree119_48

/-! ## Section 4: `RingC4(2m)` Explicit Planar Triangulation Refutation (`Helium B6 Thm 2.2`) -/

section RingC4Refutation

/-- Dart set of `RingC4(2 * m)`: `2 * m` sectors with `24` darts per sector (`48 * m` darts total,
`24 * m` edges, `16 * m` triangular faces, `8 * m + 2` vertices). -/
abbrev RingC4Dart (m : ℕ) : Type := Fin (2 * m) × Fin 24

/-- Explicit vertex index type of `RingC4(2 * m)`:
- `Sum.inl (i, 0)` = `a_i` (color `0`, degree `8`),
- `Sum.inl (i, 1)` = `b_i` (color `1`, degree `4`),
- `Sum.inl (i, 2)` = `d_i` (color `1`, degree `4`),
- `Sum.inl (i, 3)` = `f_i` (color `2`, degree `4`),
- `Sum.inr 0` = `inn` (color `2`, degree `4 * m`),
- `Sum.inr 1` = `out` (color `2`, degree `4 * m`). -/
abbrev RingC4Vert (m : ℕ) : Type := (Fin (2 * m) × Fin 4) ⊕ Fin 2

/-- Cyclic `+1` step on `Fin (2 * m)`. -/
def ringStepP {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m)) : Fin (2 * m) :=
  ⟨(i.1 + 1) % (2 * m), Nat.mod_lt _ (by omega)⟩

/-- Cyclic `-1` step on `Fin (2 * m)`. -/
def ringStepM {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m)) : Fin (2 * m) :=
  ⟨(i.1 + 2 * m - 1) % (2 * m), Nat.mod_lt _ (by omega)⟩

private lemma ringStepP_stepM {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m)) :
    ringStepP hm (ringStepM hm i) = i := by
  apply Fin.ext
  dsimp only [ringStepP, ringStepM]
  have hi := i.2
  by_cases h0 : i.1 = 0
  · rw [h0]
    have h1 : (0 + 2 * m - 1) % (2 * m) = 2 * m - 1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1, show 2 * m - 1 + 1 = 2 * m by omega, Nat.mod_self]
  · have h1 : (i.1 + 2 * m - 1) % (2 * m) = i.1 - 1 := by
      rw [show i.1 + 2 * m - 1 = (i.1 - 1) + 2 * m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [h1, show i.1 - 1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi]

private lemma ringStepM_stepP {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m)) :
    ringStepM hm (ringStepP hm i) = i := by
  apply Fin.ext
  dsimp only [ringStepP, ringStepM]
  have hi := i.2
  by_cases hlast : i.1 + 1 = 2 * m
  · rw [hlast, Nat.mod_self]
    have h1 : (0 + 2 * m - 1) % (2 * m) = 2 * m - 1 := by
      rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
    rw [h1]; omega
  · have h1 : (i.1 + 1) % (2 * m) = i.1 + 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1, show i.1 + 1 + 2 * m - 1 = i.1 + 2 * m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]

private lemma ringStepP_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m)) :
    ringStepP hm i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  dsimp only [ringStepP] at hv
  have hi := i.2
  by_cases hlast : i.1 + 1 = 2 * m
  · rw [hlast, Nat.mod_self] at hv; omega
  · rw [Nat.mod_eq_of_lt (by omega)] at hv; omega

private lemma ringStepM_ne_self {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m)) :
    ringStepM hm i ≠ i := by
  intro h
  exact ringStepP_ne_self hm i (by simpa [ringStepP_stepM] using congrArg (ringStepP hm) h.symm)

private lemma ringStepP_inj {m : ℕ} (hm : 2 ≤ m) : Function.Injective (ringStepP hm) :=
  Function.LeftInverse.injective (ringStepM_stepP hm)

private lemma ringStepP_parity {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m)) :
    ((ringStepP hm i).1 % 2 == 0) = !(i.1 % 2 == 0) := by
  dsimp only [ringStepP]
  have hi := i.2
  by_cases hlast : i.1 + 1 = 2 * m
  · rw [hlast, Nat.mod_self]
    have hodd : i.1 % 2 = 1 := by omega
    simp [hodd]
  · rw [Nat.mod_eq_of_lt (show i.1 + 1 < 2 * m by omega)]
    have hmod : i.1 % 2 = 0 ∨ i.1 % 2 = 1 := Nat.mod_two_eq_zero_or_one i.1
    rcases hmod with h0 | h1
    · have : (i.1 + 1) % 2 = 1 := by omega
      simp [h0, this]
    · have : (i.1 + 1) % 2 = 0 := by omega
      simp [h1, this]

/-- Fixed-point-free edge-reversal involution `α` for `RingC4(2 * m)`. -/
def ringαFun {m : ℕ} (hm : 2 ≤ m) (x : RingC4Dart m) : RingC4Dart m :=
  let i := x.1
  match x.2.1 with
  | 0  => (i, 20)
  | 1  => (ringStepM hm i, 11)
  | 2  => (ringStepM hm i, 18)
  | 3  => (ringStepM hm i, 13)
  | 4  => (i, 22)
  | 5  => (i, 15)
  | 6  => (i, 16)
  | 7  => (i, 9)
  | 8  => (i, 21)
  | 9  => (i, 7)
  | 10 => (i, 19)
  | 11 => (ringStepP hm i, 1)
  | 12 => (i, 23)
  | 13 => (ringStepP hm i, 3)
  | 14 => (i, 17)
  | 15 => (i, 5)
  | 16 => (i, 6)
  | 17 => (i, 14)
  | 18 => (ringStepP hm i, 2)
  | 19 => (i, 10)
  | 20 => (i, 0)
  | 21 => (i, 8)
  | 22 => (i, 4)
  | 23 => (i, 12)
  | _  => x

/-- Vertex rotation permutation `σ` for `RingC4(2 * m)`. -/
def ringσFun {m : ℕ} (hm : 2 ≤ m) (x : RingC4Dart m) : RingC4Dart m :=
  let i := x.1
  match x.2.1 with
  | 0  => (i, 1)
  | 1  => (i, 2)
  | 2  => (i, 3)
  | 3  => (i, 4)
  | 4  => (i, 5)
  | 5  => (i, 6)
  | 6  => (i, 7)
  | 7  => (i, 0)
  | 8  => (i, 9)
  | 9  => (i, 10)
  | 10 => (i, 11)
  | 11 => (i, 8)
  | 12 => (i, 13)
  | 13 => (i, 14)
  | 14 => (i, 15)
  | 15 => (i, 12)
  | 16 => (i, 17)
  | 17 => (i, 18)
  | 18 => (i, 19)
  | 19 => (i, 16)
  | 20 => (i, 21)
  | 21 => (ringStepP hm i, 20)
  | 22 => (ringStepM hm i, 23)
  | 23 => (i, 22)
  | _  => x

/-- Inverse vertex rotation `σ⁻¹` for `RingC4(2 * m)`. -/
def ringσInvFun {m : ℕ} (hm : 2 ≤ m) (x : RingC4Dart m) : RingC4Dart m :=
  let i := x.1
  match x.2.1 with
  | 0  => (i, 7)
  | 1  => (i, 0)
  | 2  => (i, 1)
  | 3  => (i, 2)
  | 4  => (i, 3)
  | 5  => (i, 4)
  | 6  => (i, 5)
  | 7  => (i, 6)
  | 8  => (i, 11)
  | 9  => (i, 8)
  | 10 => (i, 9)
  | 11 => (i, 10)
  | 12 => (i, 15)
  | 13 => (i, 12)
  | 14 => (i, 13)
  | 15 => (i, 14)
  | 16 => (i, 19)
  | 17 => (i, 16)
  | 18 => (i, 17)
  | 19 => (i, 18)
  | 20 => (ringStepM hm i, 21)
  | 21 => (i, 20)
  | 22 => (i, 23)
  | 23 => (ringStepP hm i, 22)
  | _  => x

/-- Eulerian bichromatic orientation `dir` of `RingC4(2 * m)`. -/
def ringDir {m : ℕ} (x : RingC4Dart m) : Bool :=
  let i := x.1
  match x.2.1 with
  | 3  => true
  | 6  => true
  | 7  => true
  | 11 => true
  | 15 => true
  | 18 => true
  | 1  => false
  | 2  => false
  | 5  => false
  | 9  => false
  | 13 => false
  | 16 => false
  | 4  => i.1 % 2 == 0
  | 10 => i.1 % 2 == 0
  | 12 => i.1 % 2 == 0
  | 17 => i.1 % 2 == 0
  | 20 => i.1 % 2 == 0
  | 21 => i.1 % 2 == 0
  | 0  => !(i.1 % 2 == 0)
  | 8  => !(i.1 % 2 == 0)
  | 14 => !(i.1 % 2 == 0)
  | 19 => !(i.1 % 2 == 0)
  | 22 => !(i.1 % 2 == 0)
  | 23 => !(i.1 % 2 == 0)
  | _  => false

private lemma ringαFun_invol {m : ℕ} (hm : 2 ≤ m) (x : RingC4Dart m) :
    ringαFun hm (ringαFun hm x) = x := by
  rcases x with ⟨i, t⟩
  fin_cases t <;> simp [ringαFun, ringStepP_stepM, ringStepM_stepP]

private lemma ringαFun_ne {m : ℕ} (hm : 2 ≤ m) (x : RingC4Dart m) :
    ringαFun hm x ≠ x := by
  rcases x with ⟨i, t⟩
  fin_cases t <;> simp [ringαFun]

private lemma ringσFun_left_inv {m : ℕ} (hm : 2 ≤ m) (x : RingC4Dart m) :
    ringσInvFun hm (ringσFun hm x) = x := by
  rcases x with ⟨i, t⟩
  fin_cases t <;> simp [ringσFun, ringσInvFun, ringStepP_stepM, ringStepM_stepP]

private lemma ringσFun_right_inv {m : ℕ} (hm : 2 ≤ m) (x : RingC4Dart m) :
    ringσFun hm (ringσInvFun hm x) = x := by
  rcases x with ⟨i, t⟩
  fin_cases t <;> simp [ringσFun, ringσInvFun, ringStepP_stepM, ringStepM_stepP]

private lemma ringDir_α {m : ℕ} (hm : 2 ≤ m) (x : RingC4Dart m) :
    ringDir (ringαFun hm x) = !ringDir x := by
  rcases x with ⟨i, t⟩
  fin_cases t <;> simp [ringαFun, ringDir]

/-- The explicit genus-0 simple planar oriented triangulation `RingC4(2 * m)` for `2 ≤ m`. -/
def ringC4Map (m : ℕ) (hm : 2 ≤ m) : OrientedCombMap (RingC4Dart m) where
  α :=
    { toFun := ringαFun hm
      invFun := ringαFun hm
      left_inv := ringαFun_invol hm
      right_inv := ringαFun_invol hm }
  σ :=
    { toFun := ringσFun hm
      invFun := ringσInvFun hm
      left_inv := ringσFun_left_inv hm
      right_inv := ringσFun_right_inv hm }
  α_invol := ringαFun_invol hm
  α_ne := ringαFun_ne hm
  dir := ringDir
  dir_α := ringDir_α hm

/-- Explicit vertex classifier on darts of `RingC4(2 * m)`. -/
def ringVertOf {m : ℕ} (x : RingC4Dart m) : RingC4Vert m :=
  let i := x.1
  match x.2.1 with
  | 0  => Sum.inl (i, 0)
  | 1  => Sum.inl (i, 0)
  | 2  => Sum.inl (i, 0)
  | 3  => Sum.inl (i, 0)
  | 4  => Sum.inl (i, 0)
  | 5  => Sum.inl (i, 0)
  | 6  => Sum.inl (i, 0)
  | 7  => Sum.inl (i, 0)
  | 8  => Sum.inl (i, 1)
  | 9  => Sum.inl (i, 1)
  | 10 => Sum.inl (i, 1)
  | 11 => Sum.inl (i, 1)
  | 12 => Sum.inl (i, 2)
  | 13 => Sum.inl (i, 2)
  | 14 => Sum.inl (i, 2)
  | 15 => Sum.inl (i, 2)
  | 16 => Sum.inl (i, 3)
  | 17 => Sum.inl (i, 3)
  | 18 => Sum.inl (i, 3)
  | 19 => Sum.inl (i, 3)
  | 20 => Sum.inr 0
  | 21 => Sum.inr 0
  | 22 => Sum.inr 1
  | _  => Sum.inr 1

/-- Canonical representative dart for each vertex of `RingC4(2 * m)`. -/
def ringRep {m : ℕ} (hm : 2 ≤ m) : RingC4Vert m → RingC4Dart m
  | Sum.inl (i, c) =>
      match c.1 with
      | 0 => (i, 0)
      | 1 => (i, 8)
      | 2 => (i, 12)
      | _ => (i, 16)
  | Sum.inr c =>
      match c.1 with
      | 0 => (⟨0, by omega⟩, 20)
      | _ => (⟨0, by omega⟩, 22)

private lemma ringVertOf_σ {m : ℕ} (hm : 2 ≤ m) (x : RingC4Dart m) :
    ringVertOf ((ringC4Map m hm).σ x) = ringVertOf x := by
  rcases x with ⟨i, t⟩
  fin_cases t <;> rfl

private lemma ringVertOf_rep {m : ℕ} (hm : 2 ≤ m) (v : RingC4Vert m) :
    ringVertOf (ringRep hm v) = v := by
  rcases v with ⟨i, c⟩ | c
  · fin_cases c <;> rfl
  · fin_cases c <;> rfl

private lemma ringσ_pow_inn {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (((ringC4Map m hm).σ ^ (2 * n)) (⟨0, by omega⟩, 20) = (⟨n % (2 * m), Nat.mod_lt _ (by omega)⟩, 20)) := by
  induction n with
  | zero =>
    apply Prod.ext
    · exact Fin.ext (by simp)
    · rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
      pow_succ', Equiv.Perm.mul_apply, ih]
    change ringσFun hm (ringσFun hm (⟨n % (2 * m), Nat.mod_lt _ (by omega)⟩, 20)) = _
    dsimp only [ringσFun, ringStepP]
    apply Prod.ext
    · exact Fin.ext (by simp [Nat.mod_add_mod])
    · rfl

private lemma ringσInv_pow_out {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    (((ringC4Map m hm).σ⁻¹ ^ (2 * n)) (⟨0, by omega⟩, 22) = (⟨n % (2 * m), Nat.mod_lt _ (by omega)⟩, 22)) := by
  induction n with
  | zero =>
    apply Prod.ext
    · exact Fin.ext (by simp)
    · rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ', Equiv.Perm.mul_apply,
      pow_succ', Equiv.Perm.mul_apply, ih]
    change ringσInvFun hm (ringσInvFun hm (⟨n % (2 * m), Nat.mod_lt _ (by omega)⟩, 22)) = _
    dsimp only [ringσInvFun, ringStepP]
    apply Prod.ext
    · exact Fin.ext (by simp [Nat.mod_add_mod])
    · rfl

private lemma ringVertOf_sameCycle_rep {m : ℕ} (hm : 2 ≤ m) (x : RingC4Dart m) :
    (ringC4Map m hm).σ.SameCycle (ringRep hm (ringVertOf x)) x := by
  rcases x with ⟨i, t⟩
  have hs : ∀ a b : RingC4Dart m, ringσFun hm a = b → (ringC4Map m hm).σ.SameCycle a b :=
    fun a b h => h ▸ sameCycle_apply (ringC4Map m hm).σ a
  have ha1 := hs (i, 0) (i, 1) rfl
  have ha2 := ha1.trans (hs (i, 1) (i, 2) rfl)
  have ha3 := ha2.trans (hs (i, 2) (i, 3) rfl)
  have ha4 := ha3.trans (hs (i, 3) (i, 4) rfl)
  have ha5 := ha4.trans (hs (i, 4) (i, 5) rfl)
  have ha6 := ha5.trans (hs (i, 5) (i, 6) rfl)
  have ha7 := ha6.trans (hs (i, 6) (i, 7) rfl)
  have hb1 := hs (i, 8) (i, 9) rfl
  have hb2 := hb1.trans (hs (i, 9) (i, 10) rfl)
  have hb3 := hb2.trans (hs (i, 10) (i, 11) rfl)
  have hd1 := hs (i, 12) (i, 13) rfl
  have hd2 := hd1.trans (hs (i, 13) (i, 14) rfl)
  have hd3 := hd2.trans (hs (i, 14) (i, 15) rfl)
  have hf1 := hs (i, 16) (i, 17) rfl
  have hf2 := hf1.trans (hs (i, 17) (i, 18) rfl)
  have hf3 := hf2.trans (hs (i, 18) (i, 19) rfl)
  have h20 : (ringC4Map m hm).σ.SameCycle (⟨0, by omega⟩, 20) (i, 20) := by
    refine ⟨(2 * i.1 : ℕ), ?_⟩
    rw [zpow_natCast, ringσ_pow_inn hm i.1]
    exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt i.2)) rfl
  have h22 : (ringC4Map m hm).σ.SameCycle (⟨0, by omega⟩, 22) (i, 22) := by
    rw [← sameCycle_inv_iff]
    refine ⟨(2 * i.1 : ℕ), ?_⟩
    rw [zpow_natCast, ringσInv_pow_out hm i.1]
    exact Prod.ext (Fin.ext (Nat.mod_eq_of_lt i.2)) rfl
  fin_cases t
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact ha1
  · exact ha2
  · exact ha3
  · exact ha4
  · exact ha5
  · exact ha6
  · exact ha7
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact hb1
  · exact hb2
  · exact hb3
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact hd1
  · exact hd2
  · exact hd3
  · exact Equiv.Perm.SameCycle.refl _ _
  · exact hf1
  · exact hf2
  · exact hf3
  · exact h20
  · exact h20.trans (hs (i, 20) (i, 21) rfl)
  · exact h22
  · exact h22.trans (sameCycle_inv_apply (ringC4Map m hm).σ (i, 22))

/-- Canonical bijection between abstract `σ`-orbits (`Vertex`) and explicit `RingC4Vert m`. -/
def ringC4VertEquiv {m : ℕ} (hm : 2 ≤ m) : (ringC4Map m hm).Vertex ≃ RingC4Vert m where
  toFun := Quotient.lift ringVertOf fun x y hxy => by
    obtain ⟨n, hn⟩ := (sameCycle_iff_exists_nat_pow (ringC4Map m hm).σ x y).mp hxy
    rw [← hn]
    clear hn hxy y
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ringVertOf_σ]
      exact ih
  invFun v := (ringC4Map m hm).vertOf (ringRep hm v)
  left_inv q := Quotient.inductionOn q fun x =>
    orbitOf_eq_iff.mpr (ringVertOf_sameCycle_rep hm x)
  right_inv v := ringVertOf_rep hm v

private lemma ringC4VertEquiv_vertOf {m : ℕ} (hm : 2 ≤ m) (x : RingC4Dart m) :
    ringC4VertEquiv hm ((ringC4Map m hm).vertOf x) = ringVertOf x := rfl

/-- Exact vertex count `V(RingC4(2m)) = 8 * m + 2`. -/
theorem ringC4Map_numVertices (m : ℕ) (hm : 2 ≤ m) :
    (ringC4Map m hm).numVertices = 8 * m + 2 := by
  unfold CombMap.numVertices numOrbits
  rw [Fintype.card_congr (ringC4VertEquiv hm)]
  simp only [RingC4Vert, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Exact edge count `E(RingC4(2m)) = 24 * m`. -/
theorem ringC4Map_numEdges (m : ℕ) (hm : 2 ≤ m) :
    (ringC4Map m hm).numEdges = 24 * m := by
  have h := (ringC4Map m hm).toCombMap.two_mul_numEdges_eq_card
  simp only [RingC4Dart, Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- Explicit left-inverse recovering a dart from its ordered `(tail, head)` vertex pair, proving
simplicity in linear time (`24` cases). -/
private def ringDartRecover {m : ℕ} : RingC4Vert m → RingC4Vert m → Option (RingC4Dart m)
  | Sum.inl (i, c₁), Sum.inr c₂ =>
      match c₁.1, c₂.1 with
      | 0, 0 => some (i, 0)
      | 0, 1 => some (i, 4)
      | 1, 0 => some (i, 8)
      | 2, 1 => some (i, 12)
      | _, _ => none
  | Sum.inl (i, c₁), Sum.inl (j, c₂) =>
      match c₁.1, c₂.1 with
      | 0, 1 => some (i, if j = i then 7 else 1)
      | 0, 2 => some (i, if j = i then 5 else 3)
      | 0, 3 => some (i, if j = i then 6 else 2)
      | 1, 0 => some (i, if j = i then 9 else 11)
      | 1, 3 => some (i, 10)
      | 2, 0 => some (i, if j = i then 15 else 13)
      | 2, 3 => some (i, 14)
      | 3, 0 => some (i, if j = i then 16 else 18)
      | 3, 2 => some (i, 17)
      | 3, 1 => some (i, 19)
      | _, _ => none
  | Sum.inr c₁, Sum.inl (j, c₂) =>
      match c₁.1, c₂.1 with
      | 0, 0 => some (j, 20)
      | 0, 1 => some (j, 21)
      | 1, 0 => some (j, 22)
      | 1, 2 => some (j, 23)
      | _, _ => none
  | _, _ => none

private lemma ringDartRecover_eq {m : ℕ} (hm : 2 ≤ m) (x : RingC4Dart m) :
    ringDartRecover (ringVertOf x) (ringVertOf (ringαFun hm x)) = some x := by
  rcases x with ⟨i, t⟩
  have hP := ringStepP_ne_self hm i
  have hM := ringStepM_ne_self hm i
  fin_cases t <;> simp [ringVertOf, ringαFun, ringDartRecover, hP, hM]

/-- `RingC4(2 * m)` is a simple combinatorial map (loopless, no parallel edges). -/
theorem ringC4Map_isSimple (m : ℕ) (hm : 2 ≤ m) :
    (ringC4Map m hm).IsSimpleMap := by
  refine ⟨fun d hd => ?_, fun d₁ d₂ h₁ h₂ => ?_⟩
  · have hv : ringVertOf d = ringVertOf (ringαFun hm d) := congrArg (ringC4VertEquiv hm) hd
    rcases d with ⟨i, t⟩
    fin_cases t <;> simp [ringVertOf, ringαFun] at hv
  · have hv₁ : ringVertOf d₁ = ringVertOf d₂ := congrArg (ringC4VertEquiv hm) h₁
    have hv₂ : ringVertOf (ringαFun hm d₁) = ringVertOf (ringαFun hm d₂) :=
      congrArg (ringC4VertEquiv hm) h₂
    exact Option.some.inj (by rw [← ringDartRecover_eq hm d₁, ← ringDartRecover_eq hm d₂, hv₁, hv₂])

/-- Every face of `RingC4(2 * m)` is a triangle (`φ` has pure cycle length `3`), giving `F = 16 * m`. -/
theorem ringC4Map_numFaces (m : ℕ) (hm : 2 ≤ m) :
    (ringC4Map m hm).numFaces = 16 * m := by
  let M := (ringC4Map m hm).toCombMap
  have hφ_def : ∀ x : RingC4Dart m, M.φ x = ringσInvFun hm (ringαFun hm x) := fun _ => rfl
  have hφ1 : ∀ x : RingC4Dart m, M.φ x ≠ x := by
    rintro ⟨i, t⟩
    rw [hφ_def]
    fin_cases t <;> simp [ringαFun, ringσInvFun]
  have hφ2 : ∀ x : RingC4Dart m, M.φ (M.φ x) ≠ x := by
    rintro ⟨i, t⟩
    rw [hφ_def, hφ_def]
    fin_cases t <;> simp [ringαFun, ringσInvFun]
  have hφ3 : ∀ x : RingC4Dart m, M.φ (M.φ (M.φ x)) = x := by
    rintro ⟨i, t⟩
    rw [hφ_def, hφ_def, hφ_def]
    fin_cases t <;> simp [ringαFun, ringσInvFun, ringStepP_stepM, ringStepM_stepP]
  have hface_deg3 : ∀ f : M.Face, M.faceDeg f = 3 := by
    intro f
    obtain ⟨d, rfl⟩ := orbitOf_surjective M.φ f
    have hset : (Finset.univ.filter fun x => orbitOf M.φ x = orbitOf M.φ d) =
        {d, M.φ d, M.φ (M.φ d)} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, orbitOf_eq_iff, sameCycle_iff_exists_nat_pow]
      constructor
      · rintro ⟨n, hn⟩
        have hpow_or : ∀ k : ℕ, (M.φ ^ k) d = d ∨ (M.φ ^ k) d = M.φ d ∨ (M.φ ^ k) d = M.φ (M.φ d) := by
          intro k
          induction k with
          | zero => left; rfl
          | succ k ih =>
            rw [pow_succ', Equiv.Perm.mul_apply]
            rcases ih with h | h | h
            · right; left; rw [h]
            · right; right; rw [h]
            · left; rw [h, hφ3]
        have hinv : ∃ k : ℕ, (M.φ ^ k) d = x := by
          obtain ⟨k, hk⟩ := (sameCycle_iff_exists_nat_pow M.φ d x).mp
            ((sameCycle_iff_exists_nat_pow M.φ x d).mpr ⟨n, hn⟩).symm
          exact ⟨k, hk⟩
        obtain ⟨k, rfl⟩ := hinv
        exact hpow_or k
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨2, by show (M.φ ^ 2) (M.φ d) = d; rw [pow_two, Equiv.Perm.mul_apply]; exact hφ3 d⟩
        · exact ⟨1, by show (M.φ ^ 1) (M.φ (M.φ d)) = d; rw [pow_one]; exact hφ3 d⟩
    unfold CombMap.faceDeg orbitSize
    rw [hset]
    have hne01 : d ≠ M.φ d := (hφ1 d).symm
    have hne02 : d ≠ M.φ (M.φ d) := (hφ2 d).symm
    have hne12 : M.φ d ≠ M.φ (M.φ d) := fun h => hφ1 d (M.φ.injective h).symm
    have hd_not : d ∉ ({M.φ d, M.φ (M.φ d)} : Finset (RingC4Dart m)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨hne01, hne02⟩
    rw [Finset.card_insert_of_notMem hd_not, Finset.card_pair hne12]
  have hsum := M.sum_face_deg_eq_two_edges
  simp only [hface_deg3, Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  have hE : M.numEdges = 24 * m := ringC4Map_numEdges m hm
  change M.numFaces * 3 = 2 * M.numEdges at hsum
  change M.numFaces = 16 * m
  omega

/-- `RingC4(2 * m)` is connected (`numComps = 1`). -/
theorem ringC4Map_numComps (m : ℕ) (hm : 2 ≤ m) :
    (ringC4Map m hm).numComps = 1 := by
  let M := (ringC4Map m hm).toCombMap
  let z0 : Fin (2 * m) := ⟨0, by omega⟩
  let root : RingC4Dart m := (z0, 20)
  have hall : ∀ x : RingC4Dart m, M.compRel root x := by
    have h_inn : ∀ i : Fin (2 * m), M.compRel root (i, 20) := fun i =>
      M.compRel_of_sameCycle_σ (ringVertOf_sameCycle_rep hm (i, 20))
    have h_a : ∀ i : Fin (2 * m), M.compRel root (i, 0) := fun i =>
      Relation.EqvGen.trans _ _ _ (h_inn i) (M.compRel_α (i, 20))
    have h_b : ∀ i : Fin (2 * m), M.compRel root (i, 8) := fun i =>
      Relation.EqvGen.trans _ _ _
        (M.compRel_of_sameCycle_σ (ringVertOf_sameCycle_rep hm (i, 21)))
        (M.compRel_α (i, 21))
    have h_f : ∀ i : Fin (2 * m), M.compRel root (i, 16) := fun i =>
      Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.trans _ _ _ (h_a i)
          (M.compRel_of_sameCycle_σ (ringVertOf_sameCycle_rep hm (i, 6))))
        (M.compRel_α (i, 6))
    have h_d : ∀ i : Fin (2 * m), M.compRel root (i, 12) := fun i =>
      Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.trans _ _ _
          (Relation.EqvGen.trans _ _ _ (h_a i)
            (M.compRel_of_sameCycle_σ (ringVertOf_sameCycle_rep hm (i, 5))))
          (M.compRel_α (i, 5)))
        (Relation.EqvGen.symm _ _ (M.compRel_of_sameCycle_σ (ringVertOf_sameCycle_rep hm (i, 15))))
    have h_out : M.compRel root (z0, 22) :=
      Relation.EqvGen.trans _ _ _
        (Relation.EqvGen.trans _ _ _ (h_a z0)
          (M.compRel_of_sameCycle_σ (ringVertOf_sameCycle_rep hm (z0, 4))))
        (M.compRel_α (z0, 4))
    intro x
    have hrep : M.compRel root (ringRep hm (ringVertOf x)) := by
      cases hv : ringVertOf x with
      | inl p =>
        rcases p with ⟨i, c⟩
        fin_cases c
        · exact h_a i
        · exact h_b i
        · exact h_d i
        · exact h_f i
      | inr c =>
        fin_cases c
        · exact Relation.EqvGen.refl root
        · exact h_out
    exact Relation.EqvGen.trans _ _ _ hrep
      (M.compRel_of_sameCycle_σ (ringVertOf_sameCycle_rep hm x))
  have heq : M.Comp ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => M.compOf root
      left_inv := fun c => Quotient.inductionOn c fun x =>
        M.compOf_eq_iff.mpr (hall x)
      right_inv := fun _ => rfl }
  unfold CombMap.numComps
  rw [Fintype.card_congr heq, Fintype.card_unit]

/-- **`RingC4(2 * m)` is planar (genus `0`):** `V - E + F = (8m + 2) - 24m + 16m = 2 = 2 * C`. -/
theorem ringC4Map_isPlanar (m : ℕ) (hm : 2 ≤ m) :
    (ringC4Map m hm).IsPlanarMap := by
  unfold CombMap.IsPlanarMap CombMap.eulerChar
  rw [ringC4Map_numVertices m hm, ringC4Map_numEdges m hm, ringC4Map_numFaces m hm,
    ringC4Map_numComps m hm]
  omega

/-- Canonical proper 3-coloring of `RingC4(2 * m)` viewed as a `4`-coloring (`V_3 = ∅`). -/
def ringC4VertCol {m : ℕ} : RingC4Vert m → Fin 4
  | Sum.inl (_, c) =>
      match c.1 with
      | 0 => 0
      | 1 => 1
      | 2 => 1
      | _ => 2
  | Sum.inr _ => 2

/-- Proper `4`-coloring (using only colors `0, 1, 2`) on `(ringC4Map m hm).Vertex`. -/
def ringC4Col (m : ℕ) (hm : 2 ≤ m) (v : (ringC4Map m hm).Vertex) : Fin 4 :=
  ringC4VertCol (ringC4VertEquiv hm v)

lemma ringC4Col_proper (m : ℕ) (hm : 2 ≤ m) (d : RingC4Dart m) :
    ringC4Col m hm ((ringC4Map m hm).vertOf d) ≠
    ringC4Col m hm ((ringC4Map m hm).vertOf ((ringC4Map m hm).α d)) := by
  change ringC4VertCol (ringVertOf d) ≠ ringC4VertCol (ringVertOf (ringαFun hm d))
  rcases d with ⟨i, t⟩
  fin_cases t <;> simp [ringC4VertCol, ringVertOf, ringαFun]

lemma ringC4Col_ne_three (m : ℕ) (hm : 2 ≤ m) (v : (ringC4Map m hm).Vertex) :
    ringC4Col m hm v ≠ 3 := by
  unfold ringC4Col
  rcases ringC4VertEquiv hm v with ⟨_, c⟩ | _
  · fin_cases c <;> simp [ringC4VertCol]
  · simp [ringC4VertCol]

/-- Helper: a nonempty list of forward darts whose tails are pairwise distinct and satisfy
`tgt L[k] = src L[(k + 1) % L.length]` defines a simple primal directed cycle (`IsSimpleDicycle`). -/
private lemma isSimpleDicycle_of_nodup_cycle {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) (L : List M.FwdDarts) (hne : L ≠ [])
    (hnd : (L.map M.src).Nodup)
    (hstep : ∀ k : Fin L.length,
      M.tgt (L[k.1]'k.2) = M.src (L[(k.1 + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hne)))) :
    M.IsSimpleDicycle L.toFinset := by
  have hlen : 0 < L.length := List.length_pos_of_ne_nil hne
  have hsrc_inj : ∀ i j : Fin L.length, M.src (L[i.1]'i.2) = M.src (L[j.1]'j.2) → i = j := by
    intro i j hij
    have hmap := List.nodup_iff_injective_getElem.mp hnd
    have hlen_map : (L.map M.src).length = L.length := List.length_map M.src
    have hfin := hmap (a₁ := ⟨i.1, hlen_map.symm ▸ i.2⟩) (a₂ := ⟨j.1, hlen_map.symm ▸ j.2⟩)
      (by simpa [List.getElem_map] using hij)
    exact Fin.ext (congrArg (Fin.val (n := (L.map M.src).length)) hfin)
  have hmem_iff : ∀ e : M.FwdDarts, e ∈ L.toFinset ↔ ∃ k : Fin L.length, L[k.1]'k.2 = e := fun e => by
    rw [List.mem_toFinset, List.mem_iff_getElem]
    exact ⟨fun ⟨k, hk, h⟩ => ⟨⟨k, hk⟩, h⟩, fun ⟨k, h⟩ => ⟨k.1, k.2, h⟩⟩
  have hout_at : ∀ k : Fin L.length,
      L.toFinset.filter (fun e => M.src e = M.src (L[k.1]'k.2)) = {L[k.1]'k.2} := by
    intro k
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton, hmem_iff]
    constructor
    · rintro ⟨⟨j, rfl⟩, hs⟩
      rw [hsrc_inj j k hs]
    · rintro rfl
      exact ⟨⟨k, rfl⟩, rfl⟩
  have hin_at : ∀ k : Fin L.length,
      L.toFinset.filter (fun e => M.tgt e = M.src (L[k.1]'k.2)) =
        {L[(k.1 + L.length - 1) % L.length]'(Nat.mod_lt _ hlen)} := by
    intro k
    let kp : Fin L.length := ⟨(k.1 + L.length - 1) % L.length, Nat.mod_lt _ hlen⟩
    have hkp_next : (kp.1 + 1) % L.length = k.1 := by
      dsimp only [kp]
      have hk := k.2
      by_cases h0 : k.1 = 0
      · rw [h0, show (0 + L.length - 1) % L.length = L.length - 1 by
            rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega),
          show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
      · rw [show k.1 + L.length - 1 = (k.1 - 1) + L.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (show k.1 - 1 < L.length by omega),
          show k.1 - 1 + 1 = k.1 by omega, Nat.mod_eq_of_lt hk]
    have hkp_tgt : M.tgt (L[kp.1]'kp.2) = M.src (L[k.1]'k.2) := by
      have h := hstep kp
      simpa [hkp_next] using h
    ext e
    simp only [Finset.mem_filter, Finset.mem_singleton, hmem_iff]
    constructor
    · rintro ⟨⟨j, rfl⟩, ht⟩
      have hnext_eq : (⟨(j.1 + 1) % L.length, Nat.mod_lt _ hlen⟩ : Fin L.length) = k :=
        hsrc_inj _ k ((hstep j).symm.trans ht)
      have hj_eq : j = kp := by
        apply Fin.ext
        have hval := congrArg Fin.val hnext_eq
        dsimp only [kp] at hval ⊢
        have hj := j.2
        by_cases hlast : j.1 + 1 = L.length
        · rw [hlast, Nat.mod_self] at hval
          rw [← hval, show 0 + L.length - 1 = L.length - 1 by omega, Nat.mod_eq_of_lt (by omega)]
          omega
        · rw [Nat.mod_eq_of_lt (by omega)] at hval
          rw [← hval, show j.1 + 1 + L.length - 1 = j.1 + L.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hj]
      rw [hj_eq]
    · rintro rfl
      exact ⟨⟨kp, rfl⟩, hkp_tgt⟩
  have hdeg_eq : ∀ v : M.Vertex, M.outDegC L.toFinset v = M.inDegC L.toFinset v := by
    intro v
    by_cases hv : ∃ k : Fin L.length, M.src (L[k.1]'k.2) = v
    · obtain ⟨k, rfl⟩ := hv
      unfold OrientedCombMap.outDegC OrientedCombMap.inDegC
      rw [hout_at k, hin_at k, Finset.card_singleton, Finset.card_singleton]
    · push Not at hv
      have ho0 : L.toFinset.filter (fun e => M.src e = v) = ∅ := by
        ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, hmem_iff]
        rintro ⟨⟨k, rfl⟩, hk⟩; exact hv k hk
      have hi0 : L.toFinset.filter (fun e => M.tgt e = v) = ∅ := by
        ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, hmem_iff]
        rintro ⟨⟨k, rfl⟩, hk⟩
        exact hv ⟨(k.1 + 1) % L.length, Nat.mod_lt _ hlen⟩ ((hstep k).symm.trans hk)
      unfold OrientedCombMap.outDegC OrientedCombMap.inDegC
      rw [ho0, hi0]
  have hdicyc : M.IsDicycle L.toFinset :=
    ⟨⟨L[0]'hlen, (hmem_iff _).mpr ⟨⟨0, hlen⟩, rfl⟩⟩, hdeg_eq⟩
  have hout1 : ∀ v : M.Vertex, M.outDegC L.toFinset v ≤ 1 := by
    intro v
    by_cases hv : ∃ k : Fin L.length, M.src (L[k.1]'k.2) = v
    · obtain ⟨k, rfl⟩ := hv
      unfold OrientedCombMap.outDegC; rw [hout_at k, Finset.card_singleton]
    · push Not at hv
      have ho0 : L.toFinset.filter (fun e => M.src e = v) = ∅ := by
        ext e; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, hmem_iff]
        rintro ⟨⟨k, rfl⟩, hk⟩; exact hv k hk
      unfold OrientedCombMap.outDegC; rw [ho0, Finset.card_empty]; omega
  refine ⟨hdicyc, hout1, fun C' hsub hC' => ?_⟩
  obtain ⟨e₀, he₀⟩ := hC'.1
  obtain ⟨k₀, rfl⟩ := (hmem_iff e₀).mp (hsub he₀)
  have hreach : ∀ r : ℕ, L[(k₀.1 + r) % L.length]'(Nat.mod_lt _ hlen) ∈ C' := by
    intro r
    induction r with
    | zero =>
      convert he₀ using 2
      rw [Nat.add_zero, Nat.mod_eq_of_lt k₀.2]
    | succ r ih =>
      let kr : Fin L.length := ⟨(k₀.1 + r) % L.length, Nat.mod_lt _ hlen⟩
      let kn : Fin L.length := ⟨(k₀.1 + (r + 1)) % L.length, Nat.mod_lt _ hlen⟩
      have htgt : M.tgt (L[kr.1]'kr.2) = M.src (L[kn.1]'kn.2) := by
        have h := hstep kr
        have hmod : ((k₀.1 + r) % L.length + 1) % L.length = (k₀.1 + (r + 1)) % L.length := by
          rw [Nat.mod_add_mod, Nat.add_assoc]
        simpa [kr, kn, hmod] using h
      have hin : 0 < M.inDegC C' (M.src (L[kn.1]'kn.2)) :=
        Finset.card_pos.mpr ⟨L[kr.1]'kr.2, Finset.mem_filter.mpr ⟨ih, htgt⟩⟩
      have hout : 0 < M.outDegC C' (M.src (L[kn.1]'kn.2)) := by rw [hC'.2]; exact hin
      obtain ⟨e', he'⟩ := Finset.card_pos.mp hout
      obtain ⟨he'C', he'src⟩ := Finset.mem_filter.mp he'
      have he'_in : e' ∈ L.toFinset.filter (fun e => M.src e = M.src (L[kn.1]'kn.2)) :=
        Finset.mem_filter.mpr ⟨hsub he'C', he'src⟩
      rw [hout_at kn, Finset.mem_singleton] at he'_in
      rwa [← he'_in]
  refine Finset.Subset.antisymm hsub fun e he => ?_
  obtain ⟨j, rfl⟩ := (hmem_iff e).mp he
  have hr := hreach ((j.1 + L.length - k₀.1) % L.length)
  have hj_eq : (k₀.1 + (j.1 + L.length - k₀.1) % L.length) % L.length = j.1 := by
    have hk0 := k₀.2; have hj := j.2
    rw [Nat.add_mod_mod, show k₀.1 + (j.1 + L.length - k₀.1) = j.1 + L.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  simpa [hj_eq] using hr

/-- Bichromatic feedback arc set predicate for a color pair `(c₁, c₂)` of an oriented combinatorial
map `M`: `F` hits every simple primal directed cycle whose vertices lie inside colors `{c₁, c₂}`. -/
def IsBichromFAS {D : Type*} [Fintype D] [DecidableEq D]
    (M : OrientedCombMap D) (col : M.Vertex → Fin 4) (c₁ c₂ : Fin 4)
    (F : Finset M.FwdDarts) : Prop :=
  ∀ C : Finset M.FwdDarts, M.IsSimpleDicycle C →
    (∀ e ∈ C, (col (M.src e) = c₁ ∨ col (M.src e) = c₂) ∧
              (col (M.tgt e) = c₁ ∨ col (M.tgt e) = c₂)) →
    (F ∩ C).Nonempty

/-- Pigeonhole lower bound: any set hitting `|I|` pairwise disjoint sets has cardinality `≥ |I|`. -/
private lemma card_ge_of_hit_disjoint_family {α ι : Type*} [Fintype ι] [DecidableEq α]
    (F : Finset α) (C : ι → Finset α)
    (hdisj : ∀ i j : ι, i ≠ j → Disjoint (C i) (C j))
    (hhit : ∀ i : ι, (F ∩ C i).Nonempty) :
    Fintype.card ι ≤ F.card := by
  choose f hf using hhit
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have hi := (Finset.mem_inter.mp (hf i)).2
    have hj := (Finset.mem_inter.mp (hf j)).2
    exact Finset.disjoint_left.mp (hdisj i j hne) hi (hij ▸ hj)
  have hsub : Finset.univ.image f ⊆ F := fun x hx => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_inter.mp (hf i)).1
  calc Fintype.card ι = (Finset.univ.image f).card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ F.card := Finset.card_le_card hsub

/-- **Helium B6 Theorem 2.2 (`RingC4(2 * m)` Refutation of the Naive 4-Color Uniform Bound):**
For every integer `m ≥ 2` (`k := 2 * m ≥ 4`, `n := 4 * k + 2 = 8 * m + 2`), `RingC4(2 * m)` is a
connected simple planar oriented triangulation (`V = 8m + 2`, `E = 24m`, `F = 16m`, `C = 1`,
`IsPlanarMap`, `IsSimpleMap`) with a proper `3`-coloring `ringC4Col m hm` (viewed as a `4`-coloring
with `V_3 = ∅`), whose `24 * m` arcs partition into `5 * m` pairwise arc-disjoint bichromatic simple
directed cycles (`2m` `C₄`s in `(0,1)`, `2m` `C₄`s in `(0,2)`, and `m` `C₈`s in `(1,2)`).
Consequently, for **every** choice of bichromatic feedback arc sets `F₀₁, F₀₂, F₁₂`:
1. `2 * m ≤ F₀₁.card`, `2 * m ≤ F₀₂.card`, `m ≤ F₁₂.card`.
2. Under uniform vertex weight `1 / n`, the total bichromatic cycle-packing density
   `P := (F₀₁.card + F₀₂.card + F₁₂.card) / n` satisfies `P ≥ 5 * (2m) / (8 * (2m) + 4)` and the
   4-cycle density `Q₄ := (F₀₁.card + F₀₂.card) / n` satisfies `Q₄ ≥ (2m) / (2 * (2m) + 1) > 3 / 10`.
3. For every `m ≥ 7` (`k = 2m ≥ 14`, `n = 8m + 2 ≥ 58`): `P > 3 / 5` and `(3 - P) / 6 < 2 / 5`,
   strictly refuting the naive 4-color uniform inequality `(3 - P) / 6 ≥ 2 / 5`! -/
theorem ringC4_refutes_two_color_uniform (m : ℕ) (hm : 2 ≤ m) :
    let M := ringC4Map m hm
    M.IsPlanarMap ∧ M.IsSimpleMap ∧
    M.numVertices = 8 * m + 2 ∧ M.numEdges = 24 * m ∧ M.numFaces = 16 * m ∧ M.numComps = 1 ∧
    (∀ d, ringC4Col m hm (M.vertOf d) ≠ ringC4Col m hm (M.vertOf (M.α d))) ∧
    (∀ v, ringC4Col m hm v ≠ 3) ∧
    (∀ F₀₁ F₀₂ F₁₂ : Finset M.FwdDarts,
      IsBichromFAS M (ringC4Col m hm) 0 1 F₀₁ →
      IsBichromFAS M (ringC4Col m hm) 0 2 F₀₂ →
      IsBichromFAS M (ringC4Col m hm) 1 2 F₁₂ →
      2 * m ≤ F₀₁.card ∧ 2 * m ≤ F₀₂.card ∧ m ≤ F₁₂.card ∧
      let n : ℝ := (M.numVertices : ℝ)
      let P : ℝ := ((F₀₁.card + F₀₂.card + F₁₂.card : ℕ) : ℝ) / n
      let Q₄ : ℝ := ((F₀₁.card + F₀₂.card : ℕ) : ℝ) / n
      (5 * (2 * m : ℝ)) / (8 * (2 * m : ℝ) + 4) ≤ P ∧
      (2 * m : ℝ) / (2 * (2 * m : ℝ) + 1) ≤ Q₄ ∧
      (3 / 10 : ℝ) < Q₄ ∧
      (7 ≤ m → (3 / 5 : ℝ) < P ∧ (3 - P) / 6 < 2 / 5)) := by
  intro M
  refine ⟨ringC4Map_isPlanar m hm, ringC4Map_isSimple m hm,
    ringC4Map_numVertices m hm, ringC4Map_numEdges m hm, ringC4Map_numFaces m hm,
    ringC4Map_numComps m hm, ringC4Col_proper m hm, ringC4Col_ne_three m hm, ?_⟩
  intro F₀₁ F₀₂ F₁₂ hF01 hF02 hF12
  have hvert_eq : ∀ x y : RingC4Dart m, ringVertOf x = ringVertOf y → M.vertOf x = M.vertOf y :=
    fun x y h => (ringC4VertEquiv hm).injective h
  have hcol_of : ∀ x : RingC4Dart m, ringC4Col m hm (M.vertOf x) = ringC4VertCol (ringVertOf x) :=
    fun _ => rfl
  have hnodup_of_vert : ∀ L : List M.FwdDarts,
      (L.map fun e => ringVertOf e.1).Nodup → (L.map M.src).Nodup := by
    intro L hL
    have hcomp : L.map (fun e => ringVertOf e.1) = (L.map M.src).map (ringC4VertEquiv hm) := by
      rw [List.map_map]; rfl
    rw [hcomp] at hL
    exact (List.nodup_map_iff (ringC4VertEquiv hm).injective).mp hL
  -- **Family 1:** `2 * m` pairwise disjoint `(0, 1)` directed 4-cycles `a_i → b_i → a_{i+1} → d_i → a_i`.
  let L01 : Fin (2 * m) → List M.FwdDarts := fun i =>
    [⟨(i, 7), rfl⟩, ⟨(i, 11), rfl⟩, ⟨(ringStepP hm i, 3), rfl⟩, ⟨(i, 15), rfl⟩]
  have hC01_simple : ∀ i : Fin (2 * m), M.IsSimpleDicycle (L01 i).toFinset := by
    intro i
    refine isSimpleDicycle_of_nodup_cycle M (L01 i) (by simp [L01]) ?_ ?_
    · apply hnodup_of_vert
      have hne_ip : ringStepP hm i ≠ i := ringStepP_ne_self hm i
      simp [L01, ringVertOf, hne_ip.symm]
    · intro k
      fin_cases k
      · exact hvert_eq _ _ (by simp [L01, M, ringC4Map, ringαFun, ringVertOf])
      · exact hvert_eq _ _ (by simp [L01, M, ringC4Map, ringαFun, ringVertOf])
      · exact hvert_eq _ _ (by simp [L01, M, ringC4Map, ringαFun, ringVertOf, ringStepM_stepP])
      · exact hvert_eq _ _ (by simp [L01, M, ringC4Map, ringαFun, ringVertOf])
  have hC01_col : ∀ i : Fin (2 * m), ∀ e ∈ (L01 i).toFinset,
      (ringC4Col m hm (M.src e) = 0 ∨ ringC4Col m hm (M.src e) = 1) ∧
      (ringC4Col m hm (M.tgt e) = 0 ∨ ringC4Col m hm (M.tgt e) = 1) := by
    intro i e he
    simp only [L01, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl <;>
      (simp only [OrientedCombMap.src, OrientedCombMap.tgt, hcol_of];
       simp [M, ringC4Map, ringαFun, ringVertOf, ringC4VertCol])
  have hC01_disj : ∀ i j : Fin (2 * m), i ≠ j → Disjoint (L01 i).toFinset (L01 j).toFinset := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun e hi hj => ?_
    simp only [L01, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with h | h | h | h
    all_goals first
      | exact hij (congrArg (fun x : M.FwdDarts => x.1.1) h)
      | exact hij (ringStepP_inj hm (congrArg (fun x : M.FwdDarts => x.1.1) h))
      | (have hs := congrArg (fun x : M.FwdDarts => x.1.2) h; dsimp only at hs; exact absurd hs (by decide))
  have hF01_lb : 2 * m ≤ F₀₁.card := by
    simpa [Fintype.card_fin] using
      card_ge_of_hit_disjoint_family F₀₁ (fun i => (L01 i).toFinset) hC01_disj
        (fun i => hF01 _ (hC01_simple i) (hC01_col i))
  -- **Family 2:** `2 * m` pairwise disjoint `(0, 2)` directed 4-cycles `a_i → f_i → a_{i+1} → hub_i → a_i`.
  let L02 : Fin (2 * m) → List M.FwdDarts := fun i =>
    if hev : (i.1 % 2 == 0) = true then
      [⟨(i, 6), rfl⟩, ⟨(i, 18), rfl⟩,
       ⟨(ringStepP hm i, 0), by change !((ringStepP hm i).1 % 2 == 0) = true; rw [ringStepP_parity hm i, hev]; rfl⟩,
       ⟨(i, 20), hev⟩]
    else
      [⟨(i, 6), rfl⟩, ⟨(i, 18), rfl⟩,
       ⟨(ringStepP hm i, 4), by change ((ringStepP hm i).1 % 2 == 0) = true; rw [ringStepP_parity hm i, Bool.eq_false_iff.mpr hev]; rfl⟩,
       ⟨(i, 22), by change !(i.1 % 2 == 0) = true; rw [Bool.eq_false_iff.mpr hev]; rfl⟩]
  have hC02_simple : ∀ i : Fin (2 * m), M.IsSimpleDicycle (L02 i).toFinset := by
    intro i
    have hne_ip : ringStepP hm i ≠ i := ringStepP_ne_self hm i
    by_cases hev : (i.1 % 2 == 0) = true
    · rw [show L02 i = [⟨(i, 6), rfl⟩, ⟨(i, 18), rfl⟩,
          ⟨(ringStepP hm i, 0), by change !((ringStepP hm i).1 % 2 == 0) = true; rw [ringStepP_parity hm i, hev]; rfl⟩,
          ⟨(i, 20), hev⟩] from dite_eq_left hev]
      refine isSimpleDicycle_of_nodup_cycle M _ (by simp) ?_ ?_
      · apply hnodup_of_vert; simp [ringVertOf, hne_ip.symm]
      · intro k
        fin_cases k <;> exact hvert_eq _ _ (by simp [M, ringC4Map, ringαFun, ringVertOf])
    · rw [show L02 i = [⟨(i, 6), rfl⟩, ⟨(i, 18), rfl⟩,
          ⟨(ringStepP hm i, 4), by change ((ringStepP hm i).1 % 2 == 0) = true; rw [ringStepP_parity hm i, Bool.eq_false_iff.mpr hev]; rfl⟩,
          ⟨(i, 22), by change !(i.1 % 2 == 0) = true; rw [Bool.eq_false_iff.mpr hev]; rfl⟩] from dite_eq_right hev]
      refine isSimpleDicycle_of_nodup_cycle M _ (by simp) ?_ ?_
      · apply hnodup_of_vert; simp [ringVertOf, hne_ip.symm]
      · intro k
        fin_cases k <;> exact hvert_eq _ _ (by simp [M, ringC4Map, ringαFun, ringVertOf])
  have hC02_col : ∀ i : Fin (2 * m), ∀ e ∈ (L02 i).toFinset,
      (ringC4Col m hm (M.src e) = 0 ∨ ringC4Col m hm (M.src e) = 2) ∧
      (ringC4Col m hm (M.tgt e) = 0 ∨ ringC4Col m hm (M.tgt e) = 2) := by
    intro i e he
    by_cases hev : (i.1 % 2 == 0) = true
    · rw [show L02 i = [⟨(i, 6), rfl⟩, ⟨(i, 18), rfl⟩,
          ⟨(ringStepP hm i, 0), by change !((ringStepP hm i).1 % 2 == 0) = true; rw [ringStepP_parity hm i, hev]; rfl⟩,
          ⟨(i, 20), hev⟩] from dite_eq_left hev] at he
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        (simp only [OrientedCombMap.src, OrientedCombMap.tgt, hcol_of];
         simp [M, ringC4Map, ringαFun, ringVertOf, ringC4VertCol])
    · rw [show L02 i = [⟨(i, 6), rfl⟩, ⟨(i, 18), rfl⟩,
          ⟨(ringStepP hm i, 4), by change ((ringStepP hm i).1 % 2 == 0) = true; rw [ringStepP_parity hm i, Bool.eq_false_iff.mpr hev]; rfl⟩,
          ⟨(i, 22), by change !(i.1 % 2 == 0) = true; rw [Bool.eq_false_iff.mpr hev]; rfl⟩] from dite_eq_right hev] at he
      simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        (simp only [OrientedCombMap.src, OrientedCombMap.tgt, hcol_of];
         simp [M, ringC4Map, ringαFun, ringVertOf, ringC4VertCol])
  have hC02_disj : ∀ i j : Fin (2 * m), i ≠ j → Disjoint (L02 i).toFinset (L02 j).toFinset := by
    intro i j hij
    refine Finset.disjoint_left.mpr fun e hi hj => ?_
    have htag : ∀ (k : Fin (2 * m)), e ∈ (L02 k).toFinset →
        (e.1 = (k, 6) ∨ e.1 = (k, 18) ∨ e.1 = (k, 20) ∨ e.1 = (k, 22) ∨
         e.1 = (ringStepP hm k, 0) ∨ e.1 = (ringStepP hm k, 4)) := by
      intro k hk
      by_cases hev : (k.1 % 2 == 0) = true
      · rw [show L02 k = [⟨(k, 6), rfl⟩, ⟨(k, 18), rfl⟩,
            ⟨(ringStepP hm k, 0), by change !((ringStepP hm k).1 % 2 == 0) = true; rw [ringStepP_parity hm k, hev]; rfl⟩,
            ⟨(k, 20), hev⟩] from dite_eq_left hev] at hk
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> simp
      · rw [show L02 k = [⟨(k, 6), rfl⟩, ⟨(k, 18), rfl⟩,
            ⟨(ringStepP hm k, 4), by change ((ringStepP hm k).1 % 2 == 0) = true; rw [ringStepP_parity hm k, Bool.eq_false_iff.mpr hev]; rfl⟩,
            ⟨(k, 22), by change !(k.1 % 2 == 0) = true; rw [Bool.eq_false_iff.mpr hev]; rfl⟩] from dite_eq_right hev] at hk
        simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl <;> simp
    have hki := htag i hi
    have hkj := htag j hj
    rcases hki with h1 | h1 | h1 | h1 | h1 | h1 <;>
      rcases hkj with h2 | h2 | h2 | h2 | h2 | h2 <;>
      have heq := h1.symm.trans h2
    all_goals first
      | exact hij (congrArg Prod.fst heq)
      | exact hij (ringStepP_inj hm (congrArg Prod.fst heq))
      | (have hs := congrArg Prod.snd heq; dsimp only at hs; exact absurd hs (by decide))
  have hF02_lb : 2 * m ≤ F₀₂.card := by
    simpa [Fintype.card_fin] using
      card_ge_of_hit_disjoint_family F₀₂ (fun i => (L02 i).toFinset) hC02_disj
        (fun i => hF02 _ (hC02_simple i) (hC02_col i))
  -- **Family 3:** `m` pairwise disjoint `(1, 2)` directed 8-cycles for `j : Fin m` (`i₁ = 2j, i₂ = 2j+1`).
  let idxE : Fin m → Fin (2 * m) := fun j => ⟨2 * j.1, by omega⟩
  let idxO : Fin m → Fin (2 * m) := fun j => ⟨2 * j.1 + 1, by omega⟩
  have hE_ev : ∀ j : Fin m, ((idxE j).1 % 2 == 0) = true := fun j => by
    dsimp only [idxE]; simp
  have hO_od : ∀ j : Fin m, (!((idxO j).1 % 2 == 0)) = true := fun j => by
    dsimp only [idxO]
    have : (2 * j.1 + 1) % 2 = 1 := by omega
    simp [this]
  let L12 : Fin m → List M.FwdDarts := fun j =>
    [⟨(idxE j, 10), hE_ev j⟩, ⟨(idxE j, 17), hE_ev j⟩,
     ⟨(idxE j, 12), hE_ev j⟩, ⟨(idxO j, 23), hO_od j⟩,
     ⟨(idxO j, 14), hO_od j⟩, ⟨(idxO j, 19), hO_od j⟩,
     ⟨(idxO j, 8), hO_od j⟩,  ⟨(idxE j, 21), hE_ev j⟩]
  have hC12_simple : ∀ j : Fin m, M.IsSimpleDicycle (L12 j).toFinset := by
    intro j
    have hEO : idxE j ≠ idxO j := fun h => by
      have := congrArg Fin.val h; dsimp only [idxE, idxO] at this; omega
    refine isSimpleDicycle_of_nodup_cycle M (L12 j) (by simp [L12]) ?_ ?_
    · apply hnodup_of_vert; simp [L12, ringVertOf, hEO]
    · intro k
      fin_cases k <;> exact hvert_eq _ _ (by simp [L12, M, ringC4Map, ringαFun, ringVertOf])
  have hC12_col : ∀ j : Fin m, ∀ e ∈ (L12 j).toFinset,
      (ringC4Col m hm (M.src e) = 1 ∨ ringC4Col m hm (M.src e) = 2) ∧
      (ringC4Col m hm (M.tgt e) = 1 ∨ ringC4Col m hm (M.tgt e) = 2) := by
    intro j e he
    simp only [L12, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [OrientedCombMap.src, OrientedCombMap.tgt, hcol_of];
       simp [M, ringC4Map, ringαFun, ringVertOf, ringC4VertCol])
  have hC12_disj : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → Disjoint (L12 j₁).toFinset (L12 j₂).toFinset := by
    intro j₁ j₂ hne
    refine Finset.disjoint_left.mpr fun e h1 h2 => ?_
    have hdiv : ∀ (j : Fin m), e ∈ (L12 j).toFinset → e.1.1.1 / 2 = j.1 := by
      intro j hj
      simp only [L12, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        dsimp only [idxE, idxO] <;> omega
    exact hne (Fin.ext ((hdiv j₁ h1).symm.trans (hdiv j₂ h2)))
  have hF12_lb : m ≤ F₁₂.card := by
    simpa [Fintype.card_fin] using
      card_ge_of_hit_disjoint_family F₁₂ (fun j => (L12 j).toFinset) hC12_disj
        (fun j => hF12 _ (hC12_simple j) (hC12_col j))
  -- Combine exact rational inequalities!
  refine ⟨hF01_lb, hF02_lb, hF12_lb, ?_⟩
  intro n P Q₄
  have hn_eq : n = 8 * (m : ℝ) + 2 := by
    dsimp only [n]; rw [ringC4Map_numVertices m hm]; push_cast; ring
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hsum5 : 5 * (m : ℝ) ≤ ((F₀₁.card + F₀₂.card + F₁₂.card : ℕ) : ℝ) := by
    exact_mod_cast (show 5 * m ≤ F₀₁.card + F₀₂.card + F₁₂.card by omega)
  have hsum4 : 4 * (m : ℝ) ≤ ((F₀₁.card + F₀₂.card : ℕ) : ℝ) := by
    exact_mod_cast (show 4 * m ≤ F₀₁.card + F₀₂.card by omega)
  have hP_lb : (5 * (2 * m : ℝ)) / (8 * (2 * m : ℝ) + 4) ≤ P := by
    dsimp only [P]
    rw [hn_eq, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hQ4_lb : (2 * m : ℝ) / (2 * (2 * m : ℝ) + 1) ≤ Q₄ := by
    dsimp only [Q₄]
    rw [hn_eq, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hQ4_gt : (3 / 10 : ℝ) < Q₄ := by
    have h1 : (3 / 10 : ℝ) < (2 * m : ℝ) / (2 * (2 * m : ℝ) + 1) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    exact h1.trans_le hQ4_lb
  refine ⟨hP_lb, hQ4_lb, hQ4_gt, fun hm7 => ?_⟩
  have hm_ge7 : (7 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm7
  have hP_gt : (3 / 5 : ℝ) < P := by
    have h1 : (3 / 5 : ℝ) < (5 * (2 * m : ℝ)) / (8 * (2 * m : ℝ) + 4) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    exact h1.trans_le hP_lb
  exact ⟨hP_gt, by linarith⟩

/-- **Explicit `k = 14, n = 58` Refutation Witness (`RingC4(14)`):**
On the `58`-vertex genus-0 simple 3-colorable planar triangulation `RingC4(14)`, every choice of
bichromatic feedback arc sets satisfies `35 / 58 ≤ P` and `(3 - P) / 6 ≤ 139 / 348 < 2 / 5`. -/
theorem ringC4_14_explicit_witness :
    let M := ringC4Map 7 (by decide)
    M.IsPlanarMap ∧ M.IsSimpleMap ∧ M.numVertices = 58 ∧
    ∀ F₀₁ F₀₂ F₁₂ : Finset M.FwdDarts,
      IsBichromFAS M (ringC4Col 7 (by decide)) 0 1 F₀₁ →
      IsBichromFAS M (ringC4Col 7 (by decide)) 0 2 F₀₂ →
      IsBichromFAS M (ringC4Col 7 (by decide)) 1 2 F₁₂ →
      let P : ℝ := ((F₀₁.card + F₀₂.card + F₁₂.card : ℕ) : ℝ) / (M.numVertices : ℝ)
      (35 / 58 : ℝ) ≤ P ∧ (3 - P) / 6 ≤ 139 / 348 ∧ (3 - P) / 6 < 2 / 5 := by
  have h := ringC4_refutes_two_color_uniform 7 (by decide)
  refine ⟨h.1, h.2.1, by simpa using h.2.2.1, fun F₀₁ F₀₂ F₁₂ h1 h2 h3 => ?_⟩
  have hF := h.2.2.2.2.2.2.2.2 F₀₁ F₀₂ F₁₂ h1 h2 h3
  have h58 : (5 * (2 * ((7 : ℕ) : ℝ))) / (8 * (2 * ((7 : ℕ) : ℝ)) + 4) = 35 / 58 := by norm_num
  have hP : (35 / 58 : ℝ) ≤ ((F₀₁.card + F₀₂.card + F₁₂.card : ℕ) : ℝ) / ((ringC4Map 7 (by decide)).numVertices : ℝ) := by
    rw [← h58]
    exact hF.2.2.2.1
  exact ⟨hP, by linarith, by linarith⟩

end RingC4Refutation

/-! ## Section 5: Sharp Order-`≤ 5` (`7 / 4`) Bound & Order-`6` `QR₇ - 0` Rigidity (`Astra #121 §1.3 #1`) -/

section OrderFiveAndSixVecChiF

open DATG.Core

/-! ### 5.1 Representation Bridge, Induced Monotonicity, List Covers & Dual Witnesses -/

/-- Convert a `HoleRotation.Digraph` to a `Coverage.Digraph`. -/
def toCovDigraph {V : Type*} (D : HoleRotation.Digraph V) : Coverage.Digraph V where
  adj := D.adj
  loopless := D.loopless

/-- Convert a `Coverage.Digraph` to a `HoleRotation.Digraph`. -/
def ofCovDigraph {V : Type*} (D : Coverage.Digraph V) : HoleRotation.Digraph V where
  adj := D.adj
  loopless := D.loopless

/-- Exact equivalence between `HoleRotation.Digraph.IsAcyclic` and `Coverage.Digraph.IsAcyclicSet`. -/
theorem toCovDigraph_isAcyclicSet_iff {V : Type*} (D : HoleRotation.Digraph V) (S : Finset V) :
    (toCovDigraph D).IsAcyclicSet S ↔ D.IsAcyclic S := by
  constructor
  · intro hA v htr
    have hvS : v ∈ S := by
      cases htr with
      | single h => exact h.1
      | tail _ h => exact h.2.1
    exact hA v hvS htr
  · intro hA v _ htr
    exact hA v htr

/-- Exact equivalence between `Coverage.Digraph.HasFracAcyclicCover` and
`HoleRotation.Digraph.HasFracAcyclicCover` for positive `θ`. -/
theorem toCovDigraph_hasFracAcyclicCover_iff {V : Type*} [Fintype V] [DecidableEq V]
    (D : HoleRotation.Digraph V) {θ : ℝ} (hθ : 0 < θ) :
    (toCovDigraph D).HasFracAcyclicCover θ ↔ D.HasFracAcyclicCover θ := by
  constructor
  · rintro ⟨z, hz_nn, hz_ac, hz_sum, hz_cov⟩
    exact ⟨hθ, z, hz_nn, fun S hp => (toCovDigraph_isAcyclicSet_iff D S).mp (hz_ac S hp), hz_sum,
      fun v => by
        have hv := hz_cov v
        dsimp only at hv ⊢
        convert hv using 1
        exact Finset.sum_congr (by ext S; simp) fun _ _ => rfl⟩
  · rintro ⟨_, z, hz_nn, hz_ac, hz_sum, hz_cov⟩
    exact ⟨z, hz_nn, fun S hp => (toCovDigraph_isAcyclicSet_iff D S).mpr (hz_ac S hp), hz_sum,
      fun v => by
        have hv := hz_cov v
        dsimp only at hv ⊢
        convert hv using 1
        exact Finset.sum_congr (by ext S; simp) fun _ _ => rfl⟩

/-- Induced subdigraph monotonicity for `Coverage.Digraph.vecChiF`:
`(D.induce W).vecChiF ≤ D.vecChiF`. -/
theorem vecChiF_induce_le {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (W : Finset V) :
    (D.induce W).vecChiF ≤ D.vecChiF := by
  rw [← (D.induce W).hasFracAcyclicCover_iff_vecChiF_le]
  obtain ⟨z, hz_nn, _, hz_ac, hz_sum, hz_cov⟩ :=
    D.exists_optimal_weightedFracAcyclicCover (p := fun _ => 1) (fun _ => zero_le_one)
  let restrict : Finset V → Finset {v : V // v ∈ W} :=
    fun S => Finset.univ.filter fun x => x.1 ∈ S
  let z' : Finset {v : V // v ∈ W} → ℝ :=
    fun R => ∑ S ∈ Finset.univ.filter (fun S : Finset V => restrict S = R), z S
  refine ⟨z', fun R => Finset.sum_nonneg fun S _ => hz_nn S, ?_, ?_, ?_⟩
  · intro R hpos
    have hex : ∃ S : Finset V, restrict S = R ∧ 0 < z S := by
      by_contra hno; push Not at hno
      have h0 : z' R = 0 := Finset.sum_eq_zero fun S hS =>
        le_antisymm (hno S (Finset.mem_filter.mp hS).2) (hz_nn S)
      linarith
    obtain ⟨S, rfl, hzS⟩ := hex
    have hSA : D.IsAcyclicSet S := hz_ac S hzS
    intro x hx htr
    have hlift : ∀ a b : {v : V // v ∈ W},
        Relation.TransGen (fun u v => u ∈ restrict S ∧ v ∈ restrict S ∧ (D.induce W).adj u v) a b →
        Relation.TransGen (fun u v => u ∈ S ∧ v ∈ S ∧ D.adj u v) a.1 b.1 := by
      intro a b h
      induction h with
      | single hab =>
        exact Relation.TransGen.single
          ⟨(Finset.mem_filter.mp hab.1).2, (Finset.mem_filter.mp hab.2.1).2, hab.2.2⟩
      | tail _ hbc ih =>
        exact ih.tail ⟨(Finset.mem_filter.mp hbc.1).2, (Finset.mem_filter.mp hbc.2.1).2, hbc.2.2⟩
    exact hSA x.1 (Finset.mem_filter.mp hx).2 (hlift x x htr)
  · have htot : ∑ R : Finset {v : V // v ∈ W}, z' R = ∑ S : Finset V, z S := by
      dsimp only [z']
      exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) z
    rw [htot, hz_sum]; rfl
  · intro x
    have hcov_eq : ∑ R ∈ Finset.univ.filter (fun R : Finset {v : V // v ∈ W} => x ∈ R), z' R =
        ∑ S ∈ Finset.univ.filter (fun S : Finset V => x.1 ∈ S), z S := by
      dsimp only [z']
      have hcomm : ∑ R ∈ Finset.univ.filter (fun R : Finset {v : V // v ∈ W} => x ∈ R),
            ∑ S ∈ Finset.univ.filter (fun S : Finset V => restrict S = R), z S =
          ∑ S : Finset V, ∑ R ∈ Finset.univ.filter (fun R => x ∈ R),
            if restrict S = R then z S else 0 := by
        calc _ = ∑ R ∈ Finset.univ.filter (fun R => x ∈ R),
              ∑ S : Finset V, if restrict S = R then z S else 0 :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_filter _ _
          _ = _ := Finset.sum_comm
      rw [hcomm, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ => ?_
      by_cases hxS : x.1 ∈ S
      · have hmem : restrict S ∈ Finset.univ.filter (fun R : Finset {v : V // v ∈ W} => x ∈ R) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxS⟩⟩
        rw [ite_eq_left hxS, Finset.sum_eq_single (restrict S) (fun R _ hne => by simp [hne.symm])
          (fun h => absurd hmem h)]
        simp
      · rw [ite_eq_right hxS]
        refine Finset.sum_eq_zero fun R hR => ?_
        have hne : restrict S ≠ R := fun heq => by
          have : x ∈ restrict S := heq ▸ (Finset.mem_filter.mp hR).2
          exact hxS (Finset.mem_filter.mp this).2
        simp [hne]
    rw [hcov_eq]
    exact hz_cov x.1

/-- Complete any finite oriented graph to a tournament on the same vertex set. -/
theorem exists_tournament_extension {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (hOr : D.IsOriented) :
    ∃ T : Coverage.Digraph V, T.IsTournament ∧ ∀ u v : V, D.adj u v → T.adj u v := by
  let f : V → ℕ := fun v => (Fintype.equivFin V v).1
  let T : Coverage.Digraph V := {
    adj := fun u v => D.adj u v ∨ (¬ D.adj v u ∧ f u < f v)
    loopless := fun v h => h.elim (D.loopless v) (fun h2 => lt_irrefl _ h2.2)
  }
  refine ⟨T, fun u v huv => ?_, fun _ _ h => Or.inl h⟩
  by_cases h1 : D.adj u v
  · exact Or.inl ⟨Or.inl h1, fun h2 => h2.elim (hOr u v h1) (fun h' => h'.1 h1)⟩
  · by_cases h2 : D.adj v u
    · exact Or.inr ⟨Or.inl h2, fun h3 => h3.elim h1 (fun h' => h'.1 h2)⟩
    · have hfne : f u ≠ f v := fun heq => huv ((Fintype.equivFin V).injective (Fin.ext heq))
      rcases lt_or_gt_of_ne hfne with hlt | hgt
      · exact Or.inl ⟨Or.inr ⟨h2, hlt⟩, fun h3 => h3.elim h2 (fun h' => lt_asymm hlt h'.2)⟩
      · exact Or.inr ⟨Or.inr ⟨h1, hgt⟩, fun h3 => h3.elim h1 (fun h' => lt_asymm hgt h'.2)⟩

/-- Construct a fractional acyclic cover (and `vecChiF ≤ θ`) directly from a weighted list of
acyclic vertex subsets (automatically summing duplicate sets). -/
private lemma vecChiF_le_of_weighted_list {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (L : List (ℝ × Finset V)) (θ : ℝ)
    (hL : ∀ p ∈ L, 0 ≤ p.1 ∧ D.IsAcyclicSet p.2)
    (hsum : (L.map Prod.fst).sum ≤ θ)
    (hcov : ∀ v : V, 1 ≤ ((L.filter fun p => v ∈ p.2).map Prod.fst).sum) :
    D.HasFracAcyclicCover θ ∧ D.vecChiF ≤ θ := by
  let z : Finset V → ℝ := fun S => ((L.filter fun p => p.2 = S).map Prod.fst).sum
  have hLsum : ∀ (P : Finset V → Prop) [DecidablePred P],
      ∀ M : List (ℝ × Finset V),
      (∑ S ∈ Finset.univ.filter P, ((M.filter fun p => p.2 = S).map Prod.fst).sum) =
        ((M.filter fun p => P p.2).map Prod.fst).sum := by
    intro P _ M
    induction M with
    | nil => simp
    | cons a t ih =>
      simp only [List.filter_cons]
      have hstep : ∑ S ∈ Finset.univ.filter P,
          (((if decide (a.2 = S) = true then a :: t.filter (fun p => p.2 = S)
             else t.filter (fun p => p.2 = S)).map Prod.fst).sum) =
          (if P a.2 then a.1 else 0) +
          ∑ S ∈ Finset.univ.filter P, ((t.filter fun p => p.2 = S).map Prod.fst).sum := by
        have hpt : ∀ S : Finset V,
            (((if decide (a.2 = S) = true then a :: t.filter (fun p => p.2 = S)
               else t.filter (fun p => p.2 = S)).map Prod.fst).sum) =
            (if a.2 = S then a.1 else 0) + ((t.filter fun p => p.2 = S).map Prod.fst).sum := by
          intro S; by_cases h : a.2 = S <;> simp [h]
        calc _ = ∑ S ∈ Finset.univ.filter P,
              ((if a.2 = S then a.1 else 0) + ((t.filter fun p => p.2 = S).map Prod.fst).sum) :=
              Finset.sum_congr rfl fun S _ => hpt S
          _ = (∑ S ∈ Finset.univ.filter P, if a.2 = S then a.1 else 0) +
              ∑ S ∈ Finset.univ.filter P, ((t.filter fun p => p.2 = S).map Prod.fst).sum :=
              Finset.sum_add_distrib
          _ = (if P a.2 then a.1 else 0) + _ := by
              congr 1
              by_cases hP : P a.2
              · rw [ite_eq_left hP, Finset.sum_eq_single a.2 (fun S _ hne => by simp [hne.symm])
                  (fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩) h)]
                simp
              · rw [ite_eq_right hP]
                exact Finset.sum_eq_zero fun S hS => by
                  have hne : a.2 ≠ S := fun h => hP (h ▸ (Finset.mem_filter.mp hS).2)
                  simp [hne]
      rw [hstep, ih]
      by_cases hP : P a.2 <;> simp [hP]
  have hfac : D.HasFracAcyclicCover θ := by
    refine ⟨z, fun S => List.sum_nonneg fun r hr => ?_, ?_, ?_, ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      exact (hL p (List.mem_filter.mp hp).1).1
    · intro S hpos
      have hex : ∃ p ∈ L, p.2 = S := by
        by_contra hno; push Not at hno
        have hnil : L.filter (fun p => p.2 = S) = [] :=
          List.filter_eq_nil_iff.mpr fun p hp => by simp [hno p hp]
        simp [z, hnil] at hpos
      obtain ⟨p, hpL, hpS⟩ := hex
      exact hpS ▸ (hL p hpL).2
    · have htot := hLsum (fun _ => True) L
      simp only [Finset.filter_true, decide_true, List.filter_true] at htot
      exact htot.le.trans hsum
    · intro v
      have hv := hLsum (fun S => v ∈ S) L
      rw [hv]
      exact hcov v
  exact ⟨hfac, (D.hasFracAcyclicCover_iff_vecChiF_le θ).mp hfac⟩

/-- Rewrite the weight sum of a filtered cover list as a sum of `if`-terms, avoiding `decide`
branching on concrete cover lists. -/
private lemma list_filter_sum_eq {V : Type*} [DecidableEq V]
    (v : V) (L : List (ℝ × Finset V)) :
    ((L.filter fun p => v ∈ p.2).map Prod.fst).sum =
      (L.map fun p => if v ∈ p.2 then p.1 else 0).sum := by
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    by_cases h : v ∈ a.2 <;> simp [h, ih]

/-- Dual weighting lower bound for `vecChiF`: if every acyclic set has `w`-weight `≤ M` (`M > 0`),
then `(∑ v, w v) / M ≤ D.vecChiF`. -/
theorem vecChiF_ge_of_dual_weights {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) {M : ℝ} (hM : 0 < M)
    (hbound : ∀ S : Finset V, D.IsAcyclicSet S → ∑ v ∈ S, w v ≤ M) :
    (∑ v : V, w v) / M ≤ D.vecChiF := by
  obtain ⟨z, hz_nn, _, hz_ac, hz_sum, hz_cov⟩ :=
    D.exists_optimal_weightedFracAcyclicCover (p := fun _ => 1) (fun _ => zero_le_one)
  rw [div_le_iff₀ hM]
  calc ∑ v : V, w v
      ≤ ∑ v : V, w v * (∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), z S) :=
          Finset.sum_le_sum fun v _ => by
            have := mul_le_mul_of_nonneg_left (hz_cov v) (hw v)
            linarith
    _ = ∑ v : V, ∑ S : Finset V, if v ∈ S then w v * z S else 0 :=
          Finset.sum_congr rfl fun v _ => by
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun S _ => by split_ifs <;> ring
    _ = ∑ S : Finset V, ∑ v : V, if v ∈ S then w v * z S else 0 := Finset.sum_comm
    _ = ∑ S : Finset V, (∑ v ∈ S, w v) * z S :=
          Finset.sum_congr rfl fun S _ => by
            rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_mul]
    _ ≤ ∑ S : Finset V, M * z S := Finset.sum_le_sum fun S _ => by
          by_cases hpos : 0 < z S
          · exact mul_le_mul_of_nonneg_right (hbound S (hz_ac S hpos)) hpos.le
          · have hz0 : z S = 0 := le_antisymm (le_of_not_gt hpos) (hz_nn S)
            simp [hz0]
    _ = M * ∑ S : Finset V, z S := (Finset.mul_sum ..).symm
    _ = D.vecChiF * M := by rw [hz_sum, mul_comm]; rfl

/-- Inserting a source preserves `Coverage.Digraph.IsAcyclicSet`. -/
private lemma cov_isAcyclicSet_insert_source {V : Type*} [DecidableEq V]
    {D : Coverage.Digraph V} {A : Finset V} (s : V)
    (hsrc : ∀ u ∈ A, ¬ D.adj u s) (hA : D.IsAcyclicSet A) :
    D.IsAcyclicSet (insert s A) := by
  have hA' : (ofCovDigraph D).IsAcyclic A := (toCovDigraph_isAcyclicSet_iff (ofCovDigraph D) A).mp hA
  exact (toCovDigraph_isAcyclicSet_iff (ofCovDigraph D) (insert s A)).mpr
    (isAcyclic_insert_source (D := ofCovDigraph D) s hsrc hA')

/-- Inserting a sink preserves `Coverage.Digraph.IsAcyclicSet`. -/
private lemma cov_isAcyclicSet_insert_sink {V : Type*} [DecidableEq V]
    {D : Coverage.Digraph V} {A : Finset V} (t : V)
    (hsnk : ∀ u ∈ A, ¬ D.adj t u) (hA : D.IsAcyclicSet A) :
    D.IsAcyclicSet (insert t A) := by
  have hA' : (ofCovDigraph D).IsAcyclic A := (toCovDigraph_isAcyclicSet_iff (ofCovDigraph D) A).mp hA
  exact (toCovDigraph_isAcyclicSet_iff (ofCovDigraph D) (insert t A)).mpr
    (isAcyclic_insert_sink (D := ofCovDigraph D) t hsnk hA')

/-- Any pair `{a, b}` in an oriented graph is acyclic. -/
private lemma cov_isAcyclicSet_pair {V : Type*} [DecidableEq V]
    {D : Coverage.Digraph V} (hOr : D.IsOriented) (a b : V) :
    D.IsAcyclicSet ({a, b} : Finset V) := by
  by_cases hab : D.adj a b
  · exact cov_isAcyclicSet_insert_source a
      (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hOr a b hab)
      (D.isAcyclicSet_singleton b)
  · exact cov_isAcyclicSet_insert_sink a
      (fun u hu => by rw [Finset.mem_singleton.mp hu]; exact hab)
      (D.isAcyclicSet_singleton b)

/-- A triple `{u, x, y}` in an oriented graph with `¬ D.adj y x` and `¬ (D.adj y u ∧ D.adj u x)`
is acyclic. -/
private lemma cov_isAcyclicSet_triple_of_not_c3 {V : Type*} [DecidableEq V]
    {D : Coverage.Digraph V} (hOr : D.IsOriented) {u x y : V}
    (hyx : ¬ D.adj y x) (hnot : ¬ (D.adj y u ∧ D.adj u x)) :
    D.IsAcyclicSet ({u, x, y} : Finset V) := by
  by_cases hyu : D.adj y u
  · have hux : ¬ D.adj u x := fun h => hnot ⟨hyu, h⟩
    have hxy_ac : D.IsAcyclicSet ({u, y} : Finset V) := cov_isAcyclicSet_pair hOr u y
    have hset : ({u, x, y} : Finset V) = insert x {u, y} := by ext z; simp; tauto
    rw [hset]
    exact cov_isAcyclicSet_insert_source x (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact hux; exact hyx) hxy_ac
  · have hset : ({u, x, y} : Finset V) = insert y {u, x} := by ext z; simp; tauto
    rw [hset]
    exact cov_isAcyclicSet_insert_sink y (fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl; exact hyu; exact hyx) (cov_isAcyclicSet_pair hOr u x)

/-- A subset `S` admitting a strict topological ranking `rank : V → ℕ` along all internal arcs is
acyclic. -/
private lemma cov_isAcyclicSet_of_rank {V : Type*} {D : Coverage.Digraph V} {S : Finset V}
    (rank : V → ℕ) (hrank : ∀ u ∈ S, ∀ v ∈ S, D.adj u v → rank u < rank v) :
    D.IsAcyclicSet S := by
  have htr : ∀ a b : V, Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y) a b →
      rank a < rank b := by
    intro a b h
    induction h with
    | single hab => exact hrank _ hab.1 _ hab.2.1 hab.2.2
    | tail _ hbc ih => exact ih.trans (hrank _ hbc.1 _ hbc.2.1 hbc.2.2)
  intro v _ hloop
  exact lt_irrefl (rank v) (htr v v hloop)

/-- A directed 3-cycle `a → b → c → a` inside `S` refutes `D.IsAcyclicSet S`. -/
private lemma not_cov_isAcyclicSet_of_c3 {V : Type*} {D : Coverage.Digraph V} {S : Finset V}
    {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hab : D.adj a b) (hbc : D.adj b c) (hca : D.adj c a) :
    ¬ D.IsAcyclicSet S := fun hA =>
  hA a ha (((Relation.TransGen.single ⟨ha, hb, hab⟩).tail ⟨hb, hc, hbc⟩).tail ⟨hc, ha, hca⟩)

/-- Every 4-vertex subset in a tournament contains an acyclic (transitive) 3-subset. -/
private lemma tournament_four_subset_exists_acyclic_triple {V : Type*} [DecidableEq V]
    {T : Coverage.Digraph V} (hT : T.IsTournament) {S : Finset V} (hS : S.card = 4) :
    ∃ U ⊆ S, U.card = 3 ∧ T.IsAcyclicSet U := by
  have hOr : T.IsOriented := fun u v huv hvu => by
    have hne : u ≠ v := fun h => T.loopless u (h ▸ huv)
    rcases hT u v hne with ⟨_, h⟩ | ⟨_, h⟩
    · exact h hvu
    · exact h huv
  -- Sum of outdegrees inside `S` equals `6`, so some vertex `x ∈ S` has `≥ 2` out-neighbors in `S`.
  have hsum : ∑ u ∈ S, (S.filter fun v => T.adj u v).card = 6 := by
    have h2sum : 2 * ∑ u ∈ S, (S.filter fun v => T.adj u v).card = S.card * (S.card - 1) := by
      have hpair : ∑ u ∈ S, ∑ v ∈ S, (if T.adj u v then 1 else 0) +
          ∑ u ∈ S, ∑ v ∈ S, (if T.adj v u then 1 else 0) =
          ∑ u ∈ S, ∑ v ∈ S, (if u ≠ v then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : u = v
        · subst huv; simp [T.loopless]
        · rcases hT u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [huv, h1, h2]
      have hcomm : ∑ u ∈ S, ∑ v ∈ S, (if T.adj v u then 1 else 0) =
          ∑ u ∈ S, ∑ v ∈ S, (if T.adj u v then 1 else 0) := Finset.sum_comm
      have hoff : ∑ u ∈ S, ∑ v ∈ S, (if u ≠ v then 1 else 0) = S.card * (S.card - 1) := by
        calc _ = ∑ u ∈ S, (S.erase u).card := Finset.sum_congr rfl fun u _ => by
                rw [← Finset.card_filter]
                congr 1; ext v; simp [ne_comm, and_comm]
          _ = ∑ _u ∈ S, (S.card - 1) := Finset.sum_congr rfl fun u hu => Finset.card_erase_of_mem hu
          _ = S.card * (S.card - 1) := by simp
      have hfilt : ∑ u ∈ S, (S.filter fun v => T.adj u v).card =
          ∑ u ∈ S, ∑ v ∈ S, (if T.adj u v then 1 else 0) :=
        Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
      omega
    rw [hS] at h2sum; omega
  have hex : ∃ x ∈ S, 2 ≤ (S.filter fun v => T.adj x v).card := by
    by_contra hno; push Not at hno
    have hle : ∑ u ∈ S, (S.filter fun v => T.adj u v).card ≤ ∑ _u ∈ S, 1 :=
      Finset.sum_le_sum fun u hu => by have := hno u hu; omega
    simp [hS] at hle; omega
  obtain ⟨x, hxS, hx2⟩ := hex
  obtain ⟨P, hPsub, hPcard⟩ := Finset.exists_subset_card_eq hx2
  obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.mp hPcard
  have hy' := Finset.mem_filter.mp (hPsub (by simp : y ∈ ({y, z} : Finset V)))
  have hz' := Finset.mem_filter.mp (hPsub (by simp : z ∈ ({y, z} : Finset V)))
  have hxy_ne : x ≠ y := fun h => T.loopless x (h ▸ hy'.2)
  have hxz_ne : x ≠ z := fun h => T.loopless x (h ▸ hz'.2)
  refine ⟨{x, y, z}, fun w hw => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl; exact hxS; exact hy'.1; exact hz'.1,
    by rw [Finset.card_insert_of_notMem (by simp [hxy_ne, hxz_ne]), Finset.card_pair hyz],
    cov_isAcyclicSet_insert_source x (fun u hu => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl
      · exact hOr _ _ hy'.2
      · exact hOr _ _ hz'.2) (cov_isAcyclicSet_pair hOr y z)⟩

/-! ### 5.2 Extremal 5-Vertex Tournament `T₅* = C₃[1, C₃, 1]` (`vecChiF = 7 / 4`) -/

/-- The unique extremal 5-vertex tournament `T₅* = C₃[1, C₃, 1]` on `Fin 5`:
`0 → {1, 2, 3} → 4 → 0` and `1 → 2 → 3 → 1` (`0 = a, 1 = x, 2 = y, 3 = z, 4 = b`). -/
def T5Star : Coverage.Digraph (Fin 5) where
  adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2 ∨ v = 3)) ∨
    ((u = 1 ∨ u = 2 ∨ u = 3) ∧ v = 4) ∨
    (u = 4 ∧ v = 0) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 1)
  loopless v h := by fin_cases v <;> simp at h

theorem T5Star_isTournament : T5Star.IsTournament := by
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp [T5Star] at huv ⊢

/-- Fiber vertex types of `T₅* = C₃[1, C₃, 1]`. -/
abbrev t5FiberType : Fin 3 → Type
  | ⟨0, _⟩ => Fin 1
  | ⟨1, _⟩ => Fin 3
  | ⟨2, _⟩ => Fin 1

/-- Fiber digraphs of `T₅* = C₃[1, C₃, 1]`. -/
def t5FiberD : ∀ i : Fin 3, Coverage.Digraph (t5FiberType i)
  | ⟨0, _⟩ => Coverage.Digraph.empty (Fin 1)
  | ⟨1, _⟩ => Coverage.Digraph.dirCycle 3
  | ⟨2, _⟩ => Coverage.Digraph.empty (Fin 1)

/-- Exact lexicographic-product identification `T₅* ≃ C₃[1, C₃, 1]`. -/
theorem T5Star_iso_dirCycle3_lex :
    ∃ e : Fin 5 ≃ Σ i : Fin 3, t5FiberType i,
      T5Star = ((Coverage.Digraph.dirCycle 3).lex t5FiberD).comap e := by
  let toF : Fin 5 → Σ i : Fin 3, t5FiberType i
    | 0 => ⟨0, (0 : Fin 1)⟩
    | 1 => ⟨1, (0 : Fin 3)⟩
    | 2 => ⟨1, (1 : Fin 3)⟩
    | 3 => ⟨1, (2 : Fin 3)⟩
    | 4 => ⟨2, (0 : Fin 1)⟩
  let invF : (Σ i : Fin 3, t5FiberType i) → Fin 5 := fun ⟨i, j⟩ =>
    match i, j with
    | ⟨0, _⟩, _ => 0
    | ⟨1, _⟩, ⟨0, _⟩ => 1
    | ⟨1, _⟩, ⟨1, _⟩ => 2
    | ⟨1, _⟩, ⟨2, _⟩ => 3
    | ⟨2, _⟩, _ => 4
  let e : Fin 5 ≃ Σ i : Fin 3, t5FiberType i := {
    toFun := toF
    invFun := invF
    left_inv := fun x => by fin_cases x <;> rfl
    right_inv := fun ⟨i, j⟩ => by
      fin_cases i
      · dsimp only [t5FiberType] at j; fin_cases j; rfl
      · dsimp only [t5FiberType] at j; fin_cases j <;> rfl
      · dsimp only [t5FiberType] at j; fin_cases j; rfl
  }
  refine ⟨e, Coverage.Digraph.ext fun u v => ?_⟩
  fin_cases u <;> fin_cases v <;>
    simp [T5Star, Coverage.Digraph.comap, Coverage.Digraph.lex, Coverage.Digraph.dirCycle,
      Coverage.Digraph.empty, t5FiberD, e, toF]

/-- Explicit primal fractional acyclic cover of `T₅*` with total weight `7 / 4` (weight `1 / 4`
on `{0, 4}` and on each of the six acyclic triples `{0, 1, 2}, {0, 2, 3}, {0, 3, 1}, {4, 1, 2},
{4, 2, 3}, {4, 3, 1}`). -/
theorem T5Star_primal_cover_seven_fourths :
    T5Star.HasFracAcyclicCover (7 / 4) ∧ T5Star.vecChiF ≤ 7 / 4 := by
  have hOr : T5Star.IsOriented := fun u v h1 h2 => by
    fin_cases u <;> fin_cases v <;> simp [T5Star] at h1 h2
  let L : List (ℝ × Finset (Fin 5)) :=
    [(1 / 4, {0, 4}), (1 / 4, {0, 1, 2}), (1 / 4, {0, 2, 3}), (1 / 4, {0, 3, 1}),
     (1 / 4, {4, 1, 2}), (1 / 4, {4, 2, 3}), (1 / 4, {4, 3, 1})]
  refine vecChiF_le_of_weighted_list T5Star L (7 / 4) ?_ (by norm_num [L]) ?_
  · intro p hp
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by norm_num, cov_isAcyclicSet_pair hOr 0 4⟩
    · exact ⟨by norm_num, cov_isAcyclicSet_insert_source 0 (by simp [T5Star]) (cov_isAcyclicSet_pair hOr 1 2)⟩
    · exact ⟨by norm_num, cov_isAcyclicSet_insert_source 0 (by simp [T5Star]) (cov_isAcyclicSet_pair hOr 2 3)⟩
    · exact ⟨by norm_num, cov_isAcyclicSet_insert_source 0 (by simp [T5Star]) (cov_isAcyclicSet_pair hOr 3 1)⟩
    · exact ⟨by norm_num, cov_isAcyclicSet_insert_sink 4 (by simp [T5Star]) (cov_isAcyclicSet_pair hOr 1 2)⟩
    · exact ⟨by norm_num, cov_isAcyclicSet_insert_sink 4 (by simp [T5Star]) (cov_isAcyclicSet_pair hOr 2 3)⟩
    · exact ⟨by norm_num, cov_isAcyclicSet_insert_sink 4 (by simp [T5Star]) (cov_isAcyclicSet_pair hOr 3 1)⟩
  · intro v
    fin_cases v <;> norm_num [L]

/-- Explicit dual weight witness `w = (2, 1, 1, 1, 2)` proving every acyclic set of `T₅*` has
weight at most `4` out of total weight `7`, hence `7 / 4 ≤ T5Star.vecChiF`. -/
theorem T5Star_dual_lower_bound : (7 / 4 : ℝ) ≤ T5Star.vecChiF := by
  let w : Fin 5 → ℝ := fun v => if v = 0 ∨ v = 4 then 2 else 1
  have htot : ∑ v : Fin 5, w v = 7 := by norm_num [Fin.sum_univ_five, w]
  have hge := vecChiF_ge_of_dual_weights T5Star w (fun v => by dsimp only [w]; split_ifs <;> norm_num)
    (by norm_num : (0 : ℝ) < 4) ?_
  · rw [htot] at hge; exact hge
  · intro S hS
    have hno04i : ∀ i ∈ ({1, 2, 3} : Finset (Fin 5)), ¬ (0 ∈ S ∧ 4 ∈ S ∧ i ∈ S) := by
      intro i hi ⟨h0, h4, hiS⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact not_cov_isAcyclicSet_of_c3 h0 hiS h4 (by simp [T5Star]) (by simp [T5Star]) (by simp [T5Star]) hS
      · exact not_cov_isAcyclicSet_of_c3 h0 hiS h4 (by simp [T5Star]) (by simp [T5Star]) (by simp [T5Star]) hS
      · exact not_cov_isAcyclicSet_of_c3 h0 hiS h4 (by simp [T5Star]) (by simp [T5Star]) (by simp [T5Star]) hS
    have hno123 : ¬ (1 ∈ S ∧ 2 ∈ S ∧ 3 ∈ S) := fun ⟨h1, h2, h3⟩ =>
      not_cov_isAcyclicSet_of_c3 h1 h2 h3 (by simp [T5Star]) (by simp [T5Star]) (by simp [T5Star]) hS
    have hsum_eq : ∑ v ∈ S, w v =
        (if (0 : Fin 5) ∈ S then (2 : ℝ) else 0) + (if (1 : Fin 5) ∈ S then 1 else 0) +
        (if (2 : Fin 5) ∈ S then 1 else 0) + (if (3 : Fin 5) ∈ S then 1 else 0) +
        (if (4 : Fin 5) ∈ S then 2 else 0) := by
      have hfilt : ∑ v ∈ S, w v = ∑ v : Fin 5, if v ∈ S then w v else 0 := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      rw [hfilt, Fin.sum_univ_five]
      simp [w]
    rw [hsum_eq]
    by_cases h04 : (0 : Fin 5) ∈ S ∧ (4 : Fin 5) ∈ S
    · have h1 : (1 : Fin 5) ∉ S := fun h => hno04i 1 (by simp) ⟨h04.1, h04.2, h⟩
      have h2 : (2 : Fin 5) ∉ S := fun h => hno04i 2 (by simp) ⟨h04.1, h04.2, h⟩
      have h3 : (3 : Fin 5) ∉ S := fun h => hno04i 3 (by simp) ⟨h04.1, h04.2, h⟩
      simp [h04.1, h04.2, h1, h2, h3]
      norm_num
    · have h04_le : (if (0 : Fin 5) ∈ S then (2 : ℝ) else 0) + (if (4 : Fin 5) ∈ S then 2 else 0) ≤ 2 := by
        by_cases h0 : (0 : Fin 5) ∈ S <;> by_cases h4 : (4 : Fin 5) ∈ S
        · exact absurd ⟨h0, h4⟩ h04
        · simp [h0, h4]
        · simp [h0, h4]
        · simp [h0, h4]
      have h123_le : (if (1 : Fin 5) ∈ S then (1 : ℝ) else 0) + (if (2 : Fin 5) ∈ S then 1 else 0) +
          (if (3 : Fin 5) ∈ S then 1 else 0) ≤ 2 := by
        by_cases h1 : (1 : Fin 5) ∈ S <;> by_cases h2 : (2 : Fin 5) ∈ S <;> by_cases h3 : (3 : Fin 5) ∈ S
        · exact absurd ⟨h1, h2, h3⟩ hno123
        all_goals (simp only [h1, h2, h3, ↓reduceIte]; norm_num)
      linarith

/-- **Sharp `Fin 5` Extremal Value (`Astra #121 §1.3 #1`):** `vecChiF(T₅*) = 7 / 4`. -/
theorem T5Star_vecChiF_eq_seven_fourths : T5Star.vecChiF = 7 / 4 :=
  le_antisymm T5Star_primal_cover_seven_fourths.2 T5Star_dual_lower_bound

/-! ### 5.3 Universal Sharp Order-`≤ 5` Bound (`vecChiF ≤ 7 / 4 < 2`) -/

/-- **Universal Order-`5` Tournament Sharp Bound (`vecChiF ≤ 7 / 4`):**
Every 5-vertex tournament satisfies `T.vecChiF ≤ 7 / 4` (attained uniquely by `T₅*`),
proved via the complete 3-case structural classification (transitive 4-set `⇒ 3/2`,
regular `⇒ 5/3`, and `d⁺(a) = 3` yielding `5/3` or `7/4`). -/
theorem tournament_card_five_vecChiF_le_seven_fourths {V : Type*} [Fintype V] [DecidableEq V]
    (T : Coverage.Digraph V) (hT : T.IsTournament) (hcard : Fintype.card V = 5) :
    T.vecChiF ≤ 7 / 4 := by
  have hOr : T.IsOriented := fun u v huv hvu => by
    have hne : u ≠ v := fun h => T.loopless u (h ▸ huv)
    rcases hT u v hne with ⟨_, h⟩ | ⟨_, h⟩
    · exact h hvu
    · exact h huv
  by_cases h4 : ∃ U : Finset V, U.card = 4 ∧ T.IsAcyclicSet U
  · -- Case 1: Transitive 4-set `U` ⇒ `vecChiF ≤ 3 / 2 ≤ 7 / 4`.
    obtain ⟨U, hUcard, hUac⟩ := h4
    have hcompl_card : (Finset.univ \ U).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hcard, hUcard]
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hcompl_card
    have hv_notU : v ∉ U := by
      have : v ∈ Finset.univ \ U := hv_eq ▸ Finset.mem_singleton_self v
      exact (Finset.mem_sdiff.mp this).2
    have hcov_U : ∀ w : V, w = v ∨ w ∈ U := fun w => by
      by_cases hw : w ∈ U
      · exact Or.inr hw
      · left
        have : w ∈ ({v} : Finset V) := hv_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hw⟩
        exact Finset.mem_singleton.mp this
    let A₂ : Finset V := insert v (U.filter fun u => T.adj v u)
    let A₃ : Finset V := insert v (U.filter fun u => T.adj u v)
    have hA₂ : T.IsAcyclicSet A₂ :=
      cov_isAcyclicSet_insert_source v
        (fun u hu => hOr v u (Finset.mem_filter.mp hu).2)
        (Coverage.Digraph.isAcyclicSet_subset (Finset.filter_subset _ _) hUac)
    have hA₃ : T.IsAcyclicSet A₃ :=
      cov_isAcyclicSet_insert_sink v
        (fun u hu => hOr u v (Finset.mem_filter.mp hu).2)
        (Coverage.Digraph.isAcyclicSet_subset (Finset.filter_subset _ _) hUac)
    have hle := (vecChiF_le_of_weighted_list T [(1 / 2, U), (1 / 2, A₂), (1 / 2, A₃)] (3 / 2)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨by norm_num, hUac⟩
        · exact ⟨by norm_num, hA₂⟩
        · exact ⟨by norm_num, hA₃⟩)
      (by norm_num)
      (by
        intro w
        rcases hcov_U w with rfl | hwU
        · simp [A₂, A₃, hv_notU]; norm_num
        · have hwne : w ≠ v := fun h => hv_notU (h ▸ hwU)
          rcases hT v w hwne.symm with ⟨hvw, hwv⟩ | ⟨hwv, hvw⟩
          · have hw2 : w ∈ A₂ := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwU, hvw⟩)
            have hw3 : w ∉ A₃ := by simp [A₃, hwne, hwv]
            simp [hwU, hw2, hw3]; norm_num
          · have hw2 : w ∉ A₂ := by simp [A₂, hwne, hvw]
            have hw3 : w ∈ A₃ := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hwU, hwv⟩)
            simp [hwU, hw2, hw3]; norm_num)).2
    linarith
  · push Not at h4
    let outN (v : V) : Finset V := Finset.univ.filter fun u => T.adj v u
    have hdeg_le3 : ∀ v : V, (outN v).card ≤ 3 := by
      intro v
      by_contra hgt
      have hge4 : 4 ≤ (outN v).card := by omega
      have hle4 : (outN v).card ≤ 4 := by
        have hsub : outN v ⊆ Finset.univ.erase v := fun u hu =>
          Finset.mem_erase.mpr ⟨fun h => T.loopless v (h ▸ (Finset.mem_filter.mp hu).2), Finset.mem_univ _⟩
        have hc := Finset.card_le_card hsub
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard] at hc
        exact hc
      obtain ⟨U, hUsub, hUcard, hUac⟩ :=
        tournament_four_subset_exists_acyclic_triple hT (le_antisymm hle4 hge4)
      have hv_notU : v ∉ U := fun hv =>
        T.loopless v (Finset.mem_filter.mp (hUsub hv)).2
      exact h4 (insert v U) (by rw [Finset.card_insert_of_notMem hv_notU, hUcard])
        (cov_isAcyclicSet_insert_source v
          (fun u hu => hOr v u (Finset.mem_filter.mp (hUsub hu)).2) hUac)
    have hsum_out : ∑ v : V, (outN v).card = 10 := by
      have h2sum : 2 * ∑ v : V, (outN v).card = 20 := by
        have hpair : ∑ u : V, ∑ v : V, (if T.adj u v then 1 else 0) +
            ∑ u : V, ∑ v : V, (if T.adj v u then 1 else 0) =
            ∑ u : V, ∑ v : V, (if u ≠ v then 1 else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases huv : u = v
          · subst huv; simp [T.loopless]
          · rcases hT u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [huv, h1, h2]
        have hcomm : ∑ u : V, ∑ v : V, (if T.adj v u then 1 else 0) =
            ∑ u : V, ∑ v : V, (if T.adj u v then 1 else 0) := Finset.sum_comm
        have hoff : ∑ u : V, ∑ v : V, (if u ≠ v then 1 else 0) = 20 := by
          calc _ = ∑ u : V, (Finset.univ.erase u).card := Finset.sum_congr rfl fun u _ => by
                  rw [← Finset.card_filter]; congr 1; ext v; simp [ne_comm]
            _ = ∑ _u : V, 4 := Finset.sum_congr rfl fun u _ => by
                  rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
            _ = 20 := by simp [hcard]
        have hfilt : ∑ u : V, (outN u).card = ∑ u : V, ∑ v : V, (if T.adj u v then 1 else 0) :=
          Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
        omega
      omega
    by_cases hreg : ∀ v : V, (outN v).card = 2
    · -- Case 2: Regular 5-vertex tournament (`∀ v, d⁺(v) = 2`) ⇒ `vecChiF ≤ 5 / 3 ≤ 7 / 4`.
      have hfac : T.HasFracAcyclicCover (5 / 3) := by
        let A (v : V) : Finset V := insert v (outN v)
        have hA_ac : ∀ v : V, T.IsAcyclicSet (A v) := fun v => by
          obtain ⟨x, y, _, hxy⟩ := Finset.card_eq_two.mp (hreg v)
          exact cov_isAcyclicSet_insert_source v
            (fun u hu => hOr v u (Finset.mem_filter.mp hu).2)
            (hxy ▸ cov_isAcyclicSet_pair hOr x y)
        let z : Finset V → ℝ := fun S => ∑ v : V, if A v = S then (1 / 3 : ℝ) else 0
        refine ⟨z, fun S => Finset.sum_nonneg fun v _ => by split_ifs <;> norm_num, ?_, ?_, ?_⟩
        · intro S hpos
          have hex : ∃ v : V, A v = S := by
            by_contra hno; push Not at hno
            have h0 : z S = 0 := Finset.sum_eq_zero fun v _ => by simp [hno v]
            linarith
          obtain ⟨v, rfl⟩ := hex
          exact hA_ac v
        · have htot : ∑ S : Finset V, z S = (5 : ℝ) / 3 := by
            dsimp only [z]
            rw [Finset.sum_comm]
            calc ∑ v : V, ∑ S : Finset V, (if A v = S then (1 / 3 : ℝ) else 0)
                = ∑ _v : V, (1 / 3 : ℝ) := Finset.sum_congr rfl fun v _ => by
                    rw [Finset.sum_eq_single (A v) (fun S _ hne => by simp [hne.symm])
                      (fun h => absurd (Finset.mem_univ _) h)]; simp
              _ = 5 / 3 := by simp [hcard]; ring
          exact htot.le
        · intro w
          have hcov : ∑ S ∈ Finset.univ.filter (fun S : Finset V => w ∈ S), z S =
              ∑ v : V, if w ∈ A v then (1 / 3 : ℝ) else 0 := by
            dsimp only [z]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun v _ => ?_
            by_cases hw : w ∈ A v
            · rw [ite_eq_left hw, Finset.sum_eq_single (A v)
                (fun S _ hne => by simp [hne.symm])
                (fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (A v), hw⟩) h)]
              simp
            · rw [ite_eq_right hw]
              exact Finset.sum_eq_zero fun S hS => by
                have hne : A v ≠ S := fun h => hw (h ▸ (Finset.mem_filter.mp hS).2)
                simp [hne]
          rw [hcov]
          have hin_card : (Finset.univ.filter fun v : V => w ∈ A v).card = 3 := by
            have hpart : (Finset.univ.filter fun v : V => w ∈ A v) ∪ outN w = Finset.univ := by
              ext u
              simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
                A, outN, Finset.mem_insert]
              by_cases huw : u = w
              · exact Or.inl (Or.inl huw.symm)
              · rcases hT u w huw with ⟨h1, _⟩ | ⟨h2, _⟩
                · exact Or.inl (Or.inr h1)
                · exact Or.inr h2
            have hdisj : Disjoint (Finset.univ.filter fun v : V => w ∈ A v) (outN w) := by
              rw [Finset.disjoint_left]; intro u h1 h2
              have h1' := (Finset.mem_filter.mp h1).2
              have h2' := (Finset.mem_filter.mp h2).2
              rcases Finset.mem_insert.mp h1' with rfl | h1''
              · exact T.loopless _ h2'
              · exact hOr u w (Finset.mem_filter.mp h1'').2 h2'
            have hc := Finset.card_union_of_disjoint hdisj
            rw [hpart, Finset.card_univ, hcard, hreg w] at hc
            omega
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hin_card]
          norm_num
      have hle : T.vecChiF ≤ 5 / 3 := (T.hasFracAcyclicCover_iff_vecChiF_le (5 / 3)).mp hfac
      linarith
    · -- Case 3: Some vertex `a` has `d⁺(a) = 3`.
      have hex3 : ∃ a : V, (outN a).card = 3 := by
        by_contra hno; push Not at hno
        have hle2 : ∀ v : V, (outN v).card ≤ 2 := fun v => by
          have := hdeg_le3 v; have := hno v; omega
        have hall2 : ∀ v : V, (outN v).card = 2 := by
          intro v; by_contra hne
          have hv1 : (outN v).card ≤ 1 := by have := hle2 v; omega
          have hsum_le : ∑ u : V, (outN u).card ≤ 9 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
            have hrest : ∑ u ∈ Finset.univ.erase v, (outN u).card ≤ ∑ _u ∈ Finset.univ.erase v, 2 :=
              Finset.sum_le_sum fun u _ => hle2 u
            simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ v),
              Finset.card_univ, hcard, smul_eq_mul] at hrest
            omega
          omega
        exact hreg hall2
      obtain ⟨a, ha3⟩ := hex3
      obtain ⟨x₀, y₀, z₀, hxy0, hxz0, hyz0, hN_eq⟩ := Finset.card_eq_three.mp ha3
      -- `outN a = {x₀, y₀, z₀}` must be a directed 3-cycle!
      have hax0 : T.adj a x₀ := (Finset.mem_filter.mp (by rw [hN_eq]; simp : x₀ ∈ outN a)).2
      have hay0 : T.adj a y₀ := (Finset.mem_filter.mp (by rw [hN_eq]; simp : y₀ ∈ outN a)).2
      have haz0 : T.adj a z₀ := (Finset.mem_filter.mp (by rw [hN_eq]; simp : z₀ ∈ outN a)).2
      have hcyc_N : ∃ x y z : V, outN a = {x, y, z} ∧
          x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ T.adj a x ∧ T.adj a y ∧ T.adj a z ∧
          T.adj x y ∧ T.adj y z ∧ T.adj z x := by
        have hnot_ac : ¬ T.IsAcyclicSet (outN a) := fun hac => by
          have ha_not : a ∉ outN a := fun h => T.loopless a (Finset.mem_filter.mp h).2
          exact h4 (insert a (outN a)) (by rw [Finset.card_insert_of_notMem ha_not, ha3])
            (cov_isAcyclicSet_insert_source a
              (fun u hu => hOr a u (Finset.mem_filter.mp hu).2) hac)
        rcases hT x₀ y₀ hxy0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
        rcases hT y₀ z₀ hyz0 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
        rcases hT z₀ x₀ hxz0.symm with ⟨h3, _⟩ | ⟨h3, _⟩
        · exact ⟨x₀, y₀, z₀, hN_eq, hxy0, hxz0, hyz0, hax0, hay0, haz0, h1, h2, h3⟩
        · exact absurd (hN_eq ▸ cov_isAcyclicSet_insert_source x₀
            (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl; exact hOr _ _ h1; exact hOr _ _ h3)
            (cov_isAcyclicSet_pair hOr y₀ z₀)) hnot_ac
        · exact absurd (by
            have : outN a = insert y₀ {x₀, z₀} := by rw [hN_eq]; ext u; simp; tauto
            rw [this]
            exact cov_isAcyclicSet_insert_sink y₀ (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl; exact hOr _ _ h1; exact hOr _ _ h2)
              (cov_isAcyclicSet_pair hOr x₀ z₀)) hnot_ac
        · exact absurd (hN_eq ▸ cov_isAcyclicSet_insert_source x₀
            (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl; exact hOr _ _ h1; exact hOr _ _ h3)
            (cov_isAcyclicSet_pair hOr y₀ z₀)) hnot_ac
        · exact absurd (hN_eq ▸ cov_isAcyclicSet_insert_sink x₀
            (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl; exact hOr _ _ h1; exact hOr _ _ h3)
            (cov_isAcyclicSet_pair hOr y₀ z₀)) hnot_ac
        · exact absurd (by
            have : outN a = insert y₀ {x₀, z₀} := by rw [hN_eq]; ext u; simp; tauto
            rw [this]
            exact cov_isAcyclicSet_insert_source y₀ (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl; exact hOr _ _ h1; exact hOr _ _ h2)
              (cov_isAcyclicSet_pair hOr x₀ z₀)) hnot_ac
        · exact absurd (hN_eq ▸ cov_isAcyclicSet_insert_sink x₀
            (fun u hu => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl; exact hOr _ _ h1; exact hOr _ _ h3)
            (cov_isAcyclicSet_pair hOr y₀ z₀)) hnot_ac
        · exact ⟨x₀, z₀, y₀, by rw [hN_eq]; ext u; simp; tauto,
            hxz0, hxy0, hyz0.symm, hax0, haz0, hay0, h3, h2, h1⟩
      obtain ⟨x, y, z, hNxyz, hxy_ne, hxz_ne, hyz_ne, hax, hay, haz, hxy, hyz, hzx⟩ := hcyc_N
      have hax_ne : a ≠ x := fun h => T.loopless a (h ▸ hax)
      have hay_ne : a ≠ y := fun h => T.loopless a (h ▸ hay)
      have haz_ne : a ≠ z := fun h => T.loopless a (h ▸ haz)
      let S4 : Finset V := {a, x, y, z}
      have hS4_card : S4.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hax_ne, hay_ne, haz_ne]),
          Finset.card_insert_of_notMem (by simp [hxy_ne, hxz_ne]), Finset.card_pair hyz_ne]
      have hc_b : (Finset.univ \ S4).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S4), Finset.card_univ, hcard, hS4_card]
      obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hc_b
      have hb_notS4 : b ∉ S4 := (Finset.mem_sdiff.mp (by rw [hb_eq]; simp : b ∈ Finset.univ \ S4)).2
      have hba_ne : b ≠ a := fun h => hb_notS4 (by simp [S4, h])
      have hbx_ne : b ≠ x := fun h => hb_notS4 (by simp [S4, h])
      have hby_ne : b ≠ y := fun h => hb_notS4 (by simp [S4, h])
      have hbz_ne : b ≠ z := fun h => hb_notS4 (by simp [S4, h])
      have hba : T.adj b a := by
        rcases hT a b hba_ne.symm with ⟨hab, _⟩ | ⟨hba', _⟩
        · exfalso
          have : b ∈ outN a := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩
          rw [hNxyz] at this
          exact hb_notS4 (Finset.mem_insert_of_mem this)
        · exact hba'
      have hall_v : ∀ v : V, v = a ∨ v = b ∨ v = x ∨ v = y ∨ v = z := fun v => by
        by_cases hv : v ∈ S4
        · simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl | rfl <;> tauto
        · have : v ∈ ({b} : Finset V) := hb_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
          exact Or.inr (Or.inl (Finset.mem_singleton.mp this))
      -- `b` cannot beat two vertices of `{x, y, z}` (else `{b, a, u, w}` is an acyclic 4-set!).
      have hnot_two : ∀ u w : V, u ∈ ({x, y, z} : Finset V) → w ∈ ({x, y, z} : Finset V) →
          u ≠ w → T.adj b u → T.adj b w → False := by
        intro u w hu hw huw hbu hbw
        have hau : T.adj a u := (Finset.mem_filter.mp (hNxyz.symm ▸ hu)).2
        have haw : T.adj a w := (Finset.mem_filter.mp (hNxyz.symm ▸ hw)).2
        have hbu_ne : b ≠ u := fun h => T.loopless b (h ▸ hbu)
        have hbw_ne : b ≠ w := fun h => T.loopless b (h ▸ hbw)
        have hau_ne : a ≠ u := fun h => T.loopless a (h ▸ hau)
        have haw_ne : a ≠ w := fun h => T.loopless a (h ▸ haw)
        have h4c : ({b, a, u, w} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hba_ne, hbu_ne, hbw_ne]),
            Finset.card_insert_of_notMem (by simp [hau_ne, haw_ne]), Finset.card_pair huw]
        have h4ac : T.IsAcyclicSet ({b, a, u, w} : Finset V) :=
          cov_isAcyclicSet_insert_source b (fun t ht => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at ht
            rcases ht with rfl | rfl | rfl
            · exact hOr _ _ hba
            · exact hOr _ _ hbu
            · exact hOr _ _ hbw)
            (cov_isAcyclicSet_insert_source a (fun t ht => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at ht
              rcases ht with rfl | rfl
              · exact hOr _ _ hau
              · exact hOr _ _ haw) (cov_isAcyclicSet_pair hOr u w))
        exact h4 {b, a, u, w} h4c h4ac
      -- Helper for subcase where `b` beats exactly one vertex `u` of the 3-cycle `u → v → w → u`.
      have hbeat_one : ∀ u v w : V,
          (∀ t : V, t = a ∨ t = b ∨ t = u ∨ t = v ∨ t = w) →
          T.adj a u → T.adj a v → T.adj a w →
          T.adj b u → T.adj v b → T.adj w b →
          T.vecChiF ≤ 7 / 4 := by
        intro u v w hall hau hav haw hbu hvb hwb
        let L : List (ℝ × Finset V) :=
          [(1 / 3, {a, b, u}), (1 / 3, {a, u, v}), (1 / 3, {a, u, w}), (2 / 3, {b, v, w})]
        have hle := (vecChiF_le_of_weighted_list T L (5 / 3)
          (by
            intro p hp
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl
            · refine ⟨by norm_num, ?_⟩
              have hset : ({a, b, u} : Finset V) = insert b {a, u} := by ext t; simp; tauto
              rw [hset]
              exact cov_isAcyclicSet_insert_source b (fun t ht => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl; exact hOr _ _ hba; exact hOr _ _ hbu)
                (cov_isAcyclicSet_pair hOr a u)
            · exact ⟨by norm_num, cov_isAcyclicSet_insert_source a (fun t ht => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl; exact hOr _ _ hau; exact hOr _ _ hav)
                (cov_isAcyclicSet_pair hOr u v)⟩
            · exact ⟨by norm_num, cov_isAcyclicSet_insert_source a (fun t ht => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl; exact hOr _ _ hau; exact hOr _ _ haw)
                (cov_isAcyclicSet_pair hOr u w)⟩
            · exact ⟨by norm_num, cov_isAcyclicSet_insert_sink b (fun t ht => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl; exact hOr _ _ hvb; exact hOr _ _ hwb)
                (cov_isAcyclicSet_pair hOr v w)⟩)
          (by norm_num [L])
          (by
            intro t
            rw [list_filter_sum_eq]
            dsimp only [L]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            rcases hall t with ht | ht | ht | ht | ht <;> rw [ht]
            · have h1 : a ∈ ({a, b, u} : Finset V) := by simp
              have h2 : a ∈ ({a, u, v} : Finset V) := by simp
              have h3 : a ∈ ({a, u, w} : Finset V) := by simp
              have h4n : (0 : ℝ) ≤ if a ∈ ({b, v, w} : Finset V) then 2 / 3 else 0 := by split_ifs <;> norm_num
              simp only [h1, h2, h3, ↓reduceIte]; linarith
            · have h1 : b ∈ ({a, b, u} : Finset V) := by simp
              have h4 : b ∈ ({b, v, w} : Finset V) := by simp
              have h2n : (0 : ℝ) ≤ if b ∈ ({a, u, v} : Finset V) then 1 / 3 else 0 := by split_ifs <;> norm_num
              have h3n : (0 : ℝ) ≤ if b ∈ ({a, u, w} : Finset V) then 1 / 3 else 0 := by split_ifs <;> norm_num
              simp only [h1, h4, ↓reduceIte]; linarith
            · have h1 : u ∈ ({a, b, u} : Finset V) := by simp
              have h2 : u ∈ ({a, u, v} : Finset V) := by simp
              have h3 : u ∈ ({a, u, w} : Finset V) := by simp
              have h4n : (0 : ℝ) ≤ if u ∈ ({b, v, w} : Finset V) then 2 / 3 else 0 := by split_ifs <;> norm_num
              simp only [h1, h2, h3, ↓reduceIte]; linarith
            · have h2 : v ∈ ({a, u, v} : Finset V) := by simp
              have h4 : v ∈ ({b, v, w} : Finset V) := by simp
              have h1n : (0 : ℝ) ≤ if v ∈ ({a, b, u} : Finset V) then 1 / 3 else 0 := by split_ifs <;> norm_num
              have h3n : (0 : ℝ) ≤ if v ∈ ({a, u, w} : Finset V) then 1 / 3 else 0 := by split_ifs <;> norm_num
              simp only [h2, h4, ↓reduceIte]; linarith
            · have h3 : w ∈ ({a, u, w} : Finset V) := by simp
              have h4 : w ∈ ({b, v, w} : Finset V) := by simp
              have h1n : (0 : ℝ) ≤ if w ∈ ({a, b, u} : Finset V) then 1 / 3 else 0 := by split_ifs <;> norm_num
              have h2n : (0 : ℝ) ≤ if w ∈ ({a, u, v} : Finset V) then 1 / 3 else 0 := by split_ifs <;> norm_num
              simp only [h3, h4, ↓reduceIte]; linarith)).2
        linarith
      rcases hT b x hbx_ne with ⟨hbx, _⟩ | ⟨hxb, _⟩ <;>
      rcases hT b y hby_ne with ⟨hby, _⟩ | ⟨hyb, _⟩ <;>
      rcases hT b z hbz_ne with ⟨hbz, _⟩ | ⟨hzb, _⟩
      · exact absurd (hnot_two x y (by simp) (by simp) hxy_ne hbx hby) id
      · exact absurd (hnot_two x y (by simp) (by simp) hxy_ne hbx hby) id
      · exact absurd (hnot_two x z (by simp) (by simp) hxz_ne hbx hbz) id
      · exact hbeat_one x y z hall_v hax hay haz hbx hyb hzb
      · exact absurd (hnot_two y z (by simp) (by simp) hyz_ne hby hbz) id
      · exact hbeat_one y z x (fun t => by rcases hall_v t with ht | ht | ht | ht | ht <;> simp [ht])
          hay haz hax hby hzb hxb
      · exact hbeat_one z x y (fun t => by rcases hall_v t with ht | ht | ht | ht | ht <;> simp [ht])
          haz hax hay hbz hxb hyb
      · -- Subcase 3a: `x, y, z → b`, i.e., `T ≃ T₅*` ⇒ `vecChiF ≤ 7 / 4`!
        let L : List (ℝ × Finset V) :=
          [(1 / 4, {a, b}), (1 / 4, {a, x, y}), (1 / 4, {a, y, z}), (1 / 4, {a, z, x}),
           (1 / 4, {b, x, y}), (1 / 4, {b, y, z}), (1 / 4, {b, z, x})]
        exact (vecChiF_le_of_weighted_list T L (7 / 4)
          (by
            intro p hp
            simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hp
            rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact ⟨by norm_num, cov_isAcyclicSet_pair hOr a b⟩
            · exact ⟨by norm_num, cov_isAcyclicSet_insert_source a (fun t ht => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl; exact hOr _ _ hax; exact hOr _ _ hay) (cov_isAcyclicSet_pair hOr x y)⟩
            · exact ⟨by norm_num, cov_isAcyclicSet_insert_source a (fun t ht => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl; exact hOr _ _ hay; exact hOr _ _ haz) (cov_isAcyclicSet_pair hOr y z)⟩
            · exact ⟨by norm_num, cov_isAcyclicSet_insert_source a (fun t ht => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl; exact hOr _ _ haz; exact hOr _ _ hax) (cov_isAcyclicSet_pair hOr z x)⟩
            · exact ⟨by norm_num, cov_isAcyclicSet_insert_sink b (fun t ht => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl; exact hOr _ _ hxb; exact hOr _ _ hyb) (cov_isAcyclicSet_pair hOr x y)⟩
            · exact ⟨by norm_num, cov_isAcyclicSet_insert_sink b (fun t ht => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl; exact hOr _ _ hyb; exact hOr _ _ hzb) (cov_isAcyclicSet_pair hOr y z)⟩
            · exact ⟨by norm_num, cov_isAcyclicSet_insert_sink b (fun t ht => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at ht
                rcases ht with rfl | rfl; exact hOr _ _ hzb; exact hOr _ _ hxb) (cov_isAcyclicSet_pair hOr z x)⟩)
          (by norm_num [L])
          (by
            intro t
            rw [list_filter_sum_eq]
            dsimp only [L]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
            have hnn : ∀ (S : Finset V), (0 : ℝ) ≤ if t ∈ S then 1 / 4 else 0 := fun _ => by split_ifs <;> norm_num
            rcases hall_v t with ht | ht | ht | ht | ht
            · have h1 : t ∈ ({a, b} : Finset V) := by simp [ht]
              have h2 : t ∈ ({a, x, y} : Finset V) := by simp [ht]
              have h3 : t ∈ ({a, y, z} : Finset V) := by simp [ht]
              have h4' : t ∈ ({a, z, x} : Finset V) := by simp [ht]
              have h5n := hnn {b, x, y}; have h6n := hnn {b, y, z}; have h7n := hnn {b, z, x}
              simp only [h1, h2, h3, h4', ↓reduceIte]; linarith
            · have h1 : t ∈ ({a, b} : Finset V) := by simp [ht]
              have h5 : t ∈ ({b, x, y} : Finset V) := by simp [ht]
              have h6 : t ∈ ({b, y, z} : Finset V) := by simp [ht]
              have h7 : t ∈ ({b, z, x} : Finset V) := by simp [ht]
              have h2n := hnn {a, x, y}; have h3n := hnn {a, y, z}; have h4n := hnn {a, z, x}
              simp only [h1, h5, h6, h7, ↓reduceIte]; linarith
            · have h2 : t ∈ ({a, x, y} : Finset V) := by simp [ht]
              have h4' : t ∈ ({a, z, x} : Finset V) := by simp [ht]
              have h5 : t ∈ ({b, x, y} : Finset V) := by simp [ht]
              have h7 : t ∈ ({b, z, x} : Finset V) := by simp [ht]
              have h1n := hnn {a, b}; have h3n := hnn {a, y, z}; have h6n := hnn {b, y, z}
              simp only [h2, h4', h5, h7, ↓reduceIte]; linarith
            · have h2 : t ∈ ({a, x, y} : Finset V) := by simp [ht]
              have h3 : t ∈ ({a, y, z} : Finset V) := by simp [ht]
              have h5 : t ∈ ({b, x, y} : Finset V) := by simp [ht]
              have h6 : t ∈ ({b, y, z} : Finset V) := by simp [ht]
              have h1n := hnn {a, b}; have h4n := hnn {a, z, x}; have h7n := hnn {b, z, x}
              simp only [h2, h3, h5, h6, ↓reduceIte]; linarith
            · have h3 : t ∈ ({a, y, z} : Finset V) := by simp [ht]
              have h4' : t ∈ ({a, z, x} : Finset V) := by simp [ht]
              have h6 : t ∈ ({b, y, z} : Finset V) := by simp [ht]
              have h7 : t ∈ ({b, z, x} : Finset V) := by simp [ht]
              have h1n := hnn {a, b}; have h2n := hnn {a, x, y}; have h5n := hnn {b, x, y}
              simp only [h3, h4', h6, h7, ↓reduceIte]; linarith)).2

/-- **Universal Order-`≤ 5` Sharp Bound (`Astra #121 §1.3 #1`):**
For EVERY finite oriented graph `D` on `≤ 5` vertices, **`D.vecChiF ≤ 7 / 4`**. -/
theorem oriented_card_le_five_vecChiF_le_seven_fourths {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (hOr : D.IsOriented) (hcard : Fintype.card V ≤ 5) :
    D.vecChiF ≤ 7 / 4 := by
  obtain ⟨T, hT, hsub⟩ := exists_tournament_extension D hOr
  have hDT : D.vecChiF ≤ T.vecChiF := Coverage.Digraph.vecChiF_mono_subdigraph hsub
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  -- Pad `T` to a 5-vertex tournament `T5` on `Fin 5`.
  let T5 : Coverage.Digraph (Fin 5) := {
    adj := fun i j =>
      if hi : i.val < n then
        if hj : j.val < n then T.adj (e.symm ⟨i.val, hi⟩) (e.symm ⟨j.val, hj⟩)
        else True
      else
        if _hj : j.val < n then False else i.val < j.val
    loopless := fun i h => by
      split_ifs at h with hi
      · exact T.loopless _ h
      · exact lt_irrefl _ h
  }
  have hT5 : T5.IsTournament := by
    intro i j hij
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    dsimp only [T5]
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · simp only [hi, hj, ↓reduceDIte]
      have hne' : e.symm ⟨i.val, hi⟩ ≠ e.symm ⟨j.val, hj⟩ := fun h => by
        have hfin : (⟨i.val, hi⟩ : Fin n) = ⟨j.val, hj⟩ := e.symm.injective h
        exact hne (congrArg (fun x : Fin n => x.val) hfin)
      exact hT _ _ hne'
    · simp [hi, hj]
    · simp [hi, hj]
    · simp only [hi, hj, ↓reduceDIte]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact Or.inl ⟨hlt, not_lt.mpr hlt.le⟩
      · exact Or.inr ⟨hgt, not_lt.mpr hgt.le⟩
  let W : Finset (Fin 5) := Finset.univ.filter fun i => i.val < n
  let eW : V ≃ {i : Fin 5 // i ∈ W} := {
    toFun := fun v => ⟨⟨(e v).val, lt_of_lt_of_le (e v).isLt hcard⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e v).isLt⟩⟩
    invFun := fun x => e.symm ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
    left_inv := fun v => by simp
    right_inv := fun x => by
      apply Subtype.ext; apply Fin.ext; dsimp only
      have := e.apply_symm_apply ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
      exact congrArg Fin.val this
  }
  have hcomap : T = (T5.induce W).comap eW := by
    apply Coverage.Digraph.ext
    intro u v
    simp only [Coverage.Digraph.comap, Coverage.Digraph.induce, T5, eW, Equiv.coe_fn_mk,
      (e u).isLt, (e v).isLt, ↓reduceDIte]
    have hu : e.symm ⟨(e u).val, (e u).isLt⟩ = u := e.symm_apply_apply u
    have hv : e.symm ⟨(e v).val, (e v).isLt⟩ = v := e.symm_apply_apply v
    rw [hu, hv]
  have hTW : T.vecChiF ≤ T5.vecChiF := by
    rw [hcomap, Coverage.Digraph.comap_vecChiF]
    exact vecChiF_induce_le T5 W
  exact (hDT.trans hTW).trans
    (tournament_card_five_vecChiF_le_seven_fourths T5 hT5 (Fintype.card_fin 5))

/-- Strict `< 2` order-`≤ 5` corollary (input to the order-6 argument). -/
theorem oriented_card_le_five_vecChiF_lt_two {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (hOr : D.IsOriented) (hcard : Fintype.card V ≤ 5) :
    D.vecChiF < 2 :=
  lt_of_le_of_lt (oriented_card_le_five_vecChiF_le_seven_fourths D hOr hcard) (by norm_num)

/-- `HoleRotation.Digraph` corollary: every oriented graph on `≤ 5` vertices admits a fractional
acyclic cover of total weight `7 / 4`. -/
theorem oriented_card_le_five_hasFracAcyclicCover_seven_fourths {V : Type*} [Fintype V] [DecidableEq V]
    (D : HoleRotation.Digraph V) (hOr : D.IsOriented) (hcard : Fintype.card V ≤ 5) :
    D.HasFracAcyclicCover (7 / 4) := by
  rw [← toCovDigraph_hasFracAcyclicCover_iff D (by norm_num : (0 : ℝ) < 7 / 4),
    (toCovDigraph D).hasFracAcyclicCover_iff_vecChiF_le]
  exact oriented_card_le_five_vecChiF_le_seven_fourths (toCovDigraph D) hOr hcard

/-! ### 5.4 Order-`6` `QR₇ - 0` Rigidity Theorem (`Astra #121 §1.3`) -/

/-- The quadratic-residue tournament `QR₇ - 0` on `Fin 6` (representing `{1, …, 6} ⊂ ℤ / 7ℤ` via
`i ↦ i + 1`): `i → j` iff `(j - i) mod 7 ∈ {1, 2, 4}`. -/
def QR7Minus0 : Coverage.Digraph (Fin 6) where
  adj i j :=
    (j.val + 7 - i.val) % 7 = 1 ∨
    (j.val + 7 - i.val) % 7 = 2 ∨
    (j.val + 7 - i.val) % 7 = 4
  loopless i h := by fin_cases i <;> simp at h

theorem QR7Minus0_isTournament : QR7Minus0.IsTournament := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [QR7Minus0] at hij ⊢

/-- `QR₇ - 0` contains NO acyclic 4-vertex subset. -/
theorem QR7Minus0_no_acyclic_fourSet (S : Finset (Fin 6)) (hS : S.card = 4) :
    ¬ QR7Minus0.IsAcyclicSet S := by
  intro hA
  have hc2 : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  obtain ⟨i, j, hij, heq⟩ := Finset.card_eq_two.mp hc2
  have hmem : ∀ x : Fin 6, x ≠ i → x ≠ j → x ∈ S := fun x hxi hxj => by
    by_contra hx
    have : x ∈ ({i, j} : Finset (Fin 6)) := heq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at this
    exact this.elim hxi hxj
  have hit : ∀ a b c : Fin 6,
      QR7Minus0.adj a b → QR7Minus0.adj b c → QR7Minus0.adj c a →
      a ≠ i → a ≠ j → b ≠ i → b ≠ j → c ≠ i → c ≠ j → False :=
    fun a b c h1 h2 h3 ha1 ha2 hb1 hb2 hc1 hc2 =>
      not_cov_isAcyclicSet_of_c3 (hmem a ha1 ha2) (hmem b hb1 hb2) (hmem c hc1 hc2) h1 h2 h3 hA
  have h235 := hit 2 3 5 (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  have h134 := hit 1 3 4 (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  have h124 := hit 1 2 4 (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  have h045 := hit 0 4 5 (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  have h023 := hit 0 2 3 (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  have h015 := hit 0 1 5 (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  fin_cases i <;> fin_cases j
  all_goals
    first
    | exact absurd rfl hij
    | exact h235 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact h134 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact h124 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact h045 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact h023 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    | exact h015 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Exact Fractional Dichromatic Number of `QR₇ - 0`:** `QR7Minus0.vecChiF = 2`. -/
theorem QR7Minus0_vecChiF_eq_two : QR7Minus0.vecChiF = 2 := by
  apply le_antisymm
  · -- Upper bound `≤ 2`: partition `Fin 6` into the two transitive triples `{0, 1, 2}` and `{3, 4, 5}`.
    have hOr : QR7Minus0.IsOriented := fun u v h1 h2 => by
      fin_cases u <;> fin_cases v <;> simp [QR7Minus0] at h1 h2
    have h012 : QR7Minus0.IsAcyclicSet ({0, 1, 2} : Finset (Fin 6)) :=
      cov_isAcyclicSet_insert_source 0 (by simp [QR7Minus0]) (cov_isAcyclicSet_pair hOr 1 2)
    have h345 : QR7Minus0.IsAcyclicSet ({3, 4, 5} : Finset (Fin 6)) :=
      cov_isAcyclicSet_insert_source 3 (by simp [QR7Minus0]) (cov_isAcyclicSet_pair hOr 4 5)
    exact (vecChiF_le_of_weighted_list QR7Minus0 [(1, {0, 1, 2}), (1, {3, 4, 5})] 2
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact ⟨by norm_num, h012⟩
        · exact ⟨by norm_num, h345⟩)
      (by norm_num)
      (by intro v; fin_cases v <;> norm_num)).2
  · -- Lower bound `≥ 2`: every acyclic set has size `≤ 3`, so uniform dual `w ≡ 1` gives `6 / 3 = 2`.
    have hge := vecChiF_ge_of_dual_weights QR7Minus0 (fun _ => (1 : ℝ)) (fun _ => zero_le_one)
      (by norm_num : (0 : ℝ) < 3) (fun S hS => by
        have hle3 : S.card ≤ 3 := by
          by_contra hgt
          obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq (show 4 ≤ S.card by omega)
          exact QR7Minus0_no_acyclic_fourSet U hUcard (Coverage.Digraph.isAcyclicSet_subset hUsub hS)
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast hle3)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hge
    linarith

/-- Deleting ANY single arc `(a, b)` of `QR₇ - 0` creates a 4-vertex acyclic subset! -/
theorem QR7Minus0_delete_arc_has_acyclic_fourSet (a b : Fin 6) (hab : QR7Minus0.adj a b) :
    let D' : Coverage.Digraph (Fin 6) := {
      adj := fun u v => QR7Minus0.adj u v ∧ ¬ (u = a ∧ v = b)
      loopless := fun v h => QR7Minus0.loopless v h.1
    }
    ∃ S : Finset (Fin 6), S.card = 4 ∧ D'.IsAcyclicSet S := by
  intro D'
  have hmk : ∀ v0 v1 v2 v3 : Fin 6,
      v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
      (QR7Minus0.adj v1 v0 → v1 = a ∧ v0 = b) →
      (QR7Minus0.adj v2 v0 → v2 = a ∧ v0 = b) →
      (QR7Minus0.adj v2 v1 → v2 = a ∧ v1 = b) →
      (QR7Minus0.adj v3 v0 → v3 = a ∧ v0 = b) →
      (QR7Minus0.adj v3 v1 → v3 = a ∧ v1 = b) →
      (QR7Minus0.adj v3 v2 → v3 = a ∧ v2 = b) →
      ∃ S : Finset (Fin 6), S.card = 4 ∧ D'.IsAcyclicSet S := by
    intro v0 v1 v2 v3 h01 h02 h03 h12 h13 h23 r10 r20 r21 r30 r31 r32
    let S : Finset (Fin 6) := {v0, v1, v2, v3}
    have hScard : S.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
        Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    let rk : Fin 6 → ℕ := fun x =>
      if x = v0 then 0 else if x = v1 then 1 else if x = v2 then 2 else 3
    have hrk0 : rk v0 = 0 := by simp [rk]
    have hrk1 : rk v1 = 1 := by simp [rk, h01.symm]
    have hrk2 : rk v2 = 2 := by simp [rk, h02.symm, h12.symm]
    have hrk3 : rk v3 = 3 := by simp [rk, h03.symm, h13.symm, h23.symm]
    refine ⟨S, hScard, cov_isAcyclicSet_of_rank rk fun u hu v hv ⟨huv, hnotab⟩ => ?_⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
    all_goals
      first
      | exact absurd huv (QR7Minus0.loopless _)
      | exact absurd (r10 huv) hnotab
      | exact absurd (r20 huv) hnotab
      | exact absurd (r21 huv) hnotab
      | exact absurd (r30 huv) hnotab
      | exact absurd (r31 huv) hnotab
      | exact absurd (r32 huv) hnotab
      | (rw [hrk0, hrk1]; omega)
      | (rw [hrk0, hrk2]; omega)
      | (rw [hrk0, hrk3]; omega)
      | (rw [hrk1, hrk2]; omega)
      | (rw [hrk1, hrk3]; omega)
      | (rw [hrk2, hrk3]; omega)
  fin_cases a <;> fin_cases b <;> simp [QR7Minus0] at hab
  · exact hmk 1 3 5 0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  · exact hmk 2 3 0 4 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  · exact hmk 3 4 5 0 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  · exact hmk 0 2 4 1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  · exact hmk 3 0 4 1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  · exact hmk 5 0 1 2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  · exact hmk 1 3 5 2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  · exact hmk 0 4 1 2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  · exact hmk 0 1 2 3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  · exact hmk 4 1 3 5 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  · exact hmk 1 5 2 3 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  · exact hmk 0 1 2 4 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  · exact hmk 3 5 0 4 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  · exact hmk 0 1 5 2 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])
  · exact hmk 1 2 3 5 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0]) (by simp [QR7Minus0])

/-- **Strict `< 2` Bound with an Acyclic 4-Set:**
Every 6-vertex oriented graph containing an acyclic 4-set satisfies `D.vecChiF ≤ 17 / 9 < 2`
via an explicit fractional acyclic cover. -/
theorem oriented_card_six_with_acyclic_fourSet_vecChiF_le_17_9
    {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (hOr : D.IsOriented) (hcard : Fintype.card V = 6)
    (U : Finset V) (hUcard : U.card = 4) (hUac : D.IsAcyclicSet U) :
    D.vecChiF ≤ 17 / 9 := by
  have hc2 : (Finset.univ \ U).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, hcard, hUcard]
  obtain ⟨x₀, y₀, hxy0, heq0⟩ := Finset.card_eq_two.mp hc2
  -- Orient `(x, y)` so that `¬ D.adj y x`.
  have hxy_pick : ∃ x y : V, x ≠ y ∧ Finset.univ \ U = {x, y} ∧ ¬ D.adj y x := by
    by_cases hyx : D.adj y₀ x₀
    · exact ⟨y₀, x₀, hxy0.symm, by rw [heq0, Finset.pair_comm], hOr y₀ x₀ hyx⟩
    · exact ⟨x₀, y₀, hxy0, heq0, hyx⟩
  obtain ⟨x, y, hxy_ne, hcompl_eq, hnyx⟩ := hxy_pick
  have hx_notU : x ∉ U := (Finset.mem_sdiff.mp (by rw [hcompl_eq]; simp : x ∈ Finset.univ \ U)).2
  have hy_notU : y ∉ U := (Finset.mem_sdiff.mp (by rw [hcompl_eq]; simp : y ∈ Finset.univ \ U)).2
  have hpart : ∀ v : V, v ∈ U ∨ v = x ∨ v = y := fun v => by
    by_cases hv : v ∈ U
    · exact Or.inl hv
    · right
      have : v ∈ ({x, y} : Finset V) := hcompl_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      simpa using this
  let U₀ : Finset V := U.filter fun u => D.adj y u ∧ D.adj u x
  let U₁ : Finset V := U \ U₀
  have hS1_ac : D.IsAcyclicSet (insert x U₀) :=
    cov_isAcyclicSet_insert_sink x
      (fun u hu => hOr u x (Finset.mem_filter.mp hu).2.2)
      (Coverage.Digraph.isAcyclicSet_subset (Finset.filter_subset _ _) hUac)
  have hS2_ac : D.IsAcyclicSet (insert y U₀) :=
    cov_isAcyclicSet_insert_source y
      (fun u hu => hOr y u (Finset.mem_filter.mp hu).2.1)
      (Coverage.Digraph.isAcyclicSet_subset (Finset.filter_subset _ _) hUac)
  by_cases hU1_emp : U₁ = ∅
  · -- All of `U` lies in `U₀`: `{x, y}`, `insert x U₀`, `insert y U₀` at weight `1 / 2` give `3 / 2`.
    have hU0_eq : U₀ = U := Finset.Subset.antisymm (Finset.filter_subset _ _) (fun u hu => by
      by_contra hnot
      exact Finset.notMem_empty u (hU1_emp ▸ Finset.mem_sdiff.mpr ⟨hu, hnot⟩))
    have hle := (vecChiF_le_of_weighted_list D
      [(1 / 2, {x, y}), (1 / 2, insert x U₀), (1 / 2, insert y U₀)] (3 / 2)
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨by norm_num, cov_isAcyclicSet_pair hOr x y⟩
        · exact ⟨by norm_num, hS1_ac⟩
        · exact ⟨by norm_num, hS2_ac⟩)
      (by norm_num)
      (by
        intro v
        rw [list_filter_sum_eq]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        have hnn : ∀ (S : Finset V), (0 : ℝ) ≤ if v ∈ S then 1 / 2 else 0 := fun _ => by split_ifs <;> norm_num
        rcases hpart v with hvU | hvx | hvy
        · have hv0 : v ∈ U₀ := hU0_eq ▸ hvU
          have h2 : v ∈ insert x U₀ := Finset.mem_insert_of_mem hv0
          have h3 : v ∈ insert y U₀ := Finset.mem_insert_of_mem hv0
          have h1n := hnn {x, y}
          simp only [h2, h3, ↓reduceIte]; linarith
        · have h1 : v ∈ ({x, y} : Finset V) := by simp [hvx]
          have h2 : v ∈ insert x U₀ := by simp [hvx]
          have h3n := hnn (insert y U₀)
          simp only [h1, h2, ↓reduceIte]; linarith
        · have h1 : v ∈ ({x, y} : Finset V) := by simp [hvy]
          have h3 : v ∈ insert y U₀ := by simp [hvy]
          have h2n := hnn (insert x U₀)
          simp only [h1, h3, ↓reduceIte]; linarith)).2
    linarith
  · -- `k = |U₁| ∈ {1, 2, 3, 4}`: explicit fractional cover of weight `(4k + 1) / (2k + 1) ≤ 17 / 9`!
    set k : ℕ := U₁.card
    have hk_pos : 1 ≤ k := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU1_emp)
    have hk_le4 : k ≤ 4 := (Finset.card_le_card Finset.sdiff_subset).trans (le_of_eq hUcard)
    have hd_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
    let wU : ℝ := (2 * (k : ℝ) - 1) / (2 * (k : ℝ) + 1)
    let wa : ℝ := 1 / (2 * (k : ℝ) + 1)
    let wC : ℝ := 2 / (2 * (k : ℝ) + 1)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    have hwU_nn : 0 ≤ wU := div_nonneg (by linarith) hd_pos.le
    have hwa_nn : 0 ≤ wa := div_nonneg zero_le_one hd_pos.le
    have hwC_nn : 0 ≤ wC := div_nonneg (by norm_num) hd_pos.le
    have htri_ac : ∀ u ∈ U₁, D.IsAcyclicSet ({u, x, y} : Finset V) := fun u hu =>
      cov_isAcyclicSet_triple_of_not_c3 hOr hnyx fun h =>
        (Finset.mem_sdiff.mp hu).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, h⟩)
    let z : Finset V → ℝ := fun S =>
      (if S = U then wU else 0) +
      (if S = insert x U₀ then wa else 0) +
      (if S = insert y U₀ then wa else 0) +
      ∑ u ∈ U₁, if S = ({u, x, y} : Finset V) then wC else 0
    have hz_nn : ∀ S : Finset V, 0 ≤ z S := fun S =>
      add_nonneg (add_nonneg (add_nonneg (by split_ifs <;> linarith) (by split_ifs <;> linarith))
        (by split_ifs <;> linarith))
        (Finset.sum_nonneg fun u _ => by split_ifs <;> linarith)
    have hz_ac : ∀ S : Finset V, 0 < z S → D.IsAcyclicSet S := fun S hpos => by
      by_cases h1 : S = U
      · exact h1 ▸ hUac
      · by_cases h2 : S = insert x U₀
        · exact h2 ▸ hS1_ac
        · by_cases h3 : S = insert y U₀
          · exact h3 ▸ hS2_ac
          · have hex : ∃ u ∈ U₁, S = ({u, x, y} : Finset V) := by
              by_contra hno; push Not at hno
              have h0 : z S = 0 := by
                simp only [z, h1, h2, h3, ↓reduceIte, add_zero, zero_add]
                exact Finset.sum_eq_zero fun u hu => by simp [hno u hu]
              linarith
            obtain ⟨u, hu, rfl⟩ := hex
            exact htri_ac u hu
    have hz_sum : ∑ S : Finset V, z S ≤ 17 / 9 := by
      have htot : ∑ S : Finset V, z S = wU + wa + wa + (k : ℝ) * wC := by
        simp only [z, Finset.sum_add_distrib]
        have hs1 : ∑ S : Finset V, (if S = U then wU else 0) = wU := by simp
        have hs2 : ∑ S : Finset V, (if S = insert x U₀ then wa else 0) = wa := by simp
        have hs3 : ∑ S : Finset V, (if S = insert y U₀ then wa else 0) = wa := by simp
        have hs4 : ∑ S : Finset V, ∑ u ∈ U₁, (if S = ({u, x, y} : Finset V) then wC else 0) =
            (k : ℝ) * wC := by
          rw [Finset.sum_comm]
          simp [k, nsmul_eq_mul]
        rw [hs1, hs2, hs3, hs4]
      rw [htot]
      have hkR : (k : ℝ) ≤ 4 := by exact_mod_cast hk_le4
      have hval : wU + wa + wa + (k : ℝ) * wC = (4 * (k : ℝ) + 1) / (2 * (k : ℝ) + 1) := by
        dsimp only [wU, wa, wC]; field_simp [ne_of_gt hd_pos]; ring
      rw [hval, div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 9)]
      linarith
    have hz_cov : ∀ v : V, 1 ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), z S := by
      intro v
      have hsplit : ∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), z S =
          (if v ∈ U then wU else 0) +
          (if v ∈ insert x U₀ then wa else 0) +
          (if v ∈ insert y U₀ then wa else 0) +
          ∑ u ∈ U₁, if v ∈ ({u, x, y} : Finset V) then wC else 0 := by
        simp only [z, Finset.sum_add_distrib]
        have hsing : ∀ (T : Finset V) (r : ℝ),
            ∑ S ∈ Finset.univ.filter (fun S : Finset V => v ∈ S), (if S = T then r else 0) =
              if v ∈ T then r else 0 := fun T r => by
          by_cases hvT : v ∈ T
          · rw [ite_eq_left hvT, Finset.sum_eq_single T (fun S _ hne => by simp [hne])
              (fun h => absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hvT⟩) h)]
            simp
          · rw [ite_eq_right hvT]
            exact Finset.sum_eq_zero fun S hS => by
              have hne : S ≠ T := fun h => hvT (h ▸ (Finset.mem_filter.mp hS).2)
              simp [hne]
        rw [hsing U wU, hsing (insert x U₀) wa, hsing (insert y U₀) wa, Finset.sum_comm]
        congr 1
        exact Finset.sum_congr rfl fun u _ => hsing {u, x, y} wC
      rw [hsplit]
      rcases hpart v with hvU | hvx | hvy
      · by_cases hv0 : v ∈ U₀
        · have hv2 : v ∈ insert x U₀ := Finset.mem_insert_of_mem hv0
          have hv3 : v ∈ insert y U₀ := Finset.mem_insert_of_mem hv0
          have hnn : 0 ≤ ∑ u ∈ U₁, if v ∈ ({u, x, y} : Finset V) then wC else 0 :=
            Finset.sum_nonneg fun u _ => by split_ifs <;> linarith
          simp only [hvU, hv2, hv3, ↓reduceIte]
          have h1 : wU + wa + wa = 1 := by dsimp only [wU, wa]; field_simp [ne_of_gt hd_pos]; ring
          linarith
        · have hv1 : v ∈ U₁ := Finset.mem_sdiff.mpr ⟨hvU, hv0⟩
          have hle_sum : wC ≤ ∑ u ∈ U₁, if v ∈ ({u, x, y} : Finset V) then wC else 0 := by
            calc wC = if v ∈ ({v, x, y} : Finset V) then wC else 0 := by simp
              _ ≤ _ := Finset.single_le_sum (f := fun u => if v ∈ ({u, x, y} : Finset V) then wC else 0)
                  (fun u _ => by split_ifs <;> linarith) hv1
          have hnn2 : 0 ≤ (if v ∈ insert x U₀ then wa else 0) := by split_ifs <;> linarith
          have hnn3 : 0 ≤ (if v ∈ insert y U₀ then wa else 0) := by split_ifs <;> linarith
          have h1 : wU + wC = 1 := by dsimp only [wU, wC]; field_simp [ne_of_gt hd_pos]; ring
          simp only [hvU, ↓reduceIte]
          linarith
      · rw [hvx]
        have hx2 : x ∈ insert x U₀ := Finset.mem_insert_self _ _
        have hsum_c : ∑ u ∈ U₁, (if x ∈ ({u, x, y} : Finset V) then wC else 0) = (k : ℝ) * wC := by
          have : ∀ u ∈ U₁, x ∈ ({u, x, y} : Finset V) := fun u _ => by simp
          calc _ = ∑ _u ∈ U₁, wC := Finset.sum_congr rfl fun u hu => by simp [this u hu]
            _ = (k : ℝ) * wC := by simp [k, nsmul_eq_mul]
        have hnn1 : 0 ≤ (if x ∈ U then wU else 0) := by simp [hx_notU]
        have hnn3 : 0 ≤ (if x ∈ insert y U₀ then wa else 0) := by split_ifs <;> linarith
        have h1 : wa + (k : ℝ) * wC = 1 := by dsimp only [wa, wC]; field_simp [ne_of_gt hd_pos]; ring
        rw [hsum_c]; simp only [hx2, ↓reduceIte]; linarith
      · rw [hvy]
        have hy3 : y ∈ insert y U₀ := Finset.mem_insert_self _ _
        have hsum_c : ∑ u ∈ U₁, (if y ∈ ({u, x, y} : Finset V) then wC else 0) = (k : ℝ) * wC := by
          have : ∀ u ∈ U₁, y ∈ ({u, x, y} : Finset V) := fun u _ => by simp
          calc _ = ∑ _u ∈ U₁, wC := Finset.sum_congr rfl fun u hu => by simp [this u hu]
            _ = (k : ℝ) * wC := by simp [k, nsmul_eq_mul]
        have hnn1 : 0 ≤ (if y ∈ U then wU else 0) := by simp [hy_notU]
        have hnn2 : 0 ≤ (if y ∈ insert x U₀ then wa else 0) := by split_ifs <;> linarith
        have h1 : wa + (k : ℝ) * wC = 1 := by dsimp only [wa, wC]; field_simp [ne_of_gt hd_pos]; ring
        rw [hsum_c]; simp only [hy3, ↓reduceIte]; linarith
    exact (D.hasFracAcyclicCover_iff_vecChiF_le (17 / 9)).mp ⟨z, hz_nn, hz_ac, hz_sum, hz_cov⟩

/-- **Uniqueness of `QR₇ - 0` among 6-Vertex Tournaments Without an Acyclic 4-Set:**
Every 6-vertex tournament with no acyclic 4-set is isomorphic to `QR7Minus0`! -/
theorem tournament_card_six_no_acyclic_fourSet_iso_QR7Minus0
    {V : Type*} [Fintype V] [DecidableEq V]
    (T : Coverage.Digraph V) (hT : T.IsTournament) (hcard : Fintype.card V = 6)
    (hno4 : ∀ U : Finset V, U.card = 4 → ¬ T.IsAcyclicSet U) :
    ∃ e : V ≃ Fin 6, ∀ u v : V, T.adj u v ↔ QR7Minus0.adj (e u) (e v) := by
  have hOr : T.IsOriented := fun u v huv hvu => by
    have hne : u ≠ v := fun h => T.loopless u (h ▸ huv)
    rcases hT u v hne with ⟨_, h⟩ | ⟨_, h⟩
    · exact h hvu
    · exact h huv
  let outN (v : V) : Finset V := Finset.univ.filter fun u => T.adj v u
  let inN (v : V) : Finset V := Finset.univ.filter fun u => T.adj u v
  have hdeg_le3 : ∀ v : V, (outN v).card ≤ 3 := by
    intro v; by_contra hgt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (show 4 ≤ (outN v).card by omega)
    obtain ⟨U, hUsub, hUcard, hUac⟩ := tournament_four_subset_exists_acyclic_triple hT hScard
    have hv_not : v ∉ U := fun hv => T.loopless v (Finset.mem_filter.mp (hSsub (hUsub hv))).2
    exact hno4 (insert v U) (by rw [Finset.card_insert_of_notMem hv_not, hUcard])
      (cov_isAcyclicSet_insert_source v
        (fun u hu => hOr v u (Finset.mem_filter.mp (hSsub (hUsub hu))).2) hUac)
  have hindeg_le3 : ∀ v : V, (inN v).card ≤ 3 := by
    intro v; by_contra hgt
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq (show 4 ≤ (inN v).card by omega)
    obtain ⟨U, hUsub, hUcard, hUac⟩ := tournament_four_subset_exists_acyclic_triple hT hScard
    have hv_not : v ∉ U := fun hv => T.loopless v (Finset.mem_filter.mp (hSsub (hUsub hv))).2
    exact hno4 (insert v U) (by rw [Finset.card_insert_of_notMem hv_not, hUcard])
      (cov_isAcyclicSet_insert_sink v
        (fun u hu => hOr u v (Finset.mem_filter.mp (hSsub (hUsub hu))).2) hUac)
  have hio_sum : ∀ v : V, (outN v).card + (inN v).card = 5 := by
    intro v
    have hdisj : Disjoint (outN v) (inN v) := Finset.disjoint_left.mpr fun u h1 h2 =>
      hOr v u (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hun : outN v ∪ inN v = Finset.univ.erase v := by
      ext u; simp only [Finset.mem_union, outN, inN, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_erase]
      constructor
      · rintro (h | h)
        · exact ⟨fun heq => T.loopless v (heq ▸ h), trivial⟩
        · exact ⟨fun heq => T.loopless v (heq ▸ h), trivial⟩
      · rintro ⟨hne, _⟩
        rcases hT v u hne.symm with ⟨h, _⟩ | ⟨h, _⟩
        · exact Or.inl h
        · exact Or.inr h
    rw [← Finset.card_union_of_disjoint hdisj, hun, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, hcard]
  have hdeg_ge2 : ∀ v : V, 2 ≤ (outN v).card := fun v => by
    have := hio_sum v; have := hindeg_le3 v; omega
  -- Total arcs = 15, so some vertex `v₁` has `d⁺(v₁) = 3`.
  have hsum_out : ∑ v : V, (outN v).card = 15 := by
    have h2 : 2 * ∑ v : V, (outN v).card = 30 := by
      have hpair : ∑ u : V, ∑ v : V, (if T.adj u v then 1 else 0) +
          ∑ u : V, ∑ v : V, (if T.adj v u then 1 else 0) =
          ∑ u : V, ∑ v : V, (if u ≠ v then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : u = v
        · subst huv; simp [T.loopless]
        · rcases hT u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [huv, h1, h2]
      have hcomm : ∑ u : V, ∑ v : V, (if T.adj v u then 1 else 0) =
          ∑ u : V, ∑ v : V, (if T.adj u v then 1 else 0) := Finset.sum_comm
      have hoff : ∑ u : V, ∑ v : V, (if u ≠ v then 1 else 0) = 30 := by
        calc _ = ∑ u : V, (Finset.univ.erase u).card := Finset.sum_congr rfl fun u _ => by
                rw [← Finset.card_filter]; congr 1; ext v; simp [ne_comm]
          _ = ∑ _u : V, 5 := Finset.sum_congr rfl fun u _ => by
                rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
          _ = 30 := by simp [hcard]
      have hfilt : ∑ u : V, (outN u).card = ∑ u : V, ∑ v : V, (if T.adj u v then 1 else 0) :=
        Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
      omega
    omega
  have hex3 : ∃ v1 : V, (outN v1).card = 3 := by
    by_contra hno; push Not at hno
    have hle : ∑ v : V, (outN v).card ≤ ∑ _v : V, 2 :=
      Finset.sum_le_sum fun v _ => by have := hdeg_le3 v; have := hno v; omega
    simp [hcard] at hle; omega
  obtain ⟨v1, hv1_3⟩ := hex3
  have hv1_in2 : (inN v1).card = 2 := by have := hio_sum v1; omega
  obtain ⟨a₀, b₀, c₀, hab0, hac0, hbc0, hO_eq⟩ := Finset.card_eq_three.mp hv1_3
  have hv1a0 : T.adj v1 a₀ := (Finset.mem_filter.mp (by rw [hO_eq]; simp : a₀ ∈ outN v1)).2
  have hv1b0 : T.adj v1 b₀ := (Finset.mem_filter.mp (by rw [hO_eq]; simp : b₀ ∈ outN v1)).2
  have hv1c0 : T.adj v1 c₀ := (Finset.mem_filter.mp (by rw [hO_eq]; simp : c₀ ∈ outN v1)).2
  -- `outN v1` must be a directed 3-cycle `a → b → c → a`.
  have hcyc_O : ∃ a b c : V, outN v1 = {a, b, c} ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T.adj v1 a ∧ T.adj v1 b ∧ T.adj v1 c ∧
      T.adj a b ∧ T.adj b c ∧ T.adj c a := by
    have hnot_ac : ¬ T.IsAcyclicSet (outN v1) := fun hac => by
      have hv1_not : v1 ∉ outN v1 := fun h => T.loopless v1 (Finset.mem_filter.mp h).2
      exact hno4 (insert v1 (outN v1)) (by rw [Finset.card_insert_of_notMem hv1_not, hv1_3])
        (cov_isAcyclicSet_insert_source v1
          (fun u hu => hOr v1 u (Finset.mem_filter.mp hu).2) hac)
    rcases hT a₀ b₀ hab0 with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
    rcases hT b₀ c₀ hbc0 with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
    rcases hT c₀ a₀ hac0.symm with ⟨h3, _⟩ | ⟨h3, _⟩
    · exact ⟨a₀, b₀, c₀, hO_eq, hab0, hac0, hbc0, hv1a0, hv1b0, hv1c0, h1, h2, h3⟩
    · exact absurd (hO_eq ▸ cov_isAcyclicSet_insert_source a₀
        (fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl; exact hOr _ _ h1; exact hOr _ _ h3)
        (cov_isAcyclicSet_pair hOr b₀ c₀)) hnot_ac
    · exact absurd (by
        have : outN v1 = insert b₀ {a₀, c₀} := by rw [hO_eq]; ext u; simp; tauto
        rw [this]
        exact cov_isAcyclicSet_insert_sink b₀ (fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl; exact hOr _ _ h1; exact hOr _ _ h2)
          (cov_isAcyclicSet_pair hOr a₀ c₀)) hnot_ac
    · exact absurd (hO_eq ▸ cov_isAcyclicSet_insert_source a₀
        (fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl; exact hOr _ _ h1; exact hOr _ _ h3)
        (cov_isAcyclicSet_pair hOr b₀ c₀)) hnot_ac
    · exact absurd (hO_eq ▸ cov_isAcyclicSet_insert_sink a₀
        (fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl; exact hOr _ _ h1; exact hOr _ _ h3)
        (cov_isAcyclicSet_pair hOr b₀ c₀)) hnot_ac
    · exact absurd (by
        have : outN v1 = insert b₀ {a₀, c₀} := by rw [hO_eq]; ext u; simp; tauto
        rw [this]
        exact cov_isAcyclicSet_insert_source b₀ (fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl; exact hOr _ _ h1; exact hOr _ _ h2)
          (cov_isAcyclicSet_pair hOr a₀ c₀)) hnot_ac
    · exact absurd (hO_eq ▸ cov_isAcyclicSet_insert_sink a₀
        (fun u hu => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl; exact hOr _ _ h1; exact hOr _ _ h3)
        (cov_isAcyclicSet_pair hOr b₀ c₀)) hnot_ac
    · exact ⟨a₀, c₀, b₀, by rw [hO_eq]; ext u; simp; tauto,
        hac0, hab0, hbc0.symm, hv1a0, hv1c0, hv1b0, h3, h2, h1⟩
  obtain ⟨a1, b1, c1, hO1, hab1, hac1, hbc1, hv1a1, hv1b1, hv1c1, ha1b1, hb1c1, hc1a1⟩ := hcyc_O
  -- Extract `inN v1 = {p, q}` with `p → q`.
  obtain ⟨p₀, q₀, hpq0, hI_eq0⟩ := Finset.card_eq_two.mp hv1_in2
  have hpq_pick : ∃ p q : V, p ≠ q ∧ inN v1 = {p, q} ∧ T.adj p q ∧ T.adj p v1 ∧ T.adj q v1 := by
    have hp0 : T.adj p₀ v1 := (Finset.mem_filter.mp (by rw [hI_eq0]; simp : p₀ ∈ inN v1)).2
    have hq0 : T.adj q₀ v1 := (Finset.mem_filter.mp (by rw [hI_eq0]; simp : q₀ ∈ inN v1)).2
    rcases hT p₀ q₀ hpq0 with ⟨h, _⟩ | ⟨h, _⟩
    · exact ⟨p₀, q₀, hpq0, hI_eq0, h, hp0, hq0⟩
    · exact ⟨q₀, p₀, hpq0.symm, by rw [hI_eq0, Finset.pair_comm], h, hq0, hp0⟩
  obtain ⟨p, q, hpq_ne, hI_eq, hpq, hpv1, hqv1⟩ := hpq_pick
  -- Neither `p` nor `q` can beat two vertices of `outN v1`.
  have hnot_two_in : ∀ w ∈ inN v1, ∀ u₁ u₂ : V, u₁ ∈ outN v1 → u₂ ∈ outN v1 → u₁ ≠ u₂ →
      T.adj w u₁ → T.adj w u₂ → False := by
    intro w hw u₁ u₂ hu1 hu2 hu12 hwu1 hwu2
    have hwv1 : T.adj w v1 := (Finset.mem_filter.mp hw).2
    have hv1u1 : T.adj v1 u₁ := (Finset.mem_filter.mp hu1).2
    have hv1u2 : T.adj v1 u₂ := (Finset.mem_filter.mp hu2).2
    have hwv1_ne : w ≠ v1 := fun h => T.loopless w (h ▸ hwv1)
    have hwu1_ne : w ≠ u₁ := fun h => T.loopless w (h ▸ hwu1)
    have hwu2_ne : w ≠ u₂ := fun h => T.loopless w (h ▸ hwu2)
    have hv1u1_ne : v1 ≠ u₁ := fun h => T.loopless v1 (h ▸ hv1u1)
    have hv1u2_ne : v1 ≠ u₂ := fun h => T.loopless v1 (h ▸ hv1u2)
    have h4c : ({w, v1, u₁, u₂} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hwv1_ne, hwu1_ne, hwu2_ne]),
        Finset.card_insert_of_notMem (by simp [hv1u1_ne, hv1u2_ne]),
        Finset.card_pair hu12]
    have h4ac : T.IsAcyclicSet ({w, v1, u₁, u₂} : Finset V) :=
      cov_isAcyclicSet_insert_source w (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hOr _ _ hwv1
        · exact hOr _ _ hwu1
        · exact hOr _ _ hwu2)
        (cov_isAcyclicSet_insert_source v1 (fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact hOr _ _ hv1u1; exact hOr _ _ hv1u2)
          (cov_isAcyclicSet_pair hOr u₁ u₂))
    exact hno4 {w, v1, u₁, u₂} h4c h4ac
  -- Helper: any 4 distinct vertices forming a transitive 4-chain `x1 → x2 → x3 → x4` (all 6 forward
  -- arcs) contradicts `hno4`.
  have hno_trans4 : ∀ x1 x2 x3 x4 : V,
      T.adj x1 x2 → T.adj x1 x3 → T.adj x1 x4 → T.adj x2 x3 → T.adj x2 x4 → T.adj x3 x4 → False := by
    intro x1 x2 x3 x4 h12 h13 h14 h23 h24 h34
    have h12_ne : x1 ≠ x2 := fun h => T.loopless x1 (h ▸ h12)
    have h13_ne : x1 ≠ x3 := fun h => T.loopless x1 (h ▸ h13)
    have h14_ne : x1 ≠ x4 := fun h => T.loopless x1 (h ▸ h14)
    have h23_ne : x2 ≠ x3 := fun h => T.loopless x2 (h ▸ h23)
    have h24_ne : x2 ≠ x4 := fun h => T.loopless x2 (h ▸ h24)
    have h34_ne : x3 ≠ x4 := fun h => T.loopless x3 (h ▸ h34)
    have h4c : ({x1, x2, x3, x4} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h12_ne, h13_ne, h14_ne]),
        Finset.card_insert_of_notMem (by simp [h23_ne, h24_ne]),
        Finset.card_pair h34_ne]
    have h4ac : T.IsAcyclicSet ({x1, x2, x3, x4} : Finset V) :=
      cov_isAcyclicSet_insert_source x1 (fun z hz => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hOr _ _ h12
        · exact hOr _ _ h13
        · exact hOr _ _ h14)
        (cov_isAcyclicSet_insert_source x2 (fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl; exact hOr _ _ h23; exact hOr _ _ h24)
          (cov_isAcyclicSet_pair hOr x3 x4))
    exact hno4 {x1, x2, x3, x4} h4c h4ac
  -- Since `d⁺(q) ≥ 2` and `q` only beats `v1` outside `outN v1`, `q` beats at least one vertex of `outN v1`!
  have hq_beats_O : ∃ u ∈ outN v1, T.adj q u := by
    by_contra hno; push Not at hno
    have hsub : outN q ⊆ {v1} := fun u hu => by
      have hqu : T.adj q u := (Finset.mem_filter.mp hu).2
      rw [Finset.mem_singleton]
      by_contra huv1
      rcases hT v1 u (Ne.symm huv1) with ⟨hv1u, _⟩ | ⟨huv1', _⟩
      · exact hno u (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1u⟩) hqu
      · have huI : u ∈ ({p, q} : Finset V) := hI_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv1'⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at huI
        rcases huI with rfl | rfl
        · exact hOr _ _ hpq hqu
        · exact T.loopless _ hqu
    have hle1 : (outN q).card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
    have hge2 := hdeg_ge2 q
    omega
  -- Rotate `(a1, b1, c1)` so that `q → a`!
  have hrot_abc : ∃ a b c : V, outN v1 = {a, b, c} ∧
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ T.adj v1 a ∧ T.adj v1 b ∧ T.adj v1 c ∧
      T.adj a b ∧ T.adj b c ∧ T.adj c a ∧ T.adj q a := by
    obtain ⟨u, huO, hqu⟩ := hq_beats_O
    rw [hO1] at huO
    simp only [Finset.mem_insert, Finset.mem_singleton] at huO
    rcases huO with hu | hu | hu
    · rw [hu] at hqu
      exact ⟨a1, b1, c1, hO1, hab1, hac1, hbc1, hv1a1, hv1b1, hv1c1, ha1b1, hb1c1, hc1a1, hqu⟩
    · rw [hu] at hqu
      exact ⟨b1, c1, a1, by rw [hO1]; ext z; simp; tauto,
        hbc1, hab1.symm, hac1.symm, hv1b1, hv1c1, hv1a1, hb1c1, hc1a1, ha1b1, hqu⟩
    · rw [hu] at hqu
      exact ⟨c1, a1, b1, by rw [hO1]; ext z; simp; tauto,
        hac1.symm, hbc1.symm, hab1, hv1c1, hv1a1, hv1b1, hc1a1, ha1b1, hb1c1, hqu⟩
  obtain ⟨a, b, c, hOabc, hab_ne, hac_ne, hbc_ne, hv1a, hv1b, hv1c, hab, hbc, hca, hqa⟩ := hrot_abc
  have hqI : q ∈ inN v1 := by rw [hI_eq]; simp
  have hpI : p ∈ inN v1 := by rw [hI_eq]; simp
  have haO : a ∈ outN v1 := by rw [hOabc]; simp
  have hbO : b ∈ outN v1 := by rw [hOabc]; simp
  have hcO : c ∈ outN v1 := by rw [hOabc]; simp
  have hdisj_IO : ∀ u ∈ inN v1, ∀ w ∈ outN v1, u ≠ w := fun u hu w hw h =>
    hOr v1 w (Finset.mem_filter.mp hw).2 (h ▸ (Finset.mem_filter.mp hu).2)
  have hqb_ne : q ≠ b := hdisj_IO q hqI b hbO
  have hqc_ne : q ≠ c := hdisj_IO q hqI c hcO
  have hpa_ne : p ≠ a := hdisj_IO p hpI a haO
  have hpb_ne : p ≠ b := hdisj_IO p hpI b hbO
  have hpc_ne : p ≠ c := hdisj_IO p hpI c hcO
  -- Since `q → a` and `q` cannot beat two vertices of `outN v1`, we get `b → q` and `c → q`!
  have hbq : T.adj b q := (hT q b hqb_ne).resolve_left (fun h => hnot_two_in q hqI a b haO hbO hab_ne hqa h.1) |>.1
  have hcq : T.adj c q := (hT q c hqc_ne).resolve_left (fun h => hnot_two_in q hqI a c haO hcO hac_ne hqa h.1) |>.1
  -- Now force `p → b`, `a → p`, `c → p`!
  have hpb : T.adj p b := by
    by_contra hnot
    have hbp : T.adj b p := (hT p b hpb_ne).resolve_left (fun h => hnot h.1) |>.1
    rcases hT p c hpc_ne with ⟨hpc, _⟩ | ⟨hcp, _⟩
    · exact hno_trans4 b p c q hbp hbc hbq hpc hpq hcq
    · exact hno_trans4 b c p q hbc hbp hbq hcp hcq hpq
  have hap : T.adj a p := (hT p a hpa_ne).resolve_left (fun h => hnot_two_in p hpI a b haO hbO hab_ne h.1 hpb) |>.1
  have hcp : T.adj c p := (hT p c hpc_ne).resolve_left (fun h => hnot_two_in p hpI b c hbO hcO hbc_ne hpb h.1) |>.1
  -- Map `0 ↦ v1, 1 ↦ c, 2 ↦ a, 3 ↦ p, 4 ↦ b, 5 ↦ q` (corresponding to `1, 2, 3, 4, 5, 6 ∈ (ℤ/7ℤ)*`)!
  let f : Fin 6 → V
    | 0 => v1
    | 1 => c
    | 2 => a
    | 3 => p
    | 4 => b
    | 5 => q
  have hv1c_ne : v1 ≠ c := fun h => T.loopless v1 (h ▸ hv1c)
  have hv1a_ne : v1 ≠ a := fun h => T.loopless v1 (h ▸ hv1a)
  have hv1p_ne : v1 ≠ p := fun h => T.loopless v1 (h ▸ hpv1)
  have hv1b_ne : v1 ≠ b := fun h => T.loopless v1 (h ▸ hv1b)
  have hv1q_ne : v1 ≠ q := fun h => T.loopless v1 (h ▸ hqv1)
  have hqa_ne : q ≠ a := fun h => T.loopless q (h ▸ hqa)
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
    all_goals
      first
      | exact absurd hij hv1c_ne | exact absurd hij hv1c_ne.symm
      | exact absurd hij hv1a_ne | exact absurd hij hv1a_ne.symm
      | exact absurd hij hv1p_ne | exact absurd hij hv1p_ne.symm
      | exact absurd hij hv1b_ne | exact absurd hij hv1b_ne.symm
      | exact absurd hij hv1q_ne | exact absurd hij hv1q_ne.symm
      | exact absurd hij hac_ne  | exact absurd hij hac_ne.symm
      | exact absurd hij hpc_ne  | exact absurd hij hpc_ne.symm
      | exact absurd hij hbc_ne  | exact absurd hij hbc_ne.symm
      | exact absurd hij hqc_ne  | exact absurd hij hqc_ne.symm
      | exact absurd hij hpa_ne  | exact absurd hij hpa_ne.symm
      | exact absurd hij hab_ne  | exact absurd hij hab_ne.symm
      | exact absurd hij hqa_ne  | exact absurd hij hqa_ne.symm
      | exact absurd hij hpb_ne  | exact absurd hij hpb_ne.symm
      | exact absurd hij hpq_ne  | exact absurd hij hpq_ne.symm
      | exact absurd hij hqb_ne  | exact absurd hij hqb_ne.symm
  let e : V ≃ Fin 6 := (Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by rw [Fintype.card_fin, hcard]⟩)).symm
  refine ⟨e, fun u v => ?_⟩
  have hrel : ∀ i j : Fin 6, T.adj (f i) (f j) ↔ QR7Minus0.adj i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [f, QR7Minus0]
    all_goals
      first
      | exact T.loopless _
      | exact hv1c | exact hv1a | exact hv1b | exact hpv1 | exact hqv1
      | exact hca | exact hcp | exact hcq | exact hap | exact hab | exact hqa
      | exact hpb | exact hpq | exact hbc | exact hbq
      | exact hOr _ _ hv1c | exact hOr _ _ hv1a | exact hOr _ _ hv1b
      | exact hOr _ _ hpv1 | exact hOr _ _ hqv1 | exact hOr _ _ hca
      | exact hOr _ _ hcp | exact hOr _ _ hcq | exact hOr _ _ hap
      | exact hOr _ _ hab | exact hOr _ _ hqa | exact hOr _ _ hpb
      | exact hOr _ _ hpq | exact hOr _ _ hbc | exact hOr _ _ hbq
  have h1 : f (e u) = u := Equiv.ofBijective_apply_symm_apply f _ u
  have h2 : f (e v) = v := Equiv.ofBijective_apply_symm_apply f _ v
  simpa [h1, h2] using hrel (e u) (e v)

/-- **Universal Order-`6` Fractional Dichromatic Bound (`vecChiF ≤ 2`):**
Every finite oriented graph on `6` vertices satisfies `D.vecChiF ≤ 2` (in fact is `2`-dicolorable
via a complementary pair of transitive triples). -/
theorem oriented_card_six_vecChiF_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (hOr : D.IsOriented) (hcard : Fintype.card V = 6) :
    D.vecChiF ≤ 2 := by
  obtain ⟨T, hT, hsub⟩ := exists_tournament_extension D hOr
  refine (Coverage.Digraph.vecChiF_mono_subdigraph hsub).trans ?_
  have hTOr : T.IsOriented := fun u v h1 h2 => by
    have hne : u ≠ v := fun h => T.loopless u (h ▸ h1)
    rcases hT u v hne with ⟨_, h⟩ | ⟨_, h⟩
    · exact h h2
    · exact h h1
  let outN (v : V) : Finset V := Finset.univ.filter fun u => T.adj v u
  let Tri : Finset (Finset V) := (Finset.univ : Finset V).powersetCard 3
  let Trans3 : Finset (Finset V) := Tri.filter T.IsAcyclicSet
  -- Count transitive triples via unique-source injection `(v, {x, y}) ↦ {v, x, y}`.
  let SrcPairs := (Finset.univ : Finset V).sigma fun v => (outN v).powersetCard 2
  have hTrans_ge : ∑ v : V, (outN v).card.choose 2 ≤ Trans3.card := by
    have hSrc_card : SrcPairs.card = ∑ v : V, (outN v).card.choose 2 := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun v _ => Finset.card_powersetCard 2 (outN v)
    rw [← hSrc_card]
    refine Finset.card_le_card_of_injOn (fun p => insert p.1 p.2) ?_ ?_
    · intro ⟨v, P⟩ hp
      obtain ⟨_, hP⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hPsub, hPcard⟩ := Finset.mem_powersetCard.mp hP
      have hv_notP : v ∉ P := fun hv => T.loopless v (Finset.mem_filter.mp (hPsub hv)).2
      obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hPcard
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_insert_of_notMem hv_notP, hPcard]⟩,
        cov_isAcyclicSet_insert_source v
          (fun u hu => hTOr v u (Finset.mem_filter.mp (hPsub hu)).2)
          (cov_isAcyclicSet_pair hTOr x y)⟩
    · intro ⟨v₁, P₁⟩ h1 ⟨v₂, P₂⟩ h2 heq
      dsimp only at heq
      obtain ⟨_, hP1⟩ := Finset.mem_sigma.mp h1
      obtain ⟨_, hP2⟩ := Finset.mem_sigma.mp h2
      obtain ⟨hP1sub, _⟩ := Finset.mem_powersetCard.mp hP1
      obtain ⟨hP2sub, _⟩ := Finset.mem_powersetCard.mp hP2
      have hv1_not : v₁ ∉ P₁ := fun hv => T.loopless v₁ (Finset.mem_filter.mp (hP1sub hv)).2
      have hv2_not : v₂ ∉ P₂ := fun hv => T.loopless v₂ (Finset.mem_filter.mp (hP2sub hv)).2
      have hv_eq : v₁ = v₂ := by
        by_contra hne
        have hv1_in : v₁ ∈ insert v₂ P₂ := heq ▸ Finset.mem_insert_self v₁ P₁
        have hv1_P2 : v₁ ∈ P₂ := (Finset.mem_insert.mp hv1_in).resolve_left hne
        have hv2_in : v₂ ∈ insert v₁ P₁ := heq.symm ▸ Finset.mem_insert_self v₂ P₂
        have hv2_P1 : v₂ ∈ P₁ := (Finset.mem_insert.mp hv2_in).resolve_left (Ne.symm hne)
        exact hTOr v₁ v₂ (Finset.mem_filter.mp (hP1sub hv2_P1)).2
          (Finset.mem_filter.mp (hP2sub hv1_P2)).2
      subst hv_eq
      have hP_eq : P₁ = P₂ := by
        have := congrArg (fun S : Finset V => S.erase v₁) heq
        simpa [Finset.erase_insert hv1_not, Finset.erase_insert hv2_not] using this
      subst hP_eq; rfl
  have hsum_out : ∑ v : V, (outN v).card = 15 := by
    have h2 : 2 * ∑ v : V, (outN v).card = 30 := by
      have hpair : ∑ u : V, ∑ v : V, (if T.adj u v then 1 else 0) +
          ∑ u : V, ∑ v : V, (if T.adj v u then 1 else 0) =
          ∑ u : V, ∑ v : V, (if u ≠ v then 1 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases huv : u = v
        · subst huv; simp [T.loopless]
        · rcases hT u v huv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [huv, h1, h2]
      have hcomm : ∑ u : V, ∑ v : V, (if T.adj v u then 1 else 0) =
          ∑ u : V, ∑ v : V, (if T.adj u v then 1 else 0) := Finset.sum_comm
      have hoff : ∑ u : V, ∑ v : V, (if u ≠ v then 1 else 0) = 30 := by
        calc _ = ∑ u : V, (Finset.univ.erase u).card := Finset.sum_congr rfl fun u _ => by
                rw [← Finset.card_filter]; congr 1; ext v; simp [ne_comm]
          _ = ∑ _u : V, 5 := Finset.sum_congr rfl fun u _ => by
                rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, hcard]
          _ = 30 := by simp [hcard]
      have hfilt : ∑ u : V, (outN u).card = ∑ u : V, ∑ v : V, (if T.adj u v then 1 else 0) :=
        Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
      omega
    omega
  have hge12 : 12 ≤ Trans3.card := by
    have hquad : ∀ d : ℕ, (4 : ℤ) * (d : ℤ) - 6 ≤ 2 * ((d.choose 2 : ℕ) : ℤ) := fun d => by
      have hch : 2 * d.choose 2 = d * (d - 1) := by
        rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self d).two_dvd
      have hchZ : (2 : ℤ) * ((d.choose 2 : ℕ) : ℤ) = (d : ℤ) * ((d : ℤ) - 1) := by
        cases d with
        | zero => simp
        | succ m =>
          have : (2 * ((m + 1).choose 2) : ℤ) = ((m + 1) * m : ℤ) := by exact_mod_cast hch
          push_cast at this ⊢; linarith
      have hsq : 0 ≤ ((d : ℤ) - 2) * ((d : ℤ) - 3) := by
        by_cases h2 : d ≤ 2
        · interval_cases d <;> norm_num
        · nlinarith
      nlinarith
    have hsumZ : (24 : ℤ) ≤ 2 * ((∑ v : V, (outN v).card.choose 2 : ℕ) : ℤ) := by
      have h1 : ∑ v : V, ((4 : ℤ) * ((outN v).card : ℤ) - 6) ≤
          ∑ v : V, (2 : ℤ) * (((outN v).card.choose 2 : ℕ) : ℤ) :=
        Finset.sum_le_sum fun v _ => hquad (outN v).card
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, hcard,
        ← Finset.mul_sum, ← Nat.cast_sum, hsum_out, ← Nat.cast_sum] at h1
      simpa using h1
    omega
  -- Pigeonhole on the 20 triples: `Trans3` and `Trans3.image (univ \ ·)` must intersect!
  let complF : Finset V → Finset V := fun S => Finset.univ \ S
  have hcompl_sub : Trans3.image complF ⊆ Tri := fun R hR => by
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hR
    have hSc : S.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, hcard, hSc]⟩
  have hcompl_inj : Function.Injective complF := fun A B h => by
    have := congrArg complF h
    simpa [complF, Finset.sdiff_sdiff_eq_self (Finset.subset_univ A),
      Finset.sdiff_sdiff_eq_self (Finset.subset_univ B)] using this
  have hnot_disj : ¬ Disjoint Trans3 (Trans3.image complF) := by
    intro hdisj
    have hTri_card : Tri.card = 20 := by
      rw [Finset.card_powersetCard, Finset.card_univ, hcard]; decide
    have hun := Finset.card_le_card (Finset.union_subset (Finset.filter_subset T.IsAcyclicSet Tri) hcompl_sub)
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hcompl_inj, hTri_card] at hun
    omega
  rw [Finset.not_disjoint_iff] at hnot_disj
  obtain ⟨S, hS1, hS2⟩ := hnot_disj
  obtain ⟨S', hS', hS'_eq⟩ := Finset.mem_image.mp hS2
  have hS_ac : T.IsAcyclicSet S := (Finset.mem_filter.mp hS1).2
  have hS'_ac : T.IsAcyclicSet S' := (Finset.mem_filter.mp hS').2
  exact (vecChiF_le_of_weighted_list T [(1, S), (1, S')] 2
    (by
      intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact ⟨zero_le_one, hS_ac⟩
      · exact ⟨zero_le_one, hS'_ac⟩)
    (by norm_num)
    (by
      intro v
      rw [list_filter_sum_eq]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      have hnn : ∀ (R : Finset V), (0 : ℝ) ≤ if v ∈ R then 1 else 0 := fun _ => by split_ifs <;> norm_num
      by_cases hv : v ∈ S'
      · have h1n := hnn S
        simp only [hv, ↓reduceIte]; linarith
      · have hvS : v ∈ S := hS'_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
        have h2n := hnn S'
        simp only [hvS, ↓reduceIte]; linarith)).2

/-- **Order-`6` `QR₇ - 0` Rigidity Theorem (`Astra #121 §1.3`):**
For EVERY finite oriented graph `D` on `6` vertices:
1. `D.vecChiF ≤ 2`;
2. `D.vecChiF = 2` if and only if `D` is isomorphic to `QR7Minus0`;
3. Every `6`-vertex oriented graph not isomorphic to `QR7Minus0` satisfies `D.vecChiF ≤ 17 / 9 < 2`! -/
theorem oriented_card_six_rigidity {V : Type*} [Fintype V] [DecidableEq V]
    (D : Coverage.Digraph V) (hOr : D.IsOriented) (hcard : Fintype.card V = 6) :
    D.vecChiF ≤ 2 ∧
    (D.vecChiF = 2 ↔ ∃ e : V ≃ Fin 6, ∀ u v : V, D.adj u v ↔ QR7Minus0.adj (e u) (e v)) ∧
    ((¬ ∃ e : V ≃ Fin 6, ∀ u v : V, D.adj u v ↔ QR7Minus0.adj (e u) (e v)) → D.vecChiF ≤ 17 / 9) := by
  have hle2 : D.vecChiF ≤ 2 := oriented_card_six_vecChiF_le_two D hOr hcard
  have hnot_iso_le :
      (¬ ∃ e : V ≃ Fin 6, ∀ u v : V, D.adj u v ↔ QR7Minus0.adj (e u) (e v)) → D.vecChiF ≤ 17 / 9 := by
    intro hnot_iso
    by_cases h4 : ∃ U : Finset V, U.card = 4 ∧ D.IsAcyclicSet U
    · obtain ⟨U, hUc, hUac⟩ := h4
      exact oriented_card_six_with_acyclic_fourSet_vecChiF_le_17_9 D hOr hcard U hUc hUac
    · push Not at h4
      exfalso
      obtain ⟨T, hT, hsub⟩ := exists_tournament_extension D hOr
      have hT_no4 : ∀ U : Finset V, U.card = 4 → ¬ T.IsAcyclicSet U := fun U hUc hUac => by
        refine h4 U hUc fun v hv htr => hUac v hv ?_
        have hlift : ∀ a b : V, Relation.TransGen (fun x y => x ∈ U ∧ y ∈ U ∧ D.adj x y) a b →
            Relation.TransGen (fun x y => x ∈ U ∧ y ∈ U ∧ T.adj x y) a b := by
          intro a b h
          induction h with
          | single hab => exact Relation.TransGen.single ⟨hab.1, hab.2.1, hsub _ _ hab.2.2⟩
          | tail _ hbc ih => exact ih.tail ⟨hbc.1, hbc.2.1, hsub _ _ hbc.2.2⟩
        exact hlift v v htr
      obtain ⟨e, heIso⟩ := tournament_card_six_no_acyclic_fourSet_iso_QR7Minus0 T hT hcard hT_no4
      -- Since `D` is NOT isomorphic to `QR7Minus0`, `D` must omit at least one arc of `T`!
      have hex_miss : ∃ u v : V, T.adj u v ∧ ¬ D.adj u v := by
        by_contra hall; push Not at hall
        exact hnot_iso ⟨e, fun u v => ⟨fun h => (heIso u v).mp (hsub u v h),
          fun h => hall u v ((heIso u v).mpr h)⟩⟩
      obtain ⟨u₀, v₀, huvT, huvND⟩ := hex_miss
      have hQR_uv : QR7Minus0.adj (e u₀) (e v₀) := (heIso u₀ v₀).mp huvT
      obtain ⟨S, hScard, hSac⟩ := QR7Minus0_delete_arc_has_acyclic_fourSet (e u₀) (e v₀) hQR_uv
      let U : Finset V := S.image e.symm
      have hUcard : U.card = 4 := (Finset.card_image_of_injective S e.symm.injective).trans hScard
      refine h4 U hUcard fun x hx htr => ?_
      have hxS : e x ∈ S := by
        obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hx
        simpa using hyS
      have hlift : ∀ a b : V, Relation.TransGen (fun p q => p ∈ U ∧ q ∈ U ∧ D.adj p q) a b →
          Relation.TransGen (fun p q => p ∈ S ∧ q ∈ S ∧
            (QR7Minus0.adj p q ∧ ¬ (p = e u₀ ∧ q = e v₀))) (e a) (e b) := by
        intro a b h
        induction h with
        | @single b' hab =>
          obtain ⟨haU, hbU, hadj⟩ := hab
          have haS : e a ∈ S := by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp haU; simpa using hy
          have hbS : e b' ∈ S := by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hbU; simpa using hy
          refine Relation.TransGen.single ⟨haS, hbS, (heIso _ _).mp (hsub _ _ hadj), ?_⟩
          rintro ⟨ha0, hb0⟩
          exact huvND (e.injective ha0 ▸ e.injective hb0 ▸ hadj)
        | @tail b' c' _ hbc ih =>
          obtain ⟨hbU, hcU, hadj⟩ := hbc
          have hbS : e b' ∈ S := by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hbU; simpa using hy
          have hcS : e c' ∈ S := by obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hcU; simpa using hy
          refine ih.tail ⟨hbS, hcS, (heIso _ _).mp (hsub _ _ hadj), ?_⟩
          rintro ⟨hb0, hc0⟩
          exact huvND (e.injective hb0 ▸ e.injective hc0 ▸ hadj)
      exact hSac (e x) hxS (hlift x x htr)
  refine ⟨hle2, ⟨fun h2 => ?_, ?_⟩, hnot_iso_le⟩
  · by_contra hnot
    have hle := hnot_iso_le hnot
    linarith
  · rintro ⟨e, he⟩
    have hcomap : D = QR7Minus0.comap e := Coverage.Digraph.ext fun u v => by
      simp [Coverage.Digraph.comap, he u v]
    rw [hcomap, Coverage.Digraph.comap_vecChiF, QR7Minus0_vecChiF_eq_two]

end OrderFiveAndSixVecChiF

end DATG.Targets.NL.Paper1Complete

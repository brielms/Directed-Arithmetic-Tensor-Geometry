/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.BackwardSeparator
import DATG.Core.LightCycleCharge
import DATG.Targets.CH.SecondSubdiagonalAndSchur
import Mathlib.Tactic

/-!
# DATG.Targets.CH.SecondSubdiagonalOutModules — All-`q` `IsLightTrap2` Trichotomy, Universal Out-Module Quotient Contraction, & Unweighted Out-Prime Obstruction `D_op(q)`

Lean 4.35 certification of Carbon #6 Objective 2 (Theorems 2.1, 2.2, 2.3):

1. **Theorem 2.1 (`isLightTrap2_trichotomy`):**
   - `sourceless_card_q_add_one_chordless`: every sourceless `QFree(q)` subdigraph of size `q + 1`
     is a chordless directed `(q + 1)`-cycle (`IsDirCycleSet G (q + 1) T`, every vertex has internal
     out-degree `1`).
   - `sourceless_sinkFree_card_q_add_two_degOne_ge_q`: every sourceless sink-free `QFree(q)`
     subdigraph of size `q + 2` has at least `q` vertices of internal out-degree `1`.
   - `isLightTrap2_trichotomy`: complete unweighted (`w ≡ 1`, `δ = q + 2`) classification of
     `IsLightTrap2` traps for all `q ≥ 2` into **Type 1a** (`|T| = q + 1, |B_T| = q + 1, λ = 2`,
     `IsOutModule`, `dist_G(b, T) ≥ q`), **Type 1b** (`|T| = q + 1, |B_T| = q + 2, λ = 1`,
     `∑_{b ∈ B_T} m(b) ≤ q + 1` and `dist_G(b, T) ≥ q - m(b)`), and **Type 2** (`|T| = q + 2`,
     `|B_T| = q + 1, λ = 1`, all `≥ q` internal-out-degree-1 vertices see all of `B_T`).
2. **Theorem 2.2 (`outModule_quotient_qFree_and_exact_Gq_order` & `oddQ_secondSubdiagonal_trapFree_exact_order`):**
   - Universal one-sided out-module contraction `contractOutModule` & `contractOutModuleWeight`,
     proving strict vertex drop, total-weight invariance, `QFree(q)` preservation, and out-degree
     laws (`wOutDeg(inl a) ≥ wOutDeg(a)` and `wOutDeg(inr ()) = w(B_M)`).
   - Iterated termination to an `IsOutPrime` quotient (`exists_iterated_outPrime_quotient`),
     general quotient-based sharp CH closure via `LightCycleCharge.realWeighted_subdiagonal_outPrime_allQ`,
     and exact sharp CH closure `W = q * (q + 2) + 1` for the extremal blowup family
     `G_q = C_{q+1}[C_{q+1}]` (`blowupCycleGq`).
   - `oddQ_secondSubdiagonal_trapFree_exact_order`: for all odd `q ≥ 5` with `N_pack = 0`,
     `∑ w(v)^2 / W ≥ δ - q ⇒ q * δ + 1 ≤ W`.
3. **Theorem 2.3 (`outPrime_secondSubdiagonal_obstruction_Dop`):**
   - Explicit all-`q ≥ 2` unweighted `(q + 2)`-regular, strongly connected, **out-prime** `QFree(q)`
     digraph `DopDigraph q hq` on `q^2 + 3q + 1` vertices proving failure of unweighted out-prime
     radius-2 ball growth (`|H_2^+(root)| = 2 * (q + 2) - 1`), existence of nested Type-1b and
     Type-2 `IsLightTrap2` traps `T₁ ⊂ T₂` inside an out-prime host, and failure of boundary-ball
     disjointness at `r = 2` (`T₁ ∩ J_2(B_{T₁}) ≠ ∅`).
-/

namespace DATG.Targets.CH.SecondSubdiagonalOutModules

open Finset
open scoped BigOperators Classical
open DATG.Core
open DATG.Core.Coverage
open DATG.Core.GaloisResidual
open DATG.Core.LayeredGirth
open DATG.Core.DegeneratePeeling
open DATG.Core.BackwardSeparator
open DATG.Core.LightCycleCharge
open DATG.Targets.CH.SecondSubdiagonalAndSchur

/-! ## Section 1: Theorem 2.1 — Internal Degree-1 Rigidity & Complete `IsLightTrap2` Trichotomy -/

section LightTrap2Trichotomy

variable {V : Type*} [Fintype V]

/-- Every sourceless subset `T` of size `q + 1` in a `QFree G q` digraph (`q ≥ 1`) is a chordless
directed `(q + 1)`-cycle: every vertex in `T` has internal out-degree `1`. -/
theorem sourceless_card_q_add_one_chordless {G : Digraph V} {q : ℕ} (hq : 1 ≤ q)
    (hQ : GaloisResidual.QFree G q) {T : Finset V} (hcard : T.card = q + 1)
    (hnosrc : ∀ x ∈ T, ∃ p ∈ T, G.adj p x) :
    IsDirCycleSet G (q + 1) T ∧ ∀ x ∈ T, (G.outN {x} ∩ T).card = 1 := by
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hcyc := (isDirCycleSet_of_no_source_card_le_succ hQ hne (le_of_eq hcard) hnosrc).2
  refine ⟨hcyc, fun x hx => ?_⟩
  rcases hcyc with ⟨_, hTcard, f, hfinj, hfmem, hfadj⟩
  rcases isDirCycleSet_surj hTcard hfinj hfmem hx with ⟨i, rfl⟩
  let nxt : V := f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  have heq : G.outN {f i} ∩ T = {nxt} := by
    ext y
    simp only [Finset.mem_inter, Digraph.mem_outN, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨u, rfl, huy⟩, hyT⟩
      rcases isDirCycleSet_surj hTcard hfinj hfmem hyT with ⟨j, rfl⟩
      have hj := isDirCycleSet_chordless hQ hfadj huy
      exact congrArg f (Fin.ext hj)
    · rintro rfl
      exact ⟨⟨f i, rfl, hfadj i⟩, hfmem _⟩
  rw [heq, Finset.card_singleton]

/-- **Internal Degree-1 Rigidity at `|T| = q + 2`:**
For every `q ≥ 2` and every sourceless, sink-free `QFree G q` subset `T` of size `q + 2`,
at least `q` vertices of `T` have internal out-degree exactly `1` (`(G.outN {x} ∩ T).card = 1`). -/
theorem sourceless_sinkFree_card_q_add_two_degOne_ge_q {G : Digraph V} {q : ℕ}
    (hq : 2 ≤ q) (hQ : GaloisResidual.QFree G q) {T : Finset V} (hcard : T.card = q + 2)
    (hTss : ∀ x ∈ T, (∃ p ∈ T, G.adj p x) ∧ (∃ y ∈ T, G.adj x y)) :
    q ≤ (T.filter fun x => (G.outN {x} ∩ T).card = 1).card := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  by_cases hham : ∃ g : Fin (q + 2) → V, Function.Injective g ∧ (∀ i, g i ∈ T) ∧
      ∀ i : Fin (q + 2), G.adj (g i) (g ⟨(i.1 + 1) % (q + 2), Nat.mod_lt _ (by omega)⟩)
  · -- Subcase A: Hamiltonian `(q + 2)`-cycle `g` on `T`.
    rcases hham with ⟨g, hginj, hgmem, hgadj⟩
    have hg_img : Finset.univ.image g = T := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx; rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact hgmem i
      · rw [Finset.card_image_of_injective _ hginj, Finset.card_fin, hcard]
    have hg_surj : ∀ x ∈ T, ∃ i : Fin (q + 2), g i = x := by
      intro x hx; rw [← hg_img] at hx
      rcases Finset.mem_image.1 hx with ⟨i, _, hi⟩; exact ⟨i, hi⟩
    have hg_walk : ∀ (k : ℕ) (i : Fin (q + 2)),
        ReachIn G k (g i) (g ⟨(i.1 + k) % (q + 2), Nat.mod_lt _ (by omega)⟩) :=
      isDirCycleSet_walk_along (by omega : 1 ≤ q + 2) hgadj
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
      have hcyc : ReachIn G (d + 1) (g i) (g i) := by
        have := reachIn_trans ((hasDirWalk_one_iff G (g i) (g j)).2 hij) hwalk
        simpa [Nat.add_comm] using this
      have hd_ge : q ≤ d := by
        by_contra hlt; exact hQ (d + 1) (by omega) (by omega) ⟨g i, hcyc⟩
      rcases (show d = q ∨ d = q + 1 by omega) with hdq | hdq1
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
    let Chord : Finset (Fin (q + 2)) :=
      Finset.univ.filter (fun i => G.adj (g i) (g ⟨(i.1 + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩))
    have hchord_dist : ∀ a ∈ Chord, ∀ b ∈ Chord,
        let d := (b.1 + (q + 2) - a.1) % (q + 2)
        d = 0 ∨ d = 1 ∨ d = q + 1 := by
      intro a ha b hb; dsimp only
      set d : ℕ := (b.1 + (q + 2) - a.1) % (q + 2)
      have hd_lt : d < q + 2 := Nat.mod_lt _ (by omega)
      by_contra hmid
      have hd_lo : 2 ≤ d := by omega
      have hd_hi : d ≤ q := by omega
      have ha_adj := (Finset.mem_filter.1 ha).2
      have hb_adj := (Finset.mem_filter.1 hb).2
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
        have hcat := reachIn_trans (reachIn_trans ((hasDirWalk_one_iff G _ _).2 ha_adj) h1)
          (reachIn_trans ((hasDirWalk_one_iff G _ _).2 hb_adj) h2)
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
          rcases hchord_dist a haC b hbC with h0 | h1 | hq1
          · left; apply Fin.ext
            by_cases hba : a.1 ≤ b.1
            · rw [show b.1 + (q + 2) - a.1 = (b.1 - a.1) + (q + 2) by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h0; omega
            · rw [Nat.mod_eq_of_lt (by omega : b.1 + (q + 2) - a.1 < q + 2)] at h0; omega
          · right; left; apply Fin.ext; change b.1 = (a.1 + 1) % (q + 2)
            by_cases hba : a.1 ≤ b.1
            · rw [show b.1 + (q + 2) - a.1 = (b.1 - a.1) + (q + 2) by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1
              rw [show a.1 + 1 = b.1 by omega, Nat.mod_eq_of_lt b.2]
            · rw [Nat.mod_eq_of_lt (by omega : b.1 + (q + 2) - a.1 < q + 2)] at h1
              have ha_last : a.1 = q + 1 := by omega
              have hb_zero : b.1 = 0 := by omega
              rw [ha_last, hb_zero, Nat.mod_self]
          · right; right; apply Fin.ext; change b.1 = (a.1 + q + 1) % (q + 2)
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
              · rw [ha_last, show q + 1 + 1 = q + 2 by omega, Nat.mod_self,
                  show q + 1 + q + 1 = q + (q + 2) by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : q < q + 2),
                  show 0 + (q + 2) - q = 2 by omega, Nat.mod_eq_of_lt (by omega)]
              · rw [Nat.mod_eq_of_lt (by omega : a.1 + 1 < q + 2),
                  show a.1 + q + 1 = (a.1 - 1) + (q + 2) by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : a.1 - 1 < q + 2),
                  show a.1 + 1 + (q + 2) - (a.1 - 1) = 2 + (q + 2) by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hd2] at hd; omega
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
    have hsub_deg1 : NonC.image g ⊆ T.filter fun x => (G.outN {x} ∩ T).card = 1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      refine Finset.mem_filter.mpr ⟨hgmem i, ?_⟩
      have hnotC : ¬ G.adj (g i) (g ⟨(i.1 + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩) := by
        simpa [Chord] using (Finset.mem_sdiff.mp hi).2
      let nxt := g ⟨(i.1 + 1) % (q + 2), Nat.mod_lt _ (by omega)⟩
      have heq : G.outN {g i} ∩ T = {nxt} := by
        ext y; simp only [Finset.mem_inter, Digraph.mem_outN, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨u, rfl, huy⟩, hyT⟩
          rcases hg_surj y hyT with ⟨j, rfl⟩
          rcases hstep12 i j huy with hj1 | hj2
          · exact congrArg g (Fin.ext hj1)
          · exact absurd (by rwa [show j = ⟨(i.1 + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩ from Fin.ext hj2] at huy) hnotC
        · rintro rfl; exact ⟨⟨g i, rfl, hgadj i⟩, hgmem _⟩
      rw [heq, Finset.card_singleton]
    calc q ≤ NonC.card := hNonC_card
      _ = (NonC.image g).card := (Finset.card_image_of_injective _ hginj).symm
      _ ≤ (T.filter fun x => (G.outN {x} ∩ T).card = 1).card := Finset.card_le_card hsub_deg1
  · -- Subcase B: No Hamiltonian `(q + 2)`-cycle on `T`: extract a `(q + 1)`-cycle `C ⊂ T`.
    rcases hTne with ⟨x₀, hx₀T⟩
    have hsucc : ∀ x : V, x ∈ T → ∃ y : V, y ∈ T ∧ G.adj x y := fun x hx => (hTss x hx).2
    let step : {x : V // x ∈ T} → {x : V // x ∈ T} := fun x =>
      ⟨Classical.choose (hsucc x.1 x.2), (Classical.choose_spec (hsucc x.1 x.2)).1⟩
    have hstep_adj : ∀ x : {x : V // x ∈ T}, G.adj x.1 (step x).1 := fun x =>
      (Classical.choose_spec (hsucc x.1 x.2)).2
    let seq : ℕ → {x : V // x ∈ T} := fun k => step^[k] ⟨x₀, hx₀T⟩
    have hseq_adj : ∀ k : ℕ, G.adj (seq k).1 (seq (k + 1)).1 := fun k => by
      dsimp only [seq]; rw [Function.iterate_succ_apply']; exact hstep_adj _
    have hex_rep : ∃ b : ℕ, ∃ a : ℕ, a < b ∧ seq a = seq b := by
      have hnotinj : ¬ Function.Injective (fun i : Fin (T.card + 1) => seq i.1) := by
        intro hinj
        have hle := Fintype.card_le_of_injective _ hinj
        rw [Fintype.card_fin, Fintype.card_coe] at hle; omega
      rw [Function.Injective] at hnotinj; push Not at hnotinj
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
        have h2 := ih (start + 1)
        rw [show start + 1 + k = start + (k + 1) by omega] at h2
        exact ⟨_, hseq_adj start, h2⟩
    have hlen_ge : q + 1 ≤ len := by
      by_contra hlt
      have hcyc := hseq_walk len a₀
      rw [show a₀ + len = b₀ by omega, ← hrep_eq] at hcyc
      exact hQ len hlen_pos (by omega) ⟨(seq a₀).1, hcyc⟩
    have hlen_le : len ≤ q + 2 := by
      have hle := Fintype.card_le_of_injective (fun i : Fin len => seq (a₀ + i.1)) hseq_inj
      rw [Fintype.card_fin, Fintype.card_coe, hcard] at hle; exact hle
    have hlen_eq : len = q + 1 := by
      by_contra hne
      have hlen2 : len = q + 2 := by omega
      refine hham ⟨fun i => (seq (a₀ + i.1)).1, ?_, fun i => (seq (a₀ + i.1)).2, ?_⟩
      · intro i j hij
        have heq := hseq_inj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (Subtype.ext hij)
        exact Fin.ext (congrArg (fun x : Fin len => x.1) heq)
      · intro i; dsimp only
        by_cases hlast : i.1 + 1 < q + 2
        · rw [Nat.mod_eq_of_lt hlast]
          simpa [show a₀ + (i.1 + 1) = a₀ + i.1 + 1 by omega] using hseq_adj (a₀ + i.1)
        · have hi_eq : i.1 = q + 1 := by omega
          rw [show (i.1 + 1) % (q + 2) = 0 by rw [hi_eq]; exact Nat.mod_self _, add_zero]
          have h1 := hseq_adj (a₀ + i.1)
          rwa [show a₀ + i.1 + 1 = b₀ by omega, ← hrep_eq] at h1
    let f : Fin (q + 1) → V := fun i => (seq (a₀ + i.1)).1
    have hfinj : Function.Injective f := fun i j hij => by
      have heq := hseq_inj ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ (Subtype.ext hij)
      exact Fin.ext (congrArg (fun x : Fin len => x.1) heq)
    have hfmem : ∀ i : Fin (q + 1), f i ∈ T := fun i => (seq (a₀ + i.1)).2
    have hfadj : ∀ i : Fin (q + 1),
        G.adj (f i) (f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) := by
      intro i; dsimp only [f]
      by_cases hlast : i.1 + 1 < q + 1
      · rw [Nat.mod_eq_of_lt hlast]
        simpa [show a₀ + (i.1 + 1) = a₀ + i.1 + 1 by omega] using hseq_adj (a₀ + i.1)
      · have hi_eq : i.1 = q := by omega
        rw [show (i.1 + 1) % (q + 1) = 0 by rw [hi_eq]; exact Nat.mod_self _, add_zero]
        have h1 := hseq_adj (a₀ + i.1)
        rwa [show a₀ + i.1 + 1 = b₀ by omega, ← hrep_eq] at h1
    let C : Finset V := Finset.univ.image f
    have hC_sub : C ⊆ T := fun x hx => by
      rcases Finset.mem_image.1 hx with ⟨i, _, rfl⟩; exact hfmem i
    have hC_card : C.card = q + 1 := by
      rw [Finset.card_image_of_injective _ hfinj, Finset.card_fin]
    have hTC_card : (T \ C).card = 1 := by
      rw [Finset.card_sdiff_of_subset hC_sub, hcard, hC_card]; omega
    rcases Finset.card_eq_one.1 hTC_card with ⟨v_star, hTC_eq⟩
    have hv_star_T : v_star ∈ T := (Finset.mem_sdiff.1 (hTC_eq ▸ Finset.mem_singleton_self v_star)).1
    have hv_star_notC : v_star ∉ C := (Finset.mem_sdiff.1 (hTC_eq ▸ Finset.mem_singleton_self v_star)).2
    rcases (hTss v_star hv_star_T).2 with ⟨y₀, hy₀T, hv_y₀⟩
    have hy₀C : y₀ ∈ C := by
      by_contra hnotC
      have hy_mem : y₀ ∈ T \ C := Finset.mem_sdiff.2 ⟨hy₀T, hnotC⟩
      rw [hTC_eq, Finset.mem_singleton] at hy_mem
      exact G.loopless v_star (hy_mem ▸ hv_y₀)
    rcases Finset.mem_image.1 hy₀C with ⟨j₀, _, hj₀_eq⟩
    have hv_fj₀ : G.adj v_star (f j₀) := hj₀_eq ▸ hv_y₀
    have hf_walk : ∀ (k : ℕ) (i : Fin (q + 1)),
        ReachIn G k (f i) (f ⟨(i.1 + k) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) :=
      isDirCycleSet_walk_along (Nat.succ_pos q) hfadj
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
        have h1 := reachIn_trans ((hasDirWalk_one_iff G v_star (f j₀)).2 hv_fj₀) hwalk
        simpa [show 1 + d + 1 = d + 2 by omega] using hasDirWalk_snoc G h1 hiv
      have hd_ge : q - 1 ≤ d := by
        by_contra hlt; exact hQ (d + 2) (by omega) (by omega) ⟨v_star, hcyc⟩
      have hd_neq : d ≠ q := by
        intro hdq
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
        refine hham ⟨g, hginj, fun k => by dsimp only [g]; split_ifs; exact hfmem _; exact hv_star_T, ?_⟩
        intro k
        by_cases hk : k.1 < q
        · have hk1 : k.1 < q + 1 := by omega
          have hk2 : (k.1 + 1) % (q + 2) = k.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hk3 : k.1 + 1 < q + 1 := by omega
          dsimp only [g]; simp only [hk1, hk2, hk3, ↓reduceDIte]
          have hstep := hfadj ⟨(j₀.1 + k.1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
          have hidx : (⟨((j₀.1 + k.1) % (q + 1) + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) =
              ⟨(j₀.1 + (k.1 + 1)) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ := by
            apply Fin.ext; simp only [Nat.mod_add_mod, show j₀.1 + k.1 + 1 = j₀.1 + (k.1 + 1) by omega]
          rwa [hidx] at hstep
        · by_cases hkq : k.1 = q
          · have hk1 : k.1 < q + 1 := by omega
            have hk2 : (k.1 + 1) % (q + 2) = q + 1 := by rw [hkq]; exact Nat.mod_eq_of_lt (by omega)
            have hk3 : ¬ (q + 1 < q + 1) := Nat.lt_irrefl _
            dsimp only [g]; simp only [hk1, hk2, hk3, ↓reduceDIte]
            have hi_eq : (⟨(j₀.1 + k.1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = i :=
              Fin.ext (by
                change (j₀.1 + k.1) % (q + 1) = i.1
                rw [show j₀.1 + k.1 = j₀.1 + d by omega]; exact hjd)
            rwa [hi_eq]
          · have hkq1 : k.1 = q + 1 := by omega
            have hk1 : ¬ (k.1 < q + 1) := by omega
            have hk2 : (k.1 + 1) % (q + 2) = 0 := by rw [hkq1]; exact Nat.mod_self _
            have hk3 : (0 : ℕ) < q + 1 := Nat.succ_pos q
            dsimp only [g]; simp only [hk1, hk2, hk3, ↓reduceDIte, add_zero]
            have hj_eq : (⟨j₀.1 % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) = j₀ :=
              Fin.ext (Nat.mod_eq_of_lt j₀.2)
            rwa [hj_eq]
      have hd_val : d = q - 1 := by omega
      apply Fin.ext
      change i.1 = (j₀.1 + q - 1) % (q + 1)
      rw [← hjd, hd_val, show j₀.1 + (q - 1) = j₀.1 + q - 1 by omega]
    let Good : Finset (Fin (q + 1)) := Finset.univ.erase i₀
    have hGood_card : Good.card = q := by simp [Good]
    have hsub_deg1 : Good.image f ⊆ T.filter fun x => (G.outN {x} ∩ T).card = 1 := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      refine Finset.mem_filter.mpr ⟨hfmem i, ?_⟩
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      let nxt := f ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
      have heq : G.outN {f i} ∩ T = {nxt} := by
        ext y; simp only [Finset.mem_inter, Digraph.mem_outN, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨u, rfl, huy⟩, hyT⟩
          by_cases hyC : y ∈ C
          · rcases Finset.mem_image.mp hyC with ⟨j, _, rfl⟩
            exact congrArg f (Fin.ext (isDirCycleSet_chordless hQ hfadj huy))
          · have hyv : y = v_star := by
              have hmem : y ∈ T \ C := Finset.mem_sdiff.mpr ⟨hyT, hyC⟩
              rw [hTC_eq, Finset.mem_singleton] at hmem; exact hmem
            exact absurd (huniq_to_v i (hyv ▸ huy)) hne
        · rintro rfl; exact ⟨⟨f i, rfl, hfadj i⟩, hfmem _⟩
      rw [heq, Finset.card_singleton]
    calc q = Good.card := hGood_card.symm
      _ = (Good.image f).card := (Finset.card_image_of_injective _ hfinj).symm
      _ ≤ (T.filter fun x => (G.outN {x} ∩ T).card = 1).card := Finset.card_le_card hsub_deg1

/-- Missing-arc count `m(b) = |{x ∈ T : ¬ G.adj x b}|` for a boundary vertex `b ∈ B_T`. -/
noncomputable def trapMissingCount (G : Digraph V) (T : Finset V) (b : V) : ℕ :=
  (T.filter fun x => ¬ G.adj x b).card

/-- **Missing-Arc Return-Distance Law (`q ≤ r + m(b)`):**
For any chordless `(q + 1)`-cycle `T` in a `QFree G q` digraph and any boundary exit
`b ∈ outBoundary G T`, every positive-length walk of length `r ≥ 1` from `b` to any `y ∈ T`
obeys `q ≤ r + trapMissingCount G T b` (i.e. `dist_G(b, T) ≥ q - m(b)`). -/
theorem cycle_boundary_return_dist_ge {G : Digraph V} {q : ℕ} (hQ : GaloisResidual.QFree G q)
    {T : Finset V} (hcyc : IsDirCycleSet G (q + 1) T)
    {b : V} (hb : b ∈ outBoundary G T) {y : V} (hy : y ∈ T)
    {r : ℕ} (hr : 1 ≤ r) (hwalk : ReachIn G r b y) :
    q ≤ r + trapMissingCount G T b := by
  rcases hcyc with ⟨_, hTcard, f, hfinj, hfmem, hfadj⟩
  rcases isDirCycleSet_surj hTcard hfinj hfmem hy with ⟨j₀, rfl⟩
  rcases (mem_outBoundary.mp hb).2 with ⟨x₀, hx₀T, hx₀b⟩
  rcases isDirCycleSet_surj hTcard hfinj hfmem hx₀T with ⟨k₀, rfl⟩
  let stepOf (k : ℕ) : Fin (q + 1) := ⟨(j₀.1 + k) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
  have hex : ∃ s : ℕ, s < q + 1 ∧ G.adj (f (stepOf s)) b := by
    let d : ℕ := (k₀.1 + (q + 1) - j₀.1) % (q + 1)
    refine ⟨d, Nat.mod_lt _ (Nat.succ_pos q), ?_⟩
    have hmod : stepOf d = k₀ := by
      apply Fin.ext; dsimp only [stepOf, d]
      rw [Nat.add_mod_mod, show j₀.1 + (k₀.1 + (q + 1) - j₀.1) = k₀.1 + (q + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt k₀.2]
    rwa [hmod]
  let s : ℕ := Nat.find hex
  have hs_spec := Nat.find_spec hex
  have hs_lt : s < q + 1 := hs_spec.1
  have hs_adj : G.adj (f (stepOf s)) b := hs_spec.2
  have hs_le_m : s ≤ trapMissingCount G T b := by
    let miss : Finset (Fin s) := Finset.univ
    let emb : Fin s → V := fun t => f (stepOf t.1)
    have hemb_inj : Function.Injective emb := by
      intro a c hac
      have h1 := congrArg Fin.val (hfinj hac)
      change (j₀.1 + a.1) % (q + 1) = (j₀.1 + c.1) % (q + 1) at h1
      apply Fin.ext
      by_cases ha : j₀.1 + a.1 < q + 1 <;> by_cases hc : j₀.1 + c.1 < q + 1
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hc] at h1; omega
      · rw [Nat.mod_eq_of_lt ha, show j₀.1 + c.1 = (j₀.1 + c.1 - (q + 1)) + (q + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [Nat.mod_eq_of_lt hc, show j₀.1 + a.1 = (j₀.1 + a.1 - (q + 1)) + (q + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h1; omega
      · rw [show j₀.1 + a.1 = (j₀.1 + a.1 - (q + 1)) + (q + 1) by omega,
          show j₀.1 + c.1 = (j₀.1 + c.1 - (q + 1)) + (q + 1) by omega,
          Nat.add_mod_right, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; omega
    have hsub : miss.image emb ⊆ T.filter fun x => ¬ G.adj x b := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨t, _, rfl⟩
      refine Finset.mem_filter.mpr ⟨hfmem _, fun hadj => ?_⟩
      exact Nat.find_min hex t.2 ⟨by omega, hadj⟩
    calc s = miss.card := by simp [miss]
      _ = (miss.image emb).card := (Finset.card_image_of_injective _ hemb_inj).symm
      _ ≤ trapMissingCount G T b := Finset.card_le_card hsub
  have hwalk_T : ReachIn G s (f j₀) (f (stepOf s)) :=
    isDirCycleSet_walk_along (Nat.succ_pos q) hfadj s j₀
  have hcyc_b : ReachIn G (r + s + 1) b b :=
    hasDirWalk_snoc G (reachIn_trans hwalk hwalk_T) hs_adj
  have hlen_gt : q < r + s + 1 := by
    by_contra hle
    exact hQ (r + s + 1) (by omega) (by omega) ⟨b, hcyc_b⟩
  omega

/-- **Theorem 2.1 (`isLightTrap2_trichotomy`):**
For every `q ≥ 2`, every finite `QFree G q` digraph `G`, and every unweighted (`w ≡ 1`, `δ = q + 2`)
`IsLightTrap2` trap `T`, `T` falls into **one of three exact structural types**:
- **Type 1a (Out-Module Cycle Trap):** `|T| = q + 1`, `|B_T| = q + 1`, `λ_T = 2`,
  `IsDirCycleSet G (q + 1) T`, `IsOutModule G T`, and `∀ b ∈ B_T, ∀ y ∈ T, ∀ r ≥ 1, ReachIn G r b y → q ≤ r`.
- **Type 1b (Almost-Complete Cycle Trap):** `|T| = q + 1`, `|B_T| = q + 2`, `λ_T = 1`,
  `IsDirCycleSet G (q + 1) T`, `∑ b ∈ B_T, m(b) ≤ q + 1`, and `∀ b ∈ B_T, ∀ y ∈ T, ∀ r ≥ 1, ReachIn G r b y → q ≤ r + m(b)`.
- **Type 2 (Size-`(q + 2)` Trap):** `|T| = q + 2`, `|B_T| = q + 1`, `λ_T = 1`, at least `q`
  vertices of `T` have internal out-degree `1`, and every such vertex sees all of `B_T`. -/
theorem isLightTrap2_trichotomy {G : Digraph V} {q : ℕ} (hq : 2 ≤ q) (hQ : GaloisResidual.QFree G q)
    {T : Finset V} (hT : IsLightTrap2 G (fun _ => (1 : ℝ)) q ((q + 2 : ℕ) : ℝ) T) :
    (T.card = q + 1 ∧ (outBoundary G T).card = q + 1 ∧
      trapDeficit G (fun _ => (1 : ℝ)) ((q + 2 : ℕ) : ℝ) T = 2 ∧
      IsDirCycleSet G (q + 1) T ∧ IsOutModule G T ∧
      ∀ b ∈ outBoundary G T, ∀ y ∈ T, ∀ r ≥ 1, ReachIn G r b y → q ≤ r) ∨
    (T.card = q + 1 ∧ (outBoundary G T).card = q + 2 ∧
      trapDeficit G (fun _ => (1 : ℝ)) ((q + 2 : ℕ) : ℝ) T = 1 ∧
      IsDirCycleSet G (q + 1) T ∧
      (∑ b ∈ outBoundary G T, trapMissingCount G T b ≤ q + 1) ∧
      ∀ b ∈ outBoundary G T, ∀ y ∈ T, ∀ r ≥ 1, ReachIn G r b y →
        q ≤ r + trapMissingCount G T b) ∨
    (T.card = q + 2 ∧ (outBoundary G T).card = q + 1 ∧
      trapDeficit G (fun _ => (1 : ℝ)) ((q + 2 : ℕ) : ℝ) T = 1 ∧
      q ≤ (T.filter fun x => (G.outN {x} ∩ T).card = 1).card ∧
      ∀ x ∈ T, (G.outN {x} ∩ T).card = 1 → outBoundary G T ⊆ G.outN {x}) := by
  rcases hT with ⟨hT_lo, hT_hi, hTss, hTdeg, hTdef_pos⟩
  have hdef_eq : trapDeficit G (fun _ => (1 : ℝ)) ((q + 2 : ℕ) : ℝ) T =
      2 * ((q + 2 : ℕ) : ℝ) - (T.card : ℝ) - ((outBoundary G T).card : ℝ) := by
    rw [trapDeficit_eq_cycleCharge]
    unfold cycleCharge wSet
    simp
  have hsum_le : T.card + (outBoundary G T).card ≤ 2 * q + 3 := by
    have hlt : (T.card : ℝ) + ((outBoundary G T).card : ℝ) < 2 * ((q + 2 : ℕ) : ℝ) := by linarith
    have hnat : T.card + (outBoundary G T).card < 2 * (q + 2) := by exact_mod_cast hlt
    omega
  have hdeg_nat : ∀ x ∈ T, q + 2 ≤ (G.outN {x}).card := fun x hx => by
    have h := hTdeg x hx
    unfold wOutDeg wSet at h
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h
  have hout_split : ∀ x ∈ T, (G.outN {x}).card =
      (G.outN {x} ∩ T).card + (G.outN {x} ∩ outBoundary G T).card := fun x hx => by
    have hpart : G.outN {x} = (G.outN {x} ∩ T) ∪ (G.outN {x} ∩ outBoundary G T) := by
      ext y; simp only [Finset.mem_union, Finset.mem_inter, Digraph.mem_outN, Finset.mem_singleton,
        mem_outBoundary]
      constructor
      · rintro ⟨u, rfl, huy⟩
        by_cases hyT : y ∈ T
        · exact Or.inl ⟨⟨u, rfl, huy⟩, hyT⟩
        · exact Or.inr ⟨⟨u, rfl, huy⟩, hyT, u, hx, huy⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint (G.outN {x} ∩ T) (G.outN {x} ∩ outBoundary G T) :=
      Finset.disjoint_left.mpr fun y h1 h2 =>
        (mem_outBoundary.mp (Finset.mem_inter.mp h2).2).1 (Finset.mem_inter.mp h1).2
    rw [← Finset.card_union_of_disjoint hdisj, ← hpart]
  have hB_ge_of_deg1 : ∀ x ∈ T, (G.outN {x} ∩ T).card = 1 →
      q + 1 ≤ (G.outN {x} ∩ outBoundary G T).card := fun x hx h1 => by
    have := hdeg_nat x hx; have := hout_split x hx; omega
  by_cases hcard1 : T.card = q + 1
  · obtain ⟨hcyc, hdeg1_all⟩ :=
      sourceless_card_q_add_one_chordless (by omega) hQ hcard1 (fun x hx => (hTss x hx).1)
    obtain ⟨x₀, hx₀T⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
    have hB_lo : q + 1 ≤ (outBoundary G T).card :=
      (hB_ge_of_deg1 x₀ hx₀T (hdeg1_all x₀ hx₀T)).trans (Finset.card_le_card Finset.inter_subset_right)
    have hB_cases : (outBoundary G T).card = q + 1 ∨ (outBoundary G T).card = q + 2 := by omega
    rcases hB_cases with hB1 | hB2
    · -- Type 1a: `|T| = q + 1, |B_T| = q + 1, λ = 2`, out-module!
      left
      have hlam2 : trapDeficit G (fun _ => (1 : ℝ)) ((q + 2 : ℕ) : ℝ) T = 2 := by
        rw [hdef_eq, hcard1, hB1]; push_cast; ring
      have hout_eq_B : ∀ x ∈ T, G.outN {x} \ T = outBoundary G T := by
        intro x hx
        have hsub : G.outN {x} ∩ outBoundary G T = outBoundary G T :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_right
            (by rw [hB1]; exact hB_ge_of_deg1 x hx (hdeg1_all x hx))
        ext y; simp only [Finset.mem_sdiff, Digraph.mem_outN, Finset.mem_singleton, mem_outBoundary]
        constructor
        · rintro ⟨⟨u, rfl, huy⟩, hyNot⟩; exact ⟨hyNot, u, hx, huy⟩
        · intro hyB
          have hyI : y ∈ G.outN {x} ∩ outBoundary G T := hsub.symm ▸ mem_outBoundary.mpr hyB
          rcases G.mem_outN.1 (Finset.mem_inter.mp hyI).1 with ⟨u, hu, huy⟩
          exact ⟨⟨u, Finset.mem_singleton.mp hu, huy⟩, hyB.1⟩
      have hT_ssub : T ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.subset_univ _, fun hEq => ?_⟩
        obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (outBoundary G T).card)
        exact (mem_outBoundary.mp hb).1 (hEq.symm ▸ Finset.mem_univ b)
      have hMod : IsOutModule G T :=
        ⟨by omega, hT_ssub, fun u hu v hv => (hout_eq_B u hu).trans (hout_eq_B v hv).symm⟩
      refine ⟨hcard1, hB1, hlam2, hcyc, hMod, fun b hb y hy r hr hwalk => ?_⟩
      have hm0 : trapMissingCount G T b = 0 := by
        rw [trapMissingCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro x hx hnot
        have hbIn : b ∈ G.outN {x} \ T := (hout_eq_B x hx).symm ▸ hb
        rcases G.mem_outN.1 (Finset.mem_sdiff.mp hbIn).1 with ⟨u, hu, hub⟩
        exact hnot ((Finset.mem_singleton.mp hu) ▸ hub)
      have := cycle_boundary_return_dist_ge hQ hcyc hb hy hr hwalk
      omega
    · -- Type 1b: `|T| = q + 1, |B_T| = q + 2, λ = 1`!
      right; left
      have hlam1 : trapDeficit G (fun _ => (1 : ℝ)) ((q + 2 : ℕ) : ℝ) T = 1 := by
        rw [hdef_eq, hcard1, hB2]; push_cast; ring
      have hmiss_sum : ∑ b ∈ outBoundary G T, trapMissingCount G T b ≤ q + 1 := by
        have hswap : ∑ b ∈ outBoundary G T, trapMissingCount G T b =
            ∑ x ∈ T, ((outBoundary G T).filter fun b => ¬ G.adj x b).card := by
          simp only [trapMissingCount, Finset.card_filter]
          exact Finset.sum_comm
        rw [hswap]
        calc ∑ x ∈ T, ((outBoundary G T).filter fun b => ¬ G.adj x b).card
            ≤ ∑ _x ∈ T, 1 := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hdisj : Disjoint (G.outN {x} ∩ outBoundary G T)
                  ((outBoundary G T).filter fun b => ¬ G.adj x b) :=
                Finset.disjoint_left.mpr fun b h1 h2 => by
                  rcases G.mem_outN.1 (Finset.mem_inter.mp h1).1 with ⟨u, hu, hub⟩
                  exact (Finset.mem_filter.mp h2).2 ((Finset.mem_singleton.mp hu) ▸ hub)
              have hunion : (G.outN {x} ∩ outBoundary G T) ∪
                  ((outBoundary G T).filter fun b => ¬ G.adj x b) ⊆ outBoundary G T :=
                Finset.union_subset Finset.inter_subset_right (Finset.filter_subset _ _)
              have hcard_le := Finset.card_le_card hunion
              rw [Finset.card_union_of_disjoint hdisj, hB2] at hcard_le
              have hge := hB_ge_of_deg1 x hx (hdeg1_all x hx)
              omega
          _ = q + 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hcard1]
      exact ⟨hcard1, hB2, hlam1, hcyc, hmiss_sum,
        fun b hb y hy r hr hwalk => cycle_boundary_return_dist_ge hQ hcyc hb hy hr hwalk⟩
  · -- Type 2: `|T| = q + 2, |B_T| = q + 1, λ = 1`!
    right; right
    have hcard2 : T.card = q + 2 := by omega
    have hdeg1_ge := sourceless_sinkFree_card_q_add_two_degOne_ge_q hq hQ hcard2 hTss
    obtain ⟨x₀, hx₀⟩ :=
      Finset.card_pos.mp (by omega : 0 < (T.filter fun x => (G.outN {x} ∩ T).card = 1).card)
    have hB_lo : q + 1 ≤ (outBoundary G T).card :=
      (hB_ge_of_deg1 x₀ (Finset.mem_filter.mp hx₀).1 (Finset.mem_filter.mp hx₀).2).trans
        (Finset.card_le_card Finset.inter_subset_right)
    have hB1 : (outBoundary G T).card = q + 1 := by omega
    have hlam1 : trapDeficit G (fun _ => (1 : ℝ)) ((q + 2 : ℕ) : ℝ) T = 1 := by
      rw [hdef_eq, hcard2, hB1]; push_cast; ring
    refine ⟨hcard2, hB1, hlam1, hdeg1_ge, fun x hx hx1 => ?_⟩
    have hsub : G.outN {x} ∩ outBoundary G T = outBoundary G T :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by rw [hB1]; exact hB_ge_of_deg1 x hx hx1)
    exact hsub ▸ Finset.inter_subset_left

end LightTrap2Trichotomy

/-! ## Section 2: Theorem 2.2 — Universal Out-Module Quotient Contraction, `G_q`, & Odd-`q` Closure -/

section OutModuleQuotient

/-- Quotient vertex type obtained by contracting a subset `M ⊆ V` into a single vertex `Sum.inr ()`. -/
abbrev OutModQuotVert (V : Type*) (M : Finset V) : Type _ :=
  {v : V // v ∉ M} ⊕ Unit

/-- Universal one-sided out-module quotient digraph `G / M`. -/
def contractOutModule {V : Type*} [Fintype V] (G : Digraph V) (M : Finset V) :
    Digraph (OutModQuotVert V M) where
  adj u v :=
    match u, v with
    | Sum.inl a, Sum.inl b => G.adj a.1 b.1
    | Sum.inl a, Sum.inr () => ∃ x ∈ M, G.adj a.1 x
    | Sum.inr (), Sum.inl b => b.1 ∈ outBoundary G M
    | Sum.inr (), Sum.inr () => False
  loopless u := by
    cases u with
    | inl a => exact G.loopless a.1
    | inr u => cases u; exact id

/-- Quotient weight function `w / M` assigning `w(M)` to the contracted vertex `Sum.inr ()`. -/
noncomputable def contractOutModuleWeight {V : Type*} (w : V → ℝ) (M : Finset V) :
    OutModQuotVert V M → ℝ
  | Sum.inl a => w a.1
  | Sum.inr () => wSet w M

lemma card_outModQuotVert {V : Type*} [Fintype V] (M : Finset V) :
    Fintype.card (OutModQuotVert V M) + M.card = Fintype.card V + 1 := by
  rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_subtype_compl, Fintype.card_coe]
  have hle : M.card ≤ Fintype.card V := Finset.card_le_univ M
  omega

lemma card_outModQuotVert_lt {V : Type*} [Fintype V] {M : Finset V} (hM2 : 2 ≤ M.card) :
    Fintype.card (OutModQuotVert V M) < Fintype.card V := by
  have := card_outModQuotVert M; omega

lemma totalWeight_contractOutModule_eq {V : Type*} [Fintype V] (w : V → ℝ) (M : Finset V) :
    totalWeight (contractOutModuleWeight w M) = totalWeight w := by
  unfold totalWeight wSet
  rw [Fintype.sum_sum_type]
  simp only [contractOutModuleWeight, Fintype.sum_unique]
  have h1 : ∑ a : {v : V // v ∉ M}, w a.1 = ∑ v ∈ (Finset.univ \ M), w v := by
    rw [← Finset.sum_coe_sort (Finset.univ \ M) w]
    refine Fintype.sum_equiv
      { toFun := fun a => ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, a.2⟩⟩
        invFun := fun a => ⟨a.1, (Finset.mem_sdiff.mp a.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } _ _ fun _ => rfl
  rw [h1]; unfold wSet; exact Finset.sum_sdiff (Finset.subset_univ M)

lemma contractOutModuleWeight_ge_one {V : Type*} {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v)
    {M : Finset V} (hMne : M.Nonempty) (u : OutModQuotVert V M) :
    (1 : ℝ) ≤ contractOutModuleWeight w M u := by
  cases u with
  | inl a => exact hw a.1
  | inr _ =>
    rcases hMne with ⟨x₀, hx₀⟩
    have hle : w x₀ ≤ wSet w M := by
      unfold wSet
      exact Finset.single_le_sum (fun v _ => le_trans zero_le_one (hw v)) hx₀
    exact le_trans (hw x₀) hle

lemma wOutDeg_contractOutModule_inl_ge {V : Type*} [Fintype V] (G : Digraph V) {w : V → ℝ}
    (hw0 : ∀ v, 0 ≤ w v) (M : Finset V) (a : {v : V // v ∉ M}) :
    wOutDeg G w a.1 ≤
      wOutDeg (contractOutModule G M) (contractOutModuleWeight w M) (Sum.inl a) := by
  unfold wOutDeg wSet
  have hsplit : G.outN {a.1} = (G.outN {a.1} \ M) ∪ (G.outN {a.1} ∩ M) :=
    (Finset.sdiff_union_inter _ _).symm
  have hdisj : Disjoint (G.outN {a.1} \ M) (G.outN {a.1} ∩ M) :=
    Finset.disjoint_left.mpr fun y h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
  rw [hsplit, Finset.sum_union hdisj]
  let emb : {y : V // y ∈ G.outN {a.1} \ M} → OutModQuotVert V M :=
    fun y => Sum.inl ⟨y.1, (Finset.mem_sdiff.mp y.2).2⟩
  have hemb_inj : Function.Injective emb := fun x y h => by
    dsimp only [emb] at h
    injection h with h1
    injection h1 with h2
    exact Subtype.ext h2
  let S_out : Finset (OutModQuotVert V M) := (G.outN {a.1} \ M).attach.image emb
  have hS_sub : S_out ⊆ (contractOutModule G M).outN {Sum.inl a} := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨y, _, rfl⟩
    refine (contractOutModule G M).mem_outN.2 ⟨Sum.inl a, Finset.mem_singleton_self _, ?_⟩
    rcases G.mem_outN.1 (Finset.mem_sdiff.mp y.2).1 with ⟨x, hx, hxy⟩
    dsimp only [contractOutModule, emb]
    exact (Finset.mem_singleton.mp hx) ▸ hxy
  have hS_sum : ∑ u ∈ S_out, contractOutModuleWeight w M u = ∑ y ∈ G.outN {a.1} \ M, w y := by
    dsimp only [S_out]
    rw [Finset.sum_image (fun x _ y _ h => hemb_inj h)]
    simpa [emb, contractOutModuleWeight] using Finset.sum_attach (G.outN {a.1} \ M) w
  have hq0 : ∀ u : OutModQuotVert V M, 0 ≤ contractOutModuleWeight w M u := fun u => by
    cases u with
    | inl x => exact hw0 x.1
    | inr _ => exact Finset.sum_nonneg fun v _ => hw0 v
  by_cases hhit : (G.outN {a.1} ∩ M).Nonempty
  · rcases hhit with ⟨x₀, hx₀⟩
    have hax₀ : G.adj a.1 x₀ := by
      rcases G.mem_outN.1 (Finset.mem_inter.mp hx₀).1 with ⟨z, hz, hzx⟩
      exact (Finset.mem_singleton.mp hz) ▸ hzx
    have hinr_mem : Sum.inr () ∈ (contractOutModule G M).outN {Sum.inl a} :=
      (contractOutModule G M).mem_outN.2 ⟨Sum.inl a, Finset.mem_singleton_self _, ⟨x₀, (Finset.mem_inter.mp hx₀).2, hax₀⟩⟩
    have hinr_notS : Sum.inr () ∉ S_out := by
      intro h; rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; cases heq
    have hsub : insert (Sum.inr ()) S_out ⊆ (contractOutModule G M).outN {Sum.inl a} :=
      Finset.insert_subset hinr_mem hS_sub
    have hle1 : ∑ y ∈ G.outN {a.1} ∩ M, w y ≤ wSet w M :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun v _ _ => hw0 v
    have hle2 : ∑ u ∈ insert (Sum.inr ()) S_out, contractOutModuleWeight w M u ≤
        ∑ u ∈ (contractOutModule G M).outN {Sum.inl a}, contractOutModuleWeight w M u :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun u _ _ => hq0 u
    rw [Finset.sum_insert hinr_notS, hS_sum] at hle2
    change wSet w M + ∑ y ∈ G.outN {a.1} \ M, w y ≤ _ at hle2
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hhit, Finset.sum_empty, add_zero, ← hS_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun u _ _ => hq0 u

lemma wOutDeg_contractOutModule_inr_eq {V : Type*} [Fintype V] (G : Digraph V)
    (w : V → ℝ) (M : Finset V) :
    wOutDeg (contractOutModule G M) (contractOutModuleWeight w M) (Sum.inr ()) =
      wSet w (outBoundary G M) := by
  unfold wOutDeg wSet
  let emb : {b : V // b ∈ outBoundary G M} → OutModQuotVert V M :=
    fun b => Sum.inl ⟨b.1, (mem_outBoundary.mp b.2).1⟩
  have hemb_inj : Function.Injective emb := fun x y h => by
    dsimp only [emb] at h
    injection h with h1
    injection h1 with h2
    exact Subtype.ext h2
  have hout_eq : (contractOutModule G M).outN {Sum.inr ()} =
      (outBoundary G M).attach.image emb := by
    ext u
    simp only [Digraph.mem_outN, Finset.mem_singleton, Finset.mem_image, Finset.mem_attach,
      true_and, Subtype.exists, emb]
    constructor
    · rintro ⟨x, rfl, hxu⟩
      cases u with
      | inl b => exact ⟨b.1, hxu, rfl⟩
      | inr v => cases v; exact False.elim hxu
    · rintro ⟨b, hb, rfl⟩
      exact ⟨Sum.inr (), rfl, hb⟩
  rw [hout_eq, Finset.sum_image (fun x _ y _ h => hemb_inj h)]
  simpa [emb, contractOutModuleWeight] using Finset.sum_attach (outBoundary G M) w

/-- Walk-splitting helper in `contractOutModule G M`: any `k`-step walk between two uncontracted
vertices either lifts directly to `G` or factors through `Sum.inr ()`. -/
private lemma reachIn_contractOutModule_inl_or_via_inr {V : Type*} [Fintype V]
    {G : Digraph V} {M : Finset V} :
    ∀ {k : ℕ} {a b : {v : V // v ∉ M}},
      ReachIn (contractOutModule G M) k (Sum.inl a) (Sum.inl b) →
      ReachIn G k a.1 b.1 ∨
        ∃ r₁ r₂ : ℕ, 1 ≤ r₁ ∧ 1 ≤ r₂ ∧ r₁ + r₂ = k ∧
          ReachIn (contractOutModule G M) r₁ (Sum.inl a) (Sum.inr ()) ∧
          ReachIn (contractOutModule G M) r₂ (Sum.inr ()) (Sum.inl b) := by
  intro k
  induction k with
  | zero =>
    intro a b h
    exact Or.inl (congrArg Subtype.val (Sum.inl.inj h))
  | succ k ih =>
    intro a b ⟨w, haw, hwb⟩
    cases w with
    | inl c =>
      rcases ih hwb with hG | ⟨r₁, r₂, hr1, hr2, hsum, h1, h2⟩
      · exact Or.inl ⟨c.1, haw, hG⟩
      · exact Or.inr ⟨r₁ + 1, r₂, by omega, hr2, by omega, ⟨Sum.inl c, haw, h1⟩, h2⟩
    | inr u =>
      cases u
      have hk1 : 1 ≤ k := by
        cases k with
        | zero => cases hwb
        | succ _ => omega
      exact Or.inr ⟨1, k, le_rfl, hk1, by omega, ⟨Sum.inr (), haw, rfl⟩, hwb⟩

/-- **Universal Out-Module Quotient Girth Preservation (`QFree (G / M) q`):**
Contracting ANY one-sided out-module `M` (`IsOutModule G M`) preserves `QFree(q)` for all `q ≥ 1`. -/
theorem qFree_contractOutModule {V : Type*} [Fintype V] {G : Digraph V} {M : Finset V} {q : ℕ}
    (hMod : IsOutModule G M) (hQ : GaloisResidual.QFree G q) :
    GaloisResidual.QFree (contractOutModule G M) q := by
  let G' := contractOutModule G M
  -- First rule out short closed walks rooted at the contracted vertex `Sum.inr ()`.
  have hno_inr : ∀ r : ℕ, 1 ≤ r → r ≤ q → ¬ ReachIn G' r (Sum.inr ()) (Sum.inr ()) := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr1 hrq hwalk
      rcases (show ∃ k, r = k + 1 from ⟨r - 1, by omega⟩) with ⟨k, rfl⟩
      rcases hwalk with ⟨w₁, hstep1, hrest1⟩
      cases w₁ with
      | inr u => cases u; exact hstep1
      | inl b₁ =>
        have hk1 : 1 ≤ k := by
          cases k with
          | zero => cases hrest1
          | succ _ => omega
        rcases (hasDirWalk_succ_iff_snoc G' (Sum.inl b₁) (Sum.inr ()) (k - 1)).1
          (by rwa [Nat.sub_add_cancel hk1]) with ⟨w₂, hmid, hstep2⟩
        cases w₂ with
        | inr u =>
          cases u
          exact hstep2
        | inl b₂ =>
          rcases reachIn_contractOutModule_inl_or_via_inr hmid with hG | ⟨s₁, s₂, hs1, hs2, hsum, h1, _⟩
          · -- Lift `b₁.1 ⇝ b₂.1 → x → b₁.1` into `G` using the one-sided out-module property!
            rcases hstep2 with ⟨x, hxM, hb₂x⟩
            have hb₁B : b₁.1 ∈ outBoundary G M := hstep1
            rcases (mem_outBoundary.mp hb₁B).2 with ⟨x', hx'M, hx'b₁⟩
            have heq_out : G.outN {x} \ M = G.outN {x'} \ M := hMod.2.2 x hxM x' hx'M
            have hb₁_in_x' : b₁.1 ∈ G.outN {x'} \ M :=
              Finset.mem_sdiff.mpr ⟨G.mem_outN.2 ⟨x', Finset.mem_singleton_self _, hx'b₁⟩, b₁.2⟩
            have hb₁_in_x : b₁.1 ∈ G.outN {x} \ M := heq_out ▸ hb₁_in_x'
            have hxb₁ : G.adj x b₁.1 := by
              rcases G.mem_outN.1 (Finset.mem_sdiff.mp hb₁_in_x).1 with ⟨z, hz, hzb⟩
              exact (Finset.mem_singleton.mp hz) ▸ hzb
            have hcyc_x : ReachIn G (k + 1) x x := by
              have h1' : ReachIn G (k - 1 + 1) x b₂.1 := by
                have := reachIn_trans ((hasDirWalk_one_iff G x b₁.1).2 hxb₁) hG
                simpa [Nat.add_comm] using this
              have h2' := hasDirWalk_snoc G h1' hb₂x
              simpa [show k - 1 + 1 + 1 = k + 1 by omega] using h2'
            exact hQ (k + 1) hr1 hrq ⟨x, hcyc_x⟩
          · -- Strictly shorter closed walk at `Sum.inr ()` of length `1 + s₁ < k + 1`.
            have hshort : ReachIn G' (1 + s₁) (Sum.inr ()) (Sum.inr ()) :=
              reachIn_trans ((hasDirWalk_one_iff G' (Sum.inr ()) (Sum.inl b₁)).2 hstep1) h1
            exact ih (1 + s₁) (by omega) (by omega) (by omega) hshort
  -- Now rule out short closed walks at any vertex `u`.
  intro r hr1 hrq ⟨u, hwalk⟩
  cases u with
  | inr v => cases v; exact hno_inr r hr1 hrq hwalk
  | inl a =>
    rcases reachIn_contractOutModule_inl_or_via_inr hwalk with hG | ⟨r₁, r₂, hr1', hr2', hsum, h1, h2⟩
    · exact hQ r hr1 hrq ⟨a.1, hG⟩
    · have hcyc := reachIn_trans h2 h1
      rw [show r₂ + r₁ = r by omega] at hcyc
      exact hno_inr r hr1 hrq hcyc

/-- **Iterated Out-Module Contraction to an Out-Prime Quotient:**
Every finite nonempty `QFree G q` weighted digraph `(G, w)` (`w ≥ 1`) contracts by finitely many
out-module contractions to an out-prime `QFree G* q` weighted digraph `(G*, w*)` of the same
total weight with `w* ≥ 1`. -/
theorem exists_iterated_outPrime_quotient.{u} {q : ℕ} :
    ∀ (n : ℕ) {V : Type u} [Fintype V] [Nonempty V] (G : Digraph V) (w : V → ℝ),
      Fintype.card V = n → GaloisResidual.QFree G q → (∀ v : V, (1 : ℝ) ≤ w v) →
      ∃ (V' : Type u) (_ : Fintype V') (_ : Nonempty V') (G' : Digraph V') (w' : V' → ℝ),
        Fintype.card V' ≤ Fintype.card V ∧
        GaloisResidual.QFree G' q ∧
        IsOutPrime G' ∧
        (∀ v : V', (1 : ℝ) ≤ w' v) ∧
        totalWeight w' = totalWeight w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ G w hn hQ hw
    by_cases hP : IsOutPrime G
    · exact ⟨V, inferInstance, inferInstance, G, w, le_rfl, hQ, hP, hw, rfl⟩
    · unfold IsOutPrime at hP
      push Not at hP
      rcases hP with ⟨M, hMod⟩
      have hM2 : 2 ≤ M.card := hMod.1
      have hMne : M.Nonempty := Finset.card_pos.mp (by omega : 0 < M.card)
      have hlt : Fintype.card (OutModQuotVert V M) < n := hn ▸ card_outModQuotVert_lt hMod.1
      have _ : Nonempty (OutModQuotVert V M) := ⟨Sum.inr ()⟩
      obtain ⟨V', _, _, G', w', hcard', hQ', hP', hw', htot'⟩ :=
        ih (Fintype.card (OutModQuotVert V M)) hlt
          (contractOutModule G M) (contractOutModuleWeight w M) rfl
          (qFree_contractOutModule hMod hQ)
          (contractOutModuleWeight_ge_one hw hMne)
      refine ⟨V', inferInstance, inferInstance, G', w', le_trans hcard' (le_of_lt (hn.symm ▸ hlt)),
        hQ', hP', hw', htot'.trans (totalWeight_contractOutModule_eq w M)⟩

/-- **General Quotient Second-Subdiagonal Sharp CH Closure (`W ≥ q * δ + 1`):**
Whenever `(G, w)` reaches an out-prime `QFree(q)` quotient `(G*, w*)` of total weight `W` with
minimum weighted out-degree `δ*` (`0 < δ* ≤ q + 1`) and second-moment ratio
`(∑ u, (w* u)^2) / W ≥ q * (δ - δ*) + 1`, `LightCycleCharge.realWeighted_subdiagonal_outPrime_allQ`
immediately closes exact second-subdiagonal CH order **`(q : ℝ) * δ + 1 ≤ totalWeight w`**. -/
theorem realWeighted_secondSubdiagonal_of_outPrime_quotient
    {V V' : Type*} [Fintype V] [Fintype V'] [Nonempty V']
    (w : V → ℝ) (G' : Digraph V') (w' : V' → ℝ) {q : ℕ} (hq : 1 ≤ q)
    (hQ' : GaloisResidual.QFree G' q) (hP' : IsOutPrime G')
    (hw' : ∀ u : V', (1 : ℝ) ≤ w' u)
    (htot : totalWeight w' = totalWeight w)
    {δ δ' : ℝ} (hδ'_pos : 0 < δ') (hδ'_le : δ' ≤ ((q + 1 : ℕ) : ℝ))
    (hdeg' : ∀ u : V', δ' ≤ wOutDeg G' w' u)
    (hsm : (q : ℝ) * (δ - δ') + 1 ≤ (∑ u : V', (w' u) ^ 2) / totalWeight w') :
    (q : ℝ) * δ + 1 ≤ totalWeight w := by
  have hsub := (realWeighted_subdiagonal_outPrime_allQ G' hq hQ' hP' hw' hδ'_pos hδ'_le hdeg').2
  linarith

/-- Sharp extremal second-subdiagonal blowup `G_q = C_{q+1}[C_{q+1}]` on `Fin (q+1) × Fin (q+1)`:
`QFree(q)`, `(q + 2)`-regular, `|V(G_q)| = (q + 1)^2 = q * (q + 2) + 1`, with every block a
Type-1a `IsLightTrap2` out-module of deficit `λ = 2`. -/
def blowupCycleGq (q : ℕ) (hq : 1 ≤ q) : Digraph (Fin (q + 1) × Fin (q + 1)) where
  adj u v :=
    (u.1 = v.1 ∧ v.2.1 = (u.2.1 + 1) % (q + 1)) ∨ v.1.1 = (u.1.1 + 1) % (q + 1)
  loopless u h := by
    have hstep : ∀ x : Fin (q + 1), x.1 ≠ (x.1 + 1) % (q + 1) := by
      intro x heq
      by_cases hx : x.1 + 1 < q + 1
      · rw [Nat.mod_eq_of_lt hx] at heq; omega
      · have : x.1 + 1 = q + 1 := by omega
        rw [this, Nat.mod_self] at heq; omega
    rcases h with ⟨_, h2⟩ | h1
    · exact hstep u.2 h2
    · exact hstep u.1 h1

/-- Directed `(q + 1)`-cycle `C_{q+1}` on `Fin (q + 1)` (the out-prime quotient of `G_q`). -/
def dirCycleQuot (q : ℕ) (hq : 1 ≤ q) : Digraph (Fin (q + 1)) where
  adj i j := j.1 = (i.1 + 1) % (q + 1)
  loopless i h := by
    by_cases hi : i.1 + 1 < q + 1
    · rw [Nat.mod_eq_of_lt hi] at h; omega
    · have : i.1 + 1 = q + 1 := by omega
      rw [this, Nat.mod_self] at h; omega

lemma dirCycleQuot_qFree (q : ℕ) (hq : 1 ≤ q) : GaloisResidual.QFree (dirCycleQuot q hq) q := by
  have hwalk : ∀ (k : ℕ) (i j : Fin (q + 1)),
      ReachIn (dirCycleQuot q hq) k i j → j.1 = (i.1 + k) % (q + 1) := by
    intro k
    induction k with
    | zero => intro i j h; change i = j at h; subst h; simp [Nat.mod_eq_of_lt i.2]
    | succ k ih =>
      intro i j ⟨u, hiu, huj⟩
      have h1 : u.1 = (i.1 + 1) % (q + 1) := hiu
      have h2 := ih u j huj
      rw [h2, h1, Nat.mod_add_mod, show i.1 + 1 + k = i.1 + (k + 1) by omega]
  intro r hr1 hrq ⟨i, hcyc⟩
  have hmod := hwalk r i i hcyc
  by_cases hir : i.1 + r < q + 1
  · rw [Nat.mod_eq_of_lt hir] at hmod; omega
  · rw [show i.1 + r = (i.1 + r - (q + 1)) + (q + 1) by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at hmod
    omega

lemma dirCycleQuot_isOutPrime (q : ℕ) (hq : 1 ≤ q) : IsOutPrime (dirCycleQuot q hq) := by
  intro M hMod
  have hM2 : 2 ≤ M.card := hMod.1
  rcases Finset.one_lt_card.mp (by have := hMod.1; omega : 1 < M.card) with ⟨a, haM, b, hbM, hab⟩
  have hnext : ∀ x ∈ M, (⟨(x.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) ∈ M := by
    intro x hxM
    by_contra hnot
    obtain ⟨y, hyM, hxy⟩ : ∃ y ∈ M, y ≠ x := by
      by_cases hxa : x = a
      · exact ⟨b, hbM, hxa ▸ hab.symm⟩
      · exact ⟨a, haM, Ne.symm hxa⟩
    let nxt : Fin (q + 1) := ⟨(x.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
    have hmem_x : nxt ∈ (dirCycleQuot q hq).outN {x} \ M :=
      Finset.mem_sdiff.mpr ⟨(dirCycleQuot q hq).mem_outN.2 ⟨x, Finset.mem_singleton_self _, rfl⟩, hnot⟩
    have hEq_out := hMod.2.2 x hxM y hyM
    have hmem_y : nxt ∈ (dirCycleQuot q hq).outN {y} \ M := by
      have h1 : nxt ∈ (dirCycleQuot q hq).outN {x} ∧ nxt ∉ M := Finset.mem_sdiff.mp hmem_x
      have h2 := Finset.ext_iff.mp hEq_out nxt
      simp only [Finset.mem_sdiff] at h2
      exact Finset.mem_sdiff.mpr (h2.mp h1)
    rcases (dirCycleQuot q hq).mem_outN.1 (Finset.mem_sdiff.mp hmem_y).1 with ⟨z, hz, hzn⟩
    have hyn : (x.1 + 1) % (q + 1) = (y.1 + 1) % (q + 1) := (Finset.mem_singleton.mp hz) ▸ hzn
    have hyeq : y = x := by
      apply Fin.ext
      by_cases hx : x.1 + 1 < q + 1 <;> by_cases hy : y.1 + 1 < q + 1
      · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hyn; omega
      · rw [Nat.mod_eq_of_lt hx, show y.1 + 1 = q + 1 by omega, Nat.mod_self] at hyn; omega
      · rw [show x.1 + 1 = q + 1 by omega, Nat.mod_self, Nat.mod_eq_of_lt hy] at hyn; omega
      · omega
    exact hxy hyeq
  have hall : ∀ k : ℕ, (⟨(a.1 + k) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ : Fin (q + 1)) ∈ M := by
    intro k
    induction k with
    | zero => simpa [Nat.mod_eq_of_lt a.2] using haM
    | succ k ih =>
      have h := hnext _ ih
      simpa only [Nat.mod_add_mod, show a.1 + k + 1 = a.1 + (k + 1) by omega] using h
  have hMu : M = Finset.univ := by
    ext i; simp only [Finset.mem_univ, iff_true]
    have h := hall ((i.1 + (q + 1) - a.1) % (q + 1))
    have hidx : (⟨(a.1 + (i.1 + (q + 1) - a.1) % (q + 1)) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ :
        Fin (q + 1)) = i := by
      apply Fin.ext; dsimp only
      rw [Nat.add_mod_mod, show a.1 + (i.1 + (q + 1) - a.1) = i.1 + (q + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    rwa [hidx] at h
  exact (Finset.ssubset_iff_subset_ne.mp hMod.2.1).2 hMu

lemma blowupCycleGq_qFree (q : ℕ) (hq : 1 ≤ q) : GaloisResidual.QFree (blowupCycleGq q hq) q := by
  have hwalk : ∀ (k : ℕ) (u v : Fin (q + 1) × Fin (q + 1)),
      ReachIn (blowupCycleGq q hq) k u v →
      (u.1 = v.1 ∧ v.2.1 = (u.2.1 + k) % (q + 1)) ∨
        ∃ s : ℕ, 1 ≤ s ∧ s ≤ k ∧ v.1.1 = (u.1.1 + s) % (q + 1) := by
    intro k
    induction k with
    | zero =>
      intro u v h; change u = v at h; subst h
      exact Or.inl ⟨rfl, by simp [Nat.mod_eq_of_lt u.2.2]⟩
    | succ k ih =>
      intro u v ⟨w, huw, hwv⟩
      rcases huw with ⟨h1eq, h2step⟩ | h1step
      · rcases ih w v hwv with ⟨hweq, hw2⟩ | ⟨s, hs1, hsk, hws⟩
        · left
          refine ⟨h1eq.trans hweq, ?_⟩
          rw [hw2, h2step, Nat.mod_add_mod, show u.2.1 + 1 + k = u.2.1 + (k + 1) by omega]
        · right
          exact ⟨s, hs1, by omega, h1eq ▸ hws⟩
      · rcases ih w v hwv with ⟨hweq, _⟩ | ⟨s, hs1, hsk, hws⟩
        · right
          exact ⟨1, le_rfl, by omega, hweq ▸ h1step⟩
        · right
          refine ⟨s + 1, by omega, by omega, ?_⟩
          rw [hws, h1step, Nat.mod_add_mod, show u.1.1 + 1 + s = u.1.1 + (s + 1) by omega]
  intro r hr1 hrq ⟨u, hcyc⟩
  have hmod_ne : ∀ (x : Fin (q + 1)) (t : ℕ), 1 ≤ t → t ≤ q → x.1 ≠ (x.1 + t) % (q + 1) := by
    intro x t ht1 htq hEq
    by_cases hlt : x.1 + t < q + 1
    · rw [Nat.mod_eq_of_lt hlt] at hEq; omega
    · rw [show x.1 + t = (x.1 + t - (q + 1)) + (q + 1) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hEq
      omega
  rcases hwalk r u u hcyc with ⟨_, h2⟩ | ⟨s, hs1, hsr, h1⟩
  · exact hmod_ne u.2 r hr1 hrq h2
  · exact hmod_ne u.1 s hs1 (le_trans hsr hrq) h1

/-- **Theorem 2.2 (Part 1 — `outModule_quotient_qFree_and_exact_Gq_order`):**
Certifies simultaneously:
1. Universal `IsOutModule` contraction preserves `QFree(q)` and total weight `W`, and reduces
   every finite nonempty `QFree(q)` digraph to an `IsOutPrime` quotient.
2. Any Type-1a out-module hierarchy reaching an out-prime quotient at `δ* = δ - 1 ≤ q + 1` with
   `∑ (w* u)^2 / W ≥ q + 1` satisfies exact second-subdiagonal CH order `q * δ + 1 ≤ W`.
3. For every `q ≥ 2`, the extremal blowup `G_q = C_{q+1}[C_{q+1}]` is `QFree(q)` and
   `(q + 2)`-regular, every block `V_i` is a Type-1a `IsLightTrap2` out-module (`λ = 2`), and its
   out-prime quotient `C_{q+1}` (`w* ≡ q + 1`) attains exact CH equality
   `q * (q + 2) + 1 = Fintype.card (Fin (q + 1) × Fin (q + 1))` via
   `LightCycleCharge.realWeighted_subdiagonal_outPrime_allQ`. -/
theorem outModule_quotient_qFree_and_exact_Gq_order (q : ℕ) (hq : 2 ≤ q) :
    GaloisResidual.QFree (blowupCycleGq q (by omega)) q ∧
    (∀ u : Fin (q + 1) × Fin (q + 1), outDeg (blowupCycleGq q (by omega)) u = q + 2) ∧
    (∀ i : Fin (q + 1),
      let Bi : Finset (Fin (q + 1) × Fin (q + 1)) := Finset.univ.filter fun u => u.1 = i
      IsOutModule (blowupCycleGq q (by omega)) Bi ∧
      IsLightTrap2 (blowupCycleGq q (by omega)) (fun _ => (1 : ℝ)) q ((q + 2 : ℕ) : ℝ) Bi ∧
      trapDeficit (blowupCycleGq q (by omega)) (fun _ => (1 : ℝ)) ((q + 2 : ℕ) : ℝ) Bi = 2) ∧
    ((q : ℝ) * ((q + 2 : ℕ) : ℝ) + 1 ≤
        totalWeight (fun _ : Fin (q + 1) × Fin (q + 1) => (1 : ℝ)) ∧
      Fintype.card (Fin (q + 1) × Fin (q + 1)) = q * (q + 2) + 1) := by
  have hq1 : 1 ≤ q := by omega
  let Gq := blowupCycleGq q hq1
  have hQ_Gq : GaloisResidual.QFree Gq q := blowupCycleGq_qFree q hq1
  have hdeg_Gq : ∀ u : Fin (q + 1) × Fin (q + 1), outDeg Gq u = q + 2 := by
    intro u
    unfold outDeg
    let nxt : Fin (q + 1) × Fin (q + 1) := (u.1, ⟨(u.2.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩)
    let blk : Finset (Fin (q + 1) × Fin (q + 1)) :=
      Finset.univ.filter fun v => v.1.1 = (u.1.1 + 1) % (q + 1)
    have hnot : nxt ∉ blk := by
      simp only [blk, nxt, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hEq
      by_cases hu : u.1.1 + 1 < q + 1
      · rw [Nat.mod_eq_of_lt hu] at hEq; omega
      · rw [show u.1.1 + 1 = q + 1 by omega, Nat.mod_self] at hEq; omega
    have hout_eq : outN Gq u = insert nxt blk := by
      ext v
      simp only [mem_outN, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
        Gq, blowupCycleGq, nxt, blk, Prod.ext_iff, Fin.ext_iff]
      tauto
    have hblk_card : blk.card = q + 1 := by
      let f : Fin (q + 1) → Fin (q + 1) × Fin (q + 1) :=
        fun b => (⟨(u.1.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩, b)
      have hfinj : Function.Injective f := fun a b h => congrArg Prod.snd h
      have himg : Finset.univ.image f = blk := by
        ext v; simp only [Finset.mem_image, Finset.mem_univ, true_and, blk, Finset.mem_filter, f]
        constructor
        · rintro ⟨b, rfl⟩; rfl
        · intro h1; exact ⟨v.2, Prod.ext (Fin.ext h1.symm) rfl⟩
      rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_fin]
    rw [hout_eq, Finset.card_insert_of_notMem hnot, hblk_card]
  have hblocks : ∀ i : Fin (q + 1),
      let Bi : Finset (Fin (q + 1) × Fin (q + 1)) := Finset.univ.filter fun u => u.1 = i
      IsOutModule Gq Bi ∧
      IsLightTrap2 Gq (fun _ => (1 : ℝ)) q ((q + 2 : ℕ) : ℝ) Bi ∧
      trapDeficit Gq (fun _ => (1 : ℝ)) ((q + 2 : ℕ) : ℝ) Bi = 2 := by
    intro i; dsimp only
    let Bi : Finset (Fin (q + 1) × Fin (q + 1)) := Finset.univ.filter fun u => u.1 = i
    let Bnxt : Finset (Fin (q + 1) × Fin (q + 1)) :=
      Finset.univ.filter fun v => v.1.1 = (i.1 + 1) % (q + 1)
    have hBi_card : Bi.card = q + 1 := by
      have himg : Finset.univ.image (fun a : Fin (q + 1) => (i, a)) = Bi := by
        ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Bi, Finset.mem_filter]
        exact ⟨fun ⟨a, ha⟩ => ha ▸ rfl, fun h => ⟨u.2, Prod.ext h.symm rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Finset.card_fin]
    have hBnxt_card : Bnxt.card = q + 1 := by
      have himg : Finset.univ.image (fun a : Fin (q + 1) =>
          (⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩, a)) = Bnxt := by
        ext u; simp only [Finset.mem_image, Finset.mem_univ, true_and, Bnxt, Finset.mem_filter]
        exact ⟨fun ⟨a, ha⟩ => ha ▸ rfl, fun h => ⟨u.2, Prod.ext (Fin.ext h.symm) rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h), Finset.card_fin]
    have hne_mod : i.1 ≠ (i.1 + 1) % (q + 1) := by
      intro hEq
      by_cases hi : i.1 + 1 < q + 1
      · rw [Nat.mod_eq_of_lt hi] at hEq; omega
      · rw [show i.1 + 1 = q + 1 by omega, Nat.mod_self] at hEq; omega
    have hout_eq : ∀ u ∈ Bi, Gq.outN {u} \ Bi = Bnxt := by
      intro u hu
      have hui : u.1 = i := (Finset.mem_filter.mp hu).2
      ext v
      simp only [Finset.mem_sdiff, Digraph.mem_outN, Finset.mem_singleton, Bi, Bnxt,
        Finset.mem_filter, Finset.mem_univ, true_and, Gq, blowupCycleGq]
      constructor
      · rintro ⟨⟨x, rfl, (⟨h1, _⟩ | h1)⟩, hvne⟩
        · exact False.elim (hvne (h1.symm.trans hui))
        · rwa [hui] at h1
      · intro hv
        refine ⟨⟨u, rfl, Or.inr (hui.symm ▸ hv)⟩, fun hvi => hne_mod (hvi ▸ hv)⟩
    have hB_outB : outBoundary Gq Bi = Bnxt := by
      ext v
      simp only [mem_outBoundary, Bi, Bnxt, Finset.mem_filter, Finset.mem_univ, true_and, Gq, blowupCycleGq]
      constructor
      · rintro ⟨hvne, u, rfl, (⟨h1, _⟩ | h1)⟩
        · exact False.elim (hvne h1.symm)
        · exact h1
      · intro hv
        exact ⟨fun hvi => hne_mod (hvi ▸ hv), (i, ⟨0, Nat.succ_pos q⟩), rfl, Or.inr hv⟩
    have hMod : IsOutModule Gq Bi := by
      refine ⟨by omega, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun hEq => ?_⟩,
        fun u hu v hv => ?_⟩
      · have hmem : (⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩, ⟨0, Nat.succ_pos q⟩) ∈ Bi :=
          hEq.symm ▸ Finset.mem_univ _
        exact hne_mod (congrArg Fin.val (Finset.mem_filter.mp hmem).2).symm
      · convert (hout_eq u hu).trans (hout_eq v hv).symm
    have hdef : trapDeficit Gq (fun _ => (1 : ℝ)) ((q + 2 : ℕ) : ℝ) Bi = 2 := by
      rw [trapDeficit_eq_cycleCharge]; unfold cycleCharge wSet
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hBi_card]
      have hcard_any : ∀ S : Finset (Fin (q + 1) × Fin (q + 1)),
          (∀ v, v ∈ S ↔ v ∈ Bnxt) → S.card = q + 1 :=
        fun S hS => by rw [Finset.ext hS]; exact hBnxt_card
      rw [hcard_any _ (fun v => by simpa using Finset.ext_iff.mp hB_outB v)]
      push_cast; ring
    have hTrap : IsLightTrap2 Gq (fun _ => (1 : ℝ)) q ((q + 2 : ℕ) : ℝ) Bi := by
      refine ⟨by omega, by omega, fun x hx => ?_, fun x _ => ?_, by linarith⟩
      · have hxi : x.1 = i := (Finset.mem_filter.mp hx).2
        refine ⟨⟨(i, ⟨(x.2.1 + q) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Or.inl ⟨hxi.symm, ?_⟩⟩,
          ⟨(i, ⟨(x.2.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩),
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, Or.inl ⟨hxi, rfl⟩⟩⟩
        simp only [Nat.mod_add_mod, show x.2.1 + q + 1 = x.2.1 + (q + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt x.2.2]
      · unfold wOutDeg wSet
        have heq : Gq.outN {x} = outN Gq x := by
          ext y; simp [Digraph.mem_outN, mem_outN]
        rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast (le_of_eq (hdeg_Gq x).symm)
    exact ⟨hMod, hTrap, hdef⟩
  -- Bridge via the out-prime quotient `dirCycleQuot q` with uniform weight `w* ≡ q + 1`!
  let wStar : Fin (q + 1) → ℝ := fun _ => ((q + 1 : ℕ) : ℝ)
  have htot_eq : totalWeight wStar = totalWeight (fun _ : Fin (q + 1) × Fin (q + 1) => (1 : ℝ)) := by
    unfold totalWeight wSet wStar
    simp [Fintype.card_prod]; ring
  have hdeg_star : ∀ i : Fin (q + 1), ((q + 1 : ℕ) : ℝ) ≤ wOutDeg (dirCycleQuot q hq1) wStar i := by
    intro i
    unfold wOutDeg wSet wStar
    have heq : (dirCycleQuot q hq1).outN {i} = {⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩} := by
      ext j; simp only [Digraph.mem_outN, Finset.mem_singleton, dirCycleQuot, Fin.ext_iff]
      exact ⟨fun ⟨x, hx, hxj⟩ => hx ▸ hxj, fun h => ⟨i, rfl, h⟩⟩
    rw [heq, Finset.sum_singleton]
  have hsm_star : (q : ℝ) * (((q + 2 : ℕ) : ℝ) - ((q + 1 : ℕ) : ℝ)) + 1 ≤
      (∑ u : Fin (q + 1), (wStar u) ^ 2) / totalWeight wStar := by
    have hpos : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
    have htot_s : totalWeight wStar = ((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) := by
      unfold totalWeight wSet wStar; simp; ring
    have hsum_s : ∑ u : Fin (q + 1), (wStar u) ^ 2 = ((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ) ^ 2 := by
      unfold wStar; simp
    rw [hsum_s, htot_s, sq]
    have hq1_ne : ((q + 1 : ℕ) : ℝ) ≠ 0 := hpos.ne'
    have hdiv : ((q + 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ)) /
        (((q + 1 : ℕ) : ℝ) * ((q + 1 : ℕ) : ℝ)) = ((q + 1 : ℕ) : ℝ) := by
      field_simp [hq1_ne]
    rw [hdiv]; push_cast; linarith
  have horder := realWeighted_secondSubdiagonal_of_outPrime_quotient
    (fun _ : Fin (q + 1) × Fin (q + 1) => (1 : ℝ)) (dirCycleQuot q hq1) wStar hq1
    (dirCycleQuot_qFree q hq1) (dirCycleQuot_isOutPrime q hq1)
    (fun _ => by dsimp only [wStar]; exact_mod_cast (by omega : 1 ≤ q + 1))
    htot_eq (by positivity) le_rfl hdeg_star hsm_star
  refine ⟨hQ_Gq, hdeg_Gq, hblocks, horder, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin]; ring

/-- **Theorem 2.2 (Part 2 — `oddQ_secondSubdiagonal_trapFree_exact_order`):**
For every odd `q ≥ 5` (`q = 2m + 1`), every finite nonempty `QFree G q` digraph with `w v ≥ 1`,
`0 < δ ≤ q + 2`, `∀ v, δ ≤ wOutDeg G w v`, and `packTrapCharge G w q δ Finset.univ = 0`:
whenever the second-moment ratio satisfies `δ - q ≤ (∑ v, (w v)^2) / totalWeight w`, exact
second-subdiagonal CH order **`(q : ℝ) * δ + 1 ≤ totalWeight w`** holds! -/
theorem oddQ_secondSubdiagonal_trapFree_exact_order {V : Type*} [Fintype V] [Nonempty V]
    (G : Digraph V) {q : ℕ} (hq : 5 ≤ q) (hodd : Odd q) (hQ : GaloisResidual.QFree G q)
    {w : V → ℝ} (hw : ∀ v, (1 : ℝ) ≤ w v) {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ ((q + 2 : ℕ) : ℝ))
    (hdeg : ∀ v, δ ≤ wOutDeg G w v)
    (htrapFree : packTrapCharge G w q δ Finset.univ = 0)
    (hsm : δ - (q : ℝ) ≤ (∑ v : V, (w v) ^ 2) / totalWeight w) :
    (q : ℝ) * δ + 1 ≤ totalWeight w := by
  have ⟨h1, h2⟩ := realWeighted_secondSubdiagonal_trapFree_order_oddQ G hq hodd hQ hw hδ_pos hδ_le
    hdeg htrapFree
  have hq_cast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  rw [hq_cast] at h1 h2
  by_cases hle : δ ≤ ((q + 1 : ℕ) : ℝ)
  · rw [min_eq_left hle] at h2; linarith
  · have hge : ((q + 1 : ℕ) : ℝ) ≤ δ := le_of_not_ge hle
    rw [min_eq_right hge] at h1
    push_cast at h1
    linarith

end OutModuleQuotient

/-! ## Section 3: Theorem 2.3 — All-`q ≥ 2` Unweighted `(q + 2)`-Regular Out-Prime Obstruction `D_op(q)` -/

section OutPrimeObstructionDop

/-- Vertex type of `D_op(q)`: `V_0 = Fin (q + 1)` together with `q` blocks `W_1, ..., W_q` of
size `q + 2` (`|V| = (q + 1) + q * (q + 2) = q^2 + 3q + 1`). -/
abbrev DopVert (q : ℕ) : Type :=
  Fin (q + 1) ⊕ (Fin q × Fin (q + 2))

/-- Distinguished boundary return gate `b₀ = w_{1, 0}` in `D_op(q)`. -/
def dopB0 (q : ℕ) (hq : 2 ≤ q) : DopVert q :=
  Sum.inr (⟨0, by omega⟩, ⟨0, by omega⟩)

/-- Distinguished root vertex `root = w_{q, 0}` in `D_op(q)`. -/
def dopRoot (q : ℕ) (hq : 2 ≤ q) : DopVert q :=
  Sum.inr (⟨q - 1, by omega⟩, ⟨0, by omega⟩)

/-- Type-1b trap `T₁ = V₀` (`|T₁| = q + 1`) inside `D_op(q)`. -/
def dopT1 (q : ℕ) : Finset (DopVert q) :=
  Finset.univ.image Sum.inl

/-- Nested Type-2 trap `T₂ = V₀ ∪ {b₀}` (`|T₂| = q + 2`, `T₁ ⊂ T₂`) inside `D_op(q)`. -/
def dopT2 (q : ℕ) (hq : 2 ≤ q) : Finset (DopVert q) :=
  insert (dopB0 q hq) (dopT1 q)

/-- Cyclic block index `G_0, G_1, ..., G_q` (`G_0 = V_0 ∪ {b₀}`, `G_1 = W_1 \ {b₀}`,
`G_r = W_r` for `2 ≤ r ≤ q`). -/
def dopBlock (q : ℕ) : DopVert q → Fin (q + 1)
  | Sum.inl _ => ⟨0, Nat.succ_pos q⟩
  | Sum.inr (r, j) =>
      if r.1 = 0 ∧ j.1 = 0 then ⟨0, Nat.succ_pos q⟩
      else ⟨r.1 + 1, by omega⟩

/-- Explicit all-`q ≥ 2` unweighted `(q + 2)`-regular, strongly connected, out-prime `QFree(q)`
obstruction digraph `D_op(q)`. -/
def DopDigraph (q : ℕ) (hq : 2 ≤ q) : Digraph (DopVert q) where
  adj u v :=
    match u with
    | Sum.inl i =>
      match v with
      | Sum.inl i' => i'.1 = (i.1 + 1) % (q + 1)
      | Sum.inr (r', j') =>
          r'.1 = 0 ∧ (if i.1 = 0 then j'.1 < q + 1 else 0 < j'.1)
    | Sum.inr (r, j) =>
      if r.1 = 0 then
        if j.1 = 0 then
          match v with
          | Sum.inl i' => i'.1 = 1
          | Sum.inr (r', j') => r'.1 = 0 ∧ 0 < j'.1
        else
          match v with
          | Sum.inl _ => False
          | Sum.inr (r', j') =>
              (r'.1 = 0 ∧ j'.1 = 1 + j.1 % (q + 1)) ∨
              (r'.1 = 1 ∧ j' ≠ j)
      else if r.1 + 1 < q then
        match v with
        | Sum.inl _ => False
        | Sum.inr (r', j') =>
            (r' = r ∧ j'.1 = (j.1 + 1) % (q + 2)) ∨
            (r'.1 = r.1 + 1 ∧ j' ≠ j)
      else
        if j.1 = 0 then
          match v with
          | Sum.inl _ => True
          | Sum.inr (r', j') => r'.1 = 0 ∧ j'.1 = 0
        else
          match v with
          | Sum.inl i' => i'.1 + 1 ≠ j.1
          | Sum.inr (r', j') =>
              (r' = r ∧ j'.1 = (j.1 + 1) % (q + 2)) ∨
              (r'.1 = 0 ∧ j'.1 = 0)
  loopless u := by
    cases u with
    | inl i =>
      intro h; dsimp only at h
      by_cases hi : i.1 + 1 < q + 1
      · rw [Nat.mod_eq_of_lt hi] at h; omega
      · rw [show i.1 + 1 = q + 1 by omega, Nat.mod_self] at h; omega
    | inr p =>
      rcases p with ⟨r, j⟩
      dsimp only
      split_ifs with hr0 hj0 hrm hj0'
      · rintro ⟨_, hpos⟩; omega
      · rintro (⟨_, hstep⟩ | ⟨hr1, _⟩)
        · by_cases hj : j.1 < q + 1
          · rw [Nat.mod_eq_of_lt hj] at hstep; omega
          · have hjeq : j.1 = q + 1 := by omega
            rw [hjeq, Nat.mod_self] at hstep; omega
        · omega
      · rintro (⟨_, hstep⟩ | ⟨hr1, _⟩)
        · by_cases hj : j.1 + 1 < q + 2
          · rw [Nat.mod_eq_of_lt hj] at hstep; omega
          · rw [show j.1 + 1 = q + 2 by omega, Nat.mod_self] at hstep; omega
        · omega
      · rintro ⟨hr0', _⟩; omega
      · rintro (⟨_, hstep⟩ | ⟨hr0', _⟩)
        · by_cases hj : j.1 + 1 < q + 2
          · rw [Nat.mod_eq_of_lt hj] at hstep; omega
          · rw [show j.1 + 1 = q + 2 by omega, Nat.mod_self] at hstep; omega
        · omega

lemma dopVert_card (q : ℕ) : Fintype.card (DopVert q) = q ^ 2 + 3 * q + 1 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Every arc of `D_op(q)` either stays in the same block `G_t` or advances by `+1 mod (q + 1)`. -/
private lemma dop_adj_block_step {q : ℕ} (hq : 2 ≤ q) {u v : DopVert q}
    (h : (DopDigraph q hq).adj u v) :
    dopBlock q v = dopBlock q u ∨
      (dopBlock q v).1 = ((dopBlock q u).1 + 1) % (q + 1) := by
  cases u with
  | inl i =>
    cases v with
    | inl i' => left; rfl
    | inr p' =>
      rcases p' with ⟨r', j'⟩
      rcases h with ⟨hr0, hj'⟩
      by_cases hj0 : j'.1 = 0
      · left; apply Fin.ext; simp only [dopBlock, hr0, hj0, and_self, ↓reduceIte]
      · right; simp only [dopBlock]; split_ifs <;> dsimp only <;>
          first | omega | (rw [Nat.mod_eq_of_lt (by omega)]; omega)
  | inr p =>
    rcases p with ⟨r, j⟩
    dsimp only [DopDigraph] at h
    split_ifs at h with hr0 hj0 hrm hj0'
    · cases v with
      | inl i' => left; apply Fin.ext; simp only [dopBlock, hr0, hj0, and_self, ↓reduceIte]
      | inr p' =>
        rcases p' with ⟨r', j'⟩
        rcases h with ⟨hr'0, hj'pos⟩
        right; simp only [dopBlock]; split_ifs <;> dsimp only <;>
          first | omega | (rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · cases v with
      | inl _ => exact False.elim h
      | inr p' =>
        rcases p' with ⟨r', j'⟩
        rcases h with ⟨hr'0, hj'eq⟩ | ⟨hr'1, _⟩
        · left; apply Fin.ext; simp only [dopBlock]; split_ifs <;> (try dsimp only) <;> omega
        · right; simp only [dopBlock]; split_ifs <;> dsimp only <;>
            first | omega | (rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · cases v with
      | inl _ => exact False.elim h
      | inr p' =>
        rcases p' with ⟨r', j'⟩
        rcases h with ⟨rfl, _⟩ | ⟨hr'eq, _⟩
        · left; simp only [dopBlock, hr0, false_and, ↓reduceIte]
        · right
          simp only [dopBlock]; split_ifs <;> dsimp only <;>
            first | omega | (rw [Nat.mod_eq_of_lt (by omega)]; omega)
    · cases v with
      | inl _ =>
        right
        simp only [dopBlock]; split_ifs <;> dsimp only <;>
          first | omega | (rw [show r.1 + 1 + 1 = q + 1 by omega, Nat.mod_self])
      | inr p' =>
        rcases p' with ⟨r', j'⟩
        rcases h with ⟨hr'0, hj'0⟩
        right
        simp only [dopBlock]; split_ifs <;> dsimp only <;>
          first | omega | (rw [show r.1 + 1 + 1 = q + 1 by omega, Nat.mod_self])
    · cases v with
      | inl _ =>
        right
        simp only [dopBlock]; split_ifs <;> dsimp only <;>
          first | omega | (rw [show r.1 + 1 + 1 = q + 1 by omega, Nat.mod_self])
      | inr p' =>
        rcases p' with ⟨r', j'⟩
        rcases h with ⟨rfl, _⟩ | ⟨hr'0, hj'0⟩
        · left; simp only [dopBlock, hr0, false_and, ↓reduceIte]
        · right
          simp only [dopBlock]; split_ifs <;> dsimp only <;>
            first | omega | (rw [show r.1 + 1 + 1 = q + 1 by omega, Nat.mod_self])

private lemma reachInOn_mem_left {V : Type*} {G : Digraph V} {S : Finset V} :
    ∀ {k : ℕ} {u v : V}, ReachInOn G S k u v → u ∈ S
  | 0, _, _, h => h.1
  | _ + 1, _, _, h => h.1

private lemma reachInOn_mem_right {V : Type*} {G : Digraph V} {S : Finset V} :
    ∀ {k : ℕ} {u v : V}, ReachInOn G S k u v → v ∈ S
  | 0, _, _, h => h.2 ▸ h.1
  | _ + 1, _, _, ⟨_, _, _, hrest⟩ => reachInOn_mem_right hrest

/-- Every `k`-step walk in `D_op(q)` either stays inside a single block `dopBlock q u` or advances
the cyclic block index by some `1 ≤ s ≤ k` steps mod `(q + 1)`. -/
private lemma dop_walk_stay_or_advance {q : ℕ} (hq : 2 ≤ q) :
    ∀ {k : ℕ} {u v : DopVert q},
      ReachIn (DopDigraph q hq) k u v →
      ReachInOn (DopDigraph q hq) (Finset.univ.filter fun w => dopBlock q w = dopBlock q u) k u v ∨
      ∃ s : ℕ, 1 ≤ s ∧ s ≤ k ∧ (dopBlock q v).1 = ((dopBlock q u).1 + s) % (q + 1) := by
  intro k
  induction k with
  | zero =>
    intro u v h
    change u = v at h; subst h
    exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  | succ k ih =>
    intro u v ⟨x, hux, hxv⟩
    rcases dop_adj_block_step hq hux with hsame | hinc
    · rcases ih hxv with hstay | ⟨s, hs1, hsk, hmod⟩
      · left
        have hstay' : ReachInOn (DopDigraph q hq)
            (Finset.univ.filter fun w => dopBlock q w = dopBlock q u) k x v := by
          simpa [hsame] using hstay
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, x, hux, hstay'⟩
      · right; exact ⟨s, hs1, by omega, hsame ▸ hmod⟩
    · rcases ih hxv with hstay | ⟨s, hs1, hsk, hmod⟩
      · right
        have hvx : dopBlock q v = dopBlock q x := (Finset.mem_filter.mp (reachInOn_mem_right hstay)).2
        exact ⟨1, le_rfl, by omega, hvx.symm ▸ hinc⟩
      · right
        refine ⟨s + 1, by omega, by omega, ?_⟩
        rw [hmod, hinc, Nat.mod_add_mod, show (dopBlock q u).1 + 1 + s = (dopBlock q u).1 + (s + 1) by omega]

/-- `D_op(q)` is `QFree q` for every `q ≥ 2`. -/
theorem dopDigraph_qFree (q : ℕ) (hq : 2 ≤ q) : GaloisResidual.QFree (DopDigraph q hq) q := by
  let G := DopDigraph q hq
  let B (b : Fin (q + 1)) : Finset (DopVert q) := Finset.univ.filter fun w => dopBlock q w = b
  -- Deterministic path along `x_1 → x_2 → ... → x_q` inside `B 0`:
  have hB0_from_pos : ∀ (t : ℕ) (i : Fin (q + 1)), 1 ≤ i.1 → (hit : i.1 + t ≤ q) →
      ∀ w : DopVert q, ReachInOn G (B ⟨0, Nat.succ_pos q⟩) t (Sum.inl i) w →
        w = Sum.inl ⟨i.1 + t, by omega⟩ := by
    intro t
    induction t with
    | zero =>
      intro i _ _ w hw; rw [← hw.2]; simp
    | succ t ih =>
      intro i hi1 hit w ⟨_, x, hix, hxw⟩
      have hxB := reachInOn_mem_left hxw
      have hx_eq : x = Sum.inl ⟨i.1 + 1, by omega⟩ := by
        cases x with
        | inl i' =>
          congr 1; apply Fin.ext
          have h1 : i'.1 = (i.1 + 1) % (q + 1) := hix
          rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < q + 1)] at h1; exact h1
        | inr p =>
          rcases p with ⟨r', j'⟩
          rcases hix with ⟨hr'0, hj'⟩
          have hi0 : ¬ i.1 = 0 := by omega
          simp only [hi0, ↓reduceIte] at hj'
          have hblk := (Finset.mem_filter.mp hxB).2
          have hval := congrArg Fin.val hblk
          have hnot : ¬ (r'.1 = 0 ∧ j'.1 = 0) := by omega
          simp only [dopBlock, hnot, ↓reduceIte] at hval; omega
      subst hx_eq
      have hres := ih ⟨i.1 + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega) w hxw
      rw [hres]; congr 1; exact Fin.ext (by dsimp only; omega)
  have hB0_step_q : ∀ w : DopVert q,
      ReachInOn G (B ⟨0, Nat.succ_pos q⟩) 1 (Sum.inl ⟨q, by omega⟩) w →
      w = Sum.inl ⟨0, Nat.succ_pos q⟩ := by
    intro w ⟨_, x, hqx, hxw⟩
    have hxB := hxw.1
    have hxe : x = w := hxw.2
    subst hxe
    cases x with
    | inl i' =>
      congr 1; apply Fin.ext
      have h1 : i'.1 = (q + 1) % (q + 1) := hqx
      rw [Nat.mod_self] at h1; exact h1
    | inr p =>
      rcases p with ⟨r', j'⟩
      rcases hqx with ⟨hr'0, hj'⟩
      have hq0 : ¬ q = 0 := by omega
      simp only [hq0, ↓reduceIte] at hj'
      have hblk := (Finset.mem_filter.mp hxB).2
      have hval := congrArg Fin.val hblk
      have hnot : ¬ (r'.1 = 0 ∧ j'.1 = 0) := by omega
      simp only [dopBlock, hnot, ↓reduceIte] at hval; omega
  have hB0_no_b0 : ∀ r : ℕ, 1 ≤ r → r ≤ q →
      ¬ ReachInOn G (B ⟨0, Nat.succ_pos q⟩) r (dopB0 q hq) (dopB0 q hq) := by
    intro r hr1 hrq hwalk
    rcases (show ∃ k, r = k + 1 from ⟨r - 1, by omega⟩) with ⟨k, rfl⟩
    rcases hwalk with ⟨_, x, hbx, hxb⟩
    have hxB := reachInOn_mem_left hxb
    have hx1 : x = Sum.inl ⟨1, by omega⟩ := by
      cases x with
      | inl i' =>
        dsimp only [G, DopDigraph, dopB0] at hbx
        congr 1; exact Fin.ext hbx
      | inr p =>
        rcases p with ⟨r', j'⟩
        dsimp only [G, DopDigraph, dopB0] at hbx
        rcases hbx with ⟨hr'0, hj'pos⟩
        have hblk := (Finset.mem_filter.mp hxB).2
        have hval := congrArg Fin.val hblk
        have hnot : ¬ (r'.1 = 0 ∧ j'.1 = 0) := by omega
        simp only [dopBlock, hnot, ↓reduceIte] at hval; omega
    subst hx1
    have hreach := hB0_from_pos k ⟨1, by omega⟩ le_rfl (by dsimp only; omega) (dopB0 q hq) hxb
    cases hreach
  have hB0_no_x0 : ∀ r : ℕ, 1 ≤ r → r ≤ q →
      ¬ ReachInOn G (B ⟨0, Nat.succ_pos q⟩) r (Sum.inl ⟨0, Nat.succ_pos q⟩) (Sum.inl ⟨0, Nat.succ_pos q⟩) := by
    intro r hr1 hrq hwalk
    rcases (show ∃ k, r = k + 1 from ⟨r - 1, by omega⟩) with ⟨k, rfl⟩
    rcases hwalk with ⟨_, x, h0x, hx0⟩
    have hxB := reachInOn_mem_left hx0
    cases x with
    | inl i' =>
      have hi' : i' = ⟨1, by omega⟩ := by
        apply Fin.ext
        have h1 : i'.1 = (0 + 1) % (q + 1) := h0x
        rw [Nat.mod_eq_of_lt (by omega : 1 < q + 1)] at h1; exact h1
      subst hi'
      have hreach := hB0_from_pos k ⟨1, by omega⟩ le_rfl (by dsimp only; omega) _ hx0
      have hval := congrArg Fin.val (Sum.inl.inj hreach)
      dsimp only at hval; omega
    | inr p =>
      rcases p with ⟨r', j'⟩
      rcases h0x with ⟨hr'0, _⟩
      have hblk := (Finset.mem_filter.mp hxB).2
      have hj'0 : j'.1 = 0 := by
        by_contra hjne
        have hval := congrArg Fin.val hblk
        have hnot : ¬ (r'.1 = 0 ∧ j'.1 = 0) := by omega
        simp only [dopBlock, hnot, ↓reduceIte] at hval; omega
      have hxb0 : (Sum.inr (r', j') : DopVert q) = dopB0 q hq := by
        dsimp only [dopB0]; congr 1; exact Prod.ext (Fin.ext hr'0) (Fin.ext hj'0)
      rw [hxb0] at hx0
      cases k with
      | zero => cases hx0.2
      | succ k' =>
        rcases hx0 with ⟨_, y, hby, hy0⟩
        have hyB := reachInOn_mem_left hy0
        have hy1 : y = Sum.inl ⟨1, by omega⟩ := by
          cases y with
          | inl i' =>
            dsimp only [G, DopDigraph, dopB0] at hby
            congr 1; exact Fin.ext hby
          | inr p' =>
            rcases p' with ⟨r'', j''⟩
            dsimp only [G, DopDigraph, dopB0] at hby
            rcases hby with ⟨hr''0, hj''pos⟩
            have hblk' := (Finset.mem_filter.mp hyB).2
            have hval := congrArg Fin.val hblk'
            have hnot : ¬ (r''.1 = 0 ∧ j''.1 = 0) := by omega
            simp only [dopBlock, hnot, ↓reduceIte] at hval; omega
        subst hy1
        have hreach := hB0_from_pos k' ⟨1, by omega⟩ le_rfl (by dsimp only; omega) _ hy0
        have hval := congrArg Fin.val (Sum.inl.inj hreach)
        dsimp only at hval; omega
  -- Helper: split `ReachInOn G S (a + b) u v` into two walks of lengths `a` and `b`.
  have hsplit_on : ∀ {S : Finset (DopVert q)} {a b : ℕ} {u v : DopVert q},
      ReachInOn G S (a + b) u v → ∃ w : DopVert q, ReachInOn G S a u w ∧ ReachInOn G S b w v := by
    intro S a b
    induction a with
    | zero =>
      intro u v h
      have h0 : ReachInOn G S b u v := by simpa using h
      exact ⟨u, ⟨reachInOn_mem_left h0, rfl⟩, h0⟩
    | succ a ih =>
      intro u v h
      rw [show a + 1 + b = (a + b) + 1 by omega] at h
      rcases h with ⟨huS, x, hux, hxv⟩
      rcases ih hxv with ⟨w, hxw, hwv⟩
      exact ⟨w, ⟨huS, x, hux, hxw⟩, hwv⟩
  have htrans_on : ∀ {S : Finset (DopVert q)} {a b : ℕ} {u w v : DopVert q},
      ReachInOn G S a u w → ReachInOn G S b w v → ReachInOn G S (a + b) u v := by
    intro S a b
    induction a with
    | zero => intro u w v h1 h2; rw [h1.2]; simpa using h2
    | succ a ih =>
      intro u w v ⟨huS, x, hux, hxw⟩ hwv
      rw [show a + 1 + b = (a + b) + 1 by omega]
      exact ⟨huS, x, hux, ih hxw hwv⟩
  -- Main proof of `QFree G q`:
  intro r hr1 hrq ⟨u, hcyc⟩
  rcases dop_walk_stay_or_advance hq hcyc with hstay | ⟨s, hs1, hsr, hmod⟩
  · -- Stayed in single block `dopBlock q u`: analyze by block `u`!
    cases u with
    | inl i =>
      by_cases hi0 : i.1 = 0
      · have hi_eq : i = ⟨0, Nat.succ_pos q⟩ := Fin.ext hi0
        subst hi_eq
        exact hB0_no_x0 r hr1 hrq hstay
      · by_cases hlt : i.1 + r ≤ q
        · have hres := hB0_from_pos r i (by omega) hlt (Sum.inl i) hstay
          have hval := congrArg Fin.val (Sum.inl.inj hres)
          dsimp only at hval; omega
        · -- Walk crosses `x_q → x_0`; rotate closed walk to `x_0`!
          let t₁ : ℕ := q - i.1
          let t₂ : ℕ := r - (t₁ + 1)
          have hsum : (t₁ + 1) + t₂ = r := by omega
          have hstay' : ReachInOn G (B ⟨0, Nat.succ_pos q⟩) ((t₁ + 1) + t₂) (Sum.inl i) (Sum.inl i) := by
            rw [hsum]; exact hstay
          rcases hsplit_on hstay' with ⟨w, hw1, hw2⟩
          rcases hsplit_on hw1 with ⟨z, hz1, hz2⟩
          have hz_eq : z = Sum.inl ⟨q, by omega⟩ := by
            have := hB0_from_pos t₁ i (by omega) (by omega) z hz1
            rw [this]; congr 1; exact Fin.ext (by dsimp only; omega)
          subst hz_eq
          have hw_eq : w = Sum.inl ⟨0, Nat.succ_pos q⟩ := hB0_step_q w hz2
          subst hw_eq
          have hrot := htrans_on hw2 hw1
          rw [show t₂ + (t₁ + 1) = r by omega] at hrot
          exact hB0_no_x0 r hr1 hrq hrot
    | inr p =>
      rcases p with ⟨blk, j⟩
      by_cases h00 : blk.1 = 0 ∧ j.1 = 0
      · have hu_eq : (Sum.inr (blk, j) : DopVert q) = dopB0 q hq := by
          dsimp only [dopB0]; congr 1; exact Prod.ext (Fin.ext h00.1) (Fin.ext h00.2)
        have hblk0 : dopBlock q (Sum.inr (blk, j)) = ⟨0, Nat.succ_pos q⟩ := by
          apply Fin.ext; simp only [dopBlock, h00, and_self, ↓reduceIte]
        rw [hblk0, hu_eq] at hstay
        exact hB0_no_b0 r hr1 hrq hstay
      · -- Block `dopBlock q (inr (blk, j)) = ⟨blk.1 + 1, _⟩`:
        have hblk_eq : dopBlock q (Sum.inr (blk, j)) = ⟨blk.1 + 1, by omega⟩ := by
          apply Fin.ext; simp only [dopBlock, h00, ↓reduceIte]
        rw [hblk_eq] at hstay
        by_cases hr0 : blk.1 = 0
        · -- Block 1 (`W_1 \ {b_0}`): pure directed `(q + 1)`-cycle on `j ∈ {1..q+1}`!
          have hj_pos : 1 ≤ j.1 := by omega
          have hstep1 : ∀ (t : ℕ) (a c : Fin (q + 2)), 1 ≤ a.1 →
              ReachInOn G (B ⟨blk.1 + 1, by omega⟩) t (Sum.inr (blk, a)) (Sum.inr (blk, c)) →
              (c.1 - 1) = ((a.1 - 1) + t) % (q + 1) := by
            intro t
            induction t with
            | zero =>
              intro a c ha1 h
              have hac : a = c := congrArg Prod.snd (Sum.inr.inj h.2)
              subst hac; simp [Nat.mod_eq_of_lt (by omega : a.1 - 1 < q + 1)]
            | succ t ih =>
              intro a c ha1 ⟨_, x, hax, hxc⟩
              have hxB := reachInOn_mem_left hxc
              cases x with
              | inl _ =>
                have hblkx := (Finset.mem_filter.mp hxB).2
                have := congrArg Fin.val hblkx; simp only [dopBlock] at this; omega
              | inr p' =>
                rcases p' with ⟨r', j'⟩
                dsimp only [G, DopDigraph] at hax
                have ha0 : ¬ a.1 = 0 := by omega
                simp only [hr0, ha0, ↓reduceIte] at hax
                rcases hax with ⟨hr'0, hj'eq⟩ | ⟨hr'1, _⟩
                · have hreq : r' = blk := Fin.ext (hr'0.trans hr0.symm)
                  subst hreq
                  have hnext := ih j' c (by omega) hxc
                  have hmod1 : (j'.1 - 1) = ((a.1 - 1) + 1) % (q + 1) := by
                    rw [hj'eq]; simp only [Nat.add_sub_cancel_left]
                    rw [show a.1 - 1 + 1 = a.1 by omega]
                  rw [hnext, hmod1, Nat.mod_add_mod,
                    show a.1 - 1 + 1 + t = a.1 - 1 + (t + 1) by omega]
                · have hblkx := (Finset.mem_filter.mp hxB).2
                  have hval := congrArg Fin.val hblkx
                  have hnot : ¬ (r'.1 = 0 ∧ j'.1 = 0) := by omega
                  simp only [dopBlock, hnot, ↓reduceIte] at hval; omega
          have hmod1 := hstep1 r j j hj_pos hstay
          by_cases hlt : (j.1 - 1) + r < q + 1
          · rw [Nat.mod_eq_of_lt hlt] at hmod1; omega
          · rw [show (j.1 - 1) + r = ((j.1 - 1) + r - (q + 1)) + (q + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod1; omega
        · by_cases hrm : blk.1 + 1 < q
          · -- Block `2 .. q - 1` (`W_{blk+1}`): pure directed `(q + 2)`-cycle!
            have hstep2 : ∀ (t : ℕ) (a c : Fin (q + 2)),
                ReachInOn G (B ⟨blk.1 + 1, by omega⟩) t (Sum.inr (blk, a)) (Sum.inr (blk, c)) →
                c.1 = (a.1 + t) % (q + 2) := by
              intro t
              induction t with
              | zero =>
                intro a c h
                have hac : a = c := congrArg Prod.snd (Sum.inr.inj h.2)
                subst hac; simp [Nat.mod_eq_of_lt a.2]
              | succ t ih =>
                intro a c ⟨_, x, hax, hxc⟩
                have hxB := reachInOn_mem_left hxc
                cases x with
                | inl _ =>
                  have hblkx := (Finset.mem_filter.mp hxB).2
                  have := congrArg Fin.val hblkx; simp only [dopBlock] at this; omega
                | inr p' =>
                  rcases p' with ⟨r', j'⟩
                  dsimp only [G, DopDigraph] at hax
                  simp only [hr0, ↓reduceIte, hrm] at hax
                  rcases hax with ⟨rfl, hj'eq⟩ | ⟨hr'1, _⟩
                  · have hnext := ih j' c hxc
                    rw [hnext, hj'eq, Nat.mod_add_mod, show a.1 + 1 + t = a.1 + (t + 1) by omega]
                  · have hblkx := (Finset.mem_filter.mp hxB).2
                    have hval := congrArg Fin.val hblkx
                    have hnot : ¬ (r'.1 = 0 ∧ j'.1 = 0) := by omega
                    simp only [dopBlock, hnot, ↓reduceIte] at hval; omega
            have hmod2 := hstep2 r j j hstay
            by_cases hlt : j.1 + r < q + 2
            · rw [Nat.mod_eq_of_lt hlt] at hmod2; omega
            · rw [show j.1 + r = (j.1 + r - (q + 2)) + (q + 2) by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod2; omega
          · -- Block `q` (`W_q`): `root = (q-1, 0)` has NO internal arcs in `W_q`, and `1 → 2 → ... → q+1 → 0` is a path!
            have hstepq : ∀ (t : ℕ) (a c : Fin (q + 2)), 1 ≤ t →
                ReachInOn G (B ⟨blk.1 + 1, by omega⟩) t (Sum.inr (blk, a)) (Sum.inr (blk, c)) →
                1 ≤ a.1 ∧ c.1 = (a.1 + t) % (q + 2) ∧ a.1 + t ≤ q + 2 := by
              intro t
              induction t with
              | zero => intro _ _ ht; omega
              | succ t ih =>
                intro a c _ ⟨_, x, hax, hxc⟩
                have hxB := reachInOn_mem_left hxc
                have ha_ne0 : a.1 ≠ 0 := by
                  intro ha0
                  cases x with
                  | inl _ =>
                    have hblkx := (Finset.mem_filter.mp hxB).2
                    have := congrArg Fin.val hblkx; simp only [dopBlock] at this; omega
                  | inr p' =>
                    rcases p' with ⟨r', j'⟩
                    dsimp only [G, DopDigraph] at hax
                    simp only [hr0, ↓reduceIte, hrm, ha0] at hax
                    have hblkx := (Finset.mem_filter.mp hxB).2
                    have hval := congrArg Fin.val hblkx
                    simp only [dopBlock, hax, and_self, ↓reduceIte] at hval; omega
                cases x with
                | inl _ =>
                  have hblkx := (Finset.mem_filter.mp hxB).2
                  have := congrArg Fin.val hblkx; simp only [dopBlock] at this; omega
                | inr p' =>
                  rcases p' with ⟨r', j'⟩
                  dsimp only [G, DopDigraph] at hax
                  simp only [hr0, ↓reduceIte, hrm, ha_ne0] at hax
                  rcases hax with ⟨rfl, hj'eq⟩ | ⟨hr'0, hj'0⟩
                  · cases t with
                    | zero =>
                      have hjc : j' = c := congrArg Prod.snd (Sum.inr.inj hxc.2)
                      subst hjc
                      exact ⟨by omega, hj'eq, by omega⟩
                    | succ t' =>
                      rcases ih j' c (by omega) hxc with ⟨hj'1, hmod', hle'⟩
                      have ha_lt : a.1 + 1 < q + 2 := by
                        by_contra hge
                        have ha_eq : a.1 = q + 1 := by omega
                        have hq2 : (a.1 + 1) % (q + 2) = 0 := by
                          rw [ha_eq, show q + 1 + 1 = q + 2 by omega, Nat.mod_self]
                        rw [hq2] at hj'eq
                        omega
                      rw [Nat.mod_eq_of_lt ha_lt] at hj'eq
                      refine ⟨by omega, ?_, by omega⟩
                      rw [hmod', hj'eq, show a.1 + 1 + (t' + 1) = a.1 + (t' + 1 + 1) by omega]
                  · have hblkx := (Finset.mem_filter.mp hxB).2
                    have hval := congrArg Fin.val hblkx
                    simp only [dopBlock, hr'0, hj'0, and_self, ↓reduceIte] at hval; omega
            rcases hstepq r j j hr1 hstay with ⟨hj1, hmodq, hleq⟩
            by_cases hlt : j.1 + r < q + 2
            · rw [Nat.mod_eq_of_lt hlt] at hmodq; omega
            · have heq : j.1 + r = q + 2 := by omega
              rw [heq, Nat.mod_self] at hmodq; omega
  · -- Block index advanced by `1 ≤ s ≤ r ≤ q` mod `(q + 1)`: impossible!
    by_cases hlt : (dopBlock q u).1 + s < q + 1
    · rw [Nat.mod_eq_of_lt hlt] at hmod; omega
    · rw [show (dopBlock q u).1 + s = ((dopBlock q u).1 + s - (q + 1)) + (q + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod; omega

/-- Every vertex of `D_op(q)` has out-degree exactly `q + 2` (`(q + 2)`-regularity). -/
theorem dopDigraph_outDeg_eq (q : ℕ) (hq : 2 ≤ q) (u : DopVert q) :
    outDeg (DopDigraph q hq) u = q + 2 := by
  unfold outDeg
  cases u with
  | inl i =>
    let nxt : DopVert q := Sum.inl ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
    let B : Finset (DopVert q) :=
      (Finset.univ.filter fun j : Fin (q + 2) => if i.1 = 0 then j.1 < q + 1 else 0 < j.1).image
        (fun j => Sum.inr (⟨0, by omega⟩, j))
    have hEq : outN (DopDigraph q hq) (Sum.inl i) = insert nxt B := by
      ext v
      simp only [mem_outN, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, DopDigraph, nxt, B]
      cases v with
      | inl i' =>
        simp only [Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false]
        exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
      | inr p' =>
        rcases p' with ⟨r', j'⟩
        simp only [reduceCtorEq, false_or, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
        exact ⟨fun ⟨hr, hj⟩ => ⟨j', hj, hr.symm, rfl⟩, fun ⟨j, hj, hr, hjeq⟩ => ⟨hr.symm, hjeq ▸ hj⟩⟩
    have hnot : nxt ∉ B := by
      intro h; rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; dsimp only [nxt] at heq; cases heq
    have hBcard : B.card = q + 1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inr.inj h))]
      split_ifs
      · have hfilt : (Finset.univ.filter fun j : Fin (q + 2) => j.1 < q + 1) =
            Finset.univ.erase ⟨q + 1, by omega⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
            ne_eq, Fin.ext_iff]; have hj := j.2; omega
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      · have hfilt : (Finset.univ.filter fun j : Fin (q + 2) => 0 < j.1) =
            Finset.univ.erase ⟨0, by omega⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
            ne_eq, Fin.ext_iff]; have hj := j.2; omega
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
    rw [hEq, Finset.card_insert_of_notMem hnot, hBcard]
  | inr p =>
    rcases p with ⟨r, j⟩
    by_cases hr0 : r.1 = 0
    · by_cases hj0 : j.1 = 0
      · -- `b_0`: sees `x_1` and `(0, 1..q+1)` (`1 + (q + 1) = q + 2`).
        let x1 : DopVert q := Sum.inl ⟨1, by omega⟩
        let B : Finset (DopVert q) :=
          (Finset.univ.erase (⟨0, by omega⟩ : Fin (q + 2))).image
            (fun j' => Sum.inr (⟨0, by omega⟩, j'))
        have hEq : outN (DopDigraph q hq) (Sum.inr (r, j)) = insert x1 B := by
          ext v; simp only [mem_outN, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
            Finset.mem_univ, and_true, DopDigraph, hr0, hj0, ↓reduceIte, x1, B]
          cases v with
          | inl i' =>
            simp only [Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false]
            exact ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
          | inr p' =>
            rcases p' with ⟨r', j'⟩
            simp only [reduceCtorEq, false_or, Sum.inr.injEq, Prod.mk.injEq, ne_eq, Fin.ext_iff]
            exact ⟨fun ⟨hr, hj⟩ => ⟨j', by omega, hr.symm, rfl⟩,
              fun ⟨k, hk, hr, hkeq⟩ => ⟨hr.symm, by omega⟩⟩
        have hnot : x1 ∉ B := by
          intro h; rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; dsimp only [x1] at heq; cases heq
        rw [hEq, Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      · -- `W_1 \ {b_0}`: 1 internal neighbor in `W_1` + `(q + 1)` neighbors in `W_2`.
        let nxt : DopVert q := Sum.inr (⟨0, by omega⟩, ⟨1 + j.1 % (q + 1), by have := Nat.mod_lt j.1 (by omega : 0 < q + 1); omega⟩)
        let B : Finset (DopVert q) :=
          (Finset.univ.erase j).image (fun k => Sum.inr (⟨1, by omega⟩, k))
        have hEq : outN (DopDigraph q hq) (Sum.inr (r, j)) = insert nxt B := by
          ext v; simp only [mem_outN, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
            Finset.mem_univ, and_true, DopDigraph, hr0, hj0, ↓reduceIte, nxt, B]
          cases v with
          | inl _ => simp
          | inr p' =>
            rcases p' with ⟨r', j'⟩
            simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · left; exact ⟨h1, h2⟩
              · right; exact ⟨j', h2, h1.symm, rfl⟩
            · rintro (⟨h1, h2⟩ | ⟨k, hk, h1, h2⟩)
              · left; exact ⟨h1, h2⟩
              · right; exact ⟨h1.symm, Fin.ext h2 ▸ hk⟩
        have hnot : nxt ∉ B := by
          intro h; rcases Finset.mem_image.mp h with ⟨_, _, heq⟩
          dsimp only [nxt] at heq
          have := congrArg (fun p : Fin q × Fin (q + 2) => p.1.1) (Sum.inr.inj heq)
          dsimp only at this; omega
        rw [hEq, Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
    · by_cases hrm : r.1 + 1 < q
      · -- `W_2 .. W_{q-1}`: 1 internal neighbor + `(q + 1)` in next block.
        let nxt : DopVert q := Sum.inr (r, ⟨(j.1 + 1) % (q + 2), Nat.mod_lt _ (by omega)⟩)
        let B : Finset (DopVert q) :=
          (Finset.univ.erase j).image (fun k => Sum.inr (⟨r.1 + 1, hrm⟩, k))
        have hEq : outN (DopDigraph q hq) (Sum.inr (r, j)) = insert nxt B := by
          ext v; simp only [mem_outN, Finset.mem_insert, Finset.mem_image, Finset.mem_erase,
            Finset.mem_univ, and_true, DopDigraph, hr0, hrm, ↓reduceIte, nxt, B]
          cases v with
          | inl _ => simp
          | inr p' =>
            rcases p' with ⟨r', j'⟩
            simp only [Sum.inr.injEq, Prod.mk.injEq]
            constructor
            · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
              · left; exact ⟨h1, Fin.ext h2⟩
              · right; exact ⟨j', h2, Fin.ext h1.symm, rfl⟩
            · rintro (⟨h1, h2⟩ | ⟨k, hk, h1, h2⟩)
              · left; exact ⟨h1, congrArg Fin.val h2⟩
              · right; exact ⟨congrArg Fin.val h1.symm, h2 ▸ hk⟩
        have hnot : nxt ∉ B := by
          intro h; rcases Finset.mem_image.mp h with ⟨_, _, heq⟩
          dsimp only [nxt] at heq
          have := congrArg (fun p : Fin q × Fin (q + 2) => p.1.1) (Sum.inr.inj heq)
          dsimp only at this; omega
        rw [hEq, Finset.card_insert_of_notMem hnot,
          Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      · by_cases hj0 : j.1 = 0
        · -- `root`: sees `V_0` (`q + 1`) and `b_0` (`1`).
          have hEq : outN (DopDigraph q hq) (Sum.inr (r, j)) = insert (dopB0 q hq) (dopT1 q) := by
            ext v; simp only [mem_outN, Finset.mem_insert, dopT1, dopB0, Finset.mem_image,
              Finset.mem_univ, true_and, DopDigraph, hr0, hrm, hj0, ↓reduceIte]
            cases v with
            | inl i' => simp
            | inr p' =>
              rcases p' with ⟨r', j'⟩
              simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq, exists_false, or_false]
          have hnot : dopB0 q hq ∉ dopT1 q := by
            intro h; rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; cases heq
          rw [hEq, Finset.card_insert_of_notMem hnot, dopT1,
            Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
        · -- `W_q \ {root}`: sees 1 internal in `W_q`, `b_0`, and `q` vertices of `V_0`.
          let nxt : DopVert q := Sum.inr (r, ⟨(j.1 + 1) % (q + 2), Nat.mod_lt _ (by omega)⟩)
          let V0sub : Finset (DopVert q) :=
            (Finset.univ.erase (⟨j.1 - 1, by omega⟩ : Fin (q + 1))).image Sum.inl
          have hEq : outN (DopDigraph q hq) (Sum.inr (r, j)) =
              insert nxt (insert (dopB0 q hq) V0sub) := by
            ext v; simp only [mem_outN, Finset.mem_insert, V0sub, dopB0, Finset.mem_image,
              Finset.mem_erase, Finset.mem_univ, and_true, DopDigraph, hr0, hrm, hj0, ↓reduceIte, nxt]
            cases v with
            | inl i' =>
              simp only [reduceCtorEq, false_or, Sum.inl.injEq, ne_eq, Fin.ext_iff]
              exact ⟨fun h => ⟨i', by omega, rfl⟩, fun ⟨k, hk, hkeq⟩ => by omega⟩
            | inr p' =>
              rcases p' with ⟨r', j'⟩
              simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, reduceCtorEq, and_false,
                exists_false, or_false]
          have hnot1 : dopB0 q hq ∉ V0sub := by
            intro h; rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; dsimp only [dopB0] at heq; cases heq
          have hnot2 : nxt ∉ insert (dopB0 q hq) V0sub := by
            intro h
            rcases Finset.mem_insert.mp h with heq | hmem
            · dsimp only [nxt, dopB0] at heq
              have := congrArg (fun p : Fin q × Fin (q + 2) => p.1.1) (Sum.inr.inj heq)
              dsimp only at this; omega
            · rcases Finset.mem_image.mp hmem with ⟨_, _, heq⟩; dsimp only [nxt] at heq; cases heq
          rw [hEq, Finset.card_insert_of_notMem hnot2, Finset.card_insert_of_notMem hnot1,
            Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
          omega

/-- Any two distinct vertices in the same block `G_t` jointly cover ALL of the next block
`G_{(t + 1) mod (q + 1)}` in `D_op(q)`. -/
private lemma dop_nextBlock_cover_of_two {q : ℕ} (hq : 2 ≤ q) {u₁ u₂ : DopVert q}
    (hne : u₁ ≠ u₂) (hblk : dopBlock q u₁ = dopBlock q u₂) :
    ∀ y : DopVert q, (dopBlock q y).1 = ((dopBlock q u₁).1 + 1) % (q + 1) →
      (DopDigraph q hq).adj u₁ y ∨ (DopDigraph q hq).adj u₂ y := by
  intro y hy
  cases h1 : u₁ with
  | inl i₁ =>
    have hb0 : dopBlock q u₁ = ⟨0, Nat.succ_pos q⟩ := by rw [h1]; rfl
    have hy1 : (dopBlock q y).1 = 1 := by
      rw [hy, hb0]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
    cases y with
    | inl _ => simp [dopBlock] at hy1
    | inr py =>
      rcases py with ⟨ry, jy⟩
      have hry : ry.1 = 0 ∧ 0 < jy.1 := by
        by_cases h00 : ry.1 = 0 ∧ jy.1 = 0
        · simp only [dopBlock, h00, and_self, ↓reduceIte] at hy1; exact absurd hy1 (by decide)
        · simp only [dopBlock, h00, ↓reduceIte] at hy1; omega
      by_cases hi1 : i₁.1 = 0
      · -- `u₁ = x_0`, so `u₂ ≠ x_0` lies in `(V_0 \ {x_0}) ∪ {b_0}`, which covers ALL of `G_1`!
        right
        cases h2 : u₂ with
        | inl i₂ =>
          have hi2 : i₂.1 ≠ 0 := fun h => hne (by rw [h1, h2]; congr 1; exact Fin.ext (hi1.trans h.symm))
          dsimp only [DopDigraph]; exact ⟨hry.1, by simp [hi2, hry.2]⟩
        | inr p₂ =>
          rcases p₂ with ⟨r₂, j₂⟩
          rw [h2] at hblk; rw [hb0] at hblk
          have hr20 : r₂.1 = 0 ∧ j₂.1 = 0 := by
            simp only [dopBlock] at hblk; split_ifs at hblk with h00
            · exact h00
            · have := congrArg Fin.val hblk; dsimp only at this; omega
          dsimp only [DopDigraph]; simp [hr20.1, hr20.2, hry.1, hry.2]
      · left; dsimp only [DopDigraph]; exact ⟨hry.1, by simp [hi1, hry.2]⟩
  | inr p₁ =>
    rcases p₁ with ⟨r₁, j₁⟩
    by_cases h00 : r₁.1 = 0 ∧ j₁.1 = 0
    · -- `u₁ = b_0` ALREADY covers 100% of `G_1`!
      left
      have hb0 : dopBlock q u₁ = ⟨0, Nat.succ_pos q⟩ := by rw [h1]; simp [dopBlock, h00.1, h00.2]
      have hy1 : (dopBlock q y).1 = 1 := by
        rw [hy, hb0]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
      cases y with
      | inl _ => simp [dopBlock] at hy1
      | inr py =>
        rcases py with ⟨ry, jy⟩
        have hry : ry.1 = 0 ∧ 0 < jy.1 := by
          by_cases h00' : ry.1 = 0 ∧ jy.1 = 0
          · simp only [dopBlock, h00', and_self, ↓reduceIte] at hy1; exact absurd hy1 (by decide)
          · simp only [dopBlock, h00', ↓reduceIte] at hy1; omega
        dsimp only [DopDigraph]; simp [h00.1, h00.2, hry.1, hry.2]
    · have hb1 : dopBlock q u₁ = ⟨r₁.1 + 1, by omega⟩ := by rw [h1]; simp only [dopBlock, h00, ↓reduceIte]
      cases h2 : u₂ with
      | inl _ =>
        rw [h2, hb1] at hblk; simp only [dopBlock] at hblk
        have := congrArg Fin.val hblk; dsimp only at this; omega
      | inr p₂ =>
        rcases p₂ with ⟨r₂, j₂⟩
        rw [h2, hb1] at hblk
        have h00_2 : ¬ (r₂.1 = 0 ∧ j₂.1 = 0) := by
          intro h'; simp only [dopBlock, h'.1, h'.2, and_self, ↓reduceIte] at hblk
          have := congrArg Fin.val hblk; dsimp only at this; omega
        have hr_eq : r₁ = r₂ := by
          simp only [dopBlock, h00_2, ↓reduceIte] at hblk
          exact Fin.ext (by have := congrArg Fin.val hblk; dsimp only at this; omega)
        subst hr_eq
        have hj_ne : j₁ ≠ j₂ := fun h => hne (by rw [h1, h2, h])
        by_cases hr0 : r₁.1 = 0
        · have hy2 : (dopBlock q y).1 = 2 := by
            rw [hy, hb1]; dsimp only; rw [hr0]; exact Nat.mod_eq_of_lt (by omega)
          cases y with
          | inl _ => simp [dopBlock] at hy2
          | inr py =>
            rcases py with ⟨ry, jy⟩
            have hry : ry.1 = 1 := by
              by_cases h00' : ry.1 = 0 ∧ jy.1 = 0
              · simp only [dopBlock, h00', and_self, ↓reduceIte] at hy2; exact absurd hy2 (by decide)
              · simp only [dopBlock, h00', ↓reduceIte] at hy2; omega
            have hj1_ne0 : ¬ j₁.1 = 0 := by omega
            have hj2_ne0 : ¬ j₂.1 = 0 := by omega
            by_cases h1j : jy ≠ j₁
            · left; dsimp only [DopDigraph]
              simp only [hr0, hj1_ne0, ↓reduceIte]
              exact Or.inr ⟨hry, h1j⟩
            · right; push Not at h1j
              dsimp only [DopDigraph]
              simp only [hr0, hj2_ne0, ↓reduceIte]
              exact Or.inr ⟨hry, h1j ▸ hj_ne⟩
        · by_cases hrm : r₁.1 + 1 < q
          · have hyr : (dopBlock q y).1 = r₁.1 + 2 := by
              rw [hy, hb1]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
            cases y with
            | inl _ => simp [dopBlock] at hyr
            | inr py =>
              rcases py with ⟨ry, jy⟩
              have hry : ry.1 = r₁.1 + 1 := by
                by_cases h00' : ry.1 = 0 ∧ jy.1 = 0
                · simp only [dopBlock, h00', and_self, ↓reduceIte] at hyr; omega
                · simp only [dopBlock, h00', ↓reduceIte] at hyr; omega
              by_cases h1j : jy ≠ j₁
              · left; dsimp only [DopDigraph]; simp only [hr0, hrm, ↓reduceIte]
                exact Or.inr ⟨hry, h1j⟩
              · right; push Not at h1j
                dsimp only [DopDigraph]; simp only [hr0, hrm, ↓reduceIte]
                exact Or.inr ⟨hry, h1j ▸ hj_ne⟩
          · -- `r₁ = q - 1`: `G_0 = V_0 ∪ {b_0}`!
            have hrq : r₁.1 = q - 1 := by omega
            have hy0 : (dopBlock q y).1 = 0 := by
              rw [hy, hb1]; dsimp only
              rw [hrq, show q - 1 + 1 + 1 = q + 1 by omega, Nat.mod_self]
            cases y with
            | inl iy =>
              by_cases hj1_0 : j₁.1 = 0
              · left; dsimp only [DopDigraph]; simp [hr0, hrm, hj1_0]
              · by_cases hj2_0 : j₂.1 = 0
                · right; dsimp only [DopDigraph]; simp [hr0, hrm, hj2_0]
                · by_cases hmiss : iy.1 + 1 ≠ j₁.1
                  · left; dsimp only [DopDigraph]; simp [hr0, hrm, hj1_0, hmiss]
                  · right; dsimp only [DopDigraph]; simp only [hr0, hrm, hj2_0, ↓reduceIte]
                    intro h2m; exact hj_ne (Fin.ext (by omega))
            | inr py =>
              rcases py with ⟨ry, jy⟩
              have hry0 : ry.1 = 0 ∧ jy.1 = 0 := by
                by_cases h' : ry.1 = 0 ∧ jy.1 = 0
                · exact h'
                · simp only [dopBlock, h', ↓reduceIte] at hy0; omega
              left; dsimp only [DopDigraph]
              by_cases hj1_0 : j₁.1 = 0
              · simp [hr0, hrm, hj1_0, hry0.1, hry0.2]
              · simp [hr0, hrm, hj1_0, hry0.1, hry0.2]

/-- Every vertex `u` of `D_op(q)` has at least `2` distinct out-neighbors in the next block
`G_{(dopBlock u + 1) mod (q + 1)}`. -/
private lemma dop_exists_two_nextBlock {q : ℕ} (hq : 2 ≤ q) (u : DopVert q) :
    ∃ y₁ y₂ : DopVert q, y₁ ≠ y₂ ∧
      (dopBlock q y₁).1 = ((dopBlock q u).1 + 1) % (q + 1) ∧
      (dopBlock q y₂).1 = ((dopBlock q u).1 + 1) % (q + 1) ∧
      (DopDigraph q hq).adj u y₁ ∧ (DopDigraph q hq).adj u y₂ := by
  cases u with
  | inl i =>
    refine ⟨Sum.inr (⟨0, by omega⟩, ⟨1, by omega⟩), Sum.inr (⟨0, by omega⟩, ⟨2, by omega⟩),
      ?_, ?_, ?_, ?_, ?_⟩
    · intro h; have := congrArg (fun p : Fin q × Fin (q + 2) => p.2.1) (Sum.inr.inj h); dsimp only at this; omega
    · simp [dopBlock, Nat.mod_eq_of_lt (by omega : 1 < q + 1)]
    · simp [dopBlock, Nat.mod_eq_of_lt (by omega : 1 < q + 1)]
    · dsimp only [DopDigraph]; refine ⟨rfl, ?_⟩; split_ifs <;> omega
    · dsimp only [DopDigraph]; refine ⟨rfl, ?_⟩; split_ifs <;> omega
  | inr p =>
    rcases p with ⟨r, j⟩
    by_cases hr0 : r.1 = 0
    · by_cases hj0 : j.1 = 0
      · refine ⟨Sum.inr (⟨0, by omega⟩, ⟨1, by omega⟩), Sum.inr (⟨0, by omega⟩, ⟨2, by omega⟩),
          ?_, ?_, ?_, ?_, ?_⟩
        · intro h; have := congrArg (fun p : Fin q × Fin (q + 2) => p.2.1) (Sum.inr.inj h); dsimp only at this; omega
        · simp [dopBlock, hr0, hj0, Nat.mod_eq_of_lt (by omega : 1 < q + 1)]
        · simp [dopBlock, hr0, hj0, Nat.mod_eq_of_lt (by omega : 1 < q + 1)]
        · dsimp only [DopDigraph]; simp [hr0, hj0]
        · dsimp only [DopDigraph]; simp [hr0, hj0]
      · let k₁ : Fin (q + 2) := ⟨(j.1 + 1) % (q + 2), Nat.mod_lt _ (by omega)⟩
        let k₂ : Fin (q + 2) := ⟨(j.1 + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩
        have hk12 : k₁ ≠ k₂ := by
          intro h; have h1 := congrArg Fin.val h
          dsimp only [k₁, k₂] at h1
          by_cases h1lt : j.1 + 1 < q + 2 <;> by_cases h2lt : j.1 + 2 < q + 2
          · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at h1; omega
          · rw [Nat.mod_eq_of_lt h1lt, show j.1 + 2 = q + 2 by omega, Nat.mod_self] at h1; omega
          · omega
          · rw [show j.1 + 1 = q + 2 by omega, Nat.mod_self,
              show j.1 + 2 = 1 + (q + 2) by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at h1; omega
        have hk1ne : k₁ ≠ j := by
          intro h; have h1 := congrArg Fin.val h; dsimp only [k₁] at h1
          by_cases hlt : j.1 + 1 < q + 2
          · rw [Nat.mod_eq_of_lt hlt] at h1; omega
          · rw [show j.1 + 1 = q + 2 by omega, Nat.mod_self] at h1; omega
        have hk2ne : k₂ ≠ j := by
          intro h; have h1 := congrArg Fin.val h; dsimp only [k₂] at h1
          by_cases hlt : j.1 + 2 < q + 2
          · rw [Nat.mod_eq_of_lt hlt] at h1; omega
          · rw [show j.1 + 2 = (j.1 + 2 - (q + 2)) + (q + 2) by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at h1; omega
        refine ⟨Sum.inr (⟨1, by omega⟩, k₁), Sum.inr (⟨1, by omega⟩, k₂), ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact hk12 (congrArg Prod.snd (Sum.inr.inj h))
        · simp [dopBlock, hr0, hj0, Nat.mod_eq_of_lt (by omega : 2 < q + 1)]
        · simp [dopBlock, hr0, hj0, Nat.mod_eq_of_lt (by omega : 2 < q + 1)]
        · dsimp only [DopDigraph]; simp [hr0, hj0, hk1ne]
        · dsimp only [DopDigraph]; simp [hr0, hj0, hk2ne]
    · by_cases hrm : r.1 + 1 < q
      · let k₁ : Fin (q + 2) := ⟨(j.1 + 1) % (q + 2), Nat.mod_lt _ (by omega)⟩
        let k₂ : Fin (q + 2) := ⟨(j.1 + 2) % (q + 2), Nat.mod_lt _ (by omega)⟩
        have hk12 : k₁ ≠ k₂ := by
          intro h; have h1 := congrArg Fin.val h; dsimp only [k₁, k₂] at h1
          by_cases h1lt : j.1 + 1 < q + 2 <;> by_cases h2lt : j.1 + 2 < q + 2
          · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at h1; omega
          · rw [Nat.mod_eq_of_lt h1lt, show j.1 + 2 = q + 2 by omega, Nat.mod_self] at h1; omega
          · omega
          · rw [show j.1 + 1 = q + 2 by omega, Nat.mod_self,
              show j.1 + 2 = 1 + (q + 2) by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at h1; omega
        have hk1ne : k₁ ≠ j := by
          intro h; have h1 := congrArg Fin.val h; dsimp only [k₁] at h1
          by_cases hlt : j.1 + 1 < q + 2
          · rw [Nat.mod_eq_of_lt hlt] at h1; omega
          · rw [show j.1 + 1 = q + 2 by omega, Nat.mod_self] at h1; omega
        have hk2ne : k₂ ≠ j := by
          intro h; have h1 := congrArg Fin.val h; dsimp only [k₂] at h1
          by_cases hlt : j.1 + 2 < q + 2
          · rw [Nat.mod_eq_of_lt hlt] at h1; omega
          · rw [show j.1 + 2 = (j.1 + 2 - (q + 2)) + (q + 2) by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega)] at h1; omega
        refine ⟨Sum.inr (⟨r.1 + 1, hrm⟩, k₁), Sum.inr (⟨r.1 + 1, hrm⟩, k₂), ?_, ?_, ?_, ?_, ?_⟩
        · intro h; exact hk12 (congrArg Prod.snd (Sum.inr.inj h))
        · simp [dopBlock, hr0, Nat.mod_eq_of_lt (by omega : r.1 + 1 + 1 < q + 1)]
        · simp [dopBlock, hr0, Nat.mod_eq_of_lt (by omega : r.1 + 1 + 1 < q + 1)]
        · dsimp only [DopDigraph]; simp [hr0, hrm, hk1ne]
        · dsimp only [DopDigraph]; simp [hr0, hrm, hk2ne]
      · -- `r = q - 1`: sees `b_0` and some `x_i ∈ V_0`!
        have hrq : r.1 = q - 1 := by omega
        let i₀ : Fin (q + 1) := ⟨if j.1 = 1 then 1 else 0, by split_ifs <;> omega⟩
        refine ⟨dopB0 q hq, Sum.inl i₀, (by intro h; dsimp only [dopB0] at h; cases h), ?_, ?_, ?_, ?_⟩
        · simp only [dopB0, dopBlock, hr0, false_and, and_self, ↓reduceIte]
          rw [hrq, show q - 1 + 1 + 1 = q + 1 by omega, Nat.mod_self]
        · simp only [dopBlock, hr0, false_and, ↓reduceIte]
          rw [hrq, show q - 1 + 1 + 1 = q + 1 by omega, Nat.mod_self]
        · dsimp only [DopDigraph, dopB0]; simp only [hr0, hrm, ↓reduceIte]; split_ifs <;> simp
        · dsimp only [DopDigraph, i₀]; split_ifs <;> omega

/-- `D_op(q)` is strongly connected for every `q ≥ 2`. -/
theorem dopDigraph_stronglyConnected (q : ℕ) (hq : 2 ≤ q) (u v : DopVert q) :
    ∃ k : ℕ, ReachIn (DopDigraph q hq) k u v := by
  let G := DopDigraph q hq
  -- First: `b_0` reaches EVERY vertex of every block `G_t` (`0 ≤ t ≤ q`).
  have hb0_reach_blk : ∀ t : ℕ, t ≤ q → ∀ w : DopVert q, (dopBlock q w).1 = t →
      ∃ k : ℕ, ReachIn G k (dopB0 q hq) w := by
    intro t
    induction t with
    | zero =>
      intro _ w hw
      cases w with
      | inl i =>
        by_cases hi0 : i.1 = 0
        · have hi_eq : i = ⟨0, Nat.succ_pos q⟩ := Fin.ext hi0
          subst hi_eq
          have hwalk : ∀ s : ℕ, (hs : s ≤ q - 1) →
              ReachIn G s (Sum.inl ⟨1, by omega⟩) (Sum.inl ⟨1 + s, by omega⟩) := by
            intro s
            induction s with
            | zero => intro _; rfl
            | succ s ih =>
              intro hs
              refine hasDirWalk_snoc G (ih (by omega)) ?_
              dsimp only [G, DopDigraph]
              rw [Nat.mod_eq_of_lt (by omega : 1 + s + 1 < q + 1)]; omega
          have h1 : ReachIn G 1 (dopB0 q hq) (Sum.inl ⟨1, by omega⟩) :=
            ⟨_, by dsimp only [G, DopDigraph, dopB0]; rfl, rfl⟩
          have h2 := hwalk (q - 1) le_rfl
          have h3 : G.adj (Sum.inl ⟨1 + (q - 1), by omega⟩) (Sum.inl ⟨0, Nat.succ_pos q⟩) := by
            dsimp only [G, DopDigraph]; rw [show 1 + (q - 1) + 1 = q + 1 by omega, Nat.mod_self]
          exact ⟨1 + (q - 1) + 1, hasDirWalk_snoc G (reachIn_trans h1 h2) h3⟩
        · have hwalk : ∀ s : ℕ, (hs : s ≤ q - 1) →
              ReachIn G s (Sum.inl ⟨1, by omega⟩) (Sum.inl ⟨1 + s, by omega⟩) := by
            intro s
            induction s with
            | zero => intro _; rfl
            | succ s ih =>
              intro hs
              refine hasDirWalk_snoc G (ih (by omega)) ?_
              dsimp only [G, DopDigraph]
              rw [Nat.mod_eq_of_lt (by omega : 1 + s + 1 < q + 1)]; omega
          have h1 : ReachIn G 1 (dopB0 q hq) (Sum.inl ⟨1, by omega⟩) :=
            ⟨_, by dsimp only [G, DopDigraph, dopB0]; rfl, rfl⟩
          have h2 := hwalk (i.1 - 1) (by omega)
          have hieq : (Sum.inl ⟨1 + (i.1 - 1), by omega⟩ : DopVert q) = Sum.inl i := by
            congr 1; exact Fin.ext (by dsimp only; omega)
          rw [hieq] at h2
          exact ⟨1 + (i.1 - 1), reachIn_trans h1 h2⟩
      | inr p =>
        rcases p with ⟨r, j⟩
        have h00 : r.1 = 0 ∧ j.1 = 0 := by
          by_cases h' : r.1 = 0 ∧ j.1 = 0
          · exact h'
          · simp only [dopBlock, h', ↓reduceIte] at hw; omega
        have hweq : (Sum.inr (r, j) : DopVert q) = dopB0 q hq := by
          dsimp only [dopB0]; congr 1; exact Prod.ext (Fin.ext h00.1) (Fin.ext h00.2)
        exact ⟨0, hweq.symm⟩
    | succ t ih =>
      intro ht w hw
      -- Pick two distinct vertices in block `t`:
      have htwo : ∃ a₁ a₂ : DopVert q, a₁ ≠ a₂ ∧ (dopBlock q a₁).1 = t ∧ (dopBlock q a₂).1 = t := by
        cases t with
        | zero =>
          exact ⟨Sum.inl ⟨0, Nat.succ_pos q⟩, Sum.inl ⟨1, by omega⟩,
            fun h => by have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega, rfl, rfl⟩
        | succ t' =>
          refine ⟨Sum.inr (⟨t', by omega⟩, ⟨1, by omega⟩), Sum.inr (⟨t', by omega⟩, ⟨2, by omega⟩),
            ?_, ?_, ?_⟩
          · intro h; have := congrArg (fun p : Fin q × Fin (q + 2) => p.2.1) (Sum.inr.inj h); dsimp only at this; omega
          · simp [dopBlock]
          · simp [dopBlock]
      rcases htwo with ⟨a₁, a₂, hne, ha1, ha2⟩
      have hblk_eq : dopBlock q a₁ = dopBlock q a₂ := Fin.ext (ha1.trans ha2.symm)
      have hw_next : (dopBlock q w).1 = ((dopBlock q a₁).1 + 1) % (q + 1) := by
        rw [hw, ha1, Nat.mod_eq_of_lt (by omega)]
      rcases dop_nextBlock_cover_of_two hq hne hblk_eq w hw_next with hadj1 | hadj2
      · rcases ih (by omega) a₁ ha1 with ⟨k, hk⟩
        exact ⟨k + 1, hasDirWalk_snoc G hk hadj1⟩
      · rcases ih (by omega) a₂ ha2 with ⟨k, hk⟩
        exact ⟨k + 1, hasDirWalk_snoc G hk hadj2⟩
  -- Second: EVERY vertex `u` reaches `b_0` (advance block-by-block to block `q`, then step to `b_0`).
  have hreach_b0 : ∀ d : ℕ, ∀ x : DopVert q, q - (dopBlock q x).1 = d →
      ∃ k : ℕ, ReachIn G k x (dopB0 q hq) := by
    intro d
    induction d with
    | zero =>
      intro x hx
      have hbq : (dopBlock q x).1 = q := by have := (dopBlock q x).2; omega
      cases x with
      | inl _ => simp [dopBlock] at hbq; omega
      | inr p =>
        rcases p with ⟨r, j⟩
        have hrq : r.1 = q - 1 := by
          simp only [dopBlock] at hbq; split_ifs at hbq <;> dsimp only at hbq <;> omega
        refine ⟨1, dopB0 q hq, ?_, rfl⟩
        have hr0 : ¬ r.1 = 0 := by omega
        have hrm : ¬ r.1 + 1 < q := by omega
        dsimp only [G, DopDigraph, dopB0]
        simp only [hr0, hrm, ↓reduceIte]; split_ifs <;> simp
    | succ d ih =>
      intro x hx
      rcases dop_exists_two_nextBlock hq x with ⟨y, _, _, hyblk, _, hxy, _⟩
      have hbx_lt : (dopBlock q x).1 + 1 < q + 1 := by omega
      rw [Nat.mod_eq_of_lt hbx_lt] at hyblk
      rcases ih y (by omega) with ⟨k, hk⟩
      exact ⟨k + 1, ⟨y, hxy, hk⟩⟩
  rcases hreach_b0 (q - (dopBlock q u).1) u rfl with ⟨k₁, hk₁⟩
  rcases hb0_reach_blk (dopBlock q v).1 (by have := (dopBlock q v).2; omega) v rfl with ⟨k₂, hk₂⟩
  exact ⟨k₁ + k₂, reachIn_trans hk₁ hk₂⟩

/-- **`D_op(q)` is Out-Prime (`IsOutPrime (DopDigraph q hq)`) for EVERY `q ≥ 2`!** -/
theorem dopDigraph_isOutPrime (q : ℕ) (hq : 2 ≤ q) : IsOutPrime (DopDigraph q hq) := by
  let G := DopDigraph q hq
  intro M hMod
  -- Out-module differential closure: if `u, v ∈ M`, `u → y`, and `¬ (v → y)`, then `y ∈ M`.
  have hdiff_mem : ∀ {u v y : DopVert q}, u ∈ M → v ∈ M → G.adj u y → ¬ G.adj v y → y ∈ M := by
    intro u v y huM hvM huy hnvy
    by_contra hyNot
    have hy_in : y ∈ G.outN {u} \ M :=
      Finset.mem_sdiff.mpr ⟨G.mem_outN.2 ⟨u, Finset.mem_singleton_self _, huy⟩, hyNot⟩
    have hEq_out := hMod.2.2 u huM v hvM
    have hy_v : y ∈ G.outN {v} \ M := by
      have h1 : y ∈ G.outN {u} ∧ y ∉ M := Finset.mem_sdiff.mp hy_in
      have h2 := Finset.ext_iff.mp hEq_out y
      simp only [Finset.mem_sdiff] at h2
      exact Finset.mem_sdiff.mpr (h2.mp h1)
    rcases G.mem_outN.1 (Finset.mem_sdiff.mp hy_v).1 with ⟨z, hz, hzy⟩
    exact hnvy ((Finset.mem_singleton.mp hz) ▸ hzy)
  -- Block disjointness of out-neighborhood: if `b_w ≠ b_y` and `(b_w + 1) % (q + 1) ≠ b_y`, then `¬ (w → y)`.
  have hno_adj_far : ∀ {w y : DopVert q},
      dopBlock q y ≠ dopBlock q w → (dopBlock q y).1 ≠ ((dopBlock q w).1 + 1) % (q + 1) →
      ¬ G.adj w y := by
    intro w y h1 h2 hwy
    rcases dop_adj_block_step hq hwy with h | h
    · exact h1 h
    · exact h2 h
  -- Full-block propagation: if `w ∈ M` is in block `r - 1` and `u₁ ≠ u₂ ∈ M` are in block `r`,
  -- then ALL of block `r + 1` is contained in `M`!
  have hprop_step : ∀ {r : Fin (q + 1)},
      (∃ w ∈ M, ((dopBlock q w).1 + 1) % (q + 1) = r.1) →
      (∃ u₁ ∈ M, ∃ u₂ ∈ M, u₁ ≠ u₂ ∧ dopBlock q u₁ = r ∧ dopBlock q u₂ = r) →
      ∀ y : DopVert q, (dopBlock q y).1 = (r.1 + 1) % (q + 1) → y ∈ M := by
    intro r ⟨w, hwM, hwr⟩ ⟨u₁, hu1M, u₂, hu2M, hne, hb1, hb2⟩ y hy
    have hnw : ¬ G.adj w y := by
      refine hno_adj_far ?_ ?_
      · intro hEq
        have hval := congrArg Fin.val hEq
        rw [hy] at hval
        -- `(w + 1) % (q+1) = r` and `(r + 1) % (q+1) = w` implies `(w + 2) % (q+1) = w`, impossible for `q ≥ 2`!
        have h2 : ((dopBlock q w).1 + 2) % (q + 1) = (dopBlock q w).1 := by
          rw [show (dopBlock q w).1 + 2 = (dopBlock q w).1 + 1 + 1 by omega,
            ← Nat.mod_add_mod, hwr, hval]
        by_cases hlt : (dopBlock q w).1 + 2 < q + 1
        · rw [Nat.mod_eq_of_lt hlt] at h2; omega
        · rw [show (dopBlock q w).1 + 2 = ((dopBlock q w).1 + 2 - (q + 1)) + (q + 1) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at h2; omega
      · rw [hy, hwr]
        intro hEq
        by_cases hlt : r.1 + 1 < q + 1
        · rw [Nat.mod_eq_of_lt hlt] at hEq; omega
        · rw [show r.1 + 1 = q + 1 by omega, Nat.mod_self] at hEq; omega
    have hy' : (dopBlock q y).1 = ((dopBlock q u₁).1 + 1) % (q + 1) := by rw [hb1, hy]
    rcases dop_nextBlock_cover_of_two hq hne (hb1.trans hb2.symm) y hy' with h1 | h2
    · exact hdiff_mem hu1M hwM h1 hnw
    · exact hdiff_mem hu2M hwM h2 hnw
  -- Every block `b : Fin (q + 1)` has at least `2` distinct vertices!
  have hblk_two : ∀ b : Fin (q + 1), ∃ x₁ x₂ : DopVert q, x₁ ≠ x₂ ∧
      dopBlock q x₁ = b ∧ dopBlock q x₂ = b := by
    intro b
    by_cases hb0 : b.1 = 0
    · refine ⟨Sum.inl ⟨0, Nat.succ_pos q⟩, Sum.inl ⟨1, by omega⟩,
        fun h => by have := congrArg Fin.val (Sum.inl.inj h); dsimp only at this; omega,
        Fin.ext hb0.symm, Fin.ext hb0.symm⟩
    · refine ⟨Sum.inr (⟨b.1 - 1, by omega⟩, ⟨1, by omega⟩),
        Sum.inr (⟨b.1 - 1, by omega⟩, ⟨2, by omega⟩), ?_, ?_, ?_⟩
      · intro h; have := congrArg (fun p : Fin q × Fin (q + 2) => p.2.1) (Sum.inr.inj h); dsimp only at this; omega
      · apply Fin.ext; simp only [dopBlock, one_ne_zero, and_false, ↓reduceIte]; omega
      · apply Fin.ext; simp only [dopBlock, show (2 : ℕ) ≠ 0 by decide, and_false, ↓reduceIte]; omega
  -- Once ANY seed `(w in r-1, u₁ ≠ u₂ in r)` lies in `M`, iterating `hprop_step` gives `M = univ`!
  have hcascade : ∀ {r : Fin (q + 1)},
      (∃ w ∈ M, ((dopBlock q w).1 + 1) % (q + 1) = r.1) →
      (∃ u₁ ∈ M, ∃ u₂ ∈ M, u₁ ≠ u₂ ∧ dopBlock q u₁ = r ∧ dopBlock q u₂ = r) →
      False := by
    intro r hw0 hu0
    have hall : ∀ k : ℕ,
        (∃ w ∈ M, ((dopBlock q w).1 + 1) % (q + 1) = (r.1 + k) % (q + 1)) ∧
        (∃ u₁ ∈ M, ∃ u₂ ∈ M, u₁ ≠ u₂ ∧
          dopBlock q u₁ = ⟨(r.1 + k) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ ∧
          dopBlock q u₂ = ⟨(r.1 + k) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩) := by
      intro k
      induction k with
      | zero =>
        simpa [Nat.mod_eq_of_lt r.2] using And.intro hw0 hu0
      | succ k ih =>
        let rk : Fin (q + 1) := ⟨(r.1 + k) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
        let rnext : Fin (q + 1) := ⟨(r.1 + (k + 1)) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
        have hfull := hprop_step (r := rk) ih.1 ih.2
        rcases ih.2 with ⟨u₁, hu1M, _, _, _, hbu1, _⟩
        rcases hblk_two rnext with ⟨x₁, x₂, hxne, hbx1, hbx2⟩
        have hstep_mod : (rk.1 + 1) % (q + 1) = rnext.1 := by
          dsimp only [rk, rnext]
          rw [Nat.mod_add_mod, show r.1 + k + 1 = r.1 + (k + 1) by omega]
        refine ⟨⟨u₁, hu1M, by rw [hbu1]; exact hstep_mod⟩,
          ⟨x₁, hfull x₁ (by rw [hbx1, hstep_mod]), x₂, hfull x₂ (by rw [hbx2, hstep_mod]),
            hxne, hbx1, hbx2⟩⟩
    have hMu : M = Finset.univ := by
      ext y; simp only [Finset.mem_univ, iff_true]
      let k : ℕ := ((dopBlock q y).1 + q - r.1) % (q + 1)
      let rk : Fin (q + 1) := ⟨(r.1 + k) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
      have hrk_next : (rk.1 + 1) % (q + 1) = (dopBlock q y).1 := by
        dsimp only [rk, k]
        rw [Nat.mod_add_mod,
          show r.1 + ((dopBlock q y).1 + q - r.1) % (q + 1) + 1 =
            (r.1 + 1) + ((dopBlock q y).1 + q - r.1) % (q + 1) by omega,
          Nat.add_mod_mod,
          show (r.1 + 1) + ((dopBlock q y).1 + q - r.1) = (dopBlock q y).1 + (q + 1) by
            have := r.2; omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (dopBlock q y).2]
      exact hprop_step (r := rk) (hall k).1 (hall k).2 y hrk_next.symm
    exact (Finset.ssubset_iff_subset_ne.mp hMod.2.1).2 hMu
  -- Step A: If `M` contains two vertices in DIFFERENT blocks, we immediately extract a seed!
  have hdiff_blk : ∀ {a b : DopVert q}, a ∈ M → b ∈ M → dopBlock q a ≠ dopBlock q b → False := by
    intro a b haM hbM hne_blk
    have hnot_both : ¬ ((dopBlock q b).1 = ((dopBlock q a).1 + 1) % (q + 1) ∧
        (dopBlock q a).1 = ((dopBlock q b).1 + 1) % (q + 1)) := by
      rintro ⟨h1, h2⟩
      have hmod2 : ((dopBlock q a).1 + 2) % (q + 1) = (dopBlock q a).1 := by
        rw [show (dopBlock q a).1 + 2 = (dopBlock q a).1 + 1 + 1 by omega,
          ← Nat.mod_add_mod, ← h1, h2]
      by_cases hlt : (dopBlock q a).1 + 2 < q + 1
      · rw [Nat.mod_eq_of_lt hlt] at hmod2; omega
      · rw [show (dopBlock q a).1 + 2 = ((dopBlock q a).1 + 2 - (q + 1)) + (q + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hmod2; omega
    have hgood_pair : ∃ x z : DopVert q, x ∈ M ∧ z ∈ M ∧
        dopBlock q x ≠ dopBlock q z ∧ (dopBlock q z).1 ≠ ((dopBlock q x).1 + 1) % (q + 1) := by
      by_cases h1 : (dopBlock q b).1 = ((dopBlock q a).1 + 1) % (q + 1)
      · exact ⟨b, a, hbM, haM, hne_blk.symm, fun h2 => hnot_both ⟨h1, h2⟩⟩
      · exact ⟨a, b, haM, hbM, hne_blk, h1⟩
    rcases hgood_pair with ⟨x, z, hxM, hzM, hxz, hzn⟩
    rcases dop_exists_two_nextBlock hq x with ⟨y₁, y₂, hyne, hy1, hy2, hxy1, hxy2⟩
    have hno_z : ∀ y : DopVert q, (dopBlock q y).1 = ((dopBlock q x).1 + 1) % (q + 1) → ¬ G.adj z y := by
      intro y hy
      refine hno_adj_far ?_ ?_
      · intro hEq; exact hzn (by rw [← hy, hEq])
      · intro hEq
        rw [hy] at hEq
        have hxzeq : dopBlock q x = dopBlock q z := by
          apply Fin.ext
          by_cases hx : (dopBlock q x).1 + 1 < q + 1 <;> by_cases hz : (dopBlock q z).1 + 1 < q + 1
          · rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hz] at hEq; omega
          · rw [Nat.mod_eq_of_lt hx, show (dopBlock q z).1 + 1 = q + 1 by omega, Nat.mod_self] at hEq; omega
          · rw [show (dopBlock q x).1 + 1 = q + 1 by omega, Nat.mod_self, Nat.mod_eq_of_lt hz] at hEq; omega
          · omega
        exact hxz hxzeq
    have hy1M : y₁ ∈ M := hdiff_mem hxM hzM hxy1 (hno_z y₁ hy1)
    have hy2M : y₂ ∈ M := hdiff_mem hxM hzM hxy2 (hno_z y₂ hy2)
    let r : Fin (q + 1) := ⟨((dopBlock q x).1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
    exact hcascade (r := r) ⟨x, hxM, rfl⟩ ⟨y₁, hy1M, y₂, hy2M, hyne, Fin.ext hy1, Fin.ext hy2⟩
  -- Step B: Pick any two distinct `a, b ∈ M`; they must share the same block `r₀`, and `O(a) △ O(b)`
  -- immediately produces a vertex in another block (reducing to `hdiff_blk`)!
  rcases Finset.one_lt_card.mp (by have := hMod.1; omega : 1 < M.card) with ⟨a, haM, b, hbM, hab⟩
  by_cases hblk_eq : dopBlock q a = dopBlock q b
  · cases ha_eq : a with
    | inl i₁ =>
      have hb0 : dopBlock q a = ⟨0, Nat.succ_pos q⟩ := by rw [ha_eq]; rfl
      -- Both `a, b` lie in `G_0 = V_0 ∪ {b_0}`.
      have hV0_has_two_gives_false : ∀ i j : Fin (q + 1), i ≠ j →
          Sum.inl i ∈ M → Sum.inl j ∈ M → False := by
        intro i j hij hiM hjM
        have hstep : ∀ k : Fin (q + 1), Sum.inl k ∈ M →
            (∃ l : Fin (q + 1), l ≠ k ∧ Sum.inl l ∈ M) →
            Sum.inl ⟨(k.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ ∈ M := by
          intro k hkM ⟨l, hlk, hlM⟩
          refine hdiff_mem hkM hlM (by dsimp only [G, DopDigraph]) ?_
          intro hbad; dsimp only [G, DopDigraph] at hbad
          apply hlk; apply Fin.ext
          by_cases hk : k.1 + 1 < q + 1 <;> by_cases hl : l.1 + 1 < q + 1
          · rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at hbad; omega
          · rw [Nat.mod_eq_of_lt hk, show l.1 + 1 = q + 1 by omega, Nat.mod_self] at hbad; omega
          · rw [show k.1 + 1 = q + 1 by omega, Nat.mod_self, Nat.mod_eq_of_lt hl] at hbad; omega
          · omega
        have hall_V0 : ∀ t : ℕ, Sum.inl ⟨(i.1 + t) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ ∈ M := by
          intro t
          induction t with
          | zero => simpa [Nat.mod_eq_of_lt i.2] using hiM
          | succ t ih =>
            let cur : Fin (q + 1) := ⟨(i.1 + t) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
            have hex : ∃ l : Fin (q + 1), l ≠ cur ∧ Sum.inl l ∈ M := by
              by_cases hci : cur = i
              · exact ⟨j, hci ▸ hij.symm, hjM⟩
              · exact ⟨i, Ne.symm hci, hiM⟩
            simpa only [cur, Nat.mod_add_mod, show i.1 + t + 1 = i.1 + (t + 1) by omega] using
              hstep cur ih hex
        have hx0M : Sum.inl ⟨0, Nat.succ_pos q⟩ ∈ M := by
          have h := hall_V0 ((q + 1 - i.1) % (q + 1))
          have hidx : (i.1 + (q + 1 - i.1) % (q + 1)) % (q + 1) = 0 := by
            rw [Nat.add_mod_mod, show i.1 + (q + 1 - i.1) = q + 1 by omega, Nat.mod_self]
          simpa [hidx] using h
        have hx1M : Sum.inl ⟨1, by omega⟩ ∈ M := by
          have h := hall_V0 ((q + 2 - i.1) % (q + 1))
          have hidx : (i.1 + (q + 2 - i.1) % (q + 1)) % (q + 1) = 1 := by
            rw [Nat.add_mod_mod, show i.1 + (q + 2 - i.1) = 1 + (q + 1) by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          simpa [hidx] using h
        -- Now `(0, q + 1) ∈ O(x_1) \ O(x_0) ⊆ M`, giving block `1 ≠ 0`!
        let y : DopVert q := Sum.inr (⟨0, by omega⟩, ⟨q + 1, by omega⟩)
        have hyM : y ∈ M := hdiff_mem hx1M hx0M
          (by dsimp only [G, DopDigraph, y]; simp)
          (by dsimp only [G, DopDigraph, y]; simp)
        exact hdiff_blk hx0M hyM (by intro h; have := congrArg Fin.val h; simp [dopBlock, y] at this)
      cases hb_eq : b with
      | inl i₂ =>
        rw [ha_eq] at haM; rw [hb_eq] at hbM
        exact hV0_has_two_gives_false i₁ i₂ (fun h => hab (by rw [ha_eq, hb_eq, h])) haM hbM
      | inr p₂ =>
        rcases p₂ with ⟨r₂, j₂⟩
        rw [hb_eq, hb0] at hblk_eq
        have h00 : r₂.1 = 0 ∧ j₂.1 = 0 := by
          simp only [dopBlock] at hblk_eq; split_ifs at hblk_eq with h'
          · exact h'
          · have := congrArg Fin.val hblk_eq; dsimp only at this; omega
        have hb_b0 : b = dopB0 q hq := by
          rw [hb_eq]; dsimp only [dopB0]; congr 1; exact Prod.ext (Fin.ext h00.1) (Fin.ext h00.2)
        rw [ha_eq] at haM; rw [hb_b0] at hbM
        by_cases hi1_0 : i₁.1 = 0
        · -- `a = x_0`, `b = b_0`: `(0, q+1) ∈ O(b_0) \ O(x_0) ⊆ M`!
          let y : DopVert q := Sum.inr (⟨0, by omega⟩, ⟨q + 1, by omega⟩)
          have hyM : y ∈ M := hdiff_mem hbM haM
            (by dsimp only [G, DopDigraph, dopB0, y]; simp)
            (by dsimp only [G, DopDigraph, y]; simp [hi1_0])
          exact hdiff_blk haM hyM (by intro h; have := congrArg Fin.val h; simp [dopBlock, y] at this)
        · -- `a = x_{i₁}` (`i₁ ≥ 1`), `b = b_0`: `x_{(i₁ + 1) % (q + 1)} ∈ O(a) \ O(b_0) ⊆ M`!
          let nxt : Fin (q + 1) := ⟨(i₁.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
          have hnxt_ne1 : nxt.1 ≠ 1 := by
            dsimp only [nxt]
            by_cases hlt : i₁.1 + 1 < q + 1
            · rw [Nat.mod_eq_of_lt hlt]; omega
            · rw [show i₁.1 + 1 = q + 1 by omega, Nat.mod_self]; omega
          have hnxt_ne : nxt ≠ i₁ := by
            intro h; have h1 := congrArg Fin.val h; dsimp only [nxt] at h1
            by_cases hlt : i₁.1 + 1 < q + 1
            · rw [Nat.mod_eq_of_lt hlt] at h1; omega
            · rw [show i₁.1 + 1 = q + 1 by omega, Nat.mod_self] at h1; omega
          have hnxtM : Sum.inl nxt ∈ M := hdiff_mem haM hbM
            (by dsimp only [G, DopDigraph, nxt])
            (by dsimp only [G, DopDigraph, dopB0]; exact hnxt_ne1)
          exact hV0_has_two_gives_false i₁ nxt hnxt_ne.symm haM hnxtM
    | inr p₁ =>
      rcases p₁ with ⟨r₁, j₁⟩
      by_cases h00 : r₁.1 = 0 ∧ j₁.1 = 0
      · -- `a = b_0`, so `b` is in `V_0` (since `b ≠ a` and `dopBlock b = 0`):
        have ha_b0 : a = dopB0 q hq := by
          rw [ha_eq]; dsimp only [dopB0]; congr 1; exact Prod.ext (Fin.ext h00.1) (Fin.ext h00.2)
        have hb0 : dopBlock q a = ⟨0, Nat.succ_pos q⟩ := by rw [ha_b0]; simp [dopBlock, dopB0]
        cases hb_eq : b with
        | inr p₂ =>
          rcases p₂ with ⟨r₂, j₂⟩
          rw [hb_eq, hb0] at hblk_eq
          have h00_2 : r₂.1 = 0 ∧ j₂.1 = 0 := by
            simp only [dopBlock] at hblk_eq; split_ifs at hblk_eq with h'
            · exact h'
            · have := congrArg Fin.val hblk_eq; dsimp only at this; omega
          exact hab (by rw [ha_eq, hb_eq]; congr 1; exact Prod.ext (Fin.ext (h00.1.trans h00_2.1.symm)) (Fin.ext (h00.2.trans h00_2.2.symm)))
        | inl i₂ =>
          rw [ha_b0] at haM; rw [hb_eq] at hbM
          by_cases hi2_0 : i₂.1 = 0
          · let y : DopVert q := Sum.inr (⟨0, by omega⟩, ⟨q + 1, by omega⟩)
            have hyM : y ∈ M := hdiff_mem haM hbM
              (by dsimp only [G, DopDigraph, dopB0, y]; simp)
              (by dsimp only [G, DopDigraph, y]; simp [hi2_0])
            exact hdiff_blk haM hyM (by intro h; have := congrArg Fin.val h; simp [dopBlock, dopB0, y] at this)
          · let nxt : Fin (q + 1) := ⟨(i₂.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
            have hnxt_ne1 : nxt.1 ≠ 1 := by
              dsimp only [nxt]
              by_cases hlt : i₂.1 + 1 < q + 1
              · rw [Nat.mod_eq_of_lt hlt]; omega
              · rw [show i₂.1 + 1 = q + 1 by omega, Nat.mod_self]; omega
            have hnxt_ne : nxt ≠ i₂ := by
              intro h; have h1 := congrArg Fin.val h; dsimp only [nxt] at h1
              by_cases hlt : i₂.1 + 1 < q + 1
              · rw [Nat.mod_eq_of_lt hlt] at h1; omega
              · rw [show i₂.1 + 1 = q + 1 by omega, Nat.mod_self] at h1; omega
            have hnxtM : Sum.inl nxt ∈ M := hdiff_mem hbM haM
              (by dsimp only [G, DopDigraph, nxt])
              (by dsimp only [G, DopDigraph, dopB0]; exact hnxt_ne1)
            -- Now `x_{i₂}, x_{nxt} ∈ M`, walk around `V_0` to get `x_0, x_1 ∈ M` and `(0, q+1) ∈ M`:
            have hstep : ∀ k : Fin (q + 1), Sum.inl k ∈ M →
                (∃ l : Fin (q + 1), l ≠ k ∧ Sum.inl l ∈ M) →
                Sum.inl ⟨(k.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ ∈ M := by
              intro k hkM ⟨l, hlk, hlM⟩
              refine hdiff_mem hkM hlM (by dsimp only [G, DopDigraph]) ?_
              intro hbad; dsimp only [G, DopDigraph] at hbad
              apply hlk; apply Fin.ext
              by_cases hk : k.1 + 1 < q + 1 <;> by_cases hl : l.1 + 1 < q + 1
              · rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at hbad; omega
              · rw [Nat.mod_eq_of_lt hk, show l.1 + 1 = q + 1 by omega, Nat.mod_self] at hbad; omega
              · rw [show k.1 + 1 = q + 1 by omega, Nat.mod_self, Nat.mod_eq_of_lt hl] at hbad; omega
              · omega
            have hall_V0 : ∀ t : ℕ, Sum.inl ⟨(i₂.1 + t) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩ ∈ M := by
              intro t
              induction t with
              | zero => simpa [Nat.mod_eq_of_lt i₂.2] using hbM
              | succ t ih =>
                let cur : Fin (q + 1) := ⟨(i₂.1 + t) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩
                have hex : ∃ l : Fin (q + 1), l ≠ cur ∧ Sum.inl l ∈ M := by
                  by_cases hci : cur = i₂
                  · exact ⟨nxt, hci ▸ hnxt_ne, hnxtM⟩
                  · exact ⟨i₂, Ne.symm hci, hbM⟩
                simpa only [cur, Nat.mod_add_mod, show i₂.1 + t + 1 = i₂.1 + (t + 1) by omega] using
                  hstep cur ih hex
            have hx0M : Sum.inl ⟨0, Nat.succ_pos q⟩ ∈ M := by
              have h := hall_V0 ((q + 1 - i₂.1) % (q + 1))
              have hidx : (i₂.1 + (q + 1 - i₂.1) % (q + 1)) % (q + 1) = 0 := by
                rw [Nat.add_mod_mod, show i₂.1 + (q + 1 - i₂.1) = q + 1 by omega, Nat.mod_self]
              simpa [hidx] using h
            let y : DopVert q := Sum.inr (⟨0, by omega⟩, ⟨q + 1, by omega⟩)
            have hyM : y ∈ M := hdiff_mem haM hx0M
              (by dsimp only [G, DopDigraph, dopB0, y]; simp)
              (by dsimp only [G, DopDigraph, y]; simp)
            exact hdiff_blk haM hyM (by intro h; have := congrArg Fin.val h; simp [dopBlock, dopB0, y] at this)
      · -- `a = (r₁, j₁)` in block `r₁ + 1 ∈ {1..q}`:
        have hb1 : dopBlock q a = ⟨r₁.1 + 1, by omega⟩ := by rw [ha_eq]; simp only [dopBlock, h00, ↓reduceIte]
        cases hb_eq : b with
        | inl _ =>
          rw [hb_eq, hb1] at hblk_eq; simp only [dopBlock] at hblk_eq
          have := congrArg Fin.val hblk_eq; dsimp only at this; omega
        | inr p₂ =>
          rcases p₂ with ⟨r₂, j₂⟩
          rw [hb_eq, hb1] at hblk_eq
          have h00_2 : ¬ (r₂.1 = 0 ∧ j₂.1 = 0) := by
            intro h'; simp only [dopBlock, h'.1, h'.2, and_self, ↓reduceIte] at hblk_eq
            have := congrArg Fin.val hblk_eq; dsimp only at this; omega
          have hr_eq : r₁ = r₂ := by
            simp only [dopBlock, h00_2, ↓reduceIte] at hblk_eq
            exact Fin.ext (by have := congrArg Fin.val hblk_eq; dsimp only at this; omega)
          subst hr_eq
          have hj_ne : j₁ ≠ j₂ := fun h => hab (by rw [ha_eq, hb_eq, h])
          rw [ha_eq] at haM; rw [hb_eq] at hbM
          by_cases hr0 : r₁.1 = 0
          · -- Block 1 (`W_1 \ {b_0}`): `(1, j₂) ∈ O(a) \ O(b) ⊆ M`!
            have hj1_ne0 : ¬ j₁.1 = 0 := by omega
            have hj2_ne0 : ¬ j₂.1 = 0 := by omega
            let y : DopVert q := Sum.inr (⟨1, by omega⟩, j₂)
            have hyM : y ∈ M := hdiff_mem haM hbM
              (by dsimp only [G, DopDigraph, y]; simp only [hr0, hj1_ne0, ↓reduceIte]; exact Or.inr ⟨trivial, hj_ne.symm⟩)
              (by dsimp only [G, DopDigraph, y]; simp only [hr0, hj2_ne0, ↓reduceIte]; exact fun h => h.elim (fun h1 => absurd h1.1 (by decide)) (fun h2 => h2.2 rfl))
            exact hdiff_blk haM hyM (by intro h; have := congrArg Fin.val h; simp only [dopBlock, hr0, hj1_ne0, and_false, one_ne_zero, false_and, ↓reduceIte, y] at this; omega)
          · by_cases hrm : r₁.1 + 1 < q
            · -- Block `2 .. q - 1`: `(r₁ + 1, j₂) ∈ O(a) \ O(b) ⊆ M`!
              let y : DopVert q := Sum.inr (⟨r₁.1 + 1, hrm⟩, j₂)
              have hyM : y ∈ M := hdiff_mem haM hbM
                (by dsimp only [G, DopDigraph, y]; simp [hr0, hrm, hj_ne.symm])
                (by dsimp only [G, DopDigraph, y]; simp only [hr0, hrm, ↓reduceIte]; exact fun h => h.elim (fun h1 => by have := congrArg Fin.val h1.1; dsimp only at this; omega) (fun h2 => h2.2 rfl))
              exact hdiff_blk haM hyM (by intro h; have := congrArg Fin.val h; simp [dopBlock, hr0, y] at this)
            · -- Block `q`: at least one of `j₁, j₂` is `≠ 0`; wlog pick the nonzero one `j_nz`,
              -- then `x_{j_nz - 1} ∈ O(other) \ O(j_nz) ⊆ M`!
              by_cases hj2_0 : j₂.1 = 0
              · have hj1_pos : 0 < j₁.1 := by
                  by_contra h0; exact hj_ne (Fin.ext (by omega))
                have hj1_ne0 : ¬ j₁.1 = 0 := by omega
                let y : DopVert q := Sum.inl ⟨j₁.1 - 1, by omega⟩
                have hyM : y ∈ M := hdiff_mem hbM haM
                  (by dsimp only [G, DopDigraph, y]; simp [hr0, hrm, hj2_0])
                  (by dsimp only [G, DopDigraph, y]; simp only [hr0, hrm, hj1_ne0, ↓reduceIte]; exact fun h => h (by omega))
                exact hdiff_blk haM hyM (by intro h; have := congrArg Fin.val h; simp [dopBlock, hr0, y] at this)
              · let y : DopVert q := Sum.inl ⟨j₂.1 - 1, by omega⟩
                have hyM : y ∈ M := hdiff_mem haM hbM
                  (by dsimp only [G, DopDigraph, y]
                      by_cases hj1_0 : j₁.1 = 0
                      · simp [hr0, hrm, hj1_0]
                      · simp only [hr0, hrm, hj1_0, ↓reduceIte]
                        intro hEq; exact hj_ne (Fin.ext (by omega)))
                  (by dsimp only [G, DopDigraph, y]; simp [hr0, hrm, hj2_0]; omega)
                exact hdiff_blk haM hyM (by intro h; have := congrArg Fin.val h; simp [dopBlock, hr0, y] at this)
  · exact hdiff_blk haM hbM hblk_eq

/-- **Theorem 2.3 (`outPrime_secondSubdiagonal_obstruction_Dop`):**
For EVERY `q ≥ 2`, the explicit digraph `D_op(q) = DopDigraph q hq` on `q^2 + 3q + 1` vertices
certifies ALL FOUR second-subdiagonal obstructions simultaneously:
1. Unweighted `(q + 2)`-regular, strongly connected, `QFree(q)`, and **out-prime (`IsOutPrime`)**;
2. **Failure of unweighted out-prime radius-2 growth:**
   `(puncturedOutBall (DopDigraph q hq) (dopRoot q hq) 2).card = 2 * (q + 2) - 1`;
3. **Nested Type-1b and Type-2 `IsLightTrap2` traps inside an out-prime host:**
   `dopT1 q ⊂ dopT2 q hq`, with both `dopT1 q` (`|T₁| = q + 1, |B_{T₁}| = q + 2, λ = 1`) and
   `dopT2 q hq` (`|T₂| = q + 2, |B_{T₂}| = q + 1, λ = 1`) satisfying
   `IsLightTrap2 (DopDigraph q hq) (fun _ => 1) q (q + 2)`;
4. **Failure of boundary-ball disjointness already at `r = 2`:**
   `(dopT1 q ∩ seedBall (DopDigraph q hq) (outBoundary (DopDigraph q hq) (dopT1 q)) 2).Nonempty`
   via the 1-step boundary-to-trap return arc `b₀ → x₁`. -/
theorem outPrime_secondSubdiagonal_obstruction_Dop (q : ℕ) (hq : 2 ≤ q) :
    Fintype.card (DopVert q) = q ^ 2 + 3 * q + 1 ∧
    (∀ v : DopVert q, outDeg (DopDigraph q hq) v = q + 2) ∧
    (∀ u v : DopVert q, ∃ k : ℕ, ReachIn (DopDigraph q hq) k u v) ∧
    GaloisResidual.QFree (DopDigraph q hq) q ∧
    IsOutPrime (DopDigraph q hq) ∧
    (puncturedOutBall (DopDigraph q hq) (dopRoot q hq) 2).card = 2 * (q + 2) - 1 ∧
    dopT1 q ⊂ dopT2 q hq ∧
    IsLightTrap2 (DopDigraph q hq) (fun _ => (1 : ℝ)) q ((q + 2 : ℕ) : ℝ) (dopT1 q) ∧
    IsLightTrap2 (DopDigraph q hq) (fun _ => (1 : ℝ)) q ((q + 2 : ℕ) : ℝ) (dopT2 q hq) ∧
    (dopT1 q ∩ seedBall (DopDigraph q hq) (outBoundary (DopDigraph q hq) (dopT1 q)) 2).Nonempty := by
  let G := DopDigraph q hq
  let W1 : Finset (DopVert q) :=
    Finset.univ.image fun j : Fin (q + 2) => Sum.inr (⟨0, by omega⟩, j)
  have hW1_card : W1.card = q + 2 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)),
      Finset.card_univ, Fintype.card_fin]
  have hT1_card : (dopT1 q).card = q + 1 := by
    rw [dopT1, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ, Fintype.card_fin]
  have hb0_notT1 : dopB0 q hq ∉ dopT1 q := by
    intro h; rcases Finset.mem_image.mp h with ⟨_, _, heq⟩; cases heq
  have hT2_card : (dopT2 q hq).card = q + 2 := by
    rw [dopT2, Finset.card_insert_of_notMem hb0_notT1, hT1_card]
  have hdisj_T1_W1 : Disjoint (dopT1 q) W1 := Finset.disjoint_left.mpr fun v h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩; cases heq
  -- Exact radius-2 punctured out-ball of `root`: `H_2^+(root) = V_0 ∪ W_1` (`card = 2q + 3 = 2*(q+2) - 1`).
  have hH2_eq : puncturedOutBall G (dopRoot q hq) 2 = dopT1 q ∪ W1 := by
    have hQ := dopDigraph_qFree q hq
    have hqm1_ne0 : ¬ q - 1 = 0 := by omega
    have hqm1_nlt : ¬ q - 1 + 1 < q := by omega
    rw [← seedBall_outN_eq_puncturedOutBall hQ (dopRoot q hq) (by omega : 2 ≤ q)]
    ext v
    simp only [mem_seedBall_succ, Digraph.mem_outN, Finset.mem_singleton, Finset.mem_union,
      dopT1, W1, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, ⟨u, rfl, hrx⟩, m, hm, hxv⟩
      have hx_in : (∃ i, x = Sum.inl i) ∨ x = dopB0 q hq := by
        dsimp only [G, DopDigraph, dopRoot] at hrx
        simp only [hqm1_ne0, hqm1_nlt, ↓reduceIte] at hrx
        cases x with
        | inl i => exact Or.inl ⟨i, rfl⟩
        | inr p =>
          rcases p with ⟨r', j'⟩
          right; dsimp only [dopB0]; congr 1; exact Prod.ext (Fin.ext hrx.1) (Fin.ext hrx.2)
      have hm_cases : m = 0 ∨ m = 1 := by omega
      rcases hm_cases with rfl | rfl
      · change x = v at hxv; subst hxv
        rcases hx_in with ⟨i, rfl⟩ | rfl
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨⟨0, by omega⟩, rfl⟩
      · rcases hxv with ⟨y, hxy, hyv⟩
        change y = v at hyv; subst hyv
        rcases hx_in with ⟨i, rfl⟩ | rfl
        · cases y with
          | inl i' => exact Or.inl ⟨i', rfl⟩
          | inr p' =>
            rcases p' with ⟨r', j'⟩
            exact Or.inr ⟨j', by congr 1; exact Prod.ext (Fin.ext hxy.1.symm) rfl⟩
        · cases y with
          | inl i' => exact Or.inl ⟨i', rfl⟩
          | inr p' =>
            rcases p' with ⟨r', j'⟩
            dsimp only [G, DopDigraph, dopB0] at hxy
            exact Or.inr ⟨j', by congr 1; exact Prod.ext (Fin.ext hxy.1.symm) rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
      · refine ⟨Sum.inl i, ⟨dopRoot q hq, rfl, ?_⟩, 0, Nat.zero_le 1, rfl⟩
        dsimp only [G, DopDigraph, dopRoot]
        simp [hqm1_ne0, hqm1_nlt]
      · by_cases hj0 : j.1 = 0
        · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hj_eq]
          refine ⟨dopB0 q hq, ⟨dopRoot q hq, rfl, ?_⟩, 0, Nat.zero_le 1, rfl⟩
          dsimp only [G, DopDigraph, dopRoot, dopB0]
          simp [hqm1_ne0, hqm1_nlt]
        · refine ⟨dopB0 q hq, ⟨dopRoot q hq, rfl, ?_⟩, 1, le_rfl, ⟨_, ?_, rfl⟩⟩
          · dsimp only [G, DopDigraph, dopRoot, dopB0]
            simp [hqm1_ne0, hqm1_nlt]
          · dsimp only [G, DopDigraph, dopB0]; exact ⟨rfl, by omega⟩
  have hH2_card : (puncturedOutBall G (dopRoot q hq) 2).card = 2 * (q + 2) - 1 := by
    rw [hH2_eq, Finset.card_union_of_disjoint hdisj_T1_W1, hT1_card, hW1_card]; omega
  -- Exact out-boundaries `B_{T₁} = W₁` and `B_{T₂} = W₁ \ {b₀}`:
  have hB_T1 : outBoundary G (dopT1 q) = W1 := by
    ext v
    simp only [mem_outBoundary, dopT1, W1, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvNot, u, ⟨i, rfl⟩, huv⟩
      cases v with
      | inl i' => exact False.elim (hvNot ⟨i', rfl⟩)
      | inr p' =>
        rcases p' with ⟨r', j'⟩
        exact ⟨j', by congr 1; exact Prod.ext (Fin.ext huv.1.symm) rfl⟩
    · rintro ⟨j, rfl⟩
      refine ⟨fun h => (by rcases h with ⟨_, heq⟩; cases heq), ?_⟩
      by_cases hj0 : j.1 = 0
      · exact ⟨Sum.inl ⟨0, Nat.succ_pos q⟩, ⟨⟨0, Nat.succ_pos q⟩, rfl⟩,
          by dsimp only [G, DopDigraph]; exact ⟨rfl, by simp [hj0]⟩⟩
      · exact ⟨Sum.inl ⟨1, by omega⟩, ⟨⟨1, by omega⟩, rfl⟩,
          by dsimp only [G, DopDigraph]; exact ⟨rfl, by simp only [one_ne_zero, ↓reduceIte]; omega⟩⟩
  have hB_T2 : outBoundary G (dopT2 q hq) = W1.erase (dopB0 q hq) := by
    ext v
    simp only [mem_outBoundary, dopT2, dopT1, W1, Finset.mem_insert, Finset.mem_erase,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hvNot, u, (rfl | ⟨i, rfl⟩), huv⟩
      · push Not at hvNot
        cases v with
        | inl i' => exact False.elim (hvNot.2 i' rfl)
        | inr p' =>
          rcases p' with ⟨r', j'⟩
          dsimp only [G, DopDigraph, dopB0] at huv
          exact ⟨hvNot.1, j', by congr 1; exact Prod.ext (Fin.ext huv.1.symm) rfl⟩
      · push Not at hvNot
        cases v with
        | inl i' => exact False.elim (hvNot.2 i' rfl)
        | inr p' =>
          rcases p' with ⟨r', j'⟩
          exact ⟨hvNot.1, j', by congr 1; exact Prod.ext (Fin.ext huv.1.symm) rfl⟩
    · rintro ⟨hvne, j, rfl⟩
      have hj0 : j.1 ≠ 0 := fun h => hvne (by dsimp only [dopB0]; congr 1; exact Prod.ext rfl (Fin.ext h))
      refine ⟨by push Not; exact ⟨hvne, fun _ heq => by cases heq⟩,
        dopB0 q hq, Or.inl rfl, by dsimp only [G, DopDigraph, dopB0]; exact ⟨rfl, by omega⟩⟩
  have hdeg_w1 : ∀ x : DopVert q, ((q + 2 : ℕ) : ℝ) ≤ wOutDeg G (fun _ => (1 : ℝ)) x := fun x => by
    unfold wOutDeg wSet
    have heq : G.outN {x} = outN G x := by ext y; simp [Digraph.mem_outN, mem_outN]
    rw [heq, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (le_of_eq (dopDigraph_outDeg_eq q hq x).symm)
  have hT1_trap : IsLightTrap2 G (fun _ => (1 : ℝ)) q ((q + 2 : ℕ) : ℝ) (dopT1 q) := by
    refine ⟨by omega, by omega, fun x hx => ?_, fun x _ => hdeg_w1 x, ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      refine ⟨⟨Sum.inl ⟨(i.1 + q) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩,
        ⟨Sum.inl ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩⟩
      dsimp only [G, DopDigraph]
      rw [Nat.mod_add_mod, show i.1 + q + 1 = i.1 + (q + 1) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · rw [trapDeficit_eq_cycleCharge]; unfold cycleCharge wSet
      have hcard_any : ∀ S : Finset (DopVert q), (∀ v, v ∈ S ↔ v ∈ W1) → S.card = q + 2 :=
        fun S hS => by rw [Finset.ext hS]; exact hW1_card
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hT1_card]
      rw [hcard_any _ (fun v => by simpa using Finset.ext_iff.mp hB_T1 v)]
      push_cast; linarith
  have hT2_trap : IsLightTrap2 G (fun _ => (1 : ℝ)) q ((q + 2 : ℕ) : ℝ) (dopT2 q hq) := by
    refine ⟨by omega, by omega, fun x hx => ?_, fun x _ => hdeg_w1 x, ?_⟩
    · rcases Finset.mem_insert.mp hx with rfl | hx1
      · refine ⟨⟨Sum.inl ⟨0, Nat.succ_pos q⟩,
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
            by dsimp only [G, DopDigraph, dopB0]; simp⟩,
          ⟨Sum.inl ⟨1, by omega⟩,
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
            by dsimp only [G, DopDigraph, dopB0]; simp⟩⟩
      · rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
        refine ⟨⟨Sum.inl ⟨(i.1 + q) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩,
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩,
          ⟨Sum.inl ⟨(i.1 + 1) % (q + 1), Nat.mod_lt _ (Nat.succ_pos q)⟩,
            Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _)), rfl⟩⟩
        dsimp only [G, DopDigraph]
        rw [Nat.mod_add_mod, show i.1 + q + 1 = i.1 + (q + 1) by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
    · rw [trapDeficit_eq_cycleCharge]; unfold cycleCharge wSet
      have hb0_W1 : dopB0 q hq ∈ W1 := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      have hcard_any : ∀ S : Finset (DopVert q),
          (∀ v, v ∈ S ↔ v ∈ W1.erase (dopB0 q hq)) → S.card = q + 1 := fun S hS => by
        rw [Finset.ext hS, Finset.card_erase_of_mem hb0_W1, hW1_card]; omega
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hT2_card]
      rw [hcard_any _ (fun v => by simpa using Finset.ext_iff.mp hB_T2 v)]
      push_cast; linarith
  have hT1_ssub_T2 : dopT1 q ⊂ dopT2 q hq := by
    rw [dopT2]; exact Finset.ssubset_insert hb0_notT1
  have hret_ne : (dopT1 q ∩ seedBall G (outBoundary G (dopT1 q)) 2).Nonempty := by
    refine ⟨Sum.inl ⟨1, by omega⟩, Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩⟩
    rw [mem_seedBall_succ, hB_T1]
    refine ⟨dopB0 q hq, Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩,
      1, le_rfl, ⟨Sum.inl ⟨1, by omega⟩, by dsimp only [G, DopDigraph, dopB0]; simp, rfl⟩⟩
  exact ⟨dopVert_card q, dopDigraph_outDeg_eq q hq, dopDigraph_stronglyConnected q hq,
    dopDigraph_qFree q hq, dopDigraph_isOutPrime q hq, hH2_card,
    hT1_ssub_T2, hT1_trap, hT2_trap, hret_ne⟩

end OutPrimeObstructionDop

end DATG.Targets.CH.SecondSubdiagonalOutModules

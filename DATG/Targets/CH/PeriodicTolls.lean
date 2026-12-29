/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.HeightSwitching
import DATG.Core.Coverage
import Mathlib.Tactic

/-!
# DATG.Targets.CH.PeriodicTolls — Simultaneous Arc-Change Transition Tolls for `CH(q)`

Public Caccetta–Häggkvist (`CH(q)`) target exports of Sovereign Core Engine #37
(`DATG.Core.HeightSwitching` §9.2):

1. **`ch_transition_toll_potential_iff`:**
   On any finite transition state graph `(V, E, src, dst)` with transition lengths `ℓ : E → ℤ` and
   tolls `b : E → ℤ`, an integral shifting potential `h : V → ℤ` satisfying
   `b e ≤ ℓ e + h (src e) - h (dst e)` exists if and only if every closed transition word has total
   length at least its total toll.
2. **`ch_no_short_return_of_uniform_toll`:**
   Whenever every closed transition word passes the uniform toll `q / s + 1` (`s ≥ 1`), both a
   shifting potential exists AND no closed transition walk with `≥ s` transitions has total length
   at most `q`.
3. **`ch_no_short_changed_return_of_uniform_toll`:**
   Direct simultaneous arc-change exclusion: if a closed return of total length `L` decomposes into
   `k ≥ s` changed-transition segments summing to at most `L`, and every closed transition word
   passes the uniform toll `q / s + 1`, then `q < L`.
4. **`ch_digraph_no_short_changed_cycle_of_uniform_toll`:**
   Digraph-level `Coverage.Digraph` / `DirectedConnectivity.IsDirCycle` corollary ruling out every
   directed cycle of length `≤ q` that decomposes into at least `s` changed transitions.
-/

namespace DATG.Targets.CH.PeriodicTolls

open DATG.Core.HeightSwitching
open DATG.Core.DirectedConnectivity

/-- **CH Transition-Toll Potential Characterization (`ch_transition_toll_potential_iff`):**
An integral potential `h : V → ℤ` shifting every transition length to
`ℓ e + h (src e) - h (dst e) ≥ b e` exists if and only if every closed transition walk has total
length at least its total toll. -/
theorem ch_transition_toll_potential_iff {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (ℓ b : E → ℤ) :
    (∃ h : V → ℤ, ∀ e : E, b e ≤ ℓ e + h (src e) - h (dst e)) ↔
    (∀ (u : V) (w : List E), IsConstrWalk src dst u u w → (w.map b).sum ≤ (w.map ℓ).sum) :=
  exists_toll_potential_of_closed_word_bound src dst ℓ b

/-- **CH Uniform-Toll Potential & Return-Length Exclusion (`ch_no_short_return_of_uniform_toll`):**
Under uniform toll `q / s + 1` (`s ≥ 1`), both a shifting potential exists AND every closed
transition walk using `≥ s` transitions has length strictly exceeding `q`. -/
theorem ch_no_short_return_of_uniform_toll {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (ℓ : E → ℤ) {q s : ℕ} (hs : 1 ≤ s)
    (htoll : ∀ (u : V) (w : List E), IsConstrWalk src dst u u w →
      (w.length : ℤ) * ((q / s + 1 : ℕ) : ℤ) ≤ (w.map ℓ).sum) :
    (∃ h : V → ℤ, ∀ e : E, ((q / s + 1 : ℕ) : ℤ) ≤ ℓ e + h (src e) - h (dst e)) ∧
    (∀ (u : V) (w : List E), IsConstrWalk src dst u u w → s ≤ w.length →
      (q : ℤ) < (w.map ℓ).sum) :=
  no_short_return_of_uniform_toll src dst ℓ hs htoll

/-- **CH Simultaneous Arc-Change Short-Return Exclusion (`ch_no_short_changed_return_of_uniform_toll`):**
If every closed transition word passes the uniform toll `q / s + 1` (`s ≥ 1`), then any closed
return of length `L` decomposing into `k ≥ s` transition segments summing to at most `L` obeys
`q < L`. -/
theorem ch_no_short_changed_return_of_uniform_toll {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (src dst : E → V) (ℓ : E → ℤ) {q s : ℕ} (hs : 1 ≤ s)
    (htoll : ∀ (u : V) (w : List E), IsConstrWalk src dst u u w →
      (w.length : ℤ) * ((q / s + 1 : ℕ) : ℤ) ≤ (w.map ℓ).sum)
    {u : V} {w : List E} {L : ℤ}
    (hw : IsConstrWalk src dst u u w) (hslen : s ≤ w.length) (hL : (w.map ℓ).sum ≤ L) :
    (q : ℤ) < L :=
  no_short_changed_return_of_uniform_toll src dst ℓ hs htoll hw hslen hL

/-- **CH Digraph Cycle Exclusion under Uniform Transition Toll
(`ch_digraph_no_short_changed_cycle_of_uniform_toll`):**
Given a finite digraph `G : DATG.Core.Coverage.Digraph W` and a finite transition-toll model
`(V, E, src, dst, ℓ)` passing the uniform toll `q / s + 1` (`s ≥ 1`), any directed cycle `cyc` of
`G` that lifts to a closed transition walk of at least `s` steps with total transition length at
most `cyc.length` strictly exceeds `q` in length (`q < cyc.length`). -/
theorem ch_digraph_no_short_changed_cycle_of_uniform_toll
    {W V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    (G : DATG.Core.Coverage.Digraph W)
    (src dst : E → V) (ℓ : E → ℤ) {q s : ℕ} (hs : 1 ≤ s)
    (htoll : ∀ (u : V) (w : List E), IsConstrWalk src dst u u w →
      (w.length : ℤ) * ((q / s + 1 : ℕ) : ℤ) ≤ (w.map ℓ).sum)
    {cyc : List W} (_hcyc : IsDirCycle G cyc)
    (hlift : ∃ (u : V) (w : List E),
      IsConstrWalk src dst u u w ∧ s ≤ w.length ∧ (w.map ℓ).sum ≤ (cyc.length : ℤ)) :
    q < cyc.length := by
  obtain ⟨u, w, hw, hslen, hle⟩ := hlift
  have hlt : (q : ℤ) < (cyc.length : ℤ) :=
    no_short_changed_return_of_uniform_toll src dst ℓ hs htoll hw hslen hle
  exact_mod_cast hlt

end DATG.Targets.CH.PeriodicTolls

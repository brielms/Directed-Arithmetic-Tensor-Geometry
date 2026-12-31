/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.LucchesiYounger
import DATG.Core.HoleRotation

/-!
# DATG.Core.BoundedDegreeFasd — Feedback Arc Set Decompositions for Degree-4 Oriented Graphs

Formalizes the core framework and Theorem 1 of **Gregory Gutin, Mads Anker Nielsen, Anders Yeo &
Yacong Zhou (`arXiv:2501.06935v3`, Dec 2025)**:

- `HasFASDecomposition D k` (partition of the arc set into `k` feedback arc sets) and exact
  equivalence with good `k`-arc-colorings (`hasFASDecomposition_iff_exists_goodColoring`).
- List-based vertex orderings (`IsOrderOn`, `Before`, `IsGoodTripleOn`, `IsVTripleOn`),
  GNYZ Observation 2 (`gnyz_obs2`), Lemma 1 (`gnyz_lemma1_unbalanced`), Lemma 3
  (`gnyz_lemma3_antidir_path`), and the connected 2-regular triangle-free core
  (`gnyz_thm1_connected_2reg_tf`).
- **`fasd_maxDeg4_girth3`** (GNYZ Theorem 1): every finite oriented graph (directed girth `≥ 3`)
  of underlying maximum total degree `≤ 4` decomposes into `3` pairwise arc-disjoint feedback arc
  sets (`fasd(4, 3) = 3`, weighted corollary `fas_w ≤ w(A)/3`).
- Shared special-5-coloring and `X11`-path helpers used by `DATG.Core.PlanarCutFasd` for
  `fasd_subcubic_girth_3_4_5` (`fasd(3, g) = g`, `g ∈ {3, 4, 5}`).

### References
- G. Gutin, M. A. Nielsen, A. Yeo, and Y. Zhou, *Feedback Arc Sets and Feedback Arc Set
  Decompositions in Weighted and Unweighted Oriented Graphs*, `arXiv:2501.06935v3` (Dec 2025).
-/

namespace DATG.Core.BoundedDegreeFasd

open scoped BigOperators Classical
open DATG.Core.CutFlow DATG.Core.LucchesiYounger DATG.Core.HoleRotation

/-- Cyclic successor index modulo `m`. -/
def cycNext {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ hm⟩

section BoundedDegreeFASD

variable {V : Type*}

/-- Finite set of all arcs `(u, v)` of a digraph `D`. -/
noncomputable def digraphArcs [Fintype V] (D : Digraph V) : Finset (V × V) :=
  Finset.univ.filter fun p => D.adj p.1 p.2

/-- Finite set of arcs of `D` induced on a vertex subset `S`. -/
noncomputable def digraphArcsOn [DecidableEq V] (D : Digraph V) (S : Finset V) : Finset (V × V) :=
  (S ×ˢ S).filter fun p => D.adj p.1 p.2

/-- Out-degree of `v` in `D` restricted to `S`. -/
noncomputable def outDegS [DecidableEq V] (D : Digraph V) (S : Finset V) (v : V) : ℕ :=
  (S.filter fun u => D.adj v u).card

/-- In-degree of `v` in `D` restricted to `S`. -/
noncomputable def inDegS [DecidableEq V] (D : Digraph V) (S : Finset V) (v : V) : ℕ :=
  (S.filter fun u => D.adj u v).card

/-- Total degree `d⁺(v) + d⁻(v)` of `v` in `D` restricted to `S`. -/
noncomputable def totalDegS [DecidableEq V] (D : Digraph V) (S : Finset V) (v : V) : ℕ :=
  outDegS D S v + inDegS D S v

/-- Total degree `d⁺(v) + d⁻(v)` of `v` in `D`. -/
noncomputable def totalDeg [Fintype V] [DecidableEq V] (D : Digraph V) (v : V) : ℕ :=
  totalDegS D Finset.univ v

/-- Underlying maximum total degree is at most `Δ`. -/
def maxTotalDegLe [Fintype V] [DecidableEq V] (D : Digraph V) (Δ : ℕ) : Prop :=
  ∀ v : V, totalDeg D v ≤ Δ

/-- Incoming arcs of `x` in `D[S]`. -/
noncomputable def inArcsOf [DecidableEq V] (D : Digraph V) (S : Finset V) (x : V) :
    Finset (V × V) :=
  (digraphArcsOn D S).filter fun e => e.2 = x

/-- Outgoing arcs of `x` in `D[S]`. -/
noncomputable def outArcsOf [DecidableEq V] (D : Digraph V) (S : Finset V) (x : V) :
    Finset (V × V) :=
  (digraphArcsOn D S).filter fun e => e.1 = x

/-- Simple directed cycle in `D` listed in cyclic order. -/
def IsDirCycle (D : Digraph V) (l : List V) : Prop :=
  ∃ h2 : 2 ≤ l.length,
    l.Nodup ∧
    ∀ i : Fin l.length, D.adj (l.get i) (l.get (cycNext (by omega) i))

/-- The arcs traversed by a cyclic list `l`. -/
noncomputable def cycleArcs (l : List V) : Finset (V × V) :=
  if h0 : 0 < l.length then
    (Finset.univ : Finset (Fin l.length)).image fun i =>
      (l.get i, l.get (cycNext h0 i))
  else ∅

/-- Directed girth is at least `g`: every directed cycle has length `≥ g`. -/
def DirGirthAtLeast (D : Digraph V) (g : ℕ) : Prop :=
  ∀ l : List V, IsDirCycle D l → g ≤ l.length

/-- Every oriented (digon-free, loopless) digraph has directed girth `≥ 3`. -/
lemma dirGirthAtLeast_three_of_isOriented {D : Digraph V} (hO : D.IsOriented) :
    DirGirthAtLeast D 3 := by
  intro l ⟨h2, _, hcyc⟩
  by_contra hlt
  have hl2 : l.length = 2 := by omega
  have h0 : D.adj (l.get ⟨0, by omega⟩) (l.get ⟨1, by omega⟩) := by
    have := hcyc ⟨0, by omega⟩
    have hn : cycNext (by omega : 0 < l.length) ⟨0, by omega⟩ = ⟨1, by omega⟩ :=
      Fin.ext (by simp [cycNext, hl2])
    rwa [hn] at this
  have h1 : D.adj (l.get ⟨1, by omega⟩) (l.get ⟨0, by omega⟩) := by
    have := hcyc ⟨1, by omega⟩
    have hn : cycNext (by omega : 0 < l.length) ⟨1, by omega⟩ = ⟨0, by omega⟩ :=
      Fin.ext (by simp [cycNext, hl2])
    rwa [hn] at this
  exact hO _ _ h0 h1

/-- Feedback arc set on `D[S]`: deleting `F` leaves `D[S]` acyclic. -/
def IsFASOn (D : Digraph V) (S : Finset V) (F : Finset (V × V)) : Prop :=
  ∀ v ∈ S, ¬ Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y ∧ (x, y) ∉ F) v v

/-- Feedback arc set on `D`. -/
def IsFAS [Fintype V] (D : Digraph V) (F : Finset (V × V)) : Prop :=
  IsFASOn D Finset.univ F

/-- Partition of `A(D)` into `k` pairwise arc-disjoint feedback arc sets. -/
def HasFASDecomposition [Fintype V] (D : Digraph V) (k : ℕ) : Prop :=
  ∃ F : Fin k → Finset (V × V),
    (∀ i, F i ⊆ digraphArcs D) ∧
    (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧
    (Finset.univ.biUnion F = digraphArcs D) ∧
    (∀ i, IsFAS D (F i))

/-- A `g`-arc-coloring of `D[S]` is good if every color class is a feedback arc set of `D[S]`. -/
def IsGoodColoringOn [DecidableEq V] (D : Digraph V) (S : Finset V) (g : ℕ)
    (c : V × V → Fin g) : Prop :=
  ∀ i : Fin g, IsFASOn D S ((digraphArcsOn D S).filter fun e => c e = i)

/-- A `g`-arc-coloring of `D` is good if every color class is a feedback arc set of `D`. -/
def IsGoodColoring [Fintype V] [DecidableEq V] (D : Digraph V) (g : ℕ)
    (c : V × V → Fin g) : Prop :=
  IsGoodColoringOn D Finset.univ g c

lemma digraphArcsOn_univ [Fintype V] [DecidableEq V] (D : Digraph V) :
    digraphArcsOn D Finset.univ = digraphArcs D := by
  ext ⟨u, v⟩; simp [digraphArcsOn, digraphArcs]

/-- Exact equivalence between `HasFASDecomposition D k` and existence of a good `k`-arc-coloring
for `k > 0`. -/
theorem hasFASDecomposition_iff_exists_goodColoring [Fintype V] [DecidableEq V]
    (D : Digraph V) {k : ℕ} (hk : 0 < k) :
    HasFASDecomposition D k ↔ ∃ c : V × V → Fin k, IsGoodColoring D k c := by
  constructor
  · rintro ⟨F, hsub, hdisj, hunion, hfas⟩
    have hcov : ∀ e ∈ digraphArcs D, ∃ i : Fin k, e ∈ F i := fun e he => by
      rw [← hunion] at he
      obtain ⟨i, hi⟩ := by simpa only [Finset.mem_biUnion, Finset.mem_univ, true_and] using he
      exact ⟨i, hi⟩
    let c : V × V → Fin k := fun e =>
      if he : e ∈ digraphArcs D then Classical.choose (hcov e he) else ⟨0, hk⟩
    refine ⟨c, fun i => ?_⟩
    have heq : (digraphArcsOn D Finset.univ).filter (fun e => c e = i) = F i := by
      rw [digraphArcsOn_univ]
      ext e
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨he, hce⟩
        simp only [c, dite_eq_left he] at hce
        rw [← hce]; exact Classical.choose_spec (hcov e he)
      · intro heF
        have he : e ∈ digraphArcs D := hsub i heF
        refine ⟨he, ?_⟩
        simp only [c, dite_eq_left he]
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj _ i hne) (Classical.choose_spec (hcov e he)) heF
    rw [heq]; exact hfas i
  · rintro ⟨c, hc⟩
    refine ⟨fun i => (digraphArcs D).filter fun e => c e = i,
      fun i => Finset.filter_subset _ _,
      fun i j hne => Finset.disjoint_left.mpr fun e h1 h2 =>
        hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2),
      by ext e; simp,
      fun i => by rw [← digraphArcsOn_univ]; exact hc i⟩

/-- Weighted pigeonhole consequence: a `k`-FAS decomposition (`k > 0`) yields a feedback arc set of
weight at most `w(A) / k`. -/
theorem exists_fas_weight_le_div_of_fasd [Fintype V] [DecidableEq V]
    {D : Digraph V} {k : ℕ} (hk : 0 < k) (h : HasFASDecomposition D k)
    (w : V × V → ℕ) :
    ∃ F : Finset (V × V), F ⊆ digraphArcs D ∧ IsFAS D F ∧
      k * (∑ e ∈ F, w e) ≤ ∑ e ∈ digraphArcs D, w e := by
  rcases h with ⟨Fs, hsub, hdisj, hunion, hfas⟩
  have hsum : ∑ i : Fin k, ∑ e ∈ Fs i, w e = ∑ e ∈ digraphArcs D, w e := by
    rw [← hunion]
    convert (Finset.sum_biUnion (fun i _ j _ hne => hdisj i j hne)).symm
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0_min⟩ := Finset.exists_min_image Finset.univ (fun i => ∑ e ∈ Fs i, w e) hne
  refine ⟨Fs i0, hsub i0, hfas i0, ?_⟩
  calc k * ∑ e ∈ Fs i0, w e
      = ∑ _i : Fin k, ∑ e ∈ Fs i0, w e := by simp
    _ ≤ ∑ i : Fin k, ∑ e ∈ Fs i, w e := Finset.sum_le_sum fun i _ => hi0_min i (Finset.mem_univ i)
    _ = ∑ e ∈ digraphArcs D, w e := hsum

/-- Upper bound `fasd(D) ≤ g`: if `D` contains a directed cycle of length `< k`, then `D` cannot
decompose into `k` feedback arc sets. -/
theorem not_hasFASDecomposition_of_short_cycle [Fintype V] [DecidableEq V]
    {D : Digraph V} {l : List V} (hc : IsDirCycle D l) {k : ℕ} (hlt : l.length < k) :
    ¬ HasFASDecomposition D k := by
  rintro ⟨F, _, hdisj, _, hfas⟩
  rcases hc with ⟨h2, _, hadj⟩
  let arcs : Finset (V × V) := cycleArcs l
  have hhit : ∀ i : Fin k, (F i ∩ arcs).Nonempty := by
    intro i
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hpath : ∀ a b : ℕ, (hab : a < b) → (hb : b ≤ l.length) →
        Relation.TransGen (fun x y => x ∈ Finset.univ ∧ y ∈ Finset.univ ∧ D.adj x y ∧ (x, y) ∉ F i)
          (l.get ⟨a, by omega⟩) (l.get ⟨b % l.length, Nat.mod_lt b (by omega)⟩) := by
      intro a b hab hb
      induction b with
      | zero => omega
      | succ b ihb =>
        have hstep : D.adj (l.get ⟨b, by omega⟩) (l.get ⟨(b + 1) % l.length, Nat.mod_lt _ (by omega)⟩) :=
          hadj ⟨b, by omega⟩
        have hnotF : (l.get ⟨b, by omega⟩, l.get ⟨(b + 1) % l.length, Nat.mod_lt _ (by omega)⟩) ∉ F i := by
          intro hm
          have ha : (l.get ⟨b, by omega⟩, l.get ⟨(b + 1) % l.length, Nat.mod_lt _ (by omega)⟩) ∈ arcs := by
            simp only [arcs, cycleArcs, dite_eq_left (by omega : 0 < l.length), Finset.mem_image,
              Finset.mem_univ, true_and]
            exact ⟨⟨b, by omega⟩, rfl⟩
          have : _ ∈ F i ∩ arcs := Finset.mem_inter.mpr ⟨hm, ha⟩
          rw [hemp] at this
          exact Finset.notMem_empty _ this
        have hrel : (fun x y => x ∈ Finset.univ ∧ y ∈ Finset.univ ∧ D.adj x y ∧ (x, y) ∉ F i)
            (l.get ⟨b, by omega⟩) (l.get ⟨(b + 1) % l.length, Nat.mod_lt _ (by omega)⟩) :=
          ⟨Finset.mem_univ _, Finset.mem_univ _, hstep, hnotF⟩
        by_cases heq : a = b
        · subst heq; exact .single hrel
        · have hprev := ihb (by omega) (by omega)
          have hb_fin : (⟨b % l.length, Nat.mod_lt b (by omega)⟩ : Fin l.length) = ⟨b, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hb_fin] at hprev
          exact .tail hprev hrel
    have hcyc := hpath 0 l.length (by omega) le_rfl
    have h0_fin : (⟨l.length % l.length, Nat.mod_lt l.length (by omega)⟩ : Fin l.length) = ⟨0, by omega⟩ :=
      Fin.ext (Nat.mod_self l.length)
    rw [h0_fin] at hcyc
    exact hfas i _ (Finset.mem_univ _) hcyc
  have hcard_le : k ≤ arcs.card := by
    have hsub : (Finset.univ.biUnion fun i : Fin k => F i ∩ arcs) ⊆ arcs :=
      Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right
    calc k = ∑ _i : Fin k, 1 := by simp
      _ ≤ ∑ i : Fin k, (F i ∩ arcs).card := Finset.sum_le_sum fun i _ => Finset.card_pos.mpr (hhit i)
      _ = (Finset.univ.biUnion fun i : Fin k => F i ∩ arcs).card :=
          (Finset.card_biUnion fun i _ j _ hne =>
            (hdisj i j hne).mono Finset.inter_subset_left Finset.inter_subset_left).symm
      _ ≤ arcs.card := Finset.card_le_card hsub
  have harcs_le : arcs.card ≤ l.length := by
    simp only [arcs, cycleArcs, dite_eq_left (by omega : 0 < l.length)]
    exact (by convert Finset.card_image_le : _ ≤ (Finset.univ : Finset (Fin l.length)).card).trans (by simp)
  omega

/-- Extract a simple directed cycle from a closed `TransGen` walk in `D[S]`. -/
lemma exists_dirCycle_of_transGen [DecidableEq V] {D : Digraph V} {S : Finset V}
    {P : V → V → Prop} (hP : ∀ x y, P x y → x ∈ S ∧ y ∈ S ∧ D.adj x y)
    {v₀ : V} (ht : Relation.TransGen P v₀ v₀) :
    ∃ (l : List V) (h2 : 2 ≤ l.length),
      IsDirCycle D l ∧ (∀ x ∈ l, x ∈ S) ∧
      (∀ i : Fin l.length, P (l.get i) (l.get (cycNext (by omega) i))) := by
  have hex_list : ∃ n : ℕ, ∃ (l : List V) (hl1 : 1 ≤ l.length),
      (∀ i : Fin l.length, P (l.get i) (l.get (cycNext (by omega) i))) ∧ l.length = n := by
    have hchain : ∀ {a b : V}, Relation.TransGen P a b →
        ∃ (p : List V) (hp1 : 1 ≤ p.length), p.head? = some a ∧
          (∀ i : ℕ, (hi : i + 1 < p.length) → P (p[i]'(by omega)) (p[i + 1]'hi)) ∧
          P (p[p.length - 1]'(by omega)) b := by
      intro a b hab
      induction hab with
      | single h =>
        exact ⟨[a], by simp, by simp, fun i hi => by simp at hi, by simpa using h⟩
      | @tail b c _ hbc ih =>
        obtain ⟨p, hp1, hph, hpadj, hplast⟩ := ih
        refine ⟨p ++ [b], by simp, ?_, ?_, ?_⟩
        · rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by omega))]; exact hph
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hi1 : i + 1 < p.length
          · simp only [List.getElem_append_left (by omega : i < p.length),
              List.getElem_append_left hi1]
            exact hpadj i hi1
          · have heq : i = p.length - 1 := by omega
            have h1 : (p ++ [b])[i]'(by simp; omega) = p[p.length - 1]'(by omega) := by
              rw [List.getElem_append_left (by omega)]; congr 1
            have h2 : (p ++ [b])[i + 1]'(by simp; omega) = b := by
              rw [List.getElem_append_right (by omega)]
              simp [show i + 1 - p.length = 0 by omega]
            rw [h1, h2]; exact hplast
        · have : (p ++ [b])[(p ++ [b]).length - 1]'(by simp) = b := by
            rw [List.getElem_append_right (by simp)]; simp
          rw [this]; exact hbc
    obtain ⟨p, hp1, hph, hpadj, hplast⟩ := hchain ht
    refine ⟨p.length, p, hp1, fun i => ?_, rfl⟩
    simp only [List.get_eq_getElem, cycNext]
    by_cases hL : i.val + 1 < p.length
    · rw [show p[(i.val + 1) % p.length]'(Nat.mod_lt _ (by omega)) = p[i.val + 1]'hL by
        congr 1; exact Nat.mod_eq_of_lt hL]
      exact hpadj i.val hL
    · have hiL : i.val = p.length - 1 := by omega
      have h0 : p[(i.val + 1) % p.length]'(Nat.mod_lt _ (by omega)) = v₀ := by
        have hmod0 : (i.val + 1) % p.length = 0 := by rw [show i.val + 1 = p.length by omega, Nat.mod_self]
        rw [show p[(i.val + 1) % p.length]'(Nat.mod_lt _ (by omega)) = p[0]'(by omega) by congr 1]
        have := List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega : 0 < p.length))
        rw [hph] at this
        simpa [List.head_eq_getElem] using (Option.some.inj this).symm
      rw [h0]
      convert hplast using 2
  obtain ⟨l, hl1, hlP, hlen⟩ := Nat.find_spec hex_list
  have hmin : ∀ l' : List V, (h1 : 1 ≤ l'.length) →
      (∀ i : Fin l'.length, P (l'.get i) (l'.get (cycNext (by omega) i))) →
      l.length ≤ l'.length := fun l' h1 h2 => by rw [hlen]; exact Nat.find_min' hex_list ⟨l', h1, h2, rfl⟩
  have h2 : 2 ≤ l.length := by
    by_contra hlt
    have hl_eq1 : l.length = 1 := by omega
    have := hlP ⟨0, by omega⟩
    have hn : cycNext (by omega : 0 < l.length) ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
      Fin.ext (by simp [cycNext, hl_eq1])
    rw [hn] at this
    exact D.loopless _ (hP _ _ this).2.2
  have hnd : l.Nodup := by
    rw [List.nodup_iff_injective_get]
    intro i j heq
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · exact this heq.symm (Ne.symm hne) (by
        have : i.val ≠ j.val := fun h => hne (Fin.ext h); omega)
    let q : List V := (l.drop i.val).take (j.val - i.val)
    have hqlen : q.length = j.val - i.val := by
      simp [q, List.length_take, List.length_drop]
    have hq1 : 1 ≤ q.length := by omega
    have hqlt : q.length < l.length := by omega
    have hqP : ∀ k : Fin q.length, P (q.get k) (q.get (cycNext (by omega) k)) := by
      intro k
      have hk_get : ∀ t : Fin q.length, q.get t = l.get ⟨i.val + t.val, by omega⟩ := fun t => by
        simp [q, List.get_eq_getElem, List.getElem_take, List.getElem_drop]
      rw [hk_get k, hk_get (cycNext (by omega) k)]
      by_cases hlast : k.val + 1 = q.length
      · have hnxt0 : (cycNext (by omega : 0 < q.length) k).val = 0 := by
          dsimp [cycNext]; rw [hlast, Nat.mod_self]
        rw [show (⟨i.val + (cycNext (by omega) k).val, by omega⟩ : Fin l.length) = i from
          Fin.ext (by dsimp only; omega), heq]
        have hsucc : cycNext (by omega : 0 < l.length) ⟨i.val + k.val, by omega⟩ = j := by
          apply Fin.ext; dsimp [cycNext]
          rw [show i.val + k.val + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
        simpa [hsucc] using hlP ⟨i.val + k.val, by omega⟩
      · have hnxt : (cycNext (by omega : 0 < q.length) k).val = k.val + 1 := by
          dsimp [cycNext]; exact Nat.mod_eq_of_lt (by omega)
        have hsucc : cycNext (by omega : 0 < l.length) ⟨i.val + k.val, by omega⟩ =
            ⟨i.val + (cycNext (by omega) k).val, by omega⟩ := by
          apply Fin.ext
          change (i.val + k.val + 1) % l.length = i.val + (cycNext (by omega) k).val
          rw [hnxt, show i.val + k.val + 1 = i.val + (k.val + 1) by omega, Nat.mod_eq_of_lt (by omega)]
        simpa [hsucc] using hlP ⟨i.val + k.val, by omega⟩
    exact absurd (hmin q hq1 hqP) (not_le.mpr hqlt)
  refine ⟨l, h2, ⟨h2, hnd, fun i => (hP _ _ (hlP i)).2.2⟩, fun x hx => ?_, hlP⟩
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  exact (hP _ _ (hlP ⟨i, hi⟩)).1

/-- Cycle characterization of `IsGoodColoringOn`: a `g`-arc-coloring of `D[S]` is good iff every
directed cycle in `D[S]` contains all `g` colors. -/
lemma isGoodColoringOn_iff_cycles [DecidableEq V] (D : Digraph V) (S : Finset V) (g : ℕ)
    (c : V × V → Fin g) :
    IsGoodColoringOn D S g c ↔
      ∀ (l : List V) (h2 : 2 ≤ l.length), IsDirCycle D l → (∀ x ∈ l, x ∈ S) →
        ∀ i : Fin g, ∃ k : Fin l.length,
          c (l.get k, l.get (cycNext (by omega) k)) = i := by
  constructor
  · intro hg l h2 ⟨_, _, hadj⟩ hsub i
    by_contra hno
    push Not at hno
    have hpath : ∀ a b : ℕ, (hab : a < b) → (hb : b ≤ l.length) →
        Relation.TransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y ∧
          (x, y) ∉ (digraphArcsOn D S).filter fun e => c e = i)
          (l.get ⟨a, by omega⟩) (l.get ⟨b % l.length, Nat.mod_lt b (by omega)⟩) := by
      intro a b hab hb
      induction b with
      | zero => omega
      | succ b ihb =>
        have hstep := hadj ⟨b, by omega⟩
        have hnot : (l.get ⟨b, by omega⟩, l.get ⟨(b + 1) % l.length, Nat.mod_lt _ (by omega)⟩) ∉
            (digraphArcsOn D S).filter fun e => c e = i := fun hm =>
          hno ⟨b, by omega⟩ (Finset.mem_filter.mp hm).2
        have hrel : (fun x y => x ∈ S ∧ y ∈ S ∧ D.adj x y ∧
            (x, y) ∉ (digraphArcsOn D S).filter fun e => c e = i)
            (l.get ⟨b, by omega⟩) (l.get ⟨(b + 1) % l.length, Nat.mod_lt _ (by omega)⟩) :=
          ⟨hsub _ (List.get_mem _ _), hsub _ (List.get_mem _ _), hstep, hnot⟩
        by_cases heq : a = b
        · subst heq; exact .single hrel
        · have hprev := ihb (by omega) (by omega)
          have hb_fin : (⟨b % l.length, Nat.mod_lt b (by omega)⟩ : Fin l.length) = ⟨b, by omega⟩ :=
            Fin.ext (Nat.mod_eq_of_lt (by omega))
          rw [hb_fin] at hprev
          exact .tail hprev hrel
    have hc := hpath 0 l.length (by omega) le_rfl
    have h0_fin : (⟨l.length % l.length, Nat.mod_lt l.length (by omega)⟩ : Fin l.length) = ⟨0, by omega⟩ :=
      Fin.ext (Nat.mod_self l.length)
    rw [h0_fin] at hc
    exact hg i (l.get ⟨0, by omega⟩) (hsub _ (List.get_mem _ _)) hc
  · intro hall i v _ ht
    obtain ⟨l, h2, hlC, hlS, hlP⟩ := exists_dirCycle_of_transGen
      (fun _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩) ht
    obtain ⟨k, hk⟩ := hall l h2 hlC hlS i
    exact (hlP k).2.2.2 (Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hlS _ (List.get_mem _ _), hlS _ (List.get_mem _ _)⟩,
        (hlP k).2.2.1⟩, hk⟩)

/-- Helper: predecessor index on a cyclic list of length `m`. -/
def cycPrev {m : ℕ} (hm : 0 < m) (i : Fin m) : Fin m :=
  ⟨(i.val + m - 1) % m, Nat.mod_lt _ hm⟩

lemma cycNext_cycPrev {m : ℕ} (hm : 0 < m) (i : Fin m) :
    cycNext hm (cycPrev hm i) = i := by
  apply Fin.ext
  change (((i.val + m - 1) % m) + 1) % m = i.val
  by_cases h0 : i.val = 0
  · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m), Nat.sub_add_cancel hm, Nat.mod_self]
  · rw [show i.val + m - 1 = (i.val - 1) + m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : i.val - 1 < m), Nat.sub_add_cancel (by omega : 1 ≤ i.val),
      Nat.mod_eq_of_lt i.isLt]

lemma cycPrev_cycNext {m : ℕ} (hm : 0 < m) (i : Fin m) :
    cycPrev hm (cycNext hm i) = i := by
  apply Fin.ext
  change (((i.val + 1) % m) + m - 1) % m = i.val
  by_cases hL : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hL, show i.val + 1 + m - 1 = i.val + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
  · have hi : i.val + 1 = m := by omega
    rw [hi, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : m - 1 < m)]
    omega

/-! ### List-Based Vertex Orderings & Good Triples (GNYZ Section 2) -/

/-- `σ` is a duplicate-free listing of exactly the vertices in `S`. -/
def IsOrderOn (S : Finset V) (σ : List V) : Prop :=
  σ.Nodup ∧ ∀ x : V, x ∈ σ ↔ x ∈ S

/-- Strict precedence `u < v` in the ordering `σ`. -/
def Before [DecidableEq V] (σ : List V) (u v : V) : Prop :=
  u ∈ σ ∧ v ∈ σ ∧ σ.idxOf u < σ.idxOf v

/-- Insert `x` immediately before `u` in `σ`. -/
def insertBefore [DecidableEq V] (σ : List V) (u x : V) : List V :=
  σ.flatMap fun y => if y = u then [x, u] else [y]

/-- Insert `x` immediately after `u` in `σ`. -/
def insertAfter [DecidableEq V] (σ : List V) (u x : V) : List V :=
  σ.flatMap fun y => if y = u then [u, x] else [y]

lemma mem_insertBefore [DecidableEq V] {σ : List V} {u x y : V} (hu : u ∈ σ) :
    y ∈ insertBefore σ u x ↔ y = x ∨ y ∈ σ := by
  unfold insertBefore
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨z, hz, hy⟩
    split_ifs at hy with hzu
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inl rfl
      · exact Or.inr (by rwa [List.mem_singleton.mp hy, ← hzu])
    · exact Or.inr (by rwa [List.mem_singleton.mp hy])
  · rintro (rfl | hy)
    · exact ⟨u, hu, by simp⟩
    · refine ⟨y, hy, ?_⟩
      by_cases hyu : y = u
      · simp [hyu]
      · simp [hyu]

lemma mem_insertAfter [DecidableEq V] {σ : List V} {u x y : V} (hu : u ∈ σ) :
    y ∈ insertAfter σ u x ↔ y = x ∨ y ∈ σ := by
  unfold insertAfter
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨z, hz, hy⟩
    split_ifs at hy with hzu
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact Or.inr (by rwa [← hzu])
      · exact Or.inl (List.mem_singleton.mp hy)
    · exact Or.inr (by rwa [List.mem_singleton.mp hy])
  · rintro (rfl | hy)
    · exact ⟨u, hu, by simp⟩
    · refine ⟨y, hy, ?_⟩
      by_cases hyu : y = u
      · simp [hyu]
      · simp [hyu]

lemma sublist_insertBefore [DecidableEq V] (σ : List V) (u x : V) :
    List.Sublist σ (insertBefore σ u x) := by
  unfold insertBefore
  induction σ with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons]
    split_ifs with h
    · subst h; simp only [List.cons_append, List.nil_append]
      exact List.Sublist.cons _ (List.Sublist.cons_cons a ih)
    · simp only [List.cons_append, List.nil_append]
      exact List.Sublist.cons_cons a ih

lemma sublist_insertAfter [DecidableEq V] (σ : List V) (u x : V) :
    List.Sublist σ (insertAfter σ u x) := by
  unfold insertAfter
  induction σ with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons]
    split_ifs with h
    · subst h; simp only [List.cons_append, List.nil_append]
      exact List.Sublist.cons_cons a (List.Sublist.cons _ ih)
    · simp only [List.cons_append, List.nil_append]
      exact List.Sublist.cons_cons a ih

lemma nodup_insertBefore [DecidableEq V] {σ : List V} {u x : V}
    (hnd : σ.Nodup) (hx : x ∉ σ) : (insertBefore σ u x).Nodup := by
  unfold insertBefore
  induction σ with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hat, htd⟩
    have hxt : x ∉ t := fun h => hx (List.mem_cons_of_mem _ h)
    have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self ..)
    simp only [List.flatMap_cons]
    split_ifs with h
    · subst h; simp only [List.cons_append, List.nil_append]
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ih htd hxt⟩⟩
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm
        · exact hxa heq
        · rw [List.mem_flatMap] at hm
          rcases hm with ⟨z, hz, hxz⟩
          split_ifs at hxz with hzu
          · exact absurd (hzu ▸ hz) hat
          · exact hxt (by rwa [← List.mem_singleton.mp hxz] at hz)
      · intro hm
        rw [List.mem_flatMap] at hm
        rcases hm with ⟨z, hz, haz⟩
        split_ifs at haz with hzu
        · rcases List.mem_cons.mp haz with heq | heq
          · exact hxa heq.symm
          · exact hat ((List.mem_singleton.mp heq).symm ▸ hzu ▸ hz)
        · exact hat ((List.mem_singleton.mp haz).symm ▸ hz)
    · simp only [List.cons_append, List.nil_append]
      refine List.nodup_cons.mpr ⟨?_, ih htd hxt⟩
      intro hm
      rw [List.mem_flatMap] at hm
      rcases hm with ⟨z, hz, haz⟩
      split_ifs at haz with hzu
      · rcases List.mem_cons.mp haz with heq | heq
        · exact hxa heq.symm
        · exact hat ((List.mem_singleton.mp heq).symm ▸ hzu ▸ hz)
      · exact hat ((List.mem_singleton.mp haz).symm ▸ hz)

lemma nodup_insertAfter [DecidableEq V] {σ : List V} {u x : V}
    (hnd : σ.Nodup) (hx : x ∉ σ) : (insertAfter σ u x).Nodup := by
  unfold insertAfter
  induction σ with
  | nil => simp
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hat, htd⟩
    have hxt : x ∉ t := fun h => hx (List.mem_cons_of_mem _ h)
    have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self ..)
    simp only [List.flatMap_cons]
    split_ifs with h
    · subst h; simp only [List.cons_append, List.nil_append]
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, ih htd hxt⟩⟩
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm
        · exact hxa heq.symm
        · rw [List.mem_flatMap] at hm
          rcases hm with ⟨z, hz, haz⟩
          split_ifs at haz with hzu
          · exact absurd (hzu ▸ hz) hat
          · exact hat ((List.mem_singleton.mp haz).symm ▸ hz)
      · intro hm
        rw [List.mem_flatMap] at hm
        rcases hm with ⟨z, hz, hxz⟩
        split_ifs at hxz with hzu
        · exact absurd (hzu ▸ hz) hat
        · exact hxt ((List.mem_singleton.mp hxz).symm ▸ hz)
    · simp only [List.cons_append, List.nil_append]
      refine List.nodup_cons.mpr ⟨?_, ih htd hxt⟩
      intro hm
      rw [List.mem_flatMap] at hm
      rcases hm with ⟨z, hz, haz⟩
      split_ifs at haz with hzu
      · rcases List.mem_cons.mp haz with heq | heq
        · exact hat (heq ▸ hzu ▸ hz)
        · exact hxa (List.mem_singleton.mp heq).symm
      · exact hat ((List.mem_singleton.mp haz).symm ▸ hz)

lemma isOrderOn_insertBefore [DecidableEq V] {S : Finset V} {σ : List V} {u x : V}
    (hσ : IsOrderOn S σ) (hu : u ∈ S) (hx : x ∉ S) :
    IsOrderOn (insert x S) (insertBefore σ u x) :=
  ⟨nodup_insertBefore hσ.1 (fun h => hx ((hσ.2 x).mp h)), fun y => by
    rw [mem_insertBefore ((hσ.2 u).mpr hu), hσ.2 y, Finset.mem_insert]⟩

lemma isOrderOn_insertAfter [DecidableEq V] {S : Finset V} {σ : List V} {u x : V}
    (hσ : IsOrderOn S σ) (hu : u ∈ S) (hx : x ∉ S) :
    IsOrderOn (insert x S) (insertAfter σ u x) :=
  ⟨nodup_insertAfter hσ.1 (fun h => hx ((hσ.2 x).mp h)), fun y => by
    rw [mem_insertAfter ((hσ.2 u).mpr hu), hσ.2 y, Finset.mem_insert]⟩

lemma isOrderOn_cons [DecidableEq V] {S : Finset V} {σ : List V} {x : V}
    (hσ : IsOrderOn S σ) (hx : x ∉ S) : IsOrderOn (insert x S) (x :: σ) :=
  ⟨List.nodup_cons.mpr ⟨fun h => hx ((hσ.2 x).mp h), hσ.1⟩, fun y => by
    rw [List.mem_cons, hσ.2 y, Finset.mem_insert]⟩

lemma isOrderOn_concat [DecidableEq V] {S : Finset V} {σ : List V} {x : V}
    (hσ : IsOrderOn S σ) (hx : x ∉ S) : IsOrderOn (insert x S) (σ ++ [x]) :=
  ⟨List.nodup_append.mpr ⟨hσ.1, List.nodup_singleton x, fun a ha b hb heq => by
      rw [heq, List.mem_singleton.mp hb] at ha; exact hx ((hσ.2 x).mp ha)⟩,
   fun y => by simp [hσ.2 y, or_comm]⟩

lemma isOrderOn_reverse {S : Finset V} {σ : List V} (hσ : IsOrderOn S σ) :
    IsOrderOn S σ.reverse :=
  ⟨List.nodup_reverse.mpr hσ.1, fun y => by simp [hσ.2 y]⟩

lemma before_of_sublist [DecidableEq V] {τ σ : List V} (hsub : List.Sublist τ σ) (hnd : σ.Nodup)
    {u v : V} (h : Before τ u v) : Before σ u v := by
  induction hsub generalizing u v with
  | slnil => exact h
  | @cons τ' σ' a _ ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha, hnd'⟩
    obtain ⟨hu, hv, hlt⟩ := ih hnd' h
    have hua : u ≠ a := fun heq => ha (by rwa [heq] at hu)
    have hva : v ≠ a := fun heq => ha (by rwa [heq] at hv)
    refine ⟨List.mem_cons_of_mem _ hu, List.mem_cons_of_mem _ hv, ?_⟩
    simp only [List.idxOf_cons_ne _ hua.symm, List.idxOf_cons_ne _ hva.symm]
    omega
  | @cons_cons τ' σ' a hsub' ih =>
    rcases List.nodup_cons.mp hnd with ⟨_, hnd'⟩
    rcases h with ⟨hu, hv, hlt⟩
    by_cases hua : u = a
    · subst hua
      have hva : v ≠ u := fun heq => by subst heq; omega
      have hvt : v ∈ τ' := (List.mem_cons.mp hv).resolve_left hva
      exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ (hsub'.subset hvt), by
        simp [List.idxOf_cons_self, List.idxOf_cons_ne _ hva.symm]⟩
    · by_cases hva : v = a
      · subst hva; simp [List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hua)] at hlt
      · have hut : u ∈ τ' := (List.mem_cons.mp hu).resolve_left hua
        have hvt : v ∈ τ' := (List.mem_cons.mp hv).resolve_left hva
        simp only [List.idxOf_cons_ne _ (Ne.symm hua), List.idxOf_cons_ne _ (Ne.symm hva), Nat.succ_lt_succ_iff] at hlt
        obtain ⟨hu', hv', hlt'⟩ := ih hnd' ⟨hut, hvt, hlt⟩
        refine ⟨List.mem_cons_of_mem _ hu', List.mem_cons_of_mem _ hv', ?_⟩
        simp only [List.idxOf_cons_ne _ (Ne.symm hua), List.idxOf_cons_ne _ (Ne.symm hva)]
        omega

lemma before_irrefl [DecidableEq V] (σ : List V) (u : V) : ¬ Before σ u u :=
  fun ⟨_, _, h⟩ => lt_irrefl _ h

lemma before_total [DecidableEq V] {σ : List V} (_hnd : σ.Nodup) {u v : V}
    (hu : u ∈ σ) (hv : v ∈ σ) (hne : u ≠ v) : Before σ u v ∨ Before σ v u := by
  have hi_ne : σ.idxOf u ≠ σ.idxOf v := fun h => by
    have h1 := List.idxOf_lt_length_of_mem hu
    have h2 := List.idxOf_lt_length_of_mem hv
    rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2] at hne
    exact hne (by congr 1)
  rcases lt_or_gt_of_ne hi_ne with hlt | hgt
  · exact Or.inl ⟨hu, hv, hlt⟩
  · exact Or.inr ⟨hv, hu, hgt⟩

lemma before_asymm [DecidableEq V] {σ : List V} {u v : V} (h : Before σ u v) :
    ¬ Before σ v u := fun h' => lt_asymm h.2.2 h'.2.2

lemma before_trans [DecidableEq V] {σ : List V} {u v w : V}
    (h1 : Before σ u v) (h2 : Before σ v w) : Before σ u w :=
  ⟨h1.1, h2.2.1, lt_trans h1.2.2 h2.2.2⟩

lemma before_reverse_iff [DecidableEq V] {σ : List V} (hnd : σ.Nodup) {u v : V} :
    Before σ.reverse u v ↔ Before σ v u := by
  have hrev_idx : ∀ x ∈ σ, σ.reverse.idxOf x + 1 + σ.idxOf x = σ.length := by
    intro x hx
    have hlt : σ.idxOf x < σ.length := List.idxOf_lt_length_of_mem hx
    have hrev_lt : σ.length - 1 - σ.idxOf x < σ.reverse.length := by simp; omega
    have hget : σ.reverse[σ.length - 1 - σ.idxOf x]'hrev_lt = x := by
      rw [List.getElem_reverse]
      have : σ.length - 1 - (σ.length - 1 - σ.idxOf x) = σ.idxOf x := by omega
      simp [this, List.getElem_idxOf hlt]
    have hidx : σ.reverse.idxOf x = σ.length - 1 - σ.idxOf x := by
      have := List.Nodup.idxOf_getElem (List.nodup_reverse.mpr hnd) (σ.length - 1 - σ.idxOf x) hrev_lt
      simpa [hget] using this
    omega
  constructor
  · rintro ⟨hu, hv, hlt⟩
    rw [List.mem_reverse] at hu hv
    have := hrev_idx u hu; have := hrev_idx v hv
    have := List.idxOf_lt_length_of_mem hu; have := List.idxOf_lt_length_of_mem hv
    exact ⟨hv, hu, by omega⟩
  · rintro ⟨hv, hu, hlt⟩
    have := hrev_idx u hu; have := hrev_idx v hv
    have := List.idxOf_lt_length_of_mem hu; have := List.idxOf_lt_length_of_mem hv
    exact ⟨List.mem_reverse.mpr hu, List.mem_reverse.mpr hv, by omega⟩

lemma before_cons_left [DecidableEq V] {σ : List V} {x y : V} (hx : x ∉ σ) (hy : y ∈ σ) :
    Before (x :: σ) x y := by
  have hne : y ≠ x := fun h => hx (h ▸ hy)
  exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hy, by
    simp [List.idxOf_cons_self, List.idxOf_cons_ne, hne.symm]⟩

lemma before_concat_right [DecidableEq V] {σ : List V} {x y : V} (hx : x ∉ σ) (hy : y ∈ σ) :
    Before (σ ++ [x]) y x := by
  refine ⟨List.mem_append_left _ hy, List.mem_append_right _ (List.mem_singleton_self x), ?_⟩
  rw [List.idxOf_append_of_mem hy, List.idxOf_append_of_notMem hx]
  have := List.idxOf_lt_length_of_mem hy
  simp; omega

lemma before_insertBefore_iff [DecidableEq V] {σ : List V} {u x y : V}
    (hnd : σ.Nodup) (hu : u ∈ σ) (hx : x ∉ σ) (hy : y ∈ σ) :
    Before (insertBefore σ u x) y x ↔ Before σ y u := by
  unfold insertBefore
  induction σ with
  | nil => simp at hu
  | cons a t ih =>
    rcases List.nodup_cons.mp hnd with ⟨hat, htd⟩
    have hxt : x ∉ t := fun h => hx (List.mem_cons_of_mem _ h)
    have hxa : x ≠ a := fun h => hx (h ▸ List.mem_cons_self ..)
    simp only [List.flatMap_cons]
    by_cases hau : a = u
    · subst hau
      simp only [ite_true, List.cons_append]
      constructor
      · intro h
        by_cases hya : y = a
        · subst hya
          simp [Before, List.idxOf_cons_self, hxa.symm] at h
        · have hyt : y ∈ t := (List.mem_cons.mp hy).resolve_left hya
          have hyx : y ≠ x := fun heq => hxt (heq ▸ hyt)
          simp only [Before, List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hyx), List.idxOf_cons_ne _ (Ne.symm hya)] at h
          omega
      · intro h
        have hya : y ≠ a := fun heq => by subst heq; exact before_irrefl _ _ h
        exact absurd h (by
          rintro ⟨_, _, hlt⟩; simp [List.idxOf_cons_self, List.idxOf_cons_ne, Ne.symm hya] at hlt)
    · have hut : u ∈ t := (List.mem_cons.mp hu).resolve_left (Ne.symm hau)
      simp only [hau, ite_false, List.singleton_append]
      by_cases hya : y = a
      · subst hya
        have hxm : x ∈ t.flatMap (fun z => if z = u then [x, u] else [z]) :=
          (mem_insertBefore hut).mpr (Or.inl rfl)
        constructor
        · intro _
          exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hut, by
            simp [List.idxOf_cons_self, List.idxOf_cons_ne, hau]⟩
        · intro _
          exact ⟨List.mem_cons_self .., List.mem_cons_of_mem _ hxm, by
            simp [List.idxOf_cons_self, List.idxOf_cons_ne, hxa.symm]⟩
      · have hyt : y ∈ t := (List.mem_cons.mp hy).resolve_left hya
        have hxm : x ∈ t.flatMap (fun z => if z = u then [x, u] else [z]) :=
          (mem_insertBefore hut).mpr (Or.inl rfl)
        have hym : y ∈ t.flatMap (fun z => if z = u then [x, u] else [z]) :=
          (mem_insertBefore hut).mpr (Or.inr hyt)
        have hres := ih htd hut hxt hyt
        constructor
        · rintro ⟨_, _, hlt⟩
          simp only [List.idxOf_cons_ne _ (Ne.symm hya), List.idxOf_cons_ne _ hxa.symm, Nat.succ_lt_succ_iff] at hlt
          obtain ⟨_, _, hlt'⟩ := hres.mp ⟨hym, hxm, hlt⟩
          exact ⟨List.mem_cons_of_mem _ hyt, List.mem_cons_of_mem _ hut, by
            simp [List.idxOf_cons_ne _ (Ne.symm hya), List.idxOf_cons_ne _ hau]; omega⟩
        · rintro ⟨_, _, hlt⟩
          simp only [List.idxOf_cons_ne _ (Ne.symm hya), List.idxOf_cons_ne _ hau, Nat.succ_lt_succ_iff] at hlt
          obtain ⟨_, _, hlt'⟩ := hres.mpr ⟨hyt, hut, hlt⟩
          exact ⟨List.mem_cons_of_mem _ hym, List.mem_cons_of_mem _ hxm, by
            simp [List.idxOf_cons_ne _ (Ne.symm hya), List.idxOf_cons_ne _ hxa.symm]; omega⟩

lemma before_insertBefore_self [DecidableEq V] {σ : List V} {u x : V}
    (hnd : σ.Nodup) (hu : u ∈ σ) (hx : x ∉ σ) :
    Before (insertBefore σ u x) x u := by
  have h1 := (before_insertBefore_iff hnd hu hx hu).not.mpr (before_irrefl σ u)
  have hx_mem : x ∈ insertBefore σ u x := (mem_insertBefore hu).mpr (Or.inl rfl)
  have hu_mem : u ∈ insertBefore σ u x := (mem_insertBefore hu).mpr (Or.inr hu)
  have hne : x ≠ u := fun h => hx (h ▸ hu)
  exact (before_total (nodup_insertBefore hnd hx) hx_mem hu_mem hne).resolve_right h1

lemma before_insertAfter_iff [DecidableEq V] {σ : List V} {u x y : V}
    (hnd : σ.Nodup) (hu : u ∈ σ) (hx : x ∉ σ) (hy : y ∈ σ) :
    Before (insertAfter σ u x) x y ↔ Before σ u y := by
  have hrev_eq : ∀ τ : List V, (insertAfter τ u x).reverse = insertBefore τ.reverse u x := by
    intro τ
    unfold insertAfter insertBefore
    induction τ with
    | nil => simp
    | cons a t ih =>
      simp only [List.flatMap_cons, List.reverse_append, List.reverse_cons, List.flatMap_append]
      rw [ih]
      split_ifs <;> simp
  rw [← before_reverse_iff (nodup_insertAfter hnd hx), hrev_eq σ,
      before_insertBefore_iff (List.nodup_reverse.mpr hnd) (List.mem_reverse.mpr hu)
        (by simpa using hx) (List.mem_reverse.mpr hy),
      before_reverse_iff hnd]

lemma before_insertAfter_self [DecidableEq V] {σ : List V} {u x : V}
    (hnd : σ.Nodup) (hu : u ∈ σ) (hx : x ∉ σ) :
    Before (insertAfter σ u x) u x := by
  have h1 := (before_insertAfter_iff hnd hu hx hu).not.mpr (before_irrefl σ u)
  have hx_mem : x ∈ insertAfter σ u x := (mem_insertAfter hu).mpr (Or.inl rfl)
  have hu_mem : u ∈ insertAfter σ u x := (mem_insertAfter hu).mpr (Or.inr hu)
  have hne : u ≠ x := fun h => hx (h.symm ▸ hu)
  exact (before_total (nodup_insertAfter hnd hx) hu_mem hx_mem hne).resolve_right h1

lemma before_of_head? [DecidableEq V] {σ : List V} (hnd : σ.Nodup) {v y : V}
    (hh : σ.head? = some v) (hy : y ∈ σ) (hne : y ≠ v) : Before σ v y := by
  cases σ with
  | nil => simp at hh
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at hh
    subst hh
    exact before_cons_left (List.nodup_cons.mp hnd).1 ((List.mem_cons.mp hy).resolve_left hne)

lemma before_of_getLast? [DecidableEq V] {σ : List V} (hnd : σ.Nodup) {v y : V}
    (hl : σ.getLast? = some v) (hy : y ∈ σ) (hne : y ≠ v) : Before σ y v := by
  have hh : σ.reverse.head? = some v := by rw [List.head?_reverse, hl]
  exact (before_reverse_iff hnd).mp (before_of_head? (List.nodup_reverse.mpr hnd) hh
    (List.mem_reverse.mpr hy) hne)

/-- A triple `(σ₁, σ₂, σ₃)` of orderings of `S` is good for `D[S]` if every arc `u → v` in `D[S]`
is backward (`v < u`) in **exactly one** of `σ₁, σ₂, σ₃`. -/
def IsGoodTripleOn [DecidableEq V] (D : Digraph V) (S : Finset V) (σ₁ σ₂ σ₃ : List V) : Prop :=
  IsOrderOn S σ₁ ∧ IsOrderOn S σ₂ ∧ IsOrderOn S σ₃ ∧
  ∀ u ∈ S, ∀ v ∈ S, D.adj u v →
    (Before σ₁ v u ∧ ¬ Before σ₂ v u ∧ ¬ Before σ₃ v u) ∨
    (¬ Before σ₁ v u ∧ Before σ₂ v u ∧ ¬ Before σ₃ v u) ∨
    (¬ Before σ₁ v u ∧ ¬ Before σ₂ v u ∧ Before σ₃ v u)

/-- A good `v`-triple: `v` is first in `σ₁` and last in `σ₂`. -/
def IsVTripleOn [DecidableEq V] (D : Digraph V) (S : Finset V) (v : V) (σ₁ σ₂ σ₃ : List V) : Prop :=
  IsGoodTripleOn D S σ₁ σ₂ σ₃ ∧ σ₁.head? = some v ∧ σ₂.getLast? = some v

/-- The backward arcs of any linear ordering `σ` of `V` form a feedback arc set of `D`. -/
lemma backward_arcs_isFAS [Fintype V] [DecidableEq V] (D : Digraph V)
    {σ : List V} (hσ : IsOrderOn Finset.univ σ) :
    IsFAS D ((digraphArcs D).filter fun e => Before σ e.2 e.1) := by
  intro v _ ht
  have hmono : ∀ a b : V,
      Relation.TransGen (fun x y => x ∈ Finset.univ ∧ y ∈ Finset.univ ∧ D.adj x y ∧
        (x, y) ∉ (digraphArcs D).filter fun e => Before σ e.2 e.1) a b →
      σ.idxOf a < σ.idxOf b := by
    intro a b hab
    induction hab with
    | @single b h =>
      have ha : a ∈ σ := (hσ.2 a).mpr (Finset.mem_univ a)
      have hb : b ∈ σ := (hσ.2 b).mpr (Finset.mem_univ b)
      have hnb : ¬ Before σ b a := fun hbef => h.2.2.2 (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2.1⟩, hbef⟩)
      have hne : a ≠ b := fun heq => D.loopless a (heq ▸ h.2.2.1)
      exact ((before_total hσ.1 ha hb hne).resolve_right hnb).2.2
    | @tail b c _ h ih =>
      have hb : b ∈ σ := (hσ.2 b).mpr (Finset.mem_univ b)
      have hc : c ∈ σ := (hσ.2 c).mpr (Finset.mem_univ c)
      have hnb : ¬ Before σ c b := fun hbef => h.2.2.2 (Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2.2.1⟩, hbef⟩)
      have hne : b ≠ c := fun heq => D.loopless b (heq ▸ h.2.2.1)
      exact lt_trans ih ((before_total hσ.1 hb hc hne).resolve_right hnb).2.2
  exact lt_irrefl _ (hmono v v ht)

/-- A good triple on `Finset.univ` induces a 3-FAS decomposition of `D`. -/
theorem hasFASDecomposition_three_of_goodTriple [Fintype V] [DecidableEq V]
    {D : Digraph V} {σ₁ σ₂ σ₃ : List V}
    (h : IsGoodTripleOn D Finset.univ σ₁ σ₂ σ₃) :
    HasFASDecomposition D 3 := by
  rcases h with ⟨h1, h2, h3, hxor⟩
  let F : Fin 3 → Finset (V × V) := fun i =>
    (digraphArcs D).filter fun e =>
      match i with
      | ⟨0, _⟩ => Before σ₁ e.2 e.1
      | ⟨1, _⟩ => Before σ₂ e.2 e.1
      | ⟨2, _⟩ => Before σ₃ e.2 e.1
  refine ⟨F, fun _ => Finset.filter_subset _ _, fun i j hne => ?_, ?_, fun i => ?_⟩
  · refine Finset.disjoint_left.mpr fun e h1e h2e => ?_
    have heA : D.adj e.1 e.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1e).1).2
    have hor := hxor e.1 (Finset.mem_univ _) e.2 (Finset.mem_univ _) heA
    have ha := (Finset.mem_filter.mp h1e).2
    have hb := (Finset.mem_filter.mp h2e).2
    fin_cases i <;> fin_cases j <;> simp_all [F]
  · ext e
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, hi⟩; exact (Finset.mem_filter.mp hi).1
    · intro he
      have heA : D.adj e.1 e.2 := (Finset.mem_filter.mp he).2
      rcases hxor e.1 (Finset.mem_univ _) e.2 (Finset.mem_univ _) heA with h | h | h
      · exact ⟨0, Finset.mem_filter.mpr ⟨he, h.1⟩⟩
      · exact ⟨1, Finset.mem_filter.mpr ⟨he, h.2.1⟩⟩
      · exact ⟨2, Finset.mem_filter.mpr ⟨he, h.2.2⟩⟩
  · fin_cases i
    · exact backward_arcs_isFAS D h1
    · exact backward_arcs_isFAS D h2
    · exact backward_arcs_isFAS D h3

/-- Reversing a good `v`-triple yields a good `v`-triple of `D.rev` (swapping first two slots). -/
lemma isVTripleOn_rev [DecidableEq V] {D : Digraph V} {S : Finset V} {v : V} {σ₁ σ₂ σ₃ : List V}
    (h : IsVTripleOn D S v σ₁ σ₂ σ₃) :
    IsVTripleOn D.rev S v σ₂.reverse σ₁.reverse σ₃.reverse := by
  rcases h with ⟨⟨h1, h2, h3, hxor⟩, hh, hl⟩
  refine ⟨⟨isOrderOn_reverse h2, isOrderOn_reverse h1, isOrderOn_reverse h3,
    fun u hu w hw huw => ?_⟩, by rw [List.head?_reverse, hl], by rw [List.getLast?_reverse, hh]⟩
  simp only [before_reverse_iff h1.1, before_reverse_iff h2.1, before_reverse_iff h3.1]
  rcases hxor w hw u hu huw with h | h | h
  · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)
  · exact Or.inl ⟨h.2.1, h.1, h.2.2⟩
  · exact Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩)

/-- **GNYZ Observation 2:** Extending a good triple `(σ₁, σ₂, σ₃)` of `D[S]` by a new vertex `x ∉ S`
using an ordering `τ` of `insert x S` extending `σ₁` with no backward arcs incident with `x` yields
the good `x`-triple `(x :: σ₂, σ₃ ++ [x], τ)`. -/
lemma gnyz_obs2 [DecidableEq V] {D : Digraph V} {S : Finset V} {x : V} {σ₁ σ₂ σ₃ τ : List V}
    (hx : x ∉ S) (hT : IsGoodTripleOn D S σ₁ σ₂ σ₃)
    (hτ : IsOrderOn (insert x S) τ) (hsub : List.Sublist σ₁ τ)
    (hno_back : ∀ y ∈ S, (D.adj x y → ¬ Before τ y x) ∧ (D.adj y x → ¬ Before τ x y)) :
    IsVTripleOn D (insert x S) x (x :: σ₂) (σ₃ ++ [x]) τ := by
  rcases hT with ⟨h1, h2, h3, hxor⟩
  refine ⟨⟨isOrderOn_cons h2 hx, isOrderOn_concat h3 hx, hτ, fun u hu w hw huw => ?_⟩,
    by simp, by simp⟩
  have h1_iff : ∀ a ∈ S, ∀ b ∈ S, (Before (x :: σ₂) b a ↔ Before σ₂ b a) := fun a ha b hb => by
    have ha' := (h2.2 a).mpr ha; have hb' := (h2.2 b).mpr hb
    have hax : a ≠ x := fun h => hx (h ▸ ha); have hbx : b ≠ x := fun h => hx (h ▸ hb)
    simp [Before, List.idxOf_cons_ne _ hax.symm, List.idxOf_cons_ne _ hbx.symm, ha', hb']
  have h2_iff : ∀ a ∈ S, ∀ b ∈ S, (Before (σ₃ ++ [x]) b a ↔ Before σ₃ b a) := fun a ha b hb => by
    have ha' := (h3.2 a).mpr ha; have hb' := (h3.2 b).mpr hb
    simp [Before, List.idxOf_append_of_mem ha', List.idxOf_append_of_mem hb', ha', hb']
  have h3_iff : ∀ a ∈ S, ∀ b ∈ S, (Before τ b a ↔ Before σ₁ b a) := fun a ha b hb => by
    constructor
    · intro hbef
      by_contra hnb
      have hab : a ≠ b := fun heq => hbef.2.2.ne (by rw [heq])
      have hother := (before_total h1.1 ((h1.2 a).mpr ha) ((h1.2 b).mpr hb) hab).resolve_right hnb
      exact before_asymm (before_of_sublist hsub hτ.1 hother) hbef
    · exact before_of_sublist hsub hτ.1
  rcases Finset.mem_insert.mp hu with rfl | huS <;> rcases Finset.mem_insert.mp hw with rfl | hwS
  · exact absurd huw (D.loopless _)
  · refine Or.inr (Or.inl ⟨?_, ?_, (hno_back w hwS).1 huw⟩)
    · exact before_asymm (before_cons_left (fun h => hx ((h2.2 _).mp h)) ((h2.2 w).mpr hwS))
    · exact before_concat_right (fun h => hx ((h3.2 _).mp h)) ((h3.2 w).mpr hwS)
  · refine Or.inl ⟨?_, ?_, (hno_back u huS).2 huw⟩
    · exact before_cons_left (fun h => hx ((h2.2 _).mp h)) ((h2.2 u).mpr huS)
    · exact before_asymm (before_concat_right (fun h => hx ((h3.2 _).mp h)) ((h3.2 u).mpr huS))
  · rw [h1_iff u huS w hwS, h2_iff u huS w hwS, h3_iff u huS w hwS]
    rcases hxor u huS w hwS huw with h | h | h
    · exact Or.inr (Or.inr ⟨h.2.1, h.2.2, h.1⟩)
    · exact Or.inl ⟨h.2.1, h.2.2, h.1⟩
    · exact Or.inr (Or.inl ⟨h.2.1, h.2.2, h.1⟩)

/-- Helper: cyclic permutation of a good triple preserves goodness. -/
lemma isGoodTripleOn_swap12 [DecidableEq V] {D : Digraph V} {S : Finset V} {σ₁ σ₂ σ₃ : List V}
    (h : IsGoodTripleOn D S σ₁ σ₂ σ₃) : IsGoodTripleOn D S σ₂ σ₁ σ₃ := by
  rcases h with ⟨h1, h2, h3, hxor⟩
  exact ⟨h2, h1, h3, fun u hu w hw huw => by
    rcases hxor u hu w hw huw with h | h | h
    · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)
    · exact Or.inl ⟨h.2.1, h.1, h.2.2⟩
    · exact Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩)⟩

lemma isGoodTripleOn_rot [DecidableEq V] {D : Digraph V} {S : Finset V} {σ₁ σ₂ σ₃ : List V}
    (h : IsGoodTripleOn D S σ₁ σ₂ σ₃) : IsGoodTripleOn D S σ₂ σ₃ σ₁ := by
  rcases h with ⟨h1, h2, h3, hxor⟩
  exact ⟨h2, h3, h1, fun u hu w hw huw => by
    rcases hxor u hu w hw huw with h | h | h
    · exact Or.inr (Or.inr ⟨h.2.1, h.2.2, h.1⟩)
    · exact Or.inl ⟨h.2.1, h.2.2, h.1⟩
    · exact Or.inr (Or.inl ⟨h.2.1, h.2.2, h.1⟩)⟩

/-- `D[S]` has no 2-regular connected component (every closed nonempty `C ⊆ S` contains a vertex
that fails `d⁺ = d⁻ = 2` in `S`). -/
def NoTwoRegComp [DecidableEq V] (D : Digraph V) (S : Finset V) : Prop :=
  ∀ C : Finset V, C.Nonempty → C ⊆ S →
    (∀ v ∈ C, ∀ u ∈ S, D.undirAdj v u → u ∈ C) →
    ∃ v ∈ C, ¬ (outDegS D S v = 2 ∧ inDegS D S v = 2)

lemma noTwoRegComp_erase [DecidableEq V] {D : Digraph V} {S : Finset V}
    (hΔ : ∀ v ∈ S, totalDegS D S v ≤ 4) (hno : NoTwoRegComp D S) (x : V) :
    NoTwoRegComp D (S.erase x) := by
  intro C hC hCsub hclosed
  by_cases hconn : ∃ v ∈ C, D.undirAdj v x ∧ x ∈ S
  · rcases hconn with ⟨v, hvC, hvx, hxS⟩
    refine ⟨v, hvC, ?_⟩
    have := hΔ v (Finset.mem_of_mem_erase (hCsub hvC))
    rcases hvx with h | h
    · have h1 : outDegS D (S.erase x) v < outDegS D S v :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset_filter _ (Finset.erase_subset x S), fun heq => by
            have hm : x ∈ S.filter (fun u => D.adj v u) := Finset.mem_filter.mpr ⟨hxS, h⟩
            rw [← heq] at hm; exact (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl⟩)
      have h2 : inDegS D (S.erase x) v ≤ inDegS D S v :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset x S))
      unfold totalDegS at this; omega
    · have h1 : inDegS D (S.erase x) v < inDegS D S v :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.filter_subset_filter _ (Finset.erase_subset x S), fun heq => by
            have hm : x ∈ S.filter (fun u => D.adj u v) := Finset.mem_filter.mpr ⟨hxS, h⟩
            rw [← heq] at hm; exact (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl⟩)
      have h2 : outDegS D (S.erase x) v ≤ outDegS D S v :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset x S))
      unfold totalDegS at this; omega
  · push Not at hconn
    have hclosedS : ∀ v ∈ C, ∀ u ∈ S, D.undirAdj v u → u ∈ C := fun v hvC u huS hvu => by
      by_cases hux : u = x
      · subst hux; exact absurd huS (hconn v hvC hvu)
      · exact hclosed v hvC u (Finset.mem_erase.mpr ⟨hux, huS⟩) hvu
    obtain ⟨v, hvC, hvdeg⟩ := hno C hC (hCsub.trans (Finset.erase_subset x S)) hclosedS
    refine ⟨v, hvC, ?_⟩
    have hno_edge : ∀ u, D.undirAdj v u → u ∈ S → u ≠ x := fun u hvu huS hux =>
      hconn v hvC (hux ▸ hvu) (hux ▸ huS)
    have h1 : outDegS D (S.erase x) v = outDegS D S v := by
      unfold outDegS; congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hS⟩, h⟩ => ⟨hS, h⟩, fun ⟨hS, h⟩ => ⟨⟨hno_edge u (Or.inl h) hS, hS⟩, h⟩⟩
    have h2 : inDegS D (S.erase x) v = inDegS D S v := by
      unfold inDegS; congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hS⟩, h⟩ => ⟨hS, h⟩, fun ⟨hS, h⟩ => ⟨⟨hno_edge u (Or.inr h) hS, hS⟩, h⟩⟩
    rw [h1, h2]; exact hvdeg

lemma noTwoRegComp_sdiff [DecidableEq V] {D : Digraph V} {S : Finset V}
    (hΔ : ∀ v ∈ S, totalDegS D S v ≤ 4) (hno : NoTwoRegComp D S) (T : Finset V) :
    NoTwoRegComp D (S \ T) := by
  induction T using Finset.induction_on generalizing S with
  | empty => simpa using hno
  | @insert x T _ ih =>
    have h1 := noTwoRegComp_erase hΔ hno x
    have hΔ' : ∀ v ∈ S.erase x, totalDegS D (S.erase x) v ≤ 4 := fun v hv => by
      have := hΔ v (Finset.mem_of_mem_erase hv)
      have h1' : outDegS D (S.erase x) v ≤ outDegS D S v :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
      have h2' : inDegS D (S.erase x) v ≤ inDegS D S v :=
        Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
      unfold totalDegS at this ⊢; omega
    have heq : S \ insert x T = (S.erase x) \ T := by
      ext y; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]; tauto
    rw [heq]; exact ih hΔ' h1

lemma exists_unbalanced_of_noTwoRegComp [DecidableEq V] {D : Digraph V} {S : Finset V}
    (hS : S.Nonempty) (hΔ : ∀ v ∈ S, totalDegS D S v ≤ 4) (hno : NoTwoRegComp D S) :
    ∃ v ∈ S, outDegS D S v ≤ 1 ∨ inDegS D S v ≤ 1 := by
  obtain ⟨v, hvS, hvdeg⟩ := hno S hS (Finset.Subset.refl S) (fun _ _ _ hu _ => hu)
  have := hΔ v hvS; unfold totalDegS at this
  exact ⟨v, hvS, by omega⟩

/-- **GNYZ Lemma 1 (`arXiv:2501.06935v3`):** In every oriented graph `D[S]` of max total degree
`≤ 4` with no 2-regular component, every unbalanced vertex `v ∈ S` admits a good `v`-triple. -/
theorem gnyz_lemma1_unbalanced [DecidableEq V] (D : Digraph V) (hO : D.IsOriented) :
    ∀ (n : ℕ) (S : Finset V), S.card = n →
      (∀ u ∈ S, totalDegS D S u ≤ 4) → NoTwoRegComp D S →
      ∀ v ∈ S, (outDegS D S v ≤ 1 ∨ inDegS D S v ≤ 1) →
      ∃ σ₁ σ₂ σ₃ : List V, IsVTripleOn D S v σ₁ σ₂ σ₃ := by
  suffices hall : ∀ (n : ℕ) (D : Digraph V) (_ : D.IsOriented) (S : Finset V), S.card = n →
      (∀ u ∈ S, totalDegS D S u ≤ 4) → NoTwoRegComp D S →
      ∀ v ∈ S, (outDegS D S v ≤ 1 ∨ inDegS D S v ≤ 1) →
      ∃ σ₁ σ₂ σ₃ : List V, IsVTripleOn D S v σ₁ σ₂ σ₃ from
    fun n S hSc hΔ hno v hv hunb => hall n D hO S hSc hΔ hno v hv hunb
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D hO S hSc hΔ hno v hv hunb
    by_cases h1 : n ≤ 1
    · have hSeq : S = {v} := by
        have hpos : S.card = 1 := by have := Finset.card_pos.mpr ⟨v, hv⟩; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hpos
        rw [hx] at hv ⊢; rw [Finset.mem_singleton.mp hv]
      subst hSeq
      refine ⟨[v], [v], [v], ⟨⟨List.nodup_singleton v, by simp⟩,
        ⟨List.nodup_singleton v, by simp⟩, ⟨List.nodup_singleton v, by simp⟩,
        fun u hu w hw huw => ?_⟩, rfl, rfl⟩
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw] at huw
      exact absurd huw (D.loopless v)
    · suffices hcase : ∀ (D : Digraph V) (_ : D.IsOriented)
          (_ : ∀ u ∈ S, totalDegS D S u ≤ 4) (_ : NoTwoRegComp D S),
          inDegS D S v ≤ 1 →
          ∃ σ₁ σ₂ σ₃ : List V, IsVTripleOn D S v σ₁ σ₂ σ₃ by
        rcases hunb with hout | hin
        · have hΔr : ∀ u ∈ S, totalDegS D.rev S u ≤ 4 := fun u hu => by
            have := hΔ u hu
            change outDegS D S u + inDegS D S u ≤ 4 at this
            change inDegS D S u + outDegS D S u ≤ 4
            omega
          have hnor : NoTwoRegComp D.rev S := fun C hC hCs hcl => by
            obtain ⟨u, huC, hudeg⟩ := hno C hC hCs (fun a ha b hb hab => hcl a ha b hb hab.symm)
            refine ⟨u, huC, ?_⟩
            intro ⟨h1, h2⟩
            change inDegS D S u = 2 at h1
            change outDegS D S u = 2 at h2
            exact hudeg ⟨h2, h1⟩
          obtain ⟨σ₁, σ₂, σ₃, hT⟩ := hcase D.rev (Digraph.rev_isOriented hO) hΔr hnor hout
          exact ⟨σ₂.reverse, σ₁.reverse, σ₃.reverse, isVTripleOn_rev hT⟩
        · exact hcase D hO hΔ hno hin
      intro D hO hΔ hno hin
      let S' := S.erase v
      have hcard' : S'.card = n - 1 := by rw [Finset.card_erase_of_mem hv, hSc]
      have hS'_ne : S'.Nonempty := Finset.card_pos.mp (by omega)
      have hΔ' : ∀ u ∈ S', totalDegS D S' u ≤ 4 := fun u hu => by
        have h1' : outDegS D S' u ≤ outDegS D S u :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v S))
        have h2' : inDegS D S' u ≤ inDegS D S u :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v S))
        have := hΔ u (Finset.mem_of_mem_erase hu)
        unfold totalDegS at this ⊢; omega
      have hno' : NoTwoRegComp D S' := noTwoRegComp_erase hΔ hno v
      have hS_ins : insert v S' = S := Finset.insert_erase hv
      have hv_not : v ∉ S' := Finset.notMem_erase v S
      by_cases hin0 : inDegS D S v = 0
      · obtain ⟨u, huS', hu_unb⟩ := exists_unbalanced_of_noTwoRegComp hS'_ne hΔ' hno'
        obtain ⟨σ₁, σ₂, σ₃, hT, _, _⟩ := ih (n - 1) (by omega) D hO S' hcard' hΔ' hno' u huS' hu_unb
        have hno_in : ∀ y ∈ S', ¬ D.adj y v := fun y hy hyadj => by
          have : 0 < inDegS D S v :=
            Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hy, hyadj⟩⟩
          omega
        refine ⟨v :: σ₂, σ₃ ++ [v], v :: σ₁, ?_⟩
        rw [← hS_ins]
        exact gnyz_obs2 hv_not hT (isOrderOn_cons hT.1 hv_not) (List.sublist_cons_self _ _)
          (fun y hy => ⟨fun _ => before_asymm (before_cons_left
            (fun h => hv_not ((hT.1.2 _).mp h)) ((hT.1.2 y).mpr hy)),
            fun h => absurd h (hno_in y hy)⟩)
      · have hin1 : inDegS D S v = 1 := by omega
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hin1
        have hu_mem : u ∈ S.filter fun y => D.adj y v := hu_eq ▸ Finset.mem_singleton_self u
        have huS : u ∈ S := (Finset.mem_filter.mp hu_mem).1
        have huv : D.adj u v := (Finset.mem_filter.mp hu_mem).2
        have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨fun h => D.loopless v (h ▸ huv), huS⟩
        have hu_deg : totalDegS D S' u ≤ 3 := by
          have h1' : outDegS D S' u < outDegS D S u :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.filter_subset_filter _ (Finset.erase_subset v S), fun heq => by
                have hm : v ∈ S.filter (fun y => D.adj u y) := Finset.mem_filter.mpr ⟨hv, huv⟩
                rw [← heq] at hm; exact (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl⟩)
          have h2' : inDegS D S' u ≤ inDegS D S u :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v S))
          have := hΔ u huS; unfold totalDegS at this ⊢; omega
        have hu_unb : outDegS D S' u ≤ 1 ∨ inDegS D S' u ≤ 1 := by
          unfold totalDegS at hu_deg; omega
        obtain ⟨σ₁, σ₂, σ₃, hT, hhead, _⟩ :=
          ih (n - 1) (by omega) D hO S' hcard' hΔ' hno' u huS' hu_unb
        have hu_in_σ1 : u ∈ σ₁ := (hT.1.2 u).mpr huS'
        have hv_not_σ1 : v ∉ σ₁ := fun h => hv_not ((hT.1.2 v).mp h)
        refine ⟨v :: σ₂, σ₃ ++ [v], insertAfter σ₁ u v, ?_⟩
        rw [← hS_ins]
        exact gnyz_obs2 hv_not hT (isOrderOn_insertAfter hT.1 huS' hv_not)
          (sublist_insertAfter σ₁ u v)
          (fun y hy => ⟨fun hvy => by
            have hyu : y ≠ u := fun heq => hO u v huv (heq ▸ hvy)
            exact before_asymm ((before_insertAfter_iff hT.1.1 hu_in_σ1 hv_not_σ1
              ((hT.1.2 y).mpr hy)).mpr (before_of_head? hT.1.1 hhead ((hT.1.2 y).mpr hy) hyu)),
            fun hyv => by
              have hyu : y = u := Finset.mem_singleton.mp
                (hu_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hy, hyv⟩)
              subst hyu
              exact before_asymm (before_insertAfter_self hT.1.1 hu_in_σ1 hv_not_σ1)⟩)

/-- Helper: any nonempty proper subset of a connected 2-regular graph has `NoTwoRegComp`. -/
lemma noTwoRegComp_of_conn_twoReg_erase [Fintype V] [DecidableEq V] {D : Digraph V}
    (h2reg : ∀ v : V, outDegS D Finset.univ v = 2 ∧ inDegS D Finset.univ v = 2)
    (hconn : ∀ u v : V, Relation.ReflTransGen D.undirAdj u v) (x : V) :
    NoTwoRegComp D (Finset.univ.erase x) := by
  intro C hC hCsub hclosed
  obtain ⟨c0, hc0⟩ := hC
  have hex_edge : ∃ v ∈ C, D.undirAdj v x := by
    have go : ∀ {u w : V}, Relation.ReflTransGen D.undirAdj u w →
        u ∈ C → w ∉ C → ∃ v ∈ C, D.undirAdj v x := by
      intro u w hreach
      induction hreach with
      | refl => intro hu hw; exact absurd hu hw
      | @tail p q _ hpq ih =>
        intro hu hq
        by_cases hp : p ∈ C
        · by_cases hqx : q = x
          · exact ⟨p, hp, hqx ▸ hpq⟩
          · exact absurd (hclosed p hp q (Finset.mem_erase.mpr ⟨hqx, Finset.mem_univ _⟩) hpq) hq
        · exact ih hu hp
    exact go (hconn c0 x) hc0 (fun hxC => (Finset.mem_erase.mp (hCsub hxC)).1 rfl)
  rcases hex_edge with ⟨v, hvC, hvx⟩
  refine ⟨v, hvC, ?_⟩
  rcases hvx with h | h
  · have hlt : outDegS D (Finset.univ.erase x) v < outDegS D Finset.univ v :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset_filter _ (Finset.erase_subset x _), fun heq => by
          have hm : x ∈ Finset.univ.filter (D.adj v) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [← heq] at hm; exact (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl⟩)
    have := (h2reg v).1; omega
  · have hlt : inDegS D (Finset.univ.erase x) v < inDegS D Finset.univ v :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset_filter _ (Finset.erase_subset x _), fun heq => by
          have hm : x ∈ Finset.univ.filter (fun u => D.adj u v) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          rw [← heq] at hm; exact (Finset.mem_erase.mp (Finset.mem_filter.mp hm).1).1 rfl⟩)
    have := (h2reg v).2; omega

/-- **GNYZ Lemma 2 (`arXiv:2501.06935v3`):** Every connected 2-regular oriented graph containing a
transitive triangle `{a₁ → a₂, a₁ → x, a₂ → x}` admits a good triple. -/
lemma gnyz_lemma2_transitive_triangle [Fintype V] [DecidableEq V] (D : Digraph V)
    (hO : D.IsOriented) (h2reg : ∀ v : V, outDegS D Finset.univ v = 2 ∧ inDegS D Finset.univ v = 2)
    (hconn : ∀ u v : V, Relation.ReflTransGen D.undirAdj u v)
    {a₁ a₂ x : V} (ha12 : D.adj a₁ a₂) (ha1x : D.adj a₁ x) (ha2x : D.adj a₂ x) :
    ∃ σ₁ σ₂ σ₃ : List V, IsGoodTripleOn D Finset.univ σ₁ σ₂ σ₃ := by
  have h1x : a₁ ≠ x := fun h => D.loopless x (h ▸ ha1x)
  have h2x : a₂ ≠ x := fun h => D.loopless x (h ▸ ha2x)
  have h12 : a₁ ≠ a₂ := fun h => D.loopless a₂ (h ▸ ha12)
  let S1 := Finset.univ.erase x
  let S2 := S1.erase a₁
  have hno_x := noTwoRegComp_of_conn_twoReg_erase h2reg hconn x
  have hΔ1 : ∀ u ∈ S1, totalDegS D S1 u ≤ 4 := fun u _ => by
    have := h2reg u
    have h1 : outDegS D S1 u ≤ outDegS D Finset.univ u :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    have h2 : inDegS D S1 u ≤ inDegS D Finset.univ u :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    unfold totalDegS; omega
  have hno2 : NoTwoRegComp D S2 := noTwoRegComp_erase hΔ1 hno_x a₁
  have hΔ2 : ∀ u ∈ S2, totalDegS D S2 u ≤ 4 := fun u _ => by
    have := h2reg u
    have h1 : outDegS D S2 u ≤ outDegS D Finset.univ u :=
      Finset.card_le_card (Finset.filter_subset_filter _ (fun _ _ => Finset.mem_univ _))
    have h2 : inDegS D S2 u ≤ inDegS D Finset.univ u :=
      Finset.card_le_card (Finset.filter_subset_filter _ (fun _ _ => Finset.mem_univ _))
    unfold totalDegS; omega
  have ha2_S2 : a₂ ∈ S2 := Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_erase.mpr ⟨h2x, Finset.mem_univ _⟩⟩
  have ha2_unb : outDegS D S2 a₂ ≤ 1 ∨ inDegS D S2 a₂ ≤ 1 := by
    have hlt : outDegS D S2 a₂ < outDegS D Finset.univ a₂ :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset_filter _ (fun _ _ => Finset.mem_univ _), fun heq => by
          have hm : x ∈ Finset.univ.filter (D.adj a₂) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2x⟩
          rw [← heq] at hm
          exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_filter.mp hm).1)).1 rfl⟩)
    have := (h2reg a₂).1; left; omega
  obtain ⟨σ1, σ2, σ3, hT2, hhead2, hlast2⟩ :=
    gnyz_lemma1_unbalanced D hO S2.card S2 rfl hΔ2 hno2 a₂ ha2_S2 ha2_unb
  have ha1_out_eq : ∀ y ∈ S2, D.adj a₁ y → y = a₂ := by
    intro y hy hay; by_contra hne
    have hsub : ({a₂, x, y} : Finset V) ⊆ Finset.univ.filter (D.adj a₁) := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha12⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1x⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hay⟩
    have hyx : y ≠ x := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hy)).1
    have hcard : ({a₂, x, y} : Finset V).card = 3 := by simp [h2x, Ne.symm hne, hyx.symm]
    have hle := Finset.card_le_card hsub
    have : (Finset.univ.filter (D.adj a₁)).card = 2 := (h2reg a₁).1
    omega
  have ha1_S1 : a₁ ∈ S1 := Finset.mem_erase.mpr ⟨h1x, Finset.mem_univ _⟩
  have hS1_eq : insert a₁ S2 = S1 := Finset.insert_erase ha1_S1
  have ha1_not_S2 : a₁ ∉ S2 := Finset.notMem_erase a₁ S1
  have ha2_in_σ2 : a₂ ∈ σ2 := (hT2.2.1.2 a₂).mpr ha2_S2
  have ha1_not_σ2 : a₁ ∉ σ2 := fun h => ha1_not_S2 ((hT2.2.1.2 a₁).mp h)
  have hT1 : IsVTripleOn D S1 a₁ (a₁ :: σ1) (σ3 ++ [a₁]) (insertBefore σ2 a₂ a₁) := by
    rw [← hS1_eq]
    exact gnyz_obs2 ha1_not_S2 (isGoodTripleOn_swap12 hT2)
      (isOrderOn_insertBefore hT2.2.1 ha2_S2 ha1_not_S2) (sublist_insertBefore σ2 a₂ a₁)
      (fun y hy => ⟨fun h1y => by
        rw [ha1_out_eq y hy h1y]
        exact before_asymm (before_insertBefore_self hT2.2.1.1 ha2_in_σ2 ha1_not_σ2),
        fun hy1 => by
          have hya2 : y ≠ a₂ := fun heq => hO a₁ a₂ ha12 (heq ▸ hy1)
          exact before_asymm ((before_insertBefore_iff hT2.2.1.1 ha2_in_σ2 ha1_not_σ2
            ((hT2.2.1.2 y).mpr hy)).mpr (before_of_getLast? hT2.2.1.1 hlast2 ((hT2.2.1.2 y).mpr hy) hya2))⟩)
  have hx_in_eq : ∀ y ∈ S1, D.adj y x → y = a₁ ∨ y = a₂ := by
    intro y hy hyx; by_contra hn; push Not at hn
    have hsub : ({a₁, a₂, y} : Finset V) ⊆ Finset.univ.filter (fun u => D.adj u x) := fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1x⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2x⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩
    have hcard : ({a₁, a₂, y} : Finset V).card = 3 := by simp [h12, hn.1.symm, hn.2.symm]
    have hle := Finset.card_le_card hsub
    have := (h2reg x).2; unfold inDegS at this; omega
  have hx_not_S1 : x ∉ S1 := Finset.notMem_erase x Finset.univ
  have ha2_in_a1σ1 : a₂ ∈ a₁ :: σ1 := List.mem_cons_of_mem _ ((hT2.1.2 a₂).mpr ha2_S2)
  have hx_not_a1σ1 : x ∉ a₁ :: σ1 := fun h => hx_not_S1 ((hT1.1.1.2 x).mp h)
  have hπ := gnyz_obs2 hx_not_S1 hT1.1
    (isOrderOn_insertAfter hT1.1.1 (Finset.mem_erase.mpr ⟨h2x, Finset.mem_univ _⟩) hx_not_S1)
    (sublist_insertAfter (a₁ :: σ1) a₂ x)
    (fun y hy => ⟨fun hxy => by
      have hya1 : y ≠ a₁ := fun heq => hO a₁ x ha1x (heq ▸ hxy)
      have hya2 : y ≠ a₂ := fun heq => hO a₂ x ha2x (heq ▸ hxy)
      have hy_σ1 : y ∈ σ1 := (List.mem_cons.mp ((hT1.1.1.2 y).mpr hy)).resolve_left hya1
      have hbef : Before (a₁ :: σ1) a₂ y := by
        have h1' : Before σ1 a₂ y := before_of_head? hT2.1.1 hhead2 hy_σ1 hya2
        exact ⟨List.mem_cons_of_mem _ h1'.1, List.mem_cons_of_mem _ h1'.2.1, by
          simp only [List.idxOf_cons_ne _ h12, List.idxOf_cons_ne _ hya1.symm]
          exact Nat.succ_lt_succ h1'.2.2⟩
      exact before_asymm ((before_insertAfter_iff hT1.1.1.1 ha2_in_a1σ1 hx_not_a1σ1
        ((hT1.1.1.2 y).mpr hy)).mpr hbef),
      fun hyx => by
        rcases hx_in_eq y hy hyx with heqy | heqy
        · subst y
          have h12_bef : Before (a₁ :: σ1) a₁ a₂ :=
            before_cons_left (fun h => ha1_not_S2 ((hT2.1.2 _).mp h)) ((hT2.1.2 a₂).mpr ha2_S2)
          have h12' := before_of_sublist (sublist_insertAfter (a₁ :: σ1) a₂ x)
            (nodup_insertAfter hT1.1.1.1 hx_not_a1σ1) h12_bef
          exact before_asymm (before_trans h12' (before_insertAfter_self hT1.1.1.1 ha2_in_a1σ1 hx_not_a1σ1))
        · subst y
          exact before_asymm (before_insertAfter_self hT1.1.1.1 ha2_in_a1σ1 hx_not_a1σ1)⟩)
  rw [Finset.insert_erase (Finset.mem_univ x)] at hπ
  exact ⟨_, _, _, hπ.1⟩

/-- Anti-directed path in `D[S]` (alternating arc directions along a duplicate-free list). -/
def IsAntiDirPath (D : Digraph V) (S : Finset V) (p : List V) : Prop :=
  p.Nodup ∧ (∀ x ∈ p, x ∈ S) ∧
  (∀ i : ℕ, (hi : i + 1 < p.length) →
    D.adj (p[i]'(by omega)) (p[i + 1]'hi) ∨ D.adj (p[i + 1]'hi) (p[i]'(by omega))) ∧
  (∀ i : ℕ, (hi : i + 2 < p.length) →
    (D.adj (p[i]'(by omega)) (p[i + 1]'(by omega)) → D.adj (p[i + 2]'hi) (p[i + 1]'(by omega))) ∧
    (D.adj (p[i + 1]'(by omega)) (p[i]'(by omega)) → D.adj (p[i + 1]'(by omega)) (p[i + 2]'hi)))

lemma isAntiDirPath_rev {D : Digraph V} {S : Finset V} {p : List V} (h : IsAntiDirPath D S p) :
    IsAntiDirPath D.rev S p :=
  ⟨h.1, h.2.1, fun i hi => (h.2.2.1 i hi).symm, fun i hi => ⟨(h.2.2.2 i hi).2, (h.2.2.2 i hi).1⟩⟩

/-- **GNYZ Lemma 3 (`arXiv:2501.06935v3`):** Extending a good `x_ℓ`-triple along an anti-directed
path `p = x₁ x₂ ... x_ℓ` (`ℓ ≥ 3`) inside `D[S]` (a subdigraph of a 2-regular oriented graph `D`)
preserving any chosen `π* ∈ {π₁, π₂}` as a sublist of `σ₁` (resp. `σ₂`). -/
lemma gnyz_lemma3_antidir_path [Fintype V] [DecidableEq V] (D : Digraph V) (hO : D.IsOriented)
    (h2reg : ∀ v : V, outDegS D Finset.univ v = 2 ∧ inDegS D Finset.univ v = 2) :
    ∀ (m : ℕ) (S : Finset V) (p : List V) (hm : p.length = m) (h3 : 3 ≤ m),
      IsAntiDirPath D S p →
      ∀ (x1 xl : V), p.head? = some x1 → p.getLast? = some xl →
      ((D.adj x1 (p[1]'(by omega)) ∧ ∀ y ∈ S, D.adj x1 y → y = p[1]'(by omega)) ∨
       (D.adj (p[1]'(by omega)) x1 ∧ ∀ y ∈ S, D.adj y x1 → y = p[1]'(by omega))) →
      ∀ (π1 π2 π3 : List V), IsVTripleOn D ((S \ p.toFinset) ∪ {xl}) xl π1 π2 π3 →
      ∀ (πStar : List V), (πStar = π1 ∨ πStar = π2) →
      (∃ σ1 σ2 σ3 : List V, IsVTripleOn D S x1 σ1 σ2 σ3 ∧ List.Sublist πStar σ1) ∧
      (∃ σ1 σ2 σ3 : List V, IsVTripleOn D S x1 σ1 σ2 σ3 ∧ List.Sublist πStar σ2) := by
  suffices hall : ∀ (m : ℕ) (D : Digraph V) (_ : D.IsOriented)
      (_ : ∀ v : V, outDegS D Finset.univ v = 2 ∧ inDegS D Finset.univ v = 2)
      (S : Finset V) (p : List V) (hm : p.length = m) (h3 : 3 ≤ m), IsAntiDirPath D S p →
      ∀ (x1 xl : V), p.head? = some x1 → p.getLast? = some xl →
      ((D.adj x1 (p[1]'(by omega)) ∧ ∀ y ∈ S, D.adj x1 y → y = p[1]'(by omega)) ∨
       (D.adj (p[1]'(by omega)) x1 ∧ ∀ y ∈ S, D.adj y x1 → y = p[1]'(by omega))) →
      ∀ (π1 π2 π3 : List V), IsVTripleOn D ((S \ p.toFinset) ∪ {xl}) xl π1 π2 π3 →
      ∀ (πStar : List V), (πStar = π1 ∨ πStar = π2) →
      (∃ σ1 σ2 σ3 : List V, IsVTripleOn D S x1 σ1 σ2 σ3 ∧ List.Sublist πStar σ1) ∧
      (∃ σ1 σ2 σ3 : List V, IsVTripleOn D S x1 σ1 σ2 σ3 ∧ List.Sublist πStar σ2) from
    fun m S p hm h3 hp x1 xl hh hl hend π1 π2 π3 hT πStar hS =>
      hall m D hO h2reg S p hm h3 hp x1 xl hh hl hend π1 π2 π3 hT πStar hS
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro D hO h2reg S p hm h3 hp x1 xl hh hl hend π1 π2 π3 hT πStar hStar
    suffices hdir : ∀ (D : Digraph V) (_ : D.IsOriented)
        (_ : ∀ v : V, outDegS D Finset.univ v = 2 ∧ inDegS D Finset.univ v = 2)
        (_ : IsAntiDirPath D S p)
        (_ : D.adj x1 (p[1]'(by omega)) ∧ ∀ y ∈ S, D.adj x1 y → y = p[1]'(by omega))
        (π1 π2 π3 : List V) (_ : IsVTripleOn D ((S \ p.toFinset) ∪ {xl}) xl π1 π2 π3)
        (πStar : List V) (_ : πStar = π1 ∨ πStar = π2),
        (∃ σ1 σ2 σ3 : List V, IsVTripleOn D S x1 σ1 σ2 σ3 ∧ List.Sublist πStar σ1) ∧
        (∃ σ1 σ2 σ3 : List V, IsVTripleOn D S x1 σ1 σ2 σ3 ∧ List.Sublist πStar σ2) by
      rcases hend with hout | hin
      · exact hdir D hO h2reg hp hout π1 π2 π3 hT πStar hStar
      · have h2r : ∀ v : V, outDegS D.rev Finset.univ v = 2 ∧ inDegS D.rev Finset.univ v = 2 :=
          fun v => ⟨(h2reg v).2, (h2reg v).1⟩
        have hS' : πStar.reverse = π2.reverse ∨ πStar.reverse = π1.reverse :=
          hStar.symm.imp (congrArg List.reverse) (congrArg List.reverse)
        obtain ⟨⟨s1, s2, s3, hsT, hsSub⟩, ⟨t1, t2, t3, htT, htSub⟩⟩ :=
          hdir D.rev (Digraph.rev_isOriented hO) h2r (isAntiDirPath_rev hp) hin
            π2.reverse π1.reverse π3.reverse (isVTripleOn_rev hT) πStar.reverse hS'
        exact ⟨⟨t2.reverse, t1.reverse, t3.reverse, isVTripleOn_rev htT,
                by simpa using List.reverse_sublist.mpr htSub⟩,
               ⟨s2.reverse, s1.reverse, s3.reverse, isVTripleOn_rev hsT,
                by simpa using List.reverse_sublist.mpr hsSub⟩⟩
    intro D hO h2reg hp ⟨hx1x2, hout⟩ π1 π2 π3 hT πStar hStar
    rcases hp with ⟨hp_nd, hp_mem, hp_edge, hp_alt⟩
    let x2 : V := p[1]'(by omega)
    have hp0 : p[0]'(by omega) = x1 := by
      have := List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega : 0 < p.length))
      rw [hh] at this; simpa [List.head_eq_getElem] using (Option.some.inj this).symm
    have hx1_S : x1 ∈ S := hp_mem x1 (hp0 ▸ List.getElem_mem (by omega))
    have hx2_S : x2 ∈ S := hp_mem x2 (List.getElem_mem (by omega))
    have hx1x2_ne : x1 ≠ x2 := fun h => D.loopless x2 (by rw [h] at hx1x2; exact hx1x2)
    have hx2_in_x1 : D.adj (p[2]'(by omega)) x2 := (hp_alt 0 (by omega)).1 (hp0.symm ▸ hx1x2)
    have hp2_ne_x1 : p[2]'(by omega) ≠ x1 := fun h => by
      have hsub := (List.nodup_iff_injective_get.mp hp_nd)
        (a₁ := ⟨2, by omega⟩) (a₂ := ⟨0, by omega⟩) (by simpa [List.get_eq_getElem, hp0] using h)
      have hv : (2 : ℕ) = 0 := congrArg Fin.val hsub
      omega
    -- `N⁻_D(x2) = {x1, p[2]}` since `d⁻_D(x2) = 2`!
    have hx2_in_eq : ∀ y : V, D.adj y x2 → y = x1 ∨ y = p[2]'(by omega) := by
      intro y hy; by_contra hn; push Not at hn
      have hsub : ({x1, p[2]'(by omega), y} : Finset V) ⊆ Finset.univ.filter (fun u => D.adj u x2) :=
        fun z hz => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx1x2⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx2_in_x1⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩
      have hcard : ({x1, p[2]'(by omega), y} : Finset V).card = 3 := by
        simp [hp2_ne_x1.symm, hn.1.symm, hn.2.symm]
      have hle := Finset.card_le_card hsub
      have := (h2reg x2).2; unfold inDegS at this; omega
    by_cases hm3 : m = 3
    · -- Base case `p = [x1, x2, x3]`, `A(p) = {x1 → x2, x3 → x2}`!
      let x3 : V := p[2]'(by omega)
      have hx3_eq : x3 = xl := by
        have := List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega : 0 < p.length))
        rw [hl] at this
        have hlast_e : p[p.length - 1]'(by omega) = xl := by
          simpa [List.getLast_eq_getElem] using (Option.some.inj this).symm
        simpa [x3, show p.length - 1 = 2 by omega] using hlast_e
      have hS'_eq : (S \ p.toFinset) ∪ {xl} = (S.erase x1).erase x2 := by
        have hp_eq : p = [x1, x2, x3] := List.ext_getElem (by simp; omega) fun i hi _ => by
          match i with
          | 0 => exact hp0
          | 1 => rfl
          | 2 => rfl
        have hx3_S : x3 ∈ S := hp_mem x3 (List.getElem_mem (by omega))
        have hx3_ne_x2 : x3 ≠ x2 := fun h => D.loopless x2 (h ▸ hx2_in_x1)
        ext y
        simp only [hp_eq, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          Finset.mem_erase, hx3_eq]
        constructor
        · rintro (⟨hyS, hny⟩ | rfl)
          · push Not at hny; exact ⟨hny.2.1, hny.1, hyS⟩
          · exact ⟨hx3_eq ▸ hx3_ne_x2, hx3_eq ▸ hp2_ne_x1, hx3_eq ▸ hx3_S⟩
        · rintro ⟨hy2, hy1, hyS⟩
          by_cases hy3 : y = xl
          · exact Or.inr hy3
          · exact Or.inl ⟨hyS, by simp [hy1, hy2, hy3]⟩
      rw [hS'_eq] at hT
      let S' := (S.erase x1).erase x2
      have hS1_eq : insert x2 S' = S.erase x1 :=
        Finset.insert_erase (Finset.mem_erase.mpr ⟨hx1x2_ne.symm, hx2_S⟩)
      have hS_eq : insert x1 (S.erase x1) = S := Finset.insert_erase hx1_S
      have hx2_not_S' : x2 ∉ S' := Finset.notMem_erase x2 _
      have hx1_not_S1 : x1 ∉ S.erase x1 := Finset.notMem_erase x1 _
      have hx1_not_S' : x1 ∉ S' := fun h => hx1_not_S1 (Finset.mem_of_mem_erase h)
      have hx3_S' : xl ∈ S' := by
        have hx3_S : x3 ∈ S := hp_mem x3 (List.getElem_mem (by omega))
        have hx3_ne_x2 : x3 ≠ x2 := fun h => D.loopless x2 (h ▸ hx2_in_x1)
        exact Finset.mem_erase.mpr ⟨hx3_eq ▸ hx3_ne_x2, Finset.mem_erase.mpr ⟨hx3_eq ▸ hp2_ne_x1, hx3_eq ▸ hx3_S⟩⟩
      rcases hT with ⟨⟨h1, h2, h3o, hxor⟩, hhead, hlast⟩
      have hxl_in_π1 : xl ∈ π1 := (h1.2 xl).mpr hx3_S'
      have hx2_not_π1 : x2 ∉ π1 := fun h => hx2_not_S' ((h1.2 x2).mp h)
      let π1x2 : List V := insertAfter π1 xl x2
      have hπ1x2_ord : IsOrderOn (S.erase x1) π1x2 := by
        rw [← hS1_eq]; exact isOrderOn_insertAfter h1 hx3_S' hx2_not_S'
      have hx2_in_S1 : x2 ∈ S.erase x1 := Finset.mem_erase.mpr ⟨hx1x2_ne.symm, hx2_S⟩
      have hπ1_sub_π1x2 : List.Sublist π1 π1x2 := sublist_insertAfter π1 xl x2
      -- Helper: `π1x2` has zero backward arcs incident with `x2` inside `S.erase x1`.
      have hno_x2_π1x2 : ∀ y ∈ S', (D.adj x2 y → ¬ Before π1x2 y x2) ∧ (D.adj y x2 → ¬ Before π1x2 x2 y) := by
        intro y hy
        refine ⟨fun hx2y => ?_, fun hyx2 => ?_⟩
        · have hyxl : y ≠ xl := fun heq => hO x3 x2 hx2_in_x1 (by rw [hx3_eq]; exact heq ▸ hx2y)
          exact before_asymm ((before_insertAfter_iff h1.1 hxl_in_π1 hx2_not_π1
            ((h1.2 y).mpr hy)).mpr (before_of_head? h1.1 hhead ((h1.2 y).mpr hy) hyxl))
        · rcases hx2_in_eq y hyx2 with rfl | h
          · exact absurd hy hx1_not_S'
          · rw [show p[2]'(by omega) = xl from hx3_eq] at h; subst h
            exact before_asymm (before_insertAfter_self h1.1 hxl_in_π1 hx2_not_π1)
      -- Construct `T'` and `T''` from GNYZ Lemma 3 Claim A using `gnyz_obs2` twice!
      -- `T'  = (x1 :: π1x2, x2 :: (π2 ++ [x1]), (π3 ++ [x1]) ++ [x2])` — check Claim A carefully:
      -- Exact Claim A:
      --   `T'  = (x1 :: π1x2, (x2 :: π2) ++ [x1], (π3 ++ [x1]) ++ [x2])`
      --   `T'' = (x1 :: (x2 :: π1), (π1x2 ++ [x1]), (π3 ++ [x1]) ++ [x2])` — wait, verify `T'`, `T''`!
      -- On `T' = (x1 :: π1x2, x2 :: π2 ++ [x1], π3 ++ [x1, x2])`:
      --   - `π1x2` has NO backward arcs at `x2`; `x1` first in `σ1` → `in(x1)` backward in `σ1`.
      --   - `x2 :: π2 ++ [x1]`: `x2` before `S'`, `x1` after `x2` and `S'` → `in(x2) ∪ out(x1)` backward!
      --   - `π3 ++ [x1, x2]`: `x1` after `S'`, `x2` after `S'` and `x1` → `out(x2)` backward!
      -- On `T'' = (x1 :: x2 :: π1, π1x2 ++ [x1], π3 ++ [x1, x2])`:
      --   - `x1 :: x2 :: π1`: `in(x1) ∪ in(x2)` backward! (since `x1 → x2` is forward)
      --   - `π1x2 ++ [x1]`: `out(x1)` backward! (no backward at `x2` in `π1x2`)
      --   - `π3 ++ [x1, x2]`: `out(x2)` backward!
      -- Let's verify `T'`, `T''` directly — 10 lines each!
      have hπ1_iff : ∀ a ∈ S', ∀ b ∈ S', Before π1x2 b a ↔ Before π1 b a := fun a ha b hb =>
        ⟨fun hbef => by
          by_contra hnb
          have hab : a ≠ b := fun h => hbef.2.2.ne (by rw [h])
          exact before_asymm (before_of_sublist hπ1_sub_π1x2 hπ1x2_ord.1
            ((before_total h1.1 ((h1.2 a).mpr ha) ((h1.2 b).mpr hb) hab).resolve_right hnb)) hbef,
         before_of_sublist hπ1_sub_π1x2 hπ1x2_ord.1⟩
      have hT'_good : IsVTripleOn D S x1 (x1 :: π1x2) (x2 :: π2 ++ [x1]) (π3 ++ [x1, x2]) := by
        have ho1 : IsOrderOn S (x1 :: π1x2) := by rw [← hS_eq]; exact isOrderOn_cons hπ1x2_ord hx1_not_S1
        have ho2 : IsOrderOn S (x2 :: π2 ++ [x1]) := by
          rw [← hS_eq, show (x2 :: π2 ++ [x1]) = (x2 :: π2) ++ [x1] by simp]
          exact isOrderOn_concat (by rw [← hS1_eq]; exact isOrderOn_cons h2 hx2_not_S') hx1_not_S1
        have ho3 : IsOrderOn S (π3 ++ [x1, x2]) := by
          have : S = insert x2 (insert x1 S') := by
            ext y; simp only [S', Finset.mem_insert, Finset.mem_erase]
            constructor
            · intro hy; by_cases h1y : y = x1; · exact Or.inr (Or.inl h1y)
              by_cases h2y : y = x2; · exact Or.inl h2y
              exact Or.inr (Or.inr ⟨h2y, h1y, hy⟩)
            · rintro (rfl | rfl | ⟨_, _, hy⟩) <;> assumption
          rw [this, show π3 ++ [x1, x2] = (π3 ++ [x1]) ++ [x2] by simp]
          have h1o : IsOrderOn (insert x1 S') (π3 ++ [x1]) := isOrderOn_concat h3o hx1_not_S'
          exact isOrderOn_concat h1o (by simp [hx1x2_ne.symm, hx2_not_S'])
        have hmemS : ∀ y ∈ S, y = x1 ∨ y = x2 ∨ y ∈ S' := fun y hy => by
          by_cases h1y : y = x1; · exact Or.inl h1y
          by_cases h2y : y = x2; · exact Or.inr (Or.inl h2y)
          exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨h2y, Finset.mem_erase.mpr ⟨h1y, hy⟩⟩))
        have hidx_eq : ∀ (σ : List V) (a b : V), a ∈ σ → b ∈ σ →
            (Before (σ ++ [x1, x2]) b a ↔ Before σ b a) := fun σ a b ha hb => by
          simp [Before, List.idxOf_append_of_mem ha, List.idxOf_append_of_mem hb, ha, hb]
        have hidx_cons : ∀ (σ : List V) (z a b : V), a ∈ σ → b ∈ σ → z ∉ σ →
            (Before (z :: σ) b a ↔ Before σ b a) := fun σ z a b ha hb hz => by
          have h1' : a ≠ z := fun h => hz (h ▸ ha); have h2' : b ≠ z := fun h => hz (h ▸ hb)
          simp [Before, List.idxOf_cons_ne _ h1'.symm, List.idxOf_cons_ne _ h2'.symm, ha, hb]
        have hidx_cat : ∀ (σ : List V) (z a b : V), a ∈ σ → b ∈ σ →
            (Before (σ ++ [z]) b a ↔ Before σ b a) := fun σ z a b ha hb => by
          simp [Before, List.idxOf_append_of_mem ha, List.idxOf_append_of_mem hb, ha, hb]
        refine ⟨⟨ho1, ho2, ho3, fun u hu w hw huw => ?_⟩, rfl, by exact List.getLast?_concat⟩
        have hx1_not_π2 : x1 ∉ π2 := fun h => hx1_not_S' ((h2.2 x1).mp h)
        have hx2_not_π2 : x2 ∉ π2 := fun h => hx2_not_S' ((h2.2 x2).mp h)
        have hx1_not_π3 : x1 ∉ π3 := fun h => hx1_not_S' ((h3o.2 x1).mp h)
        have hx2_not_π3 : x2 ∉ π3 := fun h => hx2_not_S' ((h3o.2 x2).mp h)
        rcases hmemS u hu with hu1 | hu2 | hu' <;> rcases hmemS w hw with hw1 | hw2 | hw'
        · rw [hu1, hw1] at huw; exact absurd huw (D.loopless _)
        · rw [hu1, hw2] -- `x1 → x2`: backward ONLY in `σ2 = (x2 :: π2) ++ [x1]`!
          refine Or.inr (Or.inl ⟨before_asymm (before_cons_left (fun h => hx1_not_S1 ((hπ1x2_ord.2 _).mp h))
              ((hπ1x2_ord.2 x2).mpr hx2_in_S1)), ?_, ?_⟩)
          · exact before_concat_right (by simp [hx1x2_ne, hx1_not_π2]) (List.mem_cons_self ..)
          · have h12' : Before (π3 ++ [x1, x2]) x1 x2 := by
              refine ⟨by simp, by simp, ?_⟩
              rw [List.idxOf_append_of_notMem hx1_not_π3, List.idxOf_append_of_notMem hx2_not_π3]
              simp [hx1x2_ne]
            exact before_asymm h12'
        · rw [hu1] at huw; exact absurd (hout w hw huw) (fun h => (Finset.mem_erase.mp hw').1 h)
        · rw [hu2, hw1] at huw; exact absurd huw (hO x1 x2 hx1x2)
        · rw [hu2, hw2] at huw; exact absurd huw (D.loopless _)
        · rw [hu2] at huw ⊢ -- `x2 → w` (`w ∈ S'`): backward ONLY in `σ3 = π3 ++ [x1, x2]`!
          have hwm1 : w ∈ π1x2 := (hπ1x2_ord.2 w).mpr (Finset.mem_of_mem_erase hw')
          refine Or.inr (Or.inr ⟨fun h => (hno_x2_π1x2 w hw').1 huw
              ((hidx_cons π1x2 x1 x2 w ((hπ1x2_ord.2 x2).mpr hx2_in_S1) hwm1
                (fun h' => hx1_not_S1 ((hπ1x2_ord.2 _).mp h'))).mp h),
            ?_, ?_⟩)
          · have hbef : Before (x2 :: π2 ++ [x1]) x2 w := by
              rw [show x2 :: π2 ++ [x1] = (x2 :: π2) ++ [x1] by simp]
              exact before_of_sublist (List.sublist_append_left _ _)
                (by rw [show (x2 :: π2) ++ [x1] = x2 :: π2 ++ [x1] by simp]; exact ho2.1)
                (before_cons_left hx2_not_π2 ((h2.2 w).mpr hw'))
            exact before_asymm hbef
          · rw [show π3 ++ [x1, x2] = (π3 ++ [x1]) ++ [x2] by simp]
            exact before_concat_right (by simp [hx2_not_π3, hx1x2_ne.symm])
              (List.mem_append_left _ ((h3o.2 w).mpr hw'))
        · rw [hw1] -- `u → x1` (`u ∈ S'`): backward ONLY in `σ1 = x1 :: π1x2`!
          refine Or.inl ⟨before_cons_left (fun h => hx1_not_S1 ((hπ1x2_ord.2 _).mp h))
              ((hπ1x2_ord.2 u).mpr (Finset.mem_of_mem_erase hu')), ?_, ?_⟩
          · rw [show x2 :: π2 ++ [x1] = (x2 :: π2) ++ [x1] by simp]
            exact before_asymm (before_concat_right (by simp [hx1x2_ne, hx1_not_π2])
              (List.mem_cons_of_mem _ ((h2.2 u).mpr hu')))
          · have hbef : Before (π3 ++ [x1, x2]) u x1 := by
              refine ⟨List.mem_append_left _ ((h3o.2 u).mpr hu'), by simp, ?_⟩
              rw [List.idxOf_append_of_mem ((h3o.2 u).mpr hu'),
                  List.idxOf_append_of_notMem hx1_not_π3]
              have := List.idxOf_lt_length_of_mem ((h3o.2 u).mpr hu')
              simp; omega
            exact before_asymm hbef
        · rw [hw2] at huw ⊢ -- `u → x2` (`u ∈ S'`): backward ONLY in `σ2 = x2 :: π2 ++ [x1]`!
          refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
          · have hnb := (hno_x2_π1x2 u hu').2 huw
            intro h
            exact hnb ((hidx_cons π1x2 x1 u x2 ((hπ1x2_ord.2 u).mpr (Finset.mem_of_mem_erase hu'))
              ((hπ1x2_ord.2 x2).mpr hx2_in_S1) (fun h' => hx1_not_S1 ((hπ1x2_ord.2 _).mp h'))).mp h)
          · rw [show x2 :: π2 ++ [x1] = (x2 :: π2) ++ [x1] by simp]
            exact (hidx_cat (x2 :: π2) x1 u x2 (List.mem_cons_of_mem _ ((h2.2 u).mpr hu'))
              (List.mem_cons_self ..)).mpr (before_cons_left hx2_not_π2 ((h2.2 u).mpr hu'))
          · rw [show π3 ++ [x1, x2] = (π3 ++ [x1]) ++ [x2] by simp]
            exact before_asymm (before_concat_right (by simp [hx2_not_π3, hx1x2_ne.symm])
              (List.mem_append_left _ ((h3o.2 u).mpr hu')))
        · -- `u → w` in `S'`: reduces to `hxor`!
          rw [hidx_cons π1x2 x1 u w ((hπ1x2_ord.2 u).mpr (Finset.mem_of_mem_erase hu'))
              ((hπ1x2_ord.2 w).mpr (Finset.mem_of_mem_erase hw'))
              (fun h => hx1_not_S1 ((hπ1x2_ord.2 _).mp h)),
              hπ1_iff u hu' w hw',
              show x2 :: π2 ++ [x1] = (x2 :: π2) ++ [x1] by simp,
              hidx_cat (x2 :: π2) x1 u w (List.mem_cons_of_mem _ ((h2.2 u).mpr hu'))
                (List.mem_cons_of_mem _ ((h2.2 w).mpr hw')),
              hidx_cons π2 x2 u w ((h2.2 u).mpr hu') ((h2.2 w).mpr hw') hx2_not_π2,
              hidx_eq π3 u w ((h3o.2 u).mpr hu') ((h3o.2 w).mpr hw')]
          exact hxor u hu' w hw' huw
      have hT''_good : IsVTripleOn D S x1 (x1 :: x2 :: π2) (π1x2 ++ [x1]) (π3 ++ [x1, x2]) := by
        have hx1_not_π1 : x1 ∉ π1 := fun h => hx1_not_S' ((h1.2 x1).mp h)
        have hx1_not_π2 : x1 ∉ π2 := fun h => hx1_not_S' ((h2.2 x1).mp h)
        have hx2_not_π2 : x2 ∉ π2 := fun h => hx2_not_S' ((h2.2 x2).mp h)
        have hx1_not_π3 : x1 ∉ π3 := fun h => hx1_not_S' ((h3o.2 x1).mp h)
        have hx2_not_π3 : x2 ∉ π3 := fun h => hx2_not_S' ((h3o.2 x2).mp h)
        have ho1 : IsOrderOn S (x1 :: x2 :: π2) := by
          rw [← hS_eq, ← hS1_eq]
          exact isOrderOn_cons (isOrderOn_cons h2 hx2_not_S') (by rw [hS1_eq]; exact hx1_not_S1)
        have ho2 : IsOrderOn S (π1x2 ++ [x1]) := by
          rw [← hS_eq]; exact isOrderOn_concat hπ1x2_ord hx1_not_S1
        have ho3 : IsOrderOn S (π3 ++ [x1, x2]) := hT'_good.1.2.2.1
        have hmemS : ∀ y ∈ S, y = x1 ∨ y = x2 ∨ y ∈ S' := fun y hy => by
          by_cases h1y : y = x1; · exact Or.inl h1y
          by_cases h2y : y = x2; · exact Or.inr (Or.inl h2y)
          exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨h2y, Finset.mem_erase.mpr ⟨h1y, hy⟩⟩))
        have hidx_eq : ∀ (σ : List V) (a b : V), a ∈ σ → b ∈ σ →
            (Before (σ ++ [x1, x2]) b a ↔ Before σ b a) := fun σ a b ha hb => by
          simp [Before, List.idxOf_append_of_mem ha, List.idxOf_append_of_mem hb, ha, hb]
        have hidx_cons : ∀ (σ : List V) (z a b : V), a ∈ σ → b ∈ σ → z ∉ σ →
            (Before (z :: σ) b a ↔ Before σ b a) := fun σ z a b ha hb hz => by
          have h1' : a ≠ z := fun h => hz (h ▸ ha); have h2' : b ≠ z := fun h => hz (h ▸ hb)
          simp [Before, List.idxOf_cons_ne _ h1'.symm, List.idxOf_cons_ne _ h2'.symm, ha, hb]
        have hidx_cat : ∀ (σ : List V) (z a b : V), a ∈ σ → b ∈ σ →
            (Before (σ ++ [z]) b a ↔ Before σ b a) := fun σ z a b ha hb => by
          simp [Before, List.idxOf_append_of_mem ha, List.idxOf_append_of_mem hb, ha, hb]
        refine ⟨⟨ho1, ho2, ho3, fun u hu w hw huw => ?_⟩, rfl, by simp⟩
        rcases hmemS u hu with hu1 | hu2 | hu' <;> rcases hmemS w hw with hw1 | hw2 | hw'
        · rw [hu1, hw1] at huw; exact absurd huw (D.loopless _)
        · rw [hu1, hw2] -- `x1 → x2`: backward ONLY in `σ2 = π1x2 ++ [x1]`!
          refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
          · exact before_asymm (before_cons_left (by simp [hx1x2_ne, hx1_not_π2]) (List.mem_cons_self ..))
          · exact before_concat_right (fun h => hx1_not_S1 ((hπ1x2_ord.2 _).mp h))
              ((hπ1x2_ord.2 x2).mpr hx2_in_S1)
          · refine before_asymm ⟨by simp, by simp, ?_⟩
            rw [List.idxOf_append_of_notMem hx1_not_π3, List.idxOf_append_of_notMem hx2_not_π3]
            simp [hx1x2_ne]
        · rw [hu1] at huw; exact absurd (hout w hw huw) (fun h => (Finset.mem_erase.mp hw').1 h)
        · rw [hu2, hw1] at huw; exact absurd huw (hO x1 x2 hx1x2)
        · rw [hu2, hw2] at huw; exact absurd huw (D.loopless _)
        · rw [hu2] at huw ⊢ -- `x2 → w` (`w ∈ S'`): backward ONLY in `σ3 = π3 ++ [x1, x2]`!
          refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
          · exact before_asymm ((hidx_cons (x2 :: π2) x1 w x2
              (List.mem_cons_of_mem _ ((h2.2 w).mpr hw')) (List.mem_cons_self ..)
              (by simp [hx1x2_ne, hx1_not_π2])).mpr
              (before_cons_left hx2_not_π2 ((h2.2 w).mpr hw')))
          · intro h
            exact (hno_x2_π1x2 w hw').1 huw ((hidx_cat π1x2 x1 x2 w
              ((hπ1x2_ord.2 x2).mpr hx2_in_S1) ((hπ1x2_ord.2 w).mpr (Finset.mem_of_mem_erase hw'))).mp h)
          · rw [show π3 ++ [x1, x2] = (π3 ++ [x1]) ++ [x2] by simp]
            exact before_concat_right (by simp [hx2_not_π3, hx1x2_ne.symm])
              (List.mem_append_left _ ((h3o.2 w).mpr hw'))
        · rw [hw1] -- `u → x1` (`u ∈ S'`): backward ONLY in `σ1 = x1 :: x2 :: π2`!
          refine Or.inl ⟨before_cons_left (by simp [hx1x2_ne, hx1_not_π2])
              (List.mem_cons_of_mem _ ((h2.2 u).mpr hu')), ?_, ?_⟩
          · exact before_asymm (before_concat_right (fun h => hx1_not_S1 ((hπ1x2_ord.2 _).mp h))
              ((hπ1x2_ord.2 u).mpr (Finset.mem_of_mem_erase hu')))
          · refine before_asymm ⟨List.mem_append_left _ ((h3o.2 u).mpr hu'), by simp, ?_⟩
            rw [List.idxOf_append_of_mem ((h3o.2 u).mpr hu'),
                List.idxOf_append_of_notMem hx1_not_π3]
            have := List.idxOf_lt_length_of_mem ((h3o.2 u).mpr hu')
            simp; omega
        · rw [hw2] at huw ⊢ -- `u → x2` (`u ∈ S'`): backward ONLY in `σ1 = x1 :: x2 :: π2`!
          refine Or.inl ⟨?_, ?_, ?_⟩
          · exact (hidx_cons (x2 :: π2) x1 u x2 (List.mem_cons_of_mem _ ((h2.2 u).mpr hu'))
              (List.mem_cons_self ..) (by simp [hx1x2_ne, hx1_not_π2])).mpr
              (before_cons_left hx2_not_π2 ((h2.2 u).mpr hu'))
          · intro h
            exact (hno_x2_π1x2 u hu').2 huw ((hidx_cat π1x2 x1 u x2
              ((hπ1x2_ord.2 u).mpr (Finset.mem_of_mem_erase hu'))
              ((hπ1x2_ord.2 x2).mpr hx2_in_S1)).mp h)
          · rw [show π3 ++ [x1, x2] = (π3 ++ [x1]) ++ [x2] by simp]
            exact before_asymm (before_concat_right (by simp [hx2_not_π3, hx1x2_ne.symm])
              (List.mem_append_left _ ((h3o.2 u).mpr hu')))
        · rw [hidx_cons (x2 :: π2) x1 u w (List.mem_cons_of_mem _ ((h2.2 u).mpr hu'))
                (List.mem_cons_of_mem _ ((h2.2 w).mpr hw')) (by simp [hx1x2_ne, hx1_not_π2]),
              hidx_cons π2 x2 u w ((h2.2 u).mpr hu') ((h2.2 w).mpr hw') hx2_not_π2,
              hidx_cat π1x2 x1 u w ((hπ1x2_ord.2 u).mpr (Finset.mem_of_mem_erase hu'))
                ((hπ1x2_ord.2 w).mpr (Finset.mem_of_mem_erase hw')),
              hπ1_iff u hu' w hw',
              hidx_eq π3 u w ((h3o.2 u).mpr hu') ((h3o.2 w).mpr hw')]
          rcases hxor u hu' w hw' huw with h | h | h
          · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2⟩)
          · exact Or.inl ⟨h.2.1, h.1, h.2.2⟩
          · exact Or.inr (Or.inr ⟨h.2.1, h.1, h.2.2⟩)
      rcases hStar with rfl | rfl
      · exact ⟨⟨_, _, _, hT'_good, hπ1_sub_π1x2.trans (List.sublist_cons_self _ _)⟩,
               ⟨_, _, _, hT''_good, hπ1_sub_π1x2.trans (List.sublist_append_left _ _)⟩⟩
      · exact ⟨⟨_, _, _, hT''_good, (List.sublist_cons_self _ _).trans (List.sublist_cons_self _ _)⟩,
               ⟨_, _, _, hT'_good, (List.sublist_cons_self _ _).trans (List.sublist_append_left _ _)⟩⟩
    · -- Inductive step `m ≥ 4`: drop `x1` and recurse on `p.tail` in `D.rev`!
      have hm4 : 4 ≤ m := by omega
      let p' : List V := p.tail
      have hp'_len : p'.length = m - 1 := by simp [p', hm]
      have hx1_not_p' : x1 ∉ p' := by
        have hnd := hp_nd
        cases hp_c : p with
        | nil => rw [hp_c] at hm; simp at hm; omega
        | cons a t =>
          rw [hp_c] at hh hnd
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst a; simpa [p', hp_c] using (List.nodup_cons.mp hnd).1
      have hS'_eq : ((S.erase x1) \ p'.toFinset) ∪ {xl} = (S \ p.toFinset) ∪ {xl} := by
        cases hp_c : p with
        | nil => rw [hp_c] at hm; simp at hm; omega
        | cons a t =>
          rw [hp_c] at hh
          simp only [List.head?_cons, Option.some.injEq] at hh
          subst a
          ext y; simp only [p', hp_c, List.tail_cons, List.toFinset_cons, Finset.mem_union,
            Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
          tauto
      have hp'_anti : IsAntiDirPath D (S.erase x1) p' := by
        refine ⟨hp_nd.sublist (List.tail_sublist p), fun y hy => Finset.mem_erase.mpr
          ⟨fun h => hx1_not_p' (h ▸ hy), hp_mem y (List.mem_of_mem_tail hy)⟩, ?_, ?_⟩
        · intro i hi
          have h1 := hp_edge (i + 1) (by simp [p'] at hi; omega)
          simpa [p', List.getElem_tail] using h1
        · intro i hi
          have h1 := hp_alt (i + 1) (by simp [p'] at hi; omega)
          simpa [p', List.getElem_tail] using h1
      have hp'_head : p'.head? = some x2 := by
        cases hp_c : p with
        | nil => rw [hp_c] at hm; simp at hm; omega
        | cons a t =>
          cases t with
          | nil => rw [hp_c] at hm; simp at hm; omega
          | cons b t' => simp [p', hp_c, x2]
      have hp'_last : p'.getLast? = some xl := by
        cases hp_c : p with
        | nil => rw [hp_c] at hm; simp at hm; omega
        | cons a t =>
          cases t with
          | nil => rw [hp_c] at hm; simp at hm; omega
          | cons b t' => rw [hp_c] at hl; simpa [p', hp_c] using hl
      have hx2_in_S1 : ∀ y ∈ S.erase x1, D.adj y x2 → y = p'[1]'(by omega) := fun y hy hyx2 => by
        rcases hx2_in_eq y hyx2 with heqy | h
        · rw [heqy] at hy; exact absurd hy (Finset.notMem_erase x1 S)
        · simpa [p', List.getElem_tail] using h
      have hp'1_x2 : D.adj (p'[1]'(by omega)) x2 := by
        simpa [p', List.getElem_tail] using hx2_in_x1
      obtain ⟨⟨σ1, σ2, σ3, hT2, hsub2⟩, _⟩ :=
        ih (m - 1) (by omega) D hO h2reg (S.erase x1) p' hp'_len (by omega) hp'_anti
          x2 xl hp'_head hp'_last (Or.inr ⟨hp'1_x2, hx2_in_S1⟩)
          π1 π2 π3 (by rwa [hS'_eq]) πStar hStar
      have hx2_S1 : x2 ∈ S.erase x1 := Finset.mem_erase.mpr ⟨hx1x2_ne.symm, hx2_S⟩
      have hx1_not_S1 : x1 ∉ S.erase x1 := Finset.notMem_erase x1 S
      have hx2_in_σ2 : x2 ∈ σ2 := (hT2.1.2.1.2 x2).mpr hx2_S1
      have hx1_not_σ2 : x1 ∉ σ2 := fun h => hx1_not_S1 ((hT2.1.2.1.2 x1).mp h)
      have hno_x1 : ∀ y ∈ S.erase x1,
          (D.adj x1 y → ¬ Before (insertBefore σ2 x2 x1) y x1) ∧
          (D.adj y x1 → ¬ Before (insertBefore σ2 x2 x1) x1 y) := by
        intro y hy
        refine ⟨fun h1y => ?_, fun hy1 => ?_⟩
        · have hy2 : y = x2 := hout y (Finset.mem_of_mem_erase hy) h1y
          subst hy2
          exact before_asymm (before_insertBefore_self hT2.1.2.1.1 hx2_in_σ2 hx1_not_σ2)
        · have hy2 : y ≠ x2 := fun heq => hO x1 x2 hx1x2 (heq ▸ hy1)
          exact before_asymm ((before_insertBefore_iff hT2.1.2.1.1 hx2_in_σ2 hx1_not_σ2
            ((hT2.1.2.1.2 y).mpr hy)).mpr (before_of_getLast? hT2.1.2.1.1 hT2.2.2
              ((hT2.1.2.1.2 y).mpr hy) hy2))
      have hS_eq : insert x1 (S.erase x1) = S := Finset.insert_erase hx1_S
      have hT1 : IsVTripleOn D S x1 (x1 :: σ1) (σ3 ++ [x1]) (insertBefore σ2 x2 x1) := by
        rw [← hS_eq]
        exact gnyz_obs2 hx1_not_S1 (isGoodTripleOn_swap12 hT2.1)
          (isOrderOn_insertBefore hT2.1.2.1 hx2_S1 hx1_not_S1) (sublist_insertBefore σ2 x2 x1) hno_x1
      have hT2_out : IsVTripleOn D S x1 (x1 :: σ3) (σ1 ++ [x1]) (insertBefore σ2 x2 x1) := by
        rw [← hS_eq]
        have hperm : IsGoodTripleOn D (S.erase x1) σ2 σ3 σ1 := isGoodTripleOn_rot hT2.1
        exact gnyz_obs2 hx1_not_S1 hperm
          (isOrderOn_insertBefore hT2.1.2.1 hx2_S1 hx1_not_S1) (sublist_insertBefore σ2 x2 x1) hno_x1
      exact ⟨⟨_, _, _, hT1, hsub2.trans (List.sublist_cons_self _ _)⟩,
             ⟨_, _, _, hT2_out, hsub2.trans (List.sublist_append_left _ _)⟩⟩

/-- Helper: given a finite oriented graph `D` with `maxTotalDegLe D 4` that is connected,
2-regular, and free of transitive triangles, `D` admits a good triple (GNYZ Theorem 1 core). -/
private lemma gnyz_thm1_connected_2reg_tf [Fintype V] [DecidableEq V] [Nonempty V]
    (D : Digraph V) (hO : D.IsOriented)
    (h2reg : ∀ v : V, outDegS D Finset.univ v = 2 ∧ inDegS D Finset.univ v = 2)
    (hconn : ∀ u v : V, Relation.ReflTransGen D.undirAdj u v)
    (hnotf : ∀ u v w : V, ¬ (D.adj u v ∧ D.adj u w ∧ D.adj v w)) :
    ∃ σ₁ σ₂ σ₃ : List V, IsGoodTripleOn D Finset.univ σ₁ σ₂ σ₃ := by
  obtain ⟨x⟩ := ‹Nonempty V›
  let inX : Finset V := Finset.univ.filter fun u => D.adj u x
  let outX : Finset V := Finset.univ.filter fun u => D.adj x u
  obtain ⟨a₁, a₂, ha12_ne, hinX_eq⟩ := Finset.card_eq_two.mp (h2reg x).2
  obtain ⟨b₁, b₂, hb12_ne, houtX_eq⟩ := Finset.card_eq_two.mp (h2reg x).1
  have ha1x : D.adj a₁ x := (Finset.mem_filter.mp (show a₁ ∈ inX by change a₁ ∈ Finset.univ.filter (fun u => D.adj u x); rw [hinX_eq]; simp)).2
  have ha2x : D.adj a₂ x := (Finset.mem_filter.mp (show a₂ ∈ inX by change a₂ ∈ Finset.univ.filter (fun u => D.adj u x); rw [hinX_eq]; simp)).2
  have hxb1 : D.adj x b₁ := (Finset.mem_filter.mp (show b₁ ∈ outX by change b₁ ∈ Finset.univ.filter (fun u => D.adj x u); rw [houtX_eq]; simp)).2
  have hxb2 : D.adj x b₂ := (Finset.mem_filter.mp (show b₂ ∈ outX by change b₂ ∈ Finset.univ.filter (fun u => D.adj x u); rw [houtX_eq]; simp)).2
  have ha1_ne_x : a₁ ≠ x := fun h => D.loopless x (h ▸ ha1x)
  have ha2_ne_x : a₂ ≠ x := fun h => D.loopless x (h ▸ ha2x)
  have hb1_ne_x : b₁ ≠ x := fun h => D.loopless x (h ▸ hxb1)
  have hb2_ne_x : b₂ ≠ x := fun h => D.loopless x (h ▸ hxb2)
  have ha1_ne_b1 : a₁ ≠ b₁ := fun h => hO x b₁ hxb1 (h ▸ ha1x)
  have ha1_ne_b2 : a₁ ≠ b₂ := fun h => hO x b₂ hxb2 (h ▸ ha1x)
  have ha2_ne_b1 : a₂ ≠ b₁ := fun h => hO x b₁ hxb1 (h ▸ ha2x)
  have ha2_ne_b2 : a₂ ≠ b₂ := fun h => hO x b₂ hxb2 (h ▸ ha2x)
  let SD : Finset V := Finset.univ.erase x
  have ha1_SD : a₁ ∈ SD := Finset.mem_erase.mpr ⟨ha1_ne_x, Finset.mem_univ _⟩
  have ha2_SD : a₂ ∈ SD := Finset.mem_erase.mpr ⟨ha2_ne_x, Finset.mem_univ _⟩
  have hb1_SD : b₁ ∈ SD := Finset.mem_erase.mpr ⟨hb1_ne_x, Finset.mem_univ _⟩
  have hb2_SD : b₂ ∈ SD := Finset.mem_erase.mpr ⟨hb2_ne_x, Finset.mem_univ _⟩
  have hno_SD : NoTwoRegComp D SD := noTwoRegComp_of_conn_twoReg_erase h2reg hconn x
  have hΔ_SD : ∀ u ∈ SD, totalDegS D SD u ≤ 4 := fun u _ => by
    have := h2reg u
    have h1 : outDegS D SD u ≤ outDegS D Finset.univ u :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    have h2 : inDegS D SD u ≤ inDegS D Finset.univ u :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
    unfold totalDegS; omega
  have ha1_unb : ∀ T : Finset V, a₁ ∈ SD \ T → outDegS D (SD \ T) a₁ ≤ 1 ∨ inDegS D (SD \ T) a₁ ≤ 1 := by
    intro T _
    have hlt : outDegS D (SD \ T) a₁ < outDegS D Finset.univ a₁ :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset_filter _ (fun _ _ => Finset.mem_univ _), fun heq => by
          have hm : x ∈ Finset.univ.filter (D.adj a₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1x⟩
          rw [← heq] at hm
          exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).1).1 rfl⟩)
    left; have := (h2reg a₁).1; omega
  have hb1_unb : ∀ T : Finset V, b₁ ∈ SD \ T → outDegS D (SD \ T) b₁ ≤ 1 ∨ inDegS D (SD \ T) b₁ ≤ 1 := by
    intro T _
    have hlt : inDegS D (SD \ T) b₁ < inDegS D Finset.univ b₁ :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset_filter _ (fun _ _ => Finset.mem_univ _), fun heq => by
          have hm : x ∈ Finset.univ.filter (fun u => D.adj u b₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxb1⟩
          rw [← heq] at hm
          exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).1).1 rfl⟩)
    right; have := (h2reg b₁).2; omega
  -- Helper: finish Theorem 1 from any good `a₂`-triple `(π₁, π₂, π₃)` of `D[SD]` with
  -- `a₁` before `b₁` and `b₂` in `π₁`!
  have hfinish : ∀ π₁ π₂ π₃ : List V, IsVTripleOn D SD a₂ π₁ π₂ π₃ →
      Before π₁ a₁ b₁ → Before π₁ a₁ b₂ →
      ∃ σ₁ σ₂ σ₃ : List V, IsGoodTripleOn D Finset.univ σ₁ σ₂ σ₃ := by
    intro π₁ π₂ π₃ hT h1b1 h1b2
    have ha1_in : a₁ ∈ π₁ := h1b1.1
    have hx_not_SD : x ∉ SD := Finset.notMem_erase x Finset.univ
    have hx_not_π1 : x ∉ π₁ := fun h => hx_not_SD ((hT.1.1.2 x).mp h)
    have hres := gnyz_obs2 hx_not_SD hT.1 (isOrderOn_insertAfter hT.1.1 ha1_SD hx_not_SD)
      (sublist_insertAfter π₁ a₁ x)
      (fun y hy => ⟨fun hxy => by
        have hy_eq : y = b₁ ∨ y = b₂ := by
          have hm : y ∈ Finset.univ.filter (fun u => D.adj x u) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
          rw [houtX_eq] at hm
          simpa using hm
        have hbef_a1 : Before π₁ a₁ y := hy_eq.elim (fun h => h ▸ h1b1) (fun h => h ▸ h1b2)
        exact before_asymm ((before_insertAfter_iff hT.1.1.1 ha1_in hx_not_π1
          ((hT.1.1.2 y).mpr hy)).mpr hbef_a1),
        fun hyx => by
          have hy_eq : y = a₁ ∨ y = a₂ := by
            have hm : y ∈ Finset.univ.filter (fun u => D.adj u x) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyx⟩
            rw [hinX_eq] at hm
            simpa using hm
          rcases hy_eq with hy1 | hy2
          · rw [hy1]; exact before_asymm (before_insertAfter_self hT.1.1.1 ha1_in hx_not_π1)
          · rw [hy2]
            have h21 : Before π₁ a₂ a₁ := before_of_head? hT.1.1.1 hT.2.1 ha1_in ha12_ne
            have h21' := before_of_sublist (sublist_insertAfter π₁ a₁ x)
              (nodup_insertAfter hT.1.1.1 hx_not_π1) h21
            exact before_asymm (before_trans h21' (before_insertAfter_self hT.1.1.1 ha1_in hx_not_π1))⟩)
    rw [Finset.insert_erase (Finset.mem_univ x)] at hres
    exact ⟨_, _, _, hres.1⟩
  -- Clean maximal anti-directed path extender (requires `a ∉ stops`!).
  have hmax_path : ∀ (S stops : Finset V) (a b : V),
      a ∈ S → b ∈ S → a ∉ stops → D.adj a b →
      ∃ p : List V, ∃ h2 : 2 ≤ p.length,
        IsAntiDirPath D S p ∧
        p.head? = some a ∧
        p[1]'(by omega) = b ∧
        (∀ y ∈ p.dropLast, y ∉ stops) ∧
        (p[p.length - 1]'(by omega) ∈ stops ∨
          ((D.adj (p[p.length - 2]'(by omega)) (p[p.length - 1]'(by omega)) →
              ∀ u ∈ S, u ∉ p → ¬ D.adj u (p[p.length - 1]'(by omega))) ∧
           (D.adj (p[p.length - 1]'(by omega)) (p[p.length - 2]'(by omega)) →
              ∀ u ∈ S, u ∉ p → ¬ D.adj (p[p.length - 1]'(by omega)) u))) := by
    intro S stops a b haS hbS ha_ns hab
    let Valid : List V → Prop := fun p =>
      ∃ h2 : 2 ≤ p.length, IsAntiDirPath D S p ∧ p.head? = some a ∧
        p[1]'(by omega) = b ∧ (∀ y ∈ p.dropLast, y ∉ stops)
    have hbd : ∀ p : List V, Valid p → p.length ≤ S.card := fun p ⟨_, hanti, _, _, _⟩ => by
      have hsub : p.toFinset ⊆ S := fun y hy => hanti.2.1 y (List.mem_toFinset.mp hy)
      rw [← List.toFinset_card_of_nodup hanti.1]
      exact Finset.card_le_card hsub
    have hbase : Valid [a, b] := ⟨le_rfl,
      ⟨by simp [show a ≠ b from fun h => D.loopless b (h ▸ hab)],
       fun x hx => by simp at hx; rcases hx with rfl | rfl <;> assumption,
       fun i hi => by
         have hi0 : i = 0 := by simp at hi; omega
         subst hi0; left; exact hab,
       fun i hi => by simp at hi⟩,
      rfl, rfl, fun y hy => by simp at hy; rwa [hy]⟩
    let Pnat : ℕ → Prop := fun k => ∃ p : List V, Valid p ∧ p.length = k
    obtain ⟨p, hpV, hplen⟩ := Nat.findGreatest_spec (P := Pnat) (m := [a, b].length)
      (hbd [a, b] hbase) ⟨[a, b], hbase, rfl⟩
    have hmax : ∀ q : List V, Valid q → q.length ≤ p.length := fun q hq => by
      rw [hplen]; exact Nat.le_findGreatest (hbd q hq) ⟨q, hq, rfl⟩
    rcases hpV with ⟨h2, hanti, hh, hp1, hdl⟩
    refine ⟨p, h2, hanti, hh, hp1, hdl, ?_⟩
    by_cases hstop : p[p.length - 1]'(by omega) ∈ stops
    · exact Or.inl hstop
    · right
      have hdl_all : ∀ y ∈ p, y ∉ stops := fun y hy => by
        rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
        by_cases hL : i = p.length - 1
        · simpa [hL] using hstop
        · exact hdl _ (by
            have hilen : i < p.dropLast.length := by rw [List.length_dropLast]; omega
            rw [← List.getElem_dropLast hilen]
            exact List.getElem_mem _)
      have hext : ∀ u ∈ S, u ∉ p →
          (D.adj (p[p.length - 2]'(by omega)) (p[p.length - 1]'(by omega)) →
            ¬ D.adj u (p[p.length - 1]'(by omega))) ∧
          (D.adj (p[p.length - 1]'(by omega)) (p[p.length - 2]'(by omega)) →
            ¬ D.adj (p[p.length - 1]'(by omega)) u) := by
        intro u huS hunp
        have hcons_valid : (D.adj (p[p.length - 2]'(by omega)) (p[p.length - 1]'(by omega)) ∧
              D.adj u (p[p.length - 1]'(by omega))) ∨
            (D.adj (p[p.length - 1]'(by omega)) (p[p.length - 2]'(by omega)) ∧
              D.adj (p[p.length - 1]'(by omega)) u) → Valid (p ++ [u]) := by
          intro hor
          refine ⟨by simp; omega, ⟨List.nodup_append.mpr ⟨hanti.1, List.nodup_singleton u,
              fun y hy z hz heq => by subst heq; exact hunp (List.mem_singleton.mp hz ▸ hy)⟩,
            fun y hy => by
              rcases List.mem_append.mp hy with hy | hy
              · exact hanti.2.1 y hy
              · rw [List.mem_singleton.mp hy]; exact huS,
            fun i hi => by
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hi1 : i + 1 < p.length
              · simp only [List.getElem_append_left (by omega : i < p.length),
                  List.getElem_append_left hi1]; exact hanti.2.2.1 i hi1
              · have heq : i = p.length - 1 := by omega
                have h1 : (p ++ [u])[i]'(by simp; omega) = p[p.length - 1]'(by omega) := by
                  rw [List.getElem_append_left (by omega)]; congr 1
                have h2' : (p ++ [u])[i + 1]'(by simp; omega) = u := by
                  rw [List.getElem_append_right (by omega)]
                  simp [show i + 1 - p.length = 0 by omega]
                rw [h1, h2']
                exact hor.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2),
            fun i hi => by
              simp only [List.length_append, List.length_singleton] at hi
              by_cases hi2 : i + 2 < p.length
              · simp only [List.getElem_append_left (by omega : i < p.length),
                  List.getElem_append_left (by omega : i + 1 < p.length),
                  List.getElem_append_left hi2]; exact hanti.2.2.2 i hi2
              · have heq : i = p.length - 2 := by omega
                have h0 : (p ++ [u])[i]'(by simp; omega) = p[p.length - 2]'(by omega) := by
                  rw [List.getElem_append_left (by omega)]; congr 1
                have h1 : (p ++ [u])[i + 1]'(by simp; omega) = p[p.length - 1]'(by omega) := by
                  rw [List.getElem_append_left (by omega)]; congr 1; omega
                have h2' : (p ++ [u])[i + 2]'(by simp; omega) = u := by
                  rw [List.getElem_append_right (by omega)]
                  simp [show i + 2 - p.length = 0 by omega]
                rw [h0, h1, h2']
                rcases hor with ⟨hf, hu_in⟩ | ⟨hb, hu_out⟩
                · exact ⟨fun _ => hu_in, fun h => absurd h (hO _ _ hf)⟩
                · exact ⟨fun h => absurd h (hO _ _ hb), fun _ => hu_out⟩⟩,
            by rw [List.head?_append_of_ne_nil _ (List.ne_nil_of_length_pos (by omega))]; exact hh,
            by rw [List.getElem_append_left (by omega)]; exact hp1,
            by intro y hy; rw [List.dropLast_concat] at hy; exact hdl_all y hy⟩
        refine ⟨fun hf hu_in => ?_, fun hb hu_out => ?_⟩
        · have hle := hmax (p ++ [u]) (hcons_valid (Or.inl ⟨hf, hu_in⟩))
          simp at hle
        · have hle := hmax (p ++ [u]) (hcons_valid (Or.inr ⟨hb, hu_out⟩))
          simp at hle
      exact ⟨fun hf u huS hunp => (hext u huS hunp).1 hf,
             fun hb u huS hunp => (hext u huS hunp).2 hb⟩
  -- Pick the unique out-neighbor `x1` of `a2` in `SD`.
  have ha2_out_card : outDegS D SD a₂ = 1 := by
    have h1 : outDegS D SD a₂ + 1 = outDegS D Finset.univ a₂ := by
      have heq : (Finset.univ.filter (D.adj a₂)) = insert x (SD.filter (D.adj a₂)) := by
        ext y; simp only [SD, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_erase, and_true]
        constructor
        · intro hy; by_cases hx : y = x; · exact Or.inl hx
          exact Or.inr ⟨hx, hy⟩
        · rintro (rfl | ⟨_, hy⟩) <;> assumption
      unfold outDegS; rw [heq, Finset.card_insert_of_notMem (by simp [SD])]
    have := (h2reg a₂).1; omega
  obtain ⟨x1, hx1_eq⟩ := Finset.card_eq_one.mp ha2_out_card
  have ha2x1 : D.adj a₂ x1 := (Finset.mem_filter.mp (hx1_eq ▸ Finset.mem_singleton_self x1)).2
  have hx1_SD : x1 ∈ SD := (Finset.mem_filter.mp (hx1_eq ▸ Finset.mem_singleton_self x1)).1
  have ha2_out_eq : ∀ y ∈ SD, D.adj a₂ y → y = x1 := fun y hy hay =>
    Finset.mem_singleton.mp (hx1_eq ▸ Finset.mem_filter.mpr ⟨hy, hay⟩)
  -- Check `x1 ∉ {a₁, b₁, b₂}` (otherwise transitive triangle with `x`!).
  have hx1_ne_a1 : x1 ≠ a₁ := fun h => hnotf a₂ a₁ x ⟨h ▸ ha2x1, ha2x, ha1x⟩
  have hx1_ne_b1 : x1 ≠ b₁ := fun h => hnotf a₂ x b₁ ⟨ha2x, h ▸ ha2x1, hxb1⟩
  have hx1_ne_b2 : x1 ≠ b₂ := fun h => hnotf a₂ x b₂ ⟨ha2x, h ▸ ha2x1, hxb2⟩
  -- Extend maximal anti-directed path `P` in `SD` starting with `a₂ → x1`, stopping at `{a₁, b₁, b₂}`!
  have ha2_ns : a₂ ∉ ({a₁, b₁, b₂} : Finset V) := by simp [ha12_ne.symm, ha2_ne_b1, ha2_ne_b2]
  obtain ⟨P, hP2, hP_anti, hP_head, hP1, hP_dl, hP_end⟩ :=
    hmax_path SD {a₁, b₁, b₂} a₂ x1 ha2_SD hx1_SD ha2_ns ha2x1
  let xl : V := P[P.length - 1]'(by omega)
  have hP_last : P.getLast? = some xl := by
    rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega : 0 < P.length)),
        List.getLast_eq_getElem]
  have hP3 : 3 ≤ P.length := by
    by_contra hlt
    have hP_eq2 : P.length = 2 := by omega
    rcases hP_end with hstop | ⟨hf, _⟩
    · have hxl_x1 : xl = x1 := by simpa [xl, show P.length - 1 = 1 by omega] using hP1
      have hst : x1 ∈ ({a₁, b₁, b₂} : Finset V) := hxl_x1 ▸ hstop
      simp [hx1_ne_a1, hx1_ne_b1, hx1_ne_b2] at hst
    · have hf' : D.adj a₂ x1 := by
        have h0 : P[0]'(by omega) = a₂ := by
          have := List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega : 0 < P.length))
          rw [hP_head] at this; simpa [List.head_eq_getElem] using (Option.some.inj this).symm
        simpa [h0, hP1] using ha2x1
      have hcard_in : (Finset.univ.filter fun u => D.adj u x1).card = 2 := (h2reg x1).2
      have hsub : ∃ u : V, u ≠ a₂ ∧ D.adj u x1 := by
        by_contra hall; push Not at hall
        have : (Finset.univ.filter fun u => D.adj u x1) ⊆ {a₂} := fun u hu =>
          Finset.mem_singleton.mpr (by by_contra hne; exact hall u hne (Finset.mem_filter.mp hu).2)
        have hle := Finset.card_le_card this; simp at hle; omega
      obtain ⟨u, hu_ne_a2, hux1⟩ := hsub
      have hu_ne_x : u ≠ x := fun h => hnotf a₂ x x1 ⟨ha2x, ha2x1, h ▸ hux1⟩
      have hu_not_P : u ∉ P := fun hm => by
        rcases List.getElem_of_mem hm with ⟨i, hi, rfl⟩
        have : i = 0 ∨ i = 1 := by omega
        rcases this with rfl | rfl
        · have h0 : P[0]'(by omega) = a₂ := by
            have := List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega : 0 < P.length))
            rw [hP_head] at this; simpa [List.head_eq_getElem] using (Option.some.inj this).symm
          exact hu_ne_a2 h0
        · rw [hP1] at hux1; exact D.loopless x1 hux1
      have := hf (by simpa [xl, show P.length - 2 = 0 by omega, show P.length - 1 = 1 by omega] using
        (by
          have h0 : P[0]'(by omega) = a₂ := by
            have := List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega : 0 < P.length))
            rw [hP_head] at this; simpa [List.head_eq_getElem] using (Option.some.inj this).symm
          rw [h0, hP1]; exact ha2x1)) u (Finset.mem_erase.mpr ⟨hu_ne_x, Finset.mem_univ _⟩) hu_not_P
      exact this (by simpa [xl, show P.length - 1 = 1 by omega, hP1] using hux1)
  have hP_rem : ∀ y ∈ P, y ∈ ({a₁, b₁, b₂} : Finset V) → y = xl := fun y hy hys => by
    rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
    by_cases hL : i = P.length - 1
    · simp [xl, hL]
    · exfalso; exact hP_dl _ (by
        have hilen : i < P.dropLast.length := by rw [List.length_dropLast]; omega
        rw [← List.getElem_dropLast hilen]
        exact List.getElem_mem _) hys
  let S' : Finset V := (SD \ P.toFinset) ∪ {xl}
  let Sm : Finset V := SD \ P.toFinset
  have hSm_eq : S'.erase xl = Sm := by
    ext y; simp only [S', Sm, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact h
      · exact absurd h hne
    · intro hy; exact ⟨fun heq => by
        rw [heq] at hy
        have hxlP : xl ∈ P := List.getElem_mem (by omega)
        exact hy.2 (List.mem_toFinset.mpr hxlP), Or.inl hy⟩
  have hxl_not_Sm : xl ∉ Sm := fun h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr (List.getElem_mem (by omega)))
  have hS'_ins : insert xl Sm = S' := by ext y; simp [S', Sm, or_comm]
  have hS'_sub_SD : S' ⊆ SD := fun y hy => by
    rcases Finset.mem_union.mp hy with h | h
    · exact (Finset.mem_sdiff.mp h).1
    · rw [Finset.mem_singleton.mp h]; exact hP_anti.2.1 xl (List.getElem_mem (by omega))
  have hΔ_of_sub : ∀ T : Finset V, T ⊆ SD → ∀ u ∈ T, totalDegS D T u ≤ 4 := fun T hT u hu => by
    have hSD := hΔ_SD u (hT hu)
    have h1 : outDegS D T u ≤ outDegS D SD u := Finset.card_le_card (Finset.filter_subset_filter (D.adj u) hT)
    have h2 : inDegS D T u ≤ inDegS D SD u := Finset.card_le_card (Finset.filter_subset_filter (fun v => D.adj v u) hT)
    change outDegS D T u + inDegS D T u ≤ 4
    change outDegS D SD u + inDegS D SD u ≤ 4 at hSD
    omega
  have hno_S' : NoTwoRegComp D S' := by
    have heq : S' = SD \ (P.toFinset.erase xl) := by
      ext y; simp only [S', Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (⟨h1, h2⟩ | rfl)
        · exact ⟨h1, fun h => h2 h.2⟩
        · exact ⟨hP_anti.2.1 xl (List.getElem_mem (by omega)), fun h => h.1 rfl⟩
      · rintro ⟨h1, h2⟩
        by_cases hy : y = xl; · exact Or.inr hy
        exact Or.inl ⟨h1, fun hm => h2 ⟨hy, hm⟩⟩
    rw [heq]; exact noTwoRegComp_sdiff hΔ_SD hno_SD _
  have hno_Sm : NoTwoRegComp D Sm := noTwoRegComp_sdiff hΔ_SD hno_SD _
  have hxl_SD : xl ∈ SD := hP_anti.2.1 xl (List.getElem_mem (by omega))
  have hxl_S' : xl ∈ S' := Finset.mem_union_right _ (Finset.mem_singleton_self xl)
  have hxl_in_Sm_zero : D.adj (P[P.length - 2]'(by omega)) xl →
      (∀ u ∈ S', u ∈ ({a₁, b₁, b₂} : Finset V) → True) → True := fun _ _ => trivial
  -- Helper: invoke Lemma 3 on `P` in `SD` with any `xl`-triple `T` of `S'`.
  have hliftP : ∀ (π1 π2 π3 : List V), IsVTripleOn D S' xl π1 π2 π3 →
      ∀ πStar : List V, (πStar = π1 ∨ πStar = π2) →
      ∃ σ1 σ2 σ3 : List V, IsVTripleOn D SD a₂ σ1 σ2 σ3 ∧ List.Sublist πStar σ1 :=
    fun π1 π2 π3 hT πStar hS =>
      (gnyz_lemma3_antidir_path D hO h2reg P.length SD P rfl hP3 hP_anti a₂ xl hP_head hP_last
        (Or.inl ⟨hP1 ▸ ha2x1, fun y hy hay => hP1 ▸ ha2_out_eq y hy hay⟩)
        π1 π2 π3 hT πStar hS).1
  by_cases hstop : xl ∈ ({a₁, b₁, b₂} : Finset V)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hstop
    rcases hstop with hxl_a1 | hxl_b
    · -- **Case 2:** `xl = a₁`!
      have ha1_in_S' : a₁ ∈ S' := hxl_a1 ▸ hxl_S'
      have hb1_in_S' : b₁ ∈ S' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb1_SD, fun hm =>
        ha1_ne_b1 (hxl_a1 ▸ hP_rem b₁ (List.mem_toFinset.mp hm) (by simp)).symm⟩)
      have hb2_in_S' : b₂ ∈ S' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hb2_SD, fun hm =>
        ha1_ne_b2 (hxl_a1 ▸ hP_rem b₂ (List.mem_toFinset.mp hm) (by simp)).symm⟩)
      have ha1_unb' : outDegS D S' a₁ ≤ 1 ∨ inDegS D S' a₁ ≤ 1 := by
        have hlt : outDegS D S' a₁ < outDegS D Finset.univ a₁ :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.filter_subset_filter _ (fun _ _ => Finset.mem_univ _), fun heq => by
              have hm : x ∈ Finset.univ.filter (D.adj a₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1x⟩
              rw [← heq] at hm; exact (Finset.mem_erase.mp (hS'_sub_SD (Finset.mem_filter.mp hm).1)).1 rfl⟩)
        left; have := (h2reg a₁).1; omega
      obtain ⟨π1, π2, π3, hT⟩ :=
        gnyz_lemma1_unbalanced D hO S'.card S' rfl (hΔ_of_sub S' hS'_sub_SD) hno_S' a₁ ha1_in_S' ha1_unb'
      obtain ⟨σ1, σ2, σ3, hσT, hsub⟩ := hliftP π1 π2 π3 (hxl_a1.symm ▸ hT) π1 (Or.inl rfl)
      exact hfinish σ1 σ2 σ3 hσT
        (before_of_sublist hsub hσT.1.1.1 (before_of_head? hT.1.1.1 hT.2.1 ((hT.1.1.2 b₁).mpr hb1_in_S') ha1_ne_b1.symm))
        (before_of_sublist hsub hσT.1.1.1 (before_of_head? hT.1.1.1 hT.2.1 ((hT.1.1.2 b₂).mpr hb2_in_S') ha1_ne_b2.symm))
    · -- **Case 3:** `xl ∈ {b₁, b₂}`! Handle uniformly for `bv = xl` and `bo` = the other out-neighbor of `x`!
      have hcase3 : ∀ (bv bo : V), bv ∈ ({b₁, b₂} : Finset V) → bo ∈ ({b₁, b₂} : Finset V) →
          bv ≠ bo → xl = bv →
          ∃ σ₁ σ₂ σ₃ : List V, IsGoodTripleOn D Finset.univ σ₁ σ₂ σ₃ := by
        intro bv bo hbt_m hbo_m hbt_ne hxl_eq
        have hxbt : D.adj x bv := by
          simp at hbt_m; rcases hbt_m with rfl | rfl <;> assumption
        have hxbo : D.adj x bo := by
          simp at hbo_m; rcases hbo_m with rfl | rfl <;> assumption
        have hbt_SD : bv ∈ SD := Finset.mem_erase.mpr ⟨fun h => D.loopless x (h ▸ hxbt), Finset.mem_univ _⟩
        have hbo_SD : bo ∈ SD := Finset.mem_erase.mpr ⟨fun h => D.loopless x (h ▸ hxbo), Finset.mem_univ _⟩
        have ha1_ne_bt : a₁ ≠ bv := fun h => hO x bv hxbt (h ▸ ha1x)
        have ha1_ne_bo : a₁ ≠ bo := fun h => hO x bo hxbo (h ▸ ha1x)
        have hbt_ne_a2 : bv ≠ a₂ := fun h => hO x bv hxbt (h ▸ ha2x)
        have hbo_ne_a2 : bo ≠ a₂ := fun h => hO x bo hxbo (h ▸ ha2x)
        have ha1_Sm : a₁ ∈ Sm := Finset.mem_sdiff.mpr ⟨ha1_SD, fun hm =>
          ha1_ne_bt (hxl_eq ▸ hP_rem a₁ (List.mem_toFinset.mp hm) (by simp))⟩
        have hbo_Sm : bo ∈ Sm := Finset.mem_sdiff.mpr ⟨hbo_SD, fun hm =>
          hbt_ne.symm (hxl_eq ▸ hP_rem bo (List.mem_toFinset.mp hm) (by
            simp at hbo_m; rcases hbo_m with rfl | rfl <;> simp))⟩
        have hfinish_bt : ∀ (π1 π2 π3 : List V), IsVTripleOn D S' bv π1 π2 π3 →
            Before π2 a₁ bo →
            ∃ σ₁ σ₂ σ₃ : List V, IsGoodTripleOn D Finset.univ σ₁ σ₂ σ₃ := by
          intro π1 π2 π3 hT h1bo
          have hT' : IsVTripleOn D S' xl π1 π2 π3 := hxl_eq ▸ hT
          obtain ⟨σ1, σ2, σ3, hσT, hsub⟩ := hliftP π1 π2 π3 hT' π2 (Or.inr rfl)
          have h1bt : Before π2 a₁ bv := before_of_getLast? hT.1.2.1.1 hT.2.2
            ((hT.1.2.1.2 a₁).mpr (Finset.mem_union_left _ ha1_Sm)) ha1_ne_bt
          have h1bt' := before_of_sublist hsub hσT.1.1.1 h1bt
          have h1bo' := before_of_sublist hsub hσT.1.1.1 h1bo
          simp at hbt_m hbo_m
          rcases hbt_m with rfl | rfl <;> rcases hbo_m with rfl | rfl
          · exact absurd rfl hbt_ne
          · exact hfinish σ1 σ2 σ3 hσT h1bt' h1bo'
          · exact hfinish σ1 σ2 σ3 hσT h1bo' h1bt'
          · exact absurd rfl hbt_ne
        let prev := P[P.length - 2]'(by omega)
        have hprev_ne_x : prev ≠ x := (Finset.mem_erase.mp (hP_anti.2.1 prev (List.getElem_mem (by omega)))).1
        have hprev_not_S' : prev ∉ S' := fun hm => by
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact (Finset.mem_sdiff.mp h1).2 (List.mem_toFinset.mpr (List.getElem_mem (by omega)))
          · have heq := Finset.mem_singleton.mp h2
            have hfv := congrArg Fin.val ((List.nodup_iff_injective_get.mp hP_anti.1)
              (a₁ := ⟨P.length - 2, by omega⟩) (a₂ := ⟨P.length - 1, by omega⟩)
              (by simpa [prev, xl, List.get_eq_getElem] using heq))
            dsimp at hfv; omega
        rcases hP_anti.2.2.1 (P.length - 2) (by omega) with hprev_in | hprev_out
        · -- **Subcase 3a:** `prev → bv` in `P`, so `bv` has NO in-neighbors in `S'`!
          have hbt_in0 : ∀ y ∈ Sm, ¬ D.adj y bv := fun y hy hybt => by
            have hsub : ({x, prev, y} : Finset V) ⊆ Finset.univ.filter (fun u => D.adj u bv) :=
              fun z hz => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxbt⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simpa [prev, xl, hxl_eq, show P.length - 2 + 1 = P.length - 1 by omega] using hprev_in⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hybt⟩
            have hyx : y ≠ x := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1
            have hyp : y ≠ prev := fun h => hprev_not_S' (h ▸ Finset.mem_union_left _ hy)
            have hcard : ({x, prev, y} : Finset V).card = 3 := by simp [hprev_ne_x.symm, hyx.symm, hyp.symm]
            have hle := Finset.card_le_card hsub
            have := (h2reg bv).2; unfold inDegS at this; omega
          obtain ⟨π1, π2, π3, hTm⟩ := gnyz_lemma1_unbalanced D hO Sm.card Sm rfl
            (hΔ_of_sub Sm (fun y hy => (Finset.mem_sdiff.mp hy).1)) hno_Sm a₁ ha1_Sm (ha1_unb P.toFinset ha1_Sm)
          have hbt_not_Sm : bv ∉ Sm := hxl_eq ▸ hxl_not_Sm
          have hT : IsVTripleOn D S' bv (bv :: π2) (π1 ++ [bv]) (bv :: π3) := by
            rw [← hxl_eq, ← hS'_ins, hxl_eq]
            exact gnyz_obs2 hbt_not_Sm (isGoodTripleOn_rot hTm.1 |> isGoodTripleOn_swap12)
              (isOrderOn_cons hTm.1.2.2.1 hbt_not_Sm) (List.sublist_cons_self _ _)
              (fun y hy => ⟨fun _ => before_asymm (before_cons_left
                (fun h => hbt_not_Sm ((hTm.1.2.2.1.2 _).mp h)) ((hTm.1.2.2.1.2 y).mpr hy)),
                fun h => absurd h (hbt_in0 y hy)⟩)
          have h1bo : Before (π1 ++ [bv]) a₁ bo :=
            before_of_sublist (List.sublist_append_left _ _) hT.1.2.1.1
              (before_of_head? hTm.1.1.1 hTm.2.1 ((hTm.1.1.2 bo).mpr hbo_Sm) ha1_ne_bo.symm)
          exact hfinish_bt _ _ _ hT h1bo
        · -- `bv → prev` in `P`!
          have hbt_out_uniq : ∀ y ∈ Sm, ∀ z ∈ Sm, D.adj bv y → D.adj bv z → y = z := by
            intro y hy z hz hby hbz; by_contra hne
            have hsub : ({prev, y, z} : Finset V) ⊆ Finset.univ.filter (D.adj bv) :=
              fun w hw => by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl | rfl
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                    simpa [prev, xl, hxl_eq, show P.length - 2 + 1 = P.length - 1 by omega] using hprev_out⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hby⟩
                · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbz⟩
            have hyp : y ≠ prev := fun h => hprev_not_S' (h ▸ Finset.mem_union_left _ hy)
            have hzp : z ≠ prev := fun h => hprev_not_S' (h ▸ Finset.mem_union_left _ hz)
            have hcard : ({prev, y, z} : Finset V).card = 3 := by simp [hyp.symm, hzp.symm, hne]
            have hle := Finset.card_le_card hsub
            have hdeg := (h2reg bv).1; change ({prev, y, z} : Finset V).card ≤ outDegS D Finset.univ bv at hle; omega
          by_cases hsub3b : ∀ y ∈ Sm, D.adj bv y → y = a₁
          · -- **Subcase 3b:** `bv` has no out-neighbor in `Sm` distinct from `a₁`!
            obtain ⟨π1, π2, π3, hTm⟩ := gnyz_lemma1_unbalanced D hO Sm.card Sm rfl
              (hΔ_of_sub Sm (fun y hy => (Finset.mem_sdiff.mp hy).1)) hno_Sm a₁ ha1_Sm (ha1_unb P.toFinset ha1_Sm)
            have hbt_not_Sm : bv ∉ Sm := hxl_eq ▸ hxl_not_Sm
            have ha1_in_π2 : a₁ ∈ π2 := (hTm.1.2.1.2 a₁).mpr ha1_Sm
            have hbt_not_π2 : bv ∉ π2 := fun h => hbt_not_Sm ((hTm.1.2.1.2 bv).mp h)
            have hT : IsVTripleOn D S' bv (bv :: π3) (π1 ++ [bv]) (insertBefore π2 a₁ bv) := by
              rw [← hxl_eq, ← hS'_ins, hxl_eq]
              exact gnyz_obs2 hbt_not_Sm (isGoodTripleOn_rot hTm.1)
                (isOrderOn_insertBefore hTm.1.2.1 ha1_Sm hbt_not_Sm) (sublist_insertBefore π2 a₁ bv)
                (fun y hy => ⟨fun hby => by
                  rw [hsub3b y hy hby]
                  exact before_asymm (before_insertBefore_self hTm.1.2.1.1 ha1_in_π2 hbt_not_π2),
                  fun hyb => by
                    have hya1 : y ≠ a₁ := fun h => hnotf a₁ x bv ⟨ha1x, h ▸ hyb, hxbt⟩
                    exact before_asymm ((before_insertBefore_iff hTm.1.2.1.1 ha1_in_π2 hbt_not_π2
                      ((hTm.1.2.1.2 y).mpr hy)).mpr
                      (before_of_getLast? hTm.1.2.1.1 hTm.2.2 ((hTm.1.2.1.2 y).mpr hy) hya1))⟩)
            have h1bo : Before (π1 ++ [bv]) a₁ bo :=
              before_of_sublist (List.sublist_append_left _ _) hT.1.2.1.1
                (before_of_head? hTm.1.1.1 hTm.2.1 ((hTm.1.1.2 bo).mpr hbo_Sm) ha1_ne_bo.symm)
            exact hfinish_bt _ _ _ hT h1bo
          · -- **Subcase 3c:** `bv` has an out-neighbor `s₁ ∈ Sm` with `s₁ ≠ a₁`!
            push Not at hsub3b
            obtain ⟨s1, hs1_Sm, hbt_s1, hs1_ne_a1⟩ := hsub3b
            have hs1_ne_bo : s1 ≠ bo := fun h => hnotf x bv bo ⟨hxbt, hxbo, h ▸ hbt_s1⟩
            have hbt_S' : bv ∈ S' := hxl_eq ▸ hxl_S'
            have hs1_S' : s1 ∈ S' := Finset.mem_union_left _ hs1_Sm
            have hbt_ns : bv ∉ ({a₁, bo} : Finset V) := by simp [ha1_ne_bt.symm, hbt_ne]
            obtain ⟨Q, hQ2, hQ_anti, hQ_head, hQ1, hQ_dl, hQ_end⟩ :=
              hmax_path S' {a₁, bo} bv s1 hbt_S' hs1_S' hbt_ns hbt_s1
            let sk : V := Q[Q.length - 1]'(by omega)
            have hQ_last : Q.getLast? = some sk := by
              rw [List.getLast?_eq_some_getLast (List.ne_nil_of_length_pos (by omega : 0 < Q.length)),
                  List.getLast_eq_getElem]
            let S'' : Finset V := (S' \ Q.toFinset) ∪ {sk}
            let SQm : Finset V := S' \ Q.toFinset
            have hS''_sub_SD : S'' ⊆ SD := fun y hy => by
              rcases Finset.mem_union.mp hy with h | h
              · exact hS'_sub_SD (Finset.mem_sdiff.mp h).1
              · rw [Finset.mem_singleton.mp h]; exact hS'_sub_SD (hQ_anti.2.1 sk (List.getElem_mem (by omega)))
            have hno_S'' : NoTwoRegComp D S'' := by
              have heq : S'' = S' \ (Q.toFinset.erase sk) := by
                ext y; simp only [S'', Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
                constructor
                · rintro (⟨h1, h2⟩ | rfl)
                  · exact ⟨h1, fun h => h2 h.2⟩
                  · exact ⟨hQ_anti.2.1 sk (List.getElem_mem (by omega)), fun h => h.1 rfl⟩
                · rintro ⟨h1, h2⟩
                  by_cases hy : y = sk; · exact Or.inr hy
                  exact Or.inl ⟨h1, fun hm => h2 ⟨hy, hm⟩⟩
              rw [heq]; exact noTwoRegComp_sdiff (hΔ_of_sub S' hS'_sub_SD) hno_S' _
            have hno_SQm : NoTwoRegComp D SQm := noTwoRegComp_sdiff (hΔ_of_sub S' hS'_sub_SD) hno_S' _
            have hQ_rem : ∀ y ∈ Q, y ∈ ({a₁, bo} : Finset V) → y = sk := fun y hy hys => by
              rcases List.getElem_of_mem hy with ⟨i, hi, rfl⟩
              by_cases hL : i = Q.length - 1
              · simp [sk, hL]
              · exfalso; exact hQ_dl _ (by
                  have hilen : i < Q.dropLast.length := by rw [List.length_dropLast]; omega
                  rw [← List.getElem_dropLast hilen]
                  exact List.getElem_mem _) hys
            have hbt_out_S' : ∀ y ∈ S', D.adj bv y → y = s1 := fun y hy hby => by
              by_cases hyeq : y = bv
              · exact absurd (hyeq ▸ hby) (D.loopless bv)
              · have hySm : y ∈ Sm := by
                  rcases Finset.mem_union.mp hy with h | h
                  · exact h
                  · exact absurd (hxl_eq ▸ Finset.mem_singleton.mp h) hyeq
                exact hbt_out_uniq y hySm s1 hs1_Sm hby hbt_s1
            by_cases hQ_stop : sk ∈ ({a₁, bo} : Finset V)
            · -- **Subsubcase 3c2:** `sk ∈ {a₁, bo}` (and `|Q| ≥ 3`!).
              have hQ3 : 3 ≤ Q.length := by
                by_contra hlt
                have hsk_s1 : sk = s1 := by simpa [sk, show Q.length - 1 = 1 by omega] using hQ1
                rw [hsk_s1] at hQ_stop; simp [hs1_ne_a1, hs1_ne_bo] at hQ_stop
              have hsk_S'' : sk ∈ S'' := Finset.mem_union_right _ (Finset.mem_singleton_self sk)
              have ha1_S'' : a₁ ∈ S'' := by
                by_cases h : sk = a₁
                · exact h ▸ hsk_S''
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha1_Sm,
                    fun hm => h (hQ_rem a₁ (List.mem_toFinset.mp hm) (by simp)).symm⟩)
              have hbo_S'' : bo ∈ S'' := by
                by_cases h : sk = bo
                · exact h ▸ hsk_S''
                · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hbo_Sm,
                    fun hm => h (hQ_rem bo (List.mem_toFinset.mp hm) (by simp)).symm⟩)
              have hsk_unb : outDegS D S'' sk ≤ 1 ∨ inDegS D S'' sk ≤ 1 := by
                simp at hQ_stop; rcases hQ_stop with hska | hskb
                · rw [hska]
                  have hlt : outDegS D S'' a₁ < outDegS D Finset.univ a₁ :=
                    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                      ⟨Finset.filter_subset_filter _ (fun _ _ => Finset.mem_univ _), fun heq => by
                        have hm : x ∈ Finset.univ.filter (D.adj a₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1x⟩
                        rw [← heq] at hm; exact (Finset.mem_erase.mp (hS''_sub_SD (Finset.mem_filter.mp hm).1)).1 rfl⟩)
                  left; have := (h2reg a₁).1; omega
                · rw [hskb]
                  have hlt : inDegS D S'' bo < inDegS D Finset.univ bo :=
                    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                      ⟨Finset.filter_subset_filter _ (fun _ _ => Finset.mem_univ _), fun heq => by
                        have hm : x ∈ Finset.univ.filter (fun u => D.adj u bo) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxbo⟩
                        rw [← heq] at hm; exact (Finset.mem_erase.mp (hS''_sub_SD (Finset.mem_filter.mp hm).1)).1 rfl⟩)
                  right; have := (h2reg bo).2; omega
              obtain ⟨π1, π2, π3, hT''⟩ :=
                gnyz_lemma1_unbalanced D hO S''.card S'' rfl (hΔ_of_sub S'' hS''_sub_SD) hno_S'' sk hsk_S'' hsk_unb
              have hπStar : ∃ πStar, (πStar = π1 ∨ πStar = π2) ∧ Before πStar a₁ bo := by
                simp at hQ_stop; rcases hQ_stop with rfl | rfl
                · exact ⟨π1, Or.inl rfl, before_of_head? hT''.1.1.1 hT''.2.1 ((hT''.1.1.2 bo).mpr hbo_S'') ha1_ne_bo.symm⟩
                · exact ⟨π2, Or.inr rfl, before_of_getLast? hT''.1.2.1.1 hT''.2.2 ((hT''.1.2.1.2 a₁).mpr ha1_S'') ha1_ne_bo⟩
              obtain ⟨πStar, hps, h1bo⟩ := hπStar
              obtain ⟨τ1, τ2, τ3, hτT, hτsub⟩ :=
                (gnyz_lemma3_antidir_path D hO h2reg Q.length S' Q rfl hQ3 hQ_anti bv sk hQ_head hQ_last
                  (Or.inl ⟨hQ1 ▸ hbt_s1, fun y hy hby => hQ1 ▸ hbt_out_S' y hy hby⟩)
                  π1 π2 π3 hT'' πStar hps).2
              exact hfinish_bt τ1 τ2 τ3 hτT (before_of_sublist hτsub hτT.1.2.1.1 h1bo)
            · -- **Subsubcase 3c1:** `Q` cannot be extended in `S'`!
              have hQ_max := hQ_end.resolve_left hQ_stop
              have ha1_SQm : a₁ ∈ SQm := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ ha1_Sm,
                fun hm => hQ_stop (hQ_rem a₁ (List.mem_toFinset.mp hm) (by simp) ▸ by simp)⟩
              have hbo_SQm : bo ∈ SQm := Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hbo_Sm,
                fun hm => hQ_stop (hQ_rem bo (List.mem_toFinset.mp hm) (by simp) ▸ by simp)⟩
              have ha1_unb_SQm : outDegS D SQm a₁ ≤ 1 ∨ inDegS D SQm a₁ ≤ 1 := by
                have hlt : outDegS D SQm a₁ < outDegS D Finset.univ a₁ :=
                  Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
                    ⟨Finset.filter_subset_filter _ (fun _ _ => Finset.mem_univ _), fun heq => by
                      have hm : x ∈ Finset.univ.filter (D.adj a₁) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha1x⟩
                      rw [← heq] at hm; exact (Finset.mem_erase.mp (hS'_sub_SD (Finset.mem_sdiff.mp (Finset.mem_filter.mp hm).1).1)).1 rfl⟩)
                left; have := (h2reg a₁).1; omega
              obtain ⟨π1, π2, π3, hTqm⟩ :=
                gnyz_lemma1_unbalanced D hO SQm.card SQm rfl
                  (hΔ_of_sub SQm (fun y hy => hS'_sub_SD (Finset.mem_sdiff.mp hy).1)) hno_SQm a₁ ha1_SQm ha1_unb_SQm
              have hsk_not_SQm : sk ∉ SQm := fun h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr (List.getElem_mem (by omega)))
              have hS''_ins : insert sk SQm = S'' := by ext y; simp [S'', SQm]
              -- Build a good `sk`-triple `T'` of `S''` with `sk :: π1` as first slot!
              have hT'_sk : ∃ α1 α2 α3, IsVTripleOn D S'' sk α1 α2 α3 ∧ List.Sublist π1 α1 := by
                rcases hQ_anti.2.2.1 (Q.length - 2) (by omega) with hf | hb
                · have hno_in : ∀ y ∈ SQm, ¬ D.adj y sk := fun y hy =>
                    hQ_max.1 (by simpa [sk, show Q.length - 2 + 1 = Q.length - 1 by omega] using hf)
                      y (Finset.mem_sdiff.mp hy).1 (fun hm => (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr hm))
                  refine ⟨sk :: π1, π2 ++ [sk], sk :: π3, ?_, List.sublist_cons_self _ _⟩
                  rw [← hS''_ins]
                  exact gnyz_obs2 hsk_not_SQm (isGoodTripleOn_rot hTqm.1 |> isGoodTripleOn_rot)
                    (isOrderOn_cons hTqm.1.2.2.1 hsk_not_SQm) (List.sublist_cons_self _ _)
                    (fun y hy => ⟨fun _ => before_asymm (before_cons_left
                      (fun h => hsk_not_SQm ((hTqm.1.2.2.1.2 _).mp h)) ((hTqm.1.2.2.1.2 y).mpr hy)),
                      fun h => absurd h (hno_in y hy)⟩)
                · have hno_out : ∀ y ∈ SQm, ¬ D.adj sk y := fun y hy =>
                    hQ_max.2 (by simpa [sk, show Q.length - 2 + 1 = Q.length - 1 by omega] using hb)
                      y (Finset.mem_sdiff.mp hy).1 (fun hm => (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr hm))
                  refine ⟨sk :: π1, π2 ++ [sk], π3 ++ [sk], ?_, List.sublist_cons_self _ _⟩
                  rw [← hS''_ins]
                  exact gnyz_obs2 hsk_not_SQm (isGoodTripleOn_rot hTqm.1 |> isGoodTripleOn_rot)
                    (isOrderOn_concat hTqm.1.2.2.1 hsk_not_SQm) (List.sublist_append_left _ _)
                    (fun y hy => ⟨fun h => absurd h (hno_out y hy),
                      fun _ => before_asymm (before_concat_right
                        (fun h => hsk_not_SQm ((hTqm.1.2.2.1.2 _).mp h)) ((hTqm.1.2.2.1.2 y).mpr hy))⟩)
              obtain ⟨α1, α2, α3, hTsk, hαsub⟩ := hT'_sk
              have h1bo_qm : Before π1 a₁ bo :=
                before_of_head? hTqm.1.1.1 hTqm.2.1 ((hTqm.1.1.2 bo).mpr hbo_SQm) ha1_ne_bo.symm
              by_cases hQ3 : 3 ≤ Q.length
              · obtain ⟨τ1, τ2, τ3, hτT, hτsub⟩ :=
                  (gnyz_lemma3_antidir_path D hO h2reg Q.length S' Q rfl hQ3 hQ_anti bv sk hQ_head hQ_last
                    (Or.inl ⟨hQ1 ▸ hbt_s1, fun y hy hby => hQ1 ▸ hbt_out_S' y hy hby⟩)
                    α1 α2 α3 hTsk α1 (Or.inl rfl)).2
                exact hfinish_bt τ1 τ2 τ3 hτT
                  (before_of_sublist (hαsub.trans hτsub) hτT.1.2.1.1 h1bo_qm)
              · -- `|Q| = 2`: `Q = [bv, s1]`, `sk = s1`, manually insert `s1` and `bv`!
                have hQ_eq2 : Q = [bv, s1] := List.ext_getElem (by simp; omega) fun i hi _ => by
                  match i with
                  | 0 =>
                    have := List.head?_eq_some_head (List.ne_nil_of_length_pos (by omega : 0 < Q.length))
                    rw [hQ_head] at this; simpa [List.head_eq_getElem] using (Option.some.inj this).symm
                  | 1 => exact hQ1
                have hsk_s1 : sk = s1 := by simpa [sk, show Q.length - 1 = 1 by omega] using hQ1
                have hbt_ne_s1 : bv ≠ s1 := fun h => D.loopless s1 (h ▸ hbt_s1)
                have hs1_no_in : ∀ y ∈ SQm, ¬ D.adj y s1 := fun y hy => by
                  have := hQ_max.1 (by simpa [hQ_eq2] using hbt_s1) y (Finset.mem_sdiff.mp hy).1
                    (fun hm => (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr hm))
                  simpa [hQ_eq2] using this
                have hbt_no_out : ∀ y ∈ SQm, ¬ D.adj bv y := fun y hy hby => by
                  have hys1 : y = s1 := hbt_out_S' y (Finset.mem_sdiff.mp hy).1 hby
                  exact (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr (by rw [hys1, hQ_eq2]; simp))
                have hbt_not_SQm : bv ∉ SQm := fun h => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr (by rw [hQ_eq2]; simp))
                have hs1_not_SQm : s1 ∉ SQm := hsk_s1 ▸ hsk_not_SQm
                have hS'_decomp : S' = insert bv (insert s1 SQm) := by
                  ext y; simp only [SQm, hQ_eq2, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
                    Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
                  constructor
                  · intro hy; by_cases h1 : y = bv; · exact Or.inl h1
                    by_cases h2 : y = s1; · exact Or.inr (Or.inl h2)
                    exact Or.inr (Or.inr ⟨hy, by simp [h1, h2]⟩)
                  · rintro (rfl | rfl | ⟨hy, _⟩) <;> assumption
                -- Good `bv`-triple of `S'`: `(bv :: s1 :: π3, s1 :: π1 ++ [bv], π2 ++ [bv, s1])`!
                let τ1 : List V := bv :: s1 :: π3
                let τ2 : List V := s1 :: π1 ++ [bv]
                let τ3 : List V := π2 ++ [bv, s1]
                have hτ_good : IsVTripleOn D S' bv τ1 τ2 τ3 := by
                  have ho1 : IsOrderOn S' τ1 := by
                    rw [hS'_decomp]; exact isOrderOn_cons (isOrderOn_cons hTqm.1.2.2.1 hs1_not_SQm)
                      (by simp [hbt_ne_s1, hbt_not_SQm])
                  have ho2 : IsOrderOn S' τ2 := by
                    rw [hS'_decomp, show τ2 = (s1 :: π1) ++ [bv] by simp [τ2]]
                    exact isOrderOn_concat (isOrderOn_cons hTqm.1.1 hs1_not_SQm)
                      (by simp [hbt_ne_s1, hbt_not_SQm])
                  have ho3 : IsOrderOn S' τ3 := by
                    have hswap : S' = insert s1 (insert bv SQm) := by
                      rw [hS'_decomp]; ext y; simp [or_left_comm]
                    rw [hswap, show τ3 = (π2 ++ [bv]) ++ [s1] by simp [τ3]]
                    exact isOrderOn_concat (isOrderOn_concat hTqm.1.2.1 hbt_not_SQm)
                      (by simp [hbt_ne_s1.symm, hs1_not_SQm])
                  have hmemS' : ∀ y ∈ S', y = bv ∨ y = s1 ∨ y ∈ SQm := fun y hy => by
                    rw [hS'_decomp] at hy; simpa using hy
                  have hbt_not_π1 : bv ∉ π1 := fun h => hbt_not_SQm ((hTqm.1.1.2 bv).mp h)
                  have hs1_not_π1 : s1 ∉ π1 := fun h => hs1_not_SQm ((hTqm.1.1.2 s1).mp h)
                  have hbt_not_π2 : bv ∉ π2 := fun h => hbt_not_SQm ((hTqm.1.2.1.2 bv).mp h)
                  have hs1_not_π2 : s1 ∉ π2 := fun h => hs1_not_SQm ((hTqm.1.2.1.2 s1).mp h)
                  have hbt_not_π3 : bv ∉ π3 := fun h => hbt_not_SQm ((hTqm.1.2.2.1.2 bv).mp h)
                  have hs1_not_π3 : s1 ∉ π3 := fun h => hs1_not_SQm ((hTqm.1.2.2.1.2 s1).mp h)
                  have hidx_cat2 : ∀ (σ : List V) (a b : V), a ∈ σ → b ∈ σ →
                      (Before (σ ++ [bv, s1]) b a ↔ Before σ b a) := fun σ a b ha hb => by
                    constructor
                    · rintro ⟨_, _, hlt⟩
                      rw [List.idxOf_append_of_mem hb, List.idxOf_append_of_mem ha] at hlt
                      exact ⟨hb, ha, hlt⟩
                    · rintro ⟨_, _, hlt⟩
                      exact ⟨List.mem_append_left _ hb, List.mem_append_left _ ha, by
                        rw [List.idxOf_append_of_mem hb, List.idxOf_append_of_mem ha]; exact hlt⟩
                  refine ⟨⟨ho1, ho2, ho3, fun u hu w hw huw => ?_⟩, rfl, by
                    rw [show τ2 = (s1 :: π1) ++ [bv] by rfl]; exact List.getLast?_concat⟩
                  rcases hmemS' u hu with hu_bt | hu_s1 | hu' <;> rcases hmemS' w hw with hw_bt | hw_s1 | hw'
                  · rw [hu_bt, hw_bt] at huw; exact absurd huw (D.loopless _)
                  · rw [hu_bt, hw_s1]
                    refine Or.inr (Or.inl ⟨?_, ?_, ?_⟩)
                    · exact before_asymm (before_cons_left (by simp [hbt_ne_s1, hbt_not_π3]) (List.mem_cons_self ..))
                    · exact before_concat_right (by simp [hbt_ne_s1, hbt_not_π1]) (List.mem_cons_self ..)
                    · refine before_asymm ⟨by simp [τ3], by simp [τ3], ?_⟩
                      simp only [τ3]
                      rw [List.idxOf_append_of_notMem hbt_not_π2, List.idxOf_append_of_notMem hs1_not_π2]
                      simp [List.idxOf_cons_self, List.idxOf_cons_ne, hbt_ne_s1]
                  · rw [hu_bt] at huw; exact absurd huw (hbt_no_out w hw')
                  · rw [hu_s1, hw_bt] at huw; exact absurd huw (hO bv s1 hbt_s1)
                  · rw [hu_s1, hw_s1] at huw; exact absurd huw (D.loopless _)
                  · rw [hu_s1]
                    refine Or.inr (Or.inr ⟨?_, ?_, ?_⟩)
                    · have hsw : Before (s1 :: π3) s1 w := before_cons_left hs1_not_π3 ((hTqm.1.2.2.1.2 w).mpr hw')
                      exact before_asymm ⟨List.mem_cons_of_mem _ hsw.1, List.mem_cons_of_mem _ hsw.2.1, by
                        have hwb' : bv ≠ w := Ne.symm (fun h : w = bv => hbt_not_SQm (h ▸ hw'))
                        have h1' : τ1.idxOf s1 = (s1 :: π3).idxOf s1 + 1 := List.idxOf_cons_ne _ hbt_ne_s1
                        have h2' : τ1.idxOf w = (s1 :: π3).idxOf w + 1 := List.idxOf_cons_ne _ hwb'
                        rw [h1', h2']
                        exact Nat.succ_lt_succ hsw.2.2⟩
                    · exact before_asymm (before_of_sublist (List.sublist_append_left _ _) ho2.1
                        (before_cons_left hs1_not_π1 ((hTqm.1.1.2 w).mpr hw')))
                    · rw [show τ3 = (π2 ++ [bv]) ++ [s1] by simp [τ3]]
                      exact before_concat_right (by simp [hs1_not_π2, hbt_ne_s1.symm])
                        (List.mem_append_left _ ((hTqm.1.2.1.2 w).mpr hw'))
                  · rw [hw_bt]
                    refine Or.inl ⟨before_cons_left (by simp [hbt_ne_s1, hbt_not_π3])
                        (List.mem_cons_of_mem _ ((hTqm.1.2.2.1.2 u).mpr hu')), ?_, ?_⟩
                    · exact before_asymm (before_concat_right (by simp [hbt_ne_s1, hbt_not_π1])
                        (List.mem_cons_of_mem _ ((hTqm.1.1.2 u).mpr hu')))
                    · refine before_asymm ⟨List.mem_append_left _ ((hTqm.1.2.1.2 u).mpr hu'), by simp [τ3], ?_⟩
                      simp only [τ3]
                      rw [List.idxOf_append_of_mem ((hTqm.1.2.1.2 u).mpr hu'),
                          List.idxOf_append_of_notMem hbt_not_π2]
                      have := List.idxOf_lt_length_of_mem ((hTqm.1.2.1.2 u).mpr hu')
                      simp; omega
                  · rw [hw_s1] at huw; exact absurd huw (hs1_no_in u hu')
                  · have h1_eq : Before τ1 w u ↔ Before π3 w u := by
                      have hu3 := (hTqm.1.2.2.1.2 u).mpr hu'
                      have hw3 := (hTqm.1.2.2.1.2 w).mpr hw'
                      have hub : u ≠ bv := fun h => hbt_not_SQm (h ▸ hu')
                      have hwb : w ≠ bv := fun h => hbt_not_SQm (h ▸ hw')
                      have hus : u ≠ s1 := fun h => hs1_not_SQm (h ▸ hu')
                      have hws : w ≠ s1 := fun h => hs1_not_SQm (h ▸ hw')
                      simp [τ1, Before, hu3, hw3, List.idxOf_cons_ne _ hub.symm, List.idxOf_cons_ne _ hwb.symm,
                        List.idxOf_cons_ne _ hus.symm, List.idxOf_cons_ne _ hws.symm]
                    have h2_eq : Before τ2 w u ↔ Before π1 w u := by
                      have hu1 := (hTqm.1.1.2 u).mpr hu'
                      have hw1 := (hTqm.1.1.2 w).mpr hw'
                      have hus : s1 ≠ u := Ne.symm (fun h => hs1_not_SQm (h ▸ hu'))
                      have hws : s1 ≠ w := Ne.symm (fun h => hs1_not_SQm (h ▸ hw'))
                      have hτ2 : τ2 = (s1 :: π1) ++ [bv] := by simp [τ2]
                      constructor
                      · rintro ⟨_, _, hlt⟩
                        rw [hτ2, List.idxOf_append_of_mem (List.mem_cons_of_mem _ hw1),
                            List.idxOf_append_of_mem (List.mem_cons_of_mem _ hu1),
                            List.idxOf_cons_ne _ hws, List.idxOf_cons_ne _ hus, Nat.succ_lt_succ_iff] at hlt
                        exact ⟨hw1, hu1, hlt⟩
                      · rintro ⟨_, _, hlt⟩
                        refine ⟨by rw [hτ2]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hw1),
                                by rw [hτ2]; exact List.mem_append_left _ (List.mem_cons_of_mem _ hu1), ?_⟩
                        rw [hτ2, List.idxOf_append_of_mem (List.mem_cons_of_mem _ hw1),
                            List.idxOf_append_of_mem (List.mem_cons_of_mem _ hu1),
                            List.idxOf_cons_ne _ hws, List.idxOf_cons_ne _ hus]
                        exact Nat.succ_lt_succ hlt
                    rw [h1_eq, h2_eq, hidx_cat2 π2 u w ((hTqm.1.2.1.2 u).mpr hu') ((hTqm.1.2.1.2 w).mpr hw')]
                    rcases hTqm.1.2.2.2 u hu' w hw' huw with h | h | h
                    · exact Or.inr (Or.inl ⟨h.2.2, h.1, h.2.1⟩)
                    · exact Or.inr (Or.inr ⟨h.2.2, h.1, h.2.1⟩)
                    · exact Or.inl ⟨h.2.2, h.1, h.2.1⟩
                have h1bo_τ : Before τ2 a₁ bo :=
                  before_of_sublist ((List.sublist_cons_self s1 π1).trans (List.sublist_append_left _ [bv]))
                    hτ_good.1.2.1.1 h1bo_qm
                exact hfinish_bt τ1 τ2 τ3 hτ_good h1bo_τ
      rcases hxl_b with h1 | h2
      · exact hcase3 b₁ b₂ (by simp) (by simp) hb12_ne h1
      · exact hcase3 b₂ b₁ (by simp) (by simp) hb12_ne.symm h2
  · -- **Case 1:** `P` cannot be extended in `SD`!
    have hP_max := hP_end.resolve_left hstop
    have ha1_Sm : a₁ ∈ Sm := Finset.mem_sdiff.mpr ⟨ha1_SD, fun hm =>
      hstop (hP_rem a₁ (List.mem_toFinset.mp hm) (by simp) ▸ by simp)⟩
    have hb1_Sm : b₁ ∈ Sm := Finset.mem_sdiff.mpr ⟨hb1_SD, fun hm =>
      hstop (hP_rem b₁ (List.mem_toFinset.mp hm) (by simp) ▸ by simp)⟩
    have hb2_Sm : b₂ ∈ Sm := Finset.mem_sdiff.mpr ⟨hb2_SD, fun hm =>
      hstop (hP_rem b₂ (List.mem_toFinset.mp hm) (by simp) ▸ by simp)⟩
    obtain ⟨π1, π2, π3, hTm⟩ :=
      gnyz_lemma1_unbalanced D hO Sm.card Sm rfl
        (hΔ_of_sub Sm (fun y hy => (Finset.mem_sdiff.mp hy).1)) hno_Sm a₁ ha1_Sm (ha1_unb P.toFinset ha1_Sm)
    have hT' : ∃ α1 α2 α3, IsVTripleOn D S' xl α1 α2 α3 ∧ List.Sublist π1 α1 := by
      rcases hP_anti.2.2.1 (P.length - 2) (by omega) with hf | hb
      · have hno_in : ∀ y ∈ Sm, ¬ D.adj y xl := fun y hy =>
          hP_max.1 (by simpa [xl, show P.length - 2 + 1 = P.length - 1 by omega] using hf)
            y (Finset.mem_sdiff.mp hy).1 (fun hm => (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr hm))
        refine ⟨xl :: π1, π2 ++ [xl], xl :: π3, ?_, List.sublist_cons_self _ _⟩
        rw [← hS'_ins]
        exact gnyz_obs2 hxl_not_Sm (isGoodTripleOn_rot hTm.1 |> isGoodTripleOn_rot)
          (isOrderOn_cons hTm.1.2.2.1 hxl_not_Sm) (List.sublist_cons_self _ _)
          (fun y hy => ⟨fun _ => before_asymm (before_cons_left
            (fun h => hxl_not_Sm ((hTm.1.2.2.1.2 _).mp h)) ((hTm.1.2.2.1.2 y).mpr hy)),
            fun h => absurd h (hno_in y hy)⟩)
      · have hno_out : ∀ y ∈ Sm, ¬ D.adj xl y := fun y hy =>
          hP_max.2 (by simpa [xl, show P.length - 2 + 1 = P.length - 1 by omega] using hb)
            y (Finset.mem_sdiff.mp hy).1 (fun hm => (Finset.mem_sdiff.mp hy).2 (List.mem_toFinset.mpr hm))
        refine ⟨xl :: π1, π2 ++ [xl], π3 ++ [xl], ?_, List.sublist_cons_self _ _⟩
        rw [← hS'_ins]
        exact gnyz_obs2 hxl_not_Sm (isGoodTripleOn_rot hTm.1 |> isGoodTripleOn_rot)
          (isOrderOn_concat hTm.1.2.2.1 hxl_not_Sm) (List.sublist_append_left _ _)
          (fun y hy => ⟨fun h => absurd h (hno_out y hy),
            fun _ => before_asymm (before_concat_right
              (fun h => hxl_not_Sm ((hTm.1.2.2.1.2 _).mp h)) ((hTm.1.2.2.1.2 y).mpr hy))⟩)
    obtain ⟨α1, α2, α3, hTxl, hαsub⟩ := hT'
    obtain ⟨σ1, σ2, σ3, hσT, hσsub⟩ := hliftP α1 α2 α3 hTxl α1 (Or.inl rfl)
    exact hfinish σ1 σ2 σ3 hσT
      (before_of_sublist (hαsub.trans hσsub) hσT.1.1.1
        (before_of_head? hTm.1.1.1 hTm.2.1 ((hTm.1.1.2 b₁).mpr hb1_Sm) ha1_ne_b1.symm))
      (before_of_sublist (hαsub.trans hσsub) hσT.1.1.1
        (before_of_head? hTm.1.1.1 hTm.2.1 ((hTm.1.1.2 b₂).mpr hb2_Sm) ha1_ne_b2.symm))

/-- **Gutin–Nielsen–Yeo–Zhou Theorem 1 (`arXiv:2501.06935v3`, Dec 2025): `fasd(4, 3) = 3`!**
Every finite oriented graph (directed girth `≥ 3`) of underlying maximum total degree `≤ 4`
decomposes into `3` pairwise arc-disjoint feedback arc sets. -/
theorem fasd_maxDeg4_girth3 [Fintype V] [DecidableEq V] (D : Digraph V)
    (hO : D.IsOriented) (hΔ : maxTotalDegLe D 4) :
    HasFASDecomposition D 3 := by
  -- Reduce to connected components, each admitting a good triple!
  suffices hgood : ∀ (S : Finset V), (∀ v ∈ S, totalDegS D S v ≤ 4) →
      ∃ σ₁ σ₂ σ₃ : List V, IsGoodTripleOn D S σ₁ σ₂ σ₃ by
    obtain ⟨σ₁, σ₂, σ₃, hT⟩ := hgood Finset.univ (fun v _ => hΔ v)
    exact hasFASDecomposition_three_of_goodTriple hT
  intro S
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    intro hΔS
    by_cases h0 : n = 0
    · have hemp : S = ∅ := Finset.card_eq_zero.mp (hn ▸ h0)
      subst hemp
      exact ⟨[], [], [], ⟨List.nodup_nil, by simp⟩, ⟨List.nodup_nil, by simp⟩,
        ⟨List.nodup_nil, by simp⟩, fun _ h => absurd h (Finset.notMem_empty _)⟩
    · have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨r, hrS⟩ := hSne
      let C : Finset V := S.filter fun u =>
        Relation.ReflTransGen (fun a b => a ∈ S ∧ b ∈ S ∧ D.undirAdj a b) r u
      have hrC : r ∈ C := Finset.mem_filter.mpr ⟨hrS, .refl⟩
      have hC_sub : C ⊆ S := Finset.filter_subset _ _
      have hC_closed : ∀ v ∈ C, ∀ u ∈ S, D.undirAdj v u → u ∈ C := fun v hv u hu hvu =>
        Finset.mem_filter.mpr ⟨hu, (Finset.mem_filter.mp hv).2.tail ⟨hC_sub hv, hu, hvu⟩⟩
      have hcomp_good : ∃ σ₁ σ₂ σ₃ : List V, IsGoodTripleOn D C σ₁ σ₂ σ₃ := by
        by_cases h2r : ∀ v ∈ C, outDegS D C v = 2 ∧ inDegS D C v = 2
        · -- `D[C]` is a connected 2-regular oriented graph!
          let DC : Digraph {v : V // v ∈ C} := D.induce (· ∈ C)
          have hDC_O : DC.IsOriented := fun u v h1 h2 => hO u.1 v.1 h1 h2
          have hDC_2r : ∀ v : {v : V // v ∈ C},
              outDegS DC Finset.univ v = 2 ∧ inDegS DC Finset.univ v = 2 := by
            intro v
            have ho : outDegS DC Finset.univ v = outDegS D C v.1 :=
              Finset.card_bij (fun u _ => u.1)
                (fun u hu => Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
            have hi : inDegS DC Finset.univ v = inDegS D C v.1 :=
              Finset.card_bij (fun u _ => u.1)
                (fun u hu => Finset.mem_filter.mpr ⟨u.2, (Finset.mem_filter.mp hu).2⟩)
                (fun _ _ _ _ h => Subtype.ext h)
                (fun u hu => ⟨⟨u, (Finset.mem_filter.mp hu).1⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hu).2⟩, rfl⟩)
            rw [ho, hi]; exact h2r v.1 v.2
          have hDC_conn : ∀ u v : {v : V // v ∈ C}, Relation.ReflTransGen DC.undirAdj u v := by
            have hfrom_r : ∀ v : {v : V // v ∈ C},
                Relation.ReflTransGen DC.undirAdj ⟨r, hrC⟩ v := by
              intro v
              have go : ∀ {a b : V}
                  (hr : Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.undirAdj x y) a b)
                  (ha : a ∈ C) (hb : b ∈ C),
                  Relation.ReflTransGen DC.undirAdj ⟨a, ha⟩ ⟨b, hb⟩ := by
                intro a b hr
                induction hr with
                | refl => intro _ _; exact .refl
                | @tail p q h1 h2 ih =>
                  intro ha hq
                  have hp : p ∈ C := hC_closed q hq p h2.1 h2.2.2.symm
                  exact (ih ha hp).tail h2.2.2
              exact go (Finset.mem_filter.mp v.2).2 hrC v.2
            have hsymm : ∀ {a b : {v : V // v ∈ C}},
                Relation.ReflTransGen DC.undirAdj a b →
                Relation.ReflTransGen DC.undirAdj b a := by
              intro a b h; induction h with
              | refl => exact .refl
              | tail _ hstep ih => exact .head hstep.symm ih
            intro u v; exact (hsymm (hfrom_r u)).trans (hfrom_r v)
          have : Nonempty {v : V // v ∈ C} := ⟨⟨r, hrC⟩⟩
          have hDC_good : ∃ σ₁ σ₂ σ₃ : List {v : V // v ∈ C},
              IsGoodTripleOn DC Finset.univ σ₁ σ₂ σ₃ := by
            by_cases htf : ∃ u v w : {v : V // v ∈ C}, DC.adj u v ∧ DC.adj u w ∧ DC.adj v w
            · rcases htf with ⟨u, v, w, huv, huw, hvw⟩
              exact gnyz_lemma2_transitive_triangle DC hDC_O hDC_2r hDC_conn huv huw hvw
            · exact gnyz_thm1_connected_2reg_tf DC hDC_O hDC_2r hDC_conn (fun u v w h => htf ⟨u, v, w, h⟩)
          obtain ⟨σ₁, σ₂, σ₃, h1, h2, h3, hxor⟩ := hDC_good
          have hidx_map : ∀ (σ : List {v : V // v ∈ C}) (x : {v : V // v ∈ C}),
              (σ.map Subtype.val).idxOf x.1 = σ.idxOf x := by
            intro σ x; induction σ with
            | nil => simp
            | cons a t ih =>
              simp only [List.map_cons]
              by_cases hax : a = x
              · subst hax; simp
              · have hne : a.1 ≠ x.1 := fun h => hax (Subtype.ext h)
                simp only [List.idxOf_cons_ne _ hne, List.idxOf_cons_ne _ hax]
                exact congrArg Nat.succ ih
          have hmap_ord : ∀ σ : List {v : V // v ∈ C}, IsOrderOn Finset.univ σ →
              IsOrderOn C (σ.map Subtype.val) := fun σ hσ =>
            ⟨hσ.1.map Subtype.val_injective, fun x => by
              simp only [List.mem_map]
              constructor
              · rintro ⟨t, _, rfl⟩; exact t.2
              · intro hx; exact ⟨⟨x, hx⟩, (hσ.2 ⟨x, hx⟩).mpr (Finset.mem_univ _), rfl⟩⟩
          have hmap_bef : ∀ (σ : List {v : V // v ∈ C}) (a b : {v : V // v ∈ C}),
              (Before (σ.map Subtype.val) b.1 a.1 ↔ Before σ b a) := fun σ a b => by
            constructor
            · rintro ⟨hb, ha, hlt⟩
              have hb' : b ∈ σ := by
                rcases List.mem_map.mp hb with ⟨t, ht, hte⟩; exact (Subtype.ext hte : t = b) ▸ ht
              have ha' : a ∈ σ := by
                rcases List.mem_map.mp ha with ⟨t, ht, hte⟩; exact (Subtype.ext hte : t = a) ▸ ht
              rw [hidx_map σ b, hidx_map σ a] at hlt
              exact ⟨hb', ha', by convert hlt⟩
            · rintro ⟨hb, ha, hlt⟩
              refine ⟨List.mem_map_of_mem hb, List.mem_map_of_mem ha, ?_⟩
              rw [hidx_map σ b, hidx_map σ a]
              convert hlt
          exact ⟨σ₁.map Subtype.val, σ₂.map Subtype.val, σ₃.map Subtype.val,
            hmap_ord σ₁ h1, hmap_ord σ₂ h2, hmap_ord σ₃ h3, fun u hu w hw huw => by
              simp only [hmap_bef σ₁ ⟨u, hu⟩ ⟨w, hw⟩, hmap_bef σ₂ ⟨u, hu⟩ ⟨w, hw⟩,
                hmap_bef σ₃ ⟨u, hu⟩ ⟨w, hw⟩]
              exact hxor ⟨u, hu⟩ (Finset.mem_univ _) ⟨w, hw⟩ (Finset.mem_univ _) huw⟩
        · push Not at h2r
          have hΔC : ∀ v ∈ C, totalDegS D C v ≤ 4 := fun v hv => by
            have := hΔS v (hC_sub hv)
            have h1 := Finset.card_le_card (Finset.filter_subset_filter (D.adj v) hC_sub)
            have h2 := Finset.card_le_card (Finset.filter_subset_filter (fun u => D.adj u v) hC_sub)
            change outDegS D C v + inDegS D C v ≤ 4
            change outDegS D S v + inDegS D S v ≤ 4 at this
            change outDegS D C v ≤ outDegS D S v at h1
            change inDegS D C v ≤ inDegS D S v at h2
            omega
          have hnoC : NoTwoRegComp D C := fun K hK hKsub hKcl => by
            obtain ⟨v₀, hv₀, hv₀_not⟩ := h2r
            have hKeq : K = C := by
              obtain ⟨k0, hk0⟩ := hK
              have hfrom : ∀ {a b : V}
                  (hr : Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.undirAdj x y) a b),
                  a ∈ K → b ∈ K := fun hr => by
                induction hr with
                | refl => exact id
                | @tail p q _ hpq ih =>
                  intro ha; exact hKcl p (ih ha) q (hC_closed p (hKsub (ih ha)) q hpq.2.1 hpq.2.2) hpq.2.2
              have hsymm : ∀ {a b : V},
                  Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.undirAdj x y) a b →
                  Relation.ReflTransGen (fun x y => x ∈ S ∧ y ∈ S ∧ D.undirAdj x y) b a := fun h => by
                induction h with
                | refl => exact .refl
                | tail _ hs ih => exact .head ⟨hs.2.1, hs.1, hs.2.2.symm⟩ ih
              exact Finset.Subset.antisymm hKsub fun y hy =>
                hfrom ((hsymm (Finset.mem_filter.mp (hKsub hk0)).2).trans (Finset.mem_filter.mp hy).2) hk0
            rw [hKeq]
            exact ⟨v₀, hv₀, fun ⟨h1, h2⟩ => hv₀_not h1 h2⟩
          obtain ⟨v, hvC, hunb⟩ := exists_unbalanced_of_noTwoRegComp ⟨r, hrC⟩ hΔC hnoC
          obtain ⟨σ₁, σ₂, σ₃, hT⟩ := gnyz_lemma1_unbalanced D hO C.card C rfl hΔC hnoC v hvC hunb
          exact ⟨σ₁, σ₂, σ₃, hT.1⟩
      -- Glue component `C` with `S \ C` (no edges between them!).
      let R := S \ C
      have hR_lt : R.card < n := by
        rw [← hn]; refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.sdiff_subset, fun heq => (Finset.mem_sdiff.mp (heq ▸ hrS)).2 hrC⟩)
      have hΔR : ∀ v ∈ R, totalDegS D R v ≤ 4 := fun v hv => by
        have hS := hΔS v (Finset.mem_sdiff.mp hv).1
        have h1 : outDegS D R v ≤ outDegS D S v :=
          Finset.card_le_card (Finset.filter_subset_filter (D.adj v) Finset.sdiff_subset)
        have h2 : inDegS D R v ≤ inDegS D S v :=
          Finset.card_le_card (Finset.filter_subset_filter (fun u => D.adj u v) Finset.sdiff_subset)
        change outDegS D R v + inDegS D R v ≤ 4
        change outDegS D S v + inDegS D S v ≤ 4 at hS
        omega
      obtain ⟨τ₁, τ₂, τ₃, hR1, hR2, hR3, hRxor⟩ := ih R.card hR_lt R rfl hΔR
      obtain ⟨σ₁, σ₂, σ₃, hC1, hC2, hC3, hCxor⟩ := hcomp_good
      have hglue_ord : ∀ (α β : List V), IsOrderOn C α → IsOrderOn R β → IsOrderOn S (α ++ β) :=
        fun α β hα hβ => ⟨List.nodup_append.mpr ⟨hα.1, hβ.1, fun a ha b hb heq => by
            subst heq; exact (Finset.mem_sdiff.mp ((hβ.2 a).mp hb)).2 ((hα.2 a).mp ha)⟩,
          fun x => by
            simp only [List.mem_append, hα.2 x, hβ.2 x, R, Finset.mem_sdiff]
            exact ⟨fun h => h.elim (fun h1 => hC_sub h1) And.left,
                   fun hx => by by_cases hc : x ∈ C; exact Or.inl hc; exact Or.inr ⟨hx, hc⟩⟩⟩
      have hglue_befC : ∀ (α β : List V) (a : V) (_ : a ∈ C) (b : V) (_ : b ∈ C), IsOrderOn C α →
          (Before (α ++ β) b a ↔ Before α b a) := fun α β a ha b hb hα => by
        simp [Before, List.idxOf_append_of_mem ((hα.2 a).mpr ha),
          List.idxOf_append_of_mem ((hα.2 b).mpr hb), (hα.2 a).mpr ha, (hα.2 b).mpr hb]
      have hglue_befR : ∀ (α β : List V) (a : V) (_ : a ∈ R) (b : V) (_ : b ∈ R), IsOrderOn C α → IsOrderOn R β →
          (Before (α ++ β) b a ↔ Before β b a) := fun α β a ha b hb hα hβ => by
        have ha' : a ∉ α := fun h => (Finset.mem_sdiff.mp ha).2 ((hα.2 a).mp h)
        have hb' : b ∉ α := fun h => (Finset.mem_sdiff.mp hb).2 ((hα.2 b).mp h)
        simp [Before, List.idxOf_append_of_notMem ha', List.idxOf_append_of_notMem hb',
          (hβ.2 a).mpr ha, (hβ.2 b).mpr hb]
      refine ⟨σ₁ ++ τ₁, σ₂ ++ τ₂, σ₃ ++ τ₃, hglue_ord σ₁ τ₁ hC1 hR1,
        hglue_ord σ₂ τ₂ hC2 hR2, hglue_ord σ₃ τ₃ hC3 hR3, fun u hu w hw huw => ?_⟩
      by_cases huC : u ∈ C
      · have hwC : w ∈ C := hC_closed u huC w hw (Or.inl huw)
        simp only [hglue_befC σ₁ τ₁ u huC w hwC hC1, hglue_befC σ₂ τ₂ u huC w hwC hC2,
          hglue_befC σ₃ τ₃ u huC w hwC hC3]
        exact hCxor u huC w hwC huw
      · have hwC : w ∉ C := fun h => huC (hC_closed w h u hu (Or.inr huw))
        have huR : u ∈ R := Finset.mem_sdiff.mpr ⟨hu, huC⟩
        have hwR : w ∈ R := Finset.mem_sdiff.mpr ⟨hw, hwC⟩
        simp only [hglue_befR σ₁ τ₁ u huR w hwR hC1 hR1, hglue_befR σ₂ τ₂ u huR w hwR hC2 hR2,
          hglue_befR σ₃ τ₃ u huR w hwR hC3 hR3]
        exact hRxor u huR w hwR huw

/-- Weighted corollary of `fasd_maxDeg4_girth3`: every weighted oriented graph with `Δ ≤ 4` has a
feedback arc set of weight at most `w(A) / 3`. -/
theorem exists_fas_weight_le_third_of_maxDeg4 [Fintype V] [DecidableEq V] (D : Digraph V)
    (hO : D.IsOriented) (hΔ : maxTotalDegLe D 4) (w : V × V → ℕ) :
    ∃ F : Finset (V × V), F ⊆ digraphArcs D ∧ IsFAS D F ∧
      3 * (∑ e ∈ F, w e) ≤ ∑ e ∈ digraphArcs D, w e :=
  exists_fas_weight_le_div_of_fasd (by decide) (fasd_maxDeg4_girth3 D hO hΔ) w


/-! ### Subcubic Oriented Graphs of Girth `3, 4, 5`: `fasd(3, g) = g` (GNYZ Theorem 2) -/

/-- Special 5-arc-coloring of `D[S]`: good, and for every `x ∈ WQ`, `A⁻(x)` and `A⁺(x)` are
each monochromatic. -/
def IsSpecial5 [DecidableEq V] (D : Digraph V) (S WQ : Finset V)
    (c : V × V → Fin 5) : Prop :=
  IsGoodColoringOn D S 5 c ∧
  ∀ x ∈ WQ,
    (∀ e₁ ∈ inArcsOf D S x, ∀ e₂ ∈ inArcsOf D S x, c e₁ = c e₂) ∧
    (∀ e₁ ∈ outArcsOf D S x, ∀ e₂ ∈ outArcsOf D S x, c e₁ = c e₂)

/-- Every internal vertex of `R` has `d⁺ = d⁻ = 1` in `D[S]`, and consecutive vertices form arcs. -/
def IsX11Path [DecidableEq V] (D : Digraph V) (S : Finset V) (R : List V) : Prop :=
  2 ≤ R.length ∧ R.Nodup ∧ (∀ x ∈ R, x ∈ S) ∧
  (∀ i : ℕ, (hi : i + 1 < R.length) → D.adj (R[i]'(by omega)) (R[i + 1]'hi)) ∧
  (∀ i : ℕ, 0 < i → (hi : i + 1 < R.length) →
    outDegS D S (R[i]'(by omega)) = 1 ∧ inDegS D S (R[i]'(by omega)) = 1)

/-- Any directed cycle in `D[S]` hitting one arc of an `IsX11Path` traverses ALL arcs of `R`. -/
private lemma cycle_hits_all_of_isX11Path [DecidableEq V] {D : Digraph V} {S : Finset V}
    {R : List V} (hR : IsX11Path D S R)
    {l : List V} (h2 : 2 ≤ l.length) (hlC : IsDirCycle D l) (hlS : ∀ x ∈ l, x ∈ S)
    {i₀ : ℕ} (hi₀ : i₀ + 1 < R.length)
    (hhit : ∃ k : Fin l.length,
      l.get k = R[i₀]'(by omega) ∧ l.get (cycNext (by omega) k) = R[i₀ + 1]'hi₀) :
    ∀ (i : ℕ) (hi : i + 1 < R.length),
      ∃ k : Fin l.length,
        l.get k = R[i]'(by omega) ∧ l.get (cycNext (by omega) k) = R[i + 1]'hi := by
  rcases hR with ⟨hR2, _, hRmem, hRadj, hRdeg⟩
  rcases hlC with ⟨_, _, hladj⟩
  have huniq_out : ∀ {a b c : V}, a ∈ S → b ∈ S → c ∈ S →
      outDegS D S a = 1 → D.adj a b → D.adj a c → b = c := by
    intro a b c _ hb hc hd hab hac
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hd
    have h1 := Finset.mem_singleton.mp (hu ▸ Finset.mem_filter.mpr ⟨hb, hab⟩)
    have h2' := Finset.mem_singleton.mp (hu ▸ Finset.mem_filter.mpr ⟨hc, hac⟩)
    exact h1.trans h2'.symm
  have huniq_in : ∀ {a b c : V}, a ∈ S → b ∈ S → c ∈ S →
      inDegS D S a = 1 → D.adj b a → D.adj c a → b = c := by
    intro a b c _ hb hc hd hba hca
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hd
    have h1 := Finset.mem_singleton.mp (hu ▸ Finset.mem_filter.mpr ⟨hb, hba⟩)
    have h2' := Finset.mem_singleton.mp (hu ▸ Finset.mem_filter.mpr ⟨hc, hca⟩)
    exact h1.trans h2'.symm
  have hfwd : ∀ (j : ℕ) (hj : j + 1 < R.length), i₀ ≤ j →
      ∃ k : Fin l.length,
        l.get k = R[j]'(by omega) ∧ l.get (cycNext (by omega) k) = R[j + 1]'hj := by
    intro j hj hij
    induction j with
    | zero =>
      have : i₀ = 0 := by omega
      subst this; exact hhit
    | succ j ih =>
      by_cases heq : i₀ = j + 1
      · subst heq; exact hhit
      · obtain ⟨k, hk1, hk2⟩ := ih (by omega) (by omega)
        let k1 := cycNext (by omega : 0 < l.length) k
        let k2 := cycNext (by omega : 0 < l.length) k1
        have hdeg := (hRdeg (j + 1) (by omega) hj).1
        have hnxt := huniq_out (hRmem _ (List.getElem_mem (by omega)))
          (hlS _ (List.get_mem _ k2)) (hRmem _ (List.getElem_mem hj)) hdeg
          (hk2 ▸ hladj k1) (hRadj (j + 1) hj)
        exact ⟨k1, hk2, hnxt⟩
  have hbwd : ∀ (d : ℕ) (hd : d ≤ i₀),
      ∃ k : Fin l.length,
        l.get k = R[i₀ - d]'(by omega) ∧
        l.get (cycNext (by omega) k) = R[i₀ - d + 1]'(by omega) := by
    intro d hd
    induction d with
    | zero => simpa using hhit
    | succ d ih =>
      obtain ⟨k, hk1, _⟩ := ih (by omega)
      let k0 := cycPrev (by omega : 0 < l.length) k
      have hnxt_k0 : cycNext (by omega : 0 < l.length) k0 = k := cycNext_cycPrev _ k
      have hdeg := (hRdeg (i₀ - d) (by omega) (by omega)).2
      have hprev : l.get k0 = R[i₀ - (d + 1)]'(by omega) :=
        huniq_in (hRmem (R[i₀ - d]'(by omega)) (List.getElem_mem (by omega)))
          (hlS _ (List.get_mem _ k0))
          (hRmem (R[i₀ - (d + 1)]'(by omega)) (List.getElem_mem (by omega)))
          hdeg
          (by have := hladj k0; rwa [hnxt_k0, hk1] at this)
          (by have h := hRadj (i₀ - (d + 1)) (by omega)
              have heq : R[i₀ - (d + 1) + 1]'(by omega) = R[i₀ - d]'(by omega) := by congr 1; omega
              rwa [heq] at h)
      refine ⟨k0, hprev, ?_⟩
      rw [hnxt_k0, hk1]
      congr 1; omega
  intro i hi
  by_cases hle : i₀ ≤ i
  · exact hfwd i hi hle
  · have := hbwd (i₀ - i) (by omega)
    simpa [show i₀ - (i₀ - i) = i by omega] using this

/-- **GNYZ Claim F:** Permuting or duplicate-recoloring along an `IsX11Path` whose endpoints lie
outside `WQ` preserves `IsSpecial5`. -/
private lemma isSpecial5_modify_path [DecidableEq V] {D : Digraph V} {S WQ : Finset V}
    {c c' : V × V → Fin 5} {R : List V} (hR : IsX11Path D S R)
    (h0_out : R[0]'(by have := hR.1; omega) ∉ WQ)
    (hL_out : R[R.length - 1]'(by have := hR.1; omega) ∉ WQ)
    (_hWQ_deg : ∀ x ∈ WQ, outDegS D S x ≤ 1 ∧ inDegS D S x ≤ 1 → True)
    (_hWQ_single : ∀ x ∈ WQ, ∀ i : ℕ, 0 < i → (hi : i + 1 < R.length) →
      x = R[i]'(by omega) → True)
    (hsp : IsSpecial5 D S WQ c)
    (hagree : ∀ e : V × V,
      (∀ (i : ℕ) (hi : i + 1 < R.length), e ≠ (R[i]'(by omega), R[i + 1]'hi)) → c' e = c e)
    (hcov : ∀ col : Fin 5,
      (∃ (i : ℕ) (hi : i + 1 < R.length), c (R[i]'(by omega), R[i + 1]'hi) = col) →
      (∃ (j : ℕ) (hj : j + 1 < R.length), c' (R[j]'(by omega), R[j + 1]'hj) = col)) :
    IsSpecial5 D S WQ c' := by
  have hR2 := hR.1
  have hRmem_nd := hR.2.1
  have hRdeg := hR.2.2.2.2
  refine ⟨?_, fun x hx => ?_⟩
  · rw [isGoodColoringOn_iff_cycles]
    intro l h2 hlC hlS col
    obtain ⟨k, hk⟩ := (isGoodColoringOn_iff_cycles D S 5 c).mp hsp.1 l h2 hlC hlS col
    by_cases hhit : ∃ (i : ℕ) (hi : i + 1 < R.length),
        (l.get k, l.get (cycNext (by omega) k)) = (R[i]'(by omega), R[i + 1]'hi)
    · rcases hhit with ⟨i, hi, heq⟩
      obtain ⟨j, hj, hcj⟩ := hcov col ⟨i, hi, by rwa [← heq]⟩
      obtain ⟨k', hk1, hk2⟩ := cycle_hits_all_of_isX11Path hR h2 hlC hlS hi
        ⟨k, congrArg Prod.fst heq, congrArg Prod.snd heq⟩ j hj
      exact ⟨k', by rw [hk1, hk2]; exact hcj⟩
    · push Not at hhit
      exact ⟨k, (hagree _ hhit).trans hk⟩
  · have hmono : ∀ (i : ℕ) (hi : i + 1 < R.length),
        R[i + 1]'hi = x → inDegS D S x = 1 := fun i hi hx_eq => by
      have hneL : i + 1 ≠ R.length - 1 := fun heq => hL_out (by
        have : R[R.length - 1]'(by omega) = x := by
          rw [show R[R.length - 1]'(by omega) = R[i + 1]'hi by congr 1; exact heq.symm]
          exact hx_eq
        rwa [this])
      exact (hRdeg (i + 1) (by omega) (by omega)).2 |> fun h => by
        rw [show R[i + 1]'hi = x from hx_eq] at h; exact h
    have hmono_out : ∀ (i : ℕ) (hi : i + 1 < R.length),
        R[i]'(by omega) = x → outDegS D S x = 1 := fun i hi hx_eq => by
      have hne0 : i ≠ 0 := fun heq => h0_out (by
        have : R[0]'(by omega) = x := by
          rw [show R[0]'(by omega) = R[i]'(by omega) by congr 1; exact heq.symm]
          exact hx_eq
        rwa [this])
      exact (hRdeg i (by omega) hi).1 |> fun h => by
        rw [show R[i]'(by omega) = x from hx_eq] at h; exact h
    refine ⟨fun e₁ he₁ e₂ he₂ => ?_, fun e₁ he₁ e₂ he₂ => ?_⟩
    · by_cases hhit : ∃ (i : ℕ) (hi : i + 1 < R.length), e₁ = (R[i]'(by omega), R[i + 1]'hi)
      · rcases hhit with ⟨i, hi, rfl⟩
        have hx_eq : R[i + 1]'hi = x := (Finset.mem_filter.mp he₁).2
        have hd1 : inDegS D S x = 1 := hmono i hi hx_eq
        have heq_in : (inArcsOf D S x).card = 1 := by
          have : (inArcsOf D S x).card = inDegS D S x :=
            Finset.card_bij (fun e _ => e.1)
              (fun e he => by
                rcases Finset.mem_filter.mp he with ⟨hA, h2⟩
                rcases Finset.mem_filter.mp hA with ⟨hp, ha⟩
                exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp).1, h2 ▸ ha⟩)
              (fun e₁ h1 e₂ h2 hf => Prod.ext hf ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
              (fun u hu => ⟨(u, x), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hu).1, by
                  rcases Finset.mem_filter.mp he₁ with ⟨hA, h2⟩
                  exact h2 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hA).1).2⟩,
                 (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩)
          omega
        obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp heq_in
        have h1e : (R[i]'(by omega), R[i + 1]'hi) = e0 := Finset.mem_singleton.mp (he0 ▸ he₁ : _ ∈ ({e0} : Finset _))
        have h2e : e₂ = e0 := Finset.mem_singleton.mp (he0 ▸ he₂ : e₂ ∈ ({e0} : Finset _))
        rw [h1e, h2e]
      · have hnot2 : ∀ (i : ℕ) (hi : i + 1 < R.length), e₂ ≠ (R[i]'(by omega), R[i + 1]'hi) := by
          intro i hi he2
          have hx_eq : R[i + 1]'hi = x := by
            have := (Finset.mem_filter.mp he₂).2
            rwa [congrArg Prod.snd he2] at this
          have hd1 : inDegS D S x = 1 := hmono i hi hx_eq
          have heq_in : (inArcsOf D S x).card = 1 := by
            have : (inArcsOf D S x).card = inDegS D S x :=
              Finset.card_bij (fun e _ => e.1)
                (fun e he => by
                  rcases Finset.mem_filter.mp he with ⟨hA, h2⟩
                  rcases Finset.mem_filter.mp hA with ⟨hp, ha⟩
                  exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp).1, h2 ▸ ha⟩)
                (fun a h1 b h2 hf => Prod.ext hf ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
                (fun u hu => ⟨(u, x), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hu).1, by
                    rcases Finset.mem_filter.mp he₂ with ⟨hA, h2⟩
                    exact h2 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hA).1).2⟩,
                   (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩)
            omega
          obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp heq_in
          have he12 : e₁ = e₂ :=
            (Finset.mem_singleton.mp (he0 ▸ he₁)).trans (Finset.mem_singleton.mp (he0 ▸ he₂)).symm
          exact hhit ⟨i, hi, he12.trans he2⟩
        push Not at hhit
        rw [hagree e₁ hhit, hagree e₂ hnot2]
        exact (hsp.2 x hx).1 e₁ he₁ e₂ he₂
    · by_cases hhit : ∃ (i : ℕ) (hi : i + 1 < R.length), e₁ = (R[i]'(by omega), R[i + 1]'hi)
      · rcases hhit with ⟨i, hi, rfl⟩
        have hx_eq : R[i]'(by omega) = x := (Finset.mem_filter.mp he₁).2
        have hd1 : outDegS D S x = 1 := hmono_out i hi hx_eq
        have heq_out : (outArcsOf D S x).card = 1 := by
          have : (outArcsOf D S x).card = outDegS D S x :=
            Finset.card_bij (fun e _ => e.2)
              (fun e he => by
                rcases Finset.mem_filter.mp he with ⟨hA, h1⟩
                rcases Finset.mem_filter.mp hA with ⟨hp, ha⟩
                exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp).2, h1 ▸ ha⟩)
              (fun a h1 b h2 hf => Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hf)
              (fun u hu => ⟨(x, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                ⟨Finset.mem_product.mpr ⟨by
                  rcases Finset.mem_filter.mp he₁ with ⟨hA, h1⟩
                  exact h1 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hA).1).1,
                 (Finset.mem_filter.mp hu).1⟩, (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩)
          omega
        obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp heq_out
        have h1e : (R[i]'(by omega), R[i + 1]'hi) = e0 := Finset.mem_singleton.mp (he0 ▸ he₁ : _ ∈ ({e0} : Finset _))
        have h2e : e₂ = e0 := Finset.mem_singleton.mp (he0 ▸ he₂ : e₂ ∈ ({e0} : Finset _))
        rw [h1e, h2e]
      · have hnot2 : ∀ (i : ℕ) (hi : i + 1 < R.length), e₂ ≠ (R[i]'(by omega), R[i + 1]'hi) := by
          intro i hi he2
          have hx_eq : R[i]'(by omega) = x := by
            have := (Finset.mem_filter.mp he₂).2
            rwa [congrArg Prod.fst he2] at this
          have hd1 : outDegS D S x = 1 := hmono_out i hi hx_eq
          have heq_out : (outArcsOf D S x).card = 1 := by
            have : (outArcsOf D S x).card = outDegS D S x :=
              Finset.card_bij (fun e _ => e.2)
                (fun e he => by
                  rcases Finset.mem_filter.mp he with ⟨hA, h1⟩
                  rcases Finset.mem_filter.mp hA with ⟨hp, ha⟩
                  exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp).2, h1 ▸ ha⟩)
                (fun a h1 b h2 hf => Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hf)
                (fun u hu => ⟨(x, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                  ⟨Finset.mem_product.mpr ⟨by
                    rcases Finset.mem_filter.mp he₂ with ⟨hA, h1⟩
                    exact h1 ▸ (Finset.mem_product.mp (Finset.mem_filter.mp hA).1).1,
                   (Finset.mem_filter.mp hu).1⟩, (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩)
            omega
          obtain ⟨e0, he0⟩ := Finset.card_eq_one.mp heq_out
          have he12 : e₁ = e₂ :=
            (Finset.mem_singleton.mp (he0 ▸ he₁)).trans (Finset.mem_singleton.mp (he0 ▸ he₂)).symm
          exact hhit ⟨i, hi, he12.trans he2⟩
        push Not at hhit
        rw [hagree e₁ hhit, hagree e₂ hnot2]
        exact (hsp.2 x hx).2 e₁ he₁ e₂ he₂

/-- Helper: swap colors of two arcs `e₁ ≠ e₂` on an `IsX11Path`. -/
lemma isSpecial5_swap_on_path [DecidableEq V] {D : Digraph V} {S WQ : Finset V}
    {c : V × V → Fin 5} {R : List V} (hR : IsX11Path D S R)
    (h0_out : R[0]'(by have := hR.1; omega) ∉ WQ)
    (hL_out : R[R.length - 1]'(by have := hR.1; omega) ∉ WQ)
    (hsp : IsSpecial5 D S WQ c)
    {i j : ℕ} (hi : i + 1 < R.length) (hj : j + 1 < R.length) :
    let e₁ := (R[i]'(by omega), R[i + 1]'hi)
    let e₂ := (R[j]'(by omega), R[j + 1]'hj)
    let c' := fun e => if e = e₁ then c e₂ else if e = e₂ then c e₁ else c e
    IsSpecial5 D S WQ c' := by
  intro e₁ e₂ c'
  refine isSpecial5_modify_path hR h0_out hL_out (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) hsp
    (fun e hne => by
      have h1 : e ≠ e₁ := hne i hi
      have h2 : e ≠ e₂ := hne j hj
      simp [c', h1, h2])
    (fun col ⟨k, hk, hck⟩ => by
      by_cases h1 : (R[k]'(by omega), R[k + 1]'hk) = e₁
      · refine ⟨j, hj, ?_⟩
        dsimp only [c']
        by_cases h12 : e₂ = e₁
        · rw [ite_eq_left h12, h12, ← h1, hck]
        · rw [ite_eq_right h12, ite_eq_left rfl, ← h1, hck]
      · by_cases h2 : (R[k]'(by omega), R[k + 1]'hk) = e₂
        · refine ⟨i, hi, ?_⟩
          dsimp only [c']
          rw [ite_eq_left rfl, ← h2, hck]
        · exact ⟨k, hk, by simp [c', h1, h2, hck]⟩)

/-- Helper: recolor one arc `e₁` on an `IsX11Path` when another distinct arc `e₂` shares its color. -/
lemma isSpecial5_recolor_dup_on_path [DecidableEq V] {D : Digraph V} {S WQ : Finset V}
    {c : V × V → Fin 5} {R : List V} (hR : IsX11Path D S R)
    (h0_out : R[0]'(by have := hR.1; omega) ∉ WQ)
    (hL_out : R[R.length - 1]'(by have := hR.1; omega) ∉ WQ)
    (hsp : IsSpecial5 D S WQ c)
    {i j : ℕ} (hi : i + 1 < R.length) (hj : j + 1 < R.length) (hij : i ≠ j)
    (hdup : c (R[i]'(by omega), R[i + 1]'hi) = c (R[j]'(by omega), R[j + 1]'hj))
    (colNew : Fin 5) :
    IsSpecial5 D S WQ (Function.update c (R[i]'(by omega), R[i + 1]'hi) colNew) := by
  let e₁ := (R[i]'(by omega), R[i + 1]'hi)
  let e₂ := (R[j]'(by omega), R[j + 1]'hj)
  have hne : e₂ ≠ e₁ := fun h => by
    have := congrArg Fin.val ((List.nodup_iff_injective_get.mp hR.2.1)
      (a₁ := ⟨j, by omega⟩) (a₂ := ⟨i, by omega⟩) (by simpa [List.get_eq_getElem] using congrArg Prod.fst h))
    exact hij this.symm
  refine isSpecial5_modify_path hR h0_out hL_out (fun _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial) hsp
    (fun e he => by simp [Function.update_of_ne (he i hi)])
    (fun col ⟨k, hk, hck⟩ => by
      by_cases h1 : (R[k]'(by omega), R[k + 1]'hk) = e₁
      · exact ⟨j, hj, by
          show Function.update c e₁ colNew e₂ = col
          have := Function.update_of_ne hne colNew c
          rw [this, ← hdup]
          change c e₁ = col
          rw [← h1, hck]⟩
      · exact ⟨k, hk, by rw [Function.update_of_ne h1, hck]⟩)

/-- Helper: recolor any set of arcs not lying on any cycle of `D[S]` (in particular, all arcs
incident to a vertex `x` with `d⁺ = 0` or `d⁻ = 0` in `D[S]`). -/
lemma isGoodColoringOn_recolor_acyc_vert [DecidableEq V] {D : Digraph V} {S : Finset V}
    {g : ℕ} {c c' : V × V → Fin g} (hg : IsGoodColoringOn D S g c)
    (hdiff : ∀ u ∈ S, ∀ v ∈ S, D.adj u v → c' (u, v) ≠ c (u, v) →
      (∀ l : List V, IsDirCycle D l → (∀ x ∈ l, x ∈ S) → ¬ (u ∈ l ∧ v ∈ l))) :
    IsGoodColoringOn D S g c' := by
  rw [isGoodColoringOn_iff_cycles] at hg ⊢
  intro l h2 hlC hlS col
  obtain ⟨k, hk⟩ := hg l h2 hlC hlS col
  refine ⟨k, ?_⟩
  by_contra hne
  have h1 := hdiff (l.get k) (hlS _ (List.get_mem _ _))
    (l.get (cycNext (by omega) k)) (hlS _ (List.get_mem _ _))
    (hlC.2.2 k) (by rwa [hk])
  exact h1 l hlC hlS ⟨List.get_mem _ _, List.get_mem _ _⟩

/-- Helper: a vertex `x ∈ S` with `inDegS D S x = 0 ∨ outDegS D S x = 0` lies on no directed cycle
in `D[S]`. -/
lemma not_mem_cycle_of_deg_zero [DecidableEq V] {D : Digraph V} {S : Finset V} {x : V}
    (hz : inDegS D S x = 0 ∨ outDegS D S x = 0)
    {l : List V} (h2 : 2 ≤ l.length) (hlC : IsDirCycle D l) (hlS : ∀ y ∈ l, y ∈ S) : x ∉ l := by
  intro hx
  rcases List.getElem_of_mem hx with ⟨i, hi, rfl⟩
  let fi : Fin l.length := ⟨i, hi⟩
  rcases hz with hin0 | hout0
  · have hm : l.get (cycPrev (by omega) fi) ∈ S.filter (fun u => D.adj u (l.get fi)) :=
      Finset.mem_filter.mpr ⟨hlS _ (List.get_mem _ _), by
        have := hlC.2.2 (cycPrev (by omega) fi)
        rwa [cycNext_cycPrev] at this⟩
    have := Finset.card_pos.mpr ⟨_, hm⟩; change (S.filter (fun u => D.adj u (l.get fi))).card = 0 at hin0; omega
  · have hm : l.get (cycNext (by omega) fi) ∈ S.filter (D.adj (l.get fi)) :=
      Finset.mem_filter.mpr ⟨hlS _ (List.get_mem _ _), hlC.2.2 fi⟩
    have := Finset.card_pos.mpr ⟨_, hm⟩; change (S.filter (D.adj (l.get fi))).card = 0 at hout0; omega

/-- Helper: `inArcsOf` cardinality equals `inDegS` and `outArcsOf` cardinality equals `outDegS`. -/
lemma card_inArcsOf_eq [DecidableEq V] (D : Digraph V) (S : Finset V) {x : V} (hx : x ∈ S) :
    (inArcsOf D S x).card = inDegS D S x :=
  Finset.card_bij (fun e _ => e.1)
    (fun e he => by
      rcases Finset.mem_filter.mp he with ⟨hA, h2⟩
      rcases Finset.mem_filter.mp hA with ⟨hp, ha⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp).1, h2 ▸ ha⟩)
    (fun _ h1 _ h2 hf => Prod.ext hf ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm))
    (fun u hu => ⟨(u, x), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hu).1, hx⟩, (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩)

lemma card_outArcsOf_eq [DecidableEq V] (D : Digraph V) (S : Finset V) {x : V} (hx : x ∈ S) :
    (outArcsOf D S x).card = outDegS D S x :=
  Finset.card_bij (fun e _ => e.2)
    (fun e he => by
      rcases Finset.mem_filter.mp he with ⟨hA, h1⟩
      rcases Finset.mem_filter.mp hA with ⟨hp, ha⟩
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hp).2, h1 ▸ ha⟩)
    (fun _ h1 _ h2 hf => Prod.ext ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm) hf)
    (fun u hu => ⟨(x, u), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hx, (Finset.mem_filter.mp hu).1⟩, (Finset.mem_filter.mp hu).2⟩, rfl⟩, rfl⟩)

/-- Helper: color of a monochromatic nonempty `inArcsOf` / `outArcsOf` set. -/
lemma exists_unique_color_of_mono {α : Type*} {s : Finset α} {c : α → Fin 5}
    (hne : s.Nonempty) (hmono : ∀ e₁ ∈ s, ∀ e₂ ∈ s, c e₁ = c e₂) :
    ∃ col : Fin 5, ∀ e ∈ s, c e = col := by
  obtain ⟨e0, he0⟩ := hne
  exact ⟨c e0, fun e he => hmono e he e0 he0⟩


end BoundedDegreeFASD

end DATG.Core.BoundedDegreeFasd

/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap
import DATG.Targets.Tuza.MultLeThree
import DATG.Targets.Tuza.OrientedTuzaThreeHalves
import DATG.Core.RepairSampling
import DATG.Core.Coverage
import Mathlib.Tactic

/-!
# DATG.Targets.Tuza.InactiveCenterCompression — Inactive-Center Exchange, Compression, Obstructions & Sharp Exact-3 Rigidity

Lean 4.35 certification of Astra #127 §§1, 2, 5, 6, 7:

1. **Exact Exchange Calculus & Activity-Maximizer Potential (§1):**
   - Contact set `contacts D M R`, exchange pool `exchangePool D F M S`, exact contact update
     `contacts_after_exchange` (Eq. (1)) for arbitrary `S ⊆ M` and disjoint packing `X ⊆ H_S`.
   - 1-for-1 and 2-for-2 exchange characterizations (`inactive_cannot_leave_alone`,
     `two_disjoint_tris_bridges_le_two_and_matching`, `two_inactive_exchange_iff_two_bridges`).
   - Activity-maximizing maximum packings (`exists_activity_max_triPacking`) and the
     activity-maximizer loss bounds (Eq. (2)): `inactive_ia_targets_card_le_blocked` (no
     multiplicity cap) and `sum_privComps_mul_ia_targets_le` at multiplicity cap `d`.
   - Partial-swap obstruction (`ia_partial_swap_must_block`) and simultaneous disjoint private
     representatives corollary (`simultaneous_disjoint_privReps_imp_f_t_zero`).
2. **Compressing the Inactive Purchase — Zero Width/Multiplicity Cap (§2):**
   - Self-contained two-class block cover (`twoClassCover_bound`) and finite-forest 3-block
     partial-matching 2-coloring (`forest_threeBlock_partialMatching_twoColor`).
   - `twoColor_inactive_cover_bound` (Eq. (3)), `split_inactive_tuza_three_halves`, and
     `forest_ii_constraints_split`.
   - `random_order_inactive_bound` (Eq. (4)), `fair_bit_cut_inactive_bound` (via
     `DATG.Core.RepairSampling`), `capThree_repair_matching_inactive_bound` (Eq. (5)), and
     `inactive_subfamily_recursion_bound` (§2.3).
3. **Exact Obstructions & Sharp Minimality Theorems (§§5–6):**
   - `c7_circulant_gap_and_unavoidable_inactivity` (§5), `i52Free_gap_minima` (§5),
     `eight_vertex_i52Free_three_forced` (§6.1), and
     `nine_vertex_k4Free_all_actMax_three_forced` (§6.2).
4. **Sharp Oriented `ExactThreeReg` Rigidity, `QR11`, & Odd-Rim Obstruction (§7):**
   - `oriented_exactThreeReg_ge_27`, `oriented_exactThreeReg_univ_ge_27`, and
     `oriented_exactThreeReg_eq_27_iff_blowup` (§7.1).
   - `qr11_nu_17_tau_20_all_packings_A_eq_2` (§7.2) and `odd_rim_unsplit_family` (§7.3).
-/

namespace DATG.Targets.Tuza.InactiveCenterCompression

open DATG.Core.HoleRotation
open DATG.Core.RepairSampling
open DATG.Core.MatroidIntersection
open DATG.Targets.Tuza
open DATG.Targets.Tuza.OrientedTuzaThreeHalves
open DATG.Targets.Tuza.MultLeThree
open DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap
open scoped BigOperators Classical

/-! ## Section 0: Shared Support, Forbidden-Subgraph & Permutation Helpers -/

section SharedHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `D` is `K₄`-free if its underlying undirected simple graph has no 4-clique. -/
def K4Free (D : Digraph V) : Prop :=
  (underlyingGraph D).CliqueFree 4

/-- Vertices appearing in at least one directed triangle of `F`. -/
def usedVerts (D : Digraph V) (F : Finset (DirTri D)) : Finset V :=
  F.biUnion (triVerts D)

lemma mem_usedVerts {D : Digraph V} {F : Finset (DirTri D)} {v : V} :
    v ∈ usedVerts D F ↔ ∃ T ∈ F, v ∈ triVerts D T := by
  simp [usedVerts]

omit [Fintype V] in
/-- In an oriented graph, any 5-vertex `I(5, 2)` embedding implies a `K₅` (hence `K₄`) clique. -/
lemma I52Free_of_k4Free {D : Digraph V} (hk4 : K4Free D) : I52Free D := by
  rintro ⟨φ, hφ⟩
  have hcl : (underlyingGraph D).IsNClique 4 ((Finset.univ.filter fun i : Fin 5 => i ≠ 4).image φ) := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
      have hij : i ≠ j := fun h => hxy (congrArg φ h)
      rcases tourI52_total i j hij with h | h
      · exact Or.inl ((hφ i j).mpr h)
      · exact Or.inr ((hφ j i).mpr h)
    · rw [Finset.card_image_of_injective _ φ.injective]
      decide
  exact hk4 _ hcl

/-- Bridge from `MultLeThree.conflict_c5_forces_I52` directly to `¬ I52Free D`. -/
lemma not_I52Free_of_conflict_c5 {D : Digraph V} (hOr : D.IsOriented)
    (T : Fin 5 → DirTri D) (e : Fin 5 → Arc D)
    (hT_inj : Function.Injective T) (he_inj : Function.Injective e)
    (h1 : ∀ i : Fin 5, triHasArc D (T i) (e i))
    (h2 : ∀ i : Fin 5, triHasArc D (T i) (e (i + 1))) :
    ¬ I52Free D := by
  intro hfree
  obtain ⟨v, hv_inj, hI⟩ := conflict_c5_forces_I52 D hOr T e hT_inj he_inj h1 h2
  let f : Fin 5 → V := fun k => v (-2 * k)
  have hf_inj : Function.Injective f := by
    intro i j hij
    have h1' : -2 * i = -2 * j := hv_inj hij
    fin_cases i <;> fin_cases j <;> simp at h1' ⊢
  have hf_fwd : ∀ i j : Fin 5, tourI52 i j → D.adj (f i) (f j) := by
    intro i j h
    rcases h with h1' | h2'
    · have hj : j = i + 1 := eq_add_of_sub_eq' h1'
      subst hj
      have hstep : -2 * i = -2 * (i + 1) + 2 := by fin_cases i <;> decide
      dsimp only [f]
      rw [hstep]
      exact (hI (-2 * (i + 1))).2
    · have hj : j = i + 2 := eq_add_of_sub_eq' h2'
      subst hj
      have hstep : -2 * (i + 2) = -2 * i + 1 := by
        fin_cases i <;> decide
      dsimp only [f]
      rw [hstep]
      exact (hI (-2 * i)).1
  refine hfree ⟨⟨f, hf_inj⟩, fun i j => ⟨fun hadj => ?_, hf_fwd i j⟩⟩
  by_cases hij : i = j
  · subst hij; exact (D.loopless _ hadj).elim
  · rcases tourI52_total i j hij with h | h
    · exact h
    · exact (hOr _ _ (hf_fwd j i h) hadj).elim

/-- In an oriented graph, two directed triangles with the same 3-element vertex set are identical. -/
lemma dirTri_eq_of_triVerts_eq {D : Digraph V} (hOr : D.IsOriented)
    {T₁ T₂ : DirTri D} (hv : triVerts D T₁ = triVerts D T₂) : T₁ = T₂ := by
  have h12 : T₁.1.1 ∈ triVerts D T₂ := hv ▸ by simp [triVerts]
  have h22 : T₁.1.2.1 ∈ triVerts D T₂ := hv ▸ by simp [triVerts]
  have h32 : T₁.1.2.2 ∈ triVerts D T₂ := hv ▸ by simp [triVerts]
  have hne1 := dirTri_verts_ne T₁
  have harc_of_verts : ∀ {a b : V}, a ∈ triVerts D T₂ → b ∈ triVerts D T₂ → (hab : D.adj a b) →
      triHasArc D T₂ ⟨(a, b), hab⟩ := by
    intro a b ha hb hab
    simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact (D.loopless _ hab).elim
    · exact Or.inl rfl
    · exact (hOr _ _ T₂.2.2.2.1 hab).elim
    · exact (hOr _ _ T₂.2.1 hab).elim
    · exact (D.loopless _ hab).elim
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact (hOr _ _ T₂.2.2.1 hab).elim
    · exact (D.loopless _ hab).elim
  let e1 : Arc D := ⟨(T₁.1.1, T₁.1.2.1), T₁.2.1⟩
  let e2 : Arc D := ⟨(T₁.1.2.1, T₁.1.2.2), T₁.2.2.1⟩
  have hene : e1 ≠ e2 := fun h => hne1.1 (congrArg (fun a : Arc D => a.1.1) h)
  exact dirTri_unique_of_two_arcs_general hene (Or.inl rfl) (Or.inr (Or.inl rfl))
    (harc_of_verts h12 h22 T₁.2.1) (harc_of_verts h22 h32 T₁.2.2.1)

/-- **General Permutation Chain-Order Fiber Count (`card_equiv_chain_lt`):**
For any `k : ℕ` and any injective tuple `v : Fin k → V`, the number of linear orderings
`σ : V ≃ Fin |V|` ordering `v 0 < v 1 < ... < v (k - 1)` satisfies
`k! * card {σ | StrictMono (σ ∘ v)} = |V|!`. -/
lemma card_equiv_chain_lt {k : ℕ} (v : Fin k → V) (hv : Function.Injective v) :
    k.factorial * (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) =>
      ∀ i j : Fin k, i < j → σ (v i) < σ (v j)).card =
    Fintype.card (V ≃ Fin (Fintype.card V)) := by
  let n := Fintype.card V
  let U : Finset V := Finset.univ.image v
  have hU_card : U.card = k := by
    rw [Finset.card_image_of_injective _ hv, Finset.card_univ, Fintype.card_fin]
  let fiber (π : Equiv.Perm (Fin k)) : Finset (V ≃ Fin n) :=
    Finset.univ.filter fun σ => ∀ i j : Fin k, i < j → σ (v (π i)) < σ (v (π j))
  -- 1. Fibers are pairwise disjoint.
  have hdisj : ∀ π₁ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
      ∀ π₂ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), π₁ ≠ π₂ →
      Disjoint (fiber π₁) (fiber π₂) := by
    intro π₁ _ π₂ _ hne
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have hm1 : StrictMono (fun i => σ (v (π₁ i))) := fun _ _ hij => (Finset.mem_filter.mp h1).2 _ _ hij
    have hm2 : StrictMono (fun i => σ (v (π₂ i))) := fun _ _ hij => (Finset.mem_filter.mp h2).2 _ _ hij
    -- `π₁⁻¹ * π₂` is a strictly monotone permutation of `Fin k`, hence the identity.
    have hsm : StrictMono (fun i : Fin k => π₁.symm (π₂ i)) := by
      intro i j hij
      by_contra hge
      rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
      · exact ne_of_lt hij (π₂.injective (π₁.symm.injective heq.symm))
      · have hlt1 : σ (v (π₂ j)) < σ (v (π₂ i)) := by
          simpa using hm1 hlt
        exact lt_asymm (hm2 hij) hlt1
    have hid : ∀ i : Fin k, π₁.symm (π₂ i) = i := by
      have hge_id : ∀ m : ℕ, ∀ i : Fin k, i.1 = m → i.1 ≤ (π₁.symm (π₂ i)).1 := by
        intro m
        induction m with
        | zero => intro i hi; rw [hi]; exact Nat.zero_le _
        | succ m ih =>
          intro i hi
          have hlt : (⟨m, by omega⟩ : Fin k) < i := by simp [Fin.lt_def, hi]
          have hprev := ih ⟨m, by omega⟩ rfl
          dsimp only at hprev
          have hstep : (π₁.symm (π₂ ⟨m, by omega⟩)).1 < (π₁.symm (π₂ i)).1 := hsm hlt
          omega
      intro i
      by_contra hne_i
      have hgt : i.1 < (π₁.symm (π₂ i)).1 :=
        lt_of_le_of_ne (hge_id i.1 i rfl) (fun h => hne_i (Fin.ext h.symm))
      -- Sum over `Fin k` of `(π₁.symm (π₂ j)).1` equals sum of `j.1`, contradicting `>` at `i`!
      have hsum_eq : ∑ j : Fin k, (π₁.symm (π₂ j)).1 = ∑ j : Fin k, j.1 :=
        Equiv.sum_comp (π₂.trans π₁.symm) (fun j : Fin k => j.1)
      have hsum_lt : ∑ j : Fin k, j.1 < ∑ j : Fin k, (π₁.symm (π₂ j)).1 :=
        Finset.sum_lt_sum (fun j _ => hge_id j.1 j rfl) ⟨i, Finset.mem_univ i, hgt⟩
      omega
    exact hne (Equiv.ext fun i => by have := congrArg π₁ (hid i); simpa using this.symm)
  -- 2. Fibers cover `Finset.univ`.
  have hcover : (Finset.univ : Finset (Equiv.Perm (Fin k))).biUnion fiber = Finset.univ := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    let img : Finset (Fin n) := U.image σ
    have himg_card : img.card = k := by
      rw [Finset.card_image_of_injective _ σ.injective, hU_card]
    let emb : Fin k ↪o Fin n := img.orderEmbOfFin himg_card
    have hpre : ∀ i : Fin k, ∃ j : Fin k, σ (v j) = emb i := by
      intro i
      have hmem : emb i ∈ img := Finset.orderEmbOfFin_mem img himg_card i
      obtain ⟨u, huU, hsu⟩ := Finset.mem_image.mp hmem
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp huU
      exact ⟨j, hsu⟩
    choose f hf using hpre
    have hf_inj : Function.Injective f := fun i₁ i₂ heq =>
      emb.injective ((hf i₁).symm.trans (by rw [heq]; exact hf i₂))
    let π : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => ?_⟩⟩
    change σ (v (f i)) < σ (v (f j))
    rw [hf i, hf j]
    exact emb.strictMono hij
  -- 3. Every `fiber π` has the same cardinality as `fiber 1`.
  have hcard_eq : ∀ π : Equiv.Perm (Fin k), (fiber π).card = (fiber 1).card := by
    intro π
    let eU : Fin k ≃ {x : V // x ∈ U} :=
      Equiv.ofBijective (fun i => ⟨v i, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
        ⟨fun _ _ h => hv (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact ⟨i, rfl⟩⟩
    let lift : Equiv.Perm V :=
      { toFun := fun x => if hx : x ∈ U then v (π (eU.symm ⟨x, hx⟩)) else x
        invFun := fun x => if hx : x ∈ U then v (π.symm (eU.symm ⟨x, hx⟩)) else x
        left_inv := fun x => by
          by_cases hx : x ∈ U
          · have hm : v (π (eU.symm ⟨x, hx⟩)) ∈ U := Finset.mem_image_of_mem _ (Finset.mem_univ _)
            have he : eU.symm ⟨v (π (eU.symm ⟨x, hx⟩)), hm⟩ = π (eU.symm ⟨x, hx⟩) :=
              eU.symm_apply_apply _
            have hx' : v (eU.symm ⟨x, hx⟩) = x := congrArg Subtype.val (eU.apply_symm_apply ⟨x, hx⟩)
            simp [hx, hm, he, hx']
          · simp [hx]
        right_inv := fun x => by
          by_cases hx : x ∈ U
          · have hm : v (π.symm (eU.symm ⟨x, hx⟩)) ∈ U := Finset.mem_image_of_mem _ (Finset.mem_univ _)
            have he : eU.symm ⟨v (π.symm (eU.symm ⟨x, hx⟩)), hm⟩ = π.symm (eU.symm ⟨x, hx⟩) :=
              eU.symm_apply_apply _
            have hx' : v (eU.symm ⟨x, hx⟩) = x := congrArg Subtype.val (eU.apply_symm_apply ⟨x, hx⟩)
            simp [hx, hm, he, hx']
          · simp [hx] }
    have hlift_v : ∀ i : Fin k, lift (v i) = v (π i) := fun i => by
      have hi : v i ∈ U := Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have he : eU.symm ⟨v i, hi⟩ = i := eU.symm_apply_apply i
      simp [lift, hi, he]
    refine Finset.card_bij (fun σ _ => lift.trans σ)
      (fun σ hσ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => by
        simp only [Equiv.trans_apply, hlift_v]
        exact (Finset.mem_filter.mp hσ).2 i j hij⟩)
      (fun σ₁ _ σ₂ _ heq => Equiv.ext fun x => by
        have h := Equiv.congr_fun heq (lift.symm x)
        simpa using h)
      (fun τ hτ => ⟨lift.symm.trans τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j hij => by
        have h1 := (Finset.mem_filter.mp hτ).2 i j hij
        have hl : lift.symm (v (π i)) = v i := by rw [← hlift_v i, Equiv.symm_apply_apply]
        have hr : lift.symm (v (π j)) = v j := by rw [← hlift_v j, Equiv.symm_apply_apply]
        simpa only [Equiv.trans_apply, hl, hr, Equiv.Perm.one_apply] using h1⟩, by ext x; simp⟩)
  have htot : Fintype.card (V ≃ Fin n) = ∑ π : Equiv.Perm (Fin k), (fiber π).card := by
    rw [← Finset.card_univ, ← hcover, Finset.card_biUnion hdisj]
  rw [htot, Finset.sum_congr rfl fun π _ => hcard_eq π, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, smul_eq_mul]
  rfl

/-- Specialization of `card_equiv_chain_lt` to 2 distinct vertices (`a ≠ b`). -/
lemma card_equiv_lt_pair {a b : V} (hab : a ≠ b) :
    2 * (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) => σ a < σ b).card =
    Fintype.card (V ≃ Fin (Fintype.card V)) := by
  let v : Fin 2 → V := ![a, b]
  have hv : Function.Injective v := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
    · exact (hab hij).elim
    · exact (hab hij.symm).elim
  have h := card_equiv_chain_lt v hv
  have hfilt : (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) =>
      ∀ i j : Fin 2, i < j → σ (v i) < σ (v j)) =
      Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) => σ a < σ b := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h'; exact h' 0 1 (by decide)
    · intro h' i j hij
      fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
      exact h'
  rw [hfilt] at h
  simpa using h

/-- Specialization of `card_equiv_chain_lt` to 3 pairwise distinct vertices (`a, b, c`). -/
lemma card_equiv_lt_triple {a b c : V} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    6 * (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) => σ a < σ b ∧ σ b < σ c).card =
    Fintype.card (V ≃ Fin (Fintype.card V)) := by
  let v : Fin 3 → V := ![a, b, c]
  have hv : Function.Injective v := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
    all_goals first | exact (hab hij).elim | exact (hab hij.symm).elim
                    | exact (hbc hij).elim | exact (hbc hij.symm).elim
                    | exact (hac hij).elim | exact (hac hij.symm).elim
  have h := card_equiv_chain_lt v hv
  have hfilt : (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) =>
      ∀ i j : Fin 3, i < j → σ (v i) < σ (v j)) =
      Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) => σ a < σ b ∧ σ b < σ c := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h'; exact ⟨h' 0 1 (by decide), h' 1 2 (by decide)⟩
    · rintro ⟨h1, h2⟩ i j hij
      fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
      · exact h1
      · exact h1.trans h2
      · exact h2
  rw [hfilt] at h
  simpa [Nat.factorial] using h

/-- Specialization of `card_equiv_chain_lt` to 4 pairwise distinct vertices (`a, b, c, d`). -/
lemma card_equiv_lt_quad {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    24 * (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) =>
      σ a < σ b ∧ σ b < σ c ∧ σ c < σ d).card =
    Fintype.card (V ≃ Fin (Fintype.card V)) := by
  let v : Fin 4 → V := ![a, b, c, d]
  have hv : Function.Injective v := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
    all_goals first | exact (hab hij).elim | exact (hab hij.symm).elim
                    | exact (hac hij).elim | exact (hac hij.symm).elim
                    | exact (had hij).elim | exact (had hij.symm).elim
                    | exact (hbc hij).elim | exact (hbc hij.symm).elim
                    | exact (hbd hij).elim | exact (hbd hij.symm).elim
                    | exact (hcd hij).elim | exact (hcd hij.symm).elim
  have h := card_equiv_chain_lt v hv
  have hfilt : (Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) =>
      ∀ i j : Fin 4, i < j → σ (v i) < σ (v j)) =
      Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) =>
        σ a < σ b ∧ σ b < σ c ∧ σ c < σ d := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h'; exact ⟨h' 0 1 (by decide), h' 1 2 (by decide), h' 2 3 (by decide)⟩
    · rintro ⟨h1, h2, h3⟩ i j hij
      fin_cases i <;> fin_cases j <;> simp [v] at hij ⊢
      · exact h1
      · exact h1.trans h2
      · exact (h1.trans h2).trans h3
      · exact h2
      · exact h2.trans h3
      · exact h3
  rw [hfilt] at h
  simpa [Nat.factorial] using h

omit [Fintype V] in
/-- Absence of a `K₅` clique in `underlyingGraph D` implies `I52Free D`. -/
lemma I52Free_of_cliqueFree_five {D : Digraph V} (hc5 : (underlyingGraph D).CliqueFree 5) :
    I52Free D := by
  rintro ⟨φ, hφ⟩
  refine hc5 (Finset.univ.image φ) ⟨?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hij : i ≠ j := fun h => hxy (congrArg φ h)
    rcases tourI52_total i j hij with h | h
    · exact Or.inl ((hφ i j).mpr h)
    · exact Or.inr ((hφ j i).mpr h)
  · rw [Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_fin]

/-- Canonical `DirTri D` constructor from any cyclic triple `a → b → c → a`, automatically
rotating to the unique representative minimal under `Fintype.equivFin V`. -/
noncomputable def mkTri (D : Digraph V) {a b c : V}
    (hab : D.adj a b) (hbc : D.adj b c) (hca : D.adj c a) : DirTri D :=
  let fa := (Fintype.equivFin V a).1
  let fb := (Fintype.equivFin V b).1
  let fc := (Fintype.equivFin V c).1
  have hab_ne : a ≠ b := fun h => D.loopless _ (h ▸ hab)
  have hbc_ne : b ≠ c := fun h => D.loopless _ (h ▸ hbc)
  have hca_ne : c ≠ a := fun h => D.loopless _ (h ▸ hca)
  have hfab : fa ≠ fb := fun h => hab_ne ((Fintype.equivFin V).injective (Fin.ext h))
  have hfbc : fb ≠ fc := fun h => hbc_ne ((Fintype.equivFin V).injective (Fin.ext h))
  have hfca : fc ≠ fa := fun h => hca_ne ((Fintype.equivFin V).injective (Fin.ext h))
  if h1 : fa < fb ∧ fa < fc then
    ⟨(a, b, c), hab, hbc, hca, h1.1, h1.2⟩
  else if h2 : fb < fc ∧ fb < fa then
    ⟨(b, c, a), hbc, hca, hab, h2.1, h2.2⟩
  else
    ⟨(c, a, b), hca, hab, hbc, show fc < fa by omega, show fc < fb by omega⟩

omit [DecidableEq V] in
lemma triHasArc_mkTri {D : Digraph V} {a b c : V}
    (hab : D.adj a b) (hbc : D.adj b c) (hca : D.adj c a) (e : Arc D) :
    triHasArc D (mkTri D hab hbc hca) e ↔
      e.1 = (a, b) ∨ e.1 = (b, c) ∨ e.1 = (c, a) := by
  unfold mkTri; dsimp only; split_ifs <;> simp only [triHasArc] <;> tauto

lemma triVerts_mkTri {D : Digraph V} {a b c : V}
    (hab : D.adj a b) (hbc : D.adj b c) (hca : D.adj c a) :
    triVerts D (mkTri D hab hbc hca) = {a, b, c} := by
  unfold mkTri; dsimp only; split_ifs <;> ext x <;> simp [triVerts] <;> tauto

lemma triArcs_mkTri {D : Digraph V} {a b c : V}
    (hab : D.adj a b) (hbc : D.adj b c) (hca : D.adj c a) :
    triArcs D (mkTri D hab hbc hca) = {⟨(a, b), hab⟩, ⟨(b, c), hbc⟩, ⟨(c, a), hca⟩} := by
  ext e; simp [mem_triArcs, triHasArc_mkTri, Subtype.ext_iff]

lemma mkTri_eq_of_arcs {D : Digraph V} {T : DirTri D} {a b c : V}
    (hab : D.adj a b) (hbc : D.adj b c) (hca : D.adj c a)
    (h1 : triHasArc D T ⟨(a, b), hab⟩) (h2 : triHasArc D T ⟨(b, c), hbc⟩) :
    T = mkTri D hab hbc hca := by
  have hne : (⟨(a, b), hab⟩ : Arc D) ≠ ⟨(b, c), hbc⟩ := fun h => by
    have hab_eq : a = b := (Prod.mk.inj (congrArg Subtype.val h)).1
    exact D.loopless _ (hab_eq ▸ hab)
  exact dirTri_unique_of_two_arcs_general hne h1 h2
    ((triHasArc_mkTri hab hbc hca _).mpr (Or.inl rfl))
    ((triHasArc_mkTri hab hbc hca _).mpr (Or.inr (Or.inl rfl)))

end SharedHelpers

/-! ## Section 1: Exact Exchange Calculus & Activity-Maximizer Potential (Astra #127 §1) -/

section ExchangeCalculus

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Contact set `N_M(R)`: centers in `M` sharing an arc with `R` (including `R` when `R ∈ M`). -/
noncomputable def contacts (D : Digraph V) (M : Finset (DirTri D)) (R : DirTri D) :
    Finset (DirTri D) :=
  M.filter fun I => ¬ Disjoint (triArcs D R) (triArcs D I)

lemma mem_contacts {D : Digraph V} {M : Finset (DirTri D)} {R I : DirTri D} :
    I ∈ contacts D M R ↔ I ∈ M ∧ ¬ Disjoint (triArcs D R) (triArcs D I) := by
  simp [contacts]

/-- Any center `I ∈ M` of a packing has sole contact `{I}`. -/
lemma contacts_of_mem_packing {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsTriPacking D F M) {I : DirTri D} (hI : I ∈ M) :
    contacts D M I = {I} := by
  ext J
  simp only [mem_contacts, Finset.mem_singleton]
  constructor
  · rintro ⟨hJM, hnd⟩
    by_contra hne
    exact hnd (hM.2 I hI J hJM (Ne.symm hne))
  · intro h; rw [h]
    refine ⟨hI, fun hd => ?_⟩
    obtain ⟨e, he⟩ := triArcs_nonempty I
    exact Finset.disjoint_left.mp hd he he

/-- Every row `R` meets at most 3 centers of any packing `M`. -/
lemma contacts_card_le_three {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsTriPacking D F M) (R : DirTri D) :
    (contacts D M R).card ≤ 3 := by
  have hex : ∀ I : {I // I ∈ contacts D M R}, ∃ e ∈ triArcs D R, e ∈ triArcs D I.1 :=
    fun I => Finset.not_disjoint_iff.mp (mem_contacts.mp I.2).2
  choose g hg using hex
  have hinj : Function.Injective g := by
    intro I₁ I₂ heq
    apply Subtype.ext
    by_contra hne
    exact Finset.disjoint_left.mp
      (hM.2 I₁.1 (mem_contacts.mp I₁.2).1 I₂.1 (mem_contacts.mp I₂.2).1 hne)
      (hg I₁).2 (heq ▸ (hg I₂).2)
  calc (contacts D M R).card
      = Fintype.card {I // I ∈ contacts D M R} := (Fintype.card_coe _).symm
    _ = ((Finset.univ : Finset {I // I ∈ contacts D M R}).image g).card :=
        (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (triArcs D R).card := Finset.card_le_card fun e he => by
        obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp he; exact (hg I).1
    _ = 3 := triArcs_card R

/-- Under local 0-exchange maximality (no disjoint outside row), every `R ∈ F` has a contact. -/
lemma contacts_nonempty_of_locallyExchangeMax {D : Digraph V} {F M : Finset (DirTri D)} {k : ℕ}
    (hM : IsLocallyExchangeMax D F M k) {R : DirTri D} (hRF : R ∈ F) :
    (contacts D M R).Nonempty := by
  by_cases hRM : R ∈ M
  · exact ⟨R, (contacts_of_mem_packing hM.1 hRM) ▸ Finset.mem_singleton_self R⟩
  · by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hP : IsTriPacking D F (insert R M) := by
      refine ⟨Finset.insert_subset hRF hM.1.1, fun t₁ h1 t₂ h2 hne => ?_⟩
      rcases Finset.mem_insert.mp h1 with rfl | h1M <;> rcases Finset.mem_insert.mp h2 with rfl | h2M
      · exact (hne rfl).elim
      · by_contra hnd
        have : t₂ ∈ contacts D M t₁ := mem_contacts.mpr ⟨h2M, hnd⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      · by_contra hnd
        have : t₁ ∈ contacts D M t₂ := mem_contacts.mpr ⟨h1M, fun hd => hnd hd.symm⟩
        rw [hemp] at this; exact Finset.notMem_empty _ this
      · exact hM.1.2 t₁ h1M t₂ h2M hne
    have hdiff : (M \ insert R M).card = 0 := by
      rw [Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]; exact Finset.subset_insert R M
    have hle := hM.2 (insert R M) hP (by omega)
    rw [Finset.card_insert_of_notMem hRM] at hle
    omega

/-- Exact characterization of private competitors via singleton contacts:
for `I ∈ M`, `P ∈ privComps D F M I ↔ P ∈ F \ M ∧ contacts D M P = {I}`. -/
lemma mem_privComps_iff_contacts_eq_singleton {D : Digraph V} {F M : Finset (DirTri D)}
    {I P : DirTri D} (hIM : I ∈ M) :
    P ∈ privComps D F M I ↔ P ∈ F \ M ∧ contacts D M P = {I} := by
  simp only [privComps, Finset.mem_filter]
  constructor
  · rintro ⟨hPFM, hPI, hother⟩
    refine ⟨hPFM, ?_⟩
    ext J
    simp only [mem_contacts, Finset.mem_singleton]
    exact ⟨fun ⟨hJM, hnd⟩ => by by_contra hne; exact hnd (hother J hJM hne),
      fun h => h ▸ ⟨hIM, hPI⟩⟩
  · rintro ⟨hPFM, hcon⟩
    refine ⟨hPFM, (mem_contacts.mp (hcon ▸ Finset.mem_singleton_self I)).2, fun J hJM hJI => ?_⟩
    by_contra hnd
    have : J ∈ ({I} : Finset (DirTri D)) := hcon ▸ mem_contacts.mpr ⟨hJM, hnd⟩
    exact hJI (Finset.mem_singleton.mp this)

/-- Distinct centers have disjoint private-competitor groups. -/
lemma privComps_disjoint {D : Digraph V} {F M : Finset (DirTri D)} {I J : DirTri D}
    (hIM : I ∈ M) (hJM : J ∈ M) (hne : I ≠ J) :
    Disjoint (privComps D F M I) (privComps D F M J) := by
  rw [Finset.disjoint_left]
  intro P hPI hPJ
  have h1 := ((mem_privComps_iff_contacts_eq_singleton hIM).mp hPI).2
  have h2 := ((mem_privComps_iff_contacts_eq_singleton hJM).mp hPJ).2
  have : I ∈ ({J} : Finset (DirTri D)) := h2 ▸ h1.symm ▸ Finset.mem_singleton_self I
  exact hne (Finset.mem_singleton.mp this)

/-- Exchange pool `H_S = {R ∈ F \ M | N_M(R) ⊆ S}` for `S ⊆ M`. -/
noncomputable def exchangePool (D : Digraph V) (F M S : Finset (DirTri D)) :
    Finset (DirTri D) :=
  (F \ M).filter fun R => contacts D M R ⊆ S

/-- **Exchange Feasibility Characterization (Astra #127 §1.1):**
For `S ⊆ M` and `X` disjoint from `M`, `(M \ S) ∪ X` is a packing in `F` iff `X` is a packing
in `exchangePool D F M S`. -/
theorem isTriPacking_exchange_iff {D : Digraph V} {F M S X : Finset (DirTri D)}
    (hM : IsTriPacking D F M) (_hSM : S ⊆ M) (hdisjMX : Disjoint M X) :
    IsTriPacking D F ((M \ S) ∪ X) ↔ IsTriPacking D (exchangePool D F M S) X := by
  constructor
  · intro hP
    refine ⟨fun Q hQX => ?_, fun t₁ h1 t₂ h2 hne =>
      hP.2 t₁ (Finset.mem_union_right _ h1) t₂ (Finset.mem_union_right _ h2) hne⟩
    have hQF : Q ∈ F := hP.1 (Finset.mem_union_right _ hQX)
    have hQnM : Q ∉ M := Finset.disjoint_right.mp hdisjMX hQX
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hQF, hQnM⟩, fun I hIc => ?_⟩
    obtain ⟨hIM, hnd⟩ := mem_contacts.mp hIc
    by_contra hInS
    have hQneI : Q ≠ I := fun h => hQnM (h ▸ hIM)
    exact hnd (hP.2 Q (Finset.mem_union_right _ hQX) I
      (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hIM, hInS⟩)) hQneI)
  · intro hX
    refine ⟨Finset.union_subset (Finset.sdiff_subset.trans hM.1)
      (hX.1.trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset)),
      fun t₁ h1 t₂ h2 hne => ?_⟩
    rcases Finset.mem_union.mp h1 with h1M | h1X <;> rcases Finset.mem_union.mp h2 with h2M | h2X
    · exact hM.2 t₁ (Finset.mem_sdiff.mp h1M).1 t₂ (Finset.mem_sdiff.mp h2M).1 hne
    · obtain ⟨h1M', h1nS⟩ := Finset.mem_sdiff.mp h1M
      have hsub := (Finset.mem_filter.mp (hX.1 h2X)).2
      by_contra hnd
      exact h1nS (hsub (mem_contacts.mpr ⟨h1M', fun hd => hnd hd.symm⟩))
    · obtain ⟨h2M', h2nS⟩ := Finset.mem_sdiff.mp h2M
      have hsub := (Finset.mem_filter.mp (hX.1 h1X)).2
      by_contra hnd
      exact h2nS (hsub (mem_contacts.mpr ⟨h2M', hnd⟩))
    · exact hX.2 t₁ h1X t₂ h2X hne

/-- For any maximum packing `M` and `S ⊆ M`, `ν(H_S) ≤ |S|`. -/
theorem nuSel_exchangePool_le {D : Digraph V} {F M S : Finset (DirTri D)}
    (hM : IsTriPacking D F M) (hmax : M.card = nuSel D F) (hSM : S ⊆ M) :
    nuSel D (exchangePool D F M S) ≤ S.card := by
  obtain ⟨X, hX, hXcard⟩ := exists_max_triPacking D (exchangePool D F M S)
  have hdisjMX : Disjoint M X := Finset.disjoint_right.mpr fun Q hQX =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hX.1 hQX)).1).2
  have hpack := (isTriPacking_exchange_iff hM hSM hdisjMX).mpr hX
  have hdisjSX : Disjoint (M \ S) X := hdisjMX.mono_left Finset.sdiff_subset
  have hle := card_le_nuSel hpack
  rw [Finset.card_union_of_disjoint hdisjSX, Finset.card_sdiff_of_subset hSM, hXcard] at hle
  have hSc : S.card ≤ M.card := Finset.card_le_card hSM
  omega

/-- **Exact Contact Update Equation (Eq. (1), Astra #127 §1.1):**
For any `S ⊆ M`, any `X`, and any row `R`, the contacts of `R` in `M' = (M \ S) ∪ X` equal
`(N_M(R) \ S) ∪ {Q ∈ X | ¬ Disjoint (triArcs R) (triArcs Q)}`. -/
theorem contacts_after_exchange (D : Digraph V) (M S X : Finset (DirTri D)) (R : DirTri D) :
    contacts D ((M \ S) ∪ X) R =
      (contacts D M R \ S) ∪ (X.filter fun Q => ¬ Disjoint (triArcs D R) (triArcs D Q)) := by
  ext I
  simp only [mem_contacts, Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter]
  tauto

/-- When `M` is a maximum packing, `S ⊆ M`, `X` is a packing in `H_S` of size `|S|`, then
`M' = (M \ S) ∪ X` is again a maximum packing, and no removed center `I ∈ S` can have a
retained center `J ∈ M \ S` as its sole contact in `M'`. -/
theorem exchange_preserves_max_and_removed_no_retained_contact
    {D : Digraph V} {F M S X : Finset (DirTri D)}
    (hM : IsTriPacking D F M) (hmax : M.card = nuSel D F)
    (hSM : S ⊆ M) (hX : IsTriPacking D (exchangePool D F M S) X) (hcard : X.card = S.card) :
    let M' := (M \ S) ∪ X
    IsTriPacking D F M' ∧ M'.card = nuSel D F ∧
    (∀ I ∈ S, contacts D M' I = X.filter fun Q => ¬ Disjoint (triArcs D I) (triArcs D Q)) ∧
    (∀ I ∈ S, ∀ J ∈ M \ S, I ∉ privComps D F M' J) := by
  intro M'
  have hdisjMX : Disjoint M X := Finset.disjoint_right.mpr fun Q hQX =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hX.1 hQX)).1).2
  have hpack : IsTriPacking D F M' := (isTriPacking_exchange_iff hM hSM hdisjMX).mpr hX
  have hcardM' : M'.card = nuSel D F := by
    dsimp only [M']
    rw [Finset.card_union_of_disjoint (hdisjMX.mono_left Finset.sdiff_subset),
      Finset.card_sdiff_of_subset hSM, hcard]
    have hle : S.card ≤ M.card := Finset.card_le_card hSM
    omega
  have hrem : ∀ I ∈ S, contacts D M' I = X.filter fun Q => ¬ Disjoint (triArcs D I) (triArcs D Q) := by
    intro I hIS
    rw [contacts_after_exchange, contacts_of_mem_packing hM (hSM hIS)]
    have hemp : ({I} : Finset (DirTri D)) \ S = ∅ := by
      rw [Finset.sdiff_eq_empty_iff_subset, Finset.singleton_subset_iff]; exact hIS
    rw [hemp, Finset.empty_union]
  refine ⟨hpack, hcardM', hrem, fun I hIS J hJMS hpriv => ?_⟩
  have hJM' : J ∈ M' := Finset.mem_union_left _ hJMS
  have hcon := ((mem_privComps_iff_contacts_eq_singleton hJM').mp hpriv).2
  rw [hrem I hIS] at hcon
  have hJX : J ∈ X := (Finset.mem_filter.mp (hcon ▸ Finset.mem_singleton_self J)).1
  exact Finset.disjoint_left.mp hdisjMX (Finset.mem_sdiff.mp hJMS).1 hJX

/-- For a singleton removal `{I}` under local 0-exchange maximality, `H_{I} = privComps D F M I`. -/
theorem exchangePool_singleton {D : Digraph V} {F M : Finset (DirTri D)} {k : ℕ}
    (hM : IsLocallyExchangeMax D F M k) {I : DirTri D} (hIM : I ∈ M) :
    exchangePool D F M {I} = privComps D F M I := by
  ext R
  rw [mem_privComps_iff_contacts_eq_singleton hIM]
  simp only [exchangePool, Finset.mem_filter]
  constructor
  · rintro ⟨hRFM, hsub⟩
    refine ⟨hRFM, Finset.eq_of_subset_of_card_le hsub ?_⟩
    rw [Finset.card_singleton]
    exact Finset.card_pos.mpr (contacts_nonempty_of_locallyExchangeMax hM (Finset.mem_sdiff.mp hRFM).1)
  · rintro ⟨hRFM, hcon⟩
    exact ⟨hRFM, hcon.le⟩

/-- **1-for-1 Exchange Characterization (Astra #127 §1.1):**
No inactive center can leave alone in a 1-for-1 exchange: `H_{I} = ∅`. -/
theorem inactive_cannot_leave_alone {D : Digraph V} {F M : Finset (DirTri D)} {k : ℕ}
    (hM : IsLocallyExchangeMax D F M k) {I : DirTri D} (hI : I ∈ inactiveCenters D F M) :
    exchangePool D F M {I} = ∅ := by
  obtain ⟨hIM, hnot⟩ := Finset.mem_filter.mp hI
  rw [exchangePool_singleton hM hIM]
  exact Finset.not_nonempty_iff_eq_empty.mp hnot

/-- **Two-Center Bridge Structure Lemma (Astra #127 §1.1 & §2.1):**
In any finite oriented graph `D`, let `I` and `J` be arc-disjoint directed triangles.
1. `I` and `J` share at most one vertex.
2. The set of all directed triangles `R : DirTri D` sharing an arc with both `I` and `J`
   has cardinality at most `2`.
3. Any two distinct such bridges `R₁ ≠ R₂` use distinct arcs of `I`, distinct arcs of `J`,
   and are pairwise arc-disjoint. -/
theorem two_disjoint_tris_bridges_le_two_and_matching {D : Digraph V} (hOr : D.IsOriented)
    {I J : DirTri D} (hdisjIJ : Disjoint (triArcs D I) (triArcs D J)) :
    (triVerts D I ∩ triVerts D J).card ≤ 1 ∧
    (Finset.univ.filter fun R : DirTri D =>
      ¬ Disjoint (triArcs D R) (triArcs D I) ∧ ¬ Disjoint (triArcs D R) (triArcs D J)).card ≤ 2 ∧
    (∀ R₁ R₂ : DirTri D, R₁ ≠ R₂ →
      ¬ Disjoint (triArcs D R₁) (triArcs D I) → ¬ Disjoint (triArcs D R₁) (triArcs D J) →
      ¬ Disjoint (triArcs D R₂) (triArcs D I) → ¬ Disjoint (triArcs D R₂) (triArcs D J) →
      Disjoint (triArcs D R₁ ∩ triArcs D I) (triArcs D R₂ ∩ triArcs D I) ∧
      Disjoint (triArcs D R₁ ∩ triArcs D J) (triArcs D R₂ ∩ triArcs D J) ∧
      Disjoint (triArcs D R₁) (triArcs D R₂)) := by
  -- Helper: any two distinct vertices of a directed triangle have an arc of that triangle between them.
  have hpair_arc : ∀ (T : DirTri D) (u v : V), u ∈ triVerts D T → v ∈ triVerts D T → u ≠ v →
      (∃ h : D.adj u v, triHasArc D T ⟨(u, v), h⟩) ∨
      (∃ h : D.adj v u, triHasArc D T ⟨(v, u), h⟩) := by
    intro T u v hu hv huv
    simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact (huv rfl).elim
    · exact Or.inl ⟨T.2.1, Or.inl rfl⟩
    · exact Or.inr ⟨T.2.2.2.1, Or.inr (Or.inr rfl)⟩
    · exact Or.inr ⟨T.2.1, Or.inl rfl⟩
    · exact (huv rfl).elim
    · exact Or.inl ⟨T.2.2.1, Or.inr (Or.inl rfl)⟩
    · exact Or.inl ⟨T.2.2.2.1, Or.inr (Or.inr rfl)⟩
    · exact Or.inr ⟨T.2.2.1, Or.inr (Or.inl rfl)⟩
    · exact (huv rfl).elim
  -- Part 1: `|V(I) ∩ V(J)| ≤ 1`.
  have hv_le1 : (triVerts D I ∩ triVerts D J).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun u hu v hv => ?_
    by_contra huv
    obtain ⟨huI, huJ⟩ := Finset.mem_inter.mp hu
    obtain ⟨hvI, hvJ⟩ := Finset.mem_inter.mp hv
    rcases hpair_arc I u v huI hvI huv with ⟨h1, hI1⟩ | ⟨h1, hI1⟩ <;>
      rcases hpair_arc J u v huJ hvJ huv with ⟨h2, hJ2⟩ | ⟨h2, hJ2⟩
    · exact Finset.disjoint_left.mp hdisjIJ (mem_triArcs.mpr hI1) (mem_triArcs.mpr hJ2)
    · exact hOr u v h1 h2
    · exact hOr v u h1 h2
    · exact Finset.disjoint_left.mp hdisjIJ (mem_triArcs.mpr hI1) (mem_triArcs.mpr hJ2)
  -- Helper: any bridge `R` meeting `I` and `J` witnesses the unique common vertex `v` and
  -- must contain EITHER `{inArcAt v I, outArcAt v J}` OR `{outArcAt v I, inArcAt v J}`.
  have hbridge_class : ∀ (R : DirTri D),
      ¬ Disjoint (triArcs D R) (triArcs D I) → ¬ Disjoint (triArcs D R) (triArcs D J) →
      ∃ v : V, v ∈ triVerts D I ∩ triVerts D J ∧
        ((triHasArc D R (inArcAt D v I) ∧ triHasArc D R (outArcAt D v J)) ∨
         (triHasArc D R (outArcAt D v I) ∧ triHasArc D R (inArcAt D v J))) := by
    intro R hRI hRJ
    obtain ⟨eI, heIR, heII⟩ := Finset.not_disjoint_iff.mp hRI
    obtain ⟨eJ, heJR, heJJ⟩ := Finset.not_disjoint_iff.mp hRJ
    have hene : eI ≠ eJ := fun h => Finset.disjoint_left.mp hdisjIJ heII (h ▸ heJJ)
    have hepI := arc_endpoints_mem_triVerts (mem_triArcs.mp heII)
    have hepJ := arc_endpoints_mem_triVerts (mem_triArcs.mp heJJ)
    rcases dirTri_arcs_consecutive hene (mem_triArcs.mp heIR) (mem_triArcs.mp heJR) with hseq | hseq
    · let v := eI.1.2
      have hvI : v ∈ triVerts D I := hepI.2
      have hvJ : v ∈ triVerts D J := by dsimp only [v]; rw [hseq]; exact hepJ.1
      have heI_eq : eI = inArcAt D v I :=
        dirTri_arc_snd_inj (mem_triArcs.mp heII) (inArcAt_mem v I) (inArcAt_snd hvI).symm
      have heJ_eq : eJ = outArcAt D v J :=
        dirTri_arc_fst_inj (mem_triArcs.mp heJJ) (outArcAt_mem v J) (hseq.symm.trans (outArcAt_fst hvJ).symm)
      exact ⟨v, Finset.mem_inter.mpr ⟨hvI, hvJ⟩, Or.inl ⟨heI_eq ▸ mem_triArcs.mp heIR, heJ_eq ▸ mem_triArcs.mp heJR⟩⟩
    · let v := eJ.1.2
      have hvI : v ∈ triVerts D I := by dsimp only [v]; rw [hseq]; exact hepI.1
      have hvJ : v ∈ triVerts D J := hepJ.2
      have heI_eq : eI = outArcAt D v I :=
        dirTri_arc_fst_inj (mem_triArcs.mp heII) (outArcAt_mem v I) (hseq.symm.trans (outArcAt_fst hvI).symm)
      have heJ_eq : eJ = inArcAt D v J :=
        dirTri_arc_snd_inj (mem_triArcs.mp heJJ) (inArcAt_mem v J) (inArcAt_snd hvJ).symm
      exact ⟨v, Finset.mem_inter.mpr ⟨hvI, hvJ⟩, Or.inr ⟨heI_eq ▸ mem_triArcs.mp heIR, heJ_eq ▸ mem_triArcs.mp heJR⟩⟩
  let Bridges := Finset.univ.filter fun R : DirTri D =>
    ¬ Disjoint (triArcs D R) (triArcs D I) ∧ ¬ Disjoint (triArcs D R) (triArcs D J)
  -- Part 2: `Bridges.card ≤ 2`.
  have hcard2 : Bridges.card ≤ 2 := by
    by_cases hemp : Bridges = ∅
    · simp [hemp]
    · obtain ⟨R₀, hR₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨hR0I, hR0J⟩ := (Finset.mem_filter.mp hR₀).2
      obtain ⟨v₀, hv₀, _⟩ := hbridge_class R₀ hR0I hR0J
      let B1 := Bridges.filter fun R => triHasArc D R (inArcAt D v₀ I) ∧ triHasArc D R (outArcAt D v₀ J)
      let B2 := Bridges.filter fun R => triHasArc D R (outArcAt D v₀ I) ∧ triHasArc D R (inArcAt D v₀ J)
      have hsub : Bridges ⊆ B1 ∪ B2 := fun R hR => by
        obtain ⟨hRI, hRJ⟩ := (Finset.mem_filter.mp hR).2
        obtain ⟨v, hv, hcl⟩ := hbridge_class R hRI hRJ
        have hveq : v = v₀ := Finset.card_le_one.mp hv_le1 _ hv _ hv₀
        subst hveq
        rcases hcl with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hR, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hR, h2⟩)
      have hne1 : inArcAt D v₀ I ≠ outArcAt D v₀ J := fun h =>
        Finset.disjoint_left.mp hdisjIJ (mem_triArcs.mpr (inArcAt_mem v₀ I))
          (h ▸ mem_triArcs.mpr (outArcAt_mem v₀ J))
      have hne2 : outArcAt D v₀ I ≠ inArcAt D v₀ J := fun h =>
        Finset.disjoint_left.mp hdisjIJ (mem_triArcs.mpr (outArcAt_mem v₀ I))
          (h ▸ mem_triArcs.mpr (inArcAt_mem v₀ J))
      have hB1 : B1.card ≤ 1 := Finset.card_le_one.mpr fun R₁ h1 R₂ h2 =>
        dirTri_unique_of_two_arcs_general hne1
          (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h1).2.2
          (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h2).2.2
      have hB2 : B2.card ≤ 1 := Finset.card_le_one.mpr fun R₁ h1 R₂ h2 =>
        dirTri_unique_of_two_arcs_general hne2
          (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h1).2.2
          (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h2).2.2
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le B1 B2).trans (by omega))
  -- Part 3: Two distinct bridges use distinct arcs at `I`, distinct arcs at `J`, and are disjoint.
  refine ⟨hv_le1, hcard2, fun R₁ R₂ hne h1I h1J h2I h2J => ?_⟩
  have hR1neI : R₁ ≠ I := fun h => h1J (h ▸ hdisjIJ)
  have hR2neI : R₂ ≠ I := fun h => h2J (h ▸ hdisjIJ)
  have hR1neJ : R₁ ≠ J := fun h => h1I (h ▸ hdisjIJ.symm)
  have hR2neJ : R₂ ≠ J := fun h => h2I (h ▸ hdisjIJ.symm)
  obtain ⟨v₁, hv1, hcl1⟩ := hbridge_class R₁ h1I h1J
  obtain ⟨v₂, hv2, hcl2⟩ := hbridge_class R₂ h2I h2J
  have hveq : v₁ = v₂ := Finset.card_le_one.mp hv_le1 _ hv1 _ hv2
  subst hveq
  have hvI : v₁ ∈ triVerts D I := (Finset.mem_inter.mp hv1).1
  have hvJ : v₁ ∈ triVerts D J := (Finset.mem_inter.mp hv1).2
  have hne_in_out_I : inArcAt D v₁ I ≠ outArcAt D v₁ I := fun h =>
    D.loopless v₁ (by have ha := (outArcAt D v₁ I).2; rw [outArcAt_fst hvI, ← h, inArcAt_snd hvI] at ha; exact ha)
  have hne_in_out_J : inArcAt D v₁ J ≠ outArcAt D v₁ J := fun h =>
    D.loopless v₁ (by have ha := (outArcAt D v₁ J).2; rw [outArcAt_fst hvJ, ← h, inArcAt_snd hvJ] at ha; exact ha)
  have hne1 : inArcAt D v₁ I ≠ outArcAt D v₁ J := fun h =>
    Finset.disjoint_left.mp hdisjIJ (mem_triArcs.mpr (inArcAt_mem v₁ I))
      (h ▸ mem_triArcs.mpr (outArcAt_mem v₁ J))
  have hne2 : outArcAt D v₁ I ≠ inArcAt D v₁ J := fun h =>
    Finset.disjoint_left.mp hdisjIJ (mem_triArcs.mpr (outArcAt_mem v₁ I))
      (h ▸ mem_triArcs.mpr (inArcAt_mem v₁ J))
  have huniq_inter : ∀ (R T : DirTri D) (e : Arc D), R ≠ T → triHasArc D R e → triHasArc D T e →
      triArcs D R ∩ triArcs D T = {e} := by
    intro R T e hRT hRe hTe
    ext a
    simp only [Finset.mem_inter, mem_triArcs, Finset.mem_singleton]
    exact ⟨fun ⟨hRa, hTa⟩ => by
      by_contra hae; exact hRT (dirTri_unique_of_two_arcs_general hae hRa hRe hTa hTe),
      fun h => h ▸ ⟨hRe, hTe⟩⟩
  rcases hcl1 with ⟨h1a, h1b⟩ | ⟨h1a, h1b⟩ <;> rcases hcl2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩
  · exact (hne (dirTri_unique_of_two_arcs_general hne1 h1a h1b h2a h2b)).elim
  · rw [huniq_inter R₁ I _ hR1neI h1a (inArcAt_mem v₁ I),
        huniq_inter R₂ I _ hR2neI h2a (outArcAt_mem v₁ I),
        huniq_inter R₁ J _ hR1neJ h1b (outArcAt_mem v₁ J),
        huniq_inter R₂ J _ hR2neJ h2b (inArcAt_mem v₁ J)]
    exact ⟨Finset.disjoint_singleton.mpr hne_in_out_I,
      Finset.disjoint_singleton.mpr hne_in_out_J.symm,
      disjoint_of_distinct_shared_arcs hR1neI hR2neI hne_in_out_I
        (inArcAt_mem v₁ I) h1a (outArcAt_mem v₁ I) h2a⟩
  · rw [huniq_inter R₁ I _ hR1neI h1a (outArcAt_mem v₁ I),
        huniq_inter R₂ I _ hR2neI h2a (inArcAt_mem v₁ I),
        huniq_inter R₁ J _ hR1neJ h1b (inArcAt_mem v₁ J),
        huniq_inter R₂ J _ hR2neJ h2b (outArcAt_mem v₁ J)]
    exact ⟨Finset.disjoint_singleton.mpr hne_in_out_I.symm,
      Finset.disjoint_singleton.mpr hne_in_out_J,
      disjoint_of_distinct_shared_arcs hR1neI hR2neI hne_in_out_I.symm
        (outArcAt_mem v₁ I) h1a (inArcAt_mem v₁ I) h2a⟩
  · exact (hne (dirTri_unique_of_two_arcs_general hne2 h1a h1b h2a h2b)).elim

/-- **2-for-2 Inactive Exchange Characterization (Astra #127 §1.1):**
For two distinct inactive centers `I, J ∈ inactiveCenters D F M` in an oriented graph `D`:
1. Every row in `H_{I, J}` bridges both `I` and `J` (`contacts D M R = {I, J}`).
2. `H_{I, J}` is itself a packing of cardinality `≤ 2`.
3. A 2-for-2 exchange replacing `{I, J}` exists iff `(exchangePool D F M {I, J}).card = 2`. -/
theorem two_inactive_exchange_iff_two_bridges {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} {k : ℕ} (hM : IsLocallyExchangeMax D F M k)
    {I J : DirTri D} (hI : I ∈ inactiveCenters D F M) (hJ : J ∈ inactiveCenters D F M)
    (hIJ : I ≠ J) :
    (∀ R ∈ exchangePool D F M {I, J}, contacts D M R = {I, J}) ∧
    IsTriPacking D (exchangePool D F M {I, J}) (exchangePool D F M {I, J}) ∧
    (exchangePool D F M {I, J}).card ≤ 2 ∧
    ((∃ X : Finset (DirTri D), IsTriPacking D (exchangePool D F M {I, J}) X ∧ X.card = 2) ↔
      (exchangePool D F M {I, J}).card = 2) := by
  have hIM : I ∈ M := (Finset.mem_filter.mp hI).1
  have hJM : J ∈ M := (Finset.mem_filter.mp hJ).1
  have hdisjIJ : Disjoint (triArcs D I) (triArcs D J) := hM.1.2 I hIM J hJM hIJ
  have hbridge := two_disjoint_tris_bridges_le_two_and_matching hOr hdisjIJ
  have hall_eq : ∀ R ∈ exchangePool D F M {I, J}, contacts D M R = {I, J} := by
    intro R hR
    obtain ⟨hRFM, hsub⟩ := Finset.mem_filter.mp hR
    have hne := contacts_nonempty_of_locallyExchangeMax hM (Finset.mem_sdiff.mp hRFM).1
    have hI_in : I ∈ contacts D M R := by
      by_contra hIn
      have hsubJ : contacts D M R ⊆ {J} := fun K hK => by
        rcases Finset.mem_insert.mp (hsub hK) with rfl | hKJ
        · exact (hIn hK).elim
        · exact hKJ
      have hconJ : contacts D M R = {J} :=
        Finset.eq_of_subset_of_card_le hsubJ (by rw [Finset.card_singleton]; exact Finset.card_pos.mpr hne)
      exact (Finset.mem_filter.mp hJ).2 ⟨R, (mem_privComps_iff_contacts_eq_singleton hJM).mpr ⟨hRFM, hconJ⟩⟩
    have hJ_in : J ∈ contacts D M R := by
      by_contra hJn
      have hsubI : contacts D M R ⊆ {I} := fun K hK => by
        rcases Finset.mem_insert.mp (hsub hK) with rfl | hKJ
        · exact Finset.mem_singleton_self _
        · exact (hJn (Finset.mem_singleton.mp hKJ ▸ hK)).elim
      have hconI : contacts D M R = {I} :=
        Finset.eq_of_subset_of_card_le hsubI (by rw [Finset.card_singleton]; exact Finset.card_pos.mpr hne)
      exact (Finset.mem_filter.mp hI).2 ⟨R, (mem_privComps_iff_contacts_eq_singleton hIM).mpr ⟨hRFM, hconI⟩⟩
    exact Finset.Subset.antisymm hsub (Finset.insert_subset hI_in (Finset.singleton_subset_iff.mpr hJ_in))
  have hpack : IsTriPacking D (exchangePool D F M {I, J}) (exchangePool D F M {I, J}) := by
    refine ⟨Finset.Subset.rfl, fun R₁ h1 R₂ h2 hne => ?_⟩
    have h1eq := hall_eq R₁ h1
    have h2eq := hall_eq R₂ h2
    exact (hbridge.2.2 R₁ R₂ hne
      (mem_contacts.mp (h1eq ▸ Finset.mem_insert_self I {J})).2
      (mem_contacts.mp (h1eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self J))).2
      (mem_contacts.mp (h2eq ▸ Finset.mem_insert_self I {J})).2
      (mem_contacts.mp (h2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self J))).2).2.2
  have hle2 : (exchangePool D F M {I, J}).card ≤ 2 := by
    refine (Finset.card_le_card (fun R hR => ?_)).trans hbridge.2.1
    have heq := hall_eq R hR
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (mem_contacts.mp (heq ▸ Finset.mem_insert_self I {J})).2,
      (mem_contacts.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self J))).2⟩
  refine ⟨hall_eq, hpack, hle2, ⟨fun ⟨X, hX, hXc⟩ => ?_, fun hc => ⟨_, hpack, hc⟩⟩⟩
  have := Finset.card_le_card hX.1
  omega

/-! ### Anchor-Only Purchase, IA / II Row Decomposition & Activity-Maximizer Potential (§§1.2, 2) -/

/-- Anchor arcs of active centers ONLY (excluding inactive-center arcs). -/
noncomputable def anchorsOnly (D : Digraph V) (F M : Finset (DirTri D)) : Finset (Arc D) :=
  (activeCenters D F M).image (anchorArc D F M)

/-- Union of all `3 * D_inact` arcs of inactive centers. -/
noncomputable def inactiveSup (D : Digraph V) (F M : Finset (DirTri D)) : Finset (Arc D) :=
  (inactiveCenters D F M).biUnion (triArcs D)

lemma inactiveSup_card {D : Digraph V} {F M : Finset (DirTri D)} (hM : IsTriPacking D F M) :
    (inactiveSup D F M).card = 3 * (inactiveCenters D F M).card := by
  dsimp only [inactiveSup]
  have hdisj : Set.PairwiseDisjoint (inactiveCenters D F M : Set (DirTri D)) (triArcs D) :=
    fun J₁ h1 J₂ h2 hne =>
      hM.2 J₁ (Finset.mem_filter.mp (Finset.mem_coe.mp h1)).1
           J₂ (Finset.mem_filter.mp (Finset.mem_coe.mp h2)).1 hne
  rw [Finset.card_biUnion hdisj]
  rw [Finset.sum_congr rfl fun J _ => triArcs_card J, Finset.sum_const, smul_eq_mul, mul_comm]

lemma activeAnchorCover_eq_union (D : Digraph V) (F M : Finset (DirTri D)) :
    activeAnchorCover D F M = anchorsOnly D F M ∪ inactiveSup D F M := rfl

/-- Outside rows remaining uncovered after buying ONLY the `A` active anchor arcs. -/
noncomputable def afterAnchors (D : Digraph V) (F M : Finset (DirTri D)) : Finset (DirTri D) :=
  (F \ M).filter fun R => Disjoint (triArcs D R) (anchorsOnly D F M)

/-- Uncovered outside rows with exactly `1` inactive contact (IA rows). -/
noncomputable def iaRows (D : Digraph V) (F M : Finset (DirTri D)) : Finset (DirTri D) :=
  (afterAnchors D F M).filter fun R => (contacts D M R ∩ inactiveCenters D F M).card = 1

/-- Distinct inactive-center arcs hit by IA rows (`L`, with `f = |L|`). -/
noncomputable def forcedInactiveArcs (D : Digraph V) (F M : Finset (DirTri D)) : Finset (Arc D) :=
  inactiveSup D F M ∩ (iaRows D F M).biUnion (triArcs D)

/-- Uncovered outside rows with exactly `2` inactive contacts (`b` rows). -/
noncomputable def ii2Rows (D : Digraph V) (F M : Finset (DirTri D)) : Finset (DirTri D) :=
  (afterAnchors D F M).filter fun R => (contacts D M R ∩ inactiveCenters D F M).card = 2

/-- Mixed II rows: uncovered outside rows with `2` inactive contacts AND `1` active contact (`b_m`). -/
noncomputable def mixedII2Rows (D : Digraph V) (F M : Finset (DirTri D)) : Finset (DirTri D) :=
  (ii2Rows D F M).filter fun R => (contacts D M R ∩ activeCenters D F M).Nonempty

/-- Uncovered outside rows with `3` inactive contacts. -/
noncomputable def ii3Rows (D : Digraph V) (F M : Finset (DirTri D)) : Finset (DirTri D) :=
  (afterAnchors D F M).filter fun R => (contacts D M R ∩ inactiveCenters D F M).card = 3

/-- All II rows: uncovered outside rows with at least `2` inactive contacts. -/
noncomputable def iiRows (D : Digraph V) (F M : Finset (DirTri D)) : Finset (DirTri D) :=
  (afterAnchors D F M).filter fun R => 2 ≤ (contacts D M R ∩ inactiveCenters D F M).card

lemma forcedInactiveArcs_subset_inactiveSup (D : Digraph V) (F M : Finset (DirTri D)) :
    forcedInactiveArcs D F M ⊆ inactiveSup D F M := Finset.inter_subset_left

/-- Under local 1-exchange maximality, `residualRows D F M` consists precisely of the
pure-active uncovered outside rows (0 inactive contacts). -/
lemma residualRows_eq_afterAnchors_zero_inactive {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsLocallyExchangeMax D F M 1) :
    residualRows D F M =
      (afterAnchors D F M).filter fun R => (contacts D M R ∩ inactiveCenters D F M).card = 0 := by
  ext R
  simp only [residualRows, afterAnchors, Finset.mem_filter, Finset.mem_sdiff,
    activeAnchorCover_eq_union, Finset.disjoint_union_right, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem, Finset.mem_inter, mem_contacts]
  constructor
  · rintro ⟨hRF, hdisjA, hdisjI⟩
    have hRnM : R ∉ M := by
      intro hRM
      by_cases hact : (privComps D F M R).Nonempty
      · have hRa : R ∈ activeCenters D F M := Finset.mem_filter.mpr ⟨hRM, hact⟩
        exact Finset.disjoint_left.mp hdisjA
          (mem_triArcs.mpr (anchorArc_spec hM hRa).1) (Finset.mem_image_of_mem _ hRa)
      · have hRi : R ∈ inactiveCenters D F M := Finset.mem_filter.mpr ⟨hRM, hact⟩
        obtain ⟨e, he⟩ := triArcs_nonempty R
        exact Finset.disjoint_left.mp hdisjI he (Finset.mem_biUnion.mpr ⟨R, hRi, he⟩)
    refine ⟨⟨⟨hRF, hRnM⟩, hdisjA⟩, fun J ⟨⟨_, hnd⟩, hJi⟩ => ?_⟩
    obtain ⟨e, heR, heJ⟩ := Finset.not_disjoint_iff.mp hnd
    exact Finset.disjoint_left.mp hdisjI heR (Finset.mem_biUnion.mpr ⟨J, hJi, heJ⟩)
  · rintro ⟨⟨⟨hRF, _⟩, hdisjA⟩, hnoI⟩
    refine ⟨hRF, hdisjA, Finset.disjoint_left.mpr fun e heR heSup => ?_⟩
    obtain ⟨J, hJi, heJ⟩ := Finset.mem_biUnion.mp heSup
    exact hnoI J ⟨⟨(Finset.mem_filter.mp hJi).1, Finset.not_disjoint_iff.mpr ⟨e, heR, heJ⟩⟩, hJi⟩

/-- Every row `R ∈ afterAnchors D F M` avoids every private competitor `P ∈ privComps D F M I`
at each active contact `I ∈ contacts D M R ∩ activeCenters D F M`. -/
lemma afterAnchors_disjoint_privComps {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsLocallyExchangeMax D F M 1) {R I P : DirTri D}
    (hR : R ∈ afterAnchors D F M) (hI : I ∈ contacts D M R)
    (hIa : I ∈ activeCenters D F M) (hP : P ∈ privComps D F M I) :
    Disjoint (triArcs D R) (triArcs D P) := by
  obtain ⟨hRFM, hdisjA⟩ := Finset.mem_filter.mp hR
  obtain ⟨hIM, hnd⟩ := mem_contacts.mp hI
  obtain ⟨e, heR, heI⟩ := Finset.not_disjoint_iff.mp hnd
  have ha := anchorArc_spec hM hIa
  have he_ne : e ≠ anchorArc D F M I := fun heq =>
    Finset.disjoint_left.mp hdisjA (heq ▸ heR) (Finset.mem_image_of_mem _ hIa)
  have hRneI : R ≠ I := fun h => (Finset.mem_sdiff.mp hRFM).2 (h ▸ hIM)
  have hPneI : P ≠ I := fun h => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).2 (h ▸ hIM)
  exact disjoint_of_distinct_shared_arcs hRneI hPneI he_ne
    (mem_triArcs.mp heI) (mem_triArcs.mp heR) ha.1 (ha.2 P hP)

/-- Every IA row meets `forcedInactiveArcs D F M`. -/
lemma iaRows_hit_by_forced {D : Digraph V} {F M : Finset (DirTri D)} {R : DirTri D}
    (hR : R ∈ iaRows D F M) :
    ∃ e ∈ forcedInactiveArcs D F M, triHasArc D R e := by
  have hc1 := (Finset.mem_filter.mp hR).2
  obtain ⟨J, hJeq⟩ := Finset.card_eq_one.mp hc1
  have hJm : J ∈ contacts D M R ∩ inactiveCenters D F M := hJeq ▸ Finset.mem_singleton_self J
  obtain ⟨hJc, hJi⟩ := Finset.mem_inter.mp hJm
  obtain ⟨e, heR, heJ⟩ := Finset.not_disjoint_iff.mp (mem_contacts.mp hJc).2
  exact ⟨e, Finset.mem_inter.mpr
    ⟨Finset.mem_biUnion.mpr ⟨J, hJi, heJ⟩, Finset.mem_biUnion.mpr ⟨R, hR, heR⟩⟩,
    mem_triArcs.mp heR⟩

/-- Exact cardinality of `triArcs D R ∩ inactiveSup D F M` equals the number of inactive
contacts of `R` (for any `R ∉ M` in a packing `M`). -/
lemma card_inter_inactiveSup_eq_card_inactive_contacts {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsTriPacking D F M) {R : DirTri D} (hRnM : R ∉ M) :
    (triArcs D R ∩ inactiveSup D F M).card = (contacts D M R ∩ inactiveCenters D F M).card := by
  -- Map each `e ∈ triArcs D R ∩ inactiveSup` to its unique `J ∈ inactiveCenters` containing `e`.
  have hex : ∀ e ∈ triArcs D R ∩ inactiveSup D F M,
      ∃ J ∈ contacts D M R ∩ inactiveCenters D F M, e ∈ triArcs D J := by
    intro e he
    obtain ⟨heR, heSup⟩ := Finset.mem_inter.mp he
    obtain ⟨J, hJi, heJ⟩ := Finset.mem_biUnion.mp heSup
    exact ⟨J, Finset.mem_inter.mpr ⟨mem_contacts.mpr ⟨(Finset.mem_filter.mp hJi).1,
      Finset.not_disjoint_iff.mpr ⟨e, heR, heJ⟩⟩, hJi⟩, heJ⟩
  refine Finset.card_bij (fun e he => (hex e he).choose) (fun e he => (hex e he).choose_spec.1)
    (fun e₁ h1 e₂ h2 heq => ?_) (fun J hJ => ?_)
  · by_contra hne
    set J := (hex e₁ h1).choose
    have hJM : J ∈ M := (Finset.mem_filter.mp (Finset.mem_inter.mp (hex e₁ h1).choose_spec.1).2).1
    have hRneJ : R ≠ J := fun h => hRnM (h ▸ hJM)
    exact hRneJ (dirTri_unique_of_two_arcs_general hne
      (mem_triArcs.mp (Finset.mem_inter.mp h1).1) (mem_triArcs.mp (Finset.mem_inter.mp h2).1)
      (mem_triArcs.mp (hex e₁ h1).choose_spec.2) (mem_triArcs.mp (heq ▸ (hex e₂ h2).choose_spec.2)))
  · obtain ⟨hJc, hJi⟩ := Finset.mem_inter.mp hJ
    obtain ⟨e, heR, heJ⟩ := Finset.not_disjoint_iff.mp (mem_contacts.mp hJc).2
    have he_in : e ∈ triArcs D R ∩ inactiveSup D F M :=
      Finset.mem_inter.mpr ⟨heR, Finset.mem_biUnion.mpr ⟨J, hJi, heJ⟩⟩
    refine ⟨e, he_in, ?_⟩
    set J' := (hex e he_in).choose
    by_contra hne
    exact Finset.disjoint_left.mp
      (hM.2 J' (Finset.mem_filter.mp (Finset.mem_inter.mp (hex e he_in).choose_spec.1).2).1
        J (Finset.mem_filter.mp hJi).1 hne)
      (hex e he_in).choose_spec.2 heJ

/-- Activity-maximizing maximum packing predicate (Astra #127 §1.2). -/
def IsActivityMaxPacking (D : Digraph V) (F M : Finset (DirTri D)) : Prop :=
  IsTriPacking D F M ∧ M.card = nuSel D F ∧
  ∀ M' : Finset (DirTri D), IsTriPacking D F M' → M'.card = nuSel D F →
    (activeCenters D F M').card ≤ (activeCenters D F M).card

/-- Every finite selected family `F` has an activity-maximizing maximum packing. -/
theorem exists_activity_max_triPacking (D : Digraph V) (F : Finset (DirTri D)) :
    ∃ M : Finset (DirTri D), IsActivityMaxPacking D F M := by
  let MaxPacks := F.powerset.filter fun M => IsTriPacking D F M ∧ M.card = nuSel D F
  obtain ⟨M₀, hM₀, hM₀c⟩ := exists_max_triPacking D F
  have hne : MaxPacks.Nonempty :=
    ⟨M₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM₀.1, hM₀, hM₀c⟩⟩
  obtain ⟨M, hMmem, hMmax⟩ := MaxPacks.exists_max_image (fun P => (activeCenters D F P).card) hne
  obtain ⟨_, hMpack, hMcard⟩ := Finset.mem_filter.mp hMmem
  exact ⟨M, hMpack, hMcard, fun M' hM' hM'c =>
    hMmax M' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hM'.1, hM', hM'c⟩)⟩

/-- Inactive targets `G_I`: inactive centers reached by an IA row whose sole active contact is `I`. -/
noncomputable def iaTargets (D : Digraph V) (F M : Finset (DirTri D)) (I : DirTri D) :
    Finset (DirTri D) :=
  (inactiveCenters D F M).filter fun J => ∃ R ∈ iaRows D F M, contacts D M R = {I, J}

/-- Blocked active centers `B(P)` when swapping active center `I` to private competitor `P`. -/
noncomputable def blockedActives (D : Digraph V) (F M : Finset (DirTri D))
    (I P : DirTri D) : Finset (DirTri D) :=
  (activeCenters D F M).filter fun K =>
    K ≠ I ∧ ∀ Q ∈ privComps D F M K, ¬ Disjoint (triArcs D P) (triArcs D Q)

/-- Every active center blocked by a private competitor `P ∈ privComps D F M I` is a
single-competitor active center (Astra #127 §1.2, no multiplicity cap). -/
lemma blockedActives_subset_singleCompCenters {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsLocallyExchangeMax D F M 1) {I P : DirTri D}
    (_hI : I ∈ activeCenters D F M) (hP : P ∈ privComps D F M I) :
    blockedActives D F M I P ⊆ singleCompCenters D F M := by
  intro K hK
  obtain ⟨hKa, hKI, hall⟩ := Finset.mem_filter.mp hK
  obtain ⟨hKM, hKne⟩ := Finset.mem_filter.mp hKa
  refine Finset.mem_filter.mpr ⟨hKM, le_antisymm ?_ (Finset.card_pos.mpr hKne)⟩
  refine Finset.card_le_one.mpr fun Q₁ h1 Q₂ h2 => ?_
  by_contra hQ12
  have haK := anchorArc_spec hM hKa
  have hPdisjK : Disjoint (triArcs D P) (triArcs D K) :=
    (Finset.mem_filter.mp hP).2.2 K hKM hKI
  obtain ⟨a₁, ha1P, ha1Q1⟩ := Finset.not_disjoint_iff.mp (hall Q₁ h1)
  obtain ⟨a₂, ha2P, ha2Q2⟩ := Finset.not_disjoint_iff.mp (hall Q₂ h2)
  have ha1_ne : a₁ ≠ anchorArc D F M K := fun h =>
    Finset.disjoint_left.mp hPdisjK ha1P (h ▸ mem_triArcs.mpr haK.1)
  have ha2_ne : a₂ ≠ anchorArc D F M K := fun h =>
    Finset.disjoint_left.mp hPdisjK ha2P (h ▸ mem_triArcs.mpr haK.1)
  by_cases ha12 : a₁ = a₂
  · exact hQ12 (dirTri_unique_of_two_arcs_general ha1_ne
      (mem_triArcs.mp ha1Q1) (haK.2 Q₁ h1) (ha12 ▸ mem_triArcs.mp ha2Q2) (haK.2 Q₂ h2))
  · exact hQ12 ((three_dirTri_eq_of_pairwise_distinct_arcs
      (mem_triArcs.mp ha1P) (mem_triArcs.mp ha1Q1)
      (mem_triArcs.mp ha2P) (mem_triArcs.mp ha2Q2)
      (haK.2 Q₁ h1) (haK.2 Q₂ h2)
      ha12 ha1_ne ha2_ne).1.symm.trans
      (three_dirTri_eq_of_pairwise_distinct_arcs
      (mem_triArcs.mp ha1P) (mem_triArcs.mp ha1Q1)
      (mem_triArcs.mp ha2P) (mem_triArcs.mp ha2Q2)
      (haK.2 Q₁ h1) (haK.2 Q₂ h2)
      ha12 ha1_ne ha2_ne).2)

/-- **Activity-Maximizer Loss Bound — First Inequality (Eq. (2), Astra #127 §1.2, NO Cap):**
In any activity-maximizing maximum packing `M`, for every active center `I` and every private
competitor `P ∈ privComps D F M I`, `|G_I| ≤ |B(P)|`. -/
theorem inactive_ia_targets_card_le_blocked {D : Digraph V} {F M : Finset (DirTri D)}
    (hAct : IsActivityMaxPacking D F M) {I P : DirTri D}
    (hI : I ∈ activeCenters D F M) (hP : P ∈ privComps D F M I) :
    (iaTargets D F M I).card ≤ (blockedActives D F M I P).card := by
  have hM1 : IsLocallyExchangeMax D F M 1 := isLocallyExchangeMax_of_max hAct.1 hAct.2.1 1
  have hIM : I ∈ M := (Finset.mem_filter.mp hI).1
  have hPnM : P ∉ M := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hP).1).2
  have hPX : IsTriPacking D (exchangePool D F M {I}) {P} := by
    refine ⟨Finset.singleton_subset_iff.mpr ?_, fun a ha b hb hne =>
      (hne ((Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm)).elim⟩
    rw [exchangePool_singleton hM1 hIM]; exact hP
  have hex := exchange_preserves_max_and_removed_no_retained_contact
    hAct.1 hAct.2.1 (Finset.singleton_subset_iff.mpr hIM) hPX (by simp)
  set M' := (M \ {I}) ∪ {P}
  have hM'_pack : IsTriPacking D F M' := hex.1
  have hM'_card : M'.card = nuSel D F := hex.2.1
  -- 1. `P` is active in `M'` (witnessed by `I`).
  have hP_act : P ∈ activeCenters D F M' := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_singleton_self P), ⟨I, ?_⟩⟩
    rw [mem_privComps_iff_contacts_eq_singleton (Finset.mem_union_right _ (Finset.mem_singleton_self P))]
    refine ⟨Finset.mem_sdiff.mpr ⟨hAct.1.1 hIM, fun hIM' => ?_⟩, ?_⟩
    · rcases Finset.mem_union.mp hIM' with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_singleton_self I)
      · exact hPnM (Finset.mem_singleton.mp h2 ▸ hIM)
    · rw [hex.2.2.1 I (Finset.mem_singleton_self I)]
      ext Q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ fun hd => (Finset.mem_filter.mp hP).2.1 hd.symm⟩⟩
  -- 2. Every `J ∈ iaTargets D F M I` becomes active in `M'`.
  have hG_sub : iaTargets D F M I ⊆ activeCenters D F M' := by
    intro J hJ
    obtain ⟨hJi, R, hRia, hRcon⟩ := Finset.mem_filter.mp hJ
    have hJM : J ∈ M := (Finset.mem_filter.mp hJi).1
    have hJneI : J ≠ I := fun h => (Finset.mem_filter.mp hJi).2 (h ▸ (Finset.mem_filter.mp hI).2)
    have hJM' : J ∈ M' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hJM, by simp [hJneI]⟩)
    refine Finset.mem_filter.mpr ⟨hJM', ⟨R, ?_⟩⟩
    rw [mem_privComps_iff_contacts_eq_singleton hJM']
    have hRa : R ∈ afterAnchors D F M := (Finset.mem_filter.mp hRia).1
    have hRFM := (Finset.mem_filter.mp hRa).1
    have hdisjRP : Disjoint (triArcs D R) (triArcs D P) :=
      afterAnchors_disjoint_privComps hM1 hRa (hRcon ▸ Finset.mem_insert_self I {J}) hI hP
    have hRneP : R ≠ P := fun h => by
      obtain ⟨e, he⟩ := triArcs_nonempty R; exact Finset.disjoint_left.mp hdisjRP he (h ▸ he)
    refine ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hRFM).1, fun hRM' => ?_⟩, ?_⟩
    · rcases Finset.mem_union.mp hRM' with h1 | h2
      · exact (Finset.mem_sdiff.mp hRFM).2 (Finset.mem_sdiff.mp h1).1
      · exact hRneP (Finset.mem_singleton.mp h2)
    · rw [contacts_after_exchange, hRcon]
      ext K
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_filter]
      constructor
      · rintro (⟨rfl | rfl, hKn⟩ | ⟨rfl, hnd⟩)
        · exact (hKn rfl).elim
        · rfl
        · exact (hnd hdisjRP).elim
      · rintro rfl; exact Or.inl ⟨Or.inr rfl, hJneI⟩
  -- 3. Every `K ∈ activeCenters D F M \ insert I (blockedActives D F M I P)` stays active in `M'`.
  let Keep := activeCenters D F M \ insert I (blockedActives D F M I P)
  have hKeep_sub : Keep ⊆ activeCenters D F M' := by
    intro K hK
    obtain ⟨hKa, hKn⟩ := Finset.mem_sdiff.mp hK
    have hKM : K ∈ M := (Finset.mem_filter.mp hKa).1
    have hKneI : K ≠ I := fun h => by subst h; exact hKn (Finset.mem_insert_self _ _)
    have hKnb : K ∉ blockedActives D F M I P := fun h => hKn (Finset.mem_insert_of_mem h)
    have hexQ : ∃ Q ∈ privComps D F M K, Disjoint (triArcs D P) (triArcs D Q) := by
      by_contra hall
      push Not at hall
      exact hKnb (Finset.mem_filter.mpr ⟨hKa, hKneI, hall⟩)
    obtain ⟨Q, hQ, hdisjPQ⟩ := hexQ
    have hKM' : K ∈ M' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hKM, by simp [hKneI]⟩)
    have hQFM : Q ∈ F \ M := (Finset.mem_filter.mp hQ).1
    have hQneP : Q ≠ P := fun h => by
      obtain ⟨e, he⟩ := triArcs_nonempty Q; exact Finset.disjoint_left.mp hdisjPQ (h ▸ he) he
    refine Finset.mem_filter.mpr ⟨hKM', ⟨Q, ?_⟩⟩
    rw [mem_privComps_iff_contacts_eq_singleton hKM']
    refine ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hQFM).1, fun hQM' => ?_⟩, ?_⟩
    · rcases Finset.mem_union.mp hQM' with h1 | h2
      · exact (Finset.mem_sdiff.mp hQFM).2 (Finset.mem_sdiff.mp h1).1
      · exact hQneP (Finset.mem_singleton.mp h2)
    · rw [contacts_after_exchange, ((mem_privComps_iff_contacts_eq_singleton hKM).mp hQ).2]
      ext X
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨rfl, hnd⟩)
        · rfl
        · exact (hnd hdisjPQ.symm).elim
      · rintro rfl; exact Or.inl ⟨rfl, hKneI⟩
  -- Compare cardinalities!
  have hdisj_GK : Disjoint (iaTargets D F M I) Keep := Finset.disjoint_left.mpr fun X hXG hXK =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp hXG).1).2
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp hXK).1).2
  have hP_not_GK : P ∉ iaTargets D F M I ∪ Keep := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact hPnM (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
    · exact hPnM (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1
  have hsub_all : insert P (iaTargets D F M I ∪ Keep) ⊆ activeCenters D F M' :=
    Finset.insert_subset hP_act (Finset.union_subset hG_sub hKeep_sub)
  have hcard_le : (insert P (iaTargets D F M I ∪ Keep)).card ≤ (activeCenters D F M).card :=
    (Finset.card_le_card hsub_all).trans (hAct.2.2 M' hM'_pack hM'_card)
  rw [Finset.card_insert_of_notMem hP_not_GK, Finset.card_union_of_disjoint hdisj_GK] at hcard_le
  have hsub_ins : insert I (blockedActives D F M I P) ⊆ activeCenters D F M :=
    Finset.insert_subset hI (Finset.filter_subset _ _)
  have hI_not_b : I ∉ blockedActives D F M I P := fun h => (Finset.mem_filter.mp h).2.1 rfl
  have hKeep_card : Keep.card = (activeCenters D F M).card - (1 + (blockedActives D F M I P).card) := by
    dsimp only [Keep]
    rw [Finset.card_sdiff_of_subset hsub_ins, Finset.card_insert_of_notMem hI_not_b]; omega
  have hle_act : 1 + (blockedActives D F M I P).card ≤ (activeCenters D F M).card := by
    have := Finset.card_le_card hsub_ins
    rw [Finset.card_insert_of_notMem hI_not_b] at this
    omega
  omega

/-- **Activity-Maximizer Loss Bound — Second Inequality (Eq. (2), Astra #127 §1.2, Cap `d`):**
In any activity-maximizing maximum packing `M` under `MultCap D F d`:
`∑ I ∈ activeCenters D F M, |P_I| * |G_I| ≤ 2 * (d - 1) * s`. -/
theorem sum_privComps_mul_ia_targets_le {D : Digraph V} {F M : Finset (DirTri D)} {d : ℕ}
    (hAct : IsActivityMaxPacking D F M) (hcap : MultCap D F d) :
    ∑ I ∈ activeCenters D F M, (privComps D F M I).card * (iaTargets D F M I).card ≤
      2 * (d - 1) * (singleCompCenters D F M).card := by
  have hM1 : IsLocallyExchangeMax D F M 1 := isLocallyExchangeMax_of_max hAct.1 hAct.2.1 1
  -- Step 1: Bound LHS by double sum of `1_{K ∈ B(P)}`.
  have hstep1 : ∑ I ∈ activeCenters D F M, (privComps D F M I).card * (iaTargets D F M I).card ≤
      ∑ K ∈ singleCompCenters D F M,
        ∑ I ∈ activeCenters D F M,
          ((privComps D F M I).filter fun P => K ∈ blockedActives D F M I P).card := by
    calc ∑ I ∈ activeCenters D F M, (privComps D F M I).card * (iaTargets D F M I).card
        = ∑ I ∈ activeCenters D F M, ∑ _P ∈ privComps D F M I, (iaTargets D F M I).card := by
            refine Finset.sum_congr rfl fun I _ => by simp
      _ ≤ ∑ I ∈ activeCenters D F M, ∑ P ∈ privComps D F M I, (blockedActives D F M I P).card :=
            Finset.sum_le_sum fun I hI => Finset.sum_le_sum fun P hP =>
              inactive_ia_targets_card_le_blocked hAct hI hP
      _ = ∑ I ∈ activeCenters D F M, ∑ P ∈ privComps D F M I,
            ∑ K ∈ singleCompCenters D F M, (if K ∈ blockedActives D F M I P then 1 else 0) := by
            refine Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun P hP => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
            congr 1
            ext K
            simp only [Finset.mem_filter]
            exact ⟨fun h => ⟨blockedActives_subset_singleCompCenters hM1 hI hP h, h⟩, fun h => h.2⟩
      _ = ∑ I ∈ activeCenters D F M, ∑ K ∈ singleCompCenters D F M,
            ∑ P ∈ privComps D F M I, (if K ∈ blockedActives D F M I P then 1 else 0) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ K ∈ singleCompCenters D F M, ∑ I ∈ activeCenters D F M,
            ∑ P ∈ privComps D F M I, (if K ∈ blockedActives D F M I P then 1 else 0) :=
            Finset.sum_comm
      _ = ∑ K ∈ singleCompCenters D F M, ∑ I ∈ activeCenters D F M,
            ((privComps D F M I).filter fun P => K ∈ blockedActives D F M I P).card :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [Finset.card_filter]
  -- Step 2: Bound each single-competitor `K`'s inner sum by `2 * (d - 1)`.
  have hperK : ∀ K ∈ singleCompCenters D F M,
      ∑ I ∈ activeCenters D F M,
        ((privComps D F M I).filter fun P => K ∈ blockedActives D F M I P).card ≤ 2 * (d - 1) := by
    intro K hK
    have hKa : K ∈ activeCenters D F M := singleCompCenters_subset_activeCenters D F M hK
    have hKM : K ∈ M := (Finset.mem_filter.mp hK).1
    obtain ⟨Q, hQeq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hK).2
    have hQK : Q ∈ privComps D F M K := hQeq ▸ Finset.mem_singleton_self Q
    have hQF : Q ∈ F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hQK).1).1
    let Targets : Finset (DirTri D) :=
      ((triArcs D Q).erase (anchorArc D F M K)).biUnion fun e =>
        (F.filter fun T => triHasArc D T e).erase Q
    have hT_card : Targets.card ≤ 2 * (d - 1) := by
      have haQ : anchorArc D F M K ∈ triArcs D Q := mem_triArcs.mpr ((anchorArc_spec hM1 hKa).2 Q hQK)
      calc Targets.card
          ≤ ∑ e ∈ (triArcs D Q).erase (anchorArc D F M K),
              ((F.filter fun T => triHasArc D T e).erase Q).card := Finset.card_biUnion_le
        _ ≤ ∑ _e ∈ (triArcs D Q).erase (anchorArc D F M K), (d - 1) := by
              refine Finset.sum_le_sum fun e he => ?_
              have hQin : Q ∈ F.filter fun T => triHasArc D T e :=
                Finset.mem_filter.mpr ⟨hQF, mem_triArcs.mp (Finset.mem_of_mem_erase he)⟩
              rw [Finset.card_erase_of_mem hQin]
              have := hcap e; omega
        _ = 2 * (d - 1) := by
              rw [Finset.sum_const, Finset.card_erase_of_mem haQ, triArcs_card Q, smul_eq_mul]
    have hdisj_I : Set.PairwiseDisjoint (activeCenters D F M : Set (DirTri D))
        (fun I => (privComps D F M I).filter fun P => K ∈ blockedActives D F M I P) := by
      intro I₁ h1 I₂ h2 hne
      exact (privComps_disjoint (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1 hne).mono
        (Finset.filter_subset _ _) (Finset.filter_subset _ _)
    have hsub_T : (activeCenters D F M).biUnion
        (fun I => (privComps D F M I).filter fun P => K ∈ blockedActives D F M I P) ⊆ Targets := by
      intro P hP
      obtain ⟨I, hIa, hPf⟩ := Finset.mem_biUnion.mp hP
      obtain ⟨hPI, hKb⟩ := Finset.mem_filter.mp hPf
      obtain ⟨_, hKI, hall⟩ := Finset.mem_filter.mp hKb
      have hPF : P ∈ F := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hPI).1).1
      have hPneQ : P ≠ Q := fun h =>
        Finset.disjoint_left.mp
          (privComps_disjoint (Finset.mem_filter.mp hIa).1 hKM hKI.symm) hPI (h ▸ hQK)
      obtain ⟨e, heP, heQ⟩ := Finset.not_disjoint_iff.mp (hall Q hQK)
      have he_ne_a : e ≠ anchorArc D F M K := fun h =>
        Finset.disjoint_left.mp ((Finset.mem_filter.mp hPI).2.2 K hKM hKI) heP
          (h ▸ mem_triArcs.mpr (anchorArc_spec hM1 hKa).1)
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_erase.mpr ⟨he_ne_a, heQ⟩,
        Finset.mem_erase.mpr ⟨hPneQ, Finset.mem_filter.mpr ⟨hPF, mem_triArcs.mp heP⟩⟩⟩
    calc ∑ I ∈ activeCenters D F M,
            ((privComps D F M I).filter fun P => K ∈ blockedActives D F M I P).card
        = ((activeCenters D F M).biUnion
            (fun I => (privComps D F M I).filter fun P => K ∈ blockedActives D F M I P)).card :=
            (Finset.card_biUnion hdisj_I).symm
      _ ≤ Targets.card := Finset.card_le_card hsub_T
      _ ≤ 2 * (d - 1) := hT_card
  calc ∑ I ∈ activeCenters D F M, (privComps D F M I).card * (iaTargets D F M I).card
      ≤ ∑ K ∈ singleCompCenters D F M,
          ∑ I ∈ activeCenters D F M,
            ((privComps D F M I).filter fun P => K ∈ blockedActives D F M I P).card := hstep1
    _ ≤ ∑ _K ∈ singleCompCenters D F M, 2 * (d - 1) := Finset.sum_le_sum hperK
    _ = 2 * (d - 1) * (singleCompCenters D F M).card := by simp [mul_comm]

/-- **Partial-Swap Obstruction for an IA Row (Astra #127 §1.2):**
In any activity-maximizing maximum packing `M`, for any IA row `R ∈ iaRows D F M` with active
contact set `S = N_M(R) ∩ activeCenters D F M`, if `rep` chooses pairwise arc-disjoint private
competitors `rep I ∈ privComps D F M I` for `I ∈ S`, then some untouched active center
`K ∈ activeCenters D F M \ S` has EVERY private competitor meeting some `rep I` (`I ∈ S`). -/
theorem ia_partial_swap_must_block {D : Digraph V} {F M : Finset (DirTri D)}
    (hAct : IsActivityMaxPacking D F M) {R : DirTri D} (hR : R ∈ iaRows D F M)
    (rep : DirTri D → DirTri D)
    (hrep_mem : ∀ I ∈ contacts D M R ∩ activeCenters D F M, rep I ∈ privComps D F M I)
    (hrep_disj : ∀ I ∈ contacts D M R ∩ activeCenters D F M,
      ∀ J ∈ contacts D M R ∩ activeCenters D F M, I ≠ J →
      Disjoint (triArcs D (rep I)) (triArcs D (rep J))) :
    ∃ K ∈ activeCenters D F M \ (contacts D M R ∩ activeCenters D F M),
      ∀ Q ∈ privComps D F M K, ∃ I ∈ contacts D M R ∩ activeCenters D F M,
        ¬ Disjoint (triArcs D Q) (triArcs D (rep I)) := by
  have hM1 : IsLocallyExchangeMax D F M 1 := isLocallyExchangeMax_of_max hAct.1 hAct.2.1 1
  let S := contacts D M R ∩ activeCenters D F M
  have hSM : S ⊆ M := fun I hI => (Finset.mem_filter.mp (Finset.mem_inter.mp hI).2).1
  have hinj : Set.InjOn rep S := fun I hI J hJ heq => by
    by_contra hne
    obtain ⟨e, he⟩ := triArcs_nonempty (rep I)
    exact Finset.disjoint_left.mp (hrep_disj I hI J hJ hne) he (heq ▸ he)
  let X := S.image rep
  have hX_pack : IsTriPacking D (exchangePool D F M S) X := by
    refine ⟨fun P hP => ?_, fun P₁ h1 P₂ h2 hne => ?_⟩
    · obtain ⟨I, hIS, rfl⟩ := Finset.mem_image.mp hP
      have hcon := (mem_privComps_iff_contacts_eq_singleton (hSM hIS)).mp (hrep_mem I hIS)
      exact Finset.mem_filter.mpr ⟨hcon.1, hcon.2 ▸ Finset.singleton_subset_iff.mpr hIS⟩
    · obtain ⟨I₁, hI1, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨I₂, hI2, rfl⟩ := Finset.mem_image.mp h2
      exact hrep_disj I₁ hI1 I₂ hI2 (fun h => hne (congrArg rep h))
  have hX_card : X.card = S.card := Finset.card_image_of_injOn hinj
  have hex := exchange_preserves_max_and_removed_no_retained_contact hAct.1 hAct.2.1 hSM hX_pack hX_card
  set M' := (M \ S) ∪ X
  have hdisjMX : Disjoint M X := Finset.disjoint_right.mpr fun P hPX => by
    obtain ⟨I, hIS, rfl⟩ := Finset.mem_image.mp hPX
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hrep_mem I hIS)).1).2
  by_contra hno
  push Not at hno
  -- Show `X ∪ {J₀} ∪ (activeCenters \ S) ⊆ activeCenters D F M'`, giving `A + 1 ≤ A`!
  obtain ⟨J₀, hJ0eq⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hR).2
  have hJ0_mem : J₀ ∈ contacts D M R ∩ inactiveCenters D F M := hJ0eq ▸ Finset.mem_singleton_self J₀
  have hJ0i : J₀ ∈ inactiveCenters D F M := (Finset.mem_inter.mp hJ0_mem).2
  have hJ0M : J₀ ∈ M := (Finset.mem_filter.mp hJ0i).1
  have hJ0nS : J₀ ∉ S := fun h => (Finset.mem_filter.mp hJ0i).2 (Finset.mem_filter.mp (Finset.mem_inter.mp h).2).2
  have hJ0M' : J₀ ∈ M' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hJ0M, hJ0nS⟩)
  -- 1. Every `rep I` (`I ∈ S`) is active in `M'`, witnessed by `I`.
  have hX_act : X ⊆ activeCenters D F M' := by
    intro P hP
    obtain ⟨I, hIS, rfl⟩ := Finset.mem_image.mp hP
    have hPM' : rep I ∈ M' := Finset.mem_union_right _ hP
    refine Finset.mem_filter.mpr ⟨hPM', ⟨I, ?_⟩⟩
    rw [mem_privComps_iff_contacts_eq_singleton hPM']
    refine ⟨Finset.mem_sdiff.mpr ⟨hAct.1.1 (hSM hIS), fun hIM' => ?_⟩, ?_⟩
    · rcases Finset.mem_union.mp hIM' with h1 | h2
      · exact (Finset.mem_sdiff.mp h1).2 hIS
      · exact Finset.disjoint_left.mp hdisjMX (hSM hIS) h2
    · rw [hex.2.2.1 I hIS]
      ext Q
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hQX, hnd⟩
        obtain ⟨I', hI'S, rfl⟩ := Finset.mem_image.mp hQX
        by_contra hne
        have hIne : I ≠ I' := fun h => hne (congrArg rep h.symm)
        exact hnd ((Finset.mem_filter.mp (hrep_mem I' hI'S)).2.2 I (hSM hIS) hIne).symm
      · rintro rfl
        exact ⟨hP, fun hd => (Finset.mem_filter.mp (hrep_mem I hIS)).2.1 hd.symm⟩
  -- 2. `J₀` becomes active in `M'`, witnessed by `R`.
  have hJ0_act : J₀ ∈ activeCenters D F M' := by
    have hRa : R ∈ afterAnchors D F M := (Finset.mem_filter.mp hR).1
    have hRFM := (Finset.mem_filter.mp hRa).1
    have hRdisjX : ∀ P ∈ X, Disjoint (triArcs D R) (triArcs D P) := fun P hP => by
      obtain ⟨I, hIS, rfl⟩ := Finset.mem_image.mp hP
      exact afterAnchors_disjoint_privComps hM1 hRa (Finset.mem_inter.mp hIS).1
        (Finset.mem_inter.mp hIS).2 (hrep_mem I hIS)
    refine Finset.mem_filter.mpr ⟨hJ0M', ⟨R, ?_⟩⟩
    rw [mem_privComps_iff_contacts_eq_singleton hJ0M']
    refine ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hRFM).1, fun hRM' => ?_⟩, ?_⟩
    · rcases Finset.mem_union.mp hRM' with h1 | h2
      · exact (Finset.mem_sdiff.mp hRFM).2 (Finset.mem_sdiff.mp h1).1
      · obtain ⟨e, he⟩ := triArcs_nonempty R; exact Finset.disjoint_left.mp (hRdisjX R h2) he he
    · rw [contacts_after_exchange]
      ext K
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro (⟨hKc, hKnS⟩ | ⟨hKX, hnd⟩)
        · have hKM := (mem_contacts.mp hKc).1
          by_cases hKa : K ∈ activeCenters D F M
          · exact (hKnS (Finset.mem_inter.mpr ⟨hKc, hKa⟩)).elim
          · have hKi : K ∈ inactiveCenters D F M :=
              Finset.mem_filter.mpr ⟨hKM, fun hne => hKa (Finset.mem_filter.mpr ⟨hKM, hne⟩)⟩
            exact Finset.mem_singleton.mp (hJ0eq ▸ Finset.mem_inter.mpr ⟨hKc, hKi⟩)
        · exact (hnd (hRdisjX K hKX)).elim
      · rintro rfl; exact Or.inl ⟨(Finset.mem_inter.mp hJ0_mem).1, hJ0nS⟩
  -- 3. Every `K ∈ activeCenters \ S` remains active in `M'`.
  have hRest_act : activeCenters D F M \ S ⊆ activeCenters D F M' := by
    intro K hK
    obtain ⟨hKa, hKnS⟩ := Finset.mem_sdiff.mp hK
    have hKM : K ∈ M := (Finset.mem_filter.mp hKa).1
    have hKM' : K ∈ M' := Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hKM, hKnS⟩)
    obtain ⟨Q, hQK, hQdisj⟩ := hno K hK
    have hQFM := (Finset.mem_filter.mp hQK).1
    refine Finset.mem_filter.mpr ⟨hKM', ⟨Q, ?_⟩⟩
    rw [mem_privComps_iff_contacts_eq_singleton hKM']
    refine ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hQFM).1, fun hQM' => ?_⟩, ?_⟩
    · rcases Finset.mem_union.mp hQM' with h1 | h2
      · exact (Finset.mem_sdiff.mp hQFM).2 (Finset.mem_sdiff.mp h1).1
      · obtain ⟨I, hIS, hIQ⟩ := Finset.mem_image.mp h2
        obtain ⟨e, he⟩ := triArcs_nonempty Q
        exact Finset.disjoint_left.mp (hQdisj I hIS) he (hIQ ▸ he)
    · rw [contacts_after_exchange, ((mem_privComps_iff_contacts_eq_singleton hKM).mp hQK).2]
      ext T
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_filter]
      constructor
      · rintro (⟨rfl, _⟩ | ⟨hTX, hnd⟩)
        · rfl
        · obtain ⟨I, hIS, rfl⟩ := Finset.mem_image.mp hTX
          exact (hnd (hQdisj I hIS)).elim
      · rintro rfl; exact Or.inl ⟨rfl, hKnS⟩
  have hsub : insert J₀ (X ∪ (activeCenters D F M \ S)) ⊆ activeCenters D F M' :=
    Finset.insert_subset hJ0_act (Finset.union_subset hX_act hRest_act)
  have hdisj_XR : Disjoint X (activeCenters D F M \ S) :=
    hdisjMX.symm.mono_right (Finset.sdiff_subset.trans (Finset.filter_subset _ _))
  have hJ0_not : J₀ ∉ X ∪ (activeCenters D F M \ S) := fun h => by
    rcases Finset.mem_union.mp h with h1 | h2
    · exact Finset.disjoint_left.mp hdisjMX hJ0M h1
    · exact (Finset.mem_filter.mp hJ0i).2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2
  have hle := (Finset.card_le_card hsub).trans (hAct.2.2 M' hex.1 hex.2.1)
  rw [Finset.card_insert_of_notMem hJ0_not, Finset.card_union_of_disjoint hdisj_XR, hX_card,
    Finset.card_sdiff_of_subset Finset.inter_subset_right] at hle
  have hSc : S.card ≤ (activeCenters D F M).card := Finset.card_le_card Finset.inter_subset_right
  dsimp only [S] at hle hSc
  omega

/-- **Simultaneous Disjoint Private Representatives Theorem (Astra #127 §1.2):**
In an activity-maximizing maximum packing `M`, if all active centers have simultaneous
pairwise arc-disjoint private competitors, then `f = 0` (`iaRows = ∅` and
`forcedInactiveArcs = ∅`) AND `t = 0` (`residualRows = ∅`). -/
theorem simultaneous_disjoint_privReps_imp_f_t_zero {D : Digraph V} {F M : Finset (DirTri D)}
    (hAct : IsActivityMaxPacking D F M) (rep : DirTri D → DirTri D)
    (hrep_mem : ∀ I ∈ activeCenters D F M, rep I ∈ privComps D F M I)
    (hrep_disj : ∀ I ∈ activeCenters D F M, ∀ J ∈ activeCenters D F M, I ≠ J →
      Disjoint (triArcs D (rep I)) (triArcs D (rep J))) :
    iaRows D F M = ∅ ∧ forcedInactiveArcs D F M = ∅ ∧ residualRows D F M = ∅ := by
  have hM1 : IsLocallyExchangeMax D F M 1 := isLocallyExchangeMax_of_max hAct.1 hAct.2.1 1
  have hia : iaRows D F M = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro R hR
    obtain ⟨K, hK, hblock⟩ := ia_partial_swap_must_block hAct hR rep
      (fun I hI => hrep_mem I (Finset.mem_inter.mp hI).2)
      (fun I hI J hJ hne => hrep_disj I (Finset.mem_inter.mp hI).2 J (Finset.mem_inter.mp hJ).2 hne)
    obtain ⟨hKa, hKnS⟩ := Finset.mem_sdiff.mp hK
    obtain ⟨I, hIS, hnd⟩ := hblock (rep K) (hrep_mem K hKa)
    have hKI : K ≠ I := fun h => hKnS (h ▸ hIS)
    exact hnd (hrep_disj K hKa I (Finset.mem_inter.mp hIS).2 hKI)
  have hforced : forcedInactiveArcs D F M = ∅ := by
    simp [forcedInactiveArcs, hia]
  have hres : residualRows D F M = ∅ := by
    rw [residualRows_eq_afterAnchors_zero_inactive hM1, Finset.eq_empty_iff_forall_notMem]
    intro R hR
    obtain ⟨hRa, hnoI⟩ := Finset.mem_filter.mp hR
    have hRFM := (Finset.mem_filter.mp hRa).1
    let S := contacts D M R
    have hS_sub_act : S ⊆ activeCenters D F M := fun I hI => by
      have hIM := (mem_contacts.mp hI).1
      by_contra hna
      have hIi : I ∈ inactiveCenters D F M :=
        Finset.mem_filter.mpr ⟨hIM, fun hne => hna (Finset.mem_filter.mpr ⟨hIM, hne⟩)⟩
      have hpos : 0 < (contacts D M R ∩ inactiveCenters D F M).card :=
        Finset.card_pos.mpr ⟨I, Finset.mem_inter.mpr ⟨hI, hIi⟩⟩
      omega
    have hSM : S ⊆ M := Finset.filter_subset _ _
    have hinj : Set.InjOn rep S := fun I hI J hJ heq => by
      by_contra hne
      obtain ⟨e, he⟩ := triArcs_nonempty (rep I)
      exact Finset.disjoint_left.mp (hrep_disj I (hS_sub_act hI) J (hS_sub_act hJ) hne) he (heq ▸ he)
    let X := insert R (S.image rep)
    have hRdisj_img : ∀ I ∈ S, Disjoint (triArcs D R) (triArcs D (rep I)) := fun I hI =>
      afterAnchors_disjoint_privComps hM1 hRa hI (hS_sub_act hI) (hrep_mem I (hS_sub_act hI))
    have hX_pack : IsTriPacking D (exchangePool D F M S) X := by
      refine ⟨Finset.insert_subset (Finset.mem_filter.mpr ⟨hRFM, Finset.Subset.rfl⟩) fun P hP => ?_,
        fun t₁ h1 t₂ h2 hne => ?_⟩
      · obtain ⟨I, hIS, rfl⟩ := Finset.mem_image.mp hP
        have hcon := (mem_privComps_iff_contacts_eq_singleton (hSM hIS)).mp (hrep_mem I (hS_sub_act hIS))
        exact Finset.mem_filter.mpr ⟨hcon.1, hcon.2 ▸ Finset.singleton_subset_iff.mpr hIS⟩
      · rcases Finset.mem_insert.mp h1 with rfl | h1i <;> rcases Finset.mem_insert.mp h2 with rfl | h2i
        · exact (hne rfl).elim
        · obtain ⟨I, hIS, rfl⟩ := Finset.mem_image.mp h2i; exact hRdisj_img I hIS
        · obtain ⟨I, hIS, rfl⟩ := Finset.mem_image.mp h1i; exact (hRdisj_img I hIS).symm
        · obtain ⟨I₁, h1S, rfl⟩ := Finset.mem_image.mp h1i
          obtain ⟨I₂, h2S, rfl⟩ := Finset.mem_image.mp h2i
          exact hrep_disj I₁ (hS_sub_act h1S) I₂ (hS_sub_act h2S) (fun h => hne (congrArg rep h))
    have hRnImg : R ∉ S.image rep := fun h => by
      obtain ⟨I, hIS, hIR⟩ := Finset.mem_image.mp h
      obtain ⟨e, he⟩ := triArcs_nonempty R
      exact Finset.disjoint_left.mp (hRdisj_img I hIS) he (hIR.symm ▸ he)
    have hXcard : X.card = S.card + 1 := by
      dsimp only [X]; rw [Finset.card_insert_of_notMem hRnImg, Finset.card_image_of_injOn hinj]
    have hle := (card_le_nuSel hX_pack).trans (nuSel_exchangePool_le hAct.1 hAct.2.1 hSM)
    omega
  exact ⟨hia, hforced, hres⟩

end ExchangeCalculus

/-! ## Section 2: Compressing the Inactive Purchase — Zero Width/Multiplicity Cap (Astra #127 §2) -/

section InactiveCompression

/-! ### Self-Contained Abstract Two-Class Block Cover & Finite-Forest Splitting Lemmas -/

section AbstractTwoColorAndForest

/-- **Abstract Two-Class Block Cover Lemma (`twoClassCover_bound`):**
Given a finite column universe `Sup`, forced subset `L ⊆ Sup`, a 2-coloring `col : Col → Bool`,
and a family of rows `rows` each meeting `Sup`, the two complementary covers (each containing `L`,
one full color class, and at most one repair column per monochromatic row avoiding `L`) have
cardinality sum at most `Sup.card + L.card + U_mono.card`. -/
theorem twoClassCover_bound {Col Row : Type*} [DecidableEq Col] [DecidableEq Row]
    (Sup L : Finset Col) (hLSup : L ⊆ Sup) (col : Col → Bool)
    (rows : Finset Row) (rowProj : Row → Finset Col)
    (hproj_sub : ∀ r ∈ rows, rowProj r ⊆ Sup)
    (hproj_ne : ∀ r ∈ rows, (rowProj r).Nonempty)
    (U_mono : Finset Row)
    (hU_mono : ∀ r, r ∈ U_mono ↔ r ∈ rows ∧ Disjoint (rowProj r) L ∧
      ((∀ e ∈ rowProj r, col e = true) ∨ (∀ e ∈ rowProj r, col e = false))) :
    ∃ C₀ C₁ : Finset Col,
      L ⊆ C₀ ∧ L ⊆ C₁ ∧
      (∀ e ∈ Sup, col e = false → e ∈ C₀) ∧
      (∀ e ∈ Sup, col e = true → e ∈ C₁) ∧
      (∀ r ∈ rows, ∃ e ∈ C₀, e ∈ rowProj r) ∧
      (∀ r ∈ rows, ∃ e ∈ C₁, e ∈ rowProj r) ∧
      C₀.card + C₁.card ≤ Sup.card + L.card + U_mono.card := by
  let U_true := rows.filter fun r => Disjoint (rowProj r) L ∧ ∀ e ∈ rowProj r, col e = true
  let U_false := rows.filter fun r => Disjoint (rowProj r) L ∧ ∀ e ∈ rowProj r, col e = false
  let R₀ : Finset Col := U_true.attach.image fun r => (hproj_ne r.1 (Finset.mem_filter.mp r.2).1).choose
  let R₁ : Finset Col := U_false.attach.image fun r => (hproj_ne r.1 (Finset.mem_filter.mp r.2).1).choose
  let B₀ : Finset Col := L ∪ (Sup \ L).filter fun e => col e = false
  let B₁ : Finset Col := L ∪ (Sup \ L).filter fun e => col e = true
  let C₀ : Finset Col := B₀ ∪ R₀
  let C₁ : Finset Col := B₁ ∪ R₁
  have hB0_card : B₀.card = L.card + ((Sup \ L).filter fun e => col e = false).card :=
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e heL heF =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp heF).1).2 heL)
  have hB1_card : B₁.card = L.card + ((Sup \ L).filter fun e => col e = true).card :=
    Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun e heL heF =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp heF).1).2 heL)
  have hSup_split : ((Sup \ L).filter fun e => col e = false).card +
      ((Sup \ L).filter fun e => col e = true).card = (Sup \ L).card := by
    have h := Finset.card_filter_add_card_filter_not (s := Sup \ L) (p := fun e => col e = false)
    simpa only [Bool.not_eq_false] using h
  have hU_disj : Disjoint U_true U_false := Finset.disjoint_left.mpr fun r h1 h2 => by
    obtain ⟨hr, _, ht⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, hf⟩ := Finset.mem_filter.mp h2
    obtain ⟨e, he⟩ := hproj_ne r hr
    have h1' := ht e he
    have h2' := hf e he
    rw [h1'] at h2'; exact Bool.noConfusion h2'
  have hU_union : U_true ∪ U_false = U_mono := by
    ext r
    simp only [U_true, U_false, Finset.mem_union, Finset.mem_filter, hU_mono]
    tauto
  refine ⟨C₀, C₁,
    Finset.subset_union_left.trans Finset.subset_union_left,
    Finset.subset_union_left.trans Finset.subset_union_left,
    fun e heS hcf => ?_, fun e heS hct => ?_, fun r hr => ?_, fun r hr => ?_, ?_⟩
  · by_cases heL : e ∈ L
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ heL)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heS, heL⟩, hcf⟩))
  · by_cases heL : e ∈ L
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ heL)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heS, heL⟩, hct⟩))
  · by_cases hL : ¬ Disjoint (rowProj r) L
    · obtain ⟨e, her, heL⟩ := Finset.not_disjoint_iff.mp hL
      exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ heL), her⟩
    · push Not at hL
      by_cases hall : ∀ e ∈ rowProj r, col e = true
      · have hrU : r ∈ U_true := Finset.mem_filter.mpr ⟨hr, hL, hall⟩
        exact ⟨(hproj_ne r hr).choose,
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨r, hrU⟩, Finset.mem_attach _ _, rfl⟩),
          (hproj_ne r hr).choose_spec⟩
      · push Not at hall
        obtain ⟨e, her, hne⟩ := hall
        have hcf : col e = false := by cases hc : col e <;> simp_all
        have heS : e ∈ Sup := hproj_sub r hr her
        have henotL : e ∉ L := Finset.disjoint_left.mp hL her
        exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heS, henotL⟩, hcf⟩)), her⟩
  · by_cases hL : ¬ Disjoint (rowProj r) L
    · obtain ⟨e, her, heL⟩ := Finset.not_disjoint_iff.mp hL
      exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ heL), her⟩
    · push Not at hL
      by_cases hall : ∀ e ∈ rowProj r, col e = false
      · have hrU : r ∈ U_false := Finset.mem_filter.mpr ⟨hr, hL, hall⟩
        exact ⟨(hproj_ne r hr).choose,
          Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨r, hrU⟩, Finset.mem_attach _ _, rfl⟩),
          (hproj_ne r hr).choose_spec⟩
      · push Not at hall
        obtain ⟨e, her, hne⟩ := hall
        have hct : col e = true := by cases hc : col e <;> simp_all
        have heS : e ∈ Sup := hproj_sub r hr her
        have henotL : e ∉ L := Finset.disjoint_left.mp hL her
        exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heS, henotL⟩, hct⟩)), her⟩
  · have hR0 : R₀.card ≤ U_true.card := Finset.card_image_le.trans (by simp)
    have hR1 : R₁.card ≤ U_false.card := Finset.card_image_le.trans (by simp)
    have hC0 : C₀.card ≤ B₀.card + R₀.card := Finset.card_union_le B₀ R₀
    have hC1 : C₁.card ≤ B₁.card + R₁.card := Finset.card_union_le B₁ R₁
    have hUcard : U_true.card + U_false.card = U_mono.card := by
      rw [← Finset.card_union_of_disjoint hU_disj, hU_union]
    have hsdiff : (Sup \ L).card + L.card = Sup.card := Finset.card_sdiff_add_card_eq_card hLSup
    omega

/-- In any finite acyclic simple graph `G`, every nonempty finite vertex subset `S` contains a
vertex with at most one neighbor inside `S`. -/
lemma exists_deg_le_one_of_isAcyclic {ι : Type*} [DecidableEq ι]
    {G : SimpleGraph ι} (hacyc : G.IsAcyclic) {S : Finset ι} (hSne : S.Nonempty) :
    ∃ v ∈ S, (S.filter fun w => G.Adj v w).card ≤ 1 := by
  by_contra hno
  push Not at hno
  -- Every vertex in `S` has at least 2 neighbors inside `S`; build an infinite non-backtracking walk.
  have hnext : ∀ prev curr : ι, prev ∈ S → curr ∈ S → G.Adj prev curr →
      ∃ nxt ∈ S, nxt ≠ prev ∧ G.Adj curr nxt := by
    intro prev curr _ hcurr _
    have hge2 := hno curr hcurr
    have her : ((S.filter fun w => G.Adj curr w).erase prev).Nonempty := by
      refine Finset.card_pos.mp ?_
      have hle := Finset.pred_card_le_card_erase (s := S.filter fun w => G.Adj curr w) (a := prev)
      omega
    obtain ⟨nxt, hnxt⟩ := her
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hnxt
    obtain ⟨hnxtS, hadj⟩ := Finset.mem_filter.mp hmem
    exact ⟨nxt, hnxtS, hne, hadj⟩
  obtain ⟨v₀, hv₀⟩ := hSne
  have hN0 : (S.filter fun w => G.Adj v₀ w).Nonempty := Finset.card_pos.mp (by have := hno v₀ hv₀; omega)
  obtain ⟨v₁, hv₁f⟩ := hN0
  obtain ⟨hv₁, hadj01⟩ := Finset.mem_filter.mp hv₁f
  let step : {p : ι × ι // p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2} →
      {p : ι × ι // p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2} := fun p =>
    let h := hnext p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2
    ⟨(p.1.2, h.choose), p.2.2.1, h.choose_spec.1, h.choose_spec.2.2⟩
  let walk : ℕ → {p : ι × ι // p.1 ∈ S ∧ p.2 ∈ S ∧ G.Adj p.1 p.2} :=
    Nat.rec ⟨(v₀, v₁), hv₀, hv₁, hadj01⟩ fun _ p => step p
  let seq : ℕ → ι := fun n => (walk n).1.1
  have hseq_S : ∀ n : ℕ, seq n ∈ S := fun n => (walk n).2.1
  have hseq_adj : ∀ n : ℕ, G.Adj (seq n) (seq (n + 1)) := fun n => (walk n).2.2.2
  have hseq_noback : ∀ n : ℕ, seq (n + 2) ≠ seq n := fun n =>
    (hnext (walk n).1.1 (walk n).1.2 (walk n).2.1 (walk n).2.2.1 (walk n).2.2.2).choose_spec.2.1
  have hrep : ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, seq a = seq (a + d) := by
    have hnotinj : ¬ Function.Injective (fun i : Fin (S.card + 1) => (⟨seq i.1, hseq_S i.1⟩ : {x // x ∈ S})) := by
      intro hinj
      have hle := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin, Fintype.card_coe] at hle; omega
    simp only [Function.Injective, not_forall] at hnotinj
    obtain ⟨i, j, heq, hne⟩ := hnotinj
    have heq' : seq i.1 = seq j.1 := congrArg Subtype.val heq
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨j.1 - i.1, by omega, i.1, by rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq'⟩
    · exact ⟨i.1 - j.1, by omega, j.1, by rw [Nat.add_sub_cancel' (le_of_lt hgt)]; exact heq'.symm⟩
  let k := Nat.find hrep
  have hk_spec : 0 < k ∧ ∃ a : ℕ, seq a = seq (a + k) := Nat.find_spec hrep
  have hk_min : ∀ d, d < k → ¬ (0 < d ∧ ∃ a : ℕ, seq a = seq (a + d)) := fun d hd => Nat.find_min hrep hd
  obtain ⟨a, ha_eq⟩ := hk_spec.2
  have hk3 : 3 ≤ k := by
    have hk1 : k ≠ 1 := fun h => by rw [h] at ha_eq; exact G.loopless.irrefl _ (ha_eq ▸ hseq_adj a)
    have hk2 : k ≠ 2 := fun h => by rw [h] at ha_eq; exact hseq_noback a ha_eq.symm
    omega
  -- Build a `G.Walk (seq a) (seq (a + m))` for `m ≤ k` and verify `IsCycle` at `m = k`.
  have hmkWalk : ∀ m : ℕ, ∃ w : G.Walk (seq a) (seq (a + m)),
      w.length = m ∧
      w.support = (List.range (m + 1)).map (fun i => seq (a + i)) ∧
      (∀ e' ∈ w.edges, ∃ j < m, e' = s(seq (a + j), seq (a + j + 1))) ∧
      (m ≤ k → w.edges.Nodup) := by
    intro m
    induction m with
    | zero =>
      exact ⟨SimpleGraph.Walk.nil, rfl, rfl, fun _ h => by simp at h, fun _ => List.nodup_nil⟩
    | succ m ih =>
      obtain ⟨w, hlen, hsupp, hedges, hnodup⟩ := ih
      refine ⟨w.concat (hseq_adj (a + m)), ?_, ?_, ?_, ?_⟩
      · simp [hlen]
      · simp [SimpleGraph.Walk.support_concat, hsupp, List.range_succ]
      · intro e' he'
        simp only [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at he'
        rcases he' with hprev | rfl
        · obtain ⟨j, hjm, rfl⟩ := hedges e' hprev; exact ⟨j, by omega, rfl⟩
        · exact ⟨m, by omega, rfl⟩
      · intro hmk
        rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.nodup_append]
        refine ⟨hnodup (by omega), List.nodup_singleton _, fun e₁ h1 e₂ h2 heq => ?_⟩
        rw [List.mem_singleton.mp h2] at heq
        obtain ⟨j, hjm, hpair⟩ := hedges e₁ h1
        have hpair' : s(seq (a + m), seq (a + m + 1)) = s(seq (a + j), seq (a + j + 1)) :=
          heq.symm.trans hpair
        rw [Sym2.eq_iff] at hpair'
        rcases hpair' with ⟨h1', _⟩ | ⟨h1', h2'⟩
        · exact hk_min (m - j) (by omega) ⟨by omega, a + j, by
            have : a + j + (m - j) = a + m := by omega
            rw [this]; exact h1'.symm⟩
        · by_cases hlt_k : m + 1 < k
          · exact hk_min (m + 1 - j) (by omega) ⟨by omega, a + j, by
              have : a + j + (m + 1 - j) = a + m + 1 := by omega
              rw [this]; exact h2'.symm⟩
          · by_cases hj0 : j = 0
            · subst hj0
              exact hk_min (k - 2) (by omega) ⟨by omega, a + 1, by
                have hidx : a + 1 + (k - 2) = a + m := by omega
                rw [hidx]; exact h1'.symm⟩
            · exact hk_min j (by omega) ⟨by omega, a, by
                have ha' : a + k = a + m + 1 := by omega
                rw [ha_eq, ha']; exact h2'⟩
  obtain ⟨wk, hwk_len, hwk_supp, _, hwk_nodup⟩ := hmkWalk k
  let c : G.Walk (seq a) (seq a) := wk.copy rfl ha_eq.symm
  have hc_len : c.length = k := by simp [c, hwk_len]
  have hc_supp_tail : c.support.tail = ((List.range k).map (fun i => seq (a + (i + 1)))) := by
    have hsupp : c.support = (List.range (k + 1)).map (fun i => seq (a + i)) := by
      simpa [c] using hwk_supp
    rw [hsupp, List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
    rfl
  have hc_nodup : c.support.tail.Nodup := by
    rw [hc_supp_tail, List.nodup_map_iff_inj_on List.nodup_range]
    intro i hi j hj heq
    rw [List.mem_range] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hk_min (j - i) (by omega) ⟨by omega, a + (i + 1), by
        have : a + (i + 1) + (j - i) = a + (j + 1) := by omega
        rw [this]; exact heq⟩
    · exact hk_min (i - j) (by omega) ⟨by omega, a + (j + 1), by
        have : a + (j + 1) + (i - j) = a + (i + 1) := by omega
        rw [this]; exact heq.symm⟩
  have hc_ne_nil : c ≠ SimpleGraph.Walk.nil := fun h => by
    have := congrArg SimpleGraph.Walk.length h
    simp [hc_len] at this; omega
  have hc_cyc : c.IsCycle := by
    rw [SimpleGraph.Walk.isCycle_def]
    refine ⟨?_, hc_ne_nil, hc_nodup⟩
    rw [SimpleGraph.Walk.isTrail_def]
    simpa [c] using hwk_nodup le_rfl
  exact hacyc c hc_cyc

/-- **Abstract Finite-Forest 3-Block Partial-Matching 2-Coloring Lemma
(`forest_threeBlock_partialMatching_twoColor`, Astra #127 §2.1):**
Let `block : ι → Finset Col` assign pairwise disjoint 3-element blocks to a finite set `S : Finset ι`,
let `G : SimpleGraph ι` be an acyclic simple graph, and for every adjacent pair `G.Adj u v`,
let `constr u v : Finset (Col × Col)` be a symmetric partial matching of cardinality `≤ 2`
between `block u` and `block v`. Then there exists a 2-coloring `col : Col → Bool` such that:
1. every block `block v` (`v ∈ S`) receives BOTH colors `true` and `false`;
2. every constrained pair `(e₁, e₂) ∈ constr u v` (`u, v ∈ S`, `G.Adj u v`) gets OPPOSITE colors. -/
theorem forest_threeBlock_partialMatching_twoColor {ι Col : Type*} [DecidableEq ι] [DecidableEq Col]
    (S : Finset ι) (block : ι → Finset Col)
    (hcard3 : ∀ v ∈ S, (block v).card = 3)
    (hdisj : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → Disjoint (block u) (block v))
    (G : SimpleGraph ι) (hacyc : G.IsAcyclic)
    (constr : ι → ι → Finset (Col × Col))
    (hconstr_mem : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ∀ p ∈ constr u v, p.1 ∈ block u ∧ p.2 ∈ block v)
    (hconstr_symm : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ∀ p, p ∈ constr u v ↔ (p.2, p.1) ∈ constr v u)
    (hconstr_card : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v → (constr u v).card ≤ 2)
    (hconstr_inj2 : ∀ u ∈ S, ∀ v ∈ S, G.Adj u v →
      ∀ p₁ ∈ constr u v, ∀ p₂ ∈ constr u v, p₁.2 = p₂.2 → p₁.1 = p₂.1) :
    ∃ col : Col → Bool,
      (∀ v ∈ S, (∃ e ∈ block v, col e = true) ∧ (∃ e ∈ block v, col e = false)) ∧
      (∀ u ∈ S, ∀ v ∈ S, G.Adj u v → ∀ p ∈ constr u v, col p.1 ≠ col p.2) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    by_cases hSne : S = ∅
    · subst hSne
      exact ⟨fun _ => false, fun _ h => (Finset.notMem_empty _ h).elim,
        fun _ h => (Finset.notMem_empty _ h).elim⟩
    · obtain ⟨v, hvS, hdeg1⟩ := exists_deg_le_one_of_isAcyclic hacyc (Finset.nonempty_iff_ne_empty.mpr hSne)
      let S' := S.erase v
      have hS'_sub : S' ⊆ S := Finset.erase_subset v S
      have hS'_card : S'.card < n := by rw [← hn]; exact Finset.card_erase_lt_of_mem hvS
      obtain ⟨col', hcol'_blk, hcol'_edge⟩ := ih S'.card hS'_card S'
        (fun u hu => hcard3 u (hS'_sub hu))
        (fun u hu w hw hne => hdisj u (hS'_sub hu) w (hS'_sub hw) hne)
        (fun u hu w hw hadj p hp => hconstr_mem u (hS'_sub hu) w (hS'_sub hw) hadj p hp)
        (fun u hu w hw hadj p => hconstr_symm u (hS'_sub hu) w (hS'_sub hw) hadj p)
        (fun u hu w hw hadj => hconstr_card u (hS'_sub hu) w (hS'_sub hw) hadj)
        (fun u hu w hw hadj p₁ h1 p₂ h2 => hconstr_inj2 u (hS'_sub hu) w (hS'_sub hw) hadj p₁ h1 p₂ h2)
        rfl
      -- Check whether `v` has a neighbor `p ∈ S'`.
      have hnb_sub : S.filter (fun w => G.Adj v w) = S'.filter (fun w => G.Adj v w) := by
        ext w; simp only [S', Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨hwS, hadj⟩ => ⟨⟨(G.ne_of_adj hadj).symm, hwS⟩, hadj⟩,
          fun ⟨⟨_, hwS⟩, hadj⟩ => ⟨hwS, hadj⟩⟩
      by_cases hhasNb : (S'.filter fun w => G.Adj v w).Nonempty
      · have hcard1 : (S'.filter fun w => G.Adj v w).card = 1 := by
          have hpos := Finset.card_pos.mpr hhasNb; rw [← hnb_sub] at hpos ⊢; omega
        obtain ⟨p, hpeq⟩ := Finset.card_eq_one.mp hcard1
        have hp_mem : p ∈ S'.filter fun w => G.Adj v w := hpeq ▸ Finset.mem_singleton_self p
        have hpS' : p ∈ S' := (Finset.mem_filter.mp hp_mem).1
        have hpS : p ∈ S := hS'_sub hpS'
        have hvp : G.Adj v p := (Finset.mem_filter.mp hp_mem).2
        have hpv : G.Adj p v := hvp.symm
        let P_v : Finset Col := (constr p v).image Prod.snd
        have hPv_sub : P_v ⊆ block v := fun e he => by
          obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
          exact (hconstr_mem p hpS v hvS hpv q hq).2
        have hPv_le2 : P_v.card ≤ 2 := Finset.card_image_le.trans (hconstr_card p hpS v hvS hpv)
        have hfree_ne : (block v \ P_v).Nonempty := Finset.card_pos.mp (by
          rw [Finset.card_sdiff_of_subset hPv_sub, hcard3 v hvS]; omega)
        let e_free : Col := hfree_ne.choose
        have he_free_mem : e_free ∈ block v \ P_v := hfree_ne.choose_spec
        -- Prescribed color on `P_v`: for each `e ∈ P_v`, take `!col' q.1` for its unique paired `q ∈ constr p v`.
        let presc : Col → Bool := fun e =>
          if h : ∃ q ∈ constr p v, q.2 = e then !(col' h.choose.1) else false
        have hpresc_spec : ∀ q ∈ constr p v, presc q.2 = !(col' q.1) := by
          intro q hq
          have hex : ∃ q' ∈ constr p v, q'.2 = q.2 := ⟨q, hq, rfl⟩
          simp only [presc, hex, ↓reduceDIte]
          have heq1 := hconstr_inj2 p hpS v hvS hpv hex.choose hex.choose_spec.1 q hq hex.choose_spec.2
          rw [heq1]
        -- Choose color of `e_free` to guarantee `block v` has BOTH colors.
        let freeCol : Bool :=
          if hPne : P_v.Nonempty then !(presc hPne.choose) else true
        let col : Col → Bool := fun e =>
          if e ∈ block v then
            if e ∈ P_v then presc e
            else if e = e_free then freeCol
            else !freeCol
          else col' e
        have hcol_outside : ∀ u ∈ S', ∀ e ∈ block u, col e = col' e := by
          intro u hu e he
          have hne_uv : u ≠ v := (Finset.mem_erase.mp hu).1
          have henot : e ∉ block v := Finset.disjoint_left.mp (hdisj u (hS'_sub hu) v hvS hne_uv) he
          simp [col, henot]
        refine ⟨col, fun u hu => ?_, fun u hu w hw hadj q hq => ?_⟩
        · by_cases huv : u = v
          · subst huv
            by_cases hPne : P_v.Nonempty
            · let e₁ := hPne.choose
              have he₁P : e₁ ∈ P_v := hPne.choose_spec
              have he₁v : e₁ ∈ block u := hPv_sub he₁P
              have hfree_v : e_free ∈ block u := (Finset.mem_sdiff.mp he_free_mem).1
              have hfree_nP : e_free ∉ P_v := (Finset.mem_sdiff.mp he_free_mem).2
              have hc1 : col e₁ = presc e₁ := by simp [col, he₁v, he₁P]
              have hc2 : col e_free = !(presc e₁) := by simp [col, hfree_v, hfree_nP, freeCol, hPne, e₁]
              cases hval : presc e₁
              · exact ⟨⟨e_free, hfree_v, by simp [hc2, hval]⟩, ⟨e₁, he₁v, by simp [hc1, hval]⟩⟩
              · exact ⟨⟨e₁, he₁v, by simp [hc1, hval]⟩, ⟨e_free, hfree_v, by simp [hc2, hval]⟩⟩
            · -- `P_v = ∅`, `block u` has 3 elements; `e_free` gets `true`, any other gets `false`.
              have hfree_v : e_free ∈ block u := (Finset.mem_sdiff.mp he_free_mem).1
              have hfree_nP : e_free ∉ P_v := (Finset.mem_sdiff.mp he_free_mem).2
              have hoth_ne : ((block u).erase e_free).Nonempty := Finset.card_pos.mp (by
                rw [Finset.card_erase_of_mem hfree_v, hcard3 u hu]; omega)
              obtain ⟨e₂, he₂⟩ := hoth_ne
              obtain ⟨he2_ne, he2_v⟩ := Finset.mem_erase.mp he₂
              have he2_nP : e₂ ∉ P_v := fun h => hPne ⟨e₂, h⟩
              refine ⟨⟨e_free, hfree_v, by simp [col, hfree_v, hfree_nP, freeCol, hPne]⟩,
                ⟨e₂, he2_v, by simp [col, he2_v, he2_nP, he2_ne, freeCol, hPne]⟩⟩
          · have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨huv, hu⟩
            obtain ⟨⟨e₁, h1, ht⟩, ⟨e₂, h2, hf⟩⟩ := hcol'_blk u huS'
            exact ⟨⟨e₁, h1, (hcol_outside u huS' e₁ h1).trans ht⟩,
              ⟨e₂, h2, (hcol_outside u huS' e₂ h2).trans hf⟩⟩
        · have hqm := hconstr_mem u hu w hw hadj q hq
          by_cases huv : u = v
          · subst huv
            have hwv : w ≠ u := (G.ne_of_adj hadj).symm
            have hw_in : w ∈ S'.filter fun z => G.Adj u z :=
              Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hwv, hw⟩, hadj⟩
            have hwp : w = p := Finset.mem_singleton.mp (hpeq ▸ hw_in)
            subst hwp
            have hqsym : (q.2, q.1) ∈ constr w u := (hconstr_symm u hu w hw hadj q).mp hq
            have hq1P : q.1 ∈ P_v := Finset.mem_image.mpr ⟨(q.2, q.1), hqsym, rfl⟩
            have hc1 : col q.1 = !(col' q.2) := by
              have := hpresc_spec (q.2, q.1) hqsym
              simpa [col, hqm.1, hq1P] using this
            have hc2 : col q.2 = col' q.2 := hcol_outside w hpS' q.2 hqm.2
            rw [hc1, hc2]; cases col' q.2 <;> decide
          · by_cases hwv : w = v
            · subst hwv
              have hu_in : u ∈ S'.filter fun z => G.Adj w z :=
                Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨huv, hu⟩, hadj.symm⟩
              have hup : u = p := Finset.mem_singleton.mp (hpeq ▸ hu_in)
              subst hup
              have hq2P : q.2 ∈ P_v := Finset.mem_image.mpr ⟨q, hq, rfl⟩
              have hc1 : col q.1 = col' q.1 := hcol_outside u hpS' q.1 hqm.1
              have hc2 : col q.2 = !(col' q.1) := by
                have := hpresc_spec q hq
                simpa [col, hqm.2, hq2P] using this
              rw [hc1, hc2]; cases col' q.1 <;> decide
            · have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨huv, hu⟩
              have hwS' : w ∈ S' := Finset.mem_erase.mpr ⟨hwv, hw⟩
              rw [hcol_outside u huS' q.1 hqm.1, hcol_outside w hwS' q.2 hqm.2]
              exact hcol'_edge u huS' w hwS' hadj q hq
      · -- `v` has NO neighbors in `S'`: color `block v` arbitrarily with both colors.
        have hbv_ne : (block v).Nonempty := Finset.card_pos.mp (by rw [hcard3 v hvS]; omega)
        let e₀ : Col := hbv_ne.choose
        have he₀ : e₀ ∈ block v := hbv_ne.choose_spec
        let col : Col → Bool := fun e => if e ∈ block v then decide (e = e₀) else col' e
        have hcol_outside : ∀ u ∈ S', ∀ e ∈ block u, col e = col' e := fun u hu e he => by
          have henot : e ∉ block v :=
            Finset.disjoint_left.mp (hdisj u (hS'_sub hu) v hvS (Finset.mem_erase.mp hu).1) he
          simp [col, henot]
        refine ⟨col, fun u hu => ?_, fun u hu w hw hadj q hq => ?_⟩
        · by_cases huv : u = v
          · subst huv
            have hoth : ((block u).erase e₀).Nonempty := Finset.card_pos.mp (by
              rw [Finset.card_erase_of_mem he₀, hcard3 u hu]; omega)
            obtain ⟨e₁, he1⟩ := hoth
            obtain ⟨hne1, he1v⟩ := Finset.mem_erase.mp he1
            exact ⟨⟨e₀, he₀, by simp [col, he₀]⟩, ⟨e₁, he1v, by simp [col, he1v, hne1]⟩⟩
          · have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨huv, hu⟩
            obtain ⟨⟨e₁, h1, ht⟩, ⟨e₂, h2, hf⟩⟩ := hcol'_blk u huS'
            exact ⟨⟨e₁, h1, (hcol_outside u huS' e₁ h1).trans ht⟩,
              ⟨e₂, h2, (hcol_outside u huS' e₂ h2).trans hf⟩⟩
        · have huv : u ≠ v := fun h => by
            subst h
            exact hhasNb ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨(G.ne_of_adj hadj).symm, hw⟩, hadj⟩⟩
          have hwv : w ≠ v := fun h => by
            subst h
            exact hhasNb ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨G.ne_of_adj hadj, hu⟩, hadj.symm⟩⟩
          have huS' : u ∈ S' := Finset.mem_erase.mpr ⟨huv, hu⟩
          have hwS' : w ∈ S' := Finset.mem_erase.mpr ⟨hwv, hw⟩
          have hqm := hconstr_mem u hu w hw hadj q hq
          rw [hcol_outside u huS' q.1 hqm.1, hcol_outside w hwS' q.2 hqm.2]
          exact hcol'_edge u huS' w hwS' hadj q hq

end AbstractTwoColorAndForest

/-! ### Target Instantiations: Eq. (3), Splitting, Forest, Order Eq. (4), Fair-Bit Cut, Cap-3 Eq. (5) & Recursion -/

section TargetInactiveCompression

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A 2-coloring of arcs is proper on the inactive centers if every inactive center receives
both `true` and `false`. -/
def IsProperBlockTwoColoring (D : Digraph V) (F M : Finset (DirTri D)) (col : Arc D → Bool) : Prop :=
  ∀ J ∈ inactiveCenters D F M,
    (∃ e ∈ triArcs D J, col e = true) ∧ (∃ e ∈ triArcs D J, col e = false)

/-- Monochromatic II rows avoiding `forcedInactiveArcs D F M` under 2-coloring `col`. -/
noncomputable def monochromaticII (D : Digraph V) (F M : Finset (DirTri D))
    (col : Arc D → Bool) : Finset (DirTri D) :=
  (iiRows D F M).filter fun R =>
    Disjoint (triArcs D R ∩ inactiveSup D F M) (forcedInactiveArcs D F M) ∧
    ((∀ e ∈ triArcs D R ∩ inactiveSup D F M, col e = true) ∨
     (∀ e ∈ triArcs D R ∩ inactiveSup D F M, col e = false))

/-- **Two-Color Inactive Cover Bound (Eq. (3), Astra #127 §2.1):**
For ANY selected family `F` and ANY locally 1-exchange-maximal (in particular locally
3-exchange-maximal or maximum) packing `M`, and ANY proper block 2-coloring `col`:
`2 * τ(F) ≤ 2 * A + 2 * t + 3 * D_inact + f + u`. -/
theorem twoColor_inactive_cover_bound {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsLocallyExchangeMax D F M 1) (col : Arc D → Bool)
    (hcol : IsProperBlockTwoColoring D F M col) :
    2 * tauSel D F ≤
      2 * (activeCenters D F M).card + 2 * (residualRows D F M).card +
      3 * (inactiveCenters D F M).card + (forcedInactiveArcs D F M).card +
      (monochromaticII D F M col).card := by
  have hproj_ne : ∀ R ∈ iiRows D F M, (triArcs D R ∩ inactiveSup D F M).Nonempty := by
    intro R hR
    have hRnM : R ∉ M := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1).2
    have hc := card_inter_inactiveSup_eq_card_inactive_contacts hM.1 hRnM
    have hge2 := (Finset.mem_filter.mp hR).2
    exact Finset.card_pos.mp (by omega)
  obtain ⟨C₀, C₁, hL0, hL1, hF0, hT1, hR0, hR1, hsum⟩ :=
    twoClassCover_bound (inactiveSup D F M) (forcedInactiveArcs D F M)
      (forcedInactiveArcs_subset_inactiveSup D F M) col (iiRows D F M)
      (fun R => triArcs D R ∩ inactiveSup D F M)
      (fun _ _ => Finset.inter_subset_right) hproj_ne
      (monochromaticII D F M col)
      (fun r => by simp only [monochromaticII, Finset.mem_filter])
  let pickArc : DirTri D → Arc D := fun R => ⟨(R.1.1, R.1.2.1), R.2.1⟩
  let Prefix : Finset (Arc D) := anchorsOnly D F M ∪ (residualRows D F M).image pickArc
  have hPrefix_card : Prefix.card ≤ (activeCenters D F M).card + (residualRows D F M).card :=
    (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)
  have hcov : ∀ C : Finset (Arc D),
      forcedInactiveArcs D F M ⊆ C →
      (∀ J ∈ inactiveCenters D F M, ∃ e ∈ C, e ∈ triArcs D J) →
      (∀ R ∈ iiRows D F M, ∃ e ∈ C, e ∈ triArcs D R ∩ inactiveSup D F M) →
      IsTriCover D F (Prefix ∪ C) := by
    intro C hLC hJC hRC R hRF
    by_cases hRM : R ∈ M
    · by_cases hact : (privComps D F M R).Nonempty
      · have hRa : R ∈ activeCenters D F M := Finset.mem_filter.mpr ⟨hRM, hact⟩
        exact ⟨anchorArc D F M R, Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hRa)), (anchorArc_spec hM hRa).1⟩
      · have hRi : R ∈ inactiveCenters D F M := Finset.mem_filter.mpr ⟨hRM, hact⟩
        obtain ⟨e, heC, heR⟩ := hJC R hRi
        exact ⟨e, Finset.mem_union_right _ heC, mem_triArcs.mp heR⟩
    · by_cases hhitA : ¬ Disjoint (triArcs D R) (anchorsOnly D F M)
      · obtain ⟨e, heR, heA⟩ := Finset.not_disjoint_iff.mp hhitA
        exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ heA), mem_triArcs.mp heR⟩
      · push Not at hhitA
        have hRa : R ∈ afterAnchors D F M := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hRF, hRM⟩, hhitA⟩
        set k := (contacts D M R ∩ inactiveCenters D F M).card
        by_cases hk0 : k = 0
        · have hRres : R ∈ residualRows D F M := by
            rw [residualRows_eq_afterAnchors_zero_inactive hM]
            exact Finset.mem_filter.mpr ⟨hRa, hk0⟩
          exact ⟨pickArc R, Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hRres)), Or.inl rfl⟩
        · by_cases hk1 : k = 1
          · obtain ⟨e, heL, heR⟩ := iaRows_hit_by_forced (Finset.mem_filter.mpr ⟨hRa, hk1⟩)
            exact ⟨e, Finset.mem_union_right _ (hLC heL), heR⟩
          · have hRii : R ∈ iiRows D F M := Finset.mem_filter.mpr ⟨hRa, by omega⟩
            obtain ⟨e, heC, heI⟩ := hRC R hRii
            exact ⟨e, Finset.mem_union_right _ heC, mem_triArcs.mp (Finset.mem_inter.mp heI).1⟩
  have hcov0 : IsTriCover D F (Prefix ∪ C₀) := hcov C₀ hL0 (fun J hJ => by
    obtain ⟨e, heJ, hcf⟩ := (hcol J hJ).2
    exact ⟨e, hF0 e (Finset.mem_biUnion.mpr ⟨J, hJ, heJ⟩) hcf, heJ⟩) hR0
  have hcov1 : IsTriCover D F (Prefix ∪ C₁) := hcov C₁ hL1 (fun J hJ => by
    obtain ⟨e, heJ, hct⟩ := (hcol J hJ).1
    exact ⟨e, hT1 e (Finset.mem_biUnion.mpr ⟨J, hJ, heJ⟩) hct, heJ⟩) hR1
  have htau0 : tauSel D F ≤ Prefix.card + C₀.card :=
    (tauSel_le_card hcov0).trans (Finset.card_union_le _ _)
  have htau1 : tauSel D F ≤ Prefix.card + C₁.card :=
    (tauSel_le_card hcov1).trans (Finset.card_union_le _ _)
  have hSup_card : (inactiveSup D F M).card = 3 * (inactiveCenters D F M).card := inactiveSup_card hM.1
  omega

/-- Auxiliary: `2 * t ≤ s ≤ A` under `D.IsOriented` and `IsLocallyExchangeMax D F M 3`. -/
lemma two_mul_residualRows_le_activeCenters {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} (hM : IsLocallyExchangeMax D F M 3) :
    2 * (residualRows D F M).card ≤ (singleCompCenters D F M).card ∧
    (singleCompCenters D F M).card ≤ (activeCenters D F M).card := by
  obtain ⟨pairOf, hpair_mem, hpair_disj⟩ := residual_pair_matching hOr hM
  let pairSet : DirTri D → Finset (DirTri D) := fun R => {(pairOf R).1, (pairOf R).2}
  have hcard_union : ((residualRows D F M).biUnion pairSet).card =
      ∑ R ∈ residualRows D F M, (pairSet R).card :=
    Finset.card_biUnion fun R₁ h1 R₂ h2 hne => hpair_disj R₁ h1 R₂ h2 hne
  have hsum2 : ∑ R ∈ residualRows D F M, (pairSet R).card = 2 * (residualRows D F M).card := by
    rw [Finset.sum_congr rfl fun R hR => Finset.card_pair (hpair_mem R hR).2.2.1,
      Finset.sum_const, smul_eq_mul, mul_comm]
  have hsub : (residualRows D F M).biUnion pairSet ⊆ singleCompCenters D F M := by
    intro I hI
    obtain ⟨R, hR, hIR⟩ := Finset.mem_biUnion.mp hI
    rcases Finset.mem_insert.mp hIR with rfl | h2
    · exact (hpair_mem R hR).1
    · rw [Finset.mem_singleton.mp h2]; exact (hpair_mem R hR).2.1
  refine ⟨?_, Finset.card_le_card (singleCompCenters_subset_activeCenters D F M)⟩
  calc 2 * (residualRows D F M).card
      = ((residualRows D F M).biUnion pairSet).card := by rw [hcard_union, hsum2]
    _ ≤ (singleCompCenters D F M).card := Finset.card_le_card hsub

/-- **Split-Inactive `3 / 2` and `7 / 4` Compression Theorem (Astra #127 §2.1, Arbitrary Multiplicity):**
For ANY finite oriented graph `D`, selected family `F`, locally 3-exchange-maximal packing `M`,
and proper block 2-coloring `col`:
1. If `f + u + 2 * t ≤ A` (in particular whenever `f = 0` and `u = 0`), then `2 * tauSel D F ≤ 3 * nuSel D F`.
2. If `2 * (f + u) ≤ D_inact`, then `4 * tauSel D F ≤ 7 * nuSel D F`. -/
theorem split_inactive_tuza_three_halves {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} (hM : IsLocallyExchangeMax D F M 3)
    (col : Arc D → Bool) (hcol : IsProperBlockTwoColoring D F M col) :
    ((forcedInactiveArcs D F M).card + (monochromaticII D F M col).card +
        2 * (residualRows D F M).card ≤ (activeCenters D F M).card →
      2 * tauSel D F ≤ 3 * nuSel D F) ∧
    ((forcedInactiveArcs D F M).card = 0 → (monochromaticII D F M col).card = 0 →
      2 * tauSel D F ≤ 3 * nuSel D F) ∧
    (2 * ((forcedInactiveArcs D F M).card + (monochromaticII D F M col).card) ≤
        (inactiveCenters D F M).card →
      4 * tauSel D F ≤ 7 * nuSel D F) := by
  have hM1 : IsLocallyExchangeMax D F M 1 := isLocallyExchangeMax_mono hM (by omega)
  have hbound := twoColor_inactive_cover_bound hM1 col hcol
  have ⟨h2t, hsA⟩ := two_mul_residualRows_le_activeCenters hOr hM
  have hAD := activeCenters_add_inactiveCenters D F M
  have hMle : M.card ≤ nuSel D F := card_le_nuSel hM.1
  refine ⟨fun h1 => by omega, fun hf hu => by omega, fun h2 => by omega⟩

/-- Center-pair simple graph on `DirTri D` induced by a choice of two inactive contacts per II row. -/
def chosenPairGraph (D : Digraph V) (F M : Finset (DirTri D))
    (choosePair : DirTri D → DirTri D × DirTri D) : SimpleGraph (DirTri D) where
  Adj I J := I ≠ J ∧ ∃ R ∈ iiRows D F M, choosePair R = (I, J) ∨ choosePair R = (J, I)
  symm := ⟨fun _ _ ⟨hne, R, hR, h⟩ => ⟨hne.symm, R, hR, h.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- **Forest-Splitting Sufficient Condition (`forest_ii_constraints_split`, Astra #127 §2.1):**
If one can choose two distinct inactive contacts `choosePair R` per II row `R ∈ iiRows D F M`
whose simple center-pair graph `chosenPairGraph D F M choosePair` is acyclic (a forest), then
there exists a proper block 2-coloring `col` achieving `u = 0` (`monochromaticII D F M col = ∅`),
and consequently `2 * tauSel D F ≤ 2 * A + 2 * t + 3 * D_inact + f`. -/
theorem forest_ii_constraints_split {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} (hM : IsLocallyExchangeMax D F M 1)
    (choosePair : DirTri D → DirTri D × DirTri D)
    (hchoose_mem : ∀ R ∈ iiRows D F M,
      (choosePair R).1 ∈ contacts D M R ∩ inactiveCenters D F M ∧
      (choosePair R).2 ∈ contacts D M R ∩ inactiveCenters D F M ∧
      (choosePair R).1 ≠ (choosePair R).2)
    (hforest : (chosenPairGraph D F M choosePair).IsAcyclic) :
    ∃ col : Arc D → Bool,
      IsProperBlockTwoColoring D F M col ∧
      monochromaticII D F M col = ∅ ∧
      2 * tauSel D F ≤
        2 * (activeCenters D F M).card + 2 * (residualRows D F M).card +
        3 * (inactiveCenters D F M).card + (forcedInactiveArcs D F M).card := by
  let G : SimpleGraph (DirTri D) := chosenPairGraph D F M choosePair
  let constr : DirTri D → DirTri D → Finset (Arc D × Arc D) := fun I J =>
    ((triArcs D I) ×ˢ (triArcs D J)).filter fun p =>
      ∃ R ∈ iiRows D F M, triHasArc D R p.1 ∧ triHasArc D R p.2
  have hdisj_blk : ∀ I ∈ inactiveCenters D F M, ∀ J ∈ inactiveCenters D F M, I ≠ J →
      Disjoint (triArcs D I) (triArcs D J) := fun I hI J hJ hne =>
    hM.1.2 I (Finset.mem_filter.mp hI).1 J (Finset.mem_filter.mp hJ).1 hne
  have hconstr_card : ∀ I ∈ inactiveCenters D F M, ∀ J ∈ inactiveCenters D F M, G.Adj I J →
      (constr I J).card ≤ 2 := by
    intro I hI J hJ hadj
    have hdisjIJ := hdisj_blk I hI J hJ hadj.1
    have hbr := two_disjoint_tris_bridges_le_two_and_matching hOr hdisjIJ
    have hpick : ∀ p ∈ constr I J, ∃ R : DirTri D,
        ¬ Disjoint (triArcs D R) (triArcs D I) ∧ ¬ Disjoint (triArcs D R) (triArcs D J) ∧
        triHasArc D R p.1 ∧ triHasArc D R p.2 := by
      intro p hp
      obtain ⟨hpIJ, R, _, hR1, hR2⟩ := Finset.mem_filter.mp hp
      obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpIJ
      exact ⟨R, Finset.not_disjoint_iff.mpr ⟨p.1, mem_triArcs.mpr hR1, h1⟩,
        Finset.not_disjoint_iff.mpr ⟨p.2, mem_triArcs.mpr hR2, h2⟩, hR1, hR2⟩
    let fpick : {p // p ∈ constr I J} → DirTri D := fun p => (hpick p.1 p.2).choose
    have hfpick_inj : Function.Injective fpick := by
      intro p₁ p₂ heq
      apply Subtype.ext
      set R := fpick p₁
      have h1s : ¬ Disjoint (triArcs D R) (triArcs D I) ∧ ¬ Disjoint (triArcs D R) (triArcs D J) ∧
          triHasArc D R p₁.1.1 ∧ triHasArc D R p₁.1.2 := (hpick p₁.1 p₁.2).choose_spec
      have h2s : ¬ Disjoint (triArcs D R) (triArcs D I) ∧ ¬ Disjoint (triArcs D R) (triArcs D J) ∧
          triHasArc D R p₂.1.1 ∧ triHasArc D R p₂.1.2 := heq ▸ (hpick p₂.1 p₂.2).choose_spec
      have hp1m := Finset.mem_product.mp (Finset.mem_filter.mp p₁.2).1
      have hp2m := Finset.mem_product.mp (Finset.mem_filter.mp p₂.2).1
      have hRneI : R ≠ I := fun h => h1s.2.1 (by rw [h]; exact hdisjIJ)
      have hRneJ : R ≠ J := fun h => h1s.1 (by rw [h]; exact hdisjIJ.symm)
      have he1 : p₁.1.1 = p₂.1.1 := by
        by_contra hne
        exact hRneI (dirTri_unique_of_two_arcs_general hne h1s.2.2.1 h2s.2.2.1
          (mem_triArcs.mp hp1m.1) (mem_triArcs.mp hp2m.1))
      have he2 : p₁.1.2 = p₂.1.2 := by
        by_contra hne
        exact hRneJ (dirTri_unique_of_two_arcs_general hne h1s.2.2.2 h2s.2.2.2
          (mem_triArcs.mp hp1m.2) (mem_triArcs.mp hp2m.2))
      exact Prod.ext he1 he2
    have hsub_br : (constr I J).attach.image fpick ⊆
        Finset.univ.filter (fun R : DirTri D =>
          ¬ Disjoint (triArcs D R) (triArcs D I) ∧ ¬ Disjoint (triArcs D R) (triArcs D J)) := by
      intro R hR
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hR
      have hs := (hpick p.1 p.2).choose_spec
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.1, hs.2.1⟩
    calc (constr I J).card
        = ((constr I J).attach.image fpick).card := by
            rw [Finset.card_image_of_injective _ hfpick_inj, Finset.card_attach]
      _ ≤ (Finset.univ.filter fun R : DirTri D =>
            ¬ Disjoint (triArcs D R) (triArcs D I) ∧ ¬ Disjoint (triArcs D R) (triArcs D J)).card :=
            Finset.card_le_card hsub_br
      _ ≤ 2 := hbr.2.1
  have hconstr_inj2 : ∀ I ∈ inactiveCenters D F M, ∀ J ∈ inactiveCenters D F M, G.Adj I J →
      ∀ p₁ ∈ constr I J, ∀ p₂ ∈ constr I J, p₁.2 = p₂.2 → p₁.1 = p₂.1 := by
    intro I hI J hJ hadj p₁ h1 p₂ h2 h2eq
    have hdisjIJ := hdisj_blk I hI J hJ hadj.1
    have hbr := two_disjoint_tris_bridges_le_two_and_matching hOr hdisjIJ
    obtain ⟨hp1IJ, R₁, _, hR1a, hR1b⟩ := Finset.mem_filter.mp h1
    obtain ⟨hp2IJ, R₂, _, hR2a, hR2b⟩ := Finset.mem_filter.mp h2
    obtain ⟨h1I, h1J⟩ := Finset.mem_product.mp hp1IJ
    obtain ⟨h2I, h2J⟩ := Finset.mem_product.mp hp2IJ
    have hR12 : R₁ = R₂ := by
      by_contra hne
      have hdJ := (hbr.2.2 R₁ R₂ hne
        (Finset.not_disjoint_iff.mpr ⟨p₁.1, mem_triArcs.mpr hR1a, h1I⟩)
        (Finset.not_disjoint_iff.mpr ⟨p₁.2, mem_triArcs.mpr hR1b, h1J⟩)
        (Finset.not_disjoint_iff.mpr ⟨p₂.1, mem_triArcs.mpr hR2a, h2I⟩)
        (Finset.not_disjoint_iff.mpr ⟨p₂.2, mem_triArcs.mpr hR2b, h2J⟩)).2.1
      exact Finset.disjoint_left.mp hdJ
        (Finset.mem_inter.mpr ⟨mem_triArcs.mpr hR1b, h1J⟩)
        (Finset.mem_inter.mpr ⟨h2eq ▸ mem_triArcs.mpr hR2b, h2eq ▸ h2J⟩)
    subst hR12
    have hRneI : R₁ ≠ I := fun h => Finset.disjoint_left.mp hdisjIJ (h ▸ mem_triArcs.mpr hR1b) h1J
    by_contra hne1
    exact hRneI (dirTri_unique_of_two_arcs_general hne1 hR1a hR2a (mem_triArcs.mp h1I) (mem_triArcs.mp h2I))
  obtain ⟨col, hcol_blk, hcol_edge⟩ := forest_threeBlock_partialMatching_twoColor
    (inactiveCenters D F M) (triArcs D) (fun J _ => triArcs_card J) hdisj_blk
    G hforest constr
    (fun _ _ _ _ _ p hp => Finset.mem_product.mp (Finset.mem_filter.mp hp).1)
    (fun _ _ _ _ _ p => by
      simp only [constr, Finset.mem_filter, Finset.mem_product]
      exact ⟨fun ⟨⟨h1, h2⟩, R, hR, ha, hb⟩ => ⟨⟨h2, h1⟩, R, hR, hb, ha⟩,
             fun ⟨⟨h1, h2⟩, R, hR, ha, hb⟩ => ⟨⟨h2, h1⟩, R, hR, hb, ha⟩⟩)
    hconstr_card hconstr_inj2
  have hmono_emp : monochromaticII D F M col = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro R hR
    obtain ⟨hRii, _, hmono⟩ := Finset.mem_filter.mp hR
    obtain ⟨h1, h2, h12⟩ := hchoose_mem R hRii
    set I := (choosePair R).1
    set J := (choosePair R).2
    have hIc := (Finset.mem_inter.mp h1).1
    have hIi := (Finset.mem_inter.mp h1).2
    have hJc := (Finset.mem_inter.mp h2).1
    have hJi := (Finset.mem_inter.mp h2).2
    obtain ⟨eI, heIR, heII⟩ := Finset.not_disjoint_iff.mp (mem_contacts.mp hIc).2
    obtain ⟨eJ, heJR, heJJ⟩ := Finset.not_disjoint_iff.mp (mem_contacts.mp hJc).2
    have hadj : G.Adj I J := ⟨h12, R, hRii, Or.inl rfl⟩
    have hp_in : (eI, eJ) ∈ constr I J := Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨heII, heJJ⟩, R, hRii, mem_triArcs.mp heIR, mem_triArcs.mp heJR⟩
    have hdiff : col eI ≠ col eJ := hcol_edge I hIi J hJi hadj (eI, eJ) hp_in
    have heI_proj : eI ∈ triArcs D R ∩ inactiveSup D F M :=
      Finset.mem_inter.mpr ⟨heIR, Finset.mem_biUnion.mpr ⟨I, hIi, heII⟩⟩
    have heJ_proj : eJ ∈ triArcs D R ∩ inactiveSup D F M :=
      Finset.mem_inter.mpr ⟨heJR, Finset.mem_biUnion.mpr ⟨J, hJi, heJJ⟩⟩
    rcases hmono with ht | hf
    · exact hdiff ((ht eI heI_proj).trans (ht eJ heJ_proj).symm)
    · exact hdiff ((hf eI heI_proj).trans (hf eJ heJ_proj).symm)
  have hbound := twoColor_inactive_cover_bound hM col hcol_blk
  rw [hmono_emp, Finset.card_empty, add_zero] at hbound
  exact ⟨col, hcol_blk, hmono_emp, hbound⟩

omit [DecidableEq V] in
/-- Under any linear vertex order `σ : V ≃ Fin |V|`, every directed triangle `T` has BOTH a
forward arc (`σ u < σ v`) and a backward arc (`σ v < σ u`). -/
lemma dirTri_has_fwd_and_bwd (D : Digraph V) (σ : V ≃ Fin (Fintype.card V)) (T : DirTri D) :
    (∃ e ∈ triArcs D T, σ e.1.1 < σ e.1.2) ∧ (∃ e ∈ triArcs D T, σ e.1.2 < σ e.1.1) := by
  let e1 : Arc D := ⟨(T.1.1, T.1.2.1), T.2.1⟩
  let e2 : Arc D := ⟨(T.1.2.1, T.1.2.2), T.2.2.1⟩
  let e3 : Arc D := ⟨(T.1.2.2, T.1.1), T.2.2.2.1⟩
  have h1 : e1 ∈ triArcs D T := mem_triArcs.mpr (Or.inl rfl)
  have h2 : e2 ∈ triArcs D T := mem_triArcs.mpr (Or.inr (Or.inl rfl))
  have h3 : e3 ∈ triArcs D T := mem_triArcs.mpr (Or.inr (Or.inr rfl))
  have ⟨hne12, hne23, hne31⟩ := dirTri_verts_ne T
  have hs12 : σ T.1.1 ≠ σ T.1.2.1 := fun h => hne12 (σ.injective h)
  have hs23 : σ T.1.2.1 ≠ σ T.1.2.2 := fun h => hne23 (σ.injective h)
  have hs31 : σ T.1.2.2 ≠ σ T.1.1 := fun h => hne31 (σ.injective h)
  constructor
  · by_contra hno; push Not at hno
    have a1 := hno e1 h1; have a2 := hno e2 h2; have a3 := hno e3 h3
    dsimp only [e1, e2, e3] at a1 a2 a3
    exact hs12 (le_antisymm (a3.trans a2) a1)
  · by_contra hno; push Not at hno
    have a1 := hno e1 h1; have a2 := hno e2 h2; have a3 := hno e3 h3
    dsimp only [e1, e2, e3] at a1 a2 a3
    exact hs12 (le_antisymm a1 (a2.trans a3))

/-- Every row `R ∈ ii2Rows D F M` has a 2-arc projection onto `inactiveSup D F M` forming a
directed 2-edge path `a → b → c` on 3 pairwise distinct vertices. -/
lemma ii2Row_proj_directed_path {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsTriPacking D F M) {R : DirTri D} (hR : R ∈ ii2Rows D F M) :
    ∃ (a b c : V) (hab : D.adj a b) (hbc : D.adj b c),
      a ≠ b ∧ b ≠ c ∧ a ≠ c ∧
      triArcs D R ∩ inactiveSup D F M = {⟨(a, b), hab⟩, ⟨(b, c), hbc⟩} := by
  have hRnM : R ∉ M := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1).2
  have hc2 : (triArcs D R ∩ inactiveSup D F M).card = 2 := by
    rw [card_inter_inactiveSup_eq_card_inactive_contacts hM hRnM]
    exact (Finset.mem_filter.mp hR).2
  obtain ⟨e₁, e₂, he12, hset⟩ := Finset.card_eq_two.mp hc2
  have h1R : triHasArc D R e₁ := mem_triArcs.mp (Finset.mem_inter.mp (hset ▸ Finset.mem_insert_self _ _)).1
  have h2R : triHasArc D R e₂ := mem_triArcs.mp (Finset.mem_inter.mp (hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))).1
  rcases dirTri_two_arcs_meet he12 h1R h2R with ⟨hca, hmid, _⟩ | ⟨hca, hmid, _⟩
  · have h2eq : e₂ = ⟨(e₁.1.2, e₂.1.2), hmid ▸ e₂.2⟩ := Subtype.ext (Prod.ext hmid.symm rfl)
    refine ⟨e₁.1.1, e₁.1.2, e₂.1.2, e₁.2, hmid ▸ e₂.2,
      fun h => D.loopless _ (h ▸ e₁.2),
      fun h => D.loopless _ (h ▸ (hmid ▸ e₂.2)),
      fun h => D.loopless _ (h ▸ hca), ?_⟩
    rw [hset]
    exact congrArg (insert e₁) (congrArg singleton h2eq)
  · have h1eq : e₁ = ⟨(e₂.1.2, e₁.1.2), hmid ▸ e₁.2⟩ := Subtype.ext (Prod.ext hmid.symm rfl)
    refine ⟨e₂.1.1, e₂.1.2, e₁.1.2, e₂.2, hmid ▸ e₁.2,
      fun h => D.loopless _ (h ▸ e₂.2),
      fun h => D.loopless _ (h ▸ (hmid ▸ e₁.2)),
      fun h => D.loopless _ (h ▸ hca), ?_⟩
    rw [hset, Finset.pair_comm]
    exact congrArg (insert e₂) (congrArg singleton h1eq)

/-- **Random-Order Inactive Bound (Eq. (4), Astra #127 §2.2, Zero Multiplicity Cap):**
For ANY finite loopless digraph `D`, selected family `F`, and locally 1-exchange-maximal
packing `M`:
1. `6 * tauSel D F ≤ 6 * A + 6 * t + 9 * D_inact + 3 * f + b`.
2. When `D.IsOriented`, `IsLocallyExchangeMax D F M 3`, and `3 * f + b ≤ 2 * D_inact`,
   `6 * tauSel D F ≤ 11 * nuSel D F`. -/
theorem random_order_inactive_bound {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsLocallyExchangeMax D F M 1) :
    6 * tauSel D F ≤
      6 * (activeCenters D F M).card + 6 * (residualRows D F M).card +
      9 * (inactiveCenters D F M).card + 3 * (forcedInactiveArcs D F M).card +
      (ii2Rows D F M).card := by
  let n := Fintype.card V
  let colOf (σ : V ≃ Fin n) : Arc D → Bool := fun e => decide (σ e.1.1 < σ e.1.2)
  have hproper : ∀ σ : V ≃ Fin n, IsProperBlockTwoColoring D F M (colOf σ) := fun σ J _ => by
    obtain ⟨⟨e₁, h1, hlt1⟩, ⟨e₂, h2, hlt2⟩⟩ := dirTri_has_fwd_and_bwd D σ J
    exact ⟨⟨e₁, h1, by simp [colOf, hlt1]⟩, ⟨e₂, h2, by simp [colOf, not_lt.mpr (le_of_lt hlt2)]⟩⟩
  -- Any `R ∈ monochromaticII D F M (colOf σ)` MUST belong to `ii2Rows D F M` (since 3-arc rows
  -- have all 3 arcs of `R` in `inactiveSup`, never monochromatic!).
  have hmono_sub : ∀ σ : V ≃ Fin n, monochromaticII D F M (colOf σ) ⊆
      (ii2Rows D F M).filter fun R =>
        (∀ e ∈ triArcs D R ∩ inactiveSup D F M, colOf σ e = true) ∨
        (∀ e ∈ triArcs D R ∩ inactiveSup D F M, colOf σ e = false) := by
    intro σ R hR
    obtain ⟨hRii, _, hmono⟩ := Finset.mem_filter.mp hR
    have hRa := (Finset.mem_filter.mp hRii).1
    have hge2 := (Finset.mem_filter.mp hRii).2
    have hle3 : (contacts D M R ∩ inactiveCenters D F M).card ≤ 3 :=
      (Finset.card_le_card Finset.inter_subset_left).trans (contacts_card_le_three hM.1 R)
    have hne3 : (contacts D M R ∩ inactiveCenters D F M).card ≠ 3 := by
      intro h3
      have hRnM : R ∉ M := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hRa).1).2
      have hcard3 : (triArcs D R ∩ inactiveSup D F M).card = 3 := by
        rw [card_inter_inactiveSup_eq_card_inactive_contacts hM.1 hRnM, h3]
      have heq_all : triArcs D R ∩ inactiveSup D F M = triArcs D R :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hcard3, triArcs_card R])
      obtain ⟨⟨e₁, h1, hlt1⟩, ⟨e₂, h2, hlt2⟩⟩ := dirTri_has_fwd_and_bwd D σ R
      rw [heq_all] at hmono
      rcases hmono with ht | hf
      · have := ht e₂ h2; simp [colOf] at this; exact lt_asymm hlt2 this
      · have := hf e₁ h1; simp [colOf] at this; exact not_lt_of_ge this hlt1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hRa, by omega⟩, hmono⟩
  -- For each `R ∈ ii2Rows D F M`, `3 * |{σ | R is monochromatic under colOf σ}| = |V|!`.
  have hperR : ∀ R ∈ ii2Rows D F M,
      3 * (Finset.univ.filter fun σ : V ≃ Fin n =>
        (∀ e ∈ triArcs D R ∩ inactiveSup D F M, colOf σ e = true) ∨
        (∀ e ∈ triArcs D R ∩ inactiveSup D F M, colOf σ e = false)).card =
      Fintype.card (V ≃ Fin n) := by
    intro R hR
    obtain ⟨a, b, c, hab, hbc, hab_ne, hbc_ne, hac_ne, hset⟩ := ii2Row_proj_directed_path hM.1 hR
    let S_fwd := Finset.univ.filter fun σ : V ≃ Fin n => σ a < σ b ∧ σ b < σ c
    let S_bwd := Finset.univ.filter fun σ : V ≃ Fin n => σ c < σ b ∧ σ b < σ a
    have hdisj : Disjoint S_fwd S_bwd := Finset.disjoint_left.mpr fun σ h1 h2 =>
      lt_asymm (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.2
    have heq_f : (Finset.univ.filter fun σ : V ≃ Fin n =>
        (∀ e ∈ triArcs D R ∩ inactiveSup D F M, colOf σ e = true) ∨
        (∀ e ∈ triArcs D R ∩ inactiveSup D F M, colOf σ e = false)) = S_fwd ∪ S_bwd := by
      ext σ
      simp only [hset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton, S_fwd, S_bwd, colOf, decide_eq_true_eq,
        decide_eq_false_iff_not, not_lt]
      constructor
      · rintro (ht | hf)
        · exact Or.inl ⟨ht _ (Or.inl rfl), ht _ (Or.inr rfl)⟩
        · have h1 := hf _ (Or.inl rfl)
          have h2 := hf _ (Or.inr rfl)
          exact Or.inr ⟨lt_of_le_of_ne h2 (fun h => hbc_ne (σ.injective h).symm),
            lt_of_le_of_ne h1 (fun h => hab_ne (σ.injective h).symm)⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · left; rintro e (rfl | rfl); exact h1; exact h2
        · right; rintro e (rfl | rfl); exact le_of_lt h2; exact le_of_lt h1
    rw [heq_f, Finset.card_union_of_disjoint hdisj]
    have hc1 := card_equiv_lt_triple hab_ne hbc_ne hac_ne
    have hc2 := card_equiv_lt_triple hbc_ne.symm hab_ne.symm hac_ne.symm
    dsimp only [S_fwd, S_bwd, n] at hc1 hc2 ⊢
    omega
  -- Sum `3 * (twoColor_inactive_cover_bound)` over all `σ : V ≃ Fin n`.
  set K := 6 * (activeCenters D F M).card + 6 * (residualRows D F M).card +
    9 * (inactiveCenters D F M).card + 3 * (forcedInactiveArcs D F M).card
  have hsum_le : ∑ _σ : V ≃ Fin n, 6 * tauSel D F ≤
      ∑ σ : V ≃ Fin n, (K + 3 * (monochromaticII D F M (colOf σ)).card) :=
    Finset.sum_le_sum fun σ _ => by
      have h := twoColor_inactive_cover_bound hM (colOf σ) (hproper σ)
      omega
  have hsum_mono : 3 * ∑ σ : V ≃ Fin n, (monochromaticII D F M (colOf σ)).card ≤
      (ii2Rows D F M).card * Fintype.card (V ≃ Fin n) := by
    calc 3 * ∑ σ : V ≃ Fin n, (monochromaticII D F M (colOf σ)).card
        ≤ 3 * ∑ σ : V ≃ Fin n, ((ii2Rows D F M).filter fun R =>
            (∀ e ∈ triArcs D R ∩ inactiveSup D F M, colOf σ e = true) ∨
            (∀ e ∈ triArcs D R ∩ inactiveSup D F M, colOf σ e = false)).card :=
          Nat.mul_le_mul_left 3 (Finset.sum_le_sum fun σ _ => Finset.card_le_card (hmono_sub σ))
      _ = 3 * ∑ σ : V ≃ Fin n, ∑ R ∈ ii2Rows D F M,
            if (∀ e ∈ triArcs D R ∩ inactiveSup D F M, colOf σ e = true) ∨
               (∀ e ∈ triArcs D R ∩ inactiveSup D F M, colOf σ e = false) then 1 else 0 := by
          congr 1; exact Finset.sum_congr rfl fun σ _ => by rw [Finset.card_filter]
      _ = 3 * ∑ R ∈ ii2Rows D F M, ∑ σ : V ≃ Fin n,
            if (∀ e ∈ triArcs D R ∩ inactiveSup D F M, colOf σ e = true) ∨
               (∀ e ∈ triArcs D R ∩ inactiveSup D F M, colOf σ e = false) then 1 else 0 := by
          rw [Finset.sum_comm]
      _ = ∑ R ∈ ii2Rows D F M, 3 * (Finset.univ.filter fun σ : V ≃ Fin n =>
            (∀ e ∈ triArcs D R ∩ inactiveSup D F M, colOf σ e = true) ∨
            (∀ e ∈ triArcs D R ∩ inactiveSup D F M, colOf σ e = false)).card := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun R _ => by rw [Finset.card_filter]
      _ = ∑ _R ∈ ii2Rows D F M, Fintype.card (V ≃ Fin n) := Finset.sum_congr rfl hperR
      _ = (ii2Rows D F M).card * Fintype.card (V ≃ Fin n) := by simp
  have hpos : 0 < Fintype.card (V ≃ Fin n) := by
    have : Nonempty (V ≃ Fin n) := ⟨Fintype.equivFin V⟩
    exact Fintype.card_pos
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hsum_le
  have hfinal : Fintype.card (V ≃ Fin n) * (6 * tauSel D F) ≤
      Fintype.card (V ≃ Fin n) * (K + (ii2Rows D F M).card) := by
    calc Fintype.card (V ≃ Fin n) * (6 * tauSel D F)
        ≤ Fintype.card (V ≃ Fin n) * K + 3 * ∑ σ : V ≃ Fin n, (monochromaticII D F M (colOf σ)).card := hsum_le
      _ ≤ Fintype.card (V ≃ Fin n) * K + (ii2Rows D F M).card * Fintype.card (V ≃ Fin n) :=
          Nat.add_le_add_left hsum_mono _
      _ = Fintype.card (V ≃ Fin n) * (K + (ii2Rows D F M).card) := by ring
  exact Nat.le_of_mul_le_mul_left hfinal hpos

/-- Corollary of Eq. (4): under `D.IsOriented`, `IsLocallyExchangeMax D F M 3`, and
`3 * f + b ≤ 2 * D_inact`, we have `6 * tauSel D F ≤ 11 * nuSel D F`. -/
theorem random_order_eleven_sixths {D : Digraph V} (hOr : D.IsOriented)
    {F M : Finset (DirTri D)} (hM : IsLocallyExchangeMax D F M 3)
    (hfb : 3 * (forcedInactiveArcs D F M).card + (ii2Rows D F M).card ≤
      2 * (inactiveCenters D F M).card) :
    6 * tauSel D F ≤ 11 * nuSel D F := by
  have h4 := random_order_inactive_bound (isLocallyExchangeMax_mono hM (by omega))
  have ⟨h2t, hsA⟩ := two_mul_residualRows_le_activeCenters hOr hM
  have hAD := activeCenters_add_inactiveCenters D F M
  have hMle : M.card ≤ nuSel D F := card_le_nuSel hM.1
  omega

/-- **Fair-Bit Cut Inactive Bound (Astra #127 §2.2, via `DATG.Core.RepairSampling`):**
Coloring vertices by independent fair bits and omitting inactive arcs outside `L` going from
`0` to `1` covers all rows at expected cost `A + t + (9 D_inact + f) / 4`, yielding
`4 * tauSel D F ≤ 4 * A + 4 * t + 9 * D_inact + f`. -/
theorem fair_bit_cut_inactive_bound {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsLocallyExchangeMax D F M 1) :
    4 * tauSel D F ≤
      4 * (activeCenters D F M).card + 4 * (residualRows D F M).card +
      9 * (inactiveCenters D F M).card + (forcedInactiveArcs D F M).card := by
  let pickArc : DirTri D → Arc D := fun R => ⟨(R.1.1, R.1.2.1), R.2.1⟩
  let Prefix : Finset (Arc D) :=
    anchorsOnly D F M ∪ (residualRows D F M).image pickArc ∪ forcedInactiveArcs D F M
  let FreeArcs : Finset (Arc D) := inactiveSup D F M \ forcedInactiveArcs D F M
  let omitArcs (S : Finset V) : Finset (Arc D) := FreeArcs.filter fun e => e.1.1 ∉ S ∧ e.1.2 ∈ S
  let keep (S : Finset V) : Finset (Arc D) := FreeArcs \ omitArcs S
  -- Key property: NO two distinct arcs of a directed triangle can BOTH be omitted!
  have hno_two_omit : ∀ (S : Finset V) (T : DirTri D) (e₁ e₂ : Arc D),
      e₁ ≠ e₂ → triHasArc D T e₁ → triHasArc D T e₂ →
      e₁ ∈ omitArcs S → e₂ ∈ omitArcs S → False := by
    intro S T e₁ e₂ hne h1 h2 ho1 ho2
    have h1' := (Finset.mem_filter.mp ho1).2
    have h2' := (Finset.mem_filter.mp ho2).2
    rcases dirTri_arcs_consecutive hne h1 h2 with hseq | hseq
    · exact h2'.1 (hseq ▸ h1'.2)
    · exact h1'.1 (hseq ▸ h2'.2)
  -- Hence `Prefix ∪ keep S` covers EVERY row of `F` for EVERY `S : Finset V`!
  have hcov : ∀ S : Finset V, IsTriCover D F (Prefix ∪ keep S) := by
    intro S R hRF
    have hcover_ge2 : (2 ≤ (triArcs D R ∩ inactiveSup D F M).card) →
        ∃ e ∈ Prefix ∪ keep S, triHasArc D R e := by
      intro hge2
      obtain ⟨P2, hP2sub, hP2c⟩ := Finset.exists_subset_card_eq hge2
      obtain ⟨e₁, e₂, hne, hP2eq⟩ := Finset.card_eq_two.mp hP2c
      have hm1 := Finset.mem_inter.mp (hP2sub (hP2eq ▸ Finset.mem_insert_self _ _))
      have hm2 := Finset.mem_inter.mp (hP2sub (hP2eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      by_cases h1L : e₁ ∈ forcedInactiveArcs D F M
      · exact ⟨e₁, Finset.mem_union_left _ (Finset.mem_union_right _ h1L), mem_triArcs.mp hm1.1⟩
      · by_cases h2L : e₂ ∈ forcedInactiveArcs D F M
        · exact ⟨e₂, Finset.mem_union_left _ (Finset.mem_union_right _ h2L), mem_triArcs.mp hm2.1⟩
        · by_cases ho1 : e₁ ∈ omitArcs S
          · have ho2 : e₂ ∉ omitArcs S := fun ho2 =>
              hno_two_omit S R e₁ e₂ hne (mem_triArcs.mp hm1.1) (mem_triArcs.mp hm2.1) ho1 ho2
            exact ⟨e₂, Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hm2.2, h2L⟩, ho2⟩), mem_triArcs.mp hm2.1⟩
          · exact ⟨e₁, Finset.mem_union_right _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hm1.2, h1L⟩, ho1⟩), mem_triArcs.mp hm1.1⟩
    by_cases hRM : R ∈ M
    · by_cases hact : (privComps D F M R).Nonempty
      · have hRa : R ∈ activeCenters D F M := Finset.mem_filter.mpr ⟨hRM, hact⟩
        exact ⟨anchorArc D F M R, Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hRa))), (anchorArc_spec hM hRa).1⟩
      · have hRi : R ∈ inactiveCenters D F M := Finset.mem_filter.mpr ⟨hRM, hact⟩
        have hsub : triArcs D R ⊆ inactiveSup D F M := Finset.subset_biUnion_of_mem (triArcs D) hRi
        exact hcover_ge2 (by rw [Finset.inter_eq_left.mpr hsub, triArcs_card R]; omega)
    · by_cases hhitA : ¬ Disjoint (triArcs D R) (anchorsOnly D F M)
      · obtain ⟨e, heR, heA⟩ := Finset.not_disjoint_iff.mp hhitA
        exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ heA)),
          mem_triArcs.mp heR⟩
      · push Not at hhitA
        have hRa : R ∈ afterAnchors D F M := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hRF, hRM⟩, hhitA⟩
        set k := (contacts D M R ∩ inactiveCenters D F M).card
        by_cases hk0 : k = 0
        · have hRres : R ∈ residualRows D F M := by
            rw [residualRows_eq_afterAnchors_zero_inactive hM]; exact Finset.mem_filter.mpr ⟨hRa, hk0⟩
          exact ⟨pickArc R, Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hRres))), Or.inl rfl⟩
        · by_cases hk1 : k = 1
          · obtain ⟨e, heL, heR⟩ := iaRows_hit_by_forced (Finset.mem_filter.mpr ⟨hRa, hk1⟩)
            exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_right _ heL), heR⟩
          · exact hcover_ge2 (by
              rw [card_inter_inactiveSup_eq_card_inactive_contacts hM.1 hRM]; omega)
  -- Use `DATG.Core.RepairSampling` with `Y = Finset.univ` and `p _ = 1 / 2` to find `S` with
  -- `4 * (omitArcs S).card ≥ FreeArcs.card`!
  let p : V → ℝ := fun _ => (1 : ℝ) / 2
  have hp : ∀ v ∈ (Finset.univ : Finset V), 0 ≤ p v ∧ p v ≤ 1 := fun _ _ => by dsimp only [p]; norm_num
  have hexp_arc : ∀ e ∈ FreeArcs,
      prodExpect (Finset.univ : Finset V) p (fun S => if e.1.1 ∉ S ∧ e.1.2 ∈ S then (1 : ℝ) else 0) =
      (1 : ℝ) / 4 := by
    intro e _
    have hne : e.1.1 ≠ e.1.2 := fun h => D.loopless _ (h ▸ e.2)
    let f1 : Finset V → ℝ := fun S => (1 : ℝ) - (if e.1.1 ∈ S then (1 : ℝ) else 0)
    let f2 : Finset V → ℝ := fun S => if e.1.2 ∈ S then (1 : ℝ) else 0
    have hcongr : prodExpect (Finset.univ : Finset V) p
        (fun S => if e.1.1 ∉ S ∧ e.1.2 ∈ S then (1 : ℝ) else 0) =
        prodExpect (Finset.univ : Finset V) p (fun S => f1 S * f2 S) :=
      prodExpect_congr fun S _ => by
        dsimp only [f1, f2]; by_cases h1 : e.1.1 ∈ S <;> by_cases h2 : e.1.2 ∈ S <;> simp [h1, h2]
    rw [hcongr, prodExpect_mul_of_depends_disjoint
      (Y₁ := {e.1.1}) (Y₂ := {e.1.2}) (Finset.subset_univ _) (Finset.subset_univ _)
      (Finset.disjoint_singleton.mpr hne) p
      (fun S _ => by simp [f1]) (fun S _ => by simp [f2])]
    have hind : ∀ x : V, prodExpect (Finset.univ : Finset V) p
        (fun S => if x ∈ S then (1 : ℝ) else 0) = 1 / 2 := fun x => by
      have h := prodExpect_indicator_mem (Y := (Finset.univ : Finset V)) (Finset.mem_univ x) p
      dsimp only [p] at h
      rw [← h]; exact prodExpect_congr fun S _ => by by_cases hx : x ∈ S <;> simp [hx]
    have h1 : prodExpect (Finset.univ : Finset V) p f1 = 1 / 2 := by
      have : prodExpect (Finset.univ : Finset V) p f1 =
          prodExpect (Finset.univ : Finset V) p (fun _ => (1 : ℝ)) +
          prodExpect (Finset.univ : Finset V) p (fun S => (-1 : ℝ) * (if e.1.1 ∈ S then (1 : ℝ) else 0)) := by
        rw [← prodExpect_add]; refine prodExpect_congr fun S _ => by dsimp only [f1]; ring
      rw [this, prodExpect_const, prodExpect_const_mul, hind e.1.1]
      norm_num
    have h2 : prodExpect (Finset.univ : Finset V) p f2 = 1 / 2 := hind e.1.2
    rw [h1, h2]; norm_num
  have hexp_omit : prodExpect (Finset.univ : Finset V) p (fun S => -((omitArcs S).card : ℝ)) =
      -(FreeArcs.card : ℝ) / 4 := by
    have hcongr : prodExpect (Finset.univ : Finset V) p (fun S => -((omitArcs S).card : ℝ)) =
        prodExpect (Finset.univ : Finset V) p
          (fun S => (-1 : ℝ) * ∑ e ∈ FreeArcs, if e.1.1 ∉ S ∧ e.1.2 ∈ S then (1 : ℝ) else 0) :=
      prodExpect_congr fun S _ => by
        rw [neg_one_mul, neg_inj, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hcongr, prodExpect_const_mul, prodExpect_sum, Finset.sum_congr rfl hexp_arc,
      Finset.sum_const, nsmul_eq_mul]
    ring
  obtain ⟨S, _, hSle⟩ := exists_subset_le_prodExpect hp (fun S => -((omitArcs S).card : ℝ))
  rw [hexp_omit] at hSle
  have homit_ge : FreeArcs.card ≤ 4 * (omitArcs S).card := by
    have : (FreeArcs.card : ℝ) ≤ 4 * ((omitArcs S).card : ℝ) := by linarith
    exact_mod_cast this
  have hkeep_card : (keep S).card = FreeArcs.card - (omitArcs S).card :=
    Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
  have htau_le : tauSel D F ≤ Prefix.card + (keep S).card :=
    (tauSel_le_card (hcov S)).trans (Finset.card_union_le _ _)
  have hPref_le : Prefix.card ≤
      (activeCenters D F M).card + (residualRows D F M).card + (forcedInactiveArcs D F M).card :=
    (Finset.card_union_le _ _).trans
      (add_le_add ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le Finset.card_image_le)) le_rfl)
  have hFree_card : FreeArcs.card + (forcedInactiveArcs D F M).card = 3 * (inactiveCenters D F M).card := by
    rw [Finset.card_sdiff_add_card_eq_card (forcedInactiveArcs_subset_inactiveSup D F M), inactiveSup_card hM.1]
  have homit_le : (omitArcs S).card ≤ FreeArcs.card := Finset.card_le_card (Finset.filter_subset _ _)
  omega

/-- Diamond-free edge finset of a finite simple graph (avoids `Fintype G.edgeSet` diamonds). -/
private noncomputable def graphEdges {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) : Finset (Sym2 U) :=
  (Finset.univ : Finset (Sym2 U)).filter fun e => e ∈ G.edgeSet

private lemma mem_graphEdges {U : Type*} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} {x y : U} :
    s(x, y) ∈ graphEdges G ↔ G.Adj x y := by
  simp [graphEdges]

/-- Diamond-free neighbor finset of a vertex in a finite simple graph. -/
private noncomputable def graphNbs {U : Type*} [Fintype U] [DecidableEq U]
    (G : SimpleGraph U) (u : U) : Finset U :=
  (Finset.univ : Finset U).filter fun v => G.Adj u v

private lemma mem_graphNbs {U : Type*} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} {u v : U} :
    v ∈ graphNbs G u ↔ G.Adj u v := by
  simp [graphNbs]

/-- Elementary graph lemma for Eq. (5): any finite simple triangle-free graph `G` with maximum
degree `≤ 2` has a matching `M` (as a `Finset (Sym2 U)`) with `5 * M.card ≥ 2 * (graphEdges G).card`. -/
private lemma exists_matching_two_fifths_of_maxDeg_le_two_triangleFree :
    ∀ (n : ℕ) {U : Type*} [Fintype U] [DecidableEq U] (G : SimpleGraph U),
      Fintype.card U = n →
      (∀ u : U, (graphNbs G u).card ≤ 2) →
      G.CliqueFree 3 →
      ∃ M : Finset (Sym2 U),
        (∀ e ∈ M, e ∈ graphEdges G) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ u : U, ¬ (u ∈ e₁ ∧ u ∈ e₂)) ∧
        2 * (graphEdges G).card ≤ 5 * M.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U _ _ G hcard hdeg htf
    -- Helper: lift a matching from any subgraph `G'` on `{u : U // P u}` with `G'.Adj x y → G.Adj x.1 y.1`.
    have hlift : ∀ {P : U → Prop} (G' : SimpleGraph {u : U // P u})
        (_hsub : ∀ x y, G'.Adj x y → G.Adj x.1 y.1)
        (M' : Finset (Sym2 {u : U // P u})),
        (∀ e ∈ M', e ∈ G'.edgeSet) →
        (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → ∀ u, ¬ (u ∈ e₁ ∧ u ∈ e₂)) →
        let M := M'.image (Sym2.map Subtype.val)
        M.card = M'.card ∧
        (∀ e ∈ M, e ∈ graphEdges G) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ u : U, ¬ (u ∈ e₁ ∧ u ∈ e₂)) ∧
        (∀ e ∈ M, ∀ u ∈ e, P u) := by
      intro P G' hsubG M' hM'e hM'd
      have hmap_inj : Function.Injective (Sym2.map (Subtype.val : {u : U // P u} → U)) :=
        Sym2.map.injective Subtype.val_injective
      refine ⟨Finset.card_image_of_injective _ hmap_inj, fun e he => ?_, fun e₁ h1 e₂ h2 hne u ⟨hu1, hu2⟩ => ?_,
        fun e he u hu => ?_⟩
      · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
        induction e' using Sym2.ind with
        | _ x y =>
          have hxy : G'.Adj x y := hM'e _ he'
          exact mem_graphEdges.mpr (hsubG x y hxy)
      · obtain ⟨e₁', h1', rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨e₂', h2', rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨x₁, hx1, rfl⟩ := Sym2.mem_map.mp hu1
        obtain ⟨x₂, hx2, hx12⟩ := Sym2.mem_map.mp hu2
        have hxeq : x₁ = x₂ := Subtype.ext hx12.symm
        exact hM'd e₁' h1' e₂' h2' (fun h => hne (congrArg _ h)) x₁ ⟨hx1, hxeq ▸ hx2⟩
      · obtain ⟨e', _, rfl⟩ := Finset.mem_image.mp he
        obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp hu
        exact x.2
    by_cases h0 : ∃ v : U, (graphNbs G v).card = 0
    · obtain ⟨v, hv⟩ := h0
      let G' := G.induce {u : U | u ≠ v}
      have hcard' : Fintype.card {u : U // u ≠ v} = n - 1 := by
        have := Fintype.card_subtype_compl (fun u : U => u = v)
        simp only [Fintype.card_unique, hcard] at this; exact this
      have hdeg' : ∀ u : {u : U // u ≠ v}, (graphNbs G' u).card ≤ 2 := fun u => by
        calc (graphNbs G' u).card
            ≤ (graphNbs G u.1).card :=
              Finset.card_le_card_of_injOn Subtype.val
                (fun w hw => mem_graphNbs.mpr ((mem_graphNbs (G := G')).mp (Finset.mem_coe.mp hw)))
                (fun _ _ _ _ h => Subtype.ext h)
          _ ≤ 2 := hdeg u.1
      have htf' : G'.CliqueFree 3 := fun s hs => htf (s.image Subtype.val)
        ⟨fun x hx y hy hxy => by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
          exact hs.1 ha hb (fun h => hxy (congrArg Subtype.val h)),
         by rw [Finset.card_image_of_injective _ Subtype.val_injective, hs.2]⟩
      have hpos : 0 < n := by rw [← hcard]; exact Fintype.card_pos_iff.mpr ⟨v⟩
      obtain ⟨M', hM'e, hM'd, hM'sz⟩ := ih (n - 1) (by omega) G' hcard' hdeg' htf'
      have hl := hlift G' (fun _ _ h => h) M' (fun e he => (Finset.mem_filter.mp (hM'e e he)).2) hM'd
      have hedge : (graphEdges G).card ≤ (graphEdges G').card := by
        have hsub : graphEdges G ⊆ (graphEdges G').image (Sym2.map Subtype.val) := by
          intro e he
          induction e using Sym2.ind with
          | _ x y =>
            have hxy : G.Adj x y := mem_graphEdges.mp he
            have hxv : x ≠ v := fun h => by
              subst h; have := Finset.card_pos.mpr ⟨y, mem_graphNbs.mpr hxy⟩; omega
            have hyv : y ≠ v := fun h => by
              subst h; have := Finset.card_pos.mpr ⟨x, mem_graphNbs.mpr hxy.symm⟩; omega
            exact Finset.mem_image.mpr ⟨s(⟨x, hxv⟩, ⟨y, hyv⟩), mem_graphEdges.mpr hxy, rfl⟩
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      exact ⟨M'.image (Sym2.map Subtype.val), hl.2.1, hl.2.2.1, by omega⟩
    · by_cases h1 : ∃ v : U, (graphNbs G v).card = 1
      · obtain ⟨v, hv⟩ := h1
        obtain ⟨w, hweq⟩ := Finset.card_eq_one.mp hv
        have hvw : G.Adj v w := mem_graphNbs.mp (hweq ▸ Finset.mem_singleton_self w)
        have hvw_ne : v ≠ w := G.ne_of_adj hvw
        let P : U → Prop := fun u => u ≠ v ∧ u ≠ w
        let G' := G.induce {u : U | P u}
        have hcard' : Fintype.card {u : U // P u} = n - 2 := by
          have hsub : (Finset.univ.filter fun u : U => P u) = (Finset.univ.erase v).erase w := by
            ext u; simp [P, and_comm]
          rw [Fintype.card_subtype, hsub,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hvw_ne.symm, Finset.mem_univ w⟩),
            Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard]; omega
        have hge2 : 2 ≤ n := by
          have := Finset.card_le_univ ({v, w} : Finset U)
          rwa [Finset.card_pair hvw_ne, hcard] at this
        have hdeg' : ∀ u : {u : U // P u}, (graphNbs G' u).card ≤ 2 := fun u => by
          calc (graphNbs G' u).card
              ≤ (graphNbs G u.1).card :=
                Finset.card_le_card_of_injOn Subtype.val
                  (fun z hz => mem_graphNbs.mpr ((mem_graphNbs (G := G')).mp (Finset.mem_coe.mp hz)))
                  (fun _ _ _ _ h => Subtype.ext h)
            _ ≤ 2 := hdeg u.1
        have htf' : G'.CliqueFree 3 := fun s hs => htf (s.image Subtype.val)
          ⟨fun x hx y hy hxy => by
            obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
            exact hs.1 ha hb (fun h => hxy (congrArg Subtype.val h)),
           by rw [Finset.card_image_of_injective _ Subtype.val_injective, hs.2]⟩
        obtain ⟨M', hM'e, hM'd, hM'sz⟩ := ih (n - 2) (by omega) G' hcard' hdeg' htf'
        have hl := hlift G' (fun _ _ h => h) M' (fun e he => (Finset.mem_filter.mp (hM'e e he)).2) hM'd
        set Mlift := M'.image (Sym2.map Subtype.val)
        have hedge : (graphEdges G).card ≤ (graphEdges G').card + 2 := by
          let IncW : Finset (Sym2 U) := (graphNbs G w).image fun z => s(w, z)
          have hsub : graphEdges G ⊆ (graphEdges G').image (Sym2.map Subtype.val) ∪ IncW := by
            intro e he
            induction e using Sym2.ind with
            | _ x y =>
              have hxy : G.Adj x y := mem_graphEdges.mp he
              by_cases hxw : x = w
              · subst hxw
                exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y, mem_graphNbs.mpr hxy, rfl⟩)
              · by_cases hyw : y = w
                · subst hyw
                  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, mem_graphNbs.mpr hxy.symm, Sym2.eq_swap⟩)
                · have hxv : x ≠ v := fun h => by
                    subst h; exact hyw (Finset.mem_singleton.mp (hweq ▸ mem_graphNbs.mpr hxy))
                  have hyv : y ≠ v := fun h => by
                    subst h; exact hxw (Finset.mem_singleton.mp (hweq ▸ mem_graphNbs.mpr hxy.symm))
                  exact Finset.mem_union_left _ (Finset.mem_image.mpr
                    ⟨s(⟨x, hxv, hxw⟩, ⟨y, hyv, hyw⟩), mem_graphEdges.mpr hxy, rfl⟩)
          have hIncW : IncW.card ≤ 2 := Finset.card_image_le.trans (hdeg w)
          exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le hIncW))
        have hvw_not : s(v, w) ∉ Mlift := fun h => (hl.2.2.2 s(v, w) h v (Sym2.mem_mk_left v w)).1 rfl
        refine ⟨insert s(v, w) Mlift, fun e he => ?_, fun e₁ h1 e₂ h2 hne u ⟨hu1, hu2⟩ => ?_, ?_⟩
        · rcases Finset.mem_insert.mp he with rfl | hm
          · exact mem_graphEdges.mpr hvw
          · exact hl.2.1 e hm
        · rcases Finset.mem_insert.mp h1 with rfl | h1m <;> rcases Finset.mem_insert.mp h2 with rfl | h2m
          · exact hne rfl
          · have hPu := hl.2.2.2 e₂ h2m u hu2
            rcases Sym2.mem_iff.mp hu1 with rfl | rfl
            · exact hPu.1 rfl
            · exact hPu.2 rfl
          · have hPu := hl.2.2.2 e₁ h1m u hu1
            rcases Sym2.mem_iff.mp hu2 with rfl | rfl
            · exact hPu.1 rfl
            · exact hPu.2 rfl
          · exact hl.2.2.1 e₁ h1m e₂ h2m hne u ⟨hu1, hu2⟩
        · rw [Finset.card_insert_of_notMem hvw_not, hl.1]; omega
      · -- Now `G` is 2-regular!
        by_cases hemp : IsEmpty U
        · refine ⟨∅, fun _ h => (Finset.notMem_empty _ h).elim,
            fun _ h => (Finset.notMem_empty _ h).elim, ?_⟩
          have : graphEdges G = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]; intro e; induction e using Sym2.ind with
            | _ x _ => exact isEmptyElim x
          simp [this]
        · have : Nonempty U := not_isEmpty_iff.mp hemp
          have hreg : ∀ u : U, (graphNbs G u).card = 2 := fun u => by
            have := hdeg u
            have hne0 : (graphNbs G u).card ≠ 0 := fun h => h0 ⟨u, h⟩
            have hne1 : (graphNbs G u).card ≠ 1 := fun h => h1 ⟨u, h⟩
            omega
          have hnext : ∀ prev curr : U, G.Adj prev curr →
              ∃ nxt : U, nxt ≠ prev ∧ G.Adj curr nxt := fun prev curr hadj => by
            have hcard1 : ((graphNbs G curr).erase prev).card = 1 := by
              rw [Finset.card_erase_of_mem (mem_graphNbs.mpr hadj.symm), hreg curr]
            obtain ⟨nxt, hset⟩ := Finset.card_eq_one.mp hcard1
            obtain ⟨hne, hnb⟩ := Finset.mem_erase.mp (hset ▸ Finset.mem_singleton_self nxt)
            exact ⟨nxt, hne, mem_graphNbs.mp hnb⟩
          obtain ⟨u₀⟩ := ‹Nonempty U›
          obtain ⟨u₁, hu1⟩ := Finset.card_pos.mp (by rw [hreg u₀]; omega)
          let walk : ℕ → {p : U × U // G.Adj p.1 p.2} :=
            Nat.rec ⟨(u₀, u₁), mem_graphNbs.mp hu1⟩ fun _ p =>
              ⟨(p.1.2, (hnext p.1.1 p.1.2 p.2).choose), (hnext p.1.1 p.1.2 p.2).choose_spec.2⟩
          let seq : ℕ → U := fun m => (walk m).1.1
          have hseq_adj : ∀ m : ℕ, G.Adj (seq m) (seq (m + 1)) := fun m => (walk m).2
          have hseq_noback : ∀ m : ℕ, seq (m + 2) ≠ seq m := fun m =>
            (hnext (walk m).1.1 (walk m).1.2 (walk m).2).choose_spec.1
          have hrep : ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, seq a = seq (a + d) := by
            have hnotinj : ¬ Function.Injective (fun i : Fin (Fintype.card U + 1) => seq i.1) := by
              intro hinj; have := Fintype.card_le_of_injective _ hinj; rw [Fintype.card_fin] at this; omega
            simp only [Function.Injective, not_forall] at hnotinj
            obtain ⟨i, j, heq, hne⟩ := hnotinj
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · exact ⟨j.1 - i.1, by omega, i.1, by rw [Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq⟩
            · exact ⟨i.1 - j.1, by omega, j.1, by rw [Nat.add_sub_cancel' (le_of_lt hgt)]; exact heq.symm⟩
          let k := Nat.find hrep
          have hk_spec : 0 < k ∧ ∃ a : ℕ, seq a = seq (a + k) := Nat.find_spec hrep
          have hk_min : ∀ d, d < k → ¬ (0 < d ∧ ∃ a : ℕ, seq a = seq (a + d)) :=
            fun d hd => Nat.find_min hrep hd
          obtain ⟨a, ha_eq⟩ := hk_spec.2
          have hk4 : 4 ≤ k := by
            have hk1 : k ≠ 1 := fun h => by rw [h] at ha_eq; exact G.loopless.irrefl _ (ha_eq ▸ hseq_adj a)
            have hk2 : k ≠ 2 := fun h => by rw [h] at ha_eq; exact hseq_noback a ha_eq.symm
            have hk3 : k ≠ 3 := fun h => by
              rw [h] at ha_eq
              have h01 := hseq_adj a
              have h12 := hseq_adj (a + 1)
              have h20 : G.Adj (seq (a + 2)) (seq a) := ha_eq ▸ hseq_adj (a + 2)
              exact htf {seq a, seq (a + 1), seq (a + 2)}
                (SimpleGraph.is3Clique_iff.mpr ⟨seq a, seq (a + 1), seq (a + 2), h01, h20.symm, h12, rfl⟩)
            omega
          let f : Fin k → U := fun i => seq (a + i.1)
          let nxt (i : Fin k) : Fin k := ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩
          let prv (i : Fin k) : Fin k := ⟨(i.1 + k - 1) % k, Nat.mod_lt _ (by omega)⟩
          have hf_inj : Function.Injective f := fun i j hij => by
            by_contra hne
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
            · exact hk_min (j.1 - i.1) (by omega) ⟨by omega, a + i.1, by
                have hidx : a + i.1 + (j.1 - i.1) = a + j.1 := by omega
                rw [hidx]; exact hij⟩
            · exact hk_min (i.1 - j.1) (by omega) ⟨by omega, a + j.1, by
                have hidx : a + j.1 + (i.1 - j.1) = a + i.1 := by omega
                rw [hidx]; exact hij.symm⟩
          have hf_adj : ∀ i : Fin k, G.Adj (f i) (f (nxt i)) := fun i => by
            dsimp only [f, nxt]
            by_cases hlt : i.1 + 1 < k
            · rw [Nat.mod_eq_of_lt hlt, ← Nat.add_assoc]; exact hseq_adj (a + i.1)
            · have heq : i.1 + 1 = k := by omega
              have hak : a + i.1 + 1 = a + k := by omega
              rw [heq, Nat.mod_self, Nat.add_zero, ha_eq, ← hak]; exact hseq_adj (a + i.1)
          let K : Finset U := Finset.univ.image f
          have hK_card : K.card = k := by
            rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
          have hK_nb_eq : ∀ i : Fin k, graphNbs G (f i) = {f (prv i), f (nxt i)} := fun i => by
            have hnxt_prv : nxt (prv i) = i := Fin.ext (by
              dsimp only [nxt, prv]
              by_cases h0' : i.1 = 0
              · rw [h0', zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k), Nat.sub_add_cancel (by omega), Nat.mod_self]
              · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : i.1 - 1 < k), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.2])
            have hp_adj : G.Adj (f i) (f (prv i)) := (hnxt_prv ▸ hf_adj (prv i)).symm
            have hpn_ne : f (prv i) ≠ f (nxt i) := fun h => by
              have := congrArg Fin.val (hf_inj h); dsimp only [prv, nxt] at this
              by_cases h0' : i.1 = 0
              · rw [h0', zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k),
                  Nat.mod_eq_of_lt (by omega : 1 < k)] at this; omega
              · by_cases hl' : i.1 + 1 = k
                · rw [hl', Nat.mod_self, show i.1 + k - 1 = (i.1 - 1) + k by omega,
                    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i.1 - 1 < k)] at this; omega
                · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
                    Nat.mod_eq_of_lt (by omega : i.1 - 1 < k),
                    Nat.mod_eq_of_lt (by omega : i.1 + 1 < k)] at this; omega
            exact (Finset.eq_of_subset_of_card_le (fun z hz => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact mem_graphNbs.mpr hp_adj
              · exact mem_graphNbs.mpr (hf_adj i))
              (by rw [hreg (f i), Finset.card_pair hpn_ne])).symm
          have hK_closed : ∀ x ∈ K, ∀ y : U, G.Adj x y → y ∈ K := by
            intro x hx y hxy
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            have hy_in : y ∈ ({f (prv i), f (nxt i)} : Finset U) := hK_nb_eq i ▸ mem_graphNbs.mpr hxy
            simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
            rcases hy_in with rfl | rfl
            · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
            · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
          let G' := G.induce {u : U | u ∉ K}
          have hcard' : Fintype.card {u : U // u ∉ K} = n - k := by
            rw [Fintype.card_subtype, show (Finset.univ.filter fun u : U => u ∉ K) = Kᶜ by ext u; simp,
              Finset.card_compl, hK_card, hcard]
          have hk_le_n : k ≤ n := by rw [← hK_card, ← hcard]; exact Finset.card_le_univ K
          have hdeg' : ∀ u : {u : U // u ∉ K}, (graphNbs G' u).card ≤ 2 := fun u => by
            calc (graphNbs G' u).card
                ≤ (graphNbs G u.1).card :=
                  Finset.card_le_card_of_injOn Subtype.val
                    (fun z hz => mem_graphNbs.mpr ((mem_graphNbs (G := G')).mp (Finset.mem_coe.mp hz)))
                    (fun _ _ _ _ h => Subtype.ext h)
              _ ≤ 2 := hdeg u.1
          have htf' : G'.CliqueFree 3 := fun s hs => htf (s.image Subtype.val)
            ⟨fun x hx y hy hxy => by
              obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hx
              obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hy
              exact hs.1 ha' hb' (fun h => hxy (congrArg Subtype.val h)),
             by rw [Finset.card_image_of_injective _ Subtype.val_injective, hs.2]⟩
          obtain ⟨M', hM'e, hM'd, hM'sz⟩ := ih (n - k) (by omega) G' hcard' hdeg' htf'
          have hl := hlift G' (fun _ _ h => h) M' (fun e he => (Finset.mem_filter.mp (hM'e e he)).2) hM'd
          set Mlift := M'.image (Sym2.map Subtype.val)
          let halfIdx : Finset (Fin (k / 2)) := Finset.univ
          let cycEdge (m : Fin (k / 2)) : Sym2 U :=
            s(f ⟨2 * m.1, by omega⟩, f ⟨2 * m.1 + 1, by omega⟩)
          let MK : Finset (Sym2 U) := halfIdx.image cycEdge
          have hcyc_adj : ∀ m : Fin (k / 2), G.Adj (f ⟨2 * m.1, by omega⟩) (f ⟨2 * m.1 + 1, by omega⟩) := fun m => by
            have h := hf_adj ⟨2 * m.1, by omega⟩
            have hidx : nxt ⟨2 * m.1, by omega⟩ = ⟨2 * m.1 + 1, by omega⟩ :=
              Fin.ext (by dsimp only [nxt]; exact Nat.mod_eq_of_lt (by omega))
            rwa [hidx] at h
          have hcyc_disj : ∀ m₁ m₂ : Fin (k / 2), m₁ ≠ m₂ → ∀ u : U,
              ¬ (u ∈ cycEdge m₁ ∧ u ∈ cycEdge m₂) := fun m₁ m₂ hne u ⟨h1', h2'⟩ => by
            rcases Sym2.mem_iff.mp h1' with rfl | rfl <;> rcases Sym2.mem_iff.mp h2' with h | h
            · have hfeq := @hf_inj ⟨2 * m₁.1, by omega⟩ ⟨2 * m₂.1, by omega⟩ h
              have hv := congrArg Fin.val hfeq; dsimp only at hv; exact hne (Fin.ext (by omega))
            · have hfeq := @hf_inj ⟨2 * m₁.1, by omega⟩ ⟨2 * m₂.1 + 1, by omega⟩ h
              have hv := congrArg Fin.val hfeq; dsimp only at hv; omega
            · have hfeq := @hf_inj ⟨2 * m₁.1 + 1, by omega⟩ ⟨2 * m₂.1, by omega⟩ h
              have hv := congrArg Fin.val hfeq; dsimp only at hv; omega
            · have hfeq := @hf_inj ⟨2 * m₁.1 + 1, by omega⟩ ⟨2 * m₂.1 + 1, by omega⟩ h
              have hv := congrArg Fin.val hfeq; dsimp only at hv; exact hne (Fin.ext (by omega))
          have hcyc_inj : Function.Injective cycEdge := fun m₁ m₂ heq => by
            by_contra hne
            exact hcyc_disj m₁ m₂ hne (f ⟨2 * m₁.1, by omega⟩)
              ⟨Sym2.mem_mk_left _ _, by rw [← heq]; exact Sym2.mem_mk_left _ _⟩
          have hMK_card : MK.card = k / 2 := by
            rw [Finset.card_image_of_injective _ hcyc_inj, Finset.card_univ, Fintype.card_fin]
          have hdisj_M : Disjoint MK Mlift := Finset.disjoint_left.mpr fun e he1 he2 => by
            obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp he1
            exact hl.2.2.2 _ he2 (f ⟨2 * m.1, by omega⟩) (Sym2.mem_mk_left _ _)
              (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have hK_edges_le : (graphEdges G).card ≤ (graphEdges G').card + k := by
            let E_K := Finset.univ.image fun i : Fin k => s(f i, f (nxt i))
            have hsub : graphEdges G ⊆ (graphEdges G').image (Sym2.map Subtype.val) ∪ E_K := by
              intro e he
              induction e using Sym2.ind with
              | _ x y =>
                have hxy : G.Adj x y := mem_graphEdges.mp he
                by_cases hxK : x ∈ K
                · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxK
                  have hnxt_prv : nxt (prv i) = i := Fin.ext (by
                    dsimp only [nxt, prv]
                    by_cases h0' : i.1 = 0
                    · rw [h0', zero_add, Nat.mod_eq_of_lt (by omega : k - 1 < k), Nat.sub_add_cancel (by omega), Nat.mod_self]
                    · rw [show i.1 + k - 1 = (i.1 - 1) + k by omega, Nat.add_mod_right,
                        Nat.mod_eq_of_lt (by omega : i.1 - 1 < k), Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt i.2])
                  have hy_in := hK_nb_eq i ▸ mem_graphNbs.mpr hxy
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
                  rcases hy_in with rfl | rfl
                  · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                      ⟨prv i, Finset.mem_univ _, by rw [hnxt_prv, Sym2.eq_swap]⟩)
                  · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
                · have hyK : y ∉ K := fun hy => hxK (hK_closed y hy x hxy.symm)
                  exact Finset.mem_union_left _ (Finset.mem_image.mpr
                    ⟨s(⟨x, hxK⟩, ⟨y, hyK⟩), mem_graphEdges.mpr hxy, rfl⟩)
            have hEK : E_K.card ≤ k := Finset.card_image_le.trans (by simp)
            exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le hEK))
          refine ⟨MK ∪ Mlift, fun e he => ?_, fun e₁ h1 e₂ h2 hne u ⟨hu1, hu2⟩ => ?_, ?_⟩
          · rcases Finset.mem_union.mp he with h1' | h2'
            · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h1'
              exact mem_graphEdges.mpr (hcyc_adj m)
            · exact hl.2.1 e h2'
          · rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
            · obtain ⟨m₁, _, rfl⟩ := Finset.mem_image.mp h1'
              obtain ⟨m₂, _, rfl⟩ := Finset.mem_image.mp h2'
              exact hcyc_disj m₁ m₂ (fun h => hne (congrArg cycEdge h)) u ⟨hu1, hu2⟩
            · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h1'
              have huK : u ∈ K := by
                rcases Sym2.mem_iff.mp hu1 with rfl | rfl
                · exact Finset.mem_image.mpr ⟨⟨2 * m.1, by omega⟩, Finset.mem_univ _, rfl⟩
                · exact Finset.mem_image.mpr ⟨⟨2 * m.1 + 1, by omega⟩, Finset.mem_univ _, rfl⟩
              exact hl.2.2.2 e₂ h2' u hu2 huK
            · obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp h2'
              have huK : u ∈ K := by
                rcases Sym2.mem_iff.mp hu2 with rfl | rfl
                · exact Finset.mem_image.mpr ⟨⟨2 * m.1, by omega⟩, Finset.mem_univ _, rfl⟩
                · exact Finset.mem_image.mpr ⟨⟨2 * m.1 + 1, by omega⟩, Finset.mem_univ _, rfl⟩
              exact hl.2.2.2 e₁ h1' u hu1 huK
            · exact hl.2.2.1 e₁ h1' e₂ h2' hne u ⟨hu1, hu2⟩
          · rw [Finset.card_union_of_disjoint hdisj_M, hMK_card, hl.1]; omega

/-- At multiplicity cap `3`, `2 * b + f ≤ 6 * D_inact`. -/
lemma capThree_two_b_add_f_le_six_D {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsTriPacking D F M) (hcap : MultCap D F 3) :
    2 * (ii2Rows D F M).card + (forcedInactiveArcs D F M).card ≤
      6 * (inactiveCenters D F M).card := by
  let Sup := inactiveSup D F M
  -- Double count incidences `(R, e)` with `R ∈ F \ M`, `e ∈ Sup`, `triHasArc D R e`.
  let Inc : Finset (DirTri D × Arc D) :=
    ((F \ M) ×ˢ Sup).filter fun p => triHasArc D p.1 p.2
  have hInc_le : Inc.card ≤ 2 * Sup.card := by
    have hsplit : Inc.card = ∑ e ∈ Sup, ((F \ M).filter fun R => triHasArc D R e).card := by
      calc Inc.card = ∑ p ∈ (F \ M) ×ˢ Sup, if triHasArc D p.1 p.2 then 1 else 0 := Finset.card_filter _ _
        _ = ∑ R ∈ F \ M, ∑ e ∈ Sup, if triHasArc D R e then 1 else 0 := Finset.sum_product ..
        _ = ∑ e ∈ Sup, ∑ R ∈ F \ M, if triHasArc D R e then 1 else 0 := Finset.sum_comm
        _ = ∑ e ∈ Sup, ((F \ M).filter fun R => triHasArc D R e).card :=
            Finset.sum_congr rfl fun e _ => (Finset.card_filter _ _).symm
    rw [hsplit]
    calc ∑ e ∈ Sup, ((F \ M).filter fun R => triHasArc D R e).card
        ≤ ∑ _e ∈ Sup, 2 := Finset.sum_le_sum fun e he => by
            obtain ⟨J, hJi, heJ⟩ := Finset.mem_biUnion.mp he
            have hJM : J ∈ M := (Finset.mem_filter.mp hJi).1
            have hsub : (F \ M).filter (fun R => triHasArc D R e) ⊆
                (F.filter fun R => triHasArc D R e).erase J := fun R hR => by
              obtain ⟨hRFM, hRe⟩ := Finset.mem_filter.mp hR
              exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hRFM).2 (h ▸ hJM),
                Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hRFM).1, hRe⟩⟩
            have hJin : J ∈ F.filter fun R => triHasArc D R e :=
              Finset.mem_filter.mpr ⟨hM.1 hJM, mem_triArcs.mp heJ⟩
            have := Finset.card_le_card hsub
            rw [Finset.card_erase_of_mem hJin] at this
            have := hcap e; omega
      _ = 2 * Sup.card := by simp [mul_comm]
  -- Lower bound `Inc.card` by `2 * b` (from `ii2Rows`) + `f` (from `forcedInactiveArcs` via `iaRows`).
  let IncII := Inc.filter fun p => p.1 ∈ ii2Rows D F M
  let IncIA := Inc.filter fun p => p.1 ∈ iaRows D F M
  have hdisj_I : Disjoint IncII IncIA := Finset.disjoint_left.mpr fun p h1 h2 => by
    have c2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).2).2
    have c1 := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).2).2
    omega
  have hIncII_card : IncII.card = 2 * (ii2Rows D F M).card := by
    have hsplit : IncII.card = ∑ R ∈ ii2Rows D F M, (triArcs D R ∩ Sup).card := by
      have heq : IncII = (ii2Rows D F M ×ˢ Sup).filter fun p => triHasArc D p.1 p.2 := by
        ext p; simp only [IncII, Inc, Finset.mem_filter, Finset.mem_product]
        exact ⟨fun ⟨⟨⟨_, hp2⟩, ht⟩, hR⟩ => ⟨⟨hR, hp2⟩, ht⟩,
          fun ⟨⟨hR, hp2⟩, ht⟩ => ⟨⟨⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1, hp2⟩, ht⟩, hR⟩⟩
      rw [heq, Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun R _ => ?_
      rw [← Finset.card_filter]
      congr 1; ext e; simp [mem_triArcs, and_comm]
    rw [hsplit]
    calc ∑ R ∈ ii2Rows D F M, (triArcs D R ∩ Sup).card
        = ∑ _R ∈ ii2Rows D F M, 2 := Finset.sum_congr rfl fun R hR => by
            have hRnM : R ∉ M := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1).2
            rw [card_inter_inactiveSup_eq_card_inactive_contacts hM hRnM]
            exact (Finset.mem_filter.mp hR).2
      _ = 2 * (ii2Rows D F M).card := by simp [mul_comm]
  have hIncIA_ge : (forcedInactiveArcs D F M).card ≤ IncIA.card := by
    by_cases hemp : forcedInactiveArcs D F M = ∅
    · simp [hemp]
    · have hex : ∀ e ∈ forcedInactiveArcs D F M, ∃ R ∈ iaRows D F M, triHasArc D R e := fun e he => by
        obtain ⟨R, hR, heR⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp he).2
        exact ⟨R, hR, mem_triArcs.mp heR⟩
      obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let R₀ := (hex e₀ he₀).choose
      refine Finset.card_le_card_of_injOn
        (fun e => if h : e ∈ forcedInactiveArcs D F M then ((hex e h).choose, e) else (R₀, e))
        (fun e he => by
          have he' : e ∈ forcedInactiveArcs D F M := he
          simp only [he', ↓reduceDIte]
          have hR := (hex e he').choose_spec.1
          have hRe := (hex e he').choose_spec.2
          have hRFM := (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hRFM, forcedInactiveArcs_subset_inactiveSup D F M he'⟩, hRe⟩, hR⟩)
        (fun e₁ h1 e₂ h2 heq => by
          have h1' : e₁ ∈ forcedInactiveArcs D F M := h1
          have h2' : e₂ ∈ forcedInactiveArcs D F M := h2
          simp only [h1', h2', ↓reduceDIte] at heq
          exact (Prod.mk.inj heq).2)
  have hsub : IncII ∪ IncIA ⊆ Inc := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hsum_le := (Finset.card_le_card hsub).trans hInc_le
  rw [Finset.card_union_of_disjoint hdisj_I, hIncII_card, inactiveSup_card hM] at hsum_le
  omega

/-- **Cap-Three Repair-Matching Inactive Bound (Eq. (5), Astra #127 §2.2):**
For ANY finite loopless digraph `D`, selected family `F` with `MultCap D F 3`, and locally
1-exchange-maximal packing `M`:
1. `60 * tauSel D F + (2 * b - 3 * D_inact) ≤ 60 * A + 60 * t + 90 * D_inact + 30 * f + 10 * b`,
   where `2 * b - 3 * D_inact` in `ℕ` is `(2b - 3D)_+`;
2. `60 * tauSel D F ≤ 60 * A + 60 * t + 117 * D_inact + 26 * f`. -/
theorem capThree_repair_matching_inactive_bound {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsLocallyExchangeMax D F M 1) (hcap : MultCap D F 3) :
    60 * tauSel D F + (2 * (ii2Rows D F M).card - 3 * (inactiveCenters D F M).card) ≤
      60 * (activeCenters D F M).card + 60 * (residualRows D F M).card +
      90 * (inactiveCenters D F M).card + 30 * (forcedInactiveArcs D F M).card +
      10 * (ii2Rows D F M).card ∧
    60 * tauSel D F ≤
      60 * (activeCenters D F M).card + 60 * (residualRows D F M).card +
      117 * (inactiveCenters D F M).card + 26 * (forcedInactiveArcs D F M).card := by
  let n := Fintype.card V
  let Sup := inactiveSup D F M
  let L := forcedInactiveArcs D F M
  let FreeArcs := Sup \ L
  let B := {R : DirTri D // R ∈ ii2Rows D F M}
  let proj (R : DirTri D) : Finset (Arc D) := triArcs D R ∩ Sup
  -- Conflict graph `G_all` on `ii2Rows` joined when they share an arc in `Sup`.
  let G_all : SimpleGraph B :=
    { Adj := fun R₁ R₂ => R₁ ≠ R₂ ∧ ¬ Disjoint (proj R₁.1) (proj R₂.1)
      symm := ⟨fun _ _ ⟨hne, hnd⟩ => ⟨hne.symm, fun hd => hnd hd.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩ }
  -- Helper: each `e ∈ Sup` lies in AT MOST 2 rows of `ii2Rows`.
  have hmult_ii2 : ∀ e ∈ Sup, ((ii2Rows D F M).filter fun R => e ∈ proj R).card ≤ 2 := by
    intro e he
    obtain ⟨J, hJi, heJ⟩ := Finset.mem_biUnion.mp he
    have hJM : J ∈ M := (Finset.mem_filter.mp hJi).1
    have hsub : ((ii2Rows D F M).filter fun R => e ∈ proj R) ⊆
        (F.filter fun R => triHasArc D R e).erase J := fun R hR => by
      obtain ⟨hRii, heP⟩ := Finset.mem_filter.mp hR
      have hRFM := (Finset.mem_filter.mp (Finset.mem_filter.mp hRii).1).1
      exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hRFM).2 (h ▸ hJM),
        Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hRFM).1, mem_triArcs.mp (Finset.mem_inter.mp heP).1⟩⟩
    have hJin : J ∈ F.filter fun R => triHasArc D R e :=
      Finset.mem_filter.mpr ⟨hM.1.1 hJM, mem_triArcs.mp heJ⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hJin] at hle
    have := hcap e; omega
  -- 1. `G_all` has `Δ(G_all) ≤ 2` and is triangle-free.
  have hG_deg : ∀ R : B, (graphNbs G_all R).card ≤ 2 := by
    intro R
    have hproj_c : (proj R.1).card = 2 := by
      have hRnM : R.1 ∉ M := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp R.2).1).1).2
      rw [card_inter_inactiveSup_eq_card_inactive_contacts hM.1 hRnM]
      exact (Finset.mem_filter.mp R.2).2
    have hsub : (graphNbs G_all R).image Subtype.val ⊆
        (proj R.1).biUnion fun e => ((ii2Rows D F M).filter fun R' => e ∈ proj R').erase R.1 := by
      intro R' hR'
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR'
      obtain ⟨hne, hnd⟩ := mem_graphNbs.mp hQ
      obtain ⟨e, heR, heQ⟩ := Finset.not_disjoint_iff.mp hnd
      exact Finset.mem_biUnion.mpr ⟨e, heR, Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm),
        Finset.mem_filter.mpr ⟨Q.2, heQ⟩⟩⟩
    calc (graphNbs G_all R).card
        = ((graphNbs G_all R).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ ((proj R.1).biUnion fun e => ((ii2Rows D F M).filter fun R' => e ∈ proj R').erase R.1).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ e ∈ proj R.1, (((ii2Rows D F M).filter fun R' => e ∈ proj R').erase R.1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ proj R.1, 1 := Finset.sum_le_sum fun e he => by
          have hRin : R.1 ∈ (ii2Rows D F M).filter fun R' => e ∈ proj R' :=
            Finset.mem_filter.mpr ⟨R.2, he⟩
          rw [Finset.card_erase_of_mem hRin]
          have := hmult_ii2 e (Finset.mem_inter.mp he).2; omega
      _ = 2 := by simp [hproj_c]
  have hG_tf : G_all.CliqueFree 3 := by
    intro s hs
    obtain ⟨R₁, R₂, R₃, h12, h13, h23, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    obtain ⟨e12, h12_1, h12_2⟩ := Finset.not_disjoint_iff.mp h12.2
    obtain ⟨e13, h13_1, h13_3⟩ := Finset.not_disjoint_iff.mp h13.2
    obtain ⟨e23, h23_2, h23_3⟩ := Finset.not_disjoint_iff.mp h23.2
    have hno_eq : ∀ {e : Arc D}, e ∈ proj R₁.1 → e ∈ proj R₂.1 → e ∈ proj R₃.1 → False := by
      intro e h1 h2 h3
      have heSup : e ∈ Sup := (Finset.mem_inter.mp h1).2
      have hsub3 : ({R₁.1, R₂.1, R₃.1} : Finset (DirTri D)) ⊆ (ii2Rows D F M).filter fun R => e ∈ proj R := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨R₁.2, h1⟩
        · exact Finset.mem_filter.mpr ⟨R₂.2, h2⟩
        · exact Finset.mem_filter.mpr ⟨R₃.2, h3⟩
      have hc3 : ({R₁.1, R₂.1, R₃.1} : Finset (DirTri D)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [Subtype.ext_iff.not.mp h12.1, Subtype.ext_iff.not.mp h13.1]),
          Finset.card_pair (Subtype.ext_iff.not.mp h23.1)]
      have hle := (Finset.card_le_card hsub3).trans (hmult_ii2 e heSup)
      omega
    have he1 : e12 ≠ e13 := fun h => hno_eq h12_1 h12_2 (h ▸ h13_3)
    have he2 : e12 ≠ e23 := fun h => hno_eq h12_1 h12_2 (h ▸ h23_3)
    have he3 : e13 ≠ e23 := fun h => hno_eq h13_1 (h ▸ h23_2) h13_3
    exact h12.1 (Subtype.ext (three_dirTri_eq_of_pairwise_distinct_arcs
      (mem_triArcs.mp (Finset.mem_inter.mp h12_1).1) (mem_triArcs.mp (Finset.mem_inter.mp h12_2).1)
      (mem_triArcs.mp (Finset.mem_inter.mp h13_1).1) (mem_triArcs.mp (Finset.mem_inter.mp h13_3).1)
      (mem_triArcs.mp (Finset.mem_inter.mp h23_2).1) (mem_triArcs.mp (Finset.mem_inter.mp h23_3).1)
      he1 he2 he3).1)
  -- 2. `2 * b - 3 * D_inact ≤ (graphEdges G_all).card`.
  have hE_ge : 2 * (ii2Rows D F M).card - 3 * (inactiveCenters D F M).card ≤ (graphEdges G_all).card := by
    let TwoArcs := Sup.filter fun e => ((ii2Rows D F M).filter fun R => e ∈ proj R).card = 2
    have hsum_deg : ∑ e ∈ Sup, ((ii2Rows D F M).filter fun R => e ∈ proj R).card = 2 * (ii2Rows D F M).card := by
      calc ∑ e ∈ Sup, ((ii2Rows D F M).filter fun R => e ∈ proj R).card
          = ∑ e ∈ Sup, ∑ R ∈ ii2Rows D F M, if e ∈ proj R then 1 else 0 :=
            Finset.sum_congr rfl fun e _ => Finset.card_filter _ _
        _ = ∑ R ∈ ii2Rows D F M, ∑ e ∈ Sup, if e ∈ proj R then 1 else 0 := Finset.sum_comm
        _ = ∑ R ∈ ii2Rows D F M, (proj R).card := Finset.sum_congr rfl fun R _ => by
            rw [← Finset.card_filter]; congr 1; ext e; simp [proj, and_comm]
        _ = ∑ _R ∈ ii2Rows D F M, 2 := Finset.sum_congr rfl fun R hR => by
            have hRnM : R ∉ M := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hR).1).1).2
            rw [card_inter_inactiveSup_eq_card_inactive_contacts hM.1 hRnM]
            exact (Finset.mem_filter.mp hR).2
        _ = 2 * (ii2Rows D F M).card := by simp [mul_comm]
    have h2b_le : 2 * (ii2Rows D F M).card ≤ Sup.card + TwoArcs.card := by
      calc 2 * (ii2Rows D F M).card
          = ∑ e ∈ Sup, ((ii2Rows D F M).filter fun R => e ∈ proj R).card := hsum_deg.symm
        _ ≤ ∑ e ∈ Sup, (1 + if ((ii2Rows D F M).filter fun R => e ∈ proj R).card = 2 then 1 else 0) :=
            Finset.sum_le_sum fun e he => by have := hmult_ii2 e he; split_ifs <;> omega
        _ = Sup.card + TwoArcs.card := by
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
    have hTwo_le_E : TwoArcs.card ≤ (graphEdges G_all).card := by
      by_cases hemp : TwoArcs = ∅
      · simp [hemp]
      · have hex : ∀ e ∈ TwoArcs, ∃ p : B × B, p.1 ≠ p.2 ∧ e ∈ proj p.1.1 ∧ e ∈ proj p.2.1 := by
          intro e he
          obtain ⟨R₁, R₂, hne, heq⟩ := Finset.card_eq_two.mp (Finset.mem_filter.mp he).2
          have h1 := Finset.mem_filter.mp (heq ▸ Finset.mem_insert_self R₁ {R₂})
          have h2 := Finset.mem_filter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self R₂))
          exact ⟨(⟨R₁, h1.1⟩, ⟨R₂, h2.1⟩), fun h => hne (congrArg Subtype.val h), h1.2, h2.2⟩
        obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
        let defPair := (hex e₀ he₀).choose
        refine Finset.card_le_card_of_injOn
          (fun e => if h : e ∈ TwoArcs then s((hex e h).choose.1, (hex e h).choose.2)
            else s(defPair.1, defPair.2))
          (fun e he => by
            have he' : e ∈ TwoArcs := he
            simp only [he', ↓reduceDIte]
            have hs := (hex e he').choose_spec
            exact mem_graphEdges.mpr
              ⟨hs.1, Finset.not_disjoint_iff.mpr ⟨e, hs.2.1, hs.2.2⟩⟩)
          (fun e₁ h1 e₂ h2 heq => by
            have h1' : e₁ ∈ TwoArcs := h1
            have h2' : e₂ ∈ TwoArcs := h2
            simp only [h1', h2', ↓reduceDIte] at heq
            have hs1 := (hex e₁ h1').choose_spec
            have hs2 := (hex e₂ h2').choose_spec
            by_contra hne_e
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hA, hB⟩ | ⟨hA, hB⟩
            · have h2a : e₂ ∈ proj ((hex e₁ h1').choose.1).1 := hA.symm ▸ hs2.2.1
              have h2b : e₂ ∈ proj ((hex e₁ h1').choose.2).1 := hB.symm ▸ hs2.2.2
              exact hs1.1 (Subtype.ext (dirTri_unique_of_two_arcs_general hne_e
                (mem_triArcs.mp (Finset.mem_inter.mp hs1.2.1).1) (mem_triArcs.mp (Finset.mem_inter.mp h2a).1)
                (mem_triArcs.mp (Finset.mem_inter.mp hs1.2.2).1) (mem_triArcs.mp (Finset.mem_inter.mp h2b).1)))
            · have h2a : e₂ ∈ proj ((hex e₁ h1').choose.1).1 := hA.symm ▸ hs2.2.2
              have h2b : e₂ ∈ proj ((hex e₁ h1').choose.2).1 := hB.symm ▸ hs2.2.1
              exact hs1.1 (Subtype.ext (dirTri_unique_of_two_arcs_general hne_e
                (mem_triArcs.mp (Finset.mem_inter.mp hs1.2.1).1) (mem_triArcs.mp (Finset.mem_inter.mp h2a).1)
                (mem_triArcs.mp (Finset.mem_inter.mp hs1.2.2).1) (mem_triArcs.mp (Finset.mem_inter.mp h2b).1))))
    have hSup_c : Sup.card = 3 * (inactiveCenters D F M).card := inactiveSup_card hM.1
    omega
  -- 3. For each vertex order `σ`, define surviving forward requests and surviving graph `G_σ`.
  let isFwd (σ : V ≃ Fin n) (R : DirTri D) : Prop := ∀ e ∈ proj R, σ e.1.1 < σ e.1.2
  let fwdReq (σ : V ≃ Fin n) : Finset (DirTri D) := (ii2Rows D F M).filter (isFwd σ)
  let G_sig (σ : V ≃ Fin n) : SimpleGraph B :=
    { Adj := fun R₁ R₂ => G_all.Adj R₁ R₂ ∧ isFwd σ R₁.1 ∧ isFwd σ R₂.1
      symm := ⟨fun _ _ ⟨h, h1, h2⟩ => ⟨h.symm, h2, h1⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ => G_all.loopless.irrefl _ h⟩ }
  -- For each `σ`, `60 * tauSel ≤ 60 * (A + t + f) + 60 * |backFree σ| + 60 * |fwdReq σ| - 24 * |E(G_sig σ)|`.
  have hdet : ∀ σ : V ≃ Fin n,
      60 * tauSel D F + 24 * (graphEdges (G_sig σ)).card ≤
        60 * (activeCenters D F M).card + 60 * (residualRows D F M).card +
        60 * L.card + 60 * (FreeArcs.filter fun e => σ e.1.2 < σ e.1.1).card +
        60 * (fwdReq σ).card := by
    intro σ
    have hdeg_s : ∀ R : B, (graphNbs (G_sig σ) R).card ≤ 2 := fun R =>
      (Finset.card_le_card fun Q hQ => mem_graphNbs.mpr ((mem_graphNbs (G := G_sig σ)).mp hQ).1).trans (hG_deg R)
    have htf_s : (G_sig σ).CliqueFree 3 := fun s hs =>
      hG_tf s ⟨fun x hx y hy hxy => (hs.1 hx hy hxy).1, hs.2⟩
    obtain ⟨M_s, hMs_e, hMs_d, hMs_sz⟩ :=
      exists_matching_two_fifths_of_maxDeg_le_two_triangleFree (Fintype.card B) (G_sig σ) rfl hdeg_s htf_s
    let pickArc : DirTri D → Arc D := fun R => ⟨(R.1.1, R.1.2.1), R.2.1⟩
    let backFree := FreeArcs.filter fun e => σ e.1.2 < σ e.1.1
    let matchedV : Finset B := Finset.univ.filter fun R : B => ∃ e ∈ M_s, R ∈ e
    have hmatched_card : matchedV.card = 2 * M_s.card := by
      have hbi : matchedV = M_s.biUnion (fun e => Finset.univ.filter fun R : B => R ∈ e) := by
        ext R; simp [matchedV]
      rw [hbi, Finset.card_biUnion (fun e₁ h1 e₂ h2 hne => Finset.disjoint_left.mpr fun R hR1 hR2 =>
        hMs_d e₁ h1 e₂ h2 hne R ⟨(Finset.mem_filter.mp hR1).2, (Finset.mem_filter.mp hR2).2⟩)]
      calc ∑ e ∈ M_s, (Finset.univ.filter fun R : B => R ∈ e).card
          = ∑ _e ∈ M_s, 2 := Finset.sum_congr rfl fun e he => by
              induction e using Sym2.ind with
              | _ x y =>
                have hxy : x ≠ y := (G_sig σ).ne_of_adj (mem_graphEdges.mp (hMs_e _ he))
                have hset : (Finset.univ.filter fun R : B => R ∈ s(x, y)) = {x, y} := by
                  ext R; simp [Sym2.mem_iff]
                rw [hset, Finset.card_pair hxy]
        _ = 2 * M_s.card := by simp [mul_comm]
    have hmatched_fwd : matchedV.image Subtype.val ⊆ fwdReq σ := by
      intro R hR
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
      obtain ⟨e, heMs, hQe⟩ := (Finset.mem_filter.mp hQ).2
      induction e using Sym2.ind with
      | _ x y =>
        have hadj := mem_graphEdges.mp (hMs_e _ heMs)
        rcases Sym2.mem_iff.mp hQe with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Q.2, hadj.2.1⟩
        · exact Finset.mem_filter.mpr ⟨Q.2, hadj.2.2⟩
    let sharedOf (e : Sym2 B) (he : e ∈ M_s) : Arc D :=
      (show ∃ a : Arc D, ∀ R : B, R ∈ e → triHasArc D R.1 a by
        induction e using Sym2.ind with
        | _ x y =>
          have hadj := (mem_graphEdges.mp (hMs_e _ he)).1
          obtain ⟨a, ha1, ha2⟩ := Finset.not_disjoint_iff.mp hadj.2
          refine ⟨a, fun R hR => ?_⟩
          rcases Sym2.mem_iff.mp hR with rfl | rfl
          · exact mem_triArcs.mp (Finset.mem_inter.mp ha1).1
          · exact mem_triArcs.mp (Finset.mem_inter.mp ha2).1).choose
    have hshared_spec : ∀ (e : Sym2 B) (he : e ∈ M_s) (R : B), R ∈ e → triHasArc D R.1 (sharedOf e he) :=
      fun e he => (show ∃ a : Arc D, ∀ R : B, R ∈ e → triHasArc D R.1 a by
        induction e using Sym2.ind with
        | _ x y =>
          have hadj := (mem_graphEdges.mp (hMs_e _ he)).1
          obtain ⟨a, ha1, ha2⟩ := Finset.not_disjoint_iff.mp hadj.2
          refine ⟨a, fun R hR => ?_⟩
          rcases Sym2.mem_iff.mp hR with rfl | rfl
          · exact mem_triArcs.mp (Finset.mem_inter.mp ha1).1
          · exact mem_triArcs.mp (Finset.mem_inter.mp ha2).1).choose_spec
    let M_arcs : Finset (Arc D) := M_s.attach.image fun e => sharedOf e.1 e.2
    let unmFwd : Finset (DirTri D) := fwdReq σ \ matchedV.image Subtype.val
    let C : Finset (Arc D) :=
      anchorsOnly D F M ∪ (residualRows D F M).image pickArc ∪ L ∪ backFree ∪ M_arcs ∪ unmFwd.image pickArc
    have hC_cov : IsTriCover D F C := by
      intro R hRF
      have hhit_bwd : (∃ e ∈ triArcs D R ∩ Sup, σ e.1.2 < σ e.1.1) → ∃ e ∈ C, triHasArc D R e := by
        rintro ⟨e, heI, hlt⟩
        obtain ⟨heR, heSup⟩ := Finset.mem_inter.mp heI
        by_cases heL : e ∈ L
        · exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_right _ heL))), mem_triArcs.mp heR⟩
        · exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨heSup, heL⟩, hlt⟩))), mem_triArcs.mp heR⟩
      by_cases hRM : R ∈ M
      · by_cases hact : (privComps D F M R).Nonempty
        · have hRa : R ∈ activeCenters D F M := Finset.mem_filter.mpr ⟨hRM, hact⟩
          exact ⟨anchorArc D F M R, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hRa))))),
            (anchorArc_spec hM hRa).1⟩
        · have hRi : R ∈ inactiveCenters D F M := Finset.mem_filter.mpr ⟨hRM, hact⟩
          obtain ⟨e, heR, hlt⟩ := (dirTri_has_fwd_and_bwd D σ R).2
          exact hhit_bwd ⟨e, Finset.mem_inter.mpr ⟨heR, Finset.mem_biUnion.mpr ⟨R, hRi, heR⟩⟩, hlt⟩
      · by_cases hhitA : ¬ Disjoint (triArcs D R) (anchorsOnly D F M)
        · obtain ⟨e, heR, heA⟩ := Finset.not_disjoint_iff.mp hhitA
          exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_union_left _ heA)))), mem_triArcs.mp heR⟩
        · push Not at hhitA
          have hRa : R ∈ afterAnchors D F M := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hRF, hRM⟩, hhitA⟩
          set k := (contacts D M R ∩ inactiveCenters D F M).card
          by_cases hk0 : k = 0
          · have hRres : R ∈ residualRows D F M := by
              rw [residualRows_eq_afterAnchors_zero_inactive hM]; exact Finset.mem_filter.mpr ⟨hRa, hk0⟩
            exact ⟨pickArc R, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hRres))))), Or.inl rfl⟩
          · by_cases hk1 : k = 1
            · obtain ⟨e, heL, heR⟩ := iaRows_hit_by_forced (Finset.mem_filter.mpr ⟨hRa, hk1⟩)
              exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ heL))), heR⟩
            · by_cases hk2 : k = 2
              · have hRii2 : R ∈ ii2Rows D F M := Finset.mem_filter.mpr ⟨hRa, hk2⟩
                by_cases hfwd : isFwd σ R
                · have hRfwd : R ∈ fwdReq σ := Finset.mem_filter.mpr ⟨hRii2, hfwd⟩
                  by_cases hm : R ∈ matchedV.image Subtype.val
                  · obtain ⟨Q, hQ, hQR⟩ := Finset.mem_image.mp hm
                    obtain ⟨e, heMs, hQe⟩ := (Finset.mem_filter.mp hQ).2
                    exact ⟨sharedOf e heMs, Finset.mem_union_left _ (Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨⟨e, heMs⟩, Finset.mem_attach _ _, rfl⟩)),
                      hQR ▸ hshared_spec e heMs Q hQe⟩
                  · exact ⟨pickArc R, Finset.mem_union_right _
                      (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hRfwd, hm⟩)), Or.inl rfl⟩
                · dsimp only [isFwd] at hfwd
                  push Not at hfwd
                  obtain ⟨e, heP, hge⟩ := hfwd
                  have hne_ep : e.1.1 ≠ e.1.2 := fun h => D.loopless _ (h ▸ e.2)
                  have hlt : σ e.1.2 < σ e.1.1 := lt_of_le_of_ne hge (fun h => hne_ep (σ.injective h).symm)
                  exact hhit_bwd ⟨e, heP, hlt⟩
              · have hk3 : k = 3 := by
                  have hle3 : k ≤ 3 :=
                    (Finset.card_le_card Finset.inter_subset_left).trans (contacts_card_le_three hM.1 R)
                  omega
                have hproj3 : (proj R).card = 3 := by
                  dsimp only [proj, Sup, k] at hk3 ⊢
                  rw [card_inter_inactiveSup_eq_card_inactive_contacts hM.1 hRM, hk3]
                have heq_all : proj R = triArcs D R :=
                  Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [hproj3, triArcs_card R])
                obtain ⟨e, heR, hlt⟩ := (dirTri_has_fwd_and_bwd D σ R).2
                have heP : e ∈ proj R := heq_all.symm ▸ heR
                exact hhit_bwd ⟨e, heP, hlt⟩
    have hMarcs : M_arcs.card ≤ M_s.card := Finset.card_image_le.trans (by simp)
    have hunm_card : unmFwd.card = (fwdReq σ).card - 2 * M_s.card := by
      dsimp only [unmFwd]
      rw [Finset.card_sdiff_of_subset hmatched_fwd,
        Finset.card_image_of_injective _ Subtype.val_injective, hmatched_card]
    have h2M_le : 2 * M_s.card ≤ (fwdReq σ).card := by
      have := Finset.card_le_card hmatched_fwd
      rwa [Finset.card_image_of_injective _ Subtype.val_injective, hmatched_card] at this
    have hC_card : C.card ≤ (activeCenters D F M).card + (residualRows D F M).card +
        L.card + backFree.card + ((fwdReq σ).card - M_s.card) := by
      have h1 : C.card ≤ (anchorsOnly D F M ∪ (residualRows D F M).image pickArc ∪ L ∪ backFree ∪ M_arcs).card +
          (unmFwd.image pickArc).card := Finset.card_union_le _ _
      have h2 := Finset.card_union_le (anchorsOnly D F M ∪ (residualRows D F M).image pickArc ∪ L ∪ backFree) M_arcs
      have h3 := Finset.card_union_le (anchorsOnly D F M ∪ (residualRows D F M).image pickArc ∪ L) backFree
      have h4 := Finset.card_union_le (anchorsOnly D F M ∪ (residualRows D F M).image pickArc) L
      have h5 := Finset.card_union_le (anchorsOnly D F M) ((residualRows D F M).image pickArc)
      have ha1 : (anchorsOnly D F M).card ≤ (activeCenters D F M).card := Finset.card_image_le
      have ha2 : ((residualRows D F M).image pickArc).card ≤ (residualRows D F M).card := Finset.card_image_le
      have ha3 : (unmFwd.image pickArc).card ≤ unmFwd.card := Finset.card_image_le
      omega
    have htau_le := (tauSel_le_card hC_cov).trans hC_card
    dsimp only [backFree] at htau_le
    omega
  -- 4. For each edge `e ∈ graphEdges G_all`, `24 * |{σ | e ∈ graphEdges (G_sig σ)}| ≥ |V|!`.
  have hperEdge : ∀ e ∈ graphEdges G_all,
      Fintype.card (V ≃ Fin n) ≤
      24 * (Finset.univ.filter fun σ : V ≃ Fin n => e ∈ graphEdges (G_sig σ)).card := by
    intro e he
    induction e using Sym2.ind with
    | _ R₁ R₂ =>
      have hadj : G_all.Adj R₁ R₂ := mem_graphEdges.mp he
      obtain ⟨e₀, he0_1, he0_2⟩ := Finset.not_disjoint_iff.mp hadj.2
      have hR1ne2 : R₁.1 ≠ R₂.1 := fun h => hadj.1 (Subtype.ext h)
      have hc1 : (proj R₁.1).card = 2 := by
        have hRnM : R₁.1 ∉ M := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp R₁.2).1).1).2
        rw [card_inter_inactiveSup_eq_card_inactive_contacts hM.1 hRnM]; exact (Finset.mem_filter.mp R₁.2).2
      have hc2 : (proj R₂.1).card = 2 := by
        have hRnM : R₂.1 ∉ M := (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp R₂.2).1).1).2
        rw [card_inter_inactiveSup_eq_card_inactive_contacts hM.1 hRnM]; exact (Finset.mem_filter.mp R₂.2).2
      obtain ⟨e₁, he1eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem he0_1, hc1])
      obtain ⟨e₂, he2eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem he0_2, hc2])
      have hproj1 : proj R₁.1 = {e₀, e₁} := by
        have := Finset.insert_erase he0_1; rw [he1eq] at this; exact this.symm
      have hproj2 : proj R₂.1 = {e₀, e₂} := by
        have := Finset.insert_erase he0_2; rw [he2eq] at this; exact this.symm
      have he1_ne0 : e₁ ≠ e₀ := (Finset.mem_erase.mp (he1eq ▸ Finset.mem_singleton_self e₁)).1
      have he2_ne0 : e₂ ≠ e₀ := (Finset.mem_erase.mp (he2eq ▸ Finset.mem_singleton_self e₂)).1
      have he1_R1 : triHasArc D R₁.1 e₁ :=
        mem_triArcs.mp (Finset.mem_inter.mp (show e₁ ∈ proj R₁.1 by rw [hproj1]; simp)).1
      have he2_R2 : triHasArc D R₂.1 e₂ :=
        mem_triArcs.mp (Finset.mem_inter.mp (show e₂ ∈ proj R₂.1 by rw [hproj2]; simp)).1
      rcases e₀ with ⟨⟨u, v⟩, huv⟩
      obtain ⟨x, huv_ne, hvx_ne, hxu_ne, _, _, hR1_arcs⟩ :=
        dirTri_third_vertex (mem_triArcs.mp (Finset.mem_inter.mp he0_1).1)
      obtain ⟨y, _, hvy_ne, hyu_ne, _, _, hR2_arcs⟩ :=
        dirTri_third_vertex (mem_triArcs.mp (Finset.mem_inter.mp he0_2).1)
      have hxy_ne : x ≠ y := fun h => hR1ne2 (dirTri_eq_of_triHasArc_iff fun a => by rw [hR1_arcs, hR2_arcs, h])
      have he1_cases : e₁.1 = (v, x) ∨ e₁.1 = (x, u) := by
        rcases (hR1_arcs e₁).mp he1_R1 with h | h | h
        · exact (he1_ne0 (Subtype.ext h)).elim
        · exact Or.inl h
        · exact Or.inr h
      have he2_cases : e₂.1 = (v, y) ∨ e₂.1 = (y, u) := by
        rcases (hR2_arcs e₂).mp he2_R2 with h | h | h
        · exact (he2_ne0 (Subtype.ext h)).elim
        · exact Or.inl h
        · exact Or.inr h
      have hsub_quad : ∀ (a b c d : V),
          a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
          (∀ σ : V ≃ Fin n, σ a < σ b → σ b < σ c → σ c < σ d →
            σ u < σ v ∧ σ e₁.1.1 < σ e₁.1.2 ∧ σ e₂.1.1 < σ e₂.1.2) →
          Fintype.card (V ≃ Fin n) ≤
            24 * (Finset.univ.filter fun σ : V ≃ Fin n => s(R₁, R₂) ∈ graphEdges (G_sig σ)).card := by
        intro a b c d h1 h2 h3 h4 h5 h6 himp
        rw [← card_equiv_lt_quad h1 h2 h3 h4 h5 h6]
        refine Nat.mul_le_mul_left 24 (Finset.card_le_card fun σ hσ => ?_)
        obtain ⟨h1', h2', h3'⟩ := (Finset.mem_filter.mp hσ).2
        obtain ⟨huv', he1', he2'⟩ := himp σ h1' h2' h3'
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_graphEdges.mpr ⟨hadj, ?_, ?_⟩⟩
        · intro a' ha'; rw [hproj1] at ha'; rcases Finset.mem_insert.mp ha' with rfl | ha'
          · exact huv'
          · rw [Finset.mem_singleton.mp ha']; exact he1'
        · intro a' ha'; rw [hproj2] at ha'; rcases Finset.mem_insert.mp ha' with rfl | ha'
          · exact huv'
          · rw [Finset.mem_singleton.mp ha']; exact he2'
      rcases he1_cases with h1 | h1 <;> rcases he2_cases with h2 | h2
      · exact hsub_quad u v x y huv_ne hxu_ne.symm hyu_ne.symm hvx_ne hvy_ne hxy_ne fun σ a1 a2 a3 => by
          rw [h1, h2]; exact ⟨a1, a2, a2.trans a3⟩
      · exact hsub_quad y u v x hyu_ne hvy_ne.symm hxy_ne.symm huv_ne hxu_ne.symm hvx_ne fun σ a1 a2 a3 => by
          rw [h1, h2]; exact ⟨a2, a3, a1⟩
      · exact hsub_quad x u v y hxu_ne hvx_ne.symm hxy_ne huv_ne hyu_ne.symm hvy_ne fun σ a1 a2 a3 => by
          rw [h1, h2]; exact ⟨a2, a1, a3⟩
      · exact hsub_quad x y u v hxy_ne hxu_ne hvx_ne.symm hyu_ne hvy_ne.symm huv_ne fun σ a1 a2 a3 => by
          rw [h1, h2]; exact ⟨a3, a1.trans a2, a2⟩
  -- 5. Sum `hdet` over all `σ : V ≃ Fin n`!
  have hsum_det := Finset.sum_le_sum (s := (Finset.univ : Finset (V ≃ Fin n))) fun σ _ => hdet σ
  -- Evaluate each sum on LHS & RHS:
  have hsum_edges : (graphEdges G_all).card * Fintype.card (V ≃ Fin n) ≤
      24 * ∑ σ : V ≃ Fin n, (graphEdges (G_sig σ)).card := by
    calc (graphEdges G_all).card * Fintype.card (V ≃ Fin n)
        = ∑ _e ∈ graphEdges G_all, Fintype.card (V ≃ Fin n) := by simp
      _ ≤ ∑ e ∈ graphEdges G_all,
            24 * (Finset.univ.filter fun σ : V ≃ Fin n => e ∈ graphEdges (G_sig σ)).card :=
          Finset.sum_le_sum hperEdge
      _ = 24 * ∑ e ∈ graphEdges G_all, ∑ σ : V ≃ Fin n, if e ∈ graphEdges (G_sig σ) then 1 else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.card_filter]; congr 1
          exact Finset.sum_congr rfl fun σ _ => by by_cases h : e ∈ graphEdges (G_sig σ) <;> simp [h]
      _ = 24 * ∑ σ : V ≃ Fin n, ∑ e ∈ graphEdges G_all, if e ∈ graphEdges (G_sig σ) then 1 else 0 := by
          rw [Finset.sum_comm]
      _ = 24 * ∑ σ : V ≃ Fin n, (graphEdges (G_sig σ)).card := by
          congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
          have hcf : (∑ e ∈ graphEdges G_all, if e ∈ graphEdges (G_sig σ) then 1 else 0) =
              ((graphEdges G_all).filter fun e => e ∈ graphEdges (G_sig σ)).card := by
            rw [Finset.card_filter]
            exact Finset.sum_congr rfl fun e _ => by by_cases h : e ∈ graphEdges (G_sig σ) <;> simp [h]
          rw [hcf]
          congr 1; ext e
          induction e using Sym2.ind with
          | _ x y =>
            simp only [Finset.mem_filter, mem_graphEdges]
            exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
  have hsum_back : 2 * ∑ σ : V ≃ Fin n, (FreeArcs.filter fun e => σ e.1.2 < σ e.1.1).card =
      FreeArcs.card * Fintype.card (V ≃ Fin n) := by
    calc 2 * ∑ σ : V ≃ Fin n, (FreeArcs.filter fun e => σ e.1.2 < σ e.1.1).card
        = 2 * ∑ σ : V ≃ Fin n, ∑ e ∈ FreeArcs, if σ e.1.2 < σ e.1.1 then 1 else 0 := by
          congr 1; exact Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
      _ = 2 * ∑ e ∈ FreeArcs, ∑ σ : V ≃ Fin n, if σ e.1.2 < σ e.1.1 then 1 else 0 := by rw [Finset.sum_comm]
      _ = ∑ e ∈ FreeArcs, 2 * (Finset.univ.filter fun σ : V ≃ Fin n => σ e.1.2 < σ e.1.1).card := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.card_filter]
      _ = ∑ _e ∈ FreeArcs, Fintype.card (V ≃ Fin n) :=
          Finset.sum_congr rfl fun e _ =>
            card_equiv_lt_pair (Ne.symm fun h : e.1.1 = e.1.2 => D.loopless _ (h ▸ e.2))
      _ = FreeArcs.card * Fintype.card (V ≃ Fin n) := by simp
  have hsum_fwd : 6 * ∑ σ : V ≃ Fin n, (fwdReq σ).card =
      (ii2Rows D F M).card * Fintype.card (V ≃ Fin n) := by
    calc 6 * ∑ σ : V ≃ Fin n, (fwdReq σ).card
        = 6 * ∑ σ : V ≃ Fin n, ∑ R ∈ ii2Rows D F M, if isFwd σ R then 1 else 0 := by
          congr 1; exact Finset.sum_congr rfl fun _ _ => Finset.card_filter _ _
      _ = 6 * ∑ R ∈ ii2Rows D F M, ∑ σ : V ≃ Fin n, if isFwd σ R then 1 else 0 := by rw [Finset.sum_comm]
      _ = ∑ R ∈ ii2Rows D F M, 6 * (Finset.univ.filter fun σ : V ≃ Fin n => isFwd σ R).card := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by rw [Finset.card_filter]
      _ = ∑ _R ∈ ii2Rows D F M, Fintype.card (V ≃ Fin n) := by
          refine Finset.sum_congr rfl fun R hR => ?_
          obtain ⟨a, b, c, hab, hbc, hab_ne, hbc_ne, hac_ne, hset⟩ := ii2Row_proj_directed_path hM.1 hR
          have hf_eq : (Finset.univ.filter fun σ : V ≃ Fin n => isFwd σ R) =
              Finset.univ.filter fun σ : V ≃ Fin n => σ a < σ b ∧ σ b < σ c := by
            ext σ
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            dsimp only [isFwd, proj, Sup]
            rw [hset]
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => ⟨h _ (Or.inl rfl), h _ (Or.inr rfl)⟩,
              fun ⟨h1, h2⟩ e he => by rcases he with rfl | rfl; exact h1; exact h2⟩
          rw [hf_eq]; exact card_equiv_lt_triple hab_ne hbc_ne hac_ne
      _ = (ii2Rows D F M).card * Fintype.card (V ≃ Fin n) := by simp
  have hFree_c : FreeArcs.card + L.card = 3 * (inactiveCenters D F M).card := by
    rw [Finset.card_sdiff_add_card_eq_card (forcedInactiveArcs_subset_inactiveSup D F M), inactiveSup_card hM.1]
  have hpos : 0 < Fintype.card (V ≃ Fin n) := by
    have : Nonempty (V ≃ Fin n) := ⟨Fintype.equivFin V⟩
    exact Fintype.card_pos
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    ← Finset.mul_sum] at hsum_det
  have h1 : 60 * tauSel D F + (2 * (ii2Rows D F M).card - 3 * (inactiveCenters D F M).card) ≤
      60 * (activeCenters D F M).card + 60 * (residualRows D F M).card +
      90 * (inactiveCenters D F M).card + 30 * (forcedInactiveArcs D F M).card +
      10 * (ii2Rows D F M).card := by
    have hmul : Fintype.card (V ≃ Fin n) * (60 * tauSel D F +
          (2 * (ii2Rows D F M).card - 3 * (inactiveCenters D F M).card)) ≤
        Fintype.card (V ≃ Fin n) * (60 * (activeCenters D F M).card + 60 * (residualRows D F M).card +
          90 * (inactiveCenters D F M).card + 30 * L.card + 10 * (ii2Rows D F M).card) := by
      have hEdge_mul : (2 * (ii2Rows D F M).card - 3 * (inactiveCenters D F M).card) *
            Fintype.card (V ≃ Fin n) ≤ 24 * ∑ σ : V ≃ Fin n, (graphEdges (G_sig σ)).card :=
        (Nat.mul_le_mul_right _ hE_ge).trans hsum_edges
      have hback60 : 60 * ∑ σ : V ≃ Fin n, (FreeArcs.filter fun e => σ e.1.2 < σ e.1.1).card =
          30 * FreeArcs.card * Fintype.card (V ≃ Fin n) := by
        have := congrArg (30 * ·) hsum_back; linarith
      have hfwd60 : 60 * ∑ σ : V ≃ Fin n, (fwdReq σ).card =
          10 * (ii2Rows D F M).card * Fintype.card (V ≃ Fin n) := by
        have := congrArg (10 * ·) hsum_fwd; linarith
      nlinarith
    exact Nat.le_of_mul_le_mul_left hmul hpos
  have h2bf := capThree_two_b_add_f_le_six_D hM.1 hcap
  refine ⟨h1, ?_⟩
  omega

/-- Subfamily `F₀` of rows avoiding every active center (`N_M(R) ⊆ inactiveCenters D F M`). -/
noncomputable def inactiveOnlySubfamily (D : Digraph V) (F M : Finset (DirTri D)) :
    Finset (DirTri D) :=
  F.filter fun R => contacts D M R ⊆ inactiveCenters D F M

/-- **Inactive Subfamily Recursion Bound (Astra #127 §2.3):**
1. For any maximum packing `M` (`M.card = nuSel D F`), `nuSel D F₀ = D_inact`.
2. For any locally 1-exchange-maximal packing `M`, `tauSel D F ≤ A + t + tauSel D F₀ + f + b_m`. -/
theorem inactive_subfamily_recursion_bound {D : Digraph V} {F M : Finset (DirTri D)}
    (hM : IsLocallyExchangeMax D F M 1) :
    (M.card = nuSel D F → nuSel D (inactiveOnlySubfamily D F M) = (inactiveCenters D F M).card) ∧
    tauSel D F ≤
      (activeCenters D F M).card + (residualRows D F M).card +
      tauSel D (inactiveOnlySubfamily D F M) + (forcedInactiveArcs D F M).card +
      (mixedII2Rows D F M).card := by
  constructor
  · intro hmax
    apply le_antisymm
    · obtain ⟨P₀, hP₀, hP₀c⟩ := exists_max_triPacking D (inactiveOnlySubfamily D F M)
      have hdisj_AP : ∀ I ∈ activeCenters D F M, ∀ T ∈ P₀, Disjoint (triArcs D I) (triArcs D T) := by
        intro I hI T hT
        by_contra hnd
        have hIc : I ∈ contacts D M T :=
          mem_contacts.mpr ⟨(Finset.mem_filter.mp hI).1, fun hd => hnd hd.symm⟩
        have hIi : I ∈ inactiveCenters D F M := (Finset.mem_filter.mp (hP₀.1 hT)).2 hIc
        exact (Finset.mem_filter.mp hIi).2 (Finset.mem_filter.mp hI).2
      have hdisj_fin : Disjoint (activeCenters D F M) P₀ := Finset.disjoint_left.mpr fun I hI hIP => by
        obtain ⟨e, he⟩ := triArcs_nonempty I; exact Finset.disjoint_left.mp (hdisj_AP I hI I hIP) he he
      have hpack : IsTriPacking D F (activeCenters D F M ∪ P₀) := by
        refine ⟨Finset.union_subset ((Finset.filter_subset _ _).trans hM.1.1)
          (hP₀.1.trans (Finset.filter_subset _ _)), fun t₁ h1 t₂ h2 hne => ?_⟩
        rcases Finset.mem_union.mp h1 with h1' | h1' <;> rcases Finset.mem_union.mp h2 with h2' | h2'
        · exact hM.1.2 t₁ (Finset.mem_filter.mp h1').1 t₂ (Finset.mem_filter.mp h2').1 hne
        · exact hdisj_AP t₁ h1' t₂ h2'
        · exact (hdisj_AP t₂ h2' t₁ h1').symm
        · exact hP₀.2 t₁ h1' t₂ h2' hne
      have hle := card_le_nuSel hpack
      rw [Finset.card_union_of_disjoint hdisj_fin, hP₀c, ← hmax,
        ← activeCenters_add_inactiveCenters D F M] at hle
      omega
    · refine card_le_nuSel ⟨fun J hJ => ?_, fun t₁ h1 t₂ h2 hne =>
        hM.1.2 t₁ (Finset.mem_filter.mp h1).1 t₂ (Finset.mem_filter.mp h2).1 hne⟩
      have hJM := (Finset.mem_filter.mp hJ).1
      exact Finset.mem_filter.mpr ⟨hM.1.1 hJM, by
        rw [contacts_of_mem_packing hM.1 hJM, Finset.singleton_subset_iff]; exact hJ⟩
  · obtain ⟨C₀, hC₀, hC₀c⟩ := exists_min_triCover D (inactiveOnlySubfamily D F M)
    let pickArc : DirTri D → Arc D := fun R => ⟨(R.1.1, R.1.2.1), R.2.1⟩
    let C : Finset (Arc D) :=
      anchorsOnly D F M ∪ (residualRows D F M).image pickArc ∪ C₀ ∪
      forcedInactiveArcs D F M ∪ (mixedII2Rows D F M).image pickArc
    have hcov : IsTriCover D F C := by
      intro R hRF
      by_cases hF0 : R ∈ inactiveOnlySubfamily D F M
      · obtain ⟨e, heC, heR⟩ := hC₀ R hF0
        exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ heC)), heR⟩
      · have hact_con : (contacts D M R ∩ activeCenters D F M).Nonempty := by
          have hnsub : ¬ contacts D M R ⊆ inactiveCenters D F M := fun hsub =>
            hF0 (Finset.mem_filter.mpr ⟨hRF, hsub⟩)
          rw [Finset.not_subset] at hnsub
          obtain ⟨I, hIc, hInI⟩ := hnsub
          have hIM := (mem_contacts.mp hIc).1
          have hIa : I ∈ activeCenters D F M := by
            by_contra hna; exact hInI (Finset.mem_filter.mpr ⟨hIM, fun hne => hna (Finset.mem_filter.mpr ⟨hIM, hne⟩)⟩)
          exact ⟨I, Finset.mem_inter.mpr ⟨hIc, hIa⟩⟩
        by_cases hRM : R ∈ M
        · obtain ⟨I, hI⟩ := hact_con
          have hRI : I = R := Finset.mem_singleton.mp (contacts_of_mem_packing hM.1 hRM ▸ (Finset.mem_inter.mp hI).1)
          have hRa : R ∈ activeCenters D F M := hRI ▸ (Finset.mem_inter.mp hI).2
          exact ⟨anchorArc D F M R, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hRa)))), (anchorArc_spec hM hRa).1⟩
        · by_cases hhitA : ¬ Disjoint (triArcs D R) (anchorsOnly D F M)
          · obtain ⟨e, heR, heA⟩ := Finset.not_disjoint_iff.mp hhitA
            exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ heA))), mem_triArcs.mp heR⟩
          · push Not at hhitA
            have hRa : R ∈ afterAnchors D F M := Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hRF, hRM⟩, hhitA⟩
            set k := (contacts D M R ∩ inactiveCenters D F M).card
            by_cases hk0 : k = 0
            · have hRres : R ∈ residualRows D F M := by
                rw [residualRows_eq_afterAnchors_zero_inactive hM]; exact Finset.mem_filter.mpr ⟨hRa, hk0⟩
              exact ⟨pickArc R, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hRres)))), Or.inl rfl⟩
            · by_cases hk1 : k = 1
              · obtain ⟨e, heL, heR⟩ := iaRows_hit_by_forced (Finset.mem_filter.mpr ⟨hRa, hk1⟩)
                exact ⟨e, Finset.mem_union_left _ (Finset.mem_union_right _ heL), heR⟩
              · have hk2 : k = 2 := by
                  have hsplit : (contacts D M R ∩ activeCenters D F M).card +
                      (contacts D M R ∩ inactiveCenters D F M).card ≤ (contacts D M R).card := by
                    rw [← Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun X h1 h2 => by
                      have h1' : X ∈ activeCenters D F M := (Finset.mem_inter.mp h1).2
                      have h2' : X ∈ inactiveCenters D F M := (Finset.mem_inter.mp h2).2
                      exact (Finset.mem_filter.mp h2').2 (Finset.mem_filter.mp h1').2)]
                    exact Finset.card_le_card (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
                  have hposA : 1 ≤ (contacts D M R ∩ activeCenters D F M).card := Finset.card_pos.mpr hact_con
                  have hle3 := contacts_card_le_three hM.1 R
                  omega
                have hRmix : R ∈ mixedII2Rows D F M :=
                  Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hRa, hk2⟩, hact_con⟩
                exact ⟨pickArc R, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hRmix), Or.inl rfl⟩
    have htau : tauSel D F ≤ C.card := tauSel_le_card hcov
    have h1 : C.card ≤ (anchorsOnly D F M ∪ (residualRows D F M).image pickArc ∪ C₀ ∪ forcedInactiveArcs D F M).card +
        ((mixedII2Rows D F M).image pickArc).card := Finset.card_union_le _ _
    have h2 := Finset.card_union_le (anchorsOnly D F M ∪ (residualRows D F M).image pickArc ∪ C₀) (forcedInactiveArcs D F M)
    have h3 := Finset.card_union_le (anchorsOnly D F M ∪ (residualRows D F M).image pickArc) C₀
    have h4 := Finset.card_union_le (anchorsOnly D F M) ((residualRows D F M).image pickArc)
    have ha1 : (anchorsOnly D F M).card ≤ (activeCenters D F M).card := Finset.card_image_le
    have ha2 : ((residualRows D F M).image pickArc).card ≤ (residualRows D F M).card := Finset.card_image_le
    have ha3 : ((mixedII2Rows D F M).image pickArc).card ≤ (mixedII2Rows D F M).card := Finset.card_image_le
    omega

end TargetInactiveCompression

end InactiveCompression

/-! ## Section 3: Exact Obstructions & Sharp Minimality Theorems (Astra #127 §§5–6) -/

section ObstructionsAndMinimality

/-! ### §5.1 Circulant 7-Vertex, 14-Arc, 7-Row `K₄`-Free Gap with Unavoidable Inactivity -/

/-- Decidable adjacency boolean for `c7Digraph`. -/
def c7AdjBool (i j : Fin 7) : Bool :=
  decide (j = i + 1 ∨ j = i + 5)

/-- The 7-vertex, 14-arc oriented circulant graph on `ℤ/7` with steps `+1` and `-2` (`+5`). -/
def c7Digraph : Digraph (Fin 7) where
  adj i j := c7AdjBool i j = true
  loopless i h := by fin_cases i <;> simp [c7AdjBool] at h

private lemma c7_adj_iff (i j : Fin 7) : c7Digraph.adj i j ↔ j = i + 1 ∨ j = i + 5 := by
  simp [c7Digraph, c7AdjBool]

private lemma c7_oriented : c7Digraph.IsOriented := by
  intro u v h1 h2
  have hchk : ∀ a b : Fin 7, ¬ (c7AdjBool a b = true ∧ c7AdjBool b a = true) := by decide
  exact hchk u v ⟨h1, h2⟩

private lemma c7_k4Free : K4Free c7Digraph := by
  intro s hs
  obtain ⟨hpair, hcard⟩ := hs
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  let s' : Finset (Fin 7) := (s.erase a).image fun x => x - a
  have hs'_card : s'.card = 3 := by
    rw [Finset.card_image_of_injective _ (fun x y h => sub_left_inj.mp h),
      Finset.card_erase_of_mem ha, hcard]
  have hs'_sub : ∀ x ∈ s', x = 1 ∨ x = 2 ∨ x = 5 ∨ x = 6 := by
    intro x hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hba, hbs⟩ := Finset.mem_erase.mp hb
    have hadj := hpair ha hbs hba.symm
    have hchk : ∀ u v : Fin 7, (c7AdjBool u v = true ∨ c7AdjBool v u = true) →
        v - u = 1 ∨ v - u = 2 ∨ v - u = 5 ∨ v - u = 6 := by decide
    exact hchk a b hadj
  have hs'_clique : ∀ x ∈ s', ∀ y ∈ s', x ≠ y →
      (c7AdjBool x y = true ∨ c7AdjBool y x = true) := by
    intro x hx y hy hxy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hy
    have hbc : b ≠ c := fun h => hxy (by rw [h])
    have hadj := hpair (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hc).2 hbc
    have hchk : ∀ u v w : Fin 7, (c7AdjBool v w = true ∨ c7AdjBool w v = true) →
        (c7AdjBool (v - u) (w - u) = true ∨ c7AdjBool (w - u) (v - u) = true) := by decide
    exact hchk a b c hadj
  have h15 : ¬ (c7AdjBool 1 5 = true ∨ c7AdjBool 5 1 = true) := by decide
  have h25 : ¬ (c7AdjBool 2 5 = true ∨ c7AdjBool 5 2 = true) := by decide
  have h26 : ¬ (c7AdjBool 2 6 = true ∨ c7AdjBool 6 2 = true) := by decide
  have hsub4 : s' ⊆ ({1, 2, 5, 6} : Finset (Fin 7)) := fun x hx => by
    simp only [Finset.mem_insert, Finset.mem_singleton]; exact hs'_sub x hx
  by_cases h2 : (2 : Fin 7) ∈ s'
  · have h5n : (5 : Fin 7) ∉ s' := fun h5 => h25 (hs'_clique 2 h2 5 h5 (by decide))
    have h6n : (6 : Fin 7) ∉ s' := fun h6 => h26 (hs'_clique 2 h2 6 h6 (by decide))
    have hsub2 : s' ⊆ ({1, 2} : Finset (Fin 7)) := fun x hx => by
      have := hsub4 hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (h5n hx).elim
      · exact (h6n hx).elim
    have := Finset.card_le_card hsub2
    rw [hs'_card] at this; norm_num at this
  · have hsub3 : s' ⊆ ({1, 5, 6} : Finset (Fin 7)) := fun x hx => by
      have := hsub4 hx; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact (h2 hx).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    have heq3 : s' = {1, 5, 6} := Finset.eq_of_subset_of_card_le hsub3 (by rw [hs'_card]; decide)
    exact h15 (hs'_clique 1 (heq3 ▸ by decide) 5 (heq3 ▸ by decide) (by decide))

private lemma c7_adj_step1 (i : Fin 7) : c7Digraph.adj i (i + 1) :=
  (c7_adj_iff i (i + 1)).mpr (Or.inl rfl)

private lemma c7_adj_step12 (i : Fin 7) : c7Digraph.adj (i + 1) (i + 2) :=
  (c7_adj_iff (i + 1) (i + 2)).mpr (Or.inl (by fin_cases i <;> decide))

private lemma c7_adj_step20 (i : Fin 7) : c7Digraph.adj (i + 2) i :=
  (c7_adj_iff (i + 2) i).mpr (Or.inr (by fin_cases i <;> decide))

/-- The `i`-th directed triangle `T_i = (i, i + 1, i + 2)` of `c7Digraph`. -/
noncomputable def c7Tri (i : Fin 7) : DirTri c7Digraph :=
  mkTri c7Digraph (c7_adj_step1 i) (c7_adj_step12 i) (c7_adj_step20 i)

private lemma c7Tri_triHasArc (i : Fin 7) (e : Arc c7Digraph) :
    triHasArc c7Digraph (c7Tri i) e ↔
      e.1 = (i, i + 1) ∨ e.1 = (i + 1, i + 2) ∨ e.1 = (i + 2, i) :=
  triHasArc_mkTri _ _ _ e

private lemma c7Tri_bijective : Function.Bijective c7Tri := by
  refine ⟨fun i j hij => ?_, fun T => ?_⟩
  · have h1 : triHasArc c7Digraph (c7Tri j) ⟨(i, i + 1), c7_adj_step1 i⟩ := by
      rw [← hij]; exact (c7Tri_triHasArc i _).mpr (Or.inl rfl)
    have h2 : triHasArc c7Digraph (c7Tri j) ⟨(i + 1, i + 2), c7_adj_step12 i⟩ := by
      rw [← hij]; exact (c7Tri_triHasArc i _).mpr (Or.inr (Or.inl rfl))
    rw [c7Tri_triHasArc] at h1 h2
    have hchk : ∀ a b : Fin 7,
        ((a, a + 1) = (b, b + 1) ∨ (a, a + 1) = (b + 1, b + 2) ∨ (a, a + 1) = (b + 2, b)) →
        ((a + 1, a + 2) = (b, b + 1) ∨ (a + 1, a + 2) = (b + 1, b + 2) ∨ (a + 1, a + 2) = (b + 2, b)) →
        a = b := by decide
    exact hchk i j h1 h2
  · rcases T with ⟨⟨a, b, c⟩, hab, hbc, hca, _, _⟩
    have hcls : ∀ x y z : Fin 7, c7AdjBool x y = true → c7AdjBool y z = true → c7AdjBool z x = true →
        ∃ i : Fin 7, ({x, y, z} : Finset (Fin 7)) = {i, i + 1, i + 2} := by decide
    obtain ⟨i, hi⟩ := hcls a b c hab hbc hca
    refine ⟨i, dirTri_eq_of_triVerts_eq c7_oriented ?_⟩
    unfold c7Tri
    rw [triVerts_mkTri, ← hi]; rfl

private lemma c7Tri_not_disjoint_iff (i j : Fin 7) :
    ¬ Disjoint (triArcs c7Digraph (c7Tri i)) (triArcs c7Digraph (c7Tri j)) ↔
      j = i ∨ j = i + 1 ∨ j = i + 6 := by
  rw [Finset.not_disjoint_iff]
  constructor
  · rintro ⟨e, h1, h2⟩
    rw [mem_triArcs, c7Tri_triHasArc] at h1 h2
    have hchk : ∀ (a b : Fin 7) (p : Fin 7 × Fin 7),
        (p = (a, a + 1) ∨ p = (a + 1, a + 2) ∨ p = (a + 2, a)) →
        (p = (b, b + 1) ∨ p = (b + 1, b + 2) ∨ p = (b + 2, b)) →
        b = a ∨ b = a + 1 ∨ b = a + 6 := by decide
    exact hchk i j e.1 h1 h2
  · intro h
    rcases h with rfl | rfl | rfl
    · exact ⟨⟨(j, j + 1), c7_adj_step1 j⟩,
        mem_triArcs.mpr ((c7Tri_triHasArc j _).mpr (Or.inl rfl)),
        mem_triArcs.mpr ((c7Tri_triHasArc j _).mpr (Or.inl rfl))⟩
    · exact ⟨⟨(i + 1, i + 2), c7_adj_step12 i⟩,
        mem_triArcs.mpr ((c7Tri_triHasArc i _).mpr (Or.inr (Or.inl rfl))),
        mem_triArcs.mpr ((c7Tri_triHasArc (i + 1) _).mpr (Or.inl (by fin_cases i <;> decide)))⟩
    · refine ⟨⟨(i, i + 1), c7_adj_step1 i⟩,
        mem_triArcs.mpr ((c7Tri_triHasArc i _).mpr (Or.inl rfl)),
        mem_triArcs.mpr ((c7Tri_triHasArc (i + 6) _).mpr (Or.inr (Or.inl ?_)))⟩
      fin_cases i <;> decide

/-- **Circulant 7-Vertex Gap & Unavoidable Inactivity (Astra #127 §5):**
On `ℤ/7` with steps `+1, -2`, `c7Digraph` is an oriented `K₄`-free digraph with `14` arcs, `7`
directed triangles, `ν = 3`, `τ = 4`, and EVERY maximum packing `M` has `A = 2`, `D = 1`, `t = 0`,
and `f = 2`, refuting both the 1-arc inactive rule and `2 * τ ≤ 2 * A + 2 * t + 3 * D`. -/
theorem c7_circulant_gap_and_unavoidable_inactivity :
    c7Digraph.IsOriented ∧ K4Free c7Digraph ∧
    Fintype.card (Arc c7Digraph) = 14 ∧ Fintype.card (DirTri c7Digraph) = 7 ∧
    nuC3 c7Digraph = 3 ∧ tauC3 c7Digraph = 4 ∧
    ∀ M : Finset (DirTri c7Digraph), IsTriPacking c7Digraph Finset.univ M → M.card = 3 →
      (activeCenters c7Digraph Finset.univ M).card = 2 ∧
      (inactiveCenters c7Digraph Finset.univ M).card = 1 ∧
      (residualRows c7Digraph Finset.univ M).card = 0 ∧
      (forcedInactiveArcs c7Digraph Finset.univ M).card = 2 ∧
      2 * (activeCenters c7Digraph Finset.univ M).card +
        2 * (residualRows c7Digraph Finset.univ M).card +
        3 * (inactiveCenters c7Digraph Finset.univ M).card < 2 * tauC3 c7Digraph := by
  have harc_card : Fintype.card (Arc c7Digraph) = 14 := by
    have heq : (Finset.univ : Finset (Arc c7Digraph)).image Subtype.val =
        (Finset.univ : Finset (Fin 7 × Fin 7)).filter fun p => c7AdjBool p.1 p.2 = true := by
      ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hp => ⟨⟨p, hp⟩, rfl⟩⟩
    calc Fintype.card (Arc c7Digraph)
        = ((Finset.univ : Finset (Arc c7Digraph)).image Subtype.val).card := by
            rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
      _ = ((Finset.univ : Finset (Fin 7 × Fin 7)).filter fun p => c7AdjBool p.1 p.2 = true).card := by rw [heq]
      _ = 14 := by decide
  have htri_card : Fintype.card (DirTri c7Digraph) = 7 :=
    calc Fintype.card (DirTri c7Digraph) = Fintype.card (Fin 7) := (Fintype.card_of_bijective c7Tri_bijective).symm
      _ = 7 := Fintype.card_fin 7
  have hnu_ge : 3 ≤ nuC3 c7Digraph := by
    rw [← nuSel_univ_eq_nuC3]
    let M0 : Finset (DirTri c7Digraph) := {c7Tri 0, c7Tri 2, c7Tri 4}
    have hM0_card : M0.card = 3 := by
      have h02 : c7Tri 0 ≠ c7Tri 2 := fun h => by have := c7Tri_bijective.1 h; revert this; decide
      have h04 : c7Tri 0 ≠ c7Tri 4 := fun h => by have := c7Tri_bijective.1 h; revert this; decide
      have h24 : c7Tri 2 ≠ c7Tri 4 := fun h => by have := c7Tri_bijective.1 h; revert this; decide
      rw [Finset.card_insert_of_notMem (by simp [h02, h04]), Finset.card_pair h24]
    have hM0_pack : IsTriPacking c7Digraph Finset.univ M0 := by
      refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
      simp only [M0, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl
      all_goals try exact (hne rfl).elim
      all_goals (by_contra hnd; rw [c7Tri_not_disjoint_iff] at hnd; revert hnd; decide)
    exact hM0_card ▸ card_le_nuSel hM0_pack
  have hnu_le : nuC3 c7Digraph ≤ 3 := by
    rw [← nuSel_univ_eq_nuC3]
    obtain ⟨M, hM, hMc⟩ := exists_max_triPacking c7Digraph Finset.univ
    let S : Finset (Fin 7) := Finset.univ.filter fun i => c7Tri i ∈ M
    have hSM : S.card = M.card := by
      have himg : S.image c7Tri = M := by
        ext T; simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hTM => by
          obtain ⟨i, rfl⟩ := c7Tri_bijective.2 T; exact ⟨i, hTM, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ c7Tri_bijective.1]
    have hdisj_sh : Disjoint S (S.image (· + 1)) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj2
      have hiM : c7Tri i ∈ M := (Finset.mem_filter.mp hi).2
      have hjM : c7Tri (i + 1) ∈ M := (Finset.mem_filter.mp hj1).2
      have hne : c7Tri i ≠ c7Tri (i + 1) := fun h => by
        have := c7Tri_bijective.1 h; fin_cases i <;> simp at this
      exact ((c7Tri_not_disjoint_iff i (i + 1)).mpr (Or.inr (Or.inl rfl))) (hM.2 _ hiM _ hjM hne)
    have hle7 : (S ∪ S.image (· + 1)).card ≤ 7 := Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj_sh,
      Finset.card_image_of_injective _ (fun x y (h : x + 1 = y + 1) => add_right_cancel h)] at hle7
    omega
  have hnu : nuC3 c7Digraph = 3 := le_antisymm hnu_le hnu_ge
  have htau_le : tauC3 c7Digraph ≤ 4 := by
    rw [← tauSel_univ_eq_tauC3]
    let e0 : Arc c7Digraph := ⟨(1, 2), c7_adj_step1 1⟩
    let e1 : Arc c7Digraph := ⟨(3, 4), c7_adj_step1 3⟩
    let e2 : Arc c7Digraph := ⟨(5, 6), c7_adj_step1 5⟩
    let e3 : Arc c7Digraph := ⟨(6, 0), c7_adj_step1 6⟩
    let C : Finset (Arc c7Digraph) := {e0, e1, e2, e3}
    have hcov : IsTriCover c7Digraph Finset.univ C := by
      intro T _
      obtain ⟨i, rfl⟩ := c7Tri_bijective.2 T
      fin_cases i
      · exact ⟨e0, by simp [C], (c7Tri_triHasArc 0 e0).mpr (Or.inr (Or.inl rfl))⟩
      · exact ⟨e0, by simp [C], (c7Tri_triHasArc 1 e0).mpr (Or.inl rfl)⟩
      · exact ⟨e1, by simp [C], (c7Tri_triHasArc 2 e1).mpr (Or.inr (Or.inl rfl))⟩
      · exact ⟨e1, by simp [C], (c7Tri_triHasArc 3 e1).mpr (Or.inl rfl)⟩
      · exact ⟨e2, by simp [C], (c7Tri_triHasArc 4 e2).mpr (Or.inr (Or.inl rfl))⟩
      · exact ⟨e2, by simp [C], (c7Tri_triHasArc 5 e2).mpr (Or.inl rfl)⟩
      · exact ⟨e3, by simp [C], (c7Tri_triHasArc 6 e3).mpr (Or.inl rfl)⟩
    have hC4 : C.card ≤ 4 :=
      (Finset.card_insert_le e0 {e1, e2, e3}).trans
        (Nat.add_le_add_right ((Finset.card_insert_le e1 {e2, e3}).trans
          (Nat.add_le_add_right ((Finset.card_insert_le e2 {e3}).trans (by simp)) 1)) 1)
    exact (tauSel_le_card hcov).trans hC4
  have htau_ge : 4 ≤ tauC3 c7Digraph := by
    rw [← tauSel_univ_eq_tauC3]
    obtain ⟨C, hC, hCc⟩ := exists_min_triCover c7Digraph Finset.univ
    have hcap2 : ∀ e : Arc c7Digraph, ((Finset.univ : Finset (DirTri c7Digraph)).filter fun T => triHasArc c7Digraph T e).card ≤ 2 := by
      intro e
      have himg : ((Finset.univ : Finset (Fin 7)).filter fun i =>
            e.1 = (i, i + 1) ∨ e.1 = (i + 1, i + 2) ∨ e.1 = (i + 2, i)).image c7Tri =
          (Finset.univ : Finset (DirTri c7Digraph)).filter fun T => triHasArc c7Digraph T e := by
        ext T; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ (c7Tri_triHasArc i e).mpr hi,
          fun hT => by obtain ⟨i, rfl⟩ := c7Tri_bijective.2 T; exact ⟨i, (c7Tri_triHasArc i e).mp hT, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ c7Tri_bijective.1]
      rcases e with ⟨⟨u, v⟩, huv⟩
      have hle2 : ∀ a b : Fin 7, c7AdjBool a b = true →
          ((Finset.univ : Finset (Fin 7)).filter fun i : Fin 7 =>
            (a, b) = (i, i + 1) ∨ (a, b) = (i + 1, i + 2) ∨ (a, b) = (i + 2, i)).card ≤ 2 := by decide
      exact hle2 u v huv
    have hsub_u : (Finset.univ : Finset (DirTri c7Digraph)) ⊆
        C.biUnion fun e => Finset.univ.filter fun T => triHasArc c7Digraph T e := fun T _ => by
      obtain ⟨e, heC, hTe⟩ := hC T (Finset.mem_univ T)
      exact Finset.mem_biUnion.mpr ⟨e, heC, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTe⟩⟩
    have hle := calc 7 = (Finset.univ : Finset (DirTri c7Digraph)).card := htri_card.symm
      _ ≤ (C.biUnion fun e => Finset.univ.filter fun T => triHasArc c7Digraph T e).card := Finset.card_le_card hsub_u
      _ ≤ ∑ e ∈ C, (Finset.univ.filter fun T => triHasArc c7Digraph T e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ C, 2 := Finset.sum_le_sum fun e _ => hcap2 e
      _ = 2 * C.card := by simp [mul_comm]
    omega
  have htau : tauC3 c7Digraph = 4 := le_antisymm htau_le htau_ge
  refine ⟨c7_oriented, c7_k4Free, harc_card, htri_card, hnu, htau, fun M hM hMc => ?_⟩
  let S : Finset (Fin 7) := Finset.univ.filter fun i => c7Tri i ∈ M
  have hSM_eq : S.image c7Tri = M := by
    ext T; simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hTM => by
      obtain ⟨i, rfl⟩ := c7Tri_bijective.2 T; exact ⟨i, hTM, rfl⟩⟩
  have hScard : S.card = 3 := by
    rw [← Finset.card_image_of_injective S c7Tri_bijective.1, hSM_eq, hMc]
  have hno_adj : ∀ i ∈ S, i + 1 ∉ S := fun i hi h1 => by
    have hne : c7Tri i ≠ c7Tri (i + 1) := fun h => by
      have := c7Tri_bijective.1 h; fin_cases i <;> simp at this
    exact ((c7Tri_not_disjoint_iff i (i + 1)).mpr (Or.inr (Or.inl rfl)))
      (hM.2 _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp h1).2 hne)
  have hdisj_sh : Disjoint S (S.image (· + 1)) := Finset.disjoint_left.mpr fun j hj1 hj2 => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj2; exact hno_adj i hi hj1
  have hUcard : (S ∪ S.image (· + 1)).card = 6 := by
    rw [Finset.card_union_of_disjoint hdisj_sh,
      Finset.card_image_of_injective _ (fun x y (h : x + 1 = y + 1) => add_right_cancel h), hScard]
  have hcompl_card : (Finset.univ \ (S ∪ S.image (· + 1))).card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hUcard]
  obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcompl_card
  have hk_notU : k ∉ S ∪ S.image (· + 1) :=
    (Finset.mem_sdiff.mp (hk_eq ▸ Finset.mem_singleton_self k)).2
  have hmem_of_ne : ∀ x : Fin 7, x ≠ k → x ∈ S ∨ x + 6 ∈ S := fun x hxk => by
    have hxU : x ∈ S ∪ S.image (· + 1) := by
      by_contra hnx
      have : x ∈ ({k} : Finset (Fin 7)) := hk_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnx⟩
      exact hxk (Finset.mem_singleton.mp this)
    rcases Finset.mem_union.mp hxU with h1 | h2
    · exact Or.inl h1
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
      have : y + 1 + 6 = y := by fin_cases y <;> decide
      rw [this]; exact Or.inr hy
  have hk_nS : k ∉ S := fun h => hk_notU (Finset.mem_union_left _ h)
  have hk6_nS : k + 6 ∉ S := fun h => hk_notU (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨k + 6, h, by fin_cases k <;> decide⟩))
  have hk1_S : k + 1 ∈ S := by
    rcases hmem_of_ne (k + 1) (by fin_cases k <;> decide) with h | h
    · exact h
    · have : k + 1 + 6 = k := by fin_cases k <;> decide
      rw [this] at h; exact (hk_nS h).elim
  have hk2_nS : k + 2 ∉ S := by
    have : k + 2 = (k + 1) + 1 := by fin_cases k <;> decide
    rw [this]; exact hno_adj (k + 1) hk1_S
  have hk3_S : k + 3 ∈ S := by
    rcases hmem_of_ne (k + 3) (by fin_cases k <;> decide) with h | h
    · exact h
    · have : k + 3 + 6 = k + 2 := by fin_cases k <;> decide
      rw [this] at h; exact (hk2_nS h).elim
  have hk4_nS : k + 4 ∉ S := by
    have : k + 4 = (k + 3) + 1 := by fin_cases k <;> decide
    rw [this]; exact hno_adj (k + 3) hk3_S
  have hk5_S : k + 5 ∈ S := by
    rcases hmem_of_ne (k + 5) (by fin_cases k <;> decide) with h | h
    · exact h
    · have : k + 5 + 6 = k + 4 := by fin_cases k <;> decide
      rw [this] at h; exact (hk4_nS h).elim
  have hS_eq : S = {k + 1, k + 3, k + 5} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl; exact hk1_S; exact hk3_S; exact hk5_S
    · rw [hScard, Finset.card_insert_of_notMem (by fin_cases k <;> decide),
        Finset.card_pair (by fin_cases k <;> decide)]
  have hM_eq : M = {c7Tri (k + 1), c7Tri (k + 3), c7Tri (k + 5)} := by
    rw [← hSM_eq, hS_eq]; simp
  have hM1 : IsLocallyExchangeMax c7Digraph Finset.univ M 1 :=
    isLocallyExchangeMax_of_max hM (by rw [hMc, nuSel_univ_eq_nuC3, hnu]) 1
  have htri_in_M : ∀ i : Fin 7, c7Tri i ∈ M ↔ i = k + 1 ∨ i = k + 3 ∨ i = k + 5 := fun i => by
    rw [hM_eq]; simp only [Finset.mem_insert, Finset.mem_singleton, c7Tri_bijective.1.eq_iff]
  have hcon_eq : ∀ i : Fin 7, contacts c7Digraph M (c7Tri i) =
      (Finset.univ.filter fun j : Fin 7 =>
        (j = k + 1 ∨ j = k + 3 ∨ j = k + 5) ∧ (j = i ∨ j = i + 1 ∨ j = i + 6)).image c7Tri := fun i => by
    ext T; simp only [mem_contacts, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hTM, hnd⟩
      obtain ⟨j, rfl⟩ := c7Tri_bijective.2 T
      exact ⟨j, ⟨(htri_in_M j).mp hTM, (c7Tri_not_disjoint_iff i j).mp hnd⟩, rfl⟩
    · rintro ⟨j, ⟨hjM, hnd⟩, rfl⟩
      exact ⟨(htri_in_M j).mpr hjM, (c7Tri_not_disjoint_iff i j).mpr hnd⟩
  have hpriv_k1 : c7Tri k ∈ privComps c7Digraph Finset.univ M (c7Tri (k + 1)) := by
    rw [mem_privComps_iff_contacts_eq_singleton ((htri_in_M (k + 1)).mpr (Or.inl rfl))]
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      have := (htri_in_M k).mp h; fin_cases k <;> simp at this⟩, ?_⟩
    rw [hcon_eq k]
    have hfilt : (Finset.univ.filter fun j : Fin 7 =>
        (j = k + 1 ∨ j = k + 3 ∨ j = k + 5) ∧ (j = k ∨ j = k + 1 ∨ j = k + 6)) = {k + 1} := by
      fin_cases k <;> decide
    rw [hfilt, Finset.image_singleton]
  have hpriv_k5 : c7Tri (k + 6) ∈ privComps c7Digraph Finset.univ M (c7Tri (k + 5)) := by
    rw [mem_privComps_iff_contacts_eq_singleton ((htri_in_M (k + 5)).mpr (Or.inr (Or.inr rfl)))]
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      have := (htri_in_M (k + 6)).mp h; fin_cases k <;> simp at this⟩, ?_⟩
    rw [hcon_eq (k + 6)]
    have hfilt : (Finset.univ.filter fun j : Fin 7 =>
        (j = k + 1 ∨ j = k + 3 ∨ j = k + 5) ∧ (j = k + 6 ∨ j = k + 6 + 1 ∨ j = k + 6 + 6)) = {k + 5} := by
      fin_cases k <;> decide
    rw [hfilt, Finset.image_singleton]
  have hno_priv_k3 : privComps c7Digraph Finset.univ M (c7Tri (k + 3)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro R hR
    obtain ⟨i, rfl⟩ := c7Tri_bijective.2 R
    rw [mem_privComps_iff_contacts_eq_singleton ((htri_in_M (k + 3)).mpr (Or.inr (Or.inl rfl)))] at hR
    have hcon := hR.2; rw [hcon_eq i] at hcon
    have hsub : (Finset.univ.filter fun j : Fin 7 =>
        (j = k + 1 ∨ j = k + 3 ∨ j = k + 5) ∧ (j = i ∨ j = i + 1 ∨ j = i + 6)) = {k + 3} := by
      ext j
      have := congrArg (fun s => c7Tri j ∈ s) hcon
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, c7Tri_bijective.1.eq_iff, exists_eq_right] at this
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using iff_of_eq this
    have hi_nM : ¬ (i = k + 1 ∨ i = k + 3 ∨ i = k + 5) := fun h =>
      (Finset.mem_sdiff.mp hR.1).2 ((htri_in_M i).mpr h)
    have hbad : ∀ a b : Fin 7, ¬ (b = a + 1 ∨ b = a + 3 ∨ b = a + 5) →
        (Finset.univ.filter fun j : Fin 7 =>
          (j = a + 1 ∨ j = a + 3 ∨ j = a + 5) ∧ (j = b ∨ j = b + 1 ∨ j = b + 6)) ≠ {a + 3} := by decide
    exact hbad k i hi_nM hsub
  have hTM_iff : ∀ T, T ∈ M ↔ T = c7Tri (k + 1) ∨ T = c7Tri (k + 3) ∨ T = c7Tri (k + 5) := fun T => by
    rw [hM_eq]; simp
  have hact_eq : activeCenters c7Digraph Finset.univ M = {c7Tri (k + 1), c7Tri (k + 5)} := by
    ext T; simp only [activeCenters, Finset.mem_filter, hTM_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact Or.inl rfl
      · rw [hno_priv_k3] at hne; exact (Finset.not_nonempty_empty hne).elim
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, ⟨c7Tri k, hpriv_k1⟩⟩
      · exact ⟨Or.inr (Or.inr rfl), ⟨c7Tri (k + 6), hpriv_k5⟩⟩
  have hinact_eq : inactiveCenters c7Digraph Finset.univ M = {c7Tri (k + 3)} := by
    ext T; simp only [inactiveCenters, Finset.mem_filter, hTM_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne⟩
      · exact (hne ⟨c7Tri k, hpriv_k1⟩).elim
      · rfl
      · exact (hne ⟨c7Tri (k + 6), hpriv_k5⟩).elim
    · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by rw [hno_priv_k3]; exact Finset.not_nonempty_empty⟩
  have hA_card : (activeCenters c7Digraph Finset.univ M).card = 2 := by
    rw [hact_eq, Finset.card_pair (fun h => by have := c7Tri_bijective.1 h; fin_cases k <;> simp at this)]
  have hD_card : (inactiveCenters c7Digraph Finset.univ M).card = 1 := by
    rw [hinact_eq, Finset.card_singleton]
  let anc1 : Arc c7Digraph := ⟨(k + 1, k + 2), c7_adj_step12 k⟩
  let anc2 : Arc c7Digraph := ⟨(k + 6, k), (c7_adj_iff (k + 6) k).mpr (Or.inl (by fin_cases k <;> decide))⟩
  have hanc1 : anchorArc c7Digraph Finset.univ M (c7Tri (k + 1)) = anc1 := by
    have hspec := anchorArc_spec hM1 (hact_eq ▸ Finset.mem_insert_self _ _)
    have hhit := hspec.2 (c7Tri k) hpriv_k1
    have h1 := (c7Tri_triHasArc (k + 1) _).mp hspec.1
    have h2 := (c7Tri_triHasArc k _).mp hhit
    apply Subtype.ext
    have huniq : ∀ (a : Fin 7) (p : Fin 7 × Fin 7),
        (p = (a + 1, a + 1 + 1) ∨ p = (a + 1 + 1, a + 1 + 2) ∨ p = (a + 1 + 2, a + 1)) →
        (p = (a, a + 1) ∨ p = (a + 1, a + 2) ∨ p = (a + 2, a)) → p = (a + 1, a + 2) := by decide
    exact huniq k _ h1 h2
  have hanc2 : anchorArc c7Digraph Finset.univ M (c7Tri (k + 5)) = anc2 := by
    have hspec := anchorArc_spec hM1 (hact_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hhit := hspec.2 (c7Tri (k + 6)) hpriv_k5
    have h1 := (c7Tri_triHasArc (k + 5) _).mp hspec.1
    have h2 := (c7Tri_triHasArc (k + 6) _).mp hhit
    apply Subtype.ext
    have huniq : ∀ (a : Fin 7) (p : Fin 7 × Fin 7),
        (p = (a + 5, a + 5 + 1) ∨ p = (a + 5 + 1, a + 5 + 2) ∨ p = (a + 5 + 2, a + 5)) →
        (p = (a + 6, a + 6 + 1) ∨ p = (a + 6 + 1, a + 6 + 2) ∨ p = (a + 6 + 2, a + 6)) →
        p = (a + 6, a) := by decide
    exact huniq k _ h1 h2
  have hanchors_eq : anchorsOnly c7Digraph Finset.univ M = {anc1, anc2} := by
    simp only [anchorsOnly, hact_eq, Finset.image_insert, Finset.image_singleton, hanc1, hanc2]
  have hres_emp : residualRows c7Digraph Finset.univ M = ∅ := by
    rw [residualRows_eq_afterAnchors_zero_inactive hM1, Finset.eq_empty_iff_forall_notMem]
    intro R hR
    obtain ⟨hRa, h0⟩ := Finset.mem_filter.mp hR
    obtain ⟨hRFM, hdisjA⟩ := Finset.mem_filter.mp hRa
    obtain ⟨i, rfl⟩ := c7Tri_bijective.2 R
    have hi_nM : ¬ (i = k + 1 ∨ i = k + 3 ∨ i = k + 5) := fun h =>
      (Finset.mem_sdiff.mp hRFM).2 ((htri_in_M i).mpr h)
    have h4 : i = k ∨ i = k + 2 ∨ i = k + 4 ∨ i = k + 6 := by
      have hchk : ∀ a b : Fin 7, ¬ (b = a + 1 ∨ b = a + 3 ∨ b = a + 5) →
          b = a ∨ b = a + 2 ∨ b = a + 4 ∨ b = a + 6 := by decide
      exact hchk k i hi_nM
    rcases h4 with hi_eq | hi_eq | hi_eq | hi_eq
    · rw [hi_eq] at hdisjA
      exact Finset.disjoint_left.mp hdisjA
        (mem_triArcs.mpr ((c7Tri_triHasArc k anc1).mpr (Or.inr (Or.inl rfl))))
        (hanchors_eq ▸ Finset.mem_insert_self _ _)
    · rw [hi_eq] at h0
      have hc : c7Tri (k + 3) ∈ contacts c7Digraph M (c7Tri (k + 2)) ∩ inactiveCenters c7Digraph Finset.univ M :=
        Finset.mem_inter.mpr ⟨mem_contacts.mpr ⟨(htri_in_M (k + 3)).mpr (Or.inr (Or.inl rfl)),
          (c7Tri_not_disjoint_iff (k + 2) (k + 3)).mpr (Or.inr (Or.inl (by fin_cases k <;> decide)))⟩,
          hinact_eq ▸ Finset.mem_singleton_self _⟩
      have := Finset.card_pos.mpr ⟨_, hc⟩; omega
    · rw [hi_eq] at h0
      have hc : c7Tri (k + 3) ∈ contacts c7Digraph M (c7Tri (k + 4)) ∩ inactiveCenters c7Digraph Finset.univ M :=
        Finset.mem_inter.mpr ⟨mem_contacts.mpr ⟨(htri_in_M (k + 3)).mpr (Or.inr (Or.inl rfl)),
          (c7Tri_not_disjoint_iff (k + 4) (k + 3)).mpr (Or.inr (Or.inr (by fin_cases k <;> decide)))⟩,
          hinact_eq ▸ Finset.mem_singleton_self _⟩
      have := Finset.card_pos.mpr ⟨_, hc⟩; omega
    · rw [hi_eq] at hdisjA
      exact Finset.disjoint_left.mp hdisjA
        (mem_triArcs.mpr ((c7Tri_triHasArc (k + 6) anc2).mpr
          (Or.inl (show (k + 6, k) = (k + 6, k + 6 + 1) by fin_cases k <;> decide))))
        (hanchors_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hia_eq : iaRows c7Digraph Finset.univ M = {c7Tri (k + 2), c7Tri (k + 4)} := by
    ext R; simp only [iaRows, afterAnchors, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ,
      true_and, Finset.mem_insert, Finset.mem_singleton]
    obtain ⟨i, rfl⟩ := c7Tri_bijective.2 R
    simp only [c7Tri_bijective.1.eq_iff, htri_in_M, hanchors_eq, hinact_eq]
    have hdisj_iff : ∀ j : Fin 7, Disjoint (triArcs c7Digraph (c7Tri j)) {anc1, anc2} ↔
        ¬ ((k + 1, k + 2) = (j, j + 1) ∨ (k + 1, k + 2) = (j + 1, j + 2) ∨ (k + 1, k + 2) = (j + 2, j)) ∧
        ¬ ((k + 6, k) = (j, j + 1) ∨ (k + 6, k) = (j + 1, j + 2) ∨ (k + 6, k) = (j + 2, j)) := fun j => by
      simp only [Finset.disjoint_right, Finset.mem_insert, Finset.mem_singleton, mem_triArcs,
        c7Tri_triHasArc, forall_eq_or_imp, forall_eq, anc1, anc2]
    rw [hdisj_iff i]
    have hcon_i : (contacts c7Digraph M (c7Tri i) ∩ {c7Tri (k + 3)}).card = 1 ↔
        (k + 3 = i ∨ k + 3 = i + 1 ∨ k + 3 = i + 6) := by
      have hm : c7Tri (k + 3) ∈ contacts c7Digraph M (c7Tri i) ↔
          k + 3 = i ∨ k + 3 = i + 1 ∨ k + 3 = i + 6 := by
        rw [mem_contacts, c7Tri_not_disjoint_iff]
        exact ⟨fun h => h.2, fun h => ⟨(htri_in_M (k + 3)).mpr (Or.inr (Or.inl rfl)), h⟩⟩
      by_cases h : c7Tri (k + 3) ∈ contacts c7Digraph M (c7Tri i)
      · have heq : contacts c7Digraph M (c7Tri i) ∩ {c7Tri (k + 3)} = {c7Tri (k + 3)} := by
          ext x; simp [Finset.mem_singleton, h]
        rw [heq, Finset.card_singleton]; exact ⟨fun _ => hm.mp h, fun _ => rfl⟩
      · have heq : contacts c7Digraph M (c7Tri i) ∩ {c7Tri (k + 3)} = ∅ := by
          ext x; simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨hx, rfl⟩; exact h hx
        rw [heq, Finset.card_empty]; exact ⟨fun h0 => by omega, fun h1 => (h (hm.mpr h1)).elim⟩
    rw [hcon_i]
    have hchk : ∀ a b : Fin 7,
        ((¬ (b = a + 1 ∨ b = a + 3 ∨ b = a + 5) ∧
          ¬ ((a + 1, a + 2) = (b, b + 1) ∨ (a + 1, a + 2) = (b + 1, b + 2) ∨ (a + 1, a + 2) = (b + 2, b)) ∧
          ¬ ((a + 6, a) = (b, b + 1) ∨ (a + 6, a) = (b + 1, b + 2) ∨ (a + 6, a) = (b + 2, b))) ∧
          (a + 3 = b ∨ a + 3 = b + 1 ∨ a + 3 = b + 6)) ↔
        (b = a + 2 ∨ b = a + 4) := by decide
    exact hchk k i
  let f1 : Arc c7Digraph := ⟨(k + 3, k + 4), (c7_adj_iff (k + 3) (k + 4)).mpr (Or.inl (by fin_cases k <;> decide))⟩
  let f2 : Arc c7Digraph := ⟨(k + 4, k + 5), (c7_adj_iff (k + 4) (k + 5)).mpr (Or.inl (by fin_cases k <;> decide))⟩
  have hforced_eq : forcedInactiveArcs c7Digraph Finset.univ M = {f1, f2} := by
    ext e
    simp only [forcedInactiveArcs, inactiveSup, hinact_eq, hia_eq, Finset.mem_inter,
      Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      mem_triArcs, c7Tri_triHasArc]
    simp only [Subtype.ext_iff, f1, f2]
    rcases e with ⟨p, _⟩
    have hchk : ∀ (a : Fin 7) (q : Fin 7 × Fin 7),
        ((q = (a + 3, a + 3 + 1) ∨ q = (a + 3 + 1, a + 3 + 2) ∨ q = (a + 3 + 2, a + 3)) ∧
         ((q = (a + 2, a + 2 + 1) ∨ q = (a + 2 + 1, a + 2 + 2) ∨ q = (a + 2 + 2, a + 2)) ∨
          (q = (a + 4, a + 4 + 1) ∨ q = (a + 4 + 1, a + 4 + 2) ∨ q = (a + 4 + 2, a + 4)))) ↔
        (q = (a + 3, a + 4) ∨ q = (a + 4, a + 5)) := by decide
    exact hchk k p
  have hf_card : (forcedInactiveArcs c7Digraph Finset.univ M).card = 2 := by
    rw [hforced_eq, Finset.card_pair (fun h => by
      have := congrArg (fun a : Arc c7Digraph => a.1.1) h; dsimp only [f1, f2] at this
      fin_cases k <;> simp at this)]
  have ht_card : (residualRows c7Digraph Finset.univ M).card = 0 := by rw [hres_emp, Finset.card_empty]
  refine ⟨hA_card, hD_card, ht_card, hf_card, by omega⟩

/-! ### §6.1 Smallest Forced Triple in an `I(5, 2)`-Free Full Oriented Graph (8 Vertices, 19 Arcs, 10 Rows) -/

/-- Decidable adjacency boolean for the 8-vertex, 19-arc `I(5, 2)`-free host (Astra #127 §6.1). -/
def eightAdjBool (u v : Fin 8) : Bool :=
  match u.1, v.1 with
  | 0, 1 | 0, 5 | 1, 2 | 1, 3 | 2, 0 | 2, 4 | 3, 0 | 3, 6
  | 4, 1 | 4, 6 | 5, 2 | 5, 6 | 6, 0 | 6, 1 | 6, 2 | 6, 7
  | 7, 3 | 7, 4 | 7, 5 => true
  | _, _ => false

/-- Undirected adjacency boolean for `eightDigraph`. -/
def eightUndirBool (u v : Fin 8) : Bool :=
  eightAdjBool u v || eightAdjBool v u

/-- The 8-vertex, 19-arc, 10-row `I(5, 2)`-free oriented graph (Astra #127 §6.1). -/
def eightDigraph : Digraph (Fin 8) where
  adj u v := eightAdjBool u v = true
  loopless u h := by fin_cases u <;> simp [eightAdjBool] at h

private lemma eight_oriented : eightDigraph.IsOriented := by
  intro u v h1 h2
  have hchk : ∀ a b : Fin 8, ¬ (eightAdjBool a b = true ∧ eightAdjBool b a = true) := by decide
  exact hchk u v ⟨h1, h2⟩

private lemma eight_undir_iff (u v : Fin 8) :
    (underlyingGraph eightDigraph).Adj u v ↔ eightUndirBool u v = true := by
  simp [underlyingGraph, eightDigraph, eightUndirBool]

private lemma eight_cliqueFree_five : (underlyingGraph eightDigraph).CliqueFree 5 := by
  intro s ⟨hpair, hcard⟩
  have h1 : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → eightUndirBool u v = true := fun u hu v hv hne =>
    (eight_undir_iff u v).mp (hpair hu hv hne)
  have h345_indep : ∀ u ∈ ({3, 4, 5} : Finset (Fin 8)), ∀ v ∈ ({3, 4, 5} : Finset (Fin 8)),
      u ≠ v → eightUndirBool u v ≠ true := by decide
  have h345_le1 : (s ∩ {3, 4, 5}).card ≤ 1 := by
    by_contra hgt
    obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < (s ∩ {3, 4, 5}).card)
    exact h345_indep u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 hne
      (h1 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 hne)
  by_cases h7 : (7 : Fin 8) ∈ s
  · have hsub7 : s ⊆ {6, 7} ∪ (s ∩ {3, 4, 5}) := fun x hx => by
      by_cases hx7 : x = 7
      · subst hx7; simp
      · have hadj := h1 7 h7 x hx (Ne.symm hx7)
        have hnb7 : ∀ y : Fin 8, eightUndirBool 7 y = true → y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6 := by decide
        rcases hnb7 x hadj with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
        · exact Finset.mem_union_left _ (by decide)
    have hle := (Finset.card_le_card hsub7).trans (Finset.card_union_le _ _)
    have hc2 : ({6, 7} : Finset (Fin 8)).card = 2 := by decide
    omega
  · have hsub0 : s ⊆ {0, 1, 2, 6} ∪ (s ∩ {3, 4, 5}) := fun x hx => by
      fin_cases x
      · exact Finset.mem_union_left _ (by decide)
      · exact Finset.mem_union_left _ (by decide)
      · exact Finset.mem_union_left _ (by decide)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
      · exact Finset.mem_union_left _ (by decide)
      · exact (h7 hx).elim
    have hc4 : ({0, 1, 2, 6} : Finset (Fin 8)).card = 4 := by decide
    have h0126 : ({0, 1, 2, 6} : Finset (Fin 8)) ⊆ s := by
      have hpart : s = (s ∩ {0, 1, 2, 6}) ∪ (s ∩ {3, 4, 5}) := by
        ext x; simp only [Finset.mem_union, Finset.mem_inter]
        exact ⟨fun hx => by
          rcases Finset.mem_union.mp (hsub0 hx) with ha | hb
          · exact Or.inl ⟨hx, ha⟩
          · exact Or.inr (Finset.mem_inter.mp hb),
          fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx⟩
      have hle' : s.card ≤ (s ∩ {0, 1, 2, 6}).card + (s ∩ {3, 4, 5}).card := by
        conv_lhs => rw [hpart]
        exact Finset.card_union_le _ _
      have hle4 : (s ∩ {0, 1, 2, 6}).card ≤ 4 := (Finset.card_le_card Finset.inter_subset_right).trans hc4.le
      have hcard_inter : (s ∩ {0, 1, 2, 6}).card = 4 := by omega
      have heq : s ∩ {0, 1, 2, 6} = {0, 1, 2, 6} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [hcard_inter, hc4])
      exact heq ▸ Finset.inter_subset_left
    have hle := (Finset.card_le_card hsub0).trans (Finset.card_union_le _ _)
    obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (s ∩ {3, 4, 5}).card)
    obtain ⟨hws, hw345⟩ := Finset.mem_inter.mp hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw345
    rcases hw345 with rfl | rfl | rfl
    · exact (by decide : eightUndirBool 3 2 ≠ true) (h1 3 hws 2 (h0126 (by decide)) (by decide))
    · exact (by decide : eightUndirBool 4 0 ≠ true) (h1 4 hws 0 (h0126 (by decide)) (by decide))
    · exact (by decide : eightUndirBool 5 1 ≠ true) (h1 5 hws 1 (h0126 (by decide)) (by decide))

private noncomputable def mkEightTri (a b c : Fin 8)
    (h1 : eightAdjBool a b = true) (h2 : eightAdjBool b c = true) (h3 : eightAdjBool c a = true) :
    DirTri eightDigraph :=
  mkTri eightDigraph (show eightDigraph.adj a b from h1)
    (show eightDigraph.adj b c from h2) (show eightDigraph.adj c a from h3)

private noncomputable def eightRow : Fin 10 → DirTri eightDigraph :=
  ![mkEightTri 0 1 2 rfl rfl rfl, mkEightTri 0 1 3 rfl rfl rfl,
    mkEightTri 1 2 4 rfl rfl rfl, mkEightTri 2 0 5 rfl rfl rfl,
    mkEightTri 1 3 6 rfl rfl rfl, mkEightTri 2 4 6 rfl rfl rfl,
    mkEightTri 0 5 6 rfl rfl rfl, mkEightTri 3 6 7 rfl rfl rfl,
    mkEightTri 4 6 7 rfl rfl rfl, mkEightTri 5 6 7 rfl rfl rfl]

private def eightVerts : Fin 10 → Finset (Fin 8) :=
  ![{0, 1, 2}, {0, 1, 3}, {1, 2, 4}, {2, 0, 5}, {1, 3, 6}, {2, 4, 6}, {0, 5, 6}, {3, 6, 7}, {4, 6, 7}, {5, 6, 7}]

private def eightArcs : Fin 10 → Finset (Fin 8 × Fin 8) :=
  ![{(0, 1), (1, 2), (2, 0)}, {(0, 1), (1, 3), (3, 0)}, {(1, 2), (2, 4), (4, 1)},
    {(2, 0), (0, 5), (5, 2)}, {(1, 3), (3, 6), (6, 1)}, {(2, 4), (4, 6), (6, 2)},
    {(0, 5), (5, 6), (6, 0)}, {(3, 6), (6, 7), (7, 3)}, {(4, 6), (6, 7), (7, 4)},
    {(5, 6), (6, 7), (7, 5)}]

private lemma eightRow_verts (i : Fin 10) : triVerts eightDigraph (eightRow i) = eightVerts i := by
  fin_cases i <;> (dsimp [eightRow, mkEightTri, eightVerts]; exact triVerts_mkTri _ _ _)

private lemma eightRow_arcs (i : Fin 10) (e : Arc eightDigraph) :
    triHasArc eightDigraph (eightRow i) e ↔ e.1 ∈ eightArcs i := by
  fin_cases i <;> (dsimp [eightRow, mkEightTri, eightArcs]; rw [triHasArc_mkTri]; simp)

private lemma eightRow_bijective : Function.Bijective eightRow := by
  refine ⟨fun i j hij => ?_, fun T => ?_⟩
  · have hv : eightVerts i = eightVerts j := by rw [← eightRow_verts i, ← eightRow_verts j, hij]
    exact (by decide : ∀ a b : Fin 10, eightVerts a = eightVerts b → a = b) i j hv
  · rcases T with ⟨⟨a, b, c⟩, hab, hbc, hca, _, _⟩
    have hcls : ∀ x y z : Fin 8, eightAdjBool x y = true → eightAdjBool y z = true → eightAdjBool z x = true →
        ∃ i : Fin 10, ({x, y, z} : Finset (Fin 8)) = eightVerts i := by decide
    obtain ⟨i, hi⟩ := hcls a b c hab hbc hca
    exact ⟨i, dirTri_eq_of_triVerts_eq eight_oriented (by rw [eightRow_verts i, ← hi]; rfl)⟩

private lemma eightRow_disjoint_iff (i j : Fin 10) :
    Disjoint (triArcs eightDigraph (eightRow i)) (triArcs eightDigraph (eightRow j)) ↔
    Disjoint (eightArcs i) (eightArcs j) := by
  constructor
  · intro hd; rw [Finset.disjoint_left] at hd ⊢
    intro p hp1 hp2
    have hvalid : ∀ k : Fin 10, ∀ q ∈ eightArcs k, eightAdjBool q.1 q.2 = true := by decide
    exact hd (mem_triArcs.mpr ((eightRow_arcs i ⟨p, hvalid i p hp1⟩).mpr hp1))
      (mem_triArcs.mpr ((eightRow_arcs j ⟨p, hvalid i p hp1⟩).mpr hp2))
  · intro hd; rw [Finset.disjoint_left] at hd ⊢
    intro e he1 he2
    exact hd ((eightRow_arcs i e).mp (mem_triArcs.mp he1)) ((eightRow_arcs j e).mp (mem_triArcs.mp he2))

private lemma eight_card_arc : Fintype.card (Arc eightDigraph) = 19 := by
  have heq : (Finset.univ : Finset (Arc eightDigraph)).image Subtype.val =
      (Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => eightAdjBool p.1 p.2 = true := by
    ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hp => ⟨⟨p, hp⟩, rfl⟩⟩
  calc Fintype.card (Arc eightDigraph)
      = ((Finset.univ : Finset (Arc eightDigraph)).image Subtype.val).card := by
          rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
    _ = ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun p => eightAdjBool p.1 p.2 = true).card := by rw [heq]
    _ = 19 := by decide

private lemma eight_card_tri : Fintype.card (DirTri eightDigraph) = 10 :=
  calc Fintype.card (DirTri eightDigraph) = Fintype.card (Fin 10) := (Fintype.card_of_bijective eightRow_bijective).symm
    _ = 10 := Fintype.card_fin 10

private lemma eight_nu_eq_four : nuC3 eightDigraph = 4 := by
  let M : Finset (DirTri eightDigraph) := ({0, 4, 5, 6} : Finset (Fin 10)).image eightRow
  have hM_card : M.card = 4 := by
    rw [Finset.card_image_of_injective _ eightRow_bijective.1]; decide
  have hM_pack : IsTriPacking eightDigraph Finset.univ M := by
    refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
    have hij : i ≠ j := fun h => hne (congrArg eightRow h)
    rw [eightRow_disjoint_iff]
    have hchk : ∀ a ∈ ({0, 4, 5, 6} : Finset (Fin 10)), ∀ b ∈ ({0, 4, 5, 6} : Finset (Fin 10)),
        a ≠ b → Disjoint (eightArcs a) (eightArcs b) := by decide
    exact hchk i hi j hj hij
  have hnu_ge : 4 ≤ nuC3 eightDigraph := by
    rw [← nuSel_univ_eq_nuC3]; exact hM_card ▸ card_le_nuSel hM_pack
  have hnu_le : nuC3 eightDigraph ≤ 4 := by
    rw [← nuSel_univ_eq_nuC3]
    obtain ⟨P, hP, hPc⟩ := exists_max_triPacking eightDigraph Finset.univ
    let S : Finset (Fin 10) := Finset.univ.filter fun i => eightRow i ∈ P
    have hSP : S.card = P.card := by
      have himg : S.image eightRow = P := by
        ext T; simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hTP => by
          obtain ⟨i, rfl⟩ := eightRow_bijective.2 T; exact ⟨i, hTP, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ eightRow_bijective.1]
    have hno_conf : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (eightArcs i) (eightArcs j) := fun i hi j hj hij =>
      (eightRow_disjoint_iff i j).mp (hP.2 _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
        (fun h => hij (eightRow_bijective.1 h)))
    have hle1_of_cl : ∀ K : Finset (Fin 10),
        (∀ a ∈ K, ∀ b ∈ K, a ≠ b → ¬ Disjoint (eightArcs a) (eightArcs b)) → (S ∩ K).card ≤ 1 := fun K hK => by
      by_contra hgt
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ K).card)
      exact hK a (Finset.mem_inter.mp ha).2 b (Finset.mem_inter.mp hb).2 hab
        (hno_conf a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1 hab)
    by_cases h0 : (0 : Fin 10) ∈ S
    · have hn1 : (1 : Fin 10) ∉ S := fun h => (by decide : ¬ Disjoint (eightArcs 0) (eightArcs 1)) (hno_conf 0 h0 1 h (by decide))
      have hn2 : (2 : Fin 10) ∉ S := fun h => (by decide : ¬ Disjoint (eightArcs 0) (eightArcs 2)) (hno_conf 0 h0 2 h (by decide))
      have hn3 : (3 : Fin 10) ∉ S := fun h => (by decide : ¬ Disjoint (eightArcs 0) (eightArcs 3)) (hno_conf 0 h0 3 h (by decide))
      have hsub : S ⊆ {0} ∪ (S ∩ {4, 7}) ∪ (S ∩ {5, 8}) ∪ (S ∩ {6, 9}) := fun x hx => by
        fin_cases x
        · simp
        · exact (hn1 hx).elim
        · exact (hn2 hx).elim
        · exact (hn3 hx).elim
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
      have c1 := hle1_of_cl {4, 7} (by decide)
      have c2 := hle1_of_cl {5, 8} (by decide)
      have c3 := hle1_of_cl {6, 9} (by decide)
      have hu := Finset.card_le_card hsub
      have u1 := Finset.card_union_le ({0} ∪ (S ∩ {4, 7}) ∪ (S ∩ {5, 8})) (S ∩ {6, 9})
      have u2 := Finset.card_union_le ({0} ∪ (S ∩ {4, 7})) (S ∩ {5, 8})
      have u3 := Finset.card_union_le ({0} : Finset (Fin 10)) (S ∩ {4, 7})
      simp only [Finset.card_singleton] at u3
      omega
    · have hsub : S ⊆ (S ∩ {1, 4}) ∪ (S ∩ {2, 5}) ∪ (S ∩ {3, 6}) ∪ (S ∩ {7, 8, 9}) := fun x hx => by
        fin_cases x
        · exact (h0 hx).elim
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
      have c1 := hle1_of_cl {1, 4} (by decide)
      have c2 := hle1_of_cl {2, 5} (by decide)
      have c3 := hle1_of_cl {3, 6} (by decide)
      have c4 := hle1_of_cl {7, 8, 9} (by decide)
      have hu := Finset.card_le_card hsub
      have u1 := Finset.card_union_le ((S ∩ {1, 4}) ∪ (S ∩ {2, 5}) ∪ (S ∩ {3, 6})) (S ∩ {7, 8, 9})
      have u2 := Finset.card_union_le ((S ∩ {1, 4}) ∪ (S ∩ {2, 5})) (S ∩ {3, 6})
      have u3 := Finset.card_union_le (S ∩ {1, 4}) (S ∩ {2, 5})
      omega
  exact le_antisymm hnu_le hnu_ge

private lemma eight_tau_eq_five : tauC3 eightDigraph = 5 := by
  have htau_le : tauC3 eightDigraph ≤ 5 := by
    rw [← tauSel_univ_eq_tauC3]
    let e0 : Arc eightDigraph := ⟨(0, 1), rfl⟩
    let e1 : Arc eightDigraph := ⟨(1, 3), rfl⟩
    let e2 : Arc eightDigraph := ⟨(2, 4), rfl⟩
    let e3 : Arc eightDigraph := ⟨(0, 5), rfl⟩
    let e4 : Arc eightDigraph := ⟨(6, 7), rfl⟩
    let C : Finset (Arc eightDigraph) := {e0, e1, e2, e3, e4}
    have hcov : IsTriCover eightDigraph Finset.univ C := by
      intro T _
      obtain ⟨i, rfl⟩ := eightRow_bijective.2 T
      fin_cases i
      · exact ⟨e0, by simp [C], (eightRow_arcs 0 e0).mpr (by decide)⟩
      · exact ⟨e0, by simp [C], (eightRow_arcs 1 e0).mpr (by decide)⟩
      · exact ⟨e2, by simp [C], (eightRow_arcs 2 e2).mpr (by decide)⟩
      · exact ⟨e3, by simp [C], (eightRow_arcs 3 e3).mpr (by decide)⟩
      · exact ⟨e1, by simp [C], (eightRow_arcs 4 e1).mpr (by decide)⟩
      · exact ⟨e2, by simp [C], (eightRow_arcs 5 e2).mpr (by decide)⟩
      · exact ⟨e3, by simp [C], (eightRow_arcs 6 e3).mpr (by decide)⟩
      · exact ⟨e4, by simp [C], (eightRow_arcs 7 e4).mpr (by decide)⟩
      · exact ⟨e4, by simp [C], (eightRow_arcs 8 e4).mpr (by decide)⟩
      · exact ⟨e4, by simp [C], (eightRow_arcs 9 e4).mpr (by decide)⟩
    have hC5 : C.card ≤ 5 :=
      (Finset.card_insert_le e0 {e1, e2, e3, e4}).trans
        (Nat.add_le_add_right ((Finset.card_insert_le e1 {e2, e3, e4}).trans
          (Nat.add_le_add_right ((Finset.card_insert_le e2 {e3, e4}).trans
            (Nat.add_le_add_right ((Finset.card_insert_le e3 {e4}).trans (by simp)) 1)) 1)) 1)
    exact (tauSel_le_card hcov).trans hC5
  have htau_ge : 5 ≤ tauC3 eightDigraph := by
    rw [← tauSel_univ_eq_tauC3]
    obtain ⟨C, hC, hCc⟩ := exists_min_triCover eightDigraph Finset.univ
    let e67 : Arc eightDigraph := ⟨(6, 7), rfl⟩
    have hdeg_le : ∀ e : Arc eightDigraph,
        ((Finset.univ : Finset (DirTri eightDigraph)).filter fun T => triHasArc eightDigraph T e).card ≤
          if e = e67 then 3 else 2 := by
      intro e
      have himg : ((Finset.univ : Finset (Fin 10)).filter fun i => e.1 ∈ eightArcs i).image eightRow =
          (Finset.univ : Finset (DirTri eightDigraph)).filter fun T => triHasArc eightDigraph T e := by
        ext T; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ (eightRow_arcs i e).mpr hi,
          fun hT => by obtain ⟨i, rfl⟩ := eightRow_bijective.2 T; exact ⟨i, (eightRow_arcs i e).mp hT, rfl⟩⟩
      rw [← himg, Finset.card_image_of_injective _ eightRow_bijective.1]
      have hchk : ∀ p : Fin 8 × Fin 8, eightAdjBool p.1 p.2 = true →
          ((Finset.univ : Finset (Fin 10)).filter fun i => p ∈ eightArcs i).card ≤
            if p = (6, 7) then 3 else 2 := by decide
      have heq : (e = e67) ↔ (e.1 = (6, 7)) := Subtype.ext_iff
      simpa only [heq] using hchk e.1 e.2
    have hsub_u : (Finset.univ : Finset (DirTri eightDigraph)) ⊆
        C.biUnion fun e => Finset.univ.filter fun T => triHasArc eightDigraph T e := fun T _ => by
      obtain ⟨e, heC, hTe⟩ := hC T (Finset.mem_univ T)
      exact Finset.mem_biUnion.mpr ⟨e, heC, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTe⟩⟩
    have hsum_le : ∑ e ∈ C, (if e = e67 then 3 else 2) ≤ 2 * C.card + 1 := by
      have h1 : ∑ e ∈ C, (if e = e67 then 3 else 2) = ∑ e ∈ C, (2 + if e = e67 then 1 else 0) :=
        Finset.sum_congr rfl fun e _ => by split_ifs <;> rfl
      rw [h1, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm,
        ← Finset.card_filter]
      have hle1 : (C.filter fun e => e = e67).card ≤ 1 :=
        (Finset.card_le_card fun e he => Finset.mem_singleton.mpr (Finset.mem_filter.mp he).2).trans
          (by rw [Finset.card_singleton])
      omega
    have h10 := calc 10 = (Finset.univ : Finset (DirTri eightDigraph)).card := eight_card_tri.symm
      _ ≤ (C.biUnion fun e => Finset.univ.filter fun T => triHasArc eightDigraph T e).card := Finset.card_le_card hsub_u
      _ ≤ ∑ e ∈ C, (Finset.univ.filter fun T => triHasArc eightDigraph T e).card := Finset.card_biUnion_le
      _ ≤ ∑ e ∈ C, (if e = e67 then 3 else 2) := Finset.sum_le_sum fun e _ => hdeg_le e
      _ ≤ 2 * C.card + 1 := hsum_le
    omega
  exact le_antisymm htau_le htau_ge

private lemma eight_M_disj_aux : ∀ a ∈ ({0, 4, 5, 6} : Finset (Fin 10)),
    ∀ b ∈ ({0, 4, 5, 6} : Finset (Fin 10)), a ≠ b → Disjoint (eightArcs a) (eightArcs b) := by decide

private lemma eight_priv7_aux : (({0, 4, 5, 6} : Finset (Fin 10)).filter fun j => ¬ Disjoint (eightArcs 7) (eightArcs j)) = {4} := by decide
private lemma eight_priv8_aux : (({0, 4, 5, 6} : Finset (Fin 10)).filter fun j => ¬ Disjoint (eightArcs 8) (eightArcs j)) = {5} := by decide
private lemma eight_priv9_aux : (({0, 4, 5, 6} : Finset (Fin 10)).filter fun j => ¬ Disjoint (eightArcs 9) (eightArcs j)) = {6} := by decide

private lemma eight_no_priv0_aux : ∀ a : Fin 10, a ∉ ({0, 4, 5, 6} : Finset (Fin 10)) →
    (({0, 4, 5, 6} : Finset (Fin 10)).filter fun j => ¬ Disjoint (eightArcs a) (eightArcs j)) ≠ {0} := by decide

private lemma eight_anc_aux :
    (∀ q ∈ eightArcs 4, q ∈ eightArcs 7 → q = (3, 6)) ∧
    (∀ q ∈ eightArcs 5, q ∈ eightArcs 8 → q = (4, 6)) ∧
    (∀ q ∈ eightArcs 6, q ∈ eightArcs 9 → q = (5, 6)) := by decide

private lemma eight_ia_aux :
    (∀ x ∈ ({1, 2, 3} : Finset (Fin 10)), (3, 6) ∉ eightArcs x) ∧
    (∀ x ∈ ({1, 2, 3} : Finset (Fin 10)), (4, 6) ∉ eightArcs x) ∧
    (∀ x ∈ ({1, 2, 3} : Finset (Fin 10)), (5, 6) ∉ eightArcs x) ∧
    (∀ x ∈ ({1, 2, 3} : Finset (Fin 10)), ¬ Disjoint (eightArcs x) (eightArcs 0)) ∧
    (∀ p ∈ eightArcs 0, p = (0, 1) ∨ p = (1, 2) ∨ p = (2, 0)) ∧
    ((0, 1) ∈ eightArcs 1 ∧ (1, 2) ∈ eightArcs 2 ∧ (2, 0) ∈ eightArcs 3) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private noncomputable def eightM : Finset (DirTri eightDigraph) :=
  ({0, 4, 5, 6} : Finset (Fin 10)).image eightRow

private lemma eightM_pack_and_centers :
    IsTriPacking eightDigraph Finset.univ eightM ∧ eightM.card = 4 ∧
    activeCenters eightDigraph Finset.univ eightM = ({4, 5, 6} : Finset (Fin 10)).image eightRow ∧
    inactiveCenters eightDigraph Finset.univ eightM = {eightRow 0} ∧
    anchorsOnly eightDigraph Finset.univ eightM =
      {(⟨(3, 6), rfl⟩ : Arc eightDigraph), ⟨(4, 6), rfl⟩, ⟨(5, 6), rfl⟩} := by
  have hM_card : eightM.card = 4 := by
    dsimp only [eightM]; rw [Finset.card_image_of_injective _ eightRow_bijective.1]; decide
  have hM_pack : IsTriPacking eightDigraph Finset.univ eightM := by
    refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
    have hij : i ≠ j := fun h => hne (congrArg eightRow h)
    rw [eightRow_disjoint_iff]
    exact eight_M_disj_aux i hi j hj hij
  have hM1 : IsLocallyExchangeMax eightDigraph Finset.univ eightM 1 :=
    isLocallyExchangeMax_of_max hM_pack (by rw [hM_card, nuSel_univ_eq_nuC3, eight_nu_eq_four]) 1
  have hcon_idx : ∀ i : Fin 10, contacts eightDigraph eightM (eightRow i) =
      (({0, 4, 5, 6} : Finset (Fin 10)).filter fun j => ¬ Disjoint (eightArcs i) (eightArcs j)).image eightRow := fun i => by
    ext T; simp only [mem_contacts, eightM, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, hnd⟩
      exact ⟨j, ⟨hj, fun hd => hnd ((eightRow_disjoint_iff i j).mpr hd)⟩, rfl⟩
    · rintro ⟨j, ⟨hj, hnd⟩, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, fun hd => hnd ((eightRow_disjoint_iff i j).mp hd)⟩
  have hpriv_4 : eightRow 7 ∈ privComps eightDigraph Finset.univ eightM (eightRow 4) := by
    rw [mem_privComps_iff_contacts_eq_singleton (show eightRow 4 ∈ eightM from Finset.mem_image_of_mem _ (by decide))]
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h; have := eightRow_bijective.1 heq; subst this; revert hj; decide⟩, ?_⟩
    rw [hcon_idx 7, eight_priv7_aux, Finset.image_singleton]
  have hpriv_5 : eightRow 8 ∈ privComps eightDigraph Finset.univ eightM (eightRow 5) := by
    rw [mem_privComps_iff_contacts_eq_singleton (show eightRow 5 ∈ eightM from Finset.mem_image_of_mem _ (by decide))]
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h; have := eightRow_bijective.1 heq; subst this; revert hj; decide⟩, ?_⟩
    rw [hcon_idx 8, eight_priv8_aux, Finset.image_singleton]
  have hpriv_6 : eightRow 9 ∈ privComps eightDigraph Finset.univ eightM (eightRow 6) := by
    rw [mem_privComps_iff_contacts_eq_singleton (show eightRow 6 ∈ eightM from Finset.mem_image_of_mem _ (by decide))]
    refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => by
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h; have := eightRow_bijective.1 heq; subst this; revert hj; decide⟩, ?_⟩
    rw [hcon_idx 9, eight_priv9_aux, Finset.image_singleton]
  have hno_priv_0 : privComps eightDigraph Finset.univ eightM (eightRow 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro R hR
    obtain ⟨i, rfl⟩ := eightRow_bijective.2 R
    rw [mem_privComps_iff_contacts_eq_singleton (show eightRow 0 ∈ eightM from Finset.mem_image_of_mem _ (by decide))] at hR
    have hi_nM : i ∉ ({0, 4, 5, 6} : Finset (Fin 10)) := fun h =>
      (Finset.mem_sdiff.mp hR.1).2 (Finset.mem_image_of_mem _ h)
    have hcon := hR.2; rw [hcon_idx i] at hcon
    have hfeq : (({0, 4, 5, 6} : Finset (Fin 10)).filter fun j => ¬ Disjoint (eightArcs i) (eightArcs j)) = {0} := by
      ext j
      have := congrArg (fun s => eightRow j ∈ s) hcon
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_singleton, eightRow_bijective.1.eq_iff, exists_eq_right] at this
      simpa only [Finset.mem_filter, Finset.mem_singleton] using iff_of_eq this
    exact eight_no_priv0_aux i hi_nM hfeq
  have hTM_iff : ∀ T, T ∈ eightM ↔ ∃ i ∈ ({0, 4, 5, 6} : Finset (Fin 10)), eightRow i = T := fun T =>
    Finset.mem_image
  have hact_eq : activeCenters eightDigraph Finset.univ eightM = ({4, 5, 6} : Finset (Fin 10)).image eightRow := by
    ext T; simp only [activeCenters, Finset.mem_filter, hTM_iff, Finset.mem_image]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hne⟩
      fin_cases i <;> simp at hi
      · change (privComps eightDigraph Finset.univ eightM (eightRow 0)).Nonempty at hne
        rw [hno_priv_0] at hne; exact (Finset.not_nonempty_empty hne).elim
      · exact ⟨4, by decide, rfl⟩
      · exact ⟨5, by decide, rfl⟩
      · exact ⟨6, by decide, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      fin_cases i <;> simp at hi
      · exact ⟨⟨4, by decide, rfl⟩, ⟨eightRow 7, hpriv_4⟩⟩
      · exact ⟨⟨5, by decide, rfl⟩, ⟨eightRow 8, hpriv_5⟩⟩
      · exact ⟨⟨6, by decide, rfl⟩, ⟨eightRow 9, hpriv_6⟩⟩
  have hinact_eq : inactiveCenters eightDigraph Finset.univ eightM = {eightRow 0} := by
    ext T; simp only [inactiveCenters, Finset.mem_filter, hTM_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hne⟩
      fin_cases i <;> simp at hi
      · rfl
      · change ¬ (privComps eightDigraph Finset.univ eightM (eightRow 4)).Nonempty at hne
        exact (hne ⟨eightRow 7, hpriv_4⟩).elim
      · change ¬ (privComps eightDigraph Finset.univ eightM (eightRow 5)).Nonempty at hne
        exact (hne ⟨eightRow 8, hpriv_5⟩).elim
      · change ¬ (privComps eightDigraph Finset.univ eightM (eightRow 6)).Nonempty at hne
        exact (hne ⟨eightRow 9, hpriv_6⟩).elim
    · rintro rfl; exact ⟨⟨0, by decide, rfl⟩, by rw [hno_priv_0]; exact Finset.not_nonempty_empty⟩
  let a4 : Arc eightDigraph := ⟨(3, 6), rfl⟩
  let a5 : Arc eightDigraph := ⟨(4, 6), rfl⟩
  let a6 : Arc eightDigraph := ⟨(5, 6), rfl⟩
  have hanc_eq : ∀ (k p : Fin 10) (a : Arc eightDigraph),
      k ∈ ({4, 5, 6} : Finset (Fin 10)) →
      eightRow p ∈ privComps eightDigraph Finset.univ eightM (eightRow k) →
      (∀ q ∈ eightArcs k, q ∈ eightArcs p → q = a.1) →
      anchorArc eightDigraph Finset.univ eightM (eightRow k) = a := fun k p a hk hp huniq => by
    have hsp := anchorArc_spec hM1 (hact_eq ▸ Finset.mem_image_of_mem _ hk)
    exact Subtype.ext (huniq _ ((eightRow_arcs k _).mp hsp.1) ((eightRow_arcs p _).mp (hsp.2 _ hp)))
  have hanc4 : anchorArc eightDigraph Finset.univ eightM (eightRow 4) = a4 := hanc_eq 4 7 a4 (by decide) hpriv_4 eight_anc_aux.1
  have hanc5 : anchorArc eightDigraph Finset.univ eightM (eightRow 5) = a5 := hanc_eq 5 8 a5 (by decide) hpriv_5 eight_anc_aux.2.1
  have hanc6 : anchorArc eightDigraph Finset.univ eightM (eightRow 6) = a6 := hanc_eq 6 9 a6 (by decide) hpriv_6 eight_anc_aux.2.2
  have hanchors_eq : anchorsOnly eightDigraph Finset.univ eightM = {a4, a5, a6} := by
    ext e; simp only [anchorsOnly, hact_eq, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, rfl⟩
      fin_cases i <;> simp at hi
      · exact Or.inl hanc4
      · exact Or.inr (Or.inl hanc5)
      · exact Or.inr (Or.inr hanc6)
    · rintro (rfl | rfl | rfl)
      · exact ⟨eightRow 4, ⟨4, by decide, rfl⟩, hanc4⟩
      · exact ⟨eightRow 5, ⟨5, by decide, rfl⟩, hanc5⟩
      · exact ⟨eightRow 6, ⟨6, by decide, rfl⟩, hanc6⟩
  exact ⟨hM_pack, hM_card, hact_eq, hinact_eq, hanchors_eq⟩

/-- **Eight-Vertex, 19-Arc, 10-Row `I(5, 2)`-Free Forced Triple (Astra #127 §6.1):**
Full oriented graph with `ν = 4`, `τ = 5`, exhibiting a maximum packing `M` (`A = 3, D = 1, t = 0`)
forcing all `3` arcs of its unique inactive center `J` under fixed-anchor purchasing. -/
theorem eight_vertex_i52Free_three_forced :
    eightDigraph.IsOriented ∧ I52Free eightDigraph ∧
    Fintype.card (Arc eightDigraph) = 19 ∧ Fintype.card (DirTri eightDigraph) = 10 ∧
    nuC3 eightDigraph = 4 ∧ tauC3 eightDigraph = 5 ∧
    ∃ M : Finset (DirTri eightDigraph),
      IsTriPacking eightDigraph Finset.univ M ∧ M.card = 4 ∧
      (activeCenters eightDigraph Finset.univ M).card = 3 ∧
      (inactiveCenters eightDigraph Finset.univ M).card = 1 ∧
      (residualRows eightDigraph Finset.univ M).card = 0 ∧
      (forcedInactiveArcs eightDigraph Finset.univ M).card = 3 ∧
      ∃ J ∈ inactiveCenters eightDigraph Finset.univ M,
        triArcs eightDigraph J ⊆ forcedInactiveArcs eightDigraph Finset.univ M := by
  obtain ⟨hM_pack, hM_card, hact_eq, hinact_eq, hanchors_eq⟩ := eightM_pack_and_centers
  have hM1 : IsLocallyExchangeMax eightDigraph Finset.univ eightM 1 :=
    isLocallyExchangeMax_of_max hM_pack (by rw [hM_card, nuSel_univ_eq_nuC3, eight_nu_eq_four]) 1
  let a4 : Arc eightDigraph := ⟨(3, 6), rfl⟩
  let a5 : Arc eightDigraph := ⟨(4, 6), rfl⟩
  let a6 : Arc eightDigraph := ⟨(5, 6), rfl⟩
  have hRi_ia : ∀ i ∈ ({1, 2, 3} : Finset (Fin 10)), eightRow i ∈ iaRows eightDigraph Finset.univ eightM := by
    intro i hi
    have hnM : eightRow i ∉ eightM := fun h => by
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
      exact (by decide : ∀ x ∈ ({1, 2, 3} : Finset (Fin 10)), x ∉ ({0, 4, 5, 6} : Finset (Fin 10)))
        i hi (eightRow_bijective.1 heq ▸ hj)
    have hdisjA : Disjoint (triArcs eightDigraph (eightRow i)) (anchorsOnly eightDigraph Finset.univ eightM) := by
      rw [hanchors_eq, Finset.disjoint_right]
      intro e heA heR
      have h1 := (eightRow_arcs i e).mp (mem_triArcs.mp heR)
      simp only [Finset.mem_insert, Finset.mem_singleton] at heA
      rcases heA with rfl | rfl | rfl
      · exact eight_ia_aux.1 i hi h1
      · exact eight_ia_aux.2.1 i hi h1
      · exact eight_ia_aux.2.2.1 i hi h1
    have hcon1 : (contacts eightDigraph eightM (eightRow i) ∩ inactiveCenters eightDigraph Finset.univ eightM).card = 1 := by
      rw [hinact_eq]
      have h0in : eightRow 0 ∈ contacts eightDigraph eightM (eightRow i) :=
        mem_contacts.mpr ⟨Finset.mem_image_of_mem _ (by decide), fun hd =>
          eight_ia_aux.2.2.2.1 i hi ((eightRow_disjoint_iff i 0).mp hd)⟩
      have heq : contacts eightDigraph eightM (eightRow i) ∩ {eightRow 0} = {eightRow 0} := by
        ext x; simp [Finset.mem_singleton, h0in]
      rw [heq, Finset.card_singleton]
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnM⟩, hdisjA⟩, hcon1⟩
  have hres_emp : residualRows eightDigraph Finset.univ eightM = ∅ := by
    rw [residualRows_eq_afterAnchors_zero_inactive hM1, Finset.eq_empty_iff_forall_notMem]
    intro R hR
    obtain ⟨hRa, h0⟩ := Finset.mem_filter.mp hR
    obtain ⟨hRFM, hdisjA⟩ := Finset.mem_filter.mp hRa
    obtain ⟨i, rfl⟩ := eightRow_bijective.2 R
    have hnM : i ∉ ({0, 4, 5, 6} : Finset (Fin 10)) := fun h =>
      (Finset.mem_sdiff.mp hRFM).2 (Finset.mem_image_of_mem _ h)
    fin_cases i <;> simp at hnM
    · dsimp at h0; have := (Finset.mem_filter.mp (hRi_ia 1 (by decide))).2; omega
    · dsimp at h0; have := (Finset.mem_filter.mp (hRi_ia 2 (by decide))).2; omega
    · dsimp at h0; have := (Finset.mem_filter.mp (hRi_ia 3 (by decide))).2; omega
    · exact Finset.disjoint_left.mp hdisjA (mem_triArcs.mpr ((eightRow_arcs 7 a4).mpr (by decide))) (by rw [hanchors_eq]; simp [a4])
    · exact Finset.disjoint_left.mp hdisjA (mem_triArcs.mpr ((eightRow_arcs 8 a5).mpr (by decide))) (by rw [hanchors_eq]; simp [a5])
    · exact Finset.disjoint_left.mp hdisjA (mem_triArcs.mpr ((eightRow_arcs 9 a6).mpr (by decide))) (by rw [hanchors_eq]; simp [a6])
  have hJ_sub : triArcs eightDigraph (eightRow 0) ⊆ forcedInactiveArcs eightDigraph Finset.univ eightM := by
    intro e he
    refine Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨eightRow 0, by rw [hinact_eq]; exact Finset.mem_singleton_self _, he⟩, ?_⟩
    rcases eight_ia_aux.2.2.2.2.1 e.1 ((eightRow_arcs 0 e).mp (mem_triArcs.mp he)) with h | h | h
    · exact Finset.mem_biUnion.mpr ⟨eightRow 1, hRi_ia 1 (by decide), mem_triArcs.mpr ((eightRow_arcs 1 e).mpr (by rw [h]; exact eight_ia_aux.2.2.2.2.2.1))⟩
    · exact Finset.mem_biUnion.mpr ⟨eightRow 2, hRi_ia 2 (by decide), mem_triArcs.mpr ((eightRow_arcs 2 e).mpr (by rw [h]; exact eight_ia_aux.2.2.2.2.2.2.1))⟩
    · exact Finset.mem_biUnion.mpr ⟨eightRow 3, hRi_ia 3 (by decide), mem_triArcs.mpr ((eightRow_arcs 3 e).mpr (by rw [h]; exact eight_ia_aux.2.2.2.2.2.2.2))⟩
  have hforced_eq : forcedInactiveArcs eightDigraph Finset.univ eightM = triArcs eightDigraph (eightRow 0) :=
    Finset.Subset.antisymm
      (fun e he => by
        obtain ⟨I, hI, heI⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp he).1
        rw [hinact_eq, Finset.mem_singleton] at hI
        exact hI ▸ heI)
      hJ_sub
  refine ⟨eight_oriented, I52Free_of_cliqueFree_five eight_cliqueFree_five, eight_card_arc, eight_card_tri,
    eight_nu_eq_four, eight_tau_eq_five, eightM, hM_pack, hM_card, ?_, ?_, ?_, ?_, eightRow 0,
    by rw [hinact_eq]; exact Finset.mem_singleton_self _, hJ_sub⟩
  · rw [hact_eq, Finset.card_image_of_injective _ eightRow_bijective.1]; decide
  · rw [hinact_eq, Finset.card_singleton]
  · rw [hres_emp, Finset.card_empty]
  · rw [hforced_eq, triArcs_card]

/-! ### §6.2 Nine-Vertex, 22-Arc, 12-Row `K₄`-Free Selected Family Where EVERY Activity-Maximizer Forces All 3 Arcs -/

/-- Decidable adjacency boolean for the 9-vertex, 22-arc `K₄`-free host (Astra #127 §6.2). -/
def nineAdjBool (u v : Fin 9) : Bool :=
  match u.1, v.1 with
  | 0, 1 | 0, 5 | 1, 2 | 1, 3 | 1, 7 | 1, 8
  | 2, 0 | 2, 4 | 2, 6 | 3, 0 | 3, 4 | 3, 6
  | 4, 1 | 4, 5 | 5, 2 | 5, 3 | 5, 7 | 5, 8
  | 6, 1 | 6, 5 | 7, 4 | 8, 6 => true
  | _, _ => false

/-- Undirected adjacency boolean for `nineDigraph`. -/
def nineUndirBool (u v : Fin 9) : Bool :=
  nineAdjBool u v || nineAdjBool v u

/-- The 9-vertex, 22-arc `K₄`-free oriented host (Astra #127 §6.2). -/
def nineDigraph : Digraph (Fin 9) where
  adj u v := nineAdjBool u v = true
  loopless u h := by fin_cases u <;> simp [nineAdjBool] at h

private lemma nine_oriented : nineDigraph.IsOriented := by
  intro u v h1 h2
  have hchk : ∀ a b : Fin 9, ¬ (nineAdjBool a b = true ∧ nineAdjBool b a = true) := by decide
  exact hchk u v ⟨h1, h2⟩

private lemma nine_undir_iff (u v : Fin 9) :
    (underlyingGraph nineDigraph).Adj u v ↔ nineUndirBool u v = true := by
  simp [underlyingGraph, nineDigraph, nineUndirBool]

private lemma nine_k4Free : K4Free nineDigraph := by
  intro s ⟨hpair, hcard⟩
  have h1 : ∀ u ∈ s, ∀ v ∈ s, u ≠ v → nineUndirBool u v = true := fun u hu v hv hne =>
    (nine_undir_iff u v).mp (hpair hu hv hne)
  have hle1 : ∀ K : Finset (Fin 9),
      (∀ u ∈ K, ∀ v ∈ K, u ≠ v → nineUndirBool u v ≠ true) → (s ∩ K).card ≤ 1 := fun K hK => by
    by_contra hgt
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (s ∩ K).card)
    exact hK u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2 huv
      (h1 u (Finset.mem_inter.mp hu).1 v (Finset.mem_inter.mp hv).1 huv)
  by_cases h7 : (7 : Fin 9) ∈ s
  · have hsub : s ⊆ {4, 7} ∪ (s ∩ {1, 5}) := fun x hx => by
      by_cases hx7 : x = 7
      · subst hx7; simp
      · have hadj := h1 7 h7 x hx (Ne.symm hx7)
        have hnb : ∀ y : Fin 9, nineUndirBool 7 y = true → y = 1 ∨ y = 4 ∨ y = 5 := by decide
        rcases hnb x hadj with rfl | rfl | rfl
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
        · exact Finset.mem_union_left _ (by decide)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
    have c15 := hle1 {1, 5} (by decide)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hc2 : ({4, 7} : Finset (Fin 9)).card = 2 := by decide
    omega
  · by_cases h8 : (8 : Fin 9) ∈ s
    · have hsub : s ⊆ {6, 8} ∪ (s ∩ {1, 5}) := fun x hx => by
        by_cases hx8 : x = 8
        · subst hx8; simp
        · have hadj := h1 8 h8 x hx (Ne.symm hx8)
          have hnb : ∀ y : Fin 9, nineUndirBool 8 y = true → y = 1 ∨ y = 5 ∨ y = 6 := by decide
          rcases hnb x hadj with rfl | rfl | rfl
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
          · exact Finset.mem_union_left _ (by decide)
      have c15 := hle1 {1, 5} (by decide)
      have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hc2 : ({6, 8} : Finset (Fin 9)).card = 2 := by decide
      omega
    · have hsub : s ⊆ (s ∩ {0, 4, 6}) ∪ (s ∩ {1, 5}) ∪ (s ∩ {2, 3}) := fun x hx => by
        fin_cases x
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by decide⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩))
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by decide⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx, by decide⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx, by decide⟩))
        · exact (h7 hx).elim
        · exact (h8 hx).elim
      have c1 := hle1 {0, 4, 6} (by decide)
      have c2 := hle1 {1, 5} (by decide)
      have c3 := hle1 {2, 3} (by decide)
      have hu := Finset.card_le_card hsub
      have u1 := Finset.card_union_le ((s ∩ {0, 4, 6}) ∪ (s ∩ {1, 5})) (s ∩ {2, 3})
      have u2 := Finset.card_union_le (s ∩ {0, 4, 6}) (s ∩ {1, 5})
      omega

private noncomputable def mkNineTri (a b c : Fin 9)
    (h1 : nineAdjBool a b = true) (h2 : nineAdjBool b c = true) (h3 : nineAdjBool c a = true) :
    DirTri nineDigraph :=
  mkTri nineDigraph (show nineDigraph.adj a b from h1)
    (show nineDigraph.adj b c from h2) (show nineDigraph.adj c a from h3)

/-- The 12-row selected family `F_sel` on `nineDigraph` (Astra #127 §6.2):
`0:012, 1:013, 2:053, 3:205, 4:124, 5:174, 6:745, 7:534, 8:136, 9:618, 10:658, 11:265`. -/
noncomputable def nineSelRow : Fin 12 → DirTri nineDigraph :=
  ![mkNineTri 0 1 2 rfl rfl rfl,
    mkNineTri 0 1 3 rfl rfl rfl,
    mkNineTri 0 5 3 rfl rfl rfl,
    mkNineTri 2 0 5 rfl rfl rfl,
    mkNineTri 1 2 4 rfl rfl rfl,
    mkNineTri 1 7 4 rfl rfl rfl,
    mkNineTri 7 4 5 rfl rfl rfl,
    mkNineTri 5 3 4 rfl rfl rfl,
    mkNineTri 1 3 6 rfl rfl rfl,
    mkNineTri 6 1 8 rfl rfl rfl,
    mkNineTri 6 5 8 rfl rfl rfl,
    mkNineTri 2 6 5 rfl rfl rfl]

/-- The 12-row selected family `nineSelF ⊆ DirTri nineDigraph` (Astra #127 §6.2). -/
noncomputable def nineSelF : Finset (DirTri nineDigraph) :=
  Finset.univ.image nineSelRow

private def nineArcsList : Fin 12 → List (Fin 9 × Fin 9) :=
  ![[(0, 1), (1, 2), (2, 0)], [(0, 1), (1, 3), (3, 0)], [(0, 5), (5, 3), (3, 0)],
    [(2, 0), (0, 5), (5, 2)], [(1, 2), (2, 4), (4, 1)], [(1, 7), (7, 4), (4, 1)],
    [(7, 4), (4, 5), (5, 7)], [(5, 3), (3, 4), (4, 5)], [(1, 3), (3, 6), (6, 1)],
    [(6, 1), (1, 8), (8, 6)], [(6, 5), (5, 8), (8, 6)], [(2, 6), (6, 5), (5, 2)]]

private def nineArcs (i : Fin 12) : Finset (Fin 9 × Fin 9) :=
  (nineArcsList i).toFinset

private def nineConfBool (i j : Fin 12) : Bool :=
  (nineArcsList i).any fun p => (nineArcsList j).contains p

private lemma nineConfBool_eq_true_iff (i j : Fin 12) :
    nineConfBool i j = true ↔ ¬ Disjoint (nineArcs i) (nineArcs j) := by
  simp only [nineConfBool, nineArcs, List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    Finset.not_disjoint_iff, List.mem_toFinset]

private lemma nineConfBool_eq_false_iff (i j : Fin 12) :
    nineConfBool i j = false ↔ Disjoint (nineArcs i) (nineArcs j) := by
  have h := nineConfBool_eq_true_iff i j
  cases hc : nineConfBool i j <;> simp [hc] at h ⊢ <;> exact h

private lemma nineSelRow_arcs (i : Fin 12) (e : Arc nineDigraph) :
    triHasArc nineDigraph (nineSelRow i) e ↔ e.1 ∈ nineArcs i := by
  fin_cases i <;> (dsimp [nineSelRow, mkNineTri, nineArcs, nineArcsList]; rw [triHasArc_mkTri]; simp)

private lemma nineSelRow_inj : Function.Injective nineSelRow := by
  intro i j hij
  have heq : ∀ p : Fin 9 × Fin 9, p ∈ nineArcsList i ↔ p ∈ nineArcsList j := fun p => by
    by_cases hp : nineAdjBool p.1 p.2 = true
    · have h1 := nineSelRow_arcs i ⟨p, hp⟩
      have h2 := nineSelRow_arcs j ⟨p, hp⟩
      simp only [nineArcs, List.mem_toFinset] at h1 h2
      rw [← h1, ← h2, hij]
    · have hval : ∀ k : Fin 12, ∀ q ∈ nineArcsList k, nineAdjBool q.1 q.2 = true := by decide
      exact ⟨fun h => (hp (hval i p h)).elim, fun h => (hp (hval j p h)).elim⟩
  have hchk : ∀ a b : Fin 12, (∀ p ∈ nineArcsList a, p ∈ nineArcsList b) → a = b := by decide
  exact hchk i j fun p hp => (heq p).mp hp

private lemma nineSelRow_disjoint_iff (i j : Fin 12) :
    Disjoint (triArcs nineDigraph (nineSelRow i)) (triArcs nineDigraph (nineSelRow j)) ↔
    Disjoint (nineArcs i) (nineArcs j) := by
  constructor
  · intro hd; rw [Finset.disjoint_left] at hd ⊢
    intro p hp1 hp2
    have hval : ∀ k : Fin 12, ∀ q ∈ nineArcsList k, nineAdjBool q.1 q.2 = true := by decide
    have hp1' : p ∈ nineArcsList i := by simpa [nineArcs] using hp1
    exact hd (mem_triArcs.mpr ((nineSelRow_arcs i ⟨p, hval i p hp1'⟩).mpr hp1))
      (mem_triArcs.mpr ((nineSelRow_arcs j ⟨p, hval i p hp1'⟩).mpr hp2))
  · intro hd; rw [Finset.disjoint_left] at hd ⊢
    intro e he1 he2
    exact hd ((nineSelRow_arcs i e).mp (mem_triArcs.mp he1)) ((nineSelRow_arcs j e).mp (mem_triArcs.mp he2))

private def nineIsPackList (L : List (Fin 12)) : Bool :=
  L.all fun i => L.all fun j => i == j || !nineConfBool i j

private def nineActList (L : List (Fin 12)) : List (Fin 12) :=
  L.filter fun i => (List.finRange 12).any fun r =>
    !(L.contains r) && ((L.filter fun j => nineConfBool r j) == [i])

private def nineCandLists : List (List (Fin 12)) :=
  (do
    let a ← [[0, 2], [1, 3]]
    if a == [0, 2] then
      let b ← [[5], [6]]
      let c ← [[8, 10], [8, 11], [9, 11]]
      pure (a ++ b ++ c)
    else
      let b ← [[4, 6], [4, 7], [5, 7]]
      let c ← [[9], [10]]
      pure (a ++ b ++ c)) ++
  (do
    let a ← [[0], [1], [2], [3]]
    let b ← [[4, 6], [4, 7], [5, 7]]
    let c ← [[8, 10], [8, 11], [9, 11]]
    pure (a ++ b ++ c))

private lemma nine_list_pack_act_le4 :
    ∀ L ∈ nineCandLists, nineIsPackList L = true → (nineActList L).length ≤ 4 := by decide

private lemma nine_list_pack_act_eq4 :
    ∀ L ∈ nineCandLists, nineIsPackList L = true → (nineActList L).length = 4 →
      L = [0, 2, 5, 8, 11] ∨ L = [0, 2, 6, 8, 11] ∨
      L = [1, 3, 4, 7, 9] ∨ L = [1, 3, 4, 7, 10] := by decide

private lemma nine_list_nodup : ∀ L ∈ nineCandLists, L.Nodup := by decide

private lemma nine_pack_struct (S : Finset (Fin 12))
    (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (nineArcs i) (nineArcs j)) :
    S.card ≤ 5 ∧
    (S.card = 5 → ∃ L ∈ nineCandLists, L.toFinset = S ∧ nineIsPackList L = true) := by
  have hpair_le1 : ∀ a b : Fin 12, nineConfBool a b = true → (S ∩ {a, b}).card ≤ 1 := fun a b hc => by
    have hnd := (nineConfBool_eq_true_iff a b).mp hc
    by_contra hgt
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < (S ∩ {a, b}).card)
    have hx' := Finset.mem_inter.mp hx; have hy' := Finset.mem_inter.mp hy
    have h1 : (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx' hy'
      rcases hx'.2 with rfl | rfl <;> rcases hy'.2 with rfl | rfl <;> first | exact (hxy rfl).elim | tauto
    rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hnd (hS x hx'.1 y hy'.1 hxy)
    · exact hnd (hS y hy'.1 x hx'.1 hxy.symm)
  have hP1_le2 : (S ∩ {4, 5, 6, 7}).card ≤ 2 := by
    have hsub : S ∩ {4, 5, 6, 7} ⊆ (S ∩ {4, 5}) ∪ (S ∩ {6, 7}) := fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
      have hchk : ∀ z ∈ ({4, 5, 6, 7} : Finset (Fin 12)), z ∈ ({4, 5} : Finset (Fin 12)) ∨ z ∈ ({6, 7} : Finset (Fin 12)) := by decide
      rcases hchk x h2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h1, h⟩)
    have c1 := hpair_le1 4 5 rfl; have c2 := hpair_le1 6 7 rfl
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hP2_le2 : (S ∩ {8, 9, 10, 11}).card ≤ 2 := by
    have hsub : S ∩ {8, 9, 10, 11} ⊆ (S ∩ {8, 9}) ∪ (S ∩ {10, 11}) := fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
      have hchk : ∀ z ∈ ({8, 9, 10, 11} : Finset (Fin 12)), z ∈ ({8, 9} : Finset (Fin 12)) ∨ z ∈ ({10, 11} : Finset (Fin 12)) := by decide
      rcases hchk x h2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h1, h⟩)
    have c1 := hpair_le1 8 9 rfl; have c2 := hpair_le1 10 11 rfl
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hC4_le2 : (S ∩ {0, 1, 2, 3}).card ≤ 2 := by
    have hsub : S ∩ {0, 1, 2, 3} ⊆ (S ∩ {0, 1}) ∪ (S ∩ {2, 3}) := fun x hx => by
      obtain ⟨h1, h2⟩ := Finset.mem_inter.mp hx
      have hchk : ∀ z ∈ ({0, 1, 2, 3} : Finset (Fin 12)), z ∈ ({0, 1} : Finset (Fin 12)) ∨ z ∈ ({2, 3} : Finset (Fin 12)) := by decide
      rcases hchk x h2 with h | h
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨h1, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h1, h⟩)
    have c1 := hpair_le1 0 1 rfl; have c2 := hpair_le1 2 3 rfl
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hU : S = (S ∩ {0, 1, 2, 3}) ∪ (S ∩ {4, 5, 6, 7}) ∪ (S ∩ {8, 9, 10, 11}) := by
    ext x; simp only [Finset.mem_union, Finset.mem_inter]
    refine ⟨fun hx => ?_, fun h => by rcases h with (⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩ <;> exact hx⟩
    have hpart : ∀ z : Fin 12, z ∈ ({0, 1, 2, 3} : Finset (Fin 12)) ∨
        z ∈ ({4, 5, 6, 7} : Finset (Fin 12)) ∨ z ∈ ({8, 9, 10, 11} : Finset (Fin 12)) := by decide
    rcases hpart x with h | h | h
    · exact Or.inl (Or.inl ⟨hx, h⟩)
    · exact Or.inl (Or.inr ⟨hx, h⟩)
    · exact Or.inr ⟨hx, h⟩
  have hpart_S : S.card = (S ∩ {0, 1, 2, 3}).card + (S ∩ {4, 5, 6, 7}).card + (S ∩ {8, 9, 10, 11}).card := by
    have hd1 : Disjoint (S ∩ {0, 1, 2, 3}) (S ∩ {4, 5, 6, 7}) :=
      (by decide : Disjoint ({0, 1, 2, 3} : Finset (Fin 12)) {4, 5, 6, 7}).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hd2 : Disjoint ((S ∩ {0, 1, 2, 3}) ∪ (S ∩ {4, 5, 6, 7})) (S ∩ {8, 9, 10, 11}) :=
      Finset.disjoint_union_left.mpr
        ⟨(by decide : Disjoint ({0, 1, 2, 3} : Finset (Fin 12)) {8, 9, 10, 11}).mono
            Finset.inter_subset_right Finset.inter_subset_right,
         (by decide : Disjoint ({4, 5, 6, 7} : Finset (Fin 12)) {8, 9, 10, 11}).mono
            Finset.inter_subset_right Finset.inter_subset_right⟩
    conv_lhs => rw [hU]
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
  have hC4_eq2 : (S ∩ {0, 1, 2, 3}).card = 2 →
      ∃ L ∈ ([[0, 2], [1, 3]] : List (List (Fin 12))), L.toFinset = S ∩ {0, 1, 2, 3} := fun hc => by
    obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hc
    have hx := Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self x {y})
    have hy := Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hnf : nineConfBool x y = false := (nineConfBool_eq_false_iff x y).mpr (hS x hx.1 y hy.1 hxy)
    have hchk : ∀ a ∈ ({0, 1, 2, 3} : Finset (Fin 12)), ∀ b ∈ ({0, 1, 2, 3} : Finset (Fin 12)),
        a ≠ b → nineConfBool a b = false →
        ((a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0)) ∨ ((a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1)) := by decide
    rcases hchk x hx.2 y hy.2 hxy hnf with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨[0, 2], by decide, by rw [heq]; decide⟩
    · exact ⟨[0, 2], by decide, by rw [heq]; decide⟩
    · exact ⟨[1, 3], by decide, by rw [heq]; decide⟩
    · exact ⟨[1, 3], by decide, by rw [heq]; decide⟩
  have hP1_eq2 : (S ∩ {4, 5, 6, 7}).card = 2 →
      ∃ L ∈ ([[4, 6], [4, 7], [5, 7]] : List (List (Fin 12))), L.toFinset = S ∩ {4, 5, 6, 7} := fun hc => by
    obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hc
    have hx := Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self x {y})
    have hy := Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hnf : nineConfBool x y = false := (nineConfBool_eq_false_iff x y).mpr (hS x hx.1 y hy.1 hxy)
    have hchk : ∀ a ∈ ({4, 5, 6, 7} : Finset (Fin 12)), ∀ b ∈ ({4, 5, 6, 7} : Finset (Fin 12)),
        a ≠ b → nineConfBool a b = false →
        ((a = 4 ∧ b = 6) ∨ (a = 6 ∧ b = 4)) ∨ ((a = 4 ∧ b = 7) ∨ (a = 7 ∧ b = 4)) ∨
        ((a = 5 ∧ b = 7) ∨ (a = 7 ∧ b = 5)) := by decide
    rcases hchk x hx.2 y hy.2 hxy hnf with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨[4, 6], by decide, by rw [heq]; decide⟩
    · exact ⟨[4, 6], by decide, by rw [heq]; decide⟩
    · exact ⟨[4, 7], by decide, by rw [heq]; decide⟩
    · exact ⟨[4, 7], by decide, by rw [heq]; decide⟩
    · exact ⟨[5, 7], by decide, by rw [heq]; decide⟩
    · exact ⟨[5, 7], by decide, by rw [heq]; decide⟩
  have hP2_eq2 : (S ∩ {8, 9, 10, 11}).card = 2 →
      ∃ L ∈ ([[8, 10], [8, 11], [9, 11]] : List (List (Fin 12))), L.toFinset = S ∩ {8, 9, 10, 11} := fun hc => by
    obtain ⟨x, y, hxy, heq⟩ := Finset.card_eq_two.mp hc
    have hx := Finset.mem_inter.mp (heq ▸ Finset.mem_insert_self x {y})
    have hy := Finset.mem_inter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self y))
    have hnf : nineConfBool x y = false := (nineConfBool_eq_false_iff x y).mpr (hS x hx.1 y hy.1 hxy)
    have hchk : ∀ a ∈ ({8, 9, 10, 11} : Finset (Fin 12)), ∀ b ∈ ({8, 9, 10, 11} : Finset (Fin 12)),
        a ≠ b → nineConfBool a b = false →
        ((a = 8 ∧ b = 10) ∨ (a = 10 ∧ b = 8)) ∨ ((a = 8 ∧ b = 11) ∨ (a = 11 ∧ b = 8)) ∨
        ((a = 9 ∧ b = 11) ∨ (a = 11 ∧ b = 9)) := by decide
    rcases hchk x hx.2 y hy.2 hxy hnf with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨[8, 10], by decide, by rw [heq]; decide⟩
    · exact ⟨[8, 10], by decide, by rw [heq]; decide⟩
    · exact ⟨[8, 11], by decide, by rw [heq]; decide⟩
    · exact ⟨[8, 11], by decide, by rw [heq]; decide⟩
    · exact ⟨[9, 11], by decide, by rw [heq]; decide⟩
    · exact ⟨[9, 11], by decide, by rw [heq]; decide⟩
  have hle5 : S.card ≤ 5 := by
    by_cases hc2 : (S ∩ {0, 1, 2, 3}).card = 2
    · obtain ⟨L0, hL0, hL0_eq⟩ := hC4_eq2 hc2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL0
      rcases hL0 with rfl | rfl
      · have h0S : (0 : Fin 12) ∈ S := (Finset.mem_inter.mp (hL0_eq ▸ (by decide : (0 : Fin 12) ∈ ([0, 2] : List (Fin 12)).toFinset))).1
        have h2S : (2 : Fin 12) ∈ S := (Finset.mem_inter.mp (hL0_eq ▸ (by decide : (2 : Fin 12) ∈ ([0, 2] : List (Fin 12)).toFinset))).1
        have hn4 : (4 : Fin 12) ∉ S := fun h => (nineConfBool_eq_true_iff 0 4).mp rfl (hS 0 h0S 4 h (by decide))
        have hn7 : (7 : Fin 12) ∉ S := fun h => (nineConfBool_eq_true_iff 2 7).mp rfl (hS 2 h2S 7 h (by decide))
        have hsub : S ∩ {4, 5, 6, 7} ⊆ S ∩ {5, 6} := fun x hx => by
          obtain ⟨hxS, hx4⟩ := Finset.mem_inter.mp hx
          have hchk : ∀ z ∈ ({4, 5, 6, 7} : Finset (Fin 12)), z = 4 ∨ z = 7 ∨ z ∈ ({5, 6} : Finset (Fin 12)) := by decide
          rcases hchk x hx4 with rfl | rfl | h56
          · exact (hn4 hxS).elim
          · exact (hn7 hxS).elim
          · exact Finset.mem_inter.mpr ⟨hxS, h56⟩
        have := (Finset.card_le_card hsub).trans (hpair_le1 5 6 rfl)
        omega
      · have h1S : (1 : Fin 12) ∈ S := (Finset.mem_inter.mp (hL0_eq ▸ (by decide : (1 : Fin 12) ∈ ([1, 3] : List (Fin 12)).toFinset))).1
        have h3S : (3 : Fin 12) ∈ S := (Finset.mem_inter.mp (hL0_eq ▸ (by decide : (3 : Fin 12) ∈ ([1, 3] : List (Fin 12)).toFinset))).1
        have hn8 : (8 : Fin 12) ∉ S := fun h => (nineConfBool_eq_true_iff 1 8).mp rfl (hS 1 h1S 8 h (by decide))
        have hn11 : (11 : Fin 12) ∉ S := fun h => (nineConfBool_eq_true_iff 3 11).mp rfl (hS 3 h3S 11 h (by decide))
        have hsub : S ∩ {8, 9, 10, 11} ⊆ S ∩ {9, 10} := fun x hx => by
          obtain ⟨hxS, hx4⟩ := Finset.mem_inter.mp hx
          have hchk : ∀ z ∈ ({8, 9, 10, 11} : Finset (Fin 12)), z = 8 ∨ z = 11 ∨ z ∈ ({9, 10} : Finset (Fin 12)) := by decide
          rcases hchk x hx4 with rfl | rfl | h910
          · exact (hn8 hxS).elim
          · exact (hn11 hxS).elim
          · exact Finset.mem_inter.mpr ⟨hxS, h910⟩
        have := (Finset.card_le_card hsub).trans (hpair_le1 9 10 rfl)
        omega
    · omega
  refine ⟨hle5, fun h5 => ?_⟩
  have hpack_of_eq : ∀ L : List (Fin 12), L.toFinset = S → nineIsPackList L = true := fun L hLS => by
    rw [nineIsPackList, List.all_eq_true]
    intro i hi
    rw [List.all_eq_true]
    intro j hj
    by_cases hij : i = j
    · simp [hij]
    · have hiS : i ∈ S := hLS ▸ List.mem_toFinset.mpr hi
      have hjS : j ∈ S := hLS ▸ List.mem_toFinset.mpr hj
      have hnf : nineConfBool i j = false := (nineConfBool_eq_false_iff i j).mpr (hS i hiS j hjS hij)
      simp [hnf]
  by_cases hc2 : (S ∩ {0, 1, 2, 3}).card = 2
  · obtain ⟨L0, hL0, hL0_eq⟩ := hC4_eq2 hc2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hL0
    rcases hL0 with rfl | rfl
    · have h0S : (0 : Fin 12) ∈ S := (Finset.mem_inter.mp (hL0_eq ▸ (by decide : (0 : Fin 12) ∈ ([0, 2] : List (Fin 12)).toFinset))).1
      have h2S : (2 : Fin 12) ∈ S := (Finset.mem_inter.mp (hL0_eq ▸ (by decide : (2 : Fin 12) ∈ ([0, 2] : List (Fin 12)).toFinset))).1
      have hn4 : (4 : Fin 12) ∉ S := fun h => (nineConfBool_eq_true_iff 0 4).mp rfl (hS 0 h0S 4 h (by decide))
      have hn7 : (7 : Fin 12) ∉ S := fun h => (nineConfBool_eq_true_iff 2 7).mp rfl (hS 2 h2S 7 h (by decide))
      have hsub56 : S ∩ {4, 5, 6, 7} ⊆ S ∩ {5, 6} := fun x hx => by
        obtain ⟨hxS, hx4⟩ := Finset.mem_inter.mp hx
        have hchk : ∀ z ∈ ({4, 5, 6, 7} : Finset (Fin 12)), z = 4 ∨ z = 7 ∨ z ∈ ({5, 6} : Finset (Fin 12)) := by decide
        rcases hchk x hx4 with rfl | rfl | h56
        · exact (hn4 hxS).elim
        · exact (hn7 hxS).elim
        · exact Finset.mem_inter.mpr ⟨hxS, h56⟩
      have hP1_1 : (S ∩ {4, 5, 6, 7}).card = 1 := by
        have := (Finset.card_le_card hsub56).trans (hpair_le1 5 6 rfl); omega
      have hP2_2 : (S ∩ {8, 9, 10, 11}).card = 2 := by omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hP1_1
      have hz_in : z ∈ ([5, 6] : List (Fin 12)) := by
        have := (Finset.mem_inter.mp (hsub56 (hz_eq ▸ Finset.mem_singleton_self z))).2
        have hchk : ∀ w ∈ ({5, 6} : Finset (Fin 12)), w ∈ ([5, 6] : List (Fin 12)) := by decide
        exact hchk z this
      obtain ⟨L2, hL2, hL2_eq⟩ := hP2_eq2 hP2_2
      refine ⟨[0, 2] ++ [z] ++ L2, ?_, ?_, hpack_of_eq _ ?_⟩
      · have hmem : ∀ w ∈ ([5, 6] : List (Fin 12)), ∀ c ∈ ([[8, 10], [8, 11], [9, 11]] : List (List (Fin 12))),
            ([0, 2] ++ [w] ++ c) ∈ nineCandLists := by decide
        exact hmem z hz_in L2 hL2
      · rw [List.toFinset_append, List.toFinset_append, hL0_eq, hL2_eq, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq, ← hz_eq, ← hU]
      · rw [List.toFinset_append, List.toFinset_append, hL0_eq, hL2_eq, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq, ← hz_eq, ← hU]
    · have h1S : (1 : Fin 12) ∈ S := (Finset.mem_inter.mp (hL0_eq ▸ (by decide : (1 : Fin 12) ∈ ([1, 3] : List (Fin 12)).toFinset))).1
      have h3S : (3 : Fin 12) ∈ S := (Finset.mem_inter.mp (hL0_eq ▸ (by decide : (3 : Fin 12) ∈ ([1, 3] : List (Fin 12)).toFinset))).1
      have hn8 : (8 : Fin 12) ∉ S := fun h => (nineConfBool_eq_true_iff 1 8).mp rfl (hS 1 h1S 8 h (by decide))
      have hn11 : (11 : Fin 12) ∉ S := fun h => (nineConfBool_eq_true_iff 3 11).mp rfl (hS 3 h3S 11 h (by decide))
      have hsub910 : S ∩ {8, 9, 10, 11} ⊆ S ∩ {9, 10} := fun x hx => by
        obtain ⟨hxS, hx4⟩ := Finset.mem_inter.mp hx
        have hchk : ∀ z ∈ ({8, 9, 10, 11} : Finset (Fin 12)), z = 8 ∨ z = 11 ∨ z ∈ ({9, 10} : Finset (Fin 12)) := by decide
        rcases hchk x hx4 with rfl | rfl | h910
        · exact (hn8 hxS).elim
        · exact (hn11 hxS).elim
        · exact Finset.mem_inter.mpr ⟨hxS, h910⟩
      have hP2_1 : (S ∩ {8, 9, 10, 11}).card = 1 := by
        have := (Finset.card_le_card hsub910).trans (hpair_le1 9 10 rfl); omega
      have hP1_2 : (S ∩ {4, 5, 6, 7}).card = 2 := by omega
      obtain ⟨z, hz_eq⟩ := Finset.card_eq_one.mp hP2_1
      have hz_in : z ∈ ([9, 10] : List (Fin 12)) := by
        have := (Finset.mem_inter.mp (hsub910 (hz_eq ▸ Finset.mem_singleton_self z))).2
        have hchk : ∀ w ∈ ({9, 10} : Finset (Fin 12)), w ∈ ([9, 10] : List (Fin 12)) := by decide
        exact hchk z this
      obtain ⟨L1, hL1, hL1_eq⟩ := hP1_eq2 hP1_2
      refine ⟨[1, 3] ++ L1 ++ [z], ?_, ?_, hpack_of_eq _ ?_⟩
      · have hmem : ∀ b ∈ ([[4, 6], [4, 7], [5, 7]] : List (List (Fin 12))), ∀ w ∈ ([9, 10] : List (Fin 12)),
            ([1, 3] ++ b ++ [w]) ∈ nineCandLists := by decide
        exact hmem L1 hL1 z hz_in
      · rw [List.toFinset_append, List.toFinset_append, hL0_eq, hL1_eq, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq, ← hz_eq, ← hU]
      · rw [List.toFinset_append, List.toFinset_append, hL0_eq, hL1_eq, List.toFinset_cons,
          List.toFinset_nil, insert_empty_eq, ← hz_eq, ← hU]
  · have hc1 : (S ∩ {0, 1, 2, 3}).card = 1 := by omega
    have hP1_2 : (S ∩ {4, 5, 6, 7}).card = 2 := by omega
    have hP2_2 : (S ∩ {8, 9, 10, 11}).card = 2 := by omega
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hc1
    have hx_in : x ∈ ([0, 1, 2, 3] : List (Fin 12)) := by
      have := (Finset.mem_inter.mp (hx_eq ▸ Finset.mem_singleton_self x)).2
      have hchk : ∀ w ∈ ({0, 1, 2, 3} : Finset (Fin 12)), w ∈ ([0, 1, 2, 3] : List (Fin 12)) := by decide
      exact hchk x this
    obtain ⟨L1, hL1, hL1_eq⟩ := hP1_eq2 hP1_2
    obtain ⟨L2, hL2, hL2_eq⟩ := hP2_eq2 hP2_2
    have hEqS : ([x] ++ L1 ++ L2).toFinset = S := by
      rw [List.toFinset_append, List.toFinset_append, hL1_eq, hL2_eq, List.toFinset_cons,
        List.toFinset_nil, insert_empty_eq, ← hx_eq, ← hU]
    refine ⟨[x] ++ L1 ++ L2, ?_, hEqS, hpack_of_eq _ hEqS⟩
    have hmem : ∀ w ∈ ([0, 1, 2, 3] : List (Fin 12)),
        ∀ b ∈ ([[4, 6], [4, 7], [5, 7]] : List (List (Fin 12))),
        ∀ c ∈ ([[8, 10], [8, 11], [9, 11]] : List (List (Fin 12))),
        ([w] ++ b ++ c) ∈ nineCandLists := by decide
    exact hmem x hx_in L1 hL1 L2 hL2

/-- **Nine-Vertex `K₄`-Free All-Activity-Maximizer Obstruction & Selected-vs-Full Separation (Astra #127 §6.2):**
On `nineDigraph` (`9` vertices, `22` arcs, `K₄`-free), the 12-row selected family `nineSelF` has
`ν(F_sel) = 5`, `τ(F_sel) = 6`, EVERY activity-maximizing maximum packing has `A = 4, D = 1, t = 0`
and forces ALL `3` arcs of its unique inactive center (`f = 3`), while the FULL host has
`nuC3 nineDigraph = 6 ∧ tauC3 nineDigraph = 6`! -/
theorem nine_vertex_k4Free_all_actMax_three_forced :
    nineDigraph.IsOriented ∧ K4Free nineDigraph ∧
    Fintype.card (Arc nineDigraph) = 22 ∧ nineSelF.card = 12 ∧
    nuSel nineDigraph nineSelF = 5 ∧ tauSel nineDigraph nineSelF = 6 ∧
    (∀ M : Finset (DirTri nineDigraph), IsActivityMaxPacking nineDigraph nineSelF M →
      (activeCenters nineDigraph nineSelF M).card = 4 ∧
      (inactiveCenters nineDigraph nineSelF M).card = 1 ∧
      (residualRows nineDigraph nineSelF M).card = 0 ∧
      (forcedInactiveArcs nineDigraph nineSelF M).card = 3 ∧
      ∃ J ∈ inactiveCenters nineDigraph nineSelF M,
        triArcs nineDigraph J ⊆ forcedInactiveArcs nineDigraph nineSelF M) ∧
    nuC3 nineDigraph = 6 ∧ tauC3 nineDigraph = 6 := by
  have harc_card : Fintype.card (Arc nineDigraph) = 22 := by
    have heq : (Finset.univ : Finset (Arc nineDigraph)).image Subtype.val =
        (Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p => nineAdjBool p.1 p.2 = true := by
      ext p; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
      exact ⟨fun ⟨a, ha⟩ => ha ▸ a.2, fun hp => ⟨⟨p, hp⟩, rfl⟩⟩
    calc Fintype.card (Arc nineDigraph)
        = ((Finset.univ : Finset (Arc nineDigraph)).image Subtype.val).card := by
            rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ]
      _ = ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p => nineAdjBool p.1 p.2 = true).card := by rw [heq]
      _ = 22 := by decide
  have hF_card : nineSelF.card = 12 := by
    rw [nineSelF, Finset.card_image_of_injective _ nineSelRow_inj, Finset.card_univ, Fintype.card_fin]
  let c0 : Arc nineDigraph := ⟨(0, 1), rfl⟩
  let c1 : Arc nineDigraph := ⟨(0, 5), rfl⟩
  let c2 : Arc nineDigraph := ⟨(4, 1), rfl⟩
  let c3 : Arc nineDigraph := ⟨(4, 5), rfl⟩
  let c4 : Arc nineDigraph := ⟨(6, 1), rfl⟩
  let c5 : Arc nineDigraph := ⟨(6, 5), rfl⟩
  let C6 : Finset (Arc nineDigraph) := {c0, c1, c2, c3, c4, c5}
  have hC6_card_le : C6.card ≤ 6 :=
    (Finset.card_insert_le c0 {c1, c2, c3, c4, c5}).trans
      (Nat.add_le_add_right ((Finset.card_insert_le c1 {c2, c3, c4, c5}).trans
        (Nat.add_le_add_right ((Finset.card_insert_le c2 {c3, c4, c5}).trans
          (Nat.add_le_add_right ((Finset.card_insert_le c3 {c4, c5}).trans
            (Nat.add_le_add_right ((Finset.card_insert_le c4 {c5}).trans (by simp)) 1)) 1)) 1)) 1)
  have hC6_cov_univ : IsTriCover nineDigraph Finset.univ C6 := by
    intro T _
    rcases T with ⟨⟨a, b, c⟩, hab, hbc, hca, _, _⟩
    have hhit : ∀ x y z : Fin 9, nineAdjBool x y = true → nineAdjBool y z = true → nineAdjBool z x = true →
        ∃ p ∈ ({(0, 1), (0, 5), (4, 1), (4, 5), (6, 1), (6, 5)} : Finset (Fin 9 × Fin 9)),
          p = (x, y) ∨ p = (y, z) ∨ p = (z, x) := by decide
    obtain ⟨p, hp, hmem⟩ := hhit a b c hab hbc hca
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨c0, by simp [C6], hmem⟩
    · exact ⟨c1, by simp [C6], hmem⟩
    · exact ⟨c2, by simp [C6], hmem⟩
    · exact ⟨c3, by simp [C6], hmem⟩
    · exact ⟨c4, by simp [C6], hmem⟩
    · exact ⟨c5, by simp [C6], hmem⟩
  have htauSel_le : tauSel nineDigraph nineSelF ≤ 6 :=
    (tauSel_le_card fun R _ => hC6_cov_univ R (Finset.mem_univ R)).trans hC6_card_le
  have htauUniv_le : tauC3 nineDigraph ≤ 6 := by
    rw [← tauSel_univ_eq_tauC3]; exact (tauSel_le_card hC6_cov_univ).trans hC6_card_le
  have htauSel_ge : 6 ≤ tauSel nineDigraph nineSelF := by
    obtain ⟨C, hC, hCc⟩ := exists_min_triCover nineDigraph nineSelF
    have hcap2 : ∀ e : Arc nineDigraph, (nineSelF.filter fun T => triHasArc nineDigraph T e).card ≤ 2 := by
      intro e
      have himg : ((Finset.univ : Finset (Fin 12)).filter fun i => e.1 ∈ nineArcsList i).image nineSelRow =
          nineSelF.filter fun T => triHasArc nineDigraph T e := by
        ext T; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, nineSelF]
        exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ ⟨⟨i, rfl⟩, (nineSelRow_arcs i e).mpr (by simpa [nineArcs] using hi)⟩,
          fun ⟨⟨i, heq⟩, hT⟩ => ⟨i, by simpa [nineArcs] using (nineSelRow_arcs i e).mp (heq ▸ hT), heq⟩⟩
      rw [← himg, Finset.card_image_of_injective _ nineSelRow_inj]
      have hchk : ∀ p : Fin 9 × Fin 9, nineAdjBool p.1 p.2 = true →
          ((List.finRange 12).filter fun i => (nineArcsList i).contains p).length ≤ 2 := by decide
      have hlen : ((Finset.univ : Finset (Fin 12)).filter fun i => e.1 ∈ nineArcsList i).card =
          ((List.finRange 12).filter fun i => (nineArcsList i).contains e.1).length := by
        have hnd : ((List.finRange 12).filter fun i => (nineArcsList i).contains e.1).Nodup :=
          (List.nodup_finRange 12).filter _
        rw [← List.toFinset_card_of_nodup hnd]
        congr 1; ext i; simp [List.contains_eq_mem]
      rw [hlen]; exact hchk e.1 e.2
    have hsub : nineSelF ⊆ C.biUnion fun e => nineSelF.filter fun T => triHasArc nineDigraph T e := fun T hT => by
      obtain ⟨e, heC, hTe⟩ := hC T hT
      exact Finset.mem_biUnion.mpr ⟨e, heC, Finset.mem_filter.mpr ⟨hT, hTe⟩⟩
    have h12 := calc 12 = nineSelF.card := hF_card.symm
      _ ≤ (C.biUnion fun e => nineSelF.filter fun T => triHasArc nineDigraph T e).card := Finset.card_le_card hsub
      _ ≤ ∑ e ∈ C, (nineSelF.filter fun T => triHasArc nineDigraph T e).card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ C, 2 := Finset.sum_le_sum fun e _ => hcap2 e
      _ = 2 * C.card := by simp [mul_comm]
    omega
  have htauSel : tauSel nineDigraph nineSelF = 6 := le_antisymm htauSel_le htauSel_ge
  have hnuUniv_ge : 6 ≤ nuC3 nineDigraph := by
    rw [← nuSel_univ_eq_nuC3]
    let tExtra : DirTri nineDigraph := mkNineTri 2 4 5 rfl rfl rfl
    let f6 : Fin 6 → DirTri nineDigraph :=
      ![nineSelRow 0, nineSelRow 2, nineSelRow 5, nineSelRow 10, nineSelRow 8, tExtra]
    let a6 : Fin 6 → List (Fin 9 × Fin 9) :=
      ![nineArcsList 0, nineArcsList 2, nineArcsList 5, nineArcsList 10, nineArcsList 8, [(2, 4), (4, 5), (5, 2)]]
    have hf6_arcs : ∀ (i : Fin 6) (e : Arc nineDigraph), triHasArc nineDigraph (f6 i) e ↔ e.1 ∈ a6 i := by
      intro i e
      fin_cases i
      · simpa [f6, a6, nineArcs] using nineSelRow_arcs 0 e
      · simpa [f6, a6, nineArcs] using nineSelRow_arcs 2 e
      · simpa [f6, a6, nineArcs] using nineSelRow_arcs 5 e
      · simpa [f6, a6, nineArcs] using nineSelRow_arcs 10 e
      · simpa [f6, a6, nineArcs] using nineSelRow_arcs 8 e
      · dsimp [f6, a6, tExtra, mkNineTri]; rw [triHasArc_mkTri]; simp
    have hf6_disj : ∀ i j : Fin 6, i ≠ j → Disjoint (triArcs nineDigraph (f6 i)) (triArcs nineDigraph (f6 j)) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro e h1 h2
      have h1' := (hf6_arcs i e).mp (mem_triArcs.mp h1)
      have h2' := (hf6_arcs j e).mp (mem_triArcs.mp h2)
      have hchk : ∀ x y : Fin 6, x ≠ y → ((a6 x).any fun p => (a6 y).contains p) = false := by decide
      have hnf := hchk i j hij
      have htr : ((a6 i).any fun p => (a6 j).contains p) = true :=
        List.any_eq_true.mpr ⟨e.1, h1', by simp [List.contains_eq_mem, h2']⟩
      rw [htr] at hnf; exact Bool.noConfusion hnf
    have hf6_inj : Function.Injective f6 := fun i j hij => by
      by_contra hne
      obtain ⟨e, he⟩ := triArcs_nonempty (f6 i)
      exact Finset.disjoint_left.mp (hf6_disj i j hne) he (hij ▸ he)
    have hpack : IsTriPacking nineDigraph Finset.univ (Finset.univ.image f6) :=
      ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
        exact hf6_disj i j (fun h => hne (congrArg f6 h))⟩
    have hc6 : (Finset.univ.image f6).card = 6 := by
      rw [Finset.card_image_of_injective _ hf6_inj, Finset.card_univ, Fintype.card_fin]
    exact hc6 ▸ card_le_nuSel hpack
  have hnuUniv_le : nuC3 nineDigraph ≤ tauC3 nineDigraph := by
    rw [← nuSel_univ_eq_nuC3, ← tauSel_univ_eq_tauC3]; exact nuSel_le_tauSel nineDigraph Finset.univ
  have hnuUniv : nuC3 nineDigraph = 6 := by omega
  have htauUniv : tauC3 nineDigraph = 6 := by omega
  have hbridge_act : ∀ L : List (Fin 12), L.Nodup →
      activeCenters nineDigraph nineSelF (L.toFinset.image nineSelRow) =
        (nineActList L).toFinset.image nineSelRow := by
    intro L hnd
    have hfilt_eq_singleton : ∀ (r i : Fin 12), i ∈ L →
        (((L.filter fun j => nineConfBool r j) == [i]) = true ↔
        ∀ j ∈ L, nineConfBool r j = true ↔ j = i) := by
      intro r i hiL
      rw [beq_iff_eq]
      constructor
      · intro h j hjL
        constructor
        · intro hc
          have hmem : j ∈ L.filter fun j => nineConfBool r j := List.mem_filter.mpr ⟨hjL, hc⟩
          rw [h] at hmem; simpa using hmem
        · rintro rfl
          have hmem : j ∈ L.filter fun k => nineConfBool r k := by rw [h]; simp
          exact (List.mem_filter.mp hmem).2
      · intro hall
        have hnd' : (L.filter fun j => nineConfBool r j).Nodup := hnd.filter _
        have hmem_iff : ∀ j, (j ∈ L.filter fun k => nineConfBool r k) ↔ j = i := fun j => by
          rw [List.mem_filter]
          exact ⟨fun ⟨hj, hc⟩ => (hall j hj).mp hc, fun h => h ▸ ⟨hiL, (hall i hiL).mpr rfl⟩⟩
        have hlen1 : (L.filter fun j => nineConfBool r j).length = 1 := by
          rw [← List.toFinset_card_of_nodup hnd']
          have hts : (L.filter fun j => nineConfBool r j).toFinset = {i} := by
            ext j; rw [List.mem_toFinset, Finset.mem_singleton]; exact hmem_iff j
          rw [hts, Finset.card_singleton]
        match hL : L.filter fun j => nineConfBool r j, hlen1 with
        | [a], _ =>
          have ha : a = i := (hmem_iff a).mp (by rw [hL]; simp)
          simp [ha]
    ext T; simp only [activeCenters, Finset.mem_filter, Finset.mem_image, List.mem_toFinset,
      nineActList, List.mem_filter, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, List.mem_finRange, true_and]
    constructor
    · rintro ⟨⟨i, hiL, rfl⟩, R, hR⟩
      rw [mem_privComps_iff_contacts_eq_singleton (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hiL))] at hR
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hR.1).1
      have hrnL : r ∉ L := fun hr => (Finset.mem_sdiff.mp hR.1).2 (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hr))
      refine ⟨i, ⟨hiL, r, hrnL, (hfilt_eq_singleton r i hiL).mpr fun j hjL => ?_⟩, rfl⟩
      have hcon := congrArg (fun s => nineSelRow j ∈ s) hR.2
      simp only [mem_contacts, Finset.mem_image, List.mem_toFinset, Finset.mem_singleton,
        nineSelRow_inj.eq_iff, exists_eq_right, nineSelRow_disjoint_iff] at hcon
      rw [nineConfBool_eq_true_iff]
      exact ⟨fun hnd => (iff_of_eq hcon).mp ⟨hjL, hnd⟩, fun h => ((iff_of_eq hcon).mpr h).2⟩
    · rintro ⟨i, ⟨hiL, r, hrnL, hfl⟩, rfl⟩
      have hall := (hfilt_eq_singleton r i hiL).mp hfl
      refine ⟨⟨i, hiL, rfl⟩, nineSelRow r, ?_⟩
      rw [mem_privComps_iff_contacts_eq_singleton (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hiL))]
      refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun h => by
        obtain ⟨j, hjL, heq⟩ := Finset.mem_image.mp h
        exact hrnL (nineSelRow_inj heq ▸ List.mem_toFinset.mp hjL)⟩, ?_⟩
      ext X; simp only [mem_contacts, Finset.mem_image, List.mem_toFinset, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨j, hjL, rfl⟩, hnd⟩
        rw [(hall j hjL).mp ((nineConfBool_eq_true_iff r j).mpr (fun hd => hnd ((nineSelRow_disjoint_iff r j).mpr hd)))]
      · rintro rfl
        exact ⟨⟨i, hiL, rfl⟩, fun hd =>
          (nineConfBool_eq_true_iff r i).mp ((hall i hiL).mpr rfl) ((nineSelRow_disjoint_iff r i).mp hd)⟩
  let L0 : List (Fin 12) := [0, 2, 5, 8, 11]
  let M0 : Finset (DirTri nineDigraph) := L0.toFinset.image nineSelRow
  have hM0_pack : IsTriPacking nineDigraph nineSelF M0 :=
    ⟨Finset.image_subset_image (Finset.subset_univ _), fun t₁ h1 t₂ h2 hne => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
      have hchk : nineIsPackList L0 = true := rfl
      have hnf : nineConfBool i j = false := by
        have := (List.all_eq_true.mp (List.all_eq_true.mp hchk i (List.mem_toFinset.mp hi)) j (List.mem_toFinset.mp hj))
        have hij : (i == j) = false := beq_false_of_ne (fun h => hne (congrArg nineSelRow h))
        simpa [hij] using this
      exact (nineSelRow_disjoint_iff i j).mpr ((nineConfBool_eq_false_iff i j).mp hnf)⟩
  have hM0_card : M0.card = 5 := by
    rw [Finset.card_image_of_injective _ nineSelRow_inj, List.toFinset_card_of_nodup (by decide)]; rfl
  have hM0_act : (activeCenters nineDigraph nineSelF M0).card = 4 := by
    rw [hbridge_act L0 (by decide), Finset.card_image_of_injective _ nineSelRow_inj,
      List.toFinset_card_of_nodup (by decide)]; rfl
  have hnuSel_le : nuSel nineDigraph nineSelF ≤ 5 := by
    obtain ⟨P, hP, hPc⟩ := exists_max_triPacking nineDigraph nineSelF
    let S := Finset.univ.filter fun i => nineSelRow i ∈ P
    have hSP : S.image nineSelRow = P := by
      ext T; simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hTP => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hP.1 hTP); exact ⟨i, hTP, rfl⟩⟩
    have hS_pack : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (nineArcs i) (nineArcs j) := fun i hi j hj hij =>
      (nineSelRow_disjoint_iff i j).mp (hP.2 _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
        (fun h => hij (nineSelRow_inj h)))
    rw [← hPc, ← hSP, Finset.card_image_of_injective _ nineSelRow_inj]
    exact (nine_pack_struct S hS_pack).1
  have hnuSel : nuSel nineDigraph nineSelF = 5 :=
    le_antisymm hnuSel_le (hM0_card ▸ card_le_nuSel hM0_pack)
  have hcheck4 : ∀ (L : List (Fin 12)) (j0 : Fin 12),
      L.Nodup →
      nineIsPackList L = true →
      L.length = 5 →
      j0 ∈ L →
      ((nineActList L).toFinset = L.toFinset.erase j0) →
      ((List.finRange 12).all fun r => L.contains r ||
        (nineActList L).any (fun i => (List.finRange 12).any fun p =>
          !(L.contains p) && ((L.filter fun k => nineConfBool p k) == [i]) &&
          (nineArcsList r).any fun q => (nineArcsList i).contains q && (nineArcsList p).contains q) ||
        nineConfBool r j0) = true →
      ((nineArcsList j0).all fun q => (List.finRange 12).any fun r =>
        !(L.contains r) && (nineArcsList r).contains q &&
        (nineActList L).all fun i => (List.finRange 12).all fun p =>
          L.contains p || !((L.filter fun k => nineConfBool p k) == [i]) ||
          !((nineArcsList r).any fun a => (nineArcsList i).contains a && (nineArcsList p).contains a)) = true →
      let M := L.toFinset.image nineSelRow
      (activeCenters nineDigraph nineSelF M).card = 4 ∧
      (inactiveCenters nineDigraph nineSelF M).card = 1 ∧
      (residualRows nineDigraph nineSelF M).card = 0 ∧
      (forcedInactiveArcs nineDigraph nineSelF M).card = 3 ∧
      ∃ J ∈ inactiveCenters nineDigraph nineSelF M,
        triArcs nineDigraph J ⊆ forcedInactiveArcs nineDigraph nineSelF M := by
    intro L j0 hnd hLp hL5 hj0 hact_eq hno_res_b hall_forced_b
    let M := L.toFinset.image nineSelRow
    have hMp : IsTriPacking nineDigraph nineSelF M :=
      ⟨Finset.image_subset_image (Finset.subset_univ _), fun t₁ h1 t₂ h2 hne => by
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h2
        have hij : (i == j) = false := beq_false_of_ne (fun h => hne (congrArg nineSelRow h))
        have hnf : nineConfBool i j = false := by
          simpa [hij] using List.all_eq_true.mp (List.all_eq_true.mp hLp i (List.mem_toFinset.mp hi)) j (List.mem_toFinset.mp hj)
        exact (nineSelRow_disjoint_iff i j).mpr ((nineConfBool_eq_false_iff i j).mp hnf)⟩
    have hMc : M.card = 5 := by
      rw [Finset.card_image_of_injective _ nineSelRow_inj, List.toFinset_card_of_nodup hnd, hL5]
    have hM1 : IsLocallyExchangeMax nineDigraph nineSelF M 1 :=
      isLocallyExchangeMax_of_max hMp (by rw [hMc, hnuSel]) 1
    have hA_eq : activeCenters nineDigraph nineSelF M = (nineActList L).toFinset.image nineSelRow :=
      hbridge_act L hnd
    have hA_card : (activeCenters nineDigraph nineSelF M).card = 4 := by
      rw [hA_eq, Finset.card_image_of_injective _ nineSelRow_inj, hact_eq,
        Finset.card_erase_of_mem (List.mem_toFinset.mpr hj0), List.toFinset_card_of_nodup hnd, hL5]
    have hI_eq : inactiveCenters nineDigraph nineSelF M = {nineSelRow j0} := by
      ext T
      have hpart := activeCenters_add_inactiveCenters nineDigraph nineSelF M
      have hD1 : (inactiveCenters nineDigraph nineSelF M).card = 1 := by omega
      have hj0_in : nineSelRow j0 ∈ inactiveCenters nineDigraph nineSelF M := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hj0), fun hne => ?_⟩
        have hmem : nineSelRow j0 ∈ activeCenters nineDigraph nineSelF M :=
          Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hj0), hne⟩
        rw [hA_eq, Finset.mem_image] at hmem
        obtain ⟨i, hi, heq⟩ := hmem
        rw [nineSelRow_inj heq, hact_eq] at hi
        exact (Finset.mem_erase.mp hi).1 rfl
      have hEq := (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hj0_in)
        (by rw [hD1, Finset.card_singleton])).symm
      rw [hEq]
    have hD_card : (inactiveCenters nineDigraph nineSelF M).card = 1 := by rw [hI_eq, Finset.card_singleton]
    have hanc_in : ∀ i ∈ nineActList L, ∀ p : Fin 12, p ∉ L →
        (L.filter fun k => nineConfBool p k) = [i] →
        (anchorArc nineDigraph nineSelF M (nineSelRow i)).1 ∈ nineArcsList i ∧
        (anchorArc nineDigraph nineSelF M (nineSelRow i)).1 ∈ nineArcsList p := fun i hi p hpn hcon => by
      have hiL : i ∈ L := (List.mem_filter.mp hi).1
      have hiM : nineSelRow i ∈ M := Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hiL)
      have hp_priv : nineSelRow p ∈ privComps nineDigraph nineSelF M (nineSelRow i) := by
        rw [mem_privComps_iff_contacts_eq_singleton hiM]
        refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun h => by
          obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp h
          exact hpn (nineSelRow_inj heq ▸ List.mem_toFinset.mp hj)⟩, ?_⟩
        ext X; simp only [mem_contacts, M, Finset.mem_image, List.mem_toFinset, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨k, hkL, rfl⟩, hnd'⟩
          have hk : k ∈ L.filter fun k => nineConfBool p k :=
            List.mem_filter.mpr ⟨hkL, (nineConfBool_eq_true_iff p k).mpr fun hd => hnd' ((nineSelRow_disjoint_iff p k).mpr hd)⟩
          rw [hcon] at hk; simp only [List.mem_singleton] at hk; rw [hk]
        · rintro rfl
          have hi' : i ∈ L.filter fun k => nineConfBool p k := by rw [hcon]; simp
          exact ⟨⟨i, hiL, rfl⟩, fun hd => (nineConfBool_eq_true_iff p i).mp (List.mem_filter.mp hi').2
            ((nineSelRow_disjoint_iff p i).mp hd)⟩
      have hsp := anchorArc_spec hM1 (hA_eq ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hi))
      exact ⟨by simpa [nineArcs] using (nineSelRow_arcs i _).mp hsp.1,
             by simpa [nineArcs] using (nineSelRow_arcs p _).mp (hsp.2 _ hp_priv)⟩
    have hanc_eq_of_inter : ∀ i ∈ nineActList L, ∀ p : Fin 12, p ∉ L →
        (L.filter fun k => nineConfBool p k) = [i] →
        ∀ q, q ∈ nineArcsList i → q ∈ nineArcsList p →
          q = (anchorArc nineDigraph nineSelF M (nineSelRow i)).1 := fun i hi p hpn hcon q hqi hqp => by
      have ha := hanc_in i hi p hpn hcon
      have hip : i ≠ p := fun h => hpn (h ▸ (List.mem_filter.mp hi).1)
      have hval : ∀ k : Fin 12, ∀ u ∈ nineArcsList k, nineAdjBool u.1 u.2 = true := by decide
      by_contra hne
      have heq_row := dirTri_unique_of_two_arcs_general (e₁ := ⟨q, hval i q hqi⟩)
        (e₂ := anchorArc nineDigraph nineSelF M (nineSelRow i))
        (fun h => hne (congrArg Subtype.val h))
        ((nineSelRow_arcs i _).mpr (by simpa [nineArcs] using hqi))
        ((nineSelRow_arcs i _).mpr (by simpa [nineArcs] using ha.1))
        ((nineSelRow_arcs p _).mpr (by simpa [nineArcs] using hqp))
        ((nineSelRow_arcs p _).mpr (by simpa [nineArcs] using ha.2))
      exact hip (nineSelRow_inj heq_row)
    have hres_emp : residualRows nineDigraph nineSelF M = ∅ := by
      rw [residualRows_eq_afterAnchors_zero_inactive hM1, Finset.eq_empty_iff_forall_notMem]
      intro R hR
      obtain ⟨hRa, h0⟩ := Finset.mem_filter.mp hR
      obtain ⟨hRFM, hdisjA⟩ := Finset.mem_filter.mp hRa
      obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hRFM).1
      have hrnL : r ∉ L := fun h => (Finset.mem_sdiff.mp hRFM).2 (Finset.mem_image_of_mem _ (List.mem_toFinset.mpr h))
      have hbr := List.all_eq_true.mp hno_res_b r (List.mem_finRange r)
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, hrnL, false_or,
        List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.mem_finRange, true_and, beq_iff_eq] at hbr
      rcases hbr with ⟨i, hi, p, ⟨hpn, hcon⟩, q, hqr, hqi, hqp⟩ | hcj0
      · have hqeq := hanc_eq_of_inter i hi p hpn hcon q hqi hqp
        exact Finset.disjoint_left.mp hdisjA
          (mem_triArcs.mpr ((nineSelRow_arcs r _).mpr (by simpa [nineArcs, ← hqeq] using hqr)))
          (Finset.mem_image_of_mem _ (hA_eq ▸ Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hi)))
      · have hnd0 := (nineConfBool_eq_true_iff r j0).mp hcj0
        have hj0_c : nineSelRow j0 ∈ contacts nineDigraph M (nineSelRow r) ∩ inactiveCenters nineDigraph nineSelF M :=
          Finset.mem_inter.mpr ⟨mem_contacts.mpr ⟨Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hj0),
            fun hd => hnd0 ((nineSelRow_disjoint_iff r j0).mp hd)⟩,
            hI_eq ▸ Finset.mem_singleton_self _⟩
        have := Finset.card_pos.mpr ⟨_, hj0_c⟩; omega
    have hJ_sub : triArcs nineDigraph (nineSelRow j0) ⊆ forcedInactiveArcs nineDigraph nineSelF M := by
      intro e he
      have hqe : e.1 ∈ nineArcsList j0 := by simpa [nineArcs] using (nineSelRow_arcs j0 e).mp (mem_triArcs.mp he)
      have hbf := List.all_eq_true.mp hall_forced_b e.1 hqe
      simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true, Bool.not_eq_true',
        List.contains_eq_mem, decide_eq_false_iff_not, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true, beq_eq_false_iff_ne] at hbf
      obtain ⟨r, ⟨hrnL, hqr⟩, hdisj_all⟩ := hbf
      have hr_ia : nineSelRow r ∈ iaRows nineDigraph nineSelF M := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
          ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun h => by
            obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp h
            exact hrnL (nineSelRow_inj heq ▸ List.mem_toFinset.mp hk)⟩,
          Finset.disjoint_right.mpr fun a haA haR => ?_⟩, ?_⟩
        · obtain ⟨I, hIa, rfl⟩ := Finset.mem_image.mp haA
          obtain ⟨i, hi_fs, rfl⟩ := Finset.mem_image.mp (hA_eq ▸ hIa)
          have hi : i ∈ nineActList L := List.mem_toFinset.mp hi_fs
          have hi_spec := (List.mem_filter.mp hi).2
          simp only [List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
            Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, beq_iff_eq] at hi_spec
          obtain ⟨p, hpn, hcon⟩ := hi_spec
          have hda := hdisj_all i hi p trivial
          rcases hda with (hp_in | hne_con) | hno_any
          · exact hpn hp_in
          · exact hne_con hcon
          · have ha_ip := hanc_in i hi p hpn hcon
            have ha_r : (anchorArc nineDigraph nineSelF M (nineSelRow i)).1 ∈ nineArcsList r := by
              simpa [nineArcs] using (nineSelRow_arcs r _).mp (mem_triArcs.mp haR)
            have htr : ((nineArcsList r).any fun a => decide (a ∈ nineArcsList i) && decide (a ∈ nineArcsList p)) = true :=
              List.any_eq_true.mpr ⟨_, ha_r, by simp [ha_ip.1, ha_ip.2]⟩
            rw [htr] at hno_any; exact Bool.noConfusion hno_any
        · rw [hI_eq]
          have h0in : nineSelRow j0 ∈ contacts nineDigraph M (nineSelRow r) :=
            mem_contacts.mpr ⟨Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hj0),
              Finset.not_disjoint_iff.mpr ⟨e, mem_triArcs.mpr ((nineSelRow_arcs r e).mpr (by simpa [nineArcs] using hqr)), he⟩⟩
          have heq : contacts nineDigraph M (nineSelRow r) ∩ {nineSelRow j0} = {nineSelRow j0} := by
            ext x; simp [Finset.mem_singleton, h0in]
          rw [heq, Finset.card_singleton]
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨nineSelRow j0, hI_eq ▸ Finset.mem_singleton_self _, he⟩,
        Finset.mem_biUnion.mpr ⟨nineSelRow r, hr_ia, mem_triArcs.mpr ((nineSelRow_arcs r e).mpr (by simpa [nineArcs] using hqr))⟩⟩
    have hforced_eq : forcedInactiveArcs nineDigraph nineSelF M = triArcs nineDigraph (nineSelRow j0) :=
      Finset.Subset.antisymm
        (fun e he => by
          obtain ⟨I, hI, heI⟩ := Finset.mem_biUnion.mp (Finset.mem_inter.mp he).1
          rw [hI_eq, Finset.mem_singleton] at hI
          exact hI ▸ heI)
        hJ_sub
    exact ⟨hA_card, hD_card, by rw [hres_emp, Finset.card_empty], by rw [hforced_eq, triArcs_card],
      nineSelRow j0, hI_eq ▸ Finset.mem_singleton_self _, hJ_sub⟩
  refine ⟨nine_oriented, nine_k4Free, harc_card, hF_card, hnuSel, htauSel, fun M hM => ?_, hnuUniv, htauUniv⟩
  let S : Finset (Fin 12) := Finset.univ.filter fun i => nineSelRow i ∈ M
  have hSM : S.image nineSelRow = M := by
    ext T; simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨i, hi, heq⟩ => heq ▸ hi, fun hTM => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hM.1.1 hTM); exact ⟨i, hTM, rfl⟩⟩
  have hS_pack : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (nineArcs i) (nineArcs j) := fun i hi j hj hij =>
    (nineSelRow_disjoint_iff i j).mp (hM.1.2 _ (Finset.mem_filter.mp hi).2 _ (Finset.mem_filter.mp hj).2
      (fun h => hij (nineSelRow_inj h)))
  have hS5 : S.card = 5 := by
    rw [← Finset.card_image_of_injective S nineSelRow_inj, hSM, hM.2.1, hnuSel]
  obtain ⟨L, hLcand, hLS, hLp⟩ := (nine_pack_struct S hS_pack).2 hS5
  have hndL : L.Nodup := nine_list_nodup L hLcand
  have hndAct : (nineActList L).Nodup := hndL.filter _
  have hact_ge4 : 4 ≤ (nineActList L).length := by
    have hge := hM.2.2 M0 hM0_pack (by rw [hM0_card, hnuSel])
    rw [hM0_act, ← hSM, ← hLS, hbridge_act L hndL, Finset.card_image_of_injective _ nineSelRow_inj,
      List.toFinset_card_of_nodup hndAct] at hge
    exact hge
  have hact4 : (nineActList L).length = 4 :=
    le_antisymm (nine_list_pack_act_le4 L hLcand hLp) hact_ge4
  have h4cases := nine_list_pack_act_eq4 L hLcand hLp hact4
  rw [← hSM, ← hLS]
  rcases h4cases with rfl | rfl | rfl | rfl
  · exact hcheck4 [0, 2, 5, 8, 11] 0 (by decide) rfl rfl (by decide) (by decide) rfl rfl
  · exact hcheck4 [0, 2, 6, 8, 11] 2 (by decide) rfl rfl (by decide) (by decide) rfl rfl
  · exact hcheck4 [1, 3, 4, 7, 9] 1 (by decide) rfl rfl (by decide) (by decide) rfl rfl
  · exact hcheck4 [1, 3, 4, 7, 10] 3 (by decide) rfl rfl (by decide) (by decide) rfl rfl

/-! ### §5 Analytic Sharp Gap Minima in `I(5, 2)`-Free Orientations (≥ 7 Vertices, ≥ 14 Arcs, ≥ 7 Rows) -/

private def IsIndepSet {U : Type*} (G : SimpleGraph U) (I : Finset U) : Prop :=
  ∀ u ∈ I, ∀ v ∈ I, u ≠ v → ¬ G.Adj u v

private def IsCliqueSet {U : Type*} (G : SimpleGraph U) (K : Finset U) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v

private def IsCliqueCover {U : Type*} [Fintype U] (G : SimpleGraph U) (𝒞 : Finset (Finset U)) : Prop :=
  (∀ K ∈ 𝒞, K.Nonempty ∧ IsCliqueSet G K) ∧ (∀ u : U, ∃ K ∈ 𝒞, u ∈ K)

private def IsDiamondFree {U : Type*} (G : SimpleGraph U) : Prop :=
  ∀ a b x y : U, a ≠ b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x ≠ y →
    G.Adj a b → G.Adj x a → G.Adj x b → G.Adj y a → G.Adj y b → G.Adj x y

private def NoInducedCycle {U : Type*} (G : SimpleGraph U) (k : ℕ) : Prop :=
  ¬ ∃ f : Fin k → U, Function.Injective f ∧
    (∀ i : Fin k, G.Adj (f i) (f ⟨(i.1 + 1) % k, Nat.mod_lt _ (Nat.pos_of_ne_zero (by intro hk; subst hk; exact Fin.elim0 i))⟩)) ∧
    (∀ i j : Fin k, i ≠ j → (i.1 + 1) % k ≠ j.1 → (j.1 + 1) % k ≠ i.1 → ¬ G.Adj (f i) (f j))

private lemma bipartite_cliqueCover_le_indep {U : Type*} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} (col : U → Bool) (hcol : ∀ u v : U, G.Adj u v → col u ≠ col v) :
    ∃ (I : Finset U) (𝒞 : Finset (Finset U)),
      IsIndepSet G I ∧ IsCliqueCover G 𝒞 ∧ 𝒞.card ≤ I.card := by
  let L := {u : U // col u = false}
  let R := {u : U // col u = true}
  let B := {p : L × R // G.Adj p.1.1 p.2.1}
  obtain ⟨M, CL, CR, hM_l, hM_r, hcov, hcard⟩ :=
    konig_bipartite_matching_of_matroid_intersection (fun e : B => e.1.1) (fun e : B => e.1.2)
  let C_all : Finset U := CL.image Subtype.val ∪ CR.image Subtype.val
  have hC_disj : Disjoint (CL.image Subtype.val) (CR.image Subtype.val) :=
    Finset.disjoint_left.mpr fun u h1 h2 => by
      obtain ⟨⟨_, h1c⟩, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨⟨_, h2c⟩, _, heq⟩ := Finset.mem_image.mp h2
      dsimp only at heq; rw [← heq] at h1c; rw [h1c] at h2c; exact Bool.noConfusion h2c
  have hC_card : C_all.card = M.card := by
    rw [Finset.card_union_of_disjoint hC_disj,
      Finset.card_image_of_injective _ Subtype.val_injective,
      Finset.card_image_of_injective _ Subtype.val_injective, ← hcard]
  let I : Finset U := Finset.univ \ C_all
  have hI_card : I.card = Fintype.card U - M.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hC_card]
  have hI_indep : IsIndepSet G I := fun u hu v hv _ hadj => by
    have huC : u ∉ C_all := (Finset.mem_sdiff.mp hu).2
    have hvC : v ∉ C_all := (Finset.mem_sdiff.mp hv).2
    have hne := hcol u v hadj
    cases hcu : col u <;> cases hcv : col v <;> rw [hcu, hcv] at hne
    · exact hne rfl
    · let e : B := ⟨(⟨u, hcu⟩, ⟨v, hcv⟩), hadj⟩
      rcases hcov e with h1 | h2
      · exact huC (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨u, hcu⟩, h1, rfl⟩))
      · exact hvC (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨v, hcv⟩, h2, rfl⟩))
    · let e : B := ⟨(⟨v, hcv⟩, ⟨u, hcu⟩), hadj.symm⟩
      rcases hcov e with h1 | h2
      · exact hvC (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨v, hcv⟩, h1, rfl⟩))
      · exact huC (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨u, hcu⟩, h2, rfl⟩))
    · exact hne rfl
  let covL : Finset U := M.image fun e => e.1.1.1
  let covR : Finset U := M.image fun e => e.1.2.1
  let covered : Finset U := covL ∪ covR
  have hcov_disj : Disjoint covL covR :=
    Finset.disjoint_left.mpr fun u h1 h2 => by
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨e₂, _, heq⟩ := Finset.mem_image.mp h2
      have hc1 := e₁.1.1.2; have hc2 := e₂.1.2.2
      rw [← heq] at hc1; rw [hc1] at hc2; exact Bool.noConfusion hc2
  have hcovL_card : covL.card = M.card :=
    Finset.card_image_of_injOn fun e₁ h1 e₂ h2 heq => hM_l e₁ h1 e₂ h2 (Subtype.ext heq)
  have hcovR_card : covR.card = M.card :=
    Finset.card_image_of_injOn fun e₁ h1 e₂ h2 heq => hM_r e₁ h1 e₂ h2 (Subtype.ext heq)
  have hcovered_card : covered.card = 2 * M.card := by
    rw [Finset.card_union_of_disjoint hcov_disj, hcovL_card, hcovR_card]; omega
  let 𝒞 : Finset (Finset U) :=
    (M.image fun e => ({e.1.1.1, e.1.2.1} : Finset U)) ∪
    ((Finset.univ \ covered).image fun u => ({u} : Finset U))
  refine ⟨I, 𝒞, hI_indep, ⟨?_, ?_⟩, ?_⟩
  · intro K hK
    rcases Finset.mem_union.mp hK with h1 | h2
    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp h1
      refine ⟨⟨e.1.1.1, by simp⟩, fun x hx y hy hxy => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact e.2
      · exact e.2.symm
      · exact (hxy rfl).elim
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
      refine ⟨⟨u, by simp⟩, fun x hx y hy hxy => ?_⟩
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy
      exact (hxy rfl).elim
  · intro u
    by_cases hu : u ∈ covered
    · rcases Finset.mem_union.mp hu with hL | hR
      · obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hL
        exact ⟨{e.1.1.1, e.1.2.1}, Finset.mem_union_left _ (Finset.mem_image_of_mem _ heM), by simp⟩
      · obtain ⟨e, heM, rfl⟩ := Finset.mem_image.mp hR
        exact ⟨{e.1.1.1, e.1.2.1}, Finset.mem_union_left _ (Finset.mem_image_of_mem _ heM), by simp⟩
    · exact ⟨{u}, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hu⟩)), by simp⟩
  · have h2M_le : 2 * M.card ≤ Fintype.card U := by
      rw [← hcovered_card]; exact Finset.card_le_univ _
    have h𝒞_le : 𝒞.card ≤ M.card + (Finset.univ \ covered).card :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
    have hrest : (Finset.univ \ covered).card = Fintype.card U - 2 * M.card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcovered_card]
    omega

private def walkVert {U : Type*} {G : SimpleGraph U} :
    ∀ {a b : U} (w : G.Walk a b) (i : ℕ), i ≤ w.length → U
  | a, _, .nil, _, _ => a
  | a, _, .cons _ _, 0, _ => a
  | _, _, .cons _ w, i + 1, hi => walkVert w i (by simpa [SimpleGraph.Walk.length_cons] using hi)

private lemma walkVert_zero {U : Type*} {G : SimpleGraph U} {a b : U} (w : G.Walk a b) :
    walkVert w 0 (Nat.zero_le _) = a := by
  cases w <;> rfl

private lemma walkVert_length {U : Type*} {G : SimpleGraph U} {a b : U} (w : G.Walk a b) :
    walkVert w w.length le_rfl = b := by
  induction w with
  | nil => rfl
  | cons _ w ih => exact ih

private lemma walkVert_adj_succ {U : Type*} {G : SimpleGraph U} {a b : U} (w : G.Walk a b)
    (i : ℕ) (hi : i + 1 ≤ w.length) :
    G.Adj (walkVert w i (by omega)) (walkVert w (i + 1) hi) := by
  induction w generalizing i with
  | nil => simp at hi
  | cons hadj w ih =>
    cases i with
    | zero =>
      dsimp only [walkVert]
      rw [walkVert_zero]
      exact hadj
    | succ i =>
      exact ih i (by simpa [SimpleGraph.Walk.length_cons] using hi)

private lemma triangleFree_c5c7Free_le8_bipartite {U : Type*} [Fintype U] [DecidableEq U]
    {G : SimpleGraph U} (hcard : Fintype.card U ≤ 8)
    (hcf3 : G.CliqueFree 3) (hC5 : NoInducedCycle G 5) (hC7 : NoInducedCycle G 7) :
    ∃ col : U → Bool, ∀ u v : U, G.Adj u v → col u ≠ col v := by
  let hasOddSeq (k : ℕ) : Prop :=
    ∃ (hodd : Odd k), ∃ v : Fin k → U,
      ∀ i : Fin k, G.Adj (v i) (v ⟨(i.1 + 1) % k, Nat.mod_lt _ (by rcases hodd with ⟨r, hr⟩; omega)⟩)
  have hno_odd : ∀ k : ℕ, ¬ hasOddSeq k := by
    intro k0 hk0
    have hex : ∃ k, hasOddSeq k := ⟨k0, hk0⟩
    let k := Nat.find hex
    have hk_spec : hasOddSeq k := Nat.find_spec hex
    have hk_min : ∀ m < k, ¬ hasOddSeq m := fun m hm => Nat.find_min hex hm
    obtain ⟨hk_odd, v, hv_adj⟩ := hk_spec
    have hk_pos : 0 < k := by rcases hk_odd with ⟨r, hr⟩; omega
    have hk_ne1 : k ≠ 1 := by
      intro h1
      have h0 := hv_adj ⟨0, hk_pos⟩
      have hidx : (⟨(0 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨0, hk_pos⟩ := by
        apply Fin.ext; dsimp only; rw [h1]
      dsimp only at h0; rw [hidx] at h0
      exact G.loopless.irrefl _ h0
    have hk_ge3 : 3 ≤ k := by rcases hk_odd with ⟨r, hr⟩; omega
    have hv_inj : Function.Injective v := by
      by_contra hni
      have hdup : ∃ i j : Fin k, i.1 < j.1 ∧ v i = v j := by
        unfold Function.Injective at hni; push Not at hni
        obtain ⟨i, j, heq, hne⟩ := hni
        rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · exact ⟨i, j, hlt, heq⟩
        · exact ⟨j, i, hgt, heq.symm⟩
      obtain ⟨i, j, hij, hvij⟩ := hdup
      let d := j.1 - i.1
      have hd_pos : 0 < d := by omega
      have hd_lt : d < k := by omega
      have hseq1 : ∃ w : Fin d → U, ∀ t : Fin d, G.Adj (w t) (w ⟨(t.1 + 1) % d, Nat.mod_lt _ hd_pos⟩) := by
        refine ⟨fun t => v ⟨i.1 + t.1, by omega⟩, fun t => ?_⟩
        dsimp only
        by_cases hlast : t.1 + 1 = d
        · have hmod : (t.1 + 1) % d = 0 := by rw [hlast, Nat.mod_self]
          have hstep := hv_adj ⟨i.1 + t.1, by omega⟩
          have hidx1 : (⟨(i.1 + t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = j := by
            apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
          have hidx2 : (⟨i.1 + (t.1 + 1) % d, by omega⟩ : Fin k) = i := by
            apply Fin.ext; dsimp only; rw [hmod]; omega
          dsimp only at hstep; rw [hidx1] at hstep
          rw [hidx2, hvij]; exact hstep
        · have hlt : t.1 + 1 < d := by omega
          have hmod : (t.1 + 1) % d = t.1 + 1 := Nat.mod_eq_of_lt hlt
          have hstep := hv_adj ⟨i.1 + t.1, by omega⟩
          have hidx1 : (⟨(i.1 + t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
              ⟨i.1 + (t.1 + 1) % d, by omega⟩ := by
            apply Fin.ext; dsimp only; rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
          dsimp only at hstep; rwa [← hidx1]
      have hseq2 : ∃ w : Fin (k - d) → U,
          ∀ t : Fin (k - d), G.Adj (w t) (w ⟨(t.1 + 1) % (k - d), Nat.mod_lt _ (by omega)⟩) := by
        let w : Fin (k - d) → U := fun t =>
          if h : t.1 < i.1 then v ⟨t.1, by omega⟩ else v ⟨t.1 + d, by omega⟩
        refine ⟨w, fun t => ?_⟩
        dsimp only [w]
        by_cases h1 : t.1 + 1 < i.1
        · have ht : t.1 < i.1 := by omega
          have hmod : (t.1 + 1) % (k - d) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          simp only [ht, hmod, h1, ↓reduceDIte]
          have hstep := hv_adj ⟨t.1, by omega⟩
          have hidx : (⟨(t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨t.1 + 1, by omega⟩ := by
            apply Fin.ext; dsimp only; exact Nat.mod_eq_of_lt (by omega)
          dsimp only at hstep; rwa [← hidx]
        · by_cases h2 : t.1 + 1 = i.1
          · have ht : t.1 < i.1 := by omega
            have hmod : (t.1 + 1) % (k - d) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have hnt : ¬ ((t.1 + 1) % (k - d) < i.1) := by omega
            simp only [ht, hnt, ↓reduceDIte]
            have hstep := hv_adj ⟨t.1, by omega⟩
            have hidx1 : (⟨(t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = i := by
              apply Fin.ext; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
            have hidx2 : (⟨(t.1 + 1) % (k - d) + d, by omega⟩ : Fin k) = j := by
              apply Fin.ext; dsimp only; rw [hmod]; omega
            dsimp only at hstep; rw [hidx1] at hstep
            rw [hidx2, ← hvij]; exact hstep
          · have hnt : ¬ (t.1 < i.1) := by omega
            by_cases hlast : t.1 + 1 = k - d
            · have hmod : (t.1 + 1) % (k - d) = 0 := by rw [hlast, Nat.mod_self]
              simp only [hnt, hmod, ↓reduceDIte]
              have hstep := hv_adj ⟨t.1 + d, by omega⟩
              have hidx1 : (⟨(t.1 + d + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨0, hk_pos⟩ := by
                apply Fin.ext; dsimp only
                have hsum : t.1 + d + 1 = k := by omega
                rw [hsum, Nat.mod_self]
              dsimp only at hstep; rw [hidx1] at hstep
              by_cases hi0 : 0 < i.1
              · simp only [hi0, ↓reduceDIte]; exact hstep
              · have hi_eq0 : i.1 = 0 := by omega
                simp only [hi0, ↓reduceDIte]
                have hj_eq : (⟨0 + d, by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
                have hi_eq : (⟨0, hk_pos⟩ : Fin k) = i := Fin.ext hi_eq0.symm
                have hvi : v ⟨0, hk_pos⟩ = v i := congrArg v hi_eq
                rw [hj_eq, ← hvij, ← hvi]; exact hstep
            · have hmod : (t.1 + 1) % (k - d) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
              have hnt2 : ¬ ((t.1 + 1) % (k - d) < i.1) := by omega
              simp only [hnt, hnt2, ↓reduceDIte]
              have hstep := hv_adj ⟨t.1 + d, by omega⟩
              have hidx : (⟨(t.1 + d + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
                  ⟨(t.1 + 1) % (k - d) + d, by omega⟩ := by
                apply Fin.ext; dsimp only; rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
              dsimp only at hstep; rwa [← hidx]
      rcases Nat.even_or_odd d with ⟨r, hr⟩ | hd_odd
      · exact hk_min (k - d) (by omega) ⟨by rcases hk_odd with ⟨s, hs⟩; exact ⟨s - r, by omega⟩, hseq2⟩
      · exact hk_min d hd_lt ⟨hd_odd, hseq1⟩
    have hno_chord : ∀ i j : Fin k, i ≠ j → (i.1 + 1) % k ≠ j.1 → (j.1 + 1) % k ≠ i.1 → ¬ G.Adj (v i) (v j) := by
      intro i j hij h1 h2 hadj
      wlog hlt : i.1 < j.1 generalizing i j
      · exact this j i hij.symm h2 h1 hadj.symm (by have : i.1 ≠ j.1 := fun h => hij (Fin.ext h); omega)
      let d := j.1 - i.1
      have hd_ge2 : 2 ≤ d := by
        by_contra hlt2
        have h1' : j.1 = i.1 + 1 := by omega
        exact h1 (by rw [Nat.mod_eq_of_lt (by omega), h1'])
      have hd_le : d ≤ k - 2 := by
        by_contra hgt
        have h2' : j.1 = k - 1 ∧ i.1 = 0 := by omega
        exact h2 (by rw [h2'.1, show k - 1 + 1 = k by omega, Nat.mod_self, h2'.2])
      have hseq1 : ∃ w : Fin (d + 1) → U,
          ∀ t : Fin (d + 1), G.Adj (w t) (w ⟨(t.1 + 1) % (d + 1), Nat.mod_lt _ (by omega)⟩) := by
        refine ⟨fun t => v ⟨i.1 + t.1, by omega⟩, fun t => ?_⟩
        dsimp only
        by_cases hlast : t.1 = d
        · have hmod : (t.1 + 1) % (d + 1) = 0 := by rw [hlast, Nat.mod_self]
          have h1' : (⟨i.1 + t.1, by omega⟩ : Fin k) = j := Fin.ext (by dsimp only; omega)
          have h2' : (⟨i.1 + (t.1 + 1) % (d + 1), by omega⟩ : Fin k) = i := by
            apply Fin.ext; dsimp only; rw [hmod]; omega
          rw [h1', h2']; exact hadj.symm
        · have hmod : (t.1 + 1) % (d + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have hstep := hv_adj ⟨i.1 + t.1, by omega⟩
          have hidx : (⟨(i.1 + t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
              ⟨i.1 + (t.1 + 1) % (d + 1), by omega⟩ := by
            apply Fin.ext; dsimp only; rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
          dsimp only at hstep; rwa [← hidx]
      have hseq2 : ∃ w : Fin (k - d + 1) → U,
          ∀ t : Fin (k - d + 1), G.Adj (w t) (w ⟨(t.1 + 1) % (k - d + 1), Nat.mod_lt _ (by omega)⟩) := by
        let w : Fin (k - d + 1) → U := fun t =>
          if h : t.1 ≤ i.1 then v ⟨t.1, by omega⟩ else v ⟨t.1 + d - 1, by omega⟩
        refine ⟨w, fun t => ?_⟩
        dsimp only [w]
        by_cases hlt_i : t.1 < i.1
        · have ht1 : t.1 ≤ i.1 := by omega
          have hmod : (t.1 + 1) % (k - d + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
          have ht2 : (t.1 + 1) % (k - d + 1) ≤ i.1 := by omega
          simp only [ht1, ht2, ↓reduceDIte]
          have hstep := hv_adj ⟨t.1, by omega⟩
          have hidx : (⟨(t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨(t.1 + 1) % (k - d + 1), by omega⟩ := by
            apply Fin.ext; dsimp only; rw [hmod, Nat.mod_eq_of_lt (by omega)]
          dsimp only at hstep; rwa [← hidx]
        · by_cases heq_i : t.1 = i.1
          · have ht1 : t.1 ≤ i.1 := le_of_eq heq_i
            have hmod : (t.1 + 1) % (k - d + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
            have ht2 : ¬ ((t.1 + 1) % (k - d + 1) ≤ i.1) := by omega
            simp only [ht1, ht2, ↓reduceDIte]
            have h1' : (⟨t.1, by omega⟩ : Fin k) = i := Fin.ext heq_i
            have h2' : (⟨(t.1 + 1) % (k - d + 1) + d - 1, by omega⟩ : Fin k) = j := by
              apply Fin.ext; dsimp only; rw [hmod]; omega
            rw [h1', h2']; exact hadj
          · have hnt1 : ¬ (t.1 ≤ i.1) := by omega
            by_cases hlast : t.1 = k - d
            · have hmod : (t.1 + 1) % (k - d + 1) = 0 := by rw [hlast, Nat.mod_self]
              have ht2 : (t.1 + 1) % (k - d + 1) ≤ i.1 := by rw [hmod]; exact Nat.zero_le _
              simp only [hnt1, ht2, ↓reduceDIte]
              have hstep := hv_adj ⟨t.1 + d - 1, by omega⟩
              have hidx : (⟨(t.1 + d - 1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
                  ⟨(t.1 + 1) % (k - d + 1), by omega⟩ := by
                apply Fin.ext; dsimp only; rw [hmod, show t.1 + d - 1 + 1 = k by omega, Nat.mod_self]
              dsimp only at hstep; rwa [← hidx]
            · have hmod : (t.1 + 1) % (k - d + 1) = t.1 + 1 := Nat.mod_eq_of_lt (by omega)
              have hnt2 : ¬ ((t.1 + 1) % (k - d + 1) ≤ i.1) := by omega
              simp only [hnt1, hnt2, ↓reduceDIte]
              have hstep := hv_adj ⟨t.1 + d - 1, by omega⟩
              have hidx : (⟨(t.1 + d - 1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) =
                  ⟨(t.1 + 1) % (k - d + 1) + d - 1, by omega⟩ := by
                apply Fin.ext; dsimp only; rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
              dsimp only at hstep; rwa [← hidx]
      rcases Nat.even_or_odd (d + 1) with ⟨r, hr⟩ | hd1_odd
      · exact hk_min (k - d + 1) (by omega) ⟨by rcases hk_odd with ⟨s, hs⟩; exact ⟨s + 1 - r, by omega⟩, hseq2⟩
      · exact hk_min (d + 1) (by omega) ⟨hd1_odd, hseq1⟩
    have hk_le8 : k ≤ 8 := by
      have h := Fintype.card_le_of_injective v hv_inj
      rw [Fintype.card_fin] at h; omega
    have hk_cases : k = 3 ∨ k = 5 ∨ k = 7 := by rcases hk_odd with ⟨r, hr⟩; omega
    rcases hk_cases with h3 | h5 | h7
    · let f3 : Fin 3 → U := fun t => v ⟨t.1, by omega⟩
      have hf3_inj : Function.Injective f3 := fun a b hab => Fin.ext (by have := congrArg Fin.val (hv_inj hab); simpa using this)
      have hf3_adj : ∀ t : Fin 3, G.Adj (f3 t) (f3 ⟨(t.1 + 1) % 3, Nat.mod_lt _ (by omega)⟩) := fun t => by
        dsimp only [f3]
        have hstep := hv_adj ⟨t.1, by omega⟩
        have hidx : (⟨(t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨(t.1 + 1) % 3, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [h3]
        dsimp only at hstep; rwa [← hidx]
      refine hcf3 {f3 0, f3 1, f3 2} ⟨?_, ?_⟩
      · intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        · exact (hxy rfl).elim
        · exact hf3_adj 0
        · exact (hf3_adj 2).symm
        · exact (hf3_adj 0).symm
        · exact (hxy rfl).elim
        · exact hf3_adj 1
        · exact hf3_adj 2
        · exact (hf3_adj 1).symm
        · exact (hxy rfl).elim
      · rw [Finset.card_insert_of_notMem, Finset.card_pair]
        · exact fun h => (by decide : (1 : Fin 3) ≠ 2) (hf3_inj h)
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => (by decide : (0 : Fin 3) ≠ 1) (hf3_inj h),
                 fun h => (by decide : (0 : Fin 3) ≠ 2) (hf3_inj h)⟩
    · refine hC5 ⟨fun t => v ⟨t.1, by omega⟩, fun a b hab => Fin.ext (by have := congrArg Fin.val (hv_inj hab); simpa using this),
        fun t => ?_, fun a b hab h1 h2 => ?_⟩
      · dsimp only
        have hstep := hv_adj ⟨t.1, by omega⟩
        have hidx : (⟨(t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨(t.1 + 1) % 5, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [h5]
        dsimp only at hstep; rwa [← hidx]
      · exact hno_chord ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (fun h => hab (Fin.ext (congrArg (Fin.val (n := k)) h)))
          (by dsimp only; rw [h5]; exact h1) (by dsimp only; rw [h5]; exact h2)
    · refine hC7 ⟨fun t => v ⟨t.1, by omega⟩, fun a b hab => Fin.ext (by have := congrArg Fin.val (hv_inj hab); simpa using this),
        fun t => ?_, fun a b hab h1 h2 => ?_⟩
      · dsimp only
        have hstep := hv_adj ⟨t.1, by omega⟩
        have hidx : (⟨(t.1 + 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k) = ⟨(t.1 + 1) % 7, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [h7]
        dsimp only at hstep; rwa [← hidx]
      · exact hno_chord ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ (fun h => hab (Fin.ext (congrArg (Fin.val (n := k)) h)))
          (by dsimp only; rw [h7]; exact h1) (by dsimp only; rw [h7]; exact h2)
  have hno_odd_walk : ∀ (u : U) (w : G.Walk u u), ¬ Odd w.length := fun u w hodd => by
    have hpos : 0 < w.length := by rcases hodd with ⟨r, hr⟩; omega
    refine hno_odd w.length ⟨hodd, fun i => walkVert w i.1 (le_of_lt i.2), fun i => ?_⟩
    dsimp only
    by_cases hlast : i.1 + 1 = w.length
    · have hmod : (i.1 + 1) % w.length = 0 := by rw [hlast, Nat.mod_self]
      have h1 := walkVert_adj_succ w i.1 (le_of_eq hlast)
      have h2 : walkVert w (i.1 + 1) (le_of_eq hlast) = u := by
        simpa [hlast] using walkVert_length w
      have h3 : walkVert w ((i.1 + 1) % w.length) (le_of_lt (Nat.mod_lt _ hpos)) = u := by
        simpa [hmod] using walkVert_zero w
      have h23 : walkVert w (i.1 + 1) (le_of_eq hlast) =
          walkVert w ((i.1 + 1) % w.length) (le_of_lt (Nat.mod_lt _ hpos)) := h2.trans h3.symm
      rw [← h23]; exact h1
    · have hlt : i.1 + 1 < w.length := by omega
      have hmod : (i.1 + 1) % w.length = i.1 + 1 := Nat.mod_eq_of_lt hlt
      simpa [hmod] using walkVert_adj_succ w i.1 (le_of_lt hlt)
  let eFin := Fintype.equivFin U
  let comp (u : U) : Finset U := Finset.univ.filter (G.Reachable u)
  have hcomp_ne : ∀ u : U, (comp u).Nonempty := fun u => ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u⟩⟩
  let root (u : U) : U := eFin.symm (((comp u).image eFin).min' ((hcomp_ne u).image eFin))
  have hroot_eq : ∀ u v : U, G.Adj u v → root u = root v := fun u v hadj => by
    have hcomp_eq : comp u = comp v := by
      ext x; simp only [comp, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => (SimpleGraph.Adj.reachable hadj).symm.trans h,
             fun h => (SimpleGraph.Adj.reachable hadj).trans h⟩
    dsimp only [root]; congr 2; exact congrArg (Finset.image eFin) hcomp_eq
  have hroot_reach : ∀ u : U, G.Reachable (root u) u := fun u => by
    have hmin_mem := Finset.min'_mem ((comp u).image eFin) ((hcomp_ne u).image eFin)
    obtain ⟨w, hw, hweq⟩ := Finset.mem_image.mp hmin_mem
    have hreq : root u = w := by dsimp only [root]; rw [← hweq, Equiv.symm_apply_apply]
    rw [hreq]; exact (Finset.mem_filter.mp hw).2.symm
  have hcast_len : ∀ {a b c : U} (h : a = b) (w : G.Walk b c), (h ▸ w : G.Walk a c).length = w.length :=
    fun h _ => by subst h; rfl
  let col : U → Bool := fun u => decide (∃ w : G.Walk (root u) u, Odd w.length)
  refine ⟨col, fun u v hadj heq => ?_⟩
  have hreq : root u = root v := hroot_eq u v hadj
  cases hcu : col u
  · have hcv : col v = false := hcu ▸ heq.symm
    have hnu : ∀ w : G.Walk (root u) u, ¬ Odd w.length := by
      simpa [col] using hcu
    have hnv : ∀ w : G.Walk (root v) v, ¬ Odd w.length := by
      simpa [col] using hcv
    obtain ⟨w1⟩ := hroot_reach u
    obtain ⟨w2⟩ := hroot_reach v
    have hw1_ev : Even w1.length := Nat.not_odd_iff_even.mp (hnu w1)
    have hw2_ev : Even w2.length := Nat.not_odd_iff_even.mp (hnv w2)
    let w2' : G.Walk (root u) v := hreq ▸ w2
    have hw2'_len : w2'.length = w2.length := hcast_len hreq w2
    let wc : G.Walk (root u) (root u) := w1.append (SimpleGraph.Walk.cons hadj w2'.reverse)
    have hwc_odd : Odd wc.length := by
      simp only [wc, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_reverse, hw2'_len]
      rcases hw1_ev with ⟨a, ha⟩; rcases hw2_ev with ⟨b, hb⟩
      exact ⟨a + b, by omega⟩
    exact hno_odd_walk (root u) wc hwc_odd
  · have hcv : col v = true := hcu ▸ heq.symm
    obtain ⟨w1, hw1_odd⟩ : ∃ w : G.Walk (root u) u, Odd w.length := by simpa [col] using hcu
    obtain ⟨w2, hw2_odd⟩ : ∃ w : G.Walk (root v) v, Odd w.length := by simpa [col] using hcv
    let w2' : G.Walk (root u) v := hreq ▸ w2
    have hw2'_len : w2'.length = w2.length := hcast_len hreq w2
    let wc : G.Walk (root u) (root u) := w1.append (SimpleGraph.Walk.cons hadj w2'.reverse)
    have hwc_odd : Odd wc.length := by
      simp only [wc, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
        SimpleGraph.Walk.length_reverse, hw2'_len]
      rcases hw1_odd with ⟨a, ha⟩; rcases hw2_odd with ⟨b, hb⟩
      exact ⟨a + b + 1, by omega⟩
    exact hno_odd_walk (root u) wc hwc_odd

private lemma diamondFree_c5c7Free_le8_cliqueCover_le_indep.{u} :
    ∀ (n : ℕ), n ≤ 8 → ∀ {U : Type u} [Fintype U] [DecidableEq U]
      (G : SimpleGraph U), Fintype.card U = n →
      IsDiamondFree G → NoInducedCycle G 5 → NoInducedCycle G 7 →
      ∃ (I : Finset U) (𝒞 : Finset (Finset U)),
        IsIndepSet G I ∧ IsCliqueCover G 𝒞 ∧ 𝒞.card ≤ I.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn8 U _ _ G hcard hdiam hC5 hC7
    by_cases hcf3 : G.CliqueFree 3
    · obtain ⟨col, hcol⟩ := triangleFree_c5c7Free_le8_bipartite (hcard ▸ hn8) hcf3 hC5 hC7
      exact bipartite_cliqueCover_le_indep col hcol
    · -- There is a 3-clique; pick a maximal clique `T` of size ≥ 3.
      have hex_cl : ∃ T : Finset U, IsCliqueSet G T ∧ 3 ≤ T.card := by
        unfold SimpleGraph.CliqueFree at hcf3; push Not at hcf3
        obtain ⟨T, hTcl, hT3⟩ := hcf3
        exact ⟨T, fun u hu v hv hne => hTcl hu hv hne, le_of_eq hT3.symm⟩
      let cliques3 : Finset (Finset U) := (Finset.univ : Finset (Finset U)).filter fun T => IsCliqueSet G T ∧ 3 ≤ T.card
      have hcl3_ne : cliques3.Nonempty := by
        obtain ⟨T, h1, h2⟩ := hex_cl; exact ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩⟩
      obtain ⟨T, hTmem, hTmax⟩ := Finset.exists_max_image cliques3 Finset.card hcl3_ne
      obtain ⟨hTcl, hT3⟩ := (Finset.mem_filter.mp hTmem).2
      -- Every vertex outside `T` has at most 1 neighbor in `T`.
      have hle1_nb : ∀ v : U, v ∉ T → (T.filter (G.Adj v)).card ≤ 1 := by
        intro v hvT
        by_contra hgt
        obtain ⟨t₁, ht1, t₂, ht2, ht12⟩ := Finset.one_lt_card.mp (by omega : 1 < (T.filter (G.Adj v)).card)
        obtain ⟨ht1T, hvt1⟩ := Finset.mem_filter.mp ht1
        obtain ⟨ht2T, hvt2⟩ := Finset.mem_filter.mp ht2
        have hnot_all : ¬ ∀ t ∈ T, G.Adj v t := by
          intro hall
          have hins_cl : IsCliqueSet G (insert v T) := fun x hx y hy hxy => by
            rcases Finset.mem_insert.mp hx with rfl | hxT <;> rcases Finset.mem_insert.mp hy with rfl | hyT
            · exact (hxy rfl).elim
            · exact hall y hyT
            · exact (hall x hxT).symm
            · exact hTcl x hxT y hyT hxy
          have hins_mem : insert v T ∈ cliques3 :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hins_cl, by rw [Finset.card_insert_of_notMem hvT]; omega⟩
          have := hTmax (insert v T) hins_mem
          rw [Finset.card_insert_of_notMem hvT] at this; omega
        push Not at hnot_all
        obtain ⟨t₃, ht3T, hnv3⟩ := hnot_all
        have ht31 : t₃ ≠ t₁ := fun h => hnv3 (h ▸ hvt1)
        have ht32 : t₃ ≠ t₂ := fun h => hnv3 (h ▸ hvt2)
        have hvt1_ne : v ≠ t₁ := fun h => hvT (h ▸ ht1T)
        have hvt2_ne : v ≠ t₂ := fun h => hvT (h ▸ ht2T)
        have hvt3_ne : v ≠ t₃ := fun h => hvT (h ▸ ht3T)
        exact hnv3 (hdiam t₁ t₂ v t₃ ht12 hvt1_ne hvt2_ne ht31 ht32 hvt3_ne
          (hTcl t₁ ht1T t₂ ht2T ht12) hvt1 hvt2 (hTcl t₃ ht3T t₁ ht1T ht31) (hTcl t₃ ht3T t₂ ht2T ht32))
      -- Restrict to `H := G.induce {u | u ∉ T}`.
      let H_set : Finset U := Finset.univ \ T
      have hH_card : Fintype.card ↥({u : U | u ∉ T} : Set U) = H_set.card := by
        rw [Fintype.card_subtype]
        congr 1; ext u; simp [H_set]
      have hH_set_card : H_set.card = n - T.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hcard]
      have hT_le_n : T.card ≤ n := by rw [← hcard]; exact Finset.card_le_univ T
      have hH_lt : Fintype.card ↥({u : U | u ∉ T} : Set U) < n := by omega
      have hH_diam : IsDiamondFree (G.induce ({u : U | u ∉ T} : Set U)) := fun a b x y hab hxa hxb hya hyb hxy =>
        hdiam a.1 b.1 x.1 y.1 (fun h => hab (Subtype.ext h)) (fun h => hxa (Subtype.ext h))
          (fun h => hxb (Subtype.ext h)) (fun h => hya (Subtype.ext h))
          (fun h => hyb (Subtype.ext h)) (fun h => hxy (Subtype.ext h))
      have hH_C5 : NoInducedCycle (G.induce ({u : U | u ∉ T} : Set U)) 5 := fun ⟨f, hfi, hfa, hfn⟩ =>
        hC5 ⟨fun i => (f i).1, fun _ _ h => hfi (Subtype.ext h), hfa, hfn⟩
      have hH_C7 : NoInducedCycle (G.induce ({u : U | u ∉ T} : Set U)) 7 := fun ⟨f, hfi, hfa, hfn⟩ =>
        hC7 ⟨fun i => (f i).1, fun _ _ h => hfi (Subtype.ext h), hfa, hfn⟩
      obtain ⟨I0, 𝒞_H, hI0_ind, h𝒞H_cov, h𝒞H_le⟩ :=
        ih (Fintype.card ↥({u : U | u ∉ T} : Set U)) hH_lt (by omega)
          (G.induce ({u : U | u ∉ T} : Set U)) rfl hH_diam hH_C5 hH_C7
      -- Maximize independent sets inside `H_set`.
      let indepH : Finset (Finset U) := (Finset.univ : Finset (Finset U)).filter fun S => S ⊆ H_set ∧ IsIndepSet G S
      have hindepH_ne : indepH.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.empty_subset _, by simp [IsIndepSet]⟩⟩
      obtain ⟨Umax, hUmax_mem, hUmax_max⟩ := Finset.exists_max_image indepH Finset.card hindepH_ne
      let a := Umax.card
      have hI0_le_a : I0.card ≤ a := by
        let I0' : Finset U := I0.image Subtype.val
        have hI0'_mem : I0' ∈ indepH := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun u hu => by
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hu
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.2⟩,
          fun x hx y hy hxy => by
            obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
            obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
            exact hI0_ind x' hx' y' hy' (fun h => hxy (congrArg Subtype.val h))⟩
        have hc : I0'.card = I0.card := Finset.card_image_of_injective _ Subtype.val_injective
        exact hc ▸ hUmax_max I0' hI0'_mem
      -- Check if some max independent set in `H_set` misses some `t ∈ T`.
      by_cases hex_miss : ∃ U0 ∈ indepH, U0.card = a ∧ ∃ t ∈ T, ∀ u ∈ U0, ¬ G.Adj t u
      · obtain ⟨U0, hU0_mem, hU0_card, t, htT, hmiss⟩ := hex_miss
        obtain ⟨hU0_sub, hU0_ind⟩ := (Finset.mem_filter.mp hU0_mem).2
        have ht_notU0 : t ∉ U0 := fun h => (Finset.mem_sdiff.mp (hU0_sub h)).2 htT
        let I_new := insert t U0
        have hI_ind : IsIndepSet G I_new := fun x hx y hy hxy => by
          rcases Finset.mem_insert.mp hx with rfl | hxU <;> rcases Finset.mem_insert.mp hy with rfl | hyU
          · exact (hxy rfl).elim
          · exact hmiss y hyU
          · exact fun h => hmiss x hxU h.symm
          · exact hU0_ind x hxU y hyU hxy
        let 𝒞_new : Finset (Finset U) := insert T (𝒞_H.image fun K => K.image Subtype.val)
        refine ⟨I_new, 𝒞_new, hI_ind, ⟨?_, ?_⟩, ?_⟩
        · intro K hK
          rcases Finset.mem_insert.mp hK with rfl | hKH
          · exact ⟨Finset.card_pos.mp (by omega), hTcl⟩
          · obtain ⟨K', hK', rfl⟩ := Finset.mem_image.mp hKH
            obtain ⟨hK'ne, hK'cl⟩ := h𝒞H_cov.1 K' hK'
            exact ⟨hK'ne.image _, fun x hx y hy hxy => by
              obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
              obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
              exact hK'cl x' hx' y' hy' (fun h => hxy (congrArg Subtype.val h))⟩
        · intro u
          by_cases huT : u ∈ T
          · exact ⟨T, Finset.mem_insert_self _ _, huT⟩
          · obtain ⟨K', hK', huK'⟩ := h𝒞H_cov.2 ⟨u, huT⟩
            exact ⟨K'.image Subtype.val, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hK'),
              Finset.mem_image.mpr ⟨⟨u, huT⟩, huK', rfl⟩⟩
        · have h1 : 𝒞_new.card ≤ 1 + 𝒞_H.card :=
            (Finset.card_insert_le _ _).trans (by have := Finset.card_image_le (s := 𝒞_H) (f := fun K : Finset ↥({u : U | u ∉ T} : Set U) => K.image Subtype.val); omega)
          have h2 : I_new.card = a + 1 := by rw [Finset.card_insert_of_notMem ht_notU0, hU0_card]
          omega
      · -- Every maximum independent set in `H_set` sees every `t ∈ T`.
        push Not at hex_miss
        obtain ⟨hUmax_sub, hUmax_ind⟩ := (Finset.mem_filter.mp hUmax_mem).2
        have hsees_all : ∀ t ∈ T, (Umax.filter (G.Adj t)).Nonempty := fun t htT => by
          obtain ⟨u, hu, htu⟩ := hex_miss Umax hUmax_mem rfl t htT
          exact ⟨u, Finset.mem_filter.mpr ⟨hu, htu⟩⟩
        have hNU_disj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, t₁ ≠ t₂ →
            Disjoint (Umax.filter (G.Adj t₁)) (Umax.filter (G.Adj t₂)) := fun t₁ ht1 t₂ ht2 hne =>
          Finset.disjoint_left.mpr fun u h1 h2 => by
            have hu_nT : u ∉ T := (Finset.mem_sdiff.mp (hUmax_sub (Finset.mem_filter.mp h1).1)).2
            have hle1 := hle1_nb u hu_nT
            have h2mem : ({t₁, t₂} : Finset U) ⊆ T.filter (G.Adj u) := fun x hx => by
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨ht1, (Finset.mem_filter.mp h1).2.symm⟩
              · exact Finset.mem_filter.mpr ⟨ht2, (Finset.mem_filter.mp h2).2.symm⟩
            have := (Finset.card_le_card h2mem).trans hle1
            rw [Finset.card_pair hne] at this; omega
        have hT_le_a : T.card ≤ a := by
          have hsub : T.biUnion (fun t => Umax.filter (G.Adj t)) ⊆ Umax :=
            Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
          have hsum := Finset.card_biUnion (s := T) (t := fun t => Umax.filter (G.Adj t)) hNU_disj
          have hge : T.card ≤ ∑ t ∈ T, (Umax.filter (G.Adj t)).card := by
            calc T.card = ∑ _t ∈ T, 1 := by simp
              _ ≤ ∑ t ∈ T, (Umax.filter (G.Adj t)).card :=
                  Finset.sum_le_sum fun t ht => Finset.card_pos.mpr (hsees_all t ht)
          have hle := Finset.card_le_card hsub
          rw [hsum] at hle; omega
        have ha_le_h : a ≤ H_set.card := Finset.card_le_card hUmax_sub
        have hh_le5 : H_set.card ≤ 5 := by omega
        -- Helper: pick one neighbor in `Umax` for each `t ∈ S ⊆ T`, giving `|S|` 2-cliques + leftover singletons.
        have hpair_cover : ∀ (S : Finset U) (f : U → U), S ⊆ T →
            (∀ t ∈ S, f t ∈ Umax ∧ G.Adj t (f t)) →
            (∀ t₁ ∈ S, ∀ t₂ ∈ S, f t₁ = f t₂ → t₁ = t₂) →
            ∀ (R : Finset U), R ⊆ Umax → Disjoint R (S.image f) →
            ∃ 𝒞0 : Finset (Finset U),
              (∀ K ∈ 𝒞0, K.Nonempty ∧ IsCliqueSet G K) ∧
              (∀ u ∈ S ∪ S.image f ∪ R, ∃ K ∈ 𝒞0, u ∈ K) ∧
              𝒞0.card ≤ S.card + R.card := by
          intro S f _ hf _ R _ _
          let 𝒞0 := (S.image fun t => ({t, f t} : Finset U)) ∪ (R.image fun u => ({u} : Finset U))
          refine ⟨𝒞0, ?_, ?_, ?_⟩
          · intro K hK
            rcases Finset.mem_union.mp hK with h1 | h2
            · obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp h1
              refine ⟨⟨t, by simp⟩, fun x hx y hy hxy => ?_⟩
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
              rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
              · exact (hxy rfl).elim
              · exact (hf x htS).2
              · exact (hf y htS).2.symm
              · exact (hxy rfl).elim
            · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h2
              refine ⟨⟨u, by simp⟩, fun x hx y hy hxy => ?_⟩
              rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy; exact (hxy rfl).elim
          · intro u hu
            rcases Finset.mem_union.mp hu with h12 | hR
            · rcases Finset.mem_union.mp h12 with hS | hImg
              · exact ⟨{u, f u}, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hS), by simp⟩
              · obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hImg
                exact ⟨{t, f t}, Finset.mem_union_left _ (Finset.mem_image_of_mem _ htS), by simp⟩
            · exact ⟨{u}, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hR), by simp⟩
          · exact (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
        -- Helper: if `x ∈ H_set \ Umax` has ALL neighbors in `Umax` being sole reps for distinct `t ∈ T`,
        -- then `∃ t₀ ∈ T, ∃ u₀ ∈ Umax, G.Adj t₀ u₀ ∧ G.Adj x u₀ ∧ G.Adj x t₀`.
        have hsole_tri : ∀ x ∈ H_set \ Umax,
            (∀ u ∈ Umax.filter (G.Adj x), ∃ t ∈ T, Umax.filter (G.Adj t) = {u}) →
            ∃ t₀ ∈ T, ∃ u₀ ∈ Umax, G.Adj t₀ u₀ ∧ G.Adj x u₀ ∧ G.Adj x t₀ := by
          intro x hx hsole
          obtain ⟨hxH, hxnU⟩ := Finset.mem_sdiff.mp hx
          have hx_nT : x ∉ T := (Finset.mem_sdiff.mp hxH).2
          have hNx_ne : (Umax.filter (G.Adj x)).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            have hnew_mem : insert x Umax ∈ indepH := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.insert_subset hxH hUmax_sub, fun p hp q hq hpq => by
                rcases Finset.mem_insert.mp hp with rfl | hpU <;> rcases Finset.mem_insert.mp hq with rfl | hqU
                · exact (hpq rfl).elim
                · intro h; exact Finset.notMem_empty q (hemp ▸ Finset.mem_filter.mpr ⟨hqU, h⟩)
                · intro h; exact Finset.notMem_empty p (hemp ▸ Finset.mem_filter.mpr ⟨hpU, h.symm⟩)
                · exact hUmax_ind p hpU q hqU hpq⟩
            have hle := hUmax_max _ hnew_mem
            rw [Finset.card_insert_of_notMem hxnU] at hle; omega
          by_cases hNx1 : (Umax.filter (G.Adj x)).card = 1
          · obtain ⟨u₀, hu0_eq⟩ := Finset.card_eq_one.mp hNx1
            have hu0_mem : u₀ ∈ Umax.filter (G.Adj x) := hu0_eq ▸ Finset.mem_singleton_self u₀
            obtain ⟨hu0U, hxu0⟩ := Finset.mem_filter.mp hu0_mem
            obtain ⟨t₀, ht0T, ht0_sole⟩ := hsole u₀ hu0_mem
            have ht0u0 : G.Adj t₀ u₀ := (Finset.mem_filter.mp (ht0_sole ▸ Finset.mem_singleton_self u₀)).2
            let U' := insert x (Umax.erase u₀)
            have hU'_mem : U' ∈ indepH := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              Finset.insert_subset hxH ((Finset.erase_subset u₀ Umax).trans hUmax_sub),
              fun p hp q hq hpq => by
                rcases Finset.mem_insert.mp hp with rfl | hpE <;> rcases Finset.mem_insert.mp hq with rfl | hqE
                · exact (hpq rfl).elim
                · intro h; obtain ⟨hne, hqU⟩ := Finset.mem_erase.mp hqE
                  exact hne (Finset.mem_singleton.mp (hu0_eq ▸ Finset.mem_filter.mpr ⟨hqU, h⟩))
                · intro h; obtain ⟨hne, hpU⟩ := Finset.mem_erase.mp hpE
                  exact hne (Finset.mem_singleton.mp (hu0_eq ▸ Finset.mem_filter.mpr ⟨hpU, h.symm⟩))
                · exact hUmax_ind p (Finset.mem_erase.mp hpE).2 q (Finset.mem_erase.mp hqE).2 hpq⟩
            have hx_nE : x ∉ Umax.erase u₀ := fun h => hxnU (Finset.mem_erase.mp h).2
            have hU'_card : U'.card = a := by
              rw [Finset.card_insert_of_notMem hx_nE, Finset.card_erase_of_mem hu0U]
              have : 0 < a := by omega
              omega
            obtain ⟨w, hwU', ht0w⟩ := hex_miss U' hU'_mem hU'_card t₀ ht0T
            rcases Finset.mem_insert.mp hwU' with rfl | hwE
            · exact ⟨t₀, ht0T, u₀, hu0U, ht0u0, hxu0, ht0w.symm⟩
            · obtain ⟨hne, hwU⟩ := Finset.mem_erase.mp hwE
              exact (hne (Finset.mem_singleton.mp (ht0_sole ▸ Finset.mem_filter.mpr ⟨hwU, ht0w⟩))).elim
          · have hNx_ge2 : 1 < (Umax.filter (G.Adj x)).card := by
              have := Finset.card_pos.mpr hNx_ne; omega
            obtain ⟨u₁, hu1m, u₂, hu2m, hu12⟩ := Finset.one_lt_card.mp hNx_ge2
            obtain ⟨hu1U, hxu1⟩ := Finset.mem_filter.mp hu1m
            obtain ⟨hu2U, hxu2⟩ := Finset.mem_filter.mp hu2m
            obtain ⟨t₁, ht1T, ht1_sole⟩ := hsole u₁ hu1m
            obtain ⟨t₂, ht2T, ht2_sole⟩ := hsole u₂ hu2m
            have ht1u1 : G.Adj t₁ u₁ := (Finset.mem_filter.mp (ht1_sole ▸ Finset.mem_singleton_self u₁)).2
            have ht2u2 : G.Adj t₂ u₂ := (Finset.mem_filter.mp (ht2_sole ▸ Finset.mem_singleton_self u₂)).2
            have ht12 : t₁ ≠ t₂ := fun h => by
              rw [h] at ht1_sole; rw [ht1_sole] at ht2_sole
              exact hu12 (Finset.singleton_injective ht2_sole)
            by_cases hxt1 : G.Adj x t₁
            · exact ⟨t₁, ht1T, u₁, hu1U, ht1u1, hxu1, hxt1⟩
            · by_cases hxt2 : G.Adj x t₂
              · exact ⟨t₂, ht2T, u₂, hu2U, ht2u2, hxu2, hxt2⟩
              · -- Induced 5-cycle `![x, u₁, t₁, t₂, u₂]`!
                exfalso
                let f : Fin 5 → U := ![x, u₁, t₁, t₂, u₂]
                have hu1_nT : u₁ ∉ T := (Finset.mem_sdiff.mp (hUmax_sub hu1U)).2
                have hu2_nT : u₂ ∉ T := (Finset.mem_sdiff.mp (hUmax_sub hu2U)).2
                have hne_xu1 : x ≠ u₁ := fun h => hxnU (h ▸ hu1U)
                have hne_xu2 : x ≠ u₂ := fun h => hxnU (h ▸ hu2U)
                have hne_xt1 : x ≠ t₁ := fun h => hx_nT (h ▸ ht1T)
                have hne_xt2 : x ≠ t₂ := fun h => hx_nT (h ▸ ht2T)
                have hne_u1t1 : u₁ ≠ t₁ := fun h => hu1_nT (h ▸ ht1T)
                have hne_u1t2 : u₁ ≠ t₂ := fun h => hu1_nT (h ▸ ht2T)
                have hne_u2t1 : u₂ ≠ t₁ := fun h => hu2_nT (h ▸ ht1T)
                have hne_u2t2 : u₂ ≠ t₂ := fun h => hu2_nT (h ▸ ht2T)
                have hnu1t2 : ¬ G.Adj u₁ t₂ := fun h =>
                  hu12 (Finset.mem_singleton.mp (ht2_sole ▸ Finset.mem_filter.mpr ⟨hu1U, h.symm⟩))
                have hnu2t1 : ¬ G.Adj u₂ t₁ := fun h =>
                  hu12.symm (Finset.mem_singleton.mp (ht1_sole ▸ Finset.mem_filter.mpr ⟨hu2U, h.symm⟩))
                refine hC5 ⟨f, ?_, ?_, ?_⟩
                · intro p q hpq
                  fin_cases p <;> fin_cases q <;> dsimp [f] at hpq ⊢
                  all_goals first | exact (hne_xu1 hpq).elim | exact (hne_xu1 hpq.symm).elim |
                    exact (hne_xu2 hpq).elim | exact (hne_xu2 hpq.symm).elim |
                    exact (hne_xt1 hpq).elim | exact (hne_xt1 hpq.symm).elim |
                    exact (hne_xt2 hpq).elim | exact (hne_xt2 hpq.symm).elim |
                    exact (hne_u1t1 hpq).elim | exact (hne_u1t1 hpq.symm).elim |
                    exact (hne_u1t2 hpq).elim | exact (hne_u1t2 hpq.symm).elim |
                    exact (hne_u2t1 hpq).elim | exact (hne_u2t1 hpq.symm).elim |
                    exact (hne_u2t2 hpq).elim | exact (hne_u2t2 hpq.symm).elim |
                    exact (hu12 hpq).elim | exact (hu12 hpq.symm).elim |
                    exact (ht12 hpq).elim | exact (ht12 hpq.symm).elim
                · intro p; fin_cases p
                  · exact hxu1
                  · exact ht1u1.symm
                  · exact hTcl t₁ ht1T t₂ ht2T ht12
                  · exact ht2u2
                  · exact hxu2.symm
                · intro p q hpq h1 h2
                  fin_cases p <;> fin_cases q <;> dsimp [f] at hpq h1 h2 ⊢
                  all_goals first
                    | exact (hpq rfl).elim
                    | exact (h1 (by decide)).elim
                    | exact (h2 (by decide)).elim
                    | exact hxt1
                    | exact (fun h => hxt1 h.symm)
                    | exact hxt2
                    | exact (fun h => hxt2 h.symm)
                    | exact hnu1t2
                    | exact (fun h => hnu1t2 h.symm)
                    | exact hnu2t1
                    | exact (fun h => hnu2t1 h.symm)
                    | exact hUmax_ind u₁ hu1U u₂ hu2U hu12
                    | exact hUmax_ind u₂ hu2U u₁ hu1U hu12.symm
        -- Case split on `(a, H_set.card)`: `a = H_set.card`, `a = 3 < H_set.card`, or `a = 4 ∧ H_set.card = 5`.
        by_cases hah : a = H_set.card
        · have hU_eq_H : Umax = H_set := Finset.eq_of_subset_of_card_le hUmax_sub (by omega)
          let rep (t : U) : U := if ht : t ∈ T then (hsees_all t ht).choose else t
          have hrep : ∀ t ∈ T, rep t ∈ Umax ∧ G.Adj t (rep t) := fun t ht => by
            simpa [rep, ht] using Finset.mem_filter.mp (hsees_all t ht).choose_spec
          have hrep_inj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, rep t₁ = rep t₂ → t₁ = t₂ := fun t₁ ht1 t₂ ht2 heq => by
            by_contra hne
            exact Finset.disjoint_left.mp (hNU_disj t₁ ht1 t₂ ht2 hne)
              (Finset.mem_filter.mpr (hrep t₁ ht1)) (heq ▸ Finset.mem_filter.mpr (hrep t₂ ht2))
          obtain ⟨𝒞0, h𝒞0_cl, h𝒞0_cov, h𝒞0_card⟩ :=
            hpair_cover T rep (Finset.Subset.refl T) hrep hrep_inj (Umax \ T.image rep)
              Finset.sdiff_subset Finset.sdiff_disjoint
          refine ⟨Umax, 𝒞0, hUmax_ind, ⟨h𝒞0_cl, fun u => ?_⟩, ?_⟩
          · apply h𝒞0_cov
            by_cases huT : u ∈ T
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ huT)
            · have huU : u ∈ Umax := hU_eq_H ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huT⟩
              by_cases huI : u ∈ T.image rep
              · exact Finset.mem_union_left _ (Finset.mem_union_right _ huI)
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨huU, huI⟩)
          · have hsub_img : T.image rep ⊆ Umax := Finset.image_subset_iff.mpr fun t ht => (hrep t ht).1
            have himg_card : (T.image rep).card = T.card := Finset.card_image_of_injOn hrep_inj
            have hsdiff_card : (Umax \ T.image rep).card = a - T.card := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_img, himg_card]
            omega
        · by_cases ha3 : a = 3
          · have hT_eq3 : T.card = 3 := by omega
            -- Each `t ∈ T` has a UNIQUE neighbor `rep t` in `Umax` (since `∑ |N_U(t)| ≤ 3` and each ≥ 1).
            have hNU_eq1 : ∀ t ∈ T, (Umax.filter (G.Adj t)).card = 1 := by
              have hsum : ∑ t ∈ T, (Umax.filter (G.Adj t)).card ≤ 3 := by
                have hsub : T.biUnion (fun t => Umax.filter (G.Adj t)) ⊆ Umax :=
                  Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _
                have := Finset.card_le_card hsub
                rw [Finset.card_biUnion hNU_disj] at this; omega
              intro t ht
              have h1 := Finset.card_pos.mpr (hsees_all t ht)
              have hrest : 2 ≤ ∑ s ∈ T.erase t, (Umax.filter (G.Adj s)).card := by
                calc 2 = (T.erase t).card := by rw [Finset.card_erase_of_mem ht, hT_eq3]
                  _ = ∑ _s ∈ T.erase t, 1 := by simp
                  _ ≤ ∑ s ∈ T.erase t, (Umax.filter (G.Adj s)).card :=
                      Finset.sum_le_sum fun s hs => Finset.card_pos.mpr (hsees_all s (Finset.mem_erase.mp hs).2)
              have hsplit := Finset.add_sum_erase T (fun s => (Umax.filter (G.Adj s)).card) ht
              omega
            let rep (t : U) : U := if ht : t ∈ T then (hsees_all t ht).choose else t
            have hrep_spec : ∀ t ∈ T, Umax.filter (G.Adj t) = {rep t} := fun t ht => by
              have hmem : rep t ∈ Umax.filter (G.Adj t) := by simpa [rep, ht] using (hsees_all t ht).choose_spec
              exact (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hmem)
                (by rw [hNU_eq1 t ht, Finset.card_singleton])).symm
            have hUmax_eq_img : Umax = T.image rep := by
              have hsub : T.image rep ⊆ Umax := Finset.image_subset_iff.mpr fun t ht =>
                (Finset.mem_filter.mp (hrep_spec t ht ▸ Finset.mem_singleton_self _)).1
              have hinj : Set.InjOn rep T := fun t₁ ht1 t₂ ht2 heq => by
                by_contra hne
                exact Finset.disjoint_left.mp (hNU_disj t₁ ht1 t₂ ht2 hne)
                  (hrep_spec t₁ ht1 ▸ Finset.mem_singleton_self _)
                  (heq ▸ hrep_spec t₂ ht2 ▸ Finset.mem_singleton_self _)
              have hU3 : Umax.card = 3 := ha3
              exact (Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj, hT_eq3, hU3])).symm
            have hx_attach : ∀ x ∈ H_set \ Umax, ∃ t ∈ T, G.Adj x t ∧ G.Adj x (rep t) := by
              intro x hx
              have hsole : ∀ u ∈ Umax.filter (G.Adj x), ∃ t ∈ T, Umax.filter (G.Adj t) = {u} := fun u hu => by
                have huU := (Finset.mem_filter.mp hu).1
                rw [hUmax_eq_img] at huU
                obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp huU
                exact ⟨t, htT, hrep_spec t htT⟩
              obtain ⟨t₀, ht0T, u₀, hu0U, ht0u0, hxu0, hxt0⟩ := hsole_tri x hx hsole
              have hu0_eq : u₀ = rep t₀ := Finset.mem_singleton.mp (hrep_spec t₀ ht0T ▸ Finset.mem_filter.mpr ⟨hu0U, ht0u0⟩)
              exact ⟨t₀, ht0T, hxt0, hu0_eq ▸ hxu0⟩
            -- Build `3` cliques `K_t = {t, rep t} ∪ {x ∈ H_set \ Umax | G.Adj x t ∧ G.Adj x (rep t)}`.
            let blk (t : U) : Finset U :=
              {t, rep t} ∪ (H_set \ Umax).filter fun x => G.Adj x t ∧ G.Adj x (rep t)
            let 𝒞 : Finset (Finset U) := T.image blk
            refine ⟨Umax, 𝒞, hUmax_ind, ⟨?_, ?_⟩, ?_⟩
            · intro K hK
              obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp hK
              have ht_rep : G.Adj t (rep t) :=
                (Finset.mem_filter.mp (hrep_spec t htT ▸ Finset.mem_singleton_self _)).2
              have hne_tr : t ≠ rep t := G.ne_of_adj ht_rep
              refine ⟨⟨t, by simp [blk]⟩, fun p hp q hq hpq => ?_⟩
              rcases Finset.mem_union.mp hp with hp1 | hp2 <;> rcases Finset.mem_union.mp hq with hq1 | hq2
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hp1 hq1
                rcases hp1 with rfl | rfl <;> rcases hq1 with rfl | rfl
                · exact (hpq rfl).elim
                · exact ht_rep
                · exact ht_rep.symm
                · exact (hpq rfl).elim
              · obtain ⟨hqt, hqr⟩ := (Finset.mem_filter.mp hq2).2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
                rcases hp1 with rfl | rfl
                · exact hqt.symm
                · exact hqr.symm
              · obtain ⟨hpt, hpr⟩ := (Finset.mem_filter.mp hp2).2
                simp only [Finset.mem_insert, Finset.mem_singleton] at hq1
                rcases hq1 with rfl | rfl
                · exact hpt
                · exact hpr
              · obtain ⟨hpt, hpr⟩ := (Finset.mem_filter.mp hp2).2
                obtain ⟨hqt, hqr⟩ := (Finset.mem_filter.mp hq2).2
                exact hdiam t (rep t) p q hne_tr (G.ne_of_adj hpt) (G.ne_of_adj hpr)
                  (G.ne_of_adj hqt) (G.ne_of_adj hqr) hpq ht_rep hpt hpr hqt hqr
            · intro u
              by_cases huT : u ∈ T
              · exact ⟨blk u, Finset.mem_image_of_mem _ huT, by simp [blk]⟩
              · have huH : u ∈ H_set := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huT⟩
                by_cases huU : u ∈ Umax
                · rw [hUmax_eq_img] at huU
                  obtain ⟨t, htT, rfl⟩ := Finset.mem_image.mp huU
                  exact ⟨blk t, Finset.mem_image_of_mem _ htT, by simp [blk]⟩
                · obtain ⟨t, htT, hut, hur⟩ := hx_attach u (Finset.mem_sdiff.mpr ⟨huH, huU⟩)
                  exact ⟨blk t, Finset.mem_image_of_mem _ htT,
                    Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨huH, huU⟩, hut, hur⟩)⟩
            · exact Finset.card_image_le.trans (by omega)
          · -- Only remaining case: `a = 4` and `H_set.card = 5`, so `H_set \ Umax = {x}`.
            have hU4 : Umax.card = 4 := by omega
            have hh5 : H_set.card = 5 := by omega
            have hsdiff1 : (H_set \ Umax).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUmax_sub, hh5, hU4]
            obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hsdiff1
            have hx_mem : x ∈ H_set \ Umax := hx_eq ▸ Finset.mem_singleton_self x
            by_cases hnonsole : ∃ u ∈ Umax.filter (G.Adj x), ∀ t ∈ T, Umax.filter (G.Adj t) ≠ {u}
            · obtain ⟨u₀, hu0m, hns⟩ := hnonsole
              obtain ⟨hu0U, hxu0⟩ := Finset.mem_filter.mp hu0m
              have hsees_without : ∀ t ∈ T, ((Umax.filter (G.Adj t)).erase u₀).Nonempty := fun t ht => by
                by_contra hemp
                rw [Finset.not_nonempty_iff_eq_empty] at hemp
                have hsub1 : Umax.filter (G.Adj t) ⊆ {u₀} := fun w hw => by
                  by_contra hne
                  exact Finset.notMem_empty w (hemp ▸ Finset.mem_erase.mpr ⟨Finset.mem_singleton.not.mp hne, hw⟩)
                have hcard1 : (Umax.filter (G.Adj t)).card = 1 :=
                  le_antisymm ((Finset.card_le_card hsub1).trans (by rw [Finset.card_singleton]))
                    (Finset.card_pos.mpr (hsees_all t ht))
                exact hns t ht (Finset.eq_of_subset_of_card_le hsub1 (by rw [hcard1, Finset.card_singleton]))
              let rep (t : U) : U := if ht : t ∈ T then (hsees_without t ht).choose else t
              have hrep_spec' : ∀ t ∈ T, rep t ∈ (Umax.filter (G.Adj t)).erase u₀ := fun t ht => by
                dsimp only [rep]; simp only [ht, ↓reduceDIte]; exact (hsees_without t ht).choose_spec
              have hrep_ne : ∀ t ∈ T, rep t ≠ u₀ := fun t ht => (Finset.mem_erase.mp (hrep_spec' t ht)).1
              have hrep : ∀ t ∈ T, rep t ∈ Umax ∧ G.Adj t (rep t) := fun t ht =>
                Finset.mem_filter.mp (Finset.mem_erase.mp (hrep_spec' t ht)).2
              have hrep_inj : ∀ t₁ ∈ T, ∀ t₂ ∈ T, rep t₁ = rep t₂ → t₁ = t₂ := fun t₁ ht1 t₂ ht2 heq => by
                by_contra hne
                exact Finset.disjoint_left.mp (hNU_disj t₁ ht1 t₂ ht2 hne)
                  (Finset.mem_filter.mpr (hrep t₁ ht1)) (heq ▸ Finset.mem_filter.mpr (hrep t₂ ht2))
              let R : Finset U := (Umax.erase u₀) \ T.image rep
              obtain ⟨𝒞0, h𝒞0_cl, h𝒞0_cov, h𝒞0_card⟩ :=
                hpair_cover T rep (Finset.Subset.refl T) hrep hrep_inj R
                  (Finset.sdiff_subset.trans (Finset.erase_subset _ _)) Finset.sdiff_disjoint
              let 𝒞 := insert ({x, u₀} : Finset U) 𝒞0
              refine ⟨Umax, 𝒞, hUmax_ind, ⟨?_, ?_⟩, ?_⟩
              · intro K hK
                rcases Finset.mem_insert.mp hK with rfl | hK0
                · refine ⟨⟨x, by simp⟩, fun p hp q hq hpq => ?_⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
                  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
                  · exact (hpq rfl).elim
                  · exact hxu0
                  · exact hxu0.symm
                  · exact (hpq rfl).elim
                · exact h𝒞0_cl K hK0
              · intro u
                by_cases hxu : u = x ∨ u = u₀
                · exact ⟨{x, u₀}, Finset.mem_insert_self _ _, by rcases hxu with rfl | rfl <;> simp⟩
                · push Not at hxu
                  have hu_in : u ∈ T ∪ T.image rep ∪ R := by
                    by_cases huT : u ∈ T
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _ huT)
                    · have huU : u ∈ Umax := by
                        by_contra hnu
                        have huH : u ∈ H_set \ Umax := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huT⟩, hnu⟩
                        exact hxu.1 (Finset.mem_singleton.mp (hx_eq ▸ huH))
                      by_cases huI : u ∈ T.image rep
                      · exact Finset.mem_union_left _ (Finset.mem_union_right _ huI)
                      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxu.2, huU⟩, huI⟩)
                  obtain ⟨K, hK, huK⟩ := h𝒞0_cov u hu_in
                  exact ⟨K, Finset.mem_insert_of_mem hK, huK⟩
              · have hsub_img : T.image rep ⊆ Umax.erase u₀ := Finset.image_subset_iff.mpr fun t ht =>
                  Finset.mem_erase.mpr ⟨hrep_ne t ht, (hrep t ht).1⟩
                have himg_card : (T.image rep).card = T.card := Finset.card_image_of_injOn hrep_inj
                have hR_card : R.card = 3 - T.card := by
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_img, himg_card,
                    Finset.card_erase_of_mem hu0U, hU4]
                have hT_le3 : T.card ≤ 3 := by
                  have := Finset.card_le_card hsub_img
                  rw [himg_card, Finset.card_erase_of_mem hu0U, hU4] at this; omega
                have h1 : 𝒞.card ≤ 𝒞0.card + 1 :=
                  (Finset.card_insert_le ({x, u₀} : Finset U) 𝒞0).trans (Nat.add_le_add_right le_rfl 1)
                omega
            · -- Every neighbor of `x` in `Umax` is a sole rep! Use `hsole_tri` to build a 3-clique `{x, u₀, t₀}`.
              push Not at hnonsole
              obtain ⟨t₀, ht0T, u₀, hu0U, ht0u0, hxu0, hxt0⟩ := hsole_tri x hx_mem hnonsole
              let T' := T.erase t₀
              let rep (t : U) : U := if ht : t ∈ T' then (hsees_all t (Finset.mem_erase.mp ht).2).choose else t
              have hrep : ∀ t ∈ T', rep t ∈ Umax ∧ G.Adj t (rep t) := fun t ht =>
                Finset.mem_filter.mp (by simpa [rep, ht] using (hsees_all t (Finset.mem_erase.mp ht).2).choose_spec)
              have hrep_ne : ∀ t ∈ T', rep t ≠ u₀ := fun t ht heq =>
                Finset.disjoint_left.mp (hNU_disj t (Finset.mem_erase.mp ht).2 t₀ ht0T (Finset.mem_erase.mp ht).1)
                  (Finset.mem_filter.mpr (hrep t ht)) (heq ▸ Finset.mem_filter.mpr ⟨hu0U, ht0u0⟩)
              have hrep_inj : ∀ t₁ ∈ T', ∀ t₂ ∈ T', rep t₁ = rep t₂ → t₁ = t₂ := fun t₁ ht1 t₂ ht2 heq => by
                by_contra hne
                exact Finset.disjoint_left.mp (hNU_disj t₁ (Finset.mem_erase.mp ht1).2 t₂ (Finset.mem_erase.mp ht2).2 hne)
                  (Finset.mem_filter.mpr (hrep t₁ ht1)) (heq ▸ Finset.mem_filter.mpr (hrep t₂ ht2))
              let R : Finset U := (Umax.erase u₀) \ T'.image rep
              obtain ⟨𝒞0, h𝒞0_cl, h𝒞0_cov, h𝒞0_card⟩ :=
                hpair_cover T' rep (Finset.erase_subset _ _) hrep hrep_inj R
                  (Finset.sdiff_subset.trans (Finset.erase_subset _ _)) Finset.sdiff_disjoint
              let 𝒞 := insert ({x, u₀, t₀} : Finset U) 𝒞0
              refine ⟨Umax, 𝒞, hUmax_ind, ⟨?_, ?_⟩, ?_⟩
              · intro K hK
                rcases Finset.mem_insert.mp hK with rfl | hK0
                · refine ⟨⟨x, by simp⟩, fun p hp q hq hpq => ?_⟩
                  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
                  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
                  · exact (hpq rfl).elim
                  · exact hxu0
                  · exact hxt0
                  · exact hxu0.symm
                  · exact (hpq rfl).elim
                  · exact ht0u0.symm
                  · exact hxt0.symm
                  · exact ht0u0
                  · exact (hpq rfl).elim
                · exact h𝒞0_cl K hK0
              · intro u
                by_cases h3 : u = x ∨ u = u₀ ∨ u = t₀
                · exact ⟨{x, u₀, t₀}, Finset.mem_insert_self _ _, by rcases h3 with rfl | rfl | rfl <;> simp⟩
                · push Not at h3
                  have hu_in : u ∈ T' ∪ T'.image rep ∪ R := by
                    by_cases huT : u ∈ T
                    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨h3.2.2, huT⟩))
                    · have huU : u ∈ Umax := by
                        by_contra hnu
                        have huH : u ∈ H_set \ Umax := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, huT⟩, hnu⟩
                        exact h3.1 (Finset.mem_singleton.mp (hx_eq ▸ huH))
                      by_cases huI : u ∈ T'.image rep
                      · exact Finset.mem_union_left _ (Finset.mem_union_right _ huI)
                      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨h3.2.1, huU⟩, huI⟩)
                  obtain ⟨K, hK, huK⟩ := h𝒞0_cov u hu_in
                  exact ⟨K, Finset.mem_insert_of_mem hK, huK⟩
              · have hsub_img : T'.image rep ⊆ Umax.erase u₀ := Finset.image_subset_iff.mpr fun t ht =>
                  Finset.mem_erase.mpr ⟨hrep_ne t ht, (hrep t ht).1⟩
                have himg_card : (T'.image rep).card = T'.card := Finset.card_image_of_injOn hrep_inj
                have hT'_card : T'.card = T.card - 1 := Finset.card_erase_of_mem ht0T
                have hR_card : R.card = 3 - T'.card := by
                  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub_img, himg_card,
                    Finset.card_erase_of_mem hu0U, hU4]
                have hT'_le3 : T'.card ≤ 3 := by
                  have := Finset.card_le_card hsub_img
                  rw [himg_card, Finset.card_erase_of_mem hu0U, hU4] at this; omega
                have h1 : 𝒞.card ≤ 𝒞0.card + 1 :=
                  (Finset.card_insert_le ({x, u₀, t₀} : Finset U) 𝒞0).trans (Nat.add_le_add_right le_rfl 1)
                omega

private def selConfGraph {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (F : Finset (DirTri D)) : SimpleGraph {T : DirTri D // T ∈ F} where
  Adj x y := x ≠ y ∧ ¬ Disjoint (triArcs D x.1) (triArcs D y.1)
  symm := ⟨fun _ _ ⟨hne, hnd⟩ => ⟨hne.symm, fun hd => hnd hd.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private lemma selConfGraph_clique_common_arc {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (F : Finset (DirTri D)) (K : Finset {T : DirTri D // T ∈ F})
    (hne : K.Nonempty) (hcl : IsCliqueSet (selConfGraph D F) K) :
    ∃ e : Arc D, ∀ x ∈ K, triHasArc D x.1 e := by
  by_cases h1 : K.card = 1
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    obtain ⟨e, he⟩ := triArcs_nonempty x.1
    exact ⟨e, fun y hy => by rw [Finset.mem_singleton.mp hy]; exact mem_triArcs.mp he⟩
  · have hgt : 1 < K.card := by have := Finset.card_pos.mpr hne; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨e, hex, hey⟩ := Finset.not_disjoint_iff.mp (hcl x hx y hy hxy).2
    refine ⟨e, fun z hz => ?_⟩
    by_cases hzx : z = x
    · exact hzx ▸ mem_triArcs.mp hex
    · by_cases hzy : z = y
      · exact hzy ▸ mem_triArcs.mp hey
      · obtain ⟨e1, he1z, he1x⟩ := Finset.not_disjoint_iff.mp (hcl z hz x hx hzx).2
        obtain ⟨e2, he2z, he2y⟩ := Finset.not_disjoint_iff.mp (hcl z hz y hy hzy).2
        by_cases h1e : e1 = e
        · exact h1e ▸ mem_triArcs.mp he1z
        · by_cases h2e : e2 = e
          · exact h2e ▸ mem_triArcs.mp he2z
          · by_cases h12 : e1 = e2
            · exact (dirC3_incidence_no_four_cycle D (fun h => hxy (Subtype.ext h)) h1e
                (mem_triArcs.mp he1x) (mem_triArcs.mp hex)
                (h12 ▸ mem_triArcs.mp he2y) (mem_triArcs.mp hey)).elim
            · exact (dirC3_incidence_no_six_cycle D (fun h => hxy (Subtype.ext h))
                (fun h => hzx (Subtype.ext h.symm)) (fun h => hzy (Subtype.ext h.symm))
                (Ne.symm h1e) (Ne.symm h2e) h12
                (mem_triArcs.mp hex) (mem_triArcs.mp he1x)
                (mem_triArcs.mp hey) (mem_triArcs.mp he2y)
                (mem_triArcs.mp he1z) (mem_triArcs.mp he2z)).elim

private lemma selConfGraph_diamondFree {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (F : Finset (DirTri D)) : IsDiamondFree (selConfGraph D F) := by
  intro a b x y hab hxa hxb hya hyb hxy h_ab h_xa h_xb h_ya h_yb
  have hcl_x : IsCliqueSet (selConfGraph D F) {a, b, x} := fun p hp q hq hpq => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact (hpq rfl).elim
    · exact h_ab
    · exact h_xa.symm
    · exact h_ab.symm
    · exact (hpq rfl).elim
    · exact h_xb.symm
    · exact h_xa
    · exact h_xb
    · exact (hpq rfl).elim
  have hcl_y : IsCliqueSet (selConfGraph D F) {a, b, y} := fun p hp q hq hpq => by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
    · exact (hpq rfl).elim
    · exact h_ab
    · exact h_ya.symm
    · exact h_ab.symm
    · exact (hpq rfl).elim
    · exact h_yb.symm
    · exact h_ya
    · exact h_yb
    · exact (hpq rfl).elim
  obtain ⟨e1, he1⟩ := selConfGraph_clique_common_arc D F {a, b, x} ⟨a, by simp⟩ hcl_x
  obtain ⟨e2, he2⟩ := selConfGraph_clique_common_arc D F {a, b, y} ⟨a, by simp⟩ hcl_y
  have he12 : e1 = e2 := by
    by_contra hne
    exact dirC3_incidence_no_four_cycle D (fun h => hab (Subtype.ext h)) hne
      (he1 a (by simp)) (he2 a (by simp)) (he1 b (by simp)) (he2 b (by simp))
  exact ⟨hxy, Finset.not_disjoint_iff.mpr ⟨e1, mem_triArcs.mpr (he1 x (by simp)),
    mem_triArcs.mpr (he12 ▸ he2 y (by simp))⟩⟩

private lemma selConfGraph_no_induced_c5 {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hor : D.IsOriented) (hI52 : I52Free D) (F : Finset (DirTri D)) :
    NoInducedCycle (selConfGraph D F) 5 := by
  rintro ⟨f, hf_inj, hf_adj, hf_no⟩
  have hex : ∀ i : Fin 5, ∃ e : Arc D, triHasArc D (f i).1 e ∧ triHasArc D (f (i + 1)).1 e := fun i => by
    have hidx : (⟨(i.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i + 1 := by
      fin_cases i <;> decide
    obtain ⟨e, h1, h2⟩ := Finset.not_disjoint_iff.mp (hidx ▸ (hf_adj i).2)
    exact ⟨e, mem_triArcs.mp h1, mem_triArcs.mp h2⟩
  choose e he1 he2 using hex
  have he_inj : Function.Injective e := by
    intro i j hij
    by_contra hne
    have hshare : ∀ p q : Fin 5, p ≠ q →
        (p = i ∨ p = i + 1) → (q = j ∨ q = j + 1) →
        (selConfGraph D F).Adj (f p) (f q) := fun p q hpq hp hq =>
      ⟨fun h => hpq (hf_inj h), Finset.not_disjoint_iff.mpr ⟨e i,
        mem_triArcs.mpr (by rcases hp with hp | hp <;> rw [hp]; exact he1 i; exact he2 i),
        mem_triArcs.mpr (by rw [hij]; rcases hq with hq | hq <;> rw [hq]; exact he1 j; exact he2 j)⟩⟩
    have hbad : ∀ a b : Fin 5, a ≠ b →
        ∃ p q : Fin 5, (p = a ∨ p = a + 1) ∧ (q = b ∨ q = b + 1) ∧
          p ≠ q ∧ (p.1 + 1) % 5 ≠ q.1 ∧ (q.1 + 1) % 5 ≠ p.1 := by decide
    obtain ⟨p, q, hp, hq, hpq, h1, h2⟩ := hbad i j hne
    exact hf_no p q hpq h1 h2 (hshare p q hpq hp hq)
  let e' : Fin 5 → Arc D := fun i => e (i - 1)
  have he'_inj : Function.Injective e' := fun i j hij => by
    have := he_inj hij; exact sub_left_inj.mp this
  exact not_I52Free_of_conflict_c5 hor (fun i => (f i).1) e'
    (fun i j hij => hf_inj (Subtype.ext hij)) he'_inj
    (fun i => by dsimp only [e']; simpa [sub_add_cancel] using he2 (i - 1))
    (fun i => by dsimp only [e']; simpa [add_sub_cancel_right] using he1 i) hI52

private lemma tauSel_le_nuSel_of_confGraph_cover {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {F : Finset (DirTri D)}
    (I : Finset {T : DirTri D // T ∈ F}) (𝒞 : Finset (Finset {T : DirTri D // T ∈ F}))
    (hI : IsIndepSet (selConfGraph D F) I) (h𝒞 : IsCliqueCover (selConfGraph D F) 𝒞)
    (hle : 𝒞.card ≤ I.card) : tauSel D F ≤ nuSel D F := by
  have hnu : I.card ≤ nuSel D F := by
    let M : Finset (DirTri D) := I.image Subtype.val
    have hM_pack : IsTriPacking D F M := ⟨fun T hT => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hT; exact x.2,
      fun t₁ h1 t₂ h2 hne => by
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h2
        have hxy : x ≠ y := fun h => hne (congrArg Subtype.val h)
        by_contra hnd
        exact hI x hx y hy hxy ⟨hxy, hnd⟩⟩
    have hMc : M.card = I.card := Finset.card_image_of_injective _ Subtype.val_injective
    exact hMc ▸ card_le_nuSel hM_pack
  have htau : tauSel D F ≤ 𝒞.card := by
    let arcOf (K : Finset {T : DirTri D // T ∈ F}) : Option (Arc D) :=
      if h : K ∈ 𝒞 then some (selConfGraph_clique_common_arc D F K (h𝒞.1 K h).1 (h𝒞.1 K h).2).choose else none
    let C : Finset (Arc D) := 𝒞.biUnion fun K =>
      if h : K ∈ 𝒞 then {(selConfGraph_clique_common_arc D F K (h𝒞.1 K h).1 (h𝒞.1 K h).2).choose} else ∅
    have hC_cov : IsTriCover D F C := fun T hT => by
      obtain ⟨K, hK, hTK⟩ := h𝒞.2 ⟨T, hT⟩
      let e := (selConfGraph_clique_common_arc D F K (h𝒞.1 K hK).1 (h𝒞.1 K hK).2).choose
      have he_spec := (selConfGraph_clique_common_arc D F K (h𝒞.1 K hK).1 (h𝒞.1 K hK).2).choose_spec
      exact ⟨e, Finset.mem_biUnion.mpr ⟨K, hK, by simp [hK, e]⟩, he_spec ⟨T, hT⟩ hTK⟩
    have hC_card : C.card ≤ 𝒞.card := by
      calc C.card ≤ ∑ K ∈ 𝒞, (if h : K ∈ 𝒞 then ({(selConfGraph_clique_common_arc D F K (h𝒞.1 K h).1 (h𝒞.1 K h).2).choose} : Finset (Arc D)) else ∅).card :=
              Finset.card_biUnion_le
        _ ≤ ∑ _K ∈ 𝒞, 1 := Finset.sum_le_sum fun K hK => by simp [hK]
        _ = 𝒞.card := by simp
    exact (tauSel_le_card hC_cov).trans hC_card
  omega

private lemma induced_c7_uses_ge_14_arcs_and_7_verts {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hor : D.IsOriented) {F : Finset (DirTri D)}
    (f : Fin 7 → {T : DirTri D // T ∈ F}) (hf_inj : Function.Injective f)
    (hf_adj : ∀ i : Fin 7, (selConfGraph D F).Adj (f i) (f ⟨(i.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩))
    (hf_no : ∀ i j : Fin 7, i ≠ j → (i.1 + 1) % 7 ≠ j.1 → (j.1 + 1) % 7 ≠ i.1 → ¬ (selConfGraph D F).Adj (f i) (f j)) :
    7 ≤ (usedVerts D F).card ∧ 14 ≤ (usedArcs D F).card := by
  have hmod_eq : ∀ i : Fin 7, (⟨(i.1 + 1) % 7, Nat.mod_lt _ (by omega)⟩ : Fin 7) = i + 1 := by decide
  have hex : ∀ i : Fin 7, ∃ e : Arc D, triHasArc D (f i).1 e ∧ triHasArc D (f (i + 1)).1 e := fun i => by
    obtain ⟨e, h1, h2⟩ := Finset.not_disjoint_iff.mp (hmod_eq i ▸ (hf_adj i).2)
    exact ⟨e, mem_triArcs.mp h1, mem_triArcs.mp h2⟩
  choose e he1 he2 using hex
  have he_inj : Function.Injective e := by
    intro i j hij
    by_contra hne
    have hshare : ∀ p q : Fin 7, p ≠ q → (p = i ∨ p = i + 1) → (q = j ∨ q = j + 1) →
        (selConfGraph D F).Adj (f p) (f q) := fun p q hpq hp hq =>
      ⟨fun h => hpq (hf_inj h), Finset.not_disjoint_iff.mpr ⟨e i,
        mem_triArcs.mpr (by rcases hp with hp | hp <;> rw [hp]; exact he1 i; exact he2 i),
        mem_triArcs.mpr (by rw [hij]; rcases hq with hq | hq <;> rw [hq]; exact he1 j; exact he2 j)⟩⟩
    have hbad : ∀ a b : Fin 7, a ≠ b →
        ∃ p q : Fin 7, (p = a ∨ p = a + 1) ∧ (q = b ∨ q = b + 1) ∧
          p ≠ q ∧ (p.1 + 1) % 7 ≠ q.1 ∧ (q.1 + 1) % 7 ≠ p.1 := by decide
    obtain ⟨p, q, hp, hq, hpq, h1, h2⟩ := hbad i j hne
    exact hf_no p q hpq h1 h2 (hshare p q hpq hp hq)
  -- For each `i : Fin 7`, choose the third arc `r i ∈ triArcs (f i) \ {e (i - 1), e i}`.
  have hex_r : ∀ i : Fin 7, ∃ a : Arc D, triHasArc D (f i).1 a ∧ a ≠ e (i - 1) ∧ a ≠ e i := fun i => by
    have hcard_sdiff : (triArcs D (f i).1 \ {e (i - 1), e i}).card ≥ 1 := by
      have h1 := Finset.card_sdiff_add_card_inter (triArcs D (f i).1) {e (i - 1), e i}
      have h2 : (triArcs D (f i).1 ∩ {e (i - 1), e i}).card ≤ 2 :=
        (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_le_two)
      rw [triArcs_card] at h1; omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hcard_sdiff
    obtain ⟨ha1, ha2⟩ := Finset.mem_sdiff.mp ha
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha2
    exact ⟨a, mem_triArcs.mp ha1, ha2.1, ha2.2⟩
  choose r hr_mem hr_ne_prev hr_ne_cur using hex_r
  have hr_ne_e : ∀ i j : Fin 7, r i ≠ e j := fun i j heq => by
    have hj_not : j ≠ i - 1 ∧ j ≠ i := ⟨fun h => hr_ne_prev i (h ▸ heq), fun h => hr_ne_cur i (h ▸ heq)⟩
    have hbad : ∀ a b : Fin 7, b ≠ a - 1 → b ≠ a →
        ∃ q : Fin 7, (q = b ∨ q = b + 1) ∧ a ≠ q ∧ (a.1 + 1) % 7 ≠ q.1 ∧ (q.1 + 1) % 7 ≠ a.1 := by decide
    obtain ⟨q, hq, haq, h1, h2⟩ := hbad i j hj_not.1 hj_not.2
    exact hf_no i q haq h1 h2 ⟨fun h => haq (hf_inj h), Finset.not_disjoint_iff.mpr ⟨r i,
      mem_triArcs.mpr (hr_mem i), mem_triArcs.mpr (by rw [heq]; rcases hq with hq | hq <;> rw [hq]; exact he1 j; exact he2 j)⟩⟩
  have hr_inj : Function.Injective r := fun i j hij => by
    by_contra hne
    by_cases h1 : (i.1 + 1) % 7 = j.1
    · have hj : j = i + 1 := (Fin.ext h1.symm).trans (hmod_eq i)
      subst hj
      exact dirC3_incidence_no_four_cycle D (fun h => hne (hf_inj (Subtype.ext h))) (hr_ne_cur i)
        (hr_mem i) (he1 i) (hij ▸ hr_mem (i + 1)) (he2 i)
    · by_cases h2 : (j.1 + 1) % 7 = i.1
      · have hi : i = j + 1 := (Fin.ext h2.symm).trans (hmod_eq j)
        subst hi
        exact dirC3_incidence_no_four_cycle D (fun h => Ne.symm hne (hf_inj (Subtype.ext h))) (hr_ne_cur j)
          (hr_mem j) (he1 j) (hij.symm ▸ hr_mem (j + 1)) (he2 j)
      · exact hf_no i j hne h1 h2 ⟨fun h => hne (hf_inj h),
          Finset.not_disjoint_iff.mpr ⟨r i, mem_triArcs.mpr (hr_mem i), mem_triArcs.mpr (hij ▸ hr_mem j)⟩⟩
  let A14 : Finset (Arc D) := Finset.univ.image e ∪ Finset.univ.image r
  have hdisj_er : Disjoint (Finset.univ.image e) (Finset.univ.image r) :=
    Finset.disjoint_left.mpr fun a h1 h2 => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨i, _, heq⟩ := Finset.mem_image.mp h2
      exact hr_ne_e i j heq
  have hA14_card : A14.card = 14 := by
    rw [Finset.card_union_of_disjoint hdisj_er,
      Finset.card_image_of_injective _ he_inj, Finset.card_image_of_injective _ hr_inj,
      Finset.card_univ, Fintype.card_fin]
  have hA14_sub : A14 ⊆ usedArcs D F := fun a ha => by
    rcases Finset.mem_union.mp ha with h1 | h2
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
      exact Finset.mem_biUnion.mpr ⟨(f i).1, (f i).2, mem_triArcs.mpr (he1 i)⟩
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h2
      exact Finset.mem_biUnion.mpr ⟨(f i).1, (f i).2, mem_triArcs.mpr (hr_mem i)⟩
  have harcs_14 : 14 ≤ (usedArcs D F).card := hA14_card ▸ Finset.card_le_card hA14_sub
  -- Vertex lower bound `≥ 7`: every transition `i → i+1` introduces a unique new vertex `startV i`.
  have htri_inter_eq : ∀ i : Fin 7,
      triVerts D (f i).1 ∩ triVerts D (f (i + 1)).1 = {(e i).1.1, (e i).1.2} := fun i => by
    have hsub : ({(e i).1.1, (e i).1.2} : Finset V) ⊆ triVerts D (f i).1 ∩ triVerts D (f (i + 1)).1 := by
      have ha1 := he1 i; have ha2 := he2 i
      have hmem : ∀ (T : DirTri D) (a : Arc D), triHasArc D T a → a.1.1 ∈ triVerts D T ∧ a.1.2 ∈ triVerts D T := by
        intro T a ha; rcases T with ⟨⟨p, q, s⟩, _⟩; rcases a with ⟨⟨x, y⟩, _⟩
        dsimp only [triHasArc] at ha; rcases ha with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h <;> simp [triVerts]
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(hmem _ _ ha1).1, (hmem _ _ ha2).1⟩
      · exact Finset.mem_inter.mpr ⟨(hmem _ _ ha1).2, (hmem _ _ ha2).2⟩
    have hpair_card : ({(e i).1.1, (e i).1.2} : Finset V).card = 2 :=
      Finset.card_pair (fun h => D.loopless _ (h ▸ (e i).2))
    have hlt3 : (triVerts D (f i).1 ∩ triVerts D (f (i + 1)).1).card ≤ 2 := by
      by_contra hge3
      have hle3 : (triVerts D (f i).1 ∩ triVerts D (f (i + 1)).1).card ≤ 3 :=
        (Finset.card_le_card Finset.inter_subset_left).trans (by rw [triVerts_card])
      have h3 : (triVerts D (f i).1 ∩ triVerts D (f (i + 1)).1).card = 3 := by omega
      have h1 : triVerts D (f i).1 ∩ triVerts D (f (i + 1)).1 = triVerts D (f i).1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [h3, triVerts_card])
      have h2 : triVerts D (f i).1 ∩ triVerts D (f (i + 1)).1 = triVerts D (f (i + 1)).1 :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by rw [h3, triVerts_card])
      have hfeq : f i = f (i + 1) := Subtype.ext (dirTri_eq_of_triVerts_eq hor (h1.symm.trans h2))
      exact (by decide : ∀ k : Fin 7, k ≠ k + 1) i (hf_inj hfeq)
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [hpair_card]; omega)).symm
  have hstart_card : ∀ i : Fin 7, (triVerts D (f (i + 1)).1 \ triVerts D (f i).1).card = 1 := fun i => by
    have h := Finset.card_sdiff_add_card_inter (triVerts D (f (i + 1)).1) (triVerts D (f i).1)
    rw [Finset.inter_comm, htri_inter_eq i,
      Finset.card_pair (fun h' => D.loopless _ (h' ▸ (e i).2)), triVerts_card] at h
    omega
  let startV (i : Fin 7) : V := (Finset.card_pos.mp (by rw [hstart_card i]; omega)).choose
  have hstartV_mem : ∀ i : Fin 7, startV i ∈ triVerts D (f (i + 1)).1 \ triVerts D (f i).1 := fun i =>
    (Finset.card_pos.mp (by rw [hstart_card i]; omega)).choose_spec
  have hstartV_eq_iff : ∀ (i : Fin 7) (v : V),
      startV i = v ↔ v ∈ triVerts D (f (i + 1)).1 ∧ v ∉ triVerts D (f i).1 := fun i v => by
    have hs : triVerts D (f (i + 1)).1 \ triVerts D (f i).1 = {startV i} :=
      (Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (hstartV_mem i))
        (by rw [hstart_card i, Finset.card_singleton])).symm
    rw [← Finset.mem_sdiff, hs, Finset.mem_singleton, eq_comm]
  refine ⟨?_, harcs_14⟩
  by_cases hinj : Function.Injective startV
  · have hsub : Finset.univ.image startV ⊆ usedVerts D F := fun v hv => by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hv
      exact mem_usedVerts.mpr ⟨(f (i + 1)).1, (f (i + 1)).2, (Finset.mem_sdiff.mp (hstartV_mem i)).1⟩
    calc 7 = (Finset.univ.image startV).card := by
            rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      _ ≤ (usedVerts D F).card := Finset.card_le_card hsub
  · unfold Function.Injective at hinj; push Not at hinj
    obtain ⟨i₀, j₀, hij_eq, hij_ne⟩ := hinj
    let v := startV i₀
    let Sv : Finset (Fin 7) := Finset.univ.filter fun k => v ∈ triVerts D (f k).1
    let Ev : Finset (Fin 7) := Finset.univ.filter fun k => k ∉ Sv ∧ k + 1 ∈ Sv
    have hEv_ge2 : 2 ≤ Ev.card := by
      have hi_mem : i₀ ∈ Ev := by
        have h := (hstartV_eq_iff i₀ v).mp rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Sv, h.2], by simp [Sv, h.1]⟩
      have hj_mem : j₀ ∈ Ev := by
        have h := (hstartV_eq_iff j₀ v).mp hij_eq.symm
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Sv, h.2], by simp [Sv, h.1]⟩
      have hpair : ({i₀, j₀} : Finset (Fin 7)) ⊆ Ev := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      exact (Finset.card_pair hij_ne) ▸ Finset.card_le_card hpair
    -- Every `k ∈ Sv` has `k - 1 ∈ Sv ∨ k + 1 ∈ Sv` because `e (k - 1) ≠ e k` span all 3 vertices of `f k`.
    have hno_isol : ∀ k ∈ Sv, k - 1 ∈ Sv ∨ k + 1 ∈ Sv := fun k hk => by
      have hv_k : v ∈ triVerts D (f k).1 := (Finset.mem_filter.mp hk).2
      have hne_e : e (k - 1) ≠ e k := fun h => (by decide : ∀ x : Fin 7, x - 1 ≠ x) k (he_inj h)
      have ha1 : triHasArc D (f k).1 (e (k - 1)) := by simpa [sub_add_cancel] using he2 (k - 1)
      have ha2 : triHasArc D (f k).1 (e k) := he1 k
      have hspan : ∀ (T : DirTri D) (a b : Arc D), a ≠ b → triHasArc D T a → triHasArc D T b →
          ∀ u ∈ triVerts D T, u = a.1.1 ∨ u = a.1.2 ∨ u = b.1.1 ∨ u = b.1.2 := by
        intro T a b hab ha hb u hu
        rcases T with ⟨⟨p, q, s⟩, _⟩; rcases a with ⟨⟨a1, a2⟩, _⟩; rcases b with ⟨⟨b1, b2⟩, _⟩
        dsimp only [triHasArc] at ha hb; simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at hu
        have hne_ab : (a1, a2) ≠ (b1, b2) := fun h => hab (Subtype.ext h)
        rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj ha <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj hb
        all_goals try exact (hne_ab rfl).elim
        all_goals rcases hu with rfl | rfl | rfl <;>
          first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))
      have hmem_e : ∀ (i : Fin 7) (u : V), u = (e i).1.1 ∨ u = (e i).1.2 →
          u ∈ triVerts D (f i).1 ∧ u ∈ triVerts D (f (i + 1)).1 := fun i u hu => by
        have h := htri_inter_eq i
        have hu_in : u ∈ ({(e i).1.1, (e i).1.2} : Finset V) := by rcases hu with rfl | rfl <;> simp
        rw [← h] at hu_in; exact Finset.mem_inter.mp hu_in
      rcases hspan (f k).1 (e (k - 1)) (e k) hne_e ha1 ha2 v hv_k with h | h | h | h
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_e (k - 1) v (Or.inl h)).1⟩)
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_e (k - 1) v (Or.inr h)).1⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_e k v (Or.inl h)).2⟩)
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hmem_e k v (Or.inr h)).2⟩)
    -- `Ev.image (· + 1)` and `Ev.image (· + 2)` are disjoint subsets of `Sv` → `2 * Ev.card ≤ Sv.card`!
    have hSv_ge : 2 * Ev.card ≤ Sv.card := by
      have hsub1 : Ev.image (· + 1) ⊆ Sv := Finset.image_subset_iff.mpr fun k hk => (Finset.mem_filter.mp hk).2.2
      have hsub2 : Ev.image (· + 2) ⊆ Sv := Finset.image_subset_iff.mpr fun k hk => by
        obtain ⟨hkn, hk1⟩ := (Finset.mem_filter.mp hk).2
        rcases hno_isol (k + 1) hk1 with hprev | hnext
        · exfalso; exact hkn (by simpa [add_sub_cancel_right] using hprev)
        · simpa [add_assoc, show (1 : Fin 7) + 1 = 2 by decide] using hnext
      have hdisj : Disjoint (Ev.image (· + 1)) (Ev.image (· + 2)) :=
        Finset.disjoint_left.mpr fun x h1 h2 => by
          obtain ⟨k₁, hk1, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨k₂, hk2, heq⟩ := Finset.mem_image.mp h2
          have hk1_eq : k₁ = k₂ + 1 := by
            have := congrArg (· - 1) heq
            have h21 : (k₂ + 2) - 1 = k₂ + 1 := by fin_cases k₂ <;> decide
            simpa [add_sub_cancel_right, h21] using this.symm
          exact (Finset.mem_filter.mp hk1).2.1 (hk1_eq ▸ (Finset.mem_filter.mp hk2).2.2)
      have hc1 : (Ev.image (· + 1)).card = Ev.card := Finset.card_image_of_injective _ (add_left_injective 1)
      have hc2 : (Ev.image (· + 2)).card = Ev.card := Finset.card_image_of_injective _ (add_left_injective 2)
      have hu := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at hu; omega
    -- Double count incident arcs at `v` within `A14`: `|Inc_v| = |Sv| + |Ev| ≥ 6`.
    let Incv : Finset (Arc D) := A14.filter fun a => a.1.1 = v ∨ a.1.2 = v
    let Adjv : Finset (Fin 7) := Sv.filter fun k => k + 1 ∈ Sv
    have hsum1_Sv : Sv.card = Adjv.card + (Sv.filter fun k => k + 1 ∉ Sv).card := by
      have hd : Disjoint Adjv (Sv.filter fun k => k + 1 ∉ Sv) :=
        Finset.disjoint_left.mpr fun k h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
      have hu : Adjv ∪ (Sv.filter fun k => k + 1 ∉ Sv) = Sv := by
        ext k; simp only [Adjv, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => by rcases h with ⟨hk, _⟩ | ⟨hk, _⟩ <;> exact hk,
          fun hk => by by_cases h1 : k + 1 ∈ Sv; exact Or.inl ⟨hk, h1⟩; exact Or.inr ⟨hk, h1⟩⟩
      calc Sv.card = (Adjv ∪ (Sv.filter fun k => k + 1 ∉ Sv)).card := congrArg Finset.card hu.symm
        _ = Adjv.card + (Sv.filter fun k => k + 1 ∉ Sv).card := Finset.card_union_of_disjoint hd
    have hExit_eq_Ev : (Sv.filter fun k => k + 1 ∉ Sv).card = Ev.card := by
      have hsum2 : (Finset.univ.filter fun k : Fin 7 => k + 1 ∈ Sv).card =
          Adjv.card + Ev.card := by
        have hEq : (Finset.univ.filter fun k : Fin 7 => k + 1 ∈ Sv) = Adjv ∪ Ev := by
          ext k; simp only [Adjv, Ev, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => by by_cases hk : k ∈ Sv; exact Or.inl ⟨hk, h⟩; exact Or.inr ⟨hk, h⟩,
            fun h => by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h⟩
        rw [hEq, Finset.card_union_of_disjoint]
        exact Finset.disjoint_left.mpr fun k h1 h2 => (Finset.mem_filter.mp h2).2.1 (Finset.mem_filter.mp h1).1
      have hshift : (Finset.univ.filter fun k : Fin 7 => k + 1 ∈ Sv).card = Sv.card := by
        have himg : (Finset.univ.filter fun k : Fin 7 => k + 1 ∈ Sv).image (· + 1) = Sv := by
          ext x; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨k, hk, heq⟩ => heq ▸ hk, fun hx => ⟨x - 1, by simpa using hx, sub_add_cancel x 1⟩⟩
        calc (Finset.univ.filter fun k : Fin 7 => k + 1 ∈ Sv).card
            = ((Finset.univ.filter fun k : Fin 7 => k + 1 ∈ Sv).image (· + 1)).card :=
              (Finset.card_image_of_injective _ (add_left_injective 1)).symm
          _ = Sv.card := congrArg Finset.card himg
      omega
    have hInc_ge : Sv.card + Ev.card ≤ Incv.card := by
      -- For every `k ∈ Sv`, `f k` has 2 arcs in `Incv`.
      have h2Sv : 2 * Sv.card = ∑ k ∈ Sv, (Incv.filter fun a => triHasArc D (f k).1 a).card := by
        have h2each : ∀ k ∈ Sv, (Incv.filter fun a => triHasArc D (f k).1 a).card = 2 := fun k hk => by
          have hv_k := (Finset.mem_filter.mp hk).2
          have hsub_t : triArcs D (f k).1 ⊆ A14 := fun a ha => by
            by_cases h1 : a = e (k - 1)
            · exact h1 ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
            · by_cases h2 : a = e k
              · exact h2 ▸ Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
              · have har : a = r k := by
                  have h3 : ({e (k - 1), e k, r k} : Finset (Arc D)) = triArcs D (f k).1 := by
                    refine Finset.eq_of_subset_of_card_le ?_ ?_
                    · intro x hx
                      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl | rfl
                      · exact mem_triArcs.mpr (by simpa [sub_add_cancel] using he2 (k - 1))
                      · exact mem_triArcs.mpr (he1 k)
                      · exact mem_triArcs.mpr (hr_mem k)
                    · rw [triArcs_card, Finset.card_insert_of_notMem, Finset.card_pair]
                      · exact Ne.symm (hr_ne_cur k)
                      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
                        exact ⟨fun h => (by decide : ∀ x : Fin 7, x - 1 ≠ x) k (he_inj h), Ne.symm (hr_ne_prev k)⟩
                  rw [← h3] at ha
                  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
                  rcases ha with rfl | rfl | rfl
                  · exact (h1 rfl).elim
                  · exact (h2 rfl).elim
                  · rfl
                exact har ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          have heq : Incv.filter (fun a => triHasArc D (f k).1 a) =
              (triArcs D (f k).1).filter fun a => a.1.1 = v ∨ a.1.2 = v := by
            ext a; simp only [Incv, Finset.mem_filter, mem_triArcs]
            exact ⟨fun ⟨⟨_, hinc⟩, ht⟩ => ⟨ht, hinc⟩, fun ⟨ht, hinc⟩ => ⟨⟨hsub_t (mem_triArcs.mpr ht), hinc⟩, ht⟩⟩
          rw [heq]
          -- In any directed triangle containing `v`, exactly 2 of its 3 arcs are incident to `v`.
          rcases hfk : (f k).1 with ⟨⟨p, q, s⟩, hpq, hqs, hsp, hlt1, hlt2⟩
          rw [hfk] at hv_k
          have hne_t := dirTri_verts_ne (f k).1; rw [hfk] at hne_t
          have htri_eq : triArcs D (⟨(p, q, s), hpq, hqs, hsp, hlt1, hlt2⟩ : DirTri D) =
              {⟨(p, q), hpq⟩, ⟨(q, s), hqs⟩, ⟨(s, p), hsp⟩} := by
            ext a; simp [mem_triArcs, triHasArc, Subtype.ext_iff]
          have hd_pq_qs : (⟨(p, q), hpq⟩ : Arc D) ≠ ⟨(q, s), hqs⟩ := fun h => hne_t.1 (congrArg (fun a : Arc D => a.1.1) h)
          have hd_pq_sp : (⟨(p, q), hpq⟩ : Arc D) ≠ ⟨(s, p), hsp⟩ := fun h => hne_t.2.2.symm (congrArg (fun a : Arc D => a.1.1) h)
          have hd_qs_sp : (⟨(q, s), hqs⟩ : Arc D) ≠ ⟨(s, p), hsp⟩ := fun h => hne_t.2.1 (congrArg (fun a : Arc D => a.1.1) h)
          rw [htri_eq]
          simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at hv_k
          rcases hv_k with rfl | rfl | rfl
          · have hf : ({⟨(v, q), hpq⟩, ⟨(q, s), hqs⟩, ⟨(s, v), hsp⟩} : Finset (Arc D)).filter
                (fun a => a.1.1 = v ∨ a.1.2 = v) = {⟨(v, q), hpq⟩, ⟨(s, v), hsp⟩} := by
              ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, hinc⟩
                · exact Or.inl rfl
                · exfalso; rcases hinc with h | h; exact hne_t.1 h.symm; exact hne_t.2.2 h
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, Or.inl rfl⟩
                · exact ⟨Or.inr (Or.inr rfl), Or.inr rfl⟩
            rw [hf, Finset.card_pair hd_pq_sp]
          · have hf : ({⟨(p, v), hpq⟩, ⟨(v, s), hqs⟩, ⟨(s, p), hsp⟩} : Finset (Arc D)).filter
                (fun a => a.1.1 = v ∨ a.1.2 = v) = {⟨(p, v), hpq⟩, ⟨(v, s), hqs⟩} := by
              ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, hinc⟩
                · exact Or.inl rfl
                · exact Or.inr rfl
                · exfalso; rcases hinc with h | h; exact hne_t.2.1 h.symm; exact hne_t.1 h
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, Or.inr rfl⟩
                · exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩
            rw [hf, Finset.card_pair hd_pq_qs]
          · have hf : ({⟨(p, q), hpq⟩, ⟨(q, v), hqs⟩, ⟨(v, p), hsp⟩} : Finset (Arc D)).filter
                (fun a => a.1.1 = v ∨ a.1.2 = v) = {⟨(q, v), hqs⟩, ⟨(v, p), hsp⟩} := by
              ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, hinc⟩
                · exfalso; rcases hinc with h | h; exact hne_t.2.2 h.symm; exact hne_t.2.1 h
                · exact Or.inl rfl
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inl rfl), Or.inr rfl⟩
                · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩
            rw [hf, Finset.card_pair hd_qs_sp]
        rw [Finset.sum_congr rfl h2each]; simp [mul_comm]
      -- Swap sum order: `∑ k ∈ Sv, |{a ∈ Incv | a ∈ f k}| = ∑ a ∈ Incv, |{k ∈ Sv | a ∈ f k}|`.
      have hswap : ∑ k ∈ Sv, (Incv.filter fun a => triHasArc D (f k).1 a).card =
          ∑ a ∈ Incv, (Sv.filter fun k => triHasArc D (f k).1 a).card := by
        simp_rw [Finset.card_filter]
        exact Finset.sum_comm
      -- Each `a ∈ Incv` lies in `≤ 1 + 1_{a ∈ Adjv.image e}` triangles of `Sv`!
      have hmult_le : ∀ a ∈ Incv, (Sv.filter fun k => triHasArc D (f k).1 a).card ≤
          1 + if a ∈ Adjv.image e then 1 else 0 := fun a ha => by
        have ha14 := (Finset.mem_filter.mp ha).1
        rcases Finset.mem_union.mp ha14 with hae | har
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hae
          have hsub2 : Sv.filter (fun k => triHasArc D (f k).1 (e i)) ⊆ {i, i + 1} := fun k hk => by
            have htk := (Finset.mem_filter.mp hk).2
            by_contra hnot
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            have hbad : ∀ a b : Fin 7, b ≠ a → b ≠ a + 1 →
                ∃ q : Fin 7, (q = a ∨ q = a + 1) ∧ b ≠ q ∧ (b.1 + 1) % 7 ≠ q.1 ∧ (q.1 + 1) % 7 ≠ b.1 := by decide
            obtain ⟨q, hq, hbq, h1, h2⟩ := hbad i k hnot.1 hnot.2
            exact hf_no k q hbq h1 h2 ⟨fun h => hbq (hf_inj h),
              Finset.not_disjoint_iff.mpr ⟨e i, mem_triArcs.mpr htk,
                mem_triArcs.mpr (by rcases hq with hq | hq <;> rw [hq]; exact he1 i; exact he2 i)⟩⟩
          by_cases hi_adj : e i ∈ Adjv.image e
          · simp only [hi_adj, ↓reduceIte]; exact (Finset.card_le_card hsub2).trans Finset.card_le_two
          · simp only [hi_adj, ↓reduceIte, add_zero]
            have hnot_both : ¬ (i ∈ Sv ∧ i + 1 ∈ Sv) := fun ⟨h1, h2⟩ =>
              hi_adj (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨h1, h2⟩))
            by_cases hiS : i ∈ Sv
            · have hsub1 : Sv.filter (fun k => triHasArc D (f k).1 (e i)) ⊆ {i} := fun k hk => by
                have h2 := hsub2 hk; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
                rcases h2 with rfl | rfl
                · exact Finset.mem_singleton_self _
                · exact (hnot_both ⟨hiS, (Finset.mem_filter.mp hk).1⟩).elim
              exact (Finset.card_le_card hsub1).trans (by rw [Finset.card_singleton])
            · have hsub1 : Sv.filter (fun k => triHasArc D (f k).1 (e i)) ⊆ {i + 1} := fun k hk => by
                have h2 := hsub2 hk; simp only [Finset.mem_insert, Finset.mem_singleton] at h2
                rcases h2 with rfl | rfl
                · exact (hiS (Finset.mem_filter.mp hk).1).elim
                · exact Finset.mem_singleton_self _
              exact (Finset.card_le_card hsub1).trans (by rw [Finset.card_singleton])
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp har
          have hsub1 : Sv.filter (fun k => triHasArc D (f k).1 (r i)) ⊆ {i} := fun k hk => by
            have htk := (Finset.mem_filter.mp hk).2
            by_contra hne
            have hki : k ≠ i := Finset.mem_singleton.not.mp hne
            by_cases h1 : (i.1 + 1) % 7 = k.1
            · have hk_eq : k = i + 1 := (Fin.ext h1.symm).trans (hmod_eq i)
              subst hk_eq
              exact dirC3_incidence_no_four_cycle D (fun h => Ne.symm hki (hf_inj (Subtype.ext h))) (hr_ne_cur i)
                (hr_mem i) (he1 i) htk (he2 i)
            · by_cases h2 : (k.1 + 1) % 7 = i.1
              · have hk_eq : k = i - 1 := by
                  have hki1 : i = k + 1 := (Fin.ext h2.symm).trans (hmod_eq k)
                  exact (eq_sub_of_add_eq hki1.symm)
                subst hk_eq
                exact dirC3_incidence_no_four_cycle D (fun h => Ne.symm hki (hf_inj (Subtype.ext h))) (hr_ne_prev i)
                  (hr_mem i) (by simpa [sub_add_cancel] using he2 (i - 1)) htk (he1 (i - 1))
              · exact hf_no i k hki.symm h1 h2 ⟨fun h => hki.symm (hf_inj h),
                  Finset.not_disjoint_iff.mpr ⟨r i, mem_triArcs.mpr (hr_mem i), mem_triArcs.mpr htk⟩⟩
          exact (Finset.card_le_card hsub1).trans (by rw [Finset.card_singleton]; omega)
      have hsum_le : ∑ a ∈ Incv, (Sv.filter fun k => triHasArc D (f k).1 a).card ≤ Incv.card + Adjv.card := by
        calc ∑ a ∈ Incv, (Sv.filter fun k => triHasArc D (f k).1 a).card
            ≤ ∑ a ∈ Incv, (1 + if a ∈ Adjv.image e then 1 else 0) := Finset.sum_le_sum hmult_le
          _ = Incv.card + (Incv.filter fun a => a ∈ Adjv.image e).card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
          _ ≤ Incv.card + (Adjv.image e).card :=
              Nat.add_le_add_left (Finset.card_le_card fun a ha => (Finset.mem_filter.mp ha).2) _
          _ ≤ Incv.card + Adjv.card := Nat.add_le_add_left Finset.card_image_le _
      have hpart_Sv : Sv.card = Adjv.card + (Sv.filter fun k => k + 1 ∉ Sv).card := hsum1_Sv
      omega
    -- Map `Incv` injectively into `(usedVerts D F).erase v` via the other endpoint!
    let otherV (a : Arc D) : V := if a.1.1 = v then a.1.2 else a.1.1
    have hother_mem : ∀ a ∈ Incv, otherV a ∈ (usedVerts D F).erase v := fun a ha => by
      obtain ⟨ha14, hinc⟩ := Finset.mem_filter.mp ha
      obtain ⟨T, hTF, haT⟩ := Finset.mem_biUnion.mp (hA14_sub ha14)
      have ha_t := mem_triArcs.mp haT
      have hmem_v : ∀ {x y : V} (h : D.adj x y), triHasArc D T ⟨(x, y), h⟩ →
          x ∈ triVerts D T ∧ y ∈ triVerts D T := by
        intro x y h hta; rcases T with ⟨⟨p, q, s⟩, _⟩; dsimp only [triHasArc] at hta
        rcases hta with h1 | h1 | h1 <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1 <;> simp [triVerts]
      have hboth := hmem_v a.2 ha_t
      dsimp only [otherV]
      by_cases h1 : a.1.1 = v
      · simp only [h1, ↓reduceIte]
        exact Finset.mem_erase.mpr ⟨fun h2 => D.loopless a.1.1 (by have h12 : a.1.1 = a.1.2 := h1.trans h2.symm; exact (congrArg (D.adj a.1.1) h12).mpr a.2),
          mem_usedVerts.mpr ⟨T, hTF, hboth.2⟩⟩
      · simp only [h1, ↓reduceIte]
        have h2 : a.1.2 = v := hinc.resolve_left h1
        exact Finset.mem_erase.mpr ⟨h1, mem_usedVerts.mpr ⟨T, hTF, hboth.1⟩⟩
    have hother_inj : Set.InjOn otherV Incv := fun a ha b hb heq => by
      have ha_inc := (Finset.mem_filter.mp ha).2
      have hb_inc := (Finset.mem_filter.mp hb).2
      dsimp only [otherV] at heq
      by_cases ha1 : a.1.1 = v <;> by_cases hb1 : b.1.1 = v
      · simp only [ha1, hb1, ↓reduceIte] at heq
        exact Subtype.ext (Prod.ext (ha1.trans hb1.symm) heq)
      · simp only [ha1, hb1, ↓reduceIte] at heq
        have hb2 := hb_inc.resolve_left hb1
        exact (hor v a.1.2 (ha1 ▸ a.2) (by rw [heq, ← hb2]; exact b.2)).elim
      · simp only [ha1, hb1, ↓reduceIte] at heq
        have ha2 := ha_inc.resolve_left ha1
        exact (hor v b.1.2 (hb1 ▸ b.2) (by rw [← heq, ← ha2]; exact a.2)).elim
      · simp only [ha1, hb1, ↓reduceIte] at heq
        have ha2 := ha_inc.resolve_left ha1
        have hb2 := hb_inc.resolve_left hb1
        exact Subtype.ext (Prod.ext heq (ha2.trans hb2.symm))
    have hle_verts : Incv.card ≤ ((usedVerts D F).erase v).card := by
      rw [← Finset.card_image_of_injOn hother_inj]
      exact Finset.card_le_card (Finset.image_subset_iff.mpr hother_mem)
    have hv_used : v ∈ usedVerts D F :=
      mem_usedVerts.mpr ⟨(f (i₀ + 1)).1, (f (i₀ + 1)).2, (Finset.mem_sdiff.mp (hstartV_mem i₀)).1⟩
    rw [Finset.card_erase_of_mem hv_used] at hle_verts
    have hv_pos : 1 ≤ (usedVerts D F).card := Finset.card_pos.mpr ⟨v, hv_used⟩
    omega

private lemma oriented_le_six_verts_tris_le_eight {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hor : D.IsOriented) {F : Finset (DirTri D)}
    (h6 : (usedVerts D F).card ≤ 6) : F.card ≤ 8 := by
  let W := usedVerts D F
  let m := W.card
  let eFin := Fintype.equivFin V
  let tAdj (u v : V) : Prop := D.adj u v ∨ (u ≠ v ∧ ¬ D.adj v u ∧ (eFin u).1 < (eFin v).1)
  have ht_irrefl : ∀ u : V, ¬ tAdj u u := fun u h => by
    rcases h with h | ⟨hne, _⟩; exact D.loopless u h; exact hne rfl
  have ht_asym : ∀ u v : V, tAdj u v → ¬ tAdj v u := fun u v h1 h2 => by
    rcases h1 with h1 | ⟨_, hnv, hlt1⟩ <;> rcases h2 with h2 | ⟨_, hnu, hlt2⟩
    · exact hor u v h1 h2
    · exact hnu h1
    · exact hnv h2
    · omega
  have ht_tot : ∀ u v : V, u ≠ v → tAdj u v ∨ tAdj v u := fun u v huv => by
    by_cases h1 : D.adj u v
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : D.adj v u
      · exact Or.inr (Or.inl h2)
      · have hne : (eFin u).1 ≠ (eFin v).1 := fun h => huv (eFin.injective (Fin.ext h))
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl (Or.inr ⟨huv, h2, hlt⟩)
        · exact Or.inr (Or.inr ⟨huv.symm, h1, hgt⟩)
  let Cyc : Finset (Finset V) := F.image (triVerts D)
  have hCyc_card : Cyc.card = F.card := Finset.card_image_of_injective _ (fun _ _ h => dirTri_eq_of_triVerts_eq hor h)
  have hCyc_sub : Cyc ⊆ W.powersetCard 3 := fun s hs => by
    obtain ⟨T, hTF, rfl⟩ := Finset.mem_image.mp hs
    exact Finset.mem_powersetCard.mpr ⟨fun v hv => mem_usedVerts.mpr ⟨T, hTF, hv⟩, triVerts_card T⟩
  let outW (v : V) : Finset V := W.filter (tAdj v)
  let piece (v : V) : Finset (Finset V) := ((outW v).powersetCard 2).image (insert v)
  let Trans : Finset (Finset V) := W.biUnion piece
  have hTrans_sub : Trans ⊆ W.powersetCard 3 := fun s hs => by
    obtain ⟨v, hvW, hsp⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hsp
    obtain ⟨hp_sub, hp2⟩ := Finset.mem_powersetCard.mp hp
    have hv_notp : v ∉ p := fun h => ht_irrefl v (Finset.mem_filter.mp (hp_sub h)).2
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hvW (hp_sub.trans (Finset.filter_subset _ _)), by rw [Finset.card_insert_of_notMem hv_notp, hp2]⟩
  have hpiece_card : ∀ v ∈ W, (piece v).card = (outW v).card.choose 2 := fun v _ => by
    have hinj : Set.InjOn (insert v) (((outW v).powersetCard 2 : Finset (Finset V)) : Set (Finset V)) := fun p hp q hq heq => by
      have hvp : v ∉ p := fun h => ht_irrefl v (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hp)).1 h)).2
      have hvq : v ∉ q := fun h => ht_irrefl v (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hq)).1 h)).2
      have := congrArg (fun s => Finset.erase s v) heq
      rwa [Finset.erase_insert hvp, Finset.erase_insert hvq] at this
    rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard]
  have hpiece_disj : Set.PairwiseDisjoint (W : Set V) piece := fun u _ v _ huv =>
    Finset.disjoint_left.mpr fun s h1 h2 => by
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨q, hq, heq⟩ := Finset.mem_image.mp h2
      have hv_in : v ∈ insert u p := heq ▸ Finset.mem_insert_self v q
      have hv_p : v ∈ p := (Finset.mem_insert.mp hv_in).resolve_left huv.symm
      have hu_in : u ∈ insert v q := heq.symm ▸ Finset.mem_insert_self u p
      have hu_q : u ∈ q := (Finset.mem_insert.mp hu_in).resolve_left huv
      exact ht_asym u v (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hp).1 hv_p)).2
        (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hq).1 hu_q)).2
  have hCyc_Trans_disj : Disjoint Cyc Trans := Finset.disjoint_left.mpr fun s h1 h2 => by
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨v, _, hsp⟩ := Finset.mem_biUnion.mp h2
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hsp
    have hv_in : v ∈ triVerts D T := heq ▸ Finset.mem_insert_self v p
    rcases T with ⟨⟨a, b, c⟩, hab, hbc, hca, hlt1, hlt2⟩
    simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at hv_in
    have hpred : ∃ w ∈ triVerts D (⟨(a, b, c), hab, hbc, hca, hlt1, hlt2⟩ : DirTri D), D.adj w v := by
      rcases hv_in with rfl | rfl | rfl
      · exact ⟨c, by simp [triVerts], hca⟩
      · exact ⟨a, by simp [triVerts], hab⟩
      · exact ⟨b, by simp [triVerts], hbc⟩
    obtain ⟨w, hwT, hwv⟩ := hpred
    have hw_ne : w ≠ v := fun h => D.loopless v (h ▸ hwv)
    have hwp : w ∈ p := (Finset.mem_insert.mp (heq.symm ▸ hwT)).resolve_left hw_ne
    exact ht_asym v w (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hp).1 hwp)).2 (Or.inl hwv)
  have hsum_le_choose3 : F.card + ∑ v ∈ W, (outW v).card.choose 2 ≤ m.choose 3 := by
    have h1 := Finset.card_le_card (Finset.union_subset hCyc_sub hTrans_sub)
    rw [Finset.card_union_of_disjoint hCyc_Trans_disj, hCyc_card, Finset.card_biUnion hpiece_disj,
      Finset.sum_congr rfl hpiece_card, Finset.card_powersetCard] at h1
    exact h1
  -- Tournament outdegree sum: `∑ v ∈ W, (outW v).card = m.choose 2`.
  have hsum_out : ∑ v ∈ W, (outW v).card = m.choose 2 := by
    have h2 : 2 * ∑ v ∈ W, (outW v).card = m * (m - 1) := by
      have htot : ∑ v ∈ W, ((outW v).card + (W.filter fun u => tAdj u v).card) = m * (m - 1) := by
        have heach : ∀ v ∈ W, (outW v).card + (W.filter fun u => tAdj u v).card = m - 1 := fun v hv => by
          have hd : Disjoint (outW v) (W.filter fun u => tAdj u v) :=
            Finset.disjoint_left.mpr fun u h1 h2 => ht_asym v u (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
          have hu : outW v ∪ (W.filter fun u => tAdj u v) = W.erase v := by
            ext u; simp only [outW, Finset.mem_union, Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro (⟨huW, h⟩ | ⟨huW, h⟩)
              · exact ⟨fun heq => ht_irrefl v (heq ▸ h), huW⟩
              · exact ⟨fun heq => ht_irrefl v (heq ▸ h), huW⟩
            · rintro ⟨hne, huW⟩
              rcases ht_tot v u hne.symm with h | h
              · exact Or.inl ⟨huW, h⟩
              · exact Or.inr ⟨huW, h⟩
          rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_erase_of_mem hv]
        rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul]
      have hsym : ∑ v ∈ W, (W.filter fun u => tAdj u v).card = ∑ v ∈ W, (outW v).card := by
        simp_rw [outW, Finset.card_filter]; exact Finset.sum_comm
      rw [Finset.sum_add_distrib, hsym] at htot; omega
    have hch : 2 * m.choose 2 = m * (m - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    omega
  -- Key convexity bound: `∀ x : ℕ, 4 * x ≤ 2 * x.choose 2 + 6`.
  have hconv : ∀ x : ℕ, 4 * x ≤ 2 * x.choose 2 + 6 := fun x => by
    have hch : 2 * x.choose 2 = x * (x - 1) := by
      rw [Nat.choose_two_right]; exact Nat.mul_div_cancel' (Nat.even_mul_pred_self x).two_dvd
    rw [hch]
    cases x with
    | zero => omega
    | succ x =>
      have hz : (4 : ℤ) * ((x : ℤ) + 1) ≤ ((x : ℤ) + 1) * (x : ℤ) + 6 := by
        nlinarith [sq_nonneg ((x : ℤ) - 2)]
      have hnat : 4 * (x + 1) ≤ (x + 1) * x + 6 := by exact_mod_cast hz
      simpa using hnat
  have hsum_conv : 4 * m.choose 2 ≤ 2 * (∑ v ∈ W, (outW v).card.choose 2) + 6 * m := by
    calc 4 * m.choose 2 = ∑ v ∈ W, 4 * (outW v).card := by rw [← Finset.mul_sum, hsum_out]
      _ ≤ ∑ v ∈ W, (2 * (outW v).card.choose 2 + 6) := Finset.sum_le_sum fun v _ => hconv _
      _ = 2 * (∑ v ∈ W, (outW v).card.choose 2) + 6 * m := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, smul_eq_mul]; ring
  have hm_le6 : m ≤ 6 := h6
  have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 := by omega
  rcases hm_cases with h | h | h | h | h | h | h <;>
    rw [h] at hsum_le_choose3 hsum_conv <;>
    simp only [Nat.choose] at hsum_le_choose3 hsum_conv <;>
    omega

/-- **Sharp `I(5, 2)`-Free Gap Minima (Astra #127 §5):**
Every selected family `F` in an `I(5, 2)`-free oriented digraph with a strict Tuza gap
`nuSel D F < tauSel D F` has at least **7 supported vertices**, at least **14 used arcs**,
and at least **7 rows** (all three bounds simultaneously sharp on `c7Digraph`!). -/
theorem i52Free_gap_minima {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hor : D.IsOriented) (hI52 : I52Free D)
    {F : Finset (DirTri D)} (hgap : nuSel D F < tauSel D F) :
    7 ≤ (usedVerts D F).card ∧ 14 ≤ (usedArcs D F).card ∧ 7 ≤ F.card := by
  -- Helper: any gap family with `|F| ≤ 8` MUST contain an induced `C₇` in its conflict graph (so `≥ 7` verts, `≥ 14` arcs).
  have hle8_forces_c7 : ∀ F0 : Finset (DirTri D), nuSel D F0 < tauSel D F0 → F0.card ≤ 8 →
      7 ≤ (usedVerts D F0).card ∧ 14 ≤ (usedArcs D F0).card := by
    intro F0 hgap0 hF08
    by_contra hnot
    have hnoC7 : NoInducedCycle (selConfGraph D F0) 7 := fun ⟨f, hfi, hfa, hfn⟩ =>
      hnot (induced_c7_uses_ge_14_arcs_and_7_verts hor f hfi hfa hfn)
    have hcardU : Fintype.card {T : DirTri D // T ∈ F0} = F0.card := Fintype.card_coe F0
    obtain ⟨I, 𝒞, hI, h𝒞, hle⟩ :=
      diamondFree_c5c7Free_le8_cliqueCover_le_indep F0.card hF08 (selConfGraph D F0) hcardU
        (selConfGraph_diamondFree D F0) (selConfGraph_no_induced_c5 hor hI52 F0) hnoC7
    exact absurd (tauSel_le_nuSel_of_confGraph_cover I 𝒞 hI h𝒞 hle) (by omega)
  -- 1. Row minimum `≥ 7`:
  have hrows7 : 7 ≤ F.card := by
    by_contra hlt
    have hnoC7 : NoInducedCycle (selConfGraph D F) 7 := fun ⟨f, hfi, _, _⟩ => by
      have := Fintype.card_le_of_injective f hfi
      rw [Fintype.card_fin, Fintype.card_coe] at this; omega
    obtain ⟨I, 𝒞, hI, h𝒞, hle⟩ :=
      diamondFree_c5c7Free_le8_cliqueCover_le_indep F.card (by omega) (selConfGraph D F)
        (Fintype.card_coe F) (selConfGraph_diamondFree D F)
        (selConfGraph_no_induced_c5 hor hI52 F) hnoC7
    exact absurd (tauSel_le_nuSel_of_confGraph_cover I 𝒞 hI h𝒞 hle) (by omega)
  -- 2. Vertex minimum `≥ 7`:
  have hverts7 : 7 ≤ (usedVerts D F).card := by
    by_contra hlt
    have hF8 : F.card ≤ 8 := oriented_le_six_verts_tris_le_eight hor (by omega)
    exact absurd (hle8_forces_c7 F hgap hF8).1 hlt
  -- 3. Arc minimum `≥ 14`: take a row-minimal gap subfamily `F' ⊆ F`.
  have harcs14 : 14 ≤ (usedArcs D F).card := by
    by_contra hlt14
    let gapSubs : Finset (Finset (DirTri D)) := F.powerset.filter fun G => nuSel D G < tauSel D G
    have hgapSubs_ne : gapSubs.Nonempty := ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hgap⟩⟩
    obtain ⟨F', hF'mem, hF'min⟩ := Finset.exists_min_image gapSubs Finset.card hgapSubs_ne
    obtain ⟨hF'sub_p, hF'gap⟩ := Finset.mem_filter.mp hF'mem
    have hF'sub : F' ⊆ F := Finset.mem_powerset.mp hF'sub_p
    have hA'_le13 : (usedArcs D F').card ≤ 13 := by
      have hsubA : usedArcs D F' ⊆ usedArcs D F := Finset.biUnion_subset_biUnion_of_subset_left _ hF'sub
      have := Finset.card_le_card hsubA; omega
    -- `F'` also has `≥ 7` supported vertices!
    have hW'_ge7 : 7 ≤ (usedVerts D F').card := by
      by_contra hlt
      exact absurd (hle8_forces_c7 F' hF'gap (oriented_le_six_verts_tris_le_eight hor (by omega))).1 hlt
    let W' := usedVerts D F'
    let A' := usedArcs D F'
    have hA'_card_le13 : A'.card ≤ 13 := hA'_le13
    have hW'_card_ge7 : 7 ≤ W'.card := hW'_ge7
    let degV (v : V) : ℕ := (A'.filter fun e => e.1.1 = v ∨ e.1.2 = v).card
    -- Every `v ∈ W'` has `3 ≤ degV v` (degree-2 support vertex implies book reduction contradicts minimality of `F'`).
    have hdeg_ge3 : ∀ v ∈ W', 3 ≤ degV v := by
      intro v hvW
      obtain ⟨T0, hT0F, hvT0⟩ := mem_usedVerts.mp hvW
      let inc0 : Finset (Arc D) := (triArcs D T0).filter fun e => e.1.1 = v ∨ e.1.2 = v
      have hinc0_sub : inc0 ⊆ A'.filter fun e => e.1.1 = v ∨ e.1.2 = v := fun e he => by
        obtain ⟨heT, hinc⟩ := Finset.mem_filter.mp he
        exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨T0, hT0F, heT⟩, hinc⟩
      have hinc0_card : inc0.card = 2 := by
        rcases hT0eq : T0 with ⟨⟨p, q, s⟩, hpq, hqs, hsp, _, _⟩
        rw [hT0eq] at hvT0
        have hne_t := dirTri_verts_ne T0; rw [hT0eq] at hne_t
        have htri_eq : triArcs D T0 = {⟨(p, q), hpq⟩, ⟨(q, s), hqs⟩, ⟨(s, p), hsp⟩} := by
          rw [hT0eq]; ext a; simp [mem_triArcs, triHasArc, Subtype.ext_iff]
        have hd1 : (⟨(p, q), hpq⟩ : Arc D) ≠ ⟨(q, s), hqs⟩ := fun h => hne_t.1 (congrArg (fun a : Arc D => a.1.1) h)
        have hd2 : (⟨(p, q), hpq⟩ : Arc D) ≠ ⟨(s, p), hsp⟩ := fun h => hne_t.2.2.symm (congrArg (fun a : Arc D => a.1.1) h)
        have hd3 : (⟨(q, s), hqs⟩ : Arc D) ≠ ⟨(s, p), hsp⟩ := fun h => hne_t.2.1 (congrArg (fun a : Arc D => a.1.1) h)
        dsimp only [inc0]; rw [htri_eq]
        simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at hvT0
        rcases hvT0 with rfl | rfl | rfl
        · have hf : ({⟨(v, q), hpq⟩, ⟨(q, s), hqs⟩, ⟨(s, v), hsp⟩} : Finset (Arc D)).filter
              (fun a => a.1.1 = v ∨ a.1.2 = v) = {⟨(v, q), hpq⟩, ⟨(s, v), hsp⟩} := by
            ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hi⟩ => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; rcases hi with h' | h'; exact (hne_t.1 h'.symm).elim; exact (hne_t.2.2 h').elim; exact Or.inr rfl,
                   fun h => by rcases h with rfl | rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩; exact ⟨Or.inr (Or.inr rfl), Or.inr rfl⟩⟩
          rw [hf, Finset.card_pair hd2]
        · have hf : ({⟨(p, v), hpq⟩, ⟨(v, s), hqs⟩, ⟨(s, p), hsp⟩} : Finset (Arc D)).filter
              (fun a => a.1.1 = v ∨ a.1.2 = v) = {⟨(p, v), hpq⟩, ⟨(v, s), hqs⟩} := by
            ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hi⟩ => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; rcases hi with h' | h'; exact (hne_t.2.1 h'.symm).elim; exact (hne_t.1 h').elim,
                   fun h => by rcases h with rfl | rfl; exact ⟨Or.inl rfl, Or.inr rfl⟩; exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩⟩
          rw [hf, Finset.card_pair hd1]
        · have hf : ({⟨(p, q), hpq⟩, ⟨(q, v), hqs⟩, ⟨(v, p), hsp⟩} : Finset (Arc D)).filter
              (fun a => a.1.1 = v ∨ a.1.2 = v) = {⟨(q, v), hqs⟩, ⟨(v, p), hsp⟩} := by
            ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h, hi⟩ => by rcases h with rfl | rfl | rfl; rcases hi with h' | h'; exact (hne_t.2.2 h'.symm).elim; exact (hne_t.2.1 h').elim; exact Or.inl rfl; exact Or.inr rfl,
                   fun h => by rcases h with rfl | rfl; exact ⟨Or.inr (Or.inl rfl), Or.inr rfl⟩; exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩⟩
          rw [hf, Finset.card_pair hd3]
      have hge2 : 2 ≤ degV v := hinc0_card ▸ Finset.card_le_card hinc0_sub
      by_contra hlt3
      have hdeg2 : degV v = 2 := by omega
      have hinc_eq : A'.filter (fun e => e.1.1 = v ∨ e.1.2 = v) = inc0 :=
        (Finset.eq_of_subset_of_card_le hinc0_sub (by rw [hinc0_card]; exact le_of_eq hdeg2)).symm
      -- Every `T ∈ F'` sharing an arc in `inc0` equals `T0`!
      have hunique_inc : ∀ T ∈ F', ∀ e ∈ inc0, triHasArc D T e → T = T0 := fun T hTF e he hTe => by
        have hvT : v ∈ triVerts D T := by
          have hinc := (Finset.mem_filter.mp he).2
          rcases T with ⟨⟨p, q, s⟩, _⟩; dsimp only [triHasArc] at hTe
          rcases hTe with h | h | h <;> rw [h] at hinc <;> rcases hinc with rfl | rfl <;> simp [triVerts]
        let incT : Finset (Arc D) := (triArcs D T).filter fun a => a.1.1 = v ∨ a.1.2 = v
        have hincT_sub : incT ⊆ inc0 := by
          rw [← hinc_eq]
          exact fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨T, hTF, (Finset.mem_filter.mp ha).1⟩, (Finset.mem_filter.mp ha).2⟩
        have hincT_card : incT.card = 2 := by
          rcases hTeq : T with ⟨⟨p, q, s⟩, hpq, hqs, hsp, _, _⟩
          rw [hTeq] at hvT
          have hne_t := dirTri_verts_ne T; rw [hTeq] at hne_t
          have htri_eq : triArcs D T = {⟨(p, q), hpq⟩, ⟨(q, s), hqs⟩, ⟨(s, p), hsp⟩} := by
            rw [hTeq]; ext a; simp [mem_triArcs, triHasArc, Subtype.ext_iff]
          have hd1 : (⟨(p, q), hpq⟩ : Arc D) ≠ ⟨(q, s), hqs⟩ := fun h => hne_t.1 (congrArg (fun a : Arc D => a.1.1) h)
          have hd2 : (⟨(p, q), hpq⟩ : Arc D) ≠ ⟨(s, p), hsp⟩ := fun h => hne_t.2.2.symm (congrArg (fun a : Arc D => a.1.1) h)
          have hd3 : (⟨(q, s), hqs⟩ : Arc D) ≠ ⟨(s, p), hsp⟩ := fun h => hne_t.2.1 (congrArg (fun a : Arc D => a.1.1) h)
          dsimp only [incT]; rw [htri_eq]
          simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at hvT
          rcases hvT with rfl | rfl | rfl
          · have hf : ({⟨(v, q), hpq⟩, ⟨(q, s), hqs⟩, ⟨(s, v), hsp⟩} : Finset (Arc D)).filter
                (fun a => a.1.1 = v ∨ a.1.2 = v) = {⟨(v, q), hpq⟩, ⟨(s, v), hsp⟩} := by
              ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨h, hi⟩ => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; rcases hi with h' | h'; exact (hne_t.1 h'.symm).elim; exact (hne_t.2.2 h').elim; exact Or.inr rfl,
                     fun h => by rcases h with rfl | rfl; exact ⟨Or.inl rfl, Or.inl rfl⟩; exact ⟨Or.inr (Or.inr rfl), Or.inr rfl⟩⟩
            rw [hf, Finset.card_pair hd2]
          · have hf : ({⟨(p, v), hpq⟩, ⟨(v, s), hqs⟩, ⟨(s, p), hsp⟩} : Finset (Arc D)).filter
                (fun a => a.1.1 = v ∨ a.1.2 = v) = {⟨(p, v), hpq⟩, ⟨(v, s), hqs⟩} := by
              ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨h, hi⟩ => by rcases h with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; rcases hi with h' | h'; exact (hne_t.2.1 h'.symm).elim; exact (hne_t.1 h').elim,
                     fun h => by rcases h with rfl | rfl; exact ⟨Or.inl rfl, Or.inr rfl⟩; exact ⟨Or.inr (Or.inl rfl), Or.inl rfl⟩⟩
            rw [hf, Finset.card_pair hd1]
          · have hf : ({⟨(p, q), hpq⟩, ⟨(q, v), hqs⟩, ⟨(v, p), hsp⟩} : Finset (Arc D)).filter
                (fun a => a.1.1 = v ∨ a.1.2 = v) = {⟨(q, v), hqs⟩, ⟨(v, p), hsp⟩} := by
              ext a; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
              exact ⟨fun ⟨h, hi⟩ => by rcases h with rfl | rfl | rfl; rcases hi with h' | h'; exact (hne_t.2.2 h'.symm).elim; exact (hne_t.2.1 h').elim; exact Or.inl rfl; exact Or.inr rfl,
                     fun h => by rcases h with rfl | rfl; exact ⟨Or.inr (Or.inl rfl), Or.inr rfl⟩; exact ⟨Or.inr (Or.inr rfl), Or.inl rfl⟩⟩
            rw [hf, Finset.card_pair hd3]
        obtain ⟨a1, a2, ha12, heq_pair⟩ := Finset.card_eq_two.mp hincT_card
        have ha1T : triHasArc D T a1 := mem_triArcs.mp (Finset.mem_filter.mp (heq_pair ▸ Finset.mem_insert_self a1 {a2})).1
        have ha2T : triHasArc D T a2 := mem_triArcs.mp (Finset.mem_filter.mp (heq_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a2))).1
        have ha1T0 : triHasArc D T0 a1 := mem_triArcs.mp (Finset.mem_filter.mp (hincT_sub (heq_pair ▸ Finset.mem_insert_self a1 {a2}))).1
        have ha2T0 : triHasArc D T0 a2 := mem_triArcs.mp (Finset.mem_filter.mp (hincT_sub (heq_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a2)))).1
        exact dirTri_unique_of_two_arcs_general ha12 ha1T ha2T ha1T0 ha2T0
      -- Let `e_opp` be the third arc of `T0` (not in `inc0`) and delete its book `B` from `F'`.
      have hcard_opp : (triArcs D T0 \ inc0).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), triArcs_card, hinc0_card]
      obtain ⟨e_opp, he_opp_eq⟩ := Finset.card_eq_one.mp hcard_opp
      have he_opp_mem : e_opp ∈ triArcs D T0 \ inc0 := he_opp_eq ▸ Finset.mem_singleton_self _
      let B := F'.filter fun T => triHasArc D T e_opp
      let F'' := F' \ B
      have hT0_inB : T0 ∈ B := Finset.mem_filter.mpr ⟨hT0F, mem_triArcs.mp (Finset.mem_sdiff.mp he_opp_mem).1⟩
      have hF''_lt : F''.card < F'.card := by
        have hsub : B ⊆ F' := Finset.filter_subset _ _
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
        have : 0 < B.card := Finset.card_pos.mpr ⟨T0, hT0_inB⟩
        have : B.card ≤ F'.card := Finset.card_le_card hsub
        omega
      have hF''_no_gap : tauSel D F'' ≤ nuSel D F'' := by
        by_contra hgt
        have hmem : F'' ∈ gapSubs := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.sdiff_subset.trans hF'sub), by omega⟩
        exact absurd (hF'min F'' hmem) (by omega)
      -- `tauSel D F' ≤ tauSel D F'' + 1`
      obtain ⟨C'', hC''_cov, hC''_card⟩ := exists_min_triCover D F''
      have htau_drop : tauSel D F' ≤ tauSel D F'' + 1 := by
        have hcov' : IsTriCover D F' (insert e_opp C'') := fun T hTF' => by
          by_cases hTB : T ∈ B
          · exact ⟨e_opp, Finset.mem_insert_self _ _, (Finset.mem_filter.mp hTB).2⟩
          · obtain ⟨e, heC, hTe⟩ := hC''_cov T (Finset.mem_sdiff.mpr ⟨hTF', hTB⟩)
            exact ⟨e, Finset.mem_insert_of_mem heC, hTe⟩
        exact (tauSel_le_card hcov').trans ((Finset.card_insert_le _ _).trans (by omega))
      -- `nuSel D F'' + 1 ≤ nuSel D F'`
      obtain ⟨M'', hM''_pack, hM''_card⟩ := exists_max_triPacking D F''
      have hT0_disj : ∀ T ∈ M'', Disjoint (triArcs D T) (triArcs D T0) := fun T hTM =>
        Finset.disjoint_left.mpr fun a haT haT0 => by
          have hTF'' := hM''_pack.1 hTM
          obtain ⟨hTF', hTnB⟩ := Finset.mem_sdiff.mp hTF''
          by_cases ha_inc : a ∈ inc0
          · have hTeq : T = T0 := hunique_inc T hTF' a ha_inc (mem_triArcs.mp haT)
            exact hTnB (hTeq ▸ hT0_inB)
          · have ha_opp : a = e_opp := Finset.mem_singleton.mp (he_opp_eq ▸ Finset.mem_sdiff.mpr ⟨haT0, ha_inc⟩)
            exact hTnB (Finset.mem_filter.mpr ⟨hTF', ha_opp ▸ mem_triArcs.mp haT⟩)
      have hT0_notM'' : T0 ∉ M'' := fun h => (Finset.mem_sdiff.mp (hM''_pack.1 h)).2 hT0_inB
      have hpack' : IsTriPacking D F' (insert T0 M'') :=
        ⟨Finset.insert_subset hT0F (hM''_pack.1.trans Finset.sdiff_subset), fun t₁ h1 t₂ h2 hne => by
          rcases Finset.mem_insert.mp h1 with rfl | h1' <;> rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact (hne rfl).elim
          · exact (hT0_disj t₂ h2').symm
          · exact hT0_disj t₁ h1'
          · exact hM''_pack.2 t₁ h1' t₂ h2' hne⟩
      have hnu_drop : nuSel D F'' + 1 ≤ nuSel D F' := by
        have h := card_le_nuSel hpack'
        rw [Finset.card_insert_of_notMem hT0_notM'', hM''_card] at h; exact h
      omega
    -- Handshaking: `∑ v ∈ W', degV v = 2 * A'.card ≤ 26`.
    have hshake : ∑ v ∈ W', degV v = 2 * A'.card := by
      have hswap : ∑ v ∈ W', degV v = ∑ e ∈ A', (W'.filter fun v => e.1.1 = v ∨ e.1.2 = v).card := by
        simp_rw [degV, Finset.card_filter]; exact Finset.sum_comm
      rw [hswap]
      have heach : ∀ e ∈ A', (W'.filter fun v => e.1.1 = v ∨ e.1.2 = v).card = 2 := fun e he => by
        obtain ⟨T, hTF', heT⟩ := Finset.mem_biUnion.mp he
        have hmem_v : e.1.1 ∈ triVerts D T ∧ e.1.2 ∈ triVerts D T := by
          have ha := mem_triArcs.mp heT; rcases T with ⟨⟨p, q, s⟩, _⟩; dsimp only [triHasArc] at ha
          rcases ha with h | h | h <;> rw [h] <;> simp [triVerts]
        have hEq : W'.filter (fun v => e.1.1 = v ∨ e.1.2 = v) = {e.1.1, e.1.2} := by
          ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun ⟨_, h⟩ => h.imp Eq.symm Eq.symm, fun h => ?_⟩
          rcases h with rfl | rfl
          · exact ⟨mem_usedVerts.mpr ⟨T, hTF', hmem_v.1⟩, Or.inl rfl⟩
          · exact ⟨mem_usedVerts.mpr ⟨T, hTF', hmem_v.2⟩, Or.inr rfl⟩
        rw [hEq, Finset.card_pair (fun h => D.loopless _ (h ▸ e.2))]
      rw [Finset.sum_congr rfl heach]; simp [mul_comm]
    have hW'_le8 : W'.card ≤ 8 := by
      have hge : 3 * W'.card ≤ ∑ v ∈ W', degV v := by
        calc 3 * W'.card = ∑ _v ∈ W', 3 := by simp [mul_comm]
          _ ≤ ∑ v ∈ W', degV v := Finset.sum_le_sum hdeg_ge3
      omega
    -- Oriented simple upper bound: `degV v ≤ W'.card - 1`.
    have hdeg_le_pred : ∀ v ∈ W', degV v ≤ W'.card - 1 := fun v hv => by
      let Incv := A'.filter fun e => e.1.1 = v ∨ e.1.2 = v
      let otherV (e : Arc D) : V := if e.1.1 = v then e.1.2 else e.1.1
      have himg_sub : Incv.image otherV ⊆ W'.erase v := Finset.image_subset_iff.mpr fun e he => by
        obtain ⟨heA, hinc⟩ := Finset.mem_filter.mp he
        obtain ⟨T, hTF', heT⟩ := Finset.mem_biUnion.mp heA
        have hmem_v : e.1.1 ∈ triVerts D T ∧ e.1.2 ∈ triVerts D T := by
          have ha := mem_triArcs.mp heT; rcases T with ⟨⟨p, q, s⟩, _⟩; dsimp only [triHasArc] at ha
          rcases ha with h | h | h <;> rw [h] <;> simp [triVerts]
        dsimp only [otherV]
        by_cases h1 : e.1.1 = v
        · simp only [h1, ↓reduceIte]
          exact Finset.mem_erase.mpr ⟨fun h2 => D.loopless e.1.1 (by have h12 : e.1.1 = e.1.2 := h1.trans h2.symm; exact (congrArg (D.adj e.1.1) h12).mpr e.2),
            mem_usedVerts.mpr ⟨T, hTF', hmem_v.2⟩⟩
        · simp only [h1, ↓reduceIte]; exact Finset.mem_erase.mpr ⟨h1, mem_usedVerts.mpr ⟨T, hTF', hmem_v.1⟩⟩
      have hinj : Set.InjOn otherV Incv := fun a ha b hb heq => by
        have ha_i := (Finset.mem_filter.mp ha).2; have hb_i := (Finset.mem_filter.mp hb).2
        dsimp only [otherV] at heq
        by_cases ha1 : a.1.1 = v <;> by_cases hb1 : b.1.1 = v
        · simp only [ha1, hb1, ↓reduceIte] at heq; exact Subtype.ext (Prod.ext (ha1.trans hb1.symm) heq)
        · simp only [ha1, hb1, ↓reduceIte] at heq; have hb2 := hb_i.resolve_left hb1
          exact (hor v a.1.2 (ha1 ▸ a.2) (by rw [heq, ← hb2]; exact b.2)).elim
        · simp only [ha1, hb1, ↓reduceIte] at heq; have ha2 := ha_i.resolve_left ha1
          exact (hor v b.1.2 (hb1 ▸ b.2) (by rw [← heq, ← ha2]; exact a.2)).elim
        · simp only [ha1, hb1, ↓reduceIte] at heq; have ha2 := ha_i.resolve_left ha1; have hb2 := hb_i.resolve_left hb1
          exact Subtype.ext (Prod.ext heq (ha2.trans hb2.symm))
      rw [show degV v = Incv.card from rfl, ← Finset.card_image_of_injOn hinj]
      exact (Finset.card_le_card himg_sub).trans (by rw [Finset.card_erase_of_mem hv])
    -- Directed 2-path bound: `3 * F'.card ≤ ∑ v ∈ W', (degV v) ^ 2 / 4`.
    have h3F_le : 3 * F'.card ≤ ∑ v ∈ W', degV v * degV v / 4 := by
      have h3F : 3 * F'.card = ∑ v ∈ W', (F'.filter fun T => v ∈ triVerts D T).card := by
        have hswap : ∑ v ∈ W', (F'.filter fun T => v ∈ triVerts D T).card =
            ∑ T ∈ F', (W'.filter fun v => v ∈ triVerts D T).card := by
          simp_rw [Finset.card_filter]; exact Finset.sum_comm
        rw [hswap]
        have heach : ∀ T ∈ F', (W'.filter fun v => v ∈ triVerts D T).card = 3 := fun T hTF' => by
          have heq : W'.filter (fun v => v ∈ triVerts D T) = triVerts D T := by
            ext v; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun h => ⟨mem_usedVerts.mpr ⟨T, hTF', h⟩, h⟩⟩
          rw [heq, triVerts_card]
        rw [Finset.sum_congr rfl heach]; simp [mul_comm]
      rw [h3F]
      refine Finset.sum_le_sum fun v _ => ?_
      let dOut := A'.filter fun e => e.1.1 = v
      let dIn := A'.filter fun e => e.1.2 = v
      have hdisj_oi : Disjoint dOut dIn := Finset.disjoint_left.mpr fun e h1 h2 => by
        have he1 : e.1.1 = v := (Finset.mem_filter.mp h1).2
        have he2 : e.1.2 = v := (Finset.mem_filter.mp h2).2
        exact D.loopless e.1.1 (by have h12 : e.1.1 = e.1.2 := he1.trans he2.symm; exact (congrArg (D.adj e.1.1) h12).mpr e.2)
      have hunion_oi : dOut ∪ dIn = A'.filter fun e => e.1.1 = v ∨ e.1.2 = v := by
        ext e; simp only [dOut, dIn, Finset.mem_union, Finset.mem_filter]; tauto
      have hsum_oi : dOut.card + dIn.card = degV v := by
        rw [← Finset.card_union_of_disjoint hdisj_oi, hunion_oi]
      have hprod_le : dOut.card * dIn.card ≤ degV v * degV v / 4 := by
        rw [Nat.le_div_iff_mul_le (by norm_num : 0 < 4)]
        rw [← hsum_oi]
        have hz : (dOut.card : ℤ) * (dIn.card : ℤ) * 4 ≤ ((dOut.card : ℤ) + (dIn.card : ℤ)) * ((dOut.card : ℤ) + (dIn.card : ℤ)) := by
          nlinarith [sq_nonneg ((dOut.card : ℤ) - (dIn.card : ℤ))]
        exact_mod_cast hz
      -- Map each `T ∈ F'` with `v ∈ triVerts D T` injectively into `dOut ×ˢ dIn`!
      let Fv := F'.filter fun T => v ∈ triVerts D T
      have hpair_ex : ∀ T ∈ Fv, ∃ p ∈ dOut ×ˢ dIn, triHasArc D T p.1 ∧ triHasArc D T p.2 := fun T hT => by
        obtain ⟨hTF', hvT⟩ := Finset.mem_filter.mp hT
        rcases T with ⟨⟨p, q, s⟩, hpq, hqs, hsp, hlt1, hlt2⟩
        simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at hvT
        rcases hvT with rfl | rfl | rfl
        · refine ⟨(⟨(v, q), hpq⟩, ⟨(s, v), hsp⟩), Finset.mem_product.mpr ⟨?_, ?_⟩, Or.inl rfl, Or.inr (Or.inr rfl)⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨⟨(v, q, s), hpq, hqs, hsp, hlt1, hlt2⟩, hTF', mem_triArcs.mpr (Or.inl rfl)⟩, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨⟨(v, q, s), hpq, hqs, hsp, hlt1, hlt2⟩, hTF', mem_triArcs.mpr (Or.inr (Or.inr rfl))⟩, rfl⟩
        · refine ⟨(⟨(v, s), hqs⟩, ⟨(p, v), hpq⟩), Finset.mem_product.mpr ⟨?_, ?_⟩, Or.inr (Or.inl rfl), Or.inl rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨⟨(p, v, s), hpq, hqs, hsp, hlt1, hlt2⟩, hTF', mem_triArcs.mpr (Or.inr (Or.inl rfl))⟩, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨⟨(p, v, s), hpq, hqs, hsp, hlt1, hlt2⟩, hTF', mem_triArcs.mpr (Or.inl rfl)⟩, rfl⟩
        · refine ⟨(⟨(v, p), hsp⟩, ⟨(q, v), hqs⟩), Finset.mem_product.mpr ⟨?_, ?_⟩, Or.inr (Or.inr rfl), Or.inr (Or.inl rfl)⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨⟨(p, q, v), hpq, hqs, hsp, hlt1, hlt2⟩, hTF', mem_triArcs.mpr (Or.inr (Or.inr rfl))⟩, rfl⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨⟨(p, q, v), hpq, hqs, hsp, hlt1, hlt2⟩, hTF', mem_triArcs.mpr (Or.inr (Or.inl rfl))⟩, rfl⟩
      have hFv_le : Fv.card ≤ (dOut ×ˢ dIn).card := by
        let img : Finset (Arc D × Arc D) := Fv.attach.image fun x => (hpair_ex x.1 x.2).choose
        have himg_sub : img ⊆ dOut ×ˢ dIn := Finset.image_subset_iff.mpr fun x _ => (hpair_ex x.1 x.2).choose_spec.1
        have hinj : Function.Injective (fun x : {T // T ∈ Fv} => (hpair_ex x.1 x.2).choose) := fun x y heq => by
          dsimp only at heq
          have hx := (hpair_ex x.1 x.2).choose_spec
          have hy := (hpair_ex y.1 y.2).choose_spec
          rw [← heq] at hy
          have hne_e : (hpair_ex x.1 x.2).choose.1 ≠ (hpair_ex x.1 x.2).choose.2 := fun h =>
            Finset.disjoint_left.mp hdisj_oi (Finset.mem_product.mp hx.1).1 (h ▸ (Finset.mem_product.mp hx.1).2)
          exact Subtype.ext (dirTri_unique_of_two_arcs_general hne_e hx.2.1 hx.2.2 hy.2.1 hy.2.2)
        calc Fv.card = Fv.attach.card := Finset.card_attach.symm
          _ = img.card := (Finset.card_image_of_injective _ hinj).symm
          _ ≤ (dOut ×ˢ dIn).card := Finset.card_le_card himg_sub
      rw [Finset.card_product] at hFv_le
      exact hFv_le.trans hprod_le
    -- Evaluate the linear upper bound for `W'.card = 7` and `W'.card = 8`: in both cases `F'.card ≤ 8`!
    have hF'_le8 : F'.card ≤ 8 := by
      have hW_cases : W'.card = 7 ∨ W'.card = 8 := by omega
      rcases hW_cases with hW7 | hW8
      · have hlin : ∀ v ∈ W', 3 * (degV v * degV v / 4) + 15 ≤ 7 * degV v := fun v hv => by
          have h3 := hdeg_ge3 v hv; have h6 := hdeg_le_pred v hv; rw [hW7] at h6
          have hd : degV v = 3 ∨ degV v = 4 ∨ degV v = 5 ∨ degV v = 6 := by omega
          rcases hd with h | h | h | h <;> rw [h] <;> norm_num
        have hsum := calc 9 * F'.card + 15 * W'.card
            ≤ 3 * (∑ v ∈ W', degV v * degV v / 4) + 15 * W'.card := by omega
          _ = ∑ v ∈ W', (3 * (degV v * degV v / 4) + 15) := by
              rw [Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ W', 7 * degV v := Finset.sum_le_sum hlin
          _ = 7 * ∑ v ∈ W', degV v := (Finset.mul_sum _ _ _).symm
        omega
      · have hdeg_le5 : ∀ v ∈ W', degV v ≤ 5 := fun v hv => by
          have hrest : 21 ≤ ∑ w ∈ W'.erase v, degV w := by
            calc 21 = 3 * (W'.erase v).card := by rw [Finset.card_erase_of_mem hv, hW8]
              _ = ∑ _w ∈ W'.erase v, 3 := by simp [mul_comm]
              _ ≤ ∑ w ∈ W'.erase v, degV w := Finset.sum_le_sum fun w hw => hdeg_ge3 w (Finset.mem_erase.mp hw).2
          have hsplit := Finset.add_sum_erase W' degV hv
          omega
        have hlin : ∀ v ∈ W', degV v * degV v / 4 + 4 ≤ 2 * degV v := fun v hv => by
          have h3 := hdeg_ge3 v hv; have h5 := hdeg_le5 v hv
          have hd : degV v = 3 ∨ degV v = 4 ∨ degV v = 5 := by omega
          rcases hd with h | h | h <;> simp [h]
        have hsum := calc 3 * F'.card + 4 * W'.card
            ≤ (∑ v ∈ W', degV v * degV v / 4) + 4 * W'.card := by omega
          _ = ∑ v ∈ W', (degV v * degV v / 4 + 4) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ v ∈ W', 2 * degV v := Finset.sum_le_sum hlin
          _ = 2 * ∑ v ∈ W', degV v := (Finset.mul_sum _ _ _).symm
        omega
    exact absurd (hle8_forces_c7 F' hF'gap hF'_le8).2 (by omega)
  exact ⟨hverts7, harcs14, hrows7⟩

end ObstructionsAndMinimality

/-! ## Section 4: Sharp Oriented `ExactThreeReg` Rigidity, `QR11`, & Odd-Rim Obstruction (§7) -/

section ExactThreeRegRigidityAndExamples

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### §7.1 Sharp Oriented Exact-3-Regular Support Minimum (`≥ 9` Vertices, `≥ 27` Rows) & Complete 3-Part Cyclic Blowup Rigidity -/

/-- Selected exact-`3`-regular predicate: every used arc of `F` lies in exactly `3` rows of `F`. -/
def SelectedExactThreeReg (D : Digraph V) (F : Finset (DirTri D)) : Prop :=
  ∀ e ∈ usedArcs D F, (F.filter fun T => triHasArc D T e).card = 3

/-- Complete 3-part cyclic blowup `P → O → I → P` with `|P| = |O| = |I| = 3` and all `27` cyclic triples. -/
def IsCyclicThreeBlowup27 (D : Digraph V) (F : Finset (DirTri D)) : Prop :=
  ∃ P O I : Finset V,
    P.card = 3 ∧ O.card = 3 ∧ I.card = 3 ∧
    Disjoint P O ∧ Disjoint O I ∧ Disjoint I P ∧
    usedVerts D F = P ∪ O ∪ I ∧
    (∀ a ∈ P, ∀ b ∈ O, ∃ h : D.adj a b, ⟨(a, b), h⟩ ∈ usedArcs D F) ∧
    (∀ b ∈ O, ∀ c ∈ I, ∃ h : D.adj b c, ⟨(b, c), h⟩ ∈ usedArcs D F) ∧
    (∀ c ∈ I, ∀ a ∈ P, ∃ h : D.adj c a, ⟨(c, a), h⟩ ∈ usedArcs D F) ∧
    (∀ e ∈ usedArcs D F,
      (e.1.1 ∈ P ∧ e.1.2 ∈ O) ∨ (e.1.1 ∈ O ∧ e.1.2 ∈ I) ∨ (e.1.1 ∈ I ∧ e.1.2 ∈ P)) ∧
    (∀ T : DirTri D, T ∈ F ↔ ∃ p ∈ P, ∃ o ∈ O, ∃ i ∈ I, triVerts D T = {p, o, i})

private noncomputable def selOutNbs (D : Digraph V) (F : Finset (DirTri D)) (v : V) : Finset V :=
  ((usedArcs D F).filter fun e => e.1.1 = v).image fun e => e.1.2

private noncomputable def selInNbs (D : Digraph V) (F : Finset (DirTri D)) (v : V) : Finset V :=
  ((usedArcs D F).filter fun e => e.1.2 = v).image fun e => e.1.1

private lemma mem_selOutNbs {D : Digraph V} {F : Finset (DirTri D)} {v x : V} :
    x ∈ selOutNbs D F v ↔ ∃ h : D.adj v x, ⟨(v, x), h⟩ ∈ usedArcs D F := by
  simp only [selOutNbs, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hab⟩, ⟨he, rfl⟩, rfl⟩; exact ⟨hab, he⟩
  · rintro ⟨h, he⟩; exact ⟨⟨(v, x), h⟩, ⟨he, rfl⟩, rfl⟩

private lemma mem_selInNbs {D : Digraph V} {F : Finset (DirTri D)} {v x : V} :
    x ∈ selInNbs D F v ↔ ∃ h : D.adj x v, ⟨(x, v), h⟩ ∈ usedArcs D F := by
  simp only [selInNbs, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hab⟩, ⟨he, rfl⟩, rfl⟩; exact ⟨hab, he⟩
  · rintro ⟨h, he⟩; exact ⟨⟨(x, v), h⟩, ⟨he, rfl⟩, rfl⟩

private lemma arc_verts_mem_usedVerts {D : Digraph V} {F : Finset (DirTri D)} {e : Arc D}
    (he : e ∈ usedArcs D F) :
    e.1.1 ∈ usedVerts D F ∧ e.1.2 ∈ usedVerts D F := by
  obtain ⟨T, hTF, heT⟩ := Finset.mem_biUnion.mp he
  have hta := mem_triArcs.mp heT
  rcases T with ⟨⟨p, q, s⟩, _⟩
  dsimp only [triHasArc] at hta
  rcases hta with h | h | h <;> rw [h]
  · exact ⟨mem_usedVerts.mpr ⟨_, hTF, by simp [triVerts]⟩, mem_usedVerts.mpr ⟨_, hTF, by simp [triVerts]⟩⟩
  · exact ⟨mem_usedVerts.mpr ⟨_, hTF, by simp [triVerts]⟩, mem_usedVerts.mpr ⟨_, hTF, by simp [triVerts]⟩⟩
  · exact ⟨mem_usedVerts.mpr ⟨_, hTF, by simp [triVerts]⟩, mem_usedVerts.mpr ⟨_, hTF, by simp [triVerts]⟩⟩

private lemma selOutNbs_subset_usedVerts (D : Digraph V) (F : Finset (DirTri D)) (v : V) :
    selOutNbs D F v ⊆ usedVerts D F := fun _ hx => by
  obtain ⟨_, he⟩ := mem_selOutNbs.mp hx
  exact (arc_verts_mem_usedVerts he).2

private lemma selInNbs_subset_usedVerts (D : Digraph V) (F : Finset (DirTri D)) (v : V) :
    selInNbs D F v ⊆ usedVerts D F := fun _ hx => by
  obtain ⟨_, he⟩ := mem_selInNbs.mp hx
  exact (arc_verts_mem_usedVerts he).1

private lemma disjoint_selOutNbs_selInNbs {D : Digraph V} (hOr : D.IsOriented)
    (F : Finset (DirTri D)) (v : V) :
    Disjoint (selOutNbs D F v) (selInNbs D F v) :=
  Finset.disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨hvx, _⟩ := mem_selOutNbs.mp h1
    obtain ⟨hxv, _⟩ := mem_selInNbs.mp h2
    exact hOr v x hvx hxv

private lemma card_selOutNbs_eq (D : Digraph V) (F : Finset (DirTri D)) (v : V) :
    (selOutNbs D F v).card = ((usedArcs D F).filter fun e => e.1.1 = v).card := by
  dsimp only [selOutNbs]
  refine Finset.card_image_of_injOn fun a ha b hb heq => ?_
  have ha1 : a.1.1 = v := (Finset.mem_filter.mp ha).2
  have hb1 : b.1.1 = v := (Finset.mem_filter.mp hb).2
  exact Subtype.ext (Prod.ext (ha1.trans hb1.symm) heq)

private lemma card_selInNbs_eq (D : Digraph V) (F : Finset (DirTri D)) (v : V) :
    (selInNbs D F v).card = ((usedArcs D F).filter fun e => e.1.2 = v).card := by
  dsimp only [selInNbs]
  refine Finset.card_image_of_injOn fun a ha b hb heq => ?_
  have ha2 : a.1.2 = v := (Finset.mem_filter.mp ha).2
  have hb2 : b.1.2 = v := (Finset.mem_filter.mp hb).2
  exact Subtype.ext (Prod.ext heq (ha2.trans hb2.symm))

private lemma usedArcs_card_eq_sum_selOutNbs (D : Digraph V) (F : Finset (DirTri D)) :
    (usedArcs D F).card = ∑ v ∈ usedVerts D F, (selOutNbs D F v).card := by
  simp_rw [card_selOutNbs_eq, Finset.card_filter]
  rw [Finset.sum_comm]
  have heach : ∀ e ∈ usedArcs D F, ∑ v ∈ usedVerts D F, (if e.1.1 = v then 1 else 0) = 1 := fun e he => by
    simp [Finset.sum_ite_eq, (arc_verts_mem_usedVerts he).1]
  rw [Finset.sum_congr rfl heach]; simp

private lemma usedArcs_card_eq_card_of_selectedExactThreeReg {D : Digraph V} {F : Finset (DirTri D)}
    (hreg : SelectedExactThreeReg D F) :
    (usedArcs D F).card = F.card := by
  have h1 : ∑ e ∈ usedArcs D F, (F.filter fun T => triHasArc D T e).card = 3 * F.card := by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    have heach : ∀ T ∈ F, ∑ e ∈ usedArcs D F, (if triHasArc D T e then 1 else 0) = 3 := fun T hTF => by
      rw [← Finset.card_filter]
      have heq : (usedArcs D F).filter (fun e => triHasArc D T e) = triArcs D T := by
        ext e; simp only [Finset.mem_filter, mem_triArcs]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_biUnion.mpr ⟨T, hTF, mem_triArcs.mpr h⟩, h⟩⟩
      rw [heq, triArcs_card]
    rw [Finset.sum_congr rfl heach]; simp [mul_comm]
  have h2 : ∑ e ∈ usedArcs D F, (F.filter fun T => triHasArc D T e).card = 3 * (usedArcs D F).card := by
    rw [Finset.sum_congr rfl hreg]; simp [mul_comm]
  omega

private lemma card_triArcs_out_eq_ite (D : Digraph V) (T : DirTri D) (v : V) :
    ((triArcs D T).filter fun e => e.1.1 = v).card = if v ∈ triVerts D T then 1 else 0 := by
  have hne := dirTri_verts_ne T
  rcases T with ⟨⟨p, q, s⟩, hpq, hqs, hsp, hlt1, hlt2⟩
  have hta : triArcs D ⟨(p, q, s), hpq, hqs, hsp, hlt1, hlt2⟩ =
      {⟨(p, q), hpq⟩, ⟨(q, s), hqs⟩, ⟨(s, p), hsp⟩} := by
    ext e; simp [mem_triArcs, triHasArc, Subtype.ext_iff]
  rw [hta]
  by_cases hv : v ∈ triVerts D ⟨(p, q, s), hpq, hqs, hsp, hlt1, hlt2⟩
  · simp only [hv, ↓reduceIte]
    simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · have hf : ({⟨(v, q), hpq⟩, ⟨(q, s), hqs⟩, ⟨(s, v), hsp⟩} : Finset (Arc D)).filter
          (fun e => e.1.1 = v) = {⟨(v, q), hpq⟩} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩
          · rfl
          · exact (hne.1 h.symm).elim
          · exact (hne.2.2 h).elim
        · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
      rw [hf, Finset.card_singleton]
    · have hf : ({⟨(p, v), hpq⟩, ⟨(v, s), hqs⟩, ⟨(s, p), hsp⟩} : Finset (Arc D)).filter
          (fun e => e.1.1 = v) = {⟨(v, s), hqs⟩} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩
          · exact (hne.1 h).elim
          · rfl
          · exact (hne.2.1 h.symm).elim
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), rfl⟩
      rw [hf, Finset.card_singleton]
    · have hf : ({⟨(p, q), hpq⟩, ⟨(q, v), hqs⟩, ⟨(v, p), hsp⟩} : Finset (Arc D)).filter
          (fun e => e.1.1 = v) = {⟨(v, p), hsp⟩} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩
          · exact (hne.2.2 h.symm).elim
          · exact (hne.2.1 h).elim
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), rfl⟩
      rw [hf, Finset.card_singleton]
  · simp only [hv, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he h1
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact hv (by simp [triVerts, ← h1])

private lemma card_triArcs_in_eq_ite (D : Digraph V) (T : DirTri D) (v : V) :
    ((triArcs D T).filter fun e => e.1.2 = v).card = if v ∈ triVerts D T then 1 else 0 := by
  have hne := dirTri_verts_ne T
  rcases T with ⟨⟨p, q, s⟩, hpq, hqs, hsp, hlt1, hlt2⟩
  have hta : triArcs D ⟨(p, q, s), hpq, hqs, hsp, hlt1, hlt2⟩ =
      {⟨(p, q), hpq⟩, ⟨(q, s), hqs⟩, ⟨(s, p), hsp⟩} := by
    ext e; simp [mem_triArcs, triHasArc, Subtype.ext_iff]
  rw [hta]
  by_cases hv : v ∈ triVerts D ⟨(p, q, s), hpq, hqs, hsp, hlt1, hlt2⟩
  · simp only [hv, ↓reduceIte]
    simp only [triVerts, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · have hf : ({⟨(v, q), hpq⟩, ⟨(q, s), hqs⟩, ⟨(s, v), hsp⟩} : Finset (Arc D)).filter
          (fun e => e.1.2 = v) = {⟨(s, v), hsp⟩} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩
          · exact (hne.1 h.symm).elim
          · exact (hne.2.2 h).elim
          · rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), rfl⟩
      rw [hf, Finset.card_singleton]
    · have hf : ({⟨(p, v), hpq⟩, ⟨(v, s), hqs⟩, ⟨(s, p), hsp⟩} : Finset (Arc D)).filter
          (fun e => e.1.2 = v) = {⟨(p, v), hpq⟩} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩
          · rfl
          · exact (hne.2.1 h.symm).elim
          · exact (hne.1 h).elim
        · rintro rfl; exact ⟨Or.inl rfl, rfl⟩
      rw [hf, Finset.card_singleton]
    · have hf : ({⟨(p, q), hpq⟩, ⟨(q, v), hqs⟩, ⟨(v, p), hsp⟩} : Finset (Arc D)).filter
          (fun e => e.1.2 = v) = {⟨(q, v), hqs⟩} := by
        ext e; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, h⟩
          · exact (hne.2.1 h).elim
          · rfl
          · exact (hne.2.2 h.symm).elim
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), rfl⟩
      rw [hf, Finset.card_singleton]
  · simp only [hv, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro e he h2
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact hv (by simp [triVerts, ← h2])

private lemma card_selOutNbs_eq_card_selInNbs {D : Digraph V} {F : Finset (DirTri D)}
    (hreg : SelectedExactThreeReg D F) (v : V) :
    (selOutNbs D F v).card = (selInNbs D F v).card ∧
    3 * (selOutNbs D F v).card = (F.filter fun T => v ∈ triVerts D T).card := by
  have hout : 3 * (selOutNbs D F v).card = (F.filter fun T => v ∈ triVerts D T).card := by
    rw [card_selOutNbs_eq]
    calc 3 * ((usedArcs D F).filter fun e => e.1.1 = v).card
        = ∑ e ∈ (usedArcs D F).filter (fun e => e.1.1 = v), (F.filter fun T => triHasArc D T e).card := by
            rw [Finset.sum_congr rfl fun e he => hreg e (Finset.mem_filter.mp he).1]; simp [mul_comm]
      _ = ∑ T ∈ F, (((usedArcs D F).filter fun e => e.1.1 = v).filter fun e => triHasArc D T e).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ T ∈ F, ((triArcs D T).filter fun e => e.1.1 = v).card := by
            refine Finset.sum_congr rfl fun T hTF => congrArg Finset.card ?_
            ext e; simp only [Finset.mem_filter, mem_triArcs]
            exact ⟨fun ⟨⟨_, h1⟩, ht⟩ => ⟨ht, h1⟩,
              fun ⟨ht, h1⟩ => ⟨⟨Finset.mem_biUnion.mpr ⟨T, hTF, mem_triArcs.mpr ht⟩, h1⟩, ht⟩⟩
      _ = ∑ T ∈ F, (if v ∈ triVerts D T then 1 else 0) :=
            Finset.sum_congr rfl fun T _ => card_triArcs_out_eq_ite D T v
      _ = (F.filter fun T => v ∈ triVerts D T).card := (Finset.card_filter _ _).symm
  have hin : 3 * (selInNbs D F v).card = (F.filter fun T => v ∈ triVerts D T).card := by
    rw [card_selInNbs_eq]
    calc 3 * ((usedArcs D F).filter fun e => e.1.2 = v).card
        = ∑ e ∈ (usedArcs D F).filter (fun e => e.1.2 = v), (F.filter fun T => triHasArc D T e).card := by
            rw [Finset.sum_congr rfl fun e he => hreg e (Finset.mem_filter.mp he).1]; simp [mul_comm]
      _ = ∑ T ∈ F, (((usedArcs D F).filter fun e => e.1.2 = v).filter fun e => triHasArc D T e).card := by
            simp_rw [Finset.card_filter]; exact Finset.sum_comm
      _ = ∑ T ∈ F, ((triArcs D T).filter fun e => e.1.2 = v).card := by
            refine Finset.sum_congr rfl fun T hTF => congrArg Finset.card ?_
            ext e; simp only [Finset.mem_filter, mem_triArcs]
            exact ⟨fun ⟨⟨_, h2⟩, ht⟩ => ⟨ht, h2⟩,
              fun ⟨ht, h2⟩ => ⟨⟨Finset.mem_biUnion.mpr ⟨T, hTF, mem_triArcs.mpr ht⟩, h2⟩, ht⟩⟩
      _ = ∑ T ∈ F, (if v ∈ triVerts D T then 1 else 0) :=
            Finset.sum_congr rfl fun T _ => card_triArcs_in_eq_ite D T v
      _ = (F.filter fun T => v ∈ triVerts D T).card := (Finset.card_filter _ _).symm
  exact ⟨by omega, hout⟩

private lemma dirTri_third_of_arc {D : Digraph V} {T : DirTri D} {u x : V} {hux : D.adj u x}
    (hta : triHasArc D T ⟨(u, x), hux⟩) :
    ∃ z : V, ∃ hxz : D.adj x z, ∃ hzu : D.adj z u,
      triHasArc D T ⟨(x, z), hxz⟩ ∧ triHasArc D T ⟨(z, u), hzu⟩ ∧ triVerts D T = {u, x, z} := by
  rcases T with ⟨⟨p, q, s⟩, hpq, hqs, hsp, _⟩
  dsimp only [triHasArc] at hta
  rcases hta with h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  · exact ⟨s, hqs, hsp, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), rfl⟩
  · exact ⟨p, hsp, hpq, Or.inr (Or.inr rfl), Or.inl rfl, by ext w; simp [triVerts]; tauto⟩
  · exact ⟨q, hpq, hqs, Or.inl rfl, Or.inr (Or.inl rfl), by ext w; simp [triVerts]; tauto⟩

private lemma card_inter_inNbs_outNbs_ge_three {D : Digraph V} {F : Finset (DirTri D)}
    (hreg : SelectedExactThreeReg D F) {v x : V} (hx : x ∈ selOutNbs D F v) :
    3 ≤ (selInNbs D F v ∩ selOutNbs D F x).card := by
  obtain ⟨hvx, he⟩ := mem_selOutNbs.mp hx
  let e : Arc D := ⟨(v, x), hvx⟩
  let Fe := F.filter fun T => triHasArc D T e
  have hFe_card : Fe.card = 3 := hreg e he
  have hthird : ∀ T ∈ Fe, ∃ z ∈ selInNbs D F v ∩ selOutNbs D F x,
      ∃ hxz : D.adj x z, triHasArc D T ⟨(x, z), hxz⟩ := fun T hT => by
    obtain ⟨hTF, hTe⟩ := Finset.mem_filter.mp hT
    obtain ⟨z, hxz, hzv, hT_xz, hT_zv, _⟩ := dirTri_third_of_arc hTe
    refine ⟨z, Finset.mem_inter.mpr ⟨mem_selInNbs.mpr ⟨hzv, Finset.mem_biUnion.mpr ⟨T, hTF, mem_triArcs.mpr hT_zv⟩⟩,
      mem_selOutNbs.mpr ⟨hxz, Finset.mem_biUnion.mpr ⟨T, hTF, mem_triArcs.mpr hT_xz⟩⟩⟩, hxz, hT_xz⟩
  let img := Fe.attach.image fun T => (hthird T.1 T.2).choose
  have himg_sub : img ⊆ selInNbs D F v ∩ selOutNbs D F x :=
    Finset.image_subset_iff.mpr fun T _ => (hthird T.1 T.2).choose_spec.1
  have hinj : Function.Injective (fun T : {T // T ∈ Fe} => (hthird T.1 T.2).choose) := fun T₁ T₂ heq => by
    dsimp only at heq
    obtain ⟨_, hxz1, hT1_xz⟩ := (hthird T₁.1 T₁.2).choose_spec
    obtain ⟨_, hxz2, hT2_xz⟩ := (hthird T₂.1 T₂.2).choose_spec
    have hT1_e := (Finset.mem_filter.mp T₁.2).2
    have hT2_e := (Finset.mem_filter.mp T₂.2).2
    have hne_arc : e ≠ ⟨(x, (hthird T₁.1 T₁.2).choose), hxz1⟩ := fun h =>
      D.loopless v (by have h1 : v = x := congrArg (fun a : Arc D => a.1.1) h; exact (congrArg (D.adj v) h1).mpr hvx)
    have hT2_xz' : triHasArc D T₂.1 ⟨(x, (hthird T₁.1 T₁.2).choose), hxz1⟩ := by
      have haeq : (⟨(x, (hthird T₂.1 T₂.2).choose), hxz2⟩ : Arc D) =
          ⟨(x, (hthird T₁.1 T₁.2).choose), hxz1⟩ := Subtype.ext (Prod.ext rfl heq.symm)
      exact haeq ▸ hT2_xz
    exact Subtype.ext (dirTri_unique_of_two_arcs_general hne_arc hT1_e hT1_xz hT2_e hT2_xz')
  calc 3 = Fe.card := hFe_card.symm
    _ = Fe.attach.card := Finset.card_attach.symm
    _ = img.card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ (selInNbs D F v ∩ selOutNbs D F x).card := Finset.card_le_card himg_sub

private lemma card_selOutNbs_ge_three {D : Digraph V} {F : Finset (DirTri D)}
    (hreg : SelectedExactThreeReg D F) {v : V} (hv : v ∈ usedVerts D F) :
    3 ≤ (selOutNbs D F v).card := by
  obtain ⟨T, hTF, hvT⟩ := mem_usedVerts.mp hv
  have hpos : 0 < (F.filter fun T => v ∈ triVerts D T).card :=
    Finset.card_pos.mpr ⟨T, Finset.mem_filter.mpr ⟨hTF, hvT⟩⟩
  have hbal := card_selOutNbs_eq_card_selInNbs hreg v
  have hne : (selOutNbs D F v).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x, hx⟩ := hne
  have h3 := card_inter_inNbs_outNbs_ge_three hreg hx
  have hle : (selInNbs D F v ∩ selOutNbs D F x).card ≤ (selInNbs D F v).card :=
    Finset.card_le_card Finset.inter_subset_left
  omega

private lemma cubic_selectedExactThreeReg_parts {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hreg : SelectedExactThreeReg D F) (hFne : F.Nonempty)
    (hdeg3 : ∀ u ∈ usedVerts D F, (selOutNbs D F u).card = 3) :
    ∃ P O I : Finset V,
      P.card = 3 ∧ O.card = 3 ∧ I.card = 3 ∧
      Disjoint P O ∧ Disjoint O I ∧ Disjoint I P ∧
      P ∪ O ∪ I ⊆ usedVerts D F ∧
      (∀ p ∈ P, selOutNbs D F p = O) ∧
      (∀ o ∈ O, selOutNbs D F o = I) ∧
      (∀ i ∈ I, selOutNbs D F i = P) := by
  obtain ⟨T₀, hT₀⟩ := hFne
  have hv₀ : T₀.1.1 ∈ usedVerts D F := mem_usedVerts.mpr ⟨T₀, hT₀, by simp [triVerts]⟩
  set v₀ := T₀.1.1
  let O := selOutNbs D F v₀
  let I := selInNbs D F v₀
  have hO_sub : O ⊆ usedVerts D F := selOutNbs_subset_usedVerts D F v₀
  have hI_sub : I ⊆ usedVerts D F := selInNbs_subset_usedVerts D F v₀
  have hO_card : O.card = 3 := hdeg3 v₀ hv₀
  have hI_card : I.card = 3 := by
    have hbal := (card_selOutNbs_eq_card_selInNbs hreg v₀).1
    dsimp only [O, I] at hO_card ⊢; omega
  have hOI_disj : Disjoint O I := disjoint_selOutNbs_selInNbs hOr F v₀
  have hO_to_I : ∀ o ∈ O, selOutNbs D F o = I := fun o ho => by
    have h3 : 3 ≤ (I ∩ selOutNbs D F o).card := card_inter_inNbs_outNbs_ge_three hreg ho
    have hsub : I ∩ selOutNbs D F o ⊆ selOutNbs D F o := Finset.inter_subset_right
    have hsub' : I ∩ selOutNbs D F o ⊆ I := Finset.inter_subset_left
    have ho_deg : (selOutNbs D F o).card = 3 := hdeg3 o (hO_sub ho)
    have heq1 : I ∩ selOutNbs D F o = selOutNbs D F o := Finset.eq_of_subset_of_card_le hsub (by omega)
    have heq2 : I ∩ selOutNbs D F o = I := Finset.eq_of_subset_of_card_le hsub' (by omega)
    exact heq1.symm.trans heq2
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (show 0 < O.card by omega)
  let P := selInNbs D F x₀
  have hP_sub : P ⊆ usedVerts D F := selInNbs_subset_usedVerts D F x₀
  have hP_card : P.card = 3 := by
    have hbal := (card_selOutNbs_eq_card_selInNbs hreg x₀).1
    have hdeg := hdeg3 x₀ (hO_sub hx₀)
    dsimp only [P]; omega
  have hIP_disj : Disjoint I P := by
    rw [← hO_to_I x₀ hx₀]; exact disjoint_selOutNbs_selInNbs hOr F x₀
  have hPO_disj : Disjoint P O := Finset.disjoint_left.mpr fun u huP huO => by
    obtain ⟨hux, heux⟩ := mem_selInNbs.mp huP
    have hx₀_out : x₀ ∈ selOutNbs D F u := mem_selOutNbs.mpr ⟨hux, heux⟩
    rw [hO_to_I u huO] at hx₀_out
    exact Finset.disjoint_left.mp hOI_disj hx₀ hx₀_out
  have hI_to_P : ∀ i ∈ I, selOutNbs D F i = P := fun i hi => by
    have hi_out : i ∈ selOutNbs D F x₀ := (hO_to_I x₀ hx₀).symm ▸ hi
    have h3 : 3 ≤ (P ∩ selOutNbs D F i).card := card_inter_inNbs_outNbs_ge_three hreg hi_out
    have hi_deg : (selOutNbs D F i).card = 3 := hdeg3 i (hI_sub hi)
    have heq1 : P ∩ selOutNbs D F i = selOutNbs D F i := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have heq2 : P ∩ selOutNbs D F i = P := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact heq1.symm.trans heq2
  obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  have hy₀_in : selInNbs D F y₀ = O := by
    have hsub : O ⊆ selInNbs D F y₀ := fun o ho => by
      obtain ⟨hoy, he⟩ := mem_selOutNbs.mp ((hO_to_I o ho).symm ▸ hy₀)
      exact mem_selInNbs.mpr ⟨hoy, he⟩
    have hcard_y : (selInNbs D F y₀).card = 3 := by
      have := (card_selOutNbs_eq_card_selInNbs hreg y₀).1; have := hdeg3 y₀ (hI_sub hy₀); omega
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  have hP_to_O : ∀ p ∈ P, selOutNbs D F p = O := fun p hp => by
    have hp_out : p ∈ selOutNbs D F y₀ := (hI_to_P y₀ hy₀).symm ▸ hp
    have h3 := card_inter_inNbs_outNbs_ge_three hreg hp_out
    rw [hy₀_in] at h3
    have hp_deg : (selOutNbs D F p).card = 3 := hdeg3 p (hP_sub hp)
    have heq1 : O ∩ selOutNbs D F p = selOutNbs D F p := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have heq2 : O ∩ selOutNbs D F p = O := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact heq1.symm.trans heq2
  exact ⟨P, O, I, hP_card, hO_card, hI_card, hPO_disj, hOI_disj, hIP_disj,
    Finset.union_subset (Finset.union_subset hP_sub hO_sub) hI_sub, hP_to_O, hO_to_I, hI_to_P⟩

/-- **Sharp Oriented `ExactThreeReg` Support Minimum (`oriented_exactThreeReg_ge_27`, Astra #127 §7.1):**
Every nonempty selected oriented exact-`3`-regular family has at least `9` supported vertices and
at least `27` rows (`= usedArcs`). -/
theorem oriented_exactThreeReg_ge_27 {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hreg : SelectedExactThreeReg D F) (hFne : F.Nonempty) :
    9 ≤ (usedVerts D F).card ∧ (usedArcs D F).card = F.card ∧ 27 ≤ F.card := by
  have harcs_eq := usedArcs_card_eq_card_of_selectedExactThreeReg hreg
  have h9 : 9 ≤ (usedVerts D F).card := by
    by_contra hlt
    have hle8 : (usedVerts D F).card ≤ 8 := by omega
    have hdeg3 : ∀ u ∈ usedVerts D F, (selOutNbs D F u).card = 3 := fun u hu => by
      have hge3 := card_selOutNbs_ge_three hreg hu
      have hbal := (card_selOutNbs_eq_card_selInNbs hreg u).1
      have hsub_out : selOutNbs D F u ⊆ (usedVerts D F).erase u := fun x hx => by
        obtain ⟨hux, he⟩ := mem_selOutNbs.mp hx
        exact Finset.mem_erase.mpr ⟨fun h => D.loopless u (h ▸ hux), (arc_verts_mem_usedVerts he).2⟩
      have hsub_in : selInNbs D F u ⊆ (usedVerts D F).erase u := fun x hx => by
        obtain ⟨hxu, he⟩ := mem_selInNbs.mp hx
        exact Finset.mem_erase.mpr ⟨fun h => D.loopless u (h ▸ hxu), (arc_verts_mem_usedVerts he).1⟩
      have hle_u := Finset.card_le_card (Finset.union_subset hsub_out hsub_in)
      rw [Finset.card_union_of_disjoint (disjoint_selOutNbs_selInNbs hOr F u),
        Finset.card_erase_of_mem hu] at hle_u
      omega
    obtain ⟨P, O, I, hPc, hOc, hIc, hPO, hOI, hIP, hsub, _, _, _⟩ :=
      cubic_selectedExactThreeReg_parts hOr hreg hFne hdeg3
    have hcard9 : (P ∪ O ∪ I).card = 9 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hIP.symm, hOI⟩),
        Finset.card_union_of_disjoint hPO, hPc, hOc, hIc]
    have := Finset.card_le_card hsub
    omega
  have h27 : 27 ≤ F.card := by
    rw [← harcs_eq, usedArcs_card_eq_sum_selOutNbs]
    calc 27 ≤ 3 * (usedVerts D F).card := by omega
      _ = ∑ _v ∈ usedVerts D F, 3 := by simp [mul_comm]
      _ ≤ ∑ v ∈ usedVerts D F, (selOutNbs D F v).card :=
          Finset.sum_le_sum fun v hv => card_selOutNbs_ge_three hreg hv
  exact ⟨h9, harcs_eq, h27⟩

/-- **Full-Digraph Specialization (`oriented_exactThreeReg_univ_ge_27`, Astra #127 §7.1):**
Upgrades `MultLeThree.exactThreeReg_moore_and_half` from the Moore bound `15` to the sharp
oriented bound `27` (with `≥ 9` supported vertices and `2 * τ(D) ≤ |DirTri D|`). -/
theorem oriented_exactThreeReg_univ_ge_27 {D : Digraph V} (hOr : D.IsOriented)
    (hreg : ExactThreeReg D) (hne : Nonempty (DirTri D)) :
    9 ≤ (usedVerts D Finset.univ).card ∧
    (activeArcs D).card = Fintype.card (DirTri D) ∧
    27 ≤ Fintype.card (DirTri D) ∧
    2 * tauC3 D ≤ Fintype.card (DirTri D) := by
  have hsel : SelectedExactThreeReg D Finset.univ := fun e he => by
    obtain ⟨T, _, heT⟩ := Finset.mem_biUnion.mp he
    have hne_e : (trisContaining D e).Nonempty := ⟨T, mem_trisContaining.mpr (mem_triArcs.mp heT)⟩
    rcases hreg e with h0 | h3
    · exact absurd (Finset.card_pos.mpr hne_e) (by omega)
    · simpa [trisContaining] using h3
  have hFne : (Finset.univ : Finset (DirTri D)).Nonempty :=
    let ⟨T⟩ := hne; ⟨T, Finset.mem_univ T⟩
  obtain ⟨h9, _, h27⟩ := oriented_exactThreeReg_ge_27 hOr hsel hFne
  rw [Finset.card_univ] at h27
  exact ⟨h9, activeArcs_card_eq_dirTri_card_of_exactThreeReg D hreg, h27,
    (exactThreeReg_moore_and_half D hreg hne).2⟩

/-- **Sharp Exact-3-Regular Equality Rigidity (`oriented_exactThreeReg_eq_27_iff_blowup`, Astra #127 §7.1):**
A nonempty selected oriented family `F` is exact-`3`-regular with `|F| = 27` iff its support is the
unique complete 3-part cyclic blowup `P → O → I → P` (`|P| = |O| = |I| = 3`). -/
theorem oriented_exactThreeReg_eq_27_iff_blowup {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hFne : F.Nonempty) :
    (SelectedExactThreeReg D F ∧ F.card = 27) ↔ IsCyclicThreeBlowup27 D F := by
  constructor
  · rintro ⟨hreg, hF27⟩
    obtain ⟨h9, harcs_eq, _⟩ := oriented_exactThreeReg_ge_27 hOr hreg hFne
    have hsum27 : ∑ v ∈ usedVerts D F, (selOutNbs D F v).card = 27 := by
      rw [← usedArcs_card_eq_sum_selOutNbs, harcs_eq, hF27]
    have h3W_le : 3 * (usedVerts D F).card ≤ 27 := by
      calc 3 * (usedVerts D F).card = ∑ _v ∈ usedVerts D F, 3 := by simp [mul_comm]
        _ ≤ ∑ v ∈ usedVerts D F, (selOutNbs D F v).card :=
            Finset.sum_le_sum fun v hv => card_selOutNbs_ge_three hreg hv
        _ = 27 := hsum27
    have hW9 : (usedVerts D F).card = 9 := by omega
    have hdeg3 : ∀ u ∈ usedVerts D F, (selOutNbs D F u).card = 3 := fun u hu => by
      have hge3 := card_selOutNbs_ge_three hreg hu
      have hrest : 24 ≤ ∑ w ∈ (usedVerts D F).erase u, (selOutNbs D F w).card := by
        calc 24 = 3 * ((usedVerts D F).erase u).card := by rw [Finset.card_erase_of_mem hu, hW9]
          _ = ∑ _w ∈ (usedVerts D F).erase u, 3 := by simp [mul_comm]
          _ ≤ ∑ w ∈ (usedVerts D F).erase u, (selOutNbs D F w).card :=
              Finset.sum_le_sum fun w hw => card_selOutNbs_ge_three hreg (Finset.mem_erase.mp hw).2
      have hsplit := Finset.add_sum_erase (usedVerts D F) (fun w => (selOutNbs D F w).card) hu
      omega
    obtain ⟨P, O, I, hPc, hOc, hIc, hPO, hOI, hIP, hsub, hP_to_O, hO_to_I, hI_to_P⟩ :=
      cubic_selectedExactThreeReg_parts hOr hreg hFne hdeg3
    have hcard9 : (P ∪ O ∪ I).card = 9 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hIP.symm, hOI⟩),
        Finset.card_union_of_disjoint hPO, hPc, hOc, hIc]
    have hW_eq : usedVerts D F = P ∪ O ∪ I :=
      (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
    have hPO_arcs : ∀ a ∈ P, ∀ b ∈ O, ∃ h : D.adj a b, ⟨(a, b), h⟩ ∈ usedArcs D F := fun a ha b hb =>
      mem_selOutNbs.mp ((hP_to_O a ha).symm ▸ hb)
    have hOI_arcs : ∀ b ∈ O, ∀ c ∈ I, ∃ h : D.adj b c, ⟨(b, c), h⟩ ∈ usedArcs D F := fun b hb c hc =>
      mem_selOutNbs.mp ((hO_to_I b hb).symm ▸ hc)
    have hIP_arcs : ∀ c ∈ I, ∀ a ∈ P, ∃ h : D.adj c a, ⟨(c, a), h⟩ ∈ usedArcs D F := fun c hc a ha =>
      mem_selOutNbs.mp ((hI_to_P c hc).symm ▸ ha)
    have hall_arcs : ∀ e ∈ usedArcs D F,
        (e.1.1 ∈ P ∧ e.1.2 ∈ O) ∨ (e.1.1 ∈ O ∧ e.1.2 ∈ I) ∨ (e.1.1 ∈ I ∧ e.1.2 ∈ P) := fun e he => by
      have hu := (arc_verts_mem_usedVerts he).1
      have hv_out : e.1.2 ∈ selOutNbs D F e.1.1 := mem_selOutNbs.mpr ⟨e.2, he⟩
      rw [hW_eq] at hu
      rcases Finset.mem_union.mp hu with hPOu | hIu
      · rcases Finset.mem_union.mp hPOu with hPu | hOu
        · exact Or.inl ⟨hPu, hP_to_O _ hPu ▸ hv_out⟩
        · exact Or.inr (Or.inl ⟨hOu, hO_to_I _ hOu ▸ hv_out⟩)
      · exact Or.inr (Or.inr ⟨hIu, hI_to_P _ hIu ▸ hv_out⟩)
    refine ⟨P, O, I, hPc, hOc, hIc, hPO, hOI, hIP, hW_eq, hPO_arcs, hOI_arcs, hIP_arcs, hall_arcs, ?_⟩
    intro T
    constructor
    · intro hTF
      have he1 : (⟨(T.1.1, T.1.2.1), T.2.1⟩ : Arc D) ∈ usedArcs D F :=
        Finset.mem_biUnion.mpr ⟨T, hTF, mem_triArcs.mpr (Or.inl rfl)⟩
      have he2 : (⟨(T.1.2.1, T.1.2.2), T.2.2.1⟩ : Arc D) ∈ usedArcs D F :=
        Finset.mem_biUnion.mpr ⟨T, hTF, mem_triArcs.mpr (Or.inr (Or.inl rfl))⟩
      rcases hall_arcs _ he1 with ⟨h1P, h2O⟩ | ⟨h1O, h2I⟩ | ⟨h1I, h2P⟩
      · have h3I : T.1.2.2 ∈ I := by
          rcases hall_arcs _ he2 with ⟨h2P, _⟩ | ⟨_, h3I⟩ | ⟨h2I, _⟩
          · exact (Finset.disjoint_left.mp hPO h2P h2O).elim
          · exact h3I
          · exact (Finset.disjoint_left.mp hOI h2O h2I).elim
        exact ⟨T.1.1, h1P, T.1.2.1, h2O, T.1.2.2, h3I, rfl⟩
      · have h3P : T.1.2.2 ∈ P := by
          rcases hall_arcs _ he2 with ⟨h2P, _⟩ | ⟨h2O, _⟩ | ⟨_, h3P⟩
          · exact (Finset.disjoint_left.mp hIP h2I h2P).elim
          · exact (Finset.disjoint_left.mp hOI h2O h2I).elim
          · exact h3P
        exact ⟨T.1.2.2, h3P, T.1.1, h1O, T.1.2.1, h2I, by ext w; simp [triVerts]; tauto⟩
      · have h3O : T.1.2.2 ∈ O := by
          rcases hall_arcs _ he2 with ⟨_, h3O⟩ | ⟨h2O, _⟩ | ⟨h2I, _⟩
          · exact h3O
          · exact (Finset.disjoint_left.mp hPO h2P h2O).elim
          · exact (Finset.disjoint_left.mp hIP h2I h2P).elim
        exact ⟨T.1.2.1, h2P, T.1.2.2, h3O, T.1.1, h1I, by ext w; simp [triVerts]; tauto⟩
    · rintro ⟨p, hpP, o, hoO, i, hiI, hTverts⟩
      obtain ⟨hpo, hepo⟩ := hPO_arcs p hpP o hoO
      let epo : Arc D := ⟨(p, o), hpo⟩
      let Fe := F.filter fun R => triHasArc D R epo
      have hFe3 : Fe.card = 3 := hreg epo hepo
      have hthird : ∀ R ∈ Fe, ∃ z ∈ I, triVerts D R = {p, o, z} := fun R hR => by
        obtain ⟨hRF, hRe⟩ := Finset.mem_filter.mp hR
        obtain ⟨z, hoz, _, hR_oz, _, hRv⟩ := dirTri_third_of_arc hRe
        have heoz : (⟨(o, z), hoz⟩ : Arc D) ∈ usedArcs D F :=
          Finset.mem_biUnion.mpr ⟨R, hRF, mem_triArcs.mpr hR_oz⟩
        have hzI : z ∈ I := by
          rcases hall_arcs _ heoz with ⟨hoP, _⟩ | ⟨_, hzI⟩ | ⟨hoI, _⟩
          · exact (Finset.disjoint_left.mp hPO hoP hoO).elim
          · exact hzI
          · exact (Finset.disjoint_left.mp hOI hoO hoI).elim
        exact ⟨z, hzI, hRv⟩
      let img := Fe.attach.image fun R => (hthird R.1 R.2).choose
      have himg_sub : img ⊆ I := Finset.image_subset_iff.mpr fun R _ => (hthird R.1 R.2).choose_spec.1
      have hinj : Function.Injective (fun R : {R // R ∈ Fe} => (hthird R.1 R.2).choose) := fun R₁ R₂ heq => by
        dsimp only at heq
        have h1 := (hthird R₁.1 R₁.2).choose_spec.2
        have h2 := (hthird R₂.1 R₂.2).choose_spec.2
        exact Subtype.ext (dirTri_eq_of_triVerts_eq hOr (h1.trans (heq ▸ h2.symm)))
      have himg_eq : img = I := Finset.eq_of_subset_of_card_le himg_sub (by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hFe3, hIc])
      have hi_img : i ∈ img := himg_eq.symm ▸ hiI
      obtain ⟨R, _, hRi⟩ := Finset.mem_image.mp hi_img
      have hRT : R.1 = T := dirTri_eq_of_triVerts_eq hOr ((hthird R.1 R.2).choose_spec.2.trans (by rw [hRi, hTverts]))
      exact hRT ▸ (Finset.mem_filter.mp R.2).1
  · rintro ⟨P, O, I, hPc, hOc, hIc, hPO, hOI, hIP, _, hPO_arcs, hOI_arcs, hIP_arcs, hall_arcs, hF_iff⟩
    -- Build canonical bijection `P × O × I ≃ F`.
    let mkB : {p // p ∈ P} × {o // o ∈ O} × {i // i ∈ I} → DirTri D := fun x =>
      mkDirTri D (hPO_arcs x.1.1 x.1.2 x.2.1.1 x.2.1.2).choose
        (hOI_arcs x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2).choose
        (hIP_arcs x.2.2.1 x.2.2.2 x.1.1 x.1.2).choose
    have hmkB_arcs : ∀ x : {p // p ∈ P} × {o // o ∈ O} × {i // i ∈ I},
        triHasArc D (mkB x) ⟨(x.1.1, x.2.1.1), (hPO_arcs x.1.1 x.1.2 x.2.1.1 x.2.1.2).choose⟩ ∧
        triHasArc D (mkB x) ⟨(x.2.1.1, x.2.2.1), (hOI_arcs x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2).choose⟩ ∧
        triHasArc D (mkB x) ⟨(x.2.2.1, x.1.1), (hIP_arcs x.2.2.1 x.2.2.2 x.1.1 x.1.2).choose⟩ := fun x =>
      mkDirTri_has_arcs D _ _ _
    have hmkB_verts : ∀ x : {p // p ∈ P} × {o // o ∈ O} × {i // i ∈ I},
        triVerts D (mkB x) = {x.1.1, x.2.1.1, x.2.2.1} := fun x => by
      dsimp only [mkB, mkDirTri]
      split_ifs <;> ext w <;> simp [triVerts] <;> tauto
    have hmkB_mem : ∀ x, mkB x ∈ F := fun x =>
      (hF_iff (mkB x)).mpr ⟨x.1.1, x.1.2, x.2.1.1, x.2.1.2, x.2.2.1, x.2.2.2, hmkB_verts x⟩
    have hmkB_inj : Function.Injective mkB := fun x y heq => by
      have hv := (hmkB_verts x).symm.trans ((congrArg (triVerts D) heq).trans (hmkB_verts y))
      have hx1 : x.1.1 ∈ ({y.1.1, y.2.1.1, y.2.2.1} : Finset V) := hv ▸ by simp
      have hx2 : x.2.1.1 ∈ ({y.1.1, y.2.1.1, y.2.2.1} : Finset V) := hv ▸ by simp
      have hx3 : x.2.2.1 ∈ ({y.1.1, y.2.1.1, y.2.2.1} : Finset V) := hv ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1 hx2 hx3
      have h1 : x.1.1 = y.1.1 := by
        rcases hx1 with h | h | h
        · exact h
        · exact (Finset.disjoint_left.mp hPO x.1.2 (h ▸ y.2.1.2)).elim
        · exact (Finset.disjoint_left.mp hIP (h ▸ y.2.2.2) x.1.2).elim
      have h2 : x.2.1.1 = y.2.1.1 := by
        rcases hx2 with h | h | h
        · exact (Finset.disjoint_left.mp hPO (h ▸ y.1.2) x.2.1.2).elim
        · exact h
        · exact (Finset.disjoint_left.mp hOI x.2.1.2 (h ▸ y.2.2.2)).elim
      have h3 : x.2.2.1 = y.2.2.1 := by
        rcases hx3 with h | h | h
        · exact (Finset.disjoint_left.mp hIP x.2.2.2 (h ▸ y.1.2)).elim
        · exact (Finset.disjoint_left.mp hOI (h ▸ y.2.1.2) x.2.2.2).elim
        · exact h
      exact Prod.ext (Subtype.ext h1) (Prod.ext (Subtype.ext h2) (Subtype.ext h3))
    have hF_eq_img : F = Finset.univ.image mkB := by
      ext T; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hTF
        obtain ⟨p, hp, o, ho, i, hi, hTv⟩ := (hF_iff T).mp hTF
        exact ⟨(⟨p, hp⟩, ⟨o, ho⟩, ⟨i, hi⟩), dirTri_eq_of_triVerts_eq hOr ((hmkB_verts _).trans hTv.symm)⟩
      · rintro ⟨x, rfl⟩; exact hmkB_mem x
    have hF27 : F.card = 27 := by
      rw [hF_eq_img, Finset.card_image_of_injective _ hmkB_inj, Finset.card_univ,
        Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
        hPc, hOc, hIc]
    have hreg : SelectedExactThreeReg D F := fun e he => by
      rcases hall_arcs e he with ⟨h1P, h2O⟩ | ⟨h1O, h2I⟩ | ⟨h1I, h2P⟩
      · have hfilt : F.filter (fun T => triHasArc D T e) =
            Finset.univ.image fun i : {i // i ∈ I} => mkB (⟨e.1.1, h1P⟩, ⟨e.1.2, h2O⟩, i) := by
          ext T; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hTF, hTe⟩
            obtain ⟨p, hp, o, ho, i, hi, hTv⟩ := (hF_iff T).mp hTF
            have hTeq : T = mkB (⟨p, hp⟩, ⟨o, ho⟩, ⟨i, hi⟩) :=
              dirTri_eq_of_triVerts_eq hOr (hTv.trans (hmkB_verts (⟨p, hp⟩, ⟨o, ho⟩, ⟨i, hi⟩)).symm)
            have he1_in : e.1.1 ∈ triVerts D T := by
              rcases T with ⟨⟨a, b, c⟩, _⟩; dsimp only [triHasArc] at hTe
              rcases hTe with h | h | h <;> rw [h] <;> simp [triVerts]
            have he2_in : e.1.2 ∈ triVerts D T := by
              rcases T with ⟨⟨a, b, c⟩, _⟩; dsimp only [triHasArc] at hTe
              rcases hTe with h | h | h <;> rw [h] <;> simp [triVerts]
            rw [hTv] at he1_in he2_in
            simp only [Finset.mem_insert, Finset.mem_singleton] at he1_in he2_in
            have hp_eq : p = e.1.1 := by
              rcases he1_in with h | h | h
              · exact h.symm
              · exact (Finset.disjoint_left.mp hPO h1P (h ▸ ho)).elim
              · exact (Finset.disjoint_left.mp hIP (h ▸ hi) h1P).elim
            have ho_eq : o = e.1.2 := by
              rcases he2_in with h | h | h
              · exact (Finset.disjoint_left.mp hPO (h ▸ hp) h2O).elim
              · exact h.symm
              · exact (Finset.disjoint_left.mp hOI h2O (h ▸ hi)).elim
            refine ⟨⟨i, hi⟩, ?_⟩
            rw [hTeq]; congr 1; exact Prod.ext (Subtype.ext hp_eq.symm) (Prod.ext (Subtype.ext ho_eq.symm) rfl)
          · rintro ⟨i, rfl⟩
            refine ⟨hmkB_mem _, ?_⟩
            have h1 := (hmkB_arcs (⟨e.1.1, h1P⟩, ⟨e.1.2, h2O⟩, i)).1
            have heq : (⟨(e.1.1, e.1.2), (hPO_arcs e.1.1 h1P e.1.2 h2O).choose⟩ : Arc D) = e := Subtype.ext rfl
            exact (congrArg (triHasArc D (mkB (⟨e.1.1, h1P⟩, ⟨e.1.2, h2O⟩, i))) heq).mp h1
        rw [hfilt, Finset.card_image_of_injective _ (fun i₁ i₂ h => by
          have := hmkB_inj h; exact congrArg (fun z => z.2.2) this), Finset.card_univ, Fintype.card_coe, hIc]
      · have hfilt : F.filter (fun T => triHasArc D T e) =
            Finset.univ.image fun p : {p // p ∈ P} => mkB (p, ⟨e.1.1, h1O⟩, ⟨e.1.2, h2I⟩) := by
          ext T; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hTF, hTe⟩
            obtain ⟨p, hp, o, ho, i, hi, hTv⟩ := (hF_iff T).mp hTF
            have hTeq : T = mkB (⟨p, hp⟩, ⟨o, ho⟩, ⟨i, hi⟩) :=
              dirTri_eq_of_triVerts_eq hOr (hTv.trans (hmkB_verts (⟨p, hp⟩, ⟨o, ho⟩, ⟨i, hi⟩)).symm)
            have he1_in : e.1.1 ∈ triVerts D T := by
              rcases T with ⟨⟨a, b, c⟩, _⟩; dsimp only [triHasArc] at hTe
              rcases hTe with h | h | h <;> rw [h] <;> simp [triVerts]
            have he2_in : e.1.2 ∈ triVerts D T := by
              rcases T with ⟨⟨a, b, c⟩, _⟩; dsimp only [triHasArc] at hTe
              rcases hTe with h | h | h <;> rw [h] <;> simp [triVerts]
            rw [hTv] at he1_in he2_in
            simp only [Finset.mem_insert, Finset.mem_singleton] at he1_in he2_in
            have ho_eq : o = e.1.1 := by
              rcases he1_in with h | h | h
              · exact (Finset.disjoint_left.mp hPO (h ▸ hp) h1O).elim
              · exact h.symm
              · exact (Finset.disjoint_left.mp hOI h1O (h ▸ hi)).elim
            have hi_eq : i = e.1.2 := by
              rcases he2_in with h | h | h
              · exact (Finset.disjoint_left.mp hIP h2I (h ▸ hp)).elim
              · exact (Finset.disjoint_left.mp hOI (h ▸ ho) h2I).elim
              · exact h.symm
            refine ⟨⟨p, hp⟩, ?_⟩
            rw [hTeq]; congr 1; exact Prod.ext rfl (Prod.ext (Subtype.ext ho_eq.symm) (Subtype.ext hi_eq.symm))
          · rintro ⟨p, rfl⟩
            refine ⟨hmkB_mem _, ?_⟩
            have h2 := (hmkB_arcs (p, ⟨e.1.1, h1O⟩, ⟨e.1.2, h2I⟩)).2.1
            have heq : (⟨(e.1.1, e.1.2), (hOI_arcs e.1.1 h1O e.1.2 h2I).choose⟩ : Arc D) = e := Subtype.ext rfl
            exact (congrArg (triHasArc D (mkB (p, ⟨e.1.1, h1O⟩, ⟨e.1.2, h2I⟩))) heq).mp h2
        rw [hfilt, Finset.card_image_of_injective _ (fun p₁ p₂ h => by
          have := hmkB_inj h; exact congrArg Prod.fst this), Finset.card_univ, Fintype.card_coe, hPc]
      · have hfilt : F.filter (fun T => triHasArc D T e) =
            Finset.univ.image fun o : {o // o ∈ O} => mkB (⟨e.1.2, h2P⟩, o, ⟨e.1.1, h1I⟩) := by
          ext T; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hTF, hTe⟩
            obtain ⟨p, hp, o, ho, i, hi, hTv⟩ := (hF_iff T).mp hTF
            have hTeq : T = mkB (⟨p, hp⟩, ⟨o, ho⟩, ⟨i, hi⟩) :=
              dirTri_eq_of_triVerts_eq hOr (hTv.trans (hmkB_verts (⟨p, hp⟩, ⟨o, ho⟩, ⟨i, hi⟩)).symm)
            have he1_in : e.1.1 ∈ triVerts D T := by
              rcases T with ⟨⟨a, b, c⟩, _⟩; dsimp only [triHasArc] at hTe
              rcases hTe with h | h | h <;> rw [h] <;> simp [triVerts]
            have he2_in : e.1.2 ∈ triVerts D T := by
              rcases T with ⟨⟨a, b, c⟩, _⟩; dsimp only [triHasArc] at hTe
              rcases hTe with h | h | h <;> rw [h] <;> simp [triVerts]
            rw [hTv] at he1_in he2_in
            simp only [Finset.mem_insert, Finset.mem_singleton] at he1_in he2_in
            have hi_eq : i = e.1.1 := by
              rcases he1_in with h | h | h
              · exact (Finset.disjoint_left.mp hIP h1I (h ▸ hp)).elim
              · exact (Finset.disjoint_left.mp hOI (h ▸ ho) h1I).elim
              · exact h.symm
            have hp_eq : p = e.1.2 := by
              rcases he2_in with h | h | h
              · exact h.symm
              · exact (Finset.disjoint_left.mp hPO h2P (h ▸ ho)).elim
              · exact (Finset.disjoint_left.mp hIP (h ▸ hi) h2P).elim
            refine ⟨⟨o, ho⟩, ?_⟩
            rw [hTeq]; congr 1; exact Prod.ext (Subtype.ext hp_eq.symm) (Prod.ext rfl (Subtype.ext hi_eq.symm))
          · rintro ⟨o, rfl⟩
            refine ⟨hmkB_mem _, ?_⟩
            have h3 := (hmkB_arcs (⟨e.1.2, h2P⟩, o, ⟨e.1.1, h1I⟩)).2.2
            have heq : (⟨(e.1.1, e.1.2), (hIP_arcs e.1.1 h1I e.1.2 h2P).choose⟩ : Arc D) = e := Subtype.ext rfl
            exact (congrArg (triHasArc D (mkB (⟨e.1.2, h2P⟩, o, ⟨e.1.1, h1I⟩))) heq).mp h3
        rw [hfilt, Finset.card_image_of_injective _ (fun o₁ o₂ h => by
          have := hmkB_inj h; exact congrArg (fun z => z.2.1) this), Finset.card_univ, Fintype.card_coe, hOc]
    exact ⟨hreg, hF27⟩

/-- **Exact Parameters of the 27-Row Blowup (`blowup27_nu_tau_all_inactive`, Astra #127 §7.1):**
Every complete 3-part cyclic blowup `P → O → I → P` (`|P| = |O| = |I| = 3`) satisfies
`ν(F) = τ(F) = 9`, and EVERY maximum packing is entirely inactive (`A = 0, D = 9`). -/
theorem blowup27_nu_tau_all_inactive {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hb : IsCyclicThreeBlowup27 D F) :
    nuSel D F = 9 ∧ tauSel D F = 9 ∧
    ∀ M : Finset (DirTri D), IsTriPacking D F M → M.card = 9 →
      activeCenters D F M = ∅ ∧ inactiveCenters D F M = M := by
  have hFne : F.Nonempty := by
    obtain ⟨P, O, I, hPc, hOc, hIc, _, _, _, _, hPO_a, hOI_a, hIP_a, _, hF_iff⟩ := hb
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (show 0 < P.card by omega)
    obtain ⟨o, ho⟩ := Finset.card_pos.mp (show 0 < O.card by omega)
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
    let T := mkDirTri D (hPO_a p hp o ho).choose (hOI_a o ho i hi).choose (hIP_a i hi p hp).choose
    refine ⟨T, (hF_iff T).mpr ⟨p, hp, o, ho, i, hi, ?_⟩⟩
    dsimp only [T, mkDirTri]; split_ifs <;> ext w <;> simp [triVerts] <;> tauto
  obtain ⟨hreg, hF27⟩ := (oriented_exactThreeReg_eq_27_iff_blowup hOr hFne).mpr hb
  have harcs27 : (usedArcs D F).card = 27 := (usedArcs_card_eq_card_of_selectedExactThreeReg hreg).trans hF27
  obtain ⟨P, O, I, hPc, hOc, hIc, hPO, hOI, hIP, _, hPO_a, hOI_a, hIP_a, _, hF_iff⟩ := hb
  -- 9-cover: the 9 arcs from `P` to `O`.
  let C₀ : Finset (Arc D) := (P ×ˢ O).attach.image fun x =>
    ⟨(x.1.1, x.1.2), (hPO_a x.1.1 (Finset.mem_product.mp x.2).1 x.1.2 (Finset.mem_product.mp x.2).2).choose⟩
  have hC₀_card : C₀.card ≤ 9 := by
    calc C₀.card ≤ (P ×ˢ O).attach.card := Finset.card_image_le
      _ = (P ×ˢ O).card := Finset.card_attach
      _ = P.card * O.card := Finset.card_product P O
      _ = 9 := by rw [hPc, hOc]
  have hC₀_cov : IsTriCover D F C₀ := fun T hTF => by
    obtain ⟨p, hp, o, ho, i, hi, hTv⟩ := (hF_iff T).mp hTF
    let T' := mkDirTri D (hPO_a p hp o ho).choose (hOI_a o ho i hi).choose (hIP_a i hi p hp).choose
    have hT'_v : triVerts D T' = {p, o, i} := by
      dsimp only [T', mkDirTri]; split_ifs <;> ext w <;> simp [triVerts] <;> tauto
    have hTeq : T = T' := dirTri_eq_of_triVerts_eq hOr (hTv.trans hT'_v.symm)
    have hpo_mem : (⟨(p, o), (hPO_a p hp o ho).choose⟩ : Arc D) ∈ C₀ :=
      Finset.mem_image.mpr ⟨⟨(p, o), Finset.mem_product.mpr ⟨hp, ho⟩⟩, Finset.mem_attach _ _, rfl⟩
    exact ⟨_, hpo_mem, hTeq ▸ (mkDirTri_has_arcs D _ _ _).1⟩
  have htau_le9 : tauSel D F ≤ 9 := (tauSel_le_card hC₀_cov).trans hC₀_card
  -- 9-packing: Latin square `(eP a, eO b, eI (a + b))` for `(a, b) : Fin 3 × Fin 3`.
  let eP : Fin 3 ≃ {p // p ∈ P} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hPc])).symm
  let eO : Fin 3 ≃ {o // o ∈ O} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hOc])).symm
  let eI : Fin 3 ≃ {i // i ∈ I} := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hIc])).symm
  let packRow : Fin 3 × Fin 3 → DirTri D := fun x =>
    mkDirTri D (hPO_a (eP x.1).1 (eP x.1).2 (eO x.2).1 (eO x.2).2).choose
      (hOI_a (eO x.2).1 (eO x.2).2 (eI (x.1 + x.2)).1 (eI (x.1 + x.2)).2).choose
      (hIP_a (eI (x.1 + x.2)).1 (eI (x.1 + x.2)).2 (eP x.1).1 (eP x.1).2).choose
  have hpackRow_verts : ∀ x : Fin 3 × Fin 3,
      triVerts D (packRow x) = {(eP x.1).1, (eO x.2).1, (eI (x.1 + x.2)).1} := fun x => by
    dsimp only [packRow, mkDirTri]; split_ifs <;> ext w <;> simp [triVerts] <;> tauto
  have hpackRow_arcs : ∀ (x : Fin 3 × Fin 3) (e : Arc D), triHasArc D (packRow x) e →
      e.1 = ((eP x.1).1, (eO x.2).1) ∨ e.1 = ((eO x.2).1, (eI (x.1 + x.2)).1) ∨
      e.1 = ((eI (x.1 + x.2)).1, (eP x.1).1) := fun x e he => by
    dsimp only [packRow, mkDirTri, triHasArc] at he
    split_ifs at he <;> rcases he with h | h | h <;> simp [h]
  have hpackRow_disj : ∀ x y : Fin 3 × Fin 3, x ≠ y → Disjoint (triArcs D (packRow x)) (triArcs D (packRow y)) := by
    intro x y hne
    refine Finset.disjoint_left.mpr fun e hex hey => hne ?_
    rcases hpackRow_arcs x e (mem_triArcs.mp hex) with h1 | h1 | h1 <;>
      rcases hpackRow_arcs y e (mem_triArcs.mp hey) with h2 | h2 | h2
    · obtain ⟨hp, ho⟩ := Prod.mk.inj (h1.symm.trans h2)
      exact Prod.ext (eP.injective (Subtype.ext hp)) (eO.injective (Subtype.ext ho))
    · exact (Finset.disjoint_left.mp hPO (eP x.1).2 ((Prod.mk.inj (h1.symm.trans h2)).1 ▸ (eO y.2).2)).elim
    · exact (Finset.disjoint_left.mp hIP ((Prod.mk.inj (h1.symm.trans h2)).1 ▸ (eI (y.1 + y.2)).2) (eP x.1).2).elim
    · exact (Finset.disjoint_left.mp hPO ((Prod.mk.inj (h1.symm.trans h2)).1 ▸ (eP y.1).2) (eO x.2).2).elim
    · obtain ⟨ho, hi⟩ := Prod.mk.inj (h1.symm.trans h2)
      have hb : x.2 = y.2 := eO.injective (Subtype.ext ho)
      have hab : x.1 + x.2 = y.1 + y.2 := eI.injective (Subtype.ext hi)
      rw [hb] at hab
      exact Prod.ext (add_right_cancel hab) hb
    · exact (Finset.disjoint_left.mp hOI (eO x.2).2 ((Prod.mk.inj (h1.symm.trans h2)).1 ▸ (eI (y.1 + y.2)).2)).elim
    · exact (Finset.disjoint_left.mp hIP (eI (x.1 + x.2)).2 ((Prod.mk.inj (h1.symm.trans h2)).1 ▸ (eP y.1).2)).elim
    · exact (Finset.disjoint_left.mp hOI ((Prod.mk.inj (h1.symm.trans h2)).1 ▸ (eO y.2).2) (eI (x.1 + x.2)).2).elim
    · obtain ⟨hi, hp⟩ := Prod.mk.inj (h1.symm.trans h2)
      have ha : x.1 = y.1 := eP.injective (Subtype.ext hp)
      have hab : x.1 + x.2 = y.1 + y.2 := eI.injective (Subtype.ext hi)
      rw [ha] at hab
      exact Prod.ext ha (add_left_cancel hab)
  have hpackRow_inj : Function.Injective packRow := fun x y heq => by
    by_contra hne
    obtain ⟨e, he⟩ := triArcs_nonempty (packRow x)
    exact Finset.disjoint_left.mp (hpackRow_disj x y hne) he (heq ▸ he)
  let M₀ : Finset (DirTri D) := Finset.univ.image packRow
  have hM₀_pack : IsTriPacking D F M₀ := by
    refine ⟨Finset.image_subset_iff.mpr fun x _ => (hF_iff (packRow x)).mpr
      ⟨(eP x.1).1, (eP x.1).2, (eO x.2).1, (eO x.2).2, (eI (x.1 + x.2)).1, (eI (x.1 + x.2)).2, hpackRow_verts x⟩,
      fun t₁ h1 t₂ h2 hne => ?_⟩
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp h2
    exact hpackRow_disj x y (fun h => hne (congrArg packRow h))
  have hM₀_card : M₀.card = 9 := by
    rw [Finset.card_image_of_injective _ hpackRow_inj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have hnu_ge9 : 9 ≤ nuSel D F := hM₀_card ▸ card_le_nuSel hM₀_pack
  have hnu_le_tau := nuSel_le_tauSel D F
  have hnu9 : nuSel D F = 9 := by omega
  have htau9 : tauSel D F = 9 := by omega
  refine ⟨hnu9, htau9, fun M hM hMc => ?_⟩
  have hM_biU : M.biUnion (triArcs D) = usedArcs D F := by
    refine Finset.eq_of_subset_of_card_le (Finset.biUnion_subset_biUnion_of_subset_left _ hM.1) ?_
    rw [harcs27, Finset.card_biUnion (fun t₁ h1 t₂ h2 hne => hM.2 t₁ h1 t₂ h2 hne)]
    rw [Finset.sum_congr rfl fun t _ => triArcs_card t]; simp [hMc]
  have hno_priv : ∀ I ∈ M, privComps D F M I = ∅ := fun I hIM => by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro R hR
    rw [mem_privComps_iff_contacts_eq_singleton hIM] at hR
    obtain ⟨hRFM, hcon⟩ := hR
    have hRneI : R ≠ I := fun h => (Finset.mem_sdiff.mp hRFM).2 (h ▸ hIM)
    have hRsub : triArcs D R ⊆ triArcs D I := fun e heR => by
      have heU : e ∈ M.biUnion (triArcs D) :=
        hM_biU.symm ▸ Finset.mem_biUnion.mpr ⟨R, (Finset.mem_sdiff.mp hRFM).1, heR⟩
      obtain ⟨J, hJM, heJ⟩ := Finset.mem_biUnion.mp heU
      have hJc : J ∈ contacts D M R := mem_contacts.mpr ⟨hJM, Finset.not_disjoint_iff.mpr ⟨e, heR, heJ⟩⟩
      rw [hcon, Finset.mem_singleton] at hJc
      exact hJc ▸ heJ
    have h2arcs : ∃ e₁ ∈ triArcs D R, ∃ e₂ ∈ triArcs D R, e₁ ≠ e₂ := by
      have h3 : (triArcs D R).card = 3 := triArcs_card R
      obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (show 0 < (triArcs D R).card by omega)
      obtain ⟨e₂, he₂⟩ := Finset.card_pos.mp (show 0 < ((triArcs D R).erase e₁).card by
        rw [Finset.card_erase_of_mem he₁, h3]; omega)
      exact ⟨e₁, he₁, e₂, (Finset.mem_erase.mp he₂).2, (Finset.mem_erase.mp he₂).1.symm⟩
    obtain ⟨e₁, h1, e₂, h2, hne⟩ := h2arcs
    exact dirC3_incidence_no_four_cycle D hRneI hne
      (mem_triArcs.mp h1) (mem_triArcs.mp h2) (mem_triArcs.mp (hRsub h1)) (mem_triArcs.mp (hRsub h2))
  have hact_emp : activeCenters D F M = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro I hI
    obtain ⟨hIM, hne⟩ := Finset.mem_filter.mp hI
    rw [hno_priv I hIM] at hne; exact Finset.not_nonempty_empty hne
  have hinact_eq : inactiveCenters D F M = M := by
    ext I; simp only [inactiveCenters, Finset.mem_filter]
    exact ⟨fun h => h.1, fun hIM => ⟨hIM, by rw [hno_priv I hIM]; exact Finset.not_nonempty_empty⟩⟩
  exact ⟨hact_emp, hinact_eq⟩

/-! ### §7.2 The Quadratic-Residue Tournament `QR₁₁` (`ν = 17, τ = 20`, Every Maximum Packing Has `A = 2, D = 15`) -/

/-- Step-set indicator `S = {1, 3, 4, 5, 9} ⊆ ℤ/11` of the quadratic-residue tournament `QR₁₁`. -/
def qr11StepBool (d : Fin 11) : Bool :=
  d == 1 || d == 3 || d == 4 || d == 5 || d == 9

/-- Decidable adjacency boolean of `QR₁₁` on `Fin 11`. -/
def qr11AdjBool (u v : Fin 11) : Bool :=
  qr11StepBool (v - u)

/-- The Paley / quadratic-residue tournament `QR₁₁` on `Fin 11` (55 arcs, 55 triangles, exact-3-regular). -/
def qr11Digraph : Digraph (Fin 11) where
  adj u v := qr11AdjBool u v = true
  loopless u h := by revert u h; decide

private def qr11Steps : Fin 5 → Fin 11 := ![1, 3, 4, 5, 9]

private def qr11StepIdx (d : Fin 11) : Fin 5 :=
  if d == 1 then 0 else if d == 3 then 1 else if d == 4 then 2 else if d == 5 then 3 else 4

private lemma qr11_oriented : qr11Digraph.IsOriented := by
  intro u v h1 h2
  change qr11AdjBool u v = true at h1
  change qr11AdjBool v u = true at h2
  revert u v h1 h2; decide

private lemma qr11_tournament : ∀ u v : Fin 11, u ≠ v →
    qr11Digraph.adj u v ∨ qr11Digraph.adj v u := by
  intro u v hne; change qr11AdjBool u v = true ∨ qr11AdjBool v u = true
  revert u v hne; decide

private lemma qr11Steps_valid : ∀ k : Fin 5,
    qr11StepBool (qr11Steps k) = true ∧ qr11StepBool (9 * qr11Steps k) = true ∧
    qr11Steps k ≠ 0 ∧ qr11Steps k ≠ 9 * qr11Steps k := by decide

private lemma qr11Steps_idx : ∀ d : Fin 11, qr11StepBool d = true → qr11Steps (qr11StepIdx d) = d := by decide

private lemma qr11Steps_inj : Function.Injective qr11Steps := by decide

private lemma qr11_step_mul5 : ∀ d : Fin 11, qr11StepBool d = true →
    qr11StepBool (5 * d) = true ∧ 9 * (5 * d) = d ∧ 5 * d ≠ d := by decide

private lemma qr11_step_triple_eq : ∀ d1 d2 : Fin 11,
    qr11StepBool d1 = true → qr11StepBool d2 = true → qr11StepBool (-(d1 + d2)) = true →
    d1 = d2 ∨ d2 = -(d1 + d2) ∨ -(d1 + d2) = d1 := by decide

private lemma qr11_step_no_flip : ∀ k m : Fin 5,
    qr11Steps k = 9 * qr11Steps m → qr11Steps m ≠ qr11Steps k ∧ qr11Steps m ≠ 9 * qr11Steps k := by decide

private lemma qr11_step_cases : ∀ d : Fin 11, qr11StepBool d = true →
    d = 1 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 9 := by decide

private lemma fin11_arith :
    (∀ x d : Fin 11, (x + d) - x = d) ∧
    (∀ x d : Fin 11, (x + 2 * d) - (x + d) = d) ∧
    (∀ x d : Fin 11, x - (x + 2 * d) = 9 * d) ∧
    (∀ x d : Fin 11, x - d + d = x) ∧
    (∀ u v : Fin 11, u + (v - u) = v) ∧
    (∀ u v : Fin 11, u - (v - u) + 2 * (v - u) = v) ∧
    (∀ u d : Fin 11, u + d - d = u) ∧
    (∀ x y : Fin 11, x - (x + y) = -y) ∧
    (∀ x d : Fin 11, x + d + d = x + 2 * d) ∧
    (∀ x d : Fin 11, x = x - d → d = 0) :=
  ⟨by decide, by decide, by decide, by decide, by decide,
   by decide, by decide, by decide, by decide, by decide⟩

private lemma fin11_add_assoc (a b c : Fin 11) : a + b + c = a + (b + c) :=
  Fin.ext (by simp [Fin.val_add, Nat.add_mod, add_assoc])

private lemma fin11_back_step (u v d : Fin 11) (h : v - u = 9 * d) : v + 2 * d = u := by
  have h0 : ∀ x d' : Fin 11, x + 9 * d' + 2 * d' = x := by decide
  have hv : v = u + 9 * d := by rw [← h]; exact (fin11_arith.2.2.2.2.1 u v).symm
  rw [hv]; exact h0 u d

private noncomputable def mkQR11Tri (a b c : Fin 11)
    (h1 : qr11AdjBool a b = true) (h2 : qr11AdjBool b c = true) (h3 : qr11AdjBool c a = true) :
    DirTri qr11Digraph :=
  mkTri qr11Digraph (show qr11Digraph.adj a b from h1)
    (show qr11Digraph.adj b c from h2) (show qr11Digraph.adj c a from h3)

private noncomputable def qr11Row (p : Fin 11 × Fin 5) : DirTri qr11Digraph :=
  mkQR11Tri p.1 (p.1 + qr11Steps p.2) (p.1 + 2 * qr11Steps p.2)
    (by dsimp only [qr11AdjBool]; rw [fin11_arith.1]; exact (qr11Steps_valid p.2).1)
    (by dsimp only [qr11AdjBool]; rw [fin11_arith.2.1]; exact (qr11Steps_valid p.2).1)
    (by dsimp only [qr11AdjBool]; rw [fin11_arith.2.2.1]; exact (qr11Steps_valid p.2).2.1)

private def qr11HasArcBool (p : Fin 11 × Fin 5) (a : Fin 11 × Fin 11) : Bool :=
  let d := qr11Steps p.2
  (a == (p.1, p.1 + d)) || (a == (p.1 + d, p.1 + 2 * d)) || (a == (p.1 + 2 * d, p.1))

private lemma qr11Row_arcs_iff (p : Fin 11 × Fin 5) (e : Arc qr11Digraph) :
    triHasArc qr11Digraph (qr11Row p) e ↔
      e.1 = (p.1, p.1 + qr11Steps p.2) ∨
      e.1 = (p.1 + qr11Steps p.2, p.1 + 2 * qr11Steps p.2) ∨
      e.1 = (p.1 + 2 * qr11Steps p.2, p.1) := by
  dsimp only [qr11Row, mkQR11Tri]
  exact triHasArc_mkTri _ _ _ e

private lemma qr11Row_hasArcBool_iff (p : Fin 11 × Fin 5) (e : Arc qr11Digraph) :
    triHasArc qr11Digraph (qr11Row p) e ↔ qr11HasArcBool p e.1 = true := by
  rw [qr11Row_arcs_iff]
  dsimp only [qr11HasArcBool]
  simp only [Bool.or_eq_true, beq_iff_eq, or_assoc]

private lemma qr11Row_arc_step_iff (p : Fin 11 × Fin 5) (e : Arc qr11Digraph) :
    triHasArc qr11Digraph (qr11Row p) e ↔
      (e.1.2 - e.1.1 = qr11Steps p.2 ∧ (p.1 = e.1.1 ∨ p.1 = e.1.1 - qr11Steps p.2)) ∨
      (e.1.2 - e.1.1 = 9 * qr11Steps p.2 ∧ p.1 = e.1.2) := by
  rw [qr11Row_arcs_iff]
  rcases e with ⟨⟨u, v⟩, huv⟩
  dsimp only
  constructor
  · rintro (h | h | h)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inl ⟨fin11_arith.1 _ _, Or.inl rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inl ⟨fin11_arith.2.1 _ _, Or.inr (fin11_arith.2.2.2.2.2.2.1 _ _).symm⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inr ⟨fin11_arith.2.2.1 _ _, rfl⟩
  · rintro (⟨hd, hx | hx⟩ | ⟨hd, hx⟩)
    · left; refine Prod.ext hx.symm ?_; rw [hx, ← hd]; exact (fin11_arith.2.2.2.2.1 u v).symm
    · right; left; refine Prod.ext ?_ ?_
      · rw [hx]; exact (fin11_arith.2.2.2.1 u _).symm
      · rw [hx, ← hd]; exact (fin11_arith.2.2.2.2.2.1 u v).symm
    · right; right; refine Prod.ext ?_ hx.symm
      rw [hx]; exact (fin11_back_step u v _ hd).symm

private lemma qr11Row_bijective : Function.Bijective qr11Row := by
  constructor
  · intro p q heq
    have he1 : triHasArc qr11Digraph (qr11Row q)
        ⟨(p.1, p.1 + qr11Steps p.2), by dsimp only [qr11Digraph, qr11AdjBool]; rw [fin11_arith.1]; exact (qr11Steps_valid p.2).1⟩ :=
      heq ▸ (qr11Row_arcs_iff p _).mpr (Or.inl rfl)
    have he3 : triHasArc qr11Digraph (qr11Row q)
        ⟨(p.1 + 2 * qr11Steps p.2, p.1), by dsimp only [qr11Digraph, qr11AdjBool]; rw [fin11_arith.2.2.1]; exact (qr11Steps_valid p.2).2.1⟩ :=
      heq ▸ (qr11Row_arcs_iff p _).mpr (Or.inr (Or.inr rfl))
    rw [qr11Row_arc_step_iff] at he1 he3
    dsimp only at he1 he3
    rw [fin11_arith.1] at he1
    rw [fin11_arith.2.2.1] at he3
    rcases he3 with ⟨h3, _⟩ | ⟨h3, hx⟩
    · exfalso
      have hnf := qr11_step_no_flip q.2 p.2 h3.symm
      rcases he1 with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hnf.1 h1
      · exact hnf.2 h1
    · have hk : p.2 = q.2 := by
        have h9inv : ∀ a b : Fin 5, 9 * qr11Steps a = 9 * qr11Steps b → a = b := by decide
        exact h9inv p.2 q.2 h3
      exact Prod.ext hx.symm hk
  · intro T
    rcases T with ⟨⟨a, b, c⟩, hab, hbc, hca, hlt1, hlt2⟩
    let d1 := b - a; let d2 := c - b; let d3 := a - c
    have hb_eq : b = a + d1 := (fin11_arith.2.2.2.2.1 a b).symm
    have hc_eq : c = b + d2 := (fin11_arith.2.2.2.2.1 b c).symm
    have ha_eq : a = c + d3 := (fin11_arith.2.2.2.2.1 c a).symm
    have hd3 : d3 = -(d1 + d2) := by
      dsimp only [d3]
      rw [hc_eq, hb_eq, fin11_add_assoc]
      exact fin11_arith.2.2.2.2.2.2.2.1 a (d1 + d2)
    have h1 : qr11StepBool d1 = true := hab
    have h2 : qr11StepBool d2 = true := hbc
    have h3 : qr11StepBool (-(d1 + d2)) = true := hd3 ▸ hca
    have hne_ab_bc : (⟨(a, b), hab⟩ : Arc qr11Digraph) ≠ ⟨(b, c), hbc⟩ := fun h =>
      qr11Digraph.loopless a ((congrArg (qr11Digraph.adj a) (congrArg (fun x : Arc qr11Digraph => x.1.1) h)).mpr hab)
    have hne_bc_ca : (⟨(b, c), hbc⟩ : Arc qr11Digraph) ≠ ⟨(c, a), hca⟩ := fun h =>
      qr11Digraph.loopless b ((congrArg (qr11Digraph.adj b) (congrArg (fun x : Arc qr11Digraph => x.1.1) h)).mpr hbc)
    have hne_ca_ab : (⟨(c, a), hca⟩ : Arc qr11Digraph) ≠ ⟨(a, b), hab⟩ := fun h =>
      qr11Digraph.loopless c ((congrArg (qr11Digraph.adj c) (congrArg (fun x : Arc qr11Digraph => x.1.1) h)).mpr hca)
    rcases qr11_step_triple_eq d1 d2 h1 h2 h3 with h12 | h23 | h31
    · let k := qr11StepIdx d1
      have hk : qr11Steps k = d1 := qr11Steps_idx d1 h1
      have hc2 : c = a + 2 * d1 := by rw [hc_eq, hb_eq, ← h12]; exact fin11_arith.2.2.2.2.2.2.2.2.1 a d1
      refine ⟨(a, k), dirTri_unique_of_two_arcs_general hne_ab_bc
        ((qr11Row_arcs_iff (a, k) _).mpr (Or.inl (Prod.ext rfl (by dsimp only; rw [hk]; exact hb_eq))))
        ((qr11Row_arcs_iff (a, k) _).mpr (Or.inr (Or.inl (Prod.ext (by dsimp only; rw [hk]; exact hb_eq)
          (by dsimp only; rw [hk]; exact hc2)))))
        (Or.inl rfl) (Or.inr (Or.inl rfl))⟩
    · let k := qr11StepIdx d2
      have hk : qr11Steps k = d2 := qr11Steps_idx d2 h2
      rw [← hd3] at h23
      have ha2 : a = b + 2 * d2 := by rw [ha_eq, hc_eq, ← h23]; exact fin11_arith.2.2.2.2.2.2.2.2.1 b d2
      refine ⟨(b, k), dirTri_unique_of_two_arcs_general hne_bc_ca
        ((qr11Row_arcs_iff (b, k) _).mpr (Or.inl (Prod.ext rfl (by dsimp only; rw [hk]; exact hc_eq))))
        ((qr11Row_arcs_iff (b, k) _).mpr (Or.inr (Or.inl (Prod.ext (by dsimp only; rw [hk]; exact hc_eq)
          (by dsimp only; rw [hk]; exact ha2)))))
        (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))⟩
    · let k := qr11StepIdx d1
      have hk : qr11Steps k = d1 := qr11Steps_idx d1 h1
      rw [← hd3] at h31
      have ha1 : a = c + d1 := by rw [ha_eq, h31]
      have hb2 : b = c + 2 * d1 := by rw [hb_eq, ha1]; exact fin11_arith.2.2.2.2.2.2.2.2.1 c d1
      refine ⟨(c, k), dirTri_unique_of_two_arcs_general hne_ca_ab
        ((qr11Row_arcs_iff (c, k) _).mpr (Or.inl (Prod.ext rfl (by dsimp only; rw [hk]; exact ha1))))
        ((qr11Row_arcs_iff (c, k) _).mpr (Or.inr (Or.inl (Prod.ext (by dsimp only; rw [hk]; exact ha1)
          (by dsimp only; rw [hk]; exact hb2)))))
        (Or.inr (Or.inr rfl)) (Or.inl rfl)⟩

private lemma qr11_card_arc : Fintype.card (Arc qr11Digraph) = 55 := by
  have h1 : Fintype.card (Arc qr11Digraph) =
      (Finset.univ.filter fun p : Fin 11 × Fin 11 => qr11AdjBool p.1 p.2 = true).card := by
    rw [Fintype.card_subtype]
    exact congrArg Finset.card (by ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rfl)
  rw [h1]; decide

private lemma qr11_card_tri : Fintype.card (DirTri qr11Digraph) = 55 := by
  rw [← Fintype.card_of_bijective qr11Row_bijective, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma qr11_exactThreeReg : ExactThreeReg qr11Digraph := fun e => by
  right
  let u := e.1.1; let v := e.1.2; let d := v - u
  have hd_step : qr11StepBool d = true := e.2
  obtain ⟨h5_step, h95, h5_ne⟩ := qr11_step_mul5 d hd_step
  let k1 := qr11StepIdx d
  let k2 := qr11StepIdx (5 * d)
  have hk1 : qr11Steps k1 = d := qr11Steps_idx d hd_step
  have hk2 : qr11Steps k2 = 5 * d := qr11Steps_idx (5 * d) h5_step
  have hk12 : k1 ≠ k2 := fun h => h5_ne (by rw [← hk2, ← h, hk1])
  have hd_ne0 : d ≠ 0 := hk1 ▸ (qr11Steps_valid k1).2.2.1
  have himg : ({(u, k1), (u - d, k1), (v, k2)} : Finset (Fin 11 × Fin 5)).image qr11Row =
      trisContaining qr11Digraph e := by
    ext T; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton, mem_trisContaining]
    constructor
    · rintro ⟨p, rfl | rfl | rfl, rfl⟩
      · exact (qr11Row_arc_step_iff _ e).mpr (Or.inl ⟨hk1.symm, Or.inl rfl⟩)
      · exact (qr11Row_arc_step_iff _ e).mpr (Or.inl ⟨hk1.symm, Or.inr (by dsimp only; rw [hk1])⟩)
      · exact (qr11Row_arc_step_iff _ e).mpr (Or.inr ⟨by dsimp only; rw [hk2, h95], rfl⟩)
    · intro hTe
      obtain ⟨p, rfl⟩ := qr11Row_bijective.2 T
      refine ⟨p, ?_, rfl⟩
      rw [qr11Row_arc_step_iff] at hTe
      rcases hTe with ⟨hstep, hx | hx⟩ | ⟨hstep, hx⟩
      · have hpk : p.2 = k1 := qr11Steps_inj (hstep.symm.trans hk1.symm)
        exact Or.inl (Prod.ext hx hpk)
      · have hpk : p.2 = k1 := qr11Steps_inj (hstep.symm.trans hk1.symm)
        exact Or.inr (Or.inl (Prod.ext (by rw [hx, hpk, hk1]) hpk))
      · have hpk : p.2 = k2 := by
          have h9inv : ∀ a b : Fin 5, 9 * qr11Steps a = 9 * qr11Steps b → a = b := by decide
          exact h9inv p.2 k2 (by rw [← hstep, hk2, h95])
        exact Or.inr (Or.inr (Prod.ext hx hpk))
  rw [← himg, Finset.card_image_of_injective _ qr11Row_bijective.1,
    Finset.card_insert_of_notMem, Finset.card_pair]
  · intro h; exact hk12 (Prod.mk.inj h).2
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h => hd_ne0 (fin11_arith.2.2.2.2.2.2.2.2.2 u d (Prod.mk.inj h).1),
           fun h => hk12 (Prod.mk.inj h).2⟩

private lemma qr11_balanced_remainder {M : Finset (DirTri qr11Digraph)}
    (hM : IsTriPacking qr11Digraph Finset.univ M) :
    let R := Finset.univ \ M.biUnion (triArcs qr11Digraph)
    R.card + 3 * M.card = 55 ∧
    ∀ v : Fin 11, (R.filter fun e => e.1.1 = v).card = (R.filter fun e => e.1.2 = v).card := by
  intro R
  have hU_card : (M.biUnion (triArcs qr11Digraph)).card = 3 * M.card := by
    rw [Finset.card_biUnion (fun t₁ h1 t₂ h2 hne => hM.2 t₁ h1 t₂ h2 hne)]
    rw [Finset.sum_congr rfl fun t _ => triArcs_card t]; simp [mul_comm]
  have hR_card : R.card + 3 * M.card = 55 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (M.biUnion (triArcs qr11Digraph)))
    rw [hU_card, Finset.card_univ, qr11_card_arc] at h1; exact h1
  refine ⟨hR_card, fun v => ?_⟩
  have huniv_out : ((Finset.univ : Finset (Arc qr11Digraph)).filter fun e => e.1.1 = v).card = 5 := by
    have himg : (((Finset.univ : Finset (Arc qr11Digraph)).filter fun e => e.1.1 = v).image fun e => e.1.2) =
        Finset.univ.filter fun w : Fin 11 => qr11AdjBool v w = true := by
      ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨e, h1, h2⟩ => h1 ▸ h2 ▸ e.2, fun h => ⟨⟨(v, w), h⟩, rfl, rfl⟩⟩
    have hc : (((Finset.univ : Finset (Arc qr11Digraph)).filter fun e => e.1.1 = v).image fun e => e.1.2).card =
        ((Finset.univ : Finset (Arc qr11Digraph)).filter fun e => e.1.1 = v).card :=
      Finset.card_image_of_injOn fun a ha b hb h =>
        Subtype.ext (Prod.ext ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) h)
    rw [← hc, himg]
    exact (by decide : ∀ u : Fin 11, (Finset.univ.filter fun w : Fin 11 => qr11AdjBool u w = true).card = 5) v
  have huniv_in : ((Finset.univ : Finset (Arc qr11Digraph)).filter fun e => e.1.2 = v).card = 5 := by
    have himg : (((Finset.univ : Finset (Arc qr11Digraph)).filter fun e => e.1.2 = v).image fun e => e.1.1) =
        Finset.univ.filter fun w : Fin 11 => qr11AdjBool w v = true := by
      ext w; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨e, h1, h2⟩ => h1 ▸ h2 ▸ e.2, fun h => ⟨⟨(w, v), h⟩, rfl, rfl⟩⟩
    have hc : (((Finset.univ : Finset (Arc qr11Digraph)).filter fun e => e.1.2 = v).image fun e => e.1.1).card =
        ((Finset.univ : Finset (Arc qr11Digraph)).filter fun e => e.1.2 = v).card :=
      Finset.card_image_of_injOn fun a ha b hb h =>
        Subtype.ext (Prod.ext h ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm))
    rw [← hc, himg]
    exact (by decide : ∀ u : Fin 11, (Finset.univ.filter fun w : Fin 11 => qr11AdjBool w u = true).card = 5) v
  have hM_bal : ((M.biUnion (triArcs qr11Digraph)).filter fun e => e.1.1 = v).card =
      ((M.biUnion (triArcs qr11Digraph)).filter fun e => e.1.2 = v).card := by
    have hf1 : (M.biUnion (triArcs qr11Digraph)).filter (fun e => e.1.1 = v) =
        M.biUnion fun T => (triArcs qr11Digraph T).filter fun e => e.1.1 = v := by
      ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨⟨T, hTM, heT⟩, h1⟩ => ⟨T, hTM, heT, h1⟩, fun ⟨T, hTM, heT, h1⟩ => ⟨⟨T, hTM, heT⟩, h1⟩⟩
    have hf2 : (M.biUnion (triArcs qr11Digraph)).filter (fun e => e.1.2 = v) =
        M.biUnion fun T => (triArcs qr11Digraph T).filter fun e => e.1.2 = v := by
      ext e; simp only [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨fun ⟨⟨T, hTM, heT⟩, h2⟩ => ⟨T, hTM, heT, h2⟩, fun ⟨T, hTM, heT, h2⟩ => ⟨⟨T, hTM, heT⟩, h2⟩⟩
    rw [hf1, hf2,
      Finset.card_biUnion (fun t₁ h1 t₂ h2 hne =>
        (hM.2 t₁ h1 t₂ h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
      Finset.card_biUnion (fun t₁ h1 t₂ h2 hne =>
        (hM.2 t₁ h1 t₂ h2 hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [card_triArcs_out_eq_ite, card_triArcs_in_eq_ite]
  have hsplit_out : (R.filter fun e => e.1.1 = v).card +
      ((M.biUnion (triArcs qr11Digraph)).filter fun e => e.1.1 = v).card = 5 := by
    have hd : Disjoint (R.filter fun e => e.1.1 = v)
        ((M.biUnion (triArcs qr11Digraph)).filter fun e => e.1.1 = v) :=
      Finset.disjoint_left.mpr fun e h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    have hu : (R.filter fun e => e.1.1 = v) ∪ ((M.biUnion (triArcs qr11Digraph)).filter fun e => e.1.1 = v) =
        (Finset.univ : Finset (Arc qr11Digraph)).filter fun e => e.1.1 = v := by
      ext e; simp only [R, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hm : e ∈ M.biUnion (triArcs qr11Digraph) <;> simp [hm]
    rw [← Finset.card_union_of_disjoint hd, hu, huniv_out]
  have hsplit_in : (R.filter fun e => e.1.2 = v).card +
      ((M.biUnion (triArcs qr11Digraph)).filter fun e => e.1.2 = v).card = 5 := by
    have hd : Disjoint (R.filter fun e => e.1.2 = v)
        ((M.biUnion (triArcs qr11Digraph)).filter fun e => e.1.2 = v) :=
      Finset.disjoint_left.mpr fun e h1 h2 =>
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
    have hu : (R.filter fun e => e.1.2 = v) ∪ ((M.biUnion (triArcs qr11Digraph)).filter fun e => e.1.2 = v) =
        (Finset.univ : Finset (Arc qr11Digraph)).filter fun e => e.1.2 = v := by
      ext e; simp only [R, Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and]
      by_cases hm : e ∈ M.biUnion (triArcs qr11Digraph) <;> simp [hm]
    rw [← Finset.card_union_of_disjoint hd, hu, huniv_in]
  omega

private def qr11Pack17List : List (Fin 11 × Fin 5) :=
  [(0,0), (7,2), (9,0), (7,3), (5,3), (6,3), (8,1), (2,0), (9,1),
   (8,4), (7,0), (7,1), (9,2), (2,1), (5,4), (1,4), (6,2)]

private def qr11DisjBool (p q : Fin 11 × Fin 5) : Bool :=
  let d := qr11Steps p.2
  !(qr11HasArcBool q (p.1, p.1 + d)) &&
  !(qr11HasArcBool q (p.1 + d, p.1 + 2 * d)) &&
  !(qr11HasArcBool q (p.1 + 2 * d, p.1))

private def listNodupBool {α : Type*} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.any (· == x)) && listNodupBool xs

private lemma listNodup_of_listNodupBool {α : Type*} [BEq α] [LawfulBEq α] :
    ∀ L : List α, listNodupBool L = true → L.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [listNodupBool, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at h
    exact List.nodup_cons.mpr ⟨fun hx => h.1 x hx rfl, listNodup_of_listNodupBool xs h.2⟩

private def qr11Pack17Check : Bool :=
  (qr11Pack17List.length == 17) &&
  listNodupBool qr11Pack17List &&
  (qr11Pack17List.all fun p =>
    qr11Pack17List.all fun q => (p == q) || qr11DisjBool p q)

private lemma qr11Pack17Check_eq_true : qr11Pack17Check = true := by decide

private lemma qr11_nu_eq_17 : nuC3 qr11Digraph = 17 := by
  rw [← nuSel_univ_eq_nuC3]
  apply le_antisymm
  · obtain ⟨M, hM, hMc⟩ := exists_max_triPacking qr11Digraph Finset.univ
    rw [← hMc]
    by_contra hgt
    have hge18 : 18 ≤ M.card := by omega
    obtain ⟨hRc, hRbal⟩ := qr11_balanced_remainder hM
    set R := Finset.univ \ M.biUnion (triArcs qr11Digraph)
    have hR1 : R.card = 1 := by omega
    obtain ⟨e, hReq⟩ := Finset.card_eq_one.mp hR1
    have hbal_v := hRbal e.1.1
    rw [hReq] at hbal_v
    have h1 : ({e} : Finset (Arc qr11Digraph)).filter (fun a => a.1.1 = e.1.1) = {e} := by
      ext a; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ rfl⟩⟩
    have h0 : ({e} : Finset (Arc qr11Digraph)).filter (fun a => a.1.2 = e.1.1) = ∅ := by
      ext a; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      intro ha hloop; subst ha
      exact qr11Digraph.loopless a.1.1 ((congrArg (qr11Digraph.adj a.1.1) hloop.symm).mpr a.2)
    rw [h1, h0, Finset.card_singleton, Finset.card_empty] at hbal_v
    omega
  · have hchk := qr11Pack17Check_eq_true
    dsimp only [qr11Pack17Check] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true] at hchk
    let M17 : Finset (DirTri qr11Digraph) := qr11Pack17List.toFinset.image qr11Row
    have hM17_pack : IsTriPacking qr11Digraph Finset.univ M17 := by
      refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h1
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h2
      have hpq : p ≠ q := fun h => hne (congrArg qr11Row h)
      have hdisj_b : qr11DisjBool p q = true :=
        (hchk.2 p (List.mem_toFinset.mp hp) q (List.mem_toFinset.mp hq)).resolve_left hpq
      dsimp only [qr11DisjBool] at hdisj_b
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hdisj_b
      refine Finset.disjoint_left.mpr fun e he1 he2 => ?_
      have h1' := (qr11Row_arcs_iff p e).mp (mem_triArcs.mp he1)
      have h2' := (qr11Row_hasArcBool_iff q e).mp (mem_triArcs.mp he2)
      rcases h1' with h | h | h
      · rw [h, hdisj_b.1.1] at h2'; exact Bool.false_ne_true h2'
      · rw [h, hdisj_b.1.2] at h2'; exact Bool.false_ne_true h2'
      · rw [h, hdisj_b.2] at h2'; exact Bool.false_ne_true h2'
    have hM17_card : M17.card = 17 := by
      rw [Finset.card_image_of_injective _ qr11Row_bijective.1,
        List.toFinset_card_of_nodup (listNodup_of_listNodupBool _ hchk.1.2), hchk.1.1]
    exact hM17_card ▸ card_le_nuSel hM17_pack

private def qr11Cover20List : List (Fin 11 × Fin 11) :=
  [(0,1), (0,3), (0,4), (0,5), (0,9), (2,3), (2,7), (1,4), (1,5), (6,7),
   (6,9), (10,3), (10,8), (2,5), (6,4), (2,6), (3,4), (7,5), (8,9), (10,4)]

private def qr11Cover20Check : Bool :=
  (qr11Cover20List.length == 20) &&
  (qr11Cover20List.all fun a => qr11AdjBool a.1 a.2) &&
  ((List.finRange 11).all fun x =>
    (List.finRange 5).all fun k =>
      qr11Cover20List.any fun a => qr11HasArcBool (x, k) a)

private lemma qr11Cover20Check_eq_true : qr11Cover20Check = true := by decide

private lemma qr11_tau_eq_20 : tauC3 qr11Digraph = 20 := by
  rw [← tauSel_univ_eq_tauC3]
  apply le_antisymm
  · have hchk := qr11Cover20Check_eq_true
    dsimp only [qr11Cover20Check] at hchk
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.any_eq_true] at hchk
    let C20 : Finset (Arc qr11Digraph) := Finset.univ.filter fun e => e.1 ∈ qr11Cover20List
    have hC20_cov : IsTriCover qr11Digraph Finset.univ C20 := fun T _ => by
      obtain ⟨p, rfl⟩ := qr11Row_bijective.2 T
      obtain ⟨a, haC, hap⟩ := hchk.2 p.1 (List.mem_finRange p.1) p.2 (List.mem_finRange p.2)
      exact ⟨⟨a, hchk.1.2 a haC⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haC⟩,
        (qr11Row_hasArcBool_iff p _).mpr hap⟩
    have hC20_card : C20.card ≤ 20 := by
      have himg_sub : C20.image Subtype.val ⊆ qr11Cover20List.toFinset := fun a ha => by
        obtain ⟨e, heC, rfl⟩ := Finset.mem_image.mp ha
        exact List.mem_toFinset.mpr (Finset.mem_filter.mp heC).2
      calc C20.card = (C20.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
        _ ≤ qr11Cover20List.toFinset.card := Finset.card_le_card himg_sub
        _ ≤ qr11Cover20List.length := List.toFinset_card_le _
        _ = 20 := hchk.1.1
    exact (tauSel_le_card hC20_cov).trans hC20_card
  · obtain ⟨C, hC, hCc⟩ := exists_min_triCover qr11Digraph Finset.univ
    rw [← hCc]
    let x : Fin 11 → ℕ := fun d => (C.filter fun e => e.1.2 - e.1.1 = d).card
    have hstep_ineq : ∀ k : Fin 5, 11 ≤ 2 * x (qr11Steps k) + x (9 * qr11Steps k) := fun k => by
      have hne_dr : qr11Steps k ≠ 9 * qr11Steps k := (qr11Steps_valid k).2.2.2
      have h11 : 11 ≤ ∑ y : Fin 11, (C.filter fun e => triHasArc qr11Digraph (qr11Row (y, k)) e).card := by
        calc 11 = ∑ _y : Fin 11, 1 := by simp
          _ ≤ ∑ y : Fin 11, (C.filter fun e => triHasArc qr11Digraph (qr11Row (y, k)) e).card :=
              Finset.sum_le_sum fun y _ => by
                obtain ⟨e, heC, hTe⟩ := hC (qr11Row (y, k)) (Finset.mem_univ _)
                exact Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨heC, hTe⟩⟩
      have hswap : ∑ y : Fin 11, (C.filter fun e => triHasArc qr11Digraph (qr11Row (y, k)) e).card =
          ∑ e ∈ C, ((Finset.univ : Finset (Fin 11)).filter fun y => triHasArc qr11Digraph (qr11Row (y, k)) e).card := by
        simp_rw [Finset.card_filter]; exact Finset.sum_comm
      have hle_sum : ∑ e ∈ C, ((Finset.univ : Finset (Fin 11)).filter fun y => triHasArc qr11Digraph (qr11Row (y, k)) e).card ≤
          ∑ e ∈ C, (if e.1.2 - e.1.1 = qr11Steps k then 2
                    else if e.1.2 - e.1.1 = 9 * qr11Steps k then 1 else 0) :=
        Finset.sum_le_sum fun e _ => by
          by_cases h1 : e.1.2 - e.1.1 = qr11Steps k
          · simp only [h1, ↓reduceIte]
            have hsub : (Finset.univ.filter fun y : Fin 11 => triHasArc qr11Digraph (qr11Row (y, k)) e) ⊆
                {e.1.1, e.1.1 - qr11Steps k} := fun y hy => by
              have hty := (qr11Row_arc_step_iff (y, k) e).mp (Finset.mem_filter.mp hy).2
              dsimp only at hty
              rcases hty with ⟨_, hy1 | hy2⟩ | ⟨h9, _⟩
              · rw [hy1]; exact Finset.mem_insert_self _ _
              · rw [hy2]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
              · exact (hne_dr (h1.symm.trans h9)).elim
            exact (Finset.card_le_card hsub).trans Finset.card_le_two
          · by_cases h2 : e.1.2 - e.1.1 = 9 * qr11Steps k
            · have h9ne : 9 * qr11Steps k ≠ qr11Steps k := hne_dr.symm
              simp only [h2, h9ne, ↓reduceIte]
              have hsub : (Finset.univ.filter fun y : Fin 11 => triHasArc qr11Digraph (qr11Row (y, k)) e) ⊆
                  {e.1.2} := fun y hy => by
                have hty := (qr11Row_arc_step_iff (y, k) e).mp (Finset.mem_filter.mp hy).2
                dsimp only at hty
                rcases hty with ⟨h1', _⟩ | ⟨_, hy2⟩
                · exact (h1 h1').elim
                · rw [hy2]; exact Finset.mem_singleton_self _
              exact (Finset.card_le_card hsub).trans (by rw [Finset.card_singleton])
            · simp only [h1, h2, ↓reduceIte]
              have hemp : (Finset.univ.filter fun y : Fin 11 => triHasArc qr11Digraph (qr11Row (y, k)) e) = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
                rcases (qr11Row_arc_step_iff (y, k) e).mp (Finset.mem_filter.mp hy).2 with ⟨h1', _⟩ | ⟨h2', _⟩
                · exact h1 h1'
                · exact h2 h2'
              rw [hemp, Finset.card_empty]
      have heval : ∑ e ∈ C, (if e.1.2 - e.1.1 = qr11Steps k then 2
              else if e.1.2 - e.1.1 = 9 * qr11Steps k then 1 else 0) =
          2 * x (qr11Steps k) + x (9 * qr11Steps k) := by
        have hpt : ∀ e ∈ C, (if e.1.2 - e.1.1 = qr11Steps k then 2
              else if e.1.2 - e.1.1 = 9 * qr11Steps k then 1 else 0) =
            (if e.1.2 - e.1.1 = qr11Steps k then 2 else 0) +
            (if e.1.2 - e.1.1 = 9 * qr11Steps k then 1 else 0) := fun e _ => by
          by_cases h1 : e.1.2 - e.1.1 = qr11Steps k
          · simp [h1, hne_dr]
          · simp [h1]
        rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
        have s1 : ∑ e ∈ C, (if e.1.2 - e.1.1 = qr11Steps k then 2 else 0) = 2 * x (qr11Steps k) := by
          rw [← Finset.sum_filter]; simp [x, mul_comm]
        have s2 : ∑ e ∈ C, (if e.1.2 - e.1.1 = 9 * qr11Steps k then 1 else 0) = x (9 * qr11Steps k) := by
          rw [← Finset.sum_filter]; simp [x]
        rw [s1, s2]
      omega
    have hsum_x : x 1 + x 3 + x 4 + x 5 + x 9 = C.card := by
      have hall : ∀ e ∈ C, e.1.2 - e.1.1 = 1 ∨ e.1.2 - e.1.1 = 3 ∨ e.1.2 - e.1.1 = 4 ∨
          e.1.2 - e.1.1 = 5 ∨ e.1.2 - e.1.1 = 9 := fun e _ => qr11_step_cases _ e.2
      have hcard_part : C.card = ∑ d ∈ ({1, 3, 4, 5, 9} : Finset (Fin 11)), x d := by
        dsimp only [x]; simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        have heach : ∀ e ∈ C, ∑ d ∈ ({1, 3, 4, 5, 9} : Finset (Fin 11)), (if e.1.2 - e.1.1 = d then 1 else 0) = 1 :=
          fun e he => by
            rw [Finset.sum_ite_eq]
            have hm : e.1.2 - e.1.1 ∈ ({1, 3, 4, 5, 9} : Finset (Fin 11)) := by
              rcases hall e he with h | h | h | h | h <;> rw [h] <;> decide
            simp [hm]
        rw [Finset.sum_congr rfl heach]; simp
      rw [hcard_part]
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
      omega
    have h0 : 11 ≤ 2 * x 1 + x 9 := by simpa [qr11Steps] using hstep_ineq 0
    have h4 : 11 ≤ 2 * x 9 + x 4 := by simpa [qr11Steps] using hstep_ineq 4
    have h2 : 11 ≤ 2 * x 4 + x 3 := by simpa [qr11Steps] using hstep_ineq 2
    have h1 : 11 ≤ 2 * x 3 + x 5 := by simpa [qr11Steps] using hstep_ineq 1
    have h3 : 11 ≤ 2 * x 5 + x 1 := by simpa [qr11Steps] using hstep_ineq 3
    by_contra hlt
    have h19 : x 1 + x 3 + x 4 + x 5 + x 9 ≤ 19 := by omega
    have hup : 2 * x 1 + x 9 ≤ 13 ∧ 2 * x 9 + x 4 ≤ 13 ∧ 2 * x 4 + x 3 ≤ 13 ∧
        2 * x 3 + x 5 ≤ 13 ∧ 2 * x 5 + x 1 ≤ 13 := by omega
    have hmin : x 1 ≤ 3 ∨ x 9 ≤ 3 ∨ x 4 ≤ 3 ∨ x 3 ≤ 3 ∨ x 5 ≤ 3 := by omega
    rcases hmin with hm | hm | hm | hm | hm <;> omega

private lemma qr11_rem4_is_fourCycle {R : Finset (Arc qr11Digraph)}
    (hRc : R.card = 4)
    (hRbal : ∀ v : Fin 11, (R.filter fun e => e.1.1 = v).card = (R.filter fun e => e.1.2 = v).card) :
    ∃ (a b c d : Fin 11) (hab : qr11Digraph.adj a b) (hbc : qr11Digraph.adj b c)
      (hcd : qr11Digraph.adj c d) (hda : qr11Digraph.adj d a),
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      R = {⟨(a, b), hab⟩, ⟨(b, c), hbc⟩, ⟨(c, d), hcd⟩, ⟨(d, a), hda⟩} := by
  obtain ⟨e1, he1⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
  rcases e1 with ⟨⟨a, b⟩, hab⟩
  have hab_ne : a ≠ b := fun h => qr11Digraph.loopless a (h ▸ hab)
  have hb_out_pos : 0 < (R.filter fun e => e.1.1 = b).card := by
    rw [hRbal b]; exact Finset.card_pos.mpr ⟨⟨(a, b), hab⟩, Finset.mem_filter.mpr ⟨he1, rfl⟩⟩
  obtain ⟨⟨⟨b', c⟩, hbc'⟩, he2f⟩ := Finset.card_pos.mp hb_out_pos
  obtain ⟨he2, hb'eq⟩ := Finset.mem_filter.mp he2f
  have hb' : b' = b := hb'eq; subst b'
  have hbc_ne : b ≠ c := fun h => qr11Digraph.loopless b (h ▸ hbc')
  have hac_ne : a ≠ c := fun h => qr11_oriented a b hab (h ▸ hbc')
  have hc_out_pos : 0 < (R.filter fun e => e.1.1 = c).card := by
    rw [hRbal c]; exact Finset.card_pos.mpr ⟨⟨(b, c), hbc'⟩, Finset.mem_filter.mpr ⟨he2, rfl⟩⟩
  obtain ⟨⟨⟨c', d⟩, hcd'⟩, he3f⟩ := Finset.card_pos.mp hc_out_pos
  obtain ⟨he3, hc'eq⟩ := Finset.mem_filter.mp he3f
  have hc' : c' = c := hc'eq; subst c'
  have hcd_ne : c ≠ d := fun h => qr11Digraph.loopless c (h ▸ hcd')
  have hbd_ne : b ≠ d := fun h => qr11_oriented b c hbc' (h ▸ hcd')
  have had_ne : a ≠ d := by
    intro hda_eq; subst d
    let C3 : Finset (Arc qr11Digraph) := {⟨(a, b), hab⟩, ⟨(b, c), hbc'⟩, ⟨(c, a), hcd'⟩}
    have hC3_sub : C3 ⊆ R := Finset.insert_subset he1 (Finset.insert_subset he2 (Finset.singleton_subset_iff.mpr he3))
    have hC3_card : C3.card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h => hbc_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h)
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hab_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h),
               fun h => hac_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h)⟩
    have hR'_card : (R \ C3).card = 1 := by
      have := Finset.card_sdiff_add_card_eq_card hC3_sub; omega
    obtain ⟨e4, hR'_eq⟩ := Finset.card_eq_one.mp hR'_card
    have hC3_bal : ∀ v : Fin 11, (C3.filter fun e => e.1.1 = v).card = (C3.filter fun e => e.1.2 = v).card := by
      intro v
      let T := mkDirTri qr11Digraph hab hbc' hcd'
      have hTeq : triArcs qr11Digraph T = C3 := by
        refine (Finset.eq_of_subset_of_card_le ?_ (by rw [triArcs_card, hC3_card])).symm
        obtain ⟨ha1, ha2, ha3⟩ := mkDirTri_has_arcs qr11Digraph hab hbc' hcd'
        exact Finset.insert_subset (mem_triArcs.mpr ha1)
          (Finset.insert_subset (mem_triArcs.mpr ha2) (Finset.singleton_subset_iff.mpr (mem_triArcs.mpr ha3)))
      rw [← hTeq, card_triArcs_out_eq_ite, card_triArcs_in_eq_ite]
    have hbal4 : ((R \ C3).filter fun e => e.1.1 = e4.1.1).card =
        ((R \ C3).filter fun e => e.1.2 = e4.1.1).card := by
      have ho : ((R \ C3).filter fun e => e.1.1 = e4.1.1).card + (C3.filter fun e => e.1.1 = e4.1.1).card =
          (R.filter fun e => e.1.1 = e4.1.1).card := by
        have hd : Disjoint ((R \ C3).filter fun e => e.1.1 = e4.1.1) (C3.filter fun e => e.1.1 = e4.1.1) :=
          Finset.disjoint_left.mpr fun e h1 h2 =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
        have hu : ((R \ C3).filter fun e => e.1.1 = e4.1.1) ∪ (C3.filter fun e => e.1.1 = e4.1.1) =
            R.filter fun e => e.1.1 = e4.1.1 := by
          ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          by_cases h : e ∈ C3
          · exact ⟨fun h1 => by rcases h1 with ⟨⟨hR, _⟩, heq⟩ | ⟨_, heq⟩; exact ⟨hR, heq⟩; exact ⟨hC3_sub h, heq⟩,
                   fun ⟨_, heq⟩ => Or.inr ⟨h, heq⟩⟩
          · simp [h]
        rw [← Finset.card_union_of_disjoint hd, hu]
      have hi : ((R \ C3).filter fun e => e.1.2 = e4.1.1).card + (C3.filter fun e => e.1.2 = e4.1.1).card =
          (R.filter fun e => e.1.2 = e4.1.1).card := by
        have hd : Disjoint ((R \ C3).filter fun e => e.1.2 = e4.1.1) (C3.filter fun e => e.1.2 = e4.1.1) :=
          Finset.disjoint_left.mpr fun e h1 h2 =>
            (Finset.mem_sdiff.mp (Finset.mem_filter.mp h1).1).2 (Finset.mem_filter.mp h2).1
        have hu : ((R \ C3).filter fun e => e.1.2 = e4.1.1) ∪ (C3.filter fun e => e.1.2 = e4.1.1) =
            R.filter fun e => e.1.2 = e4.1.1 := by
          ext e; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          by_cases h : e ∈ C3
          · exact ⟨fun h1 => by rcases h1 with ⟨⟨hR, _⟩, heq⟩ | ⟨_, heq⟩; exact ⟨hR, heq⟩; exact ⟨hC3_sub h, heq⟩,
                   fun ⟨_, heq⟩ => Or.inr ⟨h, heq⟩⟩
          · simp [h]
        rw [← Finset.card_union_of_disjoint hd, hu]
      have := hRbal e4.1.1; have := hC3_bal e4.1.1; omega
    rw [hR'_eq] at hbal4
    have h1 : ({e4} : Finset (Arc qr11Digraph)).filter (fun e => e.1.1 = e4.1.1) = {e4} := by
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h ▸ rfl⟩⟩
    have h0 : ({e4} : Finset (Arc qr11Digraph)).filter (fun e => e.1.2 = e4.1.1) = ∅ := by
      ext e; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      intro he hl; subst he
      exact qr11Digraph.loopless e.1.1 ((congrArg (qr11Digraph.adj e.1.1) hl.symm).mpr e.2)
    rw [h1, h0, Finset.card_singleton, Finset.card_empty] at hbal4
    omega
  have hd_out_pos : 0 < (R.filter fun e => e.1.1 = d).card := by
    rw [hRbal d]; exact Finset.card_pos.mpr ⟨⟨(c, d), hcd'⟩, Finset.mem_filter.mpr ⟨he3, rfl⟩⟩
  obtain ⟨⟨⟨d', x⟩, hdx⟩, he4f⟩ := Finset.card_pos.mp hd_out_pos
  obtain ⟨he4, hd'eq⟩ := Finset.mem_filter.mp he4f
  have hd' : d' = d := hd'eq; subst d'
  let S4 : Finset (Arc qr11Digraph) := {⟨(a, b), hab⟩, ⟨(b, c), hbc'⟩, ⟨(c, d), hcd'⟩, ⟨(d, x), hdx⟩}
  have hS4_sub : S4 ⊆ R :=
    Finset.insert_subset he1 (Finset.insert_subset he2 (Finset.insert_subset he3 (Finset.singleton_subset_iff.mpr he4)))
  have hS4_card : S4.card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun h => hcd_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hbc_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h),
             fun h => hbd_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h)⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hab_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h),
             fun h => hac_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h),
             fun h => had_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h)⟩
  have hReq : R = S4 := (Finset.eq_of_subset_of_card_le hS4_sub (by omega)).symm
  have ha_in_pos : 0 < (R.filter fun e => e.1.2 = a).card := by
    rw [← hRbal a]; exact Finset.card_pos.mpr ⟨⟨(a, b), hab⟩, Finset.mem_filter.mpr ⟨he1, rfl⟩⟩
  obtain ⟨ea, hea⟩ := Finset.card_pos.mp ha_in_pos
  obtain ⟨heaR, hea2⟩ := Finset.mem_filter.mp hea
  rw [hReq] at heaR
  simp only [S4, Finset.mem_insert, Finset.mem_singleton] at heaR
  have hxa : x = a := by
    rcases heaR with rfl | rfl | rfl | rfl
    · exact (hab_ne hea2.symm).elim
    · exact (hac_ne hea2.symm).elim
    · exact (had_ne hea2.symm).elim
    · exact hea2
  subst x
  exact ⟨a, b, c, d, hab, hbc', hcd', hdx, hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne, hReq⟩

private lemma qr11_max_packing_active_eq_two {M : Finset (DirTri qr11Digraph)}
    (hM : IsTriPacking qr11Digraph Finset.univ M) (hMc : M.card = 17) :
    (activeCenters qr11Digraph Finset.univ M).card = 2 ∧
    (inactiveCenters qr11Digraph Finset.univ M).card = 15 := by
  obtain ⟨hRc, hRbal⟩ := qr11_balanced_remainder hM
  set R := Finset.univ \ M.biUnion (triArcs qr11Digraph)
  have hR4 : R.card = 4 := by omega
  obtain ⟨a, b, c, d, hab, hbc, hcd, hda, hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne, hReq⟩ :=
    qr11_rem4_is_fourCycle hR4 hRbal
  let e1 : Arc qr11Digraph := ⟨(a, b), hab⟩
  let e2 : Arc qr11Digraph := ⟨(b, c), hbc⟩
  let e3 : Arc qr11Digraph := ⟨(c, d), hcd⟩
  let e4 : Arc qr11Digraph := ⟨(d, a), hda⟩
  -- Helper: any arc `e ∉ R` belongs to a unique `I ∈ M`.
  have huniq_M : ∀ e : Arc qr11Digraph, e ∉ R → ∃! I, I ∈ M ∧ triHasArc qr11Digraph I e := fun e heR => by
    have heM : e ∈ M.biUnion (triArcs qr11Digraph) := by
      by_contra hn; exact heR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩)
    obtain ⟨I, hIM, heI⟩ := Finset.mem_biUnion.mp heM
    refine ⟨I, ⟨hIM, mem_triArcs.mp heI⟩, fun J ⟨hJM, heJ⟩ => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hM.2 J hJM I hIM hne) (mem_triArcs.mpr heJ) heI
  -- Unique diagonal arc `e_ac` between `a, c` and its active center `I_ac ∈ M`.
  have hdiag_ac : ∃ (e_ac : Arc qr11Digraph) (I_ac : DirTri qr11Digraph),
      ((e_ac.1 = (c, a)) ∨ (e_ac.1 = (a, c))) ∧
      I_ac ∈ M ∧ triHasArc qr11Digraph I_ac e_ac ∧
      I_ac ∈ activeCenters qr11Digraph Finset.univ M := by
    rcases qr11_tournament c a hac_ne.symm with hca | hac
    · let e_ac : Arc qr11Digraph := ⟨(c, a), hca⟩
      have hnR : e_ac ∉ R := by
        rw [hReq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hac_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h).symm,
               fun h => hbc_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h).symm,
               fun h => had_ne (congrArg (fun e : Arc qr11Digraph => e.1.2) h),
               fun h => hcd_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h)⟩
      obtain ⟨I_ac, ⟨hIM, heI⟩, huniq⟩ := huniq_M e_ac hnR
      let P := mkDirTri qr11Digraph hab hbc hca
      obtain ⟨hP1, hP2, hP3⟩ := mkDirTri_has_arcs qr11Digraph hab hbc hca
      have hP_arcs : ∀ e : Arc qr11Digraph, triHasArc qr11Digraph P e → e = e1 ∨ e = e2 ∨ e = e_ac := fun e he => by
        have h3 : triArcs qr11Digraph P = {e1, e2, e_ac} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · exact Finset.insert_subset (mem_triArcs.mpr hP1)
              (Finset.insert_subset (mem_triArcs.mpr hP2) (Finset.singleton_subset_iff.mpr (mem_triArcs.mpr hP3)))
          · rw [triArcs_card, Finset.card_insert_of_notMem, Finset.card_pair]
            · exact fun h => hbc_ne (congrArg (fun x : Arc qr11Digraph => x.1.1) h)
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hab_ne (congrArg (fun x : Arc qr11Digraph => x.1.1) h),
                     fun h => hac_ne (congrArg (fun x : Arc qr11Digraph => x.1.1) h)⟩
        have hm := mem_triArcs.mpr he; rw [h3] at hm
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      have hP_priv : P ∈ privComps qr11Digraph Finset.univ M I_ac := by
        rw [mem_privComps_iff_contacts_eq_singleton hIM]
        refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hPM =>
          (Finset.mem_sdiff.mp (show e1 ∈ R by rw [hReq]; simp [e1])).2
            (Finset.mem_biUnion.mpr ⟨P, hPM, mem_triArcs.mpr hP1⟩)⟩, ?_⟩
        ext J; simp only [mem_contacts, Finset.mem_singleton]
        constructor
        · rintro ⟨hJM, hnd⟩
          obtain ⟨e, heP, heJ⟩ := Finset.not_disjoint_iff.mp hnd
          rcases hP_arcs e (mem_triArcs.mp heP) with rfl | rfl | rfl
          · exact ((Finset.mem_sdiff.mp (show e1 ∈ R by rw [hReq]; simp [e1])).2
              (Finset.mem_biUnion.mpr ⟨J, hJM, heJ⟩)).elim
          · exact ((Finset.mem_sdiff.mp (show e2 ∈ R by rw [hReq]; simp [e2])).2
              (Finset.mem_biUnion.mpr ⟨J, hJM, heJ⟩)).elim
          · exact huniq J ⟨hJM, mem_triArcs.mp heJ⟩
        · rintro rfl; exact ⟨hIM, Finset.not_disjoint_iff.mpr ⟨e_ac, mem_triArcs.mpr hP3, mem_triArcs.mpr heI⟩⟩
      exact ⟨e_ac, I_ac, Or.inl rfl, hIM, heI, Finset.mem_filter.mpr ⟨hIM, ⟨P, hP_priv⟩⟩⟩
    · let e_ac : Arc qr11Digraph := ⟨(a, c), hac⟩
      have hnR : e_ac ∉ R := by
        rw [hReq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hbc_ne (congrArg (fun e : Arc qr11Digraph => e.1.2) h).symm,
               fun h => hab_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h),
               fun h => hac_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h),
               fun h => had_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h)⟩
      obtain ⟨I_ac, ⟨hIM, heI⟩, huniq⟩ := huniq_M e_ac hnR
      let P := mkDirTri qr11Digraph hcd hda hac
      obtain ⟨hP1, hP2, hP3⟩ := mkDirTri_has_arcs qr11Digraph hcd hda hac
      have hP_arcs : ∀ e : Arc qr11Digraph, triHasArc qr11Digraph P e → e = e3 ∨ e = e4 ∨ e = e_ac := fun e he => by
        have h3 : triArcs qr11Digraph P = {e3, e4, e_ac} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · exact Finset.insert_subset (mem_triArcs.mpr hP1)
              (Finset.insert_subset (mem_triArcs.mpr hP2) (Finset.singleton_subset_iff.mpr (mem_triArcs.mpr hP3)))
          · rw [triArcs_card, Finset.card_insert_of_notMem, Finset.card_pair]
            · exact fun h => had_ne (congrArg (fun x : Arc qr11Digraph => x.1.1) h).symm
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hcd_ne (congrArg (fun x : Arc qr11Digraph => x.1.1) h),
                     fun h => hac_ne (congrArg (fun x : Arc qr11Digraph => x.1.1) h).symm⟩
        have hm := mem_triArcs.mpr he; rw [h3] at hm
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      have hP_priv : P ∈ privComps qr11Digraph Finset.univ M I_ac := by
        rw [mem_privComps_iff_contacts_eq_singleton hIM]
        refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hPM =>
          (Finset.mem_sdiff.mp (show e3 ∈ R by rw [hReq]; simp [e3])).2
            (Finset.mem_biUnion.mpr ⟨P, hPM, mem_triArcs.mpr hP1⟩)⟩, ?_⟩
        ext J; simp only [mem_contacts, Finset.mem_singleton]
        constructor
        · rintro ⟨hJM, hnd⟩
          obtain ⟨e, heP, heJ⟩ := Finset.not_disjoint_iff.mp hnd
          rcases hP_arcs e (mem_triArcs.mp heP) with rfl | rfl | rfl
          · exact ((Finset.mem_sdiff.mp (show e3 ∈ R by rw [hReq]; simp [e3])).2
              (Finset.mem_biUnion.mpr ⟨J, hJM, heJ⟩)).elim
          · exact ((Finset.mem_sdiff.mp (show e4 ∈ R by rw [hReq]; simp [e4])).2
              (Finset.mem_biUnion.mpr ⟨J, hJM, heJ⟩)).elim
          · exact huniq J ⟨hJM, mem_triArcs.mp heJ⟩
        · rintro rfl; exact ⟨hIM, Finset.not_disjoint_iff.mpr ⟨e_ac, mem_triArcs.mpr hP3, mem_triArcs.mpr heI⟩⟩
      exact ⟨e_ac, I_ac, Or.inr rfl, hIM, heI, Finset.mem_filter.mpr ⟨hIM, ⟨P, hP_priv⟩⟩⟩
  -- Unique diagonal arc `e_bd` between `b, d` and its active center `I_bd ∈ M`.
  have hdiag_bd : ∃ (e_bd : Arc qr11Digraph) (I_bd : DirTri qr11Digraph),
      ((e_bd.1 = (d, b)) ∨ (e_bd.1 = (b, d))) ∧
      I_bd ∈ M ∧ triHasArc qr11Digraph I_bd e_bd ∧
      I_bd ∈ activeCenters qr11Digraph Finset.univ M := by
    rcases qr11_tournament d b hbd_ne.symm with hdb | hbd
    · let e_bd : Arc qr11Digraph := ⟨(d, b), hdb⟩
      have hnR : e_bd ∉ R := by
        rw [hReq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => had_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h).symm,
               fun h => hbd_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h).symm,
               fun h => hcd_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h).symm,
               fun h => hab_ne (congrArg (fun e : Arc qr11Digraph => e.1.2) h).symm⟩
      obtain ⟨I_bd, ⟨hIM, heI⟩, huniq⟩ := huniq_M e_bd hnR
      let P := mkDirTri qr11Digraph hbc hcd hdb
      obtain ⟨hP1, hP2, hP3⟩ := mkDirTri_has_arcs qr11Digraph hbc hcd hdb
      have hP_arcs : ∀ e : Arc qr11Digraph, triHasArc qr11Digraph P e → e = e2 ∨ e = e3 ∨ e = e_bd := fun e he => by
        have h3 : triArcs qr11Digraph P = {e2, e3, e_bd} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · exact Finset.insert_subset (mem_triArcs.mpr hP1)
              (Finset.insert_subset (mem_triArcs.mpr hP2) (Finset.singleton_subset_iff.mpr (mem_triArcs.mpr hP3)))
          · rw [triArcs_card, Finset.card_insert_of_notMem, Finset.card_pair]
            · exact fun h => hcd_ne (congrArg (fun x : Arc qr11Digraph => x.1.1) h)
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => hbc_ne (congrArg (fun x : Arc qr11Digraph => x.1.1) h),
                     fun h => hbd_ne (congrArg (fun x : Arc qr11Digraph => x.1.1) h)⟩
        have hm := mem_triArcs.mpr he; rw [h3] at hm
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      have hP_priv : P ∈ privComps qr11Digraph Finset.univ M I_bd := by
        rw [mem_privComps_iff_contacts_eq_singleton hIM]
        refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hPM =>
          (Finset.mem_sdiff.mp (show e2 ∈ R by rw [hReq]; simp [e2])).2
            (Finset.mem_biUnion.mpr ⟨P, hPM, mem_triArcs.mpr hP1⟩)⟩, ?_⟩
        ext J; simp only [mem_contacts, Finset.mem_singleton]
        constructor
        · rintro ⟨hJM, hnd⟩
          obtain ⟨e, heP, heJ⟩ := Finset.not_disjoint_iff.mp hnd
          rcases hP_arcs e (mem_triArcs.mp heP) with rfl | rfl | rfl
          · exact ((Finset.mem_sdiff.mp (show e2 ∈ R by rw [hReq]; simp [e2])).2
              (Finset.mem_biUnion.mpr ⟨J, hJM, heJ⟩)).elim
          · exact ((Finset.mem_sdiff.mp (show e3 ∈ R by rw [hReq]; simp [e3])).2
              (Finset.mem_biUnion.mpr ⟨J, hJM, heJ⟩)).elim
          · exact huniq J ⟨hJM, mem_triArcs.mp heJ⟩
        · rintro rfl; exact ⟨hIM, Finset.not_disjoint_iff.mpr ⟨e_bd, mem_triArcs.mpr hP3, mem_triArcs.mpr heI⟩⟩
      exact ⟨e_bd, I_bd, Or.inl rfl, hIM, heI, Finset.mem_filter.mpr ⟨hIM, ⟨P, hP_priv⟩⟩⟩
    · let e_bd : Arc qr11Digraph := ⟨(b, d), hbd⟩
      have hnR : e_bd ∉ R := by
        rw [hReq]; simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hab_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h).symm,
               fun h => hcd_ne (congrArg (fun e : Arc qr11Digraph => e.1.2) h).symm,
               fun h => hbc_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h),
               fun h => hbd_ne (congrArg (fun e : Arc qr11Digraph => e.1.1) h)⟩
      obtain ⟨I_bd, ⟨hIM, heI⟩, huniq⟩ := huniq_M e_bd hnR
      let P := mkDirTri qr11Digraph hda hab hbd
      obtain ⟨hP1, hP2, hP3⟩ := mkDirTri_has_arcs qr11Digraph hda hab hbd
      have hP_arcs : ∀ e : Arc qr11Digraph, triHasArc qr11Digraph P e → e = e4 ∨ e = e1 ∨ e = e_bd := fun e he => by
        have h3 : triArcs qr11Digraph P = {e4, e1, e_bd} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · exact Finset.insert_subset (mem_triArcs.mpr hP1)
              (Finset.insert_subset (mem_triArcs.mpr hP2) (Finset.singleton_subset_iff.mpr (mem_triArcs.mpr hP3)))
          · rw [triArcs_card, Finset.card_insert_of_notMem, Finset.card_pair]
            · exact fun h => hab_ne (congrArg (fun x : Arc qr11Digraph => x.1.1) h)
            · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
              exact ⟨fun h => had_ne (congrArg (fun x : Arc qr11Digraph => x.1.1) h).symm,
                     fun h => hbd_ne (congrArg (fun x : Arc qr11Digraph => x.1.1) h).symm⟩
        have hm := mem_triArcs.mpr he; rw [h3] at hm
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
      have hP_priv : P ∈ privComps qr11Digraph Finset.univ M I_bd := by
        rw [mem_privComps_iff_contacts_eq_singleton hIM]
        refine ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hPM =>
          (Finset.mem_sdiff.mp (show e4 ∈ R by rw [hReq]; simp [e4])).2
            (Finset.mem_biUnion.mpr ⟨P, hPM, mem_triArcs.mpr hP1⟩)⟩, ?_⟩
        ext J; simp only [mem_contacts, Finset.mem_singleton]
        constructor
        · rintro ⟨hJM, hnd⟩
          obtain ⟨e, heP, heJ⟩ := Finset.not_disjoint_iff.mp hnd
          rcases hP_arcs e (mem_triArcs.mp heP) with rfl | rfl | rfl
          · exact ((Finset.mem_sdiff.mp (show e4 ∈ R by rw [hReq]; simp [e4])).2
              (Finset.mem_biUnion.mpr ⟨J, hJM, heJ⟩)).elim
          · exact ((Finset.mem_sdiff.mp (show e1 ∈ R by rw [hReq]; simp [e1])).2
              (Finset.mem_biUnion.mpr ⟨J, hJM, heJ⟩)).elim
          · exact huniq J ⟨hJM, mem_triArcs.mp heJ⟩
        · rintro rfl; exact ⟨hIM, Finset.not_disjoint_iff.mpr ⟨e_bd, mem_triArcs.mpr hP3, mem_triArcs.mpr heI⟩⟩
      exact ⟨e_bd, I_bd, Or.inr rfl, hIM, heI, Finset.mem_filter.mpr ⟨hIM, ⟨P, hP_priv⟩⟩⟩
  obtain ⟨e_ac, I_ac, heac_ep, hIac_M, hIac_e, hIac_act⟩ := hdiag_ac
  obtain ⟨e_bd, I_bd, hebd_ep, hIbd_M, hIbd_e, hIbd_act⟩ := hdiag_bd
  -- `I_ac ≠ I_bd` because two arcs of one triangle always share an endpoint, whereas `{a, c} ∩ {b, d} = ∅`.
  have hI_ne : I_ac ≠ I_bd := by
    rintro rfl
    have he_ne : e_ac ≠ e_bd := fun h => by
      have hv := congrArg (fun e : Arc qr11Digraph => e.1) h
      rcases heac_ep with h1 | h1 <;> rcases hebd_ep with h2 | h2
      · exact hcd_ne (Prod.mk.inj (h1.symm.trans (hv.trans h2))).1
      · exact hbc_ne (Prod.mk.inj (h1.symm.trans (hv.trans h2))).1.symm
      · exact had_ne (Prod.mk.inj (h1.symm.trans (hv.trans h2))).1
      · exact hab_ne (Prod.mk.inj (h1.symm.trans (hv.trans h2))).1
    rcases dirTri_two_arcs_meet he_ne hIac_e hIbd_e with ⟨_, hm, _⟩ | ⟨_, hm, _⟩
    · rcases heac_ep with h1 | h1 <;> rcases hebd_ep with h2 | h2
      · rw [h1, h2] at hm; exact had_ne hm
      · rw [h1, h2] at hm; exact hab_ne hm
      · rw [h1, h2] at hm; exact hcd_ne hm
      · rw [h1, h2] at hm; exact hbc_ne hm.symm
    · rcases heac_ep with h1 | h1 <;> rcases hebd_ep with h2 | h2
      · rw [h1, h2] at hm; exact hbc_ne hm
      · rw [h1, h2] at hm; exact hcd_ne hm.symm
      · rw [h1, h2] at hm; exact hab_ne hm.symm
      · rw [h1, h2] at hm; exact had_ne hm.symm
  -- Every active center belongs to `{I_ac, I_bd}`.
  have hact_eq : activeCenters qr11Digraph Finset.univ M = {I_ac, I_bd} := by
    ext I
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hIact
      obtain ⟨hIM, P, hPpriv⟩ := Finset.mem_filter.mp hIact
      rw [mem_privComps_iff_contacts_eq_singleton hIM] at hPpriv
      obtain ⟨hPM, hcon⟩ := hPpriv
      have hPneI : P ≠ I := fun h => (Finset.mem_sdiff.mp hPM).2 (h ▸ hIM)
      have hI_in_con : I ∈ contacts qr11Digraph M P := hcon ▸ Finset.mem_singleton_self I
      obtain ⟨eM, heMP, heMI⟩ := Finset.not_disjoint_iff.mp (mem_contacts.mp hI_in_con).2
      have hrest_in_R : ∀ e ∈ (triArcs qr11Digraph P).erase eM, e ∈ R := fun e he => by
        obtain ⟨hne, heP⟩ := Finset.mem_erase.mp he
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun heU => ?_⟩
        obtain ⟨J, hJM, heJ⟩ := Finset.mem_biUnion.mp heU
        have hJc : J ∈ contacts qr11Digraph M P := mem_contacts.mpr ⟨hJM, Finset.not_disjoint_iff.mpr ⟨e, heP, heJ⟩⟩
        rw [hcon, Finset.mem_singleton] at hJc; subst hJc
        exact dirC3_incidence_no_four_cycle qr11Digraph hPneI hne
          (mem_triArcs.mp heP) (mem_triArcs.mp heMP) (mem_triArcs.mp heJ) (mem_triArcs.mp heMI)
      have h2c : ((triArcs qr11Digraph P).erase eM).card = 2 := by
        rw [Finset.card_erase_of_mem heMP, triArcs_card]
      obtain ⟨f1, f2, hf12_ne, hf_eq⟩ := Finset.card_eq_two.mp h2c
      have hf1_er : f1 ∈ (triArcs qr11Digraph P).erase eM := hf_eq ▸ Finset.mem_insert_self _ _
      have hf2_er : f2 ∈ (triArcs qr11Digraph P).erase eM := hf_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hf1P : triHasArc qr11Digraph P f1 := mem_triArcs.mp (Finset.mem_erase.mp hf1_er).2
      have hf2P : triHasArc qr11Digraph P f2 := mem_triArcs.mp (Finset.mem_erase.mp hf2_er).2
      have hf1R : f1 ∈ R := hrest_in_R f1 hf1_er
      have hf2R : f2 ∈ R := hrest_in_R f2 hf2_er
      have hthird_eq : ∀ {g1 g2 : Arc qr11Digraph}, g1 ∈ R → g2 ∈ R → g1 ≠ g2 →
          triHasArc qr11Digraph P g1 → triHasArc qr11Digraph P g2 →
          ∀ (hth : qr11Digraph.adj g2.1.2 g1.1.1), g1.1.2 = g2.1.1 →
          triHasArc qr11Digraph P ⟨(g2.1.2, g1.1.1), hth⟩ →
          I = I_ac ∨ I = I_bd := by
        intro g1 g2 hg1R hg2R hgne hg1P hg2P hth hmeet h3P
        have h3_eq_eM : (⟨(g2.1.2, g1.1.1), hth⟩ : Arc qr11Digraph) = eM := by
          by_contra hne_eM
          have hm : (⟨(g2.1.2, g1.1.1), hth⟩ : Arc qr11Digraph) ∈ (triArcs qr11Digraph P).erase eM :=
            Finset.mem_erase.mpr ⟨hne_eM, mem_triArcs.mpr h3P⟩
          have hg1_ne3 : g1 ≠ ⟨(g2.1.2, g1.1.1), hth⟩ := fun h =>
            qr11Digraph.loopless g1.1.1 ((congrArg (qr11Digraph.adj g1.1.1) (congrArg (fun z : Arc qr11Digraph => z.1.2) h).symm).mpr g1.2)
          have hg2_ne3 : g2 ≠ ⟨(g2.1.2, g1.1.1), hth⟩ := fun h =>
            qr11Digraph.loopless g2.1.1 ((congrArg (qr11Digraph.adj g2.1.1) (congrArg (fun z : Arc qr11Digraph => z.1.1) h)).mpr g2.2)
          have hsub3 : ({g1, g2, ⟨(g2.1.2, g1.1.1), hth⟩} : Finset (Arc qr11Digraph)) ⊆ (triArcs qr11Digraph P).erase eM := by
            refine Finset.insert_subset ?_ (Finset.insert_subset ?_ (Finset.singleton_subset_iff.mpr hm))
            · exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hg1R).2 (Finset.mem_biUnion.mpr ⟨I, hIM, h ▸ heMI⟩), mem_triArcs.mpr hg1P⟩
            · exact Finset.mem_erase.mpr ⟨fun h => (Finset.mem_sdiff.mp hg2R).2 (Finset.mem_biUnion.mpr ⟨I, hIM, h ▸ heMI⟩), mem_triArcs.mpr hg2P⟩
          have hc3 := Finset.card_le_card hsub3
          rw [h2c, Finset.card_insert_of_notMem, Finset.card_pair hg2_ne3] at hc3
          · omega
          · simp [hgne, hg1_ne3]
        rw [hReq] at hg1R hg2R
        simp only [Finset.mem_insert, Finset.mem_singleton] at hg1R hg2R
        have hI_from_ac : eM = e_ac → I = I_ac := fun h => by
          by_contra hne
          exact Finset.disjoint_left.mp (hM.2 I hIM I_ac hIac_M hne) (h ▸ heMI) (mem_triArcs.mpr hIac_e)
        have hI_from_bd : eM = e_bd → I = I_bd := fun h => by
          by_contra hne
          exact Finset.disjoint_left.mp (hM.2 I hIM I_bd hIbd_M hne) (h ▸ heMI) (mem_triArcs.mpr hIbd_e)
        rcases hg1R with rfl | rfl | rfl | rfl <;> rcases hg2R with rfl | rfl | rfl | rfl
        · exact (hgne rfl).elim
        · left; apply hI_from_ac; rw [← h3_eq_eM]; apply Subtype.ext
          rcases heac_ep with h1 | h1
          · exact h1.symm
          · exact (qr11_oriented a c (by have h := e_ac.2; rw [h1] at h; exact h) hth).elim
        · exact (hbc_ne hmeet).elim
        · exact (hbd_ne hmeet).elim
        · exact (hac_ne hmeet.symm).elim
        · exact (hgne rfl).elim
        · right; apply hI_from_bd; rw [← h3_eq_eM]; apply Subtype.ext
          rcases hebd_ep with h1 | h1
          · exact h1.symm
          · exact (qr11_oriented b d (by have h := e_bd.2; rw [h1] at h; exact h) hth).elim
        · exact (hcd_ne hmeet).elim
        · exact (had_ne hmeet.symm).elim
        · exact (hbd_ne hmeet.symm).elim
        · exact (hgne rfl).elim
        · left; apply hI_from_ac; rw [← h3_eq_eM]; apply Subtype.ext
          rcases heac_ep with h1 | h1
          · exact (qr11_oriented c a (by have h := e_ac.2; rw [h1] at h; exact h) hth).elim
          · exact h1.symm
        · right; apply hI_from_bd; rw [← h3_eq_eM]; apply Subtype.ext
          rcases hebd_ep with h1 | h1
          · exact (qr11_oriented d b (by have h := e_bd.2; rw [h1] at h; exact h) hth).elim
          · exact h1.symm
        · exact (hab_ne hmeet).elim
        · exact (hac_ne hmeet).elim
        · exact (hgne rfl).elim
      rcases dirTri_two_arcs_meet hf12_ne hf1P hf2P with ⟨hth, hm, h3P⟩ | ⟨hth, hm, h3P⟩
      · exact hthird_eq hf1R hf2R hf12_ne hf1P hf2P hth hm h3P
      · exact hthird_eq hf2R hf1R hf12_ne.symm hf2P hf1P hth hm h3P
    · rintro (rfl | rfl)
      · exact hIac_act
      · exact hIbd_act
  have hA2 : (activeCenters qr11Digraph Finset.univ M).card = 2 := by
    rw [hact_eq, Finset.card_pair hI_ne]
  have hAD : (activeCenters qr11Digraph Finset.univ M).card +
      (inactiveCenters qr11Digraph Finset.univ M).card = M.card := by
    have hd : Disjoint (activeCenters qr11Digraph Finset.univ M) (inactiveCenters qr11Digraph Finset.univ M) :=
      Finset.disjoint_left.mpr fun I h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hu : activeCenters qr11Digraph Finset.univ M ∪ inactiveCenters qr11Digraph Finset.univ M = M := by
      ext I; simp only [activeCenters, inactiveCenters, Finset.mem_union, Finset.mem_filter]
      by_cases h : (privComps qr11Digraph Finset.univ M I).Nonempty <;> simp [h]
    rw [← Finset.card_union_of_disjoint hd, hu]
  exact ⟨hA2, by omega⟩

/-- **`QR₁₁` Exact Parameters & Universal `A = 2, D = 15` (Astra #127 §7.2):**
On the 11-vertex Paley tournament `QR₁₁` (`55` arcs, `55` triangles, oriented & exact-`3`-regular):
`ν(QR₁₁) = 17`, `τ(QR₁₁) = 20`, and EVERY maximum packing has `A = 2` active centers and
`D = 15` inactive centers. -/
theorem qr11_nu_17_tau_20_all_packings_A_eq_2 :
    qr11Digraph.IsOriented ∧ ExactThreeReg qr11Digraph ∧
    Fintype.card (Arc qr11Digraph) = 55 ∧ Fintype.card (DirTri qr11Digraph) = 55 ∧
    nuC3 qr11Digraph = 17 ∧ tauC3 qr11Digraph = 20 ∧
    ∀ M : Finset (DirTri qr11Digraph),
      IsTriPacking qr11Digraph Finset.univ M → M.card = 17 →
      (activeCenters qr11Digraph Finset.univ M).card = 2 ∧
      (inactiveCenters qr11Digraph Finset.univ M).card = 15 :=
  ⟨qr11_oriented, qr11_exactThreeReg, qr11_card_arc, qr11_card_tri,
    qr11_nu_eq_17, qr11_tau_eq_20, fun _ hM hMc => qr11_max_packing_active_eq_two hM hMc⟩

/-! ### §7.3 Odd-Rim Unsplit Obstruction Family for Every Odd `k ≥ 5` -/

private lemma nat_mod_add_ne_self {k a d : ℕ} (ha : a < k) (hd1 : 0 < d) (hd2 : d < k) :
    (a + d) % k ≠ a := by
  by_cases h : a + d < k
  · rw [Nat.mod_eq_of_lt h]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma nat_mod_add_step {k a b r s : ℕ} (h1 : b = (a + r) % k) :
    (b + s) % k = (a + (r + s)) % k := by
  rw [h1, Nat.mod_add_mod, add_assoc]

/-- Odd-rim oriented graph on `2k` vertices (`Fin k ⊕ Fin k`) for `k ≥ 5` (Astra #127 §7.3):
rim arcs `(inl i, inl (i+1))`, chord arcs `(inl (i+2), inl i)`, and outer ears
`(inl (i+1), inr i)` and `(inr i, inl i)`. -/
def oddRimDigraph (k : ℕ) (hk5 : 5 ≤ k) : Digraph (Fin k ⊕ Fin k) where
  adj u v := match u, v with
    | Sum.inl i, Sum.inl j => j.1 = (i.1 + 1) % k ∨ i.1 = (j.1 + 2) % k
    | Sum.inl i, Sum.inr j => i.1 = (j.1 + 1) % k
    | Sum.inr i, Sum.inl j => i = j
    | Sum.inr _, Sum.inr _ => False
  loopless u h := by
    cases u with
    | inl i =>
      rcases h with h1 | h2
      · exact nat_mod_add_ne_self i.2 (by omega) (by omega) h1.symm
      · exact nat_mod_add_ne_self i.2 (by omega) (by omega) h2.symm
    | inr i => exact h

private def oddRimSucc {k : ℕ} (hk5 : 5 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.1 + 1) % k, Nat.mod_lt _ (by omega)⟩

private def oddRimSucc2 {k : ℕ} (hk5 : 5 ≤ k) (i : Fin k) : Fin k :=
  ⟨(i.1 + 2) % k, Nat.mod_lt _ (by omega)⟩

private lemma oddRimSucc_succ {k : ℕ} (hk5 : 5 ≤ k) (i : Fin k) :
    oddRimSucc hk5 (oddRimSucc hk5 i) = oddRimSucc2 hk5 i := by
  apply Fin.ext; dsimp only [oddRimSucc, oddRimSucc2]
  rw [Nat.mod_add_mod, add_assoc]

private lemma oddRim_oriented (k : ℕ) (hk5 : 5 ≤ k) : (oddRimDigraph k hk5).IsOriented := by
  intro u v h1 h2
  cases u with
  | inl i =>
    cases v with
    | inl j =>
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact nat_mod_add_ne_self i.2 (by omega) (by omega) ((nat_mod_add_step h1).symm.trans h2.symm)
      · have h : (i.1 + 1) % k = (i.1 + 2) % k := h1.symm.trans h2
        have h' : ((i.1 + 1) % k + 1) % k = (i.1 + 1) % k := by rw [Nat.mod_add_mod, add_assoc]; exact h.symm
        exact nat_mod_add_ne_self (Nat.mod_lt _ (by omega)) (by omega) (by omega) h'
      · have h : (j.1 + 1) % k = (j.1 + 2) % k := h2.symm.trans h1
        have h' : ((j.1 + 1) % k + 1) % k = (j.1 + 1) % k := by rw [Nat.mod_add_mod, add_assoc]; exact h.symm
        exact nat_mod_add_ne_self (Nat.mod_lt _ (by omega)) (by omega) (by omega) h'
      · exact nat_mod_add_ne_self j.2 (by omega) (by omega) ((nat_mod_add_step h1).symm.trans h2.symm)
    | inr j =>
      subst h2; exact nat_mod_add_ne_self j.2 (by omega) (by omega) h1.symm
  | inr i =>
    cases v with
    | inl j =>
      subst h1; exact nat_mod_add_ne_self i.2 (by omega) (by omega) h2.symm
    | inr j => exact h1

private def oddRimArc {k : ℕ} (hk5 : 5 ≤ k) (i : Fin k) : Arc (oddRimDigraph k hk5) :=
  ⟨(Sum.inl i, Sum.inl (oddRimSucc hk5 i)), Or.inl rfl⟩

private def oddRimChord {k : ℕ} (hk5 : 5 ≤ k) (i : Fin k) : Arc (oddRimDigraph k hk5) :=
  ⟨(Sum.inl (oddRimSucc2 hk5 i), Sum.inl i), Or.inr rfl⟩

private noncomputable def oddRimJ {k : ℕ} (hk5 : 5 ≤ k) (i : Fin k) : DirTri (oddRimDigraph k hk5) :=
  mkDirTri (oddRimDigraph k hk5)
    (show (oddRimDigraph k hk5).adj (Sum.inl i) (Sum.inl (oddRimSucc hk5 i)) from Or.inl rfl)
    (show (oddRimDigraph k hk5).adj (Sum.inl (oddRimSucc hk5 i)) (Sum.inr i) from rfl)
    (show (oddRimDigraph k hk5).adj (Sum.inr i) (Sum.inl i) from rfl)

private noncomputable def oddRimR {k : ℕ} (hk5 : 5 ≤ k) (i : Fin k) : DirTri (oddRimDigraph k hk5) :=
  mkDirTri (oddRimDigraph k hk5)
    (show (oddRimDigraph k hk5).adj (Sum.inl i) (Sum.inl (oddRimSucc hk5 i)) from Or.inl rfl)
    (show (oddRimDigraph k hk5).adj (Sum.inl (oddRimSucc hk5 i)) (Sum.inl (oddRimSucc2 hk5 i)) from
      Or.inl (by dsimp only [oddRimSucc, oddRimSucc2]; rw [Nat.mod_add_mod, add_assoc]))
    (show (oddRimDigraph k hk5).adj (Sum.inl (oddRimSucc2 hk5 i)) (Sum.inl i) from Or.inr rfl)

private lemma oddRimJ_triArcs {k : ℕ} (hk5 : 5 ≤ k) (i : Fin k) :
    triArcs (oddRimDigraph k hk5) (oddRimJ hk5 i) =
      {oddRimArc hk5 i,
       ⟨(Sum.inl (oddRimSucc hk5 i), Sum.inr i), rfl⟩,
       ⟨(Sum.inr i, Sum.inl i), rfl⟩} := by
  obtain ⟨h1, h2, h3⟩ := mkDirTri_has_arcs (oddRimDigraph k hk5)
    (show (oddRimDigraph k hk5).adj (Sum.inl i) (Sum.inl (oddRimSucc hk5 i)) from Or.inl rfl)
    (show (oddRimDigraph k hk5).adj (Sum.inl (oddRimSucc hk5 i)) (Sum.inr i) from rfl)
    (show (oddRimDigraph k hk5).adj (Sum.inr i) (Sum.inl i) from rfl)
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · exact Finset.insert_subset (mem_triArcs.mpr h1)
      (Finset.insert_subset (mem_triArcs.mpr h2) (Finset.singleton_subset_iff.mpr (mem_triArcs.mpr h3)))
  · rw [triArcs_card, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h; exact Sum.inl_ne_inr (congrArg (fun a : Arc (oddRimDigraph k hk5) => a.1.1) h)
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => Sum.inl_ne_inr (congrArg (fun a : Arc (oddRimDigraph k hk5) => a.1.2) h),
             fun h => Sum.inl_ne_inr (congrArg (fun a : Arc (oddRimDigraph k hk5) => a.1.1) h)⟩

private lemma oddRimR_triArcs {k : ℕ} (hk5 : 5 ≤ k) (i : Fin k) :
    triArcs (oddRimDigraph k hk5) (oddRimR hk5 i) =
      {oddRimArc hk5 i, oddRimArc hk5 (oddRimSucc hk5 i), oddRimChord hk5 i} := by
  have hstep2 : (oddRimDigraph k hk5).adj (Sum.inl (oddRimSucc hk5 i)) (Sum.inl (oddRimSucc2 hk5 i)) :=
    Or.inl (by dsimp only [oddRimSucc, oddRimSucc2]; rw [Nat.mod_add_mod, add_assoc])
  obtain ⟨h1, h2, h3⟩ := mkDirTri_has_arcs (oddRimDigraph k hk5)
    (show (oddRimDigraph k hk5).adj (Sum.inl i) (Sum.inl (oddRimSucc hk5 i)) from Or.inl rfl)
    hstep2
    (show (oddRimDigraph k hk5).adj (Sum.inl (oddRimSucc2 hk5 i)) (Sum.inl i) from Or.inr rfl)
  have h2' : triHasArc (oddRimDigraph k hk5) (oddRimR hk5 i) (oddRimArc hk5 (oddRimSucc hk5 i)) := by
    have heq : (⟨(Sum.inl (oddRimSucc hk5 i), Sum.inl (oddRimSucc2 hk5 i)), hstep2⟩ : Arc (oddRimDigraph k hk5)) =
        oddRimArc hk5 (oddRimSucc hk5 i) := Subtype.ext (Prod.ext rfl (congrArg Sum.inl (oddRimSucc_succ hk5 i).symm))
    exact heq ▸ h2
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · exact Finset.insert_subset (mem_triArcs.mpr h1)
      (Finset.insert_subset (mem_triArcs.mpr h2') (Finset.singleton_subset_iff.mpr (mem_triArcs.mpr h3)))
  · rw [triArcs_card, Finset.card_insert_of_notMem, Finset.card_pair]
    · intro h
      have hv := congrArg (fun a : Arc (oddRimDigraph k hk5) => a.1.1) h
      have h' : (i.1 + 1) % k = (i.1 + 2) % k := congrArg Fin.val (Sum.inl.inj hv)
      have h'' : ((i.1 + 1) % k + 1) % k = (i.1 + 1) % k := by rw [Nat.mod_add_mod, add_assoc]; exact h'.symm
      exact nat_mod_add_ne_self (Nat.mod_lt _ (by omega)) (by omega) (by omega) h''
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h' : i.1 = (i.1 + 1) % k := congrArg Fin.val (Sum.inl.inj (congrArg (fun a : Arc (oddRimDigraph k hk5) => a.1.1) h))
        exact nat_mod_add_ne_self i.2 (by omega) (by omega) h'.symm
      · have h' : i.1 = (i.1 + 2) % k := congrArg Fin.val (Sum.inl.inj (congrArg (fun a : Arc (oddRimDigraph k hk5) => a.1.1) h))
        exact nat_mod_add_ne_self i.2 (by omega) (by omega) h'.symm

private lemma oddRim_classify {k : ℕ} (hk5 : 5 ≤ k) (hodd : Odd k)
    (T : DirTri (oddRimDigraph k hk5)) :
    (∃ i : Fin k, T = oddRimJ hk5 i) ∨ (∃ i : Fin k, T = oddRimR hk5 i) := by
  have hOr := oddRim_oriented k hk5
  rcases T with ⟨⟨u, v, w⟩, huv, hvw, hwu, hlt1, hlt2⟩
  let T0 : DirTri (oddRimDigraph k hk5) := ⟨(u, v, w), huv, hvw, hwu, hlt1, hlt2⟩
  have hJ_of_inr : ∀ (a b : Fin k ⊕ Fin k) (m : Fin k),
      (oddRimDigraph k hk5).adj (Sum.inr m) a →
      (oddRimDigraph k hk5).adj a b →
      (oddRimDigraph k hk5).adj b (Sum.inr m) →
      triVerts (oddRimDigraph k hk5) T0 = {Sum.inr m, a, b} →
      T0 = oddRimJ hk5 m := fun a b m hma hab hbm hTv => by
    cases a with
    | inr _ => exact hma.elim
    | inl i =>
      have him : m = i := hma; subst him
      cases b with
      | inr _ => exact hbm.elim
      | inl j =>
        have hj : j = oddRimSucc hk5 m := Fin.ext hbm
        subst hj
        refine dirTri_eq_of_triVerts_eq hOr (hTv.trans ?_)
        dsimp only [oddRimJ, mkDirTri]; split_ifs <;> ext x <;> simp [triVerts] <;> tauto
  cases u with
  | inr m => exact Or.inl ⟨m, hJ_of_inr v w m huv hvw hwu rfl⟩
  | inl a =>
    cases v with
    | inr m =>
      exact Or.inl ⟨m, hJ_of_inr w (Sum.inl a) m hvw hwu huv (by ext x; simp [T0, triVerts]; tauto)⟩
    | inl b =>
      cases w with
      | inr m =>
        exact Or.inl ⟨m, hJ_of_inr (Sum.inl a) (Sum.inl b) m hwu huv hvw (by ext x; simp [T0, triVerts]; tauto)⟩
      | inl c =>
        have hR_of : ∀ x : Fin k, (a = x ∧ b = oddRimSucc hk5 x ∧ c = oddRimSucc2 hk5 x) ∨
            (b = x ∧ c = oddRimSucc hk5 x ∧ a = oddRimSucc2 hk5 x) ∨
            (c = x ∧ a = oddRimSucc hk5 x ∧ b = oddRimSucc2 hk5 x) → T0 = oddRimR hk5 x := fun x hx => by
          refine dirTri_eq_of_triVerts_eq hOr ?_
          dsimp only [T0, oddRimR, mkDirTri]
          rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
            split_ifs <;> ext z <;> simp [triVerts] <;> tauto
        rcases huv with h1 | h1 <;> rcases hvw with h2 | h2 <;> rcases hwu with h3 | h3
        · -- `(+1, +1, +1)` -> `(a + 3) % k = a`
          exfalso
          have h2' : c.1 = (a.1 + 2) % k := h2.trans (nat_mod_add_step h1)
          exact nat_mod_add_ne_self a.2 (by omega) (by omega) ((nat_mod_add_step h2').symm.trans h3.symm)
        · -- `(+1, +1, -2)` -> `oddRimR a`
          exact Or.inr ⟨a, hR_of a (Or.inl ⟨rfl, Fin.ext h1, Fin.ext (by
            dsimp only [oddRimSucc2]; exact h2.trans (nat_mod_add_step h1))⟩)⟩
        · -- `(+1, -2, +1)` -> `oddRimR c`
          exact Or.inr ⟨c, hR_of c (Or.inr (Or.inr ⟨rfl, Fin.ext h3, Fin.ext (by
            dsimp only [oddRimSucc2]; exact h1.trans (nat_mod_add_step h3))⟩))⟩
        · -- `(+1, -2, -2)` -> `(a + 1) % k = (a + 4) % k`
          exfalso
          have h4 : b.1 = (a.1 + 4) % k := h2.trans (nat_mod_add_step h3)
          have h : ((a.1 + 1) % k + 3) % k = (a.1 + 1) % k := by
            rw [Nat.mod_add_mod, add_assoc, ← h4, ← h1]
          exact nat_mod_add_ne_self (Nat.mod_lt _ (by omega)) (by omega) (by omega) h
        · -- `(-2, +1, +1)` -> `oddRimR b`
          exact Or.inr ⟨b, hR_of b (Or.inr (Or.inl ⟨rfl, Fin.ext h2, Fin.ext (by
            dsimp only [oddRimSucc2]; exact h3.trans (nat_mod_add_step h2))⟩))⟩
        · -- `(-2, +1, -2)` -> `(b + 1) % k = (b + 4) % k`
          exfalso
          have h4 : c.1 = (b.1 + 4) % k := h3.trans (nat_mod_add_step h1)
          have h : ((b.1 + 1) % k + 3) % k = (b.1 + 1) % k := by
            rw [Nat.mod_add_mod, add_assoc, ← h4, ← h2]
          exact nat_mod_add_ne_self (Nat.mod_lt _ (by omega)) (by omega) (by omega) h
        · -- `(-2, -2, +1)` -> `(c + 1) % k = (c + 4) % k`
          exfalso
          have h4 : a.1 = (c.1 + 4) % k := h1.trans (nat_mod_add_step h2)
          have h : ((c.1 + 1) % k + 3) % k = (c.1 + 1) % k := by
            rw [Nat.mod_add_mod, add_assoc, ← h4, ← h3]
          exact nat_mod_add_ne_self (Nat.mod_lt _ (by omega)) (by omega) (by omega) h
        · -- `(-2, -2, -2)` -> `(a + 6) % k = a`
          exfalso
          have h4 : b.1 = (a.1 + 4) % k := h2.trans (nat_mod_add_step h3)
          have h6 : (a.1 + 6) % k = a.1 := (nat_mod_add_step h4).symm.trans h1.symm
          by_cases hk7 : 7 ≤ k
          · exact nat_mod_add_ne_self a.2 (by omega) (by omega) h6
          · have hk_eq5 : k = 5 := by rcases hodd with ⟨r, hr⟩; omega
            have h1' : (a.1 + 1) % k = a.1 := by
              rw [show a.1 + 6 = a.1 + 1 + k by omega, Nat.add_mod_right] at h6; exact h6
            exact nat_mod_add_ne_self a.2 (by omega) (by omega) h1'

private def oddRimEar {k : ℕ} (hk5 : 5 ≤ k) (i : Fin k) : Arc (oddRimDigraph k hk5) :=
  ⟨(Sum.inr i, Sum.inl i), rfl⟩

private lemma oddRim_chord_ne_rim {k : ℕ} (hk5 : 5 ≤ k) (i j : Fin k) :
    oddRimChord hk5 i ≠ oddRimArc hk5 j := fun h => by
  have h1 : (i.1 + 2) % k = j.1 := congrArg Fin.val (Sum.inl.inj (congrArg (fun a : Arc (oddRimDigraph k hk5) => a.1.1) h))
  have h2 : i.1 = (j.1 + 1) % k := congrArg Fin.val (Sum.inl.inj (congrArg (fun a : Arc (oddRimDigraph k hk5) => a.1.2) h))
  exact nat_mod_add_ne_self i.2 (by omega) (by omega) ((nat_mod_add_step h1.symm).symm.trans h2.symm)

private lemma oddRim_elim_bijective {k : ℕ} (hk5 : 5 ≤ k) (hodd : Odd k) :
    Function.Bijective (Sum.elim (oddRimJ hk5) (oddRimR hk5)) := by
  constructor
  · intro x y heq
    cases x with
    | inl i =>
      cases y with
      | inl j =>
        dsimp only [Sum.elim] at heq
        have hm : oddRimEar hk5 i ∈ triArcs (oddRimDigraph k hk5) (oddRimJ hk5 j) := by
          rw [← heq, oddRimJ_triArcs]; simp [oddRimEar]
        rw [oddRimJ_triArcs] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (Sum.inl_ne_inr (congrArg (fun a : Arc (oddRimDigraph k hk5) => a.1.1) h).symm).elim
        · exact (Sum.inl_ne_inr (congrArg (fun a : Arc (oddRimDigraph k hk5) => a.1.1) h).symm).elim
        · exact congrArg Sum.inl (Sum.inr.inj (congrArg (fun a : Arc (oddRimDigraph k hk5) => a.1.1) h))
      | inr j =>
        exfalso; dsimp only [Sum.elim] at heq
        have hm : oddRimEar hk5 i ∈ triArcs (oddRimDigraph k hk5) (oddRimR hk5 j) := by
          rw [← heq, oddRimJ_triArcs]; simp [oddRimEar]
        rw [oddRimR_triArcs] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h <;>
          exact Sum.inl_ne_inr (congrArg (fun a : Arc (oddRimDigraph k hk5) => a.1.1) h).symm
    | inr i =>
      cases y with
      | inl j =>
        exfalso; dsimp only [Sum.elim] at heq
        have hm : oddRimEar hk5 j ∈ triArcs (oddRimDigraph k hk5) (oddRimR hk5 i) := by
          rw [heq, oddRimJ_triArcs]; simp [oddRimEar]
        rw [oddRimR_triArcs] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h <;>
          exact Sum.inl_ne_inr (congrArg (fun a : Arc (oddRimDigraph k hk5) => a.1.1) h).symm
      | inr j =>
        dsimp only [Sum.elim] at heq
        have hm : oddRimChord hk5 i ∈ triArcs (oddRimDigraph k hk5) (oddRimR hk5 j) := by
          rw [← heq, oddRimR_triArcs]; simp
        rw [oddRimR_triArcs] at hm; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h | h | h
        · exact (oddRim_chord_ne_rim hk5 i j h).elim
        · exact (oddRim_chord_ne_rim hk5 i (oddRimSucc hk5 j) h).elim
        · exact congrArg Sum.inr (Sum.inl.inj (congrArg (fun a : Arc (oddRimDigraph k hk5) => a.1.2) h))
  · intro T
    rcases oddRim_classify hk5 hodd T with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨Sum.inl i, rfl⟩
    · exact ⟨Sum.inr i, rfl⟩

private noncomputable def oddRimM {k : ℕ} (hk5 : 5 ≤ k) : Finset (DirTri (oddRimDigraph k hk5)) :=
  Finset.univ.image (oddRimJ hk5)

private lemma oddRim_nu_tau_uniq (k : ℕ) (hk5 : 5 ≤ k) (hodd : Odd k) :
    nuC3 (oddRimDigraph k hk5) = k ∧ tauC3 (oddRimDigraph k hk5) = k ∧
    IsTriPacking (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) ∧ (oddRimM hk5).card = k ∧
    ∀ M' : Finset (DirTri (oddRimDigraph k hk5)),
      IsTriPacking (oddRimDigraph k hk5) Finset.univ M' → M'.card = k → M' = oddRimM hk5 := by
  have hbij := oddRim_elim_bijective hk5 hodd
  have hJ_inj : Function.Injective (oddRimJ hk5) := fun i j h => Sum.inl.inj (hbij.1 h)
  have hrim_inj : Function.Injective (oddRimArc hk5) := fun i j h =>
    Sum.inl.inj (congrArg (fun a : Arc (oddRimDigraph k hk5) => a.1.1) h)
  let Crim : Finset (Arc (oddRimDigraph k hk5)) := Finset.univ.image (oddRimArc hk5)
  have hCrim_card : Crim.card = k := by
    rw [Finset.card_image_of_injective _ hrim_inj, Finset.card_univ, Fintype.card_fin]
  have hJ_rim : ∀ i : Fin k, triArcs (oddRimDigraph k hk5) (oddRimJ hk5 i) ∩ Crim = {oddRimArc hk5 i} := fun i => by
    rw [oddRimJ_triArcs]
    ext a; simp only [Crim, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl | rfl | rfl, j, hj⟩
      · rfl
      · exact (Sum.inl_ne_inr (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.2) hj)).elim
      · exact (Sum.inl_ne_inr (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.1) hj)).elim
    · rintro rfl; exact ⟨Or.inl rfl, i, rfl⟩
  have hR_rim : ∀ i : Fin k, triArcs (oddRimDigraph k hk5) (oddRimR hk5 i) ∩ Crim =
      {oddRimArc hk5 i, oddRimArc hk5 (oddRimSucc hk5 i)} := fun i => by
    rw [oddRimR_triArcs]
    ext a; simp only [Crim, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl | rfl | rfl, j, hj⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact (oddRim_chord_ne_rim hk5 i j hj.symm).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, i, rfl⟩
      · exact ⟨Or.inr (Or.inl rfl), oddRimSucc hk5 i, rfl⟩
  have hCrim_cov : IsTriCover (oddRimDigraph k hk5) Finset.univ Crim := fun T _ => by
    rcases oddRim_classify hk5 hodd T with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨oddRimArc hk5 i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      have hm : oddRimArc hk5 i ∈ triArcs (oddRimDigraph k hk5) (oddRimJ hk5 i) ∩ Crim := by
        rw [hJ_rim i]; exact Finset.mem_singleton_self _
      exact mem_triArcs.mp (Finset.mem_inter.mp hm).1
    · refine ⟨oddRimArc hk5 i, Finset.mem_image_of_mem _ (Finset.mem_univ i), ?_⟩
      have hm : oddRimArc hk5 i ∈ triArcs (oddRimDigraph k hk5) (oddRimR hk5 i) ∩ Crim := by
        rw [hR_rim i]; exact Finset.mem_insert_self _ _
      exact mem_triArcs.mp (Finset.mem_inter.mp hm).1
  have hM_card : (oddRimM hk5).card = k := by
    dsimp only [oddRimM]; rw [Finset.card_image_of_injective _ hJ_inj, Finset.card_univ, Fintype.card_fin]
  have hM_pack : IsTriPacking (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) := by
    refine ⟨Finset.subset_univ _, fun t₁ h1 t₂ h2 hne => ?_⟩
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h2
    have hij : i ≠ j := fun h => hne (congrArg (oddRimJ hk5) h)
    rw [oddRimJ_triArcs, oddRimJ_triArcs, Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha1 ha2
    rcases ha1 with rfl | rfl | rfl <;> rcases ha2 with h | h | h
    · exact hij (hrim_inj h)
    · exact Sum.inl_ne_inr (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.2) h)
    · exact Sum.inl_ne_inr (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.1) h)
    · exact Sum.inl_ne_inr (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.2) h).symm
    · exact hij (Sum.inr.inj (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.2) h))
    · exact Sum.inl_ne_inr (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.1) h)
    · exact Sum.inl_ne_inr (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.1) h).symm
    · exact Sum.inl_ne_inr (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.1) h).symm
    · exact hij (Sum.inr.inj (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.1) h))
  have htau_le : tauC3 (oddRimDigraph k hk5) ≤ k := by
    rw [← tauSel_univ_eq_tauC3]; exact (tauSel_le_card hCrim_cov).trans (le_of_eq hCrim_card)
  have hnu_ge : k ≤ nuC3 (oddRimDigraph k hk5) := by
    rw [← nuSel_univ_eq_nuC3]; exact le_of_eq_of_le hM_card.symm (card_le_nuSel hM_pack)
  have hnu_le_tau : nuC3 (oddRimDigraph k hk5) ≤ tauC3 (oddRimDigraph k hk5) := by
    rw [← nuSel_univ_eq_nuC3, ← tauSel_univ_eq_tauC3]; exact nuSel_le_tauSel _ _
  refine ⟨by omega, by omega, hM_pack, hM_card, fun M' hM' hM'c => ?_⟩
  have hdisj_rim : Set.PairwiseDisjoint (M' : Set (DirTri (oddRimDigraph k hk5)))
      (fun T => triArcs (oddRimDigraph k hk5) T ∩ Crim) := fun t₁ h1 t₂ h2 hne =>
    (hM'.2 t₁ h1 t₂ h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsum_le : ∑ T ∈ M', (triArcs (oddRimDigraph k hk5) T ∩ Crim).card ≤ k := by
    calc ∑ T ∈ M', (triArcs (oddRimDigraph k hk5) T ∩ Crim).card
        = (M'.biUnion fun T => triArcs (oddRimDigraph k hk5) T ∩ Crim).card := (Finset.card_biUnion hdisj_rim).symm
      _ ≤ Crim.card := Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.inter_subset_right)
      _ = k := hCrim_card
  have hge1 : ∀ T ∈ M', 1 ≤ (triArcs (oddRimDigraph k hk5) T ∩ Crim).card := fun T _ => by
    rcases oddRim_classify hk5 hodd T with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · rw [hJ_rim, Finset.card_singleton]
    · rw [hR_rim, Finset.card_pair]; omega
      intro h; exact nat_mod_add_ne_self i.2 (by omega) (by omega) (congrArg Fin.val (hrim_inj h)).symm
  have hsubM : M' ⊆ oddRimM hk5 := fun T hTM' => by
    rcases oddRim_classify hk5 hodd T with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    · exfalso
      have h2T : (triArcs (oddRimDigraph k hk5) (oddRimR hk5 i) ∩ Crim).card = 2 := by
        rw [hR_rim, Finset.card_pair]
        intro h; exact nat_mod_add_ne_self i.2 (by omega) (by omega) (congrArg Fin.val (hrim_inj h)).symm
      have hrest : k - 1 ≤ ∑ S ∈ M'.erase (oddRimR hk5 i), (triArcs (oddRimDigraph k hk5) S ∩ Crim).card := by
        calc k - 1 = (M'.erase (oddRimR hk5 i)).card := by rw [Finset.card_erase_of_mem hTM', hM'c]
          _ = ∑ _S ∈ M'.erase (oddRimR hk5 i), 1 := by simp
          _ ≤ ∑ S ∈ M'.erase (oddRimR hk5 i), (triArcs (oddRimDigraph k hk5) S ∩ Crim).card :=
              Finset.sum_le_sum fun S hS => hge1 S (Finset.mem_erase.mp hS).2
      have hsplit := Finset.add_sum_erase M' (fun S => (triArcs (oddRimDigraph k hk5) S ∩ Crim).card) hTM'
      omega
  exact Finset.eq_of_subset_of_card_le hsubM (by omega)

private lemma oddRim_R_contacts {k : ℕ} (hk5 : 5 ≤ k) (i : Fin k) :
    contacts (oddRimDigraph k hk5) (oddRimM hk5) (oddRimR hk5 i) =
      {oddRimJ hk5 i, oddRimJ hk5 (oddRimSucc hk5 i)} := by
  have hrim_inj : Function.Injective (oddRimArc hk5) := fun a b h =>
    Sum.inl.inj (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.1) h)
  ext T; simp only [mem_contacts, oddRimM, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨j, rfl⟩, hnd⟩
    obtain ⟨a, haR, haJ⟩ := Finset.not_disjoint_iff.mp hnd
    rw [oddRimR_triArcs] at haR; rw [oddRimJ_triArcs] at haJ
    simp only [Finset.mem_insert, Finset.mem_singleton] at haR haJ
    rcases haR with rfl | rfl | rfl <;> rcases haJ with h | h | h
    · exact Or.inl (congrArg (oddRimJ hk5) (hrim_inj h).symm)
    · exact (Sum.inl_ne_inr (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.2) h)).elim
    · exact (Sum.inl_ne_inr (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.1) h)).elim
    · exact Or.inr (congrArg (oddRimJ hk5) (hrim_inj h).symm)
    · exact (Sum.inl_ne_inr (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.2) h)).elim
    · exact (Sum.inl_ne_inr (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.1) h)).elim
    · exact (oddRim_chord_ne_rim hk5 i j h).elim
    · exact (Sum.inl_ne_inr (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.2) h)).elim
    · exact (Sum.inl_ne_inr (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.1) h)).elim
  · rintro (rfl | rfl)
    · refine ⟨⟨i, rfl⟩, Finset.not_disjoint_iff.mpr ⟨oddRimArc hk5 i, ?_, ?_⟩⟩
      · rw [oddRimR_triArcs]; exact Finset.mem_insert_self _ _
      · rw [oddRimJ_triArcs]; exact Finset.mem_insert_self _ _
    · refine ⟨⟨oddRimSucc hk5 i, rfl⟩, Finset.not_disjoint_iff.mpr ⟨oddRimArc hk5 (oddRimSucc hk5 i), ?_, ?_⟩⟩
      · rw [oddRimR_triArcs]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rw [oddRimJ_triArcs]; exact Finset.mem_insert_self _ _

private lemma oddRim_centers_inactive (k : ℕ) (hk5 : 5 ≤ k) (hodd : Odd k) :
    activeCenters (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) = ∅ ∧
    inactiveCenters (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) = oddRimM hk5 ∧
    forcedInactiveArcs (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) = ∅ ∧
    (∀ i : Fin k, oddRimR hk5 i ∈ iiRows (oddRimDigraph k hk5) Finset.univ (oddRimM hk5)) ∧
    (∀ i : Fin k, triArcs (oddRimDigraph k hk5) (oddRimR hk5 i) ∩
        inactiveSup (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) =
      {oddRimArc hk5 i, oddRimArc hk5 (oddRimSucc hk5 i)}) := by
  have hbij := oddRim_elim_bijective hk5 hodd
  have hJ_inj : Function.Injective (oddRimJ hk5) := fun i j h => Sum.inl.inj (hbij.1 h)
  have hJR_ne : ∀ i j : Fin k, oddRimJ hk5 i ≠ oddRimR hk5 j := fun i j h => Sum.inl_ne_inr (hbij.1 h)
  have hact_emp : activeCenters (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro I hI
    obtain ⟨hIM, R, hRpriv⟩ := Finset.mem_filter.mp hI
    rw [mem_privComps_iff_contacts_eq_singleton hIM] at hRpriv
    obtain ⟨hRM, hcon⟩ := hRpriv
    rcases oddRim_classify hk5 hodd R with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact (Finset.mem_sdiff.mp hRM).2 (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · rw [oddRim_R_contacts hk5 j] at hcon
      have hc := congrArg Finset.card hcon
      rw [Finset.card_pair, Finset.card_singleton] at hc
      · omega
      · intro h; exact nat_mod_add_ne_self j.2 (by omega) (by omega) (congrArg Fin.val (hJ_inj h)).symm
  have hinact_eq : inactiveCenters (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) = oddRimM hk5 := by
    ext I; simp only [inactiveCenters, Finset.mem_filter]
    constructor
    · exact fun h => h.1
    · intro hIM; refine ⟨hIM, fun hne => ?_⟩
      have hm : I ∈ activeCenters (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) :=
        Finset.mem_filter.mpr ⟨hIM, hne⟩
      rw [hact_emp] at hm; exact Finset.notMem_empty I hm
  have hanc_emp : anchorsOnly (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) = ∅ := by
    simp [anchorsOnly, hact_emp]
  have hia_emp : iaRows (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro R hR
    obtain ⟨hRa, h1⟩ := Finset.mem_filter.mp hR
    have hRnM : R ∉ oddRimM hk5 := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hRa).1).2
    rcases oddRim_classify hk5 hodd R with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact hRnM (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    · rw [hinact_eq, oddRim_R_contacts hk5 j] at h1
      have hinter : ({oddRimJ hk5 j, oddRimJ hk5 (oddRimSucc hk5 j)} : Finset (DirTri (oddRimDigraph k hk5))) ∩ oddRimM hk5 =
          {oddRimJ hk5 j, oddRimJ hk5 (oddRimSucc hk5 j)} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
      rw [hinter, Finset.card_pair] at h1
      · omega
      · intro h; exact nat_mod_add_ne_self j.2 (by omega) (by omega) (congrArg Fin.val (hJ_inj h)).symm
  have hforced_emp : forcedInactiveArcs (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) = ∅ := by
    simp [forcedInactiveArcs, hia_emp]
  have hR_ii : ∀ i : Fin k, oddRimR hk5 i ∈ iiRows (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) := fun i => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h => ?_⟩, ?_⟩, ?_⟩
    · obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h; exact hJR_ne j i hj
    · rw [hanc_emp]; exact Finset.disjoint_empty_right _
    · rw [hinact_eq, oddRim_R_contacts hk5 i]
      have hinter : ({oddRimJ hk5 i, oddRimJ hk5 (oddRimSucc hk5 i)} : Finset (DirTri (oddRimDigraph k hk5))) ∩ oddRimM hk5 =
          {oddRimJ hk5 i, oddRimJ hk5 (oddRimSucc hk5 i)} := by
        ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => h.1, fun h => ⟨h, by rcases h with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
      rw [hinter, Finset.card_pair]
      intro h; exact nat_mod_add_ne_self i.2 (by omega) (by omega) (congrArg Fin.val (hJ_inj h)).symm
  have hR_proj : ∀ i : Fin k,
      triArcs (oddRimDigraph k hk5) (oddRimR hk5 i) ∩ inactiveSup (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) =
        {oddRimArc hk5 i, oddRimArc hk5 (oddRimSucc hk5 i)} := fun i => by
    rw [inactiveSup, hinact_eq, oddRimR_triArcs]
    ext a; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion,
      oddRimM, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨rfl | rfl | rfl, _, ⟨j, rfl⟩, haJ⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exfalso
        rw [oddRimJ_triArcs] at haJ; simp only [Finset.mem_insert, Finset.mem_singleton] at haJ
        rcases haJ with h | h | h
        · exact oddRim_chord_ne_rim hk5 i j h
        · exact Sum.inl_ne_inr (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.2) h)
        · exact Sum.inl_ne_inr (congrArg (fun x : Arc (oddRimDigraph k hk5) => x.1.1) h)
    · rintro (rfl | rfl)
      · refine ⟨Or.inl rfl, oddRimJ hk5 i, ⟨i, rfl⟩, ?_⟩
        rw [oddRimJ_triArcs]; exact Finset.mem_insert_self _ _
      · refine ⟨Or.inr (Or.inl rfl), oddRimJ hk5 (oddRimSucc hk5 i), ⟨oddRimSucc hk5 i, rfl⟩, ?_⟩
        rw [oddRimJ_triArcs]; exact Finset.mem_insert_self _ _
  exact ⟨hact_emp, hinact_eq, hforced_emp, hR_ii, hR_proj⟩

private lemma oddRim_centers_and_unsplit (k : ℕ) (hk5 : 5 ≤ k) (hodd : Odd k) :
    activeCenters (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) = ∅ ∧
    inactiveCenters (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) = oddRimM hk5 ∧
    forcedInactiveArcs (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) = ∅ ∧
    ∀ col : Arc (oddRimDigraph k hk5) → Bool,
      IsProperBlockTwoColoring (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) col →
      (monochromaticII (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) col).Nonempty := by
  obtain ⟨hact_emp, hinact_eq, hforced_emp, hR_ii, hR_proj⟩ := oddRim_centers_inactive k hk5 hodd
  refine ⟨hact_emp, hinact_eq, hforced_emp, fun col _ => ?_⟩
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hflip : ∀ i : Fin k, col (oddRimArc hk5 (oddRimSucc hk5 i)) = !(col (oddRimArc hk5 i)) := fun i => by
    have hnot : oddRimR hk5 i ∉ monochromaticII (oddRimDigraph k hk5) Finset.univ (oddRimM hk5) col := by
      rw [hemp]; exact Finset.notMem_empty _
    simp only [monochromaticII, Finset.mem_filter, hR_ii i, hforced_emp, Finset.disjoint_empty_right,
      hR_proj i, true_and, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at hnot
    cases hc1 : col (oddRimArc hk5 i) <;> cases hc2 : col (oddRimArc hk5 (oddRimSucc hk5 i)) <;> simp_all
  have hpar : ∀ n : ℕ, col (oddRimArc hk5 ⟨n % k, Nat.mod_lt _ (by omega)⟩) =
      if n % 2 = 0 then col (oddRimArc hk5 ⟨0, by omega⟩) else !(col (oddRimArc hk5 ⟨0, by omega⟩)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hnxt : oddRimSucc hk5 ⟨n % k, Nat.mod_lt _ (by omega)⟩ =
          ⟨(n + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
        apply Fin.ext; dsimp only [oddRimSucc]; exact Nat.mod_add_mod _ _ _
      have hf := hflip ⟨n % k, Nat.mod_lt _ (by omega)⟩
      rw [hnxt, ih] at hf
      rw [hf]
      by_cases h2 : n % 2 = 0
      · have h2' : (n + 1) % 2 ≠ 0 := by omega
        simp [h2, h2']
      · have h2' : (n + 1) % 2 = 0 := by omega
        simp [h2, h2']
  have hk_par := hpar k
  have hk_mod : (⟨k % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨0, by omega⟩ := Fin.ext (Nat.mod_self k)
  have hk_odd_mod : k % 2 ≠ 0 := by rcases hodd with ⟨r, hr⟩; omega
  rw [hk_mod] at hk_par
  simp only [hk_odd_mod, ↓reduceIte] at hk_par
  cases h0 : col (oddRimArc hk5 ⟨0, by omega⟩) <;> simp [h0] at hk_par

/-- **Odd-Rim Unsplit Obstruction Family (`odd_rim_unsplit_family`, Astra #127 §7.3):**
For EVERY odd `k ≥ 5`, the `2k`-vertex oriented graph `oddRimDigraph k hk5` has `2k` triangles,
`ν = τ = k`, a UNIQUE maximum packing `M* = {J_i | i : Fin k}` which is completely inactive
(`A = 0, D = k, f = 0`), and NO proper block 2-coloring splits all II rows (`monochromaticII` is
nonempty for every `col`, because the 2-arc projections form an odd `k`-cycle). -/
theorem odd_rim_unsplit_family (k : ℕ) (hk5 : 5 ≤ k) (hodd : Odd k) :
    (oddRimDigraph k hk5).IsOriented ∧
    Fintype.card (Fin k ⊕ Fin k) = 2 * k ∧
    Fintype.card (DirTri (oddRimDigraph k hk5)) = 2 * k ∧
    nuC3 (oddRimDigraph k hk5) = k ∧
    tauC3 (oddRimDigraph k hk5) = k ∧
    ∃ M : Finset (DirTri (oddRimDigraph k hk5)),
      IsTriPacking (oddRimDigraph k hk5) Finset.univ M ∧
      M.card = k ∧
      (∀ M' : Finset (DirTri (oddRimDigraph k hk5)),
        IsTriPacking (oddRimDigraph k hk5) Finset.univ M' → M'.card = k → M' = M) ∧
      activeCenters (oddRimDigraph k hk5) Finset.univ M = ∅ ∧
      inactiveCenters (oddRimDigraph k hk5) Finset.univ M = M ∧
      forcedInactiveArcs (oddRimDigraph k hk5) Finset.univ M = ∅ ∧
      ∀ col : Arc (oddRimDigraph k hk5) → Bool,
        IsProperBlockTwoColoring (oddRimDigraph k hk5) Finset.univ M col →
        (monochromaticII (oddRimDigraph k hk5) Finset.univ M col).Nonempty := by
  have hbij := oddRim_elim_bijective hk5 hodd
  have hcard_V : Fintype.card (Fin k ⊕ Fin k) = 2 * k := by simp [two_mul]
  have hcard_T : Fintype.card (DirTri (oddRimDigraph k hk5)) = 2 * k := by
    rw [← Fintype.card_of_bijective hbij]; simp [two_mul]
  obtain ⟨hnu, htau, hpack, hcard, huniq⟩ := oddRim_nu_tau_uniq k hk5 hodd
  obtain ⟨hact, hinact, hforced, hunsplit⟩ := oddRim_centers_and_unsplit k hk5 hodd
  exact ⟨oddRim_oriented k hk5, hcard_V, hcard_T, hnu, htau,
    oddRimM hk5, hpack, hcard, huniq, hact, hinact, hforced, hunsplit⟩

end ExactThreeRegRigidityAndExamples

end DATG.Targets.Tuza.InactiveCenterCompression

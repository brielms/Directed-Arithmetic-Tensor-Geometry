/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# DATG.Core.HypergraphContainers — Deterministic Hypergraph Container Theory

Pure finite hypergraph container and independent-set counting engine, developed via the short
nonalgorithmic inductive proof of Bernshteyn–Delcourt–Towsner–Tserunyan.

## Scholarly Attribution

- **József Balogh, Robert Morris, and Wojciech Samotij**, *Independent sets in hypergraphs*,
  J. Amer. Math. Soc. 28 (2015), no. 3, 669–709 (`arXiv:1204.6530`).
- **David Saxton and Andrew Thomason**, *Hypergraph containers*,
  Invent. Math. 201 (2015), no. 3, 925–992 (`arXiv:1204.6595`).
- **Anton Bernshteyn, Michelle Delcourt, Henry Towsner, and Anush Tserunyan**, *A short
  nonalgorithmic proof of the containers theorem for hypergraphs*, `arXiv:1801.07186v3`
  (30 Aug 2018).

## Main Contents

1. **Uniform Hypergraphs, Links, Fibers, Codegrees & Boundedness (Section 1):**
   - `UniformHypergraph`, `IsUniform`, `IsIndependent`, `indepSets`, `indepSetsCard`, `induced`,
     `link`, `deg`, `vertexDeg`, `fiber`, `vertexFiber`, `pairEdges`, `supEdges`, `maxCodeg`,
     `avgDeg`, `stCodegParam` (the Saxton–Thomason normalized codegree parameter),
     `IsDeltaBounded`, `logDeg`, `maxBoundedCard`, `IsHomogeneous`, `heavySet`.
   - Exact bridge `isHomogeneous_of_stCodegParam_le` from `stCodegParam` to BDTT homogeneity.
2. **BDTT Nonalgorithmic Container Theorem (Section 2):**
   - `IsFingerprint`, `fingerprints`, `IsPrint`, `allPrints`, `printUnion`, `IsContainerSet`,
     and `PrintContainerPair` (BDTT Definitions 5 and 7, including uniqueness of `contRel`).
   - `bdtt_print_container_theorem`: complete self-contained formalization of BDTT Theorem 8 by
     induction on uniformity `k ≥ 1`, following Section 5 (`Claims 17, 23, 24, 25, 26`) directly.
   - `bdtt_container_step`: functional packaging extracting fingerprint map `f`, container map `g`,
     and explicit container family `𝒞` with exact cardinality and complement bounds.
3. **Standard Packaging, Iterated Containers & Counting Corollaries (Section 3):**
   - Elementary binomial bounds (`choose_ge_div_pow`, `choose_le_exp_mul_div_pow`,
     `card_allPrints_le_sum_choose`) and single-step container theorem
     `hypergraph_container_theorem` with `∑ i ≤ k * ⌊τ * |X|⌋, |X|.choose i` container bound.
   - `iterated_hypergraph_containers`, `iterated_hypergraph_containers_alpha`, and
     `iterated_hypergraph_containers_sparse`: recursive container tree yielding containers each
     either small (`|C| ≤ M` or `≤ α * |X|`) or sparse (`|E(H[C])| < E`), with fingerprint bound.
   - `card_indepSets_le_of_containers`, `card_indepSetsCard_le_of_containers`,
     `card_indepSets_le_of_bdtt`, `card_indepSetsCard_le_of_bdtt`,
     `card_indepSets_le_of_iterated`, `card_indepSetsCard_le_of_iterated`,
     `card_indepSetsCard_le_exp_of_containers`.
4. **Explicit `k = 2` (Graph) and `k = 3` (3-Uniform) Specializations (Section 4):**
   - `graphEdges`, `bdtt_graph_container_theorem`, `iterated_graph_containers`.
   - `bdtt_three_uniform_container_theorem`, `iterated_three_uniform_containers`,
     `triangleHypergraph`, `threeCycleHypergraph`, and `card_triangleFree_subsets_le`.
-/

namespace DATG.Core.HypergraphContainers

open scoped BigOperators Classical

/-! ## Section 0: Base-`N` Logarithm and Real-Power Helpers -/

section LogHelpers

/-- Base-`N` logarithm `log_N a = Real.log a / Real.log N`. -/
noncomputable def logBase (N a : ℝ) : ℝ := Real.log a / Real.log N

lemma log_pos_of_two_le {N : ℝ} (hN : 2 ≤ N) : 0 < Real.log N :=
  Real.log_pos (by linarith)

lemma logBase_two_pos {N : ℝ} (hN : 2 ≤ N) : 0 < logBase N 2 :=
  div_pos (Real.log_pos (by norm_num)) (log_pos_of_two_le hN)

lemma logBase_self {N : ℝ} (hN : 2 ≤ N) : logBase N N = 1 :=
  div_self (ne_of_gt (log_pos_of_two_le hN))

lemma logBase_one (N : ℝ) : logBase N 1 = 0 := by
  simp [logBase]

lemma logBase_nonneg_of_one_le {N a : ℝ} (hN : 2 ≤ N) (ha : 1 ≤ a) : 0 ≤ logBase N a :=
  div_nonneg (Real.log_nonneg ha) (le_of_lt (log_pos_of_two_le hN))

lemma logBase_mono_right {N a b : ℝ} (hN : 2 ≤ N) (ha : 0 < a) (hab : a ≤ b) :
    logBase N a ≤ logBase N b :=
  div_le_div_of_nonneg_right (Real.log_le_log ha hab) (le_of_lt (log_pos_of_two_le hN))

lemma logBase_anti_left_of_one_le {M N a : ℝ} (hM : 2 ≤ M) (hMN : M ≤ N) (ha : 1 ≤ a) :
    logBase N a ≤ logBase M a :=
  div_le_div_of_nonneg_left (Real.log_nonneg ha) (log_pos_of_two_le hM)
    (Real.log_le_log (by linarith) hMN)

lemma rpow_logBase {N a : ℝ} (hN : 2 ≤ N) (ha : 0 < a) :
    N ^ logBase N a = a := by
  have hNpos : 0 < N := by linarith
  have hlogne : Real.log N ≠ 0 := ne_of_gt (log_pos_of_two_le hN)
  rw [logBase, Real.rpow_def_of_pos hNpos]
  have hmul : Real.log N * (Real.log a / Real.log N) = Real.log a := mul_div_cancel₀ _ hlogne
  rw [hmul, Real.exp_log ha]

lemma rpow_logBase_two {N : ℝ} (hN : 2 ≤ N) : N ^ logBase N 2 = 2 :=
  rpow_logBase hN (by norm_num)

lemma rpow_mul_logBase_two {N : ℝ} (hN : 2 ≤ N) (m : ℕ) :
    N ^ ((m : ℝ) * logBase N 2) = (2 : ℝ) ^ m := by
  have hNpos : 0 < N := by linarith
  rw [mul_comm, Real.rpow_mul (le_of_lt hNpos), rpow_logBase_two hN, Real.rpow_natCast]

lemma rpow_add_logBase_two {N t : ℝ} (hN : 2 ≤ N) :
    N ^ (t + logBase N 2) = N ^ t * 2 := by
  rw [Real.rpow_add (by linarith), rpow_logBase_two hN]

lemma rpow_sub_logBase_two {N t : ℝ} (hN : 2 ≤ N) :
    N ^ (t - logBase N 2) = N ^ t / 2 := by
  rw [Real.rpow_sub (by linarith), rpow_logBase_two hN]

lemma le_rpow_iff_logBase_le {N a t : ℝ} (hN : 2 ≤ N) (ha : 0 < a) :
    a ≤ N ^ t ↔ logBase N a ≤ t := by
  have hNpos : 0 < N := by linarith
  have hlogpos : 0 < Real.log N := log_pos_of_two_le hN
  rw [← Real.log_le_log_iff ha (Real.rpow_pos_of_pos hNpos t), Real.log_rpow hNpos,
    logBase, div_le_iff₀ hlogpos]

lemma rpow_le_iff_le_logBase {N a t : ℝ} (hN : 2 ≤ N) (ha : 0 < a) :
    N ^ t ≤ a ↔ t ≤ logBase N a := by
  have hNpos : 0 < N := by linarith
  have hlogpos : 0 < Real.log N := log_pos_of_two_le hN
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos hNpos t) ha, Real.log_rpow hNpos,
    logBase, le_div_iff₀ hlogpos]

lemma rpow_lt_iff_lt_logBase {N a t : ℝ} (hN : 2 ≤ N) (ha : 0 < a) :
    a < N ^ t ↔ logBase N a < t := by
  have hNpos : 0 < N := by linarith
  have hlogpos : 0 < Real.log N := log_pos_of_two_le hN
  rw [← Real.log_lt_log_iff ha (Real.rpow_pos_of_pos hNpos t), Real.log_rpow hNpos,
    logBase, div_lt_iff₀ hlogpos]

lemma two_pow_le_rpow_mul_logBase {N : ℝ} (hN : 2 ≤ N) (m : ℕ) (hm : 1 ≤ m) :
    (2 : ℝ) ≤ N ^ ((m : ℝ) * logBase N 2) := by
  rw [rpow_mul_logBase_two hN m]
  exact_mod_cast (by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm : 2 ≤ 2 ^ m)

end LogHelpers

/-! ## Section 1: Uniform Hypergraphs, Links, Fibers, Codegrees & Boundedness -/

section UniformHypergraphs

variable {V : Type*}

/-- Bundled `r`-uniform finite hypergraph on vertex set `verts ⊆ V`. -/
structure UniformHypergraph (V : Type*) (r : ℕ) where
  verts : Finset V
  edges : Finset (Finset V)
  edge_subset : ∀ e ∈ edges, e ⊆ verts
  edge_card : ∀ e ∈ edges, e.card = r

/-- A finite family of sets `H` is a `k`-uniform hypergraph on `X` iff `H ⊆ X.powersetCard k`. -/
def IsUniform (X : Finset V) (k : ℕ) (H : Finset (Finset V)) : Prop :=
  H ⊆ X.powersetCard k

lemma UniformHypergraph.isUniform {r : ℕ} (H : UniformHypergraph V r) :
    IsUniform H.verts r H.edges := fun e he =>
  Finset.mem_powersetCard.mpr ⟨H.edge_subset e he, H.edge_card e he⟩

lemma IsUniform.edge_subset {X : Finset V} {k : ℕ} {H : Finset (Finset V)}
    (hH : IsUniform X k H) {e : Finset V} (he : e ∈ H) : e ⊆ X :=
  (Finset.mem_powersetCard.mp (hH he)).1

lemma IsUniform.edge_card {X : Finset V} {k : ℕ} {H : Finset (Finset V)}
    (hH : IsUniform X k H) {e : Finset V} (he : e ∈ H) : e.card = k :=
  (Finset.mem_powersetCard.mp (hH he)).2

lemma IsUniform.mono_edges {X : Finset V} {k : ℕ} {H₁ H₂ : Finset (Finset V)}
    (hH : IsUniform X k H₂) (hsub : H₁ ⊆ H₂) : IsUniform X k H₁ :=
  hsub.trans hH

/-- `I` is independent in `H` if it contains no edge of `H`. -/
def IsIndependent (H : Finset (Finset V)) (I : Finset V) : Prop :=
  ∀ e ∈ H, ¬ e ⊆ I

lemma isIndependent_iff_disjoint_powersetCard [DecidableEq V]
    {X : Finset V} {k : ℕ} {H : Finset (Finset V)} (hH : IsUniform X k H) (I : Finset V) :
    IsIndependent H I ↔ H ∩ I.powersetCard k = ∅ := by
  constructor
  · intro hI
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rcases Finset.mem_inter.mp he with ⟨heH, heI⟩
    exact hI e heH (Finset.mem_powersetCard.mp heI).1
  · intro hempty e heH hsub
    have hmem : e ∈ H ∩ I.powersetCard k :=
      Finset.mem_inter.mpr ⟨heH, Finset.mem_powersetCard.mpr ⟨hsub, hH.edge_card heH⟩⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty e hmem

/-- The family of all `H`-independent subsets of `X`. -/
noncomputable def indepSets (X : Finset V) (H : Finset (Finset V)) : Finset (Finset V) :=
  X.powerset.filter (IsIndependent H)

/-- The family of all `m`-element `H`-independent subsets of `X`. -/
noncomputable def indepSetsCard (X : Finset V) (H : Finset (Finset V)) (m : ℕ) :
    Finset (Finset V) :=
  (X.powersetCard m).filter (IsIndependent H)

/-- The subhypergraph of `H` induced on `C`, consisting of all edges contained in `C`. -/
noncomputable def induced (H : Finset (Finset V)) (C : Finset V) : Finset (Finset V) :=
  H.filter (· ⊆ C)

lemma induced_subset (H : Finset (Finset V)) (C : Finset V) : induced H C ⊆ H :=
  Finset.filter_subset _ _

lemma isUniform_induced {X C : Finset V} {k : ℕ} {H : Finset (Finset V)}
    (hH : IsUniform X k H) : IsUniform C k (induced H C) := by
  intro e he
  rcases Finset.mem_filter.mp he with ⟨heH, heC⟩
  exact Finset.mem_powersetCard.mpr ⟨heC, hH.edge_card heH⟩

lemma indepSets_induced_of_subset {C : Finset V} {H : Finset (Finset V)} {I : Finset V}
    (hIC : I ⊆ C) (hI : IsIndependent H I) : I ∈ indepSets C (induced H C) := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIC, ?_⟩
  intro e he hsub
  exact hI e (induced_subset H C he) hsub

/-- The link hypergraph of a vertex set `u` in `H`: `{e \ u : e ∈ H, u ⊆ e}`. -/
noncomputable def link (H : Finset (Finset V)) (u : Finset V) : Finset (Finset V) :=
  (H.filter (u ⊆ ·)).image (· \ u)

/-- The codegree of a vertex set `u` in `H`: `|link H u|`. -/
noncomputable def deg (H : Finset (Finset V)) (u : Finset V) : ℕ :=
  (link H u).card

/-- The degree of a single vertex `x` in `H`. -/
noncomputable def vertexDeg (H : Finset (Finset V)) (x : V) : ℕ :=
  deg H {x}

/-- The fiber of `H` over a family `U` of vertex sets: `⋃_{u ∈ U} link H u`. -/
noncomputable def fiber (H : Finset (Finset V)) (U : Finset (Finset V)) : Finset (Finset V) :=
  U.biUnion (link H)

/-- The vertex fiber `H_F = ⋃_{x ∈ F} link H {x}` (BDTT Notation 2). -/
noncomputable def vertexFiber (H : Finset (Finset V)) (F : Finset V) : Finset (Finset V) :=
  F.biUnion (fun x => link H {x})

/-- The edges `[U, W]_H = {e ∈ H : ∃ u ∈ U, ∃ w ∈ W, e = u ∪ w}` (BDTT Notation 2). -/
noncomputable def pairEdges (H U W : Finset (Finset V)) : Finset (Finset V) :=
  H.filter (fun e => ∃ u ∈ U, ∃ w ∈ W, e = u ∪ w)

/-- All edges of `H` containing some member of `W`. -/
noncomputable def supEdges (H W : Finset (Finset V)) : Finset (Finset V) :=
  H.filter (fun e => ∃ w ∈ W, w ⊆ e)

/-- Maximum `ℓ`-codegree `Δ_ℓ(H) = max_{u ∈ [X]^ℓ} deg_H(u)`. -/
noncomputable def maxCodeg (X : Finset V) (H : Finset (Finset V)) (ℓ : ℕ) : ℕ :=
  (X.powersetCard ℓ).sup (deg H)

/-- Average vertex degree `k * |H| / |X|` of a `k`-uniform hypergraph `H` on `X`. -/
noncomputable def avgDeg (X : Finset V) (H : Finset (Finset V)) (k : ℕ) : ℝ :=
  (k : ℝ) * (H.card : ℝ) / (X.card : ℝ)

/-- Saxton–Thomason normalized codegree parameter
`δ(H, τ) = (2^(r choose 2) - 1) * ∑_{j=2}^r 2^(-((j-1) choose 2)) * Δ_j(H) / (τ^(j-1) * d_avg)`. -/
noncomputable def stCodegParam (X : Finset V) (H : Finset (Finset V)) (r : ℕ) (τ : ℝ) : ℝ :=
  ((2 ^ Nat.choose r 2 - 1 : ℕ) : ℝ) *
    ∑ j ∈ Finset.Icc 2 r,
      ((2 : ℝ) ^ (-(Nat.choose (j - 1) 2 : ℤ)) * (maxCodeg X H j : ℝ)) /
        (τ ^ (j - 1) * avgDeg X H r)

lemma stCodegParam_nonneg (X : Finset V) (H : Finset (Finset V)) (r : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ stCodegParam X H r τ := by
  unfold stCodegParam
  refine mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun j _ => ?_)
  refine div_nonneg (mul_nonneg (zpow_nonneg (by norm_num) _) (Nat.cast_nonneg _)) ?_
  exact mul_nonneg (pow_nonneg hτ _) (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _))

lemma deg_eq_card_filter (H : Finset (Finset V)) (u : Finset V) :
    deg H u = (H.filter (u ⊆ ·)).card := by
  unfold deg link
  refine Finset.card_image_of_injOn ?_
  intro e₁ he₁ e₂ he₂ heq
  have hu₁ : u ⊆ e₁ := (Finset.mem_filter.mp he₁).2
  have hu₂ : u ⊆ e₂ := (Finset.mem_filter.mp he₂).2
  calc e₁ = (e₁ \ u) ∪ u := (Finset.sdiff_union_of_subset hu₁).symm
    _ = (e₂ \ u) ∪ u := by dsimp only at heq; rw [heq]
    _ = e₂ := Finset.sdiff_union_of_subset hu₂

lemma deg_mono {H₁ H₂ : Finset (Finset V)} (hsub : H₁ ⊆ H₂) (u : Finset V) :
    deg H₁ u ≤ deg H₂ u := by
  rw [deg_eq_card_filter, deg_eq_card_filter]
  exact Finset.card_le_card (Finset.filter_subset_filter _ hsub)

lemma deg_union_le (H₁ H₂ : Finset (Finset V)) (u : Finset V) :
    deg (H₁ ∪ H₂) u ≤ deg H₁ u + deg H₂ u := by
  rw [deg_eq_card_filter, deg_eq_card_filter, deg_eq_card_filter, Finset.filter_union]
  exact Finset.card_union_le _ _

lemma deg_le_maxCodeg {X : Finset V} {H : Finset (Finset V)} {ℓ : ℕ} {u : Finset V}
    (hu : u ∈ X.powersetCard ℓ) : deg H u ≤ maxCodeg X H ℓ :=
  Finset.le_sup (f := deg H) hu

lemma maxCodeg_mono {X : Finset V} {H₁ H₂ : Finset (Finset V)} (hsub : H₁ ⊆ H₂) (ℓ : ℕ) :
    maxCodeg X H₁ ℓ ≤ maxCodeg X H₂ ℓ :=
  Finset.sup_mono_fun fun u _ => deg_mono hsub u

lemma link_mono {H₁ H₂ : Finset (Finset V)} (hsub : H₁ ⊆ H₂) (u : Finset V) :
    link H₁ u ⊆ link H₂ u :=
  Finset.image_subset_image (Finset.filter_subset_filter _ hsub)

lemma vertexFiber_mono {H : Finset (Finset V)} {F₁ F₂ : Finset V} (hsub : F₁ ⊆ F₂) :
    vertexFiber H F₁ ⊆ vertexFiber H F₂ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ hsub

lemma vertexFiber_union (H : Finset (Finset V)) (F₁ F₂ : Finset V) :
    vertexFiber H (F₁ ∪ F₂) = vertexFiber H F₁ ∪ vertexFiber H F₂ :=
  Finset.union_biUnion

lemma vertexFiber_empty (H : Finset (Finset V)) : vertexFiber H ∅ = ∅ := by
  simp [vertexFiber]

lemma isUniform_link {X u : Finset V} {k ℓ : ℕ} {H : Finset (Finset V)}
    (hH : IsUniform X k H) (hu : u.card = ℓ) :
    IsUniform X (k - ℓ) (link H u) := by
  intro v hv
  rcases Finset.mem_image.mp hv with ⟨e, he, rfl⟩
  rcases Finset.mem_filter.mp he with ⟨heH, hue⟩
  refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans (hH.edge_subset heH), ?_⟩
  rw [Finset.card_sdiff_of_subset hue, hH.edge_card heH, hu]

lemma isUniform_vertexFiber {X F : Finset V} {k : ℕ} {H : Finset (Finset V)}
    (hH : IsUniform X k H) :
    IsUniform X (k - 1) (vertexFiber H F) := by
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨x, _, hxv⟩
  exact isUniform_link hH (Finset.card_singleton x) hxv

lemma isIndependent_of_subset_vertexFiber {H G : Finset (Finset V)} {F I : Finset V}
    (hFI : F ⊆ I) (hG : G ⊆ vertexFiber H F) (hI : IsIndependent H I) :
    IsIndependent G I := by
  intro v hvG hvI
  rcases Finset.mem_biUnion.mp (hG hvG) with ⟨x, hxF, hxv⟩
  rcases Finset.mem_image.mp hxv with ⟨e, he, rfl⟩
  rcases Finset.mem_filter.mp he with ⟨heH, hxe⟩
  refine hI e heH ?_
  intro y hy
  by_cases hyx : y = x
  · exact hyx ▸ hFI hxF
  · exact hvI (Finset.mem_sdiff.mpr ⟨hy, by simp [hyx]⟩)

lemma deg_link_self_eq_zero {H : Finset (Finset V)} {x : V} {u : Finset V} (hxu : x ∈ u) :
    deg (link H {x}) u = 0 := by
  rw [deg_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv huv
  rcases Finset.mem_image.mp hv with ⟨e, _, rfl⟩
  exact (Finset.mem_sdiff.mp (huv hxu)).2 (Finset.mem_singleton_self x)

lemma deg_link_eq {H : Finset (Finset V)} {x : V} {u : Finset V} (hxu : x ∉ u) :
    deg (link H {x}) u = deg H (insert x u) := by
  rw [deg_eq_card_filter, deg_eq_card_filter]
  refine (Finset.card_bij (fun e _ => e \ {x}) ?_ ?_ ?_).symm
  · intro e he
    rcases Finset.mem_filter.mp he with ⟨heH, hsub⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
      ⟨heH, Finset.singleton_subset_iff.mpr (hsub (Finset.mem_insert_self x u))⟩, rfl⟩, ?_⟩
    intro y hy
    refine Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_insert_of_mem hy), ?_⟩
    simp [show y ≠ x from fun h => hxu (h ▸ hy)]
  · intro e₁ he₁ e₂ he₂ heq
    have hx₁ : ({x} : Finset V) ⊆ e₁ :=
      Finset.singleton_subset_iff.mpr ((Finset.mem_filter.mp he₁).2 (Finset.mem_insert_self x u))
    have hx₂ : ({x} : Finset V) ⊆ e₂ :=
      Finset.singleton_subset_iff.mpr ((Finset.mem_filter.mp he₂).2 (Finset.mem_insert_self x u))
    calc e₁ = (e₁ \ {x}) ∪ {x} := (Finset.sdiff_union_of_subset hx₁).symm
      _ = (e₂ \ {x}) ∪ {x} := by rw [heq]
      _ = e₂ := Finset.sdiff_union_of_subset hx₂
  · intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hvlink, huv⟩
    rcases Finset.mem_image.mp hvlink with ⟨e, he, rfl⟩
    rcases Finset.mem_filter.mp he with ⟨heH, hxe⟩
    refine ⟨e, Finset.mem_filter.mpr ⟨heH, ?_⟩, rfl⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hyu
    · exact Finset.singleton_subset_iff.mp hxe
    · exact (Finset.mem_sdiff.mp (huv hyu)).1

lemma card_vertexFiber_le {X F : Finset V} {H : Finset (Finset V)} (hFX : F ⊆ X) :
    (vertexFiber H F).card ≤ F.card * maxCodeg X H 1 := by
  calc (vertexFiber H F).card
      ≤ ∑ x ∈ F, (link H {x}).card := Finset.card_biUnion_le
    _ = ∑ x ∈ F, deg H {x} := rfl
    _ ≤ ∑ _x ∈ F, maxCodeg X H 1 := by
        refine Finset.sum_le_sum fun x hx => deg_le_maxCodeg ?_
        exact Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr (hFX hx),
          Finset.card_singleton x⟩
    _ = F.card * maxCodeg X H 1 := by simp

lemma card_supEdges_le {X : Finset V} {W H : Finset (Finset V)} {ℓ : ℕ}
    (hW : IsUniform X ℓ W) :
    (supEdges H W).card ≤ W.card * maxCodeg X H ℓ := by
  have hsub : supEdges H W ⊆ W.biUnion (fun w => H.filter (w ⊆ ·)) := by
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heH, w, hwW, hwe⟩
    exact Finset.mem_biUnion.mpr ⟨w, hwW, Finset.mem_filter.mpr ⟨heH, hwe⟩⟩
  calc (supEdges H W).card
      ≤ (W.biUnion (fun w => H.filter (w ⊆ ·))).card := Finset.card_le_card hsub
    _ ≤ ∑ w ∈ W, (H.filter (w ⊆ ·)).card := Finset.card_biUnion_le
    _ = ∑ w ∈ W, deg H w := by
        refine Finset.sum_congr rfl fun w _ => (deg_eq_card_filter H w).symm
    _ ≤ ∑ _w ∈ W, maxCodeg X H ℓ := Finset.sum_le_sum fun w hw => deg_le_maxCodeg (hW hw)
    _ = W.card * maxCodeg X H ℓ := by simp

lemma card_le_sum_deg_of_nonempty {X : Finset V} {k : ℕ} {H : Finset (Finset V)}
    (hH : IsUniform X k H) (hk : 1 ≤ k) :
    H.card ≤ ∑ x ∈ X, deg H {x} := by
  have hsub : H ⊆ X.biUnion (fun x => H.filter ({x} ⊆ ·)) := by
    intro e he
    have hne : e.Nonempty := Finset.card_pos.mp (by rw [hH.edge_card he]; omega)
    rcases hne with ⟨x, hx⟩
    exact Finset.mem_biUnion.mpr
      ⟨x, hH.edge_subset he hx, Finset.mem_filter.mpr ⟨he, Finset.singleton_subset_iff.mpr hx⟩⟩
  calc H.card
      ≤ (X.biUnion (fun x => H.filter ({x} ⊆ ·))).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ X, (H.filter ({x} ⊆ ·)).card := Finset.card_biUnion_le
    _ = ∑ x ∈ X, deg H {x} := Finset.sum_congr rfl fun x _ => (deg_eq_card_filter H {x}).symm

lemma card_pairEdges_eq_supEdges {X : Finset V} {W H : Finset (Finset V)} {k ℓ : ℕ}
    (hH : IsUniform X k H) (hW : IsUniform X ℓ W) (_hℓ : ℓ ≤ k) :
    pairEdges H W (X.powersetCard (k - ℓ)) = supEdges H W := by
  ext e
  simp only [pairEdges, supEdges, Finset.mem_filter]
  constructor
  · rintro ⟨heH, w, hwW, v, _, rfl⟩
    exact ⟨heH, w, hwW, Finset.subset_union_left⟩
  · rintro ⟨heH, w, hwW, hwe⟩
    refine ⟨heH, w, hwW, e \ w, ?_, (Finset.union_sdiff_of_subset hwe).symm⟩
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset.trans (hH.edge_subset heH), ?_⟩
    rw [Finset.card_sdiff_of_subset hwe, hH.edge_card heH, hW.edge_card hwW]

lemma double_count_deg {X : Finset V} {m ℓ : ℕ} {H : Finset (Finset V)}
    (hH : IsUniform X m H) :
    ∑ u ∈ X.powersetCard ℓ, deg H u = H.card * Nat.choose m ℓ := by
  calc ∑ u ∈ X.powersetCard ℓ, deg H u
      = ∑ u ∈ X.powersetCard ℓ, (H.filter (u ⊆ ·)).card :=
        Finset.sum_congr rfl fun u _ => deg_eq_card_filter H u
    _ = ∑ u ∈ X.powersetCard ℓ, ∑ e ∈ H, if u ⊆ e then 1 else 0 := by
        refine Finset.sum_congr rfl fun u _ => by rw [Finset.card_filter]
    _ = ∑ e ∈ H, ∑ u ∈ X.powersetCard ℓ, if u ⊆ e then 1 else 0 := Finset.sum_comm
    _ = ∑ e ∈ H, ((X.powersetCard ℓ).filter (· ⊆ e)).card := by
        refine Finset.sum_congr rfl fun e _ => by rw [Finset.card_filter]
    _ = ∑ e ∈ H, (e.powersetCard ℓ).card := by
        refine Finset.sum_congr rfl fun e he => ?_
        congr 1; ext u
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        exact ⟨fun ⟨⟨_, hc⟩, hsub⟩ => ⟨hsub, hc⟩,
          fun ⟨hsub, hc⟩ => ⟨⟨hsub.trans (hH.edge_subset he), hc⟩, hsub⟩⟩
    _ = ∑ e ∈ H, Nat.choose m ℓ := by
        refine Finset.sum_congr rfl fun e he => by
          rw [Finset.card_powersetCard, hH.edge_card he]
    _ = H.card * Nat.choose m ℓ := by simp

/-- `H` is `δ`-bounded (relative to `X` and uniformity `k`) if
`Δ_ℓ(H) ≤ |X|^((k - ℓ) * δ)` for every `1 ≤ ℓ < k` (BDTT Definition 4.b). -/
def IsDeltaBounded (X : Finset V) (k : ℕ) (H : Finset (Finset V)) (δ : ℝ) : Prop :=
  ∀ ℓ, 1 ≤ ℓ → ℓ < k → (maxCodeg X H ℓ : ℝ) ≤ (X.card : ℝ) ^ (((k - ℓ : ℕ) : ℝ) * δ)

lemma isDeltaBounded_one (X : Finset V) (H : Finset (Finset V)) (δ : ℝ) :
    IsDeltaBounded X 1 H δ := by
  intro ℓ h1 h2; omega

lemma isDeltaBounded_empty (X : Finset V) (k : ℕ) (δ : ℝ) :
    IsDeltaBounded X k ∅ δ := by
  intro ℓ _ _
  have h0 : maxCodeg X (∅ : Finset (Finset V)) ℓ = 0 := by
    simp [maxCodeg, deg, link]
  rw [h0, Nat.cast_zero]
  exact Real.rpow_nonneg (Nat.cast_nonneg _) _

lemma isDeltaBounded_mono_edges {X : Finset V} {k : ℕ} {H₁ H₂ : Finset (Finset V)} {δ : ℝ}
    (hsub : H₁ ⊆ H₂) (hH₂ : IsDeltaBounded X k H₂ δ) : IsDeltaBounded X k H₁ δ := by
  intro ℓ h1 h2
  calc (maxCodeg X H₁ ℓ : ℝ) ≤ (maxCodeg X H₂ ℓ : ℝ) := by exact_mod_cast maxCodeg_mono hsub ℓ
    _ ≤ (X.card : ℝ) ^ (((k - ℓ : ℕ) : ℝ) * δ) := hH₂ ℓ h1 h2

lemma isDeltaBounded_mono_delta {X : Finset V} {k : ℕ} {H : Finset (Finset V)} {δ₁ δ₂ : ℝ}
    (hX : 1 ≤ X.card) (hδ : δ₁ ≤ δ₂) (hH : IsDeltaBounded X k H δ₁) :
    IsDeltaBounded X k H δ₂ := by
  intro ℓ h1 h2
  calc (maxCodeg X H ℓ : ℝ)
      ≤ (X.card : ℝ) ^ (((k - ℓ : ℕ) : ℝ) * δ₁) := hH ℓ h1 h2
    _ ≤ (X.card : ℝ) ^ (((k - ℓ : ℕ) : ℝ) * δ₂) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hX)
          (mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _))

lemma IsDeltaBounded.deg_le {X : Finset V} {k ℓ : ℕ} {H : Finset (Finset V)} {δ : ℝ}
    (hH : IsDeltaBounded X k H δ) (h1 : 1 ≤ ℓ) (h2 : ℓ < k)
    {u : Finset V} (hu : u ∈ X.powersetCard ℓ) :
    (deg H u : ℝ) ≤ (X.card : ℝ) ^ (((k - ℓ : ℕ) : ℝ) * δ) :=
  (by exact_mod_cast deg_le_maxCodeg hu : (deg H u : ℝ) ≤ (maxCodeg X H ℓ : ℝ)).trans (hH ℓ h1 h2)

/-- Logarithmic degree `δ_X(H) = max(0, max_{1 ≤ ℓ < k} (1 / (k - ℓ)) * log_|X| Δ_ℓ(H))`
(BDTT Definition 4.a, clamped below at `0` so empty hypergraphs have `logDeg = 0`). -/
noncomputable def logDeg (X : Finset V) (k : ℕ) (H : Finset (Finset V)) : ℝ :=
  if h : 2 ≤ k then
    max 0 (((Finset.Ico 1 k).image fun ℓ =>
      logBase (X.card : ℝ) (maxCodeg X H ℓ : ℝ) / ((k - ℓ : ℕ) : ℝ)).max'
      (by
        refine Finset.Nonempty.image ?_ _
        exact ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩))
  else 0

lemma logDeg_nonneg (X : Finset V) (k : ℕ) (H : Finset (Finset V)) : 0 ≤ logDeg X k H := by
  unfold logDeg
  split_ifs
  · exact le_max_left _ _
  · exact le_rfl

lemma isDeltaBounded_iff_logDeg_le {X : Finset V} {k : ℕ} {H : Finset (Finset V)} {δ : ℝ}
    (hX : 2 ≤ X.card) (hδ : 0 ≤ δ) :
    IsDeltaBounded X k H δ ↔ logDeg X k H ≤ δ := by
  have hN : (2 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hX
  unfold logDeg IsDeltaBounded
  split_ifs with hk
  · rw [max_le_iff]
    refine ⟨fun h => ⟨hδ, Finset.max'_le _ _ _ ?_⟩, fun ⟨_, hmax⟩ ℓ h1 h2 => ?_⟩
    · intro y hy
      rcases Finset.mem_image.mp hy with ⟨ℓ, hℓ, rfl⟩
      rcases Finset.mem_Ico.mp hℓ with ⟨h1, h2⟩
      have hpos : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h2
      rw [div_le_iff₀ hpos, mul_comm]
      by_cases h0 : maxCodeg X H ℓ = 0
      · rw [h0, Nat.cast_zero, logBase, Real.log_zero, zero_div]
        exact mul_nonneg (le_of_lt hpos) hδ
      · exact (le_rpow_iff_logBase_le hN (by exact_mod_cast Nat.pos_of_ne_zero h0)).mp (h ℓ h1 h2)
    · by_cases h0 : maxCodeg X H ℓ = 0
      · rw [h0, Nat.cast_zero]
        exact Real.rpow_nonneg (by linarith) _
      · have hpos : (0 : ℝ) < ((k - ℓ : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt h2
        have hmem : logBase (X.card : ℝ) (maxCodeg X H ℓ : ℝ) / ((k - ℓ : ℕ) : ℝ) ≤ δ :=
          (Finset.le_max' _ _ (Finset.mem_image.mpr
            ⟨ℓ, Finset.mem_Ico.mpr ⟨h1, h2⟩, rfl⟩)).trans hmax
        rw [div_le_iff₀ hpos, mul_comm] at hmem
        exact (le_rpow_iff_logBase_le hN (by exact_mod_cast Nat.pos_of_ne_zero h0)).mpr hmem
  · exact ⟨fun _ => hδ, fun _ ℓ h1 h2 => by omega⟩

/-- Maximum cardinality `|H|_δ` of a `δ`-bounded subhypergraph of `H` (BDTT Definition 4.c). -/
noncomputable def maxBoundedCard (X : Finset V) (k : ℕ) (H : Finset (Finset V)) (δ : ℝ) : ℕ :=
  (H.powerset.filter (fun H' => IsDeltaBounded X k H' δ)).sup Finset.card

lemma card_le_maxBoundedCard {X : Finset V} {k : ℕ} {H H' : Finset (Finset V)} {δ : ℝ}
    (hsub : H' ⊆ H) (hbdd : IsDeltaBounded X k H' δ) :
    H'.card ≤ maxBoundedCard X k H δ :=
  Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub, hbdd⟩)

lemma exists_deltaBounded_subset (X : Finset V) (k : ℕ) (H : Finset (Finset V)) (δ : ℝ) :
    ∃ H' ⊆ H, IsDeltaBounded X k H' δ ∧ H'.card = maxBoundedCard X k H δ := by
  have hne : (H.powerset.filter (fun H' => IsDeltaBounded X k H' δ)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, isDeltaBounded_empty X k δ⟩⟩
  obtain ⟨H', hH', hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rcases Finset.mem_filter.mp hH' with ⟨hsub, hbdd⟩
  exact ⟨H', Finset.mem_powerset.mp hsub, hbdd, hsup.symm⟩

lemma maxBoundedCard_one {X : Finset V} {H : Finset (Finset V)} {δ : ℝ} :
    maxBoundedCard X 1 H δ = H.card :=
  le_antisymm
    (by
      obtain ⟨H', hsub, _, hcard⟩ := exists_deltaBounded_subset X 1 H δ
      rw [← hcard]; exact Finset.card_le_card hsub)
    (card_le_maxBoundedCard Finset.Subset.rfl (isDeltaBounded_one X H δ))

lemma maxBoundedCard_empty (X : Finset V) (k : ℕ) (δ : ℝ) :
    maxBoundedCard X k ∅ δ = 0 := by
  obtain ⟨H', hsub, _, hcard⟩ := exists_deltaBounded_subset X k ∅ δ
  rw [← hcard, Finset.subset_empty.mp hsub, Finset.card_empty]

/-- `H` is `(δ, ε)`-homogeneous on `X` (BDTT Definition 4.d) if it is `k`-uniform on `X`,
`δ`-bounded, and `|X|^(1 + (k - 1) * δ - ε) ≤ |H|`. -/
def IsHomogeneous (X : Finset V) (k : ℕ) (H : Finset (Finset V)) (δ ε : ℝ) : Prop :=
  IsUniform X k H ∧
    IsDeltaBounded X k H δ ∧
    (X.card : ℝ) ^ (1 + ((k - 1 : ℕ) : ℝ) * δ - ε) ≤ (H.card : ℝ)

lemma isHomogeneous_iff_logBase {X : Finset V} {k : ℕ} {H : Finset (Finset V)} {δ ε : ℝ}
    (hX : 2 ≤ X.card) (hHne : H.Nonempty) :
    IsHomogeneous X k H δ ε ↔
      IsUniform X k H ∧ IsDeltaBounded X k H δ ∧
        1 + ((k - 1 : ℕ) : ℝ) * δ - ε ≤ logBase (X.card : ℝ) (H.card : ℝ) := by
  have hN : (2 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hX
  have hpos : (0 : ℝ) < (H.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hHne
  unfold IsHomogeneous
  rw [rpow_le_iff_le_logBase hN hpos]

/-- Bridge from Saxton–Thomason normalized codegree parameter `stCodegParam` to BDTT
`IsHomogeneous`: if `stCodegParam X H k τ ≤ 1 / K` with `τ = |X|^(-δ)`, `Δ_1 ≤ K * avgDeg`,
and `K * avgDeg ≤ |X|^((k - 1) * δ)`, then `H` is `δ`-bounded (and `(δ, ε)`-homogeneous). -/
lemma isDeltaBounded_of_stCodegParam_le {X : Finset V} {k : ℕ} {H : Finset (Finset V)}
    {δ K : ℝ} (hX : 1 ≤ X.card) (hk : 2 ≤ k) (hK : 1 ≤ K) (hH : H.Nonempty)
    (hΔ1 : (maxCodeg X H 1 : ℝ) ≤ K * avgDeg X H k)
    (havg_ub : K * avgDeg X H k ≤ (X.card : ℝ) ^ (((k - 1 : ℕ) : ℝ) * δ))
    (hst : stCodegParam X H k ((X.card : ℝ) ^ (-δ)) ≤ 1 / K) :
    IsDeltaBounded X k H δ := by
  set N : ℝ := (X.card : ℝ)
  set τ : ℝ := N ^ (-δ)
  have hNpos : 0 < N := by dsimp only [N]; exact_mod_cast hX
  have hKpos : 0 < K := by linarith
  have hτpos : 0 < τ := Real.rpow_pos_of_pos hNpos _
  have havg_pos : 0 < avgDeg X H k := by
    unfold avgDeg
    exact div_pos (mul_pos (by exact_mod_cast (show 0 < k by omega))
      (by exact_mod_cast Finset.card_pos.mpr hH)) hNpos
  intro ℓ hℓ1 hℓk
  by_cases h1 : ℓ = 1
  · subst h1
    exact hΔ1.trans havg_ub
  · have hℓ2 : 2 ≤ ℓ := by omega
    have hmem : ℓ ∈ Finset.Icc 2 k := Finset.mem_Icc.mpr ⟨hℓ2, le_of_lt hℓk⟩
    have hterm_nn : ∀ j ∈ Finset.Icc 2 k,
        0 ≤ ((2 : ℝ) ^ (-(Nat.choose (j - 1) 2 : ℤ)) * (maxCodeg X H j : ℝ)) /
              (τ ^ (j - 1) * avgDeg X H k) := fun j _ =>
      div_nonneg (mul_nonneg (zpow_nonneg (by norm_num) _) (Nat.cast_nonneg _))
        (mul_nonneg (pow_nonneg (le_of_lt hτpos) _) (le_of_lt havg_pos))
    have hterm_le :
        ((2 ^ Nat.choose k 2 - 1 : ℕ) : ℝ) *
          (((2 : ℝ) ^ (-(Nat.choose (ℓ - 1) 2 : ℤ)) * (maxCodeg X H ℓ : ℝ)) /
            (τ ^ (ℓ - 1) * avgDeg X H k)) ≤ 1 / K := by
      calc ((2 ^ Nat.choose k 2 - 1 : ℕ) : ℝ) *
            (((2 : ℝ) ^ (-(Nat.choose (ℓ - 1) 2 : ℤ)) * (maxCodeg X H ℓ : ℝ)) /
              (τ ^ (ℓ - 1) * avgDeg X H k))
          ≤ ((2 ^ Nat.choose k 2 - 1 : ℕ) : ℝ) *
              ∑ j ∈ Finset.Icc 2 k,
                ((2 : ℝ) ^ (-(Nat.choose (j - 1) 2 : ℤ)) * (maxCodeg X H j : ℝ)) /
                  (τ ^ (j - 1) * avgDeg X H k) :=
            mul_le_mul_of_nonneg_left (Finset.single_le_sum hterm_nn hmem) (Nat.cast_nonneg _)
        _ = stCodegParam X H k τ := rfl
        _ ≤ 1 / K := hst
    have hch_lt : Nat.choose (ℓ - 1) 2 < Nat.choose k 2 := by
      have hsub1 : ℓ - 1 ≤ k - 1 := by omega
      have h1 : Nat.choose (ℓ - 1) 2 ≤ Nat.choose (k - 1) 2 := Nat.choose_le_choose 2 hsub1
      have h2 : Nat.choose (k - 1) 2 < Nat.choose k 2 := by
        have hstep := Nat.choose_succ_succ (k - 1) 1
        rw [show (k - 1).succ = k by omega] at hstep
        change Nat.choose k 2 = Nat.choose (k - 1) 1 + Nat.choose (k - 1) 2 at hstep
        have hpos : 0 < Nat.choose (k - 1) 1 := by
          rw [Nat.choose_one_right]; omega
        omega
      omega
    have hpow_le : (2 : ℝ) ^ Nat.choose (ℓ - 1) 2 ≤ ((2 ^ Nat.choose k 2 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by
        have hlt : 2 ^ Nat.choose (ℓ - 1) 2 < 2 ^ Nat.choose k 2 :=
          Nat.pow_lt_pow_right (by norm_num) hch_lt
        omega : 2 ^ Nat.choose (ℓ - 1) 2 ≤ 2 ^ Nat.choose k 2 - 1)
    have hdiv_le :
        (maxCodeg X H ℓ : ℝ) / (τ ^ (ℓ - 1) * avgDeg X H k) ≤ 1 / K := by
      have hcancel : (2 : ℝ) ^ Nat.choose (ℓ - 1) 2 * (2 : ℝ) ^ (-(Nat.choose (ℓ - 1) 2 : ℤ)) = 1 := by
        rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (by positivity)]
      calc (maxCodeg X H ℓ : ℝ) / (τ ^ (ℓ - 1) * avgDeg X H k)
          = (2 : ℝ) ^ Nat.choose (ℓ - 1) 2 *
              (((2 : ℝ) ^ (-(Nat.choose (ℓ - 1) 2 : ℤ)) * (maxCodeg X H ℓ : ℝ)) /
                (τ ^ (ℓ - 1) * avgDeg X H k)) := by
            rw [mul_div_assoc', ← mul_assoc, hcancel, one_mul]
        _ ≤ ((2 ^ Nat.choose k 2 - 1 : ℕ) : ℝ) *
              (((2 : ℝ) ^ (-(Nat.choose (ℓ - 1) 2 : ℤ)) * (maxCodeg X H ℓ : ℝ)) /
                (τ ^ (ℓ - 1) * avgDeg X H k)) :=
            mul_le_mul_of_nonneg_right hpow_le (hterm_nn ℓ hmem)
        _ ≤ 1 / K := hterm_le
    have hmax_le : (maxCodeg X H ℓ : ℝ) ≤ (1 / K) * (τ ^ (ℓ - 1) * avgDeg X H k) :=
      (div_le_iff₀ (mul_pos (pow_pos hτpos _) havg_pos)).mp hdiv_le
    have havg_le : avgDeg X H k ≤ (X.card : ℝ) ^ (((k - 1 : ℕ) : ℝ) * δ) := by
      have : avgDeg X H k ≤ K * avgDeg X H k := le_mul_of_one_le_left (le_of_lt havg_pos) hK
      exact this.trans havg_ub
    have hτpow : τ ^ (ℓ - 1) = N ^ (-(((ℓ - 1 : ℕ) : ℝ) * δ)) := by
      rw [← Real.rpow_natCast τ (ℓ - 1), ← Real.rpow_mul (le_of_lt hNpos)]
      congr 1; ring
    have hexp : -(((ℓ - 1 : ℕ) : ℝ) * δ) + ((k - 1 : ℕ) : ℝ) * δ = ((k - ℓ : ℕ) : ℝ) * δ := by
      have hnat : ((k - 1 : ℕ) : ℝ) - ((ℓ - 1 : ℕ) : ℝ) = ((k - ℓ : ℕ) : ℝ) := by
        rw [← Nat.cast_sub (by omega : ℓ - 1 ≤ k - 1)]
        congr 1; omega
      calc -(((ℓ - 1 : ℕ) : ℝ) * δ) + ((k - 1 : ℕ) : ℝ) * δ
          = (((k - 1 : ℕ) : ℝ) - ((ℓ - 1 : ℕ) : ℝ)) * δ := by ring
        _ = ((k - ℓ : ℕ) : ℝ) * δ := by rw [hnat]
    calc (maxCodeg X H ℓ : ℝ)
        ≤ (1 / K) * (τ ^ (ℓ - 1) * avgDeg X H k) := hmax_le
      _ ≤ 1 * (τ ^ (ℓ - 1) * avgDeg X H k) :=
          mul_le_mul_of_nonneg_right (div_le_one_of_le₀ hK (le_of_lt hKpos))
            (mul_nonneg (pow_nonneg (le_of_lt hτpos) _) (le_of_lt havg_pos))
      _ = τ ^ (ℓ - 1) * avgDeg X H k := one_mul _
      _ ≤ τ ^ (ℓ - 1) * N ^ (((k - 1 : ℕ) : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left havg_le (pow_nonneg (le_of_lt hτpos) _)
      _ = N ^ (-(((ℓ - 1 : ℕ) : ℝ) * δ)) * N ^ (((k - 1 : ℕ) : ℝ) * δ) := by rw [hτpow]
      _ = N ^ (((k - ℓ : ℕ) : ℝ) * δ) := by rw [← Real.rpow_add hNpos, hexp]

lemma isHomogeneous_of_stCodegParam_le {X : Finset V} {k : ℕ} {H : Finset (Finset V)}
    {δ K ε : ℝ} (hX : 1 ≤ X.card) (hk : 2 ≤ k) (hK : 1 ≤ K) (hH_unif : IsUniform X k H)
    (hH_ne : H.Nonempty)
    (hΔ1 : (maxCodeg X H 1 : ℝ) ≤ K * avgDeg X H k)
    (havg_ub : K * avgDeg X H k ≤ (X.card : ℝ) ^ (((k - 1 : ℕ) : ℝ) * δ))
    (hH_lb : (X.card : ℝ) ^ (1 + ((k - 1 : ℕ) : ℝ) * δ - ε) ≤ (H.card : ℝ))
    (hst : stCodegParam X H k ((X.card : ℝ) ^ (-δ)) ≤ 1 / K) :
    IsHomogeneous X k H δ ε :=
  ⟨hH_unif, isDeltaBounded_of_stCodegParam_le hX hk hK hH_ne hΔ1 havg_ub hst, hH_lb⟩

/-- The set `∇_t^δ(H')` of `t`-subsets `u ∈ [X]^t` with `deg_{H'}(u) ≥ |X|^((k' - t) * δ)`
(BDTT Definition 19). -/
noncomputable def heavySet (X : Finset V) (H' : Finset (Finset V)) (k' t : ℕ) (δ : ℝ) :
    Finset (Finset V) :=
  (X.powersetCard t).filter fun u => (X.card : ℝ) ^ (((k' - t : ℕ) : ℝ) * δ) ≤ (deg H' u : ℝ)

lemma heavySet_isUniform (X : Finset V) (H' : Finset (Finset V)) (k' t : ℕ) (δ : ℝ) :
    IsUniform X t (heavySet X H' k' t δ) :=
  Finset.filter_subset _ _

end UniformHypergraphs

/-! ## Section 2: Fingerprints, Prints, Containers & BDTT Theorem 8 -/

section BDTTContainers

variable {V : Type*}

/-- A `π`-fingerprint in `X` is a subset `F ⊆ X` with `|F| ≤ |X|^π` (BDTT Definition 5). -/
def IsFingerprint (X : Finset V) (π : ℝ) (F : Finset V) : Prop :=
  F ⊆ X ∧ (F.card : ℝ) ≤ (X.card : ℝ) ^ π

/-- The finset of all `π`-fingerprints in `X`. -/
noncomputable def fingerprints (X : Finset V) (π : ℝ) : Finset (Finset V) :=
  X.powerset.filter fun F => (F.card : ℝ) ≤ (X.card : ℝ) ^ π

lemma mem_fingerprints_iff {X : Finset V} {π : ℝ} {F : Finset V} :
    F ∈ fingerprints X π ↔ IsFingerprint X π F := by
  simp [fingerprints, IsFingerprint]

lemma fingerprints_empty_mem (X : Finset V) (π : ℝ) : ∅ ∈ fingerprints X π := by
  rw [mem_fingerprints_iff]
  exact ⟨Finset.empty_subset X, by simp [Real.rpow_nonneg (Nat.cast_nonneg _)]⟩

lemma card_fingerprints (X : Finset V) (π : ℝ) :
    (fingerprints X π).card =
      ∑ i ∈ Finset.range (Nat.floor ((X.card : ℝ) ^ π) + 1), X.card.choose i := by
  have hpart : fingerprints X π =
      (Finset.range (Nat.floor ((X.card : ℝ) ^ π) + 1)).biUnion (fun i => X.powersetCard i) := by
    ext F
    simp only [fingerprints, Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard]
    constructor
    · rintro ⟨hFX, hcard⟩
      refine ⟨F.card, Nat.lt_succ_of_le ?_, hFX, rfl⟩
      exact Nat.le_floor hcard
    · rintro ⟨i, hi, hFX, hcard⟩
      refine ⟨hFX, ?_⟩
      rw [hcard]
      exact (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hi)).trans
        (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) π))
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => Finset.card_powersetCard i X
  · intro i _ j _ hij
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro F hFi hFj
    exact hij ((Finset.mem_powersetCard.mp hFi).2.symm.trans (Finset.mem_powersetCard.mp hFj).2)

/-- Union `⋃ F` of the fingerprints in a print `P`. -/
noncomputable def printUnion (P : List (Finset V)) : Finset V :=
  P.foldr (· ∪ ·) ∅

lemma printUnion_nil : printUnion ([] : List (Finset V)) = ∅ := rfl

lemma printUnion_cons (F : Finset V) (P : List (Finset V)) :
    printUnion (F :: P) = F ∪ printUnion P := rfl

lemma mem_printUnion {P : List (Finset V)} {x : V} :
    x ∈ printUnion P ↔ ∃ F ∈ P, x ∈ F := by
  induction P with
  | nil => simp [printUnion]
  | cons F P ih =>
    rw [printUnion_cons, Finset.mem_union, ih]
    simp

/-- A `(π, k)`-print in `X` is a list of at most `k - 1` `π`-fingerprints (BDTT Definition 5). -/
def IsPrint (X : Finset V) (π : ℝ) (k : ℕ) (P : List (Finset V)) : Prop :=
  P.length ≤ k - 1 ∧ ∀ F ∈ P, IsFingerprint X π F

lemma card_printUnion_le {X : Finset V} {π : ℝ} {k : ℕ} {P : List (Finset V)}
    (hP : IsPrint X π k P) :
    (printUnion P).card ≤ (k - 1) * Nat.floor ((X.card : ℝ) ^ π) := by
  have hlen : ∀ (L : List (Finset V)),
      (∀ F ∈ L, F.card ≤ Nat.floor ((X.card : ℝ) ^ π)) →
      (printUnion L).card ≤ L.length * Nat.floor ((X.card : ℝ) ^ π) := by
    intro L
    induction L with
    | nil => simp [printUnion]
    | cons F L ih =>
      intro hF
      rw [printUnion_cons, List.length_cons, Nat.succ_mul]
      calc (F ∪ printUnion L).card
          ≤ F.card + (printUnion L).card := Finset.card_union_le _ _
        _ ≤ Nat.floor ((X.card : ℝ) ^ π) + L.length * Nat.floor ((X.card : ℝ) ^ π) :=
            Nat.add_le_add (hF F List.mem_cons_self) (ih fun G hG => hF G (List.mem_cons_of_mem F hG))
        _ = L.length * Nat.floor ((X.card : ℝ) ^ π) + Nat.floor ((X.card : ℝ) ^ π) := by ring
  calc (printUnion P).card
      ≤ P.length * Nat.floor ((X.card : ℝ) ^ π) :=
        hlen P fun F hF => Nat.le_floor (hP.2 F hF).2
    _ ≤ (k - 1) * Nat.floor ((X.card : ℝ) ^ π) := Nat.mul_le_mul_right _ hP.1

lemma printUnion_subset {X : Finset V} {π : ℝ} {k : ℕ} {P : List (Finset V)}
    (hP : IsPrint X π k P) : printUnion P ⊆ X := by
  intro x hx
  rcases mem_printUnion.mp hx with ⟨F, hF, hxF⟩
  exact (hP.2 F hF).1 hxF

/-- Finite set of all lists of length `ℓ` drawn from `S`. -/
noncomputable def listsOfLen {α : Type*} (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => (listsOfLen S n).biUnion fun l => S.image (· :: l)

lemma mem_listsOfLen {α : Type*} {S : Finset α} {ℓ : ℕ} {l : List α} :
    l ∈ listsOfLen S ℓ ↔ l.length = ℓ ∧ ∀ x ∈ l, x ∈ S := by
  induction ℓ generalizing l with
  | zero =>
    constructor <;> simp +contextual [listsOfLen]
  | succ n ih =>
    simp only [listsOfLen, Finset.mem_biUnion, Finset.mem_image, ih]
    constructor
    · rintro ⟨l', ⟨hlen, hmem⟩, x, hx, rfl⟩
      refine ⟨by simp [hlen], ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hx
      · exact hmem y hy'
    · intro ⟨hlen, hmem⟩
      cases l with
      | nil => simp at hlen
      | cons x l' =>
        refine ⟨l', ⟨by simpa using hlen, fun y hy => hmem y (List.mem_cons_of_mem x hy)⟩,
          x, hmem x List.mem_cons_self, rfl⟩

lemma card_listsOfLen {α : Type*} (S : Finset α) (ℓ : ℕ) :
    (listsOfLen S ℓ).card = S.card ^ ℓ := by
  induction ℓ with
  | zero => simp [listsOfLen]
  | succ n ih =>
    simp only [listsOfLen]
    rw [Finset.card_biUnion]
    · calc ∑ l ∈ listsOfLen S n, (S.image (· :: l)).card
          = ∑ _l ∈ listsOfLen S n, S.card := by
            refine Finset.sum_congr rfl fun l _ =>
              Finset.card_image_of_injective S fun _ _ h => (List.cons.inj h).1
        _ = (listsOfLen S n).card * S.card := by simp
        _ = S.card ^ (n + 1) := by rw [ih, pow_succ]
    · intro l₁ _ l₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro l hl₁ hl₂
      rcases Finset.mem_image.mp hl₁ with ⟨x₁, _, rfl⟩
      rcases Finset.mem_image.mp hl₂ with ⟨x₂, _, heq⟩
      exact hne (List.cons.inj heq).2.symm

/-- Finite set `ℱ_π^k(X)` of all `(π, k)`-prints in `X`. -/
noncomputable def allPrints (X : Finset V) (π : ℝ) (k : ℕ) : Finset (List (Finset V)) :=
  (Finset.range k).biUnion (listsOfLen (fingerprints X π))

lemma mem_allPrints_iff {X : Finset V} {π : ℝ} {k : ℕ} {P : List (Finset V)} (hk : 1 ≤ k) :
    P ∈ allPrints X π k ↔ IsPrint X π k P := by
  simp only [allPrints, Finset.mem_biUnion, Finset.mem_range, mem_listsOfLen,
    mem_fingerprints_iff, IsPrint]
  constructor
  · rintro ⟨ℓ, hℓ, hlen, hmem⟩
    exact ⟨by omega, hmem⟩
  · rintro ⟨hlen, hmem⟩
    exact ⟨P.length, by omega, rfl, hmem⟩

lemma card_allPrints (X : Finset V) (π : ℝ) (k : ℕ) :
    (allPrints X π k).card =
      ∑ ℓ ∈ Finset.range k,
        (∑ i ∈ Finset.range (Nat.floor ((X.card : ℝ) ^ π) + 1), X.card.choose i) ^ ℓ := by
  unfold allPrints
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun ℓ _ => by rw [card_listsOfLen, card_fingerprints]
  · intro ℓ₁ _ ℓ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro P hP₁ hP₂
    exact hne ((mem_listsOfLen.mp hP₁).1.symm.trans (mem_listsOfLen.mp hP₂).1)

lemma allPrints_nil_mem (X : Finset V) (π : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ([] : List (Finset V)) ∈ allPrints X π k := by
  rw [mem_allPrints_iff hk]
  exact ⟨Nat.zero_le _, fun _ h => nomatch h⟩

lemma one_le_card_allPrints (X : Finset V) (π : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ (allPrints X π k).card :=
  Finset.card_pos.mpr ⟨[], allPrints_nil_mem X π hk⟩

lemma allPrints_mono_verts {C X : Finset V} {π : ℝ} {k : ℕ}
    (hCX : C ⊆ X) (hπ : 0 ≤ π) :
    allPrints C π k ⊆ allPrints X π k := by
  intro P hP
  simp only [allPrints, Finset.mem_biUnion, Finset.mem_range, mem_listsOfLen,
    mem_fingerprints_iff] at hP ⊢
  rcases hP with ⟨ℓ, hℓ, hlen, hmem⟩
  refine ⟨ℓ, hℓ, hlen, fun F hF => ?_⟩
  rcases hmem F hF with ⟨hFC, hcard⟩
  refine ⟨hFC.trans hCX, hcard.trans ?_⟩
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Finset.card_le_card hCX) hπ

/-- `C ∈ 𝒫^σ(X)` iff `C ⊆ X` and `|X \ C| ≥ |X|^(1 - σ)` (BDTT Section 3). -/
def IsContainerSet (X : Finset V) (σ : ℝ) (C : Finset V) : Prop :=
  C ⊆ X ∧ (X.card : ℝ) ^ (1 - σ) ≤ ((X \ C).card : ℝ)

lemma isContainerSet_iff_logBase {X C : Finset V} {σ : ℝ} (hX : 2 ≤ X.card) :
    IsContainerSet X σ C ↔
      C ⊆ X ∧ (X \ C).Nonempty ∧ 1 - σ ≤ logBase (X.card : ℝ) ((X \ C).card : ℝ) := by
  have hN : (2 : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hX
  constructor
  · rintro ⟨hCX, hlb⟩
    have hpos : (0 : ℝ) < ((X \ C).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hlb
    exact ⟨hCX, Finset.card_pos.mp (by exact_mod_cast hpos),
      (rpow_le_iff_le_logBase hN hpos).mp hlb⟩
  · rintro ⟨hCX, hne, hlb⟩
    have hpos : (0 : ℝ) < ((X \ C).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    exact ⟨hCX, (rpow_le_iff_le_logBase hN hpos).mpr hlb⟩

/-- A `(π, σ)`-print/container pair `(↘, ↗)` for `H ⊆ [X]^k` (BDTT Definition 7), together with
uniqueness of the container associated to each print. -/
structure PrintContainerPair (X : Finset V) (k : ℕ) (H : Finset (Finset V)) (π σ : ℝ) where
  printRel : Finset V → List (Finset V) → Prop
  contRel : List (Finset V) → Finset V → Prop
  printRel_valid : ∀ I P, printRel I P → I ∈ indepSets X H ∧ IsPrint X π k P
  contRel_valid : ∀ P C, contRel P C → IsPrint X π k P ∧ C ⊆ X
  dom_printRel : ∀ I ∈ indepSets X H, ∃ P, printRel I P
  dom_contRel : ∀ I P, printRel I P → ∃ C, contRel P C
  sandwich : ∀ I P C, printRel I P → contRel P C → printUnion P ⊆ I ∧ I ⊆ printUnion P ∪ C
  container_small : ∀ P C, contRel P C → IsContainerSet X σ C
  contRel_unique : ∀ P C₁ C₂, contRel P C₁ → contRel P C₂ → C₁ = C₂

/-! ### Private Auxiliary Lemmas for BDTT Theorem 8 (Claims 17, 23, 24, 25, 26) -/

private lemma bdtt_constants_step {N π ε : ℝ} {k : ℕ}
    (hN : 2 ≤ N) (hk : 2 ≤ k) (hπ1 : π ≤ 1) (hε : 0 < ε)
    (hε_lb : 2 * (k : ℝ) * logBase N 2 ≤ ε)
    (hπ_lb : ((k - 1 : ℕ) : ℝ) * logBase N 2 ≤ π) :
    let δ := 1 - π
    let δ' := δ + logBase N 2
    let π' := 1 - δ'
    let ε' := 2 * ε + 2 * (k : ℝ) * logBase N 2
    0 ≤ π' ∧ π' ≤ 1 ∧ 0 < ε' ∧
      2 * ((k - 1 : ℕ) : ℝ) * logBase N 2 ≤ ε' ∧
      ((k - 1 - 1 : ℕ) : ℝ) * logBase N 2 ≤ π' ∧
      π' ≤ π ∧ δ ≤ δ' ∧
      (3 : ℝ) ^ (k - 1 - 1) * ε' ≤ (3 : ℝ) ^ (k - 1) * ε := by
  have hl2 : 0 < logBase N 2 := logBase_two_pos hN
  have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have h : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : (k - 1) + 1 = k)
    linarith
  have hkm2 : ((k - 1 - 1 : ℕ) : ℝ) = (k : ℝ) - 2 := by
    have h : (k - 1 - 1 : ℕ) + 2 = k := by omega
    have h' : ((k - 1 - 1 : ℕ) : ℝ) + 2 = (k : ℝ) := by exact_mod_cast h
    linarith
  have hπ'_lb : ((k - 1 - 1 : ℕ) : ℝ) * logBase N 2 ≤ 1 - (1 - π + logBase N 2) := by
    rw [hkm1] at hπ_lb; rw [hkm2]; linarith
  have hπ'0 : 0 ≤ 1 - (1 - π + logBase N 2) :=
    (mul_nonneg (Nat.cast_nonneg _) (le_of_lt hl2)).trans hπ'_lb
  have hε'_le : 2 * ε + 2 * (k : ℝ) * logBase N 2 ≤ 3 * ε := by linarith
  have hpow : (3 : ℝ) ^ (k - 1 - 1) * 3 = (3 : ℝ) ^ (k - 1) := by
    have h : (k - 1 - 1) + 1 = k - 1 := by omega
    calc (3 : ℝ) ^ (k - 1 - 1) * 3 = (3 : ℝ) ^ ((k - 1 - 1) + 1) := (pow_succ 3 _).symm
      _ = (3 : ℝ) ^ (k - 1) := by rw [h]
  refine ⟨hπ'0, by linarith, by positivity, ?_, hπ'_lb, by linarith, by linarith, ?_⟩
  · rw [hkm1]; linarith
  · calc (3 : ℝ) ^ (k - 1 - 1) * (2 * ε + 2 * (k : ℝ) * logBase N 2)
        ≤ (3 : ℝ) ^ (k - 1 - 1) * (3 * ε) :=
          mul_le_mul_of_nonneg_left hε'_le (by positivity)
      _ = ((3 : ℝ) ^ (k - 1 - 1) * 3) * ε := by ring
      _ = (3 : ℝ) ^ (k - 1) * ε := by rw [hpow]

private lemma bdtt_claim17 {X I : Finset V} {k : ℕ} {H : Finset (Finset V)} {π ε : ℝ}
    (hX : 2 ≤ X.card) (hk : 2 ≤ k) (_hI : I ⊆ X)
    (hno_exp : ∀ F, IsFingerprint X π F → F ⊆ I →
      (maxBoundedCard X (k - 1) (vertexFiber H F) (1 - π + logBase (X.card : ℝ) 2) : ℝ) <
        (X.card : ℝ) ^
          (1 + ((k - 2 : ℕ) : ℝ) * (1 - π + logBase (X.card : ℝ) 2) -
            (2 * ε + 2 * (k : ℝ) * logBase (X.card : ℝ) 2))) :
    let δ' := 1 - π + logBase (X.card : ℝ) 2
    let πt := π - ε - (k : ℝ) * logBase (X.card : ℝ) 2
    let εt := ε + ((k + 1 : ℕ) : ℝ) * logBase (X.card : ℝ) 2
    ∃ F, IsFingerprint X π F ∧ F ⊆ I ∧ (F.card : ℝ) < (X.card : ℝ) ^ πt ∧
      (F.card : ℝ) * (X.card : ℝ) ^ (((k - 1 : ℕ) : ℝ) * δ' - εt) ≤
        (maxBoundedCard X (k - 1) (vertexFiber H F) δ' : ℝ) ∧
      ∀ F', IsFingerprint X π F' → F' ⊆ I →
        (F'.card : ℝ) * (X.card : ℝ) ^ (((k - 1 : ℕ) : ℝ) * δ' - εt) ≤
          (maxBoundedCard X (k - 1) (vertexFiber H F') δ' : ℝ) →
        F ⊆ F' → F' = F := by
  intro δ' πt εt
  set N : ℝ := (X.card : ℝ)
  have hN : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hX
  have hNpos : 0 < N := by linarith
  let sat : Finset V → Prop := fun F =>
    IsFingerprint X π F ∧
      (F.card : ℝ) * N ^ (((k - 1 : ℕ) : ℝ) * δ' - εt) ≤
        (maxBoundedCard X (k - 1) (vertexFiber H F) δ' : ℝ)
  let cands := I.powerset.filter sat
  have hne : cands.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset I, ?_, ?_⟩⟩
    · exact ⟨Finset.empty_subset X, by simpa using Real.rpow_nonneg (Nat.cast_nonneg X.card) π⟩
    · simp
  obtain ⟨F, hFcands, hFmax⟩ := Finset.exists_max_image cands Finset.card hne
  rcases Finset.mem_filter.mp hFcands with ⟨hFIp, hFfp, hFsat⟩
  have hFI : F ⊆ I := Finset.mem_powerset.mp hFIp
  have hFlt : (F.card : ℝ) < N ^ πt := by
    by_contra hge
    push Not at hge
    have hexp : πt + (((k - 1 : ℕ) : ℝ) * δ' - εt) =
        1 + ((k - 2 : ℕ) : ℝ) * δ' - (2 * ε + 2 * (k : ℝ) * logBase N 2) := by
      have hk1 : ((k - 1 : ℕ) : ℝ) = ((k - 2 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : k - 1 = (k - 2) + 1)
      have hk2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by exact_mod_cast rfl
      rw [hk1]
      dsimp only [δ', πt, εt]
      rw [hk2]
      ring
    have hcontra : N ^ (1 + ((k - 2 : ℕ) : ℝ) * δ' - (2 * ε + 2 * (k : ℝ) * logBase N 2)) ≤
        (maxBoundedCard X (k - 1) (vertexFiber H F) δ' : ℝ) := by
      calc N ^ (1 + ((k - 2 : ℕ) : ℝ) * δ' - (2 * ε + 2 * (k : ℝ) * logBase N 2))
          = N ^ (πt + (((k - 1 : ℕ) : ℝ) * δ' - εt)) := by rw [hexp]
        _ = N ^ πt * N ^ (((k - 1 : ℕ) : ℝ) * δ' - εt) := Real.rpow_add hNpos _ _
        _ ≤ (F.card : ℝ) * N ^ (((k - 1 : ℕ) : ℝ) * δ' - εt) :=
            mul_le_mul_of_nonneg_right hge (Real.rpow_nonneg (le_of_lt hNpos) _)
        _ ≤ (maxBoundedCard X (k - 1) (vertexFiber H F) δ' : ℝ) := hFsat
    exact not_lt_of_ge hcontra (hno_exp F hFfp hFI)
  refine ⟨F, hFfp, hFI, hFlt, hFsat, ?_⟩
  intro F' hF'fp hF'I hF'sat hFF'
  have hmem' : F' ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hF'I, hF'fp, hF'sat⟩
  exact (Finset.eq_of_subset_of_card_le hFF' (hFmax F' hmem')).symm

private lemma bdtt_claim24 {X F : Finset V} {k : ℕ} {H : Finset (Finset V)} {δ : ℝ}
    (hX : 2 ≤ X.card) (hk : 2 ≤ k) (hFX : F ⊆ X)
    (hH_unif : IsUniform X k H) (hH_bdd : IsDeltaBounded X k H δ) :
    ((supEdges H (vertexFiber H F)).card : ℝ) ≤
      (F.card : ℝ) * (X.card : ℝ) ^ ((k : ℝ) * δ) := by
  set N : ℝ := (X.card : ℝ)
  have hNpos : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < X.card)
  have h1 : (vertexFiber H F).card ≤ F.card * maxCodeg X H 1 := card_vertexFiber_le hFX
  have h2 : (supEdges H (vertexFiber H F)).card ≤
      (vertexFiber H F).card * maxCodeg X H (k - 1) :=
    card_supEdges_le (isUniform_vertexFiber hH_unif)
  have hd1 : (maxCodeg X H 1 : ℝ) ≤ N ^ (((k - 1 : ℕ) : ℝ) * δ) := hH_bdd 1 le_rfl (by omega)
  have hdk : (maxCodeg X H (k - 1) : ℝ) ≤ N ^ δ := by
    have h := hH_bdd (k - 1) (by omega) (by omega)
    have hsub : k - (k - 1) = 1 := by omega
    rw [hsub, Nat.cast_one, one_mul] at h
    exact h
  have hexp : ((k - 1 : ℕ) : ℝ) * δ + δ = (k : ℝ) * δ := by
    have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : (k - 1) + 1 = k)
    calc ((k - 1 : ℕ) : ℝ) * δ + δ = (((k - 1 : ℕ) : ℝ) + 1) * δ := by ring
      _ = (k : ℝ) * δ := by rw [hk1]
  calc ((supEdges H (vertexFiber H F)).card : ℝ)
      ≤ ((vertexFiber H F).card : ℝ) * (maxCodeg X H (k - 1) : ℝ) := by exact_mod_cast h2
    _ ≤ ((F.card : ℝ) * (maxCodeg X H 1 : ℝ)) * (maxCodeg X H (k - 1) : ℝ) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast h1) (Nat.cast_nonneg _)
    _ ≤ ((F.card : ℝ) * N ^ (((k - 1 : ℕ) : ℝ) * δ)) * N ^ δ :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd1 (Nat.cast_nonneg _)) hdk
          (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt hNpos) _))
    _ = (F.card : ℝ) * (N ^ (((k - 1 : ℕ) : ℝ) * δ) * N ^ δ) := by ring
    _ = (F.card : ℝ) * N ^ ((k : ℝ) * δ) := by rw [← Real.rpow_add hNpos, hexp]

private lemma bdtt_claim25 {X F : Finset V} {k ℓ : ℕ} {H : Finset (Finset V)} {δ : ℝ}
    (hX : 2 ≤ X.card) (hk : 2 ≤ k) (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ ≤ k - 2) (hFX : F ⊆ X)
    (hH_unif : IsUniform X k H) (hH_bdd : IsDeltaBounded X k H δ) :
    ((supEdges H (heavySet X (vertexFiber H F) (k - 1) ℓ δ)).card : ℝ) ≤
      (Nat.choose (k - 1) ℓ : ℝ) * (F.card : ℝ) * (X.card : ℝ) ^ ((k : ℝ) * δ) := by
  set N : ℝ := (X.card : ℝ)
  set HF := vertexFiber H F
  set heavy := heavySet X HF (k - 1) ℓ δ
  have hNpos : 0 < N := by dsimp only [N]; exact_mod_cast (by omega : 0 < X.card)
  have hHF_unif : IsUniform X (k - 1) HF := isUniform_vertexFiber hH_unif
  have hHF_card : (HF.card : ℝ) ≤ (F.card : ℝ) * N ^ (((k - 1 : ℕ) : ℝ) * δ) := by
    calc (HF.card : ℝ)
        ≤ (F.card : ℝ) * (maxCodeg X H 1 : ℝ) := by exact_mod_cast card_vertexFiber_le hFX
      _ ≤ (F.card : ℝ) * N ^ (((k - 1 : ℕ) : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left (hH_bdd 1 le_rfl (by omega)) (Nat.cast_nonneg _)
  have hsum_deg :
      ∑ u ∈ heavy, (deg HF u : ℝ) ≤ (HF.card : ℝ) * (Nat.choose (k - 1) ℓ : ℝ) := by
    have h1 : ∑ u ∈ heavy, deg HF u ≤ ∑ u ∈ X.powersetCard ℓ, deg HF u :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have h2 : ∑ u ∈ X.powersetCard ℓ, deg HF u = HF.card * Nat.choose (k - 1) ℓ :=
      double_count_deg hHF_unif
    exact_mod_cast h1.trans_eq h2
  have hheavy_lb :
      (heavy.card : ℝ) * N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ) ≤ ∑ u ∈ heavy, (deg HF u : ℝ) := by
    calc (heavy.card : ℝ) * N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ)
        = ∑ _u ∈ heavy, N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ) := by simp
      _ ≤ ∑ u ∈ heavy, (deg HF u : ℝ) :=
          Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
  have hexp1 : ((k - 1 : ℕ) : ℝ) * δ =
      ((k - 1 - ℓ : ℕ) : ℝ) * δ + (ℓ : ℝ) * δ := by
    have hnat : ((k - 1 - ℓ : ℕ) : ℝ) + (ℓ : ℝ) = ((k - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (k - 1 - ℓ) + ℓ = k - 1)
    calc ((k - 1 : ℕ) : ℝ) * δ
        = (((k - 1 - ℓ : ℕ) : ℝ) + (ℓ : ℝ)) * δ := by rw [hnat]
      _ = ((k - 1 - ℓ : ℕ) : ℝ) * δ + (ℓ : ℝ) * δ := by ring
  have hheavy_ub :
      (heavy.card : ℝ) ≤ (Nat.choose (k - 1) ℓ : ℝ) * (F.card : ℝ) * N ^ ((ℓ : ℝ) * δ) := by
    have hpos : 0 < N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ) := Real.rpow_pos_of_pos hNpos _
    have hmul : (heavy.card : ℝ) * N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ) ≤
        ((Nat.choose (k - 1) ℓ : ℝ) * (F.card : ℝ) * N ^ ((ℓ : ℝ) * δ)) *
          N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ) := by
      calc (heavy.card : ℝ) * N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ)
          ≤ ∑ u ∈ heavy, (deg HF u : ℝ) := hheavy_lb
        _ ≤ (HF.card : ℝ) * (Nat.choose (k - 1) ℓ : ℝ) := hsum_deg
        _ ≤ ((F.card : ℝ) * N ^ (((k - 1 : ℕ) : ℝ) * δ)) * (Nat.choose (k - 1) ℓ : ℝ) :=
            mul_le_mul_of_nonneg_right hHF_card (Nat.cast_nonneg _)
        _ = (Nat.choose (k - 1) ℓ : ℝ) * (F.card : ℝ) *
              (N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ) * N ^ ((ℓ : ℝ) * δ)) := by
            rw [hexp1, Real.rpow_add hNpos]; ring
        _ = ((Nat.choose (k - 1) ℓ : ℝ) * (F.card : ℝ) * N ^ ((ℓ : ℝ) * δ)) *
              N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ) := by ring
    exact le_of_mul_le_mul_right hmul hpos
  have hexp2 : (ℓ : ℝ) * δ + ((k - ℓ : ℕ) : ℝ) * δ = (k : ℝ) * δ := by
    have hnat : (ℓ : ℝ) + ((k - ℓ : ℕ) : ℝ) = (k : ℝ) := by
      exact_mod_cast (by omega : ℓ + (k - ℓ) = k)
    calc (ℓ : ℝ) * δ + ((k - ℓ : ℕ) : ℝ) * δ
        = ((ℓ : ℝ) + ((k - ℓ : ℕ) : ℝ)) * δ := by ring
      _ = (k : ℝ) * δ := by rw [hnat]
  calc ((supEdges H heavy).card : ℝ)
      ≤ (heavy.card : ℝ) * (maxCodeg X H ℓ : ℝ) := by
        exact_mod_cast card_supEdges_le (heavySet_isUniform X HF (k - 1) ℓ δ)
    _ ≤ ((Nat.choose (k - 1) ℓ : ℝ) * (F.card : ℝ) * N ^ ((ℓ : ℝ) * δ)) *
          N ^ (((k - ℓ : ℕ) : ℝ) * δ) :=
        mul_le_mul hheavy_ub (hH_bdd ℓ hℓ1 (by omega)) (Nat.cast_nonneg _)
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
            (Real.rpow_nonneg (le_of_lt hNpos) _))
    _ = (Nat.choose (k - 1) ℓ : ℝ) * (F.card : ℝ) *
          (N ^ ((ℓ : ℝ) * δ) * N ^ (((k - ℓ : ℕ) : ℝ) * δ)) := by ring
    _ = (Nat.choose (k - 1) ℓ : ℝ) * (F.card : ℝ) * N ^ ((k : ℝ) * δ) := by
        rw [← Real.rpow_add hNpos, hexp2]

private lemma bdtt_claim26_and_complement {X F : Finset V} {k : ℕ} {H : Finset (Finset V)}
    {π ε : ℝ}
    (hX : 2 ≤ X.card) (hk : 2 ≤ k) (hε : 0 < ε)
    (hε_lb : 2 * (k : ℝ) * logBase (X.card : ℝ) 2 ≤ ε)
    (hH : IsHomogeneous X k H (1 - π) ε)
    (hFX : F ⊆ X)
    (hFlt : (F.card : ℝ) < (X.card : ℝ) ^ (π - ε - (k : ℝ) * logBase (X.card : ℝ) 2)) :
    let δ := 1 - π
    let δ' := δ + logBase (X.card : ℝ) 2
    let εt := ε + ((k + 1 : ℕ) : ℝ) * logBase (X.card : ℝ) 2
    let Hhat := supEdges H (vertexFiber H F) ∪
      (Finset.Icc 1 (k - 2)).biUnion fun t =>
        supEdges H (heavySet X (vertexFiber H F) (k - 1) t δ)
    let Hminus := H \ Hhat
    let C := X.filter fun x => (deg Hminus {x} : ℝ) < (X.card : ℝ) ^ (((k - 1 : ℕ) : ℝ) * δ' - εt)
    IsContainerSet X ((3 : ℝ) ^ (k - 1) * ε) C := by
  intro δ δ' εt Hhat Hminus C
  set N : ℝ := (X.card : ℝ)
  have hN : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hX
  have hNpos : 0 < N := by linarith
  have hH_unif : IsUniform X k H := hH.1
  have hH_bdd : IsDeltaBounded X k H δ := hH.2.1
  have hH_lb : N ^ (1 + ((k - 1 : ℕ) : ℝ) * δ - ε) ≤ (H.card : ℝ) := hH.2.2
  have hsum_choose_le :
      (1 : ℕ) + ∑ t ∈ Finset.Icc 1 (k - 2), Nat.choose (k - 1) t ≤ 2 ^ (k - 1) := by
    have hsplit : ∑ t ∈ Finset.range k, Nat.choose (k - 1) t = 2 ^ (k - 1) := by
      have hk_eq : k = (k - 1) + 1 := by omega
      rw [hk_eq]
      exact Nat.sum_range_choose (k - 1)
    have hsub : insert 0 (Finset.Icc 1 (k - 2)) ⊆ Finset.range k := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · exact Finset.mem_range.mpr (by omega)
      · rcases Finset.mem_Icc.mp ht' with ⟨_, h2⟩
        exact Finset.mem_range.mpr (by omega)
    have h0_not : (0 : ℕ) ∉ Finset.Icc 1 (k - 2) := by simp
    calc (1 : ℕ) + ∑ t ∈ Finset.Icc 1 (k - 2), Nat.choose (k - 1) t
        = Nat.choose (k - 1) 0 + ∑ t ∈ Finset.Icc 1 (k - 2), Nat.choose (k - 1) t := by simp
      _ = ∑ t ∈ insert 0 (Finset.Icc 1 (k - 2)), Nat.choose (k - 1) t :=
          (Finset.sum_insert h0_not).symm
      _ ≤ ∑ t ∈ Finset.range k, Nat.choose (k - 1) t := Finset.sum_le_sum_of_subset hsub
      _ = 2 ^ (k - 1) := hsplit
  have hHhat_ub : (Hhat.card : ℝ) ≤ (1 / 2 : ℝ) * (H.card : ℝ) := by
    have hc1 : (Hhat.card : ℝ) ≤
        ((supEdges H (vertexFiber H F)).card : ℝ) +
          ∑ t ∈ Finset.Icc 1 (k - 2),
            ((supEdges H (heavySet X (vertexFiber H F) (k - 1) t δ)).card : ℝ) := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _)
    have hterm_ub :
        ((supEdges H (vertexFiber H F)).card : ℝ) +
          ∑ t ∈ Finset.Icc 1 (k - 2),
            ((supEdges H (heavySet X (vertexFiber H F) (k - 1) t δ)).card : ℝ) ≤
        (((1 : ℕ) + ∑ t ∈ Finset.Icc 1 (k - 2), Nat.choose (k - 1) t : ℕ) : ℝ) *
          ((F.card : ℝ) * N ^ ((k : ℝ) * δ)) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sum, add_mul, one_mul, Finset.sum_mul]
      refine add_le_add (bdtt_claim24 hX hk hFX hH_unif hH_bdd) (Finset.sum_le_sum fun t ht => ?_)
      rcases Finset.mem_Icc.mp ht with ⟨ht1, ht2⟩
      calc ((supEdges H (heavySet X (vertexFiber H F) (k - 1) t δ)).card : ℝ)
          ≤ (Nat.choose (k - 1) t : ℝ) * (F.card : ℝ) * N ^ ((k : ℝ) * δ) :=
            bdtt_claim25 hX hk ht1 ht2 hFX hH_unif hH_bdd
        _ = (Nat.choose (k - 1) t : ℝ) * ((F.card : ℝ) * N ^ ((k : ℝ) * δ)) := by ring
    have hexp_eq : (π - ε - (k : ℝ) * logBase N 2) + (k : ℝ) * δ =
        (1 + ((k - 1 : ℕ) : ℝ) * δ - ε) - (k : ℝ) * logBase N 2 := by
      have hk1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : (k - 1) + 1 = k)
      dsimp only [δ]
      rw [show (k : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 from hk1.symm]
      ring
    have hpow_ratio : (2 : ℝ) ^ (k - 1) / (2 : ℝ) ^ k = (1 / 2 : ℝ) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
      have hpos : (2 : ℝ) ^ (k - 1) ≠ 0 := by positivity
      field_simp
      congr 1
    calc (Hhat.card : ℝ)
        ≤ (((1 : ℕ) + ∑ t ∈ Finset.Icc 1 (k - 2), Nat.choose (k - 1) t : ℕ) : ℝ) *
            ((F.card : ℝ) * N ^ ((k : ℝ) * δ)) := hc1.trans hterm_ub
      _ ≤ (2 : ℝ) ^ (k - 1) * (N ^ (π - ε - (k : ℝ) * logBase N 2) * N ^ ((k : ℝ) * δ)) :=
          mul_le_mul (by exact_mod_cast hsum_choose_le)
            (mul_le_mul_of_nonneg_right (le_of_lt hFlt) (Real.rpow_nonneg (le_of_lt hNpos) _))
            (mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (le_of_lt hNpos) _))
            (by positivity)
      _ = (2 : ℝ) ^ (k - 1) * N ^ ((1 + ((k - 1 : ℕ) : ℝ) * δ - ε) - (k : ℝ) * logBase N 2) := by
          rw [← Real.rpow_add hNpos, hexp_eq]
      _ = (2 : ℝ) ^ (k - 1) * (N ^ (1 + ((k - 1 : ℕ) : ℝ) * δ - ε) / (2 : ℝ) ^ k) := by
          rw [Real.rpow_sub hNpos, rpow_mul_logBase_two hN k]
      _ = ((2 : ℝ) ^ (k - 1) / (2 : ℝ) ^ k) * N ^ (1 + ((k - 1 : ℕ) : ℝ) * δ - ε) := by ring
      _ = (1 / 2 : ℝ) * N ^ (1 + ((k - 1 : ℕ) : ℝ) * δ - ε) := by rw [hpow_ratio]
      _ ≤ (1 / 2 : ℝ) * (H.card : ℝ) := mul_le_mul_of_nonneg_left hH_lb (by norm_num)
  have hHminus_lb : (1 / 2 : ℝ) * N ^ (1 + ((k - 1 : ℕ) : ℝ) * δ - ε) ≤ (Hminus.card : ℝ) := by
    have hcard_eq : H.card ≤ Hminus.card + Hhat.card := by
      have hunion : H ⊆ Hminus ∪ Hhat := fun e he => by
        by_cases h : e ∈ Hhat
        · exact Finset.mem_union_right _ h
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he, h⟩)
      exact (Finset.card_le_card hunion).trans (Finset.card_union_le _ _)
    have hcard_r : (H.card : ℝ) ≤ (Hminus.card : ℝ) + (Hhat.card : ℝ) := by exact_mod_cast hcard_eq
    linarith
  have hsplit_Hminus : Hminus.card ≤
      ∑ x ∈ C, deg Hminus {x} + ∑ x ∈ X \ C, deg Hminus {x} := by
    calc Hminus.card
        ≤ ∑ x ∈ X, deg Hminus {x} :=
          card_le_sum_deg_of_nonempty (hH_unif.mono_edges Finset.sdiff_subset) (by omega)
      _ = ∑ x ∈ C, deg Hminus {x} + ∑ x ∈ X \ C, deg Hminus {x} := by
          rw [← Finset.sum_union Finset.disjoint_sdiff,
            Finset.union_sdiff_of_subset (Finset.filter_subset _ X)]
  have hC_sum_ub :
      (∑ x ∈ C, (deg Hminus {x} : ℝ)) ≤ (1 / 4 : ℝ) * N ^ (1 + ((k - 1 : ℕ) : ℝ) * δ - ε) := by
    have hexp_C : 1 + (((k - 1 : ℕ) : ℝ) * δ' - εt) =
        (1 + ((k - 1 : ℕ) : ℝ) * δ - ε) - (2 : ℕ) * logBase N 2 := by
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have h : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : (k - 1) + 1 = k)
        linarith
      have hk2 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by exact_mod_cast rfl
      dsimp only [δ', εt]
      rw [hk1, hk2]
      push_cast
      ring
    calc (∑ x ∈ C, (deg Hminus {x} : ℝ))
        ≤ ∑ _x ∈ C, N ^ (((k - 1 : ℕ) : ℝ) * δ' - εt) :=
          Finset.sum_le_sum fun x hx => le_of_lt (Finset.mem_filter.mp hx).2
      _ = (C.card : ℝ) * N ^ (((k - 1 : ℕ) : ℝ) * δ' - εt) := by simp
      _ ≤ N * N ^ (((k - 1 : ℕ) : ℝ) * δ' - εt) :=
          mul_le_mul_of_nonneg_right
            (by dsimp only [N]; exact_mod_cast Finset.card_le_card (Finset.filter_subset _ X))
            (Real.rpow_nonneg (le_of_lt hNpos) _)
      _ = N ^ (1 + (((k - 1 : ℕ) : ℝ) * δ' - εt)) := by
          rw [mul_comm, ← Real.rpow_add_one (ne_of_gt hNpos), add_comm]
      _ = N ^ ((1 + ((k - 1 : ℕ) : ℝ) * δ - ε) - (2 : ℕ) * logBase N 2) := by rw [hexp_C]
      _ = N ^ (1 + ((k - 1 : ℕ) : ℝ) * δ - ε) / (2 : ℝ) ^ 2 := by
          rw [Real.rpow_sub hNpos, rpow_mul_logBase_two hN 2]
      _ = (1 / 4 : ℝ) * N ^ (1 + ((k - 1 : ℕ) : ℝ) * δ - ε) := by ring
  have hXC_sum_ub :
      (∑ x ∈ X \ C, (deg Hminus {x} : ℝ)) ≤
        ((X \ C).card : ℝ) * N ^ (((k - 1 : ℕ) : ℝ) * δ) := by
    calc (∑ x ∈ X \ C, (deg Hminus {x} : ℝ))
        ≤ ∑ _x ∈ X \ C, N ^ (((k - 1 : ℕ) : ℝ) * δ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxX : x ∈ X := (Finset.mem_sdiff.mp hx).1
          calc (deg Hminus {x} : ℝ)
              ≤ (deg H {x} : ℝ) := by exact_mod_cast deg_mono Finset.sdiff_subset {x}
            _ ≤ N ^ (((k - 1 : ℕ) : ℝ) * δ) :=
                hH_bdd.deg_le le_rfl (by omega)
                  (Finset.mem_powersetCard.mpr ⟨Finset.singleton_subset_iff.mpr hxX,
                    Finset.card_singleton x⟩)
      _ = ((X \ C).card : ℝ) * N ^ (((k - 1 : ℕ) : ℝ) * δ) := by simp
  have hXC_quarter : (1 / 4 : ℝ) * N ^ (1 - ε) ≤ ((X \ C).card : ℝ) := by
    have hsplit_r : (Hminus.card : ℝ) ≤
        ∑ x ∈ C, (deg Hminus {x} : ℝ) + ∑ x ∈ X \ C, (deg Hminus {x} : ℝ) := by
      exact_mod_cast hsplit_Hminus
    have hmul : ((1 / 4 : ℝ) * N ^ (1 - ε)) * N ^ (((k - 1 : ℕ) : ℝ) * δ) ≤
        ((X \ C).card : ℝ) * N ^ (((k - 1 : ℕ) : ℝ) * δ) := by
      have hfactor : N ^ (1 + ((k - 1 : ℕ) : ℝ) * δ - ε) =
          N ^ (1 - ε) * N ^ (((k - 1 : ℕ) : ℝ) * δ) := by
        rw [← Real.rpow_add hNpos]; congr 1; ring
      have hineq : (1 / 4 : ℝ) * N ^ (1 + ((k - 1 : ℕ) : ℝ) * δ - ε) ≤
          ((X \ C).card : ℝ) * N ^ (((k - 1 : ℕ) : ℝ) * δ) := by linarith
      linarith
    exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hNpos _)
  refine ⟨Finset.filter_subset _ X, ?_⟩
  have h2log : 2 * logBase N 2 ≤ ε := by
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hl2 : 0 < logBase N 2 := logBase_two_pos hN
    nlinarith
  have h3pow : (2 : ℝ) ≤ (3 : ℝ) ^ (k - 1) := by
    exact_mod_cast (by
      calc 2 ≤ 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega) : 2 ≤ 3 ^ (k - 1))
  have hexp_final : 1 - (3 : ℝ) ^ (k - 1) * ε ≤ 1 - ε - (2 : ℕ) * logBase N 2 := by
    push_cast; nlinarith
  calc N ^ (1 - (3 : ℝ) ^ (k - 1) * ε)
      ≤ N ^ (1 - ε - (2 : ℕ) * logBase N 2) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_final
    _ = N ^ (1 - ε) / (2 : ℝ) ^ 2 := by rw [Real.rpow_sub hNpos, rpow_mul_logBase_two hN 2]
    _ = (1 / 4 : ℝ) * N ^ (1 - ε) := by ring
    _ ≤ ((X \ C).card : ℝ) := hXC_quarter

private lemma bdtt_claim23 {X F : Finset V} {G : Finset (Finset V)} {k : ℕ} {H : Finset (Finset V)} {δ : ℝ} {x : V}
    (hX : 2 ≤ X.card) (hk : 2 ≤ k) (hxX : x ∈ X) (hH_bdd : IsDeltaBounded X k H δ)
    (hG_sub : G ⊆ vertexFiber H F)
    (hG_bdd : IsDeltaBounded X (k - 1) G (δ + logBase (X.card : ℝ) 2)) :
    let Hhat := supEdges H (vertexFiber H F) ∪
      (Finset.Icc 1 (k - 2)).biUnion fun t =>
        supEdges H (heavySet X (vertexFiber H F) (k - 1) t δ)
    IsDeltaBounded X (k - 1) (G ∪ link (H \ Hhat) {x}) (δ + logBase (X.card : ℝ) 2) := by
  intro Hhat
  set N : ℝ := (X.card : ℝ)
  set δ' : ℝ := δ + logBase N 2
  have hN : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hX
  have hNpos : 0 < N := by linarith
  intro ℓ hℓ1 hℓk
  have hsup : maxCodeg X (G ∪ link (H \ Hhat) {x}) ℓ ≤
      Nat.floor (N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ')) := by
    refine Finset.sup_le fun u hu => Nat.le_floor ?_
    by_cases hxu : x ∈ u
    · have h0 : deg (link (H \ Hhat) {x}) u = 0 := deg_link_self_eq_zero hxu
      calc (deg (G ∪ link (H \ Hhat) {x}) u : ℝ)
          ≤ (deg G u : ℝ) + (deg (link (H \ Hhat) {x}) u : ℝ) := by
            exact_mod_cast deg_union_le G (link (H \ Hhat) {x}) u
        _ = (deg G u : ℝ) := by simp [h0]
        _ ≤ N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ') := hG_bdd.deg_le hℓ1 hℓk hu
    · by_cases hheavy : u ∈ heavySet X (vertexFiber H F) (k - 1) ℓ δ
      · have h0 : deg (link (H \ Hhat) {x}) u = 0 := by
          rw [deg_link_eq hxu, deg_eq_card_filter, Finset.card_eq_zero,
            Finset.filter_eq_empty_iff]
          intro e he hins
          rcases Finset.mem_sdiff.mp he with ⟨heH, he_not⟩
          refine he_not (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_))
          refine ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ1, by omega⟩, ?_⟩
          exact Finset.mem_filter.mpr ⟨heH, u, hheavy,
            (Finset.subset_insert x u).trans hins⟩
        calc (deg (G ∪ link (H \ Hhat) {x}) u : ℝ)
            ≤ (deg G u : ℝ) + (deg (link (H \ Hhat) {x}) u : ℝ) := by
              exact_mod_cast deg_union_le G (link (H \ Hhat) {x}) u
          _ = (deg G u : ℝ) := by simp [h0]
          _ ≤ N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ') := hG_bdd.deg_le hℓ1 hℓk hu
      · have hdegG : (deg G u : ℝ) ≤ N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ) := by
          have hlt : (deg (vertexFiber H F) u : ℝ) < N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ) := by
            by_contra hge
            push Not at hge
            exact hheavy (Finset.mem_filter.mpr ⟨hu, hge⟩)
          exact (by exact_mod_cast deg_mono hG_sub u :
            (deg G u : ℝ) ≤ (deg (vertexFiber H F) u : ℝ)).trans (le_of_lt hlt)
        have hdegL : (deg (link (H \ Hhat) {x}) u : ℝ) ≤ N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ) := by
          have hins_mem : insert x u ∈ X.powersetCard (ℓ + 1) := by
            refine Finset.mem_powersetCard.mpr ⟨?_, by
              rw [Finset.card_insert_of_notMem hxu, (Finset.mem_powersetCard.mp hu).2]⟩
            exact Finset.insert_subset hxX (Finset.mem_powersetCard.mp hu).1
          have hsub_eq : k - (ℓ + 1) = k - 1 - ℓ := by omega
          calc (deg (link (H \ Hhat) {x}) u : ℝ)
              = (deg (H \ Hhat) (insert x u) : ℝ) := by rw [deg_link_eq hxu]
            _ ≤ (deg H (insert x u) : ℝ) := by
                exact_mod_cast deg_mono Finset.sdiff_subset (insert x u)
            _ ≤ N ^ (((k - (ℓ + 1) : ℕ) : ℝ) * δ) :=
                hH_bdd.deg_le (by omega) (by omega) hins_mem
            _ = N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ) := by rw [hsub_eq]
        have hpow2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1 - ℓ) := by
          exact_mod_cast (by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (k - 1 - ℓ) := Nat.pow_le_pow_right (by norm_num) (by omega) :
            2 ≤ 2 ^ (k - 1 - ℓ))
        have hrpow_eq : N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ') =
            (2 : ℝ) ^ (k - 1 - ℓ) * N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ) := by
          dsimp only [δ']
          rw [mul_add, Real.rpow_add hNpos, rpow_mul_logBase_two hN (k - 1 - ℓ), mul_comm]
        calc (deg (G ∪ link (H \ Hhat) {x}) u : ℝ)
            ≤ (deg G u : ℝ) + (deg (link (H \ Hhat) {x}) u : ℝ) := by
              exact_mod_cast deg_union_le G (link (H \ Hhat) {x}) u
          _ ≤ N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ) + N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ) :=
              add_le_add hdegG hdegL
          _ = 2 * N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ) := by ring
          _ ≤ (2 : ℝ) ^ (k - 1 - ℓ) * N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ) :=
              mul_le_mul_of_nonneg_right hpow2 (Real.rpow_nonneg (le_of_lt hNpos) _)
          _ = N ^ (((k - 1 - ℓ : ℕ) : ℝ) * δ') := hrpow_eq.symm
  exact (Nat.cast_le.mpr hsup).trans (Nat.floor_le (Real.rpow_nonneg (le_of_lt hNpos) _))

/-- **BDTT Hypergraph Containers Theorem** (Bernshteyn–Delcourt–Towsner–Tserunyan 2018,
`arXiv:1801.07186v3`, Theorem 8): for every `k ≥ 1`, `π ∈ [0, 1]`, `ε > 0`, putting
`δ = 1 - π` and `σ = 3^(k - 1) * ε`, on any finite set `X` with `|X| ≥ 2`,
`ε ≥ 2k log_|X| 2`, and `π ≥ (k - 1) log_|X| 2`, every `(δ, ε)`-homogeneous `k`-uniform
hypergraph `H ⊆ [X]^k` admits a `(π, σ)`-print/container pair. -/
theorem bdtt_print_container_theorem {X : Finset V} {k : ℕ} {H : Finset (Finset V)} {π ε : ℝ}
    (hX : 2 ≤ X.card) (hk : 1 ≤ k) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hε : 0 < ε)
    (hε_lb : 2 * (k : ℝ) * logBase (X.card : ℝ) 2 ≤ ε)
    (hπ_lb : ((k - 1 : ℕ) : ℝ) * logBase (X.card : ℝ) 2 ≤ π)
    (hH : IsHomogeneous X k H (1 - π) ε) :
    Nonempty (PrintContainerPair X k H π ((3 : ℝ) ^ (k - 1) * ε)) := by
  induction k generalizing H π ε with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      -- Base case: k = 1.
      set N : ℝ := (X.card : ℝ)
      set U : Finset V := H.biUnion id
      have hU_sub : U ⊆ X := by
        intro x hx
        rcases Finset.mem_biUnion.mp hx with ⟨e, heH, hxe⟩
        exact hH.1.edge_subset heH hxe
      have hU_card : U.card = H.card := by
        have hbij : H = U.image (fun x => ({x} : Finset V)) := by
          ext e
          simp only [Finset.mem_image, U, Finset.mem_biUnion, id_eq]
          constructor
          · intro heH
            obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (hH.1.edge_card heH)
            exact ⟨x, ⟨{x}, heH, Finset.mem_singleton_self x⟩, rfl⟩
          · rintro ⟨x, ⟨e', he', hxe'⟩, rfl⟩
            obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (hH.1.edge_card he')
            have : x = y := Finset.mem_singleton.mp hxe'
            rwa [this]
        rw [hbij, Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_injective h)]
      refine ⟨{
        printRel := fun I P => I ∈ indepSets X H ∧ P = []
        contRel := fun P C => P = [] ∧ C = X \ U
        printRel_valid := fun I P ⟨hI, hP⟩ =>
          ⟨hI, hP ▸ ⟨le_rfl, fun _ h => nomatch h⟩⟩
        contRel_valid := fun P C ⟨hP, hC⟩ =>
          ⟨hP ▸ ⟨le_rfl, fun _ h => nomatch h⟩, hC ▸ Finset.sdiff_subset⟩
        dom_printRel := fun I hI => ⟨[], hI, rfl⟩
        dom_contRel := fun _ P ⟨_, hP⟩ => ⟨X \ U, hP, rfl⟩
        sandwich := fun I P C ⟨hI, hP⟩ ⟨_, hC⟩ => by
          subst hP; subst hC
          rcases Finset.mem_filter.mp hI with ⟨hIX, hInd⟩
          refine ⟨Finset.empty_subset I, ?_⟩
          rw [printUnion_nil, Finset.empty_union]
          intro x hxI
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_powerset.mp hIX hxI, ?_⟩
          intro hxU
          rcases Finset.mem_biUnion.mp hxU with ⟨e, heH, hxe⟩
          obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp (hH.1.edge_card heH)
          have hxy : x = y := Finset.mem_singleton.mp hxe
          exact hInd {y} heH (Finset.singleton_subset_iff.mpr (hxy ▸ hxI))
        container_small := fun P C ⟨_, hC⟩ => by
          subst hC
          refine ⟨Finset.sdiff_subset, ?_⟩
          have hsdiff : X \ (X \ U) = U := Finset.sdiff_sdiff_eq_self hU_sub
          rw [hsdiff, hU_card]
          have hlb := hH.2.2
          simpa using hlb
        contRel_unique := fun _ _ _ ⟨_, h1⟩ ⟨_, h2⟩ => h1.trans h2.symm
      }⟩
    | succ m' =>
      -- Inductive step: k = m' + 2 ≥ 2.
      set k : ℕ := m' + 2 with hk_def
      have hk2 : 2 ≤ k := by omega
      have hkm1 : k - 1 = m' + 1 := by omega
      have hkm2 : k - 2 = m' := by omega
      set N : ℝ := (X.card : ℝ)
      have hN : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hX
      have hNpos : 0 < N := by linarith
      set δ : ℝ := 1 - π
      set δ' : ℝ := δ + logBase N 2
      set π' : ℝ := 1 - δ'
      set πt : ℝ := π - ε - (k : ℝ) * logBase N 2
      set εt : ℝ := ε + ((k + 1 : ℕ) : ℝ) * logBase N 2
      set ε' : ℝ := 2 * ε + 2 * (k : ℝ) * logBase N 2
      set σ' : ℝ := (3 : ℝ) ^ (k - 1 - 1) * ε'
      set σ : ℝ := (3 : ℝ) ^ (k - 1) * ε
      have hconst := bdtt_constants_step hN hk2 hπ1 hε hε_lb hπ_lb
      rcases hconst with ⟨hπ'0, hπ'1, hε'pos, hε'_lb, hπ'_lb, hπ'_le, hδ_le, hσ'_le⟩
      have hH_unif : IsUniform X k H := hH.1
      have hH_bdd : IsDeltaBounded X k H δ := hH.2.1
      -- Definition 12: expanding π-fingerprints.
      let IsExp : Finset V → Prop := fun F =>
        IsFingerprint X π F ∧
          N ^ (1 + ((k - 2 : ℕ) : ℝ) * δ' - ε') ≤
            (maxBoundedCard X (k - 1) (vertexFiber H F) δ' : ℝ)
      have hex_sub : ∀ F, IsExp F →
          ∃ G ⊆ vertexFiber H F, IsHomogeneous X (k - 1) G δ' ε' ∧
            Nonempty (PrintContainerPair X (k - 1) G π' σ') := by
        intro F hF
        obtain ⟨G, hGsub, hGbdd, hGcard⟩ := exists_deltaBounded_subset X (k - 1) (vertexFiber H F) δ'
        have hGunif : IsUniform X (k - 1) G :=
          (isUniform_vertexFiber hH_unif).mono_edges hGsub
        have hGhom : IsHomogeneous X (k - 1) G δ' ε' := by
          refine ⟨hGunif, hGbdd, ?_⟩
          rw [hGcard]
          have hsub_eq : k - 1 - 1 = k - 2 := by omega
          rw [hsub_eq]
          exact hF.2
        have hGhom' : IsHomogeneous X (m' + 1) G (1 - π') ε' := by
          have : 1 - π' = δ' := by dsimp only [π']; ring
          rw [this, ← hkm1]
          exact hGhom
        have hpair : Nonempty (PrintContainerPair X (m' + 1) G π' σ') :=
          ih (by omega) hπ'0 hπ'1 hε'pos
            (by simpa [hkm1] using hε'_lb)
            (by simpa [hkm1] using hπ'_lb)
            hGhom'
        exact ⟨G, hGsub, hGhom, by simpa [hkm1] using hpair⟩
      let subG : ∀ F, IsExp F → Finset (Finset V) := fun F hF => (hex_sub F hF).choose
      let subPair : ∀ F (hF : IsExp F), PrintContainerPair X (k - 1) (subG F hF) π' σ' :=
        fun F hF => Classical.choice (hex_sub F hF).choose_spec.2.2
      have hsubG_sub : ∀ F (hF : IsExp F), subG F hF ⊆ vertexFiber H F :=
        fun F hF => (hex_sub F hF).choose_spec.1
      -- Helper definitions for Conditions 14 and 20.
      let sat15 : Finset V → Prop := fun F =>
        (F.card : ℝ) * N ^ (((k - 1 : ℕ) : ℝ) * δ' - εt) ≤
          (maxBoundedCard X (k - 1) (vertexFiber H F) δ' : ℝ)
      let isMax15 : Finset V → Finset V → Prop := fun I F =>
        IsFingerprint X π F ∧ F ⊆ I ∧ sat15 F ∧
          ∀ F', IsFingerprint X π F' → F' ⊆ I → sat15 F' → F ⊆ F' → F' = F
      let Hhat : Finset V → Finset (Finset V) := fun F =>
        supEdges H (vertexFiber H F) ∪
          (Finset.Icc 1 (k - 2)).biUnion fun t =>
            supEdges H (heavySet X (vertexFiber H F) (k - 1) t δ)
      let Hminus : Finset V → Finset (Finset V) := fun F => H \ Hhat F
      let nonExpCont : Finset V → Finset V := fun F =>
        X.filter fun x => (deg (Hminus F) {x} : ℝ) < N ^ (((k - 1 : ℕ) : ℝ) * δ' - εt)
      -- Print relation (Conditions 13 & 14) and Container relation (Conditions 18 & 20).
      let pRel : Finset V → List (Finset V) → Prop := fun I P =>
        I ∈ indepSets X H ∧
          match P with
          | [] => False
          | F₀ :: P' =>
            (∃ hF : IsExp F₀, F₀ ⊆ I ∧ (subPair F₀ hF).printRel I P') ∨
            (P' = [] ∧ ¬ IsExp F₀ ∧ (F₀.card : ℝ) < N ^ πt ∧ isMax15 I F₀)
      let cRel : List (Finset V) → Finset V → Prop := fun P C =>
        match P with
        | [] => False
        | F₀ :: P' =>
          (∃ hF : IsExp F₀, (subPair F₀ hF).contRel P' C) ∨
          (P' = [] ∧ ¬ IsExp F₀ ∧ IsFingerprint X π F₀ ∧ (F₀.card : ℝ) < N ^ πt ∧
            C = nonExpCont F₀)
      have hIsPrint_cons : ∀ {F₀ : Finset V} {P' : List (Finset V)},
          IsFingerprint X π F₀ → IsPrint X π' (k - 1) P' → IsPrint X π k (F₀ :: P') := by
        intro F₀ P' hF₀ hP'
        refine ⟨by rw [List.length_cons]; have := hP'.1; omega, fun F hF => ?_⟩
        rcases List.mem_cons.mp hF with rfl | hF'
        · exact hF₀
        · rcases hP'.2 F hF' with ⟨hFX, hcard⟩
          exact ⟨hFX, hcard.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) hπ'_le)⟩
      refine ⟨{
        printRel := pRel
        contRel := cRel
        printRel_valid := fun I P ⟨hI, hbody⟩ => by
          refine ⟨hI, ?_⟩
          cases P with
          | nil => exact False.elim hbody
          | cons F₀ P' =>
            rcases hbody with ⟨hF, _, hsub⟩ | ⟨rfl, _, _, hmax⟩
            · exact hIsPrint_cons hF.1 ((subPair F₀ hF).printRel_valid I P' hsub).2
            · exact ⟨by simp; omega, fun F hF => by rcases List.mem_singleton.mp hF with rfl; exact hmax.1⟩
        contRel_valid := fun P C hbody => by
          cases P with
          | nil => exact False.elim hbody
          | cons F₀ P' =>
            rcases hbody with ⟨hF, hsub⟩ | ⟨rfl, _, hFfp, _, rfl⟩
            · rcases (subPair F₀ hF).contRel_valid P' C hsub with ⟨hP', hCX⟩
              exact ⟨hIsPrint_cons hF.1 hP', hCX⟩
            · exact ⟨⟨by simp; omega, fun F hF => by rcases List.mem_singleton.mp hF with rfl; exact hFfp⟩,
                Finset.filter_subset _ X⟩
        dom_printRel := fun I hI => by
          by_cases hexp : ∃ F, IsExp F ∧ F ⊆ I
          · rcases hexp with ⟨F₀, hF₀, hF₀I⟩
            have hI_G : I ∈ indepSets X (subG F₀ hF₀) := by
              rcases Finset.mem_filter.mp hI with ⟨hIX, hInd⟩
              exact Finset.mem_filter.mpr
                ⟨hIX, isIndependent_of_subset_vertexFiber hF₀I (hsubG_sub F₀ hF₀) hInd⟩
            obtain ⟨P', hP'⟩ := (subPair F₀ hF₀).dom_printRel I hI_G
            exact ⟨F₀ :: P', hI, Or.inl ⟨hF₀, hF₀I, hP'⟩⟩
          · push Not at hexp
            have hIX : I ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
            have hno_exp : ∀ F, IsFingerprint X π F → F ⊆ I →
                (maxBoundedCard X (k - 1) (vertexFiber H F) δ' : ℝ) <
                  N ^ (1 + ((k - 2 : ℕ) : ℝ) * δ' - ε') := fun F hFfp hFI => by
              by_contra hge
              push Not at hge
              exact hexp F ⟨hFfp, hge⟩ hFI
            obtain ⟨F₀, hF₀fp, hF₀I, hF₀lt, hF₀sat, hF₀max⟩ := bdtt_claim17 hX hk2 hIX hno_exp
            have hnotExp : ¬ IsExp F₀ := fun hE => not_lt_of_ge hE.2 (hno_exp F₀ hF₀fp hF₀I)
            exact ⟨[F₀], hI, Or.inr ⟨rfl, hnotExp, hF₀lt, hF₀fp, hF₀I, hF₀sat, hF₀max⟩⟩
        dom_contRel := fun I P ⟨_, hbody⟩ => by
          cases P with
          | nil => exact False.elim hbody
          | cons F₀ P' =>
            rcases hbody with ⟨hF, _, hsub⟩ | ⟨rfl, hnotExp, hlt, hmax⟩
            · obtain ⟨C, hC⟩ := (subPair F₀ hF).dom_contRel I P' hsub
              exact ⟨C, Or.inl ⟨hF, hC⟩⟩
            · exact ⟨nonExpCont F₀, Or.inr ⟨rfl, hnotExp, hmax.1, hlt, rfl⟩⟩
        sandwich := fun I P C ⟨hI, hp⟩ hc => by
          cases P with
          | nil => exact False.elim hp
          | cons F₀ P' =>
            rcases hp with ⟨hF, hF₀I, hp'⟩ | ⟨rfl, hnotExp, hF₀lt, hmax⟩
            · rcases hc with ⟨hF', hc'⟩ | ⟨_, hnotExp, _, _, _⟩
              · have hs := (subPair F₀ hF).sandwich I P' C hp' hc'
                refine ⟨?_, ?_⟩
                · rw [printUnion_cons]; exact Finset.union_subset hF₀I hs.1
                · rw [printUnion_cons]
                  intro x hx
                  rcases Finset.mem_union.mp (hs.2 hx) with hxP | hxC
                  · exact Finset.mem_union_left _ (Finset.mem_union_right _ hxP)
                  · exact Finset.mem_union_right _ hxC
              · exact False.elim (hnotExp hF)
            · rcases hc with ⟨hF', _⟩ | ⟨_, _, _, _, rfl⟩
              · exact False.elim (hnotExp hF')
              · have hIX : I ⊆ X := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
                have hF₀I : F₀ ⊆ I := hmax.2.1
                refine ⟨by simpa [printUnion] using hF₀I, ?_⟩
                rw [printUnion_cons, printUnion_nil, Finset.union_empty]
                intro x hxI
                by_cases hxF : x ∈ F₀
                · exact Finset.mem_union_left _ hxF
                · refine Finset.mem_union_right _ ?_
                  by_contra hxC
                  have hxX : x ∈ X := hIX hxI
                  have hxdeg : N ^ (((k - 1 : ℕ) : ℝ) * δ' - εt) ≤ (deg (Hminus F₀) {x} : ℝ) := by
                    by_contra hlt
                    push Not at hlt
                    exact hxC (Finset.mem_filter.mpr ⟨hxX, hlt⟩)
                  obtain ⟨G, hGsub, hGbdd, hGcard⟩ :=
                    exists_deltaBounded_subset X (k - 1) (vertexFiber H F₀) δ'
                  have hGsat : (F₀.card : ℝ) * N ^ (((k - 1 : ℕ) : ℝ) * δ' - εt) ≤ (G.card : ℝ) := by
                    rw [hGcard]; exact hmax.2.2.1
                  have hG'_bdd : IsDeltaBounded X (k - 1) (G ∪ link (Hminus F₀) {x}) δ' :=
                    bdtt_claim23 hX hk2 hxX hH_bdd hGsub hGbdd
                  have hG'_sub : G ∪ link (Hminus F₀) {x} ⊆ vertexFiber H (insert x F₀) :=
                    Finset.union_subset
                      (hGsub.trans (vertexFiber_mono (Finset.subset_insert x F₀)))
                      ((link_mono Finset.sdiff_subset {x}).trans
                        (Finset.subset_biUnion_of_mem (fun y => link H {y})
                          (Finset.mem_insert_self x F₀)))
                  have hdisj : Disjoint G (link (Hminus F₀) {x}) := by
                    rw [Finset.disjoint_left]
                    intro v hvG hvL
                    rcases Finset.mem_image.mp hvL with ⟨e, he, rfl⟩
                    rcases Finset.mem_filter.mp he with ⟨heM, hxe⟩
                    rcases Finset.mem_sdiff.mp heM with ⟨heH, he_not⟩
                    exact he_not (Finset.mem_union_left _ (Finset.mem_filter.mpr
                      ⟨heH, e \ {x}, hGsub hvG, Finset.sdiff_subset⟩))
                  have hcard_G' : (G ∪ link (Hminus F₀) {x}).card = G.card + deg (Hminus F₀) {x} :=
                    Finset.card_union_of_disjoint hdisj
                  have hsat_ins : sat15 (insert x F₀) := by
                    calc ((insert x F₀).card : ℝ) * N ^ (((k - 1 : ℕ) : ℝ) * δ' - εt)
                        = ((F₀.card : ℝ) + 1) * N ^ (((k - 1 : ℕ) : ℝ) * δ' - εt) := by
                          rw [Finset.card_insert_of_notMem hxF, Nat.cast_add, Nat.cast_one]
                      _ = (F₀.card : ℝ) * N ^ (((k - 1 : ℕ) : ℝ) * δ' - εt) +
                            N ^ (((k - 1 : ℕ) : ℝ) * δ' - εt) := by ring
                      _ ≤ (G.card : ℝ) + (deg (Hminus F₀) {x} : ℝ) := add_le_add hGsat hxdeg
                      _ = ((G ∪ link (Hminus F₀) {x}).card : ℝ) := by exact_mod_cast hcard_G'.symm
                      _ ≤ (maxBoundedCard X (k - 1) (vertexFiber H (insert x F₀)) δ' : ℝ) := by
                          exact_mod_cast card_le_maxBoundedCard hG'_sub hG'_bdd
                  have hfp_ins : IsFingerprint X π (insert x F₀) := by
                    refine ⟨Finset.insert_subset hxX hmax.1.1, ?_⟩
                    have hNπ_ge : (2 : ℝ) ≤ N ^ π :=
                      (two_pow_le_rpow_mul_logBase hN (k - 1) (by omega)).trans
                        (Real.rpow_le_rpow_of_exponent_le (by linarith) hπ_lb)
                    have hNπt_le : N ^ πt ≤ N ^ π / 2 := by
                      have hexp : πt ≤ π - logBase N 2 := by
                        dsimp only [πt]
                        have hl2 : 0 < logBase N 2 := logBase_two_pos hN
                        have hk1r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
                        nlinarith
                      calc N ^ πt ≤ N ^ (π - logBase N 2) :=
                            Real.rpow_le_rpow_of_exponent_le (by linarith) hexp
                        _ = N ^ π / 2 := rpow_sub_logBase_two hN
                    rw [Finset.card_insert_of_notMem hxF, Nat.cast_add, Nat.cast_one]
                    linarith
                  have heq := hmax.2.2.2 (insert x F₀) hfp_ins
                    (Finset.insert_subset hxI hF₀I) hsat_ins (Finset.subset_insert x F₀)
                  have hx_in : x ∈ F₀ := heq ▸ Finset.mem_insert_self x F₀
                  exact hxF hx_in
        container_small := fun P C hc => by
          cases P with
          | nil => exact False.elim hc
          | cons F₀ P' =>
            rcases hc with ⟨hF, hc'⟩ | ⟨rfl, _, hFfp, hF₀lt, rfl⟩
            · rcases (subPair F₀ hF).container_small P' C hc' with ⟨hCX, hlb⟩
              refine ⟨hCX, ?_⟩
              exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)).trans hlb
            · exact bdtt_claim26_and_complement hX hk2 hε hε_lb hH hFfp.1 hF₀lt
        contRel_unique := fun P C₁ C₂ h1 h2 => by
          cases P with
          | nil => exact False.elim h1
          | cons F₀ P' =>
            rcases h1 with ⟨hF1, hc1⟩ | ⟨_, hnot1, _, _, rfl⟩
            · rcases h2 with ⟨hF2, hc2⟩ | ⟨_, hnot2, _, _, _⟩
              · have heq : hF1 = hF2 := Subsingleton.elim _ _
                subst heq
                exact (subPair F₀ hF1).contRel_unique P' C₁ C₂ hc1 hc2
              · exact False.elim (hnot2 hF1)
            · rcases h2 with ⟨hF2, _⟩ | ⟨_, _, _, _, rfl⟩
              · exact False.elim (hnot1 hF2)
              · rfl
      }⟩

/-- Functional packaging of BDTT Theorem 8: returns a fingerprint map `f` taking every
`H`-independent subset `I ⊆ X` to a `(π, k)`-print `f I ∈ allPrints X π k`, a container map `g`
satisfying `printUnion (f I) ⊆ I ⊆ printUnion (f I) ∪ g (f I)` and
`|X \ g (f I)| ≥ |X|^(1 - 3^(k-1) * ε)`, and the active container family `𝒞`. -/
theorem bdtt_container_step {X : Finset V} {k : ℕ} {H : Finset (Finset V)} {π ε : ℝ}
    (hX : 2 ≤ X.card) (hk : 1 ≤ k) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hε : 0 < ε)
    (hε_lb : 2 * (k : ℝ) * logBase (X.card : ℝ) 2 ≤ ε)
    (hπ_lb : ((k - 1 : ℕ) : ℝ) * logBase (X.card : ℝ) 2 ≤ π)
    (hH : IsHomogeneous X k H (1 - π) ε) :
    let σ := (3 : ℝ) ^ (k - 1) * ε
    ∃ (prints : Finset (List (Finset V))) (f : Finset V → List (Finset V))
      (g : List (Finset V) → Finset V),
      prints ⊆ allPrints X π k ∧
      (∀ I ∈ indepSets X H, f I ∈ prints ∧
        printUnion (f I) ⊆ I ∧
        I ⊆ printUnion (f I) ∪ g (f I) ∧
        (printUnion (f I)).card ≤ (k - 1) * Nat.floor ((X.card : ℝ) ^ π)) ∧
      (∀ P ∈ prints, IsContainerSet X σ (g P)) := by
  intro σ
  obtain ⟨pair⟩ := bdtt_print_container_theorem hX hk hπ0 hπ1 hε hε_lb hπ_lb hH
  let f : Finset V → List (Finset V) := fun I =>
    if hI : I ∈ indepSets X H then (pair.dom_printRel I hI).choose else []
  have hf_rel : ∀ I ∈ indepSets X H, pair.printRel I (f I) := fun I hI => by
    dsimp only [f]; rw [dite_eq_left hI]; exact (pair.dom_printRel I hI).choose_spec
  let prints : Finset (List (Finset V)) := (indepSets X H).image f
  let g : List (Finset V) → Finset V := fun P =>
    if hP : ∃ C, pair.contRel P C then hP.choose else ∅
  have hg_rel : ∀ P ∈ prints, pair.contRel P (g P) := fun P hP => by
    rcases Finset.mem_image.mp hP with ⟨I, hI, rfl⟩
    have hex : ∃ C, pair.contRel (f I) C := pair.dom_contRel I (f I) (hf_rel I hI)
    dsimp only [g]; rw [dite_eq_left hex]; exact hex.choose_spec
  refine ⟨prints, f, g, ?_, ?_, ?_⟩
  · intro P hP
    rcases Finset.mem_image.mp hP with ⟨I, hI, rfl⟩
    exact (mem_allPrints_iff hk).mpr (pair.printRel_valid I (f I) (hf_rel I hI)).2
  · intro I hI
    have hfp : f I ∈ prints := Finset.mem_image_of_mem f hI
    have hs := pair.sandwich I (f I) (g (f I)) (hf_rel I hI) (hg_rel (f I) hfp)
    have hpr := (pair.printRel_valid I (f I) (hf_rel I hI)).2
    exact ⟨hfp, hs.1, hs.2, card_printUnion_le hpr⟩
  · intro P hP
    exact pair.container_small P (g P) (hg_rel P hP)

end BDTTContainers

/-! ## Section 3: Binomial Bounds, Container Packaging, Iteration & Counting -/

section PackagingAndCounting

variable {V : Type*}

/-- Elementary binomial lower bound: `(n / s)^s ≤ n.choose s` for `1 ≤ s ≤ n`. -/
lemma choose_ge_div_pow {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    ((n : ℝ) / (s : ℝ)) ^ s ≤ (Nat.choose n s : ℝ) := by
  have hfact : ∀ t ≤ n, (Nat.choose n t : ℝ) * (Nat.factorial t : ℝ) =
      ∏ i ∈ Finset.range t, ((n - i : ℕ) : ℝ) := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep : Nat.choose n (t + 1) * (t + 1) = Nat.choose n t * (n - t) :=
        Nat.choose_succ_right_eq n t
      calc (Nat.choose n (t + 1) : ℝ) * (Nat.factorial (t + 1) : ℝ)
          = ((Nat.choose n (t + 1) * (t + 1) : ℕ) : ℝ) * (Nat.factorial t : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
        _ = ((Nat.choose n t * (n - t) : ℕ) : ℝ) * (Nat.factorial t : ℝ) := by rw [hstep]
        _ = ((Nat.choose n t : ℝ) * (Nat.factorial t : ℝ)) * ((n - t : ℕ) : ℝ) := by
            push_cast; ring
        _ = (∏ i ∈ Finset.range t, ((n - i : ℕ) : ℝ)) * ((n - t : ℕ) : ℝ) := by
            rw [ih (by omega)]
        _ = ∏ i ∈ Finset.range (t + 1), ((n - i : ℕ) : ℝ) := (Finset.prod_range_succ _ t).symm
  have hfact_prod : (Nat.factorial s : ℝ) = ∏ i ∈ Finset.range s, ((s - i : ℕ) : ℝ) := by
    clear hfact hsn hs
    induction s with
    | zero => simp
    | succ t ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ']
      have hpos : ∀ i ∈ Finset.range t, ((t + 1 - (i + 1) : ℕ) : ℝ) = ((t - i : ℕ) : ℝ) :=
        fun _ _ => by congr 1; omega
      rw [Finset.prod_congr rfl hpos, ← ih]
      simp [mul_comm]
  have hterm : ∀ i ∈ Finset.range s,
      (n : ℝ) / (s : ℝ) ≤ ((n - i : ℕ) : ℝ) / ((s - i : ℕ) : ℝ) := by
    intro i hi
    have his : i < s := Finset.mem_range.mp hi
    have hsp : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hsip : (0 : ℝ) < ((s - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < s - i)
    rw [div_le_div_iff₀ hsp hsip]
    have hns : (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast hsn
    rw [Nat.cast_sub (by omega : i ≤ n), Nat.cast_sub (by omega : i ≤ s)]
    nlinarith
  have hprod : ((n : ℝ) / (s : ℝ)) ^ s ≤
      (∏ i ∈ Finset.range s, ((n - i : ℕ) : ℝ)) /
        (∏ i ∈ Finset.range s, ((s - i : ℕ) : ℝ)) := by
    have hprod_le : ∀ (T : Finset ℕ),
        (∀ i ∈ T, 0 ≤ (n : ℝ) / (s : ℝ) ∧ (n : ℝ) / (s : ℝ) ≤ ((n - i : ℕ) : ℝ) / ((s - i : ℕ) : ℝ)) →
        ∏ _i ∈ T, ((n : ℝ) / (s : ℝ)) ≤ ∏ i ∈ T, (((n - i : ℕ) : ℝ) / ((s - i : ℕ) : ℝ)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; simp
      | insert a T ha ih =>
        intro hT
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha' := hT a (Finset.mem_insert_self a T)
        have ih' := ih (fun i hi => hT i (Finset.mem_insert_of_mem hi))
        exact mul_le_mul ha'.2 ih' (Finset.prod_nonneg fun _ _ => by positivity)
          (ha'.1.trans ha'.2)
    calc ((n : ℝ) / (s : ℝ)) ^ s
        = ∏ _i ∈ Finset.range s, ((n : ℝ) / (s : ℝ)) := by simp [div_pow]
      _ ≤ ∏ i ∈ Finset.range s, (((n - i : ℕ) : ℝ) / ((s - i : ℕ) : ℝ)) :=
          hprod_le (Finset.range s) (fun i hi => ⟨by positivity, hterm i hi⟩)
      _ = (∏ i ∈ Finset.range s, ((n - i : ℕ) : ℝ)) /
            (∏ i ∈ Finset.range s, ((s - i : ℕ) : ℝ)) := by
          rw [← Finset.prod_div_distrib]
  have hfact_pos : (0 : ℝ) < (Nat.factorial s : ℝ) := by exact_mod_cast Nat.factorial_pos s
  rw [← hfact_prod, ← hfact s hsn, mul_div_cancel_right₀ _ (ne_of_gt hfact_pos)] at hprod
  exact hprod

/-- Elementary binomial upper bound: `n.choose m ≤ (e * n / m)^m` for `1 ≤ m`. -/
lemma choose_le_exp_mul_div_pow {n m : ℕ} (hm : 1 ≤ m) :
    (Nat.choose n m : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by
  have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hch_le : (Nat.choose n m : ℝ) ≤ (n : ℝ) ^ m / (Nat.factorial m : ℝ) := by
    rw [le_div_iff₀ hfact_pos]
    have hnat : Nat.choose n m * Nat.factorial m ≤ n ^ m := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
      exact Nat.descFactorial_le_pow n m
    exact_mod_cast hnat
  have hexp : (m : ℝ) ^ m / (Nat.factorial m : ℝ) ≤ Real.exp (m : ℝ) :=
    Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg m) m
  have hinv : (1 : ℝ) / (Nat.factorial m : ℝ) ≤ (Real.exp 1 / (m : ℝ)) ^ m := by
    have hm_pos : (0 : ℝ) < (m : ℝ) ^ m := by positivity
    rw [div_pow, ← Real.exp_nat_mul, mul_one, div_le_div_iff₀ hfact_pos hm_pos]
    rw [div_le_iff₀ hfact_pos] at hexp
    linarith
  calc (Nat.choose n m : ℝ)
      ≤ (n : ℝ) ^ m * (1 / (Nat.factorial m : ℝ)) := by simpa [div_eq_mul_inv] using hch_le
    _ ≤ (n : ℝ) ^ m * (Real.exp 1 / (m : ℝ)) ^ m :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by
        rw [← mul_pow]; congr 1; ring

lemma sum_choose_le_mul_choose {n m : ℕ} (hmn : 2 * m ≤ n) :
    ∑ i ∈ Finset.range (m + 1), Nat.choose n i ≤ (m + 1) * Nat.choose n m := by
  have hmono : ∀ i ≤ m, Nat.choose n i ≤ Nat.choose n m := by
    intro i hi
    induction m with
    | zero =>
      have : i = 0 := by omega
      simp [this]
    | succ t ih =>
      by_cases h : i = t + 1
      · simp [h]
      · have hle : Nat.choose n i ≤ Nat.choose n t := ih (by omega) (by omega)
        have hstep : Nat.choose n t ≤ Nat.choose n (t + 1) := by
          have heq := Nat.choose_succ_right_eq n t
          have hcomp : t + 1 ≤ n - t := by omega
          nlinarith
        exact hle.trans hstep
  calc ∑ i ∈ Finset.range (m + 1), Nat.choose n i
      ≤ ∑ _i ∈ Finset.range (m + 1), Nat.choose n m :=
        Finset.sum_le_sum fun i hi => hmono i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    _ = (m + 1) * Nat.choose n m := by simp

/-- Print-count compression: for `k ≥ 2`, `m ≥ 1`, and `k * m * (12 * k)^(k - 1) ≤ n`,
the total number of `(π, k)`-prints with `⌊n^π⌋ = m` is at most `∑_{i ≤ k * m} n.choose i`. -/
lemma card_prints_sum_le_sum_choose {n k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hscale : (k * m : ℝ) * ((12 * k : ℝ) ^ (k - 1)) ≤ (n : ℝ)) :
    ∑ ℓ ∈ Finset.range k, (∑ i ∈ Finset.range (m + 1), n.choose i) ^ ℓ ≤
      ∑ i ∈ Finset.range (k * m + 1), n.choose i := by
  have h12k_ge : (2 : ℝ) ≤ (12 * k : ℝ) ^ (k - 1) := by
    calc (2 : ℝ) ≤ (12 * k : ℝ) := by
          have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          linarith
      _ = (12 * k : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (12 * k : ℝ) ^ (k - 1) := by
          exact_mod_cast Nat.pow_le_pow_right (by omega : 1 ≤ 12 * k) (by omega : 1 ≤ k - 1)
  have hkm_le_n : k * m ≤ n := by
    have h1 : ((k * m : ℕ) : ℝ) ≤ (n : ℝ) := by
      calc ((k * m : ℕ) : ℝ) = (k * m : ℝ) * 1 := by push_cast; ring
        _ ≤ (k * m : ℝ) * ((12 * k : ℝ) ^ (k - 1)) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ (n : ℝ) := hscale
    exact_mod_cast h1
  have h2m_le_n : 2 * m ≤ n := (Nat.mul_le_mul_right m hk).trans hkm_le_n
  set S : ℕ := ∑ i ∈ Finset.range (m + 1), n.choose i
  have hS_pos : 1 ≤ S := by
    calc 1 = n.choose 0 := by simp
      _ ≤ S := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  have hlhs_le : (∑ ℓ ∈ Finset.range k, S ^ ℓ : ℝ) ≤
      (k : ℝ) * ((m + 1 : ℝ) * (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m) ^ (k - 1) := by
    have h1 : ∑ ℓ ∈ Finset.range k, S ^ ℓ ≤ k * S ^ (k - 1) := by
      calc ∑ ℓ ∈ Finset.range k, S ^ ℓ
          ≤ ∑ _ℓ ∈ Finset.range k, S ^ (k - 1) :=
            Finset.sum_le_sum fun ℓ hℓ => Nat.pow_le_pow_right hS_pos (by
              have := Finset.mem_range.mp hℓ; omega)
        _ = k * S ^ (k - 1) := by simp
    have hS_ub : (S : ℝ) ≤ (m + 1 : ℝ) * (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m := by
      calc (S : ℝ)
          ≤ ((m + 1) * n.choose m : ℝ) := by exact_mod_cast sum_choose_le_mul_choose h2m_le_n
        _ ≤ (m + 1 : ℝ) * (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m :=
            mul_le_mul_of_nonneg_left (choose_le_exp_mul_div_pow hm) (by positivity)
    calc (∑ ℓ ∈ Finset.range k, S ^ ℓ : ℝ)
        ≤ (k : ℝ) * (S : ℝ) ^ (k - 1) := by exact_mod_cast h1
      _ ≤ (k : ℝ) * ((m + 1 : ℝ) * (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hS_ub _) (by positivity)
  have he_lt : Real.exp 1 ≤ 3 := le_of_lt (by linarith [Real.exp_one_lt_d9])
  have hm1_le : (m + 1 : ℝ) ≤ (2 : ℝ) ^ m := by
    have hnat : ∀ r : ℕ, r + 1 ≤ 2 ^ r := fun r => by
      induction r with
      | zero => norm_num
      | succ t ih => rw [pow_succ]; omega
    exact_mod_cast hnat m
  have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (m * (k - 1)) := by
    have hk_two : k ≤ 2 ^ (k - 1) := by
      have : ∀ t : ℕ, t + 1 ≤ 2 ^ t := fun t => by
        induction t with
        | zero => norm_num
        | succ r ih => rw [pow_succ]; omega
      have := this (k - 1)
      omega
    exact_mod_cast hk_two.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hm))
  have hconst_le : (k : ℝ) * (m + 1 : ℝ) ^ (k - 1) * (Real.exp 1 * (k : ℝ)) ^ (m * (k - 1)) ≤
      ((12 * k : ℝ) ^ (k - 1)) ^ m := by
    have hbase : (4 * Real.exp 1 * (k : ℝ)) ≤ (12 * k : ℝ) := by nlinarith
    calc (k : ℝ) * (m + 1 : ℝ) ^ (k - 1) * (Real.exp 1 * (k : ℝ)) ^ (m * (k - 1))
        ≤ (2 : ℝ) ^ (m * (k - 1)) * ((2 : ℝ) ^ m) ^ (k - 1) *
            (Real.exp 1 * (k : ℝ)) ^ (m * (k - 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hk_le (pow_le_pow_left₀ (by positivity) hm1_le _)
              (by positivity) (by positivity))
            (by positivity)
      _ = (4 * Real.exp 1 * (k : ℝ)) ^ (m * (k - 1)) := by
          rw [← pow_mul, ← mul_pow, ← mul_pow]; congr 1; ring
      _ ≤ (12 * k : ℝ) ^ (m * (k - 1)) :=
          pow_le_pow_left₀ (by positivity) hbase _
      _ = ((12 * k : ℝ) ^ (k - 1)) ^ m := by rw [mul_comm m (k - 1), pow_mul]
  have hratio_lb : ((12 * k : ℝ) ^ (k - 1)) ^ m ≤ ((n : ℝ) / ((k * m : ℕ) : ℝ)) ^ m := by
    refine pow_le_pow_left₀ (by positivity) ?_ m
    rw [le_div_iff₀ (by exact_mod_cast (Nat.mul_pos (by omega) hm) : (0 : ℝ) < ((k * m : ℕ) : ℝ))]
    push_cast; linarith
  have hlhs_le_choose : (∑ ℓ ∈ Finset.range k, S ^ ℓ : ℝ) ≤ (n.choose (k * m) : ℝ) := by
    have hfac : ((Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m) ^ (k - 1) =
        (Real.exp 1 * (k : ℝ)) ^ (m * (k - 1)) *
          ((n : ℝ) / ((k * m : ℕ) : ℝ)) ^ (m * (k - 1)) := by
      rw [← pow_mul, ← mul_pow]
      congr 1
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have hm0 : (m : ℝ) ≠ 0 := by positivity
      push_cast; field_simp
    have hsplit_pow : ((n : ℝ) / ((k * m : ℕ) : ℝ)) ^ (k * m) =
        ((n : ℝ) / ((k * m : ℕ) : ℝ)) ^ m *
          ((n : ℝ) / ((k * m : ℕ) : ℝ)) ^ (m * (k - 1)) := by
      rw [← pow_add]
      congr 1
      have : m + m * (k - 1) = k * m := by
        have hk_eq : 1 + (k - 1) = k := by omega
        calc m + m * (k - 1) = m * (1 + (k - 1)) := by ring
          _ = m * k := by rw [hk_eq]
          _ = k * m := mul_comm m k
      exact this.symm
    calc (∑ ℓ ∈ Finset.range k, S ^ ℓ : ℝ)
        ≤ (k : ℝ) * ((m + 1 : ℝ) * (Real.exp 1 * (n : ℝ) / (m : ℝ)) ^ m) ^ (k - 1) := hlhs_le
      _ = (k : ℝ) * (m + 1 : ℝ) ^ (k - 1) * (Real.exp 1 * (k : ℝ)) ^ (m * (k - 1)) *
            ((n : ℝ) / ((k * m : ℕ) : ℝ)) ^ (m * (k - 1)) := by
          rw [mul_pow, hfac]; ring
      _ ≤ ((12 * k : ℝ) ^ (k - 1)) ^ m * ((n : ℝ) / ((k * m : ℕ) : ℝ)) ^ (m * (k - 1)) :=
          mul_le_mul_of_nonneg_right hconst_le (by positivity)
      _ ≤ ((n : ℝ) / ((k * m : ℕ) : ℝ)) ^ m *
            ((n : ℝ) / ((k * m : ℕ) : ℝ)) ^ (m * (k - 1)) :=
          mul_le_mul_of_nonneg_right hratio_lb (by positivity)
      _ = ((n : ℝ) / ((k * m : ℕ) : ℝ)) ^ (k * m) := hsplit_pow.symm
      _ ≤ (n.choose (k * m) : ℝ) := choose_ge_div_pow (Nat.mul_pos (by omega) hm) hkm_le_n
  have hsingle : n.choose (k * m) ≤ ∑ i ∈ Finset.range (k * m + 1), n.choose i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  exact (by exact_mod_cast hlhs_le_choose :
    ∑ ℓ ∈ Finset.range k, S ^ ℓ ≤ n.choose (k * m)).trans hsingle

/-- **Main Hypergraph Container Theorem** (scale-`τ` form, derived directly from BDTT Theorem 8
with zero scythe algorithm): for any `k`-uniform hypergraph `H` on `X` (`|X| ≥ 2`, `k ≥ 1`)
homogeneous at scale `τ ∈ (0, 1]` (i.e. `δ = -log_|X| τ`, so `τ * |X| = |X|^(1 - δ)`), there
exists a family `𝒞` of containers, a print map `f`, and a container map `g` such that:
1. every independent set `I ∈ indepSets X H` satisfies `printUnion (f I) ⊆ I ⊆ g (f I) ∈ 𝒞`
   with `|printUnion (f I)| ≤ (k - 1) * ⌊τ * |X|⌋`,
2. every container `C ∈ 𝒞` satisfies `C ⊆ X` and
   `|C| ≤ |X| - |X|^(1 - 3^(k - 1) * ε) + (k - 1) * τ * |X|`,
3. `|𝒞| ≤ ∑_{ℓ < k} (∑_{i ≤ ⌊τ * |X|⌋} |X|.choose i)^ℓ`, and whenever `k ≥ 2`, `1 ≤ ⌊τ * |X|⌋`,
   and `k * (12 * k)^(k - 1) * τ ≤ 1`, `|𝒞| ≤ ∑_{i ≤ k * ⌊τ * |X|⌋} |X|.choose i`. -/
theorem hypergraph_container_theorem {X : Finset V} {k : ℕ} {H : Finset (Finset V)} {τ ε : ℝ}
    (hX : 2 ≤ X.card) (hk : 1 ≤ k) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hε : 0 < ε)
    (hε_lb : 2 * (k : ℝ) * logBase (X.card : ℝ) 2 ≤ ε)
    (hτ_lb : (2 : ℝ) ^ (k - 1) ≤ τ * (X.card : ℝ))
    (hH : IsHomogeneous X k H (-logBase (X.card : ℝ) τ) ε) :
    let σ := (3 : ℝ) ^ (k - 1) * ε
    let m := Nat.floor (τ * (X.card : ℝ))
    ∃ (containers : Finset (Finset V)) (f : Finset V → List (Finset V))
      (g : List (Finset V) → Finset V),
      (∀ I ∈ indepSets X H,
        printUnion (f I) ⊆ I ∧
        I ⊆ g (f I) ∧
        g (f I) ∈ containers ∧
        (printUnion (f I)).card ≤ (k - 1) * m) ∧
      (∀ C ∈ containers,
        C ⊆ X ∧
        (C.card : ℝ) ≤ (X.card : ℝ) - (X.card : ℝ) ^ (1 - σ) + ((k - 1 : ℕ) : ℝ) * τ * (X.card : ℝ)) ∧
      containers.card ≤
        ∑ ℓ ∈ Finset.range k, (∑ i ∈ Finset.range (m + 1), X.card.choose i) ^ ℓ ∧
      (2 ≤ k → 1 ≤ m → (k : ℝ) * (12 * k : ℝ) ^ (k - 1) * τ ≤ 1 →
        containers.card ≤ ∑ i ∈ Finset.range (k * m + 1), X.card.choose i) := by
  intro σ m
  set N : ℝ := (X.card : ℝ)
  have hN : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hX
  have hNpos : 0 < N := by linarith
  set π : ℝ := 1 + logBase N τ
  have h1mπ : 1 - π = -logBase N τ := by dsimp only [π]; ring
  have hNπ : N ^ π = τ * N := by
    dsimp only [π]
    rw [Real.rpow_add hNpos, Real.rpow_one, rpow_logBase hN hτ0, mul_comm]
  have hπ1 : π ≤ 1 := by
    have : logBase N τ ≤ 0 := by
      have := logBase_mono_right hN hτ0 hτ1
      rwa [logBase_one] at this
    linarith
  have hπ_lb : ((k - 1 : ℕ) : ℝ) * logBase N 2 ≤ π := by
    have hpow : N ^ (((k - 1 : ℕ) : ℝ) * logBase N 2) ≤ N ^ π := by
      rw [rpow_mul_logBase_two hN (k - 1), hNπ]
      exact hτ_lb
    exact (Real.rpow_le_rpow_left_iff (by linarith : (1 : ℝ) < N)).mp hpow
  obtain ⟨prints, f, g₀, hprints_sub, hf_spec, hg_spec⟩ :=
    bdtt_container_step hX hk
      (by
        have := mul_nonneg (Nat.cast_nonneg (k - 1)) (le_of_lt (logBase_two_pos hN))
        linarith)
      hπ1 hε hε_lb hπ_lb (by rwa [h1mπ])
  let g : List (Finset V) → Finset V := fun P => printUnion P ∪ g₀ P
  let containers : Finset (Finset V) := prints.image g
  have hm_eq : Nat.floor (N ^ π) = m := by rw [hNπ]
  have hcard_le : containers.card ≤
      ∑ ℓ ∈ Finset.range k, (∑ i ∈ Finset.range (m + 1), X.card.choose i) ^ ℓ := by
    calc containers.card
        ≤ prints.card := Finset.card_image_le
      _ ≤ (allPrints X π k).card := Finset.card_le_card hprints_sub
      _ = ∑ ℓ ∈ Finset.range k, (∑ i ∈ Finset.range (m + 1), X.card.choose i) ^ ℓ := by
          rw [card_allPrints, hm_eq]
  refine ⟨containers, f, g, ?_, ?_, hcard_le, ?_⟩
  · intro I hI
    rcases hf_spec I hI with ⟨hfP, hsub1, hsub2, hpu⟩
    exact ⟨hsub1, hsub2, Finset.mem_image_of_mem g hfP, by rwa [hm_eq] at hpu⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨P, hP, rfl⟩
    have hPr : IsPrint X π k P := (mem_allPrints_iff hk).mp (hprints_sub hP)
    rcases hg_spec P hP with ⟨hgX, hdiff⟩
    refine ⟨Finset.union_subset (printUnion_subset hPr) hgX, ?_⟩
    have hg_ub : (g₀ P).card + (X \ g₀ P).card = X.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset hgX]
    have hg_r : ((g₀ P).card : ℝ) ≤ N - N ^ (1 - σ) := by
      have : ((g₀ P).card : ℝ) + ((X \ g₀ P).card : ℝ) = N := by dsimp only [N]; exact_mod_cast hg_ub
      linarith
    have hpu_r : ((printUnion P).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * τ * N := by
      calc ((printUnion P).card : ℝ)
          ≤ ((k - 1 : ℕ) : ℝ) * (Nat.floor (N ^ π) : ℝ) := by exact_mod_cast card_printUnion_le hPr
        _ ≤ ((k - 1 : ℕ) : ℝ) * N ^ π :=
            mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg (le_of_lt hNpos) π))
              (Nat.cast_nonneg _)
        _ = ((k - 1 : ℕ) : ℝ) * τ * N := by rw [hNπ]; ring
    calc ((printUnion P ∪ g₀ P).card : ℝ)
        ≤ ((printUnion P).card : ℝ) + ((g₀ P).card : ℝ) := by
          exact_mod_cast Finset.card_union_le _ _
      _ ≤ N - N ^ (1 - σ) + ((k - 1 : ℕ) : ℝ) * τ * N := by linarith
  · intro hk2 hm1 hτ_small
    refine hcard_le.trans (card_prints_sum_le_sum_choose hk2 hm1 ?_)
    have hm_le : (m : ℝ) ≤ τ * N := Nat.floor_le (by positivity)
    calc (k * m : ℝ) * (12 * k : ℝ) ^ (k - 1)
        ≤ (k * (τ * N)) * (12 * k : ℝ) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm_le (by positivity))
            (by positivity)
      _ = ((k : ℝ) * (12 * k : ℝ) ^ (k - 1) * τ) * N := by ring
      _ ≤ 1 * N := mul_le_mul_of_nonneg_right hτ_small (le_of_lt hNpos)
      _ = N := one_mul N

/-- **Iterated Supersaturation Container Theorem:** repeatedly applies BDTT Theorem 8 on any
container `C` with `|C| > M` and `|E(H[C])| ≥ E` (shrinking by at least `s_step ≥ 1` vertices
each round), producing a small family `𝒞` of containers each satisfying `|C₀| ≤ M ∨ |E(H[C₀])| < E`,
together with a small fingerprint `F ⊆ I ⊆ C₀` for every independent set `I`. -/
theorem iterated_hypergraph_containers {X : Finset V} {k M s_step : ℕ} {H : Finset (Finset V)}
    {δ δ₀ ε₀ E : ℝ}
    (_hX : 2 ≤ X.card) (hk : 1 ≤ k) (hM2 : 2 ≤ M) (hs_pos : 1 ≤ s_step)
    (hδ₀0 : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1) (hε₀ : 0 < ε₀)
    (hH_unif : IsUniform X k H) (hH_bdd : IsDeltaBounded X k H δ)
    (hδ_scale : (X.card : ℝ) ^ δ ≤ (M : ℝ) ^ δ₀)
    (hε₀_lb : 2 * (k : ℝ) * logBase (M : ℝ) 2 ≤ ε₀)
    (hπ₀_lb : ((k - 1 : ℕ) : ℝ) * logBase (M : ℝ) 2 ≤ 1 - δ₀)
    (hε₀_ub : ε₀ ≤ 1 + ((k - 1 : ℕ) : ℝ) * δ₀)
    (hE_lb : (X.card : ℝ) ^ (1 + ((k - 1 : ℕ) : ℝ) * δ₀ - ε₀) ≤ E)
    (hshrink : ((k - 1 : ℕ) : ℝ) * (X.card : ℝ) ^ (1 - δ₀) + (s_step : ℝ) ≤
      (M : ℝ) ^ (1 - (3 : ℝ) ^ (k - 1) * ε₀)) :
    let π₀ := 1 - δ₀
    let B := (allPrints X π₀ k).card
    let d := (X.card - M + s_step - 1) / s_step
    ∃ containers : Finset (Finset V),
      (∀ C₀ ∈ containers, C₀ ⊆ X ∧ (C₀.card ≤ M ∨ ((induced H C₀).card : ℝ) < E)) ∧
      (∀ I ∈ indepSets X H, ∃ C₀ ∈ containers, ∃ F ⊆ I,
        F.card ≤ d * ((k - 1) * Nat.floor ((X.card : ℝ) ^ π₀)) ∧ I ⊆ C₀) ∧
      containers.card ≤ B ^ d := by
  intro π₀ B d
  have hB1 : 1 ≤ B := one_le_card_allPrints X π₀ hk
  have hπ₀0 : 0 ≤ π₀ := by linarith
  have hπ₀1 : π₀ ≤ 1 := by linarith
  have hσ₀_le : (3 : ℝ) ^ (k - 1) * ε₀ ≤ 1 := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) ^ (1 - (3 : ℝ) ^ (k - 1) * ε₀) := by
      have hs1 : (1 : ℝ) ≤ (s_step : ℝ) := by exact_mod_cast hs_pos
      have hnn : 0 ≤ ((k - 1 : ℕ) : ℝ) * (X.card : ℝ) ^ (1 - δ₀) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      linarith
    have hM_r : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
    have := (le_rpow_iff_logBase_le hM_r (by norm_num : (0 : ℝ) < 1)).mp (by
      simpa using h1)
    rw [logBase_one] at this
    linarith
  have haux : ∀ (n : ℕ) (C : Finset V) (t : ℕ),
      C.card ≤ n → C ⊆ X → C.card ≤ M + t * s_step →
      ∃ containers : Finset (Finset V),
        (∀ C₀ ∈ containers, C₀ ⊆ C ∧ (C₀.card ≤ M ∨ ((induced H C₀).card : ℝ) < E)) ∧
        (∀ I ∈ indepSets C (induced H C), ∃ C₀ ∈ containers, ∃ F ⊆ I,
          F.card ≤ t * ((k - 1) * Nat.floor ((X.card : ℝ) ^ π₀)) ∧ I ⊆ C₀) ∧
        containers.card ≤ B ^ t := by
    intro n
    induction n with
    | zero =>
      intro C t hC0 _ _
      have hCM : C.card ≤ M := by omega
      refine ⟨{C}, ?_, ?_, ?_⟩
      · intro C₀ hC₀; rw [Finset.mem_singleton.mp hC₀]; exact ⟨Finset.Subset.rfl, Or.inl hCM⟩
      · intro I hI
        exact ⟨C, Finset.mem_singleton_self C, ∅, Finset.empty_subset I, by simp,
          Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1⟩
      · simp; exact Nat.one_le_pow t B hB1
    | succ n ih =>
      intro C t hCn hCX hCt
      by_cases hdone : C.card ≤ M ∨ ((induced H C).card : ℝ) < E
      · refine ⟨{C}, ?_, ?_, ?_⟩
        · intro C₀ hC₀; rw [Finset.mem_singleton.mp hC₀]; exact ⟨Finset.Subset.rfl, hdone⟩
        · intro I hI
          exact ⟨C, Finset.mem_singleton_self C, ∅, Finset.empty_subset I, by simp,
            Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1⟩
        · simp; exact Nat.one_le_pow t B hB1
      · push Not at hdone
        rcases hdone with ⟨hMC_lt, hE_le⟩
        have hMC : M ≤ C.card := le_of_lt hMC_lt
        have ht_pos : 1 ≤ t := by
          by_contra ht0
          have : t = 0 := by omega
          subst this; omega
        have hC2 : 2 ≤ C.card := hM2.trans hMC
        have hlog_mono : logBase (C.card : ℝ) 2 ≤ logBase (M : ℝ) 2 :=
          logBase_anti_left_of_one_le (by exact_mod_cast hM2) (by exact_mod_cast hMC) (by norm_num)
        have hHC_bdd : IsDeltaBounded C k (induced H C) δ₀ := by
          intro ℓ hℓ1 hℓk
          have hsub_deg : maxCodeg C (induced H C) ℓ ≤ maxCodeg X H ℓ := by
            refine Finset.sup_le fun u hu => ?_
            have huX : u ∈ X.powersetCard ℓ := Finset.mem_powersetCard.mpr
              ⟨(Finset.mem_powersetCard.mp hu).1.trans hCX, (Finset.mem_powersetCard.mp hu).2⟩
            exact (deg_mono (induced_subset H C) u).trans (deg_le_maxCodeg huX)
          calc (maxCodeg C (induced H C) ℓ : ℝ)
              ≤ (maxCodeg X H ℓ : ℝ) := by exact_mod_cast hsub_deg
            _ ≤ (X.card : ℝ) ^ (((k - ℓ : ℕ) : ℝ) * δ) := hH_bdd ℓ hℓ1 hℓk
            _ = ((X.card : ℝ) ^ δ) ^ (k - ℓ) := by
                rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg _), Real.rpow_natCast]
            _ ≤ ((M : ℝ) ^ δ₀) ^ (k - ℓ) :=
                pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _) hδ_scale _
            _ ≤ ((C.card : ℝ) ^ δ₀) ^ (k - ℓ) :=
                pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
                  (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hMC) hδ₀0) _
            _ = (C.card : ℝ) ^ (((k - ℓ : ℕ) : ℝ) * δ₀) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]
        have hHC_hom : IsHomogeneous C k (induced H C) (1 - π₀) ε₀ := by
          have h1m : 1 - π₀ = δ₀ := by dsimp only [π₀]; ring
          rw [h1m]
          refine ⟨isUniform_induced hH_unif, hHC_bdd, ?_⟩
          calc (C.card : ℝ) ^ (1 + ((k - 1 : ℕ) : ℝ) * δ₀ - ε₀)
              ≤ (X.card : ℝ) ^ (1 + ((k - 1 : ℕ) : ℝ) * δ₀ - ε₀) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _)
                  (by exact_mod_cast Finset.card_le_card hCX) (by linarith)
            _ ≤ E := hE_lb
            _ ≤ ((induced H C).card : ℝ) := hE_le
        obtain ⟨prints, f, g, hprints_sub, hf_spec, hg_spec⟩ :=
          bdtt_container_step hC2 hk hπ₀0 hπ₀1 hε₀
            (by nlinarith) (by nlinarith) hHC_hom
        have hstep_child : ∀ P ∈ prints,
            ∃ 𝒞P : Finset (Finset V),
              (∀ C₀ ∈ 𝒞P, C₀ ⊆ printUnion P ∪ g P ∧
                (C₀.card ≤ M ∨ ((induced H C₀).card : ℝ) < E)) ∧
              (∀ I ∈ indepSets (printUnion P ∪ g P) (induced H (printUnion P ∪ g P)),
                ∃ C₀ ∈ 𝒞P, ∃ F ⊆ I,
                  F.card ≤ (t - 1) * ((k - 1) * Nat.floor ((X.card : ℝ) ^ π₀)) ∧ I ⊆ C₀) ∧
              𝒞P.card ≤ B ^ (t - 1) := by
          intro P hP
          set CP : Finset V := printUnion P ∪ g P
          have hPr : IsPrint C π₀ k P := (mem_allPrints_iff hk).mp (hprints_sub hP)
          rcases hg_spec P hP with ⟨hgC, hdiff⟩
          have hCP_subC : CP ⊆ C := Finset.union_subset (printUnion_subset hPr) hgC
          have hCP_card_r : (CP.card : ℝ) ≤ (C.card : ℝ) - (s_step : ℝ) := by
            have hg_eq : ((g P).card : ℝ) + ((C \ g P).card : ℝ) = (C.card : ℝ) := by
              exact_mod_cast (by
                rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
                  Finset.union_sdiff_of_subset hgC] : (g P).card + (C \ g P).card = C.card)
            have hM_diff : (M : ℝ) ^ (1 - (3 : ℝ) ^ (k - 1) * ε₀) ≤
                (C.card : ℝ) ^ (1 - (3 : ℝ) ^ (k - 1) * ε₀) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hMC) (by linarith)
            have hpu_ub : ((printUnion P).card : ℝ) ≤ ((k - 1 : ℕ) : ℝ) * (X.card : ℝ) ^ π₀ := by
              calc ((printUnion P).card : ℝ)
                  ≤ ((k - 1 : ℕ) : ℝ) * (Nat.floor ((C.card : ℝ) ^ π₀) : ℝ) := by
                    exact_mod_cast card_printUnion_le hPr
                _ ≤ ((k - 1 : ℕ) : ℝ) * (C.card : ℝ) ^ π₀ :=
                    mul_le_mul_of_nonneg_left
                      (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (Nat.cast_nonneg _)
                _ ≤ ((k - 1 : ℕ) : ℝ) * (X.card : ℝ) ^ π₀ :=
                    mul_le_mul_of_nonneg_left
                      (Real.rpow_le_rpow (Nat.cast_nonneg _)
                        (by exact_mod_cast Finset.card_le_card hCX) hπ₀0) (Nat.cast_nonneg _)
            have hunion : (CP.card : ℝ) ≤ ((printUnion P).card : ℝ) + ((g P).card : ℝ) := by
              exact_mod_cast Finset.card_union_le _ _
            linarith
          have hCP_add : CP.card + s_step ≤ C.card := by
            have : (CP.card : ℝ) + (s_step : ℝ) ≤ (C.card : ℝ) := by linarith
            exact_mod_cast this
          have hCP_n : CP.card ≤ n := by omega
          have hCP_t : CP.card ≤ M + (t - 1) * s_step := by
            have hteq : t * s_step = (t - 1) * s_step + s_step := by
              have : t = (t - 1) + 1 := by omega
              conv_lhs => rw [this]
              ring
            omega
          exact ih CP (t - 1) hCP_n (hCP_subC.trans hCX) hCP_t
        let childFam : List (Finset V) → Finset (Finset V) := fun P =>
          if hP : P ∈ prints then (hstep_child P hP).choose else ∅
        have hchild_spec : ∀ P ∈ prints,
            (∀ C₀ ∈ childFam P, C₀ ⊆ printUnion P ∪ g P ∧
              (C₀.card ≤ M ∨ ((induced H C₀).card : ℝ) < E)) ∧
            (∀ I ∈ indepSets (printUnion P ∪ g P) (induced H (printUnion P ∪ g P)),
              ∃ C₀ ∈ childFam P, ∃ F ⊆ I,
                F.card ≤ (t - 1) * ((k - 1) * Nat.floor ((X.card : ℝ) ^ π₀)) ∧ I ⊆ C₀) ∧
            (childFam P).card ≤ B ^ (t - 1) := fun P hP => by
          dsimp only [childFam]; rw [dite_eq_left hP]; exact (hstep_child P hP).choose_spec
        refine ⟨prints.biUnion childFam, ?_, ?_, ?_⟩
        · intro C₀ hC₀
          rcases Finset.mem_biUnion.mp hC₀ with ⟨P, hP, hC₀P⟩
          rcases (hchild_spec P hP).1 C₀ hC₀P with ⟨hsubP, hok⟩
          have hPr : IsPrint C π₀ k P := (mem_allPrints_iff hk).mp (hprints_sub hP)
          exact ⟨hsubP.trans (Finset.union_subset (printUnion_subset hPr) (hg_spec P hP).1), hok⟩
        · intro I hI
          rcases hf_spec I hI with ⟨hfp, hpu_sub, hI_sub, hpu_card⟩
          have hI_ind : IsIndependent H I := by
            intro e he hsub
            have heC : e ⊆ C := hsub.trans (Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1)
            exact (Finset.mem_filter.mp hI).2 e (Finset.mem_filter.mpr ⟨he, heC⟩) hsub
          have hI_child : I ∈ indepSets (printUnion (f I) ∪ g (f I))
              (induced H (printUnion (f I) ∪ g (f I))) :=
            indepSets_induced_of_subset hI_sub hI_ind
          obtain ⟨C₀, hC₀, F', hF'I, hF'card, hIC₀⟩ := (hchild_spec (f I) hfp).2.1 I hI_child
          refine ⟨C₀, Finset.mem_biUnion.mpr ⟨f I, hfp, hC₀⟩,
            printUnion (f I) ∪ F', Finset.union_subset hpu_sub hF'I, ?_, hIC₀⟩
          have hpu_X : (printUnion (f I)).card ≤ (k - 1) * Nat.floor ((X.card : ℝ) ^ π₀) :=
            hpu_card.trans (Nat.mul_le_mul_left _ (Nat.floor_mono
              (Real.rpow_le_rpow (Nat.cast_nonneg _)
                (by exact_mod_cast Finset.card_le_card hCX) hπ₀0)))
          have hteq : t * ((k - 1) * Nat.floor ((X.card : ℝ) ^ π₀)) =
              (k - 1) * Nat.floor ((X.card : ℝ) ^ π₀) +
                (t - 1) * ((k - 1) * Nat.floor ((X.card : ℝ) ^ π₀)) := by
            have : t = (t - 1) + 1 := by omega
            conv_lhs => rw [this]
            ring
          calc (printUnion (f I) ∪ F').card
              ≤ (printUnion (f I)).card + F'.card := Finset.card_union_le _ _
            _ ≤ (k - 1) * Nat.floor ((X.card : ℝ) ^ π₀) +
                  (t - 1) * ((k - 1) * Nat.floor ((X.card : ℝ) ^ π₀)) :=
                Nat.add_le_add hpu_X hF'card
            _ = t * ((k - 1) * Nat.floor ((X.card : ℝ) ^ π₀)) := hteq.symm
        · have hprints_card : prints.card ≤ B :=
            Finset.card_le_card (hprints_sub.trans (allPrints_mono_verts hCX hπ₀0))
          calc (prints.biUnion childFam).card
              ≤ ∑ P ∈ prints, (childFam P).card := Finset.card_biUnion_le
            _ ≤ ∑ _P ∈ prints, B ^ (t - 1) :=
                Finset.sum_le_sum fun P hP => (hchild_spec P hP).2.2
            _ = prints.card * B ^ (t - 1) := by simp
            _ ≤ B * B ^ (t - 1) := Nat.mul_le_mul_right _ hprints_card
            _ = B ^ t := by
                have : t = (t - 1) + 1 := by omega
                conv_rhs => rw [this, pow_succ']
  have hXd : X.card ≤ M + d * s_step := by
    by_cases hXM : X.card ≤ M
    · omega
    · have hdiv : X.card - M ≤ d * s_step := by
        have hq := Nat.div_add_mod (X.card - M + s_step - 1) s_step
        have hr := Nat.mod_lt (X.card - M + s_step - 1) (by omega : 0 < s_step)
        have hmul : s_step * ((X.card - M + s_step - 1) / s_step) = d * s_step := mul_comm _ _
        omega
      omega
  obtain ⟨containers, hcont, hcov, hcard⟩ := haux X.card X d le_rfl Finset.Subset.rfl hXd
  refine ⟨containers, hcont, ?_, hcard⟩
  intro I hI
  rcases Finset.mem_filter.mp hI with ⟨hIX, hInd⟩
  exact hcov I (indepSets_induced_of_subset (Finset.mem_powerset.mp hIX) hInd)

/-- `α`-fraction corollary of `iterated_hypergraph_containers`: every output container `C₀`
satisfies `(C₀.card : ℝ) ≤ α * |X| ∨ |(induced H C₀)| < E`. -/
theorem iterated_hypergraph_containers_alpha {X : Finset V} {k s_step : ℕ} {H : Finset (Finset V)}
    {α δ δ₀ ε₀ E : ℝ}
    (hX : 2 ≤ X.card) (hk : 1 ≤ k) (hM2 : 2 ≤ Nat.floor (α * (X.card : ℝ)))
    (hs_pos : 1 ≤ s_step)
    (hδ₀0 : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1) (hε₀ : 0 < ε₀)
    (hH_unif : IsUniform X k H) (hH_bdd : IsDeltaBounded X k H δ)
    (hδ_scale : (X.card : ℝ) ^ δ ≤ (Nat.floor (α * (X.card : ℝ)) : ℝ) ^ δ₀)
    (hε₀_lb : 2 * (k : ℝ) * logBase (Nat.floor (α * (X.card : ℝ)) : ℝ) 2 ≤ ε₀)
    (hπ₀_lb : ((k - 1 : ℕ) : ℝ) * logBase (Nat.floor (α * (X.card : ℝ)) : ℝ) 2 ≤ 1 - δ₀)
    (hε₀_ub : ε₀ ≤ 1 + ((k - 1 : ℕ) : ℝ) * δ₀)
    (hE_lb : (X.card : ℝ) ^ (1 + ((k - 1 : ℕ) : ℝ) * δ₀ - ε₀) ≤ E)
    (hshrink : ((k - 1 : ℕ) : ℝ) * (X.card : ℝ) ^ (1 - δ₀) + (s_step : ℝ) ≤
      (Nat.floor (α * (X.card : ℝ)) : ℝ) ^ (1 - (3 : ℝ) ^ (k - 1) * ε₀)) :
    let M := Nat.floor (α * (X.card : ℝ))
    let B := (allPrints X (1 - δ₀) k).card
    let d := (X.card - M + s_step - 1) / s_step
    ∃ containers : Finset (Finset V),
      (∀ C₀ ∈ containers, C₀ ⊆ X ∧
        ((C₀.card : ℝ) ≤ α * (X.card : ℝ) ∨ ((induced H C₀).card : ℝ) < E)) ∧
      (∀ I ∈ indepSets X H, ∃ C₀ ∈ containers, I ⊆ C₀) ∧
      containers.card ≤ B ^ d := by
  intro M B d
  obtain ⟨containers, hcont, hcov, hcard⟩ :=
    iterated_hypergraph_containers hX hk hM2 hs_pos hδ₀0 hδ₀1 hε₀ hH_unif hH_bdd
      hδ_scale hε₀_lb hπ₀_lb hε₀_ub hE_lb hshrink
  refine ⟨containers, ?_, ?_, hcard⟩
  · intro C₀ hC₀
    rcases hcont C₀ hC₀ with ⟨hsub, hle | hsparse⟩
    · refine ⟨hsub, Or.inl ?_⟩
      have hα_nn : 0 ≤ α * (X.card : ℝ) := by
        by_contra hneg; push Not at hneg
        have : M = 0 := Nat.floor_of_nonpos (le_of_lt hneg)
        omega
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hα_nn)
    · exact ⟨hsub, Or.inr hsparse⟩
  · intro I hI
    rcases hcov I hI with ⟨C₀, hC₀, _, _, _, hIC₀⟩
    exact ⟨C₀, hC₀, hIC₀⟩

/-- Pure-sparsity corollary of `iterated_hypergraph_containers`: when `M.choose k < E`, every
output container satisfies `|E(H[C₀])| < E`. -/
theorem iterated_hypergraph_containers_sparse {X : Finset V} {k M s_step : ℕ}
    {H : Finset (Finset V)} {δ δ₀ ε₀ E : ℝ}
    (hX : 2 ≤ X.card) (hk : 1 ≤ k) (hM2 : 2 ≤ M) (hs_pos : 1 ≤ s_step)
    (hδ₀0 : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1) (hε₀ : 0 < ε₀)
    (hH_unif : IsUniform X k H) (hH_bdd : IsDeltaBounded X k H δ)
    (hδ_scale : (X.card : ℝ) ^ δ ≤ (M : ℝ) ^ δ₀)
    (hε₀_lb : 2 * (k : ℝ) * logBase (M : ℝ) 2 ≤ ε₀)
    (hπ₀_lb : ((k - 1 : ℕ) : ℝ) * logBase (M : ℝ) 2 ≤ 1 - δ₀)
    (hε₀_ub : ε₀ ≤ 1 + ((k - 1 : ℕ) : ℝ) * δ₀)
    (hE_lb : (X.card : ℝ) ^ (1 + ((k - 1 : ℕ) : ℝ) * δ₀ - ε₀) ≤ E)
    (hM_sparse : (M.choose k : ℝ) < E)
    (hshrink : ((k - 1 : ℕ) : ℝ) * (X.card : ℝ) ^ (1 - δ₀) + (s_step : ℝ) ≤
      (M : ℝ) ^ (1 - (3 : ℝ) ^ (k - 1) * ε₀)) :
    let B := (allPrints X (1 - δ₀) k).card
    let d := (X.card - M + s_step - 1) / s_step
    ∃ containers : Finset (Finset V),
      (∀ C₀ ∈ containers, C₀ ⊆ X ∧ ((induced H C₀).card : ℝ) < E) ∧
      (∀ I ∈ indepSets X H, ∃ C₀ ∈ containers, I ⊆ C₀) ∧
      containers.card ≤ B ^ d := by
  intro B d
  obtain ⟨containers, hcont, hcov, hcard⟩ :=
    iterated_hypergraph_containers hX hk hM2 hs_pos hδ₀0 hδ₀1 hε₀ hH_unif hH_bdd
      hδ_scale hε₀_lb hπ₀_lb hε₀_ub hE_lb hshrink
  refine ⟨containers, ?_, ?_, hcard⟩
  · intro C₀ hC₀
    rcases hcont C₀ hC₀ with ⟨hsub, hle | hsparse⟩
    · refine ⟨hsub, ?_⟩
      have hcard_le : (induced H C₀).card ≤ M.choose k := by
        calc (induced H C₀).card
            ≤ (C₀.powersetCard k).card := Finset.card_le_card (isUniform_induced hH_unif)
          _ = C₀.card.choose k := Finset.card_powersetCard k C₀
          _ ≤ M.choose k := Nat.choose_le_choose k hle
      exact (by exact_mod_cast hcard_le : ((induced H C₀).card : ℝ) ≤ (M.choose k : ℝ)).trans_lt
        hM_sparse
    · exact ⟨hsub, hsparse⟩
  · intro I hI
    rcases hcov I hI with ⟨C₀, hC₀, _, _, _, hIC₀⟩
    exact ⟨C₀, hC₀, hIC₀⟩

/-- **Independent-set counting corollary:** any container family `𝒞` covering `indepSets X H`
with every container of size `≤ s` yields `|I(H)| ≤ |𝒞| * 2^s`. -/
theorem card_indepSets_le_of_containers {X : Finset V} {H : Finset (Finset V)}
    {containers : Finset (Finset V)} {s : ℕ}
    (hcov : ∀ I ∈ indepSets X H, ∃ C ∈ containers, I ⊆ C)
    (hsize : ∀ C ∈ containers, C.card ≤ s) :
    (indepSets X H).card ≤ containers.card * 2 ^ s := by
  have hsub : indepSets X H ⊆ containers.biUnion Finset.powerset := by
    intro I hI
    rcases hcov I hI with ⟨C, hC, hIC⟩
    exact Finset.mem_biUnion.mpr ⟨C, hC, Finset.mem_powerset.mpr hIC⟩
  calc (indepSets X H).card
      ≤ (containers.biUnion Finset.powerset).card := Finset.card_le_card hsub
    _ ≤ ∑ C ∈ containers, C.powerset.card := Finset.card_biUnion_le
    _ = ∑ C ∈ containers, 2 ^ C.card := Finset.sum_congr rfl fun C _ => Finset.card_powerset C
    _ ≤ ∑ _C ∈ containers, 2 ^ s :=
        Finset.sum_le_sum fun C hC => Nat.pow_le_pow_right (by norm_num) (hsize C hC)
    _ = containers.card * 2 ^ s := by simp

/-- **Fixed-size independent-set counting corollary:** any container family `𝒞` covering
`indepSetsCard X H m` with every container of size `≤ s` yields
`|I_m(H)| ≤ |𝒞| * s.choose m`. -/
theorem card_indepSetsCard_le_of_containers {X : Finset V} {H : Finset (Finset V)}
    {containers : Finset (Finset V)} {s m : ℕ}
    (hcov : ∀ I ∈ indepSetsCard X H m, ∃ C ∈ containers, I ⊆ C)
    (hsize : ∀ C ∈ containers, C.card ≤ s) :
    (indepSetsCard X H m).card ≤ containers.card * s.choose m := by
  have hsub : indepSetsCard X H m ⊆ containers.biUnion (fun C => C.powersetCard m) := by
    intro I hI
    rcases hcov I hI with ⟨C, hC, hIC⟩
    exact Finset.mem_biUnion.mpr ⟨C, hC,
      Finset.mem_powersetCard.mpr ⟨hIC, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hI).1).2⟩⟩
  calc (indepSetsCard X H m).card
      ≤ (containers.biUnion (fun C => C.powersetCard m)).card := Finset.card_le_card hsub
    _ ≤ ∑ C ∈ containers, (C.powersetCard m).card := Finset.card_biUnion_le
    _ = ∑ C ∈ containers, C.card.choose m :=
        Finset.sum_congr rfl fun C _ => Finset.card_powersetCard m C
    _ ≤ ∑ _C ∈ containers, s.choose m :=
        Finset.sum_le_sum fun C hC => Nat.choose_le_choose m (hsize C hC)
    _ = containers.card * s.choose m := by simp

/-- Sparse exponential upper bound on `m`-element independent sets from a container cover:
`|I_m(H)| ≤ |𝒞| * (e * s / m)^m` for `1 ≤ m`. -/
theorem card_indepSetsCard_le_exp_of_containers {X : Finset V} {H : Finset (Finset V)}
    {containers : Finset (Finset V)} {s m : ℕ} (hm : 1 ≤ m)
    (hcov : ∀ I ∈ indepSetsCard X H m, ∃ C ∈ containers, I ⊆ C)
    (hsize : ∀ C ∈ containers, C.card ≤ s) :
    ((indepSetsCard X H m).card : ℝ) ≤
      (containers.card : ℝ) * (Real.exp 1 * (s : ℝ) / (m : ℝ)) ^ m := by
  calc ((indepSetsCard X H m).card : ℝ)
      ≤ (containers.card : ℝ) * (s.choose m : ℝ) := by
        exact_mod_cast card_indepSetsCard_le_of_containers hcov hsize
    _ ≤ (containers.card : ℝ) * (Real.exp 1 * (s : ℝ) / (m : ℝ)) ^ m :=
        mul_le_mul_of_nonneg_left (choose_le_exp_mul_div_pow hm) (Nat.cast_nonneg _)

/-- Sharp 1-step independent-set count from BDTT Theorem 8: since `⋃ P ⊆ I ⊆ ⋃ P ∪ g P`,
once `P` is fixed `I` is determined by `I \ ⋃ P ⊆ g P`, giving
`|I(H)| ≤ |ℱ_π^k(X)| * 2^(|X| - ⌈|X|^(1 - σ)⌉)` without losing `|⋃ P|` in the exponent. -/
theorem card_indepSets_le_of_bdtt {X : Finset V} {k : ℕ} {H : Finset (Finset V)} {π ε : ℝ}
    (hX : 2 ≤ X.card) (hk : 1 ≤ k) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hε : 0 < ε)
    (hε_lb : 2 * (k : ℝ) * logBase (X.card : ℝ) 2 ≤ ε)
    (hπ_lb : ((k - 1 : ℕ) : ℝ) * logBase (X.card : ℝ) 2 ≤ π)
    (hH : IsHomogeneous X k H (1 - π) ε) :
    let σ := (3 : ℝ) ^ (k - 1) * ε
    (indepSets X H).card ≤
      (allPrints X π k).card * 2 ^ (X.card - Nat.ceil ((X.card : ℝ) ^ (1 - σ))) := by
  intro σ
  obtain ⟨prints, f, g, hprints_sub, hf_spec, hg_spec⟩ :=
    bdtt_container_step hX hk hπ0 hπ1 hε hε_lb hπ_lb hH
  have hsub : indepSets X H ⊆
      prints.biUnion (fun P => (g P).powerset.image (fun T => printUnion P ∪ T)) := by
    intro I hI
    rcases hf_spec I hI with ⟨hfP, hpu, hIg, _⟩
    refine Finset.mem_biUnion.mpr ⟨f I, hfP, Finset.mem_image.mpr
      ⟨I \ printUnion (f I), Finset.mem_powerset.mpr ?_, Finset.union_sdiff_of_subset hpu⟩⟩
    intro x hx
    rcases Finset.mem_sdiff.mp hx with ⟨hxI, hxnot⟩
    rcases Finset.mem_union.mp (hIg hxI) with hxP | hxG
    · exact False.elim (hxnot hxP)
    · exact hxG
  have hg_size : ∀ P ∈ prints, (g P).card ≤ X.card - Nat.ceil ((X.card : ℝ) ^ (1 - σ)) := by
    intro P hP
    rcases hg_spec P hP with ⟨hgX, hdiff⟩
    have hceil : Nat.ceil ((X.card : ℝ) ^ (1 - σ)) ≤ (X \ g P).card := Nat.ceil_le.mpr hdiff
    have heq : (g P).card + (X \ g P).card = X.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hgX]
    omega
  calc (indepSets X H).card
      ≤ (prints.biUnion (fun P => (g P).powerset.image (fun T => printUnion P ∪ T))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ P ∈ prints, ((g P).powerset.image (fun T => printUnion P ∪ T)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ P ∈ prints, (g P).powerset.card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = ∑ P ∈ prints, 2 ^ (g P).card := Finset.sum_congr rfl fun P _ => Finset.card_powerset (g P)
    _ ≤ ∑ _P ∈ prints, 2 ^ (X.card - Nat.ceil ((X.card : ℝ) ^ (1 - σ))) :=
        Finset.sum_le_sum fun P hP => Nat.pow_le_pow_right (by norm_num) (hg_size P hP)
    _ = prints.card * 2 ^ (X.card - Nat.ceil ((X.card : ℝ) ^ (1 - σ))) := by simp
    _ ≤ (allPrints X π k).card * 2 ^ (X.card - Nat.ceil ((X.card : ℝ) ^ (1 - σ))) :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hprints_sub)

/-- Sharp 1-step `m`-element independent-set count from BDTT Theorem 8. -/
theorem card_indepSetsCard_le_of_bdtt {X : Finset V} {k m : ℕ} {H : Finset (Finset V)} {π ε : ℝ}
    (hX : 2 ≤ X.card) (hk : 1 ≤ k) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hε : 0 < ε)
    (hε_lb : 2 * (k : ℝ) * logBase (X.card : ℝ) 2 ≤ ε)
    (hπ_lb : ((k - 1 : ℕ) : ℝ) * logBase (X.card : ℝ) 2 ≤ π)
    (hH : IsHomogeneous X k H (1 - π) ε) :
    let σ := (3 : ℝ) ^ (k - 1) * ε
    (indepSetsCard X H m).card ≤
      ∑ P ∈ allPrints X π k,
        (X.card - Nat.ceil ((X.card : ℝ) ^ (1 - σ))).choose (m - (printUnion P).card) := by
  intro σ
  obtain ⟨prints, f, g, hprints_sub, hf_spec, hg_spec⟩ :=
    bdtt_container_step hX hk hπ0 hπ1 hε hε_lb hπ_lb hH
  have hsub : indepSetsCard X H m ⊆
      prints.biUnion (fun P =>
        ((g P).powersetCard (m - (printUnion P).card)).image (fun T => printUnion P ∪ T)) := by
    intro I hI
    rcases Finset.mem_filter.mp hI with ⟨hIm, hInd⟩
    rcases Finset.mem_powersetCard.mp hIm with ⟨hIX, hIcard⟩
    have hI_in : I ∈ indepSets X H := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIX, hInd⟩
    rcases hf_spec I hI_in with ⟨hfP, hpu, hIg, _⟩
    refine Finset.mem_biUnion.mpr ⟨f I, hfP, Finset.mem_image.mpr
      ⟨I \ printUnion (f I), Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
        Finset.union_sdiff_of_subset hpu⟩⟩
    · intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxI, hxnot⟩
      rcases Finset.mem_union.mp (hIg hxI) with hxP | hxG
      · exact False.elim (hxnot hxP)
      · exact hxG
    · rw [Finset.card_sdiff_of_subset hpu, hIcard]
  have hg_size : ∀ P ∈ prints, (g P).card ≤ X.card - Nat.ceil ((X.card : ℝ) ^ (1 - σ)) := by
    intro P hP
    rcases hg_spec P hP with ⟨hgX, hdiff⟩
    have hceil : Nat.ceil ((X.card : ℝ) ^ (1 - σ)) ≤ (X \ g P).card := Nat.ceil_le.mpr hdiff
    have heq : (g P).card + (X \ g P).card = X.card := by
      rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hgX]
    omega
  calc (indepSetsCard X H m).card
      ≤ (prints.biUnion (fun P =>
          ((g P).powersetCard (m - (printUnion P).card)).image (fun T => printUnion P ∪ T))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ P ∈ prints,
          (((g P).powersetCard (m - (printUnion P).card)).image (fun T => printUnion P ∪ T)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ P ∈ prints, ((g P).powersetCard (m - (printUnion P).card)).card :=
        Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ = ∑ P ∈ prints, (g P).card.choose (m - (printUnion P).card) :=
        Finset.sum_congr rfl fun P _ => Finset.card_powersetCard _ (g P)
    _ ≤ ∑ P ∈ prints,
          (X.card - Nat.ceil ((X.card : ℝ) ^ (1 - σ))).choose (m - (printUnion P).card) :=
        Finset.sum_le_sum fun P hP => Nat.choose_le_choose _ (hg_size P hP)
    _ ≤ ∑ P ∈ allPrints X π k,
          (X.card - Nat.ceil ((X.card : ℝ) ^ (1 - σ))).choose (m - (printUnion P).card) :=
        Finset.sum_le_sum_of_subset hprints_sub

/-- Independent-set count derived directly from `iterated_hypergraph_containers` when every
sparse induced subhypergraph has bounded independence number `≤ α₀`. -/
theorem card_indepSets_le_of_iterated {X : Finset V} {k M s_step α₀ : ℕ} {H : Finset (Finset V)}
    {δ δ₀ ε₀ E : ℝ}
    (hX : 2 ≤ X.card) (hk : 1 ≤ k) (hM2 : 2 ≤ M) (hs_pos : 1 ≤ s_step)
    (hδ₀0 : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1) (hε₀ : 0 < ε₀)
    (hH_unif : IsUniform X k H) (hH_bdd : IsDeltaBounded X k H δ)
    (hδ_scale : (X.card : ℝ) ^ δ ≤ (M : ℝ) ^ δ₀)
    (hε₀_lb : 2 * (k : ℝ) * logBase (M : ℝ) 2 ≤ ε₀)
    (hπ₀_lb : ((k - 1 : ℕ) : ℝ) * logBase (M : ℝ) 2 ≤ 1 - δ₀)
    (hε₀_ub : ε₀ ≤ 1 + ((k - 1 : ℕ) : ℝ) * δ₀)
    (hE_lb : (X.card : ℝ) ^ (1 + ((k - 1 : ℕ) : ℝ) * δ₀ - ε₀) ≤ E)
    (hshrink : ((k - 1 : ℕ) : ℝ) * (X.card : ℝ) ^ (1 - δ₀) + (s_step : ℝ) ≤
      (M : ℝ) ^ (1 - (3 : ℝ) ^ (k - 1) * ε₀))
    (hsparse_size : ∀ C₀ ⊆ X, ((induced H C₀).card : ℝ) < E → C₀.card ≤ α₀)
    (hM_le : M ≤ α₀) :
    let B := (allPrints X (1 - δ₀) k).card
    let d := (X.card - M + s_step - 1) / s_step
    (indepSets X H).card ≤ B ^ d * 2 ^ α₀ := by
  intro B d
  obtain ⟨containers, hcont, hcov, hcard⟩ :=
    iterated_hypergraph_containers hX hk hM2 hs_pos hδ₀0 hδ₀1 hε₀ hH_unif hH_bdd
      hδ_scale hε₀_lb hπ₀_lb hε₀_ub hE_lb hshrink
  have hsize : ∀ C₀ ∈ containers, C₀.card ≤ α₀ := by
    intro C₀ hC₀
    rcases hcont C₀ hC₀ with ⟨hsub, hle | hsp⟩
    · exact hle.trans hM_le
    · exact hsparse_size C₀ hsub hsp
  have hcov' : ∀ I ∈ indepSets X H, ∃ C₀ ∈ containers, I ⊆ C₀ := fun I hI => by
    rcases hcov I hI with ⟨C₀, hC₀, _, _, _, hIC₀⟩
    exact ⟨C₀, hC₀, hIC₀⟩
  exact (card_indepSets_le_of_containers hcov' hsize).trans (Nat.mul_le_mul_right _ hcard)

/-- `m`-element independent-set count derived directly from `iterated_hypergraph_containers`. -/
theorem card_indepSetsCard_le_of_iterated {X : Finset V} {k M s_step α₀ m : ℕ}
    {H : Finset (Finset V)} {δ δ₀ ε₀ E : ℝ}
    (hX : 2 ≤ X.card) (hk : 1 ≤ k) (hM2 : 2 ≤ M) (hs_pos : 1 ≤ s_step)
    (hδ₀0 : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1) (hε₀ : 0 < ε₀)
    (hH_unif : IsUniform X k H) (hH_bdd : IsDeltaBounded X k H δ)
    (hδ_scale : (X.card : ℝ) ^ δ ≤ (M : ℝ) ^ δ₀)
    (hε₀_lb : 2 * (k : ℝ) * logBase (M : ℝ) 2 ≤ ε₀)
    (hπ₀_lb : ((k - 1 : ℕ) : ℝ) * logBase (M : ℝ) 2 ≤ 1 - δ₀)
    (hε₀_ub : ε₀ ≤ 1 + ((k - 1 : ℕ) : ℝ) * δ₀)
    (hE_lb : (X.card : ℝ) ^ (1 + ((k - 1 : ℕ) : ℝ) * δ₀ - ε₀) ≤ E)
    (hshrink : ((k - 1 : ℕ) : ℝ) * (X.card : ℝ) ^ (1 - δ₀) + (s_step : ℝ) ≤
      (M : ℝ) ^ (1 - (3 : ℝ) ^ (k - 1) * ε₀))
    (hsparse_size : ∀ C₀ ⊆ X, ((induced H C₀).card : ℝ) < E → C₀.card ≤ α₀)
    (hM_le : M ≤ α₀) :
    let B := (allPrints X (1 - δ₀) k).card
    let d := (X.card - M + s_step - 1) / s_step
    (indepSetsCard X H m).card ≤ B ^ d * α₀.choose m := by
  intro B d
  obtain ⟨containers, hcont, hcov, hcard⟩ :=
    iterated_hypergraph_containers hX hk hM2 hs_pos hδ₀0 hδ₀1 hε₀ hH_unif hH_bdd
      hδ_scale hε₀_lb hπ₀_lb hε₀_ub hE_lb hshrink
  have hsize : ∀ C₀ ∈ containers, C₀.card ≤ α₀ := by
    intro C₀ hC₀
    rcases hcont C₀ hC₀ with ⟨hsub, hle | hsp⟩
    · exact hle.trans hM_le
    · exact hsparse_size C₀ hsub hsp
  have hcov' : ∀ I ∈ indepSetsCard X H m, ∃ C₀ ∈ containers, I ⊆ C₀ := fun I hI => by
    rcases Finset.mem_filter.mp hI with ⟨hIm, hInd⟩
    have hIX : I ⊆ X := (Finset.mem_powersetCard.mp hIm).1
    rcases hcov I (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIX, hInd⟩) with
      ⟨C₀, hC₀, _, _, _, hIC₀⟩
    exact ⟨C₀, hC₀, hIC₀⟩
  exact (card_indepSetsCard_le_of_containers hcov' hsize).trans (Nat.mul_le_mul_right _ hcard)

end PackagingAndCounting

/-! ## Section 4: Explicit `k = 2` (Graph) and `k = 3` (3-Uniform) Specializations -/

section Specializations

variable {V : Type*}

lemma card_allPrints_two (X : Finset V) (π : ℝ) :
    (allPrints X π 2).card =
      1 + ∑ i ∈ Finset.range (Nat.floor ((X.card : ℝ) ^ π) + 1), X.card.choose i := by
  rw [card_allPrints, Finset.sum_range_succ, Finset.sum_range_one]
  simp

lemma card_allPrints_three (X : Finset V) (π : ℝ) :
    let S := ∑ i ∈ Finset.range (Nat.floor ((X.card : ℝ) ^ π) + 1), X.card.choose i
    (allPrints X π 3).card = 1 + S + S ^ 2 := by
  dsimp only
  rw [card_allPrints, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- The 2-uniform edge hypergraph of a simple graph `G` on vertex set `X`. -/
noncomputable def graphEdges (X : Finset V) (G : SimpleGraph V) : Finset (Finset V) :=
  (X.powersetCard 2).filter fun e => ∃ u ∈ e, ∃ v ∈ e, G.Adj u v

lemma isUniform_graphEdges (X : Finset V) (G : SimpleGraph V) :
    IsUniform X 2 (graphEdges X G) :=
  Finset.filter_subset _ _

lemma isIndependent_graphEdges_iff (X : Finset V) (G : SimpleGraph V) {I : Finset V}
    (hIX : I ⊆ X) :
    IsIndependent (graphEdges X G) I ↔ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v := by
  constructor
  · intro hI u hu v hv hadj
    have hne : u ≠ v := G.ne_of_adj hadj
    have he : ({u, v} : Finset V) ∈ graphEdges X G := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, Finset.card_pair hne⟩,
        u, by simp, v, by simp, hadj⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hIX hu
      · exact hIX ((Finset.mem_singleton.mp hx') ▸ hv)
    refine hI {u, v} he ?_
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact hu
    · exact (Finset.mem_singleton.mp hx') ▸ hv
  · intro hI e he hsub
    rcases (Finset.mem_filter.mp he).2 with ⟨u, hu, v, hv, hadj⟩
    exact hI u (hsub hu) v (hsub hv) hadj

/-- Explicit `k = 2` (graph) specialization of BDTT Theorem 8: only the single max-degree condition
`Δ_1(H) ≤ |X|^(1 - π)` and edge count `|H| ≥ |X|^(2 - π - ε)` are required, yielding
`σ = 3 * ε` and at most `1 + ∑_{i ≤ ⌊|X|^π⌋} |X|.choose i` containers. -/
theorem bdtt_graph_container_theorem {X : Finset V} {H : Finset (Finset V)} {π ε : ℝ}
    (hX : 2 ≤ X.card) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hε : 0 < ε)
    (hε_lb : 4 * logBase (X.card : ℝ) 2 ≤ ε)
    (hπ_lb : logBase (X.card : ℝ) 2 ≤ π)
    (hH_unif : IsUniform X 2 H)
    (hΔ1 : ∀ x ∈ X, (vertexDeg H x : ℝ) ≤ (X.card : ℝ) ^ (1 - π))
    (hH_lb : (X.card : ℝ) ^ (2 - π - ε) ≤ (H.card : ℝ)) :
    ∃ (containers : Finset (Finset V)) (f : Finset V → List (Finset V))
      (g : List (Finset V) → Finset V),
      (∀ I ∈ indepSets X H,
        printUnion (f I) ⊆ I ∧ I ⊆ g (f I) ∧ g (f I) ∈ containers ∧
        (printUnion (f I)).card ≤ Nat.floor ((X.card : ℝ) ^ π)) ∧
      (∀ C ∈ containers, C ⊆ X ∧
        (C.card : ℝ) ≤ (X.card : ℝ) - (X.card : ℝ) ^ (1 - 3 * ε) + (X.card : ℝ) ^ π) ∧
      containers.card ≤
        1 + ∑ i ∈ Finset.range (Nat.floor ((X.card : ℝ) ^ π) + 1), X.card.choose i := by
  have hbdd : IsDeltaBounded X 2 H (1 - π) := by
    intro ℓ h1 h2
    have hℓ : ℓ = 1 := by omega
    subst hℓ
    have hsup : maxCodeg X H 1 ≤ Nat.floor ((X.card : ℝ) ^ (1 - π)) := by
      refine Finset.sup_le fun u hu => Nat.le_floor ?_
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hu).2
      have hxX : x ∈ X := (Finset.mem_powersetCard.mp hu).1 (Finset.mem_singleton_self x)
      exact hΔ1 x hxX
    have := (Nat.cast_le.mpr hsup).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    simpa using this
  have hhom : IsHomogeneous X 2 H (1 - π) ε := by
    refine ⟨hH_unif, hbdd, ?_⟩
    convert hH_lb using 2
    ring
  obtain ⟨prints, f, g₀, hprints_sub, hf_spec, hg_spec⟩ :=
    bdtt_container_step hX (by norm_num) hπ0 hπ1 hε (by push_cast; linarith) (by simpa using hπ_lb) hhom
  let g : List (Finset V) → Finset V := fun P => printUnion P ∪ g₀ P
  let containers : Finset (Finset V) := prints.image g
  refine ⟨containers, f, g, ?_, ?_, ?_⟩
  · intro I hI
    rcases hf_spec I hI with ⟨hfp, h1, h2, hpu⟩
    exact ⟨h1, h2, Finset.mem_image_of_mem g hfp, by simpa using hpu⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨P, hP, rfl⟩
    have hPr : IsPrint X π 2 P := (mem_allPrints_iff (by norm_num)).mp (hprints_sub hP)
    rcases hg_spec P hP with ⟨hgX, hdiff⟩
    refine ⟨Finset.union_subset (printUnion_subset hPr) hgX, ?_⟩
    have hg_eq : ((g₀ P).card : ℝ) + ((X \ g₀ P).card : ℝ) = (X.card : ℝ) := by
      exact_mod_cast (by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hgX] : (g₀ P).card + (X \ g₀ P).card = X.card)
    have hpu_r : ((printUnion P).card : ℝ) ≤ (X.card : ℝ) ^ π := by
      calc ((printUnion P).card : ℝ)
          ≤ (Nat.floor ((X.card : ℝ) ^ π) : ℝ) := by
            exact_mod_cast (by simpa using card_printUnion_le hPr :
              (printUnion P).card ≤ Nat.floor ((X.card : ℝ) ^ π))
        _ ≤ (X.card : ℝ) ^ π := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    have hunion : ((printUnion P ∪ g₀ P).card : ℝ) ≤
        ((printUnion P).card : ℝ) + ((g₀ P).card : ℝ) := by exact_mod_cast Finset.card_union_le _ _
    have h3 : (3 : ℝ) ^ (2 - 1) * ε = 3 * ε := by norm_num
    rw [h3] at hdiff
    linarith
  · calc containers.card
        ≤ prints.card := Finset.card_image_le
      _ ≤ (allPrints X π 2).card := Finset.card_le_card hprints_sub
      _ = 1 + ∑ i ∈ Finset.range (Nat.floor ((X.card : ℝ) ^ π) + 1), X.card.choose i :=
          card_allPrints_two X π

/-- Explicit `k = 2` iterated graph container theorem. -/
theorem iterated_graph_containers {X : Finset V} {M s_step : ℕ} {H : Finset (Finset V)}
    {δ δ₀ ε₀ E : ℝ}
    (hX : 2 ≤ X.card) (hM2 : 2 ≤ M) (hs_pos : 1 ≤ s_step)
    (hδ₀0 : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1) (hε₀ : 0 < ε₀)
    (hH_unif : IsUniform X 2 H)
    (hΔ1 : ∀ x ∈ X, (vertexDeg H x : ℝ) ≤ (X.card : ℝ) ^ δ)
    (hδ_scale : (X.card : ℝ) ^ δ ≤ (M : ℝ) ^ δ₀)
    (hε₀_lb : 4 * logBase (M : ℝ) 2 ≤ ε₀)
    (hπ₀_lb : logBase (M : ℝ) 2 ≤ 1 - δ₀)
    (hε₀_ub : ε₀ ≤ 1 + δ₀)
    (hE_lb : (X.card : ℝ) ^ (1 + δ₀ - ε₀) ≤ E)
    (hshrink : (X.card : ℝ) ^ (1 - δ₀) + (s_step : ℝ) ≤ (M : ℝ) ^ (1 - 3 * ε₀)) :
    let B := 1 + ∑ i ∈ Finset.range (Nat.floor ((X.card : ℝ) ^ (1 - δ₀)) + 1), X.card.choose i
    let d := (X.card - M + s_step - 1) / s_step
    ∃ containers : Finset (Finset V),
      (∀ C₀ ∈ containers, C₀ ⊆ X ∧ (C₀.card ≤ M ∨ ((induced H C₀).card : ℝ) < E)) ∧
      (∀ I ∈ indepSets X H, ∃ C₀ ∈ containers, I ⊆ C₀) ∧
      containers.card ≤ B ^ d := by
  have hbdd : IsDeltaBounded X 2 H δ := by
    intro ℓ h1 h2
    have hℓ : ℓ = 1 := by omega
    subst hℓ
    have hsup : maxCodeg X H 1 ≤ Nat.floor ((X.card : ℝ) ^ δ) := by
      refine Finset.sup_le fun u hu => Nat.le_floor ?_
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hu).2
      exact hΔ1 x ((Finset.mem_powersetCard.mp hu).1 (Finset.mem_singleton_self x))
    have := (Nat.cast_le.mpr hsup).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    simpa using this
  obtain ⟨containers, hcont, hcov, hcard⟩ :=
    iterated_hypergraph_containers hX (by norm_num) hM2 hs_pos hδ₀0 hδ₀1 hε₀ hH_unif hbdd
      hδ_scale (by push_cast; linarith) (by simpa using hπ₀_lb) (by simpa using hε₀_ub)
      (by simpa using hE_lb) (by simpa [show (3 : ℝ) ^ (2 - 1) = 3 by norm_num] using hshrink)
  refine ⟨containers, hcont, fun I hI => by
      rcases hcov I hI with ⟨C₀, hC₀, _, _, _, hIC₀⟩; exact ⟨C₀, hC₀, hIC₀⟩, ?_⟩
  simpa [card_allPrints_two] using hcard

/-- Explicit `k = 3` (3-uniform) specialization of BDTT Theorem 8: requires only the degree bound
`Δ_1(H) ≤ |X|^(2 * (1 - π))`, pair-codegree bound `Δ_2(H) ≤ |X|^(1 - π)`, and edge count
`|H| ≥ |X|^(3 - 2 * π - ε)`, yielding `σ = 9 * ε` and at most `1 + S + S^2` containers
where `S = ∑_{i ≤ ⌊|X|^π⌋} |X|.choose i`. -/
theorem bdtt_three_uniform_container_theorem {X : Finset V} {H : Finset (Finset V)} {π ε : ℝ}
    (hX : 2 ≤ X.card) (hπ0 : 0 ≤ π) (hπ1 : π ≤ 1) (hε : 0 < ε)
    (hε_lb : 6 * logBase (X.card : ℝ) 2 ≤ ε)
    (hπ_lb : 2 * logBase (X.card : ℝ) 2 ≤ π)
    (hH_unif : IsUniform X 3 H)
    (hΔ1 : ∀ x ∈ X, (vertexDeg H x : ℝ) ≤ (X.card : ℝ) ^ (2 * (1 - π)))
    (hΔ2 : ∀ u ∈ X.powersetCard 2, (deg H u : ℝ) ≤ (X.card : ℝ) ^ (1 - π))
    (hH_lb : (X.card : ℝ) ^ (3 - 2 * π - ε) ≤ (H.card : ℝ)) :
    let S := ∑ i ∈ Finset.range (Nat.floor ((X.card : ℝ) ^ π) + 1), X.card.choose i
    ∃ (containers : Finset (Finset V)) (f : Finset V → List (Finset V))
      (g : List (Finset V) → Finset V),
      (∀ I ∈ indepSets X H,
        printUnion (f I) ⊆ I ∧ I ⊆ g (f I) ∧ g (f I) ∈ containers ∧
        (printUnion (f I)).card ≤ 2 * Nat.floor ((X.card : ℝ) ^ π)) ∧
      (∀ C ∈ containers, C ⊆ X ∧
        (C.card : ℝ) ≤ (X.card : ℝ) - (X.card : ℝ) ^ (1 - 9 * ε) + 2 * (X.card : ℝ) ^ π) ∧
      containers.card ≤ 1 + S + S ^ 2 := by
  intro S
  have hbdd : IsDeltaBounded X 3 H (1 - π) := by
    intro ℓ h1 h2
    have hcases : ℓ = 1 ∨ ℓ = 2 := by omega
    rcases hcases with rfl | rfl
    · have hsup : maxCodeg X H 1 ≤ Nat.floor ((X.card : ℝ) ^ (2 * (1 - π))) := by
        refine Finset.sup_le fun u hu => Nat.le_floor ?_
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hu).2
        exact hΔ1 x ((Finset.mem_powersetCard.mp hu).1 (Finset.mem_singleton_self x))
      have := (Nat.cast_le.mpr hsup).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      simpa using this
    · have hsup : maxCodeg X H 2 ≤ Nat.floor ((X.card : ℝ) ^ (1 - π)) :=
        Finset.sup_le fun u hu => Nat.le_floor (hΔ2 u hu)
      have := (Nat.cast_le.mpr hsup).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      simpa using this
  have hhom : IsHomogeneous X 3 H (1 - π) ε := by
    refine ⟨hH_unif, hbdd, ?_⟩
    convert hH_lb using 2
    ring
  obtain ⟨prints, f, g₀, hprints_sub, hf_spec, hg_spec⟩ :=
    bdtt_container_step hX (by norm_num) hπ0 hπ1 hε (by push_cast; linarith) (by norm_num; linarith) hhom
  let g : List (Finset V) → Finset V := fun P => printUnion P ∪ g₀ P
  let containers : Finset (Finset V) := prints.image g
  refine ⟨containers, f, g, ?_, ?_, ?_⟩
  · intro I hI
    rcases hf_spec I hI with ⟨hfp, h1, h2, hpu⟩
    exact ⟨h1, h2, Finset.mem_image_of_mem g hfp, by simpa using hpu⟩
  · intro C hC
    rcases Finset.mem_image.mp hC with ⟨P, hP, rfl⟩
    have hPr : IsPrint X π 3 P := (mem_allPrints_iff (by norm_num)).mp (hprints_sub hP)
    rcases hg_spec P hP with ⟨hgX, hdiff⟩
    refine ⟨Finset.union_subset (printUnion_subset hPr) hgX, ?_⟩
    have hg_eq : ((g₀ P).card : ℝ) + ((X \ g₀ P).card : ℝ) = (X.card : ℝ) := by
      exact_mod_cast (by
        rw [← Finset.card_union_of_disjoint Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset hgX] : (g₀ P).card + (X \ g₀ P).card = X.card)
    have hpu_r : ((printUnion P).card : ℝ) ≤ 2 * (X.card : ℝ) ^ π := by
      calc ((printUnion P).card : ℝ)
          ≤ 2 * (Nat.floor ((X.card : ℝ) ^ π) : ℝ) := by
            exact_mod_cast (by simpa using card_printUnion_le hPr :
              (printUnion P).card ≤ 2 * Nat.floor ((X.card : ℝ) ^ π))
        _ ≤ 2 * (X.card : ℝ) ^ π :=
            mul_le_mul_of_nonneg_left (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
              (by norm_num)
    have hunion : ((printUnion P ∪ g₀ P).card : ℝ) ≤
        ((printUnion P).card : ℝ) + ((g₀ P).card : ℝ) := by exact_mod_cast Finset.card_union_le _ _
    have h9 : (3 : ℝ) ^ (3 - 1) * ε = 9 * ε := by norm_num
    rw [h9] at hdiff
    linarith
  · calc containers.card
        ≤ prints.card := Finset.card_image_le
      _ ≤ (allPrints X π 3).card := Finset.card_le_card hprints_sub
      _ = 1 + S + S ^ 2 := card_allPrints_three X π

/-- Explicit `k = 3` iterated container theorem for 3-uniform conflict hypergraphs. -/
theorem iterated_three_uniform_containers {X : Finset V} {M s_step : ℕ} {H : Finset (Finset V)}
    {δ δ₀ ε₀ E : ℝ}
    (hX : 2 ≤ X.card) (hM2 : 2 ≤ M) (hs_pos : 1 ≤ s_step)
    (hδ₀0 : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1) (hε₀ : 0 < ε₀)
    (hH_unif : IsUniform X 3 H)
    (hΔ1 : ∀ x ∈ X, (vertexDeg H x : ℝ) ≤ (X.card : ℝ) ^ (2 * δ))
    (hΔ2 : ∀ u ∈ X.powersetCard 2, (deg H u : ℝ) ≤ (X.card : ℝ) ^ δ)
    (hδ_scale : (X.card : ℝ) ^ δ ≤ (M : ℝ) ^ δ₀)
    (hε₀_lb : 6 * logBase (M : ℝ) 2 ≤ ε₀)
    (hπ₀_lb : 2 * logBase (M : ℝ) 2 ≤ 1 - δ₀)
    (hε₀_ub : ε₀ ≤ 1 + 2 * δ₀)
    (hE_lb : (X.card : ℝ) ^ (1 + 2 * δ₀ - ε₀) ≤ E)
    (hshrink : 2 * (X.card : ℝ) ^ (1 - δ₀) + (s_step : ℝ) ≤ (M : ℝ) ^ (1 - 9 * ε₀)) :
    let S := ∑ i ∈ Finset.range (Nat.floor ((X.card : ℝ) ^ (1 - δ₀)) + 1), X.card.choose i
    let d := (X.card - M + s_step - 1) / s_step
    ∃ containers : Finset (Finset V),
      (∀ C₀ ∈ containers, C₀ ⊆ X ∧ (C₀.card ≤ M ∨ ((induced H C₀).card : ℝ) < E)) ∧
      (∀ I ∈ indepSets X H, ∃ C₀ ∈ containers, I ⊆ C₀) ∧
      containers.card ≤ (1 + S + S ^ 2) ^ d := by
  have hbdd : IsDeltaBounded X 3 H δ := by
    intro ℓ h1 h2
    have hcases : ℓ = 1 ∨ ℓ = 2 := by omega
    rcases hcases with rfl | rfl
    · have hsup : maxCodeg X H 1 ≤ Nat.floor ((X.card : ℝ) ^ (2 * δ)) := by
        refine Finset.sup_le fun u hu => Nat.le_floor ?_
        obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_powersetCard.mp hu).2
        exact hΔ1 x ((Finset.mem_powersetCard.mp hu).1 (Finset.mem_singleton_self x))
      have := (Nat.cast_le.mpr hsup).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      simpa using this
    · have hsup : maxCodeg X H 2 ≤ Nat.floor ((X.card : ℝ) ^ δ) :=
        Finset.sup_le fun u hu => Nat.le_floor (hΔ2 u hu)
      have := (Nat.cast_le.mpr hsup).trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      simpa using this
  obtain ⟨containers, hcont, hcov, hcard⟩ :=
    iterated_hypergraph_containers hX (by norm_num) hM2 hs_pos hδ₀0 hδ₀1 hε₀ hH_unif hbdd
      hδ_scale (by push_cast; linarith) (by simpa using hπ₀_lb) (by simpa using hε₀_ub)
      (by simpa using hE_lb) (by simpa [show (3 : ℝ) ^ (3 - 1) = 9 by norm_num] using hshrink)
  refine ⟨containers, hcont, fun I hI => by
      rcases hcov I hI with ⟨C₀, hC₀, _, _, _, hIC₀⟩; exact ⟨C₀, hC₀, hIC₀⟩, ?_⟩
  simpa [card_allPrints_three] using hcard

/-- The 3-uniform triangle hypergraph of a simple graph `G` on vertex set `X`. -/
noncomputable def triangleHypergraph (X : Finset V) (G : SimpleGraph V) : Finset (Finset V) :=
  (X.powersetCard 3).filter fun e =>
    ∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ G.Adj a b ∧ G.Adj b c ∧ G.Adj a c

lemma isUniform_triangleHypergraph (X : Finset V) (G : SimpleGraph V) :
    IsUniform X 3 (triangleHypergraph X G) :=
  Finset.filter_subset _ _

lemma isIndependent_triangleHypergraph_iff (X : Finset V) (G : SimpleGraph V) {I : Finset V}
    (hIX : I ⊆ X) :
    IsIndependent (triangleHypergraph X G) I ↔
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, G.Adj a b → G.Adj b c → ¬ G.Adj a c := by
  constructor
  · intro hI a ha b hb c hc hab hbc hac
    have hab' : a ≠ b := G.ne_of_adj hab
    have hbc' : b ≠ c := G.ne_of_adj hbc
    have hac' : a ≠ c := G.ne_of_adj hac
    have hcard : ({a, b, c} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hbc']
      · simp [hab', hac']
    have hsubX : ({a, b, c} : Finset V) ⊆ X := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hIX ha
      · rcases Finset.mem_insert.mp hx' with rfl | hx''
        · exact hIX hb
        · exact hIX ((Finset.mem_singleton.mp hx'') ▸ hc)
    have hmem : ({a, b, c} : Finset V) ∈ triangleHypergraph X G :=
      Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hsubX, hcard⟩,
        a, by simp, b, by simp, c, by simp, hab', hbc', hac', hab, hbc, hac⟩
    refine hI {a, b, c} hmem ?_
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ha
    · rcases Finset.mem_insert.mp hx' with rfl | hx''
      · exact hb
      · exact (Finset.mem_singleton.mp hx'') ▸ hc
  · intro hI e he hsub
    rcases (Finset.mem_filter.mp he).2 with ⟨a, ha, b, hb, c, hc, _, _, _, hab, hbc, hac⟩
    exact hI a (hsub ha) b (hsub hb) c (hsub hc) hab hbc hac

/-- The 3-uniform directed 3-cycle hypergraph of an arbitrary binary relation `adj` on `X`. -/
noncomputable def threeCycleHypergraph (X : Finset V) (adj : V → V → Prop) : Finset (Finset V) :=
  (X.powersetCard 3).filter fun e =>
    ∃ a ∈ e, ∃ b ∈ e, ∃ c ∈ e, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ adj a b ∧ adj b c ∧ adj c a

lemma isUniform_threeCycleHypergraph (X : Finset V) (adj : V → V → Prop) :
    IsUniform X 3 (threeCycleHypergraph X adj) :=
  Finset.filter_subset _ _

/-- Every pair `u` has codegree at most `|X|` in any 3-uniform hypergraph on `X`. -/
lemma three_uniform_deg_pair_le {X u : Finset V} {H : Finset (Finset V)}
    (hH : IsUniform X 3 H) (hu : u.card = 2) :
    deg H u ≤ X.card := by
  have hlink : IsUniform X 1 (link H u) := isUniform_link hH hu
  calc deg H u = (link H u).card := rfl
    _ ≤ (X.powersetCard 1).card := Finset.card_le_card hlink
    _ = X.card := by rw [Finset.card_powersetCard, Nat.choose_one_right]

/-- Triangle-free induced-subset counting corollary via iterated 3-uniform containers. -/
theorem card_triangleFree_subsets_le {X : Finset V} {G : SimpleGraph V} {M s_step α₀ : ℕ}
    {δ δ₀ ε₀ E : ℝ}
    (hX : 2 ≤ X.card) (hM2 : 2 ≤ M) (hs_pos : 1 ≤ s_step)
    (hδ₀0 : 0 ≤ δ₀) (hδ₀1 : δ₀ ≤ 1) (hε₀ : 0 < ε₀)
    (hΔ1 : ∀ x ∈ X, (vertexDeg (triangleHypergraph X G) x : ℝ) ≤ (X.card : ℝ) ^ (2 * δ))
    (hΔ2 : ∀ u ∈ X.powersetCard 2, (deg (triangleHypergraph X G) u : ℝ) ≤ (X.card : ℝ) ^ δ)
    (hδ_scale : (X.card : ℝ) ^ δ ≤ (M : ℝ) ^ δ₀)
    (hε₀_lb : 6 * logBase (M : ℝ) 2 ≤ ε₀)
    (hπ₀_lb : 2 * logBase (M : ℝ) 2 ≤ 1 - δ₀)
    (hε₀_ub : ε₀ ≤ 1 + 2 * δ₀)
    (hE_lb : (X.card : ℝ) ^ (1 + 2 * δ₀ - ε₀) ≤ E)
    (hshrink : 2 * (X.card : ℝ) ^ (1 - δ₀) + (s_step : ℝ) ≤ (M : ℝ) ^ (1 - 9 * ε₀))
    (hsparse_size : ∀ C₀ ⊆ X, ((induced (triangleHypergraph X G) C₀).card : ℝ) < E → C₀.card ≤ α₀)
    (hM_le : M ≤ α₀) :
    let S := ∑ i ∈ Finset.range (Nat.floor ((X.card : ℝ) ^ (1 - δ₀)) + 1), X.card.choose i
    let d := (X.card - M + s_step - 1) / s_step
    (X.powerset.filter fun I =>
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, G.Adj a b → G.Adj b c → ¬ G.Adj a c).card ≤
      (1 + S + S ^ 2) ^ d * 2 ^ α₀ := by
  intro S d
  obtain ⟨containers, hcont, hcov, hcard⟩ :=
    iterated_three_uniform_containers hX hM2 hs_pos hδ₀0 hδ₀1 hε₀
      (isUniform_triangleHypergraph X G) hΔ1 hΔ2 hδ_scale hε₀_lb hπ₀_lb hε₀_ub hE_lb hshrink
  have heq : X.powerset.filter (fun I =>
      ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I, G.Adj a b → G.Adj b c → ¬ G.Adj a c) =
      indepSets X (triangleHypergraph X G) := by
    ext I
    simp only [indepSets, Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hIX, htf⟩
      exact ⟨hIX, (isIndependent_triangleHypergraph_iff X G hIX).mpr htf⟩
    · rintro ⟨hIX, hind⟩
      exact ⟨hIX, (isIndependent_triangleHypergraph_iff X G hIX).mp hind⟩
  rw [heq]
  have hsize : ∀ C₀ ∈ containers, C₀.card ≤ α₀ := fun C₀ hC₀ => by
    rcases hcont C₀ hC₀ with ⟨hsub, hle | hsp⟩
    · exact hle.trans hM_le
    · exact hsparse_size C₀ hsub hsp
  exact (card_indepSets_le_of_containers hcov hsize).trans (Nat.mul_le_mul_right _ hcard)

end Specializations

end DATG.Core.HypergraphContainers

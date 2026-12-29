/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/
import DATG.Core.HypergraphNeighborhoodPacking
import DATG.Core.IndependentSets
import DATG.Targets.Tuza.OrientedTuzaThreeHalves
import DATG.Targets.Tuza.MultLeThree
import DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap
import DATG.Targets.Tuza.CapThreeCoupledPivot
import DATG.Targets.Tuza.InactiveCenterCompression
import DATG.Targets.Tuza.WidthThreeFourThirds
import Mathlib.Tactic

/-!
# DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths — Cap-Three `25τ ≤ 49ν` & Exact-Three `50τ ≤ 93ν`

Lean 4.35 certification of Astra #128 §6:

1. **Cap-3 Packing Table Instantiation (`Section 1`, §6.1, Eq. (7)):**
   - Instantiates `DATG.Core.HypergraphNeighborhoodPacking.linearTriple_neighborhood_weight_bound`
     with the exact 10-entry rational weight table
     `(1, 1/2, 1/3, 2/5, 153/500, 431/1625, 17/50, 1049/3750, 44019/178750, 617603/2770625)`
     checked via cleared-integer kernel reduction (`packDenom = 33247500`), proving
     `capThree_packing_weight_lower_bound`: `∑ T ∈ F, packWeight3 (sortedMult D F T) ≤ (nuSel D F : ℚ)`.
2. **Book-Peel Induction & Cover Charge Table (`Section 2`, §6.2):**
   - `book_peel_preserves_ratio`: deleting a book on a row with two multiplicity-1 arcs preserves
     `a * tauSel ≤ b * nuSel` for any `a ≤ b`.
   - Exact cover charge function `coverCharge3` matching all seven non-peel entries of the §6 table
     and verifying `25 * coverCharge3 ≤ 49 * packWeight3` (and `50 * coverCharge3 ≤ 93 * packWeight3`
     on `(3, 3, 3)`).
3. **Exact Relative-Order & Gap-Assignment Counting Engine (`Section 3`, §6.2):**
   - `card_equiv_of_relOrder` (via `InactiveCenterCompression.card_equiv_chain_lt`) and exact
     factorial gap-assignment decomposition `card_perm_gapAssign`.
   - Pure-kernel verification of the exact single-arc mark probability `p_e = a!(h-a)!/((h+1)!(k+2))`,
     all four two-arc joint count matrices (`22: [3,1;4,3]`, `23: [15,5;18,14]`, `32: [14,5;18,15]`,
     `33: [81,29;93,81]`), single/double exterior reductions (`44/100`, `26/100`), mixed rebates
     `b_k = (7/50)(k-1)p_{k3}`, and `h ≥ 2` surplus bounds.
4. **Joint-Mark Orientation Cover Bound (`Section 4`, §6.2):**
   - Uniform random vertex order purchasing backward shared arcs, marking backward shared arcs where
     every incident row has another backward shared arc, removing a triangle-free independent set
     of size `≥ (3v - e)/5` (via `triangleFree_indepNum_ge_threeV_sub_E_div_five`), and matching
     mixed repair requests (`≥ 2/5` of request edges via `degTwo_triangleFree_matching_ge_two_fifths`),
     proving `capThree_jointMark_cover_upper_bound`:
     `(tauSel D F : ℚ) ≤ ∑ T ∈ F, coverCharge3 (sortedMult D F T)`.
5. **Headline Theorems (`Section 5`):**
   - `oriented_multLeThree_sel_tuza_49_25`: `25 * tauSel D F ≤ 49 * nuSel D F`.
   - `oriented_multLeThree_tuza_49_25`: `25 * tauC3 D ≤ 49 * nuC3 D`.
   - `oriented_exactThreeReg_sel_tuza_93_50` & `oriented_exactThreeReg_tuza_93_50`:
     `50 * tauSel D F ≤ 93 * nuSel D F` and `50 * tauC3 D ≤ 93 * nuC3 D`.
   - `glued_capThree_and_widthThree_tuza_49_25`: arbitrary-multiplicity 1-arc-glued hierarchy
     combining oriented cap-3 and partial-3-tree leaves at `25τ ≤ 49ν`.
-/

namespace DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths

open DATG.Core.HypergraphNeighborhoodPacking
open DATG.Core.IndependentSets
open DATG.Core.BlossomMatching
open DATG.Core.HoleRotation
open DATG.Targets.Tuza
open DATG.Targets.Tuza.OrientedTuzaThreeHalves
open DATG.Targets.Tuza.MultLeThree
open DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap
open DATG.Targets.Tuza.CapThreeCoupledPivot
open DATG.Targets.Tuza.InactiveCenterCompression
open scoped BigOperators Classical

/-! ## Section 1: Cap-3 Packing Table Instantiation (§6.1, Eq. (7)) -/

section CapThreePackingTable

/-- Common integer denominator `12 * 2770625 = 33247500` for the 10-entry cap-3 packing table. -/
def packDenom : ℕ := 33247500

/-- Exact 10-entry rational packing weight table on sorted triples `(a, b, c)` in `{1, 2, 3}³`. -/
def packWeight3Sorted (a b c : ℕ) : ℚ :=
  match a, b, c with
  | 1, 1, 1 => 1
  | 1, 1, 2 => 1 / 2
  | 1, 1, 3 => 1 / 3
  | 1, 2, 2 => 2 / 5
  | 1, 2, 3 => 153 / 500
  | 1, 3, 3 => 431 / 1625
  | 2, 2, 2 => 17 / 50
  | 2, 2, 3 => 1049 / 3750
  | 2, 3, 3 => 44019 / 178750
  | 3, 3, 3 => 617603 / 2770625
  | _, _, _ => 0

/-- Packing weight evaluated on a sorted multiplicity triple `p : ℕ × ℕ × ℕ`. -/
def packWeight3 (p : ℕ × ℕ × ℕ) : ℚ :=
  packWeight3Sorted p.1 p.2.1 p.2.2

/-- Symmetric packing weight `w(a, b, c)` on unsorted triples. -/
def packWeight3Sym (a b c : ℕ) : ℚ :=
  packWeight3 (sort3 a b c)

/-- Cleared-integer numerator table (`packDenom * packWeight3Sorted`). -/
def packWeight3IntSorted (a b c : ℕ) : ℕ :=
  match a, b, c with
  | 1, 1, 1 => 33247500
  | 1, 1, 2 => 16623750
  | 1, 1, 3 => 11082500
  | 1, 2, 2 => 13299000
  | 1, 2, 3 => 10173735
  | 1, 3, 3 => 8818260
  | 2, 2, 2 => 11304150
  | 2, 2, 3 => 9300434
  | 2, 3, 3 => 8187534
  | 3, 3, 3 => 7411236
  | _, _, _ => 0

/-- Symmetric cleared-integer packing weight `W(a, b, c) = packDenom * packWeight3Sym a b c`. -/
def packWeight3Int (a b c : ℕ) : ℕ :=
  let p := sort3 a b c
  packWeight3IntSorted p.1 p.2.1 p.2.2

/-- Sorted arc-multiplicity triple of directed triangle `T` in selected family `F`. -/
noncomputable def sortedMult {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (F : Finset (DirTri D)) (T : DirTri D) : ℕ × ℕ × ℕ :=
  sort3 (arcMult D F (triArc1 T)) (arcMult D F (triArc2 T)) (arcMult D F (triArc3 T))

private lemma sort3_sym12 (a b c : ℕ) : sort3 a b c = sort3 b a c := by
  dsimp only [sort3]; congr 1
  · omega
  · congr 1 <;> omega

private lemma sort3_sym23 (a b c : ℕ) : sort3 a b c = sort3 a c b := by
  dsimp only [sort3]; congr 1
  · omega
  · congr 1 <;> omega

lemma packWeight3Sym_sym12 (a b c : ℕ) : packWeight3Sym a b c = packWeight3Sym b a c := by
  dsimp only [packWeight3Sym]; rw [sort3_sym12]

lemma packWeight3Sym_sym23 (a b c : ℕ) : packWeight3Sym a b c = packWeight3Sym a c b := by
  dsimp only [packWeight3Sym]; rw [sort3_sym23]

private lemma packWeight3Sorted_eq_div (a b c : ℕ) :
    packWeight3Sorted a b c = (packWeight3IntSorted a b c : ℚ) / (packDenom : ℚ) := by
  rcases a with _ | _ | _ | _ | a <;>
  rcases b with _ | _ | _ | _ | b <;>
  rcases c with _ | _ | _ | _ | c <;>
  norm_num [packWeight3Sorted, packWeight3IntSorted, packDenom]

lemma packWeight3Sym_eq_div (a b c : ℕ) :
    packWeight3Sym a b c = (packWeight3Int a b c : ℚ) / (packDenom : ℚ) :=
  packWeight3Sorted_eq_div _ _ _

/-- Integer single-coordinate gain `W(a - 1, b, c) - W(a, b, c)`. -/
def packGainInt (a b c : ℕ) : ℤ :=
  (packWeight3Int (a - 1) b c : ℤ) - (packWeight3Int a b c : ℤ)

/-- Integer net deletion loss `packDenom * L(a, b, c)`. -/
def packNetLossInt (a b c : ℕ) : ℤ :=
  ((1 + (a - 1) + (b - 1) + (c - 1) : ℕ) : ℤ) * (packWeight3Int a b c : ℤ)
    - (((a - 1) * ((b - 1) + (c - 1)) : ℕ) : ℤ) * packGainInt a b c
    - (((b - 1) * ((a - 1) + (c - 1)) : ℕ) : ℤ) * packGainInt b a c
    - (((c - 1) * ((a - 1) + (b - 1)) : ℕ) : ℤ) * packGainInt c a b

private lemma packWeight3_mono_int :
    ∀ k : Fin 2, ∀ b₁ c₁ b₂ c₂ : Fin 3,
      (packGainInt (k.1 + 2) (b₁.1 + 1) (c₁.1 + 1) -
        packGainInt (k.1 + 2) (b₂.1 + 1) (c₂.1 + 1)) *
      (((b₂.1 + 1 + (c₂.1 + 1) : ℕ) : ℤ) - ((b₁.1 + 1 + (c₁.1 + 1) : ℕ) : ℤ)) ≥ 0 := by
  decide

private lemma packWeight3_super_int :
    ∀ a b c : Fin 3, ∀ da db dc : Fin 2,
      da.1 ≤ a.1 → db.1 ≤ b.1 → dc.1 ≤ c.1 →
      (packWeight3Int (a.1 + 1) (b.1 + 1) (c.1 + 1) : ℤ) +
        (if da.1 = 1 then packGainInt (a.1 + 1) (b.1 + 1) (c.1 + 1) else 0) +
        (if db.1 = 1 then packGainInt (b.1 + 1) (a.1 + 1) (c.1 + 1) else 0) +
        (if dc.1 = 1 then packGainInt (c.1 + 1) (a.1 + 1) (b.1 + 1) else 0) ≤
      (packWeight3Int (a.1 + 1 - da.1) (b.1 + 1 - db.1) (c.1 + 1 - dc.1) : ℤ) := by
  decide

private lemma packWeight3_loss_int :
    ∀ a b c : Fin 3, packNetLossInt (a.1 + 1) (b.1 + 1) (c.1 + 1) ≤ (packDenom : ℤ) := by
  decide

private lemma coordGain_packWeight3Sym (a b c : ℕ) :
    coordGain packWeight3Sym a b c = (packGainInt a b c : ℚ) / (packDenom : ℚ) := by
  dsimp only [coordGain, packGainInt]
  rw [packWeight3Sym_eq_div, packWeight3Sym_eq_div]
  push_cast
  ring

private lemma packWeight3Sym_mono :
    ∀ k b₁ c₁ b₂ c₂,
      2 ≤ k → k ≤ 3 → 1 ≤ b₁ → b₁ ≤ 3 → 1 ≤ c₁ → c₁ ≤ 3 →
      1 ≤ b₂ → b₂ ≤ 3 → 1 ≤ c₂ → c₂ ≤ 3 →
      (coordGain packWeight3Sym k b₁ c₁ - coordGain packWeight3Sym k b₂ c₂) *
        (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ)) ≥ 0 := by
  intro k b₁ c₁ b₂ c₂ hk2 hk3 hb1 hb1' hc1 hc1' hb2 hb2' hc2 hc2'
  have hi := packWeight3_mono_int ⟨k - 2, by omega⟩ ⟨b₁ - 1, by omega⟩ ⟨c₁ - 1, by omega⟩
    ⟨b₂ - 1, by omega⟩ ⟨c₂ - 1, by omega⟩
  have hq : (0 : ℚ) ≤
      ((packGainInt k b₁ c₁ - packGainInt k b₂ c₂ : ℤ) : ℚ) *
        (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ)) := by
    have hi' : (0 : ℤ) ≤ (packGainInt k b₁ c₁ - packGainInt k b₂ c₂) *
        (((b₂ + c₂ : ℕ) : ℤ) - ((b₁ + c₁ : ℕ) : ℤ)) := by
      simpa [show k - 2 + 2 = k by omega, show b₁ - 1 + 1 = b₁ by omega,
        show c₁ - 1 + 1 = c₁ by omega, show b₂ - 1 + 1 = b₂ by omega,
        show c₂ - 1 + 1 = c₂ by omega] using hi
    exact_mod_cast hi'
  rw [coordGain_packWeight3Sym, coordGain_packWeight3Sym]
  have hden : (0 : ℚ) < (packDenom : ℚ) := by norm_num [packDenom]
  have halg :
      ((packGainInt k b₁ c₁ : ℚ) / (packDenom : ℚ) -
        (packGainInt k b₂ c₂ : ℚ) / (packDenom : ℚ)) *
        (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ)) =
      (((packGainInt k b₁ c₁ - packGainInt k b₂ c₂ : ℤ) : ℚ) *
        (((b₂ + c₂ : ℕ) : ℚ) - ((b₁ + c₁ : ℕ) : ℚ))) / (packDenom : ℚ) := by
    push_cast; ring
  rw [ge_iff_le, halg]
  exact div_nonneg hq (le_of_lt hden)

private lemma packWeight3Sym_super :
    ∀ a b c a' b' c',
      1 ≤ a' → a' ≤ a → a ≤ 3 → a - a' ≤ 1 →
      1 ≤ b' → b' ≤ b → b ≤ 3 → b - b' ≤ 1 →
      1 ≤ c' → c' ≤ c → c ≤ 3 → c - c' ≤ 1 →
      packWeight3Sym a b c +
        (if a' < a then coordGain packWeight3Sym a b c else 0) +
        (if b' < b then coordGain packWeight3Sym b a c else 0) +
        (if c' < c then coordGain packWeight3Sym c a b else 0) ≤ packWeight3Sym a' b' c' := by
  intro a b c a' b' c' ha1 haa ha3 had hb1 hbb hb3 hbd hc1 hcc hc3 hcd
  have hi := packWeight3_super_int ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩
    ⟨a - a', by omega⟩ ⟨b - b', by omega⟩ ⟨c - c', by omega⟩
    (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
  have hi' :
      (packWeight3Int a b c : ℤ) +
        (if a' < a then packGainInt a b c else 0) +
        (if b' < b then packGainInt b a c else 0) +
        (if c' < c then packGainInt c a b else 0) ≤ (packWeight3Int a' b' c' : ℤ) := by
    simpa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega, show c - 1 + 1 = c by omega,
      show a - (a - a') = a' by omega, show b - (b - b') = b' by omega,
      show c - (c - c') = c' by omega,
      show (a - a' = 1) ↔ (a' < a) by omega,
      show (b - b' = 1) ↔ (b' < b) by omega,
      show (c - c' = 1) ↔ (c' < c) by omega] using hi
  have hq :
      ((packWeight3Int a b c : ℤ) : ℚ) +
        (if a' < a then (packGainInt a b c : ℚ) else 0) +
        (if b' < b then (packGainInt b a c : ℚ) else 0) +
        (if c' < c then (packGainInt c a b : ℚ) else 0) ≤ ((packWeight3Int a' b' c' : ℤ) : ℚ) := by
    have hq0 : (((packWeight3Int a b c : ℤ) +
        (if a' < a then packGainInt a b c else 0) +
        (if b' < b then packGainInt b a c else 0) +
        (if c' < c then packGainInt c a b else 0) : ℤ) : ℚ) ≤
        ((packWeight3Int a' b' c' : ℤ) : ℚ) := by exact_mod_cast hi'
    simpa [apply_ite (Int.cast (R := ℚ))] using hq0
  rw [packWeight3Sym_eq_div, packWeight3Sym_eq_div,
    coordGain_packWeight3Sym, coordGain_packWeight3Sym, coordGain_packWeight3Sym]
  have hden : (0 : ℚ) < (packDenom : ℚ) := by norm_num [packDenom]
  have hdiv := div_le_div_of_nonneg_right hq (le_of_lt hden)
  have hrew :
      (((packWeight3Int a b c : ℤ) : ℚ) +
        (if a' < a then (packGainInt a b c : ℚ) else 0) +
        (if b' < b then (packGainInt b a c : ℚ) else 0) +
        (if c' < c then (packGainInt c a b : ℚ) else 0)) / (packDenom : ℚ) =
      (packWeight3Int a b c : ℚ) / (packDenom : ℚ) +
        (if a' < a then (packGainInt a b c : ℚ) / (packDenom : ℚ) else 0) +
        (if b' < b then (packGainInt b a c : ℚ) / (packDenom : ℚ) else 0) +
        (if c' < c then (packGainInt c a b : ℚ) / (packDenom : ℚ) else 0) := by
    split_ifs <;> push_cast <;> ring
  rw [hrew] at hdiv
  simpa using hdiv

private lemma packWeight3Sym_loss :
    ∀ a b c, 1 ≤ a → a ≤ 3 → 1 ≤ b → b ≤ 3 → 1 ≤ c → c ≤ 3 →
      netLoss packWeight3Sym a b c ≤ 1 := by
  intro a b c ha1 ha3 hb1 hb3 hc1 hc3
  have hi := packWeight3_loss_int ⟨a - 1, by omega⟩ ⟨b - 1, by omega⟩ ⟨c - 1, by omega⟩
  have hi' : packNetLossInt a b c ≤ (packDenom : ℤ) := by
    simpa [show a - 1 + 1 = a by omega, show b - 1 + 1 = b by omega,
      show c - 1 + 1 = c by omega] using hi
  have hq : (packNetLossInt a b c : ℚ) ≤ (packDenom : ℚ) := by exact_mod_cast hi'
  have hden : (0 : ℚ) < (packDenom : ℚ) := by norm_num [packDenom]
  have hnet : netLoss packWeight3Sym a b c = (packNetLossInt a b c : ℚ) / (packDenom : ℚ) := by
    dsimp only [netLoss, packNetLossInt]
    rw [packWeight3Sym_eq_div, coordGain_packWeight3Sym, coordGain_packWeight3Sym,
      coordGain_packWeight3Sym]
    push_cast
    ring
  rw [hnet, div_le_one hden]
  exact hq

/-- **Theorem (§6.1, Eq. (7) — Cap-3 Packing Weight Lower Bound):**
For every finite loopless digraph `D` and every selected family `F` with `MultCap D F 3`
(digons allowed!), `∑ T ∈ F, packWeight3 (sortedMult D F T) ≤ (nuSel D F : ℚ)`. -/
theorem capThree_packing_weight_lower_bound {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} {F : Finset (DirTri D)} (hcap : MultCap D F 3) :
    ∑ T ∈ F, packWeight3 (sortedMult D F T) ≤ (nuSel D F : ℚ) := by
  have hlin : ∀ T₁ ∈ F, ∀ T₂ ∈ F, T₁ ≠ T₂ → (triArcs D T₁ ∩ triArcs D T₂).card ≤ 1 := by
    intro T₁ _ T₂ _ hne
    refine Finset.card_le_one.mpr fun e₁ h1 e₂ h2 => ?_
    by_contra hee
    exact hne (dirTri_unique_of_two_arcs_general hee
      (mem_triArcs.mp (Finset.mem_inter.mp h1).1) (mem_triArcs.mp (Finset.mem_inter.mp h2).1)
      (mem_triArcs.mp (Finset.mem_inter.mp h1).2) (mem_triArcs.mp (Finset.mem_inter.mp h2).2))
  have hmult_eq : colMult (triArcs D) F = arcMult D F := by
    funext e; dsimp only [colMult, arcMult]; congr 1; ext T; simp [mem_triArcs]
  have hno6 : ∀ T₁ ∈ F, ∀ T₂ ∈ F, ∀ T₃ ∈ F,
      T₁ ≠ T₂ → T₁ ≠ T₃ → T₂ ≠ T₃ →
      ∀ e₁₂ e₁₃ e₂₃ : Arc D, e₁₂ ≠ e₁₃ → e₁₂ ≠ e₂₃ → e₁₃ ≠ e₂₃ →
      e₁₂ ∈ triArcs D T₁ → e₁₂ ∈ triArcs D T₂ →
      e₁₃ ∈ triArcs D T₁ → e₁₃ ∈ triArcs D T₃ →
      e₂₃ ∈ triArcs D T₂ → e₂₃ ∈ triArcs D T₃ → False := by
    intro T₁ _ T₂ _ T₃ _ h12 h13 h23 e₁₂ e₁₃ e₂₃ he1 he2 he3 h1 h2 h3 h4 h5 h6
    exact dirC3_incidence_no_six_cycle D h12 h13 h23 he1 he2 he3
      (mem_triArcs.mp h1) (mem_triArcs.mp h3) (mem_triArcs.mp h2)
      (mem_triArcs.mp h5) (mem_triArcs.mp h4) (mem_triArcs.mp h6)
  obtain ⟨P, hPpack, hPbound⟩ := linearTriple_neighborhood_weight_bound
    (triArcs D) F (fun T _ => triArcs_card T) hlin (fun e => by rw [hmult_eq]; exact hcap e)
    hno6 packWeight3Sym packWeight3Sym_sym12 packWeight3Sym_sym23
    packWeight3Sym_mono packWeight3Sym_super packWeight3Sym_loss
  have hsum_eq : ∑ T ∈ F, packWeight3 (sortedMult D F T) =
      ∑ T ∈ F, tripleWeight packWeight3Sym (colMult (triArcs D) F) (triArcs D T) := by
    refine Finset.sum_congr rfl fun T _ => ?_
    have ⟨h12, h13, h23⟩ := triArcs_pairwise_ne T
    rw [hmult_eq, tripleWeight_eq packWeight3Sym_sym12 packWeight3Sym_sym23 _ h12 h13 h23
      (triArcs_eq_triple T)]
    rfl
  have hP_le : (P.card : ℚ) ≤ (nuSel D F : ℚ) := by
    exact_mod_cast card_le_nuSel (D := D) (F := F) (P := P) hPpack
  rw [hsum_eq]
  exact hPbound.trans hP_le

end CapThreePackingTable

/-! ## Section 2: Book-Peel Induction & Cover Charge Table (§6.2) -/

section BookPeelAndCoverCharge

/-- Unrestricted two-arc joint mark probabilities `p_{22} = 11/120`, `p_{23} = p_{32} = 13/180`,
`p_{33} = 71/1260`. -/
def jointProb (k l : ℕ) : ℚ :=
  match k, l with
  | 2, 2 => 11 / 120
  | 2, 3 => 13 / 180
  | 3, 2 => 13 / 180
  | 3, 3 => 71 / 1260
  | _, _ => 0

/-- Mixed-incidence rebate `b_k = (7/50) * (k - 1) * p_{k3}`. -/
def mixedRebate (k : ℕ) : ℚ :=
  (7 / 50 : ℚ) * ((k - 1 : ℕ) : ℚ) * jointProb k 3

/-- Basic vertex share `(1/2 - 3 / (5 * (j + 2))) / j` for a shared arc of multiplicity `j`. -/
def arcBaseShare (j : ℕ) : ℚ :=
  ((1 / 2 : ℚ) - (3 : ℚ) / (5 * ((j + 2 : ℕ) : ℚ))) / (j : ℚ)

/-- Mixed-incidence linear adjustment + rebate `3 / (10 * (j + 2)) - b_j`. -/
def arcMixedAdj (j : ℕ) : ℚ :=
  (3 : ℚ) / (10 * ((j + 2 : ℕ) : ℚ)) - mixedRebate j

/-- Cover charge `c(a, b, c)` on sorted non-peel multiplicity triples (`2 ≤ b ≤ c ≤ 3`). -/
def coverCharge3Sorted (a b c : ℕ) : ℚ :=
  if a = 1 then
    arcBaseShare b + arcBaseShare c + (1 / 5 : ℚ) * jointProb b c + (1 / 6 : ℚ) +
      arcMixedAdj b + arcMixedAdj c
  else
    arcBaseShare a + arcBaseShare b + arcBaseShare c +
      (1 / 5 : ℚ) * (jointProb a b + jointProb a c + jointProb b c)

/-- Cover charge evaluated on a sorted multiplicity triple `p : ℕ × ℕ × ℕ`. -/
def coverCharge3 (p : ℕ × ℕ × ℕ) : ℚ :=
  coverCharge3Sorted p.1 p.2.1 p.2.2

/-- Exact values of `coverCharge3` matching all 7 non-peel entries of Astra #128 §6. -/
lemma coverCharge3_table_values :
    coverCharge3 (1, 2, 2) = 5983 / 9000 ∧
    coverCharge3 (1, 2, 3) = 5327 / 9000 ∧
    coverCharge3 (1, 3, 3) = 1819 / 3500 ∧
    coverCharge3 (2, 2, 2) = 29 / 50 ∧
    coverCharge3 (2, 2, 3) = 943 / 1800 ∧
    coverCharge3 (2, 3, 3) = 5903 / 12600 ∧
    coverCharge3 (3, 3, 3) = 869 / 2100 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  norm_num [coverCharge3, coverCharge3Sorted, arcBaseShare, arcMixedAdj, mixedRebate, jointProb]

/-- Pointwise cap-3 ratio bound `25 * c(k) ≤ 49 * w(k)` on every non-peel profile. -/
lemma coverCharge3_le_fortyNine_twentyFifths_packWeight3 {a b c : ℕ}
    (ha : 1 ≤ a) (hab : a ≤ b) (hb : 2 ≤ b) (hbc : b ≤ c) (hc : c ≤ 3) :
    25 * coverCharge3 (a, b, c) ≤ 49 * packWeight3 (a, b, c) := by
  have ha3 : a ≤ 3 := by omega
  have hb3 : b ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> interval_cases c <;> try omega
  all_goals
    norm_num [coverCharge3, coverCharge3Sorted, arcBaseShare, arcMixedAdj, mixedRebate, jointProb,
      packWeight3, packWeight3Sorted]

/-- Exact-3 ratio bound `50 * c(3, 3, 3) ≤ 93 * w(3, 3, 3)`. -/
lemma coverCharge3_333_le_ninetyThree_fiftieths :
    50 * coverCharge3 (3, 3, 3) ≤ 93 * packWeight3 (3, 3, 3) := by
  norm_num [coverCharge3, coverCharge3Sorted, arcBaseShare, arcMixedAdj, mixedRebate, jointProb,
    packWeight3, packWeight3Sorted]

/-- **Book-Peel Induction Step (`book_peel_preserves_ratio`):**
For any `a ≤ b`, if a row `T₀ ∈ F` has two multiplicity-1 arcs `e₁, e₂` and third arc `e₃`, then
`a * tauSel ≤ b * nuSel` on `F \ Book(e₃)` implies `a * tauSel ≤ b * nuSel` on `F`. -/
theorem book_peel_preserves_ratio {V : Type*} [Fintype V] [DecidableEq V]
    {a b : ℕ} (hab : a ≤ b)
    {D : Digraph V} {F : Finset (DirTri D)} {T₀ : DirTri D} {e₁ e₂ e₃ : Arc D}
    (hT₀ : T₀ ∈ F) (harcs : triArcs D T₀ = {e₁, e₂, e₃})
    (hm1 : arcMult D F e₁ = 1) (hm2 : arcMult D F e₂ = 1)
    (hchild : a * tauSel D (F \ (F.filter fun T => triHasArc D T e₃)) ≤
      b * nuSel D (F \ (F.filter fun T => triHasArc D T e₃))) :
    a * tauSel D F ≤ b * nuSel D F := by
  have ⟨_, hnu, htau, _⟩ := book_reduction_defect_drop hT₀ harcs hm1 hm2
  have h1 : a * tauSel D F ≤ a + a * tauSel D (F \ (F.filter fun T => triHasArc D T e₃)) := by
    calc a * tauSel D F ≤ a * (1 + tauSel D (F \ (F.filter fun T => triHasArc D T e₃))) :=
          Nat.mul_le_mul_left a htau
      _ = a + a * tauSel D (F \ (F.filter fun T => triHasArc D T e₃)) := by ring
  have h2 : b + b * nuSel D (F \ (F.filter fun T => triHasArc D T e₃)) ≤ b * nuSel D F := by
    calc b + b * nuSel D (F \ (F.filter fun T => triHasArc D T e₃))
        = b * (1 + nuSel D (F \ (F.filter fun T => triHasArc D T e₃))) := by ring
      _ ≤ b * nuSel D F := Nat.mul_le_mul_left b hnu
  omega

end BookPeelAndCoverCharge

/-! ## Section 3: Exact Relative-Order & Gap-Assignment Counting Engine (§6.2) -/

section RelativeOrderAndGapCounts

/-- **General Relative-Order Fiber Counting Lemma:**
For any injective `v : Fin m → V`, if an event `E` of linear orders `σ : V ≃ Fin |V|` depends only
on the relative ranking `r : Equiv.Perm (Fin m)` satisfying `σ (v i) < σ (v j) ↔ r i < r j`, then
`m! * |E| = |{r : Perm (Fin m) | Q r}| * |V|!`. -/
lemma card_equiv_of_relOrder {V : Type*} [Fintype V] [DecidableEq V]
    {m : ℕ} (v : Fin m → V) (hv : Function.Injective v)
    (Q : Equiv.Perm (Fin m) → Prop)
    (E : Finset (V ≃ Fin (Fintype.card V)))
    (hE : ∀ (σ : V ≃ Fin (Fintype.card V)) (r : Equiv.Perm (Fin m)),
      (∀ i j : Fin m, σ (v i) < σ (v j) ↔ r i < r j) →
      (σ ∈ E ↔ Q r)) :
    m.factorial * E.card =
      ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter Q).card *
        Fintype.card (V ≃ Fin (Fintype.card V)) := by
  let n := Fintype.card V
  let fiber (r : Equiv.Perm (Fin m)) : Finset (V ≃ Fin n) :=
    Finset.univ.filter fun σ => ∀ i j : Fin m, σ (v i) < σ (v j) ↔ r i < r j
  -- 1. Every `fiber r` equals the chain-order fiber of `v ∘ r.symm`, hence has size `n! / m!`.
  have hfiber_card : ∀ r : Equiv.Perm (Fin m),
      m.factorial * (fiber r).card = Fintype.card (V ≃ Fin n) := by
    intro r
    have hEq : fiber r = Finset.univ.filter fun σ : V ≃ Fin n =>
        ∀ i j : Fin m, i < j → σ (v (r.symm i)) < σ (v (r.symm j)) := by
      ext σ
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i j hij
        exact (h (r.symm i) (r.symm j)).mpr (by simpa using hij)
      · intro h i j
        constructor
        · intro hlt
          by_contra hge
          rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
          · exact lt_irrefl _ (r.injective heq ▸ hlt)
          · have := h (r j) (r i) hgt
            simp only [Equiv.symm_apply_apply] at this
            exact lt_asymm hlt this
        · intro hij
          have := h (r i) (r j) hij
          simpa using this
    rw [hEq]
    exact card_equiv_chain_lt (fun i => v (r.symm i)) (hv.comp r.symm.injective)
  -- 2. Fibers are pairwise disjoint.
  have hdisj : ∀ r₁ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
      ∀ r₂ ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))), r₁ ≠ r₂ →
      Disjoint (fiber r₁) (fiber r₂) := by
    intro r₁ _ r₂ _ hne
    rw [Finset.disjoint_left]
    intro σ h1 h2
    have hm1 := (Finset.mem_filter.mp h1).2
    have hm2 := (Finset.mem_filter.mp h2).2
    have hsm : StrictMono (fun i : Fin m => r₂ (r₁.symm i)) := by
      intro i j hij
      exact (hm2 (r₁.symm i) (r₁.symm j)).mp ((hm1 (r₁.symm i) (r₁.symm j)).mpr (by simpa using hij))
    have hge_id : ∀ k : ℕ, ∀ i : Fin m, i.1 = k → i.1 ≤ (r₂ (r₁.symm i)).1 := by
      intro k
      induction k with
      | zero => intro i hi; rw [hi]; exact Nat.zero_le _
      | succ k ih =>
        intro i hi
        have hlt : (⟨k, by omega⟩ : Fin m) < i := by simp [Fin.lt_def, hi]
        have hprev : k ≤ (r₂ (r₁.symm ⟨k, by omega⟩)).1 := ih ⟨k, by omega⟩ rfl
        have hstep : (r₂ (r₁.symm ⟨k, by omega⟩)).1 < (r₂ (r₁.symm i)).1 := hsm hlt
        omega
    have hid : ∀ i : Fin m, r₂ (r₁.symm i) = i := by
      intro i
      by_contra hne_i
      have hgt : i.1 < (r₂ (r₁.symm i)).1 :=
        lt_of_le_of_ne (hge_id i.1 i rfl) (fun h => hne_i (Fin.ext h.symm))
      have hsum_eq : ∑ j : Fin m, (r₂ (r₁.symm j)).1 = ∑ j : Fin m, j.1 :=
        Equiv.sum_comp (r₁.symm.trans r₂) (fun j : Fin m => j.1)
      have hsum_lt : ∑ j : Fin m, j.1 < ∑ j : Fin m, (r₂ (r₁.symm j)).1 :=
        Finset.sum_lt_sum (fun j _ => hge_id j.1 j rfl) ⟨i, Finset.mem_univ i, hgt⟩
      omega
    exact hne (Equiv.ext fun i => by simpa using (hid (r₁ i)).symm)
  -- 3. Every `σ : V ≃ Fin n` lies in some `fiber r`.
  have hcover : ∀ σ : V ≃ Fin n, ∃ r : Equiv.Perm (Fin m), σ ∈ fiber r := by
    intro σ
    let img : Finset (Fin n) := Finset.univ.image (fun i : Fin m => σ (v i))
    have himg_card : img.card = m := by
      dsimp only [img]
      rw [Finset.card_image_of_injective _ (fun i j h => hv (σ.injective h)),
        Finset.card_univ, Fintype.card_fin]
    let emb : Fin m ↪o Fin n := img.orderEmbOfFin himg_card
    have hpre : ∀ i : Fin m, ∃ j : Fin m, σ (v j) = emb i := by
      intro i
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.orderEmbOfFin_mem img himg_card i)
      exact ⟨j, hj⟩
    choose f hf using hpre
    have hf_inj : Function.Injective f := fun i₁ i₂ heq =>
      emb.injective ((hf i₁).symm.trans (by rw [heq]; exact hf i₂))
    let π : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    refine ⟨π.symm, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j => ?_⟩⟩
    have hfi : σ (v i) = emb (π.symm i) := by
      have := hf (π.symm i)
      change σ (v (π (π.symm i))) = emb (π.symm i) at this
      simpa using this
    have hfj : σ (v j) = emb (π.symm j) := by
      have := hf (π.symm j)
      change σ (v (π (π.symm j))) = emb (π.symm j) at this
      simpa using this
    rw [hfi, hfj]
    exact emb.lt_iff_lt
  -- 4. Exact biUnion decomposition `E = (univ.filter Q).biUnion fiber`.
  have hE_eq : E = ((Finset.univ : Finset (Equiv.Perm (Fin m))).filter Q).biUnion fiber := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hσE
      obtain ⟨r, hr⟩ := hcover σ
      exact ⟨r, (hE σ r (Finset.mem_filter.mp hr).2).mp hσE, hr⟩
    · rintro ⟨r, hrQ, hr⟩
      exact (hE σ r (Finset.mem_filter.mp hr).2).mpr hrQ
  rw [hE_eq, Finset.card_biUnion (fun r₁ _ r₂ _ hne => hdisj r₁ (Finset.mem_univ _) r₂ (Finset.mem_univ _) hne),
    Finset.mul_sum]
  calc ∑ r ∈ Finset.univ.filter Q, m.factorial * (fiber r).card
      = ∑ _r ∈ Finset.univ.filter Q, Fintype.card (V ≃ Fin n) :=
          Finset.sum_congr rfl fun r _ => hfiber_card r
    _ = (Finset.univ.filter Q).card * Fintype.card (V ≃ Fin n) := by simp

/-- Gap index `0, 1, ..., p` of extra element `j : Fin q` relative to the `p` spine elements
under permutation `r : Equiv.Perm (Fin (p + q))`. -/
def gapOf (p q : ℕ) (r : Equiv.Perm (Fin (p + q))) (j : Fin q) : Fin (p + 1) :=
  ⟨(Finset.univ.filter fun i : Fin p => r (Fin.castAdd q i) < r (Fin.natAdd p j)).card,
    Nat.lt_succ_of_le ((Finset.card_le_univ _).trans (by simp))⟩

/-- Exact characterization of `gapOf` when `r` preserves the order of the `p` spine elements. -/
lemma gapOf_lt_iff (p q : ℕ) (r : Equiv.Perm (Fin (p + q)))
    (hmono : ∀ i₁ i₂ : Fin p, i₁ < i₂ → r (Fin.castAdd q i₁) < r (Fin.castAdd q i₂))
    (j : Fin q) (i : Fin p) :
    (r (Fin.castAdd q i) < r (Fin.natAdd p j) ↔ i.1 < (gapOf p q r j).1) ∧
    (r (Fin.natAdd p j) < r (Fin.castAdd q i) ↔ (gapOf p q r j).1 ≤ i.1) := by
  let S : Finset (Fin p) := Finset.univ.filter fun i' : Fin p => r (Fin.castAdd q i') < r (Fin.natAdd p j)
  have hdown : ∀ a b : Fin p, a ≤ b → b ∈ S → a ∈ S := fun a b hab hb => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact hb
    · exact (hmono a b hlt).trans hb
  have hS_eq : S = Finset.univ.filter fun i' : Fin p => i'.1 < S.card := by
    by_cases hemp : S = ∅
    · rw [hemp, Finset.card_empty]; ext x; simp
    · have hne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hemp
      obtain ⟨m, hmS, hmmax⟩ := Finset.exists_max_image S (fun x : Fin p => x.1) hne
      have hS_le : S = Finset.univ.filter fun i' : Fin p => i'.1 ≤ m.1 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun hx => hmmax x hx, fun hx => hdown x m (Fin.le_def.mpr hx) hmS⟩
      have hcard_S : S.card = m.1 + 1 := by
        rw [hS_le]
        have hbij : (Finset.univ.filter fun i' : Fin p => i'.1 ≤ m.1).card =
            (Finset.range (m.1 + 1)).card :=
          Finset.card_bij (fun x _ => x.1)
            (fun x hx => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hx).2; omega))
            (fun _ _ _ _ h => Fin.ext h)
            (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp ht; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by have := Finset.mem_range.mp ht; dsimp only; omega⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      rw [hcard_S, hS_le]
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have h1 : r (Fin.castAdd q i) < r (Fin.natAdd p j) ↔ i.1 < (gapOf p q r j).1 := by
    have hm : i ∈ S ↔ i ∈ Finset.univ.filter fun i' : Fin p => i'.1 < S.card := by
      conv_lhs => rw [hS_eq]
    simpa [S, gapOf] using hm
  have hne : r (Fin.castAdd q i) ≠ r (Fin.natAdd p j) := fun h => by
    have := r.injective h
    have hv := congrArg Fin.val this
    simp [Fin.castAdd, Fin.natAdd] at hv
    omega
  refine ⟨h1, ?_⟩
  constructor
  · intro hlt
    have hnot : ¬ (r (Fin.castAdd q i) < r (Fin.natAdd p j)) := lt_asymm hlt
    have := h1.not.mp hnot; omega
  · intro hle
    have hnot : ¬ (r (Fin.castAdd q i) < r (Fin.natAdd p j)) := fun h => by
      have := h1.mp h; omega
    exact lt_of_le_of_ne (not_lt.mp hnot) hne.symm

/-- Number of permutations `r : Perm (Fin (p + q))` keeping spine elements in order and placing
each extra element `j : Fin q` into prescribed gap `g j : Fin (p + 1)` equals `∏ s, (gapSize s)!`. -/
lemma card_perm_in_gap (p q : ℕ) (g : Fin q → Fin (p + 1)) :
    (Finset.univ.filter fun r : Equiv.Perm (Fin (p + q)) =>
      (∀ i₁ i₂ : Fin p, i₁ < i₂ → r (Fin.castAdd q i₁) < r (Fin.castAdd q i₂)) ∧
      ∀ j : Fin q, gapOf p q r j = g j).card =
    ∏ s : Fin (p + 1), (Finset.univ.filter fun j : Fin q => g j = s).card.factorial := by
  let n (s : Fin (p + 1)) : ℕ := (Finset.univ.filter fun j : Fin q => g j = s).card
  let gapStart (s : Fin (p + 1)) : ℕ :=
    s.1 + ∑ t ∈ Finset.univ.filter (fun t : Fin (p + 1) => t.1 < s.1), n t
  let spinePos (i : Fin p) : ℕ :=
    i.1 + ∑ t ∈ Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ i.1), n t
  have hsum_n : ∑ s : Fin (p + 1), n s = q := by
    calc ∑ s : Fin (p + 1), n s
        = ∑ s : Fin (p + 1), ∑ j : Fin q, if g j = s then 1 else 0 :=
            Finset.sum_congr rfl fun s _ => Finset.card_filter _ _
      _ = ∑ j : Fin q, ∑ s : Fin (p + 1), if g j = s then 1 else 0 := Finset.sum_comm
      _ = ∑ _j : Fin q, 1 := Finset.sum_congr rfl fun j _ => by simp
      _ = q := by simp
  have hsum_le_q : ∀ A : Finset (Fin (p + 1)), ∑ t ∈ A, n t ≤ q := fun A =>
    (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans (le_of_eq hsum_n)
  have hgap_add : ∀ s : Fin (p + 1),
      gapStart s + n s = s.1 + ∑ t ∈ Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ s.1), n t := by
    intro s
    have hsplit : Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ s.1) =
        insert s (Finset.univ.filter fun t : Fin (p + 1) => t.1 < s.1) := by
      ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    have hnot : s ∉ Finset.univ.filter (fun t : Fin (p + 1) => t.1 < s.1) := by simp
    dsimp only [gapStart]
    rw [hsplit, Finset.sum_insert hnot]
    omega
  have hgap_bound : ∀ s : Fin (p + 1), gapStart s + n s ≤ p + q := fun s => by
    rw [hgap_add s]
    have := hsum_le_q (Finset.univ.filter fun t : Fin (p + 1) => t.1 ≤ s.1)
    omega
  have hspine_lt : ∀ i : Fin p, spinePos i < p + q := fun i => by
    dsimp only [spinePos]
    have := hsum_le_q (Finset.univ.filter fun t : Fin (p + 1) => t.1 ≤ i.1)
    omega
  have hgap_lt_spine : ∀ (s : Fin (p + 1)) (i : Fin p), s.1 ≤ i.1 → gapStart s + n s ≤ spinePos i := by
    intro s i hsi
    rw [hgap_add s]
    have hsub : Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ s.1) ⊆
        Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ i.1) := fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega
    have := Finset.sum_le_sum_of_subset hsub (f := n)
    dsimp only [spinePos]; omega
  have hspine_lt_gap : ∀ (i : Fin p) (s : Fin (p + 1)), i.1 < s.1 → spinePos i < gapStart s := by
    intro i s his
    have hsub : Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ i.1) ⊆
        Finset.univ.filter (fun t : Fin (p + 1) => t.1 < s.1) := fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega
    have := Finset.sum_le_sum_of_subset hsub (f := n)
    dsimp only [spinePos, gapStart]; omega
  have hgap_sep : ∀ s₁ s₂ : Fin (p + 1), s₁.1 < s₂.1 → gapStart s₁ + n s₁ < gapStart s₂ := by
    intro s₁ s₂ hlt
    rw [hgap_add s₁]
    have hsub : Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ s₁.1) ⊆
        Finset.univ.filter (fun t : Fin (p + 1) => t.1 < s₂.1) := fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; omega
    have := Finset.sum_le_sum_of_subset hsub (f := n)
    dsimp only [gapStart]; omega
  have hspine_mono : ∀ i₁ i₂ : Fin p, i₁ < i₂ → spinePos i₁ < spinePos i₂ := by
    intro i₁ i₂ hlt
    have hsub : Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ i₁.1) ⊆
        Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ i₂.1) := fun t ht => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact le_trans ht (le_of_lt hlt)
    have := Finset.sum_le_sum_of_subset hsub (f := n)
    dsimp only [spinePos]; omega
  -- Domain of gap bijections: `Tuple := ∀ s : Fin (p + 1), {j : Fin q // g j = s} ≃ Fin (n s)`.
  let Tuple := ∀ s : Fin (p + 1), {j : Fin q // g j = s} ≃ Fin (n s)
  have hTuple_card : Fintype.card Tuple = ∏ s : Fin (p + 1), (n s).factorial := by
    dsimp only [Tuple]
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun s _ => ?_
    have hc : Fintype.card {j : Fin q // g j = s} = n s := Fintype.card_subtype _
    rw [Fintype.card_equiv (Fintype.equivFinOfCardEq hc), hc]
  -- Forward map `mkPerm : Tuple → Perm (Fin (p + q))`.
  let mkFun (π : Tuple) (x : Fin (p + q)) : Fin (p + q) :=
    if hx : x.1 < p then ⟨spinePos ⟨x.1, hx⟩, hspine_lt ⟨x.1, hx⟩⟩
    else
      let j : Fin q := ⟨x.1 - p, by omega⟩
      ⟨gapStart (g j) + (π (g j) ⟨j, rfl⟩).1, by
        have h1 := (π (g j) ⟨j, rfl⟩).2; have h2 := hgap_bound (g j); omega⟩
  have hmkFun_inj : ∀ π : Tuple, Function.Injective (mkFun π) := by
    intro π x y heq
    have hv := congrArg Fin.val heq
    dsimp only [mkFun] at hv
    by_cases hx : x.1 < p <;> by_cases hy : y.1 < p
    · rw [dite_eq_left hx, dite_eq_left hy] at hv; dsimp only at hv
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ne_of_lt (hspine_mono ⟨x.1, hx⟩ ⟨y.1, hy⟩ hlt) hv
      · exact ne_of_gt (hspine_mono ⟨y.1, hy⟩ ⟨x.1, hx⟩ hgt) hv
    · rw [dite_eq_left hx, dite_eq_right hy] at hv; dsimp only at hv
      let jy : Fin q := ⟨y.1 - p, by omega⟩
      change spinePos ⟨x.1, hx⟩ = gapStart (g jy) + (π (g jy) ⟨jy, rfl⟩).1 at hv
      have hpy := (π (g jy) ⟨jy, rfl⟩).2
      rcases lt_or_ge x.1 (g jy).1 with hlt | hge
      · have := hspine_lt_gap ⟨x.1, hx⟩ (g jy) hlt; omega
      · have := hgap_lt_spine (g jy) ⟨x.1, hx⟩ hge; omega
    · rw [dite_eq_right hx, dite_eq_left hy] at hv; dsimp only at hv
      let jx : Fin q := ⟨x.1 - p, by omega⟩
      change gapStart (g jx) + (π (g jx) ⟨jx, rfl⟩).1 = spinePos ⟨y.1, hy⟩ at hv
      have hpx := (π (g jx) ⟨jx, rfl⟩).2
      rcases lt_or_ge y.1 (g jx).1 with hlt | hge
      · have := hspine_lt_gap ⟨y.1, hy⟩ (g jx) hlt; omega
      · have := hgap_lt_spine (g jx) ⟨y.1, hy⟩ hge; omega
    · rw [dite_eq_right hx, dite_eq_right hy] at hv; dsimp only at hv
      let jx : Fin q := ⟨x.1 - p, by omega⟩
      let jy : Fin q := ⟨y.1 - p, by omega⟩
      change gapStart (g jx) + (π (g jx) ⟨jx, rfl⟩).1 =
        gapStart (g jy) + (π (g jy) ⟨jy, rfl⟩).1 at hv
      have hpx := (π (g jx) ⟨jx, rfl⟩).2
      have hpy := (π (g jy) ⟨jy, rfl⟩).2
      have hgs : g jx = g jy := by
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have := hgap_sep (g jx) (g jy) hlt; omega
        · have := hgap_sep (g jy) (g jx) hgt; omega
      have hgap_eq : gapStart (g jx) = gapStart (g jy) := congrArg gapStart hgs
      have hpeq : (π (g jx) ⟨jx, rfl⟩).1 = (π (g jy) ⟨jy, rfl⟩).1 := by omega
      have hval_cast : ∀ (s : Fin (p + 1)) (hs : g jx = s),
          (π s ⟨jx, hs⟩).1 = (π (g jx) ⟨jx, rfl⟩).1 := by
        rintro s rfl; rfl
      have hsub_eq : (⟨jx, hgs⟩ : {j : Fin q // g j = g jy}) = ⟨jy, rfl⟩ := by
        apply (π (g jy)).injective
        apply Fin.ext
        rw [hval_cast (g jy) hgs]
        exact hpeq
      have hj : jx.1 = jy.1 := congrArg (fun a => a.1.1) hsub_eq
      exact Fin.ext (by dsimp only [jx, jy] at hj; omega)
  let mkPerm (π : Tuple) : Equiv.Perm (Fin (p + q)) :=
    Equiv.ofBijective (mkFun π) (Finite.injective_iff_bijective.mp (hmkFun_inj π))
  have hmkPerm_cast : ∀ (π : Tuple) (i : Fin p), (mkPerm π (Fin.castAdd q i)).1 = spinePos i := by
    intro π i; change (mkFun π (Fin.castAdd q i)).1 = spinePos i
    simp [mkFun, Fin.castAdd, i.2]
  have hmkPerm_nat : ∀ (π : Tuple) (j : Fin q),
      (mkPerm π (Fin.natAdd p j)).1 = gapStart (g j) + (π (g j) ⟨j, rfl⟩).1 := by
    intro π j; change (mkFun π (Fin.natAdd p j)).1 = _
    have hnot : ¬ ((Fin.natAdd p j).1 < p) := by simp [Fin.natAdd]
    dsimp only [mkFun]
    rw [dite_eq_right hnot]
    let jx : Fin q := ⟨(Fin.natAdd p j).1 - p, by simp [Fin.natAdd]⟩
    have hjx : jx = j := Fin.ext (by simp [jx, Fin.natAdd])
    change gapStart (g jx) + (π (g jx) ⟨jx, rfl⟩).1 = _
    rw [hjx]
  rw [← hTuple_card, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun π _ => mkPerm π) ?_ ?_ ?_
  · intro π _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i₁ i₂ hlt => ?_, fun j => ?_⟩
    · change (mkPerm π (Fin.castAdd q i₁)).1 < (mkPerm π (Fin.castAdd q i₂)).1
      rw [hmkPerm_cast, hmkPerm_cast]; exact hspine_mono i₁ i₂ hlt
    · apply Fin.ext
      dsimp only [gapOf]
      have hfilt : (Finset.univ.filter fun i : Fin p =>
          mkPerm π (Fin.castAdd q i) < mkPerm π (Fin.natAdd p j)) =
          Finset.univ.filter fun i : Fin p => i.1 < (g j).1 := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
          hmkPerm_cast, hmkPerm_nat]
        have hpj := (π (g j) ⟨j, rfl⟩).2
        constructor
        · intro hlt; by_contra hge
          have := hgap_lt_spine (g j) i (not_lt.mp hge); omega
        · intro hlt
          have := hspine_lt_gap i (g j) hlt; omega
      rw [hfilt]
      have hbij : (Finset.univ.filter fun i : Fin p => i.1 < (g j).1).card =
          (Finset.range (g j).1).card :=
        Finset.card_bij (fun i _ => i.1)
          (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h => Fin.ext h)
          (fun t ht => ⟨⟨t, by have := Finset.mem_range.mp ht; have := (g j).2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ht⟩, rfl⟩)
      rw [hbij, Finset.card_range]
  · intro π₁ _ π₂ _ heq
    funext s
    ext ⟨j, hj⟩
    have h1 := congrArg (fun r : Equiv.Perm (Fin (p + q)) => (r (Fin.natAdd p j)).1) heq
    rw [hmkPerm_nat, hmkPerm_nat] at h1
    subst hj
    omega
  · intro r hr
    obtain ⟨hrmono, hrgap⟩ := (Finset.mem_filter.mp hr).2
    -- Prove `r (castAdd q i) = spinePos i` by counting elements `< r (castAdd q i)`.
    have hr_spine : ∀ i : Fin p, (r (Fin.castAdd q i)).1 = spinePos i := by
      intro i
      have htot : (Finset.univ.filter fun x : Fin (p + q) => r x < r (Fin.castAdd q i)).card =
          (r (Fin.castAdd q i)).1 := by
        have hbij : (Finset.univ.filter fun x : Fin (p + q) => r x < r (Fin.castAdd q i)).card =
            (Finset.range (r (Fin.castAdd q i)).1).card :=
          Finset.card_bij (fun x _ => (r x).1)
            (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
            (fun _ _ _ _ h => r.injective (Fin.ext h))
            (fun t ht => ⟨r.symm ⟨t, by have := Finset.mem_range.mp ht; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change (r (r.symm _)).1 < _; simp [Finset.mem_range.mp ht]⟩, by simp⟩)
        rw [hbij, Finset.card_range]
      let A := (Finset.univ.filter fun x : Fin (p + q) => r x < r (Fin.castAdd q i)).filter
        fun x => x.1 < p
      let B := (Finset.univ.filter fun x : Fin (p + q) => r x < r (Fin.castAdd q i)).filter
        fun x => ¬ (x.1 < p)
      have hAB : A.card + B.card = (r (Fin.castAdd q i)).1 := by
        rw [← htot]; exact Finset.card_filter_add_card_filter_not _
      have hA : A.card = i.1 := by
        have hbij : A.card = (Finset.range i.1).card :=
          Finset.card_bij (fun x _ => x.1)
            (fun x hx => by
              obtain ⟨hxl, hxp⟩ := Finset.mem_filter.mp hx
              have hrlt : r (Fin.castAdd q ⟨x.1, hxp⟩) < r (Fin.castAdd q i) := by
                have heq : Fin.castAdd q ⟨x.1, hxp⟩ = x := Fin.ext rfl
                rw [heq]; exact (Finset.mem_filter.mp hxl).2
              refine Finset.mem_range.mpr ?_
              by_contra hge
              rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hgt
              · exact lt_irrefl _ (by
                  have : (⟨x.1, hxp⟩ : Fin p) = i := Fin.ext heq.symm; rw [this] at hrlt; exact hrlt)
              · exact lt_asymm hrlt (hrmono i ⟨x.1, hxp⟩ hgt))
            (fun _ _ _ _ h => Fin.ext h)
            (fun t ht => ⟨Fin.castAdd q ⟨t, by have := Finset.mem_range.mp ht; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                hrmono ⟨t, by have := Finset.mem_range.mp ht; omega⟩ i (Finset.mem_range.mp ht)⟩,
                by simp [Fin.castAdd]; have := Finset.mem_range.mp ht; omega⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      have hB : B.card = ∑ t ∈ Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ i.1), n t := by
        have hB_eq : B.card = (Finset.univ.filter fun j : Fin q => (g j).1 ≤ i.1).card := by
          refine Finset.card_bij (fun x hx => ⟨x.1 - p, by have := (Finset.mem_filter.mp hx).2; omega⟩)
            (fun x hx => by
              obtain ⟨hxl, hxn⟩ := Finset.mem_filter.mp hx
              have hlt : r (Fin.natAdd p ⟨x.1 - p, by omega⟩) < r (Fin.castAdd q i) := by
                have heq : Fin.natAdd p ⟨x.1 - p, by omega⟩ = x := Fin.ext (by simp [Fin.natAdd]; omega)
                rw [heq]; exact (Finset.mem_filter.mp hxl).2
              have hle := ((gapOf_lt_iff p q r hrmono ⟨x.1 - p, by omega⟩ i).2.mp hlt)
              rw [hrgap] at hle
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
            (fun x₁ h1 x₂ h2 heq => by
              have h1n := (Finset.mem_filter.mp h1).2
              have h2n := (Finset.mem_filter.mp h2).2
              have hv := congrArg Fin.val heq; dsimp only at hv
              exact Fin.ext (by omega))
            (fun j hj => by
              have hle : (gapOf p q r j).1 ≤ i.1 := by
                rw [hrgap j]; exact (Finset.mem_filter.mp hj).2
              have hlt := (gapOf_lt_iff p q r hrmono j i).2.mpr hle
              refine ⟨Fin.natAdd p j, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩,
                by simp [Fin.natAdd]⟩, Fin.ext (by simp [Fin.natAdd])⟩)
        rw [hB_eq]
        calc (Finset.univ.filter fun j : Fin q => (g j).1 ≤ i.1).card
            = ∑ j : Fin q, if (g j).1 ≤ i.1 then 1 else 0 := Finset.card_filter _ _
          _ = ∑ j : Fin q, ∑ t ∈ Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ i.1),
                if g j = t then 1 else 0 := Finset.sum_congr rfl fun j _ => by
                  by_cases h : (g j).1 ≤ i.1
                  · rw [ite_eq_left h]
                    have hm : g j ∈ Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ i.1) :=
                      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
                    simp [hm]
                  · rw [ite_eq_right h]
                    symm; refine Finset.sum_eq_zero fun t ht => ?_
                    have hne : g j ≠ t := fun heq => h (heq ▸ (Finset.mem_filter.mp ht).2)
                    simp [hne]
          _ = ∑ t ∈ Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ i.1),
                ∑ j : Fin q, if g j = t then 1 else 0 := Finset.sum_comm
          _ = ∑ t ∈ Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ i.1), n t :=
                Finset.sum_congr rfl fun t _ => (Finset.card_filter _ _).symm
      dsimp only [spinePos]
      omega
    -- Every extra `j` with `g j = s` lands inside `[gapStart s, gapStart s + n s)`.
    have hr_gap_range : ∀ (s : Fin (p + 1)) (j : Fin q), g j = s →
        gapStart s ≤ (r (Fin.natAdd p j)).1 ∧ (r (Fin.natAdd p j)).1 < gapStart s + n s := by
      intro s j hgj
      constructor
      · by_cases hs0 : s.1 = 0
        · have : gapStart s = 0 := by
            dsimp only [gapStart]; rw [hs0, zero_add]
            exact Finset.sum_eq_zero fun t ht => by have := (Finset.mem_filter.mp ht).2; omega
          omega
        · let i : Fin p := ⟨s.1 - 1, by omega⟩
          have hlt := (gapOf_lt_iff p q r hrmono j i).1.mpr (by rw [hrgap j, hgj]; dsimp only [i]; omega)
          have hsp := hr_spine i
          have hgs : gapStart s = spinePos i + 1 := by
            dsimp only [gapStart, spinePos, i]
            have hf : Finset.univ.filter (fun t : Fin (p + 1) => t.1 < s.1) =
                Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ s.1 - 1) := by
              ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            rw [hf]; omega
          have hlt' : (r (Fin.castAdd q i)).1 < (r (Fin.natAdd p j)).1 := hlt
          omega
      · by_cases hsp : s.1 < p
        · let i : Fin p := ⟨s.1, hsp⟩
          have hlt := (gapOf_lt_iff p q r hrmono j i).2.mpr (by rw [hrgap j, hgj])
          have hsp_eq := hr_spine i
          have hga : gapStart s + n s = spinePos i := by
            rw [hgap_add s]
          have hlt' : (r (Fin.natAdd p j)).1 < (r (Fin.castAdd q i)).1 := hlt
          omega
        · have hseq : s.1 = p := by omega
          have hga : gapStart s + n s = p + q := by
            rw [hgap_add s, hseq]
            have hall : Finset.univ.filter (fun t : Fin (p + 1) => t.1 ≤ p) = Finset.univ := by
              ext t; simp; omega
            rw [hall, hsum_n]
          rw [hga]
          exact (r (Fin.natAdd p j)).2
    let invFn (s : Fin (p + 1)) (j : {j : Fin q // g j = s}) : Fin (n s) :=
      ⟨(r (Fin.natAdd p j.1)).1 - gapStart s, by
        have := hr_gap_range s j.1 j.2; omega⟩
    have hinv_inj : ∀ s : Fin (p + 1), Function.Injective (invFn s) := by
      intro s j₁ j₂ heq
      have h1 := hr_gap_range s j₁.1 j₁.2
      have h2 := hr_gap_range s j₂.1 j₂.2
      have hv := congrArg Fin.val heq; dsimp only [invFn] at hv
      have hreq : r (Fin.natAdd p j₁.1) = r (Fin.natAdd p j₂.1) := Fin.ext (by omega)
      have hj := congrArg Fin.val (r.injective hreq)
      simp only [Fin.natAdd] at hj
      exact Subtype.ext (Fin.ext (by omega))
    let π : Tuple := fun s =>
      Equiv.ofBijective (invFn s)
        ((Fintype.bijective_iff_injective_and_card (invFn s)).mpr
          ⟨hinv_inj s, by rw [Fintype.card_subtype, Fintype.card_fin]⟩)
    refine ⟨π, Finset.mem_univ _, Equiv.ext fun x => Fin.ext ?_⟩
    by_cases hx : x.1 < p
    · have hcast : x = Fin.castAdd q ⟨x.1, hx⟩ := Fin.ext rfl
      rw [hcast, hmkPerm_cast, hr_spine]
    · have hnat : x = Fin.natAdd p ⟨x.1 - p, by omega⟩ := Fin.ext (by simp [Fin.natAdd]; omega)
      rw [hnat, hmkPerm_nat]
      let j : Fin q := ⟨x.1 - p, by omega⟩
      have hrange := hr_gap_range (g j) j rfl
      change gapStart (g j) + ((r (Fin.natAdd p j)).1 - gapStart (g j)) = (r (Fin.natAdd p j)).1
      omega

/-- **Gap-Assignment Partition Sum Formula:**
Summing `card_perm_in_gap` over any allowed predicate on gap assignments `g : Fin q → Fin (p + 1)`. -/
lemma card_perm_gapAssign (p q : ℕ) (allowed : (Fin q → Fin (p + 1)) → Prop) :
    (Finset.univ.filter fun r : Equiv.Perm (Fin (p + q)) =>
      (∀ i₁ i₂ : Fin p, i₁ < i₂ → r (Fin.castAdd q i₁) < r (Fin.castAdd q i₂)) ∧
      allowed (gapOf p q r)).card =
    ∑ g ∈ Finset.univ.filter allowed,
      ∏ s : Fin (p + 1), (Finset.univ.filter fun j : Fin q => g j = s).card.factorial := by
  let cell (g : Fin q → Fin (p + 1)) : Finset (Equiv.Perm (Fin (p + q))) :=
    Finset.univ.filter fun r =>
      (∀ i₁ i₂ : Fin p, i₁ < i₂ → r (Fin.castAdd q i₁) < r (Fin.castAdd q i₂)) ∧
      ∀ j : Fin q, gapOf p q r j = g j
  have hbi : (Finset.univ.filter fun r : Equiv.Perm (Fin (p + q)) =>
      (∀ i₁ i₂ : Fin p, i₁ < i₂ → r (Fin.castAdd q i₁) < r (Fin.castAdd q i₂)) ∧
      allowed (gapOf p q r)) = (Finset.univ.filter allowed).biUnion cell := by
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, cell]
    constructor
    · rintro ⟨hm, hall⟩; exact ⟨gapOf p q r, hall, hm, fun _ => rfl⟩
    · rintro ⟨g, hg, hm, heq⟩
      have hge : gapOf p q r = g := funext heq
      exact ⟨hm, hge ▸ hg⟩
  have hdisj : Set.PairwiseDisjoint ((Finset.univ.filter allowed) : Set (Fin q → Fin (p + 1))) cell := by
    intro g₁ _ g₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro r h1 h2
    exact hne (funext fun j =>
      ((Finset.mem_filter.mp h1).2.2 j).symm.trans ((Finset.mem_filter.mp h2).2.2 j))
  rw [hbi, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun g _ => card_perm_in_gap p q g

/-! ### Pure-Kernel Exact Single-Arc & Two-Arc Table Computations -/

/-- Exact factorial weight of a gap assignment `g : Fin q → Fin (p + 1)`. -/
def gapFactWeight (p q : ℕ) (g : Fin q → Fin (p + 1)) : ℕ :=
  ∏ s : Fin (p + 1), (Finset.univ.filter fun j : Fin q => g j = s).card.factorial

/-- Allowed gap assignments for a single arc of multiplicity `k` with `a` below-prescribed
and `h - a` above-prescribed mixed rows. -/
def singleAllowed (k h a : ℕ) (g : Fin k → Fin 3) : Prop :=
  (∀ j : Fin k, j.1 < a → g j = 0) ∧
  (∀ j : Fin k, a ≤ j.1 → j.1 < h → g j = 2) ∧
  (∀ j : Fin k, h ≤ j.1 → g j = 0 ∨ g j = 2)

instance (k h a : ℕ) (g : Fin k → Fin 3) : Decidable (singleAllowed k h a g) := by
  unfold singleAllowed; infer_instance

/-- Fast explicit-tuple sum for `k = 2` single-arc gap weights. -/
def singleGapWeight2 (h a : ℕ) : ℕ :=
  ∑ g0 : Fin 3, ∑ g1 : Fin 3,
    if singleAllowed 2 h a ![g0, g1] then gapFactWeight 2 2 ![g0, g1] else 0

/-- Fast explicit-tuple sum for `k = 3` single-arc gap weights. -/
def singleGapWeight3 (h a : ℕ) : ℕ :=
  ∑ g0 : Fin 3, ∑ g1 : Fin 3, ∑ g2 : Fin 3,
    if singleAllowed 3 h a ![g0, g1, g2] then gapFactWeight 2 3 ![g0, g1, g2] else 0

private lemma sum_single_eq2 (h a : ℕ) :
    ∑ g ∈ (Finset.univ : Finset (Fin 2 → Fin 3)).filter (singleAllowed 2 h a), gapFactWeight 2 2 g =
      singleGapWeight2 h a := by
  rw [Finset.sum_filter]
  dsimp only [singleGapWeight2]
  let e : (Fin 2 → Fin 3) ≃ Fin 3 × Fin 3 :=
    { toFun := fun g => (g 0, g 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun g => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun g => by
    have heq : ![g 0, g 1] = g := by funext i; fin_cases i <;> rfl
    simp [e, heq]

private lemma sum_single_eq3 (h a : ℕ) :
    ∑ g ∈ (Finset.univ : Finset (Fin 3 → Fin 3)).filter (singleAllowed 3 h a), gapFactWeight 2 3 g =
      singleGapWeight3 h a := by
  rw [Finset.sum_filter]
  dsimp only [singleGapWeight3]
  let e : (Fin 3 → Fin 3) ≃ Fin 3 × (Fin 3 × Fin 3) :=
    { toFun := fun g => (g 0, (g 1, g 2))
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun g => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  simp_rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun g => by
    have heq : ![g 0, g 1, g 2] = g := by funext i; fin_cases i <;> rfl
    simp [e, heq]

private lemma singleGapWeight2_formula :
    ∀ h : Fin 3, ∀ a : Fin 3, a.1 ≤ h.1 →
      (h.1 + 1).factorial * 4 * singleGapWeight2 h.1 a.1 =
        a.1.factorial * (h.1 - a.1).factorial * (4 : ℕ).factorial := by
  decide

private lemma singleGapWeight3_formula :
    ∀ h : Fin 4, ∀ a : Fin 4, a.1 ≤ h.1 →
      (h.1 + 1).factorial * 5 * singleGapWeight3 h.1 a.1 =
        a.1.factorial * (h.1 - a.1).factorial * (5 : ℕ).factorial := by
  decide

/-- Single-arc exact mark probability `p(k, h, a) = a! * (h - a)! / ((h + 1)! * (k + 2))`. -/
def singleMarkProb (k h a : ℕ) : ℚ :=
  ((a.factorial * (h - a).factorial : ℕ) : ℚ) / (((h + 1).factorial * (k + 2) : ℕ) : ℚ)

/-- **Exact Single-Arc Surplus & Linear-Approximation Bound (§6.2):**
For every `k ∈ {2, 3}`, `0 ≤ h ≤ k`, `0 ≤ a ≤ h`:
`1/2 - (3/5) * p(k, h, a) - (1/60) * 1_{h=2} - b_k * 1_{h=1} ≤ (1/2 - 3/(5(k+2))) + h * (3/(10(k+2)) - b_k)`. -/
lemma singleArc_surplus_bound {k h a : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hh : h ≤ k) (ha : a ≤ h) :
    (1 / 2 : ℚ) - (3 / 5 : ℚ) * singleMarkProb k h a -
      (if h = 2 then (1 / 60 : ℚ) else 0) - (if h = 1 then mixedRebate k else 0) ≤
    ((1 / 2 : ℚ) - (3 : ℚ) / (5 * ((k + 2 : ℕ) : ℚ))) + (h : ℚ) * arcMixedAdj k := by
  interval_cases k <;> interval_cases h <;> interval_cases a <;>
  norm_num [singleMarkProb, mixedRebate, arcMixedAdj, jointProb, Nat.factorial]

/-- Allowed gap assignments for a two-arc pair `(k, l)` (`k, l ∈ {2, 3}`) with optional single
mixed restriction `ra : Fin 3` (`0 = none`, `1 = < x`, `2 = > y`) on first extra vertex `0`,
and `rb : Fin 3` (`0 = none`, `1 = < y`, `2 = > z`) on second extra vertex `k - 1`. -/
def jointAllowed (k l : ℕ) (ra rb : Fin 3) (g : Fin ((k - 1) + (l - 1)) → Fin 4) : Prop :=
  (∀ j : Fin ((k - 1) + (l - 1)), j.1 < k - 1 → g j ≠ 1) ∧
  (∀ j : Fin ((k - 1) + (l - 1)), k - 1 ≤ j.1 → g j ≠ 2) ∧
  (∀ h0 : 0 < (k - 1) + (l - 1),
    (ra = 1 → g ⟨0, h0⟩ = 0) ∧ (ra = 2 → g ⟨0, h0⟩ = 2 ∨ g ⟨0, h0⟩ = 3)) ∧
  (∀ hk : k - 1 < (k - 1) + (l - 1),
    (rb = 1 → g ⟨k - 1, hk⟩ = 0 ∨ g ⟨k - 1, hk⟩ = 1) ∧ (rb = 2 → g ⟨k - 1, hk⟩ = 3))

instance (k l : ℕ) (ra rb : Fin 3) (g : Fin ((k - 1) + (l - 1)) → Fin 4) :
    Decidable (jointAllowed k l ra rb g) := by
  unfold jointAllowed; infer_instance

/-- First-arc restriction reduction percentage (`0`, `44` for exterior `< x`, `26` for other `> y`). -/
def redPct1 (ra : Fin 3) : ℕ :=
  match ra.1 with
  | 1 => 44
  | 2 => 26
  | _ => 0

/-- Second-arc restriction reduction percentage (`0`, `26` for other `< y`, `44` for exterior `> z`). -/
def redPct2 (rb : Fin 3) : ℕ :=
  match rb.1 with
  | 1 => 26
  | 2 => 44
  | _ => 0

/-- Fast explicit gap sum for `kl = 22` (`(k-1)+(l-1) = 2`, 9 active assignments). -/
def jointWeight22 (ra rb : Fin 3) : ℕ :=
  ∑ g0 ∈ ({0, 2, 3} : Finset (Fin 4)), ∑ g1 ∈ ({0, 1, 3} : Finset (Fin 4)),
    if jointAllowed 2 2 ra rb ![g0, g1] then gapFactWeight 3 2 ![g0, g1] else 0

/-- Fast explicit gap sum for `kl = 23` (`(k-1)+(l-1) = 3`, 27 active assignments). -/
def jointWeight23 (ra rb : Fin 3) : ℕ :=
  ∑ g0 ∈ ({0, 2, 3} : Finset (Fin 4)), ∑ g1 ∈ ({0, 1, 3} : Finset (Fin 4)),
    ∑ g2 ∈ ({0, 1, 3} : Finset (Fin 4)),
      if jointAllowed 2 3 ra rb ![g0, g1, g2] then gapFactWeight 3 3 ![g0, g1, g2] else 0

/-- Fast explicit gap sum for `kl = 32` (`(k-1)+(l-1) = 3`, 27 active assignments). -/
def jointWeight32 (ra rb : Fin 3) : ℕ :=
  ∑ g0 ∈ ({0, 2, 3} : Finset (Fin 4)), ∑ g1 ∈ ({0, 2, 3} : Finset (Fin 4)),
    ∑ g2 ∈ ({0, 1, 3} : Finset (Fin 4)),
      if jointAllowed 3 2 ra rb ![g0, g1, g2] then gapFactWeight 3 3 ![g0, g1, g2] else 0

/-- Fast explicit gap sum for `kl = 33` (`(k-1)+(l-1) = 4`, 81 active assignments). -/
def jointWeight33 (ra rb : Fin 3) : ℕ :=
  ∑ g0 ∈ ({0, 2, 3} : Finset (Fin 4)), ∑ g1 ∈ ({0, 2, 3} : Finset (Fin 4)),
    ∑ g2 ∈ ({0, 1, 3} : Finset (Fin 4)), ∑ g3 ∈ ({0, 1, 3} : Finset (Fin 4)),
      if jointAllowed 3 3 ra rb ![g0, g1, g2, g3] then gapFactWeight 3 4 ![g0, g1, g2, g3] else 0

/-- Exact 4-cell count matrices matching Astra #128 §6 (`22: [3,1;4,3]`, `23: [15,5;18,14]`,
`32: [14,5;18,15]`, `33: [81,29;93,81]`). -/
lemma jointWeight_matrices_exact :
    (jointWeight22 1 1 = 3 ∧ jointWeight22 1 2 = 1 ∧ jointWeight22 2 1 = 4 ∧ jointWeight22 2 2 = 3 ∧
      jointWeight22 0 0 = 11) ∧
    (jointWeight23 1 1 = 15 ∧ jointWeight23 1 2 = 5 ∧ jointWeight23 2 1 = 18 ∧ jointWeight23 2 2 = 14 ∧
      jointWeight23 0 0 = 52) ∧
    (jointWeight32 1 1 = 14 ∧ jointWeight32 1 2 = 5 ∧ jointWeight32 2 1 = 18 ∧ jointWeight32 2 2 = 15 ∧
      jointWeight32 0 0 = 52) ∧
    (jointWeight33 1 1 = 81 ∧ jointWeight33 1 2 = 29 ∧ jointWeight33 2 1 = 93 ∧ jointWeight33 2 2 = 81 ∧
      jointWeight33 0 0 = 284) := by
  decide

private lemma jointWeight22_bound :
    ∀ ra rb : Fin 3, 100 * jointWeight22 ra rb ≤ (100 - redPct1 ra - redPct2 rb) * 11 := by
  decide

private lemma jointWeight23_bound :
    ∀ ra rb : Fin 3, 100 * jointWeight23 ra rb ≤ (100 - redPct1 ra - redPct2 rb) * 52 := by
  decide

private lemma jointWeight32_bound :
    ∀ ra rb : Fin 3, 100 * jointWeight32 ra rb ≤ (100 - redPct1 ra - redPct2 rb) * 52 := by
  decide

private lemma jointWeight33_bound :
    ∀ ra rb : Fin 3, 100 * jointWeight33 ra rb ≤ (100 - redPct1 ra - redPct2 rb) * 284 := by
  decide

private lemma fin4_mem_023 {x : Fin 4} (h : x ≠ 1) : x ∈ ({0, 2, 3} : Finset (Fin 4)) := by
  fin_cases x <;> simp_all

private lemma fin4_mem_013 {x : Fin 4} (h : x ≠ 2) : x ∈ ({0, 1, 3} : Finset (Fin 4)) := by
  fin_cases x <;> simp_all

private lemma sum_joint_eq22 (ra rb : Fin 3) :
    ∑ g ∈ (Finset.univ : Finset (Fin 2 → Fin 4)).filter (jointAllowed 2 2 ra rb), gapFactWeight 3 2 g =
      jointWeight22 ra rb := by
  rw [Finset.sum_filter]
  dsimp only [jointWeight22]
  let e : (Fin 2 → Fin 4) ≃ Fin 4 × Fin 4 :=
    { toFun := fun g => (g 0, g 1)
      invFun := fun p => ![p.1, p.2]
      left_inv := fun g => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  have h1 : (∑ g : Fin 2 → Fin 4, if jointAllowed 2 2 ra rb g then gapFactWeight 3 2 g else 0) =
      ∑ g0 : Fin 4, ∑ g1 : Fin 4, if jointAllowed 2 2 ra rb ![g0, g1] then gapFactWeight 3 2 ![g0, g1] else 0 := by
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ fun g => by
      have heq : ![g 0, g 1] = g := by funext i; fin_cases i <;> rfl
      simp [e, heq]
  rw [h1]
  rw [← Finset.sum_subset (Finset.subset_univ ({0, 2, 3} : Finset (Fin 4)))]
  · refine Finset.sum_congr rfl fun g0 _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, 3} : Finset (Fin 4)))]
    intro g1 _ hg1
    have hnot : ¬ jointAllowed 2 2 ra rb ![g0, g1] := fun ha => hg1 (fin4_mem_013 (ha.2.1 1 (by decide)))
    simp [hnot]
  · intro g0 _ hg0
    refine Finset.sum_eq_zero fun g1 _ => ?_
    have hnot : ¬ jointAllowed 2 2 ra rb ![g0, g1] := fun ha => hg0 (fin4_mem_023 (ha.1 0 (by decide)))
    simp [hnot]

private lemma sum_joint_eq23 (ra rb : Fin 3) :
    ∑ g ∈ (Finset.univ : Finset (Fin 3 → Fin 4)).filter (jointAllowed 2 3 ra rb), gapFactWeight 3 3 g =
      jointWeight23 ra rb := by
  rw [Finset.sum_filter]
  dsimp only [jointWeight23]
  let e : (Fin 3 → Fin 4) ≃ Fin 4 × (Fin 4 × Fin 4) :=
    { toFun := fun g => (g 0, (g 1, g 2))
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun g => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have h1 : (∑ g : Fin 3 → Fin 4, if jointAllowed 2 3 ra rb g then gapFactWeight 3 3 g else 0) =
      ∑ g0 : Fin 4, ∑ g1 : Fin 4, ∑ g2 : Fin 4,
        if jointAllowed 2 3 ra rb ![g0, g1, g2] then gapFactWeight 3 3 ![g0, g1, g2] else 0 := by
    simp_rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ fun g => by
      have heq : ![g 0, g 1, g 2] = g := by funext i; fin_cases i <;> rfl
      simp [e, heq]
  rw [h1]
  rw [← Finset.sum_subset (Finset.subset_univ ({0, 2, 3} : Finset (Fin 4)))]
  · refine Finset.sum_congr rfl fun g0 _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, 3} : Finset (Fin 4)))]
    · refine Finset.sum_congr rfl fun g1 _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, 3} : Finset (Fin 4)))]
      intro g2 _ hg2
      have hnot : ¬ jointAllowed 2 3 ra rb ![g0, g1, g2] := fun ha => hg2 (fin4_mem_013 (ha.2.1 2 (by decide)))
      simp [hnot]
    · intro g1 _ hg1
      refine Finset.sum_eq_zero fun g2 _ => ?_
      have hnot : ¬ jointAllowed 2 3 ra rb ![g0, g1, g2] := fun ha => hg1 (fin4_mem_013 (ha.2.1 1 (by decide)))
      simp [hnot]
  · intro g0 _ hg0
    refine Finset.sum_eq_zero fun g1 _ => Finset.sum_eq_zero fun g2 _ => ?_
    have hnot : ¬ jointAllowed 2 3 ra rb ![g0, g1, g2] := fun ha => hg0 (fin4_mem_023 (ha.1 0 (by decide)))
    simp [hnot]

private lemma sum_joint_eq32 (ra rb : Fin 3) :
    ∑ g ∈ (Finset.univ : Finset (Fin 3 → Fin 4)).filter (jointAllowed 3 2 ra rb), gapFactWeight 3 3 g =
      jointWeight32 ra rb := by
  rw [Finset.sum_filter]
  dsimp only [jointWeight32]
  let e : (Fin 3 → Fin 4) ≃ Fin 4 × (Fin 4 × Fin 4) :=
    { toFun := fun g => (g 0, (g 1, g 2))
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun g => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have h1 : (∑ g : Fin 3 → Fin 4, if jointAllowed 3 2 ra rb g then gapFactWeight 3 3 g else 0) =
      ∑ g0 : Fin 4, ∑ g1 : Fin 4, ∑ g2 : Fin 4,
        if jointAllowed 3 2 ra rb ![g0, g1, g2] then gapFactWeight 3 3 ![g0, g1, g2] else 0 := by
    simp_rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ fun g => by
      have heq : ![g 0, g 1, g 2] = g := by funext i; fin_cases i <;> rfl
      simp [e, heq]
  rw [h1]
  rw [← Finset.sum_subset (Finset.subset_univ ({0, 2, 3} : Finset (Fin 4)))]
  · refine Finset.sum_congr rfl fun g0 _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ ({0, 2, 3} : Finset (Fin 4)))]
    · refine Finset.sum_congr rfl fun g1 _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, 3} : Finset (Fin 4)))]
      intro g2 _ hg2
      have hnot : ¬ jointAllowed 3 2 ra rb ![g0, g1, g2] := fun ha => hg2 (fin4_mem_013 (ha.2.1 2 (by decide)))
      simp [hnot]
    · intro g1 _ hg1
      refine Finset.sum_eq_zero fun g2 _ => ?_
      have hnot : ¬ jointAllowed 3 2 ra rb ![g0, g1, g2] := fun ha => hg1 (fin4_mem_023 (ha.1 1 (by decide)))
      simp [hnot]
  · intro g0 _ hg0
    refine Finset.sum_eq_zero fun g1 _ => Finset.sum_eq_zero fun g2 _ => ?_
    have hnot : ¬ jointAllowed 3 2 ra rb ![g0, g1, g2] := fun ha => hg0 (fin4_mem_023 (ha.1 0 (by decide)))
    simp [hnot]

private lemma sum_joint_eq33 (ra rb : Fin 3) :
    ∑ g ∈ (Finset.univ : Finset (Fin 4 → Fin 4)).filter (jointAllowed 3 3 ra rb), gapFactWeight 3 4 g =
      jointWeight33 ra rb := by
  rw [Finset.sum_filter]
  dsimp only [jointWeight33]
  let e : (Fin 4 → Fin 4) ≃ Fin 4 × (Fin 4 × (Fin 4 × Fin 4)) :=
    { toFun := fun g => (g 0, (g 1, (g 2, g 3)))
      invFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      left_inv := fun g => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have h1 : (∑ g : Fin 4 → Fin 4, if jointAllowed 3 3 ra rb g then gapFactWeight 3 4 g else 0) =
      ∑ g0 : Fin 4, ∑ g1 : Fin 4, ∑ g2 : Fin 4, ∑ g3 : Fin 4,
        if jointAllowed 3 3 ra rb ![g0, g1, g2, g3] then gapFactWeight 3 4 ![g0, g1, g2, g3] else 0 := by
    simp_rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv e _ _ fun g => by
      have heq : ![g 0, g 1, g 2, g 3] = g := by funext i; fin_cases i <;> rfl
      simp [e, heq]
  rw [h1]
  rw [← Finset.sum_subset (Finset.subset_univ ({0, 2, 3} : Finset (Fin 4)))]
  · refine Finset.sum_congr rfl fun g0 _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ ({0, 2, 3} : Finset (Fin 4)))]
    · refine Finset.sum_congr rfl fun g1 _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, 3} : Finset (Fin 4)))]
      · refine Finset.sum_congr rfl fun g2 _ => ?_
        rw [← Finset.sum_subset (Finset.subset_univ ({0, 1, 3} : Finset (Fin 4)))]
        intro g3 _ hg3
        have hnot : ¬ jointAllowed 3 3 ra rb ![g0, g1, g2, g3] := fun ha => hg3 (fin4_mem_013 (ha.2.1 3 (by decide)))
        simp [hnot]
      · intro g2 _ hg2
        refine Finset.sum_eq_zero fun g3 _ => ?_
        have hnot : ¬ jointAllowed 3 3 ra rb ![g0, g1, g2, g3] := fun ha => hg2 (fin4_mem_013 (ha.2.1 2 (by decide)))
        simp [hnot]
    · intro g1 _ hg1
      refine Finset.sum_eq_zero fun g2 _ => Finset.sum_eq_zero fun g3 _ => ?_
      have hnot : ¬ jointAllowed 3 3 ra rb ![g0, g1, g2, g3] := fun ha => hg1 (fin4_mem_023 (ha.1 1 (by decide)))
      simp [hnot]
  · intro g0 _ hg0
    refine Finset.sum_eq_zero fun g1 _ => Finset.sum_eq_zero fun g2 _ => Finset.sum_eq_zero fun g3 _ => ?_
    have hnot : ¬ jointAllowed 3 3 ra rb ![g0, g1, g2, g3] := fun ha => hg0 (fin4_mem_023 (ha.1 0 (by decide)))
    simp [hnot]

/-- Unified rational bound on the two-arc joint gap count for all `k, l ∈ {2, 3}` and all
single/double restriction choices `ra, rb : Fin 3`. -/
lemma jointGap_rational_bound {k l : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hl2 : 2 ≤ l) (hl3 : l ≤ 3)
    (ra rb : Fin 3) :
    ((∑ g ∈ (Finset.univ : Finset (Fin ((k - 1) + (l - 1)) → Fin 4)).filter (jointAllowed k l ra rb),
        gapFactWeight 3 ((k - 1) + (l - 1)) g : ℕ) : ℚ) /
      (((3 + ((k - 1) + (l - 1))).factorial : ℕ) : ℚ) ≤
    (1 - (redPct1 ra : ℚ) / 100 - (redPct2 rb : ℚ) / 100) * jointProb k l := by
  have h100 : redPct1 ra + redPct2 rb ≤ 100 := by
    fin_cases ra <;> fin_cases rb <;> decide
  have hsub_cast : ((100 - redPct1 ra - redPct2 rb : ℕ) : ℚ) / 100 =
      1 - (redPct1 ra : ℚ) / 100 - (redPct2 rb : ℚ) / 100 := by
    have h1 : ((100 - redPct1 ra - redPct2 rb : ℕ) : ℚ) + (redPct1 ra : ℚ) + (redPct2 rb : ℚ) = 100 := by
      exact_mod_cast (show 100 - redPct1 ra - redPct2 rb + redPct1 ra + redPct2 rb = 100 by omega)
    linarith
  rw [← hsub_cast]
  interval_cases k <;> interval_cases l
  · rw [sum_joint_eq22]
    have hb : (100 : ℚ) * (jointWeight22 ra rb : ℚ) ≤ ((100 - redPct1 ra - redPct2 rb : ℕ) : ℚ) * 11 := by
      exact_mod_cast jointWeight22_bound ra rb
    have hj : jointProb 2 2 = 11 / 120 := rfl
    have hf : ((3 + ((2 - 1) + (2 - 1))).factorial : ℚ) = 120 := by norm_num [Nat.factorial]
    rw [hj, hf]; linarith
  · rw [sum_joint_eq23]
    have hb : (100 : ℚ) * (jointWeight23 ra rb : ℚ) ≤ ((100 - redPct1 ra - redPct2 rb : ℕ) : ℚ) * 52 := by
      exact_mod_cast jointWeight23_bound ra rb
    have hj : jointProb 2 3 = 13 / 180 := rfl
    have hf : ((3 + ((2 - 1) + (3 - 1))).factorial : ℚ) = 720 := by norm_num [Nat.factorial]
    rw [hj, hf]; linarith
  · rw [sum_joint_eq32]
    have hb : (100 : ℚ) * (jointWeight32 ra rb : ℚ) ≤ ((100 - redPct1 ra - redPct2 rb : ℕ) : ℚ) * 52 := by
      exact_mod_cast jointWeight32_bound ra rb
    have hj : jointProb 3 2 = 13 / 180 := rfl
    have hf : ((3 + ((3 - 1) + (2 - 1))).factorial : ℚ) = 720 := by norm_num [Nat.factorial]
    rw [hj, hf]; linarith
  · rw [sum_joint_eq33]
    have hb : (100 : ℚ) * (jointWeight33 ra rb : ℚ) ≤ ((100 - redPct1 ra - redPct2 rb : ℕ) : ℚ) * 284 := by
      exact_mod_cast jointWeight33_bound ra rb
    have hj : jointProb 3 3 = 71 / 1260 := rfl
    have hf : ((3 + ((3 - 1) + (3 - 1))).factorial : ℚ) = 5040 := by norm_num [Nat.factorial]
    rw [hj, hf]; linarith

end RelativeOrderAndGapCounts

/-! ## Section 4: Joint-Mark Orientation Cover Bound (§6.2) -/

section JointMarkCoverBound

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Shared arcs of selected family `F`: arcs of multiplicity `≥ 2`. -/
noncomputable def sharedArcs (D : Digraph V) (F : Finset (DirTri D)) : Finset (Arc D) :=
  (usedArcs D F).filter fun e => 2 ≤ arcMult D F e

/-- Mixed rows of `F` (under `¬ HasBookRow`): rows containing a multiplicity-1 arc. -/
noncomputable def mixedRows (D : Digraph V) (F : Finset (DirTri D)) : Finset (DirTri D) :=
  F.filter fun T => ∃ e ∈ triArcs D T, arcMult D F e = 1

/-- Pure rows of `F`: rows whose arcs all have multiplicity `≥ 2`. -/
noncomputable def pureRows (D : Digraph V) (F : Finset (DirTri D)) : Finset (DirTri D) :=
  F.filter fun T => ∀ e ∈ triArcs D T, 2 ≤ arcMult D F e

/-- Number `h_e` of mixed rows containing arc `e`. -/
noncomputable def mixedCount (D : Digraph V) (F : Finset (DirTri D)) (e : Arc D) : ℕ :=
  ((mixedRows D F).filter fun T => triHasArc D T e).card

/-- Backward shared arcs under vertex order `σ`. -/
noncomputable def bwdShared (D : Digraph V) (F : Finset (DirTri D))
    (σ : V ≃ Fin (Fintype.card V)) : Finset (Arc D) :=
  (sharedArcs D F).filter fun e => σ e.1.2 < σ e.1.1

/-- Marked backward shared arcs: backward shared arcs `e` such that every incident row `T ∈ F`
has another backward shared arc. -/
noncomputable def markedBwdShared (D : Digraph V) (F : Finset (DirTri D))
    (σ : V ≃ Fin (Fintype.card V)) : Finset (Arc D) :=
  (bwdShared D F σ).filter fun e =>
    ∀ T ∈ F, triHasArc D T e → ∃ a ∈ (triArcs D T).erase e, a ∈ bwdShared D F σ

/-- Mark conflict graph on `{e : Arc D // e ∈ markedBwdShared D F σ}`: adjacent iff co-occurring
in some row `T ∈ F`. -/
def sharedMarkGraph (D : Digraph V) (F : Finset (DirTri D))
    (σ : V ≃ Fin (Fintype.card V)) :
    SimpleGraph {e : Arc D // e ∈ markedBwdShared D F σ} where
  Adj e₁ e₂ := e₁ ≠ e₂ ∧ ∃ T ∈ F, triHasArc D T e₁.1 ∧ triHasArc D T e₂.1
  symm := ⟨fun _ _ ⟨hne, T, hTF, h1, h2⟩ => ⟨hne.symm, T, hTF, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Mixed rows making a repair request under `σ`: both shared arcs are forward. -/
noncomputable def reqRows (D : Digraph V) (F : Finset (DirTri D))
    (σ : V ≃ Fin (Fintype.card V)) : Finset (DirTri D) :=
  (mixedRows D F).filter fun T => ∀ e ∈ triArcs D T ∩ sharedArcs D F, σ e.1.1 < σ e.1.2

/-- Potential mixed-request graph `G_req_all` on `mixedRows D F`: two distinct mixed rows are
joined if they share an arc `e ∈ sharedArcs D F` with `mixedCount D F e = 2`. -/
def reqGraphAll (D : Digraph V) (F : Finset (DirTri D)) :
    SimpleGraph {T : DirTri D // T ∈ mixedRows D F} where
  Adj T₁ T₂ := T₁ ≠ T₂ ∧ ∃ e ∈ sharedArcs D F,
    mixedCount D F e = 2 ∧ triHasArc D T₁.1 e ∧ triHasArc D T₂.1 e
  symm := ⟨fun _ _ ⟨hne, e, he, h2, h1, h2'⟩ => ⟨hne.symm, e, he, h2, h2', h1⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

/-- Active mixed-request graph `G_req(σ)` keeping edges whose endpoints both request repair. -/
def reqGraphSig (D : Digraph V) (F : Finset (DirTri D))
    (σ : V ≃ Fin (Fintype.card V)) :
    SimpleGraph {T : DirTri D // T ∈ mixedRows D F} where
  Adj T₁ T₂ := (reqGraphAll D F).Adj T₁ T₂ ∧ T₁.1 ∈ reqRows D F σ ∧ T₂.1 ∈ reqRows D F σ
  symm := ⟨fun _ _ ⟨h, h1, h2⟩ => ⟨h.symm, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => (reqGraphAll D F).loopless.irrefl _ h⟩

private lemma mem_sharedArcs_iff {D : Digraph V} {F : Finset (DirTri D)} {e : Arc D} :
    e ∈ sharedArcs D F ↔ 2 ≤ arcMult D F e := by
  simp only [sharedArcs, Finset.mem_filter, usedArcs, Finset.mem_biUnion, mem_triArcs]
  constructor
  · exact fun h => h.2
  · intro h2
    refine ⟨?_, h2⟩
    dsimp only [arcMult] at h2
    obtain ⟨T, hT⟩ := Finset.card_pos.mp (by omega : 0 < (F.filter fun T => triHasArc D T e).card)
    exact ⟨T, (Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2⟩

private lemma mixed_pure_partition {D : Digraph V} {F : Finset (DirTri D)} :
    Disjoint (mixedRows D F) (pureRows D F) ∧ mixedRows D F ∪ pureRows D F = F := by
  refine ⟨Finset.disjoint_left.mpr fun T h1 h2 => ?_, ?_⟩
  · obtain ⟨_, e, heT, he1⟩ := Finset.mem_filter.mp h1
    have := (Finset.mem_filter.mp h2).2 e heT; omega
  · ext T; simp only [Finset.mem_union, mixedRows, pureRows, Finset.mem_filter]
    constructor
    · rintro (⟨hTF, _⟩ | ⟨hTF, _⟩) <;> exact hTF
    · intro hTF
      by_cases h : ∀ e ∈ triArcs D T, 2 ≤ arcMult D F e
      · exact Or.inr ⟨hTF, h⟩
      · push Not at h
        obtain ⟨e, heT, hlt⟩ := h
        have hpos := arcMult_pos_of_mem hTF (mem_triArcs.mp heT)
        exact Or.inl ⟨hTF, e, heT, by omega⟩

private lemma mixedRow_shared_card_two {D : Digraph V} {F : Finset (DirTri D)}
    (hnob : ¬ HasBookRow D F) {T : DirTri D} (hTm : T ∈ mixedRows D F) :
    (triArcs D T ∩ sharedArcs D F).card = 2 := by
  obtain ⟨hTF, e₀, he₀T, he₀1⟩ := Finset.mem_filter.mp hTm
  have ⟨h1, h2, h3⟩ := no_bookRow_mult_ge_two hnob hTF
  have ⟨hne12, hne13, hne23⟩ := triArcs_pairwise_ne T
  have heq_set : triArcs D T ∩ sharedArcs D F = (triArcs D T).erase e₀ := by
    ext e
    simp only [Finset.mem_inter, mem_sharedArcs_iff, Finset.mem_erase]
    constructor
    · rintro ⟨heT, hm2⟩
      exact ⟨fun heq => by rw [heq] at hm2; omega, heT⟩
    · rintro ⟨hne, heT⟩
      refine ⟨heT, ?_⟩
      rw [triArcs_eq_triple T, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at he₀T heT
      rcases he₀T with rfl | rfl | rfl <;> rcases heT with rfl | rfl | rfl
      all_goals first | exact (hne rfl).elim | exact (h1 he₀1).1 | exact (h1 he₀1).2
                      | exact (h2 he₀1).1 | exact (h2 he₀1).2 | exact (h3 he₀1).1 | exact (h3 he₀1).2
  rw [heq_set, Finset.card_erase_of_mem he₀T, triArcs_card T]

omit [DecidableEq V] in
private lemma dirTri_not_all_bwd' {D : Digraph V} (σ : V ≃ Fin (Fintype.card V)) (T : DirTri D) :
    ¬ (∀ e ∈ triArcs D T, σ e.1.2 < σ e.1.1) := by
  intro hall
  have h1 := hall (triArc1 T) (mem_triArcs.mpr (triArc1_mem T))
  have h2 := hall (triArc2 T) (mem_triArcs.mpr (triArc2_mem T))
  have h3 := hall (triArc3 T) (mem_triArcs.mpr (triArc3_mem T))
  dsimp only [triArc1, triArc2, triArc3] at h1 h2 h3
  exact lt_irrefl _ (h3.trans (h2.trans h1))

omit [DecidableEq V] in
private lemma dirTri_not_all_fwd' {D : Digraph V} (σ : V ≃ Fin (Fintype.card V)) (T : DirTri D) :
    ¬ (∀ e ∈ triArcs D T, σ e.1.1 < σ e.1.2) := by
  intro hall
  have h1 := hall (triArc1 T) (mem_triArcs.mpr (triArc1_mem T))
  have h2 := hall (triArc2 T) (mem_triArcs.mpr (triArc2_mem T))
  have h3 := hall (triArc3 T) (mem_triArcs.mpr (triArc3_mem T))
  dsimp only [triArc1, triArc2, triArc3] at h1 h2 h3
  exact lt_irrefl _ (h1.trans (h2.trans h3))

/-- **Per-Order Deterministic Cover Inequality (§6.2):**
For every vertex linear order `σ`, using Core Engine #47 Theorems 2 & 3 on `sharedMarkGraph`
and `reqGraphSig`:
`5 * tauSel + 3 * |markedBwdShared| + 2 * |E(reqGraphSig)| ≤ 5 * |bwdShared| + |E(sharedMarkGraph)| + 5 * |reqRows|`. -/
private lemma per_order_cover_ineq {D : Digraph V} {F : Finset (DirTri D)}
    (hnob : ¬ HasBookRow D F) (σ : V ≃ Fin (Fintype.card V)) :
    5 * tauSel D F + 3 * (markedBwdShared D F σ).card + 2 * (reqGraphSig D F σ).edgeFinset.card ≤
      5 * (bwdShared D F σ).card + (sharedMarkGraph D F σ).edgeFinset.card + 5 * (reqRows D F σ).card := by
  -- 1. `sharedMarkGraph D F σ` is triangle-free, giving an independent set `I ⊆ markedBwdShared`
  --    with `3 * |markedBwdShared| ≤ 5 * |I| + |E(sharedMarkGraph)|`.
  let Gm := sharedMarkGraph D F σ
  have hGm_tf : Gm.CliqueFree 3 := by
    intro s hs
    obtain ⟨e₁, e₂, e₃, h12, h13, h23, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    obtain ⟨hne12, T₁₂, _, hT12_1, hT12_2⟩ := h12
    obtain ⟨hne13, T₁₃, _, hT13_1, hT13_3⟩ := h13
    obtain ⟨hne23, T₂₃, _, hT23_2, hT23_3⟩ := h23
    have hb1 : σ e₁.1.1.2 < σ e₁.1.1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp e₁.2).1).2
    have hb2 : σ e₂.1.1.2 < σ e₂.1.1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp e₂.2).1).2
    have hb3 : σ e₃.1.1.2 < σ e₃.1.1.1 := (Finset.mem_filter.mp (Finset.mem_filter.mp e₃.2).1).2
    have he12 : e₁.1 ≠ e₂.1 := fun h => hne12 (Subtype.ext h)
    have he13 : e₁.1 ≠ e₃.1 := fun h => hne13 (Subtype.ext h)
    have he23 : e₂.1 ≠ e₃.1 := fun h => hne23 (Subtype.ext h)
    have hnot3 : ∀ T : DirTri D, triHasArc D T e₁.1 → triHasArc D T e₂.1 → triHasArc D T e₃.1 → False := by
      intro T h1 h2 h3
      have hsub : ({e₁.1, e₂.1, e₃.1} : Finset (Arc D)) ⊆ triArcs D T := fun x hx => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [mem_triArcs]; rcases hx with rfl | rfl | rfl <;> assumption
      have heq : ({e₁.1, e₂.1, e₃.1} : Finset (Arc D)) = triArcs D T :=
        Finset.eq_of_subset_of_card_le hsub (by
          rw [triArcs_card T, Finset.card_insert_of_notMem (by simp [he12, he13]),
            Finset.card_pair he23])
      exact dirTri_not_all_bwd' σ T fun a ha => by
        rw [← heq] at ha; simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
    have hT12_13 : T₁₂ ≠ T₁₃ := fun h => hnot3 T₁₂ hT12_1 hT12_2 (h ▸ hT13_3)
    have hT12_23 : T₁₂ ≠ T₂₃ := fun h => hnot3 T₁₂ hT12_1 hT12_2 (h ▸ hT23_3)
    have hT13_23 : T₁₃ ≠ T₂₃ := fun h => hnot3 T₁₃ hT13_1 (h ▸ hT23_2) hT13_3
    exact dirC3_incidence_no_six_cycle D hT12_23 hT12_13 hT13_23.symm
      he12.symm he23 he13 hT12_2 hT12_1 hT23_2 hT23_3 hT13_1 hT13_3
  have hind_bound := triangleFree_indepNum_ge_threeV_sub_E_div_five Gm hGm_tf
  obtain ⟨Isub, hIind, hIcard⟩ := DATG.Core.IndependentSets.exists_maxIndep Gm
  let I : Finset (Arc D) := Isub.image Subtype.val
  have hI_sub_M : I ⊆ markedBwdShared D F σ := fun a ha => by
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ha; exact s.2
  have hI_sub_bwd : I ⊆ bwdShared D F σ := hI_sub_M.trans (Finset.filter_subset _ _)
  have hI_card : I.card = DATG.Core.IndependentSets.indepNum Gm :=
    (Finset.card_image_of_injective _ Subtype.val_injective).trans hIcard
  have hGm_vcard : Fintype.card {e : Arc D // e ∈ markedBwdShared D F σ} = (markedBwdShared D F σ).card :=
    Fintype.card_coe _
  -- 2. `reqGraphSig D F σ` is triangle-free with `Δ ≤ 2`, giving a matching `M_req`
  --    with `2 * |E(reqGraphSig)| ≤ 5 * |M_req|`.
  let Gr := reqGraphSig D F σ
  have hGr_tf : Gr.CliqueFree 3 := by
    intro s hs
    obtain ⟨T₁, T₂, T₃, h12, h13, h23, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    obtain ⟨hne12, e₁₂, _, hm12, h1_12, h2_12⟩ := h12.1
    obtain ⟨hne13, e₁₃, _, _, h1_13, h3_13⟩ := h13.1
    obtain ⟨hne23, e₂₃, _, _, h2_23, h3_23⟩ := h23.1
    have hT12 : T₁.1 ≠ T₂.1 := fun h => hne12 (Subtype.ext h)
    have hT13 : T₁.1 ≠ T₃.1 := fun h => hne13 (Subtype.ext h)
    have hT23 : T₂.1 ≠ T₃.1 := fun h => hne23 (Subtype.ext h)
    have hno3 : ∀ {e : Arc D}, mixedCount D F e = 2 →
        triHasArc D T₁.1 e → triHasArc D T₂.1 e → triHasArc D T₃.1 e → False := by
      intro e hm2 a1 a2 a3
      have hsub3 : ({T₁.1, T₂.1, T₃.1} : Finset (DirTri D)) ⊆ (mixedRows D F).filter fun T => triHasArc D T e := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨T₁.2, a1⟩
        · exact Finset.mem_filter.mpr ⟨T₂.2, a2⟩
        · exact Finset.mem_filter.mpr ⟨T₃.2, a3⟩
      have hc3 : ({T₁.1, T₂.1, T₃.1} : Finset (DirTri D)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hT12, hT13]), Finset.card_pair hT23]
      have hle := Finset.card_le_card hsub3
      dsimp only [mixedCount] at hm2; omega
    have he1 : e₁₂ ≠ e₁₃ := fun h => hno3 hm12 h1_12 h2_12 (h ▸ h3_13)
    have he2 : e₁₂ ≠ e₂₃ := fun h => hno3 hm12 h1_12 h2_12 (h ▸ h3_23)
    have he3 : e₁₃ ≠ e₂₃ := fun h => by
      have hm13 := h13.1.2.choose_spec.2.1
      -- Direct: `e₁₃` has `mixedCount = 2`!
      obtain ⟨_, _, _, hm13', _, _⟩ := h13.1
      have hm23' : mixedCount D F e₁₃ = 2 := by
        obtain ⟨_, e', _, hm', h1', h3'⟩ := h13.1
        have heq' : e' = e₁₃ := by
          by_contra hne'
          exact hT13 (dirTri_unique_of_two_arcs_general hne' h1' h1_13 h3' h3_13)
        exact heq' ▸ hm'
      exact hno3 hm23' h1_13 (h ▸ h2_23) h3_13
    exact dirC3_incidence_no_six_cycle D hT12 hT13 hT23 he1 he2 he3
      h1_12 h1_13 h2_12 h2_23 h3_13 h3_23
  have hGr_deg : ∀ T : {T : DirTri D // T ∈ mixedRows D F}, Gr.degree T ≤ 2 := by
    intro T
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    let shT := triArcs D T.1 ∩ sharedArcs D F
    have hshT_card : shT.card = 2 := mixedRow_shared_card_two hnob T.2
    have hsub : (Gr.neighborFinset T).image Subtype.val ⊆
        shT.biUnion fun e => ((mixedRows D F).filter fun R => mixedCount D F e = 2 ∧ triHasArc D R e).erase T.1 := by
      intro R hR
      obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hR
      have hadj := ((SimpleGraph.mem_neighborFinset Gr T Q).mp hQ).1
      obtain ⟨hne, e, heSh, hm2, hTe, hQe⟩ := hadj
      exact Finset.mem_biUnion.mpr ⟨e, Finset.mem_inter.mpr ⟨mem_triArcs.mpr hTe, heSh⟩,
        Finset.mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm),
          Finset.mem_filter.mpr ⟨Q.2, hm2, hQe⟩⟩⟩
    calc (Gr.neighborFinset T).card
        = ((Gr.neighborFinset T).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (shT.biUnion fun e =>
            ((mixedRows D F).filter fun R => mixedCount D F e = 2 ∧ triHasArc D R e).erase T.1).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ e ∈ shT, (((mixedRows D F).filter fun R => mixedCount D F e = 2 ∧ triHasArc D R e).erase T.1).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ shT, 1 := Finset.sum_le_sum fun e he => by
          by_cases hm2 : mixedCount D F e = 2
          · have hsub_e : ((mixedRows D F).filter fun R => mixedCount D F e = 2 ∧ triHasArc D R e).erase T.1 ⊆
                ((mixedRows D F).filter fun R => triHasArc D R e).erase T.1 :=
              Finset.erase_subset_erase _ (fun R hR => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hR).1,
                (Finset.mem_filter.mp hR).2.2⟩)
            have hT_in : T.1 ∈ (mixedRows D F).filter fun R => triHasArc D R e :=
              Finset.mem_filter.mpr ⟨T.2, mem_triArcs.mp (Finset.mem_inter.mp he).1⟩
            have hle := Finset.card_le_card hsub_e
            rw [Finset.card_erase_of_mem hT_in] at hle
            dsimp only [mixedCount] at hm2; omega
          · have hemp : ((mixedRows D F).filter fun R => mixedCount D F e = 2 ∧ triHasArc D R e) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]; intro R hR; exact hm2 (Finset.mem_filter.mp hR).2.1
            simp [hemp]
      _ = 2 := by simp [hshT_card]
  obtain ⟨M_req, hMreq_match, hMreq_sz⟩ := degTwo_triangleFree_matching_ge_two_fifths Gr hGr_tf hGr_deg
  -- 3. Build the final cover `C = (bwdShared \ I) ∪ M_arcs ∪ unmReq_arcs`.
  let matchedV : Finset {T : DirTri D // T ∈ mixedRows D F} :=
    Finset.univ.filter fun T => ∃ e ∈ M_req, T ∈ e
  have hmatched_card : matchedV.card = 2 * M_req.card := by
    have hcov_eq : matchedV = coveredVerts M_req := by
      ext T; simp [matchedV, coveredVerts, IsCovered]
    rw [hcov_eq, hMreq_match.card_coveredVerts]
  have hmatched_sub : matchedV.image Subtype.val ⊆ reqRows D F σ := by
    intro T hT
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hT
    obtain ⟨e, heM, hQe⟩ := (Finset.mem_filter.mp hQ).2
    induction e using Sym2.ind with | h x y =>
    have hadj : Gr.Adj x y := (SimpleGraph.mem_edgeFinset).mp (hMreq_match.1 heM)
    rcases Sym2.mem_iff.mp hQe with rfl | rfl
    · exact hadj.2.1
    · exact hadj.2.2
  have hshared_ex : ∀ e ∈ M_req, ∃ a : Arc D, ∀ Q : {T : DirTri D // T ∈ mixedRows D F}, Q ∈ e → triHasArc D Q.1 a := by
    intro e heM
    induction e using Sym2.ind with | h x y =>
    have hadj : Gr.Adj x y := (SimpleGraph.mem_edgeFinset).mp (hMreq_match.1 heM)
    obtain ⟨_, a, _, _, hx, hy⟩ := hadj.1
    refine ⟨a, fun Q hQ => ?_⟩
    rcases Sym2.mem_iff.mp hQ with rfl | rfl <;> assumption
  let M_arcs : Finset (Arc D) := M_req.attach.image fun e => (hshared_ex e.1 e.2).choose
  let unmReq : Finset (DirTri D) := reqRows D F σ \ matchedV.image Subtype.val
  let C : Finset (Arc D) := (bwdShared D F σ \ I) ∪ M_arcs ∪ unmReq.image triArc1
  have hC_cov : IsTriCover D F C := by
    intro T hTF
    by_cases hhas_bwd : ∃ e ∈ triArcs D T, e ∈ bwdShared D F σ
    · obtain ⟨e₁, he1T, he1_bwd⟩ := hhas_bwd
      by_cases he1I : e₁ ∈ I
      · have he1M : e₁ ∈ markedBwdShared D F σ := hI_sub_M he1I
        obtain ⟨e₂, he2_er, he2_bwd⟩ := (Finset.mem_filter.mp he1M).2 T hTF (mem_triArcs.mp he1T)
        obtain ⟨he2_ne, he2T⟩ := Finset.mem_erase.mp he2_er
        have he2_notI : e₂ ∉ I := by
          intro he2I
          obtain ⟨s₁, hs1, hval1⟩ := Finset.mem_image.mp he1I
          obtain ⟨s₂, hs2, hval2⟩ := Finset.mem_image.mp he2I
          exact hIind s₁ hs1 s₂ hs2
            ⟨fun h => he2_ne (hval2.symm.trans (congrArg Subtype.val h.symm |>.trans hval1)),
             T, hTF, hval1.symm ▸ mem_triArcs.mp he1T, hval2.symm ▸ mem_triArcs.mp he2T⟩
        exact ⟨e₂, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he2_bwd, he2_notI⟩)),
          mem_triArcs.mp he2T⟩
      · exact ⟨e₁, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨he1_bwd, he1I⟩)),
          mem_triArcs.mp he1T⟩
    · push Not at hhas_bwd
      -- No backward shared arc in `T`: `T` cannot be pure (else all 3 arcs forward), so `T ∈ reqRows D F σ`.
      have hT_fwd_sh : ∀ e ∈ triArcs D T ∩ sharedArcs D F, σ e.1.1 < σ e.1.2 := by
        intro e he
        obtain ⟨heT, heSh⟩ := Finset.mem_inter.mp he
        have hnotb : ¬ (σ e.1.2 < σ e.1.1) := fun hlt =>
          hhas_bwd e heT (Finset.mem_filter.mpr ⟨heSh, hlt⟩)
        have hne : e.1.1 ≠ e.1.2 := fun h => D.loopless _ (h ▸ e.2)
        exact lt_of_le_of_ne (not_lt.mp hnotb) (fun h => hne (σ.injective h))
      have hTm : T ∈ mixedRows D F := by
        have hun := mixed_pure_partition (D := D) (F := F)
        rcases Finset.mem_union.mp (hun.2.symm ▸ hTF) with hm | hp
        · exact hm
        · exfalso
          exact dirTri_not_all_fwd' σ T fun e heT =>
            hT_fwd_sh e (Finset.mem_inter.mpr ⟨heT, mem_sharedArcs_iff.mpr ((Finset.mem_filter.mp hp).2 e heT)⟩)
      have hTreq : T ∈ reqRows D F σ := Finset.mem_filter.mpr ⟨hTm, hT_fwd_sh⟩
      by_cases hm : T ∈ matchedV.image Subtype.val
      · obtain ⟨Q, hQ, hQT⟩ := Finset.mem_image.mp hm
        obtain ⟨e, heM, hQe⟩ := (Finset.mem_filter.mp hQ).2
        exact ⟨(hshared_ex e heM).choose,
          Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨⟨e, heM⟩, Finset.mem_attach _ _, rfl⟩)),
          hQT ▸ (hshared_ex e heM).choose_spec Q hQe⟩
      · exact ⟨triArc1 T, Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨hTreq, hm⟩)), triArc1_mem T⟩
  have htau_le := tauSel_le_card hC_cov
  have hMarcs_le : M_arcs.card ≤ M_req.card := Finset.card_image_le.trans (by simp)
  have hunm_card : unmReq.card = (reqRows D F σ).card - 2 * M_req.card := by
    dsimp only [unmReq]
    rw [Finset.card_sdiff_of_subset hmatched_sub,
      Finset.card_image_of_injective _ Subtype.val_injective, hmatched_card]
  have h2M_le : 2 * M_req.card ≤ (reqRows D F σ).card := by
    have := Finset.card_le_card hmatched_sub
    rwa [Finset.card_image_of_injective _ Subtype.val_injective, hmatched_card] at this
  have hI_le_bwd : I.card ≤ (bwdShared D F σ).card := Finset.card_le_card hI_sub_bwd
  have hC_card : C.card ≤ ((bwdShared D F σ).card - I.card) + M_req.card + unmReq.card := by
    dsimp only [C]
    have h1 := Finset.card_union_le ((bwdShared D F σ \ I) ∪ M_arcs) (unmReq.image triArc1)
    have h2 := Finset.card_union_le (bwdShared D F σ \ I) M_arcs
    have h3 : (unmReq.image triArc1).card ≤ unmReq.card := Finset.card_image_le
    rw [Finset.card_sdiff_of_subset hI_sub_bwd] at h2
    omega
  rw [hGm_vcard, ← hI_card] at hind_bound
  dsimp only [Gm, Gr] at hind_bound hMreq_sz
  omega

/-- Exact expectation sum for backward shared arcs: `2 * ∑ σ, |bwdShared σ| = |V|! * |sharedArcs|`. -/
private lemma sum_bwdShared_card {D : Digraph V} {F : Finset (DirTri D)} :
    2 * ∑ σ : V ≃ Fin (Fintype.card V), (bwdShared D F σ).card =
      Fintype.card (V ≃ Fin (Fintype.card V)) * (sharedArcs D F).card := by
  let n := Fintype.card V
  calc 2 * ∑ σ : V ≃ Fin n, (bwdShared D F σ).card
      = ∑ σ : V ≃ Fin n, ∑ e ∈ sharedArcs D F, if σ e.1.2 < σ e.1.1 then 2 else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [bwdShared, Finset.card_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => by split_ifs <;> simp
    _ = ∑ e ∈ sharedArcs D F, ∑ σ : V ≃ Fin n, if σ e.1.2 < σ e.1.1 then 2 else 0 := Finset.sum_comm
    _ = ∑ e ∈ sharedArcs D F, 2 * (Finset.univ.filter fun σ : V ≃ Fin n => σ e.1.2 < σ e.1.1).card := by
          refine Finset.sum_congr rfl fun e _ => by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ _e ∈ sharedArcs D F, Fintype.card (V ≃ Fin n) :=
          Finset.sum_congr rfl fun e _ =>
            card_equiv_lt_pair (fun h => D.loopless _ (h ▸ e.2))
    _ = Fintype.card (V ≃ Fin n) * (sharedArcs D F).card := by simp [mul_comm]

/-- Exact expectation sum for mixed repair requests: `6 * ∑ σ, |reqRows σ| = |V|! * |mixedRows|`. -/
private lemma sum_reqRows_card {D : Digraph V} {F : Finset (DirTri D)} (hnob : ¬ HasBookRow D F) :
    6 * ∑ σ : V ≃ Fin (Fintype.card V), (reqRows D F σ).card =
      Fintype.card (V ≃ Fin (Fintype.card V)) * (mixedRows D F).card := by
  let n := Fintype.card V
  have hper_T : ∀ T ∈ mixedRows D F,
      6 * (Finset.univ.filter fun σ : V ≃ Fin n => T ∈ reqRows D F σ).card =
        Fintype.card (V ≃ Fin n) := by
    intro T hTm
    have hc2 := mixedRow_shared_card_two hnob hTm
    obtain ⟨e₁, e₂, hene, heq2⟩ := Finset.card_eq_two.mp hc2
    have he1_in : e₁ ∈ triArcs D T ∩ sharedArcs D F := by rw [heq2]; simp
    have he2_in : e₂ ∈ triArcs D T ∩ sharedArcs D F := by rw [heq2]; simp
    have he1T : triHasArc D T e₁ := mem_triArcs.mp (Finset.mem_inter.mp he1_in).1
    have he2T : triHasArc D T e₂ := mem_triArcs.mp (Finset.mem_inter.mp he2_in).1
    have hcons : ∀ (a b : Arc D), triHasArc D T a → triHasArc D T b → a.1.2 = b.1.1 →
        (∀ σ : V ≃ Fin n, T ∈ reqRows D F σ ↔ σ a.1.1 < σ a.1.2 ∧ σ b.1.1 < σ b.1.2) →
        6 * (Finset.univ.filter fun σ : V ≃ Fin n => T ∈ reqRows D F σ).card =
          Fintype.card (V ≃ Fin n) := by
      intro a b haT hbT hmid hiff
      have hne1 : a.1.1 ≠ a.1.2 := fun h => D.loopless _ (h ▸ a.2)
      have hne2 : b.1.1 ≠ b.1.2 := fun h => D.loopless _ (h ▸ b.2)
      have hne3 : a.1.1 ≠ b.1.2 := by
        have hab_ne : a ≠ b := fun h => hne1 (by rw [← h] at hmid; exact hmid.symm)
        rcases dirTri_two_arcs_meet hab_ne haT hbT with ⟨hth, _, _⟩ | ⟨hth, _, _⟩
        · exact fun heq => D.loopless _ (heq ▸ hth)
        · exact (D.loopless _ (hmid ▸ hth)).elim
      have hfilt : (Finset.univ.filter fun σ : V ≃ Fin n => T ∈ reqRows D F σ) =
          Finset.univ.filter fun σ : V ≃ Fin n => σ a.1.1 < σ a.1.2 ∧ σ a.1.2 < σ b.1.2 := by
        ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hiff, hmid]
      rw [hfilt]
      exact card_equiv_lt_triple hne1 (hmid ▸ hne2) hne3
    have hiff12 : ∀ σ : V ≃ Fin n, T ∈ reqRows D F σ ↔ σ e₁.1.1 < σ e₁.1.2 ∧ σ e₂.1.1 < σ e₂.1.2 := fun σ => by
      simp only [reqRows, Finset.mem_filter, hTm, true_and, heq2, Finset.mem_insert,
        Finset.mem_singleton, forall_eq_or_imp, forall_eq]
    rcases dirTri_two_arcs_meet hene he1T he2T with ⟨_, hmid, _⟩ | ⟨_, hmid, _⟩
    · exact hcons e₁ e₂ he1T he2T hmid hiff12
    · exact hcons e₂ e₁ he2T he1T hmid (fun σ => (hiff12 σ).trans and_comm)
  calc 6 * ∑ σ : V ≃ Fin n, (reqRows D F σ).card
      = ∑ σ : V ≃ Fin n, ∑ T ∈ mixedRows D F, if T ∈ reqRows D F σ then 6 else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [reqRows, Finset.card_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun T hT => by
            simp only [Finset.mem_filter, hT, true_and]
            split_ifs <;> simp
    _ = ∑ T ∈ mixedRows D F, ∑ σ : V ≃ Fin n, if T ∈ reqRows D F σ then 6 else 0 := Finset.sum_comm
    _ = ∑ T ∈ mixedRows D F, 6 * (Finset.univ.filter fun σ : V ≃ Fin n => T ∈ reqRows D F σ).card := by
          refine Finset.sum_congr rfl fun T _ => by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_comm]
    _ = ∑ _T ∈ mixedRows D F, Fintype.card (V ≃ Fin n) := Finset.sum_congr rfl hper_T
    _ = Fintype.card (V ≃ Fin n) * (mixedRows D F).card := by simp [mul_comm]

/-- Request-graph expected edge count lower bound:
`|V|! * |{e ∈ sharedArcs | mixedCount e = 2}| ≤ 24 * ∑ σ, |E(reqGraphSig σ)|`. -/
private lemma sum_reqGraph_edges_ge {D : Digraph V} {F : Finset (DirTri D)} (hnob : ¬ HasBookRow D F) :
    Fintype.card (V ≃ Fin (Fintype.card V)) *
        ((sharedArcs D F).filter fun e => mixedCount D F e = 2).card ≤
      24 * ∑ σ : V ≃ Fin (Fintype.card V), (reqGraphSig D F σ).edgeFinset.card := by
  let n := Fintype.card V
  let TwoMix := (sharedArcs D F).filter fun e => mixedCount D F e = 2
  -- Step 1: `TwoMix.card ≤ (reqGraphAll D F).edgeFinset.card` via unique pair of mixed rows per arc.
  have hex_pair : ∀ e ∈ TwoMix, ∃ p : {T : DirTri D // T ∈ mixedRows D F} × {T : DirTri D // T ∈ mixedRows D F},
      p.1 ≠ p.2 ∧ triHasArc D p.1.1 e ∧ triHasArc D p.2.1 e := by
    intro e he
    have hm2 : ((mixedRows D F).filter fun T => triHasArc D T e).card = 2 := (Finset.mem_filter.mp he).2
    obtain ⟨T₁, T₂, hne, heq⟩ := Finset.card_eq_two.mp hm2
    have h1 := Finset.mem_filter.mp (heq ▸ Finset.mem_insert_self T₁ {T₂})
    have h2 := Finset.mem_filter.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self T₂))
    exact ⟨(⟨T₁, h1.1⟩, ⟨T₂, h2.1⟩), fun h => hne (congrArg Subtype.val h), h1.2, h2.2⟩
  have hTwo_le : TwoMix.card ≤ (reqGraphAll D F).edgeFinset.card := by
    by_cases hemp : TwoMix = ∅
    · simp [hemp]
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let defPair := (hex_pair e₀ he₀).choose
      refine Finset.card_le_card_of_injOn
        (fun e => if h : e ∈ TwoMix then s((hex_pair e h).choose.1, (hex_pair e h).choose.2)
          else s(defPair.1, defPair.2))
        (fun e he => by
          have he' : e ∈ TwoMix := he
          simp only [he', ↓reduceDIte]
          have hs := (hex_pair e he').choose_spec
          have hsh := (Finset.mem_filter.mp he').1
          have hm2 := (Finset.mem_filter.mp he').2
          exact (SimpleGraph.mem_edgeFinset).mpr ⟨hs.1, e, hsh, hm2, hs.2.1, hs.2.2⟩)
        (fun e₁ h1 e₂ h2 heq => by
          have h1' : e₁ ∈ TwoMix := h1
          have h2' : e₂ ∈ TwoMix := h2
          simp only [h1', h2', ↓reduceDIte] at heq
          have hs1 := (hex_pair e₁ h1').choose_spec
          have hs2 := (hex_pair e₂ h2').choose_spec
          by_contra hne_e
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨hA, hB⟩ | ⟨hA, hB⟩
          · exact hs1.1 (Subtype.ext (dirTri_unique_of_two_arcs_general hne_e
              hs1.2.1 (hA.symm ▸ hs2.2.1) hs1.2.2 (hB.symm ▸ hs2.2.2)))
          · exact hs1.1 (Subtype.ext (dirTri_unique_of_two_arcs_general hne_e
              hs1.2.1 (hA.symm ▸ hs2.2.2) hs1.2.2 (hB.symm ▸ hs2.2.1))))
  -- Step 2: Each edge `e ∈ (reqGraphAll D F).edgeFinset` survives in `reqGraphSig D F σ` with prob ≥ 1/24.
  have hperEdge : ∀ edge ∈ (reqGraphAll D F).edgeFinset,
      Fintype.card (V ≃ Fin n) ≤
        24 * (Finset.univ.filter fun σ : V ≃ Fin n => edge ∈ (reqGraphSig D F σ).edgeFinset).card := by
    intro edge hedge
    induction edge using Sym2.ind with | h R₁ R₂ =>
    have hadj : (reqGraphAll D F).Adj R₁ R₂ := SimpleGraph.mem_edgeFinset.mp hedge
    have ⟨hneR, e₀, he0Sh, _, he0_1, he0_2⟩ := hadj
    have hR1ne2 : R₁.1 ≠ R₂.1 := fun h => hneR (Subtype.ext h)
    have hc1 := mixedRow_shared_card_two hnob R₁.2
    have hc2 := mixedRow_shared_card_two hnob R₂.2
    have he0_sh1 : e₀ ∈ triArcs D R₁.1 ∩ sharedArcs D F := Finset.mem_inter.mpr ⟨mem_triArcs.mpr he0_1, he0Sh⟩
    have he0_sh2 : e₀ ∈ triArcs D R₂.1 ∩ sharedArcs D F := Finset.mem_inter.mpr ⟨mem_triArcs.mpr he0_2, he0Sh⟩
    obtain ⟨e₁, he1eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem he0_sh1, hc1])
    obtain ⟨e₂, he2eq⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem he0_sh2, hc2])
    have hsh1 : triArcs D R₁.1 ∩ sharedArcs D F = {e₀, e₁} := by
      have := Finset.insert_erase he0_sh1; rw [he1eq] at this; exact this.symm
    have hsh2 : triArcs D R₂.1 ∩ sharedArcs D F = {e₀, e₂} := by
      have := Finset.insert_erase he0_sh2; rw [he2eq] at this; exact this.symm
    have he1_ne0 : e₁ ≠ e₀ := (Finset.mem_erase.mp (he1eq ▸ Finset.mem_singleton_self e₁)).1
    have he2_ne0 : e₂ ≠ e₀ := (Finset.mem_erase.mp (he2eq ▸ Finset.mem_singleton_self e₂)).1
    have he1_R1 : triHasArc D R₁.1 e₁ :=
      mem_triArcs.mp (Finset.mem_inter.mp (show e₁ ∈ triArcs D R₁.1 ∩ sharedArcs D F by rw [hsh1]; simp)).1
    have he2_R2 : triHasArc D R₂.1 e₂ :=
      mem_triArcs.mp (Finset.mem_inter.mp (show e₂ ∈ triArcs D R₂.1 ∩ sharedArcs D F by rw [hsh2]; simp)).1
    rcases e₀ with ⟨⟨u, v⟩, huv⟩
    obtain ⟨x, huv_ne, hvx_ne, hxu_ne, hvx_adj, _, hR1_arcs⟩ := dirTri_third_vertex he0_1
    obtain ⟨y, _, hvy_ne, hyu_ne, _, _, hR2_arcs⟩ := dirTri_third_vertex he0_2
    have hxy_ne : x ≠ y := fun h => hR1ne2 (by
      have h1_vx : triHasArc D R₁.1 ⟨(v, x), hvx_adj⟩ := (hR1_arcs _).mpr (Or.inr (Or.inl rfl))
      have h2_vx : triHasArc D R₂.1 ⟨(v, x), hvx_adj⟩ := (hR2_arcs _).mpr (Or.inr (Or.inl (by simp [h])))
      exact dirTri_unique_of_two_arcs_general
        (fun heq => huv_ne (congrArg (fun a : Arc D => a.1.1) heq))
        he0_1 h1_vx he0_2 h2_vx)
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
          24 * (Finset.univ.filter fun σ : V ≃ Fin n => s(R₁, R₂) ∈ (reqGraphSig D F σ).edgeFinset).card := by
      intro a b c d h1 h2 h3 h4 h5 h6 himp
      rw [← card_equiv_lt_quad h1 h2 h3 h4 h5 h6]
      refine Nat.mul_le_mul_left 24 (Finset.card_le_card fun σ hσ => ?_)
      obtain ⟨h1', h2', h3'⟩ := (Finset.mem_filter.mp hσ).2
      obtain ⟨huv', he1', he2'⟩ := himp σ h1' h2' h3'
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.mem_edgeFinset.mpr ⟨hadj, ?_, ?_⟩⟩
      · refine Finset.mem_filter.mpr ⟨R₁.2, fun a' ha' => ?_⟩
        rw [hsh1] at ha'; rcases Finset.mem_insert.mp ha' with rfl | ha'
        · exact huv'
        · rw [Finset.mem_singleton.mp ha']; exact he1'
      · refine Finset.mem_filter.mpr ⟨R₂.2, fun a' ha' => ?_⟩
        rw [hsh2] at ha'; rcases Finset.mem_insert.mp ha' with rfl | ha'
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
  -- Step 3: Sum over all `edge ∈ (reqGraphAll D F).edgeFinset`.
  calc Fintype.card (V ≃ Fin n) * TwoMix.card
      ≤ Fintype.card (V ≃ Fin n) * (reqGraphAll D F).edgeFinset.card := Nat.mul_le_mul_left _ hTwo_le
    _ = ∑ _edge ∈ (reqGraphAll D F).edgeFinset, Fintype.card (V ≃ Fin n) := by simp [mul_comm]
    _ ≤ ∑ edge ∈ (reqGraphAll D F).edgeFinset,
          24 * (Finset.univ.filter fun σ : V ≃ Fin n => edge ∈ (reqGraphSig D F σ).edgeFinset).card :=
          Finset.sum_le_sum hperEdge
    _ = 24 * ∑ edge ∈ (reqGraphAll D F).edgeFinset,
          ∑ σ : V ≃ Fin n, if edge ∈ (reqGraphSig D F σ).edgeFinset then 1 else 0 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun edge _ => by
            congr 1; rw [Finset.card_filter]
            exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl
    _ = 24 * ∑ σ : V ≃ Fin n,
          ∑ edge ∈ (reqGraphAll D F).edgeFinset, if edge ∈ (reqGraphSig D F σ).edgeFinset then 1 else 0 := by
          rw [Finset.sum_comm]
    _ = 24 * ∑ σ : V ≃ Fin n, (reqGraphSig D F σ).edgeFinset.card := by
          congr 1; refine Finset.sum_congr rfl fun σ _ => ?_
          have hsub_e : (reqGraphSig D F σ).edgeFinset ⊆ (reqGraphAll D F).edgeFinset := by
            intro edge hedge
            induction edge using Sym2.ind with | h T₁ T₂ =>
            exact SimpleGraph.mem_edgeFinset.mpr (SimpleGraph.mem_edgeFinset.mp hedge).1
          calc (∑ edge ∈ (reqGraphAll D F).edgeFinset,
                  if edge ∈ (reqGraphSig D F σ).edgeFinset then (1 : ℕ) else 0)
              = (∑ edge ∈ (reqGraphSig D F σ).edgeFinset,
                  if edge ∈ (reqGraphSig D F σ).edgeFinset then (1 : ℕ) else 0) := by
                  symm; exact Finset.sum_subset hsub_e fun _ _ h => by simp [h]
            _ = ∑ _edge ∈ (reqGraphSig D F σ).edgeFinset, (1 : ℕ) :=
                  Finset.sum_congr rfl fun _ h => by simp [h]
            _ = (reqGraphSig D F σ).edgeFinset.card := by simp

/-- Helper: third vertex of `T` opposite arc `e = (y, x)` satisfies cyclic arcs `y→x→z→y`. -/
private lemma thirdVertOfArc_cyclic {D : Digraph V} {T : DirTri D} {e : Arc D}
    (he : triHasArc D T e) :
    let z := thirdVertOfArc T e
    e.1.1 ≠ e.1.2 ∧ e.1.2 ≠ z ∧ z ≠ e.1.1 ∧
    (∃ h1 : D.adj e.1.2 z, triHasArc D T ⟨(e.1.2, z), h1⟩) ∧
    (∃ h2 : D.adj z e.1.1, triHasArc D T ⟨(z, e.1.1), h2⟩) ∧
    ∀ a : Arc D, triHasArc D T a ↔ a.1 = (e.1.1, e.1.2) ∨ a.1 = (e.1.2, z) ∨ a.1 = (z, e.1.1) := by
  have ⟨h12, h23, h31⟩ := dirTri_verts_ne T
  dsimp only [thirdVertOfArc]
  rcases he with h | h | h
  · rw [ite_eq_left h]
    have hfst : e.1.1 = T.1.1 := congrArg Prod.fst h
    have hsnd : e.1.2 = T.1.2.1 := congrArg Prod.snd h
    rw [hfst, hsnd]
    refine ⟨h12, h23, h31, ⟨T.2.2.1, Or.inr (Or.inl rfl)⟩, ⟨T.2.2.2.1, Or.inr (Or.inr rfl)⟩,
      fun a => Iff.rfl⟩
  · have hne1 : e.1 ≠ (T.1.1, T.1.2.1) := fun heq => h12 (congrArg Prod.fst (heq.symm.trans h))
    rw [ite_eq_right hne1, ite_eq_left h]
    have hfst : e.1.1 = T.1.2.1 := congrArg Prod.fst h
    have hsnd : e.1.2 = T.1.2.2 := congrArg Prod.snd h
    rw [hfst, hsnd]
    refine ⟨h23, h31, h12, ⟨T.2.2.2.1, Or.inr (Or.inr rfl)⟩, ⟨T.2.1, Or.inl rfl⟩,
      fun a => by simp only [triHasArc]; tauto⟩
  · have hne1 : e.1 ≠ (T.1.1, T.1.2.1) := fun heq => h31 (congrArg Prod.fst (h.symm.trans heq))
    have hne2 : e.1 ≠ (T.1.2.1, T.1.2.2) := fun heq => h23 (congrArg Prod.fst (heq.symm.trans h))
    rw [ite_eq_right hne1, ite_eq_right hne2]
    have hfst : e.1.1 = T.1.2.2 := congrArg Prod.fst h
    have hsnd : e.1.2 = T.1.1 := congrArg Prod.snd h
    rw [hfst, hsnd]
    refine ⟨h31, h12, h23, ⟨T.2.1, Or.inl rfl⟩, ⟨T.2.2.1, Or.inr (Or.inl rfl)⟩,
      fun a => by simp only [triHasArc]; tauto⟩

/-- Two distinct triangles containing the same arc `e` have distinct third vertices. -/
private lemma thirdVertOfArc_injOn {D : Digraph V} {e : Arc D} {T₁ T₂ : DirTri D}
    (h1 : triHasArc D T₁ e) (h2 : triHasArc D T₂ e)
    (heq : thirdVertOfArc T₁ e = thirdVertOfArc T₂ e) : T₁ = T₂ := by
  have ⟨h12, _, _, ⟨hadj1, hm1⟩, _, _⟩ := thirdVertOfArc_cyclic h1
  have ⟨_, _, _, _, _, harcs2⟩ := thirdVertOfArc_cyclic h2
  have hne : e ≠ ⟨(e.1.2, thirdVertOfArc T₁ e), hadj1⟩ := fun h =>
    h12 (congrArg (fun a : Arc D => a.1.1) h)
  have hm2 : triHasArc D T₂ ⟨(e.1.2, thirdVertOfArc T₁ e), hadj1⟩ :=
    (harcs2 _).mpr (Or.inr (Or.inl (by dsimp only; rw [heq])))
  exact dirTri_unique_of_two_arcs_general hne h1 hm1 h2 hm2

/-- Predicate that mixed row `T` containing shared arc `e = (y, x)` prescribes the "below `x`"
side (`(x, z)` is its other shared arc). -/
def isBelowPresc (D : Digraph V) (F : Finset (DirTri D)) (e : Arc D) (T : DirTri D) : Prop :=
  ∃ h : D.adj e.1.2 (thirdVertOfArc T e),
    (⟨(e.1.2, thirdVertOfArc T e), h⟩ : Arc D) ∈ sharedArcs D F

/-- Exact characterization of when `e ∈ markedBwdShared D F σ` in terms of `σ` on `e`'s endpoints
and the third vertices of rows in `F` containing `e`. -/
private lemma mem_markedBwdShared_iff {D : Digraph V} {F : Finset (DirTri D)}
    (hnob : ¬ HasBookRow D F) {e : Arc D} (heSh : e ∈ sharedArcs D F)
    (σ : V ≃ Fin (Fintype.card V)) :
    e ∈ markedBwdShared D F σ ↔
      σ e.1.2 < σ e.1.1 ∧
      ∀ T ∈ F, triHasArc D T e →
        let z := thirdVertOfArc T e
        if T ∈ mixedRows D F then
          if isBelowPresc D F e T then σ z < σ e.1.2 else σ e.1.1 < σ z
        else σ z < σ e.1.2 ∨ σ e.1.1 < σ z := by
  simp only [markedBwdShared, bwdShared, Finset.mem_filter, heSh, true_and]
  constructor
  · rintro ⟨hlt, hall⟩
    refine ⟨hlt, fun T hTF hTe => ?_⟩
    obtain ⟨a, ha_er, haSh, haBwd⟩ := hall T hTF hTe
    obtain ⟨hane, haT⟩ := Finset.mem_erase.mp ha_er
    have hc := thirdVertOfArc_cyclic hTe
    have ha_cases : a.1 = (e.1.2, thirdVertOfArc T e) ∨ a.1 = (thirdVertOfArc T e, e.1.1) := by
      rcases (hc.2.2.2.2.2 a).mp (mem_triArcs.mp haT) with h | h | h
      · exact (hane (Subtype.ext h)).elim
      · exact Or.inl h
      · exact Or.inr h
    by_cases hTm : T ∈ mixedRows D F
    · rw [ite_eq_left hTm]
      have hsh2 := mixedRow_shared_card_two hnob hTm
      -- `a` is the UNIQUE shared arc of `T` other than `e`.
      have he_in : e ∈ triArcs D T ∩ sharedArcs D F := Finset.mem_inter.mpr ⟨mem_triArcs.mpr hTe, heSh⟩
      have ha_in : a ∈ (triArcs D T ∩ sharedArcs D F).erase e :=
        Finset.mem_erase.mpr ⟨hane, Finset.mem_inter.mpr ⟨haT, haSh⟩⟩
      have hcard1 : ((triArcs D T ∩ sharedArcs D F).erase e).card = 1 := by
        rw [Finset.card_erase_of_mem he_in, hsh2]
      by_cases hbel : isBelowPresc D F e T
      · rw [ite_eq_left hbel]
        obtain ⟨hadj, hsh_out⟩ := hbel
        let eout : Arc D := ⟨(e.1.2, thirdVertOfArc T e), hadj⟩
        have heout_in : eout ∈ (triArcs D T ∩ sharedArcs D F).erase e :=
          Finset.mem_erase.mpr ⟨fun h => hc.1 (congrArg (fun x : Arc D => x.1.1) h).symm,
            Finset.mem_inter.mpr ⟨mem_triArcs.mpr ((hc.2.2.2.2.2 eout).mpr (Or.inr (Or.inl rfl))), hsh_out⟩⟩
        have ha_eq : a = eout := Finset.card_le_one.mp (le_of_eq hcard1) _ ha_in _ heout_in
        rw [ha_eq] at haBwd; exact haBwd
      · rw [ite_eq_right hbel]
        rcases ha_cases with h | h
        · exfalso
          have hadj : D.adj e.1.2 (thirdVertOfArc T e) := by have := a.2; rw [h] at this; exact this
          have ha_eq : (⟨(e.1.2, thirdVertOfArc T e), hadj⟩ : Arc D) = a := Subtype.ext h.symm
          exact hbel ⟨hadj, by rwa [ha_eq]⟩
        · rw [h] at haBwd; exact haBwd
    · rw [ite_eq_right hTm]
      rcases ha_cases with h | h
      · left; rw [h] at haBwd; exact haBwd
      · right; rw [h] at haBwd; exact haBwd
  · rintro ⟨hlt, hall⟩
    refine ⟨hlt, fun T hTF hTe => ?_⟩
    have hc := thirdVertOfArc_cyclic hTe
    obtain ⟨hadj1, h1T⟩ := hc.2.2.2.1
    obtain ⟨hadj2, h2T⟩ := hc.2.2.2.2.1
    let eout : Arc D := ⟨(e.1.2, thirdVertOfArc T e), hadj1⟩
    let ein : Arc D := ⟨(thirdVertOfArc T e, e.1.1), hadj2⟩
    have heout_ne : eout ≠ e := fun h => hc.1 (congrArg (fun x : Arc D => x.1.1) h).symm
    have hein_ne : ein ≠ e := fun h => hc.2.2.1 (congrArg (fun x : Arc D => x.1.1) h)
    have hTspec := hall T hTF hTe
    by_cases hTm : T ∈ mixedRows D F
    · rw [ite_eq_left hTm] at hTspec
      by_cases hbel : isBelowPresc D F e T
      · rw [ite_eq_left hbel] at hTspec
        obtain ⟨_, hsh_out⟩ := hbel
        exact ⟨eout, Finset.mem_erase.mpr ⟨heout_ne, mem_triArcs.mpr h1T⟩, hsh_out, hTspec⟩
      · rw [ite_eq_right hbel] at hTspec
        -- Since `T` is mixed and `eout` is not shared, `ein` MUST be shared!
        have hsh2 := mixedRow_shared_card_two hnob hTm
        have he_in : e ∈ triArcs D T ∩ sharedArcs D F := Finset.mem_inter.mpr ⟨mem_triArcs.mpr hTe, heSh⟩
        obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem he_in, hsh2]; omega :
          0 < ((triArcs D T ∩ sharedArcs D F).erase e).card)
        obtain ⟨hane, ha_int⟩ := Finset.mem_erase.mp ha
        obtain ⟨haT, haSh⟩ := Finset.mem_inter.mp ha_int
        have ha_eq : a = ein := by
          rcases (hc.2.2.2.2.2 a).mp (mem_triArcs.mp haT) with h | h | h
          · exact (hane (Subtype.ext h)).elim
          · have h' : a = eout := Subtype.ext h
            exact (hbel ⟨hadj1, by change eout ∈ sharedArcs D F; rwa [← h']⟩).elim
          · exact Subtype.ext h
        exact ⟨ein, Finset.mem_erase.mpr ⟨hein_ne, mem_triArcs.mpr h2T⟩, by rwa [← ha_eq], hTspec⟩
    · rw [ite_eq_right hTm] at hTspec
      have hTp : T ∈ pureRows D F := by
        have hun := mixed_pure_partition (D := D) (F := F)
        exact (Finset.mem_union.mp (hun.2.symm ▸ hTF)).resolve_left hTm
      have hsh_out : eout ∈ sharedArcs D F := mem_sharedArcs_iff.mpr ((Finset.mem_filter.mp hTp).2 eout (mem_triArcs.mpr h1T))
      have hsh_in : ein ∈ sharedArcs D F := mem_sharedArcs_iff.mpr ((Finset.mem_filter.mp hTp).2 ein (mem_triArcs.mpr h2T))
      rcases hTspec with hb1 | hb2
      · exact ⟨eout, Finset.mem_erase.mpr ⟨heout_ne, mem_triArcs.mpr h1T⟩, hsh_out, hb1⟩
      · exact ⟨ein, Finset.mem_erase.mpr ⟨hein_ne, mem_triArcs.mpr h2T⟩, hsh_in, hb2⟩

/-- **Exact Single-Arc Mark Probability (§6.2):**
For every shared arc `e ∈ sharedArcs D F`, letting `k = arcMult D F e ∈ {2, 3}`,
`h = mixedCount D F e`, and `a` = number of below-prescribing mixed rows on `e`:
`P(e ∈ markedBwdShared D F σ) = singleMarkProb k h a`. -/
private lemma single_arc_mark_prob {D : Digraph V} {F : Finset (DirTri D)}
    (hcap : MultCap D F 3) (hnob : ¬ HasBookRow D F)
    {e : Arc D} (heSh : e ∈ sharedArcs D F) :
    let k := arcMult D F e
    let h := mixedCount D F e
    let a := ((mixedRows D F).filter fun T => triHasArc D T e ∧ isBelowPresc D F e T).card
    (((Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) => e ∈ markedBwdShared D F σ).card : ℚ) /
      (Fintype.card (V ≃ Fin (Fintype.card V)) : ℚ)) = singleMarkProb k h a := by
  intro k h a
  let n := Fintype.card V
  let N := Fintype.card (V ≃ Fin n)
  have hN_pos : (0 : ℚ) < (N : ℚ) := by
    have : Nonempty (V ≃ Fin n) := ⟨Fintype.equivFin V⟩
    exact_mod_cast Fintype.card_pos (α := V ≃ Fin n)
  have hk2 : 2 ≤ k := mem_sharedArcs_iff.mp heSh
  have hk3 : k ≤ 3 := hcap e
  let IncE := F.filter fun T => triHasArc D T e
  let Below := (mixedRows D F).filter fun T => triHasArc D T e ∧ isBelowPresc D F e T
  let Above := (mixedRows D F).filter fun T => triHasArc D T e ∧ ¬ isBelowPresc D F e T
  let Pure := (pureRows D F).filter fun T => triHasArc D T e
  have hBA_disj : Disjoint Below Above := Finset.disjoint_left.mpr fun T h1 h2 =>
    (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2.2
  have hBP_disj : Disjoint Below Pure := Finset.disjoint_left.mpr fun T h1 h2 =>
    Finset.disjoint_left.mp mixed_pure_partition.1 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
  have hAP_disj : Disjoint Above Pure := Finset.disjoint_left.mpr fun T h1 h2 =>
    Finset.disjoint_left.mp mixed_pure_partition.1 (Finset.mem_filter.mp h1).1 (Finset.mem_filter.mp h2).1
  have hMix_eq : Below ∪ Above = (mixedRows D F).filter fun T => triHasArc D T e := by
    ext T; simp only [Below, Above, Finset.mem_union, Finset.mem_filter]
    by_cases hb : isBelowPresc D F e T <;> tauto
  have hInc_eq : Below ∪ Above ∪ Pure = IncE := by
    ext T; simp only [IncE, Pure, Finset.mem_union, hMix_eq, Finset.mem_filter]
    have hp := mixed_pure_partition (D := D) (F := F)
    constructor
    · rintro (⟨hTm, hTe⟩ | ⟨hTp, hTe⟩)
      · exact ⟨(Finset.mem_filter.mp hTm).1, hTe⟩
      · exact ⟨(Finset.mem_filter.mp hTp).1, hTe⟩
    · rintro ⟨hTF, hTe⟩
      rcases Finset.mem_union.mp (hp.2.symm ▸ hTF) with hTm | hTp
      · exact Or.inl ⟨hTm, hTe⟩
      · exact Or.inr ⟨hTp, hTe⟩
  have hcard_h : Below.card + Above.card = h := by
    rw [← Finset.card_union_of_disjoint hBA_disj, hMix_eq]; rfl
  have hcard_k : Below.card + Above.card + Pure.card = k := by
    rw [← Finset.card_union_of_disjoint hBA_disj,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hBP_disj, hAP_disj⟩), hInc_eq]; rfl
  have ha_eq : Below.card = a := rfl
  have ha_le_h : a ≤ h := by omega
  have hh_le_k : h ≤ k := by omega
  -- Enumerate `IncE` in order `Below`, `Above`, `Pure` via `Fin k → DirTri D`.
  let eB := Below.equivFin
  let eA := Above.equivFin
  let eP := Pure.equivFin
  let rowAt (j : Fin k) : DirTri D :=
    if h1 : j.1 < a then (eB.symm ⟨j.1, h1⟩).1
    else if h2 : j.1 < h then (eA.symm ⟨j.1 - a, by omega⟩).1
    else (eP.symm ⟨j.1 - h, by omega⟩).1
  have hrowAt_spec : ∀ j : Fin k,
      rowAt j ∈ IncE ∧
      (j.1 < a → rowAt j ∈ Below) ∧
      (a ≤ j.1 → j.1 < h → rowAt j ∈ Above) ∧
      (h ≤ j.1 → rowAt j ∈ Pure) := by
    intro j
    dsimp only [rowAt]
    by_cases h1 : j.1 < a
    · rw [dite_eq_left h1]
      have hm := (eB.symm ⟨j.1, h1⟩).2
      exact ⟨hInc_eq ▸ Finset.mem_union_left _ (Finset.mem_union_left _ hm),
        fun _ => hm, fun h' _ => by omega, fun h' => by omega⟩
    · rw [dite_eq_right h1]
      by_cases h2 : j.1 < h
      · rw [dite_eq_left h2]
        have hm := (eA.symm ⟨j.1 - a, by omega⟩).2
        exact ⟨hInc_eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ hm),
          fun h' => by omega, fun _ _ => hm, fun h' => by omega⟩
      · rw [dite_eq_right h2]
        have hm := (eP.symm ⟨j.1 - h, by omega⟩).2
        exact ⟨hInc_eq ▸ Finset.mem_union_right _ hm,
          fun h' => by omega, fun _ h' => by omega, fun _ => hm⟩
  have hrowAt_inj : Function.Injective rowAt := by
    intro j₁ j₂ heq
    have s1 := hrowAt_spec j₁
    have s2 := hrowAt_spec j₂
    by_cases h1a : j₁.1 < a <;> by_cases h2a : j₂.1 < a
    · dsimp only [rowAt] at heq; rw [dite_eq_left h1a, dite_eq_left h2a] at heq
      have := congrArg Fin.val (eB.symm.injective (Subtype.ext heq)); exact Fin.ext this
    · exfalso
      by_cases h2h : j₂.1 < h
      · exact Finset.disjoint_left.mp hBA_disj (s1.2.1 h1a) (heq ▸ s2.2.2.1 (not_lt.mp h2a) h2h)
      · exact Finset.disjoint_left.mp hBP_disj (s1.2.1 h1a) (heq ▸ s2.2.2.2 (not_lt.mp h2h))
    · exfalso
      by_cases h1h : j₁.1 < h
      · exact Finset.disjoint_left.mp hBA_disj (heq.symm ▸ s2.2.1 h2a) (s1.2.2.1 (not_lt.mp h1a) h1h)
      · exact Finset.disjoint_left.mp hBP_disj (heq.symm ▸ s2.2.1 h2a) (s1.2.2.2 (not_lt.mp h1h))
    · by_cases h1h : j₁.1 < h <;> by_cases h2h : j₂.1 < h
      · dsimp only [rowAt] at heq; rw [dite_eq_right h1a, dite_eq_left h1h, dite_eq_right h2a, dite_eq_left h2h] at heq
        have := congrArg Fin.val (eA.symm.injective (Subtype.ext heq)); dsimp only at this
        exact Fin.ext (by omega)
      · exfalso; exact Finset.disjoint_left.mp hAP_disj (s1.2.2.1 (not_lt.mp h1a) h1h) (heq ▸ s2.2.2.2 (not_lt.mp h2h))
      · exfalso; exact Finset.disjoint_left.mp hAP_disj (heq.symm ▸ s2.2.2.1 (not_lt.mp h2a) h2h) (s1.2.2.2 (not_lt.mp h1h))
      · dsimp only [rowAt] at heq; rw [dite_eq_right h1a, dite_eq_right h1h, dite_eq_right h2a, dite_eq_right h2h] at heq
        have := congrArg Fin.val (eP.symm.injective (Subtype.ext heq)); dsimp only at this
        exact Fin.ext (by omega)
  have hrowAt_surj : ∀ T ∈ IncE, ∃ j : Fin k, rowAt j = T := by
    intro T hT
    have hcard_img : (Finset.univ.image rowAt).card = IncE.card := by
      rw [Finset.card_image_of_injective _ hrowAt_inj, Finset.card_univ, Fintype.card_fin]; rfl
    have heq_img : Finset.univ.image rowAt = IncE :=
      Finset.eq_of_subset_of_card_le (fun _ h => by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp h; exact (hrowAt_spec j).1) (le_of_eq hcard_img.symm)
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (heq_img.symm ▸ hT)
    exact ⟨j, hj⟩
  -- Build injective `v : Fin (2 + k) → V`: `v 0 = e.1.2`, `v 1 = e.1.1`, `v (2 + j) = thirdVertOfArc (rowAt j) e`.
  let v : Fin (2 + k) → V := fun x =>
    if hx : x.1 = 0 then e.1.2
    else if hx1 : x.1 = 1 then e.1.1
    else thirdVertOfArc (rowAt ⟨x.1 - 2, by omega⟩) e
  have hv_inj : Function.Injective v := by
    intro x y heq
    have hne_ep : e.1.1 ≠ e.1.2 := fun h => D.loopless _ (h ▸ e.2)
    have hthird_ne : ∀ j : Fin k, thirdVertOfArc (rowAt j) e ≠ e.1.2 ∧ thirdVertOfArc (rowAt j) e ≠ e.1.1 := by
      intro j
      have hc := thirdVertOfArc_cyclic (Finset.mem_filter.mp (hrowAt_spec j).1).2
      exact ⟨hc.2.1.symm, hc.2.2.1⟩
    dsimp only [v] at heq
    by_cases hx0 : x.1 = 0 <;> by_cases hy0 : y.1 = 0
    · exact Fin.ext (by omega)
    · rw [dite_eq_left hx0, dite_eq_right hy0] at heq
      by_cases hy1 : y.1 = 1
      · rw [dite_eq_left hy1] at heq; exact (hne_ep heq.symm).elim
      · rw [dite_eq_right hy1] at heq; exact ((hthird_ne _).1 heq.symm).elim
    · rw [dite_eq_right hx0, dite_eq_left hy0] at heq
      by_cases hx1 : x.1 = 1
      · rw [dite_eq_left hx1] at heq; exact (hne_ep heq).elim
      · rw [dite_eq_right hx1] at heq; exact ((hthird_ne _).1 heq).elim
    · rw [dite_eq_right hx0, dite_eq_right hy0] at heq
      by_cases hx1 : x.1 = 1 <;> by_cases hy1 : y.1 = 1
      · exact Fin.ext (by omega)
      · rw [dite_eq_left hx1, dite_eq_right hy1] at heq; exact ((hthird_ne _).2 heq.symm).elim
      · rw [dite_eq_right hx1, dite_eq_left hy1] at heq; exact ((hthird_ne _).2 heq).elim
      · rw [dite_eq_right hx1, dite_eq_right hy1] at heq
        have ht := thirdVertOfArc_injOn
          (Finset.mem_filter.mp (hrowAt_spec ⟨x.1 - 2, by omega⟩).1).2
          (Finset.mem_filter.mp (hrowAt_spec ⟨y.1 - 2, by omega⟩).1).2 heq
        have hj := congrArg Fin.val (hrowAt_inj ht); dsimp only at hj
        exact Fin.ext (by omega)
  -- Express `e ∈ markedBwdShared D F σ` via relative order `r` and `gapOf 2 k r`.
  let Q (r : Equiv.Perm (Fin (2 + k))) : Prop :=
    (∀ i₁ i₂ : Fin 2, i₁ < i₂ → r (Fin.castAdd k i₁) < r (Fin.castAdd k i₂)) ∧
    singleAllowed k h a (gapOf 2 k r)
  have hE_iff : ∀ (σ : V ≃ Fin n) (r : Equiv.Perm (Fin (2 + k))),
      (∀ i j : Fin (2 + k), σ (v i) < σ (v j) ↔ r i < r j) →
      (σ ∈ Finset.univ.filter (fun σ : V ≃ Fin n => e ∈ markedBwdShared D F σ) ↔ Q r) := by
    intro σ r hr
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ σ), mem_markedBwdShared_iff hnob heSh σ]
    have hv0 : v (Fin.castAdd k 0) = e.1.2 := rfl
    have hv1 : v (Fin.castAdd k 1) = e.1.1 := rfl
    have hvn : ∀ j : Fin k, v (Fin.natAdd 2 j) = thirdVertOfArc (rowAt j) e := fun j => by
      dsimp only [v, Fin.natAdd]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; simp
    have h01 : σ e.1.2 < σ e.1.1 ↔ ∀ i₁ i₂ : Fin 2, i₁ < i₂ → r (Fin.castAdd k i₁) < r (Fin.castAdd k i₂) := by
      constructor
      · intro hlt i₁ i₂ hi
        fin_cases i₁ <;> fin_cases i₂ <;> simp at hi
        exact (hr (Fin.castAdd k 0) (Fin.castAdd k 1)).mp (by simpa [hv0, hv1] using hlt)
      · intro hm
        have := hm 0 1 (by decide)
        simpa [hv0, hv1] using (hr (Fin.castAdd k 0) (Fin.castAdd k 1)).mpr this
    constructor
    · rintro ⟨hlt, hall⟩
      have hm := h01.mp hlt
      refine ⟨hm, fun j hj => ?_, fun j hja hjh => ?_, fun j hjh => ?_⟩
      · have hB := (hrowAt_spec j).2.1 hj
        have hT := hall (rowAt j) (Finset.mem_filter.mp (hrowAt_spec j).1).1
          (Finset.mem_filter.mp (hrowAt_spec j).1).2
        rw [ite_eq_left (Finset.mem_filter.mp hB).1, ite_eq_left (Finset.mem_filter.mp hB).2.2] at hT
        have hlt_r : r (Fin.natAdd 2 j) < r (Fin.castAdd k 0) :=
          (hr _ _).mp (by simpa [hvn j, hv0] using hT)
        have hle : (gapOf 2 k r j).1 ≤ 0 := (gapOf_lt_iff 2 k r hm j 0).2.mp hlt_r
        exact Fin.ext (by change (gapOf 2 k r j).1 = 0; omega)
      · have hA := (hrowAt_spec j).2.2.1 hja hjh
        have hT := hall (rowAt j) (Finset.mem_filter.mp (hrowAt_spec j).1).1
          (Finset.mem_filter.mp (hrowAt_spec j).1).2
        rw [ite_eq_left (Finset.mem_filter.mp hA).1, ite_eq_right (Finset.mem_filter.mp hA).2.2] at hT
        have hlt_r : r (Fin.castAdd k 1) < r (Fin.natAdd 2 j) :=
          (hr _ _).mp (by simpa [hvn j, hv1] using hT)
        have hgt : 1 < (gapOf 2 k r j).1 := (gapOf_lt_iff 2 k r hm j 1).1.mp hlt_r
        have hlt3 := (gapOf 2 k r j).2
        exact Fin.ext (by change (gapOf 2 k r j).1 = 2; omega)
      · have hP := (hrowAt_spec j).2.2.2 hjh
        have hT := hall (rowAt j) (Finset.mem_filter.mp (hrowAt_spec j).1).1
          (Finset.mem_filter.mp (hrowAt_spec j).1).2
        have hnm : rowAt j ∉ mixedRows D F :=
          Finset.disjoint_right.mp mixed_pure_partition.1 (Finset.mem_filter.mp hP).1
        rw [ite_eq_right hnm] at hT
        rcases hT with hb1 | hb2
        · left
          have hlt_r : r (Fin.natAdd 2 j) < r (Fin.castAdd k 0) :=
            (hr _ _).mp (by simpa [hvn j, hv0] using hb1)
          have hle : (gapOf 2 k r j).1 ≤ 0 := (gapOf_lt_iff 2 k r hm j 0).2.mp hlt_r
          exact Fin.ext (by change (gapOf 2 k r j).1 = 0; omega)
        · right
          have hlt_r : r (Fin.castAdd k 1) < r (Fin.natAdd 2 j) :=
            (hr _ _).mp (by simpa [hvn j, hv1] using hb2)
          have hgt : 1 < (gapOf 2 k r j).1 := (gapOf_lt_iff 2 k r hm j 1).1.mp hlt_r
          have hlt3 := (gapOf 2 k r j).2
          exact Fin.ext (by change (gapOf 2 k r j).1 = 2; omega)
    · rintro ⟨hm, h1, h2, h3⟩
      refine ⟨h01.mpr hm, fun T hTF hTe => ?_⟩
      obtain ⟨j, rfl⟩ := hrowAt_surj T (Finset.mem_filter.mpr ⟨hTF, hTe⟩)
      by_cases hj1 : j.1 < a
      · have hB := (hrowAt_spec j).2.1 hj1
        rw [ite_eq_left (Finset.mem_filter.mp hB).1, ite_eq_left (Finset.mem_filter.mp hB).2.2]
        have hg0 := h1 j hj1
        have hlt_r := (gapOf_lt_iff 2 k r hm j 0).2.mpr (by rw [hg0]; decide)
        simpa [hvn j, hv0] using (hr _ _).mpr hlt_r
      · by_cases hj2 : j.1 < h
        · have hA := (hrowAt_spec j).2.2.1 (not_lt.mp hj1) hj2
          rw [ite_eq_left (Finset.mem_filter.mp hA).1, ite_eq_right (Finset.mem_filter.mp hA).2.2]
          have hg2 := h2 j (not_lt.mp hj1) hj2
          have hlt_r := (gapOf_lt_iff 2 k r hm j 1).1.mpr (by rw [hg2]; decide)
          simpa [hvn j, hv1] using (hr _ _).mpr hlt_r
        · have hP := (hrowAt_spec j).2.2.2 (not_lt.mp hj2)
          have hnm : rowAt j ∉ mixedRows D F :=
            Finset.disjoint_right.mp mixed_pure_partition.1 (Finset.mem_filter.mp hP).1
          rw [ite_eq_right hnm]
          rcases h3 j (not_lt.mp hj2) with hg0 | hg2
          · left
            have hlt_r := (gapOf_lt_iff 2 k r hm j 0).2.mpr (by rw [hg0]; decide)
            simpa [hvn j, hv0] using (hr _ _).mpr hlt_r
          · right
            have hlt_r := (gapOf_lt_iff 2 k r hm j 1).1.mpr (by rw [hg2]; decide)
            simpa [hvn j, hv1] using (hr _ _).mpr hlt_r
  have hrel := card_equiv_of_relOrder v hv_inj Q _ hE_iff
  have hrel' : (2 + k).factorial *
      (Finset.univ.filter fun σ : V ≃ Fin n => e ∈ markedBwdShared D F σ).card =
      (∑ g ∈ (Finset.univ : Finset (Fin k → Fin 3)).filter (singleAllowed k h a), gapFactWeight 2 k g) * N := by
    rw [hrel]
    congr 1
    refine Eq.trans ?_ ((card_perm_gapAssign 2 k (singleAllowed k h a)).trans ?_)
    · congr 1; ext r; simp [Q]
    · exact Finset.sum_congr (by ext g; simp) fun _ _ => rfl
  -- Evaluate the gap sum via `singleGapWeight2_formula` / `singleGapWeight3_formula`!
  have hform_gen : ∀ k' : ℕ, 2 ≤ k' → k' ≤ 3 → h ≤ k' →
      (h + 1).factorial * (k' + 2) *
        (∑ g ∈ (Finset.univ : Finset (Fin k' → Fin 3)).filter (singleAllowed k' h a), gapFactWeight 2 k' g) =
        a.factorial * (h - a).factorial * (2 + k').factorial := by
    intro k' hk2' hk3' hh'
    interval_cases k'
    · rw [sum_single_eq2]
      exact singleGapWeight2_formula ⟨h, by omega⟩ ⟨a, by omega⟩ ha_le_h
    · rw [sum_single_eq3]
      exact singleGapWeight3_formula ⟨h, by omega⟩ ⟨a, by omega⟩ ha_le_h
  have hform := hform_gen k hk2 hk3 hh_le_k
  have hfact_pos : 0 < (2 + k).factorial := Nat.factorial_pos _
  have htot_eq : (h + 1).factorial * (k + 2) *
      (Finset.univ.filter fun σ : V ≃ Fin n => e ∈ markedBwdShared D F σ).card =
      a.factorial * (h - a).factorial * N := by
    apply Nat.eq_of_mul_eq_mul_left hfact_pos
    calc (2 + k).factorial * ((h + 1).factorial * (k + 2) *
            (Finset.univ.filter fun σ : V ≃ Fin n => e ∈ markedBwdShared D F σ).card)
        = (h + 1).factorial * (k + 2) * ((2 + k).factorial *
            (Finset.univ.filter fun σ : V ≃ Fin n => e ∈ markedBwdShared D F σ).card) := by ring
      _ = (h + 1).factorial * (k + 2) *
            ((∑ g ∈ (Finset.univ : Finset (Fin k → Fin 3)).filter (singleAllowed k h a),
              gapFactWeight 2 k g) * N) := by rw [hrel']
      _ = ((h + 1).factorial * (k + 2) *
            (∑ g ∈ (Finset.univ : Finset (Fin k → Fin 3)).filter (singleAllowed k h a),
              gapFactWeight 2 k g)) * N := by ring
      _ = (a.factorial * (h - a).factorial * (2 + k).factorial) * N := by rw [hform]
      _ = (2 + k).factorial * (a.factorial * (h - a).factorial * N) := by ring
  have hq_eq : (((h + 1).factorial * (k + 2) : ℕ) : ℚ) *
      ((Finset.univ.filter fun σ : V ≃ Fin n => e ∈ markedBwdShared D F σ).card : ℚ) =
      ((a.factorial * (h - a).factorial : ℕ) : ℚ) * (N : ℚ) := by exact_mod_cast htot_eq
  have hd_pos : (0 : ℚ) < (((h + 1).factorial * (k + 2) : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_pos (Nat.factorial_pos _) (by omega)
  dsimp only [singleMarkProb]
  rw [div_eq_div_iff (ne_of_gt hN_pos) (ne_of_gt hd_pos)]
  linarith

/-- Restriction code `Fin 3` for arc `e` when `e` lies in pure row `T`:
`0` if `mixedCount D F e ≠ 1`, `1` if the unique mixed row prescribes below, `2` if above. -/
noncomputable def arcResCode (D : Digraph V) (F : Finset (DirTri D)) (T : DirTri D) (e : Arc D) : Fin 3 :=
  if T ∈ pureRows D F ∧ mixedCount D F e = 1 then
    if ∃ M ∈ mixedRows D F, triHasArc D M e ∧ isBelowPresc D F e M then 1 else 2
  else 0

/-- **Two-Arc Joint Mark Probability Upper Bound (§6.2):**
For any row `T ∈ F` and consecutive shared arcs `e₁ = (y, x)` and `e₂ = (z, y)` of `T`
(so `e₁.1.1 = e₂.1.2`),
`P(e₁ ∈ marked ∧ e₂ ∈ marked) ≤ (1 - redPct1 (arcResCode T e₁) / 100 - redPct2 (arcResCode T e₂) / 100) * jointProb k₁ k₂`. -/
private lemma two_arc_joint_mark_bound {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hcap : MultCap D F 3) (hnob : ¬ HasBookRow D F)
    {T : DirTri D} (hTF : T ∈ F) {e₁ e₂ : Arc D}
    (he1T : triHasArc D T e₁) (he2T : triHasArc D T e₂)
    (he1Sh : e₁ ∈ sharedArcs D F) (he2Sh : e₂ ∈ sharedArcs D F)
    (hseq : e₂.1.2 = e₁.1.1) :
    (((Finset.univ.filter fun σ : V ≃ Fin (Fintype.card V) =>
        e₁ ∈ markedBwdShared D F σ ∧ e₂ ∈ markedBwdShared D F σ).card : ℚ) /
      (Fintype.card (V ≃ Fin (Fintype.card V)) : ℚ)) ≤
    (1 - (redPct1 (arcResCode D F T e₁) : ℚ) / 100 - (redPct2 (arcResCode D F T e₂) : ℚ) / 100) *
      jointProb (arcMult D F e₁) (arcMult D F e₂) := by
  let n := Fintype.card V
  let N := Fintype.card (V ≃ Fin n)
  have hN_pos : (0 : ℚ) < (N : ℚ) := by
    have : Nonempty (V ≃ Fin n) := ⟨Fintype.equivFin V⟩
    exact_mod_cast Fintype.card_pos (α := V ≃ Fin n)
  let k := arcMult D F e₁
  let l := arcMult D F e₂
  have hk2 : 2 ≤ k := mem_sharedArcs_iff.mp he1Sh
  have hk3 : k ≤ 3 := hcap e₁
  have hl2 : 2 ≤ l := mem_sharedArcs_iff.mp he2Sh
  have hl3 : l ≤ 3 := hcap e₂
  let x := e₁.1.2
  let y := e₁.1.1
  let z := e₂.1.1
  have hxy : y ≠ x := fun h => D.loopless _ (by have := e₁.2; change D.adj y x at this; rwa [h] at this)
  have hyz : z ≠ y := fun h => D.loopless _ (by have := e₂.2; rw [hseq] at this; change D.adj z y at this; rwa [h] at this)
  have hne12 : e₁ ≠ e₂ := fun h => hyz (congrArg (fun a : Arc D => a.1.1) h.symm)
  have hzx : x ≠ z := by
    rcases dirTri_two_arcs_meet hne12.symm he2T he1T with ⟨hth, _, _⟩ | ⟨hth, _, _⟩
    · exact fun h => D.loopless _ (by change D.adj x z at hth; rwa [h] at hth)
    · exact (D.loopless _ (hseq ▸ hth)).elim
  have hz_third1 : thirdVertOfArc T e₁ = z := by
    have hc1 := thirdVertOfArc_cyclic he1T
    rcases (hc1.2.2.2.2.2 e₂).mp he2T with h | h | h
    · exact (hne12 (Subtype.ext h.symm)).elim
    · exact (hc1.2.2.1 ((congrArg Prod.snd h).symm.trans hseq)).elim
    · exact (congrArg Prod.fst h).symm
  have hx_third2 : thirdVertOfArc T e₂ = x := by
    have hc2 := thirdVertOfArc_cyclic he2T
    rcases (hc2.2.2.2.2.2 e₁).mp he1T with h | h | h
    · exact (hne12 (Subtype.ext h)).elim
    · exact (congrArg Prod.snd h).symm
    · exact (hc2.2.1 (hseq.trans (congrArg Prod.fst h))).elim
  -- Extra rows on `e₁` (excluding `T`) and `e₂` (excluding `T`).
  let R1 := (F.filter fun R => triHasArc D R e₁).erase T
  let R2 := (F.filter fun R => triHasArc D R e₂).erase T
  have hR1_card : R1.card = k - 1 :=
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hTF, he1T⟩)
  have hR2_card : R2.card = l - 1 :=
    Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hTF, he2T⟩)
  let ra := arcResCode D F T e₁
  let rb := arcResCode D F T e₂
  -- Helper: order any nonempty set `S` of cardinality `m ≥ 1` placing a distinguished element (if any) at index `0`.
  have hex_enum : ∀ (S : Finset (DirTri D)) (m : ℕ) (hm : S.card = m) (hm1 : 1 ≤ m)
      (P : DirTri D → Prop),
      ∃ f : Fin m → DirTri D, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
        (∀ R ∈ S, ∃ i, f i = R) ∧
        ((∃ R ∈ S, P R) → P (f ⟨0, by omega⟩)) := by
    intro S m hm hm1 P
    by_cases hex : ∃ R ∈ S, P R
    · obtain ⟨R₀, hR₀S, hR₀P⟩ := hex
      let S' := S.erase R₀
      have hS'_card : S'.card = m - 1 := by rw [Finset.card_erase_of_mem hR₀S, hm]
      let eS' := S'.equivFin
      let f : Fin m → DirTri D := fun i =>
        if hi : i.1 = 0 then R₀ else (eS'.symm ⟨i.1 - 1, by omega⟩).1
      have hf_mem : ∀ i : Fin m, f i ∈ S := fun i => by
        dsimp only [f]; split_ifs
        · exact hR₀S
        · exact Finset.mem_of_mem_erase (eS'.symm _).2
      have hf_inj : Function.Injective f := fun i j heq => by
        dsimp only [f] at heq
        by_cases hi : i.1 = 0 <;> by_cases hj : j.1 = 0
        · exact Fin.ext (by omega)
        · rw [dite_eq_left hi, dite_eq_right hj] at heq
          exact ((Finset.mem_erase.mp (eS'.symm _).2).1 heq.symm).elim
        · rw [dite_eq_right hi, dite_eq_left hj] at heq
          exact ((Finset.mem_erase.mp (eS'.symm _).2).1 heq).elim
        · rw [dite_eq_right hi, dite_eq_right hj] at heq
          have := congrArg Fin.val (eS'.symm.injective (Subtype.ext heq))
          dsimp only at this; exact Fin.ext (by omega)
      have hf_surj : ∀ R ∈ S, ∃ i : Fin m, f i = R := fun R hRS => by
        by_cases hR : R = R₀
        · exact ⟨⟨0, by omega⟩, by simp [f, hR]⟩
        · let idx := eS' ⟨R, Finset.mem_erase.mpr ⟨hR, hRS⟩⟩
          refine ⟨⟨idx.1 + 1, by omega⟩, ?_⟩
          dsimp only [f]; rw [dite_eq_right (by omega)]
          have : (⟨idx.1 + 1 - 1, by omega⟩ : Fin S'.card) = idx := Fin.ext (by dsimp only; omega)
          rw [this, eS'.symm_apply_apply]
      exact ⟨f, hf_inj, hf_mem, hf_surj, fun _ => by simp [f, hR₀P]⟩
    · let eS := S.equivFin
      let f : Fin m → DirTri D := fun i => (eS.symm ⟨i.1, by omega⟩).1
      refine ⟨f, fun i j heq => by
          have := congrArg Fin.val (eS.symm.injective (Subtype.ext heq)); exact Fin.ext this,
        fun i => (eS.symm _).2,
        fun R hRS => ⟨⟨(eS ⟨R, hRS⟩).1, by omega⟩, by
          dsimp only [f]; have : (⟨(eS ⟨R, hRS⟩).1, (eS ⟨R, hRS⟩).2⟩ : Fin S.card) = eS ⟨R, hRS⟩ := Fin.ext rfl
          rw [this, eS.symm_apply_apply]⟩,
        fun h => (hex h).elim⟩
  obtain ⟨f1, hf1_inj, hf1_mem, _, hf1_mix⟩ := hex_enum R1 (k - 1) hR1_card (by omega) (fun R => R ∈ mixedRows D F)
  obtain ⟨f2, hf2_inj, hf2_mem, _, hf2_mix⟩ := hex_enum R2 (l - 1) hR2_card (by omega) (fun R => R ∈ mixedRows D F)
  let q := (k - 1) + (l - 1)
  let v : Fin (3 + q) → V := fun i =>
    if h0 : i.1 = 0 then x
    else if h1 : i.1 = 1 then y
    else if h2 : i.1 = 2 then z
    else if h3 : i.1 - 3 < k - 1 then thirdVertOfArc (f1 ⟨i.1 - 3, h3⟩) e₁
    else thirdVertOfArc (f2 ⟨i.1 - 3 - (k - 1), by omega⟩) e₂
  -- Prove `v` is injective (using `D.IsOriented` to separate `U₁` and `U₂`!).
  have hU1_ne : ∀ i : Fin (k - 1),
      let w := thirdVertOfArc (f1 i) e₁
      w ≠ x ∧ w ≠ y ∧ w ≠ z := by
    intro i
    have hmem := hf1_mem i
    obtain ⟨hneT, hfiF⟩ := Finset.mem_erase.mp hmem
    have hfi_e1 := (Finset.mem_filter.mp hfiF).2
    have hc := thirdVertOfArc_cyclic hfi_e1
    refine ⟨hc.2.1.symm, hc.2.2.1, fun hz => hneT (thirdVertOfArc_injOn hfi_e1 he1T (hz.trans hz_third1.symm))⟩
  have hU2_ne : ∀ i : Fin (l - 1),
      let w := thirdVertOfArc (f2 i) e₂
      w ≠ x ∧ w ≠ y ∧ w ≠ z := by
    intro i
    have hmem := hf2_mem i
    obtain ⟨hneT, hfiF⟩ := Finset.mem_erase.mp hmem
    have hfi_e2 := (Finset.mem_filter.mp hfiF).2
    have hc := thirdVertOfArc_cyclic hfi_e2
    refine ⟨fun hx => hneT (thirdVertOfArc_injOn hfi_e2 he2T (hx.trans hx_third2.symm)),
      by simpa [y, ← hseq] using hc.2.1.symm, hc.2.2.1⟩
  have hU12_disj : ∀ (i : Fin (k - 1)) (j : Fin (l - 1)),
      thirdVertOfArc (f1 i) e₁ ≠ thirdVertOfArc (f2 j) e₂ := by
    intro i j heq
    have h1 := (Finset.mem_filter.mp (Finset.mem_erase.mp (hf1_mem i)).2).2
    have h2 := (Finset.mem_filter.mp (Finset.mem_erase.mp (hf2_mem j)).2).2
    obtain ⟨hadj_wy, _⟩ := (thirdVertOfArc_cyclic h1).2.2.2.2.1
    obtain ⟨hadj_yw, _⟩ := (thirdVertOfArc_cyclic h2).2.2.2.1
    rw [hseq, ← heq] at hadj_yw
    exact hOr _ _ hadj_wy hadj_yw
  have hv_inj : Function.Injective v := by
    intro a b heq
    dsimp only [v] at heq
    by_cases ha0 : a.1 = 0 <;> by_cases hb0 : b.1 = 0
    · exact Fin.ext (by omega)
    · rw [dite_eq_left ha0, dite_eq_right hb0] at heq
      by_cases hb1 : b.1 = 1
      · rw [dite_eq_left hb1] at heq; exact (hxy heq.symm).elim
      · rw [dite_eq_right hb1] at heq
        by_cases hb2 : b.1 = 2
        · rw [dite_eq_left hb2] at heq; exact (hzx heq).elim
        · rw [dite_eq_right hb2] at heq
          by_cases hb3 : b.1 - 3 < k - 1
          · rw [dite_eq_left hb3] at heq; exact ((hU1_ne _).1 heq.symm).elim
          · rw [dite_eq_right hb3] at heq; exact ((hU2_ne _).1 heq.symm).elim
    · rw [dite_eq_right ha0, dite_eq_left hb0] at heq
      by_cases ha1 : a.1 = 1
      · rw [dite_eq_left ha1] at heq; exact (hxy heq).elim
      · rw [dite_eq_right ha1] at heq
        by_cases ha2 : a.1 = 2
        · rw [dite_eq_left ha2] at heq; exact (hzx heq.symm).elim
        · rw [dite_eq_right ha2] at heq
          by_cases ha3 : a.1 - 3 < k - 1
          · rw [dite_eq_left ha3] at heq; exact ((hU1_ne _).1 heq).elim
          · rw [dite_eq_right ha3] at heq; exact ((hU2_ne _).1 heq).elim
    · rw [dite_eq_right ha0, dite_eq_right hb0] at heq
      by_cases ha1 : a.1 = 1 <;> by_cases hb1 : b.1 = 1
      · exact Fin.ext (by omega)
      · rw [dite_eq_left ha1, dite_eq_right hb1] at heq
        by_cases hb2 : b.1 = 2
        · rw [dite_eq_left hb2] at heq; exact (hyz heq.symm).elim
        · rw [dite_eq_right hb2] at heq
          by_cases hb3 : b.1 - 3 < k - 1
          · rw [dite_eq_left hb3] at heq; exact ((hU1_ne _).2.1 heq.symm).elim
          · rw [dite_eq_right hb3] at heq; exact ((hU2_ne _).2.1 heq.symm).elim
      · rw [dite_eq_right ha1, dite_eq_left hb1] at heq
        by_cases ha2 : a.1 = 2
        · rw [dite_eq_left ha2] at heq; exact (hyz heq).elim
        · rw [dite_eq_right ha2] at heq
          by_cases ha3 : a.1 - 3 < k - 1
          · rw [dite_eq_left ha3] at heq; exact ((hU1_ne _).2.1 heq).elim
          · rw [dite_eq_right ha3] at heq; exact ((hU2_ne _).2.1 heq).elim
      · rw [dite_eq_right ha1, dite_eq_right hb1] at heq
        by_cases ha2 : a.1 = 2 <;> by_cases hb2 : b.1 = 2
        · exact Fin.ext (by omega)
        · rw [dite_eq_left ha2, dite_eq_right hb2] at heq
          by_cases hb3 : b.1 - 3 < k - 1
          · rw [dite_eq_left hb3] at heq; exact ((hU1_ne _).2.2 heq.symm).elim
          · rw [dite_eq_right hb3] at heq; exact ((hU2_ne _).2.2 heq.symm).elim
        · rw [dite_eq_right ha2, dite_eq_left hb2] at heq
          by_cases ha3 : a.1 - 3 < k - 1
          · rw [dite_eq_left ha3] at heq; exact ((hU1_ne _).2.2 heq).elim
          · rw [dite_eq_right ha3] at heq; exact ((hU2_ne _).2.2 heq).elim
        · rw [dite_eq_right ha2, dite_eq_right hb2] at heq
          by_cases ha3 : a.1 - 3 < k - 1 <;> by_cases hb3 : b.1 - 3 < k - 1
          · rw [dite_eq_left ha3, dite_eq_left hb3] at heq
            have hteq := thirdVertOfArc_injOn
              (Finset.mem_filter.mp (Finset.mem_erase.mp (hf1_mem _)).2).2
              (Finset.mem_filter.mp (Finset.mem_erase.mp (hf1_mem _)).2).2 heq
            have hi := congrArg Fin.val (hf1_inj hteq); dsimp only at hi
            exact Fin.ext (by omega)
          · rw [dite_eq_left ha3, dite_eq_right hb3] at heq; exact (hU12_disj _ _ heq).elim
          · rw [dite_eq_right ha3, dite_eq_left hb3] at heq; exact (hU12_disj _ _ heq.symm).elim
          · rw [dite_eq_right ha3, dite_eq_right hb3] at heq
            have hteq := thirdVertOfArc_injOn
              (Finset.mem_filter.mp (Finset.mem_erase.mp (hf2_mem _)).2).2
              (Finset.mem_filter.mp (Finset.mem_erase.mp (hf2_mem _)).2).2 heq
            have hi := congrArg Fin.val (hf2_inj hteq); dsimp only at hi
            exact Fin.ext (by omega)
  -- Define the superset event `SupE` matching `jointAllowed k l ra rb`.
  let Q (r : Equiv.Perm (Fin (3 + q))) : Prop :=
    (∀ i₁ i₂ : Fin 3, i₁ < i₂ → r (Fin.castAdd q i₁) < r (Fin.castAdd q i₂)) ∧
    jointAllowed k l ra rb (gapOf 3 q r)
  let SupE : Finset (V ≃ Fin n) := Finset.univ.filter fun σ =>
    σ x < σ y ∧ σ y < σ z ∧
    (∀ i : Fin (k - 1), σ (thirdVertOfArc (f1 i) e₁) < σ x ∨ σ y < σ (thirdVertOfArc (f1 i) e₁)) ∧
    (∀ j : Fin (l - 1), σ (thirdVertOfArc (f2 j) e₂) < σ y ∨ σ z < σ (thirdVertOfArc (f2 j) e₂)) ∧
    (ra = 1 → σ (thirdVertOfArc (f1 ⟨0, by omega⟩) e₁) < σ x) ∧
    (ra = 2 → σ y < σ (thirdVertOfArc (f1 ⟨0, by omega⟩) e₁)) ∧
    (rb = 1 → σ (thirdVertOfArc (f2 ⟨0, by omega⟩) e₂) < σ y) ∧
    (rb = 2 → σ z < σ (thirdVertOfArc (f2 ⟨0, by omega⟩) e₂))
  -- 1. Show `{σ | e₁ ∈ marked ∧ e₂ ∈ marked} ⊆ SupE`.
  have hsub : (Finset.univ.filter fun σ : V ≃ Fin n =>
      e₁ ∈ markedBwdShared D F σ ∧ e₂ ∈ markedBwdShared D F σ) ⊆ SupE := by
    intro σ hσ
    obtain ⟨hm1, hm2⟩ := (Finset.mem_filter.mp hσ).2
    have h1 := (mem_markedBwdShared_iff hnob he1Sh σ).mp hm1
    have h2 := (mem_markedBwdShared_iff hnob he2Sh σ).mp hm2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.1, by simpa [y, z, ← hseq] using h2.1,
      fun i => ?_, fun j => ?_, fun hra1 => ?_, fun hra2 => ?_, fun hrb1 => ?_, fun hrb2 => ?_⟩
    · have hm := Finset.mem_filter.mp (Finset.mem_erase.mp (hf1_mem i)).2
      have hspec := h1.2 (f1 i) hm.1 hm.2
      by_cases hmx : f1 i ∈ mixedRows D F
      · rw [ite_eq_left hmx] at hspec; by_cases hb : isBelowPresc D F e₁ (f1 i)
        · rw [ite_eq_left hb] at hspec; exact Or.inl hspec
        · rw [ite_eq_right hb] at hspec; exact Or.inr hspec
      · rw [ite_eq_right hmx] at hspec; exact hspec
    · have hm := Finset.mem_filter.mp (Finset.mem_erase.mp (hf2_mem j)).2
      have hspec := h2.2 (f2 j) hm.1 hm.2
      by_cases hmx : f2 j ∈ mixedRows D F
      · rw [ite_eq_left hmx] at hspec; by_cases hb : isBelowPresc D F e₂ (f2 j)
        · rw [ite_eq_left hb] at hspec; exact Or.inl (by simpa [y, ← hseq] using hspec)
        · rw [ite_eq_right hb] at hspec; exact Or.inr hspec
      · rw [ite_eq_right hmx] at hspec; simpa [y, z, ← hseq] using hspec
    · -- `ra = 1`: `T ∈ pureRows`, `mixedCount e₁ = 1`, unique mixed row on `e₁` is `f1 0` and prescribes below `x`.
      have hra_cond : T ∈ pureRows D F ∧ mixedCount D F e₁ = 1 ∧
          ∃ M ∈ mixedRows D F, triHasArc D M e₁ ∧ isBelowPresc D F e₁ M := by
        dsimp only [ra, arcResCode] at hra1
        split_ifs at hra1 with hcond hbel
        · exact ⟨hcond.1, hcond.2, hbel⟩
        · exact absurd hra1 (by decide)
        · exact absurd hra1 (by decide)
      obtain ⟨hTp, hm1c, M, hMm, hMe1, hMbel⟩ := hra_cond
      have hMT : M ≠ T := fun heq => Finset.disjoint_left.mp mixed_pure_partition.1 hMm (heq ▸ hTp)
      have hM_in_R1 : M ∈ R1 := Finset.mem_erase.mpr ⟨hMT, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hMm).1, hMe1⟩⟩
      have hf10_m : f1 ⟨0, by omega⟩ ∈ mixedRows D F := hf1_mix ⟨M, hM_in_R1, hMm⟩
      have hf10_eq : f1 ⟨0, by omega⟩ = M := by
        have hf10_e1 := (Finset.mem_filter.mp (Finset.mem_erase.mp (hf1_mem ⟨0, by omega⟩)).2).2
        exact Finset.card_le_one.mp (le_of_eq hm1c) _ (Finset.mem_filter.mpr ⟨hf10_m, hf10_e1⟩)
          _ (Finset.mem_filter.mpr ⟨hMm, hMe1⟩)
      have hspec := h1.2 M (Finset.mem_filter.mp hMm).1 hMe1
      rw [ite_eq_left hMm, ite_eq_left hMbel] at hspec
      rw [hf10_eq]; exact hspec
    · -- `ra = 2`: `T ∈ pureRows`, `mixedCount e₁ = 1`, unique mixed row is `f1 0` and prescribes above `y`.
      have hra_cond : T ∈ pureRows D F ∧ mixedCount D F e₁ = 1 ∧
          ¬ ∃ M ∈ mixedRows D F, triHasArc D M e₁ ∧ isBelowPresc D F e₁ M := by
        dsimp only [ra, arcResCode] at hra2
        split_ifs at hra2 with hcond hbel
        · exact absurd hra2 (by decide)
        · exact ⟨hcond.1, hcond.2, hbel⟩
        · exact absurd hra2 (by decide)
      obtain ⟨hTp, hm1c, hnobel⟩ := hra_cond
      obtain ⟨M, hMeq⟩ := Finset.card_eq_one.mp hm1c
      have hMin := Finset.mem_filter.mp (hMeq ▸ Finset.mem_singleton_self M)
      have hMT : M ≠ T := fun heq => Finset.disjoint_left.mp mixed_pure_partition.1 hMin.1 (heq ▸ hTp)
      have hM_in_R1 : M ∈ R1 := Finset.mem_erase.mpr ⟨hMT, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hMin.1).1, hMin.2⟩⟩
      have hf10_m : f1 ⟨0, by omega⟩ ∈ mixedRows D F := hf1_mix ⟨M, hM_in_R1, hMin.1⟩
      have hf10_eq : f1 ⟨0, by omega⟩ = M := by
        have hf10_e1 := (Finset.mem_filter.mp (Finset.mem_erase.mp (hf1_mem ⟨0, by omega⟩)).2).2
        exact Finset.card_le_one.mp (le_of_eq hm1c) _ (Finset.mem_filter.mpr ⟨hf10_m, hf10_e1⟩)
          _ (Finset.mem_filter.mpr hMin)
      have hMnb : ¬ isBelowPresc D F e₁ M := fun hb => hnobel ⟨M, hMin.1, hMin.2, hb⟩
      have hspec := h1.2 M (Finset.mem_filter.mp hMin.1).1 hMin.2
      rw [ite_eq_left hMin.1, ite_eq_right hMnb] at hspec
      rw [hf10_eq]; exact hspec
    · -- `rb = 1`: `T ∈ pureRows`, `mixedCount e₂ = 1`, unique mixed row is `f2 0` and prescribes below `y`.
      have hrb_cond : T ∈ pureRows D F ∧ mixedCount D F e₂ = 1 ∧
          ∃ M ∈ mixedRows D F, triHasArc D M e₂ ∧ isBelowPresc D F e₂ M := by
        dsimp only [rb, arcResCode] at hrb1
        split_ifs at hrb1 with hcond hbel
        · exact ⟨hcond.1, hcond.2, hbel⟩
        · exact absurd hrb1 (by decide)
        · exact absurd hrb1 (by decide)
      obtain ⟨hTp, hm1c, M, hMm, hMe2, hMbel⟩ := hrb_cond
      have hMT : M ≠ T := fun heq => Finset.disjoint_left.mp mixed_pure_partition.1 hMm (heq ▸ hTp)
      have hM_in_R2 : M ∈ R2 := Finset.mem_erase.mpr ⟨hMT, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hMm).1, hMe2⟩⟩
      have hf20_m : f2 ⟨0, by omega⟩ ∈ mixedRows D F := hf2_mix ⟨M, hM_in_R2, hMm⟩
      have hf20_eq : f2 ⟨0, by omega⟩ = M := by
        have hf20_e2 := (Finset.mem_filter.mp (Finset.mem_erase.mp (hf2_mem ⟨0, by omega⟩)).2).2
        exact Finset.card_le_one.mp (le_of_eq hm1c) _ (Finset.mem_filter.mpr ⟨hf20_m, hf20_e2⟩)
          _ (Finset.mem_filter.mpr ⟨hMm, hMe2⟩)
      have hspec := h2.2 M (Finset.mem_filter.mp hMm).1 hMe2
      rw [ite_eq_left hMm, ite_eq_left hMbel] at hspec
      rw [hf20_eq]; simpa [y, ← hseq] using hspec
    · -- `rb = 2`: `T ∈ pureRows`, `mixedCount e₂ = 1`, unique mixed row is `f2 0` and prescribes above `z`.
      have hrb_cond : T ∈ pureRows D F ∧ mixedCount D F e₂ = 1 ∧
          ¬ ∃ M ∈ mixedRows D F, triHasArc D M e₂ ∧ isBelowPresc D F e₂ M := by
        dsimp only [rb, arcResCode] at hrb2
        split_ifs at hrb2 with hcond hbel
        · exact absurd hrb2 (by decide)
        · exact ⟨hcond.1, hcond.2, hbel⟩
        · exact absurd hrb2 (by decide)
      obtain ⟨hTp, hm1c, hnobel⟩ := hrb_cond
      obtain ⟨M, hMeq⟩ := Finset.card_eq_one.mp hm1c
      have hMin := Finset.mem_filter.mp (hMeq ▸ Finset.mem_singleton_self M)
      have hMT : M ≠ T := fun heq => Finset.disjoint_left.mp mixed_pure_partition.1 hMin.1 (heq ▸ hTp)
      have hM_in_R2 : M ∈ R2 := Finset.mem_erase.mpr ⟨hMT, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hMin.1).1, hMin.2⟩⟩
      have hf20_m : f2 ⟨0, by omega⟩ ∈ mixedRows D F := hf2_mix ⟨M, hM_in_R2, hMin.1⟩
      have hf20_eq : f2 ⟨0, by omega⟩ = M := by
        have hf20_e2 := (Finset.mem_filter.mp (Finset.mem_erase.mp (hf2_mem ⟨0, by omega⟩)).2).2
        exact Finset.card_le_one.mp (le_of_eq hm1c) _ (Finset.mem_filter.mpr ⟨hf20_m, hf20_e2⟩)
          _ (Finset.mem_filter.mpr hMin)
      have hMnb : ¬ isBelowPresc D F e₂ M := fun hb => hnobel ⟨M, hMin.1, hMin.2, hb⟩
      have hspec := h2.2 M (Finset.mem_filter.mp hMin.1).1 hMin.2
      rw [ite_eq_left hMin.1, ite_eq_right hMnb] at hspec
      rw [hf20_eq]; exact hspec
  -- 2. Relate `SupE` to `Q r` via `card_equiv_of_relOrder` + `card_perm_gapAssign`.
  have hSup_iff : ∀ (σ : V ≃ Fin n) (r : Equiv.Perm (Fin (3 + q))),
      (∀ i j : Fin (3 + q), σ (v i) < σ (v j) ↔ r i < r j) →
      (σ ∈ SupE ↔ Q r) := by
    intro σ r hr
    have hv0 : v (Fin.castAdd q 0) = x := rfl
    have hv1 : v (Fin.castAdd q 1) = y := rfl
    have hv2 : v (Fin.castAdd q 2) = z := rfl
    have hvn1 : ∀ (j : Fin q) (hj : j.1 < k - 1), v (Fin.natAdd 3 j) = thirdVertOfArc (f1 ⟨j.1, hj⟩) e₁ := by
      intro j hj; dsimp only [v, Fin.natAdd]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      simp [hj]
    have hvn2 : ∀ (j : Fin q) (hj : ¬ (j.1 < k - 1)), v (Fin.natAdd 3 j) = thirdVertOfArc (f2 ⟨j.1 - (k - 1), by omega⟩) e₂ := by
      intro j hj; dsimp only [v, Fin.natAdd]
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]
      simp [hj]
    have hmono_iff : (σ x < σ y ∧ σ y < σ z) ↔
        ∀ i₁ i₂ : Fin 3, i₁ < i₂ → r (Fin.castAdd q i₁) < r (Fin.castAdd q i₂) := by
      constructor
      · rintro ⟨hxy', hyz'⟩ i₁ i₂ hi
        have h01 : r (Fin.castAdd q 0) < r (Fin.castAdd q 1) := (hr _ _).mp (by simpa [hv0, hv1] using hxy')
        have h12 : r (Fin.castAdd q 1) < r (Fin.castAdd q 2) := (hr _ _).mp (by simpa [hv1, hv2] using hyz')
        fin_cases i₁ <;> fin_cases i₂ <;> simp at hi
        · exact h01
        · exact h01.trans h12
        · exact h12
      · intro hm
        exact ⟨by simpa [hv0, hv1] using (hr _ _).mpr (hm 0 1 (by decide)),
               by simpa [hv1, hv2] using (hr _ _).mpr (hm 1 2 (by decide))⟩
    rw [Finset.mem_filter, and_iff_right (Finset.mem_univ σ)]
    constructor
    · rintro ⟨hxy', hyz', hU1, hU2, hra1, hra2, hrb1, hrb2⟩
      have hm := hmono_iff.mp ⟨hxy', hyz'⟩
      refine ⟨hm, fun j hj => ?_, fun j hj => ?_, fun h0 => ⟨fun h1 => ?_, fun h2 => ?_⟩,
        fun hk' => ⟨fun h1 => ?_, fun h2 => ?_⟩⟩
      · intro hg1
        rcases hU1 ⟨j.1, hj⟩ with hlt | hlt
        · have := (gapOf_lt_iff 3 q r hm j 0).2.mp ((hr _ _).mp (by simpa [hvn1 j hj, hv0] using hlt))
          rw [hg1] at this; norm_num at this
        · have := (gapOf_lt_iff 3 q r hm j 1).1.mp ((hr _ _).mp (by simpa [hvn1 j hj, hv1] using hlt))
          rw [hg1] at this; norm_num at this
      · intro hg2
        have hnj : ¬ (j.1 < k - 1) := by omega
        rcases hU2 ⟨j.1 - (k - 1), by omega⟩ with hlt | hlt
        · have := (gapOf_lt_iff 3 q r hm j 1).2.mp ((hr _ _).mp (by simpa [hvn2 j hnj, hv1] using hlt))
          rw [hg2] at this; norm_num at this
        · have := (gapOf_lt_iff 3 q r hm j 2).1.mp ((hr _ _).mp (by simpa [hvn2 j hnj, hv2] using hlt))
          rw [hg2] at this; norm_num at this
      · have hlt := hra1 h1
        have hveq0 : v (Fin.natAdd 3 ⟨0, h0⟩) = thirdVertOfArc (f1 ⟨0, by omega⟩) e₁ :=
          hvn1 ⟨0, h0⟩ (by dsimp only; omega)
        rw [← hveq0, ← hv0] at hlt
        have hle : (gapOf 3 q r ⟨0, h0⟩).1 ≤ 0 := (gapOf_lt_iff 3 q r hm ⟨0, h0⟩ 0).2.mp ((hr _ _).mp hlt)
        exact Fin.ext (by change (gapOf 3 q r ⟨0, h0⟩).1 = 0; omega)
      · have hlt := hra2 h2
        have hveq0 : v (Fin.natAdd 3 ⟨0, h0⟩) = thirdVertOfArc (f1 ⟨0, by omega⟩) e₁ :=
          hvn1 ⟨0, h0⟩ (by dsimp only; omega)
        rw [← hveq0, ← hv1] at hlt
        have hgt : 1 < (gapOf 3 q r ⟨0, h0⟩).1 := (gapOf_lt_iff 3 q r hm ⟨0, h0⟩ 1).1.mp ((hr _ _).mp hlt)
        have hlt4 := (gapOf 3 q r ⟨0, h0⟩).2
        have h23 : (gapOf 3 q r ⟨0, h0⟩).1 = 2 ∨ (gapOf 3 q r ⟨0, h0⟩).1 = 3 := by omega
        rcases h23 with h | h <;> [left; right] <;> exact Fin.ext h
      · have hlt := hrb1 h1
        have hnj : ¬ ((⟨k - 1, hk'⟩ : Fin q).1 < k - 1) := by simp
        have hv_eq : v (Fin.natAdd 3 ⟨k - 1, hk'⟩) = thirdVertOfArc (f2 ⟨0, by omega⟩) e₂ := by
          rw [hvn2 ⟨k - 1, hk'⟩ hnj]; congr 1; exact congrArg f2 (Fin.ext (by simp))
        rw [← hv_eq, ← hv1] at hlt
        have hle : (gapOf 3 q r ⟨k - 1, hk'⟩).1 ≤ 1 :=
          (gapOf_lt_iff 3 q r hm ⟨k - 1, hk'⟩ 1).2.mp ((hr _ _).mp hlt)
        have h01 : (gapOf 3 q r ⟨k - 1, hk'⟩).1 = 0 ∨ (gapOf 3 q r ⟨k - 1, hk'⟩).1 = 1 := by omega
        rcases h01 with h | h <;> [left; right] <;> exact Fin.ext h
      · have hlt := hrb2 h2
        have hnj : ¬ ((⟨k - 1, hk'⟩ : Fin q).1 < k - 1) := by simp
        have hv_eq : v (Fin.natAdd 3 ⟨k - 1, hk'⟩) = thirdVertOfArc (f2 ⟨0, by omega⟩) e₂ := by
          rw [hvn2 ⟨k - 1, hk'⟩ hnj]; congr 1; exact congrArg f2 (Fin.ext (by simp))
        rw [← hv_eq, ← hv2] at hlt
        have hgt : 2 < (gapOf 3 q r ⟨k - 1, hk'⟩).1 :=
          (gapOf_lt_iff 3 q r hm ⟨k - 1, hk'⟩ 2).1.mp ((hr _ _).mp hlt)
        have hlt4 := (gapOf 3 q r ⟨k - 1, hk'⟩).2
        exact Fin.ext (by change (gapOf 3 q r ⟨k - 1, hk'⟩).1 = 3; omega)
    · rintro ⟨hm, hne1, hne2, hra, hrb⟩
      obtain ⟨hxy', hyz'⟩ := hmono_iff.mpr hm
      refine ⟨hxy', hyz', fun i => ?_, fun j => ?_, fun h1 => ?_, fun h2 => ?_, fun h1 => ?_, fun h2 => ?_⟩
      · let j0 : Fin q := ⟨i.1, by omega⟩
        have hne := hne1 j0 i.2
        have hlt4 := (gapOf 3 q r j0).2
        have hcases : (gapOf 3 q r j0).1 = 0 ∨ 1 < (gapOf 3 q r j0).1 := by
          have : (gapOf 3 q r j0).1 ≠ 1 := fun h => hne (Fin.ext h)
          omega
        rcases hcases with h0 | hgt1
        · left; have := (gapOf_lt_iff 3 q r hm j0 0).2.mpr (by omega)
          simpa [hvn1 j0 i.2, hv0] using (hr _ _).mpr this
        · right; have := (gapOf_lt_iff 3 q r hm j0 1).1.mpr hgt1
          simpa [hvn1 j0 i.2, hv1] using (hr _ _).mpr this
      · let j0 : Fin q := ⟨(k - 1) + j.1, by omega⟩
        have hne := hne2 j0 (by dsimp only [j0]; omega)
        have hnj : ¬ (j0.1 < k - 1) := by dsimp only [j0]; omega
        have hveq : v (Fin.natAdd 3 j0) = thirdVertOfArc (f2 j) e₂ := by
          have h := hvn2 j0 hnj
          have hidx : (⟨j0.1 - (k - 1), by omega⟩ : Fin (l - 1)) = j := Fin.ext (by dsimp only [j0]; omega)
          rwa [hidx] at h
        have hlt4 := (gapOf 3 q r j0).2
        have hcases : (gapOf 3 q r j0).1 ≤ 1 ∨ 2 < (gapOf 3 q r j0).1 := by
          have : (gapOf 3 q r j0).1 ≠ 2 := fun h => hne (Fin.ext h)
          omega
        rcases hcases with hle1 | hgt2
        · left; have := (gapOf_lt_iff 3 q r hm j0 1).2.mpr hle1
          simpa [hveq, hv1] using (hr _ _).mpr this
        · right; have := (gapOf_lt_iff 3 q r hm j0 2).1.mpr hgt2
          simpa [hveq, hv2] using (hr _ _).mpr this
      · have h0 : 0 < q := by omega
        have hg0 := (hra h0).1 h1
        have hveq0 : v (Fin.natAdd 3 ⟨0, h0⟩) = thirdVertOfArc (f1 ⟨0, by omega⟩) e₁ :=
          hvn1 ⟨0, h0⟩ (by dsimp only; omega)
        have hlt_r := (gapOf_lt_iff 3 q r hm ⟨0, h0⟩ 0).2.mpr (by rw [hg0]; decide)
        have hlt_s := (hr _ _).mpr hlt_r
        rwa [hveq0, hv0] at hlt_s
      · have h0 : 0 < q := by omega
        have hg23 := (hra h0).2 h2
        have hgt1 : 1 < (gapOf 3 q r ⟨0, h0⟩).1 := by
          rcases hg23 with h | h <;> rw [h] <;> decide
        have hveq0 : v (Fin.natAdd 3 ⟨0, h0⟩) = thirdVertOfArc (f1 ⟨0, by omega⟩) e₁ :=
          hvn1 ⟨0, h0⟩ (by dsimp only; omega)
        have hlt_r := (gapOf_lt_iff 3 q r hm ⟨0, h0⟩ 1).1.mpr hgt1
        have hlt_s := (hr _ _).mpr hlt_r
        rwa [hv1, hveq0] at hlt_s
      · have hk' : k - 1 < q := by omega
        have hg01 := (hrb hk').1 h1
        have hle1 : (gapOf 3 q r ⟨k - 1, hk'⟩).1 ≤ 1 := by
          rcases hg01 with h | h <;> rw [h] <;> decide
        have hnj : ¬ ((⟨k - 1, hk'⟩ : Fin q).1 < k - 1) := by simp
        have hveq : v (Fin.natAdd 3 ⟨k - 1, hk'⟩) = thirdVertOfArc (f2 ⟨0, by omega⟩) e₂ := by
          rw [hvn2 ⟨k - 1, hk'⟩ hnj]; congr 1; exact congrArg f2 (Fin.ext (by simp))
        have hlt_r := (gapOf_lt_iff 3 q r hm ⟨k - 1, hk'⟩ 1).2.mpr hle1
        have hlt_s := (hr _ _).mpr hlt_r
        rwa [hveq, hv1] at hlt_s
      · have hk' : k - 1 < q := by omega
        have hg3 := (hrb hk').2 h2
        have hnj : ¬ ((⟨k - 1, hk'⟩ : Fin q).1 < k - 1) := by simp
        have hveq : v (Fin.natAdd 3 ⟨k - 1, hk'⟩) = thirdVertOfArc (f2 ⟨0, by omega⟩) e₂ := by
          rw [hvn2 ⟨k - 1, hk'⟩ hnj]; congr 1; exact congrArg f2 (Fin.ext (by simp))
        have hlt_r := (gapOf_lt_iff 3 q r hm ⟨k - 1, hk'⟩ 2).1.mpr (by rw [hg3]; decide)
        have hlt_s := (hr _ _).mpr hlt_r
        rwa [hv2, hveq] at hlt_s
  have hrel := card_equiv_of_relOrder v hv_inj Q SupE hSup_iff
  have hrel' : (3 + q).factorial * SupE.card =
      (∑ g ∈ (Finset.univ : Finset (Fin q → Fin 4)).filter (jointAllowed k l ra rb), gapFactWeight 3 q g) * N := by
    rw [hrel]
    congr 1
    refine Eq.trans ?_ ((card_perm_gapAssign 3 q (jointAllowed k l ra rb)).trans ?_)
    · congr 1; ext r; simp [Q]
    · exact Finset.sum_congr (by ext g; simp) fun _ _ => rfl
  have hcard_le : (Finset.univ.filter fun σ : V ≃ Fin n =>
      e₁ ∈ markedBwdShared D F σ ∧ e₂ ∈ markedBwdShared D F σ).card ≤ SupE.card :=
    Finset.card_le_card hsub
  have hfact_pos : (0 : ℚ) < ((3 + q).factorial : ℚ) := by exact_mod_cast Nat.factorial_pos _
  have hq_eq : ((SupE.card : ℚ) / (N : ℚ)) =
      ((∑ g ∈ (Finset.univ : Finset (Fin q → Fin 4)).filter (jointAllowed k l ra rb),
          gapFactWeight 3 q g : ℕ) : ℚ) / ((3 + q).factorial : ℚ) := by
    have hrelq : ((3 + q).factorial : ℚ) * (SupE.card : ℚ) =
        ((∑ g ∈ (Finset.univ : Finset (Fin q → Fin 4)).filter (jointAllowed k l ra rb),
            gapFactWeight 3 q g : ℕ) : ℚ) * (N : ℚ) := by
      exact_mod_cast hrel'
    rw [div_eq_div_iff (ne_of_gt hN_pos) (ne_of_gt hfact_pos)]
    linarith
  calc (((Finset.univ.filter fun σ : V ≃ Fin n =>
          e₁ ∈ markedBwdShared D F σ ∧ e₂ ∈ markedBwdShared D F σ).card : ℚ) / (N : ℚ))
      ≤ (SupE.card : ℚ) / (N : ℚ) :=
        div_le_div_of_nonneg_right (by exact_mod_cast hcard_le) (le_of_lt hN_pos)
    _ = ((∑ g ∈ (Finset.univ : Finset (Fin q → Fin 4)).filter (jointAllowed k l ra rb),
            gapFactWeight 3 q g : ℕ) : ℚ) / ((3 + q).factorial : ℚ) := hq_eq
    _ ≤ (1 - (redPct1 ra : ℚ) / 100 - (redPct2 rb : ℚ) / 100) * jointProb k l :=
        jointGap_rational_bound hk2 hk3 hl2 hl3 ra rb

/-- Upper bound on `(sharedMarkGraph D F σ).edgeFinset.card` as a sum over all rows `T ∈ F` and
their 3 consecutive arc pairs `(triArc2 T, triArc1 T)`, `(triArc3 T, triArc2 T)`, `(triArc1 T, triArc3 T)`. -/
private lemma sharedMarkGraph_edge_card_le {D : Digraph V} {F : Finset (DirTri D)}
    (σ : V ≃ Fin (Fintype.card V)) :
    (sharedMarkGraph D F σ).edgeFinset.card ≤
      ∑ T ∈ F,
        ((if triArc2 T ∈ markedBwdShared D F σ ∧ triArc1 T ∈ markedBwdShared D F σ then 1 else 0) +
         (if triArc3 T ∈ markedBwdShared D F σ ∧ triArc2 T ∈ markedBwdShared D F σ then 1 else 0) +
         (if triArc1 T ∈ markedBwdShared D F σ ∧ triArc3 T ∈ markedBwdShared D F σ then 1 else 0)) := by
  let M := markedBwdShared D F σ
  let pairSet (T : DirTri D) : Finset (Sym2 (Arc D)) :=
    (if triArc2 T ∈ M ∧ triArc1 T ∈ M then {s(triArc2 T, triArc1 T)} else ∅) ∪
    (if triArc3 T ∈ M ∧ triArc2 T ∈ M then {s(triArc3 T, triArc2 T)} else ∅) ∪
    (if triArc1 T ∈ M ∧ triArc3 T ∈ M then {s(triArc1 T, triArc3 T)} else ∅)
  have hsub : (sharedMarkGraph D F σ).edgeFinset.image (Sym2.map Subtype.val) ⊆ F.biUnion pairSet := by
    intro e he
    obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with | h a b =>
    obtain ⟨hne, T, hTF, haT, hbT⟩ := (SimpleGraph.mem_edgeFinset).mp he'
    have hne_ab : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
    refine Finset.mem_biUnion.mpr ⟨T, hTF, ?_⟩
    have ha' : a.1 = triArc1 T ∨ a.1 = triArc2 T ∨ a.1 = triArc3 T := by
      have := mem_triArcs.mpr haT; rw [triArcs_eq_triple T] at this; simpa using this
    have hb' : b.1 = triArc1 T ∨ b.1 = triArc2 T ∨ b.1 = triArc3 T := by
      have := mem_triArcs.mpr hbT; rw [triArcs_eq_triple T] at this; simpa using this
    have haM : a.1 ∈ M := a.2
    have hbM : b.1 ∈ M := b.2
    dsimp only [pairSet]
    rcases ha' with ha1 | ha2 | ha3 <;> rcases hb' with hb1 | hb2 | hb3
    · exact (hne_ab (ha1.trans hb1.symm)).elim
    · rw [ha1] at haM; rw [hb2] at hbM; change s(a.1, b.1) ∈ _; rw [ha1, hb2]
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rw [ite_eq_left ⟨hbM, haM⟩, Finset.mem_singleton]
      exact Sym2.eq_swap
    · rw [ha1] at haM; rw [hb3] at hbM; change s(a.1, b.1) ∈ _; rw [ha1, hb3]
      refine Finset.mem_union_right _ ?_
      rw [ite_eq_left ⟨haM, hbM⟩, Finset.mem_singleton]
    · rw [ha2] at haM; rw [hb1] at hbM; change s(a.1, b.1) ∈ _; rw [ha2, hb1]
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      rw [ite_eq_left ⟨haM, hbM⟩, Finset.mem_singleton]
    · exact (hne_ab (ha2.trans hb2.symm)).elim
    · rw [ha2] at haM; rw [hb3] at hbM; change s(a.1, b.1) ∈ _; rw [ha2, hb3]
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [ite_eq_left ⟨hbM, haM⟩, Finset.mem_singleton]
      exact Sym2.eq_swap
    · rw [ha3] at haM; rw [hb1] at hbM; change s(a.1, b.1) ∈ _; rw [ha3, hb1]
      refine Finset.mem_union_right _ ?_
      rw [ite_eq_left ⟨hbM, haM⟩, Finset.mem_singleton]
      exact Sym2.eq_swap
    · rw [ha3] at haM; rw [hb2] at hbM; change s(a.1, b.1) ∈ _; rw [ha3, hb2]
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [ite_eq_left ⟨haM, hbM⟩, Finset.mem_singleton]
    · exact (hne_ab (ha3.trans hb3.symm)).elim
  have hcard_pair : ∀ T : DirTri D, (pairSet T).card ≤
      (if triArc2 T ∈ M ∧ triArc1 T ∈ M then 1 else 0) +
      (if triArc3 T ∈ M ∧ triArc2 T ∈ M then 1 else 0) +
      (if triArc1 T ∈ M ∧ triArc3 T ∈ M then 1 else 0) := by
    intro T; dsimp only [pairSet]
    have h1 := Finset.card_union_le
      ((if triArc2 T ∈ M ∧ triArc1 T ∈ M then {s(triArc2 T, triArc1 T)} else ∅) ∪
       (if triArc3 T ∈ M ∧ triArc2 T ∈ M then {s(triArc3 T, triArc2 T)} else ∅))
      (if triArc1 T ∈ M ∧ triArc3 T ∈ M then {s(triArc1 T, triArc3 T)} else ∅)
    have h2 := Finset.card_union_le
      (if triArc2 T ∈ M ∧ triArc1 T ∈ M then {s(triArc2 T, triArc1 T)} else ∅)
      (if triArc3 T ∈ M ∧ triArc2 T ∈ M then {s(triArc3 T, triArc2 T)} else ∅)
    have c1 : (if triArc2 T ∈ M ∧ triArc1 T ∈ M then ({s(triArc2 T, triArc1 T)} : Finset (Sym2 (Arc D))) else ∅).card =
        if triArc2 T ∈ M ∧ triArc1 T ∈ M then 1 else 0 := by split_ifs <;> simp
    have c2 : (if triArc3 T ∈ M ∧ triArc2 T ∈ M then ({s(triArc3 T, triArc2 T)} : Finset (Sym2 (Arc D))) else ∅).card =
        if triArc3 T ∈ M ∧ triArc2 T ∈ M then 1 else 0 := by split_ifs <;> simp
    have c3 : (if triArc1 T ∈ M ∧ triArc3 T ∈ M then ({s(triArc1 T, triArc3 T)} : Finset (Sym2 (Arc D))) else ∅).card =
        if triArc1 T ∈ M ∧ triArc3 T ∈ M then 1 else 0 := by split_ifs <;> simp
    omega
  calc (sharedMarkGraph D F σ).edgeFinset.card
      = ((sharedMarkGraph D F σ).edgeFinset.image (Sym2.map Subtype.val)).card :=
        (Finset.card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    _ ≤ (F.biUnion pairSet).card := Finset.card_le_card hsub
    _ ≤ ∑ T ∈ F, (pairSet T).card := Finset.card_biUnion_le
    _ ≤ ∑ T ∈ F, _ := Finset.sum_le_sum fun T _ => hcard_pair T

private lemma redPct1_add_redPct2_of_pure {D : Digraph V} {F : Finset (DirTri D)}
    {T : DirTri D} (hTp : T ∈ pureRows D F) (e : Arc D) :
    ((redPct1 (arcResCode D F T e) : ℚ) + (redPct2 (arcResCode D F T e) : ℚ)) / 100 =
      if mixedCount D F e = 1 then (7 / 10 : ℚ) else 0 := by
  dsimp only [arcResCode]
  by_cases hm1 : mixedCount D F e = 1
  · rw [ite_eq_left ⟨hTp, hm1⟩, ite_eq_left hm1]
    split_ifs <;> norm_num [redPct1, redPct2]
  · have hnot : ¬ (T ∈ pureRows D F ∧ mixedCount D F e = 1) := fun h => hm1 h.2
    rw [ite_eq_right hnot, ite_eq_right hm1]
    norm_num [redPct1, redPct2]

private lemma jointProb_ge_three {k l : ℕ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hl2 : 2 ≤ l) (hl3 : l ≤ 3) :
    jointProb k 3 ≤ jointProb k l ∧ jointProb k 3 ≤ jointProb l k := by
  interval_cases k <;> interval_cases l <;> norm_num [jointProb]

private lemma coverCharge3_unsorted_eq {a b c : ℕ}
    (ha1 : 1 ≤ a) (ha3 : a ≤ 3) (hb1 : 1 ≤ b) (hb3 : b ≤ 3) (hc1 : 1 ≤ c) (hc3 : c ≤ 3)
    (hnb1 : a = 1 → 2 ≤ b ∧ 2 ≤ c) (hnb2 : b = 1 → 2 ≤ a ∧ 2 ≤ c) :
    coverCharge3 (sort3 a b c) =
      (if 2 ≤ a then arcBaseShare a else 0) +
      (if 2 ≤ b then arcBaseShare b else 0) +
      (if 2 ≤ c then arcBaseShare c else 0) +
      (1 / 5 : ℚ) *
        ((if 2 ≤ b ∧ 2 ≤ a then jointProb b a else 0) +
         (if 2 ≤ c ∧ 2 ≤ b then jointProb c b else 0) +
         (if 2 ≤ a ∧ 2 ≤ c then jointProb a c else 0)) +
      (if a = 1 ∨ b = 1 ∨ c = 1 then
        (1 / 6 : ℚ) +
        (if 2 ≤ a then arcMixedAdj a else 0) +
        (if 2 ≤ b then arcMixedAdj b else 0) +
        (if 2 ≤ c then arcMixedAdj c else 0)
      else 0) := by
  interval_cases a <;> interval_cases b <;> interval_cases c
  all_goals first
    | (exfalso; have := hnb1 rfl; omega)
    | (exfalso; have := hnb2 rfl; omega)
    | (norm_num [sort3, coverCharge3, coverCharge3Sorted, arcBaseShare, arcMixedAdj, mixedRebate, jointProb])

/-- **Theorem (§6.2 — Cap-3 Joint-Mark Orientation Cover Upper Bound):**
For every finite oriented graph `D` and every selected family `F` with `MultCap D F 3` and no
book-peel row (`¬ HasBookRow D F`):
`(tauSel D F : ℚ) ≤ ∑ T ∈ F, coverCharge3 (sortedMult D F T)`. -/
theorem capThree_jointMark_cover_upper_bound {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hcap : MultCap D F 3) (hnob : ¬ HasBookRow D F) :
    (tauSel D F : ℚ) ≤ ∑ T ∈ F, coverCharge3 (sortedMult D F T) := by
  let n := Fintype.card V
  let N := Fintype.card (V ≃ Fin n)
  have hN_pos_nat : 0 < N := by
    have : Nonempty (V ≃ Fin n) := ⟨Fintype.equivFin V⟩
    exact Fintype.card_pos
  have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast hN_pos_nat
  -- Step 1: Sum `per_order_cover_ineq` over all `σ : V ≃ Fin n` and cast to `ℚ`.
  have hsum_nat :
      5 * N * tauSel D F +
        3 * ∑ σ : V ≃ Fin n, (markedBwdShared D F σ).card +
        2 * ∑ σ : V ≃ Fin n, (reqGraphSig D F σ).edgeFinset.card ≤
      5 * ∑ σ : V ≃ Fin n, (bwdShared D F σ).card +
        ∑ σ : V ≃ Fin n, (sharedMarkGraph D F σ).edgeFinset.card +
        5 * ∑ σ : V ≃ Fin n, (reqRows D F σ).card := by
    have h1 := Finset.sum_le_sum (s := (Finset.univ : Finset (V ≃ Fin n)))
      fun σ _ => per_order_cover_ineq hnob σ
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      ← Finset.mul_sum] at h1
    have hrew : Fintype.card (V ≃ Fin n) * (5 * tauSel D F) = 5 * N * tauSel D F := by
      dsimp only [N]; ring
    rwa [hrew] at h1
  have hsum_q :
      (tauSel D F : ℚ) ≤
        ((∑ σ : V ≃ Fin n, (bwdShared D F σ).card : ℕ) : ℚ) / (N : ℚ)
        - (3 / 5 : ℚ) * (((∑ σ : V ≃ Fin n, (markedBwdShared D F σ).card : ℕ) : ℚ) / (N : ℚ))
        - (2 / 5 : ℚ) * (((∑ σ : V ≃ Fin n, (reqGraphSig D F σ).edgeFinset.card : ℕ) : ℚ) / (N : ℚ))
        + (1 / 5 : ℚ) * (((∑ σ : V ≃ Fin n, (sharedMarkGraph D F σ).edgeFinset.card : ℕ) : ℚ) / (N : ℚ))
        + (((∑ σ : V ≃ Fin n, (reqRows D F σ).card : ℕ) : ℚ) / (N : ℚ)) := by
    have hq0 : (5 * (N : ℚ)) * (tauSel D F : ℚ) +
        3 * ((∑ σ : V ≃ Fin n, (markedBwdShared D F σ).card : ℕ) : ℚ) +
        2 * ((∑ σ : V ≃ Fin n, (reqGraphSig D F σ).edgeFinset.card : ℕ) : ℚ) ≤
        5 * ((∑ σ : V ≃ Fin n, (bwdShared D F σ).card : ℕ) : ℚ) +
        ((∑ σ : V ≃ Fin n, (sharedMarkGraph D F σ).edgeFinset.card : ℕ) : ℚ) +
        5 * ((∑ σ : V ≃ Fin n, (reqRows D F σ).card : ℕ) : ℚ) := by
      exact_mod_cast hsum_nat
    have h5N : (0 : ℚ) < 5 * (N : ℚ) := by positivity
    have hdiv := div_le_div_of_nonneg_right hq0 (le_of_lt h5N)
    have hNne : (N : ℚ) ≠ 0 := ne_of_gt hN_pos
    field_simp [hNne] at hdiv ⊢
    linarith
  -- Step 2: Evaluate each expectation term!
  have hE_bwd : (((∑ σ : V ≃ Fin n, (bwdShared D F σ).card : ℕ) : ℚ) / (N : ℚ)) =
      ∑ _e ∈ sharedArcs D F, (1 / 2 : ℚ) := by
    have h1 : 2 * ((∑ σ : V ≃ Fin n, (bwdShared D F σ).card : ℕ) : ℚ) =
        (N : ℚ) * ((sharedArcs D F).card : ℚ) := by exact_mod_cast sum_bwdShared_card (D := D) (F := F)
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [div_eq_iff (ne_of_gt hN_pos)]; linarith
  have hE_req : (((∑ σ : V ≃ Fin n, (reqRows D F σ).card : ℕ) : ℚ) / (N : ℚ)) =
      ∑ _T ∈ mixedRows D F, (1 / 6 : ℚ) := by
    have h1 : 6 * ((∑ σ : V ≃ Fin n, (reqRows D F σ).card : ℕ) : ℚ) =
        (N : ℚ) * ((mixedRows D F).card : ℚ) := by exact_mod_cast sum_reqRows_card hnob
    simp only [Finset.sum_const, nsmul_eq_mul]
    rw [div_eq_iff (ne_of_gt hN_pos)]; linarith
  have hE_reqMatch :
      ∑ e ∈ sharedArcs D F, (if mixedCount D F e = 2 then (1 / 60 : ℚ) else 0) ≤
      (2 / 5 : ℚ) * (((∑ σ : V ≃ Fin n, (reqGraphSig D F σ).edgeFinset.card : ℕ) : ℚ) / (N : ℚ)) := by
    have h1 : (N : ℚ) * (((sharedArcs D F).filter fun e => mixedCount D F e = 2).card : ℚ) ≤
        24 * ((∑ σ : V ≃ Fin n, (reqGraphSig D F σ).edgeFinset.card : ℕ) : ℚ) := by
      exact_mod_cast sum_reqGraph_edges_ge hnob
    have h2 : ∑ e ∈ sharedArcs D F, (if mixedCount D F e = 2 then (1 / 60 : ℚ) else 0) =
        (((sharedArcs D F).filter fun e => mixedCount D F e = 2).card : ℚ) / 60 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
    rw [h2]
    have hNne : (N : ℚ) ≠ 0 := ne_of_gt hN_pos
    rw [div_le_iff₀ (by norm_num : (0 : ℚ) < 60)]
    have hdiv := div_le_div_of_nonneg_right h1 (le_of_lt hN_pos)
    field_simp [hNne] at hdiv ⊢
    linarith
  have hE_mark :
      (((∑ σ : V ≃ Fin n, (markedBwdShared D F σ).card : ℕ) : ℚ) / (N : ℚ)) =
      ∑ e ∈ sharedArcs D F,
        singleMarkProb (arcMult D F e) (mixedCount D F e)
          ((mixedRows D F).filter fun T => triHasArc D T e ∧ isBelowPresc D F e T).card := by
    have hswap : ∑ σ : V ≃ Fin n, (markedBwdShared D F σ).card =
        ∑ e ∈ sharedArcs D F, (Finset.univ.filter fun σ : V ≃ Fin n => e ∈ markedBwdShared D F σ).card := by
      calc ∑ σ : V ≃ Fin n, (markedBwdShared D F σ).card
          = ∑ σ : V ≃ Fin n, ∑ e ∈ sharedArcs D F, if e ∈ markedBwdShared D F σ then 1 else 0 := by
              refine Finset.sum_congr rfl fun σ _ => ?_
              have hsub : markedBwdShared D F σ ⊆ sharedArcs D F :=
                (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
              rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub]
        _ = ∑ e ∈ sharedArcs D F, ∑ σ : V ≃ Fin n, if e ∈ markedBwdShared D F σ then 1 else 0 :=
              Finset.sum_comm
        _ = ∑ e ∈ sharedArcs D F, (Finset.univ.filter fun σ : V ≃ Fin n => e ∈ markedBwdShared D F σ).card :=
              Finset.sum_congr rfl fun e _ => (Finset.card_filter _ _).symm
    rw [hswap, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun e he => single_arc_mark_prob hcap hnob he
  -- Step 3: Expected mark-graph edges upper bound, separating base pair probabilities and `h = 1` rebates!
  let pairProb (T : DirTri D) (e₁ e₂ : Arc D) : ℚ :=
    if e₁ ∈ sharedArcs D F ∧ e₂ ∈ sharedArcs D F then
      jointProb (arcMult D F e₁) (arcMult D F e₂)
    else 0
  let pairReb (T : DirTri D) (e₁ e₂ : Arc D) : ℚ :=
    if e₁ ∈ sharedArcs D F ∧ e₂ ∈ sharedArcs D F then
      ((redPct1 (arcResCode D F T e₁) : ℚ) / 100 + (redPct2 (arcResCode D F T e₂) : ℚ) / 100) *
        jointProb (arcMult D F e₁) (arcMult D F e₂)
    else 0
  have hpair_step : ∀ (T : DirTri D) (hTF : T ∈ F) (e₁ e₂ : Arc D),
      triHasArc D T e₁ → triHasArc D T e₂ → e₂.1.2 = e₁.1.1 →
      (((Finset.univ.filter fun σ : V ≃ Fin n =>
          e₁ ∈ markedBwdShared D F σ ∧ e₂ ∈ markedBwdShared D F σ).card : ℚ) / (N : ℚ)) ≤
        pairProb T e₁ e₂ - pairReb T e₁ e₂ := by
    intro T hTF e₁ e₂ he1T he2T hseq
    by_cases hsh : e₁ ∈ sharedArcs D F ∧ e₂ ∈ sharedArcs D F
    · dsimp only [pairProb, pairReb]
      rw [ite_eq_left hsh, ite_eq_left hsh]
      have hb := two_arc_joint_mark_bound hOr hcap hnob hTF he1T he2T hsh.1 hsh.2 hseq
      linarith
    · dsimp only [pairProb, pairReb]
      rw [ite_eq_right hsh, ite_eq_right hsh, sub_zero]
      have hemp : (Finset.univ.filter fun σ : V ≃ Fin n =>
          e₁ ∈ markedBwdShared D F σ ∧ e₂ ∈ markedBwdShared D F σ) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro σ hσ
        obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hσ).2
        exact hsh ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1,
          (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1⟩
      rw [hemp]; simp
  have hE_markEdges :
      (1 / 5 : ℚ) * (((∑ σ : V ≃ Fin n, (sharedMarkGraph D F σ).edgeFinset.card : ℕ) : ℚ) / (N : ℚ)) ≤
      (∑ T ∈ F, (1 / 5 : ℚ) *
        (pairProb T (triArc2 T) (triArc1 T) + pairProb T (triArc3 T) (triArc2 T) +
          pairProb T (triArc1 T) (triArc3 T))) -
      ∑ e ∈ sharedArcs D F, (if mixedCount D F e = 1 then mixedRebate (arcMult D F e) else 0) := by
    have hsum_le : ∑ σ : V ≃ Fin n, (sharedMarkGraph D F σ).edgeFinset.card ≤
        ∑ T ∈ F,
          ((Finset.univ.filter fun σ : V ≃ Fin n =>
              triArc2 T ∈ markedBwdShared D F σ ∧ triArc1 T ∈ markedBwdShared D F σ).card +
           (Finset.univ.filter fun σ : V ≃ Fin n =>
              triArc3 T ∈ markedBwdShared D F σ ∧ triArc2 T ∈ markedBwdShared D F σ).card +
           (Finset.univ.filter fun σ : V ≃ Fin n =>
              triArc1 T ∈ markedBwdShared D F σ ∧ triArc3 T ∈ markedBwdShared D F σ).card) := by
      calc ∑ σ : V ≃ Fin n, (sharedMarkGraph D F σ).edgeFinset.card
          ≤ ∑ σ : V ≃ Fin n, ∑ T ∈ F,
              ((if triArc2 T ∈ markedBwdShared D F σ ∧ triArc1 T ∈ markedBwdShared D F σ then 1 else 0) +
               (if triArc3 T ∈ markedBwdShared D F σ ∧ triArc2 T ∈ markedBwdShared D F σ then 1 else 0) +
               (if triArc1 T ∈ markedBwdShared D F σ ∧ triArc3 T ∈ markedBwdShared D F σ then 1 else 0)) :=
              Finset.sum_le_sum fun σ _ => sharedMarkGraph_edge_card_le σ
        _ = ∑ T ∈ F, ∑ σ : V ≃ Fin n,
              ((if triArc2 T ∈ markedBwdShared D F σ ∧ triArc1 T ∈ markedBwdShared D F σ then 1 else 0) +
               (if triArc3 T ∈ markedBwdShared D F σ ∧ triArc2 T ∈ markedBwdShared D F σ then 1 else 0) +
               (if triArc1 T ∈ markedBwdShared D F σ ∧ triArc3 T ∈ markedBwdShared D F σ then 1 else 0)) :=
              Finset.sum_comm
        _ = _ := Finset.sum_congr rfl fun T _ => by
              simp only [Finset.sum_add_distrib, ← Finset.card_filter]
    have hq_edge : (((∑ σ : V ≃ Fin n, (sharedMarkGraph D F σ).edgeFinset.card : ℕ) : ℚ) / (N : ℚ)) ≤
        ∑ T ∈ F,
          ((pairProb T (triArc2 T) (triArc1 T) + pairProb T (triArc3 T) (triArc2 T) +
            pairProb T (triArc1 T) (triArc3 T)) -
           (pairReb T (triArc2 T) (triArc1 T) + pairReb T (triArc3 T) (triArc2 T) +
            pairReb T (triArc1 T) (triArc3 T))) := by
      have hcast : ((∑ σ : V ≃ Fin n, (sharedMarkGraph D F σ).edgeFinset.card : ℕ) : ℚ) / (N : ℚ) ≤
          ∑ T ∈ F,
            (((Finset.univ.filter fun σ : V ≃ Fin n =>
                triArc2 T ∈ markedBwdShared D F σ ∧ triArc1 T ∈ markedBwdShared D F σ).card : ℚ) / (N : ℚ) +
             ((Finset.univ.filter fun σ : V ≃ Fin n =>
                triArc3 T ∈ markedBwdShared D F σ ∧ triArc2 T ∈ markedBwdShared D F σ).card : ℚ) / (N : ℚ) +
             ((Finset.univ.filter fun σ : V ≃ Fin n =>
                triArc1 T ∈ markedBwdShared D F σ ∧ triArc3 T ∈ markedBwdShared D F σ).card : ℚ) / (N : ℚ)) := by
        have hq' : ((∑ σ : V ≃ Fin n, (sharedMarkGraph D F σ).edgeFinset.card : ℕ) : ℚ) ≤
            ∑ T ∈ F,
              (((Finset.univ.filter fun σ : V ≃ Fin n =>
                  triArc2 T ∈ markedBwdShared D F σ ∧ triArc1 T ∈ markedBwdShared D F σ).card : ℚ) +
               ((Finset.univ.filter fun σ : V ≃ Fin n =>
                  triArc3 T ∈ markedBwdShared D F σ ∧ triArc2 T ∈ markedBwdShared D F σ).card : ℚ) +
               ((Finset.univ.filter fun σ : V ≃ Fin n =>
                  triArc1 T ∈ markedBwdShared D F σ ∧ triArc3 T ∈ markedBwdShared D F σ).card : ℚ)) := by
          exact_mod_cast hsum_le
        have hdiv := div_le_div_of_nonneg_right hq' (le_of_lt hN_pos)
        rw [Finset.sum_div] at hdiv
        exact hdiv.trans (le_of_eq (Finset.sum_congr rfl fun T _ => by ring))
      refine hcast.trans (Finset.sum_le_sum fun T hTF => ?_)
      have hb1 := hpair_step T hTF (triArc2 T) (triArc1 T) (triArc2_mem T) (triArc1_mem T) rfl
      have hb2 := hpair_step T hTF (triArc3 T) (triArc2 T) (triArc3_mem T) (triArc2_mem T) rfl
      have hb3 := hpair_step T hTF (triArc1 T) (triArc3 T) (triArc1_mem T) (triArc3_mem T) rfl
      linarith
    -- Lower-bound the rebate sum `∑ T ∈ F, (1/5) * (pairReb ...)` by `∑ e ∈ sharedArcs, 1_{h=1} * mixedRebate (k_e)`!
    have hreb_ge :
        ∑ e ∈ sharedArcs D F, (if mixedCount D F e = 1 then mixedRebate (arcMult D F e) else 0) ≤
        ∑ T ∈ F, (1 / 5 : ℚ) *
          (pairReb T (triArc2 T) (triArc1 T) + pairReb T (triArc3 T) (triArc2 T) +
            pairReb T (triArc1 T) (triArc3 T)) := by
      -- On every pure row `T`, the 3 pairs contribute at least `∑ e ∈ triArcs D T, (if h_e = 1 then (7/50) * p_{k_e, 3} else 0)`.
      have hper_pure : ∀ T ∈ pureRows D F,
          ∑ e ∈ triArcs D T, (if mixedCount D F e = 1 then (7 / 50 : ℚ) * jointProb (arcMult D F e) 3 else 0) ≤
          (1 / 5 : ℚ) *
            (pairReb T (triArc2 T) (triArc1 T) + pairReb T (triArc3 T) (triArc2 T) +
              pairReb T (triArc1 T) (triArc3 T)) := by
        intro T hTp
        have hall2 : ∀ e ∈ triArcs D T, 2 ≤ arcMult D F e := (Finset.mem_filter.mp hTp).2
        have h1Sh : triArc1 T ∈ sharedArcs D F := mem_sharedArcs_iff.mpr (hall2 _ (mem_triArcs.mpr (triArc1_mem T)))
        have h2Sh : triArc2 T ∈ sharedArcs D F := mem_sharedArcs_iff.mpr (hall2 _ (mem_triArcs.mpr (triArc2_mem T)))
        have h3Sh : triArc3 T ∈ sharedArcs D F := mem_sharedArcs_iff.mpr (hall2 _ (mem_triArcs.mpr (triArc3_mem T)))
        have hk1 : 2 ≤ arcMult D F (triArc1 T) ∧ arcMult D F (triArc1 T) ≤ 3 :=
          ⟨mem_sharedArcs_iff.mp h1Sh, hcap _⟩
        have hk2 : 2 ≤ arcMult D F (triArc2 T) ∧ arcMult D F (triArc2 T) ≤ 3 :=
          ⟨mem_sharedArcs_iff.mp h2Sh, hcap _⟩
        have hk3 : 2 ≤ arcMult D F (triArc3 T) ∧ arcMult D F (triArc3 T) ≤ 3 :=
          ⟨mem_sharedArcs_iff.mp h3Sh, hcap _⟩
        have ⟨hne12, hne13, hne23⟩ := triArcs_pairwise_ne T
        rw [triArcs_eq_triple T, Finset.sum_insert (by simp [hne12, hne13]), Finset.sum_pair hne23]
        dsimp only [pairReb]
        simp only [h1Sh, h2Sh, h3Sh, and_self, ↓reduceIte]
        have hr1 := redPct1_add_redPct2_of_pure hTp (triArc1 T)
        have hr2 := redPct1_add_redPct2_of_pure hTp (triArc2 T)
        have hr3 := redPct1_add_redPct2_of_pure hTp (triArc3 T)
        have hj1_1 := (jointProb_ge_three hk1.1 hk1.2 hk3.1 hk3.2).1
        have hj1_2 := (jointProb_ge_three hk1.1 hk1.2 hk2.1 hk2.2).2
        have hj2_1 := (jointProb_ge_three hk2.1 hk2.2 hk1.1 hk1.2).1
        have hj2_2 := (jointProb_ge_three hk2.1 hk2.2 hk3.1 hk3.2).2
        have hj3_1 := (jointProb_ge_three hk3.1 hk3.2 hk2.1 hk2.2).1
        have hj3_2 := (jointProb_ge_three hk3.1 hk3.2 hk1.1 hk1.2).2
        have hnn : ∀ r : Fin 3, (0 : ℚ) ≤ (redPct1 r : ℚ) / 100 ∧ (0 : ℚ) ≤ (redPct2 r : ℚ) / 100 :=
          fun r => ⟨by positivity, by positivity⟩
        have h_e1 : (if mixedCount D F (triArc1 T) = 1 then (7 / 50 : ℚ) * jointProb (arcMult D F (triArc1 T)) 3 else 0) ≤
            (1 / 5 : ℚ) * ((redPct1 (arcResCode D F T (triArc1 T)) : ℚ) / 100 *
              jointProb (arcMult D F (triArc1 T)) (arcMult D F (triArc3 T)) +
             (redPct2 (arcResCode D F T (triArc1 T)) : ℚ) / 100 *
              jointProb (arcMult D F (triArc2 T)) (arcMult D F (triArc1 T))) := by
          have h1' : (redPct1 (arcResCode D F T (triArc1 T)) : ℚ) / 100 *
              jointProb (arcMult D F (triArc1 T)) 3 ≤
              (redPct1 (arcResCode D F T (triArc1 T)) : ℚ) / 100 *
              jointProb (arcMult D F (triArc1 T)) (arcMult D F (triArc3 T)) :=
            mul_le_mul_of_nonneg_left hj1_1 (hnn _).1
          have h2' : (redPct2 (arcResCode D F T (triArc1 T)) : ℚ) / 100 *
              jointProb (arcMult D F (triArc1 T)) 3 ≤
              (redPct2 (arcResCode D F T (triArc1 T)) : ℚ) / 100 *
              jointProb (arcMult D F (triArc2 T)) (arcMult D F (triArc1 T)) :=
            mul_le_mul_of_nonneg_left hj1_2 (hnn _).2
          have hsum' : (if mixedCount D F (triArc1 T) = 1 then (7 / 50 : ℚ) * jointProb (arcMult D F (triArc1 T)) 3 else 0) =
              (1 / 5 : ℚ) * (((redPct1 (arcResCode D F T (triArc1 T)) : ℚ) +
                (redPct2 (arcResCode D F T (triArc1 T)) : ℚ)) / 100) * jointProb (arcMult D F (triArc1 T)) 3 := by
            rw [hr1]; split_ifs <;> ring
          linarith
        have h_e2 : (if mixedCount D F (triArc2 T) = 1 then (7 / 50 : ℚ) * jointProb (arcMult D F (triArc2 T)) 3 else 0) ≤
            (1 / 5 : ℚ) * ((redPct1 (arcResCode D F T (triArc2 T)) : ℚ) / 100 *
              jointProb (arcMult D F (triArc2 T)) (arcMult D F (triArc1 T)) +
             (redPct2 (arcResCode D F T (triArc2 T)) : ℚ) / 100 *
              jointProb (arcMult D F (triArc3 T)) (arcMult D F (triArc2 T))) := by
          have h1' := mul_le_mul_of_nonneg_left hj2_1 (hnn (arcResCode D F T (triArc2 T))).1
          have h2' := mul_le_mul_of_nonneg_left hj2_2 (hnn (arcResCode D F T (triArc2 T))).2
          have hsum' : (if mixedCount D F (triArc2 T) = 1 then (7 / 50 : ℚ) * jointProb (arcMult D F (triArc2 T)) 3 else 0) =
              (1 / 5 : ℚ) * (((redPct1 (arcResCode D F T (triArc2 T)) : ℚ) +
                (redPct2 (arcResCode D F T (triArc2 T)) : ℚ)) / 100) * jointProb (arcMult D F (triArc2 T)) 3 := by
            rw [hr2]; split_ifs <;> ring
          linarith
        have h_e3 : (if mixedCount D F (triArc3 T) = 1 then (7 / 50 : ℚ) * jointProb (arcMult D F (triArc3 T)) 3 else 0) ≤
            (1 / 5 : ℚ) * ((redPct1 (arcResCode D F T (triArc3 T)) : ℚ) / 100 *
              jointProb (arcMult D F (triArc3 T)) (arcMult D F (triArc2 T)) +
             (redPct2 (arcResCode D F T (triArc3 T)) : ℚ) / 100 *
              jointProb (arcMult D F (triArc1 T)) (arcMult D F (triArc3 T))) := by
          have h1' := mul_le_mul_of_nonneg_left hj3_1 (hnn (arcResCode D F T (triArc3 T))).1
          have h2' := mul_le_mul_of_nonneg_left hj3_2 (hnn (arcResCode D F T (triArc3 T))).2
          have hsum' : (if mixedCount D F (triArc3 T) = 1 then (7 / 50 : ℚ) * jointProb (arcMult D F (triArc3 T)) 3 else 0) =
              (1 / 5 : ℚ) * (((redPct1 (arcResCode D F T (triArc3 T)) : ℚ) +
                (redPct2 (arcResCode D F T (triArc3 T)) : ℚ)) / 100) * jointProb (arcMult D F (triArc3 T)) 3 := by
            rw [hr3]; split_ifs <;> ring
          linarith
        linarith
      -- On every mixed row `T`, `pairReb = 0`.
      have hnonneg_reb : ∀ T ∈ F,
          0 ≤ (1 / 5 : ℚ) *
            (pairReb T (triArc2 T) (triArc1 T) + pairReb T (triArc3 T) (triArc2 T) +
              pairReb T (triArc1 T) (triArc3 T)) := by
        intro T _
        have hp_nn : ∀ e₁ e₂ : Arc D, 0 ≤ pairReb T e₁ e₂ := fun e₁ e₂ => by
          dsimp only [pairReb]
          split_ifs with hsh
          · have hk := mem_sharedArcs_iff.mp hsh.1; have hk' := hcap e₁
            have hl := mem_sharedArcs_iff.mp hsh.2; have hl' := hcap e₂
            have hjp : 0 ≤ jointProb (arcMult D F e₁) (arcMult D F e₂) := by
              set m1 := arcMult D F e₁
              set m2 := arcMult D F e₂
              have hm1 : m1 ≤ 3 := hk'
              have hm2 : m2 ≤ 3 := hl'
              interval_cases m1 <;> interval_cases m2 <;> norm_num [jointProb]
            exact mul_nonneg (by positivity) hjp
          · exact le_rfl
        have := hp_nn (triArc2 T) (triArc1 T)
        have := hp_nn (triArc3 T) (triArc2 T)
        have := hp_nn (triArc1 T) (triArc3 T)
        linarith
      -- Double-count `(T, e)` with `T ∈ pureRows D F` and `e ∈ triArcs D T`.
      have hdouble :
          ∑ e ∈ sharedArcs D F, (if mixedCount D F e = 1 then mixedRebate (arcMult D F e) else 0) =
          ∑ T ∈ pureRows D F, ∑ e ∈ triArcs D T,
            (if mixedCount D F e = 1 then (7 / 50 : ℚ) * jointProb (arcMult D F e) 3 else 0) := by
        calc ∑ e ∈ sharedArcs D F, (if mixedCount D F e = 1 then mixedRebate (arcMult D F e) else 0)
            = ∑ e ∈ sharedArcs D F,
                (((pureRows D F).filter fun T => triHasArc D T e).card : ℚ) *
                  (if mixedCount D F e = 1 then (7 / 50 : ℚ) * jointProb (arcMult D F e) 3 else 0) := by
              refine Finset.sum_congr rfl fun e heSh => ?_
              by_cases hm1 : mixedCount D F e = 1
              · rw [ite_eq_left hm1, ite_eq_left hm1]
                have hpart : ((mixedRows D F).filter fun T => triHasArc D T e).card +
                    ((pureRows D F).filter fun T => triHasArc D T e).card = arcMult D F e := by
                  have hdisj : Disjoint ((mixedRows D F).filter fun T => triHasArc D T e)
                      ((pureRows D F).filter fun T => triHasArc D T e) :=
                    mixed_pure_partition.1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
                  have hun : ((mixedRows D F).filter fun T => triHasArc D T e) ∪
                      ((pureRows D F).filter fun T => triHasArc D T e) =
                      F.filter fun T => triHasArc D T e := by
                    rw [← Finset.filter_union, mixed_pure_partition.2]
                  rw [← Finset.card_union_of_disjoint hdisj, hun]; rfl
                have hpure_eq : ((pureRows D F).filter fun T => triHasArc D T e).card = arcMult D F e - 1 := by
                  dsimp only [mixedCount] at hm1; omega
                rw [hpure_eq]; dsimp only [mixedRebate]; ring
              · rw [ite_eq_right hm1, ite_eq_right hm1, mul_zero]
          _ = ∑ e ∈ sharedArcs D F, ∑ T ∈ pureRows D F,
                if triHasArc D T e then
                  (if mixedCount D F e = 1 then (7 / 50 : ℚ) * jointProb (arcMult D F e) 3 else 0)
                else 0 := by
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
          _ = ∑ T ∈ pureRows D F, ∑ e ∈ sharedArcs D F,
                if triHasArc D T e then
                  (if mixedCount D F e = 1 then (7 / 50 : ℚ) * jointProb (arcMult D F e) 3 else 0)
                else 0 := Finset.sum_comm
          _ = ∑ T ∈ pureRows D F, ∑ e ∈ triArcs D T,
                (if mixedCount D F e = 1 then (7 / 50 : ℚ) * jointProb (arcMult D F e) 3 else 0) := by
              refine Finset.sum_congr rfl fun T hTp => ?_
              rw [← Finset.sum_filter]
              congr 1; ext e
              simp only [Finset.mem_filter, mem_triArcs, mem_sharedArcs_iff]
              exact ⟨fun h => h.2, fun h => ⟨(Finset.mem_filter.mp hTp).2 e (mem_triArcs.mpr h), h⟩⟩
      calc ∑ e ∈ sharedArcs D F, (if mixedCount D F e = 1 then mixedRebate (arcMult D F e) else 0)
          = ∑ T ∈ pureRows D F, ∑ e ∈ triArcs D T,
              (if mixedCount D F e = 1 then (7 / 50 : ℚ) * jointProb (arcMult D F e) 3 else 0) := hdouble
        _ ≤ ∑ T ∈ pureRows D F, (1 / 5 : ℚ) *
              (pairReb T (triArc2 T) (triArc1 T) + pairReb T (triArc3 T) (triArc2 T) +
                pairReb T (triArc1 T) (triArc3 T)) := Finset.sum_le_sum hper_pure
        _ ≤ ∑ T ∈ F, (1 / 5 : ℚ) *
              (pairReb T (triArc2 T) (triArc1 T) + pairReb T (triArc3 T) (triArc2 T) +
                pairReb T (triArc1 T) (triArc3 T)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T hTF _ => hnonneg_reb T hTF
    have hmul5 := mul_le_mul_of_nonneg_left hq_edge (by norm_num : (0 : ℚ) ≤ 1 / 5)
    rw [Finset.mul_sum] at hmul5
    have hsub_split :
        (∑ T ∈ F, (1 / 5 : ℚ) *
          ((pairProb T (triArc2 T) (triArc1 T) + pairProb T (triArc3 T) (triArc2 T) +
            pairProb T (triArc1 T) (triArc3 T)) -
           (pairReb T (triArc2 T) (triArc1 T) + pairReb T (triArc3 T) (triArc2 T) +
            pairReb T (triArc1 T) (triArc3 T)))) =
        (∑ T ∈ F, (1 / 5 : ℚ) *
          (pairProb T (triArc2 T) (triArc1 T) + pairProb T (triArc3 T) (triArc2 T) +
            pairProb T (triArc1 T) (triArc3 T))) -
        (∑ T ∈ F, (1 / 5 : ℚ) *
          (pairReb T (triArc2 T) (triArc1 T) + pairReb T (triArc3 T) (triArc2 T) +
            pairReb T (triArc1 T) (triArc3 T))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun T _ => by ring
    rw [hsub_split] at hmul5
    linarith
  -- Step 4: Combine all terms and apply `singleArc_surplus_bound` per shared arc `e ∈ sharedArcs D F`!
  have hcombined_arc :
      ∑ e ∈ sharedArcs D F,
        ((1 / 2 : ℚ) - (3 / 5 : ℚ) *
          singleMarkProb (arcMult D F e) (mixedCount D F e)
            ((mixedRows D F).filter fun T => triHasArc D T e ∧ isBelowPresc D F e T).card -
         (if mixedCount D F e = 2 then (1 / 60 : ℚ) else 0) -
         (if mixedCount D F e = 1 then mixedRebate (arcMult D F e) else 0)) ≤
      ∑ e ∈ sharedArcs D F,
        (((1 / 2 : ℚ) - (3 : ℚ) / (5 * ((arcMult D F e + 2 : ℕ) : ℚ))) +
          (mixedCount D F e : ℚ) * arcMixedAdj (arcMult D F e)) := by
    refine Finset.sum_le_sum fun e heSh => ?_
    have hk2 : 2 ≤ arcMult D F e := mem_sharedArcs_iff.mp heSh
    have hk3 : arcMult D F e ≤ 3 := hcap e
    have hh_le : mixedCount D F e ≤ arcMult D F e :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    have ha_le : ((mixedRows D F).filter fun T => triHasArc D T e ∧ isBelowPresc D F e T).card ≤
        mixedCount D F e :=
      Finset.card_le_card fun T hT =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2.1⟩
    exact singleArc_surplus_bound hk2 hk3 hh_le ha_le
  -- Step 5: Redistribute the shared-arc sums back to rows `T ∈ F` and match `coverCharge3`!
  have hbase_redist :
      ∑ e ∈ sharedArcs D F, ((1 / 2 : ℚ) - (3 : ℚ) / (5 * ((arcMult D F e + 2 : ℕ) : ℚ))) =
      ∑ T ∈ F,
        ((if 2 ≤ arcMult D F (triArc1 T) then arcBaseShare (arcMult D F (triArc1 T)) else 0) +
         (if 2 ≤ arcMult D F (triArc2 T) then arcBaseShare (arcMult D F (triArc2 T)) else 0) +
         (if 2 ≤ arcMult D F (triArc3 T) then arcBaseShare (arcMult D F (triArc3 T)) else 0)) := by
    calc ∑ e ∈ sharedArcs D F, ((1 / 2 : ℚ) - (3 : ℚ) / (5 * ((arcMult D F e + 2 : ℕ) : ℚ)))
        = ∑ e ∈ sharedArcs D F, (arcMult D F e : ℚ) * arcBaseShare (arcMult D F e) := by
          refine Finset.sum_congr rfl fun e heSh => ?_
          have hne0 : (arcMult D F e : ℚ) ≠ 0 := by
            have := mem_sharedArcs_iff.mp heSh; positivity
          dsimp only [arcBaseShare]; field_simp [hne0]
      _ = ∑ e ∈ sharedArcs D F, ∑ T ∈ F,
            if triHasArc D T e then arcBaseShare (arcMult D F e) else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
      _ = ∑ T ∈ F, ∑ e ∈ sharedArcs D F,
            if triHasArc D T e then arcBaseShare (arcMult D F e) else 0 := Finset.sum_comm
      _ = ∑ T ∈ F, ∑ e ∈ triArcs D T,
            if 2 ≤ arcMult D F e then arcBaseShare (arcMult D F e) else 0 := by
          refine Finset.sum_congr rfl fun T hTF => ?_
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          congr 1; ext e
          simp only [Finset.mem_filter, mem_triArcs, mem_sharedArcs_iff, and_comm]
      _ = _ := Finset.sum_congr rfl fun T _ => by
          have ⟨h12, h13, h23⟩ := triArcs_pairwise_ne T
          rw [triArcs_eq_triple T, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
  have hmix_redist :
      ∑ e ∈ sharedArcs D F, (mixedCount D F e : ℚ) * arcMixedAdj (arcMult D F e) =
      ∑ T ∈ mixedRows D F,
        ((if 2 ≤ arcMult D F (triArc1 T) then arcMixedAdj (arcMult D F (triArc1 T)) else 0) +
         (if 2 ≤ arcMult D F (triArc2 T) then arcMixedAdj (arcMult D F (triArc2 T)) else 0) +
         (if 2 ≤ arcMult D F (triArc3 T) then arcMixedAdj (arcMult D F (triArc3 T)) else 0)) := by
    calc ∑ e ∈ sharedArcs D F, (mixedCount D F e : ℚ) * arcMixedAdj (arcMult D F e)
        = ∑ e ∈ sharedArcs D F, ∑ T ∈ mixedRows D F,
            if triHasArc D T e then arcMixedAdj (arcMult D F e) else 0 := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; rfl
      _ = ∑ T ∈ mixedRows D F, ∑ e ∈ sharedArcs D F,
            if triHasArc D T e then arcMixedAdj (arcMult D F e) else 0 := Finset.sum_comm
      _ = ∑ T ∈ mixedRows D F, ∑ e ∈ triArcs D T,
            if 2 ≤ arcMult D F e then arcMixedAdj (arcMult D F e) else 0 := by
          refine Finset.sum_congr rfl fun T _ => ?_
          rw [← Finset.sum_filter, ← Finset.sum_filter]
          congr 1; ext e
          simp only [Finset.mem_filter, mem_triArcs, mem_sharedArcs_iff, and_comm]
      _ = _ := Finset.sum_congr rfl fun T _ => by
          have ⟨h12, h13, h23⟩ := triArcs_pairwise_ne T
          rw [triArcs_eq_triple T, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
  have hmix_to_F :
      (∑ _T ∈ mixedRows D F, (1 / 6 : ℚ)) +
        ∑ T ∈ mixedRows D F,
          ((if 2 ≤ arcMult D F (triArc1 T) then arcMixedAdj (arcMult D F (triArc1 T)) else 0) +
           (if 2 ≤ arcMult D F (triArc2 T) then arcMixedAdj (arcMult D F (triArc2 T)) else 0) +
           (if 2 ≤ arcMult D F (triArc3 T) then arcMixedAdj (arcMult D F (triArc3 T)) else 0)) =
      ∑ T ∈ F,
        if arcMult D F (triArc1 T) = 1 ∨ arcMult D F (triArc2 T) = 1 ∨ arcMult D F (triArc3 T) = 1 then
          (1 / 6 : ℚ) +
          (if 2 ≤ arcMult D F (triArc1 T) then arcMixedAdj (arcMult D F (triArc1 T)) else 0) +
          (if 2 ≤ arcMult D F (triArc2 T) then arcMixedAdj (arcMult D F (triArc2 T)) else 0) +
          (if 2 ≤ arcMult D F (triArc3 T) then arcMixedAdj (arcMult D F (triArc3 T)) else 0)
        else 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_filter]
    have hfilt : F.filter (fun T => arcMult D F (triArc1 T) = 1 ∨
        arcMult D F (triArc2 T) = 1 ∨ arcMult D F (triArc3 T) = 1) = mixedRows D F := by
      ext T; simp only [mixedRows, Finset.mem_filter, triArcs_eq_triple T, Finset.mem_insert,
        Finset.mem_singleton]
      exact ⟨fun ⟨hTF, h⟩ => ⟨hTF, by rcases h with h | h | h <;> [exact ⟨_, Or.inl rfl, h⟩;
        exact ⟨_, Or.inr (Or.inl rfl), h⟩; exact ⟨_, Or.inr (Or.inr rfl), h⟩]⟩,
        fun ⟨hTF, e, he, h1⟩ => ⟨hTF, by rcases he with rfl | rfl | rfl <;> tauto⟩⟩
    rw [hfilt]
    exact Finset.sum_congr rfl fun T _ => by ring
  -- Final assembly!
  have htau_rhs :
      (tauSel D F : ℚ) ≤
        (∑ T ∈ F,
          ((if 2 ≤ arcMult D F (triArc1 T) then arcBaseShare (arcMult D F (triArc1 T)) else 0) +
           (if 2 ≤ arcMult D F (triArc2 T) then arcBaseShare (arcMult D F (triArc2 T)) else 0) +
           (if 2 ≤ arcMult D F (triArc3 T) then arcBaseShare (arcMult D F (triArc3 T)) else 0))) +
        (∑ T ∈ F, (1 / 5 : ℚ) *
          (pairProb T (triArc2 T) (triArc1 T) + pairProb T (triArc3 T) (triArc2 T) +
            pairProb T (triArc1 T) (triArc3 T))) +
        (∑ T ∈ F,
          if arcMult D F (triArc1 T) = 1 ∨ arcMult D F (triArc2 T) = 1 ∨ arcMult D F (triArc3 T) = 1 then
            (1 / 6 : ℚ) +
            (if 2 ≤ arcMult D F (triArc1 T) then arcMixedAdj (arcMult D F (triArc1 T)) else 0) +
            (if 2 ≤ arcMult D F (triArc2 T) then arcMixedAdj (arcMult D F (triArc2 T)) else 0) +
            (if 2 ≤ arcMult D F (triArc3 T) then arcMixedAdj (arcMult D F (triArc3 T)) else 0)
          else 0) := by
    rw [hE_bwd, hE_mark, hE_req] at hsum_q
    rw [← hbase_redist, ← hmix_to_F, ← hmix_redist]
    have hsplit_arc :
        (∑ _e ∈ sharedArcs D F, (1 / 2 : ℚ)) -
        (3 / 5 : ℚ) * (∑ e ∈ sharedArcs D F,
          singleMarkProb (arcMult D F e) (mixedCount D F e)
            ((mixedRows D F).filter fun T => triHasArc D T e ∧ isBelowPresc D F e T).card) -
        (∑ e ∈ sharedArcs D F, (if mixedCount D F e = 2 then (1 / 60 : ℚ) else 0)) -
        (∑ e ∈ sharedArcs D F, (if mixedCount D F e = 1 then mixedRebate (arcMult D F e) else 0)) =
        ∑ e ∈ sharedArcs D F,
          ((1 / 2 : ℚ) - (3 / 5 : ℚ) *
            singleMarkProb (arcMult D F e) (mixedCount D F e)
              ((mixedRows D F).filter fun T => triHasArc D T e ∧ isBelowPresc D F e T).card -
           (if mixedCount D F e = 2 then (1 / 60 : ℚ) else 0) -
           (if mixedCount D F e = 1 then mixedRebate (arcMult D F e) else 0)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    rw [Finset.sum_add_distrib] at hcombined_arc
    linarith
  refine htau_rhs.trans (le_of_eq ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hTF => ?_
  have ⟨hnb1, hnb2, _⟩ := no_bookRow_mult_ge_two hnob hTF
  have heq := coverCharge3_unsorted_eq
    (arcMult_pos_of_mem hTF (triArc1_mem T)) (hcap _)
    (arcMult_pos_of_mem hTF (triArc2_mem T)) (hcap _)
    (arcMult_pos_of_mem hTF (triArc3_mem T)) (hcap _)
    hnb1 hnb2
  rw [sortedMult, heq]
  simp only [pairProb, mem_sharedArcs_iff]

end JointMarkCoverBound

/-! ## Section 5: Headline Cap-3 (`25τ ≤ 49ν`), Exact-3 (`50τ ≤ 93ν`) & Glued Hierarchy Theorems -/

section HeadlineTheorems

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sortedMult_bounds {D : Digraph V} {F : Finset (DirTri D)}
    (hcap : MultCap D F 3) (hnob : ¬ HasBookRow D F) {T : DirTri D} (hTF : T ∈ F) :
    let p := sortedMult D F T
    1 ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ 2 ≤ p.2.1 ∧ p.2.1 ≤ p.2.2 ∧ p.2.2 ≤ 3 := by
  have ha1 := arcMult_pos_of_mem hTF (triArc1_mem T)
  have hb1 := arcMult_pos_of_mem hTF (triArc2_mem T)
  have hc1 := arcMult_pos_of_mem hTF (triArc3_mem T)
  have ha3 : arcMult D F (triArc1 T) ≤ 3 := hcap (triArc1 T)
  have hb3 : arcMult D F (triArc2 T) ≤ 3 := hcap (triArc2 T)
  have hc3 : arcMult D F (triArc3 T) ≤ 3 := hcap (triArc3 T)
  have ⟨hnb1, hnb2, hnb3⟩ := no_bookRow_mult_ge_two hnob hTF
  dsimp only [sortedMult, sort3]
  refine ⟨by omega, by omega, ?_, by omega, by omega⟩
  by_cases ha : arcMult D F (triArc1 T) = 1
  · have := hnb1 ha; omega
  · by_cases hb : arcMult D F (triArc2 T) = 1
    · have := hnb2 hb; omega
    · by_cases hc : arcMult D F (triArc3 T) = 1
      · have := hnb3 hc; omega
      · omega

/-- **HEADLINE THEOREM (Astra #128 §6 — Selected Oriented Cap-3 `25τ ≤ 49ν`):**
For EVERY finite oriented graph `D` and EVERY selected family `F` of directed triangles with
arc multiplicity `≤ 3` (`MultCap D F 3`):
`25 * tauSel D F ≤ 49 * nuSel D F`. -/
theorem oriented_multLeThree_sel_tuza_49_25 {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hcap : MultCap D F 3) :
    25 * tauSel D F ≤ 49 * nuSel D F := by
  have hmain : ∀ (n : ℕ) (F : Finset (DirTri D)), F.card = n → MultCap D F 3 →
      25 * tauSel D F ≤ 49 * nuSel D F := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro F hcard hcapF
      by_cases hbook : HasBookRow D F
      · obtain ⟨T₀, hT₀, e₁, e₂, e₃, harcs, hm1, hm2⟩ := hbook
        let F' := F \ (F.filter fun T => triHasArc D T e₃)
        have hlt : F'.card < n := by
          rw [← hcard]
          exact (book_reduction_defect_drop hT₀ harcs hm1 hm2).1
        have hchild := ih F'.card hlt F' rfl (multCap_subset Finset.sdiff_subset hcapF)
        exact book_peel_preserves_ratio (by omega : 25 ≤ 49) hT₀ harcs hm1 hm2 hchild
      · have hcov := capThree_jointMark_cover_upper_bound hOr hcapF hbook
        have hpack := capThree_packing_weight_lower_bound hcapF
        have hpt : ∑ T ∈ F, (25 : ℚ) * coverCharge3 (sortedMult D F T) ≤
            ∑ T ∈ F, (49 : ℚ) * packWeight3 (sortedMult D F T) :=
          Finset.sum_le_sum fun T hTF => by
            have ⟨h1, h2, h3, h4, h5⟩ := sortedMult_bounds hcapF hbook hTF
            exact coverCharge3_le_fortyNine_twentyFifths_packWeight3 h1 h2 h3 h4 h5
        rw [← Finset.mul_sum, ← Finset.mul_sum] at hpt
        have hq : (25 : ℚ) * (tauSel D F : ℚ) ≤ (49 : ℚ) * (nuSel D F : ℚ) := by linarith
        exact_mod_cast hq
  exact hmain F.card F rfl hcap

/-- **HEADLINE THEOREM (Astra #128 §6 — Full Oriented `MultLeThree` `25τ ≤ 49ν`):**
For EVERY finite oriented graph `D` with `MultLeThree D`:
`25 * tauC3 D ≤ 49 * nuC3 D`. -/
theorem oriented_multLeThree_tuza_49_25 {D : Digraph V} (hOr : D.IsOriented)
    (hmult : MultLeThree D) :
    25 * tauC3 D ≤ 49 * nuC3 D := by
  rw [← tauSel_univ_eq_tauC3, ← nuSel_univ_eq_nuC3]
  exact oriented_multLeThree_sel_tuza_49_25 hOr
    (fun e => by simpa [trisContaining] using hmult e)

/-- Exact-3-regular multiplicity predicate on a selected triangle family `F`:
every arc lies in `0` or `3` rows of `F`. -/
def ExactThreeRegSel (D : Digraph V) (F : Finset (DirTri D)) : Prop :=
  ∀ e : Arc D, arcMult D F e = 0 ∨ arcMult D F e = 3

/-- **HEADLINE THEOREM (Astra #128 §6 — Selected Oriented Exact-3 `50τ ≤ 93ν`):**
For EVERY finite oriented graph `D` and EVERY selected exact-multiplicity-3 family `F`:
`50 * tauSel D F ≤ 93 * nuSel D F`. -/
theorem oriented_exactThreeReg_sel_tuza_93_50 {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hreg : ExactThreeRegSel D F) :
    50 * tauSel D F ≤ 93 * nuSel D F := by
  have hcap : MultCap D F 3 := fun e => by
    change arcMult D F e ≤ 3
    rcases hreg e with h0 | h3 <;> omega
  have hnob : ¬ HasBookRow D F := by
    rintro ⟨_, _, e₁, _, _, _, hm1, _⟩
    rcases hreg e₁ with h0 | h3 <;> omega
  have hcov := capThree_jointMark_cover_upper_bound hOr hcap hnob
  have hpack := capThree_packing_weight_lower_bound hcap
  have hall3 : ∀ T ∈ F, sortedMult D F T = (3, 3, 3) := fun T hTF => by
    have m1 : arcMult D F (triArc1 T) = 3 := by
      have hp := arcMult_pos_of_mem hTF (triArc1_mem T)
      rcases hreg (triArc1 T) with h0 | h3 <;> omega
    have m2 : arcMult D F (triArc2 T) = 3 := by
      have hp := arcMult_pos_of_mem hTF (triArc2_mem T)
      rcases hreg (triArc2 T) with h0 | h3 <;> omega
    have m3 : arcMult D F (triArc3 T) = 3 := by
      have hp := arcMult_pos_of_mem hTF (triArc3_mem T)
      rcases hreg (triArc3 T) with h0 | h3 <;> omega
    simp [sortedMult, sort3, m1, m2, m3]
  have hpt : ∑ T ∈ F, (50 : ℚ) * coverCharge3 (sortedMult D F T) ≤
      ∑ T ∈ F, (93 : ℚ) * packWeight3 (sortedMult D F T) :=
    Finset.sum_le_sum fun T hTF => by
      rw [hall3 T hTF]; exact coverCharge3_333_le_ninetyThree_fiftieths
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hpt
  have hq : (50 : ℚ) * (tauSel D F : ℚ) ≤ (93 : ℚ) * (nuSel D F : ℚ) := by linarith
  exact_mod_cast hq

/-- **HEADLINE THEOREM (Astra #128 §6 — Full Oriented `ExactThreeReg` `50τ ≤ 93ν`):**
For EVERY finite oriented graph `D` with `ExactThreeReg D`:
`50 * tauC3 D ≤ 93 * nuC3 D`. -/
theorem oriented_exactThreeReg_tuza_93_50 {D : Digraph V} (hOr : D.IsOriented)
    (hreg : ExactThreeReg D) :
    50 * tauC3 D ≤ 93 * nuC3 D := by
  rw [← tauSel_univ_eq_tauC3, ← nuSel_univ_eq_nuC3]
  exact oriented_exactThreeReg_sel_tuza_93_50 hOr
    (fun e => by simpa [arcMult, trisContaining] using hreg e)

/-- **HEADLINE HIERARCHY THEOREM (Astra #128 §6 — Unbounded-Multiplicity 1-Arc-Glued Cap-3 & Width-3 `25τ ≤ 49ν`):**
For EVERY finite oriented graph `D` and EVERY family `F` in `GluedCapThreeWidthThree D`:
1. Every subfamily `F' ⊆ F` satisfies `25 * tauSel D F' ≤ 49 * nuSel D F'`;
2. Every subfamily `F' ⊆ F` and binary column cost/capacity vector `c : Arc D → {0, 1}` satisfies
   `25 * setTauBin (F'.image (triArcs D)) c ≤ 49 * setNuBin (F'.image (triArcs D)) c`. -/
theorem glued_capThree_and_widthThree_tuza_49_25 {D : Digraph V} (hOr : D.IsOriented)
    {F : Finset (DirTri D)} (hG : GluedCapThreeWidthThree D F) :
    (∀ F' ⊆ F, 25 * tauSel D F' ≤ 49 * nuSel D F') ∧
    (∀ F' ⊆ F, ∀ c : Arc D → ℕ, (∀ e, c e ≤ 1) →
      25 * setTauBin (F'.image (triArcs D)) c ≤ 49 * setNuBin (F'.image (triArcs D)) c) := by
  have hset : ∀ H ⊆ F.image (triArcs D), 25 * setTau H ≤ 49 * setNu H := by
    induction hG with
    | @capThree F₀ hmult =>
      intro H hH
      let F' := F₀.filter fun t => triArcs D t ∈ H
      have hH_eq : F'.image (triArcs D) = H := by
        ext r; simp only [F', Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨t, ⟨_, hr⟩, rfl⟩; exact hr
        · intro hr; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hH hr); exact ⟨t, ⟨ht, hr⟩, rfl⟩
      rw [← hH_eq, ← tauSel_eq_setTau, ← nuSel_eq_setNu]
      exact oriented_multLeThree_sel_tuza_49_25 hOr (multCap_subset (Finset.filter_subset _ _) hmult)
    | @widthThree F₀ h3 =>
      intro H hH
      let F' := F₀.filter fun t => triArcs D t ∈ H
      have hH_eq : F'.image (triArcs D) = H := by
        ext r; simp only [F', Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨t, ⟨_, hr⟩, rfl⟩; exact hr
        · intro hr; obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp (hH hr); exact ⟨t, ⟨ht, hr⟩, rfl⟩
      rw [← hH_eq, ← tauSel_eq_setTau, ← nuSel_eq_setNu]
      have h43 := widthThree_support_hereditary_four_thirds hOr h3 F' (Finset.filter_subset _ _)
      omega
    | @glue F₁ F₂ _ _ hshare ih1 ih2 =>
      have hne1 : ∀ r ∈ F₁.image (triArcs D), r.Nonempty := fun r hr => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr; exact triArcs_nonempty t
      have hne2 : ∀ r ∈ F₂.image (triArcs D), r.Nonempty := fun r hr => by
        obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr; exact triArcs_nonempty t
      have hbi1 : (F₁.image (triArcs D)).biUnion id = usedArcs D F₁ := by
        ext e; simp [usedArcs]
      have hbi2 : (F₂.image (triArcs D)).biUnion id = usedArcs D F₂ := by
        ext e; simp [usedArcs]
      have hgl := (hereditary_oneSharedCol_gluing (a := 25) (b := 49) (by omega) (by omega)
        hne1 hne2 (by rw [hbi1, hbi2]; exact hshare) ih1 ih2).1
      intro H hH
      rw [Finset.image_union] at hH
      exact hgl H hH
  refine ⟨fun F' hF' => ?_, fun F' hF' c hc => ?_⟩
  · rw [tauSel_eq_setTau, nuSel_eq_setNu]
    exact hset (F'.image (triArcs D)) (Finset.image_subset_image hF')
  · have hne' : ∀ r ∈ F'.image (triArcs D), r.Nonempty := fun r hr => by
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hr; exact triArcs_nonempty t
    rw [setTauBin_eq_setTau_filter hne' hc]
    exact hset _ ((@Finset.filter_subset _ (fun r => ∀ e ∈ r, 1 ≤ c e)
      (fun _ => Finset.decidableDforallFinset) _).trans (Finset.image_subset_image hF'))

end HeadlineTheorems

end DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths

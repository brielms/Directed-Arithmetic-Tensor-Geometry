/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/

/-!
# DATG.Targets.BT.K4FourExceptionsCert — Pure-GMP Kernel-Verified Low-Triangle Elimination Certificates

Zero-import, pure-kernel verified proof-tree certificates eliminating 3-low and 2-low directed
triangles in a minimal four-exception Bermond–Thomassen `k = 3` counterexample (`MinCEK3Four`).

All bit operations use exclusively GMP-native `Nat` arithmetic (`Nat.add`, `Nat.sub`, `Nat.mul`,
`Nat.div`, `Nat.mod`, `Nat.pow`, `Nat.beq`, `Nat.ble`), achieving zero trusted evaluation,
zero gaps, and zero general recursion.

A partial orientation on `n ≤ 16` vertices (where `0, 1, 2, 3` are the four out-degree-4 lows and
`4, ..., n - 1` are out-degree-5 highs) is packed into a single `Nat` with stride `16`: arc
`(u, v)` occupies bit `u * 16 + v`.
-/

namespace DATG.Targets.BT.K4FourExceptionsCert

abbrev STRIDE : Nat := 16

/-- Pure-GMP bit test: bit `k` of `g` is `1`. -/
def hasBit (g k : Nat) : Bool :=
  Nat.beq ((g / (2 ^ k)) % 2) 1

/-- Pure-GMP arc test: arc `u → v` is present in `g`. -/
def hasArc (g u v : Nat) : Bool :=
  hasBit g (u * STRIDE + v)

/-- Pure-GMP bit insertion (no carry because `2 ^ k` is added only when bit `k` is `0`). -/
def setBit (g k : Nat) : Nat :=
  if hasBit g k then g else g + 2 ^ k

/-- Insert arc `u → v` into `g`. -/
def addArc (g u v : Nat) : Nat :=
  setBit g (u * STRIDE + v)

/-- Out-degree cap: `4` for lows (`u < 4`), `5` for highs (`4 ≤ u`). -/
def capOf (u : Nat) : Nat :=
  if Nat.ble (u + 1) 4 then 4 else 5

/-- Pure-GMP `k`-bit popcount. -/
def popcountGo : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, x => if Nat.beq x 0 then 0 else (x % 2) + popcountGo k (x / 2)

/-- Extract row `u` (16-bit slice) of `g` using pure GMP division and modulo. -/
def rowMask (g u : Nat) : Nat :=
  (g / (2 ^ (u * STRIDE))) % 65536

/-- Out-degree of vertex `u` in `g`. -/
def rowOutDeg (g u : Nat) : Nat :=
  popcountGo STRIDE (rowMask g u)

/-- Attempt to add arc `u → v`, rejecting loops, out-of-stride indices, opposite arcs, and row-cap
overflows. -/
def tryAddArc (n g u v : Nat) : Option (Nat × Nat) :=
  if Nat.beq u v then none
  else if !Nat.ble (u + 1) STRIDE || !Nat.ble (v + 1) STRIDE then none
  else if hasArc g v u then none
  else
    let n' := max n (max u v + 1)
    let g' := addArc g u v
    if Nat.ble (rowOutDeg g' u) (capOf u) then some (n', g') else none

/-- Attempt to add a list of arcs sequentially. -/
def tryExtend (n g : Nat) : List (Nat × Nat) → Option (Nat × Nat)
  | [] => some (n, g)
  | (u, v) :: rest =>
    match tryAddArc n g u v with
    | none => none
    | some (n', g') => tryExtend n' g' rest

/-- List membership test on `Nat` using GMP `Nat.beq`. -/
def memNatB : List Nat → Nat → Bool
  | [], _ => false
  | x :: r, v => if Nat.beq x v then true else memNatB r v

/-- Duplicate-free list test on `Nat`. -/
def nodupB : List Nat → Bool
  | [] => true
  | x :: r => !memNatB r x && nodupB r

/-- Check that every consecutive pair in a list of vertices is an arc of `g`, closing to `hd`. -/
def checkWalkClose (g hd : Nat) : List Nat → Bool
  | [] => false
  | [x] => hasArc g x hd
  | x :: y :: r => hasArc g x y && checkWalkClose g hd (y :: r)

/-- Check that `c` is a directed cycle of length `≥ 2` in `g` on vertices `< n`. -/
def checkCycle (n g : Nat) (c : List Nat) : Bool :=
  match c with
  | [] => false
  | [_] => false
  | hd :: tl =>
    c.all (fun u => Nat.ble (u + 1) n) && checkWalkClose g hd (hd :: tl)

/-- Check that `a, b, c` are pairwise distinct vertices `< n` forming a directed triangle in `g`. -/
def checkTri (n g a b c : Nat) : Bool :=
  Nat.ble (a + 1) n && Nat.ble (b + 1) n && Nat.ble (c + 1) n &&
  !Nat.beq a b && !Nat.beq b c && !Nat.beq c a &&
  hasArc g a b && hasArc g b c && hasArc g c a

/-- Disqualification certificate for a low `w ∈ {0, 1, 2, 3}` in Triangle Equation (2):
either `w ∈ T`, or `w` has `2` in-neighbors in `T`, or `w` has `3` out-neighbors outside `T`,
or `w` is counted as a potential double-hitter. -/
inductive LowDisq where
  | inTri
  | in2 (t1 t2 : Nat)
  | out3 (y1 y2 y3 : Nat)
  | pot
  deriving Repr

/-- Verify a single low's disqualification certificate and return `some 0` (disqualified) or
`some 1` (counted as potential), or `none` if invalid. -/
def checkOneLowDisq (n g a b c w : Nat) : LowDisq → Option Nat
  | .inTri =>
    if Nat.beq w a || Nat.beq w b || Nat.beq w c then some 0 else none
  | .in2 t1 t2 =>
    let inT1 := Nat.beq t1 a || Nat.beq t1 b || Nat.beq t1 c
    let inT2 := Nat.beq t2 a || Nat.beq t2 b || Nat.beq t2 c
    if inT1 && inT2 && !Nat.beq t1 t2 && hasArc g t1 w && hasArc g t2 w then some 0 else none
  | .out3 y1 y2 y3 =>
    let okY (y : Nat) : Bool :=
      Nat.ble (y + 1) n && !Nat.beq y a && !Nat.beq y b && !Nat.beq y c && hasArc g w y
    if okY y1 && okY y2 && okY y3 &&
       !Nat.beq y1 y2 && !Nat.beq y2 y3 && !Nat.beq y1 y3 then some 0 else none
  | .pot => some 1

/-- Verify the four low-disqualification certificates for `w = 0, 1, 2, 3` and return total potential
double-hitter count. -/
def checkLowDisqs (n g a b c : Nat) : List LowDisq → Option Nat
  | [d0, d1, d2, d3] =>
    match checkOneLowDisq n g a b c 0 d0,
          checkOneLowDisq n g a b c 1 d1,
          checkOneLowDisq n g a b c 2 d2,
          checkOneLowDisq n g a b c 3 d3 with
    | some p0, some p1, some p2, some p3 => some (p0 + p1 + p2 + p3)
    | _, _, _, _ => none
  | _ => none

/-- Deterministic surviving targets for Triangle Supporter Rule (1) on `(a, b, c)`. -/
def supportTargetsForLow (n g a b c w : Nat) : List (Nat × Nat) :=
  if Nat.beq w a || Nat.beq w b || Nat.beq w c then []
  else
    let opts : List (Option (Nat × Nat)) :=
      [ tryExtend n g [(w, a), (w, b), (w, c)],
        tryExtend n g [(a, w), (w, b), (w, c)],
        tryExtend n g [(b, w), (w, a), (w, c)],
        tryExtend n g [(c, w), (w, a), (w, b)] ]
    opts.filterMap id

def supportTargets (n g a b c : Nat) : List (Nat × Nat) :=
  supportTargetsForLow n g a b c 0 ++
  supportTargetsForLow n g a b c 1 ++
  supportTargetsForLow n g a b c 2 ++
  supportTargetsForLow n g a b c 3

/-- Deterministic surviving targets for Witness Triangle Rule on `(a, b, c)` and dominator `z`. -/
def witnessTargetsForI (n g z i : Nat) : List (Nat × Nat) :=
  (List.range (n + 1)).filterMap fun j => tryExtend n g [(i, j), (j, z)]

def witnessTargets (n g a b c z : Nat) : List (Nat × Nat) :=
  witnessTargetsForI n g z a ++ witnessTargetsForI n g z b ++ witnessTargetsForI n g z c

/-- Deterministic surviving targets for High-Dominator Count Rule (2) on `(a, b, c)` avoiding `ds`. -/
def countTargets (n g a b c : Nat) (ds : List Nat) : List (Nat × Nat) :=
  (List.range (n + 1)).filterMap fun z =>
    if Nat.beq z a || Nat.beq z b || Nat.beq z c || memNatB ds z then none
    else tryExtend n g [(z, a), (z, b), (z, c)]

/-- Proof-tree certificate for eliminating a partial orientation state `(n, g)`. -/
inductive Proof where
  | biclique (u1 u2 u3 v1 v2 v3 : Nat)
  | prior (a b c : Nat)
  | packing (c1 c2 c3 : List Nat)
  | support (a b c : Nat) (brs : List Proof)
  | witness (a b c z : Nat) (brs : List Proof)
  | count (a b c : Nat) (ds : List Nat) (disq : List LowDisq) (brs : List Proof)

mutual
/-- Pure-GMP structural verifier for a low-triangle elimination proof tree. -/
def checkProof (allowPrior : Bool) (n g : Nat) : Proof → Bool
  | .biclique u1 u2 u3 v1 v2 v3 =>
    Nat.ble (u1 + 1) n && Nat.ble (u2 + 1) n && Nat.ble (u3 + 1) n &&
    Nat.ble (v1 + 1) n && Nat.ble (v2 + 1) n && Nat.ble (v3 + 1) n &&
    !Nat.beq u1 u2 && !Nat.beq u2 u3 && !Nat.beq u1 u3 &&
    !Nat.beq v1 v2 && !Nat.beq v2 v3 && !Nat.beq v1 v3 &&
    hasArc g u1 v1 && hasArc g u1 v2 && hasArc g u1 v3 &&
    hasArc g u2 v1 && hasArc g u2 v2 && hasArc g u2 v3 &&
    hasArc g u3 v1 && hasArc g u3 v2 && hasArc g u3 v3
  | .prior a b c =>
    allowPrior &&
    Nat.ble (a + 1) 4 && Nat.ble (b + 1) 4 && Nat.ble (c + 1) 4 &&
    checkTri n g a b c
  | .packing c1 c2 c3 =>
    checkCycle n g c1 && checkCycle n g c2 && checkCycle n g c3 &&
    nodupB (c1 ++ c2 ++ c3)
  | .support a b c brs =>
    if checkTri n g a b c then
      checkList allowPrior (supportTargets n g a b c) brs
    else false
  | .witness a b c z brs =>
    if Nat.ble (n + 1) STRIDE && checkTri n g a b c &&
       Nat.ble (z + 1) n && hasArc g z a && hasArc g z b && hasArc g z c then
      checkList allowPrior (witnessTargets n g a b c z) brs
    else false
  | .count a b c ds disq brs =>
    if Nat.ble (n + 1) STRIDE && checkTri n g a b c && nodupB ds &&
       ds.all (fun d => Nat.ble 4 d && Nat.ble (d + 1) n &&
         hasArc g d a && hasArc g d b && hasArc g d c) then
      match checkLowDisqs n g a b c disq with
      | some pot =>
        if Nat.ble (ds.length + pot + 1) 3 then
          checkList allowPrior (countTargets n g a b c ds) brs
        else false
      | none => false
    else false

def checkList (allowPrior : Bool) : List (Nat × Nat) → List Proof → Bool
  | [], [] => true
  | (n', g') :: ts, p :: ps => checkProof allowPrior n' g' p && checkList allowPrior ts ps
  | _, _ => false
end

/-- Starting 3-low state on `5` vertices:
`0 → 1 → 2 → 0`, `3 → {0, 1, 2}`, `0 → 4 → 3`, `{0, 1, 2} → 4` (rows `(18, 20, 17, 7, 8)`). -/
def startThreeLowG : Nat := 147575922987529142290

/-- Starting 2-low state on `5` vertices:
`0 → 1 → 4 → 0` (rows `(2, 16, 0, 0, 1)`). -/
def startTwoLowG : Nat := 18446744073710600194

/-! ## Part 1: 3-Low Triangle Elimination Certificate (`240` nodes, `max_n = 10`) -/

private def p3_0 : Proof :=
  (.witness 0 4 3 6 [(.support 1 6 3 []), (.support 0 7 6 [(.support 1 6 3 []), (.support 2 6 3 [(.support 1 6 3 [])]), (.support 2 7 6 [(.support 1 6 3 []), (.biclique 3 5 6 0 1 2), (.support 3 7 5 [])]), (.support 3 7 5 [])]), (.packing [1, 4, 3] [7, 5, 2] [8, 6, 0]), (.packing [1, 4, 3] [7, 5, 2] [9, 6, 0]), (.support 0 7 6 [(.support 1 6 3 []), (.support 2 6 3 [(.support 1 6 3 [])]), (.support 2 7 6 [(.support 1 6 3 []), (.biclique 3 5 6 0 1 2), (.support 3 7 5 [])]), (.support 3 7 5 [])]), (.count 4 8 5 [] [.pot, (.in2 5 8), .pot, (.in2 4 5)] [(.support 4 8 5 [(.packing [1, 4, 3] [7, 5, 2] [8, 6, 0]), (.support 2 8 5 [(.support 3 8 5 [])])])]), (.support 4 9 6 [(.packing [1, 4, 3] [7, 5, 2] [9, 6, 0]), (.support 1 6 3 []), (.packing [1, 9, 6] [4, 3, 0] [7, 5, 2]), (.support 2 6 3 [(.packing [1, 6, 3] [7, 5, 0] [4, 9, 2])]), (.packing [1, 4, 3] [7, 5, 0] [9, 6, 2])]), (.support 1 6 3 []), (.support 2 6 3 [(.support 1 6 3 [])]), (.support 3 7 5 []), (.support 3 8 5 []), (.support 3 9 6 [])])

private def p3_1 : Proof :=
  (.count 1 7 5 [] [.pot, .inTri, (.in2 1 5), .pot] [p3_0])

private def p3_2 : Proof :=
  (.support 2 7 5 [(.support 1 5 3 []), (.support 1 5 3 []), p3_1, (.support 3 7 5 [(.support 1 5 3 [])])])

private def p3_3 : Proof :=
  (.support 0 7 5 [(.support 1 5 3 []), (.support 2 5 3 [(.support 1 5 3 [])]), (.support 2 5 3 [(.support 1 5 3 [])]), p3_2, (.support 3 7 5 [(.support 1 5 3 []), (.support 2 5 3 [(.support 1 5 3 [])])])])

private def p3_4 : Proof :=
  (.witness 1 7 5 8 [(.support 2 8 5 [(.support 3 8 5 [])]), (.support 4 8 5 [(.support 0 8 5 [(.support 2 8 5 [(.support 3 8 5 [])]), (.support 3 8 5 [])]), (.support 2 8 5 [(.support 3 8 5 [])])]), (.packing [1, 6, 8] [4, 3, 0] [7, 5, 2]), (.packing [1, 9, 8] [4, 3, 0] [7, 5, 2]), (.support 3 8 5 []), (.support 0 7 6 [(.packing [1, 6, 8] [4, 3, 0] [7, 5, 2]), (.support 2 6 3 [(.packing [1, 6, 8] [4, 3, 0] [7, 5, 2])]), (.support 2 7 6 [(.packing [1, 6, 8] [4, 3, 0] [7, 5, 2]), (.support 3 7 5 [])]), (.support 3 7 5 [])]), (.support 7 9 8 [(.support 0 8 5 [(.packing [1, 4, 3] [7, 9, 0] [8, 5, 2]), (.support 3 8 5 [])]), (.packing [1, 4, 3] [7, 5, 2] [9, 8, 0]), (.packing [1, 9, 8] [4, 3, 0] [7, 5, 2]), (.support 2 8 5 [(.support 3 8 5 [])]), (.packing [1, 4, 3] [7, 5, 0] [9, 8, 2])]), (.support 0 8 5 [(.support 2 8 5 [(.support 3 8 5 [])]), (.support 3 8 5 [])]), (.support 2 8 5 [(.support 3 8 5 [])]), (.support 3 8 5 []), (.support 4 8 5 [(.support 0 8 5 [(.support 2 8 5 [(.support 3 8 5 [])]), (.support 3 8 5 [])]), (.support 2 8 5 [(.support 3 8 5 [])])])])

private def p3_5 : Proof :=
  (.count 1 7 5 [] [.pot, .inTri, (.in2 1 5), .pot] [p3_4])

private def p3_6 : Proof :=
  (.support 2 7 5 [(.support 1 5 3 []), (.support 1 5 3 []), p3_5, (.support 3 7 5 [(.support 1 5 3 [])])])

private def p3_7 : Proof :=
  (.support 0 7 5 [(.support 1 5 3 []), (.support 2 5 3 [(.support 1 5 3 [])]), (.support 2 5 3 [(.support 1 5 3 [])]), p3_6, (.support 3 7 5 [(.support 1 5 3 []), (.support 2 5 3 [(.support 1 5 3 [])])])])

private def p3_8 : Proof :=
  (.witness 1 7 5 8 [(.support 2 8 5 [(.support 3 8 5 [])]), (.support 4 8 5 [(.support 0 8 5 [(.support 2 8 5 [(.support 3 8 5 [])]), (.support 3 8 5 [])]), (.support 2 8 5 [(.support 3 8 5 [])])]), (.packing [1, 6, 8] [4, 3, 0] [7, 5, 2]), (.packing [1, 9, 8] [4, 3, 0] [7, 5, 2]), (.support 3 8 5 []), (.support 0 7 6 [(.packing [1, 6, 8] [4, 3, 0] [7, 5, 2]), (.support 2 6 3 [(.packing [1, 6, 8] [4, 3, 0] [7, 5, 2])]), (.support 2 7 6 [(.packing [1, 6, 8] [4, 3, 0] [7, 5, 2]), (.support 3 7 5 [])]), (.support 3 7 5 [])]), (.support 7 9 8 [(.support 0 8 5 [(.packing [1, 4, 3] [7, 9, 0] [8, 5, 2]), (.support 3 8 5 [])]), (.packing [1, 4, 3] [7, 5, 2] [9, 8, 0]), (.packing [1, 9, 8] [4, 3, 0] [7, 5, 2]), (.support 2 8 5 [(.support 3 8 5 [])]), (.packing [1, 4, 3] [7, 5, 0] [9, 8, 2])]), (.support 0 8 5 [(.support 2 8 5 [(.support 3 8 5 [])]), (.support 3 8 5 [])]), (.support 2 8 5 [(.support 3 8 5 [])]), (.support 3 8 5 []), (.support 4 8 5 [(.support 0 8 5 [(.support 2 8 5 [(.support 3 8 5 [])]), (.support 3 8 5 [])]), (.support 2 8 5 [(.support 3 8 5 [])])])])

private def p3_9 : Proof :=
  (.count 1 7 5 [] [.pot, .inTri, (.in2 1 5), .pot] [p3_8])

private def p3_10 : Proof :=
  (.support 0 7 5 [(.support 2 5 3 []), (.support 2 5 3 []), p3_9, (.support 3 7 5 [(.support 2 5 3 [])])])

private def p3_11 : Proof :=
  (.support 1 7 5 [p3_10, (.support 2 5 3 []), (.support 3 7 5 [(.support 2 5 3 [])])])

private def p3_12 : Proof :=
  (.witness 1 7 5 8 [(.support 2 8 5 [(.support 3 8 5 [])]), (.support 4 8 5 [(.support 0 8 5 [(.support 2 8 5 [(.support 3 8 5 [])]), (.support 3 8 5 [])]), (.support 2 8 5 [(.support 3 8 5 [])])]), (.packing [1, 6, 8] [4, 3, 0] [7, 5, 2]), (.packing [1, 9, 8] [4, 3, 0] [7, 5, 2]), (.support 3 8 5 []), (.support 0 7 6 [(.packing [1, 6, 8] [4, 3, 0] [7, 5, 2]), (.support 2 6 3 [(.packing [1, 6, 8] [4, 3, 0] [7, 5, 2])]), (.support 2 7 6 [(.packing [1, 6, 8] [4, 3, 0] [7, 5, 2]), (.support 3 7 5 [])]), (.support 3 7 5 [])]), (.support 7 9 8 [(.support 0 8 5 [(.packing [1, 4, 3] [7, 9, 0] [8, 5, 2]), (.support 3 8 5 [])]), (.packing [1, 4, 3] [7, 5, 2] [9, 8, 0]), (.packing [1, 9, 8] [4, 3, 0] [7, 5, 2]), (.support 2 8 5 [(.support 3 8 5 [])]), (.packing [1, 4, 3] [7, 5, 0] [9, 8, 2])]), (.support 0 8 5 [(.support 2 8 5 [(.support 3 8 5 [])]), (.support 3 8 5 [])]), (.support 2 8 5 [(.support 3 8 5 [])]), (.support 3 8 5 []), (.support 4 8 5 [(.support 0 8 5 [(.support 2 8 5 [(.support 3 8 5 [])]), (.support 3 8 5 [])]), (.support 2 8 5 [(.support 3 8 5 [])])])])

private def p3_13 : Proof :=
  (.support 1 7 5 [p3_12, (.support 3 7 5 [])])

private def p3_14 : Proof :=
  (.count 1 7 5 [] [.pot, .inTri, (.in2 1 5), .pot] [p3_13])

private def p3_15 : Proof :=
  (.support 2 7 5 [(.support 1 5 3 []), (.support 1 5 3 []), p3_14, (.support 3 7 5 [(.support 1 5 3 [])])])

private def p3_16 : Proof :=
  (.support 4 7 5 [p3_7, (.support 1 5 3 []), (.support 1 5 3 []), p3_11, (.support 2 5 3 [(.support 1 5 3 [])]), (.support 2 5 3 [(.support 1 5 3 [])]), p3_15])

private def p3_17 : Proof :=
  (.witness 0 4 3 5 [(.support 1 5 3 []), p3_3, p3_16, (.support 1 5 3 []), (.support 2 5 3 [(.support 1 5 3 [])]), (.support 3 7 5 [(.support 1 5 3 []), (.support 2 5 3 [(.support 1 5 3 [])])])])

private def p3_18 : Proof :=
  (.count 0 4 3 [5] [.inTri, (.in2 0 3), .pot, .inTri] [p3_17])

def certThreeLow : Proof :=
  (.count 0 4 3 [] [.inTri, (.in2 0 3), .pot, .inTri] [p3_18])

/-- Kernel-verified elimination of every 3-low triangle state extending `startThreeLowG`. -/
theorem certThreeLow_valid : checkProof false 5 startThreeLowG certThreeLow = true := by
  decide +kernel

/-! ## Part 2: 2-Low Triangle Elimination Certificate (`587` nodes, `max_n = 9`) -/

private def p2_0 : Proof :=
  (.support 0 5 2 [(.witness 0 5 2 3 [(.prior 0 1 3), (.support 0 6 3 [(.prior 0 1 3), (.support 2 6 3 [(.prior 0 1 3)])]), (.prior 0 1 3), (.support 2 4 3 [(.prior 0 1 3)]), (.support 3 5 6 [(.support 0 6 3 [(.prior 0 1 3), (.support 2 6 3 [(.prior 0 1 3)])]), (.prior 0 1 3), (.count 1 6 3 [] [.pot, .inTri, .pot, .inTri] [(.support 1 6 3 [(.support 0 6 3 [(.support 2 6 3 [])]), (.support 2 6 3 [])])]), (.prior 0 1 3), (.prior 0 1 3)]), (.prior 0 1 3), (.support 2 4 3 [(.prior 0 1 3)]), (.support 2 6 3 [(.prior 0 1 3)])]), (.prior 0 3 2), (.support 0 5 3 [(.prior 0 1 3)]), (.support 2 3 5 [(.prior 0 1 3)])])

private def p2_1 : Proof :=
  (.support 0 5 2 [(.witness 0 5 2 3 [(.prior 0 1 3), (.support 0 6 3 [(.prior 0 1 3), (.support 2 6 3 [(.prior 0 1 3)])]), (.support 2 4 3 [(.prior 0 1 3)]), (.support 3 5 6 [(.support 0 6 3 [(.prior 0 1 3), (.support 2 6 3 [(.prior 0 1 3)])]), (.prior 0 1 3), (.count 1 6 3 [] [.pot, .inTri, .pot, .inTri] [(.support 1 6 3 [(.support 0 6 3 [(.support 2 6 3 [])]), (.support 2 6 3 [])])]), (.prior 0 1 3)]), (.prior 0 1 3), (.support 2 4 3 [(.prior 0 1 3)]), (.support 2 6 3 [(.prior 0 1 3)])]), (.prior 0 3 2), (.support 0 5 3 [(.prior 0 1 3)]), (.support 2 3 5 [(.prior 0 1 3)])])

private def p2_2 : Proof :=
  (.witness 1 5 2 3 [(.support 2 4 3 []), (.count 1 6 3 [] [.pot, .inTri, .pot, .inTri] [(.prior 0 3 2), (.support 1 6 3 [(.prior 0 3 2), (.prior 0 3 2), (.support 0 6 3 [(.support 2 6 3 [])]), (.support 2 6 3 [(.prior 0 3 2)])])]), (.prior 0 3 2), (.support 2 4 3 []), (.support 3 5 6 [(.prior 0 3 2), (.support 0 6 3 [(.support 2 6 3 [])]), (.prior 0 3 2), (.prior 0 3 2), (.count 1 6 3 [] [.pot, .inTri, .pot, .inTri] [(.prior 0 3 2), (.support 1 6 3 [(.prior 0 3 2), (.prior 0 3 2), (.support 0 6 3 [(.support 2 6 3 [])]), (.support 2 6 3 [(.prior 0 3 2)])])])]), (.prior 0 3 2), (.support 2 4 3 []), (.support 2 6 3 [(.prior 0 3 2)])])

private def p2_3 : Proof :=
  (.support 1 5 2 [p2_1, p2_2, (.prior 1 3 2), (.support 1 5 3 [(.prior 0 3 2), (.prior 0 3 2), (.support 0 5 3 [])]), (.support 2 3 5 [(.support 0 5 2 [])])])

private def p2_4 : Proof :=
  (.support 0 5 2 [(.witness 0 5 2 3 [(.prior 0 1 3), (.support 0 6 3 [(.prior 0 1 3), (.support 2 6 3 [(.prior 0 1 3)])]), (.support 3 5 6 [(.support 0 6 3 [(.prior 0 1 3), (.support 2 6 3 [(.prior 0 1 3)])]), (.prior 0 1 3), (.count 1 6 3 [] [.pot, .inTri, .pot, .inTri] [(.count 2 4 5 [] [(.in2 2 4), .pot, .inTri, .pot] [(.support 1 6 3 [(.support 0 6 3 [(.support 2 6 3 [])]), (.support 2 6 3 [])])])]), (.prior 0 1 3)]), (.prior 0 1 3), (.support 2 4 3 [(.prior 0 1 3)]), (.support 2 6 3 [(.prior 0 1 3)])]), (.prior 0 3 2), (.support 0 5 3 [(.prior 0 1 3)]), (.support 2 3 5 [(.prior 0 1 3)])])

private def p2_5 : Proof :=
  (.witness 1 5 2 3 [(.support 2 4 3 []), (.count 1 6 3 [] [.pot, .inTri, .pot, .inTri] [(.prior 0 3 2), (.support 1 6 3 [(.prior 0 3 2), (.prior 0 3 2), (.support 0 6 3 [(.support 2 6 3 [])]), (.support 2 6 3 [(.prior 0 3 2)])])]), (.prior 0 3 2), (.support 3 5 6 [(.prior 0 3 2), (.support 0 6 3 [(.support 2 6 3 [])]), (.prior 0 3 2), (.prior 0 3 2), (.count 1 6 3 [] [.pot, .inTri, .pot, .inTri] [(.prior 0 3 2), (.support 1 6 3 [(.prior 0 3 2), (.prior 0 3 2), (.support 0 6 3 [(.support 2 6 3 [])]), (.support 2 6 3 [(.prior 0 3 2)])])])]), (.prior 0 3 2), (.support 2 4 3 []), (.support 2 6 3 [(.prior 0 3 2)])])

private def p2_6 : Proof :=
  (.support 1 5 2 [p2_4, p2_5, (.prior 1 3 2), (.support 1 5 3 [(.prior 0 3 2), (.prior 0 3 2), (.support 0 5 3 [])]), (.support 2 3 5 [(.support 0 5 2 [])])])

private def p2_7 : Proof :=
  (.witness 2 4 5 3 [(.prior 0 3 2), (.prior 1 3 2), (.support 2 6 3 [(.prior 0 3 2), (.prior 1 3 2)]), (.prior 0 3 2), (.support 3 4 6 [(.prior 0 3 2), (.prior 1 3 2), (.support 1 6 3 [(.prior 0 3 2), (.prior 0 3 2), (.support 2 6 3 [(.prior 0 3 2)])]), (.prior 1 3 2), (.support 2 6 3 [(.prior 0 3 2), (.prior 1 3 2)])]), (.prior 0 3 2), (.prior 1 3 2), (.count 3 5 6 [] [.pot, .pot, (.in2 3 5), .inTri] [(.prior 0 3 2), (.prior 1 3 2), (.support 3 5 6 [(.prior 0 3 2), (.support 0 6 3 [(.prior 0 1 3), (.support 2 6 3 [(.prior 0 1 3)])]), (.prior 0 3 2), (.prior 0 3 2), (.prior 1 3 2), (.support 1 6 3 [(.prior 0 3 2), (.prior 0 3 2), (.support 2 6 3 [(.prior 0 3 2)])]), (.prior 1 3 2), (.prior 1 3 2)])])])

private def p2_8 : Proof :=
  (.support 2 4 5 [p2_6, p2_7, (.count 2 3 5 [] [.pot, .pot, .inTri, .inTri] [(.support 2 3 5 [(.support 0 5 2 []), (.support 1 5 2 [(.support 0 5 2 [(.prior 0 1 3)])])])]), (.support 2 4 3 [(.prior 1 3 2)]), (.support 3 4 5 [(.prior 0 3 2), (.prior 1 3 2), (.support 1 5 3 [(.prior 0 3 2), (.prior 0 3 2), (.support 0 5 3 [])]), (.prior 1 3 2)])])

private def p2_9 : Proof :=
  (.witness 0 1 4 2 [(.prior 0 3 2), p2_0, (.prior 1 3 2), p2_3, (.support 2 4 3 [(.prior 1 3 2)]), p2_8])

private def p2_10 : Proof :=
  (.support 0 2 4 [(.witness 0 2 4 3 [(.prior 0 1 3), (.support 0 5 3 [(.prior 0 1 3)]), (.prior 0 1 3), (.support 2 5 3 [(.support 0 5 3 [(.prior 0 1 3)]), (.prior 0 1 3)]), (.count 3 4 5 [] [(.in2 3 4), .pot, .pot, .inTri] [(.prior 0 1 3), (.support 3 4 5 [(.prior 0 1 3), (.support 1 5 3 [(.support 0 5 3 []), (.support 2 5 3 [(.support 0 5 3 [])])]), (.prior 0 1 3), (.support 2 5 3 [(.support 0 5 3 [(.prior 0 1 3)]), (.prior 0 1 3)])])])]), (.support 0 3 4 [(.prior 1 3 2)]), (.prior 0 2 3), (.support 2 4 3 [(.prior 0 1 3)])])

private def p2_11 : Proof :=
  (.support 1 4 2 [(.witness 1 4 2 3 [(.count 1 5 3 [] [.pot, .inTri, .pot, .inTri] [(.prior 0 3 2), (.support 1 5 3 [(.prior 0 3 2), (.prior 0 3 2), (.support 0 5 3 [(.support 2 5 3 [])]), (.support 2 5 3 [(.prior 0 3 2)])])]), (.prior 0 3 2), (.support 3 4 5 [(.prior 0 3 2), (.count 3 4 5 [] [.pot, .pot, (.in2 3 4), .inTri] [(.support 1 5 3 [(.prior 0 3 2), (.prior 0 3 2), (.support 0 5 3 [(.support 2 5 3 [])]), (.support 2 5 3 [(.prior 0 3 2)])])])]), (.prior 0 3 2), (.support 2 5 3 [(.prior 0 3 2)])]), (.prior 1 3 2), (.support 1 4 3 [(.prior 0 3 2)]), (.support 2 3 4 [])])

private def p2_12 : Proof :=
  (.support 0 5 3 [(.witness 0 5 3 2 [(.prior 0 1 2), (.support 0 6 2 [(.prior 0 1 2), (.support 2 3 6 [(.prior 0 1 2)])]), (.prior 0 1 2), (.support 2 3 4 [(.prior 0 1 2)]), (.support 2 5 6 [(.support 0 6 2 [(.prior 0 1 2), (.support 2 3 6 [(.prior 0 1 2)])]), (.prior 0 1 2), (.count 1 6 2 [] [.pot, .inTri, .inTri, .pot] [(.support 1 6 2 [(.support 0 6 2 [(.support 2 3 6 [])]), (.support 2 3 6 [])])]), (.prior 0 1 2), (.prior 0 1 2)]), (.prior 0 1 2), (.support 2 3 4 [(.prior 0 1 2)]), (.support 2 3 6 [(.prior 0 1 2)])]), (.prior 0 2 3), (.support 0 5 2 [(.prior 0 1 2)]), (.support 2 5 3 [(.prior 0 1 2)])])

private def p2_13 : Proof :=
  (.support 0 5 3 [(.witness 0 5 3 2 [(.prior 0 1 2), (.support 0 6 2 [(.prior 0 1 2), (.support 2 3 6 [(.prior 0 1 2)])]), (.support 2 3 4 [(.prior 0 1 2)]), (.support 2 5 6 [(.support 0 6 2 [(.prior 0 1 2), (.support 2 3 6 [(.prior 0 1 2)])]), (.prior 0 1 2), (.count 1 6 2 [] [.pot, .inTri, .inTri, .pot] [(.support 1 6 2 [(.support 0 6 2 [(.support 2 3 6 [])]), (.support 2 3 6 [])])]), (.prior 0 1 2)]), (.prior 0 1 2), (.support 2 3 4 [(.prior 0 1 2)]), (.support 2 3 6 [(.prior 0 1 2)])]), (.prior 0 2 3), (.support 0 5 2 [(.prior 0 1 2)]), (.support 2 5 3 [(.prior 0 1 2)])])

private def p2_14 : Proof :=
  (.witness 1 5 3 2 [(.support 2 3 4 []), (.count 1 6 2 [] [.pot, .inTri, .inTri, .pot] [(.prior 0 2 3), (.support 1 6 2 [(.prior 0 2 3), (.prior 0 2 3), (.support 0 6 2 [(.support 2 3 6 [])]), (.support 2 3 6 [(.prior 0 2 3)])])]), (.prior 0 2 3), (.support 2 3 4 []), (.support 2 5 6 [(.prior 0 2 3), (.support 0 6 2 [(.support 2 3 6 [])]), (.prior 0 2 3), (.prior 0 2 3), (.count 1 6 2 [] [.pot, .inTri, .inTri, .pot] [(.prior 0 2 3), (.support 1 6 2 [(.prior 0 2 3), (.prior 0 2 3), (.support 0 6 2 [(.support 2 3 6 [])]), (.support 2 3 6 [(.prior 0 2 3)])])])]), (.prior 0 2 3), (.support 2 3 4 []), (.support 2 3 6 [(.prior 0 2 3)])])

private def p2_15 : Proof :=
  (.support 1 5 3 [p2_13, p2_14, (.prior 1 2 3), (.support 1 5 2 [(.prior 0 2 3), (.prior 0 2 3), (.support 0 5 2 [])]), (.support 2 5 3 [(.support 0 5 3 [])])])

private def p2_16 : Proof :=
  (.support 0 5 3 [(.witness 0 5 3 2 [(.prior 0 1 2), (.support 0 6 2 [(.prior 0 1 2), (.support 2 3 6 [(.prior 0 1 2)])]), (.support 2 5 6 [(.support 0 6 2 [(.prior 0 1 2), (.support 2 3 6 [(.prior 0 1 2)])]), (.prior 0 1 2), (.count 1 6 2 [] [.pot, .inTri, .inTri, .pot] [(.count 3 4 5 [] [(.in2 3 4), .pot, .pot, .inTri] [(.support 1 6 2 [(.support 0 6 2 [(.support 2 3 6 [])]), (.support 2 3 6 [])])])]), (.prior 0 1 2)]), (.prior 0 1 2), (.support 2 3 4 [(.prior 0 1 2)]), (.support 2 3 6 [(.prior 0 1 2)])]), (.prior 0 2 3), (.support 0 5 2 [(.prior 0 1 2)]), (.support 2 5 3 [(.prior 0 1 2)])])

private def p2_17 : Proof :=
  (.witness 1 5 3 2 [(.support 2 3 4 []), (.count 1 6 2 [] [.pot, .inTri, .inTri, .pot] [(.prior 0 2 3), (.support 1 6 2 [(.prior 0 2 3), (.prior 0 2 3), (.support 0 6 2 [(.support 2 3 6 [])]), (.support 2 3 6 [(.prior 0 2 3)])])]), (.prior 0 2 3), (.support 2 5 6 [(.prior 0 2 3), (.support 0 6 2 [(.support 2 3 6 [])]), (.prior 0 2 3), (.prior 0 2 3), (.count 1 6 2 [] [.pot, .inTri, .inTri, .pot] [(.prior 0 2 3), (.support 1 6 2 [(.prior 0 2 3), (.prior 0 2 3), (.support 0 6 2 [(.support 2 3 6 [])]), (.support 2 3 6 [(.prior 0 2 3)])])])]), (.prior 0 2 3), (.support 2 3 4 []), (.support 2 3 6 [(.prior 0 2 3)])])

private def p2_18 : Proof :=
  (.support 1 5 3 [p2_16, p2_17, (.prior 1 2 3), (.support 1 5 2 [(.prior 0 2 3), (.prior 0 2 3), (.support 0 5 2 [])]), (.support 2 5 3 [(.support 0 5 3 [])])])

private def p2_19 : Proof :=
  (.witness 3 4 5 2 [(.prior 0 2 3), (.prior 1 2 3), (.support 2 3 6 [(.prior 0 2 3), (.prior 1 2 3)]), (.prior 0 2 3), (.support 2 4 6 [(.prior 0 2 3), (.prior 1 2 3), (.support 1 6 2 [(.prior 0 2 3), (.prior 0 2 3), (.support 2 3 6 [(.prior 0 2 3)])]), (.prior 1 2 3), (.support 2 3 6 [(.prior 0 2 3), (.prior 1 2 3)])]), (.prior 0 2 3), (.prior 1 2 3), (.count 2 5 6 [] [.pot, .pot, .inTri, (.in2 2 5)] [(.prior 0 2 3), (.prior 1 2 3), (.support 2 5 6 [(.prior 0 2 3), (.support 0 6 2 [(.prior 0 1 2), (.support 2 3 6 [(.prior 0 1 2)])]), (.prior 0 2 3), (.prior 0 2 3), (.prior 1 2 3), (.support 1 6 2 [(.prior 0 2 3), (.prior 0 2 3), (.support 2 3 6 [(.prior 0 2 3)])]), (.prior 1 2 3), (.prior 1 2 3)])])])

private def p2_20 : Proof :=
  (.support 3 4 5 [p2_18, p2_19, (.count 2 5 3 [] [.pot, .pot, .inTri, .inTri] [(.support 2 5 3 [(.support 0 5 3 []), (.support 1 5 3 [(.support 0 5 3 [(.prior 0 1 2)])])])]), (.support 2 3 4 [(.prior 1 2 3)]), (.support 2 4 5 [(.prior 0 2 3), (.prior 1 2 3), (.support 1 5 2 [(.prior 0 2 3), (.prior 0 2 3), (.support 0 5 2 [])]), (.prior 1 2 3)])])

private def p2_21 : Proof :=
  (.witness 0 1 4 3 [(.prior 0 2 3), p2_12, (.prior 1 2 3), p2_15, (.support 2 3 4 [(.prior 1 2 3)]), p2_20])

private def p2_22 : Proof :=
  (.support 0 3 4 [(.witness 0 3 4 2 [(.prior 0 1 2), (.support 0 5 2 [(.prior 0 1 2)]), (.prior 0 1 2), (.support 2 3 5 [(.support 0 5 2 [(.prior 0 1 2)]), (.prior 0 1 2)]), (.count 2 4 5 [] [(.in2 2 4), .pot, .inTri, .pot] [(.prior 0 1 2), (.support 2 4 5 [(.prior 0 1 2), (.support 1 5 2 [(.support 0 5 2 []), (.support 2 3 5 [(.support 0 5 2 [])])]), (.prior 0 1 2), (.support 2 3 5 [(.support 0 5 2 [(.prior 0 1 2)]), (.prior 0 1 2)])])])]), (.support 0 2 4 [(.prior 1 2 3)]), (.prior 0 3 2), (.support 2 3 4 [(.prior 0 1 2)])])

private def p2_23 : Proof :=
  (.support 1 4 3 [(.witness 1 4 3 2 [(.count 1 5 2 [] [.pot, .inTri, .inTri, .pot] [(.prior 0 2 3), (.support 1 5 2 [(.prior 0 2 3), (.prior 0 2 3), (.support 0 5 2 [(.support 2 3 5 [])]), (.support 2 3 5 [(.prior 0 2 3)])])]), (.prior 0 2 3), (.support 2 4 5 [(.prior 0 2 3), (.count 2 4 5 [] [.pot, .pot, .inTri, (.in2 2 4)] [(.support 1 5 2 [(.prior 0 2 3), (.prior 0 2 3), (.support 0 5 2 [(.support 2 3 5 [])]), (.support 2 3 5 [(.prior 0 2 3)])])])]), (.prior 0 2 3), (.support 2 3 5 [(.prior 0 2 3)])]), (.prior 1 2 3), (.support 1 4 2 [(.prior 0 2 3)]), (.support 2 4 3 [])])

def certTwoLow : Proof :=
  (.support 0 1 4 [p2_9, p2_10, (.prior 0 1 2), p2_11, p2_21, p2_22, (.prior 0 1 3), p2_23])

/-- Kernel-verified elimination of every 2-low triangle state extending `startTwoLowG`
(assuming 3-low triangles are already eliminated). -/
theorem certTwoLow_valid : checkProof true 5 startTwoLowG certTwoLow = true := by
  decide +kernel

end DATG.Targets.BT.K4FourExceptionsCert

/-
Copyright (c) 2026 Directed Arithmetic Tensor Geometry (DATG) Project.
Released under Apache 2.0 license.
-/

/-!
# DATG.Targets.Tuza.WidthThreeFourThirdsCert — Pure-Kernel Finite Certificates for Sharp Width-3 Tuza

Self-contained, pure-kernel (`decide +kernel`, zero extra axioms) finite induction certificates
extracted from Astra #126 (§2.3):

1. **4-Sort Oriented Partial 3-Tree Certificate (`a = 3, b = 4`, sorts `111, 122, 212, 221`):**
   - `60` distinct triples (`129` sort-tagged entries), certifying all `64` orientations of `K₄`,
     empty & triangle seeds, all `4,251` ordered joins, all `618,821` fold outputs via an exact
     zero-loss two-stage spoke contraction, and root upper bound `d - 4 * g(7) ≤ 0`.
2. **2-Sort Link-`C₃`-Free Partial 3-Tree Certificate (`a = 2, b = 3`, sorts `selected, unselected`):**
   - `40` distinct triples (`54` sort-tagged entries), certifying empty & triangle seeds, all `1,530`
     ordered joins, all legal `K₄` fold outputs (at most 2 selected faces per `K₄`), and root upper
     bound `d - 3 * g(7) ≤ 0`.
-/

namespace DATG.Targets.Tuza.WidthThreeFourThirdsCert

/-! ## Section 1: Pure `Nat` Primitives (Zero `Nat.bitwise`, Zero Typeclass Overhead) -/

/-- Bounded universal quantifier over `0 .. n-1`. -/
def allLt (n : Nat) (f : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | k + 1 => f k && allLt k f

/-- Bounded universal quantifier over `lo .. lo + len - 1`. -/
def allRange (lo len : Nat) (f : Nat → Bool) : Bool :=
  match len with
  | 0 => true
  | k + 1 => f (lo + k) && allRange lo k f

theorem allLt_elim {n : Nat} {f : Nat → Bool} (h : allLt n f = true) :
    ∀ k, k < n → f k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk
    simp only [allLt, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih h.2 k hlt
    · exact h.1

theorem allRange_elim {lo len : Nat} {f : Nat → Bool} (h : allRange lo len f = true) :
    ∀ k, lo ≤ k → k < lo + len → f k = true := by
  induction len with
  | zero => intro k h1 h2; omega
  | succ m ih =>
    intro k h1 h2
    simp only [allRange, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp (show k < (lo + m) + 1 by omega) with hlt | rfl
    · exact ih h.2 k h1 hlt
    · exact h.1

/-- Fast primitive `Nat` minimum via `Nat.ble`. -/
def minNat (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => a
  | false => b

/-- Fast primitive `Nat` maximum via `Nat.ble`. -/
def maxNat (a b : Nat) : Nat :=
  match Nat.ble a b with
  | true => b
  | false => a

/-- Extract 2-bit entry `m ∈ 0..7` from a 16-bit packed vector. -/
def get2 (v m : Nat) : Nat := (v >>> (m * 2)) % 4

/-- Extract 3-bit entry `idx ∈ 0..15` from a 48-bit packed mid-vector. -/
def get3 (v idx : Nat) : Nat := (v >>> (idx * 3)) % 8

/-- Unrolled 8-entry max difference `max_{m < 8} (get2 v2 m - get2 v1 m)`. -/
def maxDiff2 (v2 v1 : Nat) : Nat :=
  let d0 := v2 % 4 - v1 % 4
  let d1 := (v2 >>> 2) % 4 - (v1 >>> 2) % 4
  let d2 := (v2 >>> 4) % 4 - (v1 >>> 4) % 4
  let d3 := (v2 >>> 6) % 4 - (v1 >>> 6) % 4
  let d4 := (v2 >>> 8) % 4 - (v1 >>> 8) % 4
  let d5 := (v2 >>> 10) % 4 - (v1 >>> 10) % 4
  let d6 := (v2 >>> 12) % 4 - (v1 >>> 12) % 4
  let d7 := (v2 >>> 14) % 4 - (v1 >>> 14) % 4
  maxNat (maxNat (maxNat d0 d1) (maxNat d2 d3)) (maxNat (maxNat d4 d5) (maxNat d6 d7))

/-- Pure-`Nat` domination check on packed 16-bit vectors. -/
def belowNat (a b d1p nf1 g1 d2p nf2 g2 : Nat) : Bool :=
  Nat.ble (d1p + a * maxDiff2 nf2 nf1 + b * maxDiff2 g2 g1) d2p

/-- Shifted two-child cover contraction `M(nf1, nf2)` shifted by `+8`. -/
def midCoverNat (nf1 nf2 idx : Nat) : Nat :=
  let x0 := (idx >>> 3) % 2
  let x1 := (idx >>> 2) % 2
  let w0 := (idx >>> 1) % 2
  let w2 := idx % 2
  let v0 := 8 - get2 nf1 (x0 + 2 * w0) - get2 nf2 (x1 + 4 * w2)
  let v1 := 9 - get2 nf1 (x0 + 2 * w0 + 4) - get2 nf2 (x1 + 2 + 4 * w2)
  minNat v0 v1

/-- Two-child packing contraction `P(g1, g2)`. -/
def midPackNat (g1 g2 idx : Nat) : Nat :=
  let y0 := (idx >>> 3) % 2
  let y1 := (idx >>> 2) % 2
  let w0 := (idx >>> 1) % 2
  let w2 := idx % 2
  let v0 := get2 g1 (y0 + 2 * w0) + get2 g2 (y1 + 2 + 4 * w2)
  let v1 := get2 g1 (y0 + 2 * w0 + 4) + get2 g2 (y1 + 4 * w2)
  maxNat v0 v1

/-- Second-stage shifted cover contraction `combF(nmn, nf3)` shifted by `+8` (before `pay`). -/
def combCoverRawNat (nmn nf3 x : Nat) : Nat :=
  let x0 := x % 2
  let x1 := (x >>> 1) % 2
  let x2 := (x >>> 2) % 2
  let base := x0 * 8 + x1 * 4
  let t0 := 8 - get2 nf3 x2 - get3 nmn base
  let t1 := 9 - get2 nf3 (x2 + 4) - get3 nmn (base + 1)
  let t2 := 9 - get2 nf3 (x2 + 2) - get3 nmn (base + 2)
  let t3 := 10 - get2 nf3 (x2 + 6) - get3 nmn (base + 3)
  minNat (minNat t0 t1) (minNat t2 t3)

/-- Second-stage packing contraction `combP(pn, g3)`. -/
def combPackNat (pn g3 y : Nat) : Nat :=
  let y0 := y % 2
  let y1 := (y >>> 1) % 2
  let y2 := (y >>> 2) % 2
  let base := y0 * 8 + y1 * 4
  let t0 := get2 g3 (y2 + 6) + get3 pn base
  let t1 := get2 g3 (y2 + 2) + get3 pn (base + 1)
  let t2 := get2 g3 (y2 + 4) + get3 pn (base + 2)
  let t3 := get2 g3 y2 + get3 pn (base + 3)
  maxNat (maxNat t0 t1) (maxNat t2 t3)

/-- Exact 12-op subset-min DP computing all 8 values of `pay` from `(r0..r7)` at once,
checking `p0 + negC0 == 8` and `p_m + negC0 + get2 fv m == 8` for all `m < 8`. -/
def checkPayEq (r0 r1 r2 r3 r4 r5 r6 r7 negC0 fv : Nat) : Bool :=
  let p7 := r7
  let p6 := minNat r6 (p7 + 1)
  let p5 := minNat r5 (p7 + 1)
  let p3 := minNat r3 (p7 + 1)
  let p4 := minNat r4 (minNat p5 p6 + 1)
  let p2 := minNat r2 (minNat p3 p6 + 1)
  let p1 := minNat r1 (minNat p3 p5 + 1)
  let p0 := minNat r0 (minNat p1 (minNat p2 p4) + 1)
  Nat.beq (p0 + negC0) 8 &&
  Nat.beq (p1 + negC0 + (fv >>> 2) % 4) 8 &&
  Nat.beq (p2 + negC0 + (fv >>> 4) % 4) 8 &&
  Nat.beq (p3 + negC0 + (fv >>> 6) % 4) 8 &&
  Nat.beq (p4 + negC0 + (fv >>> 8) % 4) 8 &&
  Nat.beq (p5 + negC0 + (fv >>> 10) % 4) 8 &&
  Nat.beq (p6 + negC0 + (fv >>> 12) % 4) 8 &&
  Nat.beq (p7 + negC0 + (fv >>> 14) % 4) 8

/-! ## Section 2: 4-Sort Oriented `K₄` Relation & 64-Orientation Check -/

def k4PairBit (a b : Nat) : Nat :=
  match a, b with
  | 0, 1 => 0
  | 0, 2 => 1
  | 0, 3 => 2
  | 1, 2 => 3
  | 1, 3 => 4
  | _, _ => 5

def k4HasArc (bits a b : Nat) : Bool :=
  if Nat.blt a b then Nat.beq ((bits >>> k4PairBit a b) % 2) 1
  else if Nat.blt b a then Nat.beq ((bits >>> k4PairBit b a) % 2) 0
  else false

def k4Corner (bits u v w : Nat) : Nat :=
  if k4HasArc bits w u == k4HasArc bits w v then 2 else 1

def orientSortId (c0 c1 c2 : Nat) : Nat :=
  if Nat.beq c0 1 && Nat.beq c1 1 && Nat.beq c2 1 then 0
  else if Nat.beq c0 1 && Nat.beq c1 2 && Nat.beq c2 2 then 1
  else if Nat.beq c0 2 && Nat.beq c1 1 && Nat.beq c2 2 then 2
  else if Nat.beq c0 2 && Nat.beq c1 2 && Nat.beq c2 1 then 3
  else 4

def orientSortLabel (s i : Nat) : Nat :=
  match s, i with
  | 0, _ => 1
  | 1, 0 => 1 | 1, _ => 2
  | 2, 1 => 1 | 2, _ => 2
  | 3, 2 => 1 | 3, _ => 2
  | _, _ => 0

def legal3 (x y z : Nat) : Bool :=
  let s := x + y + z
  let mx := maxNat x (maxNat y z)
  Nat.ble (2 * mx) s && (Nat.beq (s % 2) 0 || Nat.ble 7 s)

def orientRel (s0 s1 s2 sP : Nat) : Bool :=
  legal3 (orientSortLabel s0 0) (orientSortLabel s1 0) (orientSortLabel s2 0) &&
  legal3 (orientSortLabel sP 0) (orientSortLabel s1 1) (orientSortLabel s2 1) &&
  legal3 (orientSortLabel sP 1) (orientSortLabel s0 2) (orientSortLabel s2 2) &&
  legal3 (orientSortLabel sP 2) (orientSortLabel s0 1) (orientSortLabel s1 2)

def checkK4Orientation (bits : Nat) : Bool :=
  let s0 := orientSortId (k4Corner bits 0 1 3) (k4Corner bits 0 3 1) (k4Corner bits 1 3 0)
  let s1 := orientSortId (k4Corner bits 1 2 3) (k4Corner bits 1 3 2) (k4Corner bits 2 3 1)
  let s2 := orientSortId (k4Corner bits 0 2 3) (k4Corner bits 0 3 2) (k4Corner bits 2 3 0)
  let sP := orientSortId (k4Corner bits 0 1 2) (k4Corner bits 1 2 0) (k4Corner bits 0 2 1)
  Nat.blt s0 4 && Nat.blt s1 4 && Nat.blt s2 4 && Nat.blt sP 4 && orientRel s0 s1 s2 sP

theorem orient_k4_sorts_ok : allLt 64 checkK4Orientation = true := by
  decide +kernel

def link2Rel (s0 s1 s2 sP : Nat) : Bool :=
  Nat.ble ((1 - s0) + (1 - s1) + (1 - s2) + (1 - sP)) 2

/-! ## Section 3: Generic Certificate Record & Pure-`Nat` Verifier Predicates -/

structure PackedCert where
  a : Nat
  b : Nat
  S : Nat
  rel : Nat → Nat → Nat → Nat → Bool
  numStates : Nat
  triIdx : Nat
  numF : Nat
  numG : Nat
  numM : Nat
  numP : Nat
  numFOut : Nat
  numGOut : Nat
  numMP : Nat
  numFG : Nat
  stateTable : Nat
  fTable : Nat
  gTable : Nat
  joinWitTable : Nat
  MTable : Nat
  PTable : Nat
  MMapTable : Nat
  PMapTable : Nat
  FOutTable : Nat
  GOutTable : Nat
  cf2Table : Nat
  pf2Table : Nat
  maxDRow : Nat → Nat
  maxWRow : Nat → Nat
  mpPairTable : Nat
  xyMpTable : Nat
  topMidTable : Nat
  fgTable : Nat
  stateFgTable : Nat
  topZTable : Nat
  jwRowMod : Nat
  mMapRowMod : Nat
  pMapRowMod : Nat
  cf2RowMod : Nat
  pf2RowMod : Nat
  xyMpRowMod : Nat
  tmRowMod : Nat

namespace PackedCert

def stRaw (C : PackedCert) (i : Nat) : Nat := (C.stateTable >>> (i * 24)) % 16777216
def stD (C : PackedCert) (i : Nat) : Nat := C.stRaw i % 16
def stFId (C : PackedCert) (i : Nat) : Nat := (C.stRaw i >>> 4) % 64
def stGId (C : PackedCert) (i : Nat) : Nat := (C.stRaw i >>> 10) % 64
def stSorts (C : PackedCert) (i : Nat) : Nat := (C.stRaw i >>> 16) % 256
def stInSort (C : PackedCert) (i s : Nat) : Bool := Nat.beq ((C.stSorts i >>> s) % 2) 1

def fVec (C : PackedCert) (fi : Nat) : Nat := (C.fTable >>> (fi * 16)) % 65536
def gVec (C : PackedCert) (gi : Nat) : Nat := (C.gTable >>> (gi * 16)) % 65536
def stNF (C : PackedCert) (i : Nat) : Nat := C.fVec (C.stFId i)
def stG (C : PackedCert) (i : Nat) : Nat := C.gVec (C.stGId i)

def mVec (C : PackedCert) (mi : Nat) : Nat := (C.MTable >>> (mi * 48)) % 281474976710656
def pVec (C : PackedCert) (pi : Nat) : Nat := (C.PTable >>> (pi * 48)) % 281474976710656
def mMapRaw (C : PackedCert) (fi fj : Nat) : Nat :=
  (C.MMapTable >>> ((fi * C.numF + fj) * 12)) % 4096
def mMapNegM0 (C : PackedCert) (fi fj : Nat) : Nat := C.mMapRaw fi fj % 2
def mMapId (C : PackedCert) (fi fj : Nat) : Nat := C.mMapRaw fi fj >>> 1

def pMapRaw (C : PackedCert) (gi gj : Nat) : Nat :=
  (C.PMapTable >>> ((gi * C.numG + gj) * 12)) % 4096
def pMapP0 (C : PackedCert) (gi gj : Nat) : Nat := C.pMapRaw gi gj % 2
def pMapId (C : PackedCert) (gi gj : Nat) : Nat := C.pMapRaw gi gj >>> 1

def fOutVec (C : PackedCert) (ci : Nat) : Nat := (C.FOutTable >>> (ci * 16)) % 65536
def gOutVec (C : PackedCert) (pi : Nat) : Nat := (C.GOutTable >>> (pi * 16)) % 65536

def cf2Raw (C : PackedCert) (mi fk : Nat) : Nat :=
  (C.cf2Table >>> ((mi * C.numF + fk) * 8)) % 256
def cf2NegC0 (C : PackedCert) (mi fk : Nat) : Nat := C.cf2Raw mi fk % 4
def cf2Id (C : PackedCert) (mi fk : Nat) : Nat := C.cf2Raw mi fk >>> 2

def pf2Raw (C : PackedCert) (pi gk : Nat) : Nat :=
  (C.pf2Table >>> ((pi * C.numG + gk) * 8)) % 256
def pf2Q0 (C : PackedCert) (pi gk : Nat) : Nat := C.pf2Raw pi gk % 4
def pf2Id (C : PackedCert) (pi gk : Nat) : Nat := C.pf2Raw pi gk >>> 2

def maxDVal (C : PackedCert) (s ci pi : Nat) : Nat :=
  (C.maxDRow ci >>> ((pi * C.S + s) * 4)) % 16

def maxWVal (C : PackedCert) (s ci pi : Nat) : Nat :=
  (C.maxWRow ci >>> ((pi * C.S + s) * 6)) % 64

def mpPairRaw (C : PackedCert) (mpi : Nat) : Nat := (C.mpPairTable >>> (mpi * 20)) % 1048576
def mpMid (C : PackedCert) (mpi : Nat) : Nat := C.mpPairRaw mpi % 1024
def mpPid (C : PackedCert) (mpi : Nat) : Nat := C.mpPairRaw mpi >>> 10

def xyMp (C : PackedCert) (x y : Nat) : Nat :=
  (C.xyMpTable >>> ((x * C.numStates + y) * 10)) % 1024

def topMidEnc (C : PackedCert) (mpi k s : Nat) : Nat :=
  (C.topMidTable >>> (((mpi * C.S + k) * C.S + s) * 5)) % 32

def fgPairRaw (C : PackedCert) (fgi : Nat) : Nat := (C.fgTable >>> (fgi * 12)) % 4096
def fgFId (C : PackedCert) (fgi : Nat) : Nat := C.fgPairRaw fgi % 64
def fgGId (C : PackedCert) (fgi : Nat) : Nat := C.fgPairRaw fgi >>> 6

def stateFg (C : PackedCert) (z : Nat) : Nat := (C.stateFgTable >>> (z * 6)) % 64

def topZEnc (C : PackedCert) (fgi k : Nat) : Nat :=
  (C.topZTable >>> ((fgi * C.S + k) * 4)) % 16

def joinWit (C : PackedCert) (s x y : Nat) : Nat :=
  ((C.joinWitTable >>> ((x * C.numStates + y) * (C.S * 6))) >>> (s * 6)) % 64

/-- Check seeds, normalization (`f 0 = 0, g 0 = 0`), bounds, and root inequality `d ≤ b * g(7)`. -/
def checkBasics (C : PackedCert) : Bool :=
  let okZero :=
    Nat.blt 0 C.numStates && Nat.beq (C.stD 0) 0 &&
    Nat.beq (C.stNF 0) 0 && Nat.beq (C.stG 0) 0 &&
    allLt C.S (fun s => C.stInSort 0 s)
  let okTri :=
    Nat.blt C.triIdx C.numStates && Nat.beq (C.stD C.triIdx) C.a &&
    Nat.beq (C.stNF C.triIdx) 0x5554 && Nat.beq (C.stG C.triIdx) 0x4000 &&
    C.stInSort C.triIdx 0
  let okStates := allLt C.numStates fun i =>
    Nat.blt (C.stFId i) C.numF && Nat.blt (C.stGId i) C.numG &&
    Nat.beq (get2 (C.stNF i) 0) 0 && Nat.beq (get2 (C.stG i) 0) 0 &&
    Nat.ble (C.stD i) (C.b * get2 (C.stG i) 7)
  let okFOut := allLt C.numFOut fun ci => Nat.beq (get2 (C.fOutVec ci) 0) 0
  let okGOut := allLt C.numGOut fun pi => Nat.beq (get2 (C.gOutVec pi) 0) 0
  okZero && okTri && okStates && okFOut && okGOut

/-- Check all ordered joins for fixed first state `x` (fully unrolled, zero `Nat.bitwise`). -/
def checkJoinsRow (C : PackedCert) (x : Nat) : Bool :=
  let a := C.a
  let b := C.b
  let S := C.S
  let nSt := C.numStates
  let stTab := C.stateTable
  let fTab := C.fTable
  let gTab := C.gTable
  let dx := C.stD x
  let nfx := C.stNF x
  let gx := C.stG x
  let sx := C.stSorts x
  let xF0 := nfx % 4; let xF1 := (nfx >>> 2) % 4; let xF2 := (nfx >>> 4) % 4; let xF3 := (nfx >>> 6) % 4
  let xF4 := (nfx >>> 8) % 4; let xF5 := (nfx >>> 10) % 4; let xF6 := (nfx >>> 12) % 4; let xF7 := (nfx >>> 14) % 4
  let xG0 := gx % 4; let xG1 := (gx >>> 2) % 4; let xG2 := (gx >>> 4) % 4; let xG3 := (gx >>> 6) % 4
  let xG4 := (gx >>> 8) % 4; let xG5 := (gx >>> 10) % 4; let xG6 := (gx >>> 12) % 4; let xG7 := (gx >>> 14) % 4
  let jwRow := (C.joinWitTable >>> (x * nSt * (S * 6))) % C.jwRowMod
  allLt nSt fun y =>
    let yRaw := (stTab >>> (y * 24)) % 16777216
    let sy := (yRaw >>> 16) % 256
    let jwWord := (jwRow >>> (y * (S * 6))) % 16777216
    let dy := yRaw % 16
    let nfy := (fTab >>> (((yRaw >>> 4) % 64) * 16)) % 65536
    let gy := (gTab >>> (((yRaw >>> 10) % 64) * 16)) % 65536
    -- Compute pay once via 12-op DP!
    let r0 := 8 - xF0 - (nfy % 4)
    let r1 := 8 - xF1 - ((nfy >>> 2) % 4)
    let r2 := 8 - xF2 - ((nfy >>> 4) % 4)
    let r3 := 8 - xF3 - ((nfy >>> 6) % 4)
    let r4 := 8 - xF4 - ((nfy >>> 8) % 4)
    let r5 := 8 - xF5 - ((nfy >>> 10) % 4)
    let r6 := 8 - xF6 - ((nfy >>> 12) % 4)
    let r7 := 8 - xF7 - ((nfy >>> 14) % 4)
    let p7 := r7
    let p6 := minNat r6 (p7 + 1)
    let p5 := minNat r5 (p7 + 1)
    let p3 := minNat r3 (p7 + 1)
    let p4 := minNat r4 (minNat p5 p6 + 1)
    let p2 := minNat r2 (minNat p3 p6 + 1)
    let p1 := minNat r1 (minNat p3 p5 + 1)
    let p0 := minNat r0 (minNat p1 (minNat p2 p4) + 1)
    let nfOut :=
      (p0 - p1) * 4 + (p0 - p2) * 16 + (p0 - p3) * 64 +
      (p0 - p4) * 256 + (p0 - p5) * 1024 + (p0 - p6) * 4096 + (p0 - p7) * 16384
    -- Compute unrolled joinPack once!
    let yG0 := gy % 4; let yG1 := (gy >>> 2) % 4; let yG2 := (gy >>> 4) % 4; let yG3 := (gy >>> 6) % 4
    let yG4 := (gy >>> 8) % 4; let yG5 := (gy >>> 10) % 4; let yG6 := (gy >>> 12) % 4; let yG7 := (gy >>> 14) % 4
    let j0 := xG0 + yG0
    let j1 := maxNat (xG0 + yG1) (xG1 + yG0)
    let j2 := maxNat (xG0 + yG2) (xG2 + yG0)
    let j3 := maxNat (maxNat (xG0 + yG3) (xG1 + yG2)) (maxNat (xG2 + yG1) (xG3 + yG0))
    let j4 := maxNat (xG0 + yG4) (xG4 + yG0)
    let j5 := maxNat (maxNat (xG0 + yG5) (xG1 + yG4)) (maxNat (xG4 + yG1) (xG5 + yG0))
    let j6 := maxNat (maxNat (xG0 + yG6) (xG2 + yG4)) (maxNat (xG4 + yG2) (xG6 + yG0))
    let j7 := maxNat
      (maxNat (maxNat (xG0 + yG7) (xG1 + yG6)) (maxNat (xG2 + yG5) (xG3 + yG4)))
      (maxNat (maxNat (xG4 + yG3) (xG5 + yG2)) (maxNat (xG6 + yG1) (xG7 + yG0)))
    let gOut :=
      j0 + j1 * 4 + j2 * 16 + j3 * 64 +
      j4 * 256 + j5 * 1024 + j6 * 4096 + j7 * 16384
    let dOutP := 16 + dx + dy + a * p0 - a * 8
    allLt S fun s =>
      if Nat.beq ((sx >>> s) % 2) 1 && Nat.beq ((sy >>> s) % 2) 1 then
        let w := (jwWord >>> (s * 6)) % 64
        let wRaw := (stTab >>> (w * 24)) % 16777216
        let dw := wRaw % 16
        let nfw := (fTab >>> (((wRaw >>> 4) % 64) * 16)) % 65536
        let gw := (gTab >>> (((wRaw >>> 10) % 64) * 16)) % 65536
        Nat.blt w nSt && Nat.beq (((wRaw >>> 16) >>> s) % 2) 1 &&
        belowNat a b dOutP nfOut gOut (16 + dw) nfw gw
      else true

/-- Step 1a: Check `M(f1, f2)` for fixed `fi`. -/
def checkMRow (C : PackedCert) (fi : Nat) : Bool :=
  let nf1 := C.fVec fi
  let numF := C.numF
  let numM := C.numM
  let fTab := C.fTable
  let mTab := C.MTable
  let mapRow := (C.MMapTable >>> (fi * numF * 12)) % C.mMapRowMod
  allLt numF fun fj =>
    let nf2 := (fTab >>> (fj * 16)) % 65536
    let ent := (mapRow >>> (fj * 12)) % 4096
    let negM0 := ent % 2
    let mid := ent >>> 1
    let mv := (mTab >>> (mid * 48)) % 281474976710656
    Nat.blt mid numM &&
    allLt 16 fun idx =>
      Nat.beq (midCoverNat nf1 nf2 idx + negM0 + get3 mv idx) 8

/-- Step 2a: Check `P(g1, g2)` for fixed `gi`. -/
def checkPRow (C : PackedCert) (gi : Nat) : Bool :=
  let g1 := C.gVec gi
  let numG := C.numG
  let numP := C.numP
  let gTab := C.gTable
  let pTab := C.PTable
  let mapRow := (C.PMapTable >>> (gi * numG * 12)) % C.pMapRowMod
  allLt numG fun gj =>
    let g2 := (gTab >>> (gj * 16)) % 65536
    let ent := (mapRow >>> (gj * 12)) % 4096
    let p0 := ent % 2
    let pid := ent >>> 1
    let pv := (pTab >>> (pid * 48)) % 281474976710656
    Nat.blt pid numP &&
    allLt 16 fun idx =>
      Nat.beq (midPackNat g1 g2 idx) (p0 + get3 pv idx)

/-- Step 1b: Check `cf2(mid, f3)` for fixed `mi` using 12-op `checkPayEq` (computes `r0..r7` ONCE!). -/
def checkCF2Row (C : PackedCert) (mi : Nat) : Bool :=
  let mv := C.mVec mi
  let numF := C.numF
  let numFOut := C.numFOut
  let fTab := C.fTable
  let fOutTab := C.FOutTable
  let row := (C.cf2Table >>> (mi * numF * 8)) % C.cf2RowMod
  allLt numF fun fk =>
    let nf3 := (fTab >>> (fk * 16)) % 65536
    let ent := (row >>> (fk * 8)) % 256
    let negC0 := ent % 4
    let ci := ent >>> 2
    let fv := (fOutTab >>> (ci * 16)) % 65536
    let r0 := combCoverRawNat mv nf3 0
    let r1 := combCoverRawNat mv nf3 1
    let r2 := combCoverRawNat mv nf3 2
    let r3 := combCoverRawNat mv nf3 3
    let r4 := combCoverRawNat mv nf3 4
    let r5 := combCoverRawNat mv nf3 5
    let r6 := combCoverRawNat mv nf3 6
    let r7 := combCoverRawNat mv nf3 7
    Nat.blt ci numFOut && checkPayEq r0 r1 r2 r3 r4 r5 r6 r7 negC0 fv

/-- Step 2b: Check `pf2(pid, g3)` for fixed `pi`. -/
def checkPF2Row (C : PackedCert) (pi : Nat) : Bool :=
  let pv := C.pVec pi
  let numG := C.numG
  let numGOut := C.numGOut
  let gTab := C.gTable
  let gOutTab := C.GOutTable
  let row := (C.pf2Table >>> (pi * numG * 8)) % C.pf2RowMod
  allLt numG fun gk =>
    let g3 := (gTab >>> (gk * 16)) % 65536
    let ent := (row >>> (gk * 8)) % 256
    let q0 := ent % 4
    let gi := ent >>> 2
    let gv := (gOutTab >>> (gi * 16)) % 65536
    Nat.blt gi numGOut &&
    Nat.beq (combPackNat pv g3 0) (q0 + gv % 4) &&
    Nat.beq (combPackNat pv g3 1) (q0 + (gv >>> 2) % 4) &&
    Nat.beq (combPackNat pv g3 2) (q0 + (gv >>> 4) % 4) &&
    Nat.beq (combPackNat pv g3 3) (q0 + (gv >>> 6) % 4) &&
    Nat.beq (combPackNat pv g3 4) (q0 + (gv >>> 8) % 4) &&
    Nat.beq (combPackNat pv g3 5) (q0 + (gv >>> 10) % 4) &&
    Nat.beq (combPackNat pv g3 6) (q0 + (gv >>> 12) % 4) &&
    Nat.beq (combPackNat pv g3 7) (q0 + (gv >>> 14) % 4)

/-- Step 3: Check `maxD` witnesses for fixed `ci`. -/
def checkMaxDRow (C : PackedCert) (ci : Nat) : Bool :=
  let a := C.a
  let b := C.b
  let S := C.S
  let nSt := C.numStates
  let stTab := C.stateTable
  let fTab := C.fTable
  let gTab := C.gTable
  let gOutTab := C.GOutTable
  let fv := C.fOutVec ci
  let dRow := C.maxDRow ci
  let wRow := C.maxWRow ci
  allLt C.numGOut fun pi =>
    let gv := (gOutTab >>> (pi * 16)) % 65536
    let dSlice := (dRow >>> (pi * S * 4)) % 65536
    let wSlice := (wRow >>> (pi * S * 6)) % 16777216
    allLt S fun s =>
      let md := (dSlice >>> (s * 4)) % 16
      let w := (wSlice >>> (s * 6)) % 64
      let wRaw := (stTab >>> (w * 24)) % 16777216
      let dw := wRaw % 16
      let nfw := (fTab >>> (((wRaw >>> 4) % 64) * 16)) % 65536
      let gw := (gTab >>> (((wRaw >>> 10) % 64) * 16)) % 65536
      Nat.blt w nSt && Nat.beq (((wRaw >>> 16) >>> s) % 2) 1 &&
      belowNat a b (16 + md) fv gv (16 + dw) nfw gw

/-- Step 4a: Check `topMid` for fixed state `x`. -/
def checkTopMidRow (C : PackedCert) (x : Nat) : Bool :=
  let a := C.a
  let b := C.b
  let S := C.S
  let rel := C.rel
  let nSt := C.numStates
  let numMP := C.numMP
  let stTab := C.stateTable
  let mpTab := C.mpPairTable
  let tmTab := C.topMidTable
  let dx := C.stD x
  let fx := C.stFId x
  let gx := C.stGId x
  let sx := C.stSorts x
  let mRow := (C.MMapTable >>> (fx * C.numF * 12)) % C.mMapRowMod
  let pRow := (C.PMapTable >>> (gx * C.numG * 12)) % C.pMapRowMod
  let xyRow := (C.xyMpTable >>> (x * nSt * 10)) % C.xyMpRowMod
  let tmRowMod := C.tmRowMod
  allLt nSt fun y =>
    let yRaw := (stTab >>> (y * 24)) % 16777216
    let dy := yRaw % 16
    let fy := (yRaw >>> 4) % 64
    let gy := (yRaw >>> 10) % 64
    let sy := (yRaw >>> 16) % 256
    let mEnt := (mRow >>> (fy * 12)) % 4096
    let negM0 := mEnt % 2
    let mid := mEnt >>> 1
    let pEnt := (pRow >>> (gy * 12)) % 4096
    let p0 := pEnt % 2
    let pid := pEnt >>> 1
    let mpi := (xyRow >>> (y * 10)) % 1024
    let pr := (mpTab >>> (mpi * 20)) % 1048576
    let lhs := 4 + dx + dy - a * negM0 - b * p0
    let tmRow := (tmTab >>> (mpi * S * S * 5)) % tmRowMod
    Nat.blt mpi numMP &&
    Nat.beq (pr % 1024) mid && Nat.beq (pr >>> 10) pid &&
    Nat.ble (a * negM0 + b * p0) (4 + dx + dy) &&
    allLt S fun s1 =>
      if Nat.beq ((sx >>> s1) % 2) 0 then true
      else allLt S fun s2 =>
        if Nat.beq ((sy >>> s2) % 2) 0 then true
        else allLt S fun k =>
          allLt S fun s =>
            if rel s1 s2 k s then
              let enc := (tmRow >>> ((k * S + s) * 5)) % 32
              Nat.blt 0 enc && Nat.ble lhs enc
            else true

/-- Step 4b: Check `topZ` across all states `z`. -/
def checkTopZ (C : PackedCert) : Bool :=
  allLt C.numStates fun z =>
    let fgi := C.stateFg z
    let fgRaw := C.fgPairRaw fgi
    let dz := C.stD z
    let sz := C.stSorts z
    Nat.blt fgi C.numFG &&
    Nat.beq (fgRaw % 64) (C.stFId z) &&
    Nat.beq (fgRaw >>> 6) (C.stGId z) &&
    allLt C.S fun k =>
      if Nat.beq ((sz >>> k) % 2) 0 then true
      else
        let enc := C.topZEnc fgi k
        Nat.blt 0 enc && Nat.ble (dz + 1) enc

/-- Step 4c: Check final zero-loss fold contraction for fixed `mpi` (all tables hoisted!). -/
def checkContractRow (C : PackedCert) (mpi : Nat) : Bool :=
  let a := C.a
  let b := C.b
  let S := C.S
  let numFG := C.numFG
  let fgTab := C.fgTable
  let tzTab := C.topZTable
  let maxDRow := C.maxDRow
  let pr := C.mpPairRaw mpi
  let mid := pr % 1024
  let pid := pr >>> 10
  let cfRow := (C.cf2Table >>> (mid * C.numF * 8)) % C.cf2RowMod
  let pfRow := (C.pf2Table >>> (pid * C.numG * 8)) % C.pf2RowMod
  let tmRow := (C.topMidTable >>> (mpi * S * S * 5)) % C.tmRowMod
  allLt numFG fun fgi =>
    let fgr := (fgTab >>> (fgi * 12)) % 4096
    let fz := fgr % 64
    let gz := fgr >>> 6
    let cEnt := (cfRow >>> (fz * 8)) % 256
    let negC0 := cEnt % 4
    let ci := cEnt >>> 2
    let pEnt := (pfRow >>> (gz * 8)) % 256
    let q0 := pEnt % 4
    let pi := pEnt >>> 2
    let dSlice := (maxDRow ci >>> (pi * S * 4)) % 65536
    let tzRow := (tzTab >>> (fgi * S * 4)) % 65536
    let rhsOff := 5 + a * negC0 + b * q0
    allLt S fun k =>
      let tz := (tzRow >>> (k * 4)) % 16
      if Nat.beq tz 0 then true
      else
        let tmK := (tmRow >>> (k * S * 5)) % 1048576
        allLt S fun s =>
          let tm := (tmK >>> (s * 5)) % 32
          if Nat.beq tm 0 then true
          else
            let md := (dSlice >>> (s * 4)) % 16
            Nat.ble (tm + tz) (md + rhsOff)

end PackedCert

/-! ## Section 4: Packed Data & Pure-Kernel Verification for Oriented `a = 3` (60 States) -/

def orientNumStates : Nat := 60
def orientTriIdx : Nat := 17
def orientNumF : Nat := 35
def orientNumG : Nat := 35
def orientNumM : Nat := 323
def orientNumP : Nat := 323
def orientNumFOut : Nat := 38
def orientNumGOut : Nat := 38
def orientNumMP : Nat := 757
def orientNumFG : Nat := 45
def orientJwRowMod : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def orientMMapRowMod : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def orientPMapRowMod : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def orientCf2RowMod : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000
def orientPf2RowMod : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000
def orientXyMpRowMod : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def orientTmRowMod : Nat := 0x100000000000000000000
def orientStateTable : Nat := 0xf88090e84080c80070a7c070670070e85960671760a7d460f41160c80e60f58b60f7446026925046cc50878950c3c750a5465092855066035053425034c15097174057d440c69240c39140380e40a6cc40a50b4067894013874015064062854065c44015c340a34240c4c140c3a030a51f30f15d3065dc30f2d630f45030104830825e20431b20249a2030932050cd20918a20e6611023a010451f1085dc10711810b1d510c09310d20f10a0cd10618a10f0220
def orientFTable : Nat := 0x4000500044005400550040405040444094405540954050505450945055509550a550444454449444554495449944545494545554a5549954a95494949594a5949994e994
def orientGTable : Nat := 0xe994a9949994a59495949494a9549954a554555494545454994495445544944454444444a5509550555094505450505095405540444050404040550054004400500040000000
def orientJoinWitTable : Nat := 0xefbefbebae80e37000e00dc0037dc0efbec003bec0ec0ec0efbefbefb000efbefbefbefb000e8003a000e80000eba000e80e80e8003b03ae8003a03b000ebbe0003b03703be37000e37000000dfbe00dc0e00dc0037dc000003b00003b037dc0037dc000003be00dc0e37000efb000ec0ec0efbefb03bec0efbefbefbefb00003be8000003a000000e80000ebb03a03be8003be37dc0000dc0037000e00000037dfbe00dfbe37000e3703be00dc0037dc0efbefbebae80e37dc0c30000c00c00030c00ebae8003ae80e80e80ebae80eba000ebae80ebae80000dc0037000e00000e37000e00dc0e00000037dc0037000000dc0c00000030000c30000c30000000c00c00c00c00c00030c00000000000000030c00030c00000000c00c00c30000eba000e80e80ebae8003ae80ebae80ebae80000000e00000037000000dc0000dc0037000e00000c30c00000c00030000c00000030c00c00c00c30000c30000c00c00030c00ebae80e37000c30000aa8000a80000028000e37000037000e00000e37000e37000e37000e37000000000030000c00000c30000c00000c00000030000030000000000a80000028000aa8000aa8000000000a80000a80000028000000000000000028000028000000000a80000aa8000e37000e00000e37000037000e37000e79000000000c00000030000000000000000030000c00000aa8000000000028000a80000028000a80000aa8000aa8000a80000028000e79000e00dc0c00c00a80000a809c00009c0e00dc0000dc0e00dc0e00dc0e00000e00dc0e00dc0000c00000000c00000c00000c00c00c00000000c00000000000c00a80000000000a80000a800000009c0a809c0a809c00009c00000000000000009c00009c0000000a809c0a80000e00000e00dc0e00dc0000dc0e00e00e00dc0000000c00000000000000c00000c00000000c00000a809c00009c0000000a800000009c0a809c0a80000a80000a809c00009c0e00e00037dc0030c000280000009c00289c0037dc0037dc0000dc0037dc0037000037dc0037dc0000c00030000000000030000000c00000000030c00030000000c000000000280000280000280000009c00009c00009c00289c00000000000000289c00289c00000000009c0028000037000000dc0037dc0037dc0037dc0037dc0000000000000030000000c00000c400310000000000289c00009c00280000000000289c00009c00280000280000009c00289c0037dc0efbec0ebae80e37000e00dc0037dc0efbec003bec0ec0ec0efbec0efb000efbec0efbec0000e8003a000e80000eba000e80e80e8000003ae8003a000000e80e00000037000e37000e37000000dc0e00dc0e00dc0037dc0000000000000037dc0037dc0000000e00dc0e37000efb000ec0ec0efbec003bec0efbec0efbec0000000e8000003a000000e80000e8003a000e80000e37dc0000dc0037000e00000037dc0e00dc0e37000e37000e00dc0037dc0db6d8003bec003ae80037000000dc0037dc003bec003bec0000ec003bec003b00003bec003bec0000e8003a00000000003a000000e8000000003ae8003a000000e80000000037000037000037000000dc0000dc0000dc0037dc0000000000000037dc0037dc0000000000dc003700003b000000ec0035d4003bec003bec003bec000000000000003a000000e80000d40035000000000037dc0000dc0037000000000035d40000dc0035000037000000d40037dc0035d40ec0ec0e80e80e00000e00dc0000dc0ec0ec0000ec0ec0ec0ec0ec0ec0000ec0ec0ec0ec0000e80000000e80000e80000e80e80e80000000e80000000000e80e00000000000e00000e00000000dc0e00dc0e00dc0000dc0000000000000000dc0000dc0000000e00e00e00000ec0000ec0ec0ec0ec0000ec0d00d00ec0ec0000000e80000000000000e80000d00000000d00000e00dc0000dc0000000e00000000e00d00d00d00000e00000e00e00000d00d00d00efbefbebae80e37000e00dc0037dc0efbec003bec0ec0ec0cf3cf3efb000efbefbefbefb000e8003a000e80000cf3000e80e80cc003303ae80033033000ebbe0003b03703be370008e3000000dfbe00dc0e00dc0037dc000003300003b023cc0037dc000003b8c0cc0e37000cf3000ec0ec0cf3cf303bec0cf3cf3efbefb000033cc0000033000000e80000cf3033033cc0033e37dc0000cc0037000e00000023cf38c0cf38e30008e30338c0cc0023cc0cf3cf3efb000eba000e37000e00000037000efb00003b000ec0000efb000efb000efb000efb00000000003a000e80000eba000e80000e8000003a00003a000000000e00000037000e37000e37000000000e00000e00000037000000000000000037000037000000000e00000e79000efb000ec0000efb00003b000efb000cb2000000000e8000003a000000000000000032000c80000e37000000000037000e00000039000e40000e79000cb2000c80000032000cb2000efbefbebae80e37000e00dc0037dc0efbec003bec0ec0ec0efbefbefb000c71c71efbefb000e8003a000e80000eba000c40c40c4003103ae8003a03b000c71e0003b03703be37000e37000000dfbe00dc0800800037dc000003b000031031800037dc000003be00dc0831000efb000c40c40c71c7103bec0efbefbc71c71000031c4000003a000000c40000c71031031c40031e37dc0000dc0031000e00000031831800831831000831031800800031800c71c71efbefbebae80e37000e00dc0037dc0efbec003bec0ec0ec0efbefbefb000efbefbc30c30000e8003a000e80000eba000e80e80e8003b030c00030030000c30e0003b03703be37000e37000000dfbe00dc0e00dc0037dc000003b00003b037dc001b6c0000030c006c0c1b000efb000ec0ec0efbefb030c00c30c30c30c30000030e80000030000000c00000c30030030c00030e37dc0000dc0037000c0000001b6f0c006f0c1b000c1b030c006c001b6c0c30c30000e80000dc0000000000c00000c00000e80000e80000e80000e80000000000e80000e80000dc0000000000000000000000dc0000000000dc0000000000dc0000000000000000000000000000c00000c00000c00000c00000000000000000c40000c00000000000c00000000000000000e80000d40000e80000d00000e80000000000000000000000dc0000bc0000000000000000c00000c000000000000000005000004c00000000000000005000004c0000bc003a00003700003000000000003000003a00003a00000000003a00003a00003a00003a00000000003700000000003700000000000000003700003700000000000000003000003000003000000000000000000000003000000000000000003100003000000000000000003000003a00000000003500003a00003a00003200000000000000003700000000000000002e00000000003000000000003000000000001400000000001400001200000000001200002e000e80000e00000c00000c00000000000e80000000000e80000e80000e80000e80000e80000000000000000e00000e00000e00000e00000000000000000000000c00000000000c00000c00000000000c00000c00000000000000000000000000000000000000000c00000c00000e80000e80000e80000000000d00000c80000000000e00000000000000000000000000000b40000c00000000000000000c000000000004c00004c0000480000480000000000b40000eba000e37000c30000c00000030000eba00003a000e80000cf3000eba000eba000eba000000000037000e000008e3000e000008c0000037000023000000000c00000030000c300004d3000000000c00000c000000300000000000000000130000300000000004c0000c30000cf3000e80000cf300003a000cf3000cb20000000008c00000230000000000000000230008c0000c30000000000030000c000000130004c00004d30004d30004c0000013000b2c000e80e80e00dc0c00000c00c00000c00e80e80000e80e80e80e80e80e80000c40c40e80e80000dc0000000e00000e00000800800800000000dc0000000000800c00000000000c00000c00000000c00c00c00480480000c00000000000000000480000c00000000c00c00480000e80000c40c40c40c40000e80d00d00c40c40000000800000000000000800000800000000800000c00c00000c00000000c00000000480480480480000480000480480000480ac0ac0e8003be00000c00000c00000000000e80000000000e80000cc0033e80000c40031e8003b000000000000e000008c0000800000a8002a000000000033000031c40031000030c400004c0000000030c400004800000000000000130000120000000000000000314c0000480000cc0000c40000a8002a000000cc0033c4003100002aa8000000000000000000002a00002aa8002ac40000000000000000c40000000011540011540000540011540000000000a8002a03ae80037dc0030000000c00030c0003ae8003ae80000e8003ae8003a00003ae80030c00000dc0037000000000037000000dc000000001b6c001b0000006c0000000030000030000030000000c00000c00000c00030c00000000000000031c4001248000000000048001200003a000000e80035d40030c00030c00030c0000000000000001b0000006c00006c001b000000000030c00000c00030000000000012480000480012000012000000480012480029a4003a03b03700003000000000003000003a00003a00000000003303303a00003a03b03003000000003700000000002300000000000003301b000028028000030000030030030030000013000000030000000000000030000000013000030013000012000000012000000012000033000000000033033030000028028030030000028000000028000000000000028028028000028030000000000030000000000013011000011013000013011000000013000028028000ebb000dc0000000000c00000c00000e80000e80000e80000ebb000000000c71000c30000dc00000000000000000000008000000310006c00000300009e7000030000030000000000000000c30000c00000480000c00000030000012000480000480000012000480000000000000000c40000c71000c00000c300009e70000270000000000000009c00009e7000027000027000c00000c000000000000000004910004910000000000110004800004800009e7e0003bc00000a80000a80000000000e00000000000e00000e0003be00000e0003be0003b000000000000c00000c00000c00000c40031000000000030000030a80027000027a80000a80000000027a80000a80000000000000027000027000000000000000027a80000a80000e00000e00000980026000000e0003be0003b000026c40000000000000000000015000015c40031a80000000000000000a80000000015a80027400000a8002740000000000098002603703b03000002800000000002800003700003700000000003703b03700003703b03703b00000003000000000003000000000000003003000003003000003000002702802702800002800000002700000000000002800000002700002702800002800000002700000002800003700000000003703b03700002502503703b00002500000003000000000000001303003000001302800000000002800000000002802700001300f00002802700000000f000025025e37000c30000aa8000a80000028000e37000037000e00000e37000e37000e37000e37000000000030000c00000c30000c00000c40000030000030000000000a80000028000aa8000aa8000000000a80000a80000028000000000000000028000028000000000a80000aa8000e37000e000009b5000037000d25000e37000000000c400000300000000000000000140004c0000aa8000000000028000a8000000f00040000040f000aa800040000000f000924000e37000c30000aa8000a80000028000e37000037000e000008e3000e37000e37000e37000000000030000c000004d3000c000004c0000030000013000000000a80000028000aa800040f000000000a80000a8000002800000000000000000f000028000000000400000aa80008e3000e000008e30000370008e3000e790000000004c00000130000000000000000130004c0000aa8000000000028000a8000000f00040000040f00040f00040000000f0008e3000000dfb000c000000000009c00009c0000dc0000dc0000dc0000dfb000000000dfb000dfb000c00000000000000000000000c00000030000c00000030000c300000270000270000000000000009e70009c00009c00009c00000270000270009c00009c00000270009c0000000000000000dc0000dfb000dc0000dfb0008a2000022000000000000000c00000c300000120000120009c00009c00000000000000009e70009e70000000000120003800003800008a2e00dc0c00c00a80000a809c00009c0e00dc0000dc0e00dc0e00dc0e00000e00dc0e00dc0000c00000000c00000c00000c00c00c40000000c00000000000c00a80000000000a80000a800000009c0a809c0a809c00009c00000000000000009c00009c0000000a809c0a80000e00000e00dc0980d40000dc0e00dc0c80880000000c40000000000000c00000500000000480000a809c00009c0000000a80000000380a809c0400000400000400380000380840840e00dc0c00c00a80000a809c00009c0e00dc0000dc0e00dc0e00dc0e00000800800e00dc0000c00000000c00000c00000480480480000000c00000000000480a80000000000a80000a800000009c0a809c04003800009c00000000000000003800009c0000000a809c0400000e00000800800800800000dc0e00e00800800000000480000000000000480000480000000480000a809c00009c0000000a80000000380400380400000400000400380000380800800037dc0030c000280000009c00289c0037dc0037dc0000dc0037dc0037000037dc0037dc0000c00030000000000030000000c00000000030c00030000000c000000000280000280000280000009c00009c00009c00289c00000000000000289c00289c00000000009c0028000037000000dc0037dc0037dc0025d00032880000000000000030000000c000004c00120000000000289c00009c00280000000000289c000038000f00000f00000038000f38001f7c000003b00000000000000000000000000000000000000000000003300000000003b00003b00000000000000000000000000000000001300000000001300003000002700002700000000000000002700000000000000000000000d00002700000000000000002700000000000000000000000000003300000000003300002200001e00000000000000000000001300001100001100000000000000000000000000000d00000d00000000000b00000000000000001e00003b00000000000000000000000000000000000000000000003b00000000003100003b00000000000000000000000000000000001200000000003000001200002700002700000000000000002700000000000000000000002700000c00000000000000002700000000000000000000000000003100000000002500003100001d00000000000000000000001100001200001100000000000000000000000000000c00000b00000000000c00000000000000001d037dc0030c000280000009c00289c0037dc0037dc0000dc0023cc0037000031800037dc0000c40031000000000013000000480000000031c4001300000048000000002800002800000f0000009c00009c00003800289c000000000000000c3400289c000000000034000c00002300000080001c700037dc0023cc00318000000000000000130000004800005400150000000000289c000034000c00000000000c34000034000c00000c00000034000c34001c700037dc0030c000280000009c00289c0037dc0037dc0000dc0037dc0037000037dc001b6c0000c00030000000000030000000c000000000124800120000004800000000280000280000280000009c00009c00009c00289c00000000000000289c000f38000000000038000f000037000000dc0037dc001b6c001b6c001b6c00000000000000120000004800004800120000000000289c00009c002800000000000f38000038000f00000f00000038000f38001b6c000003b00000000000000000000000000000000000000000000003b00000000003b00003000000000000000000000000000000000003100000000001200001200002700002700000000000000002700000000000000000000002700002700000000000000000b00000000000000000000000000002600000000003000003000001a00000000000000000000001100001100001200000000000000000000000000000b00000b00000000000b00000000000000001ae00dc0c00c00a80000a809c00009c0e00dc0000dc0e00e008c0cc0e00000e00dc0c006c0000c00000000c000004c0000c00c004c0000000480000000000480a80000000000a800004000000009c0a809c0a809c00009c00000000000000003400003800000002c03402c00008c0000e00e008c0cc00006c0640640c006c00000004c00000000000004800004c00000004c0000a809c00003400000002c00000003402c03402c00002c00002c0340000340640640e37000c30000aa8000a80000028000e37000037000e00000e37000e79000831000c1b000000000030000c00000c30000480000480000012000012000000000a80000028000aa8000aa8000000000a8000040000002800000000000000000c00000f0000000002c00002cc000e7900080000083100001b000c1b000618000000000480000012000000000000000012000480000aa800000000000c0002c000000c0002c00002cc0002cc0002c000000c000618000efb000eba000e37000e00000037000efb00003b000ec0000cf3000efb000efb000efb00000000003a000e80000cf3000e80000cc000003a000033000000000e00000037000e370008e3000000000e00000e000000370000000000000000230000370000000008c0000e79000cf3000d80000cf3000036000cf3000cb2000000000cc000003300000000000000002c000b00000db6000000000036000d800000230008c00008e30008e30008c00000230005d7000ec0ec0e80e80e00000e00dc0000dc0ec0ec0000ec0ec0ec0ec0ec0ec0000c40c40ec0ec0000e80000000e80000e80000c40c40c40000000e80000000000c40e00000000000e00000e00000000dc0e00dc0800800000dc0000000000000000800000dc0000000e00e00800000d80000c40c40c40c40000d80d00d00c40c40000000c40000000000000c40000ac0000000ac0000d80d80000d80000000d80000000800800800800000800000800800000800580580efbefbebae80e37000e00dc0037dc0efbec0035d40ec0ec0cf3cf3efb000c71c71efbefb000d40035000e80000cf3000c40c40a8002a035d40033033000c7198002603703b9b50008e3000000dfb980d40800800037dc000003300003101c700037dc00000268c0cc0831000cf3000c40c40555555035d40cf3cf3c71c71000015a80000033000000c40000555015015a8002a9b5d40000cc0031000980000015555a8072a555000a9c02a54054001c70055555503bec003ae80037000000dc0037dc003bec003bec0000ec003bec003b00003bec0030c00000e8003a00000000003a000000e80000000030c00030000000c00000000037000037000037000000dc0000dc0000dc0037dc0000000000000037dc001b6c00000000006c001b000036000000d80035d40030c00030c00030c00000000000000030000000c00000a40029000000000036d80000d8003600000000001b6c00006c001b00001b0000006c001b6c0014500efbefbebae80e37000e00e00037dc0efbec003bec0d00d00cf3cf3efb000efbefbc30c30000d0003a000d00000cf3000d00d00cc0033030c00028028000c30e0003b025025d250008e3000000dfbe00dc0e00e00025d00000033000025023cc001b6c0000030640640c1b000cf3000d00d00cf3cf3030c004d34d3c30c30000013cc0000028000000c000004d30280284c0013d25d00000cc0025000c000000286684c04d34d30006680286406400134c04d34d3efbefbebae80e79000e00dc0037dc0efbec003bec0ec0ec0efbefbcb2000c71c71c30c30000e80032000c80000cb2000c40c40c40031030c000300300009e7e0003b03703be37000e790000008a2c8088080080003288000002200003103180001b6c0000030c006c0618000cb2000c40c40c71c71030c00c30c30492492000012c400000300000009c00009e7012012480012cb2880000880031000c000000189e76009e761800049201248048001248049249200003b00000000000000000000000000000000000000000000003300000000003100003000000000000000000000000000000000002a00000000002800002700002600002500000000000000002200000000000000000000001e00001d00000000000000001a00000000000000000000000000001500000000001300001200001100000000000000000000000d00000c00000b000000000000000000000000000006000005000000000003000000000000000011e80000e00000c00000c00000000000e80000000000e80000cc0000e80000c40000e80000000000000000e000008c0000800000a80000000000000000000000c40000000000c400004c0000000000c400004800000000000000000000000000000000000000004c0000480000cc0000c40000a80000000000cc0000c40000000000a80000000000000000000000000000a8000058000000000000000058000000000054000054000054000054000000000040000003a00003700003000000000003000003a00003a00000000003300003a00003a00003000000000003700000000002300000000000000001b00002800000000000000003000003000001300000000000000000000003000000000000000001300001200000000000000001200003300000000003300003000002800003000000000000000002800000000000000002800000000001400000000001400000000001300000000001300001300000000001300000f000000e80000dc0000000000c00000c00000e80000e80000e80000e80000000000c40000c00000dc00000000000000000000008000000000006c00000000009c0000000000000000000000000000c00000c00000480000c00000000000000000480000480000000000480000000000000000c40000c40000c00000c000009c00000000000000000000009c00009c0000000000000000500000500000000000000000480000480000000000000000480000480000380000ebb000dc0000000000c00000c40000e80000d40000d00000cf3000000000c71000c30000bc000000000000000000000080000002a0006c00000280009e7000015000013000000000000000c300005000004800004c00000130000110005400004800000110004c0000000000000000ac0000555000a400004d30009e700000d0000000000000009c000034d0000060000050004c00004c000000000000000000000000000000000001100000000000000034d03a03b03700003000000000003100003a00003500000000003303303200003103103003000000002e00000000002300000000000002a01b00002802800002700001503003001400001300000001200000000000001200000001100001201500001200000001100000001200002c00000000001501502900002802801201200000c00000002800000000000000600c00c00000301200000000001200000000000000000001100000000000000000000000000c00ce8003be00000c00000c00000000000e80000000000d00000cc0033c80000c40031c00030000000000000b400008c0000800000a8002a000000000028000027c400310000134c00004c00000000124800004800000000000000110000110000000000000000124c0000480000b00000ac0000a8002a0000004c001348001200000ba800000000000000000000050000032c000b4800000000000000004800000000110000000000000000000000000000002c000be37dc0c30c00aa8000a809c00289c0e37dc0037dc0e00dc0e37dc0e37000e37dc0e37dc0000c00030000c00000c30000c00c00c40000030c00030000000c00a80000028000aa8000aa80000009c0a809c0a809c00289c00000000000000289c00289c0000000a809c0aa8000db6000d80d809b5d40036d80d25d00cb28800000005800000140000005000004c001200048000040f38000038000f00040000000f38040038040f00040f00040038000f38028a280000dc0000c000000000009c00009c0000dc0000dc0000dc0000cc0000000000dc0000dc0000c00000000000000000000000c00000000000c00000000000c000000000000000000000000000009c00009c00009c00009c00000000000000003400009c0000000000340000000000000000d80000cc0000d80000cc00008800000000000000000000005000004c000000000000000038000034000000000000000034000034000000000000000034000034000024003700003000002800000000002800003700003700000000003700003700003100003700000000003000000000003000000000000000003000003000000000000000002800002800002800000000000000000000002800000000000000000c00002800000000000000000c00003600000000003100003600002500003100000000000000001400000000000000001200000000000f00000000000c00000000000c00000000000c00000c00000000000c000008000e00000c00000a80000a80000000000e00000000000e00000e00000e00000e00000c00000000000000000c00000c00000c00000c40000000000000000000000a80000000000a80000a80000000000a80000a800000000000000000000000000000000000000002c00002c0000d80000d80000980000000000c00000c000000000005800000000000000000000000000004800004000000000000000002c00000000002c00002c00002c00002c00000000001c0000037dfb030c000280000009c00289c0037dc0035d40000e00023cf303900003183101b6f000050001400000000001300000048000001101248001301100049100001502802700f00000f0000009e70003800003800289c000000d00000c00c34000f38000000b00034000c00002300000080001555501b6c00286680189e700000600000001300000048000000000000000001100f38000034000c00000000000000000034b00000000c00b00000000c340006186e00dfbc00c00a80000a809c00009c0e00dc0000dc0d00d008c0cf3e40000800831c006f00004c00000004c00004c0000480480540011000480000011000491a800270000134000004000000009e7a809c040038000038000000d00000b00034000038000000b2c03402c00008c0000800800a8072a0006c04c04d36009e70000055400000000000004800000000000110000004003800003400000002c000000034b0000000000002c000b2c0340000000140145e37000c30000aa8000a80000028000e37000035000d000008e3000e79000831000c1b0000000000140004c00004d300048000054000001200001300000000040000000f00040f00040f00000000040000040000000f00000000000000000c00000f0000000002c00002cc0008e300080000055500001b0004d300061800000000054000001300000000000000000000000000040f00000000000c0002c00000000000000000000002cc000000000000000104000e3703bc30000aa8000a80000028000e37000037000e000008e3033cb2000831031c1b0300000000120004800004d3000480000540011012000013011000011a80027028027aa800040f00000001240000040000000f00000000b00000c00c00000f00000000b2c00002cc0008e3000800000a9c02a01b00066802849201200000354000001300000000000001100000000000040f00000000000c0002c000000c00b2c000b2cc0000000000000000000000c3003e00dc0c00c00a80000a809c00009c0e00dc0000d40e00e008c0cc0c80000800800c006c00005000000004800004c00004804805400000004800000000004804000000000004000004000000003804003804003800003800000000000000003400003800000002c03402c00008c00008008005405400006c06406404804800000005400000000000004800000000000000000004003800003400000002c00000000002c0340000000000000000000000000080080037dc0030c000280000009c00289c0037dc0037dc0000d00023cc003200003180001b6c00004c001200000000001300000048000000001248001300000048000000000f00000f00000f00000038000038000038000f38000000000000000c34000f38000000000034000c00002300000080001c70001b6c00134c001248000000000000001300000048000000000000000000000f38000034000c00000000000c340000000000000000000000000000000001040efbefbebae80e79000e00e00037dc0db6d80035d40d00d00cf3cf3cb2000c71c71c30c30000bc002e000b40000b2c000ac0ac0a8002a029a400280280009e79800260250259240008e30000008a284084080080001f7c000001e00001d01c70001b6c000001a6406406180005d70005805805555550145004d34d349249200001140000000f00000038000034d00c00c2c000b28a2800002400080001c00000061861401451040000c3003080080001040000000
def orientMTable : Nat := 0x44920824920844920844920845120824920845120844920848944844920849144824920869144844920824824020800024824820820844824820820824924024900024924824920844924024900045124845120844944824920845144845120820000000000020020000000020820020800048924824920849124845120849144845120824000000000024800020800024020000000024820820820844820020800044820820820824920024900044920024900049144848944869144848944824824024824024824824824844824844824824924024924024924824924844924044924045124845124844944844944845144845144820000020000020020020020020820020820048924848924849124849124849144849144824000024000024800024800024020024020024820824820844820044820044820844820824920024920044920044920044824024824044844824824844844844824848924024924048944824924848924044924069144845124848944844944869144845144824024020000024024020020044824020820048944848924869144849124869144849144824024024000044824024800024024024020044844824820844824044820044844844820848924024920048924044920049245144920869245144920824924920800024924920820845124920820824924924900024924924920845124924900045124945120845145124920845145145120820800000000020820800000020820820800049224924920849224945120849245145120824900000000024900020800024920800000024920820820845120820800045120820820824920824900045120824900044924920800044944920820845144920820848924924900048944924920849124924900069144945120849145124920869145145120824824000000024824800000044824820800049244924920869244945120869245145120824924000000044924020800024924800000044944820820845124820800045144820820848924824900049124824900044924924024044944924024045144944824048924924024048944924024049124944824069144944824049145144844869145144844849148944824049149144844869149144844849244948924069244948924069245148944849248948924069248948924049249148944869269148944869a49169144869a6916914486d24914894486da49169144824924924824024924924824845124944824824924924924024924924924845124944924045124945124845145144944845145145144800000000000020800020000020800020800020820820020020820820820020820820820849224948924849224949124849245149144824900024000024900024800024920824020024920824820845120844820045120844820824900024900024920824920024920824920845120844920045120845120844924944824044944944844845144944844848924948924048944948944849124948924069144969144849145148944869145169144824824024024024824824024044824844824049244948944869244969144869245169144824924024024044924044824024924824024044944844844845124844824045144844844848924848924049124848924045124924824045145124824845145144824849224924924049245124924849224944924069a45145124849245144944869a45145144824924920000024924920020045124920820049245148924869a45149124869a45149144824924924000045124924800024924924020045145124820845124944820045145144820849224924920049224944920024924924024045124944824045145144844849245148944849224948924069a4516914484894892482404894892482486914894482484894892492404894892492486914894492406914894512486916914494486916914514482402400000004482402000004482402080004484482002004484482082004484482082086d24894892486d24894912486d26914914484892402400004892402480004894482402004894482482086914484482006914484482084892402490004894482492004894482492086914484492006914484512084894894482404894894484486914894484484894894892404894894894486914894892406914896914486916914894486916916914482402402402404482402402404482404482404484482402404484484482404484484484486d24894894486d24896914486d269169144848924024024048924044824048944824024048944844844869144844824069144844844848924048924048944848924048944848944869144848924069144869144849148924824049149124824869149144824849248924924049249124924869248944924069a49145124869269144944869a6914514482492490000004492492000004512492080004494492002004514492082004514512082086d24914892486da4914912486da69149144848924924000049124924800048944924020049145124820869144944820069145144820849224924900049244924920049245124920869244944920069a4514512084894892402406914894482406916914484486d26914894486d24894892408da691691448
def orientPTable : Nat := 0x69a49169144869a4914512486914896914486d26914914486d24894912486d248948924869169145144869148945124869169144944848948924924869148944924048948924924069144844920869144844920048944824920069148944824848948924824848948924824069144844820848944824820848924024800048944824020048924024000044844820820044844820020044824020000069a4514512486914496914484512494512486924514894486924494892404924494892406914514484486914494482404914514484484894492402404912494482404892492402406da6916914486da4916914486d249148944845144944824044944924024044924924024069a6916914486926914894486924894892404924914894484924894892406914914484484914914484484914894482406914494512084512494512086924514492086924494492004924492492006914514482086914494482004914512482084894492402004912492480004892492400006da6914914486da4914912486d249148924845144920820044944920020044924920000069a69145144869269144944869248944924049249124924849248924924069149144824849149124824849148924824049245144920849224944920049224924920045145144820845124944820045145124820824924924020045124924800024924924000069a45149144869a45149124849245148924845124920820024924920020024924920000069a4514514484924514494484922494492404924512492484922492492404514514482484514512482484512492482406914484512484512484512486914484894486914484892404894484892406914484484486914484482404894484484484894482402404892404482404892402402408da6916914486d26916914486d26914894486d24896914486d24894894486d248948924044844844824044844824024044824024024069169169144869169148944869148948924048948948944848948948924069169144844869148944844869148944824048948944844848948944824048948924024049144848944849124848924048924848924045144844844845124844824044944844844824924824024044924044824024924024024069245169144869244969144849244948944844824844824024824824024024824024024069145169144849145148944849124948924048944948944848924948924045144944844844944944844844924944824045124845120849144824920849124824900048924824900045144820820845124820800044944820820824924800000044924020800024924000000069245145120869244945120849244924920844824820800024824800000024824000000069145145120849145124920849124924900048944924920848924924900045144920820844944920820844924920800048944844920848924044920048924024920044844844820844824044820044844824820824024024020044824024800024024024000069144849144869144849124848944848924844824020820024024020020024024020000069144845144848944844944848924044924048944824924848924024924044844844824844844824824844824024824045120844920845120844920024920824920045120844820845120844820024920824820824920824020024900024800024900024000069a45169144849245149144849245148944849224949124849224948924849224948924020820820820020820820020020800020000045145145144845145144944845124944924024924924924824924924924045145144844845124944824845124944824024924924824824924924824024924924024045120824920845120824900024920824900045120820820845120820800024920820820824920800000024900020800024900000000069a451451208492451451208492451249208492249451208492249249208492249249000208208208000208208000000208000000000451451451208451451249208451249249000249249249208249249249000451451208208451249208208451249208000249249208208249249208000249249000000449208449208449200449200249200249200448208448208448200448200248208248208240200240200248000248000240000240000691448691448491448491448489448489448491248491248489248489248489240489240208200208200200200200200200000200000451448451448449448449448449240449240249248249248249240249240448448448448448248448248448240448240248248248248248240248240240240240240449208249208449200249000249200249000448208208208448200208000248208208208240200000000248000208000240000000000691448451208491448451208489448249208491248451208489248249208489240249000208200208000200200000000200000000000451448451208449448249208449240249000249248249208249240249000448448208208448248208208448240208000248248208208248240208000240240000000451208451208249208249208249000249000208208208208208000208000000000000000
def orientMMapTable : Nat := 0x14814814814414413e14814814414413e13e14814414413e13e13e12a12a12a12612612212a12a12612612212212a12612612212214826426214426013e25825425625025224e0a62760a227427209c12a24c24a12628412227026c26e26826a26608825e08425c08014823223014422e13e22622222421e22021c06c24406824224006212a21a21812628212223e23a23c23623823404e22c04a22a0461481d21d01441ce13e1c61c21c41be1c01bc0321e402e1e21e002812a1ba1b81262801221de1da1dc1d61d81d40141cc0101ca00c14814614214414013e13613213412e13012c0c415a0c21581560c012a12812412627e12215415015214c14e14a0bc13c0be13a0ba14814413e14413e13e12a12612a12212612214914914514914513f12a12612212612212214914514913f14513f12b12b12712b1230a60a60a60a20a209c0a60a60a20a209c09c0a60a20a209c09c09c0880880880840840800880880840840800800880840840800800a62042020a220009c1f81f41f61f01f21ee06c2160682142120620881ec1ea08427c08021020c20e20820a20604e1fe04a1fc0460a61a41a20a21a009c19819419619019218e0321b602e1b41b202808818c18a08427a0801b01ac1ae1a81aa1a601419e01019c00c0a60a40a00a209e09c09409009208c08e08a00a0b80080b60b40060880860820842780800b20ae0b00aa0ac0a800209a0040980000a62762740a227209c27026e26c26a26826614926514526326113f08825e25c08425a08025925725525325124f12b24d12724b1230a60a209c0a209c09c0880840880800840800a70a70a30a70a309d0880840800840800800a70a30a709d0a309d08908908508908106c06c06c06806806206c06c06806806206206c06806806206206204e04e04e04a04a04604e04e04a04a04604604e04a04a04604606c10e10c06810a0621020fe1000fa0fc0f80c41200c211e11c0c004e0f60f404a24804611a1161181121141100bc1080be1060ba06c06a06606806406205a05605805205405000a07e00807c07a00604e04c04804a24604607807407607007206e00206000405e00006c24424206824006223e23c23a23823623414923314523122f13f04e22c22a04a22804622722522322121f21d12b21b12721912306c21621406821206221020e20c20a2082060a72050a320320109d04e1fe1fc04a1fa0461f91f71f51f31f11ef0891ed0851eb08106c06806206806206204e04a04e04604a04606d06d06906d06906304e04a04604a04604606d06906d06306906304f04f04b04f04703203203202e02e02803203202e02e02802803202e02e02802802801401401401001000c01401401001000c00c01401001000c00c0320e00de02e0dc0280d40d00d20cc0ce0ca0c40f20c20f00ee0c00140c80c60101e800c0ec0e80ea0e40e60e20bc0da0be0d80ba03203002c02e02a02802001c01e01801a01600a04400804204000601401200e0101e600c03e03a03c0360380340020260040240000321e41e202e1e00281de1dc1da1d81d61d41491d31451d11cf13f0141cc1ca0101c800c1c71c51c31c11bf1bd12b1bb1271b91230321b61b402e1b20281b01ae1ac1aa1a81a60a71a50a31a31a109d01419e19c01019a00c19919719519319118f08918d08518b08103202e02802e02802801401001400c01000c03303302f03302f02901401000c01000c00c03302f03302902f02901501501101500d0c40c40c40c20c20c00c40c40c20c20c00c00c40c20c20c00c00c00bc0bc0bc0be0be0ba0bc0bc0be0be0ba0ba0bc0be0be0ba0ba0c41881860c21840c018218017e17c17a17800a1760081741720060bc17016e0be16c0ba16a16816616416216000215e00415c0000c415a1580c21560c015415215014e14c14a14914714514314113f0bc13c13a0be1380ba13713513313112f12d12b1291271251230c412011e0c211c0c011a11811611411211006d10f06910d10b0630bc1081060be1040ba1031010ff0fd0fb0f904f0f704b0f50470c40f20f00c20ee0c00ec0ea0e80e60e40e20330e102f0df0dd0290bc0da0d80be0d60ba0d50d30d10cf0cd0cb0150c90110c700d0c40c20c00c20c00c00bc0be0bc0ba0be0ba0c50c50c30c50c30c10bc0be0ba0be0ba0ba0c50c30c50c10c30c10bd0bd0bf0bd0bb00a00a00a00800800600a00a00800800600600a00800800600600600200200200400400000200200400400000000200400400000000a0b80b60080b40060b20b00ae0ac0aa0a80a70a50a30a109f09d00209a09800409600009509309108f08d08b08908708508308100a07e07c00807a00607807607407207006e06d06b06906706506300206005e00405c00005b05905705505305104f04d04b04904700a04404200804000603e03c03a03803603403303102f02d02b02900202602400402200002101f01d01b01901701501301100f00d00a00800600800600600200400200000400000b00b00900b00900700200400000400000000b00900b007009007003003005003001
def orientPMapTable : Nat := 0x1a71a71a71a31a319d1a71a71a31a319d19d1a71a31a319d19d19d18b18b18b18718718118b18b18718118118b1871871811811811a72392371a323519d22d28522b2272292250e124b0dd2492470d718b22322118721f18124524123d23f23b0c52330c123122f0bb1a72072051a320319d1fb2831f91f51f71f30a72190a321721509d18b1f11ef1871ed18121320f20b20d20908b2010871ff1fd0811a71a51a11a319f19d19528119318f19118d06d1b90691b71b506318b1891851871831811b31af1ab1ad1a905119b04d1991970471a727f27d1a327b19d27927727527327126f03326d02f26b26902918b26726518726318126125f25d25b25901725701325525300d1a71a319d1a319d19d18b18718b1811871811a61a61a21a61a219c18b1871811871811811a61a219c1a219c18a18a18618a1861800e10e10e10dd0dd0d70e10e10dd0dd0d70d70e10dd0dd0d70d70d70c50c50c50c10c10bb0c50c50c10bb0bb0c50c10c10bb0bb0bb0e11d91d70dd1d50d71cd2511cb1c71c91c50a71eb0a31e91e709d0c51c31c10c11bf0bb1e51e11dd1df1db08b1d30871d11cf0810e116d16b0dd1690d716124f15f15b15d15906d17f06917d17b0630c51571550c11530bb17917517117316f05116704d1651630470e10df0db0dd0d90d70cf24d0cd0c90cb0c700b0f30090f10ef0070c50c30bf0c10bd0bb0ed0e90e50e70e30050d50030d30d10010e124b2490dd2470d724524324123f23d23b1a62381a223623419c0c52332310c122f0bb22c22a22822622418a22218622021e1800e10dd0d70dd0d70d70c50c10c50bb0c10bb0e00e00dc0e00dc0d60c50c10bb0c10bb0bb0e00dc0d60dc0d60c40c40c00c40c00ba0a70a70a70a30a309d0a70a70a30a309d09d0a70a30a309d09d09d08b08b08b08708708108b08b08708108108b0870870810810810a713d13b0a313909d13121d12f12b12d12903314f02f14d14b02908b12712508712308114914514114313f01713701313513300d0a70a50a10a309f09d09521b09308f09108d00b0b90090b70b500708b0890850870830810b30af0ab0ad0a900509b0030990970010a72192170a321509d21321120f20d20b2091a62061a220420219c08b2011ff0871fd0811fa1f81f61f41f218a1f01861ee1ec1800a71eb1e90a31e709d1e51e31e11df1dd1db0e01d80dc1d61d40d608b1d31d10871cf0811cc1ca1c81c61c40c41c20c01c01be0ba0a70a309d0a309d09d08b08708b0810870810a60a60a20a60a209c08b0870810870810810a60a209c0a209c08a08a08608a08608006d06d06d06906906306d06d06906906306306d06906906306306305105105104d04d04705105104d04704705104d04d04704704706d10f10d06910b0631031bd1010fd0ff0fb03312102f11f11d0290510f90f704d0f504711b11711311511101710901310710500d06d06b06706906506305b1bb05905505705300b07f00907d07b00705104f04b04d04904707907507107306f00506100305f05d00106d1b91b70691b50631b31b11af1ad1ab1a91a61a41a21a019e19c05119b19904d19704719419219018e18c18a18818618418218006d17f17d06917b06317917717517317116f0e016c0dc16a1680d605116716504d16304716015e15c15a1580c41560c01541520ba06d06906306906306305104d05104704d04706c06c06806c06806205104d04704d04704706c06806206806205005004c05004c04603303303302f02f02903303302f02f02902903302f02f02902902901701701701301300d01701701300d00d01701301300d00d00d03303102d02f02b02902115101f01b01d01900b04500904304100701701501101300f00d03f03b03703903500502700302502300103314f14d02f14b02914914714514314113f0a613c0a213a13809c01713713501313300d13012e12c12a12808a12608612412208003312111f02f11d02911b11911711511311106c10e06810c10a06201710910701310500d1021000fe0fc0fa0500f804c0f60f404603302f02902f02902901701301700d01300d03203202e03202e02801701300d01300d00d03202e02802e02801601601201601200c00b00b00b00900900700b00b00900900700700b00900900700700700500500500300300100500500300100100500300300100100100b0f30f10090ef0070ed0eb0e90e70e50e30e00de0dc0da0d80d60050d50d30030d10010ce0cc0ca0c80c60c40c20c00be0bc0ba00b0b90b70090b50070b30b10af0ad0ab0a90a60a40a20a009e09c00509b09900309700109409209008e08c08a08808608408208000b07f07d00907b00707907707507307106f06c06a06806606406200506105f00305d00105a05805605405205004e04c04a04804600b04504300904100703f03d03b03903703503203002e02c02a02800502702500302300102001e01c01a01801601401201000e00c00b00900700900700700500300500100300100a00a00800a00800600500300100300100100a008006008006004004002004002000
def orientFOutTable : Nat := 0x54409554995454444400554454005554a9949454504095504440954455404000944095944040954054505454a554a95455500000500055009450a5945050a55099944444944499449494e994
def orientGOutTable : Nat := 0x54409554554040009454955094509544944495409440e994a9945040a59444409994404095949494540054505444a954a55499545554545444009944554444445000a5505550505055000000
def orientCf2Table : Nat := 0x1c1c1c3434311c1c346831591c346831594d1818182d2d2918182d6d295d182d6d29491c1c1c3434311c1c3418312d1c3418312d1d1818182d2d2918182d1d2935182d1d29191c1c1c68684d1c1c68684d4d1c68684d4d4d1818186d6d4918186d6d4949186d6d49491c1c1c68684d1c1c68184d6d1c68184d6d1d1818186d6d4918186d1d4969186d1d49191c444034783124706838597d0450744d9541183c382d7d2920746d415d7900557149391c444068904d2470688c4d650450144d6511183c386d954920746d89496100550d49091c240468504d240468004d550450004d55051820006d554920006d05495100550549013030302c2c1c84847c7c4444108888404040282828343418808078783c3c088c8c3838303030282831848428283131108080313131282828313129808031312929088585292930584c285c3184642848315910806031594d285c483159298060314d295d08856529491c1c1c1c1c1c4444444444444040404040401818181818183c3c3c3c3c3c38383838381c1c1c3434314444343431314078783131311818182d2d293c3c2d2d2929387d7d29291c1c1c1c1c1c4444442444244040704070041818181818183c3c3c203c2038387438001c1c1c18181d444418181d1d403c3c1d1d1d1818181d1d193c3c1d1d191938454519191c44403478314440348c318540788c318511183c382d7d293c382d892981387d8929091c4440183c1d444018381d45403c381d4541183c381d45193c381d41193d384541193930303030303030303058305830305830584c2828282828282828285c285c28285c284830303030303030303084308430308430841028282828282828282880288028288028083030302c2c1c30302c7c1c44302c7c1c444028282834341828283478183c28347818381c1c1c3434312424686859590450504d4d4d1818182d2d2920206d6d5d5d00555549491c1c1c18181d242418181d1d0420201d1d1d1818181d1d1920201d1d191900252519191c4440183c1d247018381d450420741d4541183c381d451920741d41193d00257119393030303030305858585858584c4c4c4c4c4c2828282828285c5c5c5c5c5c48484848483030302c2c1c58582c2c1c1c4c6c6c1c1c1c2828283434185c5c3434181848686818183030303030305858588458844c4c644c64102828282828285c5c5c805c8048486048083030302828315858282831314c5c5c3131312828283131295c5c31312929485959292930584c2c6c1c584c2c541c244c6c541c2404285c483468185c4834501820486850180030584c285c31584c284831594c5c4831594d285c483159295c48314d295d48594d29491c1c1c1c1c1c1c1c1c441c441c1c441c44401818181818181818183c183c18183c18381c1c1c1c1c1c1c1c1c241c241c1c241c240418181818181818181820182018182018001c343168594d182d18296d5d1d1d351d3532182d296d5d491d351d32695a19192e192a1c684d684d4d186d18496d491d1d691d694e186d496d49491d691d4e694e19196e194a3030302c2c1c282828283434313131313131282828343418313131312d2d29292929293030302828312828282831313131313131312828283131293131313129292929292929302c1c28343128342818312d31312d312d1d283418312d29312d311d293529293529191c1c1c1c1c1c3434343434343131313131311818181818182d2d2d2d2d2d29292929291c1c1c3434313434343431313131313131311818182d2d292d2d2d2d292929292929291c1c1c1c1c1c34343418341831312d312d1d1818181818182d2d2d1d2d1d29293529191c1c1c18181d343418181d1d312d2d1d1d1d1818181d1d192d2d1d1d191929353519191c3431343131343134293129313129312932182d292d29292d292d322932292932292a1c3431182d1d343118291d35312d291d3532182d291d35192d291d32192e293532192a3030303030303030302c302c30302c302c1c282828282828282828342834282834281830303030303030303028302830302830283128282828282828282831283128283128293030302c2c1c30302c281c34302c281c343128282834341828283431182d28343118291c1c1c343431181818182d2d1d1d1d1d1d1d1818182d2d291d1d1d1d353519191919191c1c1c18181d181818181d1d1d1d1d1d1d1d1818181d1d191d1d1d1d191919191919191c3431182d1d182d18291d351d1d351d3532182d291d35191d351d32192e19192e192a3030303030302c2c2c2c2c2c1c1c1c1c1c1c28282828282834343434343418181818183030302c2c1c2c2c2c2c1c1c1c1c1c1c1c1c28282834341834343434181818181818183030303030302c2c2c282c281c1c341c343128282828282834343431343118182d18293030302828312c2c282831311c3434313131282828313129343431312929182d2d2929302c1c2c1c1c2c1c2c181c181c1c181c181d2834183418183418341d181d18181d1819302c1c2834312c1c2818312d1c3418312d1d283418312d293418311d2935182d1d29191c1c1c1c1c1c1c1c1c341c341c1c341c34311818181818181818182d182d18182d18291c1c1c1c1c1c1c1c1c181c181c1c181c181d1818181818181818181d181d18181d181930584c2c6c1c285c2848346831315931594d285c483468183159314d2d6d29295d29493084102880312880280831853131853185112880083185293185311129812929812909307c4028783128782838317d31317d317d41287838317d29317d3141297929297929391c1c1c1c1c1c6868686868684d4d4d4d4d4d1818181818186d6d6d6d6d6d49494949491c44403478316890688c59854d4d654d6511183c382d7d296d956d895d8149496149091c1c1c1c1c1c6868681868184d4d6d4d6d1d1818181818186d6d6d1d6d1d49496949191c240418201d685018001d254d6d551d25051820001d25196d551d05192149695119011c34313431316859682959294d4d5d4d5d32182d292d29296d5d6d325d3249495a492a1c684d186d1d684d18491d694d6d491d694e186d491d69196d491d4e196e49694e194a3030303030308484847c847c10108810884028282828282880808078807808088c0838303030303030848484288428101080108031282828282828808080318031080885082930584c2c6c1c84647c48446810886040904d285c483468188060784d3c6d088c6538491c4440347831183c18382d7d1d1d451d4541183c382d7d291d451d41357919193d19391c240418201d182018001d251d1d251d25051820001d25191d251d05192119192119011c684d186d1d186d18491d691d1d691d694e186d491d69191d691d4e196e19196e194a3030303030307c7c7c7c7c7c404040404040282828282828787878787878383838383830584c2c6c1c7c947c544424404070407004285c48346818789078503c2038387438003030303030307c7c7c287c2840407840783128282828282878787831783138387d38293084102880317c882808318540788c318511288008318529788c31112981387d892909302c1c2c1c1c7c447c18441840403c403c1d283418341818783c781d3c1d3838453819307c402878317c402838317d407838317d41287838317d29783831412979387d4129391c1c1c1c1c1c24242468246804045004504d1818181818182020206d206d00005500491c1c1c1c1c1c24242418241804042004201d1818181818182020201d201d00002500190404041414110404147411890414741189410000000d0d0900000d71098d000d71093904040414141104041400110d041400110d050000000d0d0900000d050915000d0509011010108888401010888840401088884040400808088c8c3808088c8c3838088c8c3838101010808031101080803131108080313131080808858529080885852929088585292910101060604d101060604d4d1060604d4d4d080808656549080865654949086565494940404040404040404040404040404040404038383838383838383838383838383838384040407878314040787831314078783131313838387d7d2938387d7d2929387d7d292940404070700440407070040440707004040438383874740038387474000038747400004040403c3c1d40403c3c1d1d403c3c1d1d1d38383845451938384545191938454519194040408c8c1140408c8c1111408c8c1111113838388989093838898909093889890909404040383841404038384141403838414141383838414139383841413939384141393930303058584c303058584c4c3058584c4c4c2828285c5c4828285c5c4848285c5c484830303084841030308484101030848410101028282880800828288080080828808008083030307c7c4030307c7c4040307c7c404040282828787838282878783838287878383804040450504d040450504d4d0450504d4d4d000000555549000055554949005555494904040420201d040420201d1d0420201d1d1d000000252519000025251919002525191904040474744104047474414104747441414100000071713900007171393900717139394c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c4c48484848484848484848484848484848484c4c4c6c6c1c4c4c6c6c1c1c4c6c6c1c1c1c48484868681848486868181848686818184c4c4c6464104c4c646410104c646410101048484860600848486060080848606008084c4c4c5c5c314c4c5c5c31314c5c5c31313148484859592948485959292948595929294c4c4c5454044c4c545404044c545404040448484850500048485050000048505000004c4c4c48484d4c4c48484d4d4c48484d4d4d4848484d4d4948484d4d4949484d4d49491c1c1c4444401c1c444440401c44444040401818183c3c3818183c3c3838183c3c38381c1c1c2424041c1c242404041c242404040418181820200018182020000018202000001010108888401010880c407010880c4070040808088c8c3808088c143874088c143800101010808031101080083185108008318511080808858529080885112981088511290910101060604d101060084d651060084d6511080808656549080865114961086511490940404040404070707070707004040404040438383838383874747474747400000000004040407878317070908c59850450144d65113838387d7d29747495895d8100550d490940404070700470707070040404040404040438383874740074747474000000000000004070043c201d70043c001d250420001d250538740045251974004505192100250519014040408c8c1170708c8c1111041414111111383838898909747489890909000d0d0909407004387441700438004171047400417105387400417139740041053975007105390130303058584c8484848464641010101010102828285c5c488080808060600808080808303030848410848484841010101010101010282828808008808080800808080808080830584c7c944084647c54407010880c407004285c48789038806078503874088c14380004040450504d040450144d650450144d65110000005555490000550d496100550d490904040420201d040420001d250420001d2505000000252519000025051921002505190104040474744104047400417104740041710500000071713900007105397500710539014c4c4c4c4c4c64646464646410101010101048484848484860606060606008080808084c4c4c6c6c1c64649454442410880c407004484848686818606090503c20088c1438004c4c4c64641064646464101010101010101048484860600860606060080808080808084c64105c803164105c08318510800831851148600859852960085911298108851129094c4c4c545404646454540404100c0c04040448484850500060605050000008141400004c641048604d641048084d651060084d65114860084d654960084d11496108651149091c1c1c4444402424242470700404040404041818183c3c3820202020747400000000001c1c1c242404242424240404040404040404181818202000202020200000000000000010101010101080808060806031315931594d08080808080885858565856529295d294910101010101080808008800831318531851108080808080885858511851129298129091088400c700480786038507431597d4d9541088c38147400857d65415571295d7949391010101010106060606060604d4d4d4d4d4d08080808080865656565656549494949491010101010106060600860084d4d654d651108080808080865656511651149496149091088400c70046090603c50204d4d6d4d6d1d088c381474006595654555254949694919100c040c04046050600050004d4d554d550508140014000065556505550549495149011080310885116059082911814d655d118132088529118109655d1132098649615a092a10604d086511604d084911614d654911614e0865491161096549114e096649614e094a1088400c7004088c08381474111189118941088c38147400118911410d7109098d0939108031088511088508291181111181118132088529118109118111320986090986092a10604d08651108650849116111116111614e0865491161091161114e0966090966094a0404040404042020207420741d1d451d454100000000000025252571257119193d19390404040404042020200020001d1d251d2505000000000000252525052505191921190104504d146511206d744989611d456941914e0055490d61092569714e8d66193d6e394a0404040404047474747474744141414141410000000000007171717171713939393939040404040404747474007400414171417105000000000000717171057105393975390104504d1465117495745d89814141794179320055490d61097191715a8d8639397e392a04141114111174897409890941418d418d12000d090d0909718d71128d1239398a390a04201d00250574450019052141713d05211e002519052101713d051e0126397546011a047441007105744100390575417139057542007139057501713905420172397542013a04504d146511005500490d6105055105514e0055490d61090551054e1566010156014a04201d00250500250019052105052105211e0025190521010521051e0126010126011a1010108888408080808078783131313131310808088c8c38858585857d7d2929292929101010808031808080803131313131313131080808858529858585852929292929292910884060904d8078603c4d6d31592d4d6d1d088c38659549857d65454969295d3549194040404040407878787878783131313131313838383838387d7d7d7d7d7d29292929294040407878317878787831313131313131313838387d7d297d7d7d7d292929292929294040407070047878903c502031592d4d6d1d3838387474007d7d95455525295d3549194040403c3c1d78783c3c1d1d312d2d1d1d1d3838384545197d7d4545191929353519194078318c851178318c291181318529118132387d298981097d2989320986298132092a407831387d41783138294179317d29417932387d294179397d294132397e297932392a303030303030303030303030303030303030282828282828282828282828282828282830303058584c3030582c4c6c30582c4c6c1c2828285c5c4828285c344868285c3448183030302c2c1c30302c2c1c1c302c2c1c1c1c282828343418282834341818283434181830303084841030308428108030842810803128282880800828288031088528803108293030307c7c4030307c284078307c2840783128282878783828287831387d2878313829303030282831303028283131302828313131282828313129282831312929283131292904040450504d202020206d6d1d1d1d1d1d1d000000555549252525256969191919191904040420201d202020201d1d1d1d1d1d1d1d000000252519252525251919191919191904504d749541206d745d41791d45354179320055497191392569715a397e193d2e392a4c4c4c4c4c4c6c6c6c6c6c6c1c1c1c1c1c1c48484848484868686868686818181818184c4c4c6c6c1c6c6c6c6c1c1c1c1c1c1c1c1c48484868681868686868181818181818184c4c4c6464106c6c945c88801c4434407831484848606008686890598c85183c2d38294c4c4c5c5c316c6c5c5c31311c3434313131484848595929686859592929182d2d29294c6c1c5424046c1c541804201c241804201d4868185020006818501d002518201d00194c6c1c48684d6c1c48184d6d1c68184d6d1d4868184d6d4968184d1d4969186d1d49191c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c1c18181818181818181818181818181818181c1c1c4444401c1c443440781c44344078311818183c3c3818183c2d387d183c2d38291c1c1c3434311c1c343431311c34343131311818182d2d2918182d2d2929182d2d29291c1c1c2424041c1c241804201c241804201d1818182020001818201d002518201d00191c1c1c18181d1c1c18181d1d1c18181d1d1d1818181d1d1918181d1d1919181d1d19191088408840408078803c783c31312d312d1d088c388c3838857d85457d452929352919108031803131803180293129313129312932088529852929852985322932292932292a10803160594d803160294d5d3159294d5d32088529655d4985296532495a295d32492a4040404040403c3c3c3c3c3c1d1d1d1d1d1d38383838383845454545454519191919194078317831313c2d3c292d291d1d351d3532387d297d292945354532353219192e192a4040407070043c3c3c3c20201d1d1d1d1d1d3838387474004545454525251919191919403c1d3c1d1d3c1d3c191d191d1d191d191e3845194519194519451e191e19191e191a4078318c85113c2d382989811d4535417932387d29898109453541328d86193d2e392a403c1d3845413c1d3819413d1d4519413d1e384519413d394519411e3946193d1e391a30303058584c282828285c5c3131313131312828285c5c4831313131595929292929293030308484102828282880803131313131312828288080083131313185852929292929302c1c7c444028342818783c31312d312d1d283418783c38312d311d7d45292935291904504d504d4d206d205d6d5d1d1d351d35320055495549492569255a695a19192e192a04201d201d1d201d20191d191d1d191d191e0025192519192519251e191e19191e191a04201d744541201d7419413d1d4519413d1e002519713d392519711e3946193d1e391a4c4c4c4c4c4c5c5c5c5c5c5c31313131313148484848484859595959595929292929294c6c1c6c1c1c5c345c18341831312d312d1d486818681818592d591d2d1d29293529194c4c4c6464105c5c5c5c808031313131313148484860600859595959858529292929294c5c315c31315c315c293129313129312932485929592929592959322932292932292a4c6c1c5424045c344818502031592d4d6d1d486818502000592d4d1d5525295d3549194c5c3148594d5c3148294d5d3159294d5d324859294d5d4959294d32495a295d32492a1c1c1c444440181818183c3c1d1d1d1d1d1d1818183c3c381d1d1d1d454519191919191c1c1c2424041818181820201d1d1d1d1d1d1818182020001d1d1d1d252519191919191010100c0c048080606050503159594d4d4d080808141400858565655555295d5d49491010100808118080080811113185851111110808081111098585111109092981810909108840088c1180780838118931857d118941088c38118909857d1141098d29817909390404040404045050505050504d4d4d4d4d4d00000000000055555555555549494949490404041414115050141411114d65651111110000000d0d0955550d0d090949616109090404040404045050502050204d4d6d4d6d1d00000000000055555525552549496949190404040000055050000005054d5555050505000000050501555505050101495151010104504d146511504d145d11814d655d1181320055490d610955490d5a098649615a092a04504d005505504d004905514d554905514e0055490551015549054e015649514e014a1010101010101010108810881010881088400808080808080808088c088c08088c083810101010101010101080108010108010803108080808080808080885088508088508291010100c0c0410100c600450100c6004504d08080814140008081465005508146500490404041414112020747489891d45454141410000000d0d09252571718d8d193d3d39390404040000052020000005051d2525050505000000050501252505050101192121010104504d005505206d004905511d256905514e0055490551012569054e015619216e014a1010101010108888888888884040404040400808080808088c8c8c8c8c8c38383838381010100c0c0488880c0c04044070700404040808081414008c8c1414000038747400001010101010108888888088804040784078310808080808088c8c8c858c8538387d3829101010080811888808081111408c8c1111110808081111098c8c1111090938898909091088400c700488400c3c042040703c04201d088c381474008c38144500253874450019108840088c11884008381189408c38118941088c381189098c381141098d388941093904040404040404040450045004045004504d000000000000000000550055000055004904040404040404040420042004042004201d000000000000000000250025000025001910101010101080808080808031313131313108080808080885858585858529292929291088400c70048078603c502031592d4d6d1d088c38147400857d65455525295d354919108031088511803108291181318529118132088529118109852911320986298132092a04504d146511206d745d89811d45354179320055490d61092569715a8d86193d2e392a0404040404042020202020201d1d1d1d1d1d000000000000252525252525191919191904201d002505201d001905211d251905211e0025190521012519051e012619211e011a101010888840080808088c8c1111111111110808088c8c3811111111898909090909091010108080310808080885851111111111110808088585291111111181810909090909100c0460504d08140800655511110d110d05081400655549110d1105615109091509014040404040408c8c8c8c8c8c11111111111138383838383889898989898909090909094040407878318c8c8c8c85851111111111113838387d7d2989898989818109090909094070047004048c148c00140011110d110d05387400740000890d89050d0509091509014070043c201d8c143800452511890d417105387400452519890d41053d21098d153901408c118c11118c118c091109111109110912388909890909890989120912090912090a408c113889418c113809418d118909418d12388909418d3989094112398a098d12390a303030303030848484848484101010101010282828282828808080808080080808080830584c584c4c84648454645410100c100c04285c485c4848806080506050080814080030584c2c6c1c84647c54442410880c407004285c48346818806078503c20088c14380030841084101084108408100810100810081128800880080880088011081108081108093084107c884084107c08408c108808408c11288008788c38800878113889088c113809308410288031841028083185108008318511288008318529800831112981088511290904040450504d000000005555050505050505000000555549050505055151010101010104040420201d0000000025250505050505050000002525190505050521210101010101041411748941000d0009718d050515051512000d09718d3905150512758a01010e010a4c4c4c4c4c4c54545454545404040404040448484848484850505050505000000000004c4c4c6c6c1c54545454242404040404040448484868681850505050202000000000004c6410641010540c54080c0804041404141148600860080850145011141100000d00094c64105c8031540c480859850450144d651148600859852950144d115d8100550d49094c540454040454045400040004040004000548500050000050005005000500000500014c540448504d540448004d550450004d55054850004d554950004d05495100550549011c1c1c1c1c1c24242424242404040404040418181818181820202020202000000000001c44404440402470248c708c040414041411183c383c383820742089748900000d00091c44403478312470688c59850450144d6511183c382d7d2920746d895d8100550d49091c240424040424042400040004040004000518200020000020002005000500000500011c240418201d240418001d250420001d25051820001d251920001d0519210025051901108840884040088c08388c38111189118941088c388c383811891141894109098d0939108031803131088508298529111181118132088529852929118111328132090986092a10604d604d4d08650849654911116111614e0865496549491161114e614e090966094a4040404040403838383838384141414141413838383838384141414141413939393939407831783131387d38297d29414179417932387d297d292941794132793239397e392a4070047004043874380074004141714171053874007400004171410571053939753901403c1d3c1d1d38453819451941413d413d1e384519451919413d411e3d1e393946391a408c118c111138893809890941418d418d12388909890909418d41128d1239398a390a403841384141384138394139414139413942384139413939413941423942393942393a303030303030282828282828313131313131282828282828313131313131292929292930584c584c4c285c28485c4831315931594d285c485c48483159314d594d29295d2949302c1c2c1c1c28342818341831312d312d1d283418341818312d311d2d1d29293529193084108410102880280880083131853185112880088008083185311185112929812909307c407c404028782838783831317d317d41287838783838317d31417d412929792939302831283131283128293129313129312932283129312929312931322932292932292a04504d504d4d00550049554905055105514e0055495549490551054e514e010156014a04201d201d1d00250019251905052105211e0025192519190521051e211e010126011a047441744141007100397139050575057542007139713939057505427542010172013a4c4c4c4c4c4c4848484848484d4d4d4d4d4d4848484848484d4d4d4d4d4d49494949494c6c1c6c1c1c4868481868184d4d6d4d6d1d4868186818184d6d4d1d6d1d49496949194c64106410104860480860084d4d654d65114860086008084d654d11651149496149094c5c315c31314859482959294d4d5d4d5d324859295929294d5d4d325d3249495a492a4c54045404044850480050004d4d554d55054850005000004d554d05550549495149014c484d484d4d484d48494d494d4d494d494e484d494d49494d494d4e494e49494e494a1c1c1c1c1c1c1818181818181d1d1d1d1d1d1818181818181d1d1d1d1d1d19191919191c4440444040183c18383c381d1d451d4541183c383c38381d451d41454119193d19391c3431343131182d18292d291d1d351d3532182d292d29291d351d32353219192e192a1c24042404041820180020001d1d251d25051820002000001d251d05250519192119011c181d181d1d181d18191d191d1d191d191e181d191d19191d191d1e191e19191e191a1010100c0c04080808081414111111111111080808141400111111110d0d09090909091010100808110808080811111111111111110808081111091111111109090909090909100c0408141108140800110d11110d110d05081400110d09110d1105091509091509010404040404041414141414141111111111110000000000000d0d0d0d0d0d09090909090404041414111414141411111111111111110000000d0d090d0d0d0d0909090909090904040404040414141400140011110d110d050000000000000d0d0d050d050909150901040404000005141400000505110d0d0505050000000505010d0d050501010915150101041411141111141114091109111109110912000d090d09090d090d120912090912090a041411000d05141100090515110d09051512000d090515010d090512010e091512010a10101010101010101010101010101010101008080808080808080808080808080808081010101010101010100c100c10100c100c0408080808080808080814081408081408001010100c0c0410100c0c0404100c0c040404080808141400080814140000081414000010101010101010101008100810100810081108080808080808080811081108081108091010100c0c0410100c080414100c0804141108080814140008081411000d08141100091010100808111010080811111008081111110808081111090808111109090811110909040404141411000000000d0d0505050505050000000d0d0905050505151501010101010404040000050000000005050505050505050000000505010505050501010101010101041411000d05000d00090515050515051512000d0905150105150512010e01010e010a1010101010100c0c0c0c0c0c04040404040408080808080814141414141400000000001010100c0c040c0c0c0c040404040404040408080814140014141414000000000000001010101010100c0c0c080c0804041404141108080808080814141411141100000d00091010100808110c0c08081111041414111111080808111109141411110909000d0d0909100c040c04040c040c0004000404000400050814001400001400140500050000050001100c040814110c040800110d041400110d05081400110d09140011050915000d05090104040404040404040404040404040404040400000000000000000000000000000000000404040404040404041404140404140414110000000000000000000d000d00000d00090404041414110404141411110414141111110000000d0d0900000d0d0909000d0d0909040404040404040404000400040400040005000000000000000000050005000005000104040400000504040000050504000005050500000005050100000505010100050501011010101010100808080808081111111111110808080808081111111111110909090909100c040c040408140800140011110d110d05081400140000110d11050d050909150901100811081111081108091109111109110912081109110909110911120912090912090a041411141111000d00090d09050515051512000d090d090905150512151201010e010a04040404040400000000000005050505050500000000000005050505050501010101010400050005050005000105010505010501060005010501010501050601060101060102
def orientPf2Table : Nat := 0x6a6a6a6a6a6a66665e5e5e5e3a36361212124a4a4a4a4a4a86867e7e7e2a42420a0a0a6a6a6a6a6a6a56564a4a4a4a2276766969694a4a4a4a4a4a76766969691a55554949493a3a3a3636123a3a363612123a36361212122a2a2a42420a2a2a420a0a2a42420a0a0a6a6a6a66663a6a6a565632326a56562222224a4a4a86862a4a4a763e3e4a76761a1a1a6a6a6a5e5e126a6a4a4a7e7e6a4a4a6969694a4a4a7e7e0a4a4a695d5d4a69694949496a6a6a4e4e726a6a4a4a6e6e6a4a4a6969694a4a4a6e6e524a4a694d4d4a69694949493a3a3a3a3a3a3232323232322222222222222a2a2a2a2a2a3e3e3e3e3e1a1a1a1a1a1a3a3a3a363612323286867e7e2276766969692a2a2a42420a3e3e655d5d1a55554949493a32223222223222322222222222222222222a3e1a3e1a1a3e1a1a1a1a1a1a1a1a1a1a3a32222e1e0632222a1a4626223e1a3931212a3e1a4626023e1a212d1d1a3121293d193a32228676693222867669692276766969692a3e1a6555493e1a5549491a55554949493a32222a3e3932222a1a3931223e1a3931212a3e1a3931293e1a21293d1a3121293d191282728272727e6e7e6e6e6e6969696969690a62526252525d4d4d4d4d494949494949127e697e69697e697e6969696969696969690a5d495d49495d49494949494949494949127e694265397e69425539316965553931210a5d493585295d4975293d498575293d192222227a7a72222276766e6e2276766969691a1a1a5a5a521a1a554d4d1a55554949492222221e1e0622221a1a2626221a1a2121211a1a1a2626021a1a211d1d1a21211919192222223e3e3922221a1a3131221a1a2121211a1a1a3131291a1a213d3d1a21211919197272727272726e6e6e6e6e6e6969696969695252525252524d4d4d4d4d4949494949497272728e8e066e6e5a5a26266955552121215252528a8a024d4d791d1d497575191919726e69625d116e695249817d694d49716d68524d49817d094d4968615c496d68514c48726e695a55216e695a552121695555212121524d497975194d49751919497575191919726e69524d716e695249716d694d49716d68524d49716d514d4968514c496d68514c48064639463939263126313131212121212121022d292d29291d3d3d3d3d191919191919062621262121262126212121212121212121021d191d19191d191919191919191919190626218a797126218a75716d217975716d68021d198d59511d1954514c195954514c486a6a6a6a6a6a4e4e4a4a4a4a726e6e6969694a4a4a4a4a4a6e6e696969524d4d4949493a36123612123612361212121212121212122a420a420a0a420a0a0a0a0a0a0a0a0a0a3a36123612122e0e2a0a420a0646163935112a420a420a0a4616113511022d0d2941096a663a5632225e364e927a7a1282827272724a862a763e1a7e42965a5a0a62625252526a5e124a7e695e124a7e6969127e7e6969694a7e0a695d497e0a5d49490a5d5d4949496a5e124a7e695e124a426965127e426965394a7e0a695d497e0a3549850a5d354985292222222222227a7a7a7a7a7a7272727272721a1a1a1a1a1a5a5a5a5a5a525252525252227a72766e697a72766e6969726e6e6969691a5a52554d495a524d4949524d4d4949492222222222227a7a1e1e1e1e728e8e0606061a1a1a1a1a1a5a5a262626528a8a020202227a721a5a217a721a5a2121725a5a2121211a5a522179195a52791919527979191919227a72766e697a723e62655d7296623935111a5a52554d495a5281857d529181294109227a721a5a217a721a522179725a522179711a5a522179195a527119595279711959516a6a6a6a6a6a6a6a666666666a66663a3a3a4a4a4a4a4a4a4a4a8686864a86862a2a2a6a6a6a6a6a6a6a6a5e5e5e5e6a5e5e1212124a4a4a4a4a4a4a4a7e7e7e4a7e7e0a0a0a6a6a6a5656226a6a4e4e7a7a6a4e4e7272724a4a4a76761a4a4a6e5a5a4a6e6e525252227a72766e691e8e3e9665650646463939391a5a52554d49268a918585022d2d292929221e061a26211e061a2621210626262121211a2602211d1926021d1919021d1d191919221e061a26211e061a8a217906268a2179711a2602211d1926028d1959021d8d1959516a6a6a6a6a6a6666666666663a3a3a3a3a3a4a4a4a4a4a4a86868686862a2a2a2a2a2a6a663a563222663a563222223a32322222224a862a763e1a862a3e1a1a2a3e3e1a1a1a6a663a4a8669663a4a8669693a86866969694a862a696549862a6549492a65654949496a663a563222663a4e2e7a1e3a922e728e064a862a763e1a862a465a262a9646528a026a663a4a8669663a4a2a69653a862a6965394a862a696549862a3949852a653949852922222222222222227a7a7a7a227a7a7272721a1a1a1a1a1a1a1a5a5a5a1a5a5a52525222222222222222221e1e1e1e221e1e0606061a1a1a1a1a1a1a1a2626261a262602020222222276766922223e3e6565223e3e3939391a1a1a5555491a1a3185851a31312929293a3612361212867e867e7e7e6969696969692a420a420a0a655d5d5d5d4949494949493a36123612122a422a0a420a3939353935112a420a420a0a39351135112929412941096a56225622224a764a7676766969696969694a761a761a1a69555555554949494949496a4a694a69694a694a6969696969696969694a694969494969494949494949494949496a4a694a69694a694a5569556969556955214a694969494969497549754949754975192222222222227676767676766969696969691a1a1a1a1a1a55555555554949494949492276697669697669766969696969696969691a5549554949554949494949494949494922222222222276761a1a1a1a6955552121211a1a1a1a1a1a55552121214975751919192276691a552176691a5521216955552121211a5549217519554975191949757519191922766976696976691a4955496955492175681a554955494955496875684975681954482276691a552176691a4921756955492175681a554921751955496819544975681954486a6a6a6a6a6a6a6a565656566a56562222224a4a4a4a4a4a4a4a7676764a76761a1a1a6a6a6a6a6a6a6a6a4a4a4a4a6a4a4a6969694a4a4a4a4a4a4a4a6969694a69694949496a6a6a5656226a6a4a4a76766a4a4a6969694a4a4a76761a4a4a6955554a69694949492276697669691a551a5555552121212121211a55495549492175757575191919191919221a211a21211a211a2121212121212121211a21192119192119191919191919191919221a211a21211a211a7521752121752175681a211921191921195419541919541954486a6a6a6a6a6a5656565656562222222222224a4a4a4a4a4a76767676761a1a1a1a1a1a6a56225622225622562222222222222222224a761a761a1a761a1a1a1a1a1a1a1a1a1a6a56224a766956224a7669692276766969694a761a695549761a5549491a55554949496a562256222256224a1a761a22761a6955214a761a761a1a761a2155211a55214975196a56224a766956224a1a695522761a6955214a761a695549761a2149751a55214975192222222222222222767676762276766969691a1a1a1a1a1a1a1a5555551a555549494922222222222222221a1a1a1a221a1a2121211a1a1a1a1a1a1a1a2121211a212119191922222276766922221a1a5555221a1a2121211a1a1a5555491a1a2175751a21211919196a56225622224a764a3e763e6969656965394a761a761a1a69553155314949854985296a4a694a69694a694a5d695d69695d695d114a694969494969497d497d49497d497d096a4a694a69694a694a4d694d69694d694d714a694969494969496d496d49496d496d512222222222223e3e3e3e3e3e3939393939391a1a1a1a1a1a31313131312929292929292276697669693e653e5d655d3939353935111a554955494931857d857d2929412941092222222222223e3e1a1a1a1a3931312121211a1a1a1a1a1a3131212121293d3d191919223e391a31213e391a2d211d39312d211d051a3129213d193129451925293d451925012276697669693e651a4955493931852175681a55495549493185687568293d64195448223e391a31213e391a29213d393129213d381a3129213d193129381930293d381930286a6a6a6a6a6a5e5e4e4e4e4e1282827272724a4a4a4a4a4a7e7e6e6e6e0a62625252526a6a6a6a6a6a5e5e4a4a4a4a127e7e6969694a4a4a4a4a4a7e7e6969690a5d5d4949496a663a5632225e364a2a763e127e426965394a862a763e1a7e423955310a5d354985292276697669691a551a4d554d2121792179711a554955494921756d756d191959195951221a211a21211a211a1d211d21211d211d051a21192119192119251925191925192501221a211a21211a211a3d213d21213d213d381a211921191921193019301919301930286a6a6a6a6a6a4e4e4e4e4e4e7272727272724a4a4a4a4a4a6e6e6e6e6e5252525252526a56225622224e7a4e1e7a1e72728e728e064a761a761a1a6e5a265a2652528a528a026a4e724a6e694e724a62695d726e62695d114a6e52694d496e5281497d524d81497d096a56225622224e7a4a1a761a726e5a6955214a761a761a1a6e5a215521524d794975196a4e724a6e694e724a52694d726e52694d714a6e52694d496e5271496d524d71496d512222222222221e1e3e3e3e3e0646463939391a1a1a1a1a1a2626313131022d2d2929292222222222221e1e1a1a1a1a0626262121211a1a1a1a1a1a2626212121021d1d191919227a72766e691e8e1a52554d06268a2179711a5a52554d49268a71756d021d8d19595112121212121282827e7e7e7e726e6e6969690a0a0a0a0a0a62625d5d5d524d4d4949491212121212120e0e0a0a0a0a0616161111110a0a0a0a0a0a1616111111020d0d0909091212128282721212828272721282827272720a0a0a6262520a0a6252520a62625252521212127e7e6912127e7e6969127e7e6969690a0a0a5d5d490a0a5d49490a5d5d4949491212124242391212424239391242423939390a0a0a3535290a0a3529290a353529292972727272727272727272727272727272727252525252525252525252525252525252527272726e6e6972726e6e6969726e6e6969695252524d4d4952524d4949524d4d4949497272728e8e0672728e8e0606728e8e0606065252528a8a0252528a0202528a8a0202027272725a5a2172725a5a2121725a5a2121215252527979195252791919527979191919727272626211727262621111726262111111525252818109525281090952818109090972727252527172725252717172525271717152525271715152527151515271715151516a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a6a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a4a6a6a6a66663a6a6a66663a3a6a66663a3a3a4a4a4a86862a4a4a862a2a4a86862a2a2a6a6a6a5656226a6a565622226a56562222224a4a4a76761a4a4a761a1a4a76761a1a1a6a6a6a5e5e126a6a5e5e12126a5e5e1212124a4a4a7e7e0a4a4a7e0a0a4a7e7e0a0a0a6a6a6a4e4e726a6a4e4e72726a4e4e7272724a4a4a6e6e524a4a6e52524a6e6e5252526a6a6a4a4a696a6a4a4a69696a4a4a6969694a4a4a6969494a4a6949494a69694949490606064646390606464639390646463939390202022d2d2902022d2929022d2d2929290606062626210606262621210626262121210202021d1d1902021d1919021d1d1919190606068a8a7106068a8a7171068a8a7171710202028d8d5102028d5151028d8d5151513a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a3a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a2a3a3a3a3232223a3a323222223a32322222222a2a2a3e3e1a2a2a3e1a1a2a3e3e1a1a1a3a3a3a8686693a3a868669693a86866969692a2a2a6565492a2a6549492a65654949493a3a3a2e2e063a3a2e2e06063a2e2e0606062a2a2a4646022a2a4602022a46460202023a3a3a2a2a393a3a2a2a39393a2a2a3939392a2a2a3939292a2a3929292a39392929292222222222222222222222222222222222221a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a1a2222227a7a7222227a7a7272227a7a7272721a1a1a5a5a521a1a5a52521a5a5a5252522222227676692222767669692276766969691a1a1a5555491a1a5549491a55554949492222221e1e0622221e1e0606221e1e0606061a1a1a2626021a1a2602021a26260202022222223e3e3922223e3e3939223e3e3939391a1a1a3131291a1a3129291a31312929292222221a1a2122221a1a2121221a1a2121211a1a1a2121191a1a2119191a212119191912121282827212120e0e8e8e120e0e0606060a0a0a6262520a0a168a8a0a16160202021212127e7e6912120a0a5d5d120a0a1111110a0a0a5d5d490a0a117d7d0a111109090912121242423912120a0a3535120a0a1111110a0a0a3535290a0a1141410a11110909097272727272728e8e8e8e8e8e0606060606065252525252528a8a8a8a8a0202020202027272726e6e698e8e62625d5d0616161111115252524d4d498a8a817d7d020d0d090909728e068e06068e068e060606060606060606528a028a02028a02020202020202020202728e065a26218e065202791d068a02718d05528a02791d198a02055925028d05518901728e066216118e0662161111061616111111528a02810d098a020d0909020d0d090909728e06528a718e065202718d068a02718d05528a02718d518a02055189028d055189016a663a663a3a5e365e3636361212121212124a862a862a2a7e424242420a0a0a0a0a0a6a5e125e12125e125e1212121212121212124a7e0a7e0a0a7e0a0a0a0a0a0a0a0a0a0a6a5e124e82725e124e0e728e12820e728e064a7e0a6e62527e0a16528a0a6216528a020606064646390606161635350616161111110202022d2d2902020d4141020d0d090909060606262621060602021d1d0602020505050202021d1d1902020525250205050101010606068a8a71060602028d8d0602020505050202028d8d5102020589890205050101013a3a3a3a3a3a3636363636361212121212122a2a2a2a2a2a42424242420a0a0a0a0a0a3a3a3a32322236362e2e1e1e120e0e0606062a2a2a3e3e1a42424626260a16160202023a3612867e6936122a0a655d12420a3935112a420a655d49420a11857d0a35112941093a36122e0e0636122e0e0606120e0e0606062a420a461602420a1602020a16160202023a36122a423936122a0a393512420a3935112a420a393529420a1129410a3511294109227a727a72721e8e1e8e8e8e0606060606061a5a525a5252268a8a8a8a020202020202221e061e06061e061e0606060606060606061a26022602022602020202020202020202221e063e46391e063e1639350646163935111a2602312d2926020d2941022d0d29410912121212121242420a0a0a0a3935351111110a0a0a0a0a0a35351111112941410909091282728272727e6e425a965a6965553931210a62526252525d4d799179498575293d19127e697e69697e690a495d49695d49117d680a5d495d49495d49687d68497d68095c48127e694265397e690a493585695d49117d680a5d493585295d49684164497d68095c487272727272725a5a5a5a5a5a2121212121215252525252527979797979191919191919726e696e69695a5552494d49217975716d68524d494d49497975686d68195954514c48728e068e06065a265a262626212121212121528a028a0202791d1d1d1d191919191919725a215a21215a215219791921791971592052791979191979192059201959205178187296396235115a315285817d217975716d68529129814109793d64615c195954514c48725a215279715a215219715921791971592052791971595179192051781959205178186a663a663a3a4a864a8686866969696969694a862a862a2a69656565654949494949496a5e125e12124a7e4a7e7e7e6969696969694a7e0a7e0a0a695d5d5d5d4949494949496a4e724e72724a6e4a5a6e5a6969556955214a6e526e5252694d794d7949497549751906463946393926318a859185217975716d68022d292d29291d3d649564195954514c48062621262121262102191d19211d19052520021d191d19191d19202520192520011c180626218a7971262102198d59211d19052520021d198d59511d19208978192520011c183a3a3a3a3a3a8686868686866969696969692a2a2a2a2a2a65656565654949494949493a322232222286762a1a3e1a6965553931212a3e1a3e1a1a6555213121498575293d193a866986696986692a4965496965493985682a654965494965496885684985682964483a92722e8e06866e2a5a46266965553931212a9652468a02654d792d1d498575293d193a86692a653986692a4939856965493985682a65493985296549682964498568296448227a727a72721a5a1a5a5a5a2121212121211a5a525a52522179797979191919191919221e061e06061a261a2626262121212121211a2602260202211d1d1d1d191919191919223e393e39391a311a8531852121752175681a3129312929213d643d641919541954481282720e8e067e6e429646466965653939390a6252168a025d4d912d2d498585292929127e690a5d117e690a5d1111695d5d1111110a5d49117d095d497d0909497d7d090909127e690a5d117e690a4d1181695d4d1181710a5d49117d095d496d0961497d6d0961510606060606064646464646463939393939390202020202022d2d2d2d2d292929292929064639163511463916351111393535111111022d290d41092d294109092941410909090606060606064646262626263931312121210202020202022d2d1d1d1d293d3d191919064639022d054639022d0505392d2d050505022d290545012d2945010129454501010106463916351146398a85817d399185716d68022d290d41092d2964615c299564514c48064639022d05463902290545392d29054538022d290545012d2938012c294538012c281212121212121212828282821282827272720a0a0a0a0a0a0a0a6262620a626252525212121212121212127e7e7e7e127e7e6969690a0a0a0a0a0a0a0a5d5d5d0a5d5d4949491212120e0e061212424246461242423939390a0a0a1616020a0a352d2d0a353529292906463916351126318a918181217979717171022d290d41091d3d956161195959515151062621021d052621021d0505211d1d050505021d190525011d19250101192525010101062621021d052621023d0545211d3d054538021d190525011d1930012c192530012c281212121212128282828282827272727272720a0a0a0a0a0a62626262625252525252521282720e8e0682720e8e0606728e8e0606060a6252168a0262528a0202528a8a0202021282720a621182720a6211117262621111110a625211810962528109095281810909091282720e8e068272425a462672965a3931210a6252168a026252792d1d529179293d191282720a621182720a5211817262521181710a6252118109625271096152817109615106060606060606064646464606464639393902020202020202022d2d2d022d2d29292906060606060606062626262606262621212102020202020202021d1d1d021d1d19191906060616161106068a8a8181068a8a7171710202020d0d0902028d6161028d8d5151511282728272720a620a6262621111111111110a62526252521181818181090909090909127e697e69690a5d0a5d5d5d1111111111110a5d495d4949117d7d7d7d0909090909091242394239390a350a2d352d11110d110d050a352935292911414541450909150915017272727272726262626262621111111111115252525252528181818181090909090909726e696e6969625d625d5d5d111111111111524d494d4949817d7d7d7d090909090909728e068e0606621652028a0211810d718d05528a028a0202810d058d050961155189017296395a31216235522d791d11810d718d05529129793d198141455925096115518901726211621111621152098109118109716110528109810909810910611009611051800872621152817162115209716111810971611052810971615181091051800961105180086a6a6a6a6a6a5e5e5e5e5e5e1212121212124a4a4a4a4a4a7e7e7e7e7e0a0a0a0a0a0a6a663a663a3a5e364e2e922e12820e728e064a862a862a2a7e424696460a6216528a026a663a5632225e364e2e7a1e12820e728e064a862a763e1a7e42465a260a6216528a026a5e125e12125e124a0a7e0a127e0a695d114a7e0a7e0a0a7e0a115d110a5d11497d096a5e124e82725e124a0a6e62127e0a695d114a7e0a6e62527e0a114d810a5d11497d096a5e124a7e695e124a0a695d127e0a695d114a7e0a695d497e0a11497d0a5d11497d09064639463939022d022d2d2d050505050505022d292d29290545454545010101010101062621262121021d021d1d1d050505050505021d191d19190525252525010101010101068a718a7171028d02618d61050515051510028d518d5151058980898001010c010c083a3a3a3a3a3a2e2e2e2e2e2e0606060606062a2a2a2a2a2a46464646460202020202023a32223222222e1e2e1e1e1e0606060606062a3e1a3e1a1a46262626260202020202023a9272866e692e8e2a62655d0646163935112a9652654d49468a81857d022d0d2941093a2e062e06062e062a024602064602392d052a46024602024602052d05022d052945013a2e062a46392e062a02392d064602392d052a4602392d294602052945022d052945012222222222221e1e1e1e1e1e0606060606061a1a1a1a1a1a2626262626020202020202227a727a72721e8e3e6296620646163935111a5a525a5252268a819181022d0d294109227a72766e691e8e3e62655d0646163935111a5a52554d49268a81857d022d0d294109221e061e06061e061a022602062602211d051a26022602022602051d05021d05192501221e063e46391e061a02312d062602211d051a2602312d292602053d45021d05192501221e061a26211e061a02211d062602211d051a2602211d192602051925021d051925011282728272720a620a5262521111811181710a62526252521181718171090961096151127e697e69690a5d0a495d4911117d117d680a5d495d4949117d687d6809095c095c481242394239390a350a2935291111411141380a352935292911413841380909340934287272727272725252525252527171717171715252525252527171717171515151515151726e696e6969524d52494d4971716d716d68524d494d4949716d686d6851514c514c48728e068e0606528a52028a0271718d718d05528a028a0202718d058d05515189518901725a215a21215279521979197171597159205279197919197159205920515178517818726211621111528152098109717161716110528109810909716110611051518051800872527152717152715251715171715171517052715171515171517051705151705170506a6a6a6a6a6a4a4a4a4a4a4a6969696969694a4a4a4a4a4a69696969694949494949496a663a663a3a4a864a2a862a6969656965394a862a862a2a69653965394949854985296a56225622224a764a1a761a6969556955214a761a761a1a69552155214949754975196a5e125e12124a7e4a0a7e0a69695d695d114a7e0a7e0a0a695d115d1149497d497d096a4e724e72724a6e4a526e5269694d694d714a6e526e5252694d714d7149496d496d516a4a694a69694a694a4969496969496949684a69496949496949684968494968496848064639463939022d02292d29050545054538022d292d2929054538453801012c012c28062621262121021d02191d19050525052520021d191d1919052520252001011c011c18068a718a7171028d02518d51050589058970028d518d5151058970897001018c018c503a3a3a3a3a3a2a2a2a2a2a2a3939393939392a2a2a2a2a2a39393939392929292929293a32223222222a3e2a1a3e1a3939313931212a3e1a3e1a1a393121312129293d293d193a86698669692a652a4965493939853985682a654965494939856885682929642964483a2e062e06062a462a02460239392d392d052a4602460202392d052d052929452945013a2a392a39392a392a2939293939293929382a392939292939293829382929382938282222222222221a1a1a1a1a1a2121212121211a1a1a1a1a1a2121212121191919191919227a727a72721a5a1a525a522121792179711a5a525a525221797179711919591959512276697669691a551a4955492121752175681a55495549492175687568191954195448221e061e06061a261a02260221211d211d051a2602260202211d051d05191925192501223e393e39391a311a29312921213d213d381a3129312929213d383d38191930193028221a211a21211a211a1921192121192119201a21192119192119201920191920192018120e060e06060a160a1616161111111111110a1602160202110d0d0d0d090909090909120a110a11110a110a1111111111111111110a11091109091109090909090909090909120a110a11110a110a0d110d11110d110d050a110911090911091509150909150915010606060606061616161616161111111111110202020202020d0d0d0d0d090909090909061611161111161116111111111111111111020d090d09090d09090909090909090909060606060606161602020202110d0d0505050202020202020d0d050505091515010101061611020d051611020d0505110d0d050505020d090515010d09150101091515010101061611161111161102090d09110d09051510020d090d09090d09101510091510010c08061611020d05161102090515110d09051510020d090515010d0910010c091510010c081212121212121212121212121212121212120a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a12121212121212120e0e0e0e120e0e0606060a0a0a0a0a0a0a0a1616160a16160202021212120e0e0612120e0e0606120e0e0606060a0a0a1616020a0a1602020a161602020212121212121212120a0a0a0a120a0a1111110a0a0a0a0a0a0a0a1111110a11110909091212120e0e0612120a0a1616120a0a1111110a0a0a1616020a0a110d0d0a11110909091212120a0a1112120a0a1111120a0a1111110a0a0a1111090a0a1109090a1111090909061611161111020d020d0d0d050505050505020d090d09090515151515010101010101060205020505020502050505050505050505020501050101050101010101010101010106020502050502050215051505051505151002050105010105010c010c01010c010c081212121212120e0e0e0e0e0e0606060606060a0a0a0a0a0a1616161616020202020202120e060e06060e060e0606060606060606060a16021602021602020202020202020202120e060a16110e060a1611110616161111110a1602110d0916020d0909020d0d090909120e060e06060e060a021602061602110d050a16021602021602050d05020d05091501120e060a16110e060a02110d061602110d050a1602110d091602050915020d05091501060606060606060606060606060606060606020202020202020202020202020202020206060606060606061616161606161611111102020202020202020d0d0d020d0d0909090606061616110606161611110616161111110202020d0d0902020d0909020d0d0909090606060606060606020202020602020505050202020202020202050505020505010101060606161611060602020d0d0602020505050202020d0d0902020515150205050101010606060202050606020205050602020505050202020505010202050101020505010101120e060e06060a160a8a168a1111811181710a1602160202110d8d0d8d090961096151120a110a11110a110a7d117d11117d117d680a110911090911095c095c09095c095c48120a110a11110a110a4111411111411141380a110911090911093409340909340934280606060606068a8a8a8a8a8a7171717171710202020202028d8d8d8d8d5151515151510616111611118a818a7d817d71716d716d68020d090d09098d615c615c51514c514c480606060606068a8a02020202718d8d0505050202020202028d8d050505518989010101068a71028d058a7102590525718d59052520028d510589018d5178011c518978011c180616111611118a8102090d09718d61051510020d090d09098d61101510518980010c08068a71028d058a7102510589718d51058970028d510589018d5170018c518970018c501212121212127e7e7e7e7e7e6969696969690a0a0a0a0a0a5d5d5d5d5d4949494949491212121212127e7e424242426965653939390a0a0a0a0a0a5d5d3535354985852929291282720e8e067e6e425a46266965553931210a6252168a025d4d792d1d498575293d191212121212127e7e0a0a0a0a695d5d1111110a0a0a0a0a0a5d5d111111497d7d0909091282720e8e067e6e0a52168a695d4d1181710a6252168a025d4d710d8d497d6d096151127e690a5d117e690a49117d695d49117d680a5d49117d095d4968095c497d68095c48061611161111020d02410d41050545054538020d090d0909051534153401012c012c2806020502050502050225052505052505252002050105010105011c011c01011c011c1806020502050502050289058905058905897002050105010105018c018c01018c018c501212121212124242424242423939393939390a0a0a0a0a0a3535353535292929292929120e060e06064246422646263939313931210a1602160202352d1d2d1d29293d293d191242390a351142390a85117d393585117d680a3529114109352964095c294164095c48120e060e060642460a02160239352d110d050a1602160202352d050d052941450915011242390a351142390a2911413935291141380a352911410935293809342941380934280606060606062626262626262121212121210202020202021d1d1d1d1d19191919191906060606060626268a8a8a8a2179797171710202020202021d1d8d8d8d19595951515106463916351126318a85817d217975716d68022d290d41091d3d64615c195954514c48060606060606262602020202211d1d0505050202020202021d1d050505192525010101064639163511263102290d41211d3d054538022d290d41091d3d381534192530012c28062621021d05262102190525211d19052520021d190525011d1920011c192520011c181212121212120a0a0a0a0a0a1111111111110a0a0a0a0a0a1111111111090909090909120e060e06060a160a02160211110d110d050a1602160202110d050d05090915091501120a110a11110a110a0911091111091109100a110911090911091009100909100910080606060606060202020202020505050505050202020202020505050505010101010101061611161111020d02090d09050515051510020d090d0909051510151001010c010c080602050205050205020105010505010501040205010501010501040104010104010400
def orientMpPairTable : Nat := 0x444034940445001454045080046804488034900145c054800343c0248c0144c044640247c0546005478024740514c003e003430043ec013f0045040014400404044240342c0111403138013f80541c033d802428013e8041440440002418053fc054140210c0241005100050d80031003370043200132404500000d00033c043640336c010a0030c40132c0535c03304023680131c040d00433402358053300535402098023500508c054700046c0045800440035093c44055448014484d338003140030003300013000221c2321823204231ec31378821ec7e05c7d1f4271f47b278062740626006248144386b2486705c662500a2506449440490404884049456464474704647843488544804f4604e4904c4844b48c49460473444645845474444744346c4143c484545a45c584685747c5c4605b474594445544c52440504504d4484a3480034000328003080350123308380d03931801318302d8402d4402c0402a84e49cfd2a8f90d0f82b0442b0f60142309c310fc340ac270b03437423010230c8340f0310f8270083100c270b8360e831090250f4270a834010340c0250e4360bc360e025004250dc360003640c00408003f4003dc03504f33dc1b1441c3e4013e4133b0403ac40398403804e4a0cd380c9144c838844388c60140611014170171200a12417434060100613c171641416c0a0081400c0a12c1915c14104081680a11c1701017134081581913019154080040815019000194fc004f8004f0004fcbe4ccb24d8b14e0af4f0bc4e8b94c8034f8b74ecb64f4b44c8b205cb14c0b04dc014dcaf4d4ae4a4b34bcc24c4c04d0bf4e4c44c8c34dcc14acbd4b4bb4a8ba4b8b84b0b50d48a09c7e0fc7d0ac7b0b4880b0850cc83374820c8800947e0107d0f07c0a47b0f87a0b87f0e88e0908c0f48b0a8900948f0a48d0c0890e4870bc860e0840dc81148730145d110671706612064128711246e1406c4346b0105d13c691086701066164651186416c630086000c5e12c6815c77104751687411c7910878010611187613472158701306f1546d0045f1506a000621ac00188001740317401174021b8561c000180471c04618043188541884f1ac4c1804b1b8001ac49174471b8461c045174431c041188031ac01180481b85a174581b8571745c1745b1b80417459188551b852188501ac4d180021ac4a174053702336c2336423370393342a34829354263643735c323303136c2f3602e3682c3302a34429328283502735026340243042b3243d32c3b33c3a3583f3303e3503c3103831c3530833320303182d4300642c06424064301c34c004000d40c0c414094241a41c153fc1442c1242011344004280f3fc0d3440c3f40b4100a410094080731403338013d80e3f0203f81e4041d418223fc21344044101f3e01b3e8183dc163ec1330c023e410300050c4230a02308c3108c2708c251380611406100141000a10008088910849107c910489f0789c0489805c9706895068940605d0585d0405d06097028a6088a70389e0409603cab02060058922a13f054a8020a6010a707ca50305e0309e0849d044a9074a001c990809a034a3020a10309b04c98070ad048ac06c94068aa2fc232f8232f0232fcf82cd042d9052e0ff2f0f72e9092c8312f8f52ed3e2f5062c9041b9052c1032dc272dcff2d4fe2a5072bd002c4fa2d0fb2e5022c9012dcfc2acf92b50b2a90a2b8f62b1083d4063d0063c8063d4c83a4d43b0d53b8cf3c8c73c0d93a0143d0c53c53d3ccd63a0d41b8d5398d33b40a3b4cf3acce37cd7394d039cca3a8cb3bcd23a0d13b4cc384c938cdb380da390c6388d81bc401b44019c4017c4e4994217d340113518c4418d2f0d4230cc230b42309431375410951b0111c0a4270a5161480614006128061081443540108eb010ec1180a118e61ac40188401744e17444174421e4911e0911d8911e5351c0401a9291bd281c9261d9331d1301a49f1e12e1d52d1b8401dd2b1a5291b92819d271c4951c5261b5251884e1ac441792a199391a1371b1361cd3b1a53a1b8511c538185341913217d311952f1804218d2c174532405d23c5d2345d2407d2108921c8a224842347c22c8e20c6023c7a231242388b20c890d08a204882205e22084218831e88c200852087f214802288720c86220811f07e1f8901ec8f1fc7b1f48d0fc910f8910f0910fd1c0d8230c1100d50f0e10d0f11a0e9170bc9f0f9150ed140d0230f5120bd100d10f0b50e0dc950dd0d0cd0c0a0310c427091110b1200b91e0c91d0e5220bd210d0340dd1f09d1b0a919095180ad16098250a51308c3629c5d2985d2905d29c6626c72278732806d2906528877268602986328cf42947426872144732607127c5e27c6d2746c2447525c6e2646827069284702686f27c6a24c67254792487825864250761709116c9116491170ec14c06134e0148df154dd164ea15ce71309f16ce5160e414406168e2130e0144df128de15095150dd140dc114141380a104e1124f012cee13ced158f2130f114417150ef110eb11ce9108e8120e610c08118e3100190505d02c5d0186005c5d0185e0185f0645d05c6102c600245f0505e0186200c91008910009f01091000950009301491010a20089f0049300c95000a4
def orientXyMpTable : Nat := 0x5e5795e5705e5795e5605a1795e56758179581685816859d5a59d79581605a1795e570581685816859d67569675a1605a1675616756168569675615a561605a16059d5a561585695a561585e6b0abd70abab0ab9605a2af6f167bc6f0bbef4bceeebc95abb6ae582f1ab6afbc1b4bbead696eeaaaaa56aedab5a56b6aa561acbb2ebbaae9b959fb8ee8ab5a5aaae7b9ae5b919fb8d9d5e6479197091647915605a246b8967b7addb6ee1b82dab7d5ab6645582de91246b76dcb6e44b46da9024056ad9912d1b6240562d7b5ad5b52d3b3accb2ed2912d1902d0b3eceb36ccb2eca5e6729c5709c2729c1605a271b2567b16c4b0ac8b1ec1b195ab0270582c59be71b12c3b0a6fae2c19ae6b56ac09beb8afe6b562beaf6bcaeebaad6b3acab99beb89aeb7adab5ad2b3acab16f1bc6f1b46f1bc6f1a56b5bc6f1ac695bc695ad695ad6b19f6b1bc695a56b5bc6f1b4695ad695ad6b1ac67dac6b5a56b5ac675ac675ad67dac6759f675a56b5a56b19f6759d67d9f6759d5e6b0abd70aba8ca09605a27f30d679f6ac9ee77a3a8a9d15aa1e825827dab67fab0ba9eeab6f68aaaaa956a879d4aa2ca73560b19f2899fa859e4a49e2769d4aa9ce8d9ea79a2ca49e0a230cc330cba30cc330caa2c8c330cb12a8c32a8b22a8b22c4a42c4c32a8aa2c8c330cba2a8b22a8b22c4b1290b12c8aa2c8b1288b1288b2290b1288a4288aa2c8aa2c4a4288a2290a4288a25e6729c5709c197635605a18a1f9676226e61982665955fd5a6498d581889bd8a9b87561a6d9b1959ae6a56992600651b57e5606c61d94625906105f60d81600655f998615846585f60c5d1f87e1f8751f87e1f8651b47e1f86c1947e1946d1946d1b05f1b07e194651b47e1f8751946d1946d1b06c17c6c1b4651b46c1746c1746d17c6c1745f174651b4651b05f1745d17c5f1745d5e64791970915775b1605a1690e5675964358d5e5e97556d5a5c96c581659116990c3058e42905759023f56972570200a15956027591745996f5841a57d5d5702056578589615d81a57c180e4390e4300e4390e4200a0390e42708039080280802809c1a09c39080200a0390e430080280802809c27068270a0200a0270602706028068270601a060200a02009c1a060180681a060185e570aa170a9d605a1605a1675e5675a15a59d5a5e5795695a5e56858168a99675697059ea45c179a96a456979561605a1585616756960561605a15a59d5856160561685816859d5a59d5830e699a0ba99d20458aa2c9131f8b14466543d0b4891e420a446d162a911999139947543e6498d1e98a612911b424651b5072886c4411d449194345f4310a4246541d214390d47c5f4305d30e3e8f4ba8f1013dcaa2c8f40e4b13ca3a3c0ec40cff3a4a43f0f72a8f28ecf48e8303c2398e0ff8de36290fc3a8200a0e8288273c4fe3ccfa3b81a3b4eb3a8203a1023bcee4001a3b4185e61c86d7086a19855605a21204567852118421885e0d8595a82a155821484e12844148420f83a0d8320b56a0a8101003e035600d8260881e068000e7fa058101080e02806007fc0e7f80c1faa3a8875a849c248651b48f0446c2369f22c872789a2105f25c921948da808fa7c1422e9ea749aa729b17c972141003c831740d23099238952240e220862141020c9d2288926c0e2200c0e69aa6430a6057134200a04a044271229611842164550fc1a1484d08048a5c4aa581411a95a5055a4e92068521001003c3e0600d11c54124501100e10c41100100f858114441580e10c0c0441104414044110441003c110440d040110400f0400f0340e034110401003c11044140400f0400f0340d0380d03c1003c0d0300d0300f0380d0300e0301003c100340e0300c0380e0300c30e91a40baa3e8ea28aa2ca875e4b1a2686a168da3282a2ca49fe8a2aa89a2287a1970a1684a0e82a06802927f9e5605a278289679fa7d9f27b9d55a9ce7a9e5609e2779da759d15a9cd581f99c66c7566999654651b5925e46c651916419865d8d6585f629951959464d92645706418f6398d6318b17d8a611605a183175676258861d866015a5f9856116060d82605805fd5a5f9580e57d5f0305ed7a5d4200a1725e4275d1715bd785dd6c5d81a5a575081745cd725c5705bd6e5b56c5ad6a06969585605a15f0616759965591635715a565625856057d5e5755c56d5a5655830cc330cba30cc330caa2c8c330cb12a8c32a8b22a8b22c4a42c4c32a8aa2c8c330cba2a8b22a8b22c4b1290b12c8aa2c8b1288b1288b2290b1288a4288aa2c8aa2c4a4288a2290a4288a25e6729c5709c197635605a18a1f9676226e61982665955fd5a6498d581889bd8a9b87561a6d9b1959ae6a56992600651b57e5606c61d94625906105f60d81600655f998615846585f60c5d30e699a0ba99d20458aa2c9131f8b14466543d0b4891e420a446d162a911999139947543e6498d1e98a612911b424651b5072886c4411d449194345f4310a4246541d214390d47c5f4305d1f8de37475370de370651b4dd9806c9725b9665f97a589745f95cdc1965c36cdd96e5a964db93e5835cd717e5736e4f958d7176559525394a519324a9265036e4f35e4e9364c92e4a926485e64791970915775b1605a1690e5675964358d5e5e97556d5a5c96c581659116990c3058e42905759023f56972570200a15956027591745996f5841a57d5d5702056578589615d81a57c1830e3e8f4ba8f1013dcaa2c8f40e4b13ca3a3c0ec40cff3a4a43f0f72a8f28ecf48e8303c2398e0ff8de36290fc3a8200a0e8288273c4fe3ccfa3b81a3b4eb3a8203a1023bcee4001a3b4180e4d53503034cd534c200a0d48d4278c6308ba348ce2d8c81a8b0d308231348d48c22f8b8d28922d338ce06a2c34a248acce0622a8a62889e268861f87a2534a2433a2388a218821f87a1d5e61c86d7086a19855605a21204567852118421885e0d8595a82a155821484e12844148420f83a0d8320b56a0a8101003e035600d8260881e068000e7fa058101080e02806007fc0e7f80c1f8de37475371fd7e4651b5f77886c7e1f67d5fc7edf27e85f7c1f9195f836df77d9da7d5f47cdf235df117df07a9cb74de9175d27bdee7b5ec799c5791eb7a9cb7a5e879de6795c5791c30e4d53503034de3778200a1dc78827775db765e1781d677c1a751de081dd349dc76dda765d875dd6339d5069d4731cb74dca061d2745d073dce71dc5711cd731cb729c9721c7719c5711c30441104414044110441003c110440d040110400f0400f0340e034110401003c11044140400f0400f0340d0380d03c1003c0d0300d0300f0380d0300e0301003c100340e0300c0380e0300c6f1b4709b4705a56b5a56b5ac6f1ac6b59f6b19f6f1bc67d9f6f1ad695ad701ac67db46b1be6d1bc6fdbe67dbc675a56b59d675ac67da5675a56b59f6b19d675a5675ad695ad6b19f6b19d30cba330ba32dbd6e0aa2c9b66f0b16ddb56cdbb6e9b06e4a46b9b82a9b7329b66d5b46cdb26c5b0325af291ae699a56b5a4289ac6adaa6a5a86859f679a7699a5691a3689a16819f6799d1f99c66c7566999654651b5925e46c651916419865d8d6585f629951959464d92645706418f6398d6318b17d8a611605a183175676258861d866015a5f9856116060d82605805fd5a5f9580e57d5f0305ed7a5d4200a1725e4275d1715bd785dd6c5d81a5a575081745cd725c5705bd6e5b56c5ad6a06969585605a15f0616759965591635715a565625856057d5e5755c56d5a565581f8de374753707c1c4651b46e0146c1a8da1a0631fc7a1805f1dc711946a36c6e368081a0d93607a35cd617c771840400c5e174011a4791ac741980219062184041787d19c661ec02190000e4d53503034c370b0200a02901427094d108c1e0e83506c1a0c82c08025348293440808cd033c35338cd068320700400c1906001090340982f0840207c1d0700406438088210d80207c000140501408014050140400c050140101005010030100300402004050100400c05014080100301003004010080100c0400c01000010000300801000020000400c040040200000008020000030cba330ba32caa2c8aa2c8b130cb12c8a42c4a430cc3290a430cb22a8b2328b1290ba2c4c82e8c3324c8290c3288aa2c8a2288b1290aa288aa2c8a42c4a2288aa288b22a8b22c4a42c4a21f87555c75558651b4651b46c1f86c1b45f1b05f1f87e17c5f1f86d1946d5546c17c751b1531d47e5515317c7e174651b45d1746c17c65174651b45f1b05d174651746d1946d1b05f1b05d0e43054830544200a0200a0270e4270a01a09c1a0e4390681a0e42808028540270683009d4e0c03953d4e06839060200a0180602706820060200a01a09c1806020060280802809c1a09c180154d5300852d3f4d40400d32044014c1494b92a5053d49c024e9350113052932524144b94851d3d519450093a4a01003d260000d4bd3c4c5384b00e4ad294a010499404b52c4f80e4ac0c0454450c14509414f41003d3a0140d4f1394e1404fd354f80e4c93d0413c4ed3a4e4084e1374d9354d133039324b00400d2b030014c5304bd2e4a0024992d4b0044ad2a4a52849c02498001f9254907548d22478651b51b30c6c4751a465214811647c5f44d1e1951d4711b468ba4651845d164551417d13434aa2c90c174b1449114410f424a441d0e434aa4310b42909420a441ca20e50641430411033fc200a0fc30c273f8fb3e902404f74001a3d0ff080fe3f4fc3ecba3e8f93e0f73d8f5068f43b8aa2c8ed060b13ccf23c4f03a8a43a0ef3b8aa3b4ec3acea3a4a43a0a201482204082007f1e80400c771f8011e4761d07d1f0711ec021b87a010791e0771d8751d0731c8711c06f0086e198651b4640006c1ac6a1a4681845f178671986519063188611805f1785d0143d0f0080ec3a0d40400c320e4010d0310bc380dc2c0d8020a435010340cc320c4300bc2e0b42c0ac2a00829084200a01f0002709825090230701a064220842007c1e0741c06c1a064180441405c140581003c1003c0d0440d03c0e0340e044110380e0440f0400f0540d03814034120501104c12038110301003c0c0300d038100301003c0e0340c030100300f0400f0340e0340c30ce7398ba394c12d8aa2c8b3014b12bce32b4a8310bf294a42f0b62a8af390b338c082b4e2384bf380df290bc2980400ca3288012b8be2c0b92ac022a4a72980428cc22b0ab300022a4001f8de374753707c1c4651b46e0146c1a8da1a0631fc7a1805f1dc711946a36c6e368081a0d93607a35cd617c771840400c5e174011a4791ac741980219062184041787d19c661ec02190000e4d53503034c370b0200a02901427094d108c1e0e83506c1a0c82c08025348293440808cd033c35338cd068320700400c1906001090340982f0840207c1d0700406438088210d80207c0030cba330ba32caa2c8aa2c8b130cb12c8a42c4a430cc3290a430cb22a8b2328b1290ba2c4c82e8c3324c8290c3288aa2c8a2288b1290aa288aa2c8a42c4a2288aa288b22a8b22c4a42c4a2014c731808314c42fc0400cbc30c012f8bb2e4c2304b6300022ccbf010be2f4bc2ecba2e4b82dcb62d4b4008b32acaa2c8a9000b12c0af2b8ad298a428cac2acaa2a4a829ca6294a428ca2044a12801427c9e2681003c971f80d264962549d2709226c0e23c9a0409926097258752549424c92244900388f224651b4880306c2388d2308b2145f20c8a2246522087218852105f20c5d01482204082007f1e80400c771f8011e4761d07d1f0711ec021b87a010791e0771d8751d0731c8711c06f0086e198651b4640006c1ac6a1a4681845f178671986519063188611805f1785d0445c16c14168591541003c520e40d150511405815c4d1580e128550405414c52144301404f1384d1304b0384a110200a043030271244811c461001a0f8451102010c42104400fc1a0f8180143d0f0080ec3a0d40400c320e4010d0310bc380dc2c0d8020a435010340cc320c4300bc2e0b42c0ac2a00829084200a01f0002709825090230701a064220842007c1e0741c06c1a064180441405c140581003c1003c0d0440d03c0e0340e044110380e0440f0400f0540d03814034120501104c12038110301003c0c0300d038100301003c0e0340c030100300f0400f0340e0340c0140802c080280400c0400c010140100c0200402014050080201403010030240100808004060200501c06008050000400c0000001008040000400c02004000000400003010030040200400
def orientTopMidTable : Nat := 0x5294a5294a501400280a528000014a528000014a0294a52940529400294a4a9294a549529200254a631ad6b58c631a00358c529294a54a525200252a5292a5254a5254a5292a4a92a525495294a5294a00008400000010842000528000014a500000000a0014a5280000140028000280000140528000014a4a5294a5294a52002529025294a5204a5294a52931806300c6318c6318c631cc7398e639ce739ce74a5294a529481294a40939cc7398e7398e739cc76b5ad6b5ad6b5ad6b5ad4a5294a52900000000004a400001294a40000129001294a4004a4000012942108421084a400001295ad8c6316b5ac000016b5ac000016b5ac000016b4a5084212942000001084a50842129421294a50842108421084a5294a5295294a5294a5294a5294a5294a5294a5294a5294a0000000000000e739c004a400001290000000000001294a400000000000000000000004a4000012942108421084200000108529084214a529084214a0010842000421084210829400000a5294a5294a5294a5294a5318c6318c642108421080010842000421294a508421294a508318a5294c6294c6318a539ce739ce739ce739ce76b5ad6b5ad6b5ad6b5ad481200240948120024094a400001294a4000012902520025200252002520425000212842500021285ad800316b5ad800316b5ac000016b5ac000016b4a100021094a100021094a1094a1094a1094a109425094a128425094a1285294a5294a5294a5294a5294a5294a5294a5294a0000738000000073800048000000094800000009001200240000120024000240000120024000012042100021084210002108529084214a529084214a0210842100021084210029405280a529405280a5298a6314c5298a6314c540108420084010842008421294a508421294a508314a6314a6314a6314a639ce739ce739ce739ce7739ce739ce739c0039ce739ce739ce731cc6398e639ce739cc739cc639ce5ad6b5ad6b5a5694ad2b5296b5ad4a5296002d4a0000a500000014a528004ad6b5ad695ad694ad6b0000a500000014a528006b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad5294a5294a5294a5294a5294a5294a5294a5294a0014a528000014a528005294a5294a528000014a4a5294a5290000000000001294a4004a40000129318c6318c600000000004a54a529294a400001290000000000000c6318000000000000000c631800000c63180031800000c60000000000000c631800529400294a529400294a4812002409481200240902520025200252002520300c001806300c0018064a540029294a540029290000630000000063000000006300000000630000018c0018c0018c0018c0000063000000006300000280a50140501400280a02409481204812002409024094812048120024095ac0b5816b5ad6002d6b01ce739ce039ce739ce76318c6318c631800318c39ce739ce7380e739c075ad4b5a96b5a96b5ad4b4200630108400c00180801806300c0300c00180652d4b5a96a5ad6b5ad6b0240a5012048140028090200630100420c0019080000630000000c0018000000a5000000140028005318c6318a6318a5318c01806300c0300c0018060000630000000c0018006318c6318c6298a5314c001094a000001200240052d4a5296a5ad400296b0000948000001294a4005ad4a5296b5a9400294b39c07380e739ce739ce73a0e841d074210842108420e841d0841d08420e85ad6b5ad6b5816002c0b39ce739ce739ce001ce74a5294a52949d20024e902d6b5ad605ad6002d6b3a5294a5274a52002529739cc639ce739cc639ce6adab5b56d6adab5b56d5b5ab5b5ab5b5ab5b5ab521484290a521484290a529694ad4a529694ad4a0010a520000010a520000010a520000010a52000429484294842948429480010a520000010a520004a9294a549525400292a4210842108481200240902508421204212002508294a5294a5300c001806425294a5284a140029090000630000000a5294000000630000000a529400018a5294c0294c0018a50000630000000a5294005294a5294a5294a5294a318c6318c6000000000031800000c631800000c6000c63180031800000c6294a5294a531800000c6421294a508420000010842000001084200000108318a5294c629400000a5318a5294c6294c6318a5294a5294a5318c6318c639ce739ce739ce739ce739ce739ce739ce739ce70000000000000842100031800000c60000000000000c6318000000000000000000000031800000c6294a5294a529400000a539ca5294e739ca5294e7000a529400294a5294a510800000421084210842108421084218c6318c63294a5294a5000a529400294c6318a5294c6318a518c42108631086318c4221084210842108421084739ce739ce7398c631ce6b5ad6b5ad5ad6b5ad6b5adad6b56b6b56b5adad5294a5294a42108421085296b5ad4a529294a54a00108420000014a5280000108420000014a528004214a52908529084214a00108420000014a528004a92a52549525200252a425094a1284010002008021094a1004a10002109298a6314c5280a0014054252a525284a120025090000528000000c5298000000528000000c529800014a6314a0314a0014a60000528000000c5298005294a5294a5294a5294a300c001806300c00180631800000c631800000c6018c0018c0018c0018c0298a0014c5298a0014c54212002508421200250842000001084200000108314a0014a6314a0014a6314a6314a6314a6314a6298a6314c5298a6314c539ce739ce739ce739ce739ce739ce739ce739ce70000420000000042000030000000063000000006000c001800000c00180001800000c001800000c0294a0014a5294a0014a539ca5294e739ca5294e7014a5294a0014a5294a01080210042108021004210c431886210c4318862280a529405280a529405294c6318a5294c6318a518843188431884318843210842108421084210846b1ac6358d63580031ac62d8b5b16c5816002c0b02d8b5b1605b16002d8b5a96a52d4b52d400296a525494a92a4812002409524000012a4a80000149025494a9204a920025494a96a52d4952d494a96a4a528425294a900021494a1284250940100020085a96a52d4b525494a92a4a1494a9094252002528525284252a4a500021290000840000001094a0000000840000001094a000525294a52a4a52a52529021284250042500021280000840000001094a0004a5294a5294a92a525490000738000000e841c0039800000c73000000006000e631c00000c00180001800000c031c00000e6314c5298a6298a0014c541d073a0e8398e001cc731d073a0e63a0e001d07014c5298a0298a6314c531405280a6298a6314c5318c6318c631cc7398e6314c5298a6280a631405398c6318c7318c7398c6500000000a0280a50140000000000001806300c0300000000601800000c030000000060000630000501000200a0200a50100300000000601405280a040100020080280a5014040000000080200948100280000000501805280c0000a0014000000000000000a0014000000000000280c00180501805280c0000a0014000000000000300c00180601405280a000080010000000000000000000000001800000c00000000000000063000030000000060000000000280000000501405280a0280000000501c07380e0380000000701407380a0280a0014050000528000100400080200800000401806000c030080210040000a00140001405280a01006000c0200c0210060500000000a0280a50140501400280a0280a50140000000000001806300c0300000000601800000c030000000060000630000501000200a0200a50100300000000601405280a040100020080280a501404000000008020094810040000000080200000100280000000501805280c0000a0014000000000000000a0014000000000000280c00180501805280c0000a0014000000000000300c00180601405280a0380e001c0701c07380e0380e001c0701c07380e000080010000000000000000000000001800000c00000000000000063000030000000060000000000280000000501405280a0280000000501c07380e0380000000701c05280e0380000000701407380a0280a0014050000528000100400080200800000401806000c030080210040000a00140001405280a0280c00180501406300a01006000c0200c02100602008001004010042008002c0b581605816002c0b02c0b581605816002c0b0200840100401000200802008401004010002008000084000000100020005000a5000a0294a52940739ce739ce739ce739ce000000000001806300c0500000000a028000014030000000060000630000501000200a0200a50100300000000601405280a040100020080280a50140400000000802009481006300c6018c631800318c280000000501805280c0000a00140000000000000012002400000000000048140028090280948140000a0014000000000000501400280a02409481205ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b001000200000000000000000000000028000014000000000000000630000500000000a0000000000280000000501405280a0280000000501c07380e05ad2a5256b5ad494a96b380000000701407380a048120024090000948000300c00180601800000c0380e001c0701806300c0001200240002409481204a54b5a9294a56a52d29300e001c0601c06300e0421084210842108421085292a5254a5292a5254a425094a128425094a1284a1094a1094a1094a1095ad4b5a96b5ad4b5a96b31ce739ce631ce739ce66318a5318c6318a5318c398e739cc7398e739cc75a94b5a94b5a94b5a94b418a6314c8418a6314c8298a6314c5298a6314c552d4b5a96a52d4b5a96a4a52a525294a52a52529320a631506320a631506000c529800000c529800001494a800001494a8005318a5318a5318a5318a314a6314a6314a6314a6000c529800000c5298006298a5314c6298a5314c0012842400001284240052d484296a52d484296a000e949c00000e949c005a9484294b5a9484294b39ca7394e739ca7394e73a0e841d073a0e841d0741ce841ce841ce841ce85a56a52d2b5a56a52d2b39ce631ce739ce631ce749d273a4e949d273a4e94ad6a52d694ad6a52d693a5273a5273a5273a527529294a54a5294a5294a42108421084a5294a5294a50842129421294a5085ad4a5296b5ad6b5ad6b84210842108421084210318e739cc639ce739ce76318c6318c6314a5298c39ce739ce7318e739cc65ad4a5296b5296b5ad4a420a529508318c6318c6294a5294a5318c6318c65294a5294a5ad6b5ad6b4a5294a5294a54a52929739ce739ce739ce739ce318a5294c6420c631908000c631800000a5294000014a52800001294a4005298c6314a6314a5298c318a5294c6294c6318a5000c631800000a5294006318c6318c5294a5294a6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad6b5ad001294a40000108420005294a5294a5ad084216b000e739c00001294a4005ad4a5296b529084214a39ca5294e739ce739ce739ce739ce742108421086b58c631ad6b58c631ad420e739d0839d08420e75ad6b5ad6b4a54a5292939ce739ce739cc6318e74a5294a52939ce739ce74a56b5ad295ad4a5296b5adad6b56b5adad6b56b39d294a4e74a4e739d295294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a5294a39ce739ce739ce739ce739ce739ce739ce739ce7000e739c00000e739c005294a5294a5294a5294a5294a5294a5294a5294a39ce739ce739ce739ce739ce739ce739ce739ce7000e739c00000e739c0040000000080200840100000000000001c07380e03800000007000073800000000000000100420080380000000701c08400e000080010000000000000001000200000000000002000000004000042000000080010000000000000501400280a028000014048120024090000000000001200240002400001204810002009024000012040100020080000840000480000000902409481200010002000020084010040120024080240840120300c0018060240000120300c001806000000000048120024090200840100300e001c0601800000c0480c00180901800000c00000000000000063000000000000000000630000480e001c0901c09480e0000c00180001800000c000000000000000630000380e001c0702409481200000000000000052800028000000050100420080000e001c000000000000200000000401404200a0280a00140501400000a0300c00180601405280a0280c00180501805280c00006000c0001405280a0200000000401004200802006000c0401806300c02806000c0500005280003006000c0601006300800280a50140500000000a0240948120000000000000009480004800000009320084010641800000c801ca7394e0294c5298a552d4a5296a5a96002d4b294a7394a5380c529807318a8414c6414c6318a831806300c6380000000701806300c000000000002a0a841505318c6318c601807380c0300000000601c06300e031800000c60000000000000c0018000000000000001400280042d4a529685296842d4a000063000030000000060000000000000c0018005294a5294a5a16842d0b000c63180000120024002a0a529505318c0018c600005280000008421000318a5294c6414c0018a810c0318062188421084311445288a218c6318c6318c45288632886318c45318c7398c6380e001c0729ca5294e5394e001ca739ce739ce741500020a801cc7398e0318e001cc62a0e739d0539d00020e70280000140501400280a0000000000481200240902400001200012002400320000010641900020c8014a6314a0394e529ca752d4b5a96a5a9400294b29ca6314e5280e529c05320a63150631506320a631c00000e6300c0018060000000000300c001806298a6314c541906320c801800000c0300e001c0601800000c0398c0018c7000063000000000000000000a5000000000000004294b5a9485a9484294b01800000c0000c0018000000630000000000000052d4b5a96a521484290a000c949800000c001800298a6314c5418a0014c80000420000000a421400320a631506314a0014a610c02100621886210c4310c431886228ca31946519443188a3188a31944331cc7398e6300e001c0629ca7394e5394a0014a73a0e841d07394e001ca7018c7398c0398e001cc729ce841ce541ce001ce84a5294a5294a520025294210842108401000200802108421004210002108294a5294a5280a001405294c6318a5294c0018a50000528000000a5294000000528000000a529400014a5294a0294a0014a50000528000000a5294005ad6b5ad6b5ad294a56b5294a5294a42108421084214a52908529084214a39ce739ce7294a5294a539d08420e739cc0018e70000528000000e739c000000528000000e739c00294e739ca539ca5294e70000528000000e739c005ad694ad6b5ad694ad6b521484290a521484290a42948429484294842948394e529ca7394e529ca739d06320e739d00020e70000738000000a7394000000738000000a73940029ce529ce529ce529ce50000738000000a7394004290a52148521484290a4290a52148521484290a29ca7394e5394e529ca729ca7394e5394e529ca70000738000000e529c0031806300c6318c6318c601405280a0294a5294a529405280a5280a52940539c07380e739ce739ce76358d6b1ac6b1ac6358d00c431886018c6318c6339ce739ce739ce001ce718c43188631806318c0339ca7394e7394e739ca718c021006318842108430080210040108421084229ca7394e539ce739ce729406300a5294c6318a552d2b5a56a5a9694ad4b10c021006218c421086300042108000004000800000c631800000c00180031ce739ce639ce631ce7108021004210042108020004210800000400080039ce739ce7398e631cc74a92a52549525494a92a4a92a52549525494a92a000a529400000a00140029ca5294e539ca0014e70000420000000842100039ca5294e7394a0014a710802100421084210842110442088221084210844a8e949d49525263252a21044208842088421044318c6318c6300c63180618c6318c6318c6000c63210842108420c8319064018c6318c0318c6318c63a10a5210741d48428e81908421083210831908431cc7398e6398e631cc74a520025294a5294a529401000200842108421084210002108021084210039ce001ce739ce739ce7300c631806318c6318c65ad6b5ad6b5ac000016b318c6318c6018c6318c039ce631ce731ce739ce639ca0014e7298a5294c5280a001405294a5294a5398e631cc739ce739ce7294c0018a5294c6318a5314a0014a639ca5294e7000a5294000000528000001294a40000009480005256b5ad2a5ad2a5256b294a0014a5014a5294a0000a52940000005280005ad6b5ad6b4a92a5254900108420000000840000398c6318c739c00000e70006000c00000a52940039cc6318e731c00000e618c400086318c6318c6320c831906421084210842108319084190842108339ce739ce7018c6318c0318c6318c631806300c6421084210831cc7398e6300e739c0639cc6318e739908420c7420c73990839cc6318e739ce739ce7294a5294a5318c6318c6318a5294c6294c6318a5420e739d0842108421086b5ad6b5ad6b5ad6b5ad18c842106321084210844a5294a5294a4e001d29210842108418c8421063420e739d0839d08420e729442108a518c6318c63108421084218c6318c6339ce739ce74210842108318c6318c6318e739cc65ad6b5ad6b5ad6b5ad6b18c42108632946318ca50006318c000004210800000e739c00000c63180039d294a4e74a4e739d2918c42108631086318c420006318c0000042108004a5294a52939ce739ce75294a5294a5294a5294a5294a5294a5294a5294a000c631800000a52940039ce739ce7420a0015080006420c00000c631800420e739d0839ca0014e7210421088421084210842108421084294a5294a5529294a54a529294a54a29484210a5210a5294844210842108318e739cc621084210842106318c84318c6318c6210842108431908420c6420e739d084214a529084214a52908210c63188431884210c639ce739ce739ce739ce74a5294a5294a40948129421084210802008401004010842008420084010839ce739ce739c07380e7318c6318c6018c6318c05ad6002d6b5ad6002d6b300c631806318c6318c6398e739cc739cc7398e7394a5294a739805280c7294a5294a501405280a039ce739ce731cc7398e6294c6318a529406300a531ca5294e629c05280e5000a001400000a5294000012002400001294a40052d694ad6a4ad6a52d69280a52940529405280a5000a001400000a5294005a5694ad2b5a96a52d4b0010002000001084200039cc0018e731cc0018e60006528c000000528000398c0018c739cc0018e718c431886318c031806321084210841906420c8320c84210642106420c84380e631c07398e631cc7318c0018c6318c6318c641906320c841d073a0e831ce631ce601ce631ce03a10632107321073a10639cc7398e739cc7398e7298a6314c5298a6314c5314a6314a6314a6314a6420e841d08420e841d086b5ad6b5ad6b5ad6b5ad190842108319084210834a5273a5294a5200252920c842106420c842106441ce841ce841ce841ce828c431886528c431886510c431886210c43188623a0e841d073a0e841d07318c7398c6318c7398c65ad6b5ad6b5ad6b5ad6b19443188a319443188a30006210c000006210c00000e631c00000e631c003a5273a5273a5273a527188431884318843188430006210c000006210c0049d273a4e949d273a4e95294a5294a5294a5294a5294a5294a5294a5294a000c529800000c5298003a0e529d073a0e001d070006630c00000863100041ce529ce841ce001ce82104420884210442088421485290a421485290a4529294a54a529294a54a29085290852908529085419073a0c8419073a0c821083190842108319084310c421886310c421886321073a106321073a1064214a529084214a52908218c4218c4218c4218c439ce739ce739ce739ce74a12842509425094a1284a12842509425094a128314c5298a6298a6314c55a5494a92b4ad2a52569314c5298a6298a6314c5000c529800000a6314006adab5b56d5b56d6adab521073a10a428e841d48521484290a4290a5214841928424c8321094a106521484290a4290a52148394e529ca729ca7394e539ce739ce739ce739ce739ce739ce739ce739ce7210842108421084210844210842108421084210821084210842108421084000842100000084210005294a5294a5294a5294a39cc6318e739cc6318e739ce739ce739ce739ce7294e739ca5294e739ca539ce739ce739ce739ce721084210842108421084
def orientFgTable : Nat := 0x226613a051f25e15d5dc31b49a8591187172d61d57d409369241139145020f80e0cd6cc58b50b18a7890483c73875465062857445c46035c33424c18808408007c0700
def orientStateFgTable : Nat := 0x10308102385e6d750a71544f34b20616179c69755344e30b247185aa99e68194289647564abaa99a27dd6164ac
def orientTopZTable : Nat := 0x1111222044204240300044442440030000307770022257754444202275752233556077775500444422027755232356507777505032236550000466000005606000056556777705500660000556565566aaaa9990880080800880
def orientMaxDRow (ci : Nat) : Nat :=
  match ci with
  | 0 => 0x44435555444311135555555555555555555555555555999988863233767633237766222366666666233344434443677666666666444444442223666644443333222366664444333333330000
  | 1 => 0x22223443222200003443333333333333333322222222666666662222666622226666222266666666000033333333344334433443344334430000333333333333000033333333333300000000
  | 2 => 0x22224343333300003333333322224343333333332222666666660000434322226666000043433333222222223333666643436666434333332222666643433333000033333333000033330000
  | 3 => 0x22213333222100003333332222223333333322222222666666640000434322016644000033333333000022213333344333333333333333330000333333333333000033333321000000000000
  | 4 => 0x3333000000003333000000003333333300000000333333330000333300003333000033333333000000003333333333333333333333330000333333333333000000000000000000000000
  | 5 => 0x22235555333311134555333333335455445533332223666666662223666622236666222366666666222333333333666655556666444434442223666643443333112333333333333333330000
  | 6 => 0x22224433333300003333443333333333222233332222666666662222666600004433000044333333222233332222666666664433443333330000333333330000222266664433333333330000
  | 7 => 0x3333000000003333333333330000000000000000333333330000333300003333000033333333000033330000333333333333333333330000000000000000000033333333333300000000
  | 8 => 0x22235555333311134555554545453333333333332223666666662223666622236666222366666666222333333333666666665555444434441213333333333333222366664434333333330000
  | 9 => 0x22213333222100003333333333333232222222222222666666642021646400004433000033333333000033332221344333333333333333330000333332310000000033333333333300000000
  | 10 => 0x3333333300000000333300003333000033330000333333330000333300003333000033330000000000000000333333333333333300000000333333330000000033333333000033330000
  | 11 => 0x3311000000000000331100000000000000000000333333330000333300003311000033110000000000000000333333333311331100000000000000000000000033333311000000000000
  | 12 => 0x0
  | 13 => 0x11223333333300003333333333333333112233331122333333331122333300003333000033333333112233331122333333333333333333330000333333330000112233333333333333330000
  | 14 => 0x22235555333311133333554533335455333354452223666666662223666622236666211355553333222333333333666666666666444433332223666643443333222366664434333333330000
  | 15 => 0x22235534333311033333553433333333333333332223666666662223666622136644211355443333222333333333666666665544443433331213333333333333222366664434333333330000
  | 16 => 0x21123333211200003333333333333333333321122112333333332112333321123333211233333333000033333333333333333333333333330000333333333333000033333333333300000000
  | 17 => 0x10113333201100003333333333333132112221121011333333331011333300003333000033333333000033331021333333333333333333330000333331310000000033333333333300000000
  | 18 => 0x22213333333300002332333322223333222233332222666666640000434300004433000033333333022122212221466433333333333323310000333333330000000033333333000033330000
  | 19 => 0x1331000000001331000000000000000000000000333333330000333300003333000033333333000000000000133113311331133113310000000000000000000000000000000000000000
  | 20 => 0x22233554333301133554333333333333333333332223666666662223666622236666222366666666122333333333466445544554344434441213333333333333112333333333333333330000
  | 21 => 0x22203332222000002332332222223232222222222222666666630000434300004433000033333333000022202220344333333333333123310000333332310000000033333321000000000000
  | 22 => 0x1110000000000000000000000000000000000000333333310000313100003311000021100000000000000000133111201210111000000000000000000000000000000000000000000000
  | 23 => 0x1113333333300001332333312123333112233330111333333330000333300003333000033333333011102110121333333333333333313310000333333330000000033333333000033330000
  | 24 => 0x22223333333300003333333322223333333333332222666666640000434322126644000033333333122222223333466433334543333333331212333333333333000033333333000033330000
  | 25 => 0x3332000000001332000000003132112200000000333333330000333300003333000033333333000000000020333333323333333113310000333331310000000000000000000000000000
  | 26 => 0x22223333333300003333333333333333222233332222666666642122646400004433000033333333122233332222466444533333333333330000333333330000112233333333333333330000
  | 27 => 0x3332000000001332331212120000000000000000333333330000333300003333000033333333000002000000333333333332333113310000000000000000000033333311000000000000
  | 28 => 0x22223333222200003333333333333333333322222222666666642122646422126644211254433333000033333333344333333333333333330000333333333333000033333333333300000000
  | 29 => 0x22235555333311134555554545455455445554452223666666662223666622236666222366666666222333333333666666666666444434442223666643443333222366664434333333330000
  | 30 => 0x22233333333300033333333333333333333333332223333333332123333322133333211333333333122333333333333333333333333333331213333333333333112333333333333333330000
  | 31 => 0x3332200000000000331200003132000021120000333333330000333300003333000033320000000000000000333333333333333100000000333331310000000033333311000000000000
  | 32 => 0x12123333333300003333333312123333333333331212333333330000333312123333000033333333121212123333333333333333333333331212333333333333000033333333000033330000
  | 33 => 0x3131000000000000000000003131000000000000333333330000313100003333000031310000000000000000333331313333313100000000333331310000000000000000000000000000
  | 34 => 0x11013333210100003333331212123333333321121101333333330000333311013333000033333333000012013333333333333333333333330000333333333333000033333311000000000000
  | 35 => 0x22235354333310133333333333335354333333332223666666662123646422236666211354543333222333333333666654546666434433332223666643443333112333333333333333330000
  | 36 => 0x22233333333300033333333333333333333333332223666666642123646422136644211354433333122333333333466444534543333333331213333333333333112333333333333333330000
  | 37 => 0x3332200000001332331212123132112221120000333333330000333300003333000033333333000002000020333333333333333113310000333331310000000033333311000000000000
  | _ => 0
def orientMaxWRow (ci : Nat) : Nat :=
  match ci with
  | 0 => 0xebae91aa89e7ebae91aa89d1ee89e7aa8ee8ee8ee8abb9e7efb9e7abbeeaefbefbefbefbebaeb0e30e11e30e30e79c11e79c302f0c11c30c30c30c30c77dd1ebae91ebae91c77df1cf3cf3c71c7181b6dae9b6dac4cc51c71c7183a81d492491cf3351cf3cf38e3e9e4d34d1555551000000
  | 1 => 0x2f0c0b49b6d22f0c0b00000049b6d24d34d34d34d34924924924922f0c0b2f0c0bc30c30c30c302f0c0bc30c302f0c0bc30c302f0c0bc30c30c30c300000004d34d349249249b6d249b6d249b6d249b6d249b6d20000004924924924924924920000004d34d34d34d34d34d3000000000000
  | 2 => 0xc4cc4c812812555555000000492492555555c4cc4c812812492492555555c4cc4cc71c71c71c71000000812812c4cc4cc71c71000000812812492492c4cc4cc4cc4c492492c71c71812812c71c71812812492492c4cc4cc71c71812812492492000000555555555555000000555555000000
  | 3 => 0xcb2d83492492432d830000004924925d7da8c8fda8492492492492432daacb2dbbcb2dbbcb2da2000000e12e12cb2003cb28a2000000492492492492000000c8fd834924924b7dd24924924924924924924924920000004924924924924924920000005d7cf35d7d83000000000000000000
  | 4 => 0x492492000000000000492492000000000000492492492492000000000000492492492492000000492492000000492492000000492492492492000000000000492492492492492492492492492492492492000000492492492492492492000000000000000000000000000000000000
  | 5 => 0x2cc351ae99e7555551ae99d16299e74d34d14d34d1ad89e76189e75555512cc351c30c30c30c302f0351c30c302ccc11c30c302f0c11c30c30c30c30c4c3514d34d1492491c71c71ae99e7c71c7181b6da49b6dac4cc51c71c7181281d4924911043514d34d14d34d14d34d1555551000000
  | 6 => 0xcf334d8e34d35555550000004d34d38e34d34d34d3555555cf334d555555cf334dcf3cf3cf3cf3cf334dcf3cf30000008e34d30000008e34d34d34d3cf334d4d34d3cf334dcf3cf3cf3cf38e34d38e34d34d34d3000000555555555555000000cf334dcf3cf38e34d34d34d3555555000000
  | 7 => 0x4d34d30000000000004d34d34d34d34d34d30000000000000000000000004d34d34d34d30000004d34d30000004d34d30000004d34d34d34d30000004d34d30000004d34d34d34d34d34d34d34d34d34d30000000000000000000000000000004d34d34d34d34d34d3000000000000
  | 8 => 0x2cc351b28a68555551b28a51668a68b286686686684924914924915555512cc351c30c30c30c302f0351c30c302ccc11c30c302f0c11c30c30c30c30ccc3514d34d1492491cf3cf3cf3cf3b28a688db6da49b6da08c091492491492491492491cf3351cf3cf38e34de4d34d1555551000000
  | 9 => 0xd36d054d34d3436d050000004d34d34d34d34d34d35b65a7d363a7436d2ad36d3bd36d3bd36d25d00d05d25d25000000e794d30000004d34d34d34d30000004d34d3d363854f7dd34d34d34d34d34d34d34d34d30000005b15b15b65850000000000004d34d34d34d34d34d3000000000000
  | 10 => 0x555555555555000000000000555555000000555555000000555555000000555555555555000000555555000000555555000000555555000000000000000000000000555555555555555555555555000000000000555555555555000000000000555555555555000000555555000000
  | 11 => 0x5d725e0000000000000000005d725e0000000000000000000000000000005d7cf35d7cf30000005d7cf30000005d725e0000005d725e0000000000000000000000005d7cf35d7cf35d725e5d725e0000000000000000000000000000000000005d7cf35d725e000000000000000000
  | 12 => 0x0
  | 13 => 0x10434d4d34d35555550000004d34d34d34d34d34d355555510434d55555510434d4d34d34d34d310434d4d34d30000004d34d30000004d34d34d34d310434d4d34d310434d4d34d34d34d34d34d34d34d34d34d300000055555555555500000010434d4d34d34d34d34d34d3555555000000
  | 14 => 0x2cc351aacaea555551aacad1492491aac72a4d34d1a9caea492491a9c72a2cc351c71c71c71c712f3351cf3cf32ccc51c71c712c1051aacaea492491c4c3514d34d1492491c71c71cf3cf3c71c7182381d492491c4cc51c71c7181281d492491cf3351cf3cf38e34de4d34d1555551000000
  | 15 => 0x2cc351b2c49e555551b2c011492491b2c4de4d34d14924914924915555512cc351cb2cf3cb2cf32f3351cf3cf32cc051cb27de2c1051b2c7de492491ccc3514d34d1492491cf3cf3cf3cf3b2c85e8e349e49249108c091492491492491492491cf3351cf3cf38e34de4d34d1555551000000
  | 16 => 0x2c104b4924922c104b0000004924924d34d34d34d34924924924922c104b2c104b4924924924922c104b4924922c104b4924922c104b4924924924920000004d34d34924924924924924924924924924924924920000004924924924924924920000004d34d34d34d34d34d3000000000000
  | 17 => 0x1401454d34d34001450000004d34d34d34d34d34d35885a71583a741c16a1401454d34d34d34d31401454d34d30000004d34d30000004d34d34d34d30000004d34d31403854d34d34d34d34d34d34d34d34d34d30000005b15b15885850000000000004d34d34d34d34d34d3000000000000
  | 18 => 0xdb5d46554515555555000000d94527555555d8fd68555555db53a7555555db5d7bdb5d7bdb5d66000000e14e15000000e79515000000554515c14530035d46d8fd46db53869b5d66554515554515554515d94506000000555555555555000000000000555555555555000000555555000000
  | 19 => 0x1d451a0000000000001d451a000000000000000000000000000000000000c14530c14530000000c14530000000c14530000000c14530c145300000000000000000001d451a1d451a1d451a1d451a1d451a000000000000000000000000000000000000000000000000000000000000
  | 20 => 0x2cc3514a9a5a555551029a514a9a5a4d34d14d34d14924914924915555512cc351c30c30c30c302f0351c30c302ccc11c30c302f0c11c30c30c30c3008c3514d34d1492491875d5a929a5a869a5a49b6da49b6da08c0914924914924914924911043514d34d14d34d14d34d1555551000000
  | 21 => 0xdb6d80594527436d80000000d945275d7da8d8fda85b65a7db63a7436daadb6dbbdb6dbbdb6db0000000e14e30000000e79530000000594530c14530000000d8fd80db63805b7df159453359453159451ad9451a0000005b15b15b659d0000000000005d7cf35d7d9e000000000000000000
  | 22 => 0x28a280000000000000000000000000000000000000000000000000000000cb2d3bcb2d22000000d0ad25000000cb22a2000000b4a2800000000000000000000000002b5d6628abc02ae28028a280000000000000000000000000000000000000000000000000000000000000000000
  | 23 => 0x61865545155555550000001d452755555564f1a85555556063a7555555006186554515554515000000554515000000554515000000554515c1453000618600f1860063865545155545155545155545151d4506000000555555555555000000000000555555555555000000555555000000
  | 24 => 0xc8cd4c492492555555000000492492555555c8cd4c492492492492555555c8cd4ccb2d7bcb2d62000000e12e12c8c08ccb286200000049249249249208cd4cc8cd4c492492875d6649249286e85249249249249208c08c492492492492492492000000555555555555000000555555000000
  | 25 => 0x5945270000000000001d45270000000000005885a76183a7000000000000594530594530000000594530000000594530000000594530c1453000000000000000038059453159452759453159451a1d451a0000005b15b158859d000000000000000000000000000000000000000000
  | 26 => 0xd3534d4d34d35555550000004d34d34d34d34d34d3555555d3534d555555d3534dd35d3bd35d25d0434dd24d25000000e794d30000004d34d34d34d313534d4d34d3d3534d935d66924bd34d34d34d34d34d34d300000055555555555500000010434d4d34d34d34d34d34d3555555000000
  | 27 => 0x5d45280000000000001d45285d726864f6680000000000000000000000005d45305d45300000005d45300000005d45300000005d4530c1453000000000f0000000005d45335d45335d45285d451a1d451a0000000000000000000000000000005d7cf35d725e000000000000000000
  | 28 => 0x2f2d0b4924922f2d0b0000004924924d34d34d34d34924924924922f2d0b2f2d0bcb2d3bcb2d222c1d0bd1fd252f204bcb27e22c104bb5f7d24924920000004d34d34924924b7dd24924924924924924924924920000004924924924924924920000004d34d34d34d34d34d3000000000000
  | 29 => 0x2cc351aa89e7555551aa89d16289e7aa8668668668a989e76189e7a9c72a2cc351c30c30c30c302f0351c30c302ccc11c30c302f0c11c30c30c30c30c4c3514d34d1492491c71c71cf3cf3c71c7181b6da49b6dac4cc51c71c7181281d492491cf3351cf3cf38e34de4d34d1555551000000
  | 30 => 0x2cc3514924915555510000114924914d34d14d34d14924914924915555512cc3514924914924912c13514924912cc0514924912c105149249149249108c3514d34d149249149249149249149249149249149249108c0914924914924914924911043514d34d14d34d14d34d1555551000000
  | 31 => 0x5975aa4000000000000000005d726a0000005885aa00000041c72a0000005975b15975b10000005975b30000005975b10000005975aa0000000000000000000000005975b15975b35975b159759d0000000000005b15b158859d0000000000005d7cf35d725e000000000000000000
  | 32 => 0x8c08c49249255555500000049249255555508c08c49249249249255555508c08c49249249249200000049249208c08c49249200000049249249249208c08c08c08c49249249249249249249249249249249249208c08c492492492492492492000000555555555555000000555555000000
  | 33 => 0x58859d00000000000000000000000000000058859d0000000000000000005b15b15b15b100000058859d0000005b15b100000058859d0000000000000000000000005b15b158859d5b15b158859d0000000000005b15b158859d000000000000000000000000000000000000000000
  | 34 => 0xc30034924924030030000004924925d72680cf66849249249249240372a0c30034924924924920000004924920c30034924920000004924924924920000000cf0034924924924924924924924924924924924920000004924924924924924920000005d7cf35d7243000000000000000000
  | 35 => 0x2cc351ad2add555551ac0ad14924914d34d14d34d1ad2add4924915555512cc351c71c71c71c712c1351d1fd1d2ccc51c71c712c1051adfadd492491c4c3514d34d1492491c71c71ae4addc71c7181281d492491c4cc51c71c7181281d4924911043514d34d14d34d14d34d1555551000000
  | 36 => 0x2cc3514924915555510000114924914d34d14d34d14924914924915555512cc351cb2d3bcb2d222c1351d1fd252cc051cb27e22c1051b5f7d149249108c3514d34d1492491875d66924bd186e85149249149249108c0914924914924914924911043514d34d14d34d14d34d1555551000000
  | 37 => 0x5945274000000000001d45275d726864f6685885a76183a741c72a000000594530594530000000594530000000594530000000594530c1453000000000f00000038059453159453359453159451a1d451a0000005b15b158859d0000000000005d7cf35d725e000000000000000000
  | _ => 0

def orientCert : PackedCert where
  a := 3
  b := 4
  S := 4
  rel := orientRel
  numStates := orientNumStates
  triIdx := orientTriIdx
  numF := orientNumF
  numG := orientNumG
  numM := orientNumM
  numP := orientNumP
  numFOut := orientNumFOut
  numGOut := orientNumGOut
  numMP := orientNumMP
  numFG := orientNumFG
  stateTable := orientStateTable
  fTable := orientFTable
  gTable := orientGTable
  joinWitTable := orientJoinWitTable
  MTable := orientMTable
  PTable := orientPTable
  MMapTable := orientMMapTable
  PMapTable := orientPMapTable
  FOutTable := orientFOutTable
  GOutTable := orientGOutTable
  cf2Table := orientCf2Table
  pf2Table := orientPf2Table
  maxDRow := orientMaxDRow
  maxWRow := orientMaxWRow
  mpPairTable := orientMpPairTable
  xyMpTable := orientXyMpTable
  topMidTable := orientTopMidTable
  fgTable := orientFgTable
  stateFgTable := orientStateFgTable
  topZTable := orientTopZTable
  jwRowMod := orientJwRowMod
  mMapRowMod := orientMMapRowMod
  pMapRowMod := orientPMapRowMod
  cf2RowMod := orientCf2RowMod
  pf2RowMod := orientPf2RowMod
  xyMpRowMod := orientXyMpRowMod
  tmRowMod := orientTmRowMod

theorem orient_basics_ok : orientCert.checkBasics = true := by decide +kernel
theorem orient_topZ_ok : orientCert.checkTopZ = true := by decide +kernel

private theorem orient_joins_b0 : allRange 0 20 (orientCert.checkJoinsRow) = true := by
  decide +kernel
private theorem orient_joins_b1 : allRange 20 20 (orientCert.checkJoinsRow) = true := by
  decide +kernel
private theorem orient_joins_b2 : allRange 40 20 (orientCert.checkJoinsRow) = true := by
  decide +kernel
theorem orient_joins_ok : ∀ i, i < 60 → (orientCert.checkJoinsRow) i = true := by
  intro i hi
  by_cases h0 : i < 20
  · exact allRange_elim orient_joins_b0 i (by omega) (by omega)
  by_cases h20 : i < 40
  · exact allRange_elim orient_joins_b1 i (by omega) (by omega)
  · exact allRange_elim orient_joins_b2 i (by omega) (by omega)
private theorem orient_M_b0 : allRange 0 18 (orientCert.checkMRow) = true := by
  decide +kernel
private theorem orient_M_b1 : allRange 18 17 (orientCert.checkMRow) = true := by
  decide +kernel
theorem orient_M_ok : ∀ i, i < 35 → (orientCert.checkMRow) i = true := by
  intro i hi
  by_cases h0 : i < 18
  · exact allRange_elim orient_M_b0 i (by omega) (by omega)
  · exact allRange_elim orient_M_b1 i (by omega) (by omega)
private theorem orient_P_b0 : allRange 0 18 (orientCert.checkPRow) = true := by
  decide +kernel
private theorem orient_P_b1 : allRange 18 17 (orientCert.checkPRow) = true := by
  decide +kernel
theorem orient_P_ok : ∀ i, i < 35 → (orientCert.checkPRow) i = true := by
  intro i hi
  by_cases h0 : i < 18
  · exact allRange_elim orient_P_b0 i (by omega) (by omega)
  · exact allRange_elim orient_P_b1 i (by omega) (by omega)
private theorem orient_cf2_b0 : allRange 0 55 (orientCert.checkCF2Row) = true := by
  decide +kernel
private theorem orient_cf2_b1 : allRange 55 55 (orientCert.checkCF2Row) = true := by
  decide +kernel
private theorem orient_cf2_b2 : allRange 110 55 (orientCert.checkCF2Row) = true := by
  decide +kernel
private theorem orient_cf2_b3 : allRange 165 55 (orientCert.checkCF2Row) = true := by
  decide +kernel
private theorem orient_cf2_b4 : allRange 220 55 (orientCert.checkCF2Row) = true := by
  decide +kernel
private theorem orient_cf2_b5 : allRange 275 48 (orientCert.checkCF2Row) = true := by
  decide +kernel
theorem orient_cf2_ok : ∀ i, i < 323 → (orientCert.checkCF2Row) i = true := by
  intro i hi
  by_cases h0 : i < 55
  · exact allRange_elim orient_cf2_b0 i (by omega) (by omega)
  by_cases h55 : i < 110
  · exact allRange_elim orient_cf2_b1 i (by omega) (by omega)
  by_cases h110 : i < 165
  · exact allRange_elim orient_cf2_b2 i (by omega) (by omega)
  by_cases h165 : i < 220
  · exact allRange_elim orient_cf2_b3 i (by omega) (by omega)
  by_cases h220 : i < 275
  · exact allRange_elim orient_cf2_b4 i (by omega) (by omega)
  · exact allRange_elim orient_cf2_b5 i (by omega) (by omega)
private theorem orient_pf2_b0 : allRange 0 55 (orientCert.checkPF2Row) = true := by
  decide +kernel
private theorem orient_pf2_b1 : allRange 55 55 (orientCert.checkPF2Row) = true := by
  decide +kernel
private theorem orient_pf2_b2 : allRange 110 55 (orientCert.checkPF2Row) = true := by
  decide +kernel
private theorem orient_pf2_b3 : allRange 165 55 (orientCert.checkPF2Row) = true := by
  decide +kernel
private theorem orient_pf2_b4 : allRange 220 55 (orientCert.checkPF2Row) = true := by
  decide +kernel
private theorem orient_pf2_b5 : allRange 275 48 (orientCert.checkPF2Row) = true := by
  decide +kernel
theorem orient_pf2_ok : ∀ i, i < 323 → (orientCert.checkPF2Row) i = true := by
  intro i hi
  by_cases h0 : i < 55
  · exact allRange_elim orient_pf2_b0 i (by omega) (by omega)
  by_cases h55 : i < 110
  · exact allRange_elim orient_pf2_b1 i (by omega) (by omega)
  by_cases h110 : i < 165
  · exact allRange_elim orient_pf2_b2 i (by omega) (by omega)
  by_cases h165 : i < 220
  · exact allRange_elim orient_pf2_b3 i (by omega) (by omega)
  by_cases h220 : i < 275
  · exact allRange_elim orient_pf2_b4 i (by omega) (by omega)
  · exact allRange_elim orient_pf2_b5 i (by omega) (by omega)
private theorem orient_maxD_b0 : allRange 0 19 (orientCert.checkMaxDRow) = true := by
  decide +kernel
private theorem orient_maxD_b1 : allRange 19 19 (orientCert.checkMaxDRow) = true := by
  decide +kernel
theorem orient_maxD_ok : ∀ i, i < 38 → (orientCert.checkMaxDRow) i = true := by
  intro i hi
  by_cases h0 : i < 19
  · exact allRange_elim orient_maxD_b0 i (by omega) (by omega)
  · exact allRange_elim orient_maxD_b1 i (by omega) (by omega)
private theorem orient_topMid_b0 : allRange 0 20 (orientCert.checkTopMidRow) = true := by
  decide +kernel
private theorem orient_topMid_b1 : allRange 20 20 (orientCert.checkTopMidRow) = true := by
  decide +kernel
private theorem orient_topMid_b2 : allRange 40 20 (orientCert.checkTopMidRow) = true := by
  decide +kernel
theorem orient_topMid_ok : ∀ i, i < 60 → (orientCert.checkTopMidRow) i = true := by
  intro i hi
  by_cases h0 : i < 20
  · exact allRange_elim orient_topMid_b0 i (by omega) (by omega)
  by_cases h20 : i < 40
  · exact allRange_elim orient_topMid_b1 i (by omega) (by omega)
  · exact allRange_elim orient_topMid_b2 i (by omega) (by omega)
private theorem orient_contract_b0 : allRange 0 100 (orientCert.checkContractRow) = true := by
  decide +kernel
private theorem orient_contract_b1 : allRange 100 100 (orientCert.checkContractRow) = true := by
  decide +kernel
private theorem orient_contract_b2 : allRange 200 100 (orientCert.checkContractRow) = true := by
  decide +kernel
private theorem orient_contract_b3 : allRange 300 100 (orientCert.checkContractRow) = true := by
  decide +kernel
private theorem orient_contract_b4 : allRange 400 100 (orientCert.checkContractRow) = true := by
  decide +kernel
private theorem orient_contract_b5 : allRange 500 100 (orientCert.checkContractRow) = true := by
  decide +kernel
private theorem orient_contract_b6 : allRange 600 100 (orientCert.checkContractRow) = true := by
  decide +kernel
private theorem orient_contract_b7 : allRange 700 57 (orientCert.checkContractRow) = true := by
  decide +kernel
theorem orient_contract_ok : ∀ i, i < 757 → (orientCert.checkContractRow) i = true := by
  intro i hi
  by_cases h0 : i < 100
  · exact allRange_elim orient_contract_b0 i (by omega) (by omega)
  by_cases h100 : i < 200
  · exact allRange_elim orient_contract_b1 i (by omega) (by omega)
  by_cases h200 : i < 300
  · exact allRange_elim orient_contract_b2 i (by omega) (by omega)
  by_cases h300 : i < 400
  · exact allRange_elim orient_contract_b3 i (by omega) (by omega)
  by_cases h400 : i < 500
  · exact allRange_elim orient_contract_b4 i (by omega) (by omega)
  by_cases h500 : i < 600
  · exact allRange_elim orient_contract_b5 i (by omega) (by omega)
  by_cases h600 : i < 700
  · exact allRange_elim orient_contract_b6 i (by omega) (by omega)
  · exact allRange_elim orient_contract_b7 i (by omega) (by omega)

/-! ## Section 5: Packed Data & Pure-Kernel Verification for Link-`C₃`-Free `a = 2` (40 States) -/

def link2NumStates : Nat := 40
def link2TriIdx : Nat := 7
def link2NumF : Nat := 31
def link2NumG : Nat := 28
def link2NumM : Nat := 269
def link2NumP : Nat := 194
def link2NumFOut : Nat := 38
def link2NumGOut : Nat := 36
def link2NumMP : Nat := 493
def link2NumFG : Nat := 37
def link2JwRowMod : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def link2MMapRowMod : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def link2PMapRowMod : Nat := 0x1000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def link2Cf2RowMod : Nat := 0x100000000000000000000000000000000000000000000000000000000000000
def link2Pf2RowMod : Nat := 0x100000000000000000000000000000000000000000000000000000000
def link2XyMpRowMod : Nat := 0x10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def link2TmRowMod : Nat := 0x100000
def link2StateTable : Nat := 0x36c060264050260050254050269640255540261340331040264e40344b4035844015553016133024d13022d030164e30250c30240b3025c93012c73014063031c53024843014833032823033c13022dd20241c20311a20249920321420334f20104820219b1022581023971030921030cd10314a10301e0
def link2FTable : Nat := 0x5000440054005500404050404440944095405050945055509550a55044449444554495449944545494545554a5549954a95494949594a5949994e994
def link2GTable : Nat := 0xe994a9949994a59495949494a9549954a554545499445544944454444444a550555094505450505095405540404055004400500040000000
def link2JoinWitTable : Nat := 0x9e79009009009c09c09c09e79c09e79e70270279009000279009009000270279279000279279279c09c09e79c09e79e70279009009009279279279e79007407407409009009009009009009000000007407400007407407400000007407400007407409009009009009009800007407407407407407409809007407407409009009009009009009000000007407400007407407400000007407400007407409009009009009409000007407407407407407409409007407407409009009009009009009000000007407400007407407400000007807400007407409009009009009009000007807407407807807809009c09009009009c09c09c09c09c09c09c00000009009000009009009000000009009000009009009c09c09c09c09c09c00009009009009009009008c09c09009009009c09c09c09c09c09c09c00000009009000009009009000000009009000009009009c09c08809c09c09c00009009009008808809008809c09009009009c09c09c09c09c09c09c00000009009000009009009000000009009000009409009c09c09c09c08409c00009009409008409408408409e79009009009c09c09c08209c09e79e70270279006400279009009000200276609000276609278009c08209c08209e70206406409006606606608209c09009009009c09c09c09c09c09c09c00000009009000009009009000000009009000009009809c09c09c09c09c07c00009009009809807c07c07c09e79009009009c09c09c09e79c079e9e702702790090002790058090002701e59e90002792759e9c078079e9c09e779e01e58090058059e59e59e79e9e79009009009c09c09c09e79c09e775d02702790090002790090090002702792744001d45d45d9c09c09e774075d75d01d90044044045d45d45d75d02700000000000000000002700002702701d01d00000001d00000000001d01d01e00001d01d01d00000001c00002702701c00000000000b00b01e01c02700000000000000000002700002702701d01d00000001d00000000001d01d01d00001d01d01d00000002700001b02701b00000000000901d00901b90074074074090090090090090090090000000074074000074074074000000078074000074074090090088090084090000078074074024028024068090074074074090090090064090090090000000074024000074074074000000024074000024074064090064090064098000024024074024024024064002700000000000000000002700002702701d01d00000001d00000000001d01d01d00001d01d01d00000002700002701801800000000001d0080080189007407407409009009009009009009000000007407400007407407400000007807400007407409009008809009007c00007807407402802002005c09007407407409009009009009005809000000007407400007402007400000002007400007402009005805809009405800002007402002002002005809007407407409009009009009009009000000007407400007407407400000007407400007407409009009009008407c000074074074024020020054002700000000000000000002000002702701d01d00000001d00000000000901d00900001d00901d00000002000002001801400000000000900700701402700000000000000000002700001e02701d01d00000001d00000000001d00800800001d01d00800000001e00001b01e01300000000000700800701392774074078090090090066090059e92701e01d78024001d7802007400090082c778001e24920864058049290066059e0122c02402002c72c72c749290074074074090090090090090090044000000074074000074074074000000078020000020020090090090044044044000078020020020020020044002700000000000000000002700002701d01d01d00000001d00000000001d01d01e00000800800800000001c00001d01d01000000000000700700801092774074074090090094066090092745d01d01d74024001d74074074000901d2492000082472086409406604403cf45d00f2402402002472472473cf92774074074090090090092798059e45d01d01d74074001d74020074001d00820820000820820798058059e44045d38e00e20020020020720720738e9c09009009009c09c09c08009c09c09c00000009006400009009009000000006409000006409808008c08008c08007c00006406409806406406403409c09009009009c09c09c09c09c07809c00000009009000009005809000000005809000009405808c07807808c08407800005809405805805805803009e79009009009c08809c08209c079e9e701c02788064002788058090002001e49290001c66059e8007802cb88082079e00b4806405802cb2cb4922cb9c09009009009c09c09c09c09c09c07400000009009000009009009000000009004400004404408c08c08807407407400009004404404404404402809e79009409009c09c08408209c09e775d02701b84064002790094084002001b66044001d3cf45d80084082074024975d0096403c04402493cf2492499e79809009009c09c09c09e77c079e75d0270279009800187c05807c001801e59e44001d45d38e7c078079e74075d20800858044038038e20820820802700000000000000000002000001e01d01c01b00000001800000000001401301200001000f00e00000000b0000090080070000000000030020010079007407407809009009006409005809000000007802400007802007400000002c07800002402006405804809006405800002c02402002c02c02c01809007407407409009009406409009004400000007402400007407407400000002402000002402006409406404403c044000024024020024024024014090074074074090090090090098058044000000074074000074020074000000020020000020020098058058044044038000020020020020020020010092774074078090088084066098059e45d00b00924024001d2802002400090072c72000072472076405802cb44024938e0032c02402000000000000c39277407407809008809406607c059e45d00b01d2802400082002002000070082c72000072472076405802cb4403cf2080022c02402000000000000829277407407809009008406607c059e45d01e0092402400082002002000070072c72000082472076405804924402492080012c02402000000000000419e79809409008c08808408207c079e75d01c01b6806400185c05805400140134924400103cf38e3403002cb2802492080071801401000c3082041000
def link2MTable : Nat := 0x4492084492084494484494484892484892484512082492084514512492084922492492084512084492084514514494484922494892484894484492084894484494484894484892484914482492084914512492084924492492086914484492086916914494486d24894892486914484894486916914894486d24894894482482482482484482484482482492402492402492482492484492404492404512484512484514484514482002002002002082002082004912484912484914484914482400002400002480002480002402002402002482082482084482004482004482084482082492002492004492004492004484482482484484484482484892402492404894482492484892404492406914484512486914484514482402402002004482402082006914484912486914484914482402402400004482402480002402402402004484482482084482404482004484484482084892402492004892404492006924514492086926914494486d249148924824924920820845124920820824924924900024924924920845124924900045124945120845145145120820820800000020820820800049224945120849245145120824900000000024900020800024920800000024920820820845120820800045120820820824920824900045120824900044944920820845144920820848924924900048944924920849124924900069144945120869145145120824824800000044824820800069244945120869245145120824924000000044924020800024924800000044944820820845124820800045144820820848924824900049124824900044944924024045144944824048924924024048944924024049124944824069144944824069145144844849149144844869149144844869244948924069245148944849248948924069248948924049249148944869269148944869a49169144869a6916914486d24914894486da49169144824924924824845124944824824924924924024924924924845124944924045124945124845145145144800000000000020800020800020820820020020820820820020820820820849224949124849245149144824900024000024900024800024920824020024920824820845120844820045120844820824900024900024920824920024920824920845120844920045120845120844944944844845144944844848924948924048944948944849124948924069144969144869145169144824824824024044824844824069244969144869245169144824924024024044924044824024924824024044944844844845124844824045144844844848924848924049124848924045145124824845145144824849224924924049245124924849224944924069a45145124869a45145144824924920020045124920820069a45149124869a45149144824924924000045124924800024924924020045145124820845124944820045145144820849224924920049224944920024924924024045124944824045145144844849245148944849224948924069a4516914484894892482486914894482484894892492404894892492486914894492406914894512486916914514482402400000004482402080004484482002004484482082004484482082086d24894912486d26914914484892402400004892402480004894482402004894482482086914484482006914484482084892402490004894482492004894482492086914484492006914484512084894894484486914894484484894894892404894894894486914894892406914896914486916916914482402402402404482404482404484482402404484484482404484484484486d24896914486d269169144848924024024048924044824048944824024048944844844869144844824069144844844848924048924048944848924048944848944869144848924069144869144849149124824869149144824849248924924049249124924869248944924069a49145124869a6914514482492490000004512492080004494492002004514492082004514512082086da4914912486da69149144848924924000049124924800048944924020049145124820869144944820069145144820849224924900049244924920049245124920869244944920069a4514512084894892402406914894482406916914484486d26914894486d24894892408da691691448
def link2PTable : Nat := 0x6da6916914486da4916914486d249148944869a69169144869a4916914486926914894484924894892406924494892404924494892404914914484484914894482406914514484484914514484484892492402404494492402404492492402406da69149144869a4914512486d26916914486914896914486d26914914486d24894912486d248948924869169145144869148945124869169144944848948924924069144844920048944824920048948924824848948924824069144844820848944824820848924024000044844820020044824020000069a45149144869a4514512486924516914486914496914484924514512084512494512086924514492086924494492004924492492006914514482086914494482004914512482084892492400006da4914912486d249148924844944920020044924920000069a69145144869269144944849248924924049149124824849148924824049245144920849224944920049224924920045145144820845124944820045145124820824924924000069a45149124849245148924824924920020024924920000069a4514514484924514494484922492492404514512482484512492482404914484914484512484512486914484894486914484892404894484892406914484484486914484482404894484484484892402402408da6916914486d26914894486d24896914486d24894894486d248948924044844824024044824024024069169169144869169148944848948948924069169144844869148944824048948944844848948944824048948924024049144848944849124848924048924848924045144844844845124844824044944844844824924024024069a45169144849245148944869244969144849244948944849224948924024824824024024824024024069145169144849145148944848924948924045145144844845124944824044944944844844924944824024924924024049144845120845124845120845120824920845120824900024920824900045120820820845120820800024920820820824900000000069a451451208492451249208492249451208492249249208492249249000208208000000208000000000451451451208451451249208249249249000451451208208451249208000249249208208249249208000249249000000449208449208449200449200249200249200448208448208448200448200248208248208240000240000691448691448489448489448491248491248489248489248489240489240200200200200200000200000451448451448449448449448249240249240448448448448448240448240248248248248248240248240240240240240449208249208449200249000249200249000448208208208448200208000248208208208240000000000691448451208489448249208491248451208489248249208489240249000200200000000200000000000451448451208449448249208249240249000448448208208448240208000248248208208248240208000240240000000451208451208249208249208249000249000208208208208208000208000000000000000
def link2MMapTable : Nat := 0x11c11c11a11a11411c11c11a11a11411c11a1141141141021020fe0fe0fa1021020fe0fe0fa0fa1020fe0fe0fa0fa11c1e011a1de1141d81d41d61d01ce06005e1ee1ec0581021ca0fe2180fa1ea1e61e82161e41e20462140421dc03e11c18e11a18c11418618218417e17c02e02c19c19a0261021780fe2120fa19819419621019219001420e01018a00c11c11811a11611410e10a10c1061040ac0aa12a1280a81020fc0fe20c0fa12612212420a12011e0a42080a61120a211c11411a1141141020fe1020fa0fa11d11b11d11b1151020fa0fe0fa0fa11d11b11d11511b1151031030ff1030fb09209209009008a09209209009008a09209008a08a08a0780780740740700780780740740700700780740740700700921ba0901b808a1b21ae1b01aa1a806005e1c81c60580781a40742060701c41c01c22041be1bc0462020421b603e09216809016608a16015c15e15815602e02c17617402607815207420007017216e1701fe16c16a0141fc01016400c09208e09008c08a08408008207c07a00a0080a009e0060780720741fa07009c09809a1f80960940021f600408800009208a09008a08a07807407807007009309109309108b07807007407007009309109308b09108b07907907507907106006005e05e05806006005e05e05806005e05805805804604604204203e04604604204203e03e04604204203e03e06005c05e05a05805204e05004a04800a00806e06c0060460400421f403e06a0660681f20640620021f00040560000601ee05e1ec0581ea1e81e61e41e211d11b1e11df1150461dc0421da03e1d91d71d51d31d11cf1031cd0ff1cb0fb0601c805e1c60581c41c21c01be1bc0930911bb1b908b0461b60421b403e1b31b11af1ad1ab1a90791a70751a507106005805e05805804604204603e03e06105f06105f05904603e04203e03e06105f06105905f05904704704304703f02e02e02c02c02602e02e02c02c02602e02c02602602601401401001000c01401401001000c00c01401001000c00c02e02a02c02802602001c01e01801600a00803c03a00601400e0101a200c0380340361a003203000219e00402400002e19c02c19a02619819619419219011d11b18f18d11501418a01018800c18718518318117f17d10317b0ff1790fb02e17602c17402617217016e16c16a09309116916708b01416401016200c16115f15d15b15915707915507515307102e02602c02602601401001400c00c02f02d02f02d02701400c01000c00c02f02d02f02702d02701501501101500d0ac0ac0aa0aa0a80ac0ac0aa0aa0a80ac0aa0a80a80a80a40a40a60a60a20a40a40a60a60a20a20a40a60a60a20a20ac1500aa14e0a814c14a14814614400a0081421400060a413e0a613c0a213a13813613413213000212e00412c0000ac12a0aa1280a812612412212011e11d11b1191171150a41120a61100a210f10d10b1091071051031010ff0fd0fb0ac0f80aa0f60a80f40f20f00ee0ec06105f0eb0e90590a40e60a60e40a20e30e10df0dd0db0d90470d70430d503f0ac0d20aa0d00a80ce0cc0ca0c80c602f02d0c50c30270a40c00a60be0a20bd0bb0b90b70b50b30150b10110af00d0ac0a80aa0a80a80a40a60a40a20a20ad0ab0ad0ab0a90a40a20a60a20a20ad0ab0ad0a90ab0a90a50a50a70a50a300a00a00800800600a00a00800800600a00800600600600200200400400000200200400400000000200400400000000a0a000809e00609c09a09809609409309108f08d08b00208800408600008508308107f07d07b07907707507307100a06e00806c00606a06806606406206105f05d05b05900205600405400005305104f04d04b04904704504304103f00a03c00803a00603803603403203002f02d02b02902700202400402200002101f01d01b01901701501301100f00d00a00600800600600200400200000000b00900b00900700200000400000000b00900b007009007003003005003001
def link2PMapTable : Nat := 0xdd0dd0dd0db0db0d50dd0dd0db0d50dd0db0d50d50d50c90c90c70c70c10c90c90c10c90c70c10c10c10dd1831810db17f0d517d17b1791770b10af1751730a90c91710c716f0c116d16b16909d09b1671650950dd1631210db11f0d511916111711508107f12d12b0790c91130c71110c112912512306d06b11d11b0650dd15f0d90db0d70d50cf15d0cd0cb0550530e90e704d0c90c50c70c30c10e50e10df04103f0d30d10390dd15b1590db1570d515515315114f02902714d14b0210c91490c71470c114514314101501313f13d00d0dd0db0d50db0d50d50c90c70c90c10dc0da0dc0da0d40c90c10c70c10c10dc0da0d40c80c60c80c60c00b10b10b10af0af0a90b10b10af0a90b10af0a90a90a909d09d09b09b09509d09d09509d09b0950950950b113b1010af0ff0a90f91390f70f508107f10d10b07909d0f309b0f109510910510306d06b0fd0fb0650b11370ad0af0ab0a90a31350a109f0550530bd0bb04d09d09909b0970950b90b50b304103f0a70a50390b10af0a90af0a90a909d09b09d0950b00ae0b00ae0a809d09509b0950950b00ae0a809c09a09c09a09408108108107f07f07908108107f07908107f07907907906d06d06b06b06506d06d06506d06b06506506508113307d07f07b07907313107106f00b00908d08b00706d06906b06706508908508300500307707500108112f12d07f12b0791291271251230dc0da12011e0d406d11d06b11b0651181161140c80c61121100c008110f10d07f10b0791091071051030b00ae1000fe0a806d0fd06b0fb0650f80f60f409c09a0f20f009408107f07907f07907906d06b06d06508007e08007e07806d06506b06506508007e07806c06a06c06a06405505505505305304d05505505304d05505304d04d04d04104103f03f03904104103904103f0390390390550ef05105304f04d0470ed04504300b00906105f00704103d03f03b03905d05905700500304b0490010550eb0e90530e704d0e50e30e10df0dc0da0d80d60d40410d303f0d10390ce0cc0ca0c80c60c40c20c00550bf0bd0530bb04d0b90b70b50b30b00ae0ac0aa0a80410a703f0a50390a20a009e09c09a09809609405505304d05304d04d04103f04103905405205405204c04103903f03903905405204c04003e04003e03802902902902702702102902902702102902702102102101501501301300d01501500d01501300d00d00d02909302502702302101b09101901700b00903503300701501101300f00d03102d02b00500301f01d00102902702102702102101501301500d02802602802602001500d01300d00d02802602001401201401200c00b00b00b00900900700b00b00900700b00900700700700500500300300100500500100500300100100100b08f08d00908b00708908708508308007e07c07a07800507700307500107207006e06c06a06806606400b06306100905f00705d05b05905705405205004e04c00504b00304900104604404204003e03c03a03800b03703500903300703102f02d02b02802602402202000501f00301d00101a01801601401201000e00c00b00900700900700700500300500100a00800a00800600500100300100100a008006004002004002000
def link2FOutTable : Nat := 0x54409554995454444400554454005554a9949454504095504440954455404000944095944040954054505454a554a95455500000500055009450a5945050a55099944444944499449494e994
def link2GOutTable : Nat := 0x44409544a994945495505040554040009450944495409440e994a59499944040959494945400a95454505444a55499545554545444009944554444445000a5505550505055000000
def link2Cf2Table : Nat := 0x1c1c3434311c1c34182d1c18312d1d18182d2d2918182d1d2935182d1d29191c313431313431342929312931293218292d29292d292d322932292932292a1c1c343431181818182d1d1d1d1d1d18182d2d291d1d1d1d353519191919191c1c68684d1c1c68684d1c684d4d4d18186d6d4918186d6d4949186d6d494940408c8c1140408c8c11408c11111138388989093838898909093889890909040450504d040450504d04504d4d4d000055554900005555494900555549491c1c68684d1c1c68186d1c184d6d1d18186d6d4918186d1d4969186d1d491940318c851178318c2981312911813238298981097d2989320986298132092a040450504d202020206d1d1d1d1d1d000055554925252525696919191919191c40347831247068387d04744d954118382d7d2920746d415d7900557149391c3134313168596829294d5d4d5d3218292d29296d5d6d325d3249495a492a1c40347831183c18387d1d451d454118382d7d291d451d41357919193d19391c4068904d2470688c6504144d651118386d954920746d89496100550d490940408c8c1170708c8c1104141111113838898909747489890909000d0d0909040450504d040450146504144d651100005555490000550d496100550d49091c0468504d240468005504004d550518006d554920006d054951005505490140118c11118c118c090911091109123809890909890989120912090912090a040450504d00000000550505050505000055554905050505515101010101011c4d684d4d186d1849491d691d694e18496d49491d691d4e694e19196e194a40118c11113889380909418d418d123809890909418d41128d1239398a390a044d504d4d0055004949055105514e00495549490551054e514e010156014a30302828312828282831313131313128283131293131313129292929292929301c283431283428182d312d312d1d2818312d29312d311d293529293529191c1c1c1c1c3434343434313131313118181818182d2d2d2d2d2d29292929291c1c3434313434343431313131313118182d2d292d2d2d2d292929292929291c1c1c1c1c3434341818312d312d1d18181818182d2d2d1d2d1d29293529191c1c18181d343418181d312d1d1d1d18181d1d192d2d1d1d191929353519191c31182d1d343118293531291d353218291d35192d291d32192e293532192a3030303030303030282830283028312828282828282828312831282831282930302c2c1c30302c283430281c3431282834341828283431182d28343118291c1c18181d181818181d1d1d1d1d1d18181d1d191d1d1d1d191919191919191c31182d1d182d1829351d351d353218291d35191d351d32192e19192e192a30303030302c2c2c2c2c1c1c1c1c1c2828282828343434343434181818181830302c2c1c2c2c2c2c1c1c1c1c1c1c2828343418343434341818181818181830303030302c2c2c28281c341c3431282828282834343431343118182d182930302828312c2c2828311c343131312828313129343431312929182d2d2929301c2c1c1c2c1c2c18181c181c181d28183418183418341d181d18181d1819301c2834312c1c28182d1c18312d1d2818312d293418311d2935182d1d29191c1c1c1c1c1c1c1c34341c341c343118181818181818182d182d18182d18291c1c1c1c1c1c1c1c18181c181c181d18181818181818181d181d18181d1819301028803128802808853185318511280831852931853111298129298129093040287831287828387d317d317d412838317d29317d3141297929297929391c1c1c1c1c68686868684d4d4d4d4d18181818186d6d6d6d6d6d49494949491c403478316890688c854d654d651118382d7d296d956d895d8149496149091c1c1c1c1c68686818184d6d4d6d1d18181818186d6d6d1d6d1d49496949191c0418201d68501800254d551d250518001d25196d551d05192149695119011c4d186d1d684d1849694d491d694e18491d69196d491d4e196e49694e194a30303030308484842828108010803128282828288080803180310808850829304c2c6c1c84647c4868106040904d28483468188060784d3c6d088c6538491c0418201d18201800251d251d250518001d25191d251d05192119192119011c4d186d1d186d1849691d691d694e18491d69191d691d4e196e19196e194a30303030307c7c7c7c7c404040404028282828287878787878783838383838304c2c6c1c7c947c542440704070042848346818789078503c20383874380030303030307c7c7c28284078407831282828282878787831783138387d382930102880317c88280885408c3185112808318529788c31112981387d892909301c2c1c1c7c447c1818403c403c1d2818341818783c781d3c1d383845381930402878317c4028387d4038317d412838317d29783831412979387d4129391c1c1c1c1c2424246868045004504d18181818182020206d206d00005500491c1c1c1c1c2424241818042004201d18181818182020201d201d00002500190404141411040414000d0400110d0500000d0d0900000d050915000d05090104111411111411140909110911091200090d09090d090d120912090912090a0404141411000000000d050505050500000d0d09050505051515010101010110108080311010808031108031313108088585290808858529290885852929101060604d101060604d10604d4d4d080865654908086565494908656549494040404040404040404040404040403838383838383838383838383838383840407878314040787831407831313138387d7d2938387d7d2929387d7d29294040707004404070700440700404043838747400383874740000387474000040403c3c1d40403c3c1d403c1d1d1d38384545193838454519193845451919404038384140403838414038414141383841413938384141393938414139393030848410303084841030841010102828808008282880800808288080080830307c7c4030307c7c40307c40404028287878382828787838382878783838040420201d040420201d04201d1d1d00002525190000252519190025251919040474744104047474410474414141000071713900007171393900717139394c4c4c4c4c4c4c4c4c4c4c4c4c4c4c484848484848484848484848484848484c4c6c6c1c4c4c6c6c1c4c6c1c1c1c484868681848486868181848686818184c4c6464104c4c6464104c64101010484860600848486060080848606008084c4c5c5c314c4c5c5c314c5c313131484859592948485959292948595929294c4c5454044c4c5454044c54040404484850500048485050000048505000004c4c48484d4c4c48484d4c484d4d4d48484d4d4948484d4d4949484d4d49491c1c4444401c1c4444401c4440404018183c3c3818183c3c3838183c3c38381c1c2424041c1c2424041c240404041818202000181820200000182020000010108080311010800885100831851108088585290808851129810885112909101060604d101060086510084d6511080865654908086511496108651149094040404040707070707004040404043838383838747474747474000000000040407878317070908c8504144d651138387d7d29747495895d8100550d49094040707004707070700404040404043838747400747474740000000000000040043c201d70043c002504001d2505380045251974004505192100250519014004387441700438007104004171053800417139740041053975007105390130308484108484848410101010101028288080088080808008080808080808304c7c944084647c5470100c4070042848789038806078503874088c143800040420201d040420002504001d250500002525190000250519210025051901040474744104047400710400417105000071713900007105397500710539014c4c4c4c4c64646464641010101010484848484860606060606008080808084c4c6c6c1c6464945424100c4070044848686818606090503c20088c1438004c4c64641064646464101010101010484860600860606060080808080808084c105c803164105c08851008318511480859852960085911298108851129094c4c5454046464545404100c040404484850500060605050000008141400004c1048604d641048086510084d651148084d654960084d11496108651149091c1c4444402424242470040404040418183c3c3820202020747400000000001c1c24240424242424040404040404181820200020202020000000000000001010101010808080080831853185110808080808858585118511292981290910400c70048078603874317d4d95410838147400857d65415571295d794939101010101060606060604d4d4d4d4d08080808086565656565654949494949101010101060606008084d654d65110808080808656565116511494961490910400c70046090603c204d6d4d6d1d0838147400659565455525494969491910040c040460506000004d554d550508001400006555650555054949514901104d086511604d0849614d4911614e08491161096549114e096649614e094a1031088511088508298111811181320829118109118111320986090986092a104d0865110865084961116111614e08491161091161114e0966090966094a040404040420202000001d251d250500000000002525250525051919211901044d146511206d7449611d6941914e00490d61092569714e8d66193d6e394a0404040404747474747441414141410000000000717171717171393939393904040404047474740000417141710500000000007171710571053939753901044d1465117495745d81417941793200490d61097191715a8d8639397e392a04111411117489740909418d418d1200090d0909718d71128d1239398a390a041d0025057445001921413d05211e0019052101713d051e0126397546011a0441007105744100397541390575420039057501713905420172397542013a044d1465110055004961055105514e00490d61090551054e1566010156014a041d0025050025001921052105211e00190521010521051e0126010126011a10108080318080808031313131313108088585298585858529292929292929104060904d8078603c6d312d4d6d1d0838659549857d65454969295d35491940404040407878787878313131313138383838387d7d7d7d7d7d292929292940407878317878787831313131313138387d7d297d7d7d7d2929292929292940407070047878903c20312d4d6d1d38387474007d7d95455525295d35491940403c3c1d78783c3c1d312d1d1d1d38384545197d7d4545191929353519194031387d417831382979312941793238294179397d294132397e297932392a3030303030303030303030303030302828282828282828282828282828282830302c2c1c30302c2c1c302c1c1c1c282834341828283434181828343418183030848410303084288030281080312828808008282880310885288031082930307c7c4030307c28783028407831282878783828287831387d287831382930302828313030282831302831313128283131292828313129292831312929040420201d202020201d1d1d1d1d1d00002525192525252519191919191919044d749541206d745d791d3541793200497191392569715a397e193d2e392a4c4c4c4c4c6c6c6c6c6c1c1c1c1c1c484848484868686868686818181818184c4c6c6c1c6c6c6c6c1c1c1c1c1c1c484868681868686868181818181818184c4c6464106c6c945c801c344078314848606008686890598c85183c2d38294c4c5c5c316c6c5c5c311c343131314848595929686859592929182d2d29294c1c5424046c1c5418201c1804201d48185020006818501d002518201d00194c1c48684d6c1c48186d1c184d6d1d48184d6d4968184d1d4969186d1d49191c1c1c1c1c1c1c1c1c1c1c1c1c1c1c181818181818181818181818181818181c1c4444401c1c4434781c3440783118183c3c3818183c2d387d183c2d38291c1c3434311c1c3434311c3431313118182d2d2918182d2d2929182d2d29291c1c2424041c1c2418201c1804201d18182020001818201d002518201d00191c1c18181d1c1c18181d1c181d1d1d18181d1d1918181d1d1919181d1d19191031803131803180292931293129320829852929852985322932292932292a103160594d803160295d31294d5d320829655d4985296532495a295d32492a40404040403c3c3c3c3c1d1d1d1d1d3838383838454545454545191919191940317831313c2d3c29291d351d353238297d292945354532353219192e192a40407070043c3c3c3c201d1d1d1d1d38387474004545454525251919191919401d3c1d1d3c1d3c19191d191d191e38194519194519451e191e19191e191a401d3845413c1d38193d1d19413d1e3819413d394519411e3946193d1e391a30308484102828282880313131313128288080083131313185852929292929301c7c4440283428183c312d312d1d2818783c38312d311d7d452929352919041d201d1d201d2019191d191d191e00192519192519251e191e19191e191a041d744541201d74193d1d19413d1e0019713d392519711e3946193d1e391a4c4c4c4c4c5c5c5c5c5c3131313131484848484859595959595929292929294c1c6c1c1c5c345c1818312d312d1d4818681818592d591d2d1d29293529194c4c6464105c5c5c5c803131313131484860600859595959858529292929294c315c31315c315c292931293129324829592929592959322932292932292a4c1c5424045c34481820312d4d6d1d4818502000592d4d1d5525295d3549194c3148594d5c3148295d31294d5d3248294d5d4959294d32495a295d32492a1c1c444440181818183c1d1d1d1d1d18183c3c381d1d1d1d454519191919191c1c24240418181818201d1d1d1d1d18182020001d1d1d1d25251919191919101008081180800808113185111111080811110985851111090929818109091040088c118078083889317d1189410838118909857d1141098d2981790939040404040450505050504d4d4d4d4d00000000005555555555554949494949040414141150501414114d6511111100000d0d0955550d0d09094961610909040404040450505020204d6d4d6d1d00000000005555552555254949694919040400000550500000054d5505050500000505015555050501014951510101044d005505504d0049514d4905514e00490551015549054e015649514e014a1010101010101010808010801080310808080808080808850885080885082910100c0c0410100c6050106004504d08081414000808146500550814650049040400000520200000051d2505050500000505012525050501011921210101044d005505206d0049511d6905514e00490551012569054e015619216e014a10101010108888888888404040404008080808088c8c8c8c8c8c383838383810100c0c0488880c0c04407004040408081414008c8c14140000387474000010101010108888888080407840783108080808088c8c8c858c8538387d382910100808118888080811408c11111108081111098c8c11110909388989090910400c700488400c3c20403c04201d08381474008c381445002538744500191040088c118840083889403811894108381189098c381141098d388941093904040404040404045050045004504d0000000000000000550055000055004904040404040404042020042004201d000000000000000025002500002500191010101010808080808031313131310808080808858585858585292929292910400c70048078603c20312d4d6d1d0838147400857d65455525295d3549191031088511803108298131291181320829118109852911320986298132092a044d146511206d745d811d3541793200490d61092569715a8d86193d2e392a040404040420202020201d1d1d1d1d00000000002525252525251919191919041d002505201d0019211d1905211e00190521012519051e012619211e011a10108080310808080885111111111108088585291111111181810909090909100460504d0814080055110d110d050800655549110d11056151090915090140404040408c8c8c8c8c11111111113838383838898989898989090909090940407878318c8c8c8c85111111111138387d7d29898989898181090909090940047004048c148c0000110d110d053800740000890d89050d05090915090140043c201d8c14380025110d4171053800452519890d41053d21098d15390140113889418c1138098d1109418d123809418d3989094112398a098d12390a30303030308484848484101010101028282828288080808080800808080808304c2c6c1c84647c5424100c4070042848346818806078503c20088c1438003010841010841084080810081008112808800808800880110811080811080930107c884084107c088c1008408c112808788c38800878113889088c11380930102880318410280885100831851128083185298008311129810885112909040420201d00000000250505050505000025251905050505212101010101010411748941000d00098d05150515120009718d3905150512758a01010e010a4c4c4c4c4c54545454540404040404484848484850505050505000000000004c4c6c6c1c54545454240404040404484868681850505050202000000000004c10641010540c5408080414041411480860080850145011141100000d00094c105c8031540c48088504144d6511480859852950144d115d8100550d49094c0454040454045400000400040005480050000050005005000500000500014c0448504d540448005504004d550548004d554950004d05495100550549011c1c1c1c1c24242424240404040404181818181820202020202000000000001c404440402470248c8c041404141118383c383820742089748900000d00091c403478312470688c8504144d651118382d7d2920746d895d8100550d49091c0424040424042400000400040005180020000020002005000500000500011c0418201d240418002504001d250518001d251920001d05192100250519011031803131088508292911811181320829852929118111328132090986092a104d604d4d0865084949116111614e08496549491161114e614e090966094a404040404038383838384141414141383838383841414141414139393939394031783131387d382929417941793238297d292941794132793239397e392a40047004043874380000417141710538007400004171410571053939753901401d3c1d1d3845381919413d413d1e3819451919413d411e3d1e393946391a4041384141384138393941394139423839413939413941423942393942393a30303030302828282828313131313128282828283131313131312929292929301c2c1c1c2834281818312d312d1d2818341818312d311d2d1d29293529193010841010288028080831853185112808800808318531118511292981290930407c40402878283838317d317d412838783838317d31417d4129297929393031283131283128292931293129322829312929312931322932292932292a041d201d1d0025001919052105211e00192519190521051e211e010126011a0441744141007100393905750575420039713939057505427542010172013a4c4c4c4c4c48484848484d4d4d4d4d48484848484d4d4d4d4d4d49494949494c1c6c1c1c48684818184d6d4d6d1d48186818184d6d4d1d6d1d49496949194c1064101048604808084d654d651148086008084d654d11651149496149094c315c313148594829294d5d4d5d3248295929294d5d4d325d3249495a492a4c0454040448504800004d554d550548005000004d554d05550549495149014c4d484d4d484d4849494d494d494e48494d49494d494d4e494e49494e494a1c1c1c1c1c18181818181d1d1d1d1d18181818181d1d1d1d1d1d19191919191c40444040183c1838381d451d454118383c38381d451d41454119193d19391c31343131182d1829291d351d353218292d29291d351d32353219192e192a1c0424040418201800001d251d250518002000001d251d05250519192119011c1d181d1d181d1819191d191d191e18191d19191d191d1e191e19191e191a101008081108080808111111111111080811110911111111090909090909091004081411081408000d110d110d050800110d09110d11050915090915090104040404041414141414111111111100000000000d0d0d0d0d0d090909090904041414111414141411111111111100000d0d090d0d0d0d0909090909090904040404041414140000110d110d0500000000000d0d0d050d05090915090104040000051414000005110d05050500000505010d0d0505010109151501010411000d051411000915110905151200090515010d090512010e091512010a1010101010101010101010101010100808080808080808080808080808080810100c0c0410100c0c04100c040404080814140008081414000008141400001010101010101010080810081008110808080808080808110811080811080910100c0c0410100c08141008041411080814140008081411000d081411000910100808111010080811100811111108081111090808111109090811110909040400000500000000050505050505000005050105050505010101010101010411000d05000d0009150515051512000905150105150512010e01010e010a10101010100c0c0c0c0c04040404040808080808141414141414000000000010100c0c040c0c0c0c0404040404040808141400141414140000000000000010101010100c0c0c08080414041411080808080814141411141100000d000910100808110c0c08081104141111110808111109141411110909000d0d090910040c04040c040c000004000400050800140000140014050005000005000110040814110c0408000d0400110d050800110d09140011050915000d0509010404040404040404040404040404040000000000000000000000000000000004040404040404041414041404141100000000000000000d000d00000d000904041414110404141411041411111100000d0d0900000d0d0909000d0d090904040404040404040000040004000500000000000000000500050000050001040400000504040000050400050505000005050100000505010100050501011010101010080808080811111111110808080808111111111111090909090910040c04040814080000110d110d050800140000110d11050d0509091509011011081111081108090911091109120809110909110911120912090912090a0411141111000d000909051505151200090d090905150512151201010e010a0404040404000000000005050505050000000000050505050505010101010104050005050005000101050105010600010501010501050601060101060102
def link2Pf2Table : Nat := 0x5e5e5e5e5e5e5e5e86865e864242424a4a4a4a4a4a4a824a822a2a2a5e5e5e5e5e5e5e5e5a5a5e5a1212124a4a4a4a4a4a4a6e4a6e0a0a0a5e5e5e5656225e5e4e8a5e4e6666664a4a6a6a1a4a4a8e4a625252525e5e5e5e5e5e8686868642424242424a4a4a4a4a8282822a2a2a2a2a5e5e5e5e5e5e86865a5a42361212124a4a4a4a4a82826e2a3e0a0a0a5e86425632228642562242322222224a2a6a3a1a822a1a2a3a1a1a1a5e86424a825d86424a85422a5d85414a2a5d8549822a812a414981295e5a124a6e5d5a124a5d126e5d5d5d4a0a5d59496e0a490a594949495e5a124a6e5d5a124a85123e5d85414a0a5d59496e0a810a3549812922222222222222221e1e221e0606061a1a1a1a1a1a1a261a260202022222226a6a5d22223a85223a4141411a1a5555491a1a811a312929292222222222228a8a8a8a66666666661a1a1a1a1a8e8e8e52525252522222222222228a8a1e1e66760606061a1a1a1a1a8e8e265272020202228a661a8e218a661a8966522189651a522189198e528d5265198d51221e061a26211e061a2106262121211a02211d19260219021d191919221e061a26211e061a8906722189651a02211d1926028d0275198d515e5e5e5e5e5e5e5e56565e562222224a4a4a4a4a4a4a6a4a6a1a1a1a5e5e5e5e5e5e56564a4a226a5d5d5d4a4a4a4a4a6a6a5d1a554949495e5e5e8686425e5e86425e864242424a4a82822a4a4a2a4a822a2a2a4242423636124242361242361212122a2a3e3e0a2a2a0a2a3e0a0a0a5e5e5e8686425e5e56325e562222224a4a82822a4a4a3a4a6a1a1a1a5e5e5e5a5a125e5e4a6e5e4a5d5d5d4a4a6e6e0a4a4a594a5d4949495e5e5e4e4e665e5e4a625e4a5d5d5d4a4a6262524a4a4d4a5d4949494242424242423232323222222222222a2a2a2a2a3a3a3a1a1a1a1a1a4242423636123232826e226a5d5d5d2a2a3e3e0a3a3a591a554949494232223222223222322222222222222a1a3a1a1a3a1a1a1a1a1a1a1a4232222a3a4132222a31221a4131212a1a4131293a1a391a21293919126e5d6e5d5d6e5d6e5d5d5d5d5d5d0a495949495949494949494949126e5d3e85416e5d3e315d554131210a4935812959493949692939192222221e1e0622221a26221a2121211a1a2626021a1a1d1a211919192222223a3a4122221a31221a2121211a1a3131291a1a391a21191919666666666666626262625d5d5d5d5d52525252524d4d4d494949494966666676760662628e265d5521212152527272024d4d1d496919191966625d524d65625d52615d4965615c52496561514d494c495c514c4806262126212126212621212121212102191d19191d1919191919191906262172896526217261216965615c0219758d511d194c1954514c485e5e5e5e5e5e5a5a4e4e127e6666664a4a4a4a4a6e6e620a7a5252525e5e5e5e5e5e4e4e4a4a66625d5d5d4a4a4a4a4a62625d524d4949495e86428642425a365a3612121212124a2a822a2a6e3e3e0a0a0a0a0a4236123612123612361212121212122a0a3e0a0a3e0a0a0a0a0a0a0a5e86428642424a824a2a5d855d85414a2a822a2a5d854149814981294236123612122a3e2a0a41354135112a0a3e0a0a413511293d293d095e56225622224a6a4a6a5d5d5d5d5d4a1a6a1a1a5d555549494949495e4a5d4a5d5d4a5d4a5d5d5d5d5d5d4a495d49495d494949494949495e4a5d4a5d5d4a5d4a555d555d55214a495d49495d496949694969192222222222226a6a6a6a5d5d5d5d5d1a1a1a1a1a5555554949494949226a5d6a5d5d6a5d6a5d5d5d5d5d5d1a4955494955494949494949492222222222226a6a1a1a5d552121211a1a1a1a1a5555214969191919226a5d1a55216a5d1a695d4921695c1a49216919554954495c1954485e5e5e5e5e5e5e5e4a4a5e4a5d5d5d4a4a4a4a4a4a4a5d4a5d4949495e5e5e5656225e5e4a6a5e4a5d5d5d4a4a6a6a1a4a4a554a5d494949221a211a21211a211a2121212121211a192119192119191919191919221a211a21211a211a69216921695c1a1921191921195419541954485e5e5e5e5e5e5656565622222222224a4a4a4a4a6a6a6a1a1a1a1a1a5e56225622225622562222222222224a1a6a1a1a6a1a1a1a1a1a1a1a5e56224a6a5d56224a55221a5d55214a1a5d55496a1a691a2149691922222222222222221a1a221a2121211a1a1a1a1a1a1a211a211919192222226a6a5d22221a55221a2121211a1a5555491a1a691a211919195e56225622224a6a4a3a5d855d85414a1a6a1a1a5d553149814981295e4a5d4a5d5d4a5d4a595d595d59114a495d49495d496d496d496d095e4a5d4a5d5d4a5d4a4d5d4d5d4d654a495d49495d496149614961512222222222223a3a3a3a41414141411a1a1a1a1a3131312929292929226a5d6a5d5d3a853a5941354135111a4955494931816d293d293d092222222222223a3a1a1a41312121211a1a1a1a1a3131212939191919223a411a31213a411a3941292139401a2921391931293029401930285e5e5e5e5e5e5a5a4a4a126e5d5d5d4a4a4a4a4a6e6e5d0a594949495e86425632225a364a3a123e5d85414a2a6a3a1a6e3e310a35498129221a211a21211a211a1d211d211d051a192119192119251925192501221a211a21211a211a3921392139401a1921191921193019301930285e5e5e5e5e5e4e4e4e4e66666666664a4a4a4a4a62626252525252525e56225622224e8a4e1e66766676064a1a6a1a1a628e2652725272025e4e664a625d4e664a4d66525d4d654a525d4d4962526152654961512222222222221e1e1a1a06262121211a1a1a1a1a262621021d191919228a666a625d1e761a4d06722189651a52554d492672610275198d5112121212121212120e0e120e0606060a0a0a0a0a0a0a160a160202021212121212120e0e0a0a06161111110a0a0a0a0a161611020d0909091212127e7e6612127e66127e6666660a0a7a7a520a0a520a7a5252521212126e6e5d12126e5d126e5d5d5d0a0a5959490a0a490a594949491212123e3e4112123e41123e4141410a0a3535290a0a290a352929296666666666666666666666666666665252525252525252525252525266666662625d6666625d66625d5d5d52524d4d49525249524d49494966666676760666667606667606060652527272025252025272020202666666525265666652656652656565525265655152525152655151515e5e5e5e5e5e5e5e5e5e5e5e5e5e5e4a4a4a4a4a4a4a4a4a4a4a4a4a5e5e5e5656225e5e56225e562222224a4a6a6a1a4a4a1a4a6a1a1a1a5e5e5e5a5a125e5e5a125e5a1212124a4a6e6e0a4a4a0a4a6e0a0a0a5e5e5e4e4e665e5e4e665e4e6666664a4a6262524a4a524a625252525e5e5e4a4a5d5e5e4a5d5e4a5d5d5d4a4a5d5d494a4a494a5d49494906060626262106062621062621212102021d1d19020219021d191919060606727265060672650672656565020275755102025102755151514242424242424242424242424242422a2a2a2a2a2a2a2a2a2a2a2a2a4242423232224242322242322222222a2a3a3a1a2a2a1a2a3a1a1a1a4242422a2a4142422a41422a4141412a2a4141292a2a292a412929292222222222222222222222222222221a1a1a1a1a1a1a1a1a1a1a1a1a2222226a6a5d22226a5d226a5d5d5d1a1a5555491a1a491a554949492222221e1e0622221e06221e0606061a1a2626021a1a021a260202022222223a3a4122223a41223a4141411a1a3131291a1a291a312929292222221a1a2122221a21221a2121211a1a2121191a1a191a211919191212127e7e6612120e76120e0606060a0a7a7a520a0a720a160202021212126e6e5d12120a59120a1111110a0a5959490a0a6d0a110909091212123e3e4112120a35120a1111110a0a3535290a0a3d0a110909096666666666667676767606060606065252525252727272020202020266666662625d76767a59061611111152524d4d4972726d020d09090966760676060676067606060606060652027202027202020202020202667606527265760652750602657505520265755172027102055171015e5e5e5e5e5e5a5a5a5a12121212124a4a4a4a4a6e6e6e0a0a0a0a0a5e86425632225a364e1e120e6676064a2a6a3a1a6e3e260a165272025e5a125a12125a125a1212121212124a0a6e0a0a6e0a0a0a0a0a0a0a5e5a124e7e665a124e76120e6676064a0a627a526e0a720a165272025e5a124a6e5d5a124a59120a5d59114a0a5d59496e0a6d0a11496d090606062626210606021d060205050502021d1d190202250205010101060606727265060602750602050505020275755102027102050101014242424242423636363612121212122a2a2a2a2a3e3e3e0a0a0a0a0a42424232322236362e1e120e0606062a2a3a3a1a3e3e260a160202024236122a3e4136122a35120a4135112a0a4135293e0a3d0a11293d092222222222221e1e1e1e06060606061a1a1a1a1a2626260202020202228a666a625d1e763a5906164135111a52554d4926726d020d293d09221e061e06061e061e0606060606061a022602022602020202020202221e063a46411e063a3506164135111a02312d2926023d020d293d09221e061a26211e061a1d0602211d051a02211d1926022502051925011212121212126e6e3e3e5d854141410a0a0a0a0a59593549812929291212121212123e3e0a0a41351111110a0a0a0a0a353511293d090909127e667e66660a7a0a52117d117d650a527a5252117d650979097951126e5d6e5d5d0a590a49116d116d5c0a49594949116d5c0958095848123e413e41410a350a29113d113d400a29352929113d4009340934286666666666665252525265656565655252525252656565515151515166625d625d5d524d5249656165615c52494d494965615c514c514c4866760676060652725202657565750552027202026575055171517101665265526565526552516551655164525165515165516451645164505e5e5e5e5e5e4a4a4a4a5d5d5d5d5d4a4a4a4a4a5d5d5d49494949495e56225622224a6a4a1a5d555d55214a1a6a1a1a5d552149694969195e5a125a12124a6e4a0a5d595d59114a0a6e0a0a5d5911496d496d095e4e664e66664a624a525d4d5d4d654a526252525d4d6549614961515e4a5d4a5d5d4a5d4a495d495d495c4a495d49495d495c495c495c48062621262121021d0219052505252002191d1919052520011c011c18067265726565027502510571057164025175515105716401740174504242424242422a2a2a2a41414141412a2a2a2a2a41414129292929294232223222222a3a2a1a41314131212a1a3a1a1a4131212939293919422a412a41412a412a2941294129402a2941292941294029402940282222222222221a1a1a1a21212121211a1a1a1a1a2121211919191919226a5d6a5d5d1a551a49216921695c1a4955494921695c1954195448221e061e06061a261a02211d211d051a02260202211d051925192501223a413a41411a311a2921392139401a293129292139401930193028221a211a21211a211a1921192119201a192119192119201920192018120e060e06060a160a1611111111110a02160202110d0d0909090909120a110a11110a110a1111111111110a091109091109090909090909120a110a11110a110a0d110d110d050a09110909110915091509150106060606060616161616111111111102020202020d0d0d090909090906161116111116111611111111111102090d09090d0909090909090906060606060616160202110d05050502020202020d0d050915010101061611020d0516110215110905151002090515010d090c0910010c081212121212121212121212121212120a0a0a0a0a0a0a0a0a0a0a0a0a1212120e0e0612120e06120e0606060a0a1616020a0a020a1602020212121212121212120a0a120a1111110a0a0a0a0a0a0a110a110909091212120e0e0612120a16120a1111110a0a1616020a0a0d0a110909091212120a0a1112120a11120a1111110a0a1111090a0a090a1109090906020502050502050205050505050502010501010501010101010101060205020505020502150515051510020105010105010c010c010c081212121212120e0e0e0e06060606060a0a0a0a0a1616160202020202120e060e06060e060e0606060606060a021602021602020202020202120e060a16110e060a0d0602110d050a02110d0916021502050915010606060606060606060606060606060202020202020202020202020206060616161106061611061611111102020d0d09020209020d090909060606060606060602020602050505020202020202020502050101010606061616110606020d060205050502020d0d09020215020501010106060602020506060205060205050502020505010202010205010101120e060e06060a160a72117d117d650a02160202110d750979097951120a110a11110a110a6d116d116d5c0a091109091109580958095848120a110a11110a110a3d113d113d400a09110909110934093409342806060606060672727272656565656502020202027575755151515151061611161111727d726d656165615c02090d0909757958514c514c4806060606060672720202657505050502020202027575055171010101067265027505726502716551057164025105710175517451640174501212121212126e6e6e6e5d5d5d5d5d0a0a0a0a0a5959594949494949127e660e76066e623e265d554131210a52167202594d1d49692939191212121212126e6e0a0a5d591111110a0a0a0a0a595911496d090909127e660e76066e620a725d4d117d650a52167202594d754961097951126e5d0a59116e5d0a6d5d49116d5c0a49116d09594958495c095848060205020505020502250525052520020105010105011c011c011c18060205020505020502710571057164020105010105017401740174501212121212123e3e3e3e41414141410a0a0a0a0a3535352929292929120e060e06063e463e2641314131210a02160202352d1d2939293919123e410a35113e410a3d4129113d400a29113d09352934294009342806060606060626262626212121212102020202021d1d1d19191919190646411635112631726d216965615c02290d3d091d39581954514c4806060606060626260202211d05050502020202021d1d0519250101010646411635112631023d213905454002290d3d091d39341930012c28062621021d0526210225211905252002190525011d191c1920011c181212121212120a0a0a0a11111111110a0a0a0a0a1111110909090909120e060e06060a160a02110d110d050a02160202110d050915091501120a110a11110a110a0911091109100a09110909110910091009100806060606060602020202050505050502020202020505050101010101061611161111020d0209051505151002090d0909051510010c010c0806020502050502050201050105010402010501010501040104010400
def link2MpPairTable : Nat := 0x2c4001000022c042c0000fc0023c0425003258010fc040d8030f00123405248032200225401238050d402244050c8052bc000a800198042b8000a4001ac041c8031d0010a40408003098011a0051c003184021cc011a40507c021bc0507005300002f8003043e2f83d2f04f2e003300392f4fd2fc4c2e0fc2d84a2ec012ecfb2e8442e0472ec422c84d2d4462dc402e4412cc502d04e1a800190001800318001180021b00019c002bc25188032b8fa188f90a43219401194f8158381443826cdf13045268da130d60a4d513c3c13cd31dc1f0141f0882f1d81f0101f09c2f0b82c0c0230102f0082c00c23090300b02c074210bc2309430004210ac300003024000230002c40c224032c0d1224d00fc1922801228cf200381f038274b61e445270b11e4ad0fcac1e83c1e8aa26406014060e01626006010060f416110131180a010160081300c0a0e817108130cc081140a0ec170040810417000172b0002a8002b4a32a8a22a0a0290032b09f2a49e2ac9c2909a04c992889829c0129c9729896290a829ca62789b284a728ca5294a427ca12809d1dc7708c76088740a0731d87209c700786e0106d0b86c0846b0c06a0787c0847a0906f0b07b074790bc78094750ac7126464014510e4630e0610f8602605f010510f45d0d05b0105a110590dc58118570d06901055008540dc6700c520e85c108680cc66114650ec62004531045e00056150001380012803128011280215c4b160001384a13846150441344315c00150411283f15c3e1603d1283b160391285015c04138031284e150011344015c4f1284d15c4c138471340215042128051d01f1c81f1d4321c8311c02d1a42c1d02b1c42a1cc281a4261b42519c241bc231bc221b0201a4371bc3518427198361a0341ac331882e19429258062500625c191b8002501824814238132581224c111b4002540f2380d1b40c2300b2440a24409240072381e1b404190032441c1a8012200e22c1d2341b23c1a2241518c0222810180050a01f08c1f1dce80782c1d90c0790b010f2084230850a0f8060e406264bf0d013261090d108010c90dc0a0dd071503813838128451283c1283a0981f0801f0702c07023070210f0060d8060c8130c80a0c8080687d0607d06c9003c8a05c8803c8404c8305481054800485103451124830348203094020540487e121060449102105010900608f02c5202d04068890208c02c87038920588b01c850648603c95054931781f1701f17cd5170d4168e314c2c178d216d03174e014d0215cdf144de1642316501158db14cdd164d912ce1140dc148d7154d8130e413ce2218062100621cac16038210ab208ba1f813218a920d0015c38214b71f8ff15cb61f0b52040a204fe200b21f8b415c4813845204b01503c1e0b81ecb31f4ae1fcaf1e4bb1343a1e8b9128490c07d0b87d0c4f20a81f0b8f10b0ef0948a0c0ee0b4ed0a41f0bceb094e90a4e808ce70ac810ace60a0e5094f70a42f0802c0acf509823074ea088f6090f409cf3078f007c21084ec070301187d1107d11cc910006110c8108c60ec8a118c510cc40fc06114c20ecc00fcbf0e4be10481104bd0f8bc0ecce0fc160d813104cc0f00a0ccc10e0cd0e8cb0f4ca0d0c70d4080dcc30c81704051028510185404c5101852018530505104c550285402453040520185600c7d0087d0008a0107d000810007f0147d0108d0088a0047f00c810008e
def link2XyMpTable : Nat := 0x390e4378e4390e4354d4390e4348e4354d5350e4390de354d4354d4348d2330d2350d5350d2328d2328d4330d2328cc328ca39186379857b185354d4619eb34985355ea60d867a5e879d83791e65fd7f331e560de478d7f329e2785e077dde775dc76dda391ab379aa765aa354d46add8349aa355d76a1ab759d5751a8745d3691a4331d26a1d1741a4329cf739cd731cb729c9721c745d174491745d174290945d1741d174290a4251745d12429094290941d07405074250a425073fd073fd09405073fd013fcff391c6379c5711c3354d47006e349c3355c2705c06fc686f9bd461bc6edba331b96e05f179b73285c6d9b56d1b36c8566c4541b86e1a06e1b86e17c5e1b86e1706e17c5f1786e1b86817c5e17c5e1705c1585c1785f1785c1505c1505e1585c1505615054391ab379aa6a4f3354d43c050348f3354ec6a0f069c4a3a9a6694fb691a3330f83a441100e83283e3acfa3b4f63bc383b83614050128501405010440140500f85010441100501404a10440104400f83e0e03e100411003e0d83e0d8400e03e0d8380d8363918637985610da354d435c32348da354d060cd76082c33981600e35fd7e330e033423088cb3282033ce2344dd3581a34c180c8320b0320c83208c220c8320803208c23088320c82c08c2208c22080200682008823088200602006022068200601a06018391b0379af354d4354d4348e4348d4354d46b8d2330de349ac378e46b5ac330e4328d5350ca328d2330d5328d5350cc348ca1b86e1a06e1b86e17c5e1b86e1706e17c5f1786e1b86817c5e17c5e1705c1585c1785f1785c1505c1505e1585c1505615054391ab379aa6a4f3354d43c050348f3354ec6a0f069c4a3a9a6694fb691a3330f83a441100e83283e3acfa3b4f63bc383b8361b9a21a1a16807d17c5e1e8501707d17c7667c7a6784a1d19d6708566d9a158821cc41100721503e1d4841dc801e4381e036140c9128c8664c810440325980f8c810597318c965995650c664593308c20e19231991640c20d98f6398d6318b62989621873918637985610da354d435c32348da354d060cd76082c33981600e35fd7e330e033423088cb3282033ce2344dd3581a34c181b97d1a17c5ec6417c5e184321706417c5a5e8615e42c161785dc6d5d9751586a15c2308855150201646c16c671801a174180c8c00b0bf5d0bf08c2230173080bf08d722f4c05c5705bcbd5b16e2e4b90696d2f56c5acb90616a5a56859d665956458d62391613796057d5e354d456c113495e3555d5715b568145655855d5655554331535481003d513280d5414f5394d5300e52c0c140c9128c8529491044051d360f9491054831947519315154450d42309410e1404fd294a13e0d9264f53c4ed3a4e5204e11e0c8c00b0bf4dd3508c224cd360813508d342f5334c9314c12f4b92d2e52c0692b4a9294a127061264952448d224852047d1e0441105011044110400f04411034110401003c11044140400f0400f0340d0380d03c1003c0d0300d0300f0380d0300e0300c45d1d4491c429094290941d1741d094290946d074051241d194491746919405173fd0a424ff3fd074050a3fd0a4250141cff1b8b71a0b64611617c5e451171711617d152d51444d124451043d0e2d10d1590c42d0a4250815107419054110340901400ff140fe128fd3f0fb104403e0e40f8fb104fa3e4f83dcde3d8f53d0f33c8f10e0f03bcd5350ee0d8d23b4ec3acea3a4cc3a0ca0c8e70b0e6394e308c22380e4080e308ce2384e037cde374dc36cda364d8068d7358d5350d3060d2344d033cce334cc32cca140c9128c831c461044010c050f8461043c31843314080e8c430c4f308c10e04c0e40400c370d8010ec4e0f449108020fc000c8c00b0bf2f82808c22094050802808c1e2f4252f008070bb2e8312e4b80682e06c0400c19060010743007c2b09002084000140502005014050100301405004050100400c05014080100301003004010080100c0400c0100001000030080100002000001b8b71a0b617c5e17c5e1706e1705e17c5e2d45c15868170b31a06e2d0b31586e1505f178541505c1585f1505f1785617054140b2128b110440104400f8500f840104402c03e0e04a0f8ae128502bcae0e0500d841100360d83e0e0410d841100380f8360c8ad0b0ac08c2208c22080320802208c222ac200682c080a90b0322a8a90683206023088180602006823060230881a08018014a8020a7298940100324411004940108d294912901422ca32889c284a0008992281003c890000d2309b238972400e23c0c0449f0509e2749c0400f264050349c0409b268992600825c962549424c92038912400400c8f030012388d2308b2280222400140881288721885104402086e0f8851048420c82204682007f1f87d1f07b0e07a1e45f178780d85c1dc761d4741cc561c8540c8710b0701bc6d08c221a86e0806d08c6c1ac6a1a46819c661946418c62068611805f1785d0605c16c5a1645815c561545401453020521444f01003130500044f0104e1344c12c4a1244811c461144400843108411003f0003e0f43c0ec3a0e4380dc3601435020340cc31010030b83200431010300bc2e0b42c0ac2a0a42809c260082509023088210002007c1e0741c06c1a0641804417050160400f0400f034110340f0400f0540d03814034120501104c12038110301003c0c0300d038100301003c0e0340c0140b0200a01003010030040500403010030240100808004060200501c06008050000400c0000001008040000400c0200400
def link2TopMidTable : Nat := 0x5294a5294a39ce74a5294a52939ce739ce739ce7421084210842108318c039ce739ce739ce7294a539ce7294a5318c65294a5294a39ce74a5294a52939ce739ce739ce7421084210842108318c039ce739ce739ce7294a539ce7294a5318c65294a5294a4a5294a52942108421084a5294210842108421004210842108421004210839ce739ce739ce0318c6318c6318c6318c6318c65294a5294a4210842108421005294a5294a4a52942108421084210042100421084210039ce739ce742108294a539ce7294a0294a0294a5294a04210842108294a539ce739ce7294a5294a5294a5318c6318c6318c621080294a5294a5294a518c63294a518c63210845294a5294a4a52942108421084210042100421084210039ce739ce742108294a539ce7294a0294a0294a5294a04210842108294a539ce739ce7294a5294a5294a5318c6318c6318c621080294a5294a5294a518c63294a518c63210844a5294a529421084210839ce739ce74210839ce739ce739ce039ce039ce739ce739ce039ce7318c6318c6318c0294a5294a5294a5294a5294a54210042100294a04210039ce0294a02800028000294a028000294a0318c0318c020000294a0294a0294a018c6018c60421004210042100294a04210039ce039ce0294a02800028000294a028000294a0318c0318c0318c0318c0318c020000294a0294a0294a018c60294a018c60210804a5294a52939ce739ce739ce0421005ad6b42100294a04210039ce05294a294a02800040000421002800042100318c04a5294a529318c04a5293800042100294a042100318c04a528318c039ce739ce739ce74210842108318c6294a54210839ce7318c6294a0421004a529294a5294a04a529318c6318c639ce64210839ce54210839ce739ce739ce739ce7421086318c42108318c6294a54210839ce75ad6b318c6294a0421004a529294a5294a04a529318c65294a5294a318c65294a39ce64210839ce54210839ce75294939ce742108421084210839ce7318c6318c6318c0318c0318c6318c0421084210839ce7318c6318c6318c0318c0318c6318c04210842108318c6318c6318c04210842108318c6318c6318c04210842108318c6318c6318c0318c0318c039ce021080318c02000038000210802000039ce739ce7318c639ce639ce5294a539ce6294a539ce5294a0294a039ce5294a5294a039ce5294a4294a4210802108330c6321083294a3294a339ce739ce7318c6318c6294a5294a5318c6294a5294a5294a04210042108294a5294a042108210842108439ce5318c621083318c6318c6318c639ce739ce7318c65294a318c6294a5294a5318c6294a54a529294a5294a04210042108294a5294a042108210844210842108210844210839ce5318c621083318c6318c642107318c6318c6294a5294a5318c65294a318c62108418c63318c6294a54a5292108418c60318c039ce718c6318c6039ce72108442108421082108442108294a4318c6294a3318c6294a542107294a5318c6294a5294a5318c65294a318c62108418c63318c6294a54a5292108418c60318c039ce718c6318c6039ce72108442108421082108442108294a4318c6294a3318c6294a542107294a5318c639ce739ce7294a54a528294a5294a052949421074210739ce642107318c5318c6318c62108439ce7210842108042108318c6318c6318c5318c621084
def link2FgTable : Nat := 0x1e2dd41c19b11a4992583976965552146130924d13102d034f64e0cd50c44b40b14a5c90482c74061c55844844832823c16c0640600540
def link2StateFgTable : Nat := 0xc204071b6564d021b65755344f34b2891c61448e281f69432179d6123a4
def link2TopZTable : Nat := 0x11303020333020205054335422405540335422405540224003040444554004444477606060
def link2MaxDRow (ci : Nat) : Nat :=
  match ci with
  | 0 => 0x223354333322220233333333665454124444225422224444333312443322124433222200
  | 1 => 0x112244322211110022221111444444114444003222223232323200222222002222220000
  | 2 => 0x113244222200220011222211443244003222114411223244322211443222002222002200
  | 3 => 0x102243222100100011221111443243002222003210222222222200222222002221000000
  | 4 => 0x2222220000000000220000222222002222002200222222222200222222000000000000
  | 5 => 0x123344332212220222332212444444124444124422223344333312443322122222222200
  | 6 => 0x2244223211220022112211444432003222114422114432322200222200114432222200
  | 7 => 0x22222200000022000000222222002222002222002222222200000000002222220000
  | 8 => 0x122244333312220233222212444444124444124422224433333312222222124433222200
  | 9 => 0x2143222210100022111111444332002222003222102222222200222100002222220000
  | 10 => 0x2222002200220000002200222222002200002200002222220000222200002222002200
  | 11 => 0x22002100000000000000222221002100002200002221210000000000002221000000
  | 12 => 0x0
  | 13 => 0x2222222211220022112211222222002222112222112222222200222200112222222200
  | 14 => 0x123344223312220222223312444444123322124422224444332212443322124433222200
  | 15 => 0x122244223312220222222212444443123322124422224433332212222222124433222200
  | 16 => 0x112222222211110022221111222222112222002222222222222200222222002222220000
  | 17 => 0x2122222200100022111100222222002222002222102222222200222100002222220000
  | 18 => 0x2243212200220011112211443232002222104310102222222100222200002222002200
  | 19 => 0x22210000000000000000222222002222002100002121212100000000000000000000
  | 20 => 0x122244332212220222222212444444124444124322223333333312222222122222222200
  | 21 => 0x2142212100100011111111443232002222003210102222212100222100002221000000
  | 22 => 0x21000000000000000000222121001000002100001010000000000000000000000000
  | 23 => 0x2222212200220011112200222222002222002210102222222100222200002222002200
  | 24 => 0x112243222200220011222211443243002222114311222232222211222222002222002200
  | 25 => 0x2122210000000000110000222222002222002200102122212100222100000000000000
  | 26 => 0x2243222211220022112211444332002222114322113222222200222200112222222200
  | 27 => 0x22212100000011000000222222002222002210002221212100000000002221000000
  | 28 => 0x112243222211110022221111444343113222003222222222222200222222002222220000
  | 29 => 0x123344333312220233333312444444124444124422224444333312443322124433222200
  | 30 => 0x122222222212220222222212222222122222122222222222222212222222122222222200
  | 31 => 0x2122002100100000001100222222002100002200002222210000222100002221000000
  | 32 => 0x112222222200220011222211222222002222112211222222222211222222002222002200
  | 33 => 0x2122000000000000000000222122002100002200002122210000222100000000000000
  | 34 => 0x2222222100100011221100222222002222002210222222222200222222002221000000
  | 35 => 0x123344222212220222222212444344123322124422223344332212443322122222222200
  | 36 => 0x122243222212220222222212444343123222124322223232222212222222122222222200
  | 37 => 0x2122212100100011111100222222002222002210102222212100222100002221000000
  | _ => 0
def link2MaxWRow (ci : Nat) : Nat :=
  match ci with
  | 0 => 0x98738e91d38e3cf9472c70073cf38e4929e79e795d99d04775d75d90791e24720782079e45045008779e5932070c78206542472c7000
  | 1 => 0x4120875d44824904104100024920804104175d75d75d04175d75d000448249208448448448448000208208208000249249249000000
  | 2 => 0x8258879e2082cb0002cb0000822082cb08279e58879e00058820808279e08220858879e58820808279e5882080002cb2cb0002cb000
  | 3 => 0x7c02087d820834f00018000014f2081927e77e79487d8000208208000908140208208208208208000208208208000360354000000000
  | 4 => 0x208208208000000000000000208000000208208208000208208000208000208208208208208000208208208000000000000000000
  | 5 => 0x4738e75d38e2470472c700724738e2c704775d75d75d04775d75d08779e24720738e79e45045008779e5932070c72472472472c7000
  | 6 => 0x2cb8202496490c32cb0002490c32cb0c38208206490006492490c38202490c38206496492490002cb2cb0000c38206492492cb000
  | 7 => 0x249249249000000000249000000000249249249000249249000249249000249249249249000000000000000249249249000000
  | 8 => 0x4720775d3cf3cf0472c70073cf2072c704775d75d75d04775d75d0878202472078203cf4504500872072072070c78206542472c7000
  | 9 => 0x30e85b24924984018000024910e19286786785b98900024924900090924910024924924924900031e313000000249249249000000
  | 10 => 0x2cb2cb0002cb0002cb0000000002cb0002cb2cb2cb0002cb0000002cb0000002cb2cb2cb0000002cb2cb0000002cb2cb0002cb000
  | 11 => 0x360000354000000000000000000000360360354000354000000360000000360354354000000000000000000360354000000000
  | 12 => 0x0
  | 13 => 0x2cb2492492490c32cb0002490c32cb0c32492492490002492490c32492490c32492492492490002cb2cb0000c32492492492cb000
  | 14 => 0x4749279e2074920472c700724720749204779e82079e04749220708779e24720782079e59320708779e5932070c78206542472c7000
  | 15 => 0x472077e02076540472c70072472072c70477e08207d40475542070878202472078205d46542070872072072070c78206542472c7000
  | 16 => 0x41208208208249041041000249208041041208208208041208208000208249208208208208208000208208208000249249249000000
  | 17 => 0x30e24924924900018000024910e19200024924924900024924900024924910024924924924900031e313000000249249249000000
  | 18 => 0x2cb89c28e2cb0002cb00014f10e2cb8a78a794b98b00028b29d88089c14010028b28b28b2900002cb2cb0000002cb2cb0002cb000
  | 19 => 0x29d29000000000000000000000000029d29d29d00029d29d000290000000290290290290000000000000000000000000000000
  | 20 => 0x4720775d4502470472c70072472072c704775d75d75d04775d75d0878902472074504504504500872072072070c72472472472c7000
  | 21 => 0x30e8dd28e34f00018000014f10e1928e78e795d99d00029d29d00091e1401002a029e29029000031e313000000360354000000000
  | 22 => 0x7d80000000000000000000000000007e785b7d800054000000089c0000006805c0000000000000000000000000000000000000
  | 23 => 0x2cb28b28e2cb0002cb00014f10e2cb00028b28b28b00028b29d00028b14010028b28b28b2900002cb2cb0000002cb2cb0002cb000
  | 24 => 0x822087d82082cb0002cb0000822082cb0827e79487d800020820808289c0822082085c82082080822082082080002cb2cb0002cb000
  | 25 => 0x30e29d28e00000000000000010e00000029d29d29d00029d29d00029e00010028e29e29029000031e313000000000000000000000
  | 26 => 0x2cb85b2492490c32cb0002490c32cb0c386785b9890002492490c389c2490c36892492492490002cb2cb0000c32492492492cb000
  | 27 => 0x29d28f34f00000000014f00000000029d29d29d00029d29d0002a01400002a028f290290000000000000000360354000000000
  | 28 => 0x412087d82082490410410002492080410417e785b7d8041548208000908249208208208208208000208208208000249249249000000
  | 29 => 0x4738e75d38e3cf0472c70073cf38e49204775d75d75d04775d75d08779e24720782079e45045008779e5932070c78206542472c7000
  | 30 => 0x472072072072470472c70072472072c70472072072070472072070872072472072072072072070872072072070c72472472472c7000
  | 31 => 0x31231e00035200018000000000019200031e32031e00031200000031e00000032031e31300000031e313000000360354000000000
  | 32 => 0x822082082082cb0002cb0000822082cb0822082082080002082080822080822082082082082080822082082080002cb2cb0002cb000
  | 33 => 0x31331e00000000000000000000000000031e31331e00031300000031e00000031331e31300000031e313000000000000000000000
  | 34 => 0x20820820834f00018000014f208192000208208208000208208000208140208208208208208000208208208000360354000000000
  | 35 => 0x4759379e2072470472c70072472072c704779e85379e04755320708779e24720759379e59320708779e5932070c72472472472c7000
  | 36 => 0x472077d82072470472c70072472072c70477e785b7d804754720708789c2472076875c72072070872072072070c72472472472c7000
  | 37 => 0x30e29d28e34f00018000014f10e19200029d29d29d00029d29d00029e1401002a029e29029000031e313000000360354000000000
  | _ => 0

def link2Cert : PackedCert where
  a := 2
  b := 3
  S := 2
  rel := link2Rel
  numStates := link2NumStates
  triIdx := link2TriIdx
  numF := link2NumF
  numG := link2NumG
  numM := link2NumM
  numP := link2NumP
  numFOut := link2NumFOut
  numGOut := link2NumGOut
  numMP := link2NumMP
  numFG := link2NumFG
  stateTable := link2StateTable
  fTable := link2FTable
  gTable := link2GTable
  joinWitTable := link2JoinWitTable
  MTable := link2MTable
  PTable := link2PTable
  MMapTable := link2MMapTable
  PMapTable := link2PMapTable
  FOutTable := link2FOutTable
  GOutTable := link2GOutTable
  cf2Table := link2Cf2Table
  pf2Table := link2Pf2Table
  maxDRow := link2MaxDRow
  maxWRow := link2MaxWRow
  mpPairTable := link2MpPairTable
  xyMpTable := link2XyMpTable
  topMidTable := link2TopMidTable
  fgTable := link2FgTable
  stateFgTable := link2StateFgTable
  topZTable := link2TopZTable
  jwRowMod := link2JwRowMod
  mMapRowMod := link2MMapRowMod
  pMapRowMod := link2PMapRowMod
  cf2RowMod := link2Cf2RowMod
  pf2RowMod := link2Pf2RowMod
  xyMpRowMod := link2XyMpRowMod
  tmRowMod := link2TmRowMod

theorem link2_basics_ok : link2Cert.checkBasics = true := by decide +kernel
theorem link2_topZ_ok : link2Cert.checkTopZ = true := by decide +kernel

private theorem link2_joins_b0 : allRange 0 20 (link2Cert.checkJoinsRow) = true := by
  decide +kernel
private theorem link2_joins_b1 : allRange 20 20 (link2Cert.checkJoinsRow) = true := by
  decide +kernel
theorem link2_joins_ok : ∀ i, i < 40 → (link2Cert.checkJoinsRow) i = true := by
  intro i hi
  by_cases h0 : i < 20
  · exact allRange_elim link2_joins_b0 i (by omega) (by omega)
  · exact allRange_elim link2_joins_b1 i (by omega) (by omega)
private theorem link2_M_b0 : allRange 0 16 (link2Cert.checkMRow) = true := by
  decide +kernel
private theorem link2_M_b1 : allRange 16 15 (link2Cert.checkMRow) = true := by
  decide +kernel
theorem link2_M_ok : ∀ i, i < 31 → (link2Cert.checkMRow) i = true := by
  intro i hi
  by_cases h0 : i < 16
  · exact allRange_elim link2_M_b0 i (by omega) (by omega)
  · exact allRange_elim link2_M_b1 i (by omega) (by omega)
private theorem link2_P_b0 : allRange 0 14 (link2Cert.checkPRow) = true := by
  decide +kernel
private theorem link2_P_b1 : allRange 14 14 (link2Cert.checkPRow) = true := by
  decide +kernel
theorem link2_P_ok : ∀ i, i < 28 → (link2Cert.checkPRow) i = true := by
  intro i hi
  by_cases h0 : i < 14
  · exact allRange_elim link2_P_b0 i (by omega) (by omega)
  · exact allRange_elim link2_P_b1 i (by omega) (by omega)
private theorem link2_cf2_b0 : allRange 0 55 (link2Cert.checkCF2Row) = true := by
  decide +kernel
private theorem link2_cf2_b1 : allRange 55 55 (link2Cert.checkCF2Row) = true := by
  decide +kernel
private theorem link2_cf2_b2 : allRange 110 55 (link2Cert.checkCF2Row) = true := by
  decide +kernel
private theorem link2_cf2_b3 : allRange 165 55 (link2Cert.checkCF2Row) = true := by
  decide +kernel
private theorem link2_cf2_b4 : allRange 220 49 (link2Cert.checkCF2Row) = true := by
  decide +kernel
theorem link2_cf2_ok : ∀ i, i < 269 → (link2Cert.checkCF2Row) i = true := by
  intro i hi
  by_cases h0 : i < 55
  · exact allRange_elim link2_cf2_b0 i (by omega) (by omega)
  by_cases h55 : i < 110
  · exact allRange_elim link2_cf2_b1 i (by omega) (by omega)
  by_cases h110 : i < 165
  · exact allRange_elim link2_cf2_b2 i (by omega) (by omega)
  by_cases h165 : i < 220
  · exact allRange_elim link2_cf2_b3 i (by omega) (by omega)
  · exact allRange_elim link2_cf2_b4 i (by omega) (by omega)
private theorem link2_pf2_b0 : allRange 0 50 (link2Cert.checkPF2Row) = true := by
  decide +kernel
private theorem link2_pf2_b1 : allRange 50 50 (link2Cert.checkPF2Row) = true := by
  decide +kernel
private theorem link2_pf2_b2 : allRange 100 50 (link2Cert.checkPF2Row) = true := by
  decide +kernel
private theorem link2_pf2_b3 : allRange 150 44 (link2Cert.checkPF2Row) = true := by
  decide +kernel
theorem link2_pf2_ok : ∀ i, i < 194 → (link2Cert.checkPF2Row) i = true := by
  intro i hi
  by_cases h0 : i < 50
  · exact allRange_elim link2_pf2_b0 i (by omega) (by omega)
  by_cases h50 : i < 100
  · exact allRange_elim link2_pf2_b1 i (by omega) (by omega)
  by_cases h100 : i < 150
  · exact allRange_elim link2_pf2_b2 i (by omega) (by omega)
  · exact allRange_elim link2_pf2_b3 i (by omega) (by omega)
private theorem link2_maxD_b0 : allRange 0 19 (link2Cert.checkMaxDRow) = true := by
  decide +kernel
private theorem link2_maxD_b1 : allRange 19 19 (link2Cert.checkMaxDRow) = true := by
  decide +kernel
theorem link2_maxD_ok : ∀ i, i < 38 → (link2Cert.checkMaxDRow) i = true := by
  intro i hi
  by_cases h0 : i < 19
  · exact allRange_elim link2_maxD_b0 i (by omega) (by omega)
  · exact allRange_elim link2_maxD_b1 i (by omega) (by omega)
private theorem link2_topMid_b0 : allRange 0 20 (link2Cert.checkTopMidRow) = true := by
  decide +kernel
private theorem link2_topMid_b1 : allRange 20 20 (link2Cert.checkTopMidRow) = true := by
  decide +kernel
theorem link2_topMid_ok : ∀ i, i < 40 → (link2Cert.checkTopMidRow) i = true := by
  intro i hi
  by_cases h0 : i < 20
  · exact allRange_elim link2_topMid_b0 i (by omega) (by omega)
  · exact allRange_elim link2_topMid_b1 i (by omega) (by omega)
private theorem link2_contract_b0 : allRange 0 100 (link2Cert.checkContractRow) = true := by
  decide +kernel
private theorem link2_contract_b1 : allRange 100 100 (link2Cert.checkContractRow) = true := by
  decide +kernel
private theorem link2_contract_b2 : allRange 200 100 (link2Cert.checkContractRow) = true := by
  decide +kernel
private theorem link2_contract_b3 : allRange 300 100 (link2Cert.checkContractRow) = true := by
  decide +kernel
private theorem link2_contract_b4 : allRange 400 93 (link2Cert.checkContractRow) = true := by
  decide +kernel
theorem link2_contract_ok : ∀ i, i < 493 → (link2Cert.checkContractRow) i = true := by
  intro i hi
  by_cases h0 : i < 100
  · exact allRange_elim link2_contract_b0 i (by omega) (by omega)
  by_cases h100 : i < 200
  · exact allRange_elim link2_contract_b1 i (by omega) (by omega)
  by_cases h200 : i < 300
  · exact allRange_elim link2_contract_b2 i (by omega) (by omega)
  by_cases h300 : i < 400
  · exact allRange_elim link2_contract_b3 i (by omega) (by omega)
  · exact allRange_elim link2_contract_b4 i (by omega) (by omega)

end DATG.Targets.Tuza.WidthThreeFourThirdsCert

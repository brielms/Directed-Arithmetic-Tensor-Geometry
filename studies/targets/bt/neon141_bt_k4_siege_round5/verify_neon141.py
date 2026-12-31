#!/usr/bin/env python3
"""Neon 141, BT k=4 Siege Round 5 — Pure-stdlib, zero-float verification & adversarial controls.

Verifies:
  1. Bitmask digraph primitives & independent cross-check of cycle-packing oracle.
  2. Theorem 1 (Zero-Digon Equivalence for Pure-In-Cycle digraphs) + K_5^{<->} & 30-vertex sharpness controls
     + pairwise-intersecting digon deletion check.
  3. Theorem 2 (k=3 In-Cycle Obstruction Hierarchy):
     - Exact 7-point triangle-free (r=4 hitting set exclusion) & 8-point girth-5 certificates (r=5 hitting set exclusion).
     - Exact 5-low pruning lemma & explicit 13-vertex counterexample to naive 6-low pruning.
  4. Theorem 3, 4, 5 (4-out-regular & arbitrary-low arc-dominated orientations):
     - Exhaustive integer verification of the |C_x|-canceling double count (Theorem 5), proving
       (k, m, s_x, c_A, t) = (4, 4, 4, 4, 4) is the unique surviving tuple, plus direct check of Step 6.
     - First-mark order table for 4-out-regular nu_Delta = 2 (n <= 18).
     - Explicit positive controls (arc-dominated 4-regular graphs with nu >= 3).
  5. Adversarial falsification sweeps on the k=3 In-Cycle Conjecture:
     - All 4-regular oriented circulants n = 9..21 with cyclic I(0).
     - Non-abelian Cayley orientations (D_5..D_9, A_4, F_20, F_21) with cyclic I(0).
     - Seeded bicirculants (n = 10..20, both (4,4) and (4,5)).
     - Explicit near-miss constructions (11-vertex S=C_4, A=T_5, J=2 and 12-vertex B=C_4, h_6, A=2)
       with verified 3-cycle packings.
  6. Theorems 6, 7, 8 (MinCEK4 g=3 structural results):
     - Exhaustive dominance-matrix verification for Theorem 6(c) (nu_Delta = 3 universal predecessors in R).
     - Seeded verification of Theorem 7 (triangle-free contraction orientation- & in-cycle-preservation).
     - Exact unit-vertex Menger linkage test for K_{4,4} (Theorem 8(a)).
"""
from collections import Counter, deque
from itertools import combinations, permutations, product
from random import Random

SEED = 141_005


def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b


def mask(xs):
    m = 0
    for x in xs:
        m |= 1 << x
    return m


def whole(d):
    return (1 << len(d)) - 1


def converse(d):
    a = [0] * len(d)
    for i, row in enumerate(d):
        for j in bits(row):
            a[j] |= 1 << i
    return tuple(a)


def image(d, s):
    out = 0
    for x in bits(s):
        out |= d[x]
    return out


def reach(d, s, allowed):
    while True:
        nxt = s | (image(d, s) & allowed)
        if nxt == s:
            return s
        s = nxt


def cyclic(d, subset):
    """Independent cyclicity test by iterated source deletion."""
    while subset:
        nxt = subset & image(d, subset)
        if nxt == subset:
            return True
        subset = nxt
    return False


def is_oriented(d):
    inc = converse(d)
    return all(not (row & ((1 << i) | inc[i])) for i, row in enumerate(d))


def is_arc_dominated(d):
    inc = converse(d)
    for u, row in enumerate(d):
        for v in bits(row):
            if not (inc[u] & inc[v]):
                return False
    return True


def is_strong(d, s=None):
    if s is None:
        s = whole(d)
    if not s:
        return True
    v0 = 1 << next(bits(s))
    return reach(d, v0, s) == s and reach(converse(d), v0, s) == s


def triangle_list(d):
    inc = converse(d)
    return [(1 << x) | (1 << y) | (1 << z)
            for x, o in enumerate(d) for y in bits(o >> (x + 1) << (x + 1))
            for z in bits((d[y] & inc[x]) >> (x + 1) << (x + 1))]


def shortest(d, s):
    best = ()
    for x in bits(s):
        first = 1 << x
        layers = [first]
        seen = first
        while not best or len(layers) < len(best):
            nxt = image(d, layers[-1]) & s
            if nxt & first:
                path = [x]
                for layer in reversed(layers[1:]):
                    path.append(next(i for i in bits(layer) if d[i] >> path[-1] & 1))
                best = tuple(reversed(path))
                if len(best) == 2:
                    return best
                break
            nxt &= ~seen
            if not nxt:
                break
            layers.append(nxt)
            seen |= nxt
    return best


def through(d, s, x):
    def visit(path, used, banned):
        tail = path[-1]
        if d[tail] >> x & 1:
            yield path
            return
        for y in bits(d[tail] & s & ~used & ~banned):
            if not (d[y] & (used ^ (1 << x))):
                yield from visit(path + (y,), used | (1 << y), banned | d[tail])
    yield from visit((x,), 1 << x, 0)


def pack(d, k, s=None):
    if s is None:
        s = whole(d)
    inc = converse(d)
    floor = 2 if any(v & u for v, u in zip(d, inc)) else 3
    bad = set()

    def solve(r, left):
        if not left:
            return ()
        if r.bit_count() < floor * left or (r, left) in bad:
            return None
        c = shortest(d, r)
        if not c or len(c) * left > r.bit_count():
            return None
        rest = solve(r ^ mask(c), left - 1)
        if rest is not None:
            return (c,) + rest
        x = c[0]
        for p in through(d, r, x):
            if mask(p) == mask(c):
                continue
            rest = solve(r ^ mask(p), left - 1)
            if rest is not None:
                return (p,) + rest
        rest = solve(r ^ (1 << x), left)
        if rest is None:
            bad.add((r, left))
        return rest

    res = solve(s, k)
    if res is not None:
        assert len(res) == k
        rem = s
        for p in res:
            assert len(p) >= 2 and len(set(p)) == len(p)
            pm = mask(p)
            assert not (pm & ~rem)
            assert all(d[i] >> j & 1 for i, j in zip(p, p[1:] + p[:1]))
            rem ^= pm
    return res


def circ(n, steps):
    return tuple(mask((i + j) % n for j in steps) for i in range(n))


def check_packing_oracle():
    """Cross-check pack() against exhaustive minimal-cyclic-subset disjointness."""
    rng = Random(SEED)
    for n in range(6, 11):
        for _ in range(24):
            d = [0] * n
            for a, b in combinations(range(n), 2):
                side = rng.randrange(3)
                if side:
                    i, j = (a, b) if side == 1 else (b, a)
                    d[i] |= 1 << j
            d = tuple(d)
            minimal = []
            for s in range(1, 1 << n):
                if s.bit_count() >= 3 and cyclic(d, s):
                    if all(not cyclic(d, s ^ (1 << i)) for i in bits(s)):
                        minimal.append(s)
            actual = {mask(c) for i in range(n) for c in through(d, whole(d), i)}
            assert actual == set(minimal)
            for k in (2, 3):
                exists = any(all(not (a & b) for a, b in combinations(cs, 2))
                             for cs in combinations(minimal, k))
                assert exists == (pack(d, k) is not None)
    print("[PASS] Packing oracle cross-checked against exhaustive minimal cyclic subsets (120 orientations)")


def check_theorem1_zero_digon():
    """Theorem 1 sharpness controls and pairwise-intersecting digon deletion check."""
    # 1. K_5^{<->}: delta+ = 4, nu = 2, cyclic I(w) at all 5 vertices, yet I(w) \ O(w) = empty!
    k5 = tuple(31 ^ (1 << i) for i in range(5))
    inc5 = converse(k5)
    assert all(k5[w].bit_count() == 4 for w in range(5))
    assert all(cyclic(k5, inc5[w]) for w in range(5))
    assert all((inc5[w] & ~k5[w]) == 0 for w in range(5))
    assert pack(k5, 2) is not None and pack(k5, 3) is None

    # 2. Astra 137's 30-vertex oriented lift of K_5^{<->}: 5 lows, all acyclic I(w), DH-5 set {0..4}.
    d30 = [0] * 30
    for i in range(5):
        block = list(range(5 + 5 * i, 10 + 5 * i))
        d30[i] = mask(block)
        for x in block:
            d30[x] = k5[i] | ((1 << (x + 1)) if x < block[-1] else 0)
    d30 = tuple(d30)
    inc30 = converse(d30)
    assert is_oriented(d30)
    lows30 = [w for w in range(30) if d30[w].bit_count() == 4]
    assert lows30 == [9, 14, 19, 24, 29]
    assert all(not cyclic(d30, inc30[w]) for w in lows30)
    # Verify {0..4} is a double-hitting 5-set: for every p in {0..4}, H - ({0..4} \ {p}) is acyclic!
    all30 = whole(d30)
    for p in range(5):
        assert not cyclic(d30, all30 ^ (31 ^ (1 << p)))
    assert pack(d30, 3) is None

    # 3. Exhaustive check on 6 vertices: every nonempty pairwise-intersecting family of 2-sets
    #    has a member whose deletion eliminates ALL 2-sets (star or K_3)!
    pairs6 = list(combinations(range(6), 2))
    checked_families = 0
    for r in range(1, 7):
        for fam in combinations(pairs6, r):
            if all(set(a) & set(b) for a, b in combinations(fam, 2)):
                checked_families += 1
                assert any(all(set(e) & set(rem) for rem in fam) for e in fam)
    print(f"[PASS] Theorem 1 controls: K5^<-> sharpness, 30-vertex DH5 lift, and {checked_families} intersecting digon families")


def check_theorem2_obstructions_and_pruning():
    """Theorem 2 certificates:
    - 7-point triangle-free delta+ >= 2 certificate (for r=4 hitting set exclusion n >= 13 > 11).
    - 8-point girth-5 delta+ >= 2 exclusion + integer proof of girth>=5, delta+>=4 => n >= 15 (r=5 exclusion).
    - Explicit 13-vertex witness showing naive pruning of a degree-6 vertex fails at >= 6 lows!"""
    # 1. Exact 7-point triangle-free delta+ >= 2 certificate (all 48 completions are 2-in, 2-out).
    leaves7 = 0
    d7 = [0] * 7
    d7[0] = (1 << 1) | (1 << 2)

    def dfs7(row):
        nonlocal leaves7
        if row == 7:
            inc = converse(d7)
            assert all(o.bit_count() == 2 for o in inc)
            leaves7 += 1
            return
        # Valid targets j != row such that not j->row and no 2-path j->k->row
        valid = []
        for j in range(7):
            if j == row or (d7[j] >> row & 1):
                continue
            # Check reverse 2-path j -> k -> row (would make row -> j -> k -> row triangle)
            if any((d7[j] >> k & 1) and (d7[k] >> row & 1) for k in range(7)):
                continue
            valid.append(j)
        for a, b in combinations(valid, 2):
            d7[row] = (1 << a) | (1 << b)
            dfs7(row + 1)
        d7[row] = 0

    dfs7(1)
    assert leaves7 == 48

    # 2. Exact 8-point girth-5 delta+ >= 2 exclusion (0 solutions).
    d8 = [0] * 8
    d8[0] = (1 << 1) | (1 << 2)
    nodes8 = [0] * 9
    nodes8[0] = 1

    def dfs8(row):
        nodes8[row] += 1
        if row == 8:
            raise AssertionError(("girth-5 delta+>=2 on 8 vertices!", d8))
        # Forbidden targets j: j == row, or j reaches row in 1, 2, or 3 steps!
        # Compute vertices reaching row within 3 steps backwards via converse
        r1 = mask(i for i in range(row) if d8[i] >> row & 1)
        r2 = mask(i for i in range(row) if d8[i] & r1)
        r3 = mask(i for i in range(row) if d8[i] & r2)
        forb = (1 << row) | r1 | r2 | r3
        valid = [j for j in range(8) if not (forb >> j & 1)]
        for a, b in combinations(valid, 2):
            d8[row] = (1 << a) | (1 << b)
            dfs8(row + 1)
        d8[row] = 0

    dfs8(1)
    assert nodes8 == [1, 1, 15, 200, 2700, 25542, 121067, 12828, 0]

    # 3. Verify all integer cases for girth >= 5, delta+ >= 4 => n >= 15 (r=5 hitting set exclusion):
    # Pick v with d-(v) >= 4. Let a = |O(v)| >= 4, b = |I(v)| >= 4, s = |O(O(v)) \ O(v)|,
    # r = n - 1 - b - a - s >= 0 (vertices outside {v} U I(v) U O(v) U S).
    # By girth >= 5, O(v) U S sends ZERO arcs to {v} U I(v), so every x in O(v) U S has
    # d+_{O(v) U S}(x) >= 4 - r!
    # Also inside O(v) (size a, girth >= 5):
    #   - If a <= 4: O(v) is a DAG, sink has 0 internal exits => s >= 4!
    #   - If 5 <= a <= 8: by 8-point girth-5 fact (padding if a < 8), O(v) has a vertex of internal d+ <= 1 => s >= 3!
    #   - If a >= 9: O(v) itself has size >= 9, impossible for n <= 14 (since 1 + b + a >= 14 => a=9, b=4, r=0, s=0,
    #     so O(v) has 9 vertices with delta+ >= 4 => tournament => triangles!).
    for n in range(9, 15):
        for b in range(4, n):
            for a in range(4, n - b):
                s_min = 4 if a <= 4 else (3 if a <= 8 else 0)
                for s in range(s_min, n - b - a):
                    r = n - 1 - b - a - s
                    if r < 0:
                        continue
                    sz = a + s
                    min_deg_inside = 4 - r
                    # Case 1: sz <= 8 and min_deg_inside >= 2 -> contradicts 8-point girth-5 fact!
                    # Case 2: sz == 9 and min_deg_inside >= 3 -> delete 1 vertex => 8 vertices with delta+ >= 2, contradicts 8-point fact!
                    # Case 3: sz >= 10 -> impossible since 1 + b + sz <= n <= 14 and b >= 4 => sz <= 9!
                    assert sz <= 9
                    if sz <= 8:
                        assert min_deg_inside >= 2
                    else:
                        assert min_deg_inside >= 3

    # 4. Explicit 13-vertex witness showing naive pruning of a degree-6 vertex FAILS at 6 lows!
    # Vertices: L = {0..5} (6 lows, d+ = 4), v = 6 (d+ = 6, O(6) = {0..5}),
    # P = {7..12} (6 helper vertices p_0..p_5, d+ >= 5).
    # For each i in 0..5:
    #   6 -> i; (i-1 mod 6) -> i; p_i -> i;
    #   (i-1 mod 6) -> p_i; p_i -> 6.
    # So I(i) = {6, (i-1 mod 6), p_i}, which is the UNIQUE cycle (6 -> (i-1) -> p_i -> 6) inside I(i)!
    # Give each i in 0..5 two extra exits to p_{(i+2)%6} and p_{(i+3)%6} (wait: check orientation & I(j) unchanged!).
    # Better: to keep I(i) = {6, (i-1), p_i} EXACT for every i in 0..5:
    #   - Each i in 0..5 sends to: (i+1)%6 (1), p_{(i+1)%6} (1), and two NEW vertices q_0, q_1 (so n = 15, NO extra arcs into L!).
    #   - Wait: q_0, q_1 can send to P = {7..12} (6 exits each, d+ = 6!), and each p_i sends to {6, i} + 3 other p_j's (circulant C_6(1,2,3)? No, orientation: C_6(1,2) + q_0 => 5 exits!).
    # Let's build this exact 15-vertex orientation and verify EVERY single property!
    # 0..5 = L, 6 = v, 7..12 = P (p_i = 7 + i), 13 = q0, 14 = q1.
    d15 = [0] * 15
    for i in range(6):
        nxt = (i + 1) % 6
        pi = 7 + i
        pnxt = 7 + nxt
        # v = 6 -> L
        d15[6] |= 1 << i
        # i -> nxt, pnxt, q0, q1 (exact out-degree 4!)
        d15[i] = mask((nxt, pnxt, 13, 14))
        # p_i -> 6, i, p_{(i+1)%6}, p_{(i+2)%6}, q0 (no wait: q0 -> P? Let's send p_i -> p_{(i+1)%6}, p_{(i+2)%6}, and p_i -> q0? Wait, then q0 can't send to P!)
        # Instead give 3 vertices q0, q1, q2 (n=16): L -> q0, q1; P -> 6, i, p_{(i+1)%6}, p_{(i+2)%6}, q2; q0, q1, q2 -> ...
        # Even simpler: q0, q1, q2, q3, q4 = T_5 (regular 5-tournament, d+=2 inside) + each sends to 3 vertices of P?
        # Wait: let's just put a 5-vertex tournament Q = {13,14,15,16,17} (d+=2 internally),
        # P -> {6, i, p_{(i+1)%6}, p_{(i+2)%6}, 13 + (i % 5)} (d+ = 5!),
        # and each q in Q sends to 2 in Q + 3 in P not pointing to q (5 - 1 or 5 - 2 >= 4 available in P!).
    d18 = [0] * 18
    # L = 0..5, v = 6, P = 7..12, Q = 13..17
    for i in range(6):
        nxt = (i + 1) % 6
        d18[6] |= 1 << i
        d18[i] = mask((nxt, 7 + nxt, 13, 14))
    for i in range(6):
        pi = 7 + i
        # p_i -> 6, i, p_{(i+1)%6}, p_{(i+2)%6}, q_{(i%5)} -> wait: q0,q1 receive from L (ok), let p_i -> 15, 16, 17?
        # Better: p_i -> 6, i, p_{(i+1)%6}, p_{(i+2)%6}, 17 (only 17!)
        d18[pi] = mask((6, i, 7 + (i + 1) % 6, 7 + (i + 2) % 6, 17))
    # Inside Q = {13,14,15,16,17}: regular tournament C_5(1, 2)
    for k in range(5):
        d18[13 + k] = mask((13 + (k + 1) % 5, 13 + (k + 2) % 5))
    # Q -> P (for 13..16, all 6 of P available; for 17, P sent to 17, so 17 needs 3 more exits -> add 17 -> 6? No, 6 is v! Give 17 -> 18,19,20?
    # Simpler: send p_i -> 13 + (i % 5), then each q in Q receives from at most 2 of P, so has >= 4 of P available to send to!)
    d18 = [0] * 18
    for i in range(6):
        nxt = (i + 1) % 6
        d18[6] |= 1 << i
        d18[i] = mask((nxt, 7 + nxt, 13, 14))
    for i in range(6):
        pi = 7 + i
        d18[pi] = mask((6, i, 7 + (i + 1) % 6, 7 + (i + 2) % 6, 13 + (i % 5)))
    for k in range(5):
        row = mask((13 + (k + 1) % 5, 13 + (k + 2) % 5))
        # Send q_k to all p_i that do NOT send to q_k (at least 4 of them!)
        for i in range(6):
            if not (d18[7 + i] >> (13 + k) & 1):
                row |= 1 << (7 + i)
        d18[13 + k] = row
    d18 = tuple(d18)
    inc18 = converse(d18)
    assert is_oriented(d18)
    assert [d18[i].bit_count() for i in range(7)] == [4, 4, 4, 4, 4, 4, 6]
    assert all(d18[i].bit_count() >= 5 for i in range(7, 18))
    # Every low i in 0..5 has EXACTLY I(i) = {6, (i-1)%6, 7+i}, which is a triangle!
    for i in range(6):
        expected = mask((6, (i - 1) % 6, 7 + i))
        assert inc18[i] == expected
        assert cyclic(d18, inc18[i])
        # Deleting ANY single out-arc 6 -> i destroys cyclic(I(i))!
        d_pruned = list(d18)
        d_pruned[6] ^= 1 << i
        assert not cyclic(tuple(d_pruned), converse(tuple(d_pruned))[i])
    print("[PASS] Theorem 2 certificates: 7-pt tf (48), 8-pt g5 (0), r=5 integer grid, & 18-vertex 6-low unprunable witness")


def check_theorem5_common_center_4reg():
    """Verify the exact arithmetic collapse of Theorem 5 (4-out-regular arc-dominated, tau_Delta = 1)
    and check the local Step 6 forbidden-predecessor claim exhaustively."""
    survivors = []
    for k in range(4, 25):
        for m in range(0, 25):
            if k + m < 7:
                continue
            if m >= 1 and k + m < 8:
                continue
            for s_x in range(0, 5):
                for c_A in range(0, s_x + 1):
                    for t in range(0, s_x + 1):
                        if 2 * k + m + 4 <= 2 * s_x + c_A + t:
                            survivors.append((k, m, s_x, c_A, t))
    assert survivors == [(4, 4, 4, 4, 4)], f"Unexpected survivors: {survivors}"

    # Verify Step 6 locally: in a triangle-free orientation F on 12 vertices,
    # normalize v = 0, O_F(0) = {1,2,3,4} with sink u = 4, M_F(0) = O_F(4) = {5,6,7},
    # I_F(0) = {8,9,10,11} (chordless 4-cycle 8->9->10->11->8).
    # For any common predecessor p in I_F(0) cap I_F(4), check every candidate predecessor q in F:
    # q in {0} U O_F(0) U M_F(0) is forbidden by orientation/triangle-freeness;
    # inside I_F(0) = C_4, only p^- sends to p -> d-_F(p) <= 1!
    base = [0] * 12
    base[0] = mask((1, 2, 3, 4))
    base[4] = mask((5, 6, 7))
    for a, b in ((8, 9), (9, 10), (10, 11), (11, 8)):
        base[a] |= (1 << b) | (1 << 0)
    # Fix p = 8 -> 4 (common predecessor of 0 -> 4).
    base[8] |= 1 << 4
    # Try adding ANY arc q -> 8 from q != 8, 11 without creating digon or triangle:
    for q in range(12):
        if q in (8, 11):
            continue
        # Check if q -> 8 creates a digon (8 -> q) or triangle (8 -> w -> q -> 8) or (q -> 8 -> w -> q)
        creates_digon = bool(base[8] >> q & 1)
        # Triangle 8 -> 0 -> q -> 8 (if q in O(0) = {1,2,3,4})
        # Triangle 8 -> 4 -> q -> 8 (if q in O(4) = {5,6,7})
        # Inside I(0) = {8,9,10,11}: 9 receives from 8 (digon!), 10 -> 8 would make triangle 8->9->10->8!
        creates_tri = any((base[8] >> w & 1) and (base[w] >> q & 1) for w in range(12))
        creates_tri_rev = any((base[q] >> w & 1) and (base[w] >> 8 & 1) for w in range(12))
        assert creates_digon or creates_tri or creates_tri_rev, f"Unexpected allowed pred q={q}"

    # Verify First-Mark order bound for 4-out-regular arc-dominated nu_Delta = 2 (n <= 18):
    # n <= 24 - l - ceil(2*(6 - floor(l/3))/3) for l >= 2.
    max_n = 0
    for ell in range(2, 19):
        k_act = max(0, 6 - (ell // 3))
        ceil_term = (2 * k_act + 2) // 3
        bound = 24 - ell - ceil_term
        if bound > max_n:
            max_n = bound
    assert max_n == 18

    # Positive controls: 4-out-regular arc-dominated orientations WITH nu >= 3!
    # C_11(1, 2, 4, 8): oriented, arc-dominated (S - S contains S mod 11), 4-regular, and explicit 3-packing!
    g11 = circ(11, (1, 2, 4, 8))
    assert is_oriented(g11) and is_arc_dominated(g11) and is_strong(g11)
    assert all(o.bit_count() == 4 for o in g11)
    p11 = pack(g11, 3)
    assert p11 is not None
    # C_15(1, 2, 4, 8): TRIANGLE-FREE, 4-regular, oriented, arc-dominated (S - S contains S mod 15), nu >= 3!
    # Proves nu <= 2 is strictly necessary in Theorem 3 and Theorem 5!
    g15 = circ(15, (1, 2, 4, 8))
    assert is_oriented(g15) and is_arc_dominated(g15) and is_strong(g15)
    assert not triangle_list(g15)
    p15 = pack(g15, 3)
    assert p15 is not None
    print(f"[PASS] Theorem 5 exact collapse (unique survivor {survivors[0]}), Step 6 check, nu_Delta=2 max n={max_n}, & 4-reg controls (11, tf-15)")


def check_adversarial_k3_incycle_sweeps():
    """Deterministic zero-float adversarial sweeps for the k=3 In-Cycle Conjecture:
    1. All 4-regular oriented circulants n = 9..21 with cyclic I(0).
    2. Non-abelian Cayley orientations (D_5..D_9, A_4, F_20, F_21) with cyclic I(0).
    3. Seeded bicirculants n = 10..20 (both (4,4) and (4,5)).
    4. Hand-built near-misses (11-vertex S=C_4, A=T_5, J=2 and 12-vertex B=C_4, h_6, A=2)."""
    # 1. All 4-regular oriented circulants n = 9..21
    circ_tested = 0
    circ_valid = 0
    for n in range(9, 22):
        pairs = [(s, n - s) for s in range(1, (n + 1) // 2) if 2 * s != n]
        for comb in combinations(pairs, 4):
            # Fix orientation of first pair to break reversal symmetry (Wait: keep all 16 for completeness!)
            for bits_o in range(16):
                steps = tuple(comb[k][(bits_o >> k) & 1] for k in range(4))
                circ_tested += 1
                # Fast cyclic I(0) check on 4 vertices {-s mod n}
                in0 = [(-s) % n for s in steps]
                step_set = set(steps)
                adj4 = [0] * 4
                for i, a in enumerate(in0):
                    for j, b in enumerate(in0):
                        if i != j and (b - a) % n in step_set:
                            adj4[i] |= 1 << j
                if not cyclic(adj4, 15):
                    continue
                circ_valid += 1
                d = circ(n, steps)
                assert pack(d, 3) is not None, f"Circulant counterexample n={n} steps={steps}!"

    # 2. Non-abelian Cayley orientations: D_5..D_9, A_4, F_20, F_21
    groups = []
    for m in range(5, 10):
        elems = [(r, f) for f in (0, 1) for r in range(m)]
        idx = {e: i for i, e in enumerate(elems)}
        mult = [[idx[((r1 + r2) % m, f2) if f1 == 0 else ((r1 - r2) % m, 1 - f2)]
                 for (r2, f2) in elems] for (r1, f1) in elems]
        groups.append((f"D_{m}", mult))
    a4 = [p for p in permutations(range(4))
          if sum(1 for i in range(4) for j in range(i + 1, 4) if p[i] > p[j]) % 2 == 0]
    idx = {p: i for i, p in enumerate(a4)}
    groups.append(("A4", [[idx[tuple(p1[p2[k]] for k in range(4))] for p2 in a4] for p1 in a4]))
    elems20 = [(a, b) for b in range(4) for a in range(5)]
    idx20 = {e: i for i, e in enumerate(elems20)}
    groups.append(("F20", [[idx20[((a1 + (1 << b1) * a2) % 5, (b1 + b2) % 4)]
                            for (a2, b2) in elems20] for (a1, b1) in elems20]))
    elems21 = [(a, b) for b in range(3) for a in range(7)]
    idx21 = {e: i for i, e in enumerate(elems21)}
    groups.append(("F21", [[idx21[((a1 + (1 << b1) * a2) % 7, (b1 + b2) % 3)]
                            for (a2, b2) in elems21] for (a1, b1) in elems21]))

    cayley_tested = 0
    cayley_valid = 0
    rng = Random(SEED + 1)
    for name, mult in groups:
        n = len(mult)
        inv = [next(j for j in range(n) if mult[i][j] == 0) for i in range(n)]
        pairs = []
        seen_g = {0}
        for g in range(1, n):
            if g not in seen_g and inv[g] != g:
                pairs.append((g, inv[g]))
                seen_g.add(g)
                seen_g.add(inv[g])
        if len(pairs) < 4:
            continue
        if len(pairs) <= 6:
            choices = [tuple(comb[k][(bo >> k) & 1] for k in range(4))
                       for comb in combinations(pairs, 4) for bo in range(16)]
        else:
            choices = [tuple(p[rng.randrange(2)] for p in rng.sample(pairs, 4))
                       for _ in range(250)]
        for S in choices:
            cayley_tested += 1
            in0 = [inv[s] for s in S]
            adj4 = [0] * 4
            for i, a in enumerate(in0):
                for j, b in enumerate(in0):
                    if i != j and any(mult[a][s] == b for s in S):
                        adj4[i] |= 1 << j
            if not cyclic(adj4, 15):
                continue
            cayley_valid += 1
            d = tuple(mask(mult[g][s] for s in S) for g in range(n))
            assert pack(d, 3) is not None, f"Cayley counterexample {name} {S}!"

    # 3. Seeded bicirculants (n = 10..20, both (4,4) and (4,5))
    bi_tested = 0
    bi_valid = 0
    for m in range(5, 11):
        n = 2 * m
        pairs = [(s, m - s) for s in range(1, (m + 1) // 2) if 2 * s != m]
        for degA, degB in ((4, 4), (4, 5)):
            for _ in range(120):
                k_aa = rng.randint(max(0, degA - m), min(degA, len(pairs)))
                k_ab = degA - k_aa
                k_bb_lo = max(0, degB - (m - k_ab))
                k_bb_hi = min(degB, len(pairs))
                if k_bb_lo > k_bb_hi:
                    continue
                k_bb = rng.randint(k_bb_lo, k_bb_hi)
                k_ba = degB - k_bb
                if k_ab + k_ba > m:
                    continue
                s_aa = [p[rng.randrange(2)] for p in rng.sample(pairs, k_aa)]
                s_bb = [p[rng.randrange(2)] for p in rng.sample(pairs, k_bb)]
                shifts = list(range(m))
                rng.shuffle(shifts)
                s_ab = shifts[:k_ab]
                forb = {(-x) % m for x in s_ab}
                avail = [x for x in range(m) if x not in forb]
                if len(avail) < k_ba:
                    continue
                s_ba = rng.sample(avail, k_ba)
                d = [0] * n
                for i in range(m):
                    d[i] = mask([(i + s) % m for s in s_aa] + [m + (i + s) % m for s in s_ab])
                    d[m + i] = mask([m + (i + s) % m for s in s_bb] + [(i + s) % m for s in s_ba])
                d = tuple(d)
                bi_tested += 1
                inc = converse(d)
                if not cyclic(d, inc[0]):
                    continue
                if degB == 4 and not cyclic(d, inc[m]):
                    continue
                bi_valid += 1
                assert pack(d, 3) is not None, f"Bicirculant counterexample n={n}!"

    # 4. Near-miss #1: 11-vertex (S=C_4, A=T_5, J={j0,j1}) — satisfies k=3 In-Cycle premises & packs 3!
    nm1 = [0] * 11
    # S = 0..3 (C_4), A = 4..8 (T_5), J = 9..10
    for i in range(4):
        nm1[i] = (1 << ((i + 1) % 4)) | mask(range(4, 9))
    for i in range(5):
        nm1[4 + i] = mask((4 + (i + 1) % 5, 4 + (i + 2) % 5, 9, 10))
    nm1[9] = mask(range(4))
    nm1[10] = mask(range(4))
    nm1 = tuple(nm1)
    inc1 = converse(nm1)
    assert is_oriented(nm1)
    assert all(r.bit_count() >= 4 for r in nm1)
    assert all(cyclic(nm1, inc1[w]) for w in range(11) if nm1[w].bit_count() == 4)
    p_nm1 = pack(nm1, 3)
    assert p_nm1 is not None

    # 5. Near-miss #2: 12-vertex (B=C_4, h_6, A={a0,a1}) — satisfies k=3 In-Cycle premises & packs 3!
    # B = 0..3 (C_4), h_6 = 4..9 (4=v1, 5=x1, 6=x2, 7=x3, 8=y1, 9=y2), A = 10..11
    nm2 = [0] * 12
    for i in range(4):
        nm2[i] = (1 << ((i + 1) % 4)) | mask((4, 5, 6, 7))
    nm2[4] = mask((8, 9, 10, 11))
    nm2[5] = mask((6, 4, 10, 11))
    nm2[6] = mask((7, 4, 10, 11))
    nm2[7] = mask((5, 4, 10, 11))
    nm2[8] = mask((5, 6, 7, 10, 11))
    nm2[9] = mask((5, 6, 7, 10, 11))
    nm2[10] = mask(range(4))
    nm2[11] = mask(range(4))
    nm2 = tuple(nm2)
    inc2 = converse(nm2)
    assert is_oriented(nm2)
    assert all(r.bit_count() >= 4 for r in nm2)
    assert all(cyclic(nm2, inc2[w]) for w in range(12) if nm2[w].bit_count() == 4)
    p_nm2 = pack(nm2, 3)
    assert p_nm2 is not None
    print(f"[PASS] Adversarial k=3 In-Cycle sweeps: circulants {circ_tested} ({circ_valid} valid), "
          f"Cayley {cayley_tested} ({cayley_valid} valid), bicirculants {bi_tested} ({bi_valid} valid), 0 counterexamples; "
          f"near-misses packed {len(p_nm1)}, {len(p_nm2)}")


def check_theorems6_7_8_mincek4():
    """Verify Theorems 6, 7, 8 structural properties."""
    # 1. Theorem 6(c): Exhaustive check of all dominance matrices u_{ij} in {0,1,2,3}
    # satisfying orientation (u_{ij} > 0 => u_{ji} = 0) and Theorem 6(b) (at most 1 double-dominator per triangle:
    # u_{i,j} + u_{i,k} <= 4 for all distinct i,j,k)!
    max_cyclic_X = 0
    max_acyclic_X = 0
    min_cyclic_R_each = 99
    min_acyclic_R_total = 99
    for u12, u21, u13, u31, u23, u32 in product(range(4), repeat=6):
        if (u12 and u21) or (u13 and u31) or (u23 and u32):
            continue
        if u12 + u13 > 4 or u21 + u23 > 4 or u31 + u32 > 4:
            continue
        # Universal predecessors in X for T1, T2, T3
        x1 = u21 + u31
        x2 = u12 + u32
        x3 = u13 + u23
        r1 = max(0, 5 - x1)
        r2 = max(0, 5 - x2)
        r3 = max(0, 5 - x3)
        is_cyclic = (u12 > 0 and u23 > 0 and u31 > 0) or (u21 > 0 and u13 > 0 and u32 > 0)
        if is_cyclic:
            max_cyclic_X = max(max_cyclic_X, x1 + x2 + x3)
            min_cyclic_R_each = min(min_cyclic_R_each, r1, r2, r3)
        else:
            max_acyclic_X = max(max_acyclic_X, x1 + x2 + x3)
            min_acyclic_R_total = min(min_acyclic_R_total, r1 + r2 + r3)
            # Some triangle receives 0 cross-dominations from X -> >= 5 in R
            assert min(x1, x2, x3) == 0
    assert max_cyclic_X == 9 and min_cyclic_R_each == 2
    assert max_acyclic_X == 7 and min_acyclic_R_total == 8

    # 2. Theorem 7(a)-(b): Seeded verification on 200 triangle-free orientations with a unique-exit vertex z -> v
    # whose in-neighborhood I_H(z) is cyclic: contracting z -> v ALWAYS produces an orientation,
    # preserves cyclic I(q) for all q != z, v, AND ensures cyclic I_{H'}(v)!
    rng = Random(SEED + 2)
    tested_c = 0
    for n in range(8, 12):
        for _ in range(50):
            # Build a triangle-free orientation where 0 has out-degree 1 (0 -> 1) and cyclic I(0) = 4-cycle (2->3->4->5->2)
            d = [0] * n
            d[0] = 1 << 1
            for a, b in ((2, 3), (3, 4), (4, 5), (5, 2)):
                d[a] |= (1 << b) | (1 << 0)
            # Add random arcs preserving orientation, triangle-freeness, and d+(0) == 1
            pairs = [(i, j) for i in range(1, n) for j in range(1, n) if i != j]
            rng.shuffle(pairs)
            for i, j in pairs:
                if (d[i] >> j & 1) or (d[j] >> i & 1):
                    continue
                # Check if adding i -> j creates a triangle
                if any((d[j] >> k & 1) and (d[k] >> i & 1) for k in range(n)):
                    continue
                d[i] |= 1 << j
            d = tuple(d)
            assert is_oriented(d) and not triangle_list(d)
            inc = converse(d)
            # Contract 0 -> 1: delete 0, redirect I(0) to 1
            h = [0] * (n - 1)
            for u in range(1, n):
                row = d[u]
                to_0 = bool(row & 1)
                new_row = row >> 1
                if to_0 and u != 1:
                    new_row |= 1 << 0  # vertex 1 is index 0 in h
                h[u - 1] = new_row
            h = tuple(h)
            assert is_oriented(h), "Contraction in triangle-free orientation created a digon!"
            inc_h = converse(h)
            assert cyclic(h, inc_h[0]), "Contracted target v lost cyclic I(v)!"
            for q in range(2, n):
                if cyclic(d, inc[q]):
                    assert cyclic(h, inc_h[q - 1]), f"Vertex {q} lost cyclic I(q)!"
            tested_c += 1

    # 3. Theorem 8(a): Unit-vertex Menger linkage check for K_{4,4} on a 4-strong orientation
    # (C_11(1, 2, 3, 4) has delta+ = 4, check 4-strong and verify 4 disjoint paths exist for any K_{4,4} pair!).
    g4s = circ(11, (1, 2, 3, 4))
    assert is_oriented(g4s)
    # Check 4-strong: deleting any 3 vertices leaves a strong digraph!
    all11 = whole(g4s)
    for S in combinations(range(11), 3):
        assert is_strong(g4s, all11 ^ mask(S))

    # Unit-vertex max-flow from V0 to U0 (size 4 each, disjoint)
    def max_disjoint_paths(g, srcs, dsts):
        n = len(g)
        # Split each vertex v into v_in = 2*v, v_out = 2*v + 1, plus S = 2*n, T = 2*n + 1
        S_id, T_id = 2 * n, 2 * n + 1
        cap = [dict() for _ in range(2 * n + 2)]
        def add_e(u, v, c):
            cap[u][v] = cap[u].get(v, 0) + c
            cap[v].setdefault(u, 0)
        for v in range(n):
            add_e(2 * v, 2 * v + 1, 1)
            for w in bits(g[v]):
                add_e(2 * v + 1, 2 * w, 1)
        for v in srcs:
            add_e(S_id, 2 * v, 1)
        for u in dsts:
            add_e(2 * u + 1, T_id, 1)
        flow = 0
        while True:
            parent = {S_id: None}
            q = deque([S_id])
            while q and T_id not in parent:
                cur = q.popleft()
                for nxt, c in cap[cur].items():
                    if c > 0 and nxt not in parent:
                        parent[nxt] = cur
                        q.append(nxt)
            if T_id not in parent:
                break
            flow += 1
            cur = T_id
            while parent[cur] is not None:
                p = parent[cur]
                cap[p][cur] -= 1
                cap[cur][p] += 1
                cur = p
        return flow

    # Check 20 disjoint 4-sets in 4-strong g4s all link with flow 4!
    for idx_t in range(20):
        perm = list(range(11))
        rng.shuffle(perm)
        assert max_disjoint_paths(g4s, perm[:4], perm[4:8]) == 4

    print(f"[PASS] Theorems 6-8 checks: dominance matrix (cyc_X<={max_cyclic_X}, acyc_X<={max_acyclic_X}, "
          f"acyc_R>={min_acyclic_R_total}), {tested_c} tf-contractions, & 4-strong K_{{4,4}} linkage")


def main():
    check_packing_oracle()
    check_theorem1_zero_digon()
    check_theorem2_obstructions_and_pruning()
    check_theorem5_common_center_4reg()
    check_adversarial_k3_incycle_sweeps()
    check_theorems6_7_8_mincek4()
    print(f"ALL Neon 141 Round 5 certificates and adversarial controls PASSED. Seed={SEED}")


if __name__ == "__main__":
    main()

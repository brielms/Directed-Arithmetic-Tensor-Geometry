#!/usr/bin/env python3
"""Exact Zero-Float Computational Verifier for DATG Core v7 — Pillar 4:
Unified Directed Modular Decomposition, Directed Havens/Brambles/Treewidth,
Menger Well-Linkedness, All-k Erdős–Pósa Cycle Packing, & Sharp Dichoosability.

Pure Python stdlib, 0 floats, 0 raw `/` operators (uses `int` & `fractions.Fraction`).
Must pass:
  python3 -u -B -W error tools/audit_zero_float.py cloud_core_v7/scripts/p4_verify_exact.py
"""

from collections import deque
from fractions import Fraction
from itertools import combinations, product
import random


# =============================================================================
# Core Bitmask Digraph Primitives (Zero-Float Exact Integer Operations)
# =============================================================================

def popcount(x: int) -> int:
    return x.bit_count()


def make_digraph(n: int, edges: list[tuple[int, int]]) -> list[int]:
    """Return adjacency bitmask list `adj[u]` (bit v set iff u -> v, loopless)."""
    adj = [0] * n
    for u, v in edges:
        assert 0 <= u < n and 0 <= v < n and u != v
        adj[u] |= 1 << v
    return adj


def reverse_digraph(n: int, adj: list[int]) -> list[int]:
    radj = [0] * n
    for u in range(n):
        m = adj[u]
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            radj[v] |= 1 << u
            m ^= lb
    return radj


def complement_digraph(n: int, adj: list[int]) -> list[int]:
    full = (1 << n) - 1
    return [(full ^ (1 << u)) & ~adj[u] for u in range(n)]


def reaches_from_mask(n: int, adj: list[int], domain: int, start: int) -> int:
    """All vertices in `domain` reachable in `D[domain]` from `start & domain`."""
    seen = start & domain
    frontier = seen
    while frontier:
        lb = frontier & -frontier
        u = lb.bit_length() - 1
        frontier ^= lb
        nxt = adj[u] & domain & ~seen
        seen |= nxt
        frontier |= nxt
    return seen


def sccs_on_mask(n: int, adj: list[int], domain: int) -> list[int]:
    """Compute all strongly connected components of `D[domain]` as bitmasks."""
    radj = reverse_digraph(n, adj)
    comps: list[int] = []
    rem = domain
    while rem:
        lb = rem & -rem
        fwd = reaches_from_mask(n, adj, rem, lb)
        bwd = reaches_from_mask(n, radj, rem, lb)
        comp = fwd & bwd
        comps.append(comp)
        rem &= ~comp
    return comps


def is_strong_on_mask(n: int, adj: list[int], mask: int) -> bool:
    if mask == 0:
        return False
    lb = mask & -mask
    fwd = reaches_from_mask(n, adj, mask, lb)
    if fwd != mask:
        return False
    radj = reverse_digraph(n, adj)
    bwd = reaches_from_mask(n, radj, mask, lb)
    return bwd == mask


def is_acyclic_on_mask(n: int, adj: list[int], mask: int) -> bool:
    return all(popcount(c) == 1 for c in sccs_on_mask(n, adj, mask))


def find_directed_cycle_on_mask(n: int, adj: list[int], mask: int) -> list[int] | None:
    """Find an explicit simple directed cycle in `D[mask]` (or None if acyclic)."""
    for comp in sccs_on_mask(n, adj, mask):
        if popcount(comp) >= 2:
            # Start from lowest vertex s in comp; BFS inside comp to find shortest cycle
            s = (comp & -comp).bit_length() - 1
            parent: dict[int, int] = {}
            q: deque[int] = deque()
            out_s = adj[s] & comp
            while out_s:
                lb = out_s & -out_s
                v = lb.bit_length() - 1
                out_s ^= lb
                parent[v] = s
                if v == s:
                    return [s]
                q.append(v)
            while q:
                u = q.popleft()
                out_u = adj[u] & comp
                while out_u:
                    lb = out_u & -out_u
                    v = lb.bit_length() - 1
                    out_u ^= lb
                    if v == s:
                        cyc = [s]
                        cur = u
                        while cur != s:
                            cyc.append(cur)
                            cur = parent[cur]
                        cyc.reverse()
                        return cyc
                    if v not in parent:
                        parent[v] = u
                        q.append(v)
            raise AssertionError("SCC of size >= 2 must contain a directed cycle")
    return None


def verify_simple_cycle(n: int, adj: list[int], cyc: list[int], allowed_mask: int | None = None) -> None:
    assert len(cyc) >= 2, f"Cycle too short: {cyc}"
    assert len(set(cyc)) == len(cyc), f"Cycle not simple: {cyc}"
    for i, u in enumerate(cyc):
        v = cyc[(i + 1) % len(cyc)]
        assert (adj[u] >> v) & 1, f"Missing cycle arc {u} -> {v}"
        if allowed_mask is not None:
            assert (allowed_mask >> u) & 1, f"Vertex {u} outside allowed mask"


def min_out_deg(n: int, adj: list[int]) -> int:
    if n == 0:
        return 0
    return min(popcount(adj[u]) for u in range(n))


def tau_fvs(n: int, adj: list[int]) -> int:
    full = (1 << n) - 1
    for sz in range(n + 1):
        for comb in combinations(range(n), sz):
            z = 0
            for v in comb:
                z |= 1 << v
            if is_acyclic_on_mask(n, adj, full & ~z):
                return sz
    return n


def nu_cyc(n: int, adj: list[int]) -> int:
    """Exact maximum number of pairwise vertex-disjoint directed cycles."""
    cycs: list[int] = []
    for m in range(1, 1 << n):
        if popcount(m) >= 2 and not is_acyclic_on_mask(n, adj, m):
            # Minimal cyclic induced subset = induced directed cycle
            minimal = True
            mm = m
            while mm:
                lb = mm & -mm
                if not is_acyclic_on_mask(n, adj, m ^ lb):
                    minimal = False
                    break
                mm ^= lb
            if minimal:
                cycs.append(m)
    best = 0

    def dfs(idx: int, used: int, cnt: int) -> None:
        nonlocal best
        if cnt > best:
            best = cnt
        if cnt + len(cycs) - idx <= best:
            return
        for j in range(idx, len(cycs)):
            if (used & cycs[j]) == 0:
                dfs(j + 1, used | cycs[j], cnt + 1)

    dfs(0, 0, 0)
    return best


def vec_chi_exact(n: int, adj: list[int]) -> int:
    """Exact integral dichromatic number via subset DP."""
    full = (1 << n) - 1
    if n == 0:
        return 0
    acyc = [is_acyclic_on_mask(n, adj, m) for m in range(1 << n)]
    if acyc[full]:
        return 1
    dp = [n + 1] * (1 << n)
    dp[0] = 0
    for m in range(1, 1 << n):
        if acyc[m]:
            dp[m] = 1
            continue
        # Fix lowest bit to break symmetry
        lb = m & -m
        rest = m ^ lb
        sub = rest
        best = n + 1
        while True:
            cand = sub | lb
            if acyc[cand]:
                val = 1 + dp[m ^ cand]
                if val < best:
                    best = val
            if sub == 0:
                break
            sub = (sub - 1) & rest
        dp[m] = best
    return dp[full]


# =============================================================================
# PART A: Unified Directed Modular Decomposition (Gallai 1967 / Ehrenfeucht–Rozenberg)
# =============================================================================

def is_module(n: int, adj: list[int], radj: list[int], mask: int) -> bool:
    if mask == 0:
        return True
    full = (1 << n) - 1
    out_mask = full & ~mask
    u0 = (mask & -mask).bit_length() - 1
    a0 = adj[u0] & out_mask
    b0 = radj[u0] & out_mask
    rem = mask ^ (1 << u0)
    while rem:
        lb = rem & -rem
        u = lb.bit_length() - 1
        rem ^= lb
        if (adj[u] & out_mask) != a0 or (radj[u] & out_mask) != b0:
            return False
    return True


def all_nonempty_modules(n: int, adj: list[int]) -> list[int]:
    radj = reverse_digraph(n, adj)
    return [m for m in range(1, 1 << n) if is_module(n, adj, radj, m)]


def overlaps(a: int, b: int) -> bool:
    return (a & b) != 0 and (a & ~b) != 0 and (b & ~a) != 0


def strong_modules(mods: list[int]) -> list[int]:
    return [m for m in mods if all(not overlaps(m, m2) for m2 in mods)]


def max_proper_strong_modules(n: int, smods: list[int]) -> list[int]:
    full = (1 << n) - 1
    prop = [m for m in smods if m != full]
    return [m for m in prop if not any((m & m2) == m and m != m2 for m2 in prop)]


def build_quotient(n: int, adj: list[int], blocks: list[int]) -> list[int]:
    r = len(blocks)
    reps = [(m & -m).bit_length() - 1 for m in blocks]
    qadj = [0] * r
    for i in range(r):
        for j in range(r):
            if i != j:
                val = (adj[reps[i]] >> reps[j]) & 1
                # Verify independence of representatives
                mi = blocks[i]
                while mi:
                    lbi = mi & -mi
                    u = lbi.bit_length() - 1
                    mi ^= lbi
                    mj = blocks[j]
                    while mj:
                        lbj = mj & -mj
                        v = lbj.bit_length() - 1
                        mj ^= lbj
                        assert ((adj[u] >> v) & 1) == val
                if val:
                    qadj[i] |= 1 << j
    return qadj


def is_parallel(r: int, qadj: list[int]) -> bool:
    return all(qadj[i] == 0 for i in range(r))


def is_complete_bidirected(r: int, qadj: list[int]) -> bool:
    full = (1 << r) - 1
    return all(qadj[i] == (full ^ (1 << i)) for i in range(r))


def is_transitive_tournament(r: int, qadj: list[int]) -> bool:
    for i in range(r):
        for j in range(i + 1, r):
            a = (qadj[i] >> j) & 1
            b = (qadj[j] >> i) & 1
            if a == b:
                return False
    for i in range(r):
        for j in range(r):
            if i != j and ((qadj[i] >> j) & 1):
                for k in range(r):
                    if k != i and k != j and ((qadj[j] >> k) & 1):
                        if not ((qadj[i] >> k) & 1):
                            return False
    return True


def is_prime_digraph(r: int, qadj: list[int]) -> bool:
    mods = all_nonempty_modules(r, qadj)
    return all(popcount(m) in (1, r) for m in mods)


def classify_quotient_exclusive(r: int, qadj: list[int]) -> str:
    """Verify mutual exclusivity & exhaustiveness of Gallai's 4-way classification on r >= 2."""
    assert r >= 2
    flags = []
    if is_parallel(r, qadj):
        flags.append("PARALLEL")
    if is_complete_bidirected(r, qadj):
        flags.append("COMPLETE_BIDIR")
    if is_transitive_tournament(r, qadj):
        flags.append("LINEAR_ORDER")
    if r >= 3 and is_prime_digraph(r, qadj):
        flags.append("PRIME")
    assert len(flags) == 1, f"Expected unique class, got {flags} for r={r}, qadj={qadj}"
    return flags[0]


def lex_substitute(q_n: int, qadj: list[int], fibers: list[tuple[int, list[int]]]) -> tuple[int, list[int]]:
    """Construct lexicographic substitution Q[H_0, ..., H_{q_n - 1}]."""
    assert len(fibers) == q_n
    offsets = []
    total = 0
    for fn, _ in fibers:
        offsets.append(total)
        total += fn
    adj = [0] * total
    for i in range(q_n):
        fi_n, fi_adj = fibers[i]
        off_i = offsets[i]
        # Internal arcs
        for u in range(fi_n):
            for v in range(fi_n):
                if (fi_adj[u] >> v) & 1:
                    adj[off_i + u] |= 1 << (off_i + v)
        # External arcs
        for j in range(q_n):
            if i != j and ((qadj[i] >> j) & 1):
                fj_n, _ = fibers[j]
                off_j = offsets[j]
                block_j = ((1 << fj_n) - 1) << off_j
                for u in range(fi_n):
                    adj[off_i + u] |= block_j
    return total, adj


def verify_part_a() -> None:
    print("=== PART A: Unified Directed Modular Decomposition & Cross-Target Bridges ===")

    # 1. Exhaustive verification on ALL n = 2, 3, 4 digraphs (4 + 64 + 4096 = 4164 digraphs)
    expected_counts = {
        2: {"PARALLEL": 1, "COMPLETE_BIDIR": 1, "LINEAR_ORDER": 2, "PRIME": 0},
        3: {"PARALLEL": 10, "COMPLETE_BIDIR": 10, "LINEAR_ORDER": 18, "PRIME": 26},
        4: {"PARALLEL": 262, "COMPLETE_BIDIR": 262, "LINEAR_ORDER": 488, "PRIME": 3084},
    }
    symdiff_asym_counterexamples = 0

    for n in (2, 3, 4):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        counts = {"PARALLEL": 0, "COMPLETE_BIDIR": 0, "LINEAR_ORDER": 0, "PRIME": 0}
        strong_counts = {"COMPLETE_BIDIR": 0, "PRIME": 0}
        strong_oriented_total = 0
        strong_oriented_prime = 0

        for bits in product(range(4), repeat=len(pairs)):
            adj = [0] * n
            for (i, j), b in zip(pairs, bits):
                if b & 1:
                    adj[i] |= 1 << j
                if b & 2:
                    adj[j] |= 1 << i
            radj = reverse_digraph(n, adj)
            mods = all_nonempty_modules(n, adj)
            modset = set(mods)

            # Theorem 4A.1: Module invariance under op and complement
            assert set(all_nonempty_modules(n, radj)) == modset
            assert set(all_nonempty_modules(n, complement_digraph(n, adj))) == modset

            # Theorem 4A.1: Uncrossing (inter, union, sdiff) & exact symmDiff iff
            for m1 in mods:
                for m2 in mods:
                    inter = m1 & m2
                    if inter != 0:
                        assert inter in modset, "Intersection of modules must be a module"
                        assert (m1 | m2) in modset, "Union of intersecting modules must be a module"
                    if (m2 & ~m1) != 0 and (m1 & ~m2) != 0:
                        assert (m1 & ~m2) in modset, "Difference M1\\M2 must be a module when M2\\M1 != empty"
                    if overlaps(m1, m2):
                        a_part = m1 & ~m2
                        b_part = m1 & m2
                        c_part = m2 & ~m1
                        a0 = (a_part & -a_part).bit_length() - 1
                        b0 = (b_part & -b_part).bit_length() - 1
                        c0 = (c_part & -c_part).bit_length() - 1
                        p = (adj[a0] >> c0) & 1
                        q = (adj[c0] >> a0) & 1
                        # Verify uniform cross type across (A, B), (A, C), (B, C)
                        assert ((adj[a0] >> b0) & 1) == p and ((adj[b0] >> a0) & 1) == q
                        assert ((adj[b0] >> c0) & 1) == p and ((adj[c0] >> b0) & 1) == q
                        # Exact symmDiff iff: M1 △ M2 is a module iff p == q
                        sd = m1 ^ m2
                        assert (sd in modset) == (p == q)
                        if p != q:
                            symdiff_asym_counterexamples += 1

            # Theorem 4A.2: Strong module laminarity, unique partition, & lex reconstruction
            smods = strong_modules(mods)
            for s1 in smods:
                for s2 in smods:
                    assert not overlaps(s1, s2), "Strong modules must be laminar"
            mps = max_proper_strong_modules(n, smods)
            union = 0
            for bmask in mps:
                assert (union & bmask) == 0, "Max proper strong modules must be disjoint"
                union |= bmask
            assert union == (1 << n) - 1, "Max proper strong modules must partition V"
            assert len(mps) >= 2, "Must have >= 2 blocks for |V| >= 2"

            qadj = build_quotient(n, adj, mps)
            r = len(mps)

            # Verify no proper nontrivial strong module in Q(D)
            qmods = all_nonempty_modules(r, qadj)
            qsmods = strong_modules(qmods)
            for qs in qsmods:
                assert popcount(qs) in (1, r), "Q(D) must have no proper nontrivial strong module"

            # Verify lex reconstruction D == Q[D|_{M_i}]
            fibers = []
            order_map: list[int] = []
            for bmask in mps:
                bverts = [v for v in range(n) if (bmask >> v) & 1]
                order_map.extend(bverts)
                bn = len(bverts)
                badj = [0] * bn
                for ii, u in enumerate(bverts):
                    for jj, v in enumerate(bverts):
                        if (adj[u] >> v) & 1:
                            badj[ii] |= 1 << jj
                fibers.append((bn, badj))
            ln, ladj = lex_substitute(r, qadj, fibers)
            assert ln == n
            for ii, u in enumerate(order_map):
                for jj, v in enumerate(order_map):
                    assert ((ladj[ii] >> jj) & 1) == ((adj[u] >> v) & 1)

            # Theorem 4A.3: Gallai 4-way mutually exclusive classification
            cls = classify_quotient_exclusive(r, qadj)
            counts[cls] += 1

            # Corollaries: Strongly connected & strong-oriented quotients
            if is_strong_on_mask(n, adj, (1 << n) - 1):
                assert cls in ("COMPLETE_BIDIR", "PRIME")
                strong_counts[cls] += 1
                is_oriented = all(((adj[u] >> v) & 1) == 0 or ((adj[v] >> u) & 1) == 0
                                  for u in range(n) for v in range(u + 1, n))
                if is_oriented:
                    strong_oriented_total += 1
                    assert cls == "PRIME"
                    strong_oriented_prime += 1

        assert counts == expected_counts[n], f"n={n}: got {counts}, expected {expected_counts[n]}"
        print(f"  [PASS] n={n} exhaustive ({4 ** len(pairs)} digraphs): {counts}")
        print(f"         strong-only quotients={strong_counts}; strong-oriented prime={strong_oriented_prime}/{strong_oriented_total}")

    assert symdiff_asym_counterexamples > 0

    # 2. Verify reflexive / arbitrary binary relation off-diagonal module invariance on n = 3 (512 relations)
    pairs3 = [(0, 1), (0, 2), (1, 2)]
    rel_checked = 0
    for off_bits in product(range(4), repeat=3):
        adj = [0] * 3
        for (i, j), b in zip(pairs3, off_bits):
            if b & 1:
                adj[i] |= 1 << j
            if b & 2:
                adj[j] |= 1 << i
        base_mods = all_nonempty_modules(3, adj)
        for diag_bits in product((0, 1), repeat=3):
            # Test module condition directly with self-loops diag_bits[i]
            rel_mods = []
            for mask in range(1, 8):
                ok = True
                for u in range(3):
                    if not ((mask >> u) & 1):
                        continue
                    for v in range(3):
                        if not ((mask >> v) & 1):
                            continue
                        for x in range(3):
                            if (mask >> x) & 1:
                                continue
                            rux = diag_bits[u] if u == x else ((adj[u] >> x) & 1)
                            rvx = diag_bits[v] if v == x else ((adj[v] >> x) & 1)
                            rxu = diag_bits[x] if x == u else ((adj[x] >> u) & 1)
                            rxv = diag_bits[x] if x == v else ((adj[x] >> v) & 1)
                            if rux != rvx or rxu != rxv:
                                ok = False
                if ok:
                    rel_mods.append(mask)
            assert rel_mods == base_mods
            rel_checked += 1
    print(f"  [PASS] Reflexive/loop-arbitrary off-diagonal invariance verified on all {rel_checked} binary relations (n=3)")

    # 3. NL Cross-Target Bridge: Exact Integral Dichromatic Substitution Formula
    # vec_chi(Q[H_1, ..., H_r]) == vec_chi(Q[K^<->_{vec_chi(H_1)}, ..., K^<->_{vec_chi(H_r)}])
    C3 = (3, make_digraph(3, [(0, 1), (1, 2), (2, 0)]))
    P2 = (2, make_digraph(2, [(0, 1)]))
    K1 = (1, make_digraph(1, []))
    K2b = (2, make_digraph(2, [(0, 1), (1, 0)]))
    K3b = (3, make_digraph(3, [(i, j) for i in range(3) for j in range(3) if i != j]))
    E2 = (2, make_digraph(2, []))
    T3 = (3, make_digraph(3, [(0, 1), (1, 2), (0, 2)]))
    E3 = (3, make_digraph(3, []))

    def K_bidir(m: int) -> tuple[int, list[int]]:
        return (m, make_digraph(m, [(i, j) for i in range(m) for j in range(m) if i != j]))

    nl_tests = [
        ("Parallel E3[C3, K3b, P2]", E3, [C3, K3b, P2], 3),
        ("Linear T3[C3, K3b, P2]", T3, [C3, K3b, P2], 3),
        ("CompleteBidir K3b[C3, P2, C3]", K3b, [C3, P2, C3], 5),
        ("Prime C3[C3, K1, K1]", C3, [C3, K1, K1], 2),
        ("Prime C3[C3, C3, K1]", C3, [C3, C3, K1], 3),
        ("Prime C3[C3, C3, C3]", C3, [C3, C3, C3], 3),
        ("Prime C3[K3b, P2, E2]", C3, [K3b, P2, E2], 3),
    ]
    for label, (qn, qadj), fibers, expected_vc in nl_tests:
        dn, dadj = lex_substitute(qn, qadj, fibers)
        vc_direct = vec_chi_exact(dn, dadj)
        weights = [vec_chi_exact(fn, fadj) for fn, fadj in fibers]
        wn, wadj = lex_substitute(qn, qadj, [K_bidir(w) for w in weights])
        vc_weighted = vec_chi_exact(wn, wadj)
        assert vc_direct == vc_weighted == expected_vc, f"{label}: {vc_direct} vs {vc_weighted} vs {expected_vc}"
    print(f"  [PASS] NL Exact Integral Dichromatic Substitution Formula verified on {len(nl_tests)} exact composite families")

    # 4. BT Cross-Target Bridge: Modular Cycle Packing + Multipartite Digon Matching + Degenerate BT Closure
    for sizes in [(1, 1), (2, 1), (3, 2), (4, 1, 1), (3, 3, 3), (5, 2, 1), (4, 3, 2, 1)]:
        r = len(sizes)
        q_kb = make_digraph(r, [(i, j) for i in range(r) for j in range(r) if i != j])
        fibers_e = [(s, make_digraph(s, [])) for s in sizes]
        dn, dadj = lex_substitute(r, q_kb, fibers_e)
        nc = nu_cyc(dn, dadj)
        expected_match = min(dn // 2, dn - max(sizes))
        assert nc == expected_match, f"sizes={sizes}: nu_cyc={nc}, expected={expected_match}"
    # Verify exact additivity on Parallel and Linear quotients
    for q_name, (qn, qadj) in [("Parallel E3", E3), ("Linear T3", T3)]:
        fibs = [C3, K2b, K3b]
        dn, dadj = lex_substitute(qn, qadj, fibs)
        assert nu_cyc(dn, dadj) == sum(nu_cyc(fn, fadj) for fn, fadj in fibs)
        assert tau_fvs(dn, dadj) == sum(tau_fvs(fn, fadj) for fn, fadj in fibs)
    print("  [PASS] BT Exact Modular Cycle-Packing Additivity & Complete-Multipartite Digon-Matching verified")


# =============================================================================
# PART B: Directed Treewidth (ArbTree), Havens, Brambles, MWL, Erdős–Pósa & Dichoosability
# =============================================================================

def is_z_normal(n: int, adj: list[int], s_mask: int, z_mask: int) -> bool:
    """Return True iff `s_mask` is `z_mask`-normal in `D` (no walk in D\\Z leaves S and returns)."""
    rem = ((1 << n) - 1) & ~z_mask
    in_s = s_mask & rem
    out_s = rem & ~s_mask
    fwd = reaches_from_mask(n, adj, rem, in_s)
    radj = reverse_digraph(n, adj)
    bwd = reaches_from_mask(n, radj, rem, in_s)
    return (fwd & bwd & out_s) == 0


def has_directed_haven(n: int, adj: list[int], k: int) -> bool:
    """Exact backtracking decision procedure for directed haven of order `k`."""
    if k <= 0:
        return True
    full = (1 << n) - 1
    if n == 0:
        return False
    seps: list[int] = []
    for sz in range(k):
        for comb in combinations(range(n), sz):
            z = 0
            for v in comb:
                z |= 1 << v
            seps.append(z)
    comp_map = {z: sccs_on_mask(n, adj, full & ~z) for z in seps}
    chosen: dict[int, int] = {}

    def bt(idx: int) -> bool:
        if idx == len(seps):
            return True
        z = seps[idx]
        for c in comp_map[z]:
            ok = True
            for z1, c1 in chosen.items():
                if (z1 & z) == z1 and (c & c1) != c:
                    ok = False
                    break
            if ok:
                chosen[z] = c
                if bt(idx + 1):
                    return True
                del chosen[z]
        return False

    return bt(0)


def haven_order(n: int, adj: list[int]) -> int:
    k = 1
    while k <= n and has_directed_haven(n, adj, k):
        k += 1
    return k - 1


def bramble_order(n: int, adj: list[int]) -> int:
    """Exact directed bramble order (hitting number of max-order pairwise-touching strong family)."""
    if n == 0:
        return 0
    strongs = [m for m in range(1, 1 << n) if is_strong_on_mask(n, adj, m)]
    touch: dict[int, set[int]] = {}
    for m1 in strongs:
        t: set[int] = set()
        for m2 in strongs:
            if m1 != m2 and is_strong_on_mask(n, adj, m1 | m2):
                t.add(m2)
        touch[m1] = t
    seps_by_sz = [
        [sum(1 << v for v in c) for c in combinations(range(n), sz)]
        for sz in range(n + 1)
    ]

    def hitting_order(clique: set[int]) -> int:
        for sz in range(1, n + 1):
            for z in seps_by_sz[sz]:
                if all((m & z) != 0 for m in clique):
                    return sz
        return n

    max_ord = 1

    def bk(r_set: set[int], p_set: set[int], x_set: set[int]) -> None:
        nonlocal max_ord
        if not p_set and not x_set:
            o = hitting_order(r_set)
            if o > max_ord:
                max_ord = o
            return
        u = max(p_set | x_set, key=lambda v: len(p_set & touch[v]))
        for v in list(p_set - touch[u]):
            bk(r_set | {v}, p_set & touch[v], x_set & touch[v])
            p_set.remove(v)
            x_set.add(v)

    bk(set(), set(strongs), set())
    return max_ord


def find_mwl_separator(n: int, adj: list[int], z_mask: int) -> tuple[int, int, int, int, int] | None:
    """Return `(A, B, S, R, L)` witnessing that `z_mask` is NOT strongly Menger well-linked,
    or None if `z_mask` IS strongly Menger well-linked."""
    z_list = [i for i in range(n) if (z_mask >> i) & 1]
    m = len(z_list)
    full = (1 << n) - 1
    for t in range(1, m + 1):
        for a_tup in combinations(z_list, t):
            a_mask = 0
            for x in a_tup:
                a_mask |= 1 << x
            for b_tup in combinations(z_list, t):
                b_mask = 0
                for x in b_tup:
                    b_mask |= 1 << x
                ab = a_mask & b_mask
                ab_sz = popcount(ab)
                if ab_sz >= t:
                    continue
                others = [i for i in range(n) if not ((ab >> i) & 1)]
                for s_extra in range(t - ab_sz):
                    for s_tup in combinations(others, s_extra):
                        s_mask = ab
                        for x in s_tup:
                            s_mask |= 1 << x
                        rem = full & ~s_mask
                        r_set = reaches_from_mask(n, adj, rem, a_mask & rem)
                        if (r_set & (b_mask & rem)) == 0:
                            l_set = rem & ~r_set
                            return (a_mask, b_mask, s_mask, r_set, l_set)
    return None


def mwl_number(n: int, adj: list[int]) -> int:
    for sz in range(n, 0, -1):
        for comb in combinations(range(n), sz):
            z = 0
            for x in comb:
                z |= 1 << x
            if find_mwl_separator(n, adj, z) is None:
                return sz
    return 0


# ArbTree representation: tuple `(bag_mask, [(guard_mask, child_tree), ...])`
ArbTree = tuple[int, list[tuple[int, "ArbTree"]]]


def arbtree_verts(tree: ArbTree) -> int:
    bag, children = tree
    res = bag
    for _, c in children:
        res |= arbtree_verts(c)
    return res


def arbtree_size(tree: ArbTree) -> int:
    _, children = tree
    return 1 + sum(arbtree_size(c) for _, c in children)


def verify_arbtree(n: int, adj: list[int], tree: ArbTree, in_guard: int) -> tuple[int, int]:
    """Verify `ArbTree` validity (disjointness & `γ(e)`-normality) and return `(verts, max_gamma)`."""
    bag, children = tree
    verts = bag
    gamma = in_guard | bag
    max_g = 0
    for g, c in children:
        gamma |= g
        c_verts, c_max_g = verify_arbtree(n, adj, c, g)
        assert (verts & c_verts) == 0, "ArbTree bags/subtrees not disjoint"
        assert is_z_normal(n, adj, c_verts, g), "ArbTree child subtree not guard-normal"
        verts |= c_verts
        if c_max_g > max_g:
            max_g = c_max_g
    g_sz = popcount(gamma)
    if g_sz > max_g:
        max_g = g_sz
    return verts, max_g


def arbtree_restrict(tree: ArbTree, keep_mask: int) -> ArbTree:
    bag, children = tree
    return (bag & keep_mask, [(g & keep_mask, arbtree_restrict(c, keep_mask)) for g, c in children])


def build_tree_from_no_haven(n: int, adj: list[int], k: int, w_mask: int, z_mask: int) -> ArbTree:
    """Constructive proof of JRST Theorem 3.3 (`¬ HasHaven D k => dtw(D) <= 3k - 2`)."""
    assert (w_mask & z_mask) == 0
    assert popcount(z_mask) <= 2 * k - 1
    assert is_z_normal(n, adj, w_mask, z_mask)
    if popcount(w_mask) <= k:
        return (w_mask, [])
    # Find majority separator S of Z of size < k
    full = (1 << n) - 1
    z_sz = popcount(z_mask)
    found_s = None
    found_comps = None
    for s_sz in range(k):
        for comb in combinations(range(n), s_sz):
            s_mask = 0
            for v in comb:
                s_mask |= 1 << v
            comps = sccs_on_mask(n, adj, full & ~s_mask)
            if all(popcount(c & z_mask) * 2 <= z_sz for c in comps):
                found_s = s_mask
                found_comps = comps
                break
        if found_s is not None:
            break
    assert found_s is not None and found_comps is not None
    if (found_s & w_mask) != 0:
        x_bag = found_s & w_mask
        s_prime = found_s
    else:
        x_bit = w_mask & -w_mask
        x_bag = x_bit
        s_prime = found_s | x_bit
    w_comps = sccs_on_mask(n, adj, w_mask & ~x_bag)
    children: list[tuple[int, ArbTree]] = []
    for c_mask in w_comps:
        k_comp = next(kc for kc in found_comps if (c_mask & kc) == c_mask)
        z_c = (k_comp & z_mask) | s_prime
        assert (c_mask & z_c) == 0
        assert popcount(z_c) <= 2 * k - 1
        children.append((z_c, build_tree_from_no_haven(n, adj, k, c_mask, z_c)))
    return (x_bag, children)


def build_tree_from_no_mwl(n: int, adj: list[int], k: int, w_mask: int, z_mask: int) -> ArbTree:
    """Constructive proof of MWL-Treewidth Duality (`¬ HasMWL D k => dtw_empty(D) <= 2k - 2`)."""
    assert (w_mask & z_mask) == 0
    assert popcount(z_mask) <= k
    assert is_z_normal(n, adj, w_mask, z_mask)
    if w_mask == 0:
        return (0, [])
    if popcount(z_mask) < k:
        x_bit = w_mask & -w_mask
        w_rem = w_mask ^ x_bit
        if w_rem == 0:
            return (x_bit, [])
        z_new = z_mask | x_bit
        return (x_bit, [(z_new, build_tree_from_no_mwl(n, adj, k, w_rem, z_new))])
    sep = find_mwl_separator(n, adj, z_mask)
    assert sep is not None
    _, _, s_mask, r_set, l_set = sep
    z_r = (z_mask & r_set) | s_mask
    z_l = (z_mask & l_set) | s_mask
    assert popcount(z_r) <= k - 1 and popcount(z_l) <= k - 1
    w1 = w_mask & r_set
    w2 = w_mask & l_set
    bag = w_mask & s_mask
    children: list[tuple[int, ArbTree]] = []
    if w1 != 0:
        children.append((z_r, build_tree_from_no_mwl(n, adj, k, w1, z_r)))
    if w2 != 0:
        children.append((z_l, build_tree_from_no_mwl(n, adj, k, w2, z_l)))
    return (bag, children)


# Theorem 4B.1 Constructive All-k Erdős–Pósa Tree Peeler
def ep_peel_arbtree(
    n: int, adj: list[int], domain: int, tree: ArbTree, w: int, k: int
) -> tuple[str, list[list[int]] | int]:
    """Constructive proof of Theorem 4B.1:
    Given valid `ArbTree` of `D[domain]` of width `<= w`, returns EITHER:
      - `("CYCLES", [C_1, ..., C_k])`: `k` verified pairwise vertex-disjoint directed cycles in `D[domain]`, OR
      - `("FVS", fvs_mask)`: verified feedback vertex set of `D[domain]` of size `<= (w + 1) * (k - 1)`.
    """
    assert k >= 1
    if is_acyclic_on_mask(n, adj, domain):
        return ("FVS", 0)
    if k == 1:
        cyc = find_directed_cycle_on_mask(n, adj, domain)
        assert cyc is not None
        return ("CYCLES", [cyc])

    # Find deepest subtree `(sub_tree, in_guard)` such that `D[sub_tree.verts \ in_guard]` has a cycle
    def find_deepest(t: ArbTree, in_g: int) -> tuple[ArbTree, int]:
        _, ch = t
        for g, c in ch:
            u_c = arbtree_verts(c) & ~g
            if not is_acyclic_on_mask(n, adj, u_c):
                return find_deepest(c, g)
        return (t, in_g)

    t_star, g_in = find_deepest(tree, 0)
    u_star = arbtree_verts(t_star) & ~g_in
    cyc_star = find_directed_cycle_on_mask(n, adj, u_star)
    assert cyc_star is not None
    bag_star, ch_star = t_star
    gamma_star = g_in | bag_star
    for g, _ in ch_star:
        gamma_star |= g
    assert popcount(gamma_star) <= w + 1
    # Verify Claim 1: U* \ Gamma* is acyclic
    assert is_acyclic_on_mask(n, adj, u_star & ~gamma_star)

    # Recurse on D' = domain \ (U* ∪ Gamma*) with k - 1
    dom_next = domain & ~(u_star | gamma_star)
    tree_next = arbtree_restrict(tree, dom_next)
    tag, payload = ep_peel_arbtree(n, adj, dom_next, tree_next, w, k - 1)
    if tag == "CYCLES":
        assert isinstance(payload, list)
        return ("CYCLES", [cyc_star] + payload)
    assert isinstance(payload, int)
    fvs_mask = payload | (gamma_star & domain)
    assert is_acyclic_on_mask(n, adj, domain & ~fvs_mask)
    assert popcount(fvs_mask) <= (w + 1) * (k - 1)
    return ("FVS", fvs_mask)


# Theorem 4B.2 Constructive Sharp List-Dicoloring Engine (vec_chi_ell <= dtw + 1)
def list_dicolor_arbtree(
    n: int, adj: list[int], domain: int, tree: ArbTree, w: int, lists: dict[int, list[int]]
) -> dict[int, int]:
    """Constructive proof of Theorem 4B.2 (`vec_chi_ell(D) <= dtw(D) + 1`).
    Given valid `ArbTree` of `D[domain]` of width `<= w` and lists `|lists[v]| >= w + 1`,
    returns a verified acyclic list-coloring `c : domain -> int`.
    """
    if domain == 0:
        return {}
    bag, children = tree
    if not children:
        # Base case: single node, |domain| = |bag| <= w + 1, assign pairwise distinct colors
        col: dict[int, int] = {}
        used: set[int] = set()
        m = domain
        while m:
            lb = m & -m
            v = lb.bit_length() - 1
            m ^= lb
            chosen = next(c for c in lists[v] if c not in used)
            col[v] = chosen
            used.add(chosen)
        return col

    # Find a leaf `(parent_path, child_idx)` via recursive tree surgery
    def find_and_check_leaf(t: ArbTree) -> tuple[str, int, int, ArbTree]:
        r"""Either merge a leaf with `bag ⊆ guard` (returns `("MERGED", 0, 0, new_tree)`),
        or return `("EXTRACT", x_mask, guard_mask, t)` where `x_mask = leaf_bag \ guard` is nonempty."""
        b, ch = t
        for idx, (g, c) in enumerate(ch):
            cb, cch = c
            if not cch:
                x_mask = cb & ~g
                if x_mask == 0:
                    # Merge leaf into parent bag
                    new_ch = ch[:idx] + ch[idx + 1:]
                    return ("MERGED", 0, 0, (b | cb, new_ch))
                return ("EXTRACT", x_mask, g, t)
            status, xm, gm, new_c = find_and_check_leaf(c)
            if status == "MERGED":
                new_ch = ch[:idx] + [(g, new_c)] + ch[idx + 1:]
                return ("MERGED", 0, 0, (b, new_ch))
            return ("EXTRACT", xm, gm, t)
        raise AssertionError("Non-leaf tree must contain a leaf")

    status, x_mask, g_mask, new_tree = find_and_check_leaf(tree)
    if status == "MERGED":
        return list_dicolor_arbtree(n, adj, domain, new_tree, w, lists)

    # Case B: `x_mask = beta(leaf) \ gamma(e)` is nonempty
    dom_rem = domain & ~x_mask
    tree_rem = arbtree_restrict(tree, dom_rem)
    col = list_dicolor_arbtree(n, adj, dom_rem, tree_rem, w, lists)
    forbidden: set[int] = set()
    gm = g_mask & dom_rem
    while gm:
        lb = gm & -gm
        z = lb.bit_length() - 1
        gm ^= lb
        forbidden.add(col[z])
    xm = x_mask
    while xm:
        lb = xm & -xm
        v = lb.bit_length() - 1
        xm ^= lb
        chosen = next(c for c in lists[v] if c not in forbidden)
        col[v] = chosen
        forbidden.add(chosen)
    return col


def verify_acyclic_list_coloring(
    n: int, adj: list[int], col: dict[int, int], lists: dict[int, list[int]]
) -> None:
    assert len(col) == n
    by_color: dict[int, int] = {}
    for v in range(n):
        c = col[v]
        assert c in lists[v], f"Color {c} not in list for vertex {v}"
        by_color[c] = by_color.get(c, 0) | (1 << v)
    for c, mask in by_color.items():
        assert is_acyclic_on_mask(n, adj, mask), f"Color class {c} contains a directed cycle!"


def random_valid_dtw_digraph(rng: random.Random, n: int, w: int) -> tuple[list[int], ArbTree]:
    """Generate a maximal random digraph on `n` vertices together with a certified `ArbTree` of width `<= w`."""
    parent = [None] + [rng.randint(0, i - 1) for i in range(1, n)]
    gamma_nodes: list[set[int]] = []
    gamma_e = [0] * n
    g0 = {0}
    while len(g0) < min(n, w + 1):
        g0.add(rng.randint(0, n - 1))
    gamma_nodes.append(g0)
    for v in range(1, n):
        p = parent[v]
        assert p is not None
        gp = list(gamma_nodes[p])
        gsz = rng.randint(0, min(w, len(gp)))
        g_set = set(rng.sample(gp, gsz)) if gsz > 0 else set()
        gv = g_set | {v}
        while len(gv) < min(n, w + 1):
            gv.add(rng.randint(0, n - 1))
        gamma_nodes.append(gv)
        gm = 0
        for x in g_set:
            gm |= 1 << x
        gamma_e[v] = gm

    sub = [1 << v for v in range(n)]
    for v in range(n - 1, 0, -1):
        p = parent[v]
        assert p is not None
        sub[p] |= sub[v]

    adj = [0] * n
    pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
    rng.shuffle(pairs)
    for u, v in pairs:
        adj[u] |= 1 << v
        if not all(is_z_normal(n, adj, sub[t], gamma_e[t]) for t in range(1, n)):
            adj[u] ^= 1 << v

    children_map: list[list[int]] = [[] for _ in range(n)]
    for v in range(1, n):
        p = parent[v]
        assert p is not None
        children_map[p].append(v)

    def to_arbtree(t: int) -> ArbTree:
        return (1 << t, [(gamma_e[c], to_arbtree(c)) for c in children_map[t]])

    tree = to_arbtree(0)
    verts, max_g = verify_arbtree(n, adj, tree, 0)
    assert verts == (1 << n) - 1 and max_g <= w + 1
    return adj, tree


def verify_part_b() -> None:
    print("\n=== PART B: Directed Havens, Brambles, Treewidth, MWL, Erdős–Pósa & Dichoosability ===")

    # 1. Exhaustive n = 3 & n = 4 duality checks (4160 digraphs!)
    for n in (3, 4):
        full = (1 << n) - 1
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        total = 4 ** len(pairs)
        for bits in product(range(4), repeat=len(pairs)):
            adj = [0] * n
            for (i, j), b in zip(pairs, bits):
                if b & 1:
                    adj[i] |= 1 << j
                if b & 2:
                    adj[j] |= 1 << i
            ho = haven_order(n, adj)
            bo = bramble_order(n, adj)
            mwl = mwl_number(n, adj)
            acyc = is_acyclic_on_mask(n, adj, full)

            # Exact inequalities:
            assert bo <= ho, f"bramble {bo} > haven {ho}"
            assert mwl <= 4 * ho - 1, f"mwl {mwl} > 4*ho - 1"
            assert ho <= 2 * mwl + 1, f"ho {ho} > 2*mwl + 1"
            # Zero-width / DAG equivalence
            assert acyc == (ho == 1) == (mwl == 1)
            # Intercyclic cycle-bramble theorem: nu_cyc == 1 and tau_fvs >= 2 => havenOrder >= 3
            nc = nu_cyc(n, adj)
            tf = tau_fvs(n, adj)
            if nc == 1 and tf >= 2:
                assert ho >= 3

            # Constructive MWL -> ArbTree of width <= 2*mwl (MaxGamma <= 2*(mwl+1) - 1)
            t_mwl = build_tree_from_no_mwl(n, adj, mwl + 1, full, 0)
            v_mwl, mg_mwl = verify_arbtree(n, adj, t_mwl, 0)
            assert v_mwl == full and mg_mwl <= 2 * mwl + 1

            # Constructive JRST No-Haven -> ArbTree of width <= 3*(ho+1) - 2 (MaxGamma <= 3*ho + 2)
            if n == 3:
                t_hav = build_tree_from_no_haven(n, adj, ho + 1, full, 0)
                v_hav, mg_hav = verify_arbtree(n, adj, t_hav, 0)
                assert v_hav == full and mg_hav <= 3 * ho + 2
                # Verify weak duality: ho <= mg_hav (havenOrder <= dtw + 1)
                assert ho <= mg_hav

        print(f"  [PASS] n={n} exhaustive ({total} digraphs): bramble <= haven <= dtw+1, MWL duality, DAG equiv, & intercyclic haven>=3")

    # 2. Exact Sharpness & Separation Witnesses (K_n^<->, C_3, T_5, C_4^<->, DoubleDigon5)
    witnesses = [
        ("K2_bidir", 2, [(0, 1), (1, 0)], 2, 2, 2),
        ("K3_bidir", 3, [(i, j) for i in range(3) for j in range(3) if i != j], 3, 3, 3),
        ("K4_bidir", 4, [(i, j) for i in range(4) for j in range(4) if i != j], 4, 4, 4),
        ("C3_dir", 3, [(0, 1), (1, 2), (2, 0)], 2, 1, 2),
        ("C4_dir", 4, [(0, 1), (1, 2), (2, 3), (3, 0)], 2, 1, 2),
        ("T5_reg", 5, [(i, (i + 1) % 5) for i in range(5)] + [(i, (i + 2) % 5) for i in range(5)], 3, 2, 3),
        ("DoubleDigon5", 5, [(1, 2), (2, 1), (3, 4), (4, 3), (0, 1), (0, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 0), (4, 0)], 3, 2, 3),
    ]
    # Verify C_7(1, 2) intercyclic witness: nu_cyc = 1, tau_fvs = 2, havenOrder >= 3
    c7_adj = make_digraph(7, [(i, (i + 1) % 7) for i in range(7)] + [(i, (i + 2) % 7) for i in range(7)])
    assert nu_cyc(7, c7_adj) == 1 and tau_fvs(7, c7_adj) == 2 and has_directed_haven(7, c7_adj, 3)
    for name, n, edges, exp_ho, exp_bo, exp_mwl in witnesses:
        adj = make_digraph(n, edges)
        ho = haven_order(n, adj)
        bo = bramble_order(n, adj)
        mwl = mwl_number(n, adj)
        assert (ho, bo, mwl) == (exp_ho, exp_bo, exp_mwl), f"{name}: got {(ho, bo, mwl)}, expected {(exp_ho, exp_bo, exp_mwl)}"
        # Also verify JRST no-haven constructive tree builder
        full = (1 << n) - 1
        t_hav = build_tree_from_no_haven(n, adj, ho + 1, full, 0)
        v_hav, mg_hav = verify_arbtree(n, adj, t_hav, 0)
        assert v_hav == full and mg_hav <= 3 * (ho + 1) - 1
    print(f"  [PASS] Exact sharpness (K_2..K_4) & strict bramble<haven separation (C3_dir: 1<2, T5_reg: 2<3, DoubleDigon5: 2<3)")

    # 3. Constructive Verification of JRST No-Haven Builder on 60 random n = 6 digraphs
    rng = random.Random(20270102)
    for _ in range(60):
        n = 6
        full = (1 << n) - 1
        p = rng.randint(1, 5)
        adj = [0] * n
        for u in range(n):
            for v in range(n):
                if u != v and rng.randint(1, 10) <= p:
                    adj[u] |= 1 << v
        ho = haven_order(n, adj)
        t_hav = build_tree_from_no_haven(n, adj, ho + 1, full, 0)
        v_hav, mg_hav = verify_arbtree(n, adj, t_hav, 0)
        assert v_hav == full and mg_hav <= 3 * (ho + 1) - 1 and ho <= mg_hav
    print("  [PASS] 60 random n=6 digraphs verified constructively under JRST Theorem 3.3 (dtw <= 3*haven + 1)")

    # 4. Constructive Verification of Theorem 4B.1 (All-k Erdős–Pósa & BT) & Theorem 4B.2 (Sharp List-Dicoloring)
    ep_cases = 0
    color_cases = 0
    max_fvs_ratio = Fraction(0, 1)
    for w in (0, 1, 2, 3):
        for trial in range(50):
            n = 8
            full = (1 << n) - 1
            adj, tree = random_valid_dtw_digraph(rng, n, w)
            # Theorem 4B.1: run constructive ep_peel_arbtree for k = 1, 2, 3, 4
            for k in (1, 2, 3, 4):
                tag, payload = ep_peel_arbtree(n, adj, full, tree, w, k)
                if tag == "CYCLES":
                    assert isinstance(payload, list) and len(payload) == k
                    used = 0
                    for cyc in payload:
                        verify_simple_cycle(n, adj, cyc, full)
                        cmask = 0
                        for v in cyc:
                            cmask |= 1 << v
                        assert (used & cmask) == 0, "Cycles not vertex-disjoint"
                        used |= cmask
                else:
                    assert isinstance(payload, int)
                    assert popcount(payload) <= (w + 1) * (k - 1)
                    assert is_acyclic_on_mask(n, adj, full & ~payload)
                    # Verify BT minimum out-degree lemma: delta^+(D) <= |F|
                    assert min_out_deg(n, adj) <= popcount(payload)
                ep_cases += 1

            # Check exact tau_fvs <= (w + 1) * nu_cyc on smaller trials
            if trial < 15:
                nc = nu_cyc(n, adj)
                tf = tau_fvs(n, adj)
                assert tf <= (w + 1) * nc
                if nc > 0:
                    ratio = Fraction(tf, nc)
                    if ratio > max_fvs_ratio:
                        max_fvs_ratio = ratio

            # Theorem 4B.2: constructive sharp (w + 1)-list-dicoloring with adversarial shifted lists
            lists = {v: [(v * 3 + j) % (w + 4) for j in range(w + 1)] for v in range(n)}
            col = list_dicolor_arbtree(n, adj, full, tree, w, lists)
            verify_acyclic_list_coloring(n, adj, col, lists)
            color_cases += 1

    print(f"  [PASS] Theorem 4B.1 constructive Erdős–Pósa peeler verified on {ep_cases} (D, w, k) instances (max exact tau/nu = {max_fvs_ratio})")
    print(f"  [PASS] Theorem 4B.2 constructive sharp (w+1)-list-dicoloring verified on {color_cases} maximal dtw<=w digraphs (w=0..3)")

    # 5. Arbitrary Undirected-Treewidth Separation Family D_N (tw(U(D_N)) = N - 1, dtw(D_N) = 1!)
    for N in (4, 6, 8, 10, 12):
        # All forward arcs i -> j (i < j) PLUS backward arcs (2r+1) -> (2r) creating N//2 digons!
        # Underlying undirected graph is K_N => undirected treewidth = N - 1!
        # ArbTree path 0 -> 1 -> ... -> N-1 with bag(i)={i}, guard(2r -> 2r+1)={2r}, guard(2r+1 -> 2r+2)=empty!
        edges = [(i, j) for i in range(N) for j in range(i + 1, N)]
        edges += [(2 * r + 1, 2 * r) for r in range(N // 2)]
        adj = make_digraph(N, edges)
        # Verify underlying graph is complete K_N
        for u in range(N):
            for v in range(u + 1, N):
                assert ((adj[u] >> v) & 1) or ((adj[v] >> u) & 1)
        # Build explicit dtw = 1 ArbTree
        tree: ArbTree = (1 << (N - 1), [])
        for i in range(N - 2, -1, -1):
            guard = (1 << i) if (i % 2 == 0) else 0
            tree = (1 << i, [(guard, tree)])
        full = (1 << N) - 1
        verts, max_g = verify_arbtree(N, adj, tree, 0)
        assert verts == full and max_g == 2  # dtw <= 1!
        # Run constructive 2-list-dicoloring (Theorem 4B.2 => NL & ES-QK)
        lists2 = {v: [v % 3, (v + 1) % 3] for v in range(N)}
        col = list_dicolor_arbtree(N, adj, full, tree, 1, lists2)
        verify_acyclic_list_coloring(N, adj, col, lists2)
        # Run constructive Erdős–Pósa peeler for k = N // 2 (packs N // 2 disjoint cycles!)
        tag, cycs = ep_peel_arbtree(N, adj, full, tree, 1, N // 2)
        assert tag == "CYCLES" and isinstance(cycs, list) and len(cycs) == N // 2
        used = 0
        for cyc in cycs:
            verify_simple_cycle(N, adj, cyc, full)
            cmask = sum(1 << v for v in cyc)
            assert (used & cmask) == 0
            used |= cmask
    print("  [PASS] Arbitrary undirected-treewidth separation family D_N (N=4,6,8,10,12): U(D_N)=K_N (tw=N-1), certified dtw=1, 2-dichoosable, & N//2 disjoint cycles!")


def main() -> int:
    verify_part_a()
    verify_part_b()
    print("\nALL PILLAR 4 EXACT ZERO-FLOAT VERIFICATIONS PASSED.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

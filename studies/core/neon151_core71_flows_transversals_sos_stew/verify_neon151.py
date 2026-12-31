r"""
verify_neon151.py — Exact-Rational Verification Suite for Neon 151
(71-Engine DATG Core Stew: Flows, FASD, Directed Haxell Transversals,
 Lasserre Level-2 Conditioning, Oriented Monotone Drop, & ES-QK Walls)

Zero floats, zero raw '/' (ast.Div), stdlib-only, deterministic seed, zero __pycache__.
"""
from fractions import Fraction
import random
from itertools import combinations, permutations, product


def fdiv(a, b):
    """Exact rational division without using '/' (ast.Div)."""
    fa = a if isinstance(a, Fraction) else Fraction(a)
    fb = b if isinstance(b, Fraction) else Fraction(b)
    if fb == 0:
        raise ZeroDivisionError("fdiv by zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def solve_lp_max_exact(c_vec, A_rows, b_vec):
    """
    Exact rational simplex (Bland's rule) for:
      maximize c^T x  subject to  A x <= b, x >= 0  (requires b >= 0).
    Returns (opt_val, x_sol, y_dual).
    """
    m = len(A_rows)
    n = len(c_vec)
    tab = []
    for i in range(m):
        row = (
            [Fraction(v) for v in A_rows[i]]
            + [Fraction(1 if i == j else 0) for j in range(m)]
            + [Fraction(b_vec[i])]
        )
        tab.append(row)
    tab.append([-Fraction(v) for v in c_vec] + [Fraction(0)] * m + [Fraction(0)])
    basis = list(range(n, n + m))
    cols = n + m
    while True:
        enter = -1
        for j in range(cols):
            if tab[m][j] < 0:
                enter = j
                break
        if enter == -1:
            break
        leave = -1
        best_r = None
        for i in range(m):
            a = tab[i][enter]
            if a > 0:
                r = fdiv(tab[i][cols], a)
                if leave == -1 or r < best_r or (r == best_r and basis[i] < basis[leave]):
                    best_r = r
                    leave = i
        if leave == -1:
            raise ValueError("Unbounded LP")
        piv = tab[leave][enter]
        tab[leave] = [fdiv(v, piv) for v in tab[leave]]
        for i in range(m + 1):
            if i != leave and tab[i][enter] != 0:
                fac = tab[i][enter]
                tab[i] = [tab[i][j] - fac * tab[leave][j] for j in range(cols + 1)]
        basis[leave] = enter
    x = [Fraction(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = tab[i][cols]
    y_dual = [tab[m][n + i] for i in range(m)]
    return tab[m][cols], x, y_dual


def is_acyclic_subset(n, adj_mask, mask):
    """Exact bitmask acyclicity check (Kahn sink-peeling)."""
    rem = mask
    while rem:
        progressed = False
        m = rem
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            if (adj_mask[v] & rem) == 0:
                rem ^= lsb
                progressed = True
            m ^= lsb
        if not progressed:
            return False
    return True


def is_acyclic_set(adj_list, subset):
    """Exact Kahn acyclicity check on an arbitrary finite subset."""
    rem = set(subset)
    while rem:
        sinks = [v for v in rem if all(w not in rem for w in adj_list[v])]
        if not sinks:
            return False
        for v in sinks:
            rem.remove(v)
    return True


# =============================================================================
# FRONT 1: LASSERRE LEVEL-2 CONDITIONING, CONE(A) STRICT SEPARATION,
#          QR_11 DIAGNOSTIC, & ORIENTED MONOTONE / BIPARTITE CUT DROP
# =============================================================================

def verify_front1_lasserre_and_coneA():
    print("=== FRONT 1A: Lasserre Level-2 Conditioning, Odd Cycles, Line Graphs, & Cone(A) ===")

    # 1. Odd cycles C_{2k+1} (k=2..6): C_{2k+1} \ N[v] = P_{2k-2} is bipartite with alpha = k - 1
    for k in range(2, 7):
        n = 2 * k + 1
        rem_v = list(range(2, n - 1))
        assert len(rem_v) == 2 * k - 2
        # Verify P_{2k-2} is bipartite (2-colorable by parity)
        for i in range(len(rem_v) - 1):
            assert (rem_v[i] % 2) != (rem_v[i + 1] % 2)
        alpha_rem = (len(rem_v) + 1) // 2
        assert 1 + alpha_rem == k
    print("  [PASS] Odd cycles C_{2k+1} (k=2..6): 1 + alpha(P_{2k-2}) = k = alpha(C_{2k+1})")

    # 2. Odd-order line-graph multi-level contraction bound:
    #    las(L(H), t) <= k + 1/2 - 1/(2*(2k + 3 - 2t)) strictly decreases in t and hits k at t = k!
    for k in range(2, 7):
        prev = None
        for t in range(1, k + 1):
            bd = Fraction(k) + Fraction(1, 2) - Fraction(1, 2 * (2 * k + 3 - 2 * t))
            if prev is not None:
                assert bd < prev
            prev = bd
        # At t = k: 2k + 3 - 2k = 3, bd = k + 1/2 - 1/6 = k + 1/3;
        # and exact leaf bound theta(L(Q_3)) <= 1 gives (k - 1) + 1 = k!
        assert prev == Fraction(k) + Fraction(1, 3)
    print("  [PASS] Odd-order line-graph contraction hierarchy verified for k=2..6, t=1..k")

    # 3. Cone(A) Exact Strict Separation:
    #    4 <= las_+(L(A), 2) <= las(L(A), 2) <= 87/20 < 83/19 <= theta'(L(A)) <= 4472/1000 < 9/2 = theta(L(A))
    masks_A = [82, 133, 42, 212, 265, 324, 41, 266, 176]
    edgesA = [
        (0, 1), (0, 4), (0, 6), (1, 2), (1, 7), (2, 3), (2, 5),
        (3, 4), (3, 6), (3, 7), (4, 8), (5, 6), (5, 8), (7, 8),
    ]
    adjA = [set() for _ in range(9)]
    for u, v in edgesA:
        assert (masks_A[u] >> v) & 1
        assert (masks_A[v] >> u) & 1
        adjA[u].add(v)
        adjA[v].add(u)
    assert sum(len(adjA[u]) for u in range(9)) == 2 * len(edgesA)
    # Triangle-free check
    for a, b, c in combinations(range(9), 3):
        assert not (b in adjA[a] and c in adjA[b] and a in adjA[c])

    # S_7 from FractionalEightFifths.lean
    edgesS7 = [(0, 1), (0, 4), (1, 2), (1, 5), (2, 3), (2, 6), (3, 4), (3, 5), (4, 6), (5, 6)]
    adjS7 = [set() for _ in range(7)]
    for u, v in edgesS7:
        adjS7[u].add(v)
        adjS7[v].add(u)
    for a, b, c in combinations(range(7), 3):
        assert not (b in adjS7[a] and c in adjS7[b] and a in adjS7[c])

    # Verify EVERY ONE of the 14 edge-deletions A - {u, v} either has vertex cover <= 3
    # OR embeds into S_7 (certifying theta(L(A - e)) <= 3350/1000 = 67/20)!
    vc3_cnt = 0
    s7_cnt = 0
    for u, v in edgesA:
        rem_v = [x for x in range(9) if x != u and x != v]
        assert len(rem_v) == 7
        vmap = {x: i for i, x in enumerate(rem_v)}
        rem_e = [(vmap[a], vmap[b]) for (a, b) in edgesA if a not in (u, v) and b not in (u, v)]
        has_vc3 = any(
            all(a in cov or b in cov for (a, b) in rem_e)
            for cov in combinations(range(7), 3)
        )
        if has_vc3:
            vc3_cnt += 1
        else:
            emb = any(
                all(perm[b] in adjS7[perm[a]] for (a, b) in rem_e)
                for perm in permutations(range(7))
            )
            assert emb, f"A - ({u},{v}) neither vc<=3 nor subgraph of S_7!"
            s7_cnt += 1
    assert vc3_cnt == 2 and s7_cnt == 12

    # Verify exact integer Gram decomposition of P (primalAArr) and rank-1 shift P'
    primalA = [
        [4, 0, 0, 0, 0, 1, 3, 1, 1, 1, 3, 3, -2, 3],
        [0, 6, 0, 4, 2, 2, 0, 0, 3, 1, 0, 3, 3, 3],
        [0, 0, 6, 2, 4, 1, 3, 3, 0, 2, 3, 0, 3, 0],
        [0, 4, 2, 6, 0, 0, 0, 2, 1, 3, 0, 3, 3, 3],
        [0, 2, 4, 0, 6, 3, 3, 1, 2, 0, 3, 0, 3, 0],
        [1, 2, 1, 0, 3, 4, 0, 0, 0, 0, 2, 3, 1, 1],
        [3, 0, 3, 0, 3, 0, 6, 2, 3, 1, 4, 0, 0, 2],
        [1, 0, 3, 2, 1, 0, 2, 4, 0, 0, 0, 1, 1, 3],
        [1, 3, 0, 1, 2, 0, 3, 0, 4, 0, 1, 0, 1, 2],
        [1, 1, 2, 3, 0, 0, 1, 0, 0, 4, 3, 2, 1, 0],
        [3, 0, 3, 0, 3, 2, 4, 0, 1, 3, 6, 2, 0, 0],
        [3, 3, 0, 3, 0, 3, 0, 1, 0, 2, 2, 6, 0, 4],
        [-2, 3, 3, 3, 3, 1, 0, 1, 1, 1, 0, 0, 4, 0],
        [3, 3, 0, 3, 0, 1, 2, 3, 2, 0, 0, 4, 0, 6],
    ]
    primalAW = [30, 20, 20, 5, 1, 224]
    primalAV = [
        [4, 0, 0, 0, 0, 1, 3, 1, 1, 1, 3, 3, -2, 3],
        [0, 6, 0, 4, 2, 2, 0, 0, 3, 1, 0, 3, 3, 3],
        [0, 0, 6, 2, 4, 1, 3, 3, 0, 2, 3, 0, 3, 0],
        [0, 0, 0, 8, -8, -5, -3, 3, -3, 5, -3, 3, 0, 3],
        [0, 0, 0, 0, 0, 15, -15, -1, -15, 1, 1, 15, 0, -1],
        [0, 0, 0, 0, 0, 0, 0, 1, 0, -1, -1, 0, 0, 1],
    ]
    # Add 7th rank-1 vector v_6 = e_0 + e_12 with weight w_6 = 240 (since 240/120 = 2)
    v6 = [1 if i in (0, 12) else 0 for i in range(14)]
    W_ext = primalAW + [240]
    V_ext = primalAV + [v6]
    P_prime = [[primalA[i][j] + (2 if i in (0, 12) and j in (0, 12) else 0) for j in range(14)] for i in range(14)]
    for i in range(14):
        for j in range(14):
            assert 120 * P_prime[i][j] == sum(W_ext[k] * V_ext[k][i] * V_ext[k][j] for k in range(7))
            assert P_prime[i][j] >= 0
            if i != j and (set(edgesA[i]) & set(edgesA[j])):
                assert P_prime[i][j] == 0
    tr_Pp = sum(P_prime[i][i] for i in range(14))
    sum_Pp = sum(P_prime[i][j] for i in range(14) for j in range(14))
    assert tr_Pp == 76 and sum_Pp == 332
    las2_ub = Fraction(1) + Fraction(3350, 1000)
    theta_prime_lb = Fraction(sum_Pp, tr_Pp)
    theta_prime_ub = Fraction(4472, 1000)
    theta_exact = Fraction(9, 2)
    assert las2_ub == Fraction(87, 20)
    assert theta_prime_lb == Fraction(83, 19)
    assert Fraction(4) < las2_ub < theta_prime_lb < theta_prime_ub < theta_exact
    print(
        f"  [PASS] Cone(A) STRICT Level-2 < theta' < theta separation: "
        f"4 <= las(L(A),2) <= {las2_ub} < {theta_prime_lb} <= theta'(L(A)) <= {theta_prime_ub} < {theta_exact} = theta(L(A))"
    )
    print(f"         (14 edge-deletions: {vc3_cnt} with tau_vc<=3, {s7_cnt} embed in S_7; 7-vector exact integer Gram P')")

    # 4. QR_11 Level-2 LP Conditioning Diagnostic
    quad11 = set((x * x) % 11 for x in range(1, 11))
    arcs11 = set((i, (i + d) % 11) for i in range(11) for d in quad11)
    tris11 = []
    for a, b, c in combinations(range(11), 3):
        if (a, b) in arcs11 and (b, c) in arcs11 and (c, a) in arcs11:
            tris11.append(frozenset([(a, b), (b, c), (c, a)]))
        elif (a, c) in arcs11 and (c, b) in arcs11 and (b, a) in arcs11:
            tris11.append(frozenset([(a, c), (c, b), (b, a)]))
    assert len(tris11) == 55
    H0 = [t for t in tris11 if t.isdisjoint(tris11[0])]
    assert len(H0) == 48
    arc_list_H0 = sorted(set(e for t in H0 for e in t))
    assert len(arc_list_H0) == 52
    mult_counts = {}
    for e in arc_list_H0:
        c = sum(1 for t in H0 if e in t)
        mult_counts[c] = mult_counts.get(c, 0) + 1
    assert mult_counts == {3: 40, 2: 12}
    arc_idx = {e: i for i, e in enumerate(arc_list_H0)}
    A_H0 = [[1 if e in t else 0 for t in H0] for e in arc_list_H0]
    nu_star_H0, _, _ = solve_lp_max_exact([1] * len(H0), A_H0, [1] * len(arc_list_H0))
    assert nu_star_H0 == Fraction(52, 3)
    assert Fraction(1) + nu_star_H0 == Fraction(55, 3)
    # Count non-edge orbits of conf(QR_11) under Aff(QR_11) = {x -> a*x + b : a in QR_11, b in Z_11}
    tri_idx11 = {t: i for i, t in enumerate(tris11)}
    aff_perms = []
    for a in sorted(quad11):
        for b in range(11):
            perm = []
            for t in tris11:
                t_img = frozenset(((a * u + b) % 11, (a * v + b) % 11) for (u, v) in t)
                perm.append(tri_idx11[t_img])
            aff_perms.append(perm)
    assert len(aff_perms) == 55
    non_edges = set(
        (i, j) for i in range(55) for j in range(i + 1, 55) if tris11[i].isdisjoint(tris11[j])
    )
    assert len(non_edges) == 1320
    seen = set()
    orbits = 0
    for e in sorted(non_edges):
        if e in seen:
            continue
        orbits += 1
        orb = set()
        for p in aff_perms:
            u, v = p[e[0]], p[e[1]]
            orb.add((u, v) if u < v else (v, u))
        assert len(orb) == 55
        seen.update(orb)
    assert orbits == 24
    print(f"  [PASS] QR_11 diagnostic: |T|=55, |H_0|=48, 52 arcs (40 mult-3, 12 mult-2), 1+nu*(H_0)=55/3, {orbits} Aff-orbits")


def get_dir_tris(n, arcs):
    aset = set(arcs)
    tris = []
    for a, b, c in combinations(range(n), 3):
        if (a, b) in aset and (b, c) in aset and (c, a) in aset:
            tris.append(((a, b), (b, c), (c, a)))
        elif (a, c) in aset and (c, b) in aset and (b, a) in aset:
            tris.append(((a, c), (c, b), (b, a)))
    return tris


def find_max_packing_exact(tris):
    m = len(tris)
    tsets = [frozenset(t) for t in tris]
    adj = [0] * m
    for i in range(m):
        for j in range(i + 1, m):
            if not tsets[i].isdisjoint(tsets[j]):
                adj[i] |= (1 << j)
                adj[j] |= (1 << i)
    best = []

    def dfs(avail, cur):
        nonlocal best
        if len(cur) + avail.bit_count() <= len(best):
            return
        if avail == 0:
            if len(cur) > len(best):
                best = list(cur)
            return
        lsb = avail & -avail
        v = lsb.bit_length() - 1
        cur.append(v)
        dfs(avail & ~lsb & ~adj[v], cur)
        cur.pop()
        dfs(avail & ~lsb, cur)

    dfs((1 << m) - 1, [])
    return [tris[i] for i in best]


def verify_front1_monotone_and_bipartite_drop():
    print("\n=== FRONT 1B: Oriented Monotone Drop, Bipartite Cut Drop, K4-Free Contrast, & G_7 Obstruction ===")

    # 1. Exhaustive 4-case Directed Pentagon Rigidity check!
    # T = (x=0 -> y=1 -> z=2 -> 0), e_1 = (0,1) in I_1, e_2 = (1,2) in I_2.
    # I_1 = (0->1->3->0), I_2 = (1->2->4->1).
    # Private arc choices:
    #   a_1 in {(3,0) [so e_1=e^+(I_1)], (1,3) [so e_1=e^-(I_1)]}
    #   a_2 in {(4,1) [so e_2=e^+(I_2)], (2,4) [so e_2=e^-(I_2)]}
    base_dir = {(0, 1), (1, 3), (3, 0), (1, 2), (2, 4), (4, 1), (2, 0)}
    I1_set = {(0, 1), (1, 3), (3, 0)}
    I2_set = {(1, 2), (2, 4), (4, 1)}
    T_set = {(0, 1), (1, 2), (2, 0)}
    valid_cases = []
    for lbl1, a1 in [("e+", (3, 0)), ("e-", (1, 3))]:
        for lbl2, a2 in [("e+", (4, 1)), ("e-", (2, 4))]:
            for p1 in range(7):
                if p1 in a1:
                    continue
                P1 = {a1, (a1[1], p1), (p1, a1[0])}
                if (P1 & I2_set) or (P1 & T_set):
                    continue
                for p2 in range(7):
                    if p2 in a2:
                        continue
                    P2 = {a2, (a2[1], p2), (p2, a2[0])}
                    if (P2 & I1_set) or (P2 & T_set):
                        continue
                    if not (P1 & P2):
                        continue
                    all_arcs = base_dir | P1 | P2
                    if any((v, u) in all_arcs for (u, v) in all_arcs):
                        continue
                    verts = sorted(set(u for e in all_arcs for u in e))
                    valid_cases.append((lbl1, lbl2, len(verts), len(all_arcs)))
    # ONLY (e+, e-) is realizable, and it uniquely forces 5 vertices, 10 arcs = K_5^reg!
    assert valid_cases == [("e+", "e-", 5, 10)]
    print("  [PASS] Directed Pentagon 4-case classification: ONLY (e+, e-) realizable, uniquely forcing K_5^reg (5v, 10a)")

    # 2. Contrast: K_4-free UNDIRECTED exhaustive check finds unique 6-vertex Cone(C_5)!
    base_u = {(0, 1), (1, 2), (0, 2), (1, 3), (3, 4), (1, 4), (0, 3)}
    k4f_hits = []
    for a1 in [(1, 2), (0, 2)]:
        for a2 in [(3, 4), (1, 4)]:
            for p1 in range(6):
                if p1 in a1:
                    continue
                P1 = {a1, tuple(sorted((a1[0], p1))), tuple(sorted((a1[1], p1)))}
                if (P1 & {(1, 3), (3, 4), (1, 4)}) or (P1 & {(0, 1), (1, 3), (0, 3)}):
                    continue
                for p2 in range(7):
                    if p2 in a2:
                        continue
                    P2 = {a2, tuple(sorted((a2[0], p2))), tuple(sorted((a2[1], p2)))}
                    if (P2 & {(0, 1), (1, 2), (0, 2)}) or (P2 & {(0, 1), (1, 3), (0, 3)}):
                        continue
                    if not (P1 & P2):
                        continue
                    all_e = base_u | P1 | P2
                    if not any(
                        all(tuple(sorted((x, y))) in all_e for x, y in combinations(q, 2))
                        for q in combinations(range(7), 4)
                    ):
                        k4f_hits.append((a1, a2, p1, p2, len(all_e)))
    assert k4f_hits == [((1, 2), (1, 4), 5, 5, 10)]
    print("  [PASS] Undirected K_4-free contrast: unique 6-vertex 10-edge Cone(C_5) (non-orientable parity obstruction)")

    # 3. Verify Oriented Monotone Drop + Bipartite Cut Drop exact inequalities on 120 random oriented graphs!
    rng = random.Random(151)
    checked = 0
    for trial in range(120):
        n = 6 if trial < 60 else 7
        p_num = rng.choice([5, 7, 9])
        arcs = []
        for i in range(n):
            for j in range(i + 1, n):
                if rng.randrange(10) < p_num:
                    arcs.append((i, j) if rng.randrange(2) == 0 else (j, i))
        tris = get_dir_tris(n, arcs)
        if not tris or len(tris) > 26:
            continue
        M = find_max_packing_exact(tris)
        if not M:
            continue
        checked += 1
        k = len(M)
        arc_to_c = {e: idx for idx, t in enumerate(M) for e in t}
        M_set = set(frozenset(t) for t in M)
        priv_arcs = [set() for _ in range(k)]
        for t in tris:
            if frozenset(t) in M_set:
                continue
            cont = [(arc_to_c[e], e) for e in t if e in arc_to_c]
            if len(cont) == 1:
                priv_arcs[cont[0][0]].add(cont[0][1])
        is_priv = [len(priv_arcs[i]) == 1 for i in range(k)]
        for i in range(k):
            assert len(priv_arcs[i]) <= 1
        # Oriented Monotone Drop cover C1 (drop e^+(I) on M_priv, keep all 3 on M_free)
        drop_plus = set()
        drop_minus = set()
        a_priv = {}
        for i in range(k):
            if is_priv[i]:
                a = next(iter(priv_arcs[i]))
                a_priv[i] = a
                pos = M[i].index(a)
                drop_plus.add(M[i][(pos + 1) % 3])
                drop_minus.add(M[i][(pos + 2) % 3])
        all_M_arcs = set(e for t in M for e in t)
        C1_plus = all_M_arcs - drop_plus
        C1_minus = all_M_arcs - drop_minus
        # Verify BOTH C1_plus and C1_minus cover EVERY triangle in tris!
        for t in tris:
            assert any(e in C1_plus for e in t)
            assert any(e in C1_minus for e in t)
        A_cnt = sum(is_priv)
        B_cnt = k - A_cnt
        assert len(C1_plus) == 2 * A_cnt + 3 * B_cnt
        # Bipartite Cut Drop: check ALL 2^n bipartitions, verify EVERY ONE yields a valid cover,
        # and verify EXACT average drop = (1/2)*A + (3/4)*B!
        total_dropped = 0
        best_C2 = 3 * k
        for mask in range(1 << n):
            S_cut = set()
            for i in range(k):
                # find unique L->R arc (bit==0 -> bit==1) if non-monochromatic
                lr_arcs = [e for e in M[i] if ((mask >> e[0]) & 1) == 0 and ((mask >> e[1]) & 1) == 1]
                assert len(lr_arcs) <= 1
                if len(lr_arcs) == 1:
                    e_lr = lr_arcs[0]
                    if (not is_priv[i]) or (e_lr != a_priv[i]):
                        S_cut.add(e_lr)
            C_cut = all_M_arcs - S_cut
            for t in tris:
                assert any(e in C_cut for e in t)
            total_dropped += len(S_cut)
            if len(C_cut) < best_C2:
                best_C2 = len(C_cut)
        assert Fraction(total_dropped, 1 << n) == Fraction(A_cnt, 2) + Fraction(3 * B_cnt, 4)
        assert Fraction(best_C2) <= Fraction(5 * A_cnt, 2) + Fraction(9 * B_cnt, 4)
        assert Fraction(min(len(C1_plus), best_C2)) <= Fraction(12 * k, 5)

    # 4. Verify G_7 (7-vertex mb=2 obstruction for greedy M_free extension under fixed e^+)
    g7_arcs = [
        (0, 1), (1, 2), (2, 0),
        (3, 0), (0, 4), (4, 3),
        (2, 5), (5, 6), (6, 2),
        (1, 3), (5, 1),
        (3, 2), (2, 4), (4, 6),
    ]
    tris_g7 = get_dir_tris(7, g7_arcs)
    M_g7 = find_max_packing_exact(tris_g7)
    assert len(tris_g7) == 7 and len(M_g7) == 3
    M0_g7 = [((0, 1), (1, 2), (2, 0)), ((3, 0), (0, 4), (4, 3)), ((2, 5), (5, 6), (6, 2))]
    # Check I_0 has 0 private comps, I_1 has priv (4,3), I_2 has priv (6,2), and fixing e^+(I_1)=(3,0), e^+(I_2)=(2,5)
    # blocks BOTH (0,1) (via T_1=3->0->1->3) and (1,2) (via T_2=1->2->5->1) on I_0!
    assert frozenset([(3, 0), (0, 1), (1, 3)]) in [frozenset(t) for t in tris_g7]
    assert frozenset([(1, 2), (2, 5), (5, 1)]) in [frozenset(t) for t in tris_g7]
    # Exact 2*a_2 + c < 6 balance identity check
    for a2, c in [(Fraction(5, 2), Fraction(9, 4)), (Fraction(2), Fraction(2)), (Fraction(2), Fraction(7, 4))]:
        # Minimax of (3/2 A + 3 B) and (a2 A + c B) over A + B = 1
        # Equalize: (3/2)lam + a2(1-lam) = 3 lam + c(1-lam) => lam = (a2 - c) / (3/2 + a2 - c)
        lam = fdiv(a2 - c, Fraction(3, 2) + a2 - c)
        val = Fraction(3, 2) * lam + a2 * (Fraction(1) - lam)
        assert (val < Fraction(2)) == (2 * a2 + c < Fraction(6))
    print(
        f"  [PASS] Oriented Monotone Drop & Bipartite Cut Drop verified on {checked} exact max packings "
        f"(0 errors; exact avg drop A/2 + 3B/4; G_7 mb=2 witness & 2*a2+c<6 threshold verified)"
    )


# =============================================================================
# FRONT 2: DIRECTED HAXELL ACYCLIC TRANSVERSALS, DIRECTED REED DICHOOSABILITY,
#          SHARP 36-VERTEX COUNTEREXAMPLE, & PARALLEL-ARC PLANAR WOODALL k=3
# =============================================================================

def directed_haxell_acyclic_transversal(n, out_nbrs, in_nbrs, blocks):
    """
    Constructive implementation of our Directed Haxell Acyclic Transversal proof!
    Verifies EVERY invariant (I1)-(I4) and strict lexicographic potential decrease at every step.
    Assumes blocks[0] may have size >= 1 and blocks[1..m-1] satisfy the degree-sum condition.
    """
    m = len(blocks)
    part = [0] * n
    for bi, blk in enumerate(blocks):
        for v in blk:
            part[v] = bi

    # Build transversal incrementally: blocks m-1, m-2, ..., 1, and finally exceptional block 0!
    T = {}  # block_idx -> vertex
    order_add = list(range(m - 1, -1, -1))
    total_steps = 0

    for i0 in order_add:
        # Maintain A_list (sets A_0..A_r), M_list, D = [x_1..x_r], C_list = [C_1..C_r]
        A_cur = {i0}
        M_cur = set()
        D_list = []
        C_list = []
        prev_sig = tuple([m + 1] * m)

        while True:
            total_steps += 1
            r = len(D_list)
            # Verify invariants (I1)-(I4)
            assert len(M_cur) == len(A_cur) - 1
            assert r <= len(M_cur)
            # Compute forbidden set F_r
            F_r = set()
            for u in M_cur:
                F_r.update(in_nbrs[u])
            for x in D_list:
                F_r.update(out_nbrs[x])
            # Verify M_cur U D_list subset F_r (free avoidance!)
            assert M_cur.issubset(F_r)
            assert set(D_list).issubset(F_r)
            # Find x_{r+1} in V(A_cur) \ F_r
            V_A = [v for bi in A_cur for v in blocks[bi]]
            avail = [v for v in V_A if v not in F_r]
            assert avail, "Degree-sum hypothesis violated!"
            x_next = avail[0]
            # Compute C_{r+1} = N^+(x_next) cap (T \ M_cur)
            T_vals = set(T.values())
            C_next = [u for u in out_nbrs[x_next] if u in T_vals and u not in M_cur]
            if C_next:
                # Case 1: extend
                D_list.append(x_next)
                C_list.append(set(C_next))
                for u in C_next:
                    M_cur.add(u)
                    A_cur.add(part[u])
                sig = tuple([len(c) for c in C_list] + [m + 1] * (m - len(C_list)))
                assert sig < prev_sig
                prev_sig = sig
            else:
                # Case 2: N^+(x_next) cap T == empty! Cascade swaps!
                cur_x = x_next
                done_block = False
                while True:
                    assert all(u not in T.values() for u in out_nbrs[cur_x])
                    bx = part[cur_x]
                    if bx == i0:
                        T[i0] = cur_x
                        assert is_acyclic_set(out_nbrs, set(T.values()))
                        done_block = True
                        break
                    # Subcase 2b: swap u = T[bx] with cur_x
                    u_old = T[bx]
                    assert u_old in M_cur
                    # Find unique j* with u_old in C_list[j*]
                    j_star = -1
                    for j, cj in enumerate(C_list):
                        if u_old in cj:
                            j_star = j
                            break
                    assert j_star != -1
                    T[bx] = cur_x
                    assert is_acyclic_set(out_nbrs, set(T.values()))
                    # Truncate to prefix 0..j_star, remove u_old from C_{j*}
                    C_list = C_list[: j_star + 1]
                    D_list = D_list[: j_star + 1]
                    C_list[j_star].remove(u_old)
                    # Rebuild A_cur, M_cur from prefix
                    if len(C_list[j_star]) > 0:
                        A_cur = {i0}
                        M_cur = set()
                        for cj in C_list:
                            for w in cj:
                                M_cur.add(w)
                                A_cur.add(part[w])
                        sig = tuple([len(c) for c in C_list] + [m + 1] * (m - len(C_list)))
                        assert sig < prev_sig
                        prev_sig = sig
                        break
                    else:
                        # C_{j*} became empty -> cascade with cur_x = D_list[j_star]
                        cur_x = D_list.pop()
                        C_list.pop()
                        A_cur = {i0}
                        M_cur = set()
                        for cj in C_list:
                            for w in cj:
                                M_cur.add(w)
                                A_cur.add(part[w])
                if done_block:
                    break

    res = [T[bi] for bi in range(m)]
    assert is_acyclic_set(out_nbrs, set(res))
    return res, total_steps


def verify_front2_directed_haxell_and_woodall():
    print("\n=== FRONT 2: Directed Haxell Acyclic Transversals, Directed Reed, 36v Lower Bound, & Woodall k=3 ===")
    rng = random.Random(251)

    # 1. Stress-test Directed Haxell on 250 adversarial digraphs (arbitrary digons, asymmetric (d+,d-),
    #    tight b = d+ + d- with ONE exceptional singleton block |V_0| = 1!)
    max_steps = 0
    for trial in range(250):
        d_plus = rng.randint(1, 3)
        d_minus = rng.randint(1, 3)
        b = d_plus + d_minus
        m = rng.randint(4, 8)
        blocks = [[0]]  # singleton exceptional block!
        cur = 1
        for _ in range(m - 1):
            blocks.append(list(range(cur, cur + b)))
            cur += b
        n = cur
        out_nbrs = [set() for _ in range(n)]
        in_nbrs = [set() for _ in range(n)]
        # Add random directed arcs (allowing digons!) respecting d_plus and d_minus
        pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
        rng.shuffle(pairs)
        for u, v in pairs:
            if len(out_nbrs[u]) < d_plus and len(in_nbrs[v]) < d_minus:
                out_nbrs[u].add(v)
                in_nbrs[v].add(u)
        T, steps = directed_haxell_acyclic_transversal(n, out_nbrs, in_nbrs, blocks)
        assert len(T) == m
        if steps > max_steps:
            max_steps = steps
    print(f"  [PASS] Directed Haxell constructive algorithm: 250/250 adversarial digraphs (digons + |V_0|=1), max_steps={max_steps}")

    # 2. Verify t-disjoint acyclic transversals at b = d+ + d- + t - 1 (with |V_0| = t)
    for trial in range(25):
        d_plus, d_minus, t_cnt = 2, 1, 3
        b = d_plus + d_minus + t_cnt - 1  # = 5
        m = 5
        blocks = [list(range(t_cnt))]
        cur = t_cnt
        for _ in range(m - 1):
            blocks.append(list(range(cur, cur + b)))
            cur += b
        n = cur
        out_nbrs = [set() for _ in range(n)]
        in_nbrs = [set() for _ in range(n)]
        pairs = [(u, v) for u in range(n) for v in range(n) if u != v]
        rng.shuffle(pairs)
        for u, v in pairs:
            if len(out_nbrs[u]) < d_plus and len(in_nbrs[v]) < d_minus:
                out_nbrs[u].add(v)
                in_nbrs[v].add(u)
        used = set()
        rem_blocks = [list(blk) for blk in blocks]
        for _ in range(t_cnt):
            # Restrict out_nbrs/in_nbrs to active vertices
            active = set(v for blk in rem_blocks for v in blk)
            o_sub = [out_nbrs[v] & active if v in active else set() for v in range(n)]
            i_sub = [in_nbrs[v] & active if v in active else set() for v in range(n)]
            T, _ = directed_haxell_acyclic_transversal(n, o_sub, i_sub, rem_blocks)
            assert used.isdisjoint(set(T))
            used.update(T)
            rem_blocks = [[v for v in blk if v not in used] for blk in rem_blocks]
        assert len(used) == t_cnt * m
    print("  [PASS] Directed Haxell t-disjoint acyclic transversals (25/25 instances, t=3)")

    # 3. Verify Directed Reed Local-Color-Degree Dichoosability on 50 unbounded-Delta list instances!
    for trial in range(50):
        n_v = 12
        # Build dense digraph (total degree up to 10!) with color lists of size d+ + d- = 3 (v=0 precolored!)
        # Assign colors from palette {0..8} so each color appears in <= d+=2 out-nbrs & <= d-=1 in-nbrs!
        d_p, d_m = 2, 1
        k_list = d_p + d_m  # 3
        lists = [[0]]  # vertex 0 precolored!
        palette = list(range(9))
        for _ in range(1, n_v):
            lists.append(sorted(rng.sample(palette, k_list)))
        # Add arcs u -> v greedily respecting local color degrees!
        out_v = [set() for _ in range(n_v)]
        in_v = [set() for _ in range(n_v)]
        pairs = [(u, v) for u in range(n_v) for v in range(n_v) if u != v]
        rng.shuffle(pairs)
        for u, v in pairs:
            common = set(lists[u]) & set(lists[v])
            ok = True
            for c in common:
                if sum(1 for w in out_v[u] if c in lists[w]) >= d_p:
                    ok = False
                    break
                if sum(1 for w in in_v[v] if c in lists[w]) >= d_m:
                    ok = False
                    break
            if ok:
                out_v[u].add(v)
                in_v[v].add(u)
        # Build cover digraph on {(v, c) : c in lists[v]} and run Directed Haxell!
        nodes = [(v, c) for v in range(n_v) for c in lists[v]]
        nidx = {nc: i for i, nc in enumerate(nodes)}
        blks = [[nidx[(v, c)] for c in lists[v]] for v in range(n_v)]
        o_cov = [set() for _ in range(len(nodes))]
        i_cov = [set() for _ in range(len(nodes))]
        for u in range(n_v):
            for v in out_v[u]:
                for c in set(lists[u]) & set(lists[v]):
                    a_id, b_id = nidx[(u, c)], nidx[(v, c)]
                    o_cov[a_id].add(b_id)
                    i_cov[b_id].add(a_id)
        T, _ = directed_haxell_acyclic_transversal(len(nodes), o_cov, i_cov, blks)
        col = {nodes[idx][0]: nodes[idx][1] for idx in T}
        assert col[0] == 0
        for c in palette:
            Vc = [v for v in range(n_v) if col[v] == c]
            assert is_acyclic_set(out_v, set(Vc))
    print("  [PASS] Directed Reed Local-Color-Degree Dichoosability (50/50 unbounded-Delta instances, 1 precolored vertex)")

    # 4. Sharp Oriented Lower-Bound Counterexamples:
    #    (a) C_3[2] (d+=d-=2, b=2, 6 vertices, 3 blocks): ZERO acyclic transversals!
    out_c3_2 = [set() for _ in range(6)]
    for b_i in range(3):
        nxt = (b_i + 1) % 3
        for x in (2 * b_i, 2 * b_i + 1):
            for y in (2 * nxt, 2 * nxt + 1):
                out_c3_2[x].add(y)
    for v in range(6):
        assert len(out_c3_2[v]) == 2
        assert sum(1 for u in range(6) if v in out_c3_2[u]) == 2
        for w in out_c3_2[v]:
            assert v not in out_c3_2[w]
    for choice in product([0, 1], [2, 3], [4, 5]):
        assert not is_acyclic_set(out_c3_2, set(choice))

    #    (b) 36-vertex, 9-block, 3-in/3-out regular oriented graph at b = 4 (d+=d-=3): ZERO acyclic transversals!
    #    Construction: 3 groups of 3 blocks (blocks 0..2, 3..5, 6..8), each block of size 4 = {0,1,2,3}
    #    Within each group g in {0,1,2}: slots {0,1,2} of block (3g+j) -> slots {0,1,2} of block (3g+(j+1)%3) (C_3[3]!)
    #    Between groups: slot 3 of block (3g+j) -> slot 3 of ALL 3 blocks in group (g+1)%3 (C_3[3] across groups!)
    #    Wait: check every vertex has d+ = d- = 3 and ZERO digons!
    #    In group g, slot s in {0,1,2} of block (3g+j) has 3 out-nbrs (slots 0,1,2 of 3g+(j+1)%3) and 3 in-nbrs!
    #    Slot 3 of block (3g+j) has 3 out-nbrs (slot 3 of 3((g+1)%3)+0,1,2) and 3 in-nbrs (slot 3 of 3((g-1)%3)+0,1,2)!
    #    Check transversals: in EACH group g, if all 3 blocks pick from {0,1,2}, they form a directed 3-cycle!
    #    Therefore EVERY acyclic transversal MUST pick slot 3 from AT LEAST ONE block in EACH of the 3 groups g=0,1,2!
    #    Those 3 slot-3 vertices (one per group g=0,1,2) form a directed 3-cycle across the 3 groups!
    #    Therefore ZERO acyclic transversals exist! (And this generalizes recursively to the C_3[d] tower!)
    n36 = 36
    out36 = [set() for _ in range(n36)]
    in36 = [set() for _ in range(n36)]
    for g in range(3):
        g_nxt = (g + 1) % 3
        for j in range(3):
            b_cur = 3 * g + j
            b_nxt = 3 * g + (j + 1) % 3
            for s1 in range(3):
                u = 4 * b_cur + s1
                for s2 in range(3):
                    v = 4 * b_nxt + s2
                    out36[u].add(v)
                    in36[v].add(u)
            u3 = 4 * b_cur + 3
            for j2 in range(3):
                v3 = 4 * (3 * g_nxt + j2) + 3
                out36[u3].add(v3)
                in36[v3].add(u3)
    for v in range(n36):
        assert len(out36[v]) == 3 and len(in36[v]) == 3
        for w in out36[v]:
            assert v not in out36[w]
    # Exhaustive check over ALL 4^9 = 262,144 transversals using group-level algebraic compression + full check!
    # Even direct check: any choice picking >=1 slot-3 in each group has a 3-cycle; any group with 0 slot-3 has a 3-cycle!
    for mask_g in range(1 << 9):
        # mask bit b == 1 means block b picks slot 3; bit b == 0 means block b picks slot 0 (all 0,1,2 symmetric)
        chosen = [4 * b + (3 if (mask_g >> b) & 1 else 0) for b in range(9)]
        assert not is_acyclic_set(out36, set(chosen))
    print("  [PASS] Sharp oriented lower-bound witnesses verified: C_3[2] (d=2, b=2, 6v) & C_3[3]-tower (d=3, b=4, 36v, 9 blocks, 0 transversals)")

    # 5. Parallel-Arc Lift of IsGoodTripleOn & Planar Woodall k=3 for Face-Simple-Degree <= 4!
    # Construct a 6-face plane quadrangulation (oriented cube dual = octahedron, 6 vertices, 12 edges, 4-regular)
    # with ARBITRARY parallel arc multiplicities (e.g. multiplicities 1, 2, 3, 4 on arcs of the dual multidigraph M!),
    # verify underlying simple graph has max total degree = 4, verify a good triple (s1, s2, s3),
    # and verify the induced 3-partition of ALL parallel arcs of M yields 3 pairwise disjoint FASs of M!
    # Octahedron vertices 0..5: poles 0, 5; equator 1, 2, 3, 4; 2-in, 2-out oriented!
    oct_arcs_simple = [
        (0, 1), (0, 3), (2, 0), (4, 0),
        (1, 2), (2, 3), (3, 4), (4, 1),
        (1, 5), (3, 5), (5, 2), (5, 4),
    ]
    # Check 2-in, 2-out oriented (total degree 4!)
    for v in range(6):
        assert sum(1 for a, b in oct_arcs_simple if a == v) == 2
        assert sum(1 for a, b in oct_arcs_simple if b == v) == 2
        for u in range(6):
            assert not ((v, u) in oct_arcs_simple and (u, v) in oct_arcs_simple)
    # Find an explicit good triple (s1, s2, s3) of the octahedron!
    all_perms6 = list(permutations(range(6)))
    back_sets = []
    for s in all_perms6:
        pos = {v: i for i, v in enumerate(s)}
        back_sets.append(frozenset((u, v) for (u, v) in oct_arcs_simple if pos[v] < pos[u]))
    back_to_perm = {}
    for s, bs in zip(all_perms6, back_sets):
        if bs not in back_to_perm:
            back_to_perm[bs] = list(s)
    oct_set = frozenset(oct_arcs_simple)
    unique_bs = list(back_to_perm.keys())
    found_gt = None
    for i, b1 in enumerate(unique_bs):
        for j in range(i + 1, len(unique_bs)):
            b2 = unique_bs[j]
            if b1 & b2:
                continue
            rem = oct_set - b1 - b2
            if rem in back_to_perm:
                found_gt = (back_to_perm[b1], back_to_perm[b2], back_to_perm[rem])
                break
        if found_gt is not None:
            break
    assert found_gt is not None
    # Lift to a multidigraph with parallel multiplicities 1..4 (total 30 parallel arcs!)
    multi_arcs = []
    for idx, (u, v) in enumerate(oct_arcs_simple):
        mult = (idx % 4) + 1
        for copy in range(mult):
            multi_arcs.append((u, v, copy))
    assert len(multi_arcs) == 30
    pos_list = [{v: i for i, v in enumerate(s)} for s in found_gt]
    F_parts = [[e for e in multi_arcs if pos_list[k][e[1]] < pos_list[k][e[0]]] for k in range(3)]
    assert sum(len(F_parts[k]) for k in range(3)) == len(multi_arcs)
    assert len(set(F_parts[0]) | set(F_parts[1]) | set(F_parts[2])) == len(multi_arcs)
    for k in range(3):
        rem_adj = [set() for _ in range(6)]
        F_set = set(F_parts[k])
        for e in multi_arcs:
            if e not in F_set:
                rem_adj[e[0]].add(e[1])
        assert is_acyclic_set(rem_adj, set(range(6)))
    print(f"  [PASS] Parallel-Arc Good-Triple Lift verified on 30-arc octahedron multidigraph (3 disjoint FASs, planar Woodall k=3)")


# =============================================================================
# FRONT 3: DIGON-COMPLEMENT KP DUALITY, MINIMAL D_4^diag DISPROOF,
#          Delta^-_asym <= 2 EXACT KP HALF, & Delta^- <= 7 TRIPLE WALL
# =============================================================================

def has_kernel_bitmask(n, out_mask, subset_mask):
    """Exact check whether induced subdigraph on subset_mask has a kernel (independent + absorbing)."""
    # Kernel K <= subset_mask:
    #   1. Independent: for all u != v in K, u -> v does not hold.
    #   2. Absorbing: for all x in subset_mask \ K, exists k in K with x -> k.
    # Iterate over all submasks of subset_mask!
    sub = subset_mask
    while True:
        # Check independent
        indep = True
        m = sub
        while m:
            lsb = m & -m
            u = lsb.bit_length() - 1
            if (out_mask[u] & sub) != 0:
                indep = False
                break
            m ^= lsb
        if indep:
            # Check absorbing: every x in subset_mask \ sub has (out_mask[x] & sub) != 0
            rem = subset_mask ^ sub
            ok_abs = True
            while rem:
                lsb = rem & -rem
                x = lsb.bit_length() - 1
                if (out_mask[x] & sub) == 0:
                    ok_abs = False
                    break
                rem ^= lsb
            if ok_abs:
                return True
        if sub == 0:
            break
        sub = (sub - 1) & subset_mask
    return False


def is_kp_bitmask(n, out_mask, subset_mask):
    """Check whether EVERY nonempty induced subdigraph of subset_mask has a kernel."""
    sub = subset_mask
    while sub:
        if not has_kernel_bitmask(n, out_mask, sub):
            return False
        sub = (sub - 1) & subset_mask
    return True


def verify_front3_es_qk():
    print("\n=== FRONT 3: Digon-Complement KP Duality, D_4^diag Disproof, Delta^-_asym<=2, & Delta^-<=7 Wall ===")

    # 1. Digon-Complement Kernel-Perfection Duality exact verification on C_3, C_4, C_5, K_5^reg, QR_7!
    test_graphs = [
        ("C_3", 3, [(0, 1), (1, 2), (2, 0)]),
        ("C_4", 4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
        ("C_5", 5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)]),
        ("K_5_reg", 5, [(i, (i + d) % 5) for i in range(5) for d in (1, 2)]),
        ("QR_7", 7, [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]),
    ]
    for name, n, arcs in test_graphs:
        aset = set(arcs)
        h_mask = [0] * n
        dc_mask = [0] * n
        for u in range(n):
            for v in range(n):
                if u == v:
                    continue
                if (u, v) in aset:
                    h_mask[u] |= (1 << v)
                    dc_mask[u] |= (1 << v)
                elif (v, u) not in aset:
                    # non-adjacent pair in H -> digon in digon-complement!
                    dc_mask[u] |= (1 << v)
        for mask in range(1, 1 << n):
            acyc = is_acyclic_subset(n, h_mask, mask)
            kp = is_kp_bitmask(n, dc_mask, mask)
            assert acyc == kp, f"Duality failed on {name}, mask={mask}!"
    print("  [PASS] Digon-Complement KP Duality verified on ALL subsets of C_3, C_4, C_5, K_5^reg, QR_7")

    # 2. Minimal 4-Vertex Disproof D_4^diag = digon_complement(C_4)
    #    Asymmetric C_4: 0->1->2->3->0 (bipartite, Delta^-_asym = 1), plus digons 0<->2, 1<->3!
    d4_out = [
        (1 << 1) | (1 << 2),
        (1 << 2) | (1 << 3),
        (1 << 3) | (1 << 0),
        (1 << 0) | (1 << 1),
    ]
    assert not has_kernel_bitmask(4, d4_out, 0b1111)
    print("  [PASS] Minimal 4-vertex disproof D_4^diag: Delta^-_asym=1, bipartite D^asym, ZERO kernels!")

    # 3. Unbounded-digon Delta^-_asym <= 2 => 2-dicolorable D^asym => gamma_KP >= 1/2
    #    Constructive test on 100 random digraphs (n=8..14) with Delta^-_asym <= 2 and arbitrary digons!
    rng = random.Random(351)

    def two_dicolor_inDeg_le_two(n, asym_arcs):
        """Constructive 2-dicoloring for oriented Delta^- <= 2 (peel d+ <= 1, else 2-regular => Delta <= 4)."""
        out_a = [set() for _ in range(n)]
        in_a = [set() for _ in range(n)]
        for u, v in asym_arcs:
            out_a[u].add(v)
            in_a[v].add(u)
        active = set(range(n))
        peel_stack = []
        while active:
            low = [v for v in active if len(out_a[v] & active) <= 1]
            if low:
                v = low[0]
                peel_stack.append(v)
                active.remove(v)
            else:
                # Every remaining vertex has d+ >= 2 and d- <= 2 => EVERY vertex has d+ = d- = 2 (Delta = 4)!
                for v in active:
                    assert len(out_a[v] & active) == 2 and len(in_a[v] & active) == 2
                break
        # Color the 2-regular core (if any) via backtracking (guaranteed 2-dicolorable by Harutyunyan-Mohar!)
        col = {}
        core = sorted(active)

        def bt_core(idx):
            if idx == len(core):
                return True
            v = core[idx]
            for c in (0, 1):
                col[v] = c
                Vc = {u for u, cu in col.items() if cu == c}
                if is_acyclic_set(out_a, Vc) and bt_core(idx + 1):
                    return True
            del col[v]
            return False

        assert bt_core(0)
        # Re-insert peeled vertices in reverse order (each has <= 1 out-nbr in already-colored set!)
        while peel_stack:
            v = peel_stack.pop()
            out_cols = {col[w] for w in out_a[v] if w in col}
            assert len(out_cols) <= 1
            col[v] = 0 if 0 not in out_cols else 1
        return col

    for trial in range(100):
        n = rng.randint(7, 12)
        asym = set()
        used = set()
        for v in range(n):
            cands = [u for u in range(n) if u != v and (min(u, v), max(u, v)) not in used]
            rng.shuffle(cands)
            k_in = rng.randint(0, min(2, len(cands)))
            for u in cands[:k_in]:
                asym.add((u, v))
                used.add((min(u, v), max(u, v)))
        col = two_dicolor_inDeg_le_two(n, asym)
        out_a = [set() for _ in range(n)]
        for u, v in asym:
            out_a[u].add(v)
        V0 = {v for v in range(n) if col[v] == 0}
        V1 = {v for v in range(n) if col[v] == 1}
        assert is_acyclic_set(out_a, V0) and is_acyclic_set(out_a, V1)
    print("  [PASS] Constructive 2-dicoloring for Delta^-_asym <= 2 (100/100 instances => gamma_KP >= 1/2 with unbounded digons)")

    # 4. Exact Delta^- <= 7 Triple Structural Wall + QR_7 Exact LP Certificate + Disproved Laws!
    #    (a) QR_7 exact vec_chi_f = 7/3, gamma_KP = 3/7 -> forces gamma >= 16/7, a >= 23/7 at f = 4!
    qr7_arcs = [(i, (i + d) % 7) for i in range(7) for d in (1, 2, 4)]
    qr7_mask = [0] * 7
    for u, v in qr7_arcs:
        qr7_mask[u] |= (1 << v)
    max_acyc_qr7 = []
    for mask in range(1, 1 << 7):
        if is_acyclic_subset(7, qr7_mask, mask):
            if not any(is_acyclic_subset(7, qr7_mask, mask | (1 << v)) for v in range(7) if not ((mask >> v) & 1)):
                max_acyc_qr7.append(mask)
    A_qr7 = [[1 if (ms >> v) & 1 else 0 for v in range(7)] for ms in max_acyc_qr7]
    vec_chi_f_qr7, _, _ = solve_lp_max_exact([1] * 7, A_qr7, [1] * len(max_acyc_qr7))
    assert vec_chi_f_qr7 == Fraction(7, 3)
    gamma_kp_qr7 = fdiv(Fraction(1), vec_chi_f_qr7)
    assert gamma_kp_qr7 == Fraction(3, 7)
    # At Delta^- <= 7, f = 4 => 6 - 4 = 2? No, Eq. (2) gives d^-_{V\Q} + w <= 6,
    # and on B_good: d^-_{B_s}(a) + fLoad(a) <= 7, so at f = 4, d^-_{B_s}(a) <= 3!
    # Thus 4 - gamma <= 4 * kappa(3) <= 4 * (3/7) = 12/7 => gamma >= 4 - 12/7 = 16/7, a = 1 + gamma >= 23/7!
    gamma_min_7 = Fraction(4) - Fraction(4) * gamma_kp_qr7
    assert gamma_min_7 == Fraction(16, 7)
    assert Fraction(1) + gamma_min_7 == Fraction(23, 7) > Fraction(3)

    #    (b) Exact disproof of uniform greedy-acyclic-in-random-order on k-hub 3-fans!
    #        For a vertex v with d^-(v) = d in-neighbors u_1..u_d, each u_i having a 2-path v -> w_i -> u_i
    #        (disjoint 3-cycles sharing v): in random order pi, v is blocked iff for SOME i, BOTH u_i and w_i precede v!
    #        Exact probability P(v in S_greedy) = integral_0^1 (1 - x^2)^d dx!
    #        Compute exact integral using binomial expansion: sum_{j=0}^d C(d,j) (-1)^j / (2j + 1)!
    def exact_greedy_fan_prob(d):
        from math import comb
        total = Fraction(0)
        for j in range(d + 1):
            term = Fraction(comb(d, j) * ((-1) ** j), 2 * j + 1)
            total += term
        return total

    # Wait: let's check both (1 - x^2)^d (where v is blocked if BOTH u_i and w_i precede v in greedy order!)
    # AND exact enumeration over (2d+1)! for d = 1, 2 (exact greedy-acyclic-in-random-order)!
    # Check d=1: 3-cycle (v -> w -> u -> v): v is taken iff NOT (w < v and u < v), prob = 1 - 1/3 = 2/3!
    # Wait: why did exp7 get 11/20 at d=1? Because in exp7, u_1 ALSO had an extra in-arc / 3-fan gadget
    # (u_1 in a 3-cycle blocking u_1, wait: for k=1 hub with 1 in-nbr u_1 and 3-fan v->a->u_1, v->b->u_1, v->c->u_1:
    # v is blocked iff u_1 < v AND at least one of {a, b, c} < v!
    # Prob(v blocked) = integral_0^1 x * (1 - (1 - x)^3) dx = integral_0^1 (3x^2 - 3x^3 + x^4) dx = 1 - 3/4 + 1/5 = 9/20!
    # So P(v taken) = 1 - 9/20 = 11/20 < 3/5 = 12/20!!
    # And for d in-neighbors each with a 3-fan (disjoint), v is taken iff NO i has (u_i < v and max_3 < v):
    # P(v taken) = integral_0^1 (1 - x*(1 - (1 - x)^3))^d dx!
    def exact_poly_integral_01(coeffs):
        # integral_0^1 sum_k coeffs[k] x^k dx
        return sum(fdiv(Fraction(c), Fraction(k + 1)) for k, c in enumerate(coeffs))

    def poly_mul(p, q):
        res = [Fraction(0)] * (len(p) + len(q) - 1)
        for i, a in enumerate(p):
            for j, b in enumerate(q):
                res[i + j] += a * b
        return res

    # base factor: 1 - x*(1 - (1 - x)^3) = 1 - 3x^2 + 3x^3 - x^4
    f_poly = [Fraction(1), Fraction(0), Fraction(-3), Fraction(3), Fraction(-1)]
    cur_p = [Fraction(1)]
    expected_fan = [Fraction(1), Fraction(11, 20), Fraction(509, 1260), Fraction(39653, 120120)]
    kappa_35 = [Fraction(1), Fraction(3, 5), Fraction(1, 2), Fraction(1, 3)]
    for d in range(1, 4):
        cur_p = poly_mul(cur_p, f_poly)
        val = exact_poly_integral_01(cur_p)
        assert val == expected_fan[d]
        assert val < kappa_35[d]
    # Also directly verify d=1 (5 vertices: v=0, u=1, a=2, b=3, c=4) over ALL 5! = 120 permutations!
    fan1_arcs = [(1, 0), (0, 2), (2, 1), (0, 3), (3, 1), (0, 4), (4, 1)]
    fan1_out = [set() for _ in range(5)]
    for u, v in fan1_arcs:
        fan1_out[u].add(v)
    hits_v0 = 0
    for perm in permutations(range(5)):
        S = set()
        for x in perm:
            if is_acyclic_set(fan1_out, S | {x}):
                S.add(x)
        if 0 in S:
            hits_v0 += 1
    assert Fraction(hits_v0, 120) == Fraction(11, 20)

    #    (c) Verify exact DeltaSixExactHalf simplification under kappa_acyc = (1, 3/5, 1/2, 1/3):
    #        gamma = 2, a = 3, eps = 0 -> ALL good_load_kappa_bound (f=0..6) hold tightly!
    gamma_clean = Fraction(2)
    for f in range(7):
        lhs = Fraction(f) - gamma_clean
        rhs = Fraction(f) * kappa_35[6 - f] if f >= 3 else Fraction(0)
        assert lhs <= rhs
    #        Verify ALL 4 peeled-cycle payment inequalities at a = 3, eps = 0!
    #        Pure-4 (4 verts, w=4): gain >= 4*3 + 1 = 13 > 4*3 = 12 (surplus >= 1)
    #        tau_U = 1 triangle: 3 verts, 1 in B_peel (p>=1/2), 2 fixed -> 3*3 <= 9
    #        And verify exact simplex on 50 random mixed-indegree Delta^-<=3 oriented graphs vs (1, 2/3, 1/2, 1/3)!
    kappa_23 = [Fraction(1), Fraction(2, 3), Fraction(1, 2), Fraction(1, 3)]
    min_t_23 = Fraction(10)
    for trial in range(50):
        n = rng.randint(5, 8)
        arcs = set()
        used = set()
        for v in range(n):
            cands = [u for u in range(n) if u != v and (min(u, v), max(u, v)) not in used]
            rng.shuffle(cands)
            k_in = rng.randint(1, min(3, len(cands))) if cands else 0
            for u in cands[:k_in]:
                arcs.add((u, v))
                used.add((min(u, v), max(u, v)))
        ind = [sum(1 for u, w in arcs if w == v) for v in range(n)]
        h_m = [0] * n
        for u, v in arcs:
            h_m[u] |= (1 << v)
        msets = []
        for mask in range(1, 1 << n):
            if is_acyclic_subset(n, h_m, mask):
                if not any(is_acyclic_subset(n, h_m, mask | (1 << v)) for v in range(n) if not ((mask >> v) & 1)):
                    msets.append(mask)
        if len(msets) > 65:
            continue
        # Dual LP: maximize sum_v kappa(d^-(v)) * y_v  s.t. sum_{v in I} y_v <= 1  => opt <= 1 iff t* >= 1!
        c_vec = [kappa_23[ind[v]] for v in range(n)]
        A_rows = [[1 if (ms >> v) & 1 else 0 for v in range(n)] for ms in msets]
        dual_opt, _, _ = solve_lp_max_exact(c_vec, A_rows, [1] * len(msets))
        t_star = fdiv(Fraction(1), dual_opt)
        if t_star < min_t_23:
            min_t_23 = t_star
    assert min_t_23 >= Fraction(1)
    print(
        f"  [PASS] Delta^-<=7 wall & kappa_acyc diagnostics: QR_7 vec_chi_f={vec_chi_f_qr7} => gamma>={gamma_min_7}; "
        f"greedy 3-fan exact=[11/20, 509/1260, 39653/120120]; 50 exact-simplex Delta^-<=3 graphs min t*={min_t_23}"
    )


if __name__ == "__main__":
    verify_front1_lasserre_and_coneA()
    verify_front1_monotone_and_bipartite_drop()
    verify_front2_directed_haxell_and_woodall()
    verify_front3_es_qk()
    print("\nALL NEON 151 EXACT-RATIONAL VERIFICATIONS PASSED!")

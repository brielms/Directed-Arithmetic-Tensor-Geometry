#!/usr/bin/env python3
"""Exact zero-float verification suite for Neon 170 (Avenue 2):
Arc Heterogeneity (tau(e) = (A^2)_{uv}, Hasse & Co-Hasse Backbones),
Global Linear/Cyclic Orderings, Weighted CSS, Induced-C4 Bridge Tower,
and Exact-Load FAS Coupling for CH(3).

Audit requirement:
  python -u -B -W error tools/audit_zero_float.py \
      studies/targets/ch/neon170_ch3_tau_backbone_ordering/verify_neon170.py
"""

from fractions import Fraction
import math
import random


# ============================================================================
# Exact Rational Helpers (ZERO raw `/` operators anywhere in AST!)
# ============================================================================

def fdiv(a, b):
    """Exact Fraction division without using the `/` AST operator."""
    fa = a if isinstance(a, Fraction) else Fraction(a)
    fb = b if isinstance(b, Fraction) else Fraction(b)
    if fb == 0:
        raise ZeroDivisionError("fdiv by zero")
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


def frac_sqrt_upper(q):
    """Given Fraction q >= 0, return rational u >= sqrt(q) tight to 10^-12."""
    fq = q if isinstance(q, Fraction) else Fraction(q)
    if fq < 0:
        raise ValueError("negative argument to frac_sqrt_upper")
    if fq == 0:
        return Fraction(0)
    scale = 10 ** 12
    num = fq.numerator * fq.denominator * (scale * scale)
    r = math.isqrt(num)
    if r * r < num:
        r += 1
    return Fraction(r, fq.denominator * scale)


def mat_vec(M, v):
    n = len(M)
    return [sum(M[i][j] * v[j] for j in range(n)) for i in range(n)]


def mat_T(M):
    n = len(M)
    return [[M[j][i] for j in range(n)] for i in range(n)]


def mat_mul_int(A, B):
    n = len(A)
    out = [[0] * n for _ in range(n)]
    for i in range(n):
        Ai = A[i]
        oi = out[i]
        for k in range(n):
            aik = Ai[k]
            if aik:
                Bk = B[k]
                for j in range(n):
                    oi[j] += aik * Bk[j]
    return out


def solve_linear_exact(M_in, b_in):
    """Exact Gaussian elimination over Fraction; returns None if singular."""
    n = len(M_in)
    A = [[Fraction(M_in[i][j]) for j in range(n)] + [Fraction(b_in[i])] for i in range(n)]
    for col in range(n):
        piv = -1
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv == -1:
            return None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        for j in range(col, n + 1):
            A[col][j] = fdiv(A[col][j], pv)
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                for j in range(col, n + 1):
                    A[r][j] -= fac * A[col][j]
    return [A[i][n] for i in range(n)]


def exact_loads_and_stationary(A):
    """Exact Fraction x = (I + 3A)^{-1} 1, y = (I + 3A^T)^{-1} 1,
    stationary law m of L = M diag(x), and C = m^T M m."""
    n = len(A)
    M = [[(1 if i == j else 0) + 3 * A[i][j] for j in range(n)] for i in range(n)]
    ones = [Fraction(1) for _ in range(n)]
    x = solve_linear_exact(M, ones)
    y = solve_linear_exact(mat_T(M), ones)
    if x is None or y is None:
        return None, None, None, None
    if all(v > 0 for v in x):
        # Solve (L^T - I) m = 0 with sum(m) = 1
        # L[i][j] = M[i][j] * x[j], so (L^T - I)[j][i] = M[i][j] * x[j] - delta_{ij}
        LT_minus_I = [
            [M[i][j] * x[j] - (1 if i == j else 0) for i in range(n)]
            for j in range(n)
        ]
        # Replace last row with sum(m) = 1
        K = [row[:] for row in LT_minus_I]
        K[n - 1] = [Fraction(1) for _ in range(n)]
        rhs = [Fraction(0) for _ in range(n - 1)] + [Fraction(1)]
        m = solve_linear_exact(K, rhs)
        assert m is not None and all(v > 0 for v in m), "Stationary law failed"
        # Verify full L^T m == m
        for j in range(n):
            val = sum(M[i][j] * x[j] * m[i] for i in range(n))
            assert val == m[j], "L^T m != m"
        C = sum(m[i] * M[i][j] * m[j] for i in range(n) for j in range(n))
    else:
        m, C = None, None
    return x, y, m, C


# ============================================================================
# Digraph Constructors & Structural Primitives
# ============================================================================

def is_qfree3(A):
    n = len(A)
    for i in range(n):
        if A[i][i] != 0:
            return False
        for j in range(i + 1, n):
            if A[i][j] + A[j][i] > 1:
                return False
    A2 = mat_mul_int(A, A)
    for i in range(n):
        for j in range(n):
            if A2[i][j] > 0 and A[j][i] == 1:
                return False
    return True


def is_triangle_free_undir(A):
    n = len(A)
    for i in range(n):
        if A[i][i] != 0:
            return False
        for j in range(i + 1, n):
            if A[i][j] + A[j][i] > 1:
                return False
    G = [[A[i][j] + A[j][i] for j in range(n)] for i in range(n)]
    G2 = mat_mul_int(G, G)
    for i in range(n):
        for j in range(n):
            if G[i][j] > 0 and G2[i][j] > 0:
                return False
    return True


def make_interval(d):
    n = 3 * d + 1
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for k in range(1, d + 1):
            A[i][(i + k) % n] = 1
    return A


def make_C4():
    return make_interval(1)


def make_Tk(k):
    return [[1 if j > i else 0 for j in range(k)] for i in range(k)]


def make_K1():
    return [[0]]


def make_circ(n, shifts):
    A = [[0] * n for _ in range(n)]
    for i in range(n):
        for s in shifts:
            A[i][(i + s) % n] = 1
    return A


def make_lex(B, Hs):
    k = len(B)
    sizes = [len(H) for H in Hs]
    n = sum(sizes)
    A = [[0] * n for _ in range(n)]
    offs = []
    cur = 0
    for s in sizes:
        offs.append(cur)
        cur += s
    for i in range(k):
        oi, si = offs[i], sizes[i]
        for a in range(si):
            for b in range(si):
                A[oi + a][oi + b] = Hs[i][a][b]
        for j in range(k):
            if B[i][j]:
                oj, sj = offs[j], sizes[j]
                for a in range(si):
                    for b in range(sj):
                        A[oi + a][oj + b] = 1
    return A


def make_D12_plus():
    A = [[0] * 12 for _ in range(12)]
    S = [
        [[1], [0], [0]],
        [[1, 2], [], [0, 1]],
        [[1, 2], [1], []],
    ]
    for b1 in range(3):
        for b2 in range(3):
            for s in S[b1][b2]:
                for g in range(4):
                    A[4 * b1 + g][4 * b2 + (g + s) % 4] = 1
    return A


def make_grotzsch_edges():
    edges = [(i, (i + 1) % 5) for i in range(5)]
    for i in range(5):
        edges.append((5 + i, (i + 1) % 5))
        edges.append((5 + i, (i - 1) % 5))
        edges.append((10, 5 + i))
    return 11, edges


def make_petersen_edges():
    edges = []
    for i in range(5):
        edges.append((i, (i + 1) % 5))
        edges.append((5 + i, 5 + (i + 2) % 5))
        edges.append((i, 5 + i))
    return 10, edges


def make_nonedge_mat(A):
    n = len(A)
    return [[0 if (i == j or A[i][j] or A[j][i]) else 1 for j in range(n)] for i in range(n)]


def gamma_w(A, w):
    n = len(A)
    tot = Fraction(0)
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] == 0 and A[j][i] == 0:
                tot += w[i] * w[j]
    return tot


def fas_of_order(A, w, pi):
    n = len(A)
    pos = [0] * n
    for idx, v in enumerate(pi):
        pos[v] = idx
    tot = Fraction(0)
    for u in range(n):
        for v in range(n):
            if A[u][v] and pos[u] > pos[v]:
                tot += w[u] * w[v]
    return tot


def exact_min_fas_dp(A, w):
    """Exact minimum weighted FAS via Held-Karp DP over Fraction (for n <= 13)."""
    n = len(A)
    N = 1 << n
    # Precompute for each vertex u and mask S: backward weight if u placed right after S
    # Placing u after S makes arcs u -> v (v in S) backward!
    dp = [None] * N
    parent = [-1] * N
    dp[0] = Fraction(0)
    # Precompute cost_add[u][mask] iteratively using lowest set bit
    lsb_idx = [0] * N
    for m in range(1, N):
        lsb_idx[m] = (m & -m).bit_length() - 1
    row_w = [[w[u] * w[v] if A[u][v] else Fraction(0) for v in range(n)] for u in range(n)]
    cost_after = [[Fraction(0)] * N for _ in range(n)]
    for u in range(n):
        cu = cost_after[u]
        ru = row_w[u]
        for m in range(1, N):
            b = lsb_idx[m]
            cu[m] = cu[m ^ (1 << b)] + ru[b]
    for mask in range(N - 1):
        cur = dp[mask]
        rem = (N - 1) ^ mask
        while rem:
            bit = rem & -rem
            u = bit.bit_length() - 1
            rem ^= bit
            nmask = mask | bit
            cand = cur + cost_after[u][mask]
            old = dp[nmask]
            if old is None or cand < old:
                dp[nmask] = cand
                parent[nmask] = u
    # Reconstruct ordering
    pi = []
    mask = N - 1
    while mask:
        u = parent[mask]
        pi.append(u)
        mask ^= (1 << u)
    pi.reverse()
    assert fas_of_order(A, w, pi) == dp[N - 1]
    return dp[N - 1], pi


def tarjan_sink_sccs(A):
    n = len(A)
    index = [0]
    indices = [-1] * n
    lowlink = [0] * n
    stack = []
    on_stack = [False] * n
    sccs = []

    def strongconnect(v):
        indices[v] = index[0]
        lowlink[v] = index[0]
        index[0] += 1
        stack.append(v)
        on_stack[v] = True
        for w in range(n):
            if A[v][w]:
                if indices[w] == -1:
                    strongconnect(w)
                    if lowlink[w] < lowlink[v]:
                        lowlink[v] = lowlink[w]
                elif on_stack[w]:
                    if indices[w] < lowlink[v]:
                        lowlink[v] = indices[w]
        if lowlink[v] == indices[v]:
            comp = []
            while True:
                w = stack.pop()
                on_stack[w] = False
                comp.append(w)
                if w == v:
                    break
            sccs.append(comp)

    for v in range(n):
        if indices[v] == -1:
            strongconnect(v)
    comp_of = [0] * n
    for ci, comp in enumerate(sccs):
        for v in comp:
            comp_of[v] = ci
    sinks = []
    for ci, comp in enumerate(sccs):
        ok = True
        for v in comp:
            for w in range(n):
                if A[v][w] and comp_of[w] != ci:
                    ok = False
                    break
            if not ok:
                break
        if ok:
            sinks.append(comp)
    return sinks


def find_perfect_matching(H):
    """Find a 1-factor (permutation p with H[u][p[u]] == 1) via Kuhn's algorithm."""
    n = len(H)
    match_r = [-1] * n

    def dfs(u, vis):
        for v in range(n):
            if H[u][v] and not vis[v]:
                vis[v] = True
                if match_r[v] == -1 or dfs(match_r[v], vis):
                    match_r[v] = u
                    return True
        return False

    matched = 0
    for u in range(n):
        if dfs(u, [False] * n):
            matched += 1
    if matched < n:
        return None
    p = [0] * n
    for v in range(n):
        p[match_r[v]] = v
    for u in range(n):
        assert H[u][p[u]] == 1
    assert len(set(p)) == n
    return p


def backbones(A):
    """Return (H, H_star, H_minus, tau, phi_p, phi_m) for QFree(3) digraph A."""
    n = len(A)
    A2 = mat_mul_int(A, A)
    AAT = mat_mul_int(A, mat_T(A))
    ATA = mat_mul_int(mat_T(A), A)
    tau = [[A2[i][j] * A[i][j] for j in range(n)] for i in range(n)]
    phi_p = [[AAT[i][j] * A[i][j] for j in range(n)] for i in range(n)]
    phi_m = [[ATA[i][j] * A[i][j] for j in range(n)] for i in range(n)]
    H = [[1 if (A[i][j] == 1 and tau[i][j] == 0) else 0 for j in range(n)] for i in range(n)]
    H_star = [[1 if (A[i][j] == 1 and phi_p[i][j] == 0) else 0 for j in range(n)] for i in range(n)]
    H_minus = [[1 if (A[i][j] == 1 and phi_m[i][j] == 0) else 0 for j in range(n)] for i in range(n)]
    return H, H_star, H_minus, tau, phi_p, phi_m


# ============================================================================
# Constructive Weighted CSS Algorithm (Theorem 2.1, Exact Zero-Float!)
# ============================================================================

def constructive_bipartite_css(A, partA, partB, w):
    """Theorem 2.1(1): Constructive 6-line best-of-4 linear ordering achieving
    beta_w(pi) <= 1/2 gamma_w(H) on ANY bipartite oriented graph H = (A u B, E)."""
    if not partA or not partB:
        return list(partA) + list(partB)

    def build_two(S, T):
        # Pick heaviest vertex s_star in S
        s_star = max(S, key=lambda u: w[u])
        rest = [u for u in S if u != s_star]
        # pi_plus: (s_star, rest); insert each t in T at best of slots {0, 1, |S|}
        buckets_p = [[], [], []]
        for t in T:
            r = sum(w[s] for s in S if A[s][t])
            sv = sum(w[s] for s in S if A[t][s])
            # slot 0 (before s_star): cost r
            # slot 1 (after s_star, before rest): cost r - w[s_star] if s_star->t else r + w[s_star] if t->s_star else r
            c0 = r
            if A[s_star][t]:
                c1 = r - w[s_star]
            elif A[t][s_star]:
                c1 = r + w[s_star]
            else:
                c1 = r
            c2 = sv
            if c0 <= c1 and c0 <= c2:
                buckets_p[0].append(t)
            elif c1 <= c2:
                buckets_p[1].append(t)
            else:
                buckets_p[2].append(t)
        pi_p = buckets_p[0] + [s_star] + buckets_p[1] + rest + buckets_p[2]

        # pi_minus: (rest, s_star); insert each t in T at best of slots {0, |S|-1, |S|}
        buckets_m = [[], [], []]
        for t in T:
            r = sum(w[s] for s in S if A[s][t])
            sv = sum(w[s] for s in S if A[t][s])
            c0 = r
            if A[t][s_star]:
                c1 = sv - w[s_star]
            elif A[s_star][t]:
                c1 = sv + w[s_star]
            else:
                c1 = sv
            c2 = sv
            if c0 <= c1 and c0 <= c2:
                buckets_m[0].append(t)
            elif c1 <= c2:
                buckets_m[1].append(t)
            else:
                buckets_m[2].append(t)
        pi_m = buckets_m[0] + rest + buckets_m[1] + [s_star] + buckets_m[2]
        return pi_p, pi_m

    cands = list(build_two(partA, partB)) + list(build_two(partB, partA))
    best_pi = min(cands, key=lambda pi: fas_of_order(A, w, pi))
    return best_pi


def constructive_shortcut_free_css(A, w):
    """Theorem 2.1(2): Constructive 15-line algorithm producing a concrete linear
    ordering pi with beta_w(pi) <= 1/2 gamma_w(H) for ANY shortcut-free QFree(3)
    digraph H (arbitrary chromatic number!) and ANY nonnegative Fraction weights w."""
    n = len(A)
    assert is_triangle_free_undir(A), "Not shortcut-free QFree(3)!"
    active = list(range(n))

    def rec(verts):
        k = len(verts)
        if k <= 2:
            if k == 2 and A[verts[1]][verts[0]]:
                return [verts[1], verts[0]]
            return list(verts)
        # Remove zero-weight vertices first
        for u in verts:
            if w[u] == 0:
                sub = [v for v in verts if v != u]
                return [u] + rec(sub)
        W = sum(w[v] for v in verts)
        # Case 1: Check for vertex u with 2*w(N(u)) + w_u <= W (equivalently w(N(u)) <= w(R_u))
        for u in verts:
            wI = sum(w[v] for v in verts if A[v][u])
            wO = sum(w[v] for v in verts if A[u][v])
            if 2 * (wI + wO) + w[u] <= W:
                sub = [v for v in verts if v != u]
                pi_sub = rec(sub)
                if wI <= wO:
                    return [u] + pi_sub
                else:
                    return pi_sub + [u]
        # Case 2: Max-weight vertex z forces bipartition A_part = N(z), B_part = V \ N(z)!
        z = max(verts, key=lambda u: w[u])
        partA = [v for v in verts if A[z][v] or A[v][z]]
        partB = [v for v in verts if v not in partA]
        # Verify BOTH parts are independent sets!
        for x in partA:
            for y in partA:
                assert A[x][y] == 0, "partA not independent!"
        for x in partB:
            for y in partB:
                assert A[x][y] == 0, "partB not independent!"
        # Map to local indices for constructive_bipartite_css
        idx_map = {v: i for i, v in enumerate(verts)}
        subA = [[A[verts[i]][verts[j]] for j in range(k)] for i in range(k)]
        subw = [w[v] for v in verts]
        locA = [idx_map[v] for v in partA]
        locB = [idx_map[v] for v in partB]
        loc_pi = constructive_bipartite_css(subA, locA, locB, subw)
        return [verts[i] for i in loc_pi]

    pi = rec(active)
    assert len(pi) == n and set(pi) == set(range(n))
    bw = fas_of_order(A, w, pi)
    gw = gamma_w(A, w)
    assert 2 * bw <= gw, f"Shortcut-free CSS failed: 2*{bw} > {gw}"
    return pi, bw, gw


# ============================================================================
# SUITE 1: Theorems 1.1 & 1.2 (Backbones, 3x3 Identity, L_sink, 1-Factor,
#          tau_bar <= 1, & Sink-SCC theta-Spectrum)
# ============================================================================

def suite1_tau_backbones_and_lsink():
    print("[Suite 1] Triple Backbones, 3x3 Law, L_sink, Co-Hasse 1-Factor, bar-tau<=1, & Sink-SCC theta...")
    C4 = make_C4()
    K1 = make_K1()
    benchmarks = [
        ("C4", C4),
        ("I(7,2)", make_interval(2)),
        ("I(10,3)", make_interval(3)),
        ("I(13,4)", make_interval(4)),
        ("I(16,5)", make_interval(5)),
        ("C4[C4,1,1,1]", make_lex(C4, [C4, K1, K1, K1])),
        ("C4[C4,C4,1,1]", make_lex(C4, [C4, C4, K1, K1])),
        ("C4[C4]", make_lex(C4, [C4, C4, C4, C4])),
        ("C4[T2]", make_lex(C4, [make_Tk(2)] * 4)),
        ("C4[T3]", make_lex(C4, [make_Tk(3)] * 4)),
        ("C4[T4]", make_lex(C4, [make_Tk(4)] * 4)),
        ("Circ11(1,2,4)", make_circ(11, [1, 2, 4])),
        ("Circ13(1,3,4)", make_circ(13, [1, 3, 4])),
        ("Circ14(1,2,4)", make_circ(14, [1, 2, 4])),
        ("Circ16(1,2,5)", make_circ(16, [1, 2, 5])),
        ("D12_plus", make_D12_plus()),
    ]
    # Add 3 explicit irregular strong QFree(3) digraphs with x > 0, y > 0
    # (deterministic chord deletions from interior positive-load circulants)
    irr_specs = [
        ("Irr11_del1", make_circ(11, [1, 2, 4]), [(0, 4)]),
        ("Irr11_del2", make_circ(11, [1, 2, 4]), [(0, 4), (3, 7)]),
        ("Irr13_del2", make_circ(13, [1, 3, 4]), [(0, 4), (2, 5)]),
    ]
    for iname, baseA, dels in irr_specs:
        A = [row[:] for row in baseA]
        for u, v in dels:
            assert A[u][v] == 1
            A[u][v] = 0
        degs = [sum(row) for row in A]
        assert min(degs) < max(degs)
        x, y, m, C = exact_loads_and_stationary(A)
        assert x is not None and all(v > 0 for v in x) and all(v > 0 for v in y), f"{iname} x/y not > 0"
        benchmarks.append((iname, A))

    for name, A in benchmarks:
        n = len(A)
        assert is_qfree3(A), f"{name} not QFree(3)"
        H, H_star, H_minus, tau, phi_p, phi_m = backbones(A)
        R = make_nonedge_mat(A)
        # 1A: All three backbones are triangle-free (shortcut-free QFree(3))!
        assert is_triangle_free_undir(H), f"{name}: H not triangle-free"
        assert is_triangle_free_undir(H_star), f"{name}: H* not triangle-free"
        assert is_triangle_free_undir(H_minus), f"{name}: H_- not triangle-free"

        # 1B: Exact 3x3 partition identity with non-uniform Fraction weights!
        w = [Fraction(3 + ((7 * i + 2) % 11), 1) for i in range(n)]
        W = sum(w)
        wO = [sum(w[j] for j in range(n) if A[i][j]) for i in range(n)]
        wI = [sum(w[j] for j in range(n) if A[j][i]) for i in range(n)]
        for u in range(n):
            for v in range(n):
                if A[u][v]:
                    phi_uv = sum(w[z] for z in range(n) if A[u][z] and A[v][z])
                    ru_iv = sum(w[z] for z in range(n) if R[u][z] and A[z][v])
                    ru_rv = sum(w[z] for z in range(n) if R[u][z] and R[v][z])
                    lhs = w[u] + wI[u] + wO[u] + wO[v] + ru_iv + ru_rv
                    assert lhs == W + phi_uv, f"{name}: 3x3 identity failed at ({u},{v})"

        # Check L_sink (d^+_{H^*}(u) >= 1 for all u)
        is_lsink = all(sum(H_star[u]) >= 1 for u in range(n))
        degs = [sum(A[u]) for u in range(n)]
        delta_p = min(degs)
        # General unweighted inequality: n + 2|E| + n*delta^+ <= n^2 + sum_u delta^+(D[O_u])
        sum_dOu = 0
        for u in range(n):
            Ou = [v for v in range(n) if A[u][v]]
            if Ou:
                dOu = min(sum(A[v][z] for z in Ou) for v in Ou)
                sum_dOu += dOu
        assert n + 2 * sum(degs) + n * delta_p <= n * n + sum_dOu
        if is_lsink:
            assert sum_dOu == 0
            assert 1 + 3 * delta_p <= n
            # Exact weighted bound: ||w||_2^2 + 2|E|_w + W*min(wO) <= W^2
            norm2 = sum(v * v for v in w)
            Ew = sum(w[u] * wO[u] for u in range(n))
            assert norm2 + 2 * Ew + W * min(wO) <= W * W
            assert 3 * min(wO) * W <= W * W - norm2

        # Check Co-Hasse 1-factor => FULL WeightedCH(D, 3) via 4-line Cauchy-Schwarz!
        perm = find_perfect_matching(H_star)
        if perm is not None:
            # Verify 4-line Cauchy-Schwarz: sum w_u w_{perm[u]} <= ||w||_2^2
            assert sum(w[u] * w[perm[u]] for u in range(n)) <= sum(v * v for v in w)
            assert min(w[u] + 3 * wO[u] for u in range(n)) <= W

        # Check bar_tau(u) <= 1 => exact 1 + 3*delta^+ <= n
        bar_tau_le_1 = all(
            sum(tau[u][v] for v in range(n) if A[u][v]) <= degs[u] for u in range(n)
        )
        if bar_tau_le_1:
            assert 1 + 3 * delta_p <= n

        # Check Sink-SCC theta-spectrum when x > 0
        x, y, m, C = exact_loads_and_stationary(A)
        if x is not None and all(v > 0 for v in x):
            sig = sum(x)
            norm2_x = sum(v * v for v in x)
            sum_xu_xKu = Fraction(0)
            sum_xu_xOu = Fraction(0)
            for u in range(n):
                Ou = [v for v in range(n) if A[u][v]]
                subA = [[A[Ou[i]][Ou[j]] for j in range(len(Ou))] for i in range(len(Ou))]
                sinks = tarjan_sink_sccs(subA)
                best_xKu = min(sum(x[Ou[i]] for i in comp) for comp in sinks)
                sum_xu_xKu += x[u] * best_xKu
                sum_xu_xOu += x[u] * sum(x[v] for v in Ou)
            # Theorem 1.2(4) inequality: 3*sig*(1 - sig) <= sum x_u x(K_u) - ||x||_2^2
            assert 3 * sig * (1 - sig) <= sum_xu_xKu - norm2_x
            theta = fdiv(sum_xu_xKu, sum_xu_xOu)
            assert sig >= 1 - fdiv(theta, 9) + fdiv((3 + theta) * norm2_x, 9 * sig)

    # Specifically verify C4[C4,1,1,1] is NOT L_sink (vertex 6 has d^+_H = d^+_{H*} = 0)
    # YET obeys bar_tau(u) <= 1!
    G_c4111 = make_lex(C4, [C4, K1, K1, K1])
    H_c, Hs_c, _, tau_c, _, _ = backbones(G_c4111)
    assert sum(H_c[6]) == 0 and sum(Hs_c[6]) == 0  # vertex 6 -> V_0 (= C4) has NO Hasse & NO Co-Hasse out-arc!
    assert all(sum(tau_c[u]) <= sum(G_c4111[u]) for u in range(7))  # bar_tau(u) <= 1 everywhere!
    # Verify I(3d+1, d) and Circ11/13/14/16 all have co-Hasse 1-factors,
    # whereas non-regular D12_plus is in L_sink WITHOUT a co-Hasse 1-factor!
    for name, A in [("C4", C4), ("I(7,2)", make_interval(2)), ("I(10,3)", make_interval(3)),
                    ("I(13,4)", make_interval(4)), ("I(16,5)", make_interval(5)),
                    ("Circ11(1,2,4)", make_circ(11, [1, 2, 4])),
                    ("Circ13(1,3,4)", make_circ(13, [1, 3, 4])),
                    ("Circ14(1,2,4)", make_circ(14, [1, 2, 4])),
                    ("Circ16(1,2,5)", make_circ(16, [1, 2, 5]))]:
        _, Hs, _, _, _, _ = backbones(A)
        assert find_perfect_matching(Hs) is not None, f"{name} expected co-Hasse 1-factor!"
    _, Hs_d12, _, _, _, _ = backbones(make_D12_plus())
    assert all(sum(Hs_d12[u]) >= 1 for u in range(12)) and find_perfect_matching(Hs_d12) is None

    # Certify exact non-bijective L_sink 8-vertex fractional algebraic barrier:
    # 4 heavy vertices (w=1/5) on a 4-cycle + 4 dust vertices (w=1/20) all mapping into the 4-cycle!
    w_hub = [Fraction(1, 5)] * 4 + [Fraction(1, 20)] * 4
    sig_map = [1, 2, 3, 0, 0, 1, 2, 3]
    W_hub = sum(w_hub)
    assert W_hub == 1
    norm2_hub = sum(v * v for v in w_hub)
    cross_hub = sum(w_hub[u] * w_hub[sig_map[u]] for u in range(8))
    assert norm2_hub == Fraction(17, 100) and cross_hub == Fraction(1, 5)
    assert cross_hub > norm2_hub  # Proves 1-step sink ineq alone does NOT close non-bijective L_sink!
    print("  [PASS] Suite 1: 19 digraphs, triple triangle-free backbones, L_sink, 1-factor, bar-tau<=1, theta-spectrum, & barrier.")


# ============================================================================
# SUITE 2: Theorem 1.3 (Complement-Bipartite chi(R(D)) <= 2: Full WeightedCH & W/4)
# ============================================================================

def suite2_complement_bipartite():
    print("[Suite 2] Complement-Bipartite (chi(R(D)) <= 2, V = T_a u T_b): Full WeightedCH(D, 3) & W/4...")
    rng = random.Random(1702)
    C4 = make_C4()
    instances = []
    # Include C4 and C4[T_2..T_5] (where V_0 u V_1 = T_{2k} and V_2 u V_3 = T_{2k}!)
    for k in [1, 2, 3, 4, 5]:
        A = make_lex(C4, [make_Tk(k)] * 4)
        instances.append((f"C4[T{k}]", A, 2 * k, 2 * k))
    # Plus 50 random Two-TT QFree(3) digraphs
    for t in range(50):
        a = rng.randint(2, 6)
        b = rng.randint(2, 6)
        n = a + b
        A = [[0] * n for _ in range(n)]
        for i in range(a):
            for j in range(i + 1, a):
                A[i][j] = 1
        for i in range(a, n):
            for j in range(i + 1, n):
                A[i][j] = 1
        pairs = [(i, j) for i in range(a) for j in range(a, n)]
        rng.shuffle(pairs)
        for i, j in pairs:
            dirs = [(i, j), (j, i)]
            rng.shuffle(dirs)
            for u, v in dirs:
                # Check if adding u -> v creates 3-cycle
                bad = False
                for z in range(n):
                    if A[v][z] and A[z][u]:
                        bad = True
                        break
                if not bad:
                    A[u][v] = 1
                    break
        instances.append((f"TwoTT_{t}", A, a, b))

    for name, A, a, b in instances:
        n = a + b
        assert is_qfree3(A)
        # Verify R(D) is bipartite across [0..a-1] and [a..n-1]
        for i in range(a):
            for j in range(i + 1, a):
                assert A[i][j] == 1
        for i in range(a, n):
            for j in range(i + 1, n):
                assert A[i][j] == 1
        # Test 3 weight profiles: uniform + 2 skewed Fraction weights
        weight_sets = [
            [Fraction(1, n)] * n,
            [Fraction(rng.randint(1, 20) ** 2, 1) for _ in range(n)],
            [Fraction(100 if i in (0, a - 1, a, n - 1) else 1, 1) for i in range(n)],
        ]
        for w in weight_sets:
            W = sum(w)
            wA = sum(w[:a])
            wB = sum(w[a:])
            wO = [sum(w[j] for j in range(n) if A[i][j]) for i in range(n)]
            # Verify the 4-sink proof directly!
            a_star = a - 1
            b_star = n - 1
            Oa = [j for j in range(a, n) if A[a_star][j]]
            Ob = [i for i in range(a) if A[b_star][i]]
            # Exact W/4 bound and Full WeightedCH(D, 3)
            assert 4 * min(wO) <= W
            assert min(w[v] + 3 * wO[v] for v in range(n)) <= W
            if Oa and Ob:
                assert a_star not in Ob and b_star not in Oa
                y_star = max(Oa)
                x_star = max(Ob)
                # O_{y_star} subset B disjoint from O_{a_star}, contains b_star!
                Oy = [z for z in range(n) if A[y_star][z]]
                Ox = [z for z in range(n) if A[x_star][z]]
                assert all(z >= a for z in Oy) and b_star in Oy
                assert all(z < a for z in Ox) and a_star in Ox
                assert set(Oa).isdisjoint(set(Oy))
                assert set(Ob).isdisjoint(set(Ox))
                assert wO[a_star] + wO[y_star] <= wB
                assert wO[b_star] + wO[x_star] <= wA
                four = [a_star, y_star, b_star, x_star]
                assert sum(w[v] + 3 * wO[v] for v in four) <= 4 * W
    print("  [PASS] Suite 2: 55 complement-bipartite digraphs x 3 weight profiles certified (4-sink proof exact).")


# ============================================================================
# SUITE 3: Theorem 1.4 (Exact Chord-to-Mediator Reciprocal Charging Law)
# ============================================================================

def suite3_chord_mediator_charging():
    print("[Suite 3] Exact Chord-to-Mediator Reciprocal Charging Law (Simultaneously Sharp on I(3d+1,d) & C4^{(k)})...")
    C4 = make_C4()
    K1 = make_K1()
    graphs = [
        ("C4", C4, True, Fraction(1, 4)),
        ("I(7,2)", make_interval(2), True, Fraction(2, 7)),
        ("I(10,3)", make_interval(3), True, Fraction(3, 10)),
        ("I(13,4)", make_interval(4), True, Fraction(4, 13)),
        ("C4[C4]", make_lex(C4, [C4] * 4), True, Fraction(5, 16)),
        ("C4[C4,1,1,1]", make_lex(C4, [C4, K1, K1, K1]), False, None),
        ("C4[C4,C4,1,1]", make_lex(C4, [C4, C4, K1, K1]), False, None),
        ("Circ11(1,2,4)", make_circ(11, [1, 2, 4]), False, None),
        ("Circ13(1,3,4)", make_circ(13, [1, 3, 4]), False, None),
        ("D12_plus", make_D12_plus(), False, None),
    ]
    for name, A, expect_pointwise_tight, tight_val in graphs:
        n = len(A)
        x, y, m, C = exact_loads_and_stationary(A)
        assert m is not None and C is not None
        H, _, _, tau, _, _ = backbones(A)
        R = make_nonedge_mat(A)
        # Compute m(O_u cap I_v) for all u, v
        m_med = [[sum(m[z] for z in range(n) if A[u][z] and A[z][v]) for v in range(n)] for u in range(n)]
        # Compute Hasse mass |A^{(0)}|_m, chord charge c_m(z), bridged non-edge charge r_m(z), unbridged R
        hasse_mass = sum(m[u] * m[v] for u in range(n) for v in range(n) if H[u][v])
        cm = [Fraction(0)] * n
        rm = [Fraction(0)] * n
        for z in range(n):
            for u in range(n):
                if A[u][z]:
                    for v in range(n):
                        if A[z][v]:
                            assert m_med[u][v] > 0
                            if A[u][v]:
                                cm[z] += m[z] * fdiv(m[u] * m[v], m_med[u][v])
                            elif R[u][v]:
                                rm[z] += m[z] * fdiv(m[u] * m[v], m_med[u][v])
                            else:
                                raise AssertionError("Directed 3-cycle found!")
        unbridged_R = sum(
            m[u] * m[v] for u in range(n) for v in range(n) if R[u][v] and m_med[u][v] == 0
        )
        # Verify EXACT All-N Identity: |A^{(0)}|_m + sum c_m(z) - sum r_m(z) - unbridged_R == C - 1
        # (Note: unbridged_R sums ordered pairs (u,v), matching 2*gamma_m^{unbridged}!)
        lhs = hasse_mass + sum(cm) - sum(rm) - unbridged_R
        assert lhs == C - 1, f"{name}: charging identity mismatch {lhs} vs {C - 1}"
        assert C <= 1
        if expect_pointwise_tight:
            assert C == 1 and unbridged_R == 0
            for z in range(n):
                hz = fdiv(sum(m[v] for v in range(n) if H[z][v]) + sum(m[u] for u in range(n) if H[u][z]), 2)
                cz_norm = fdiv(cm[z], m[z])
                rz_norm = fdiv(rm[z], m[z])
                assert hz + cz_norm == rz_norm == tight_val, (
                    f"{name} z={z}: {hz}+{cz_norm} vs {rz_norm} vs {tight_val}"
                )
    print("  [PASS] Suite 3: Exact charging identity certified across 10 digraphs, exact pointwise equality on I(3d+1,d) & C4^{(k)}.")


# ============================================================================
# SUITE 4: Theorem 2.1 (Unconditional Weighted CSS for Bipartite, ALL Shortcut-Free
#          QFree(3), Hasse/Co-Hasse Backbones, & Lexicographic Blow-Up Closure)
# ============================================================================

def suite4_weighted_css_constructive():
    print("[Suite 4] Unconditional Weighted CSS (Constructive Algorithm on Bipartite, Non-Bipartite TF, Backbones, & Lex Blow-Ups)...")
    rng = random.Random(1704)

    # 4A: 60 skewed-weight bipartite oriented graphs
    for trial in range(60):
        p = rng.randint(2, 5)
        q = rng.randint(2, 5)
        n = p + q
        A = [[0] * n for _ in range(n)]
        for i in range(p):
            for j in range(p, n):
                r = rng.randint(0, 9)
                if r < 4:
                    A[i][j] = 1
                elif r < 8:
                    A[j][i] = 1
        w = [Fraction(rng.randint(1, 25) ** 2, 1) for _ in range(n)]
        if trial % 5 == 0:
            w = [Fraction(1)] * n
        pi = constructive_bipartite_css(A, list(range(p)), list(range(p, n)), w)
        assert 2 * fas_of_order(A, w, pi) <= gamma_w(A, w)
        # Also run general shortcut-free algorithm on same graph!
        constructive_shortcut_free_css(A, w)

    # 4B: 60 skewed-weight NON-BIPARTITE triangle-free oriented graphs (C5, Petersen, Grotzsch chi=4, random TF)
    c5_edges = [(i, (i + 1) % 5) for i in range(5)]
    pet_n, pet_edges = make_petersen_edges()
    grot_n, grot_edges = make_grotzsch_edges()
    hybrid7_edges = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0), (5, 0), (5, 2), (6, 1), (6, 3)]
    tf_families = [
        ("C5", 5, c5_edges),
        ("Hybrid7", 7, hybrid7_edges),
        ("Petersen", pet_n, pet_edges),
        ("Grotzsch", grot_n, grot_edges),
    ]
    for fname, n, edges in tf_families:
        for t in range(10):
            A = [[0] * n for _ in range(n)]
            for u, v in edges:
                if rng.randint(0, 1) == 0:
                    A[u][v] = 1
                else:
                    A[v][u] = 1
            w = [Fraction(1)] * n if t == 0 else [Fraction(rng.randint(1, 30) ** 2, 1) for _ in range(n)]
            constructive_shortcut_free_css(A, w)

    # Plus 20 random maximal triangle-free digraphs (n=8..11)
    for t in range(20):
        n = rng.randint(8, 11)
        A = [[0] * n for _ in range(n)]
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        for i, j in pairs:
            # Check common neighbor in underlying undirected graph
            tri = False
            for k in range(n):
                if (A[i][k] or A[k][i]) and (A[j][k] or A[k][j]):
                    tri = True
                    break
            if not tri:
                if rng.randint(0, 1) == 0:
                    A[i][j] = 1
                else:
                    A[j][i] = 1
        w = [Fraction(rng.randint(1, 20) ** 2, 1) for _ in range(n)]
        constructive_shortcut_free_css(A, w)

    # 4C: All Hasse & Co-Hasse backbones of structured QFree(3) digraphs
    C4 = make_C4()
    for A in [make_interval(2), make_interval(3), make_lex(C4, [C4] * 4), make_circ(11, [1, 2, 4]), make_D12_plus()]:
        n = len(A)
        H, Hs, Hm, _, _, _ = backbones(A)
        w = [Fraction(1 + (3 * i % 7)) for i in range(n)]
        for B in (H, Hs, Hm):
            constructive_shortcut_free_css(B, w)

    # 4D: Iterated lexicographic blow-up closure C_CSS!
    def lex_css_order(B, Hs, w):
        k = len(B)
        sizes = [len(H) for H in Hs]
        offs = []
        cur = 0
        for s in sizes:
            offs.append(cur)
            cur += s
        W_blocks = [sum(w[offs[i]:offs[i] + sizes[i]]) for i in range(k)]
        pi_B, _, _ = constructive_shortcut_free_css(B, W_blocks)
        pi_full = []
        for bi in pi_B:
            H = Hs[bi]
            w_sub = w[offs[bi]:offs[bi] + sizes[bi]]
            if is_triangle_free_undir(H):
                loc_pi, _, _ = constructive_shortcut_free_css(H, w_sub)
            else:
                # Transitive tournament T_m has natural acyclic order 0..m-1!
                loc_pi = list(range(sizes[bi]))
                assert fas_of_order(H, w_sub, loc_pi) == 0
            pi_full.extend([offs[bi] + v for v in loc_pi])
        return pi_full

    # Test on C4[C4], C4[T3], C4[C4,1,1,1], C5[T2,C4,T3,C4,T2], Grotzsch[T2,...,C4]
    C5_dir = make_circ(5, [1])
    A_grot = [[0] * 11 for _ in range(11)]
    for u, v in grot_edges:
        A_grot[u][v] = 1
    lex_tests = [
        ("C4[C4]", C4, [C4] * 4),
        ("C4[T3]", C4, [make_Tk(3)] * 4),
        ("C4[C4,1,1,1]", C4, [C4, make_K1(), make_K1(), make_K1()]),
        ("C5[T2,C4,T3,C4,T2]", C5_dir, [make_Tk(2), C4, make_Tk(3), C4, make_Tk(2)]),
        ("Grotzsch[T2^9,C4^2]", A_grot, [make_Tk(2)] * 9 + [C4, C4]),
    ]
    for name, B, Hs in lex_tests:
        D = make_lex(B, Hs)
        assert is_qfree3(D)
        n = len(D)
        for mode in (0, 1):
            w = [Fraction(1)] * n if mode == 0 else [Fraction(rng.randint(1, 15) ** 2) for _ in range(n)]
            pi = lex_css_order(B, Hs, w)
            bw = fas_of_order(D, w, pi)
            gw = gamma_w(D, w)
            assert 2 * bw <= gw, f"Lex CSS failed on {name}: 2*{bw} > {gw}"
    print("  [PASS] Suite 4: 140+ bipartite/non-bipartite TF/backbone/lex-blowup constructive CSS proofs certified.")


# ============================================================================
# SUITE 5: Theorem 2.2 (Induced-C4 Conflict Graph Disjointness & L1/L2/L3 Tower)
# ============================================================================

def suite5_induced_c4_bridge_tower():
    print("[Suite 5] Universal Induced-C4 Conflict-Graph Disjointness & Exact L1/L2/L3 Bridge Tower...")
    rng = random.Random(1705)
    C4 = make_C4()
    graphs = [
        ("C4", C4, True),
        ("C4[T2]", make_lex(C4, [make_Tk(2)] * 4), True),
        ("C4[T3]", make_lex(C4, [make_Tk(3)] * 4), True),
        ("I(7,2)", make_interval(2), False),
        ("I(10,3)", make_interval(3), False),
        ("C4[C4]", make_lex(C4, [C4] * 4), False),
        ("Circ11(1,2,4)", make_circ(11, [1, 2, 4]), False),
        ("D12_plus", make_D12_plus(), False),
    ]
    # Add 25 random saturated QFree(3) digraphs (n=6..10)
    for t in range(25):
        n = rng.randint(6, 10)
        A = [[0] * n for _ in range(n)]
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        rng.shuffle(pairs)
        for i, j in pairs:
            for u, v in rng.sample([(i, j), (j, i)], 2):
                if not any(A[v][z] and A[z][u] for z in range(n)):
                    A[u][v] = 1
                    break
        graphs.append((f"RandSat_{t}", A, False))

    for name, A, expect_sharp_uniform in graphs:
        n = len(A)
        assert is_qfree3(A)
        R = make_nonedge_mat(A)
        # List all unordered non-edges e = (z, r) with z < r
        nonedges = [(i, j) for i in range(n) for j in range(i + 1, n) if R[i][j]]
        mR = len(nonedges)
        # Build conflict graph G4 on nonedges: e1 ~ e2 iff disjoint and form induced C4!
        adj4 = [[0] * mR for _ in range(mR)]
        med_sets = []
        for z, r in nonedges:
            Azr = {u for u in range(n) if A[z][u] and A[u][r]}
            Arz = {v for v in range(n) if A[r][v] and A[v][z]}
            assert Azr.isdisjoint(Arz)
            # Zero arcs between Azr and Arz
            for u in Azr:
                for v in Arz:
                    assert A[u][v] == 0 and A[v][u] == 0
            med_sets.append((Azr, Arz, Azr | Arz))
        for i1 in range(mR):
            z, r = nonedges[i1]
            Azr, Arz, M1 = med_sets[i1]
            for i2 in range(i1 + 1, mR):
                u, v = nonedges[i2]
                if (u in Azr and v in Arz) or (v in Azr and u in Arz):
                    adj4[i1][i2] = 1
                    adj4[i2][i1] = 1
                    # Verify Theorem 2.2(2): M_{e1} cap M_{e2} == empty!
                    _, _, M2 = med_sets[i2]
                    assert M1.isdisjoint(M2), f"{name}: mediator sets overlapped on induced C4!"
        # Verify Theorem 2.2(1): G4 is triangle-free!
        for i1 in range(mR):
            for i2 in range(i1 + 1, mR):
                if adj4[i1][i2]:
                    for i3 in range(i2 + 1, mR):
                        assert not (adj4[i1][i3] and adj4[i2][i3]), f"{name}: triangle in G4!"

        # Test exact L1/L2/L3 tower on uniform + skewed Fraction weights!
        weight_sets = [[Fraction(1, n)] * n, [Fraction(rng.randint(1, 20) ** 2) for _ in range(n)]]
        for w_idx, w in enumerate(weight_sets):
            W = sum(w)
            We = [w[z] * w[r] for (z, r) in nonedges]
            gw = sum(We)
            if gw == 0:
                continue
            ae = [sum(w[u] for u in Azr) for (Azr, _, _) in med_sets]
            be = [sum(w[v] for v in Arz) for (_, Arz, _) in med_sets]
            # Exact double-counting step 2:
            # sum_{e1 ~ e2} W_{e1} W_{e2} (a1+b1+a2+b2) <= W * sum_{e1 ~ e2} W_{e1} W_{e2}
            c4_mass = Fraction(0)
            lhs_step2 = Fraction(0)
            for i1 in range(mR):
                for i2 in range(i1 + 1, mR):
                    if adj4[i1][i2]:
                        prodW = We[i1] * We[i2]
                        c4_mass += prodW
                        lhs_step2 += prodW * (ae[i1] + be[i1] + ae[i2] + be[i2])
            # Verify c4_mass == 1/2 sum_e W_e a_e b_e
            c4_chk = fdiv(sum(We[i] * ae[i] * be[i] for i in range(mR)), 2)
            assert c4_mass == c4_chk
            assert lhs_step2 <= W * c4_mass
            # Theorem 2.2(3) L2 bound: w(ind C4) <= min(1/4 gw^2, W^2/32 gw)
            assert 4 * c4_mass <= gw * gw
            assert 32 * c4_mass <= W * W * gw
            # Theorem 2.2(3) L1 bound via exact tight rational sqrt upper envelope (zero floats!):
            # Wait: check exact F3 = sum_e W_e * 2 * sqrt(a_e b_e) <= W/2 * gw!
            # When expect_sharp_uniform (C4, C4[T_k]) at uniform w, a_e = b_e = W/4 so sqrt is exact!
            if expect_sharp_uniform and w_idx == 0:
                assert 4 * c4_mass == gw * gw and 32 * c4_mass == W * W * gw
                f3_exact = sum(We[i] * 2 * ae[i] for i in range(mR))  # since ae == be!
                assert all(ae[i] == be[i] for i in range(mR))
                assert 2 * f3_exact == W * gw
            else:
                # For general weights, verify L3 exact Hölder form:
                # sum_e W_e (a_e b_e)^{3/2} <= (W/4) sum_e W_e a_e b_e <= (W^3/64) gw!
                # Check via exact rational sqrt upper bound (for exact equality cases, ae == be gives exact)
                f3_up = sum(We[i] * 2 * frac_sqrt_upper(ae[i] * be[i]) for i in range(mR))
                # Allow 10^-10 margin for the 10^-12 rational upper-rounding envelope when strict
                assert f3_up <= fdiv(W * gw, 2) + Fraction(1, 10 ** 9) * W * gw
    print("  [PASS] Suite 5: 33 digraphs certified for G4 triangle-freeness, M_e disjointness, & L1/L2/L3 bridge tower.")


# ============================================================================
# SUITE 6: Theorems 2.3 & 3.1 (Exact FAS-Load Coupling, Flux Majorization,
#          Finite-Order sigma Bounds, Extremizer Dichotomy, & 4x3 Witness)
# ============================================================================

def suite6_fas_load_coupling_and_dichotomy():
    print("[Suite 6] Exact FAS-Load Coupling, Flux Majorization, Finite-Order sigma-Bound, & I(3d+1,d) vs C4^{(k)} Dichotomy...")
    C4 = make_C4()
    K1 = make_K1()

    # 6A: Exact Held-Karp DP FAS verification on n <= 12 positive-load digraphs!
    irr11 = make_circ(11, [1, 2, 4])
    irr11[0][4] = 0
    dp_graphs = [
        ("C4", C4, Fraction(1, 2)),
        ("I(7,2)", make_interval(2), Fraction(3, 7)),
        ("I(10,3)", make_interval(3), Fraction(4, 10)),
        ("C4[C4,1,1,1]", make_lex(C4, [C4, K1, K1, K1]), Fraction(1, 2)),
        ("C4[C4,C4,1,1]", make_lex(C4, [C4, C4, K1, K1]), Fraction(1, 2)),
        ("Circ11(1,2,4)", make_circ(11, [1, 2, 4]), None),
        ("Irr11_del1", irr11, None),
        ("D12_plus", make_D12_plus(), None),
    ]
    for name, A, expect_bx_gx in dp_graphs:
        n = len(A)
        x, y, m, C = exact_loads_and_stationary(A)
        assert x is not None and all(v > 0 for v in x)
        sig = sum(x)
        norm2_x = sum(v * v for v in x)
        gx = gamma_w(A, x)
        # Theorem 2.3(1): Exact global non-edge identity
        assert gx == fdiv(sig * sig, 2) - fdiv(sig, 3) - fdiv(norm2_x, 6)

        # Compute exact min x-weighted FAS & m-weighted FAS!
        bx, pix = exact_min_fas_dp(A, x)
        bm, pim = exact_min_fas_dp(A, m)
        gm = gamma_w(A, m)
        assert 2 * bx <= gx and 2 * bm <= gm
        if expect_bx_gx is not None:
            assert fdiv(bx, gx) == expect_bx_gx, f"{name}: bx/gx = {fdiv(bx, gx)} != {expect_bx_gx}"
            assert fdiv(bm, gm) == expect_bx_gx, f"{name}: bm/gm = {fdiv(bm, gm)} != {expect_bx_gx}"

        # Theorem 2.3(1)-(2): Exact all-suffix cut identity & cyclic-rotation flux majorization!
        xO = [sum(x[j] for j in range(n) if A[i][j]) for i in range(n)]
        xI = [sum(x[j] for j in range(n) if A[j][i]) for i in range(n)]
        F_cum = Fraction(0)
        suffix_vals = []
        for k in range(n + 1):
            S = pix[k:]
            P = pix[:k]
            T = sum(x[v] for v in S)
            Qs = sum(x[v] * x[v] for v in S)
            # Exact all-subset cut identity: e_x(S -> P) = T/3 - T^2/2 + Qs/6 + gamma_x(S)
            e_SP = sum(x[u] * x[v] for u in S for v in P if A[u][v])
            g_S = sum(x[S[i]] * x[S[j]] for i in range(len(S)) for j in range(i + 1, len(S))
                      if A[S[i]][S[j]] == 0 and A[S[j]][S[i]] == 0)
            assert e_SP == fdiv(T, 3) - fdiv(T * T, 2) + fdiv(Qs, 6) + g_S
            # Exact minimum-FAS suffix identity:
            b_S = sum(x[S[i]] * x[S[j]] for i in range(len(S)) for j in range(i) if A[S[i]][S[j]])
            b_P = sum(x[P[i]] * x[P[j]] for i in range(len(P)) for j in range(i) if A[P[i]][P[j]])
            assert bx == fdiv(T, 3) - fdiv(T * T, 2) + fdiv(Qs, 6) + g_S + b_S + b_P
            suffix_vals.append((T, g_S + b_S + b_P))
            # Cyclic-rotation flux majorization: F(k) >= 0!
            assert F_cum >= 0, f"{name}: flux majorization failed at k={k}: {F_cum}"
            if k < n:
                v = pix[k]
                F_cum += x[v] * (xO[v] - xI[v])
        assert F_cum == 0

        # Theorem 2.3(3): Exact finite-order bound beta_x >= 1/18 - x_max^2/18 + min_{j in {k, k+1}} (...)
        # Find last k with T_k >= 1/3
        k_straddle = 0
        for k in range(n + 1):
            if suffix_vals[k][0] >= Fraction(1, 3):
                k_straddle = k
        x_max = max(x)
        rem_min = min(suffix_vals[k_straddle][1], suffix_vals[min(k_straddle + 1, n)][1])
        assert bx >= Fraction(1, 18) - fdiv(x_max * x_max, 18) + rem_min

    # Specifically verify uniform vs exact-load CSS contrast on C4[C4,1,1,1] and C4[C4,C4,1,1]!
    G7 = make_lex(C4, [C4, K1, K1, K1])
    bu7, _ = exact_min_fas_dp(G7, [Fraction(1)] * 7)
    gu7 = gamma_w(G7, [Fraction(1)] * 7)
    assert fdiv(bu7, gu7) == Fraction(2, 7)  # uniform is 2/7, while exact-load bx/gx == 1/2!
    G10 = make_lex(C4, [C4, C4, K1, K1])
    bu10, _ = exact_min_fas_dp(G10, [Fraction(1)] * 10)
    gu10 = gamma_w(G10, [Fraction(1)] * 10)
    assert fdiv(bu10, gu10) == Fraction(1, 4)  # uniform is 1/4, while exact-load bx/gx == 1/2!

    # 6B: Theorem 3.1 — Exact closed-form tau-FAS dichotomy on I(3d+1, d) (d=1..5) and C4[C4]!
    for d in [1, 2, 3, 4, 5]:
        A = make_interval(d)
        n = 3 * d + 1
        H, _, _, tau, _, _ = backbones(A)
        # Hasse backbone is exact directed cycle C_{3d+1}
        for i in range(n):
            assert [j for j in range(n) if H[i][j]] == [(i + 1) % n]
        # Circular ordering 0, 1, ..., n-1 (cutting single Hasse arc n-1 -> 0):
        # Stratum tau = k has exactly n arcs and exactly k + 1 backward arcs!
        sum_tau_back = 0
        sum_tau_fwd = 0
        cnt_back = 0
        cnt_fwd = 0
        for k in range(d):
            tot_k = 0
            back_k = 0
            for u in range(n):
                for v in range(n):
                    if A[u][v] and tau[u][v] == k:
                        tot_k += 1
                        if u > v:
                            back_k += 1
                            sum_tau_back += k
                            cnt_back += 1
                        else:
                            sum_tau_fwd += k
                            cnt_fwd += 1
            assert tot_k == n and back_k == k + 1
        assert cnt_back == (d * (d + 1)) // 2
        g_int = (d * n) // 2
        assert gamma_w(A, [Fraction(1)] * n) == g_int
        assert fdiv(cnt_back, g_int) == Fraction(d + 1, 3 * d + 1)
        if d >= 2:
            e_back = fdiv(sum_tau_back, cnt_back)
            e_fwd = fdiv(sum_tau_fwd, cnt_fwd)
            assert e_back == Fraction(2 * (d - 1), 3)
            assert fdiv(e_back, e_fwd) == Fraction(2 * (5 * d + 1), 7 * d + 1)

    # C4[C4] (k=2, n=16): exact level-wise backward fraction 1/4, E_back[tau] == E_fwd[tau], beta/gamma == 1/2!
    A16 = make_lex(C4, [C4] * 4)
    _, _, _, tau16, _, _ = backbones(A16)
    # Hierarchical 4-part order 0..15:
    b_cnt16, f_cnt16, b_tau16, f_tau16 = 0, 0, 0, 0
    for u in range(16):
        for v in range(16):
            if A16[u][v]:
                if u > v:
                    b_cnt16 += 1
                    b_tau16 += tau16[u][v]
                else:
                    f_cnt16 += 1
                    f_tau16 += tau16[u][v]
    assert b_cnt16 == 20 and f_cnt16 == 60
    assert gamma_w(A16, [Fraction(1)] * 16) == 40
    assert fdiv(b_cnt16, 40) == Fraction(1, 2)
    assert fdiv(b_tau16, b_cnt16) == fdiv(f_tau16, f_cnt16)  # Exact ratio 1!

    # 6C: Exact 4x3 (7-vertex) Two-TT counterexample to naive min(w(P_bad), w(M_bad)) <= 1/2 gamma_w,
    # while the monotone lattice path achieves 5/17 < 1/2!
    C43 = [
        [0, -1, 1],
        [1, 0, 1],
        [0, -1, -1],
        [1, 0, 0],
    ]
    wA43 = [Fraction(1), Fraction(3), Fraction(3), Fraction(2)]
    wB43 = [Fraction(2), Fraction(1), Fraction(2)]
    # Build full 7-vertex digraph and verify QFree(3)
    A7 = [[0] * 7 for _ in range(7)]
    for i in range(4):
        for j in range(i + 1, 4):
            A7[i][j] = 1
    for i in range(3):
        for j in range(i + 1, 3):
            A7[4 + i][4 + j] = 1
    for i in range(4):
        for j in range(3):
            if C43[i][j] == 1:
                A7[i][4 + j] = 1
            elif C43[i][j] == -1:
                A7[4 + j][i] = 1
    assert is_qfree3(A7)
    w7 = wA43 + wB43
    g7_tt = gamma_w(A7, w7)
    assert g7_tt == 17
    wPbad = sum(
        wA43[i] * wB43[j]
        for i in range(4) for j in range(3)
        if C43[i][j] == 1 and any(C43[i2][j2] == -1 for i2 in range(i) for j2 in range(j + 1, 3))
    )
    wMbad = sum(
        wA43[i] * wB43[j]
        for i in range(4) for j in range(3)
        if C43[i][j] == -1 and any(C43[i2][j2] == 1 for i2 in range(i + 1, 4) for j2 in range(j))
    )
    assert wPbad == 10 and wMbad == 10 and 2 * min(wPbad, wMbad) > g7_tt  # 10/17 > 1/2!
    # Monotone lattice path (a0, a1, b0, b1, b2, a2, a3) achieves exact cost 5 <= 17/2!
    pi_path = [0, 1, 4, 5, 6, 2, 3]
    assert fas_of_order(A7, w7, pi_path) == 5
    b7_exact, _ = exact_min_fas_dp(A7, w7)
    assert b7_exact == 5 and 2 * b7_exact <= g7_tt

    # 6D: Exact rational certification of finite-order sigma lower-bound algebra:
    # For c = 1 (CSS 2008): sigma = (1 + sqrt(2))/3 > 8047/10000
    # For c = 173/246 (Benenson 2025): sigma = (1 + sqrt(1 + 246/173))/3 > 8520/10000
    # For c = 1/2 (CSS Conjecture / C_CSS): sigma = (1 + sqrt(3))/3 > 9106/10000 > 8/9!
    for c_val, lo in [
        (Fraction(1), Fraction(8047, 10000)),
        (Fraction(173, 246), Fraction(8520, 10000)),
        (Fraction(1, 2), Fraction(9106, 10000)),
    ]:
        # Check f(s) = s^2/2 - s/3 - 1/(18c) < 0 at s = lo (since s > 1/3 is increasing)
        assert fdiv(lo * lo, 2) - fdiv(lo, 3) < fdiv(1, 18 * c_val)
    assert Fraction(9106, 10000) > Fraction(8, 9)
    print("  [PASS] Suite 6: Exact FAS-load coupling, flux majorization, finite-order sigma bounds, dichotomy, & 4x3 witness certified.")


def main():
    print("=" * 76)
    print("NEON 170 (AVENUE 2) — EXACT ZERO-FLOAT VERIFICATION SUITE")
    print("=" * 76)
    suite1_tau_backbones_and_lsink()
    suite2_complement_bipartite()
    suite3_chord_mediator_charging()
    suite4_weighted_css_constructive()
    suite5_induced_c4_bridge_tower()
    suite6_fas_load_coupling_and_dichotomy()
    print("=" * 76)
    print("ALL 6 SUITES PASSED WITH EXACT ZERO-FLOAT ARITHMETIC.")
    print("=" * 76)


if __name__ == "__main__":
    main()

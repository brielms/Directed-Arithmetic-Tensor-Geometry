"""Neon 165. Exact zero-float replays for the Multichannel Symplectic Distance-Channel
obstruction, per-vertex exact sequence splitting, Schur-complement parametrization,
all-q component splitting of V^x(D), and loophole closures (multi-label J & subalgebras).

Pure Python stdlib only: exact int / Fraction / F_p arithmetic, 0 floats, 0 raw `/`.
Zero-based labels throughout.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from random import Random

PRIME = 1000003
RNG = Random(165)


# ---------------------------------------------------------------------------
# Exact linear algebra over Q (p = 0) or F_p (p prime)
# ---------------------------------------------------------------------------

def mm(a, b, p=0):
    cols = list(zip(*b))
    if p:
        return [[sum(x * y for x, y in zip(row, col)) % p for col in cols] for row in a]
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def mat_add(a, b, sign=1, p=0):
    n = len(a)
    m = len(a[0])
    if p:
        return [[(a[i][j] + sign * b[i][j]) % p for j in range(m)] for i in range(n)]
    return [[a[i][j] + sign * b[i][j] for j in range(m)] for i in range(n)]


def reduce_rows(rows, p, width=None):
    """Sparse row elimination over Q (p = 0) or F_p."""
    basis = {}
    for row in rows:
        v = {j: x % p if p else Fraction(x) for j, x in row.items() if x}
        v = {j: x for j, x in v.items() if x}
        while v:
            i = min(v)
            if width is not None and i >= width:
                break
            if i not in basis:
                c = pow(v[i], -1, p) if p else Fraction(1, v[i])
                basis[i] = {j: (x * c) % p if p else x * c for j, x in v.items()}
                break
            f = v[i]
            for j, x in basis[i].items():
                z = v.get(j, 0) - f * x
                if p:
                    z %= p
                if z:
                    v[j] = z
                else:
                    v.pop(j, None)
    return basis


def dense_rows(a):
    return ({k: x for k, x in enumerate(row) if x} for row in a)


def rank(a, p=PRIME):
    if not a or not a[0]:
        return 0
    return len(reduce_rows(dense_rows(a), p))


def inverse(a, p):
    n = len(a)
    aug = [row + unit for row, unit in zip(a, eye(n))]
    b = reduce_rows(dense_rows(aug), p, n)
    assert len(b) == n
    out = [[0] * n for _ in a]
    for i in reversed(range(n)):
        for j, x in b[i].items():
            if j >= n:
                out[i][j - n] += x
            elif i != j:
                out[i] = [u - x * v for u, v in zip(out[i], out[j])]
        if p:
            out[i] = [x % p for x in out[i]]
    return out


def kernel(rows, n, p):
    b = reduce_rows(rows, p)
    for j in range(n):
        if j not in b:
            v = {j: 1}
            for i in sorted(b, reverse=True):
                x = -sum(c * v.get(k, 0) for k, c in b[i].items() if k != i)
                if p:
                    x %= p
                if x:
                    v[i] = x
            yield v


# ---------------------------------------------------------------------------
# Digraphs, positive distance balls, and multichannel distance systems
# ---------------------------------------------------------------------------

def cir(n, steps):
    return [{(i + k) % n for k in steps} for i in range(n)]


def reverse(g):
    return [{j for j, row in enumerate(g) if i in row} for i in range(len(g))]


def union(family):
    return set().union(*family) if family else set()


def image(g, s):
    return union([g[j] for j in s])


def balls(g, q):
    a = [[set() for _ in g]]
    for _ in range(q):
        a.append([g[i] | image(g, row) for i, row in enumerate(a[-1])])
        assert all(i not in row for i, row in enumerate(a[-1]))
    return a


def clone(g, sizes):
    fibres = []
    start = 0
    for count in sizes:
        fibres.append(set(range(start, start + count)))
        start += count
    return [image(fibres, row) for row, f in zip(g, fibres) for _ in sorted(f)], fibres


def subsets(s):
    s = sorted(s)
    for k in range(len(s) + 1):
        for t in combinations(s, k):
            yield set(t)


def is_strongly_connected(g):
    n = len(g)
    for s in range(n):
        seen = {s}
        stack_v = [s]
        while stack_v:
            u = stack_v.pop()
            for v in g[u]:
                if v not in seen:
                    seen.add(v)
                    stack_v.append(v)
        if len(seen) < n:
            return False
    return True


def random_strong_qfree3(n, rng):
    """Deterministic strongly connected QFree(3) orientation on n vertices."""
    while True:
        g = [set() for _ in range(n)]
        # Seed with a directed n-cycle to guarantee strong connectivity.
        for i in range(n):
            g[i].add((i + 1) % n)
        pairs = list(combinations(range(n), 2))
        rng.shuffle(pairs)
        for u, v in pairs:
            if rng.randrange(2):
                u, v = v, u
            if v in g[u] or u in g[v]:
                continue
            # Check no 3-cycle created: u -> v creates 3-cycle iff u in A_2(v).
            if u not in image(g, g[v]) and v not in g[u]:
                # Also check 2-step from v back to u: u in g[w] for w in g[v]
                if not any(u in g[w] for w in g[v]):
                    g[u].add(v)
        # Verify QFree(3) and strong connectivity.
        a = balls(g, 3)
        if is_strongly_connected(g) and any(3 * len(g[i]) - len(a[3][i]) > 0 for i in range(n)):
            return g


def empty(r, n):
    return [[{} for _ in range(n)] for _ in range(r)]


def add(t, a, j, parity, i, k, value=1):
    t[a][i][j, parity, k] = t[a][i].get((j, parity, k), 0) + value


def transpose_tuple(t):
    res = empty(len(t), len(t[0]))
    for a, block in enumerate(t):
        for i, row in enumerate(block):
            for (j, v, k), c in row.items():
                add(res, a, j, v, k, i, c)
    return res


def supported(t, b):
    for a, block in enumerate(t):
        for i, row in enumerate(block):
            for j, v, k in row:
                radius = a + 1 if v else a + 1 - j
                assert radius >= 0 and (i == k or k in b[radius][i])


def stack_odd(t):
    n = len(t[0])
    return [[row.get((j, 0, k), 0) for j in range(len(t)) for k in range(n)]
            for block in t for row in block]


def pivot(t, p):
    for i in range(len(t[0])):
        blk = [[row[i].get((j, 0, i), 0) for j in range(len(t))] for row in t]
        assert rank(blk, p) == len(t)
    return inverse(stack_odd(t), p)


def action(e):
    table = defaultdict(dict)
    for a, block in enumerate(e):
        for k, row in enumerate(block):
            for (j, v, h), c in row.items():
                table[j, 1 - v, k][a, h] = c if v else -c
    return table


def cross(left, table, p=0):
    for block in left:
        for row in block:
            z = defaultdict(int)
            for u, x in row.items():
                for y, c in table[u].items():
                    z[y] += c * x
            if p:
                assert all(val % p == 0 for val in z.values())
            else:
                assert not any(z.values())


def coordinates(b, i):
    return [(j, v, k) for j in range(len(b) - 2) for v in range(2)
            for k in sorted(b[j + 1 if v else 1][i])]


def equations(table, inputs):
    rows = defaultdict(dict)
    for k, u in enumerate(inputs):
        for y, c in table[u].items():
            rows[y][k] = c
    return rows


def local(b, i, table, inv, p, save=False):
    n, r = len(b[0]), len(b) - 2
    dom = coordinates(b, i)
    eq = equations(table, dom)
    assert all(k in b[a + 2][i] for a, k in eq)
    m = sum(len(level[i]) for level in b[2:])
    assert len(dom) - m == (r + 1) * len(b[1][i]) - len(b[-1][i])
    null = list(kernel(eq.values(), len(dom), p))
    projections = []
    for x in null:
        y = [sum(c * inv[j * n + k][h] for l, c in x.items()
                 for j, v, k in (dom[l],) if not v)
             for h in range((r - 1) * n, r * n)]
        if p:
            y = [val % p for val in y]
        projections.append(y)
    s = len(dom) - len(null)
    proj_rk = rank(projections, p) if projections else 0
    info = (len(dom), m, s, s + proj_rk)
    if save:
        return info, [{dom[k]: c for k, c in x.items()} for x in null]
    return info


def tuples_from_matrices(B, C, D, G, n, r):
    left = empty(r, n)
    e = empty(r, n)
    for a in range(r):
        for i in range(n):
            for j in range(r):
                for k in range(n):
                    val = B[a * n + i][j * n + k]
                    if val:
                        add(left, a, j, 0, i, k, val)
                    val = C[a * n + i][j * n + k]
                    if val:
                        add(left, a, j, 1, i, k, val)
                    val = D[j * n + i][a * n + k]
                    if val:
                        add(e, a, j, 0, i, k, val)
                    val = G[j * n + i][a * n + k]
                    if val:
                        add(e, a, j, 1, i, k, val)
    return left, e


def matrices_from_tuples(left, e, n, r, p=0):
    N = r * n
    B = [[0] * N for _ in range(N)]
    C = [[0] * N for _ in range(N)]
    D = [[0] * N for _ in range(N)]
    G = [[0] * N for _ in range(N)]
    for a in range(r):
        for i in range(n):
            for (j, v, k), val in left[a][i].items():
                if v == 0:
                    B[a * n + i][j * n + k] = val % p if p else val
                else:
                    C[a * n + i][j * n + k] = val % p if p else val
            for (j, v, k), val in e[a][i].items():
                if v == 0:
                    D[j * n + i][a * n + k] = val % p if p else val
                else:
                    G[j * n + i][a * n + k] = val % p if p else val
    return B, C, D, G


def companion_two_copy(b, p=PRIME):
    """Astra 164 Eq. (8) Two-Copy construction."""
    n, r = len(b[0]), len(b) - 2
    left, e = empty(r, n), empty(r, n)
    for i in range(n):
        for a in range(r - 1):
            add(left, a, a + 1, 0, i, i)
            add(e, a, a + 1, 0, i, i)
            for k in sorted(b[a + 1][i]):
                c = RNG.randrange(1, p)
                add(left, a, 0, 0, i, k, RNG.randrange(1, p))
                add(left, a, 0, 1, i, k, c)
                add(e, r - 1, a + 1, 1, i, k, c)
        add(left, r - 1, 0, 0, i, i)
        add(e, r - 1, 0, 0, i, i)
    return left, e


def self_paired_random(b, p=PRIME):
    """B = D = I, C = G = M with M_{a,j} in B_{min(a, j) + 1}."""
    n, r = len(b[0]), len(b) - 2
    N = r * n
    B = eye(N)
    D = eye(N)
    M = [[0] * N for _ in range(N)]
    for a in range(r):
        for j in range(r):
            rad = min(a, j) + 1
            for i in range(n):
                for k in sorted(b[rad][i] | {i}):
                    M[a * n + i][j * n + k] = RNG.randrange(1, p)
    return B, M, D, M


def audit_full_vertex_metrics(g, q, B, C, D, G, p=PRIME, check_twin_fibers=None):
    """Full audit of Theorems 1, 2, 3 at every vertex i."""
    b = balls(g, q)
    rev = [reverse(x) for x in b]
    n, r = len(g), q - 1
    left, e = tuples_from_matrices(B, C, D, G, n, r)
    supported(left, b)
    supported(e, b)
    table = action(e)
    cross(left, table, p)
    invB = pivot(left, p)
    invD_rev = pivot(transpose_tuple(e), p)
    invD = inverse(D, p)
    M = mm(invB, C, p)
    assert M == mm(G, invD, p)

    # Row evaluations (forward) and column evaluations (reverse)
    pairs_f = [local(b, i, table, invB, p, True) for i in range(n)]
    info_f = [inf for inf, _ in pairs_f]
    ker_f = [ks for _, ks in pairs_f]
    c_phi_rows = [m - s for _, m, s, _ in info_f]
    proj_rks = [h - s for _, _, s, h in info_f]

    dual = action(transpose_tuple(left))
    pairs_r = [local(rev, i, dual, invD_rev, p, True) for i in range(n)]
    info_r = [inf for inf, _ in pairs_r]
    ker_r = [ks for _, ks in pairs_r]
    c_psi_cols = [m - s for _, m, s, _ in info_r]

    # Verify Theorem 2 exact M_i^row and M_k^col rank formulas!
    for i in range(n):
        row_idx = [a * n + w for a in range(r) for w in sorted(b[1][i])]
        col_idx = [j * n + v for j in range(r) for v in range(n) if v not in b[j + 1][i]]
        sub = [[M[ri][ci] for ci in col_idx] for ri in row_idx]
        assert len(b[q][i]) - len(b[1][i]) - rank(sub, p) == c_phi_rows[i]

        col_idx_r = [j * n + w for j in range(r) for w in sorted(rev[1][i])]
        row_idx_r = [a * n + u for a in range(r) for u in range(n) if u not in rev[a + 1][i]]
        sub_r = [[M[ri][ci] for ci in col_idx_r] for ri in row_idx_r]
        assert len(rev[q][i]) - len(rev[1][i]) - rank(sub_r, p) == c_psi_cols[i]

    # Compute exact base-point quotient dim(K_i / (H_{P0})_i), exact F_i quotient
    # dim(K_i / (K_i cap F_i)), and exact Rado gamma_i (Eq. 5), plus reverse gamma'_i!
    base_losses = []
    f_losses = []
    gammas = []
    rgammas = []
    for i in range(n):
        fixed = [row for a, block in enumerate(left[:-1]) for j, row in enumerate(block)
                 if i not in b[a + 2][j]]
        allowed = {j for j in range(n) if i not in b[-1][j]}
        all_base = fixed + [left[-1][j] for j in sorted(allowed)]
        base_loss = len(reduce_rows(all_base + ker_f[i], p)) - len(all_base)
        f_loss = len(reduce_rows(fixed + ker_f[i], p)) - len(fixed)
        base_losses.append(base_loss)
        f_losses.append(f_loss)
        assert len(allowed) <= 10
        g_i = min(
            len(reduce_rows(fixed + [left[-1][j] for j in s] +
                            [z for j in s | {i} for z in ker_f[j]], p))
            - len(fixed) - len(s)
            for s in subsets(allowed)
        )
        gammas.append(g_i)
        # Theorem 3: per-vertex exact sequence inequality gamma_i <= c_{Psi, i}(P_0)!
        assert base_loss <= g_i <= c_psi_cols[i]

        # Reverse gamma'_i <= c_{Phi, i}(E)!
        et = transpose_tuple(e)
        rfixed = [row for a, block in enumerate(et[:-1]) for j, row in enumerate(block)
                  if i not in rev[a + 2][j]]
        rallowed = {j for j in range(n) if i not in rev[-1][j]}
        assert len(rallowed) <= 10
        rg_i = min(
            len(reduce_rows(rfixed + [et[-1][j] for j in s] +
                            [z for j in s | {i} for z in ker_r[j]], p))
            - len(rfixed) - len(s)
            for s in subsets(rallowed)
        )
        rgammas.append(rg_i)
        assert rg_i <= c_phi_rows[i]

        # Theorem 1 check: whenever J_i is an independent twin fiber (or singleton {i})!
        if check_twin_fibers is not None and allowed == check_twin_fibers[i]:
            assert base_loss == g_i == f_loss
            assert proj_rks[i] <= g_i <= c_psi_cols[i]
            if g_i == 0:
                assert proj_rks[i] == 0

    deltas = [q * len(g[i]) - len(b[q][i]) for i in range(n)]
    h2_pos = all(proj_rks[i] >= 1 for i in range(n) if deltas[i] > 0)
    row_inj = all(x == h for x, _, _, h in info_f)
    return {
        "c_phi": sum(c_phi_rows), "c_psi": sum(c_psi_cols),
        "c_phi_rows": c_phi_rows, "c_psi_cols": c_psi_cols,
        "base_losses": base_losses, "gammas": gammas, "rgammas": rgammas,
        "proj_rks": proj_rks, "h2_pos": h2_pos, "row_inj": row_inj,
        "deltas": deltas,
    }


# ---------------------------------------------------------------------------
# Front 1: Diameter-<=q & Twin-Blowup Collapse, Benchmarks, Sharpness, Scaling
# ---------------------------------------------------------------------------

def test_front1_collapse_and_benchmarks():
    print("=== Front 1: Collapse (Thm 1), Per-Vertex Duality (Thm 3), Benchmarks & Scaling ===")
    c4 = cir(4, (1,))
    reg2, _ = clone(c4, [2] * 4)
    internal = [row.copy() for row in reg2]
    internal[0].add(1)

    reg3, _ = clone(c4, [3] * 4)
    c4xtt3 = [row.copy() for row in reg3]
    for f in range(4):
        c4xtt3[3 * f].update({3 * f + 1, 3 * f + 2})
        c4xtt3[3 * f + 1].add(3 * f + 2)

    g_c4_1121, fib_1121 = clone(c4, [1, 1, 2, 1])
    g_c4_2121, fib_2121 = clone(c4, [2, 1, 2, 1])
    g_c4_2232, fib_2232 = clone(c4, [2, 2, 3, 2])
    g_c4_1248, fib_1248 = clone(c4, [1, 2, 4, 8])

    def fiber_map(fibs):
        mp = {}
        for f in fibs:
            for v in f:
                mp[v] = f
        return mp

    benchmarks = [
        ("C4", c4, {i: {i} for i in range(4)}),
        ("C5", cir(5, (1,)), None),
        ("I(7,2)", cir(7, (1, 2)), {i: {i} for i in range(7)}),
        ("C4(1,1,2,1)", g_c4_1121, fiber_map(fib_1121)),
        ("C4(2,1,2,1)", g_c4_2121, fiber_map(fib_2121)),
        ("C4(2,2,3,2)", g_c4_2232, fiber_map(fib_2232)),
        ("C4(1,2,4,8)", g_c4_1248, fiber_map(fib_1248)),
        ("internal", internal, None),
        ("C4xTT3", c4xtt3, None),
        ("C15(1,2,9)", cir(15, (1, 2, 9)), None),
        ("C4xC3", [{((i // 3 + 1) % 4) * 3 + (i + a) % 3 for a in (0, 1)} for i in range(12)], None),
        ("C13(1,3,4)", cir(13, (1, 3, 4)), {i: {i} for i in range(13)}),
    ]
    # Add 4 seeded strong QFree(3) orientations with positive-excess rows
    for idx, sz in enumerate((10, 11, 12, 13)):
        g_rand = random_strong_qfree3(sz, RNG)
        b_rand = balls(g_rand, 3)
        j_single = {i: {i} for i in range(sz) if all(i in b_rand[3][j] for j in range(sz) if j != i)}
        benchmarks.append((f"strong_orient_{idx}(n={sz})", g_rand, j_single if len(j_single) == sz else None))

    for name, g, tfib in benchmarks:
        b = balls(g, 3)
        n = len(g)
        # 1. Self-paired B = D = I
        B, C, D, G = self_paired_random(b, PRIME)
        ms = audit_full_vertex_metrics(g, 3, B, C, D, G, PRIME, tfib)
        # 2. Two-Copy (8)
        l2, e2 = companion_two_copy(b, PRIME)
        B2, C2, D2, G2 = matrices_from_tuples(l2, e2, n, 2, PRIME)
        mt = audit_full_vertex_metrics(g, 3, B2, C2, D2, G2, PRIME, tfib)
        print(f"  {name:22s} | B=D=I: cPhi={ms['c_phi']:2d}, cPsi={ms['c_psi']:2d}, "
              f"sum_g={sum(ms['gammas']):2d}, H2={str(ms['h2_pos']):5s} "
              f"| TC(8): cPhi={mt['c_phi']:2d}, cPsi={mt['c_psi']:2d}, "
              f"sum_g={sum(mt['gammas']):2d}, rowInj={str(mt['row_inj']):5s}")

        if name == "internal":
            # Sharpness: J_0 = {0, 1} has internal arc 0 -> 1, so Eq. (21) ALL gamma_i = 0
            # DOES hold simultaneously with H2_pos = True and cPhi = cPsi = 0 (bypassing Cut (7))!
            assert ms["c_phi"] == 0 and ms["c_psi"] == 0
            assert ms["gammas"] == [0] * 8 and ms["h2_pos"] and not ms["row_inj"]
        if name in ("C4(1,1,2,1)", "C4(2,2,3,2)"):
            # Satisfies (H1)+(H2)+(H3) with cPhi + cPsi = n - 1 < n and sum_gamma < n!
            assert ms["c_phi"] + ms["c_psi"] == n - 1 < n and ms["h2_pos"]

    # Sharpness of Theorem 1 on C_5 (diam = 4 > 3) with B = D = I, C = G = 0:
    # base_loss = 0 < 1 = gamma_i <= 2 = c_{Psi, i}!
    c5 = cir(5, (1,))
    Z10 = [[0] * 10 for _ in range(10)]
    m_c5_zero = audit_full_vertex_metrics(c5, 3, eye(10), Z10, eye(10), Z10, 0)
    assert m_c5_zero["base_losses"] == [0] * 5
    assert m_c5_zero["gammas"] == [1] * 5
    assert m_c5_zero["c_psi_cols"] == [2] * 5
    print("  C_5 (B=D=I, C=G=0, exact Q): base_loss=[0]*5 < gamma=[1]*5 <= cPsi=[2]*5 (diam>q sharpness!)")

    # Twin-blowup scaling: C_4(1, 1, 2, 1) scaled by N = 1, 2, 3!
    # Under B=D=I (H2 on F_1), sum_{i in F_1} gamma_i = N^2 (each twin has dim ker(M22) = 2N - N = N)!
    # Under full row injectivity (Schur family with B11, C11 indep, D11=0), sum_{i in F_1} gamma_i = 2*N^2!
    for scale in (1, 2, 3):
        gs, fibs = clone(c4, [scale, scale, 2 * scale, scale])
        bs = balls(gs, 3)
        ns = len(gs)
        B, C, D, G = self_paired_random(bs, PRIME)
        ms = audit_full_vertex_metrics(gs, 3, B, C, D, G, PRIME, fiber_map(fibs))
        f1_sum_self = sum(ms["gammas"][i] for i in fibs[1])
        assert f1_sum_self == scale * scale
        # Full row-injective coupling via Two-Copy (8): at every i in F_1, gamma_i = dim K_i >= delta_i = 2*scale!
        l2, e2 = companion_two_copy(bs, PRIME)
        B2, C2, D2, G2 = matrices_from_tuples(l2, e2, ns, 2, PRIME)
        mt = audit_full_vertex_metrics(gs, 3, B2, C2, D2, G2, PRIME, fiber_map(fibs))
        assert mt["row_inj"]
        for i in fibs[1]:
            assert mt["gammas"][i] == mt["deltas"][i] + mt["c_phi_rows"][i]
            assert mt["c_psi_cols"][i] >= mt["gammas"][i]
        print(f"  Twin scaling N={scale} on C4(N,N,2N,N): F1_gamma(B=D=I)={f1_sum_self}=N^2, "
              f"F1_gamma(row_inj)={sum(mt['gammas'][i] for i in fibs[1])} >= 2N^2={2*scale*scale}")


# ---------------------------------------------------------------------------
# Front 2: Exact q=3 Schur-Complement Parametrization, Diag-B11, & Deformations
# ---------------------------------------------------------------------------

def rand_mat(b, rad, p=PRIME):
    n = len(b[0])
    mat = [[0] * n for _ in range(n)]
    for i in range(n):
        pts = {i} if rad == 0 else (b[rad][i] | {i})
        for k in sorted(pts):
            mat[i][k] = RNG.randrange(1, p)
    return mat


def solve_schur_q3(b, B11, D11, SB, SD, p=PRIME):
    """Solve exact linear system for (C11 in B1, G11 in B1, M11 in M_n) on {B12=I, D21=I}."""
    n = len(b[0])
    vid = {}
    vlist = []
    for typ in ("C", "G"):
        for u in range(n):
            for v in sorted(b[1][u] | {u}):
                vid[(typ, u, v)] = len(vlist)
                vlist.append((typ, u, v))
    for u in range(n):
        for v in range(n):
            vid[("M", u, v)] = len(vlist)
            vlist.append(("M", u, v))
    eqs = []
    for i in range(n):
        for k in sorted(b[2][i] - b[1][i]):
            row = defaultdict(int)
            for m in sorted(b[1][i] | {i}):
                if D11[m][k] and ("C", i, m) in vid:
                    row[vid[("C", i, m)]] = (row[vid[("C", i, m)]] + D11[m][k]) % p
                if B11[i][m] and ("G", m, k) in vid:
                    row[vid[("G", m, k)]] = (row[vid[("G", m, k)]] - B11[i][m]) % p
            row = {idx: val for idx, val in row.items() if val}
            if row:
                eqs.append(row)
    forb = [(i, k) for i in range(n) for k in range(n) if k != i and k not in b[2][i]]
    for i, k in forb:
        r2 = {vid[("M", m, k)]: SB[i][m] for m in range(n) if SB[i][m]}
        if r2:
            eqs.append(r2)
        r3 = defaultdict(int)
        for m in range(n):
            if SB[i][m]:
                if ("G", m, k) in vid:
                    r3[vid[("G", m, k)]] = (r3[vid[("G", m, k)]] + SB[i][m]) % p
                for t in range(n):
                    if D11[t][k]:
                        r3[vid[("M", m, t)]] = (r3[vid[("M", m, t)]] - SB[i][m] * D11[t][k]) % p
        r3 = {idx: val for idx, val in r3.items() if val}
        if r3:
            eqs.append(r3)
        r4 = {vid[("M", i, m)]: SD[m][k] for m in range(n) if SD[m][k]}
        if r4:
            eqs.append(r4)
        r5 = defaultdict(int)
        for m in range(n):
            if SD[m][k]:
                if ("C", i, m) in vid:
                    r5[vid[("C", i, m)]] = (r5[vid[("C", i, m)]] + SD[m][k]) % p
                for t in range(n):
                    if B11[i][t]:
                        r5[vid[("M", t, m)]] = (r5[vid[("M", t, m)]] - B11[i][t] * SD[m][k]) % p
        r5 = {idx: val for idx, val in r5.items() if val}
        if r5:
            eqs.append(r5)
    return vlist, list(kernel(eqs, len(vlist), p))


def assemble_schur_q3(b, B11, C11, C12, D11, G11, SB, SD, B22, D22, M11, p=PRIME):
    n = len(b[0])
    I = eye(n)
    G21 = mat_add(mat_add(mm(C11, D11, p), mm(B11, G11, p), -1, p), C12, 1, p)
    B21 = mat_add(SB, mm(B22, B11, p), 1, p)
    D12 = mat_add(SD, mm(D11, D22, p), 1, p)
    C21 = mat_add(mm(B22, C11, p), mm(SB, M11, p), 1, p)
    M12 = mat_add(G11, mm(M11, D11, p), -1, p)
    C22 = mat_add(mm(B22, C12, p), mm(SB, M12, p), 1, p)
    G12 = mat_add(mm(G11, D22, p), mm(M11, SD, p), 1, p)
    M21 = mat_add(C11, mm(B11, M11, p), -1, p)
    G22 = mat_add(mm(G21, D22, p), mm(M21, SD, p), 1, p)

    def blk(a11, a12, a21, a22):
        return [a11[i] + a12[i] for i in range(n)] + [a21[i] + a22[i] for i in range(n)]

    return (blk(B11, I, B21, B22), blk(C11, C12, C21, C22),
            blk(D11, D12, I, D22), blk(G11, G12, G21, G22))


def tangent_dim_q3(b, B, C, D, G, p=PRIME):
    n = len(b[0])
    N = 2 * n
    vid = {}
    for a in range(2):
        for i in range(n):
            for j in range(2):
                rad = a + 1 - j
                if rad >= 0:
                    for k in sorted(b[rad][i] | {i}):
                        vid[("B", a * n + i, j * n + k)] = len(vid)
                for k in sorted(b[a + 1][i] | {i}):
                    vid[("C", a * n + i, j * n + k)] = len(vid)
    for c in range(2):
        for h in range(n):
            for j in range(2):
                rad = c + 1 - j
                if rad >= 0:
                    for k in range(n):
                        if k == h or h in b[rad][k]:
                            vid[("D", j * n + k, c * n + h)] = len(vid)
                for k in range(n):
                    if k == h or h in b[c + 1][k]:
                        vid[("G", j * n + k, c * n + h)] = len(vid)
    eqs = []
    for row in range(N):
        for col in range(N):
            eq = defaultdict(int)
            for mid in range(N):
                if G[mid][col] and ("B", row, mid) in vid:
                    eq[vid[("B", row, mid)]] = (eq[vid[("B", row, mid)]] + G[mid][col]) % p
                if B[row][mid] and ("G", mid, col) in vid:
                    eq[vid[("G", mid, col)]] = (eq[vid[("G", mid, col)]] + B[row][mid]) % p
                if D[mid][col] and ("C", row, mid) in vid:
                    eq[vid[("C", row, mid)]] = (eq[vid[("C", row, mid)]] - D[mid][col]) % p
                if C[row][mid] and ("D", mid, col) in vid:
                    eq[vid[("D", mid, col)]] = (eq[vid[("D", mid, col)]] - C[row][mid]) % p
            eq = {k: v for k, v in eq.items() if v}
            if eq:
                eqs.append(eq)
    rk = len(reduce_rows(eqs, p))
    return len(vid), rk, len(vid) - rk


def test_front2_schur_and_deformations():
    print("\n=== Front 2: Schur-Complement Parametrization, Diag-B11 Bound & Deformations ===")
    c4 = cir(4, (1,))
    g6, fib6 = clone(c4, [2, 1, 2, 1])
    b6 = balls(g6, 3)
    n = 6

    # 1. Verify diagonal-B11 obstruction: c_{Phi, i} >= d_3(i) - d_1(i) + r_proj(i)
    #    even with B12 = D21 = I and arbitrary B21, B22, D, G (both tight SB=SD=I and general SB,SD in B2)!
    for tag, rad_s in (("SB=SD=I", 0), ("SB,SD in B2", 2)):
        B11_d = rand_mat(b6, 0)
        D11_d = rand_mat(b6, 0)
        SB_d = eye(n) if rad_s == 0 else rand_mat(b6, 2)
        SD_d = eye(n) if rad_s == 0 else rand_mat(b6, 2)
        vlist, ker = solve_schur_q3(b6, B11_d, D11_d, SB_d, SD_d)
        C11_d = [[0] * n for _ in range(n)]
        G11_d = [[0] * n for _ in range(n)]
        M11_d = [[0] * n for _ in range(n)]
        for vec in ker:
            c = RNG.randrange(1, PRIME)
            for idx, val in vec.items():
                typ, u, v = vlist[idx]
                if typ == "C":
                    C11_d[u][v] = (C11_d[u][v] + c * val) % PRIME
                elif typ == "G":
                    G11_d[u][v] = (G11_d[u][v] + c * val) % PRIME
                else:
                    M11_d[u][v] = (M11_d[u][v] + c * val) % PRIME
        B, C, D, G = assemble_schur_q3(b6, B11_d, C11_d, rand_mat(b6, 1), D11_d, G11_d,
                                       SB_d, SD_d, rand_mat(b6, 1), rand_mat(b6, 1), M11_d)
        md = audit_full_vertex_metrics(g6, 3, B, C, D, G, PRIME)
        for i in range(n):
            d1 = len(b6[1][i])
            d3 = len(b6[3][i] - b6[2][i])
            assert md["c_phi_rows"][i] >= d3 - d1 + md["proj_rks"][i]
        if rad_s == 0:
            assert md["c_phi"] == 4 and md["c_psi"] == 4 and md["proj_rks"] == [0] * 6
        print(f"  Diag-B11 ({tag:11s}) on D3=C4(2,1,2,1): cPhi={md['c_phi']:2d}, cPsi={md['c_psi']:2d}, "
              f"proj_rks={md['proj_rks']}")

    # 2. Smooth deformation inside C_{H2} on D3 = C4(2,1,2,1) achieving optimal cPhi=4 + full row_inj!
    B11 = rand_mat(b6, 1)
    D11 = rand_mat(b6, 1)
    SB = rand_mat(b6, 2)
    SD = rand_mat(b6, 2)
    # Free (B11, C11) on F2 -> {5} and F0 -> {2} by zeroing the coupled rank-1 constraints!
    D11[5][0] = D11[5][1] = 0
    SD[5][2] = 0
    D11[2][3] = D11[2][4] = 0
    SD[2][5] = 0
    vlist2, ker2 = solve_schur_q3(b6, B11, D11, SB, SD)
    C11 = [[0] * n for _ in range(n)]
    G11 = [[0] * n for _ in range(n)]
    M11 = [[0] * n for _ in range(n)]
    for vec in ker2:
        c = RNG.randrange(1, PRIME)
        for idx, val in vec.items():
            typ, u, v = vlist2[idx]
            if typ == "C":
                C11[u][v] = (C11[u][v] + c * val) % PRIME
            elif typ == "G":
                G11[u][v] = (G11[u][v] + c * val) % PRIME
            else:
                M11[u][v] = (M11[u][v] + c * val) % PRIME
    B2, C2, D2, G2 = assemble_schur_q3(b6, B11, C11, rand_mat(b6, 1), D11, G11,
                                       SB, SD, rand_mat(b6, 1), rand_mat(b6, 1), M11)
    m2 = audit_full_vertex_metrics(g6, 3, B2, C2, D2, G2, PRIME)
    assert m2["c_phi"] == 4 and m2["c_psi"] == 6 and m2["row_inj"] and m2["gammas"] == [0, 0, 1, 0, 0, 1]
    assert m2["c_psi_cols"] == [1, 1, 1, 1, 1, 1]
    print(f"  Deformed Two-Copy on D3: cPhi={m2['c_phi']} (optimal!), cPsi={m2['c_psi']} "
          f"(forced cPsi_2=cPsi_5=1!), row_inj={m2['row_inj']}, gammas={m2['gammas']}")

    # 3. Exact tangent space dimensions at B=D=I vs Two-Copy (8) on C4, C4(1,1,2,1), D3, internal
    reg2, _ = clone(c4, [2] * 4)
    internal = [row.copy() for row in reg2]
    internal[0].add(1)
    for name, g in [("C4", c4), ("C4(1,1,2,1)", clone(c4, [1, 1, 2, 1])[0]),
                    ("D3=C4(2,1,2,1)", g6), ("internal", internal)]:
        b = balls(g, 3)
        Bs, Cs, Ds, Gs = self_paired_random(b, PRIME)
        nv, rk_s, td_s = tangent_dim_q3(b, Bs, Cs, Ds, Gs, PRIME)
        lt, et = companion_two_copy(b, PRIME)
        Bt, Ct, Dt, Gt = matrices_from_tuples(lt, et, len(g), 2, PRIME)
        _, rk_t, td_t = tangent_dim_q3(b, Bt, Ct, Dt, Gt, PRIME)
        assert td_t > td_s
        print(f"  Tangent dim {name:14s} (vars={nv:3d}): T_(B=D=I)={td_s:3d}, T_TC(8)={td_t:3d}")


# ---------------------------------------------------------------------------
# Front 3: All-q >= 3 Universal Reducibility & Component Splitting (Thm 5)
# ---------------------------------------------------------------------------

def build_Dq_witnesses(q):
    """Closed-form {0, 1, -1} witnesses over Z (valid over EVERY field F!) for U_1(v1) and U_2(v1)
    inside W_q = {cPhi(v1)=0} cap V^x_diag(D_q), where D_q = C_{q+1}(2, 1, 2, 1, ..., 1).
    """
    r = q - 1
    sizes = [2, 1, 2] + [1] * (q - 2)
    g, fibres = clone(cir(q + 1, (1,)), sizes)
    n = len(g)
    N = r * n
    # Vertices: F_0={0,1}, F_1={2}, F_2={3,4}, F_3={5}, ..., F_q={q+2}
    # Witness 1 in U_1(v1): B = D = I, block-diagonal M in {0, 1}.
    B1 = eye(N)
    D1 = eye(N)
    M1 = [[0] * N for _ in range(N)]
    for a in range(1, r):
        M1[(a - 1) * n + 3][(a - 1) * n + (4 + a)] = 1
        M1[(a - 1) * n + (q + 3 - a)][(a - 1) * n + 0] = 1
    M1[(r - 1) * n + 3][(r - 1) * n + 0] = 1
    M1[(r - 1) * n + 4][(r - 1) * n + 1] = 1

    # Witness 2 in U_2(v1): exact {0, 1, -1} bottom-right 2x2 Schur coupling.
    B2 = eye(N)
    C2 = [[0] * N for _ in range(N)]
    D2 = eye(N)
    G2 = [[0] * N for _ in range(N)]
    for a in range(1, r - 1):
        C2[(a - 1) * n + 3][(a - 1) * n + (4 + a)] = 1
        G2[(a - 1) * n + 3][(a - 1) * n + (4 + a)] = 1
    a0, a1 = r - 2, r - 1
    for i in range(n):
        B2[a0 * n + i][a0 * n + i] = 0
        B2[a1 * n + i][a1 * n + i] = 0
        D2[a0 * n + i][a0 * n + i] = 0
        D2[a1 * n + i][a1 * n + i] = 0
        B2[a0 * n + i][a1 * n + i] = 1
        B2[a1 * n + i][a0 * n + i] = 1
        D2[a0 * n + i][a0 * n + i] = 1
        D2[a0 * n + i][a1 * n + i] = 1
        D2[a1 * n + i][a0 * n + i] = 1
    B2[a0 * n + 3][a0 * n + 5] = 1
    C2[a0 * n + 4][a0 * n + (q + 2)] = 1
    G2[a1 * n + 4][a0 * n + (q + 2)] = 1
    G2[a1 * n + 4][a1 * n + (q + 2)] = 1
    for u, v in ((3, 0), (4, 1)):
        C2[a1 * n + u][a0 * n + v] = 1
        C2[a1 * n + u][a1 * n + v] = -1
        G2[a0 * n + u][a1 * n + v] = 1
    return g, fibres, (B1, M1, D1, M1), (B2, C2, D2, G2)


def build_D3_four_components(bit2, bit5):
    """Closed-form {0, 1, -1} witnesses over Z for ALL 4 disjoint open sets U_{bit2, bit5}
    on D_3 = C_4(2, 1, 2, 1), certifying >= 4 irreducible components over every field F!
    """
    n = 6
    N = 12
    B = [[0] * N for _ in range(N)]
    D = [[0] * N for _ in range(N)]
    M = [[0] * N for _ in range(N)]
    if bit2 == 0:
        B[5][5] = 1
        B[n + 5][n + 5] = 1
        for i in (3, 4):
            B[i][i] = 1
            B[n + i][n + i] = 1
        for i in (0, 1):
            D[i][i] = 1
            D[n + i][n + i] = 1
        M[3][5] = 1
        M[5][0] = 1
        M[n + 3][n + 0] = 1
        M[n + 4][n + 1] = 1
    else:
        B[5][n + 5] = 1
        B[n + 5][5] = 1
        for i in (3, 4):
            B[i][n + i] = 1
            B[n + i][i] = 1
        B[3][5] = 1
        for i in (0, 1):
            D[i][i] = 1
            D[i][n + i] = 1
            D[n + i][i] = 1
        M[3][0] = 1
        M[3][n + 0] = -1
        M[4][1] = 1
        M[4][n + 1] = -1
        M[n + 4][5] = 1

    if bit5 == 0:
        B[2][2] = 1
        B[n + 2][n + 2] = 1
        for i in (0, 1):
            B[i][i] = 1
            B[n + i][n + i] = 1
        for i in (3, 4):
            D[i][i] = 1
            D[n + i][n + i] = 1
        M[0][2] = 1
        M[2][3] = 1
        M[n + 0][n + 3] = 1
        M[n + 1][n + 4] = 1
    else:
        B[2][n + 2] = 1
        B[n + 2][2] = 1
        for i in (0, 1):
            B[i][n + i] = 1
            B[n + i][i] = 1
        B[1][2] = 1
        for i in (3, 4):
            D[i][i] = 1
            D[i][n + i] = 1
            D[n + i][i] = 1
        M[0][3] = 1
        M[0][n + 3] = -1
        M[1][4] = 1
        M[1][n + 4] = -1
        M[n + 0][2] = 1

    for i in (2, 5):
        D[i][i] = 1
        D[n + i][n + i] = 1
    return B, mm(B, M, 0), D, mm(M, D, 0)


def test_front3_all_q_component_splitting():
    print("\n=== Front 3: All-q >= 3 Universal Reducibility & Component Splitting (Thm 5) ===")
    for q in (3, 4, 5, 6):
        g, fibres, w1, w2 = build_Dq_witnesses(q)
        b = balls(g, q)
        rev = [reverse(x) for x in b]
        n = len(g)
        v1 = 2
        # Verify EVERY local minimality property at v1:
        assert {j for j in range(n) if v1 not in b[q][j]} == {v1}
        assert q * len(b[1][v1]) - len(b[q][v1]) == q - 2 > 0
        assert q * len(rev[1][v1]) - len(rev[q][v1]) == q - 2 > 0
        # Bilateral proper-subset Hall (Eq. 13) at v1:
        for s in subsets(b[1][v1]):
            if s and s != b[1][v1]:
                assert len(s | image(b[q - 1], s)) >= q * len(s)
        for s in subsets(rev[1][v1]):
            if s and s != rev[1][v1]:
                assert len(s | image(rev[q - 1], s)) >= q * len(s)
        # Global Two-Copy matching condition (Eq. 8):
        for i in range(n):
            for t in range(1, q - 1):
                for s in subsets(b[1][i]):
                    if s:
                        assert 2 * len(image(b[t], s) - b[1][i]) >= (t - 1) * len(b[1][i]) + len(s)
        # Verify exact {0, 1, -1} witnesses over BOTH Q (p=0) and F_2 (p=2)!
        for p in (0, 2):
            m1 = audit_full_vertex_metrics(g, q, *w1, p=p)
            m2 = audit_full_vertex_metrics(g, q, *w2, p=p)
            assert m1["c_phi_rows"][v1] == 0 and m1["c_psi_cols"][v1] == 0 and m1["proj_rks"][v1] == 0
            assert m2["c_phi_rows"][v1] == 0 and m2["proj_rks"][v1] == 1 and m2["c_psi_cols"][v1] >= 1
        print(f"  D_{q} (n={n}, exact Q & F_2): U1=(cPhi=0,cPsi=0,proj=0), "
              f"U2=(cPhi=0,cPsi={m2['c_psi_cols'][v1]},proj=1) -> >=2 components!")

    # Verify ALL 4 pairwise-disjoint nonempty open sets on D_3 = C_4(2, 1, 2, 1) over Q and F_2!
    g3, _ = clone(cir(4, (1,)), [2, 1, 2, 1])
    for p in (0, 2):
        for b2 in (0, 1):
            for b5 in (0, 1):
                B, C, D, G = build_D3_four_components(b2, b5)
                m = audit_full_vertex_metrics(g3, 3, B, C, D, G, p=p)
                assert m["c_phi_rows"][2] == 0 and m["c_phi_rows"][5] == 0
                assert (m["c_psi_cols"][2] == 0) == (b2 == 0) and (m["proj_rks"][2] >= 1) == (b2 == 1)
                assert (m["c_psi_cols"][5] == 0) == (b5 == 0) and (m["proj_rks"][5] >= 1) == (b5 == 1)
    print("  D_3 = C_4(2,1,2,1) (exact Q & F_2): all 4 disjoint open sets U_{00},U_{01},U_{10},U_{11} certified -> >=4 components!")


# ---------------------------------------------------------------------------
# Front 4: Multi-Label Updates J & Proper / Non-Full-Span Subalgebras
# ---------------------------------------------------------------------------

def test_front4_loopholes():
    print("\n=== Front 4: Multi-Label J (Thm 6) & Subalgebra / Non-Full-Span Closures (Thm 7) ===")

    # --- 4.1 Multi-label update set J = {1, 3} on k=2 replicated q=3 system (r=4) on D_3 ---
    g3, _ = clone(cir(4, (1,)), [2, 1, 2, 1])
    b3 = balls(g3, 3)
    rev3 = [reverse(x) for x in b3]
    n = 6
    _, _, w1, w2 = build_Dq_witnesses(3)

    def block_diag2(M):
        sz = len(M)
        return [M[i] + [0] * sz for i in range(sz)] + [[0] * sz + M[i] for i in range(sz)]

    for label, w in (("U1_rep", w1), ("U2_rep", w2)):
        B, C, D, G = (block_diag2(X) for X in w)
        # Replicated channel pattern: channels 0,2 have radius pattern a=0 (Z_0=Z_2=A_2);
        # channels 1,3 have radius pattern a=1 (Z_1=Z_3=A_3), updated label set J = {1, 3}!
        assert mm(B, G, 0) == mm(C, D, 0)
        invB = inverse(B, 0)
        invD = inverse(D, 0)
        M = mm(invB, C, 0)
        assert M == mm(G, invD, 0)
        # Check vertex v1 = 2: row kernel K_2 splits as K_2^(1) + K_2^(2),
        # and combined J={1,3} projection rank equals 0 for U1_rep and 2 for U2_rep,
        # while c_{Psi, 2} equals 0 for U1_rep and 2 for U2_rep!
        rad_x_e = [1, 2, 1, 2]
        rad_z = [2, 3, 2, 3]
        row_idx = [a * n + u for a in range(4) for u in sorted(b3[1][2])]
        col_idx = [j * n + v for j in range(4) for v in range(n) if v not in b3[rad_x_e[j]][2]]
        sub_f = [[M[ri][ci] for ci in col_idx] for ri in row_idx]
        c_phi_2 = sum(len(b3[rz][2]) for rz in rad_z) - 4 * len(b3[1][2]) - sum(len(b3[re][2]) for re in rad_x_e) + (4 * len(b3[1][2]) - rank(sub_f, 0))
        # Left kernel of sub_f (u * sub_f = 0):
        sub_f_T = [[sub_f[r_i][c] for r_i in range(len(row_idx))] for c in range(len(col_idx))]
        ker_u = list(kernel(dense_rows(sub_f_T), len(row_idx), 0))
        assert len(ker_u) == 2  # delta_2 * 2 = 2, so c_phi_2 = 0!
        # Combined J = {1, 3} projection (u * invB) on channels 1 and 3:
        j_cols = [a * n + h for a in (1, 3) for h in range(n)]
        projs = [[sum(val * invB[row_idx[idx]][jc] for idx, val in u.items()) for jc in j_cols]
                 for u in ker_u]
        r_proj_J = rank(projs, 0)
        # Reverse c_{Psi, 2}:
        col_idx_r = [j * n + u for j in range(4) for u in sorted(rev3[1][2])]
        row_idx_r = [a * n + v for a in range(4) for v in range(n) if v not in rev3[rad_x_e[a]][2]]
        sub_r = [[M[ri][ci] for ci in col_idx_r] for ri in row_idx_r]
        c_psi_2 = 2 * (len(rev3[3][2]) - len(rev3[1][2])) - rank(sub_r, 0)
        assert c_phi_2 == 0 and r_proj_J <= c_psi_2
        if label == "U1_rep":
            assert c_psi_2 == 0 and r_proj_J == 0
        else:
            assert r_proj_J == 2 and c_psi_2 == 2
        print(f"  Multi-label J={{1,3}} replicated on D_3 [{label}]: cPhi_2={c_phi_2}, "
              f"r_proj^J(2)={r_proj_J}, cPsi_2={c_psi_2}")

    # --- 4.2 Non-Frobenius & Jacobson-Radical annihilation for block-upper-triangular algebras ---
    for blocks in ([1, 1], [1, 1, 1], [1, 1, 1, 1], [2, 1], [2, 2]):
        m = sum(blocks)
        # Compute block index of each coordinate 0..m-1
        blk_of = []
        for bi, sz in enumerate(blocks):
            blk_of.extend([bi] * sz)
        basis = [(i, j) for i in range(m) for j in range(m) if blk_of[i] <= blk_of[j]]
        rad_basis = [(i, j) for i, j in basis if blk_of[i] < blk_of[j]]
        # 1. Radical is 100% trace-orthogonal to the entire algebra B: tr(J * B) = 0!
        for i1, j1 in rad_basis:
            for i2, j2 in basis:
                tr_val = int(j1 == i2 and j2 == i1)
                assert tr_val == 0
        # 2. Dimension proof of non-Frobenius: dim(e_0 B) > dim(B e_0)!
        dim_Be0 = sum(1 for i, j in basis if blk_of[j] == 0)
        dim_e0B = sum(1 for i, j in basis if blk_of[i] == 0)
        assert dim_e0B > dim_Be0
        # 3. Direct check: Gram matrix of lambda(x y) is ALWAYS rank-deficient by >= dim_e0B - dim_Be0!
        lam = {pair: RNG.randrange(1, PRIME) for pair in basis}
        gram = [[lam[(i1, j2)] if j1 == i2 and (i1, j2) in lam else 0
                 for i2, j2 in basis] for i1, j1 in basis]
        assert rank(gram, PRIME) <= len(basis) - (dim_e0B - dim_Be0)
    print("  Block-upper-triangular T_2..T_4, B_{2,1}, B_{2,2}: non-Frobenius & tr(J*B)=0 verified!")

    # --- 4.3 Semisimple log-Hessian weighted determinant inequality on M_2(F) x F ---
    # Basis of M_2(F) x F has dimension 5: first 4 entries are a 2x2 matrix, 5th is a scalar.
    # For generic basis e_1..e_5, sum m_alpha D_alpha = 2*D_1 + 1*D_2 >= sum_{i=1}^5 a_i!
    def det_m2(v):
        return v[0] * v[3] - v[1] * v[2]

    checked_bases = 0
    while checked_bases < 6:
        bas = [[RNG.randrange(-2, 3) for _ in range(5)] for _ in range(5)]
        if rank(bas, 0) < 5:
            continue
        checked_bases += 1
        # Monomials of det(X^(1)) (degree 2 in z_0..z_4) and X^(2) (degree 1 in z_0..z_4):
        pairs_d1 = {(i, i) for i in range(5) if det_m2(bas[i]) != 0}
        for i, j in combinations(range(5), 2):
            if det_m2([x + y for x, y in zip(bas[i], bas[j])]) != det_m2(bas[i]) + det_m2(bas[j]):
                pairs_d1.add((i, j))
        singles_d2 = {i for i in range(5) if bas[i][4] != 0}
        for a in product((1, 2, 3), repeat=5):
            D1 = max(a[i] + a[j] for i, j in pairs_d1)
            D2 = max(a[i] for i in singles_d2)
            assert 2 * D1 + D2 >= sum(a)
    print(f"  Semisimple M_2 x F log-Hessian inequality 2*D1 + D2 >= sum(a) verified on {checked_bases} non-coord bases x 243 weights!")

    # Verify all-q semisimple F^{q-1} telescoping sum and #77 factor-wise sinks on D_q!
    for q in (3, 4, 5):
        g_dq, _, _, _ = build_Dq_witnesses(q)
        b_dq = balls(g_dq, q)
        # In F^{q-1}, factor alpha in {1..q-1} has (a_alpha, b_alpha, h_alpha) = (1, alpha, alpha+1).
        # Sum of factor excesses equals q*d_1 - |A_q| identically, yet every factor alpha has a #77 vertex
        # where |A_{alpha+1}(i)| >= |A_1(i)| + |A_alpha(i)| (i.e. d_{alpha+1}(i) >= d_1(i))!
        for i in range(len(g_dq)):
            tot_exc = sum(len(b_dq[1][i]) + len(b_dq[al][i]) - len(b_dq[al + 1][i])
                          for al in range(1, q))
            assert tot_exc == q * len(b_dq[1][i]) - len(b_dq[q][i])
        for al in range(1, q):
            assert any(len(b_dq[al + 1][i]) >= len(b_dq[1][i]) + len(b_dq[al][i])
                       for i in range(len(g_dq)))
    print("  Semisimple F^{q-1} (q=3,4,5): exact telescoping sum + per-factor #77 sinks verified!")

    # --- 4.4 Complete exhaustion of ALL non-full-span M_2(F) matrix-unit tables at q = 3 ---
    pairs = [(0, 0), (0, 1), (1, 0), (1, 1)]
    TR = [0, 2, 1, 3]
    total_tel = 0
    c4_surj = 0
    cls_02 = 0
    cls_02_vis = 0
    cls_11 = 0
    cls_11_vis_invd = 0
    for a in product(range(4), repeat=4):
        if not any(a):
            continue
        for b in product(range(4), repeat=4):
            h_min = [0] * 4
            ok = True
            for idx, (i, k) in enumerate(pairs):
                mx = 0
                for j in range(2):
                    if a[2 * i + j] > 0 and b[2 * j + k] > 0:
                        mx = max(mx, a[2 * i + j] + b[2 * j + k])
                    if b[2 * i + j] > 0 and a[2 * j + k] > 0:
                        mx = max(mx, b[2 * i + j] + a[2 * j + k])
                if mx > 3:
                    ok = False
                    break
                h_min[idx] = mx
            if not ok:
                continue
            for h in product(*(range(h_min[idx], 4) for idx in range(4))):
                u = [sum(x >= r_lvl for x in a) for r_lvl in (1, 2, 3)]
                v = [sum(x >= r_lvl for x in b) for r_lvl in (1, 2, 3)]
                w = [sum(x >= r_lvl for x in h) for r_lvl in (1, 2, 3)]
                diff = [u[r_lvl] + v[r_lvl] - w[r_lvl] for r_lvl in range(3)]
                if not (diff[0] > 0 and diff[1] == diff[2] and diff[0] == -2 * diff[1]):
                    continue
                total_tel += 1
                g_rad = [max(-1, min([3] + [h[2 * i + k] - a[2 * i + j]
                                            for i in range(2) if a[2 * i + j] > 0])) for j, k in pairs]
                d_rad = [max(-1, min([3] + [h[2 * i + k] - b[2 * i + j]
                                            for i in range(2) if b[2 * i + j] > 0])) for j, k in pairs]
                in_coords = [(0, i, j, d) for i in range(2) for j in range(2) for d in range(1, a[2 * i + j] + 1)]
                in_coords += [(1, i, j, d) for i in range(2) for j in range(2) for d in range(1, b[2 * i + j] + 1)]
                out_coords = [(i, k, d) for i in range(2) for k in range(2) for d in range(1, h[2 * i + k] + 1)]
                out_id = {c: idx for idx, c in enumerate(out_coords)}
                # Check symbolic surjectivity on C_4 (random specialization over F_p)
                G_val = {(j, k, dt): RNG.randrange(1, PRIME)
                         for idx, (j, k) in enumerate(pairs) for dt in range(0, g_rad[idx] + 1)}
                D_val = {(j, k, dt): RNG.randrange(1, PRIME)
                         for idx, (j, k) in enumerate(pairs) for dt in range(0, d_rad[idx] + 1)}
                mat = [{} for _ in out_coords]
                for col, (typ, i, j, d1) in enumerate(in_coords):
                    for k in range(2):
                        rmax = g_rad[2 * j + k] if typ == 0 else d_rad[2 * j + k]
                        for dt in range(0, rmax + 1):
                            d2 = d1 + dt
                            if 1 <= d2 <= 3 and (i, k, d2) in out_id:
                                val = G_val[(j, k, dt)] if typ == 0 else (-D_val[(j, k, dt)]) % PRIME
                                mat[out_id[(i, k, d2)]][col] = (mat[out_id[(i, k, d2)]].get(col, 0) + val) % PRIME
                if len(reduce_rows(mat, PRIME)) == len(out_coords):
                    c4_surj += 1
                    rv = tuple(tuple(sum(a[2 * i + j] >= r_lvl for j in range(2))
                                     + sum(b[2 * i + j] >= r_lvl for j in range(2))
                                     - sum(h[2 * i + j] >= r_lvl for j in range(2))
                                     for r_lvl in (1, 2, 3)) for i in range(2))
                    vis = any(a[idx] >= 1 and h[TR[idx]] >= 3 for idx in range(4))
                    inv_d = (d_rad[0] >= 0 and d_rad[3] >= 0) or (d_rad[1] >= 0 and d_rad[2] >= 0)
                    if rv in (((0, 0, 0), (2, -1, -1)), ((2, -1, -1), (0, 0, 0))):
                        cls_02 += 1
                        if vis:
                            cls_02_vis += 1
                    else:
                        assert rv in (((1, -1, 0), (1, 0, -1)), ((1, 0, -1), (1, -1, 0)))
                        cls_11 += 1
                        if vis and inv_d:
                            cls_11_vis_invd += 1
    assert total_tel == 518 and c4_surj == 104
    assert cls_02 == 48 and cls_02_vis == 0
    assert cls_11 == 56 and cls_11_vis_invd == 18
    print(f"  M_2(F) q=3 exhaustion: {total_tel} telescoping -> {c4_surj} C_4-surj -> "
          f"{cls_02} in (0,2)-class ({cls_02_vis} trace-visible!) + "
          f"{cls_11} in (1,1)-class ({cls_11_vis_invd} trace-visible w/ inv D_0, ALL split d1-d2 & d1-d3!)")


def main():
    test_front1_collapse_and_benchmarks()
    test_front2_schur_and_deformations()
    test_front3_all_q_component_splitting()
    test_front4_loopholes()
    print("\nNeon 165 exact checks passed.")


if __name__ == "__main__":
    main()

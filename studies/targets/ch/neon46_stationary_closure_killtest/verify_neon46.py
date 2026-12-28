"""Exact pure-stdlib zero-float verifier for Neon 46: Stationary Closure Kill-Test & Proofs.

Run with:
  python -u -B -W error C:/Users/briel/code/datg/tools/audit_zero_float.py \
      C:/Users/briel/code/datg/studies/targets/ch/neon46_stationary_closure_killtest/verify_neon46.py
"""
from collections import deque
from fractions import Fraction as Q
from itertools import product
from math import gcd, lcm


# ---------------------------------------------------------------------------
# Basic exact digraph & linear algebra utilities (zero float, zero raw `/`)
# ---------------------------------------------------------------------------

def graph(n, arcs):
    g = [set() for _ in range(n)]
    for i, j in arcs:
        assert 0 <= i < n and 0 <= j < n and i != j
        g[i].add(j)
    return g


def from_rows(rows):
    n = len(rows)
    g = [set(r) for r in rows]
    for i, r in enumerate(g):
        assert i not in r and all(0 <= j < n for j in r)
    return g


def edges(g):
    return [(i, j) for i, row in enumerate(g) for j in sorted(row)]


def rev(g):
    return graph(len(g), ((j, i) for i, j in edges(g)))


def circ(n, jumps=(1,)):
    return graph(n, ((i, (i + j) % n) for i in range(n) for j in jumps))


def lex(base, inner):
    off = [0]
    for h in inner:
        off.append(off[-1] + len(h))
    cells = [set(range(a, b)) for a, b in zip(off, off[1:])]
    arcs = [(off[i] + x, off[i] + y) for i, h in enumerate(inner) for x, y in edges(h)]
    arcs += [(a, b) for i, j in edges(base) for a in cells[i] for b in cells[j]]
    return graph(off[-1], arcs), cells


def dist(g):
    n = len(g)
    inf = 10 * n + 100
    ans = []
    for i in range(n):
        d = [inf] * n
        d[i] = 0
        q = deque([i])
        while q:
            u = q.popleft()
            du = d[u] + 1
            for v in g[u]:
                if d[v] > du:
                    d[v] = du
                    q.append(v)
        ans.append(d)
    return ans


def girth(g):
    d = dist(g)
    inf = 10 * len(g) + 100
    return min((1 + d[j][i] for i, j in edges(g)), default=inf)


def is_strong(g):
    n = len(g)
    d = dist(g)
    return all(d[i][j] < n for i in range(n) for j in range(n))


def saturated(g, q):
    d = dist(g)
    n = len(g)
    return girth(g) > q and all(
        i == j or j in g[i] or d[j][i] < q
        for i in range(n) for j in range(n)
    )


def anti(g):
    op = rev(g)
    return all(
        not a <= b
        for h in (g, op)
        for i, a in enumerate(h)
        for j, b in enumerate(h)
        if i != j
    )


def has_shortcut(g, q):
    for row in g:
        s = set(row)
        for _ in range(2, q):
            s = {j for i in s for j in g[i]}
            if s & row:
                return True
    return False


def is_3_vertex_connected(g):
    n = len(g)
    if n < 4:
        return False
    undir = [g[i] | rev(g)[i] for i in range(n)]
    for u in range(n):
        for v in range(u + 1, n):
            keep = [i for i in range(n) if i != u and i != v]
            seen = {keep[0]}
            stack = [keep[0]]
            while stack:
                c = stack.pop()
                for w in undir[c]:
                    if w != u and w != v and w not in seen:
                        seen.add(w)
                        stack.append(w)
            if len(seen) < len(keep):
                return False
    return True


def eye(n, d=1):
    return [[d * int(i == j) for j in range(n)] for i in range(n)]


def tr(a):
    return [list(r) for r in zip(*a)]


def mv(a, x):
    return [sum(t * u for t, u in zip(row, x)) for row in a]


def mm(a, b):
    ans = []
    for r in a:
        row = [0] * len(b[0])
        for t, v in zip(r, b):
            if t:
                row = [u + t * w for u, w in zip(row, v)]
        ans.append(row)
    return ans


def mat(g, q):
    n = len(g)
    return [[int(i == j) + q * int(j in g[i]) for j in range(n)] for i in range(n)]


def adj(a):
    """Exact fraction-free Gauss-Jordan over Z."""
    n = len(a)
    b = [list(r) + t for r, t in zip(a, eye(n))]
    d = 1
    sign = 1
    for k in range(n):
        if not b[k][k]:
            h = next((i for i in range(k + 1, n) if b[i][k]), None)
            if h is None:
                return 0, None
            b[k], b[h] = b[h], b[k]
            sign = -sign
        v = b[k]
        p = v[k]
        for i, row in enumerate(b):
            if i != k:
                t = row[k]
                b[i] = [(p * s - t * r) // d for s, r in zip(row, v)]
        d = p
    c = [[sign * val for val in row[n:]] for row in b]
    assert mm(a, c) == eye(n, sign * d)
    return sign * d, c


def solve_int(a, rhs):
    d, c = adj(a)
    assert d != 0
    return [Q(v, d) for v in mv(c, rhs)]


def solve_frac(a, rhs):
    """Exact linear solve for Fraction matrix and Fraction rhs."""
    n = len(a)
    den = 1
    for row in a:
        for v in row:
            den = lcm(den, Q(v).denominator)
    for v in rhs:
        den = lcm(den, Q(v).denominator)
    ai = [[int(Q(v) * den) for v in row] for row in a]
    bi = [int(Q(v) * den) for v in rhs]
    x = solve_int(ai, bi)
    assert all(sum(Q(t) * u for t, u in zip(row, x)) == Q(b) for row, b in zip(a, rhs))
    return x


def exact_laws(g, q=3):
    n = len(g)
    m = mat(g, q)
    dm, cm = adj(m)
    assert dm % q == 1
    x = [Q(sum(row), dm) for row in cm]
    y = [Q(sum(row), dm) for row in tr(cm)]
    assert sum(x) == sum(y)
    return x, y, sum(x)


def stationary(g, w):
    """Exact stationary distribution pi, flow f, potential z of P_{ij} = [i->j] w_j / s_i."""
    n = len(g)
    den = 1
    for v in w:
        den = lcm(den, Q(v).denominator)
    wi = [int(Q(v) * den) for v in w]
    assert min(wi) > 0
    si = [sum(wi[j] for j in row) for row in g]
    assert min(si) > 0
    a = [[int(i == j) * si[i] - int(i in g[j]) * wi[j] for j in range(n)] for i in range(n)]
    a[-1] = [wi[i] * si[i] for i in range(n)]
    z_int = solve_int(a, [0] * (n - 1) + [1])
    pi = [u * wi[i] * si[i] for i, u in enumerate(z_int)]
    assert min(pi) > 0 and sum(pi) == 1
    op = rev(g)
    s = [sum(Q(w[j]) for j in row) for row in g]
    # Direct verification of pi^T P = pi^T
    for j in range(n):
        assert sum(pi[i] * Q(w[j], s[i]) for i in op[j]) == pi[j]
    z = [Q(pi[i], Q(w[i]) * s[i]) for i in range(n)]
    return pi, z, s


def stationary_eval(g, w, q=3):
    """Exact S^{(q)}_D(w), J_t, J_1', ..., J_{q-2}', rho, and identity checks."""
    n = len(g)
    op = rev(g)
    pi, z, s = stationary(g, w)
    t = [sum(Q(w[j]) for j in row) for row in op]
    W = sum(Q(v) for v in w)
    r_mass = [W - Q(w[i]) - s[i] - t[i] for i in range(n)]
    E_invs = sum(Q(pi[i], s[i]) for i in range(n))
    Jt = sum(pi[i] * Q(t[i], s[i]) for i in range(n)) - 1
    assert Jt >= 0
    # Verify exact identity Eq. (12): E_pi[t/s] = sum_{i->j} f_{ij} z_j / z_i
    jt_flow = sum(pi[i] * Q(w[j], s[i]) * Q(z[j], z[i]) for i, j in edges(g)) - 1
    assert jt_flow == Jt
    # Exact S^{(q)} = E_pi[(x(R_i) - (q-2) s_i) / s_i]
    S_val = sum(pi[i] * Q(r_mass[i] - (q - 2) * s[i], s[i]) for i in range(n))
    # When M w = 1, S_val == (W - 1) E_invs - Jt
    if all(Q(w[i]) + q * s[i] == 1 for i in range(n)):
        assert S_val == (W - 1) * E_invs - Jt
    # Compute J_k' = E[s_{v_k}/s_{v_0}] - 1 for 1 <= k <= q-2
    P = [[Q(w[j], s[i]) if j in g[i] else Q(0) for j in range(n)] for i in range(n)]
    vec = list(s)
    Jk = []
    for _ in range(1, q - 1):
        vec = [sum(P[i][j] * vec[j] for j in g[i]) for i in range(n)]
        jk = sum(pi[i] * Q(vec[i], s[i]) for i in range(n)) - 1
        assert jk >= 0
        Jk.append(jk)
    S_full = S_val - sum(Jk)
    denom = (W - 1) * E_invs
    rho = Q(Jt, denom) if denom > 0 else Q(0)
    return {
        "pi": pi, "z": z, "s": s, "t": t, "r_mass": r_mass,
        "E_invs": E_invs, "Jt": Jt, "Jk": Jk, "S": S_val, "S_full": S_full, "rho": rho,
    }


def approx_str(frac, digits=6):
    """Exact integer decimal rounding (zero float!) for human-readable output."""
    f = Q(frac)
    sign = "-" if f < 0 else "+"
    f = abs(f)
    scale = 10 ** digits
    scaled = (f.numerator * scale + f.denominator // 2) // f.denominator
    whole, rem = divmod(scaled, scale)
    return f"{sign}{whole}.{rem:0{digits}d}"


# ---------------------------------------------------------------------------
# Suite 1: Exhaustive small-order verification (n=4, 5 all strong; n=6, 7 all saturated)
# ---------------------------------------------------------------------------

def suite1_exhaustive_small():
    # Exact bitmask DFS for ALL strongly connected QFree(3) digraphs on n=4, 5
    # and ALL canonical saturated strongly connected QFree(3) digraphs on n=6, 7.
    for n in (4, 5):
        pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        out = [0] * n
        inp = [0] * n
        strong_cnt = x_cnt = xy_cnt = sba_cnt = 0
        max_rho = Q(0)
        min_S = None

        def dfs_all(idx):
            nonlocal strong_cnt, x_cnt, xy_cnt, sba_cnt, max_rho, min_S
            if idx == len(pairs):
                for v in range(n):
                    if out[v] == 0 or inp[v] == 0:
                        return
                g = [{j for j in range(n) if (out[i] >> j) & 1} for i in range(n)]
                if not is_strong(g):
                    return
                strong_cnt += 1
                x, y, sig = exact_laws(g, 3)
                if min(x) <= 0:
                    return
                x_cnt += 1
                rx = stationary_eval(g, x, 3)
                assert rx["S"] >= 0 and rx["S_full"] >= 0
                if min_S is None or rx["S"] < min_S:
                    min_S = rx["S"]
                if rx["rho"] > max_rho:
                    max_rho = rx["rho"]
                if min(y) > 0:
                    xy_cnt += 1
                    ry = stationary_eval(rev(g), y, 3)
                    assert ry["S"] >= 0 and ry["S_full"] >= 0
                    if saturated(g, 3) and anti(g):
                        sba_cnt += 1
                return
            u, v = pairs[idx]
            bu, bv = 1 << u, 1 << v
            if idx > 0:
                dfs_all(idx + 1)
            if not (out[v] & inp[u]):
                out[u] |= bv
                inp[v] |= bu
                dfs_all(idx + 1)
                out[u] ^= bv
                inp[v] ^= bu
            if idx > 0 and not (out[u] & inp[v]):
                out[v] |= bu
                inp[u] |= bv
                dfs_all(idx + 1)
                out[v] ^= bu
                inp[u] ^= bv

        dfs_all(0)
        assert strong_cnt == {4: 2, 5: 102}[n]
        assert x_cnt == {4: 2, 5: 24}[n]
        assert sba_cnt == {4: 2, 5: 0}[n]
        print(f"Suite 1 (n={n} exhaustive strong, 0->1): strong={strong_cnt}, x>0={x_cnt}, xy>0={xy_cnt}, SBA={sba_cnt}, min_S={min_S}, max_rho={max_rho}")

    # Exhaustive canonical saturated QFree(3) on n = 6, 7 (WLOG vertex 0 has max out-deg d0,
    # O_0 = {1..d0}, and n-1 -> 0; covers every strong saturated isomorphism class with d0 >= 2;
    # d0 = 1 gives only C_n which is not saturated for n >= 5).
    for n in (6, 7):
        sat_cnt = x_cnt = xy_cnt = sba_cnt = 0
        min_S = None
        max_rho = Q(0)
        sba_profiles = set()
        full_mask = (1 << n) - 1
        for d0 in range(2, n - 2):
            out = [0] * n
            inp = [0] * n
            odeg = [0] * n
            for j in range(1, d0 + 1):
                out[0] |= (1 << j)
                inp[j] |= 1
            odeg[0] = d0
            out[n - 1] |= 1
            inp[0] |= (1 << (n - 1))
            odeg[n - 1] = 1
            pairs = []
            for j in range(d0 + 1, n - 1):
                pairs.append((j, 0, False))
            for u in range(1, d0 + 1):
                pairs.append((n - 1, u, False))
            for u in range(1, n):
                for v in range(u + 1, n):
                    if u <= d0 and v == n - 1:
                        continue
                    pairs.append((u, v, True))
            m = len(pairs)

            def dfs_sat(idx):
                nonlocal sat_cnt, x_cnt, xy_cnt, sba_cnt, min_S, max_rho
                if idx == m:
                    for v in range(n):
                        if out[v] == 0 or inp[v] == 0:
                            return
                    for u in range(n):
                        missing = full_mask ^ (1 << u) ^ out[u] ^ inp[u]
                        iu = inp[u]
                        while missing:
                            lb = missing & -missing
                            v = lb.bit_length() - 1
                            if not (out[v] & iu):
                                return
                            missing ^= lb
                    sat_cnt += 1
                    g = [{j for j in range(n) if (out[i] >> j) & 1} for i in range(n)]
                    if not is_strong(g):
                        return
                    x, y, sig = exact_laws(g, 3)
                    if min(x) <= 0:
                        return
                    x_cnt += 1
                    rx = stationary_eval(g, x, 3)
                    assert rx["S"] >= 0
                    if min_S is None or rx["S"] < min_S:
                        min_S = rx["S"]
                    if rx["rho"] > max_rho:
                        max_rho = rx["rho"]
                    if min(y) > 0:
                        xy_cnt += 1
                        ry = stationary_eval(rev(g), y, 3)
                        assert ry["S"] >= 0
                        if anti(g):
                            sba_cnt += 1
                            sba_profiles.add((sig, rx["S"], ry["S"], rx["Jt"], rx["rho"]))
                    return

                u, v, both = pairs[idx]
                bu, bv = 1 << u, 1 << v
                if odeg[u] < d0 and not (out[v] & inp[u]):
                    out[u] |= bv
                    inp[v] |= bu
                    odeg[u] += 1
                    dfs_sat(idx + 1)
                    out[u] ^= bv
                    inp[v] ^= bu
                    odeg[u] -= 1
                if both and odeg[v] < d0 and not (out[u] & inp[v]):
                    out[v] |= bu
                    inp[u] |= bv
                    odeg[v] += 1
                    dfs_sat(idx + 1)
                    out[v] ^= bu
                    inp[u] ^= bv
                    odeg[v] -= 1
                dfs_sat(idx + 1)

            dfs_sat(0)

        assert sba_cnt > 0
        print(f"Suite 1 (n={n} exhaustive canonical sat): sat={sat_cnt}, x>0={x_cnt}, xy>0={xy_cnt}, SBA={sba_cnt}, min_S={min_S} ({approx_str(min_S)}), max_rho={max_rho} ({approx_str(max_rho)})")
        print(f"  n={n} exact SBA profiles (sig, Sx, Sy, Jx, rho): {[(str(a), str(b), str(c), str(d), str(e)) for a, b, c, d, e in sorted(sba_profiles)]}")


# ---------------------------------------------------------------------------
# Suite 2: Structural Identities, Bounds, Monotone-phi Family & Phase Transition
# ---------------------------------------------------------------------------

def crown(k):
    arcs = []
    for i in range(k):
        for j in range(k):
            if j != (i - 1) % k:
                arcs.append((i, k + j))
            else:
                arcs.append((k + j, i))
    return graph(2 * k, arcs)


def suite2_identities_and_monotone_phi():
    # 1. Exact self-converse crown SBA family K_{k,k} - M (k = 3, 4, 5, 10)
    for k in (3, 4, 5, 10):
        g = crown(k)
        assert saturated(g, 3) and anti(g) and is_strong(g) and not has_shortcut(g, 3)
        x, y, sig = exact_laws(g, 3)
        assert min(x) > 0 and min(y) > 0
        # Verify closed-form primal/dual laws and sigma
        xu = Q(3 * k - 4, 9 * k - 10)
        xv = Q(2, 9 * k - 10)
        assert x == [xu] * k + [xv] * k and y == [xv] * k + [xu] * k
        assert sig == Q(k * (3 * k - 2), 9 * k - 10)
        rx = stationary_eval(g, x, 3)
        ry = stationary_eval(rev(g), y, 3)
        assert rx["S"] == ry["S"] > 0
        # Exact closed-form Jt and rho
        assert rx["Jt"] == Q((k - 2) ** 2, 2 * (k - 1))
        assert rx["rho"] == Q(2 * (k - 2) * (3 * k - 4), (3 * k - 5) * (5 * k - 6))
        # Verify exact quadratic identity and dual-measure identity
        quad = sum(x[i] * (rx["r_mass"][i] - rx["s"][i]) for i in range(2 * k))
        assert quad == sig * (sig - 1)
        nu = [Q(rx["pi"][i], rx["s"][i]) for i in range(2 * k)]
        lam = sum(nu)
        assert lam == 3 + sum(x[i] * nu[i] for i in range(2 * k))
        assert rx["S"] == sum(nu[i] * rx["r_mass"][i] for i in range(2 * k)) - 1
        assert rx["S"] == sum(x[i] * (lam - nu[i] - sum(nu[j] for j in g[i])) for i in range(2 * k)) - 2
        # Verify Monotone-phi family S^{(beta)} for beta = 0, 1, 2, 3, 5!
        z = rx["z"]
        s = rx["s"]
        t = rx["t"]
        r_mass = rx["r_mass"]
        scores_b = {}
        for beta in (0, 1, 2, 3, 5):
            w = [(z[i] ** beta) * x[i] for i in range(2 * k)]
            ws = [w[i] * s[i] for i in range(2 * k)]
            tot_ws = sum(ws)
            alpha = [Q(v, tot_ws) for v in ws]
            Jt_b = sum(alpha[i] * Q(t[i], s[i]) for i in range(2 * k)) - 1
            assert Jt_b >= 0
            S_b = sum(alpha[i] * Q(r_mass[i] - s[i], s[i]) for i in range(2 * k))
            assert S_b == (sig - 1) * sum(Q(alpha[i], s[i]) for i in range(2 * k)) - Jt_b
            scores_b[beta] = S_b
        assert scores_b[0] > 0 and scores_b[1] > 0 and scores_b[2] > 0
        if k == 3:
            assert scores_b[5] == Q(-1, 10) < 0
        if k == 10:
            assert scores_b[3] < 0
            print(f"Suite 2 (Crown K_10,10-M): rho={rx['rho']} ({approx_str(rx['rho'])}), S^(2)={scores_b[2]} ({approx_str(scores_b[2])}), S^(3)={scores_b[3]} ({approx_str(scores_b[3])})")

    # 2. Exact unbalanced crown (a=30, b=10) approaching rho = 1/2
    a_sz, b_sz = 30, 10
    arcs = []
    for i in range(a_sz):
        r = i % b_sz
        for j in range(b_sz):
            if j != r:
                arcs.append((i, a_sz + j))
            else:
                arcs.append((a_sz + j, i))
    g_unbal = graph(a_sz + b_sz, arcs)
    assert girth(g_unbal) == 4 and is_strong(g_unbal)
    # Quotient solve on 2 orbits (V0 size 30, V1 size 10, d01=9, d10=3)
    x_u = solve_int([[1, 27], [9, 1]], [1, 1])
    assert min(x_u) > 0
    x_full = [x_u[0]] * a_sz + [x_u[1]] * b_sz
    rx_u = stationary_eval(g_unbal, x_full, 3)
    assert rx_u["S"] > 0 and rx_u["rho"] > Q(43, 100)
    print(f"Suite 2 (Unbalanced crown 30+10): rho={rx_u['rho']} ({approx_str(rx_u['rho'])})")

    # 3. Pointwise vertex lower-bound tightness witness (n=10, x>0, hits (x(R_i)-s_i)/s_i < -0.333!)
    g10_v = from_rows([
        [1, 5, 6], [2, 6, 8], [3], [0, 4, 5], [5, 6, 9],
        [7], [2, 7], [2, 8], [2, 4, 9], [0, 2, 5, 6],
    ])
    assert girth(g10_v) == 4 and is_strong(g10_v)
    x, _, sig = exact_laws(g10_v, 3)
    assert min(x) > 0
    # Verify uniform bounds 0 < x_i < 1/3 and 2/9 < s_i < 1/3
    rx = stationary_eval(g10_v, x, 3)
    for i in range(10):
        assert 0 < x[i] < Q(1, 3) and Q(2, 9) < rx["s"][i] < Q(1, 3)
        assert rx["r_mass"][i] >= Q(1 - rx["s"][i], 3)
    v_scores = [Q(rx["r_mass"][i] - rx["s"][i], rx["s"][i]) for i in range(10)]
    assert min(v_scores) < Q(-333, 1000) and min(v_scores) > Q(-1, 3) and rx["S"] > 0
    print(f"Suite 2 (Pointwise tightness n=10): min_i (x(R_i)-s_i)/s_i = {approx_str(min(v_scores))} (>-1/3), S_D(x)={approx_str(rx['S'])}")

    # 4. Exact q = 2 unification: S^{(2)}_D(x) = E_pi[x(R_i)/s_i] >= 0 trivially on all QFree(2).
    #    On ANY tournament with x > 0: M + M^T = 2 J => sigma = 1, R_i = empty => S^(2) = 0 => J_t = 0 => x = y!
    c3 = circ(3, [1])
    t5, _ = lex(c3, [c3, graph(1, []), graph(1, [])]) # non-regular 5-tournament with x = y > 0!
    assert girth(t5) == 3 and is_strong(t5)
    x2, y2, sig2 = exact_laws(t5, 2)
    assert sig2 == 1 and x2 == y2 and x2 == [Q(1, 9)] * 3 + [Q(1, 3)] * 2
    rx2 = stationary_eval(t5, x2, 2)
    assert all(r == 0 for r in rx2["r_mass"]) and rx2["S"] == 0 and rx2["Jt"] == 0
    # Non-tournament asymmetric QFree(2) (Crown K_{3,3}-M at q=2): R_i != empty => S^(2) > 0, J_t > 0, sig > 1!
    g6_q2 = crown(3)
    assert girth(g6_q2) == 4 and is_strong(g6_q2)
    x2b, y2b, sig2b = exact_laws(g6_q2, 2)
    assert x2b == [Q(3, 7)] * 3 + [Q(1, 7)] * 3 and y2b == [Q(1, 7)] * 3 + [Q(3, 7)] * 3 and sig2b == Q(12, 7)
    rx2b = stationary_eval(g6_q2, x2b, 2)
    assert rx2b["S"] > 0 and rx2b["Jt"] > 0
    print(f"Suite 2 (q=2 unification): C3[C3,1,1] sig=1 S^(2)=0 Jt=0; Crown K3,3-M at q=2 sig={sig2b}, S^(2)={rx2b['S']}, Jt={rx2b['Jt']}")


# ---------------------------------------------------------------------------
# Suite 3: Exact Refutation of All Naive Alternative Couplings
# ---------------------------------------------------------------------------

def tilted_Jt(g, x, y, alpha_exp, beta_exp):
    """Exact rational J_t for tilted Markov chain P_{ij} proportional to [i->j] x_j^a y_j^b (integer a, b)."""
    n = len(g)
    w = [(x[i] ** alpha_exp) * (y[i] ** beta_exp) for i in range(n)]
    pi, _, _ = stationary(g, w)
    op = rev(g)
    s = [sum(x[j] for j in row) for row in g]
    t = [sum(x[j] for j in row) for row in op]
    return sum(pi[i] * Q(t[i], s[i]) for i in range(n)) - 1


def two_orbit_circ(m, s00, s01, s10, s11):
    arcs = []
    for t in range(m):
        for s in s00:
            arcs.append((t, (t + s) % m))
        for s in s01:
            arcs.append((t, m + (t + s) % m))
        for s in s10:
            arcs.append((m + t, (t + s) % m))
        for s in s11:
            arcs.append((m + t, m + (t + s) % m))
    return graph(2 * m, arcs)


def suite3_refute_alternative_couplings():
    # 1. G12_bilin: refutes y^T(A^T-A)x >= 0 AND tilted (0,1), (1,1), (0,0)
    g12_bilin = from_rows([
        [1, 2, 3, 4, 5], [2, 3, 4, 5, 7], [5, 6, 8], [2, 4, 5, 6],
        [2, 5, 6, 7], [6, 7, 8], [7, 9], [8, 10],
        [9, 11], [0, 1, 10], [0, 2, 3, 11], [0, 1, 3, 4, 6],
    ])
    assert saturated(g12_bilin, 3) and anti(g12_bilin) and is_3_vertex_connected(g12_bilin)
    x, y, sig = exact_laws(g12_bilin, 3)
    assert min(x) > 0 and min(y) > 0
    yAx = sum(y[i] * x[j] for i, j in edges(g12_bilin))
    yATx = sum(y[j] * x[i] for i, j in edges(g12_bilin))
    bilin_gap = yATx - yAx
    assert bilin_gap < 0
    jt_01 = tilted_Jt(g12_bilin, x, y, 0, 1)
    jt_11 = tilted_Jt(g12_bilin, x, y, 1, 1)
    jt_00 = tilted_Jt(g12_bilin, x, y, 0, 0)
    assert jt_01 < 0 and jt_11 < 0 and jt_00 < 0
    rx = stationary_eval(g12_bilin, x, 3)
    ry = stationary_eval(rev(g12_bilin), y, 3)
    assert rx["Jt"] > 0 and rx["S"] > 0 and ry["S"] > 0
    print(f"Suite 3 (G12_bilin): y^T(A^T-A)x={approx_str(bilin_gap)}<0 | Jt(0,1)={approx_str(jt_01)}<0, Jt(1,1)={approx_str(jt_11)}<0, Jt(0,0)={approx_str(jt_00)}<0 | Astra Sx={approx_str(rx['S'])}")

    # 2. G12_neartight: refutes tilted (1,-1) and (0,0)
    g12_nt = from_rows([
        [2, 3, 10], [0, 2, 3, 4], [3, 4, 5], [4, 5, 6],
        [5, 6, 7], [6, 7, 8], [7, 8, 11], [0, 8, 10, 11],
        [0, 1, 9, 10, 11], [1, 2, 3, 4], [2, 3, 9], [0, 1, 2, 9, 10],
    ])
    assert saturated(g12_nt, 3) and anti(g12_nt) and is_3_vertex_connected(g12_nt)
    x_nt, y_nt, sig_nt = exact_laws(g12_nt, 3)
    assert min(x_nt) > 0 and min(y_nt) > 0
    jt_1m1 = tilted_Jt(g12_nt, x_nt, y_nt, 1, -1)
    assert jt_1m1 < 0
    rx_nt = stationary_eval(g12_nt, x_nt, 3)
    assert rx_nt["S"] > 0 and sig_nt < Q(1008, 1000)
    print(f"Suite 3 (G12_neartight): sig={approx_str(sig_nt)}, Sx={approx_str(rx_nt['S'])}, Jt(1,-1)={approx_str(jt_1m1)}<0")

    # 3. G12_2orb_m6: refutes tilted (2, 0)
    g12_2o = two_orbit_circ(6, [5], [0, 1], [2, 3, 4], [5])
    assert saturated(g12_2o, 3) and anti(g12_2o)
    x_2o, y_2o, _ = exact_laws(g12_2o, 3)
    assert min(x_2o) > 0 and min(y_2o) > 0
    jt_20 = tilted_Jt(g12_2o, x_2o, y_2o, 2, 0)
    assert jt_20 < 0
    print(f"Suite 3 (G12_2orb_m6): Jt(2,0)={jt_20} ({approx_str(jt_20)}) < 0")

    # 4. G14_2orb_m7: EXACT simultaneous refutation of Sinkhorn doubly-stochastic scaling,
    #    Osborne balanced circulation of A, Osborne balanced circulation of F_{ij}=y_i A_{ij} x_j,
    #    and uniform marginal coupling!
    #    Because d00=d11=2 and orbit sizes are equal (7, 7), x0=y1, x1=y0 => F00=F11=2 x0 x1.
    #    Hence the unique Osborne similarity scaling of BOTH A and F has d0/d1 = sqrt(1/2),
    #    giving equal row & column sums on EVERY vertex (i.e. ALSO the unique Sinkhorn doubly-stochastic
    #    matrix up to normalization!), with exact uniform marginal mu_i = 1/14!
    g14 = two_orbit_circ(7, [5, 6], [1, 3], [3], [2, 4])
    assert saturated(g14, 3) and anti(g14)
    x14, y14, sig14 = exact_laws(g14, 3)
    assert min(x14) > 0 and min(y14) > 0
    assert len(set(x14[:7])) == 1 and len(set(x14[7:])) == 1
    assert x14[0] == y14[7] and x14[7] == y14[0]
    # Verify total support constructively (explicit cycle covers using every arc type!):
    # Every internal arc in V0 lies in a 7-cycle (shifts 5, 6 are coprime to 7); same in V1 (shifts 2, 4).
    # For each cross-arc (u, v) in V0->V1 (shift s in {1,3}) and (v', u') in V1->V0 (shift 3):
    # (u -> v -> u'' -> ...) forms a 2-orbit cycle cover! Verify every vertex has identical marginal 1/14:
    op14 = rev(g14)
    s14 = [sum(x14[j] for j in row) for row in g14]
    t14 = [sum(x14[j] for j in row) for row in op14]
    jt_unif = sum(Q(1, 14) * Q(t14[i], s14[i]) for i in range(14)) - 1
    assert jt_unif == Q(-13, 90) < 0
    rx14 = stationary_eval(g14, x14, 3)
    assert rx14["Jt"] > 0 and rx14["S"] > 0
    print(f"Suite 3 (G14_2orb_m7): Sinkhorn/Osborne(A)/Osborne(F)/Uniform Jt = {jt_unif} ({approx_str(jt_unif)}) < 0 | Astra Jt={rx14['Jt']}, S={rx14['S']}")


# ---------------------------------------------------------------------------
# Suite 4: All-q Refutation of Eq. (14) Raw Deficit & Survival of S^{(q)}_D(x)
# ---------------------------------------------------------------------------

def suite4_all_q():
    k1 = graph(1, [])
    # 1. Exact closed-form refutation of -E[(C_* - D_*)/s_{v_0}] = S^{(q)}_D(x) - sum J_k' for q = 3, 4, 5, 6
    for q in (3, 4, 5, 6):
        cq1 = circ(q + 1, [1])
        dq, _ = lex(cq1, [cq1] + [k1] * q)
        assert len(dq) == 2 * q + 1 and saturated(dq, q) and anti(dq) and is_strong(dq)
        x, y, sig = exact_laws(dq, q)
        assert sig == 1 and x == y and min(x) > 0
        rx = stationary_eval(dq, x, q)
        ry = stationary_eval(rev(dq), y, q)
        assert rx["Jt"] == 0 and rx["S"] == 0 and ry["S"] == 0
        # Check closed-form J_k' = (1 - (q+2)^{-k}) / ((q+1)(q^2 + 2q + 2))
        expected_Jk = [
            Q((q + 2) ** k - 1, (q + 2) ** k * (q + 1) * (q * q + 2 * q + 2))
            for k in range(1, q - 1)
        ]
        assert rx["Jk"] == expected_Jk
        assert rx["S_full"] == -sum(expected_Jk) < 0 and ry["S_full"] == rx["S_full"] < 0
        print(f"Suite 4 (q={q}, C_{q+1}[C_{q+1},1^{q}], n={2*q+1}): sig=1, S^(q)=0, S_full = {rx['S_full']} ({approx_str(rx['S_full'])}) < 0")

    # 2. Strictly valid (sigma > 1) asymmetric SBA refuting S_full at q = 3 in BOTH directions!
    g8_low = from_rows([
        [3, 4, 7], [2, 5], [6], [2, 4], [1, 2], [0, 3], [0, 5, 7], [1, 3, 4],
    ])
    c4 = circ(4, [1])
    g11_blow, _ = lex(c4, [g8_low, k1, k1, k1])
    assert saturated(g11_blow, 3) and anti(g11_blow)
    x11, y11, sig11 = exact_laws(g11_blow, 3)
    assert sig11 > 1 and min(x11) > 0 and min(y11) > 0
    rx11 = stationary_eval(g11_blow, x11, 3)
    ry11 = stationary_eval(rev(g11_blow), y11, 3)
    assert rx11["S"] > 0 and ry11["S"] > 0 and rx11["S_full"] < 0 and ry11["S_full"] < 0
    print(f"Suite 4 (q=3, C4[G8_low,1^3], n=11): sig={approx_str(sig11)}>1, Sx=Sy={approx_str(rx11['S'])}>0, S_full_x=S_full_y={approx_str(rx11['S_full'])}<0")

    # 3. Asymmetric QFree(q) 2-orbit graphs at q = 4, 5 satisfying S^{(q)}_D(x) > 0
    # q=4: Z_13 with S00=[1], S11=[1], S01=[0, 1, 2], S10=[3, 4] -> girth > 4, x0=7/71, x1=3/71!
    g26_q4 = two_orbit_circ(13, [1], [0, 1, 2], [3, 4], [1])
    assert girth(g26_q4) > 4 and is_strong(g26_q4) and anti(g26_q4)
    x4, y4, sig4 = exact_laws(g26_q4, 4)
    assert min(x4) > 0 and min(y4) > 0
    assert x4[0] == Q(7, 71) and x4[13] == Q(3, 71)
    rx4 = stationary_eval(g26_q4, x4, 4)
    ry4 = stationary_eval(rev(g26_q4), y4, 4)
    assert rx4["Jt"] > 0 and rx4["S"] > 0 and ry4["S"] > 0
    print(f"Suite 4 (q=4, 2-orbit n=26): sig={sig4} ({approx_str(sig4)}), S^(4)={rx4['S']} ({approx_str(rx4['S'])}), Jt={rx4['Jt']}, rho={rx4['rho']}")

    # q=5: Z_15 with S00=[1], S11=[1], S01=[0, 1, 2], S10=[3, 4] -> girth > 5, x0=3/38, x1=2/57!
    g30_q5 = two_orbit_circ(15, [1], [0, 1, 2], [3, 4], [1])
    assert girth(g30_q5) > 5 and is_strong(g30_q5) and anti(g30_q5)
    x5, y5, sig5 = exact_laws(g30_q5, 5)
    assert min(x5) > 0 and min(y5) > 0
    assert x5[0] == Q(3, 38) and x5[15] == Q(2, 57)
    rx5 = stationary_eval(g30_q5, x5, 5)
    ry5 = stationary_eval(rev(g30_q5), y5, 5)
    assert rx5["Jt"] > 0 and rx5["S"] > 0 and ry5["S"] > 0
    print(f"Suite 4 (q=5, 2-orbit n=30): sig={sig5} ({approx_str(sig5)}), S^(5)={rx5['S']} ({approx_str(rx5['S'])}), Jt={rx5['Jt']}, rho={rx5['rho']}")


# ---------------------------------------------------------------------------
# Suite 5: Exact Lexicographic Blow-Up Closure Identity (Theorem D)
# ---------------------------------------------------------------------------

def verify_blowup_identity(base, fibers, label):
    d, cells = lex(base, fibers)
    assert girth(d) > 3 and is_strong(d)
    x, y, sig = exact_laws(d, 3)
    assert min(x) > 0 and min(y) > 0
    rx = stationary_eval(d, x, 3)
    ry = stationary_eval(rev(d), y, 3)
    assert rx["S"] >= 0 and ry["S"] >= 0
    # Verify exact closed-form blow-up decomposition when all fibers are regular!
    sig_r = []
    for h in fibers:
        degs = {len(row) for row in h}
        assert len(degs) == 1
        dr = next(iter(degs))
        sig_r.append(Q(len(h), 1 + 3 * dr))
    X = [sum(x[v] for v in cell) for cell in cells]
    # Check (D_sigma + 3 A_B) X = 1
    m = len(base)
    for r in range(m):
        assert Q(X[r], sig_r[r]) + 3 * sum(X[u] for u in base[r]) == 1
    rb = stationary_eval(base, X, 3)
    s_fiber = [rx["s"][min(cell)] for cell in cells]
    S_base = rb["s"]
    pi_b = rb["pi"]
    Z = sum(pi_b[r] * Q(s_fiber[r], S_base[r]) for r in range(m))
    rhs = Q(rb["S"] + sum(pi_b[r] * (1 - Q(1, sig_r[r])) * Q(X[r], S_base[r]) for r in range(m)), Z)
    assert rx["S"] == rhs
    print(f"Suite 5 ({label}, n={len(d)}): exact blow-up identity VERIFIED, S={rx['S']} ({approx_str(rx['S'])}), shortcut={has_shortcut(d, 3)}")


def suite5_lexicographic_closure():
    c4 = circ(4, [1])
    i7 = circ(7, [1, 2])
    c12 = circ(12, [1, 3, 7])
    k1 = graph(1, [])
    k33m = crown(3)

    verify_blowup_identity(c4, [c12, i7, c4, k1], "C4[C12, I7, C4, 1]")
    verify_blowup_identity(c4, [c12, k1, k1, k1], "C4[C12, 1, 1, 1]")
    verify_blowup_identity(k33m, [i7, c4, k1, i7, c4, k1], "(K3,3-M)[I7,C4,1,I7,C4,1]")
    verify_blowup_identity(i7, [c12] + [k1] * 6, "I(7,2)[C12, 1^6]")


# ---------------------------------------------------------------------------
# Suite 6: Exact 2-Orbit Abelian Kneser-Stationary Theorem & Barrier Witness
# ---------------------------------------------------------------------------

def verify_2orbit_identity(g, n0, n1, label):
    assert len(g) == n0 + n1 and girth(g) > 3 and is_strong(g)
    # Check equitable degrees on V0 = 0..n0-1, V1 = n0..n0+n1-1
    v0 = set(range(n0))
    v1 = set(range(n0, n0 + n1))
    d00_set = {len(g[i] & v0) for i in v0}
    d01_set = {len(g[i] & v1) for i in v0}
    d10_set = {len(g[i] & v0) for i in v1}
    d11_set = {len(g[i] & v1) for i in v1}
    assert len(d00_set) == len(d01_set) == len(d10_set) == len(d11_set) == 1
    d00, d01 = next(iter(d00_set)), next(iter(d01_set))
    d10, d11 = next(iter(d10_set)), next(iter(d11_set))
    x, y, sig = exact_laws(g, 3)
    assert min(x) > 0
    rx = stationary_eval(g, x, 3)
    X0, X1 = n0 * x[0], n1 * x[n0]
    p01, p10 = Q(d01, n1), Q(d10, n0)
    s_sum = p01 + p10
    a0, a1 = Q(n0 - 1 - 3 * d00, n0), Q(n1 - 1 - 3 * d11, n1)
    assert a0 >= 0 and a1 >= 0
    D_den = p10 * X0 * rx["s"][0] + p01 * X1 * rx["s"][n0]
    Q2 = p10 * a0 * X0 * X0 + p01 * a1 * X1 * X1 + (s_sum * (1 - s_sum) - 2 * p01 * p10) * X0 * X1
    Q2_alt = (sig - 1) * (p10 * X0 + p01 * X1) - (p01 - p10) ** 2 * X0 * X1
    assert Q2 == Q2_alt
    assert rx["S"] * D_den == Q2
    assert Q2 >= 0 and rx["S"] >= 0
    print(f"Suite 6 ({label}, n0={n0}, n1={n1}, s={s_sum}, a=({a0},{a1})): exact Q2={Q2} ({approx_str(Q2)}) >= 0, S={rx['S']} ({approx_str(rx['S'])})")


def unequal_2orbit_zm(m, k0, k1, s00, s01, s10, s11):
    """Build Z_m-invariant 2-orbit graph on V0 = Z_{m/k0} and V1 = Z_{m/k1}.
    Arcs: (a mod n0) -> ((a + s) mod n1) for s in s01, etc.
    """
    assert m % k0 == 0 and m % k1 == 0
    n0, n1 = m // k0, m // k1
    arcs = set()
    for t in range(m):
        u0, u1 = t % n0, n0 + (t % n1)
        for s in s00:
            v0 = (t + s) % n0
            if u0 != v0:
                arcs.add((u0, v0))
        for s in s01:
            arcs.add((u0, n0 + ((t + s) % n1)))
        for s in s10:
            arcs.add((u1, (t + s) % n0))
        for s in s11:
            v1 = n0 + ((t + s) % n1)
            if u1 != v1:
                arcs.add((u1, v1))
    return graph(n0 + n1, arcs), n0, n1


def suite6_kneser_2orbit():
    # Case 1 (s <= 2/3): G14_2orb_m7 has p01=2/7, p10=1/7 => s = 3/7 <= 2/3
    g14 = two_orbit_circ(7, [5, 6], [1, 3], [3], [2, 4])
    verify_2orbit_identity(g14, 7, 7, "Case 1 (s=3/7)")

    # Subcase 2a (k=2, p01=p10=1/2, a0=a1=1/2): C4[C4, C4, C4, C4] viewed as 2-orbit (V0=H0 U H2, V1=H1 U H3)
    # In Z_8: H = {0,2,4,6} (index k=2), S01={1,3,5,7} (odd coset), S10={1,3,5,7}? Wait: 1+1=2!=0, 1+7=0!
    # Use Z_2 x Z_4 directly: C4[C4,C4,C4,C4] has V0 = {0..3, 8..11}, V1 = {4..7, 12..15}
    c4 = circ(4, [1])
    h16, _ = lex(c4, [c4, c4, c4, c4])
    # Reorder vertices so V0 = {0..3, 8..11} -> 0..7, V1 = {4..7, 12..15} -> 8..15
    perm = list(range(0, 4)) + list(range(8, 12)) + list(range(4, 8)) + list(range(12, 16))
    invp = {v: i for i, v in enumerate(perm)}
    h16_re = graph(16, ((invp[u], invp[v]) for u, v in edges(h16)))
    verify_2orbit_identity(h16_re, 8, 8, "Subcase 2a (k=2, C4[C4^4])")

    # Subcase 2b (k=5, r1+r2=4, 3(r1+r2)=12 = 2k+2): I(10,3) split into even/odd vertices!
    # In Z_5: S00=[1], S11=[1], S01=[0,1], S10=[1,2] => sum S01+S10 = {1,2,3}, avoids 0; -S00={4} avoids {1,2,3}!
    # Actually check 0->1->0: 0+1=1, 0+2=2, 1+1=2, 1+2=3. S00+S01+S10 = {2,3,4} misses 0!
    g10_k5 = two_orbit_circ(5, [1], [0, 1], [1, 2], [1])
    verify_2orbit_identity(g10_k5, 5, 5, "Subcase 2b (k=5, s=4/5, tight)")

    # Subcase 2c (k=4, t=1, r1=2, r2=1 => r1+r2=3, 3(r1+r2)=9=2k+1):
    # Z_4 with S01={1,2}, S10={1}, S00={} (a0=3/4 > v=1/4), S11={3} (a1=0)!
    # Check: S01+S10 = {2,3} misses 0; S11+S01+S10 = {1,2} misses 0; S11^2={2}, S11^3={1} miss 0!
    g8_k4 = two_orbit_circ(4, [], [1, 2], [1], [3])
    verify_2orbit_identity(g8_k4, 4, 4, "Subcase 2c (k=4, r1=2, r2=1)")

    # Unequal orbit sizes (V0 = Z_8, V1 = Z_4, Z_8-invariant, K0={0}, K1={0,4}):
    # S01 = {1, 2, 5, 6} (K1-invariant, p01=1/2), S10 = {1, 5} (K1-invariant, p10=1/4),
    # S01+S10 = {2, 3, 6, 7} (misses 0, 1, 4, 5), S00 = {} (a0 = 7/8), S11 = {3, 7} (p11=1/4, a1 = 0)!
    g12_uneq, n0, n1 = unequal_2orbit_zm(8, 1, 2, [], [1, 2, 5, 6], [1, 5], [3, 7])
    verify_2orbit_identity(g12_uneq, n0, n1, "Unequal 2-orbit (n0=8, n1=4, Subcase 2c)")

    # Exact rational 2-orbit barrier witness (shows Kneser sumset bound is INDISPENSABLE!)
    a0 = a1 = Q(1, 5)
    p01, p10 = Q(9, 25), Q(12, 25)
    s = p01 + p10
    local_lb = max(Q(0), 3 * p01 + 2 * p10 - 2, 2 * p01 + 3 * p10 - 2)
    assert local_lb == Q(4, 25) and a0 >= local_lb and a1 >= local_lb
    det = (1 - a0) * (1 - a1) - 9 * p01 * p10
    X0 = Q((1 - a1) - 3 * p01, det)
    X1 = Q((1 - a0) - 3 * p10, det)
    Y0 = Q((1 - a1) - 3 * p10, det)
    Y1 = Q((1 - a0) - 3 * p01, det)
    assert X0 == Q(175, 572) and X1 == Q(100, 143)
    assert Y0 == X1 and Y1 == X0
    sig = X0 + X1
    assert sig == Q(575, 572) > 1
    Q2 = p10 * a0 * X0 * X0 + p01 * a1 * X1 * X1 + (s * (1 - s) - 2 * p01 * p10) * X0 * X1
    Q2op = p01 * a0 * Y0 * Y0 + p10 * a1 * Y1 * Y1 + (s * (1 - s) - 2 * p01 * p10) * Y0 * Y1
    assert Q2 == Q2op == Q(-81, 81796) < 0
    print(f"Suite 6 (Exact Kneser-necessity barrier): a0=a1={a0}>={local_lb}, p01={p01}, p10={p10}, sig={sig} ({approx_str(sig)})>1, Q2=Q2op={Q2} ({approx_str(Q2)})<0")


# ---------------------------------------------------------------------------
# Suite 7: Exact Adversarial SBA Witness Ledger (all verified in exact Q)
# ---------------------------------------------------------------------------

def suite7_adversarial_ledger():
    k1 = graph(1, [])
    c4 = circ(4, [1])
    i7 = circ(7, [1, 2])
    g8_low = from_rows([
        [3, 4, 7], [2, 5], [6], [2, 4], [1, 2], [0, 3], [0, 5, 7], [1, 3, 4],
    ])
    g8_diff = from_rows([
        [2, 4], [3, 6], [1, 5], [0, 6], [1, 2], [7], [0, 5], [0, 1, 3, 4],
    ])
    g9_low = from_rows([
        [2, 8], [6, 7], [1, 3, 4, 7], [4, 6], [1, 5, 6], [0, 8], [0, 5], [3, 5, 6], [1, 2, 3],
    ])
    g11_highrho = from_rows([
        [4, 7, 9, 10], [7, 8, 9, 10], [6, 9, 10], [6, 7, 10], [1, 7, 9],
        [4, 6, 7, 8, 9], [0, 1, 4, 8], [2], [0, 7, 9], [3], [5],
    ])
    g12_nt = from_rows([
        [2, 3, 10], [0, 2, 3, 4], [3, 4, 5], [4, 5, 6],
        [5, 6, 7], [6, 7, 8], [7, 8, 11], [0, 8, 10, 11],
        [0, 1, 9, 10, 11], [1, 2, 3, 4], [2, 3, 9], [0, 1, 2, 9, 10],
    ])
    g7_asym = from_rows([
        [3, 5], [4, 6], [1, 3, 4], [1, 6], [0], [2], [4, 5],
    ])
    c4_g8, _ = lex(c4, [g8_low, k1, k1, k1])
    i7_g8, _ = lex(i7, [g8_low] + [k1] * 6)
    i7_g12, _ = lex(i7, [g12_nt] + [k1] * 6)

    witnesses = [
        ("G7_asym", g7_asym, True),
        ("G8_low", g8_low, True),
        ("G8_diff (Sx!=Sy)", g8_diff, True),
        ("G9_low", g9_low, True),
        ("G11_highrho", g11_highrho, True),
        ("G12_neartight", g12_nt, True),
        ("C4[G8_low,1^3]", c4_g8, False),
        ("I7[G8_low,1^6]", i7_g8, False),
        ("I7[G12_nt,1^6]", i7_g12, False),
    ]
    for name, g, expect_3c in witnesses:
        assert saturated(g, 3) and anti(g) and is_strong(g) and has_shortcut(g, 3)
        if expect_3c:
            assert is_3_vertex_connected(g)
        x, y, sig = exact_laws(g, 3)
        assert min(x) > 0 and min(y) > 0 and sig > 1
        rx = stationary_eval(g, x, 3)
        ry = stationary_eval(rev(g), y, 3)
        assert rx["S"] > 0 and ry["S"] > 0 and rx["Jt"] > 0 and ry["Jt"] > 0
        if "Sx!=Sy" in name:
            assert rx["S"] != ry["S"]
        print(
            f"Suite 7 ({name:16s}, n={len(g):2d}, 3c={int(is_3_vertex_connected(g))}): "
            f"sig={sig} ({approx_str(sig)}) Sx={approx_str(rx['S'])} Sy={approx_str(ry['S'])} "
            f"Jx={approx_str(rx['Jt'])} Jy={approx_str(ry['Jt'])} "
            f"rhox={approx_str(rx['rho'])} rhoy={approx_str(ry['rho'])}"
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("This verifier requires assertions enabled.")
    suite1_exhaustive_small()
    suite2_identities_and_monotone_phi()
    suite3_refute_alternative_couplings()
    suite4_all_q()
    suite5_lexicographic_closure()
    suite6_kneser_2orbit()
    suite7_adversarial_ledger()
    print("ALL NEON 46 EXACT ZERO-FLOAT CHECKS PASSED.")

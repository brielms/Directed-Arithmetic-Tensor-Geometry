#!/usr/bin/env python3
"""W4-M3 Probe 2: Deep Dissection of n=5,6,7,8..14 Regimes 1-4 (q=3 and q=4),
Extreme Rays of Tight-Singleton Weak Cones, Prime & Unweighted Witnesses, and Hall-Circ Bridge."""

from __future__ import annotations

import itertools
import random
from fractions import Fraction

# Import helpers from probe1 (exploratory script only; final verifier will be 100% standalone)
from w4_m3_probe1 import (
    Dinic,
    G7_UNW_EB,
    G10_G5_EB,
    Mq_rows,
    bool_pow,
    build_g6_bip,
    build_g8_marc,
    build_g9_canon,
    build_handle_circle,
    build_obs6,
    check_hall_circ,
    check_weak_all_subsets,
    check_weak_sd_M,
    check_weak_sd_univ,
    circulant,
    directed_girth,
    enumerate_sc_c3free_noniso,
    is_strongly_connected,
    refl_mat,
    solve_lp_max,
    transpose_mat,
    weak_ineq_rows,
)


def rational_approx(w: list[float], max_den: int = 1000) -> list[int]:
    fracs = [Fraction(x).limit_denominator(max_den) for x in w]
    from math import lcm
    L = 1
    for f in fracs:
        L = lcm(L, f.denominator)
    ints = [int(f * L) for f in fracs]
    from math import gcd
    g = 0
    for v in ints:
        g = gcd(g, abs(v))
    if g > 1:
        ints = [v // g for v in ints]
    return ints


def is_prime_digraph(adj: list[list[int]]) -> bool:
    """True iff adj has no proper nontrivial module M (2 <= |M| <= n-1):
    for all u, v in M and x not in M, adj[u][x]==adj[v][x] and adj[x][u]==adj[x][v]."""
    n = len(adj)
    for r in range(2, n):
        for subset in itertools.combinations(range(n), r):
            S = set(subset)
            u0 = subset[0]
            ok = True
            for x in range(n):
                if x in S:
                    continue
                for v in subset[1:]:
                    if adj[u0][x] != adj[v][x] or adj[x][u0] != adj[x][v]:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                return False
    return True


def exact_nullspace(M: list[list[int]]) -> list[list[Fraction]]:
    """Exact Gaussian elimination over Q to compute a basis for ker(M)."""
    m = len(M)
    n = len(M[0])
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(m)]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = -1
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv == -1:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1, 1) / A[r][c]
        A[r] = [v * inv for v in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(n)]
        piv_cols.append(c)
        r += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * n
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(piv_cols):
            vec[pc] = -A[row_idx][fc]
        basis.append(vec)
    return basis


def probe_cone_random_directions(adj: list[list[int]], q: int, mode: str, n_dirs: int = 30, min_w: float = 1e-4, rng=None):
    """mode in {'weak', 'doubly_weak', 'tight_weak', 'tight_dw', 'doubly_tight_dw'}.
    Samples extreme points of the polytope {w >= min_w, sum w = 1, ...} in random directions
    and tests Hall-Circ, Weak-SD Univ, Weak-SD (M), and M_q w."""
    if rng is None:
        rng = random.Random(42)
    n = len(adj)
    rows_A = weak_ineq_rows(adj, q)
    rows_AT = weak_ineq_rows(transpose_mat(adj), q) if "dw" in mode or "doubly" in mode else []
    MqA = Mq_rows(adj, q)
    MqAT = Mq_rows(transpose_mat(adj), q)

    rows = list(rows_A)
    if mode in ("doubly_weak", "tight_dw", "doubly_tight_dw"):
        rows += rows_AT

    rem = 1.0 - n * min_w
    A_ub = [[-float(v) for v in r] for r in rows]
    b_ub = [min_w * float(sum(r)) for r in rows]
    A_eq = [[1.0] * n]
    b_eq = [rem]
    if mode in ("tight_weak", "tight_dw", "doubly_tight_dw"):
        for i in range(n):
            A_eq.append([float(v) for v in MqA[i]])
            b_eq.append(-min_w * float(sum(MqA[i])))
    if mode == "doubly_tight_dw":
        for i in range(n):
            A_eq.append([float(v) for v in MqAT[i]])
            b_eq.append(-min_w * float(sum(MqAT[i])))

    # Quick feasibility check
    st, _, y0 = solve_lp_max([0.0] * n, A_ub, b_ub, A_eq, b_eq)
    if st != "optimal":
        return {"feasible": False, "samples": []}

    found = []
    seen_w = set()
    # Directions: sum(M_q w), sum(M_q^T w), +/- e_i, plus random
    dirs = [
        [float(sum(MqA[i][j] for i in range(n))) for j in range(n)],
        [float(sum(MqAT[i][j] for i in range(n))) for j in range(n)],
    ]
    for i in range(n):
        d1 = [0.0] * n
        d1[i] = 1.0
        dirs.append(d1)
        d2 = [0.0] * n
        d2[i] = -1.0
        dirs.append(d2)
    for _ in range(n_dirs):
        dirs.append([rng.uniform(-1.0, 1.0) for _ in range(n)])

    for c in dirs:
        st, _, y = solve_lp_max(c, A_ub, b_ub, A_eq, b_eq)
        if st != "optimal":
            continue
        w_f = [yi + min_w for yi in y]
        # Try clean integer scaling at multiple resolutions
        for max_den in (20, 100, 1000, 10000):
            w_int = rational_approx(w_f, max_den=max_den)
            if any(x <= 0 for x in w_int):
                continue
            okA, _, _ = check_weak_all_subsets(adj, w_int, q)
            if not okA:
                continue
            if mode in ("doubly_weak", "tight_dw", "doubly_tight_dw"):
                okT, _, _ = check_weak_all_subsets(transpose_mat(adj), w_int, q)
                if not okT:
                    continue
            if mode in ("tight_weak", "tight_dw", "doubly_tight_dw"):
                if any(sum(MqA[i][j] * w_int[j] for j in range(n)) != 0 for i in range(n)):
                    continue
            if mode == "doubly_tight_dw":
                if any(sum(MqAT[i][j] * w_int[j] for j in range(n)) != 0 for i in range(n)):
                    continue
            key = tuple(w_int)
            if key not in seen_w:
                seen_w.add(key)
                hc_ok, hc_def, hc_Z = check_hall_circ(adj, w_int)
                u_ok, u_val, u_U = check_weak_sd_univ(adj, w_int)
                m_ok, m_val, m_U = check_weak_sd_M(adj, w_int) if q == 3 else (None, None, None)
                m_vec = [sum(MqA[i][j] * w_int[j] for j in range(n)) for i in range(n)]
                mT_vec = [sum(MqAT[i][j] * w_int[j] for j in range(n)) for i in range(n)]
                found.append({
                    "w": w_int,
                    "M_q": m_vec,
                    "M_q_T": mT_vec,
                    "hc_ok": hc_ok,
                    "hc_def": hc_def,
                    "hc_Z": hc_Z,
                    "u_ok": u_ok,
                    "u_val": u_val,
                    "m_ok": m_ok,
                    "m_val": m_val,
                })
            break
    return {"feasible": True, "samples": found}


def adj_to_edges(adj: list[list[int]]) -> list[tuple[int, int]]:
    n = len(adj)
    return [(i, j) for i in range(n) for j in range(n) if adj[i][j]]


def main():
    print("=" * 78)
    print("W4-M3 PROBE 2: EXHAUSTIVE n=5,6 ANATOMY + TIGHT CONES + NAMED + q=4")
    print("=" * 78)

    # ------------------------------------------------------------------
    # PART 1: Dissect ALL 4 SC C_3-free graphs on n = 5!
    # ------------------------------------------------------------------
    print("\n[PART 1] ALL 4 SC C_3-FREE DIGRAPHS ON n = 5:")
    g5_list = enumerate_sc_c3free_noniso(5)
    for idx, adj in enumerate(g5_list):
        edges = adj_to_edges(adj)
        prime = is_prime_digraph(adj)
        g = directed_girth(adj)
        w1 = [1] * 5
        hc_ok, hc_def, hc_Z = check_hall_circ(adj, w1)
        u_ok, u_val, u_U = check_weak_sd_univ(adj, w1)
        m_ok, m_val, m_U = check_weak_sd_M(adj, w1)
        print(f"  n=5 idx={idx} (g={g}, m={len(edges)}, prime={prime}): edges={edges}")
        print(f"    w=1^5: HC={hc_ok}(def={hc_def},Z={hc_Z}) | P_univ={u_ok}(val={u_val}) | (M)={m_ok}(val={m_val})")
        for mode in ("weak", "doubly_weak", "tight_weak", "doubly_tight_dw"):
            res = probe_cone_random_directions(adj, 3, mode, n_dirs=15)
            if not res["feasible"]:
                print(f"    {mode:16s}: INFEASIBLE")
            else:
                samps = res["samples"]
                any_u_fail = [s for s in samps if not s["u_ok"]]
                any_m_fail = [s for s in samps if s["m_ok"] is False]
                any_hc_fail = [s for s in samps if not s["hc_ok"]]
                print(f"    {mode:16s}: FEAS ({len(samps)} exact w) | U_fail={len(any_u_fail)}, M_fail={len(any_m_fail)}, HC_fail={len(any_hc_fail)}")
                if any_u_fail:
                    s = min(any_u_fail, key=lambda x: sum(x["w"]))
                    print(f"      MIN U_FAIL: w={s['w']} (sum={sum(s['w'])}), M3={s['M_q']}, M3T={s['M_q_T']}, HC={s['hc_ok']}, U_val={s['u_val']}, M_val={s['m_val']}")
                elif any_hc_fail:
                    s = min(any_hc_fail, key=lambda x: sum(x["w"]))
                    print(f"      MIN HC_FAIL: w={s['w']}, HC_def={s['hc_def']}, Z={s['hc_Z']}, U={s['u_ok']}, M={s['m_ok']}")

    # ------------------------------------------------------------------
    # PART 2: ALL 75 SC C_3-free graphs on n = 6 — ALL REGIMES (1,2,3,4a,4b,4c)!
    # ------------------------------------------------------------------
    print("\n[PART 2] ALL 75 SC C_3-FREE DIGRAPHS ON n = 6:")
    g6_list = enumerate_sc_c3free_noniso(6)
    stats = {m: {"feas": 0, "u_fail": 0, "m_fail": 0, "hc_fail": 0, "prime_u_fail": 0, "unw_u_fail": 0}
             for m in ("weak", "doubly_weak", "tight_weak", "tight_dw", "doubly_tight_dw")}
    for idx, adj in enumerate(g6_list):
        prime = is_prime_digraph(adj)
        # Check unweighted weak/doubly-weak
        w1 = [1] * 6
        wk1, _, _ = check_weak_all_subsets(adj, w1, 3)
        wkT1, _, _ = check_weak_all_subsets(transpose_mat(adj), w1, 3)
        if wk1:
            Mq = Mq_rows(adj, 3)
            m3w = [sum(Mq[i][j] for j in range(6)) for i in range(6)]
            u_ok, u_val, _ = check_weak_sd_univ(adj, w1)
            m_ok, m_val, _ = check_weak_sd_M(adj, w1)
            hc_ok, hc_def, _ = check_hall_circ(adj, w1)
            if not u_ok or any(v > 0 for v in m3w):
                print(f"  [UNWEIGHTED n=6 WEAK HIT!] idx={idx} prime={prime} DW={wkT1} M3={m3w} HC={hc_ok} U={u_ok}({u_val}) M={m_ok}({m_val})")
        for mode in ("weak", "doubly_weak", "tight_weak", "tight_dw", "doubly_tight_dw"):
            res = probe_cone_random_directions(adj, 3, mode, n_dirs=10)
            if not res["feasible"]:
                continue
            stats[mode]["feas"] += 1
            samps = res["samples"]
            u_fails = [s for s in samps if not s["u_ok"]]
            m_fails = [s for s in samps if s["m_ok"] is False]
            hc_fails = [s for s in samps if not s["hc_ok"]]
            if u_fails:
                stats[mode]["u_fail"] += 1
                if prime:
                    stats[mode]["prime_u_fail"] += 1
                    s = min(u_fails, key=lambda x: sum(x["w"]))
                    print(f"  [PRIME n=6 {mode} U_FAIL!] idx={idx} edges={adj_to_edges(adj)}")
                    print(f"    w={s['w']} M3={s['M_q']} M3T={s['M_q_T']} HC={s['hc_ok']} U_val={s['u_val']} M_val={s['m_val']}")
            if m_fails:
                stats[mode]["m_fail"] += 1
            if hc_fails:
                stats[mode]["hc_fail"] += 1
                if mode in ("tight_weak", "tight_dw", "doubly_tight_dw"):
                    s = min(hc_fails, key=lambda x: sum(x["w"]))
                    print(f"  [TIGHT n=6 {mode} HC_FAIL!] idx={idx} prime={prime} w={s['w']} HC_def={s['hc_def']} Z={s['hc_Z']} U={s['u_ok']}({s['u_val']}) M={s['m_ok']}({s['m_val']})")
            if mode in ("tight_weak", "tight_dw", "doubly_tight_dw") and (u_fails or m_fails):
                s = min(u_fails or m_fails, key=lambda x: sum(x["w"]))
                print(f"  [*** REGIME 4 HIT ON n=6 ({mode}) ***] idx={idx} prime={prime} w={s['w']} M3={s['M_q']} M3T={s['M_q_T']} HC={s['hc_ok']} U={s['u_ok']}({s['u_val']}) M={s['m_ok']}({s['m_val']})")
    print("\n  SUMMARY n = 6 (75 SC C_3-free graphs):")
    for mode, d in stats.items():
        print(f"    {mode:18s}: {d}")

    # ------------------------------------------------------------------
    # PART 3: Named graphs (G6_bip, G7_unw_eb, G8_marc, R_8, H_2, G_9, G10_g5_eb, N_3, C_7(1,2), C_10(1,2,3))
    # ------------------------------------------------------------------
    print("\n[PART 3] NAMED GRAPHS WEAK / DOUBLY-WEAK / TIGHT CONE ANALYSIS:")
    named = [
        ("C_4", circulant(4, [1]), 3),
        ("C_5", circulant(5, [1]), 3),
        ("C_5 (q=4)", circulant(5, [1]), 4),
        ("C_6", circulant(6, [1]), 3),
        ("C_6 (q=4)", circulant(6, [1]), 4),
        ("G6_bip", build_g6_bip(), 3),
        ("Circ_7(1,2)", circulant(7, [1, 2]), 3),
        ("G7_unw_eb", G7_UNW_EB, 3),
        ("G8_marc", build_g8_marc(), 3),
        ("R_8=C_8(1,3)", circulant(8, [1, 3]), 3),
        ("C_4[I_2]", [[1 if (j // 2) == ((i // 2) + 1) % 4 else 0 for j in range(8)] for i in range(8)], 3),
        ("H_2", build_handle_circle(2), 3),
        ("G_9", build_g9_canon(), 3),
        ("C_10(1,2,3)", circulant(10, [1, 2, 3]), 3),
        ("G10_g5_eb (q=3)", G10_G5_EB, 3),
        ("G10_g5_eb (q=4)", G10_G5_EB, 4),
        ("N_3=C_11(1,2,4)", circulant(11, [1, 2, 4]), 3),
        ("C_11(1,3) (q=4)", circulant(11, [1, 3]), 4),
    ]
    for name, adj, q in named:
        n = len(adj)
        Mq = Mq_rows(adj, q)
        ker = exact_nullspace(Mq)
        kerT = exact_nullspace(Mq_rows(transpose_mat(adj), q))
        print(f"  {name:18s} (n={n:2d}, q={q}, g={directed_girth(adj)}, prime={is_prime_digraph(adj)}): dim ker(M_q)={len(ker)}, dim ker(M_q^T)={len(kerT)}")
        if n <= 11:
            for mode in ("weak", "doubly_weak", "tight_weak", "doubly_tight_dw"):
                res = probe_cone_random_directions(adj, q, mode, n_dirs=15)
                if res["feasible"]:
                    samps = res["samples"]
                    uf = [s for s in samps if not s["u_ok"]]
                    mf = [s for s in samps if s["m_ok"] is False]
                    hcf = [s for s in samps if not s["hc_ok"]]
                    mq_pos = [s for s in samps if any(v > 0 for v in s["M_q"])]
                    print(f"    {mode:16s}: FEAS ({len(samps)} w) | Mq>0:{len(mq_pos)}, U_fail:{len(uf)}, M_fail:{len(mf)}, HC_fail:{len(hcf)}")
                    if uf:
                        s = min(uf, key=lambda x: sum(x["w"]))
                        print(f"      U_FAIL ex: w={s['w']}, Mq={s['M_q']}, MqT={s['M_q_T']}, HC={s['hc_ok']}, U_val={s['u_val']}, M_val={s['m_val']}")
                    elif hcf:
                        s = min(hcf, key=lambda x: sum(x["w"]))
                        print(f"      HC_FAIL ex: w={s['w']}, HC_def={s['hc_def']}, Z={s['hc_Z']}, U={s['u_ok']}, M={s['m_ok']}")


if __name__ == "__main__":
    main()

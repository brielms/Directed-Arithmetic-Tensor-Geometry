#!/usr/bin/env python3
r"""W2-B Script 1: Exact DM Tight Lattice & Theorem C Structural Bridge Verification.

Immediately checks:
1. Full DM tight lattice L_tight(G) = {J : dim L_J = 2*r*|J|} on the 7-vertex L3 > L1 witness
   (mission1_l234_witnesses.json, root=6, a=[1,0,0,2,1,1,1]) at r=1 and r=2 over two primes.
2. Existence of an invertible normalized (P | Q) solution on the 7-vertex witness.
3. Exact comparison between L0, L0+, L1, L2, L3, DM Theorem L2 ([i]={i} and i not in A(J^<(i))),
   and full Theorem C ([i]={i} and pi_i(L_{J^<(i)} cap L_i) = 0).
4. Large sweep on general compatible (A, B) (n=5..8) verifying the Exact Bridge Theorem and
   isolating all strict Venn-diagram separations:
   - L3 > DM-L2 (e.g. 7-vertex witness at root 6!)
   - L1 > DM-L2
   - DM-L2 > L1 (does DM-L2 ever require L3 to witness tightness of J^<(i)?)
   - [i]={i} with i in A(J^<(i)) and pi_i(L_{J^<(i)} cap L_i) != 0 (Thm C fails despite singleton DM!)
   - |[i]| >= 2 (non-singleton DM component -> Thm C fails at ALL levels L0..L5!)
"""

from __future__ import annotations

import json
import random
import sys
import time

sys.path.insert(0, "cloud_ch_closure/scripts")

from mission1_ncrank import (
    PRIMES,
    build_Dr_matrix,
    build_W_spaces,
    check_compatible,
    check_local_onto,
    check_tight_rooted_set,
    eval_subspace_tuple,
    is_coordinate_subspace_tuple,
    make_reflexive,
    mod_nullspace_basis,
    mod_rowspace_basis,
    mod_rref,
    rel_mul,
    wong_extract_subspaces,
)
from mission1_deep_ncrank import random_sc_qfree
from mission1_cpsat_and_anatomy import extract_partition_of_subspace


def sample_generic_G(B_refl: list[list[int]], m: int, r: int, p: int, rng: random.Random):
    """Sample generic G[h][v][z] (r x r matrix over F_p) supported on B_refl."""
    n = len(B_refl)
    G = [[[None for _ in range(n)] for _ in range(n)] for _ in range(m)]
    for h in range(m):
        for v in range(n):
            for z in range(n):
                if B_refl[v][z]:
                    G[h][v][z] = [[rng.randrange(1, p) for _ in range(r)] for _ in range(r)]
    return G


def build_left_kernel_basis(
    B_refl: list[list[int]],
    G,
    S: list[int],
    m: int,
    r: int,
    p: int,
) -> list[list[int]]:
    """Compute basis of L(S) embedded in ambient RowSpace (length n * m * r) over F_p.
    Index for (v, h, c') is (v * m + h) * r + c'.
    Equation for (z, c): sum_{v in S, B[v][z]} sum_{h, c'} G[h][v][z][c'][c] * u[v, h, c'] = 0.
    """
    n = len(B_refl)
    ambient = n * m * r
    if not S:
        return []
    S_sorted = sorted(S)
    S_len = len(S_sorted)
    SB = sorted({z for v in S_sorted for z in range(n) if B_refl[v][z]})
    ncols = S_len * m * r
    nrows = len(SB) * r
    mat = [[0] * ncols for _ in range(nrows)]
    for zi, z in enumerate(SB):
        for vi, v in enumerate(S_sorted):
            if not B_refl[v][z]:
                continue
            for h in range(m):
                blk = G[h][v][z]
                col_base = (vi * m + h) * r
                row_base = zi * r
                for c_in in range(r):
                    blk_row = blk[c_in]
                    for c_out in range(r):
                        mat[row_base + c_out][col_base + c_in] = blk_row[c_out]
    ns = mod_nullspace_basis(mat, ncols, p)
    # Embed into ambient
    embedded = []
    for vec in ns:
        full = [0] * ambient
        for vi, v in enumerate(S_sorted):
            src = vi * m * r
            dst = v * m * r
            full[dst : dst + m * r] = vec[src : src + m * r]
        embedded.append(full)
    return embedded


def compute_dm_structure(
    A_refl: list[list[int]],
    B_refl: list[list[int]],
    m: int,
    r: int,
    p: int,
    rng: random.Random,
):
    """Compute exact L_j, K_i, full dim L_J table (n <= 10), L_tight(G), DM components [i],
    existence of invertible normalized (P|Q), and verify DM Theorems L1/L2 & Exact Bridge!
    """
    n = len(A_refl)
    k = m - 1
    G = sample_generic_G(B_refl, m, r, p, rng)
    ok_onto, a_vec = check_local_onto(A_refl, B_refl, m)

    # Compute L_j = L(jA) and K_i = L(N_i)
    L_j = []
    K_i = []
    for j in range(n):
        jA = [v for v in range(n) if A_refl[j][v]]
        Nj = [v for v in range(n) if v != j and A_refl[j][v]]
        Lj_b = build_left_kernel_basis(B_refl, G, jA, m, r, p)
        Kj_b = build_left_kernel_basis(B_refl, G, Nj, m, r, p)
        L_j.append(Lj_b)
        K_i.append(Kj_b)

    # Check local ONTO + DiagSurj numerically
    dims_L = [len(b) for b in L_j]
    dims_K = [len(b) for b in K_i]
    expected_L = [r * (k + a_vec[j]) for j in range(n)]
    expected_K = [r * a_vec[j] for j in range(n)]

    # Compute dim L_J for all 2^n subsets J
    ambient = n * m * r
    dim_LJ = {}
    tight_sets = []
    has_rado_pq = True
    rado_violations = []

    for mask in range(1 << n):
        vecs = []
        cnt = 0
        for j in range(n):
            if (mask >> j) & 1:
                vecs.extend(L_j[j])
                cnt += 1
        rk = len(mod_rowspace_basis(vecs, ambient, p)) if vecs else 0
        dim_LJ[mask] = rk
        if rk < k * r * cnt:
            has_rado_pq = False
            rado_violations.append((mask, rk, k * r * cnt))
        if rk == k * r * cnt:
            tight_sets.append(mask)

    # Check if an explicit invertible NORMALIZED (P|Q) exists over F_p by random selection from L_j!
    # A normalized row block at j picks k*r rows from L_j whose diagonal (j, 0..k-1) block is I_{kr}.
    # Since K_j = ker(pi_j|_{L_j}) has codimension k*r in L_j, the affine space of normalized sections
    # at j is: pick any particular basis B_j of L_j with diag(B_j) = I_{kr}, and add random K_j combos!
    pq_invertible_norm = False
    if has_rado_pq:
        # Check P_diag_proj for each j
        k_ambient = n * k * r
        # Project ambient vector to first k slots (P-part)
        def proj_P(vec):
            out = []
            for v in range(n):
                base = v * m * r
                out.extend(vec[base : base + k * r])
            return out

        def proj_j_P(vec, j):
            base = j * m * r
            return vec[base : base + k * r]

        # Build canonical normalized sections for each j
        norm_ok_all = True
        sec_parts = []
        K_P_list = []
        for j in range(n):
            # Solve for basis of L_j whose j-th P-block is I_{kr}
            # Put j-th P-block columns first and run RREF
            basis_j = L_j[j]
            if len(basis_j) < k * r:
                norm_ok_all = False
                break
            aug = [proj_j_P(v, j) + v for v in basis_j]
            rk_diag, pivs, R = mod_rref(aug, p)
            if rk_diag < k * r or pivs[: k * r] != list(range(k * r)):
                norm_ok_all = False
                break
            sec_j = [R[t][k * r :] for t in range(k * r)]
            ker_j = [R[t][k * r :] for t in range(k * r, len(basis_j))]
            sec_parts.append(sec_j)
            K_P_list.append(ker_j)

        if norm_ok_all:
            for _trial in range(8):
                P_rows = []
                for j in range(n):
                    sec_j = sec_parts[j]
                    ker_j = K_P_list[j]
                    for t in range(k * r):
                        row = sec_j[t][:]
                        for kv in ker_j:
                            c = rng.randrange(0, p)
                            if c:
                                for idx in range(ambient):
                                    if kv[idx]:
                                        row[idx] = (row[idx] + c * kv[idx]) % p
                        P_rows.append(proj_P(row))
                rkP, _, _ = mod_rref(P_rows, p)
                if rkP == k_ambient:
                    pq_invertible_norm = True
                    break

    # Verify lattice closure of tight_sets (DM Theorem L1)
    tight_set_lookup = set(tight_sets)
    lattice_closed = True
    for m1 in tight_sets:
        for m2 in tight_sets:
            if (m1 | m2) not in tight_set_lookup or (m1 & m2) not in tight_set_lookup:
                lattice_closed = False

    # Compute J^*(i), J^<(i), [i], and exact per-root DM/ThmC bridge diagnostics
    full_mask = (1 << n) - 1
    root_info = {}
    for i in range(n):
        containing = [t for t in tight_sets if (t >> i) & 1]
        if not containing:
            root_info[i] = {"error": "V not in L_tight"}
            continue
        J_star = full_mask
        for t in containing:
            J_star &= t
        proper = [t for t in tight_sets if (t & J_star) == t and t != J_star]
        J_lt = 0
        for t in proper:
            J_lt |= t
        comp_mask = J_star ^ J_lt
        comp_list = [v for v in range(n) if (comp_mask >> v) & 1]
        J_star_list = [v for v in range(n) if (J_star >> v) & 1]
        J_lt_list = [v for v in range(n) if (J_lt >> v) & 1]

        # Check i in A(J^<(i)) i.e. exists j in J^<(i) with A[j][i] = 1
        i_in_AJlt = any(A_refl[j][i] for j in J_lt_list)

        # Check if K_i <= L_{J^<(i)}
        LJlt_vecs = [v for j in J_lt_list for v in L_j[j]]
        rk_Jlt = dim_LJ[J_lt]
        rk_Ki_plus_Jlt = len(mod_rowspace_basis(LJlt_vecs + K_i[i], ambient, p)) if (LJlt_vecs or K_i[i]) else 0
        Ki_in_LJlt = (rk_Ki_plus_Jlt == rk_Jlt)

        # Check pi_i(L_{J^<(i)} cap L_i) == 0
        # Equivalently when [i]={i}: Ki_in_LJlt! Let's also check directly via ALL subsets J not containing i!
        closing_Js = []
        for mask in range(1 << n):
            if (mask >> i) & 1:
                continue
            vecs_J = [v for j in range(n) if ((mask >> j) & 1) for v in L_j[j]]
            rk_comb = len(mod_rowspace_basis(vecs_J + K_i[i], ambient, p)) if (vecs_J or K_i[i]) else 0
            cnt_J = mask.bit_count()
            if rk_comb == k * r * cnt_J:
                closing_Js.append([j for j in range(n) if (mask >> j) & 1])

        dm_l2_fires = (len(comp_list) == 1 and not i_in_AJlt)
        bridge_match = (bool(closing_Js) == (len(comp_list) == 1 and Ki_in_LJlt))
        if closing_Js:
            min_closing = min(closing_Js, key=len)
            unique_min_is_Jlt = all(set(J_lt_list).issubset(set(cj)) for cj in closing_Js) and (J_lt_list in closing_Js)
        else:
            min_closing = None
            unique_min_is_Jlt = True

        root_info[i] = {
            "a_i": a_vec[i],
            "J_star": J_star_list,
            "J_lt": J_lt_list,
            "comp": comp_list,
            "is_singleton_DM": (len(comp_list) == 1),
            "i_in_A_Jlt": i_in_AJlt,
            "DM_L2_fires": dm_l2_fires,
            "Ki_in_LJlt": Ki_in_LJlt,
            "ThmC_closes": bool(closing_Js),
            "num_closing_Js": len(closing_Js),
            "min_closing_J": min_closing,
            "unique_min_is_Jlt": unique_min_is_Jlt,
            "bridge_match": bridge_match,
        }

    return {
        "n": n,
        "m": m,
        "r": r,
        "p": p,
        "ok_onto": ok_onto,
        "a_vec": a_vec,
        "dims_L_ok": (dims_L == expected_L),
        "dims_K_ok": (dims_K == expected_K),
        "has_rado_pq": has_rado_pq,
        "rado_violations": rado_violations,
        "pq_invertible_norm": pq_invertible_norm,
        "lattice_closed": lattice_closed,
        "tight_sets": [[j for j in range(n) if (t >> j) & 1] for t in tight_sets],
        "root_info": root_info,
    }


def analyze_7v_witness():
    print("=" * 78)
    print("PART 1: IMMEDIATE CHECK OF 7-VERTEX L3 > L1 WITNESS vs DM THEOREM L1/L2")
    print("=" * 78)
    with open("cloud_ch_closure/scripts/mission1_l234_witnesses.json") as f:
        w = json.load(f)[0]
    strict = w["strict"]
    A_r = make_reflexive(strict)
    B_r = w["B_r"]
    n = w["n"]
    root = w["root"]

    for r in [1, 2]:
        for p in PRIMES[: (2 if r == 1 else 1)]:
            rng = random.Random(20270200 + 10 * r + (p % 100))
            res = compute_dm_structure(A_r, B_r, 3, r, p, rng)
            print(f"\n  [7v Witness: r={r}, p={p}]")
            print(f"    ok_onto={res['ok_onto']}, a_vec={res['a_vec']}, dims_L_ok={res['dims_L_ok']}, dims_K_ok={res['dims_K_ok']}")
            print(f"    has_rado_pq={res['has_rado_pq']}, pq_invertible_norm={res['pq_invertible_norm']}, lattice_closed={res['lattice_closed']}")
            print(f"    |L_tight(G)| = {len(res['tight_sets'])}: {res['tight_sets']}")
            for i in range(n):
                ri = res["root_info"][i]
                flag = "  <=== ROOT 6!!" if i == root else ""
                print(
                    f"    v={i} (a={ri['a_i']}): J*={ri['J_star']}, J<={ri['J_lt']}, [v]={ri['comp']}, "
                    f"v in A(J<)={ri['i_in_A_Jlt']}, DM_L2={ri['DM_L2_fires']}, "
                    f"Ki<=LJ<={ri['Ki_in_LJlt']}, ThmC={ri['ThmC_closes']} "
                    f"(minJ={ri['min_closing_J']}, uniqMin=J<: {ri['unique_min_is_Jlt']}, bridge={ri['bridge_match']}){flag}"
                )

    # Also check exact L0/L0+/L1/L2/L3 classification of ALL 7 roots of the 7v witness!
    print("\n  Exact witness level of all 7 roots of the 7-vertex witness:")
    rng = random.Random(999)
    a_vec = w["a_vec"]
    for i in range(n):
        if a_vec[i] == 0:
            print(f"    root {i}: L0_TRIVIAL (a_i=0)")
            continue
        ht, tx = check_tight_rooted_set(A_r, B_r, 3, i)
        # Check L0+ (d_root = 0)
        cands = [j for j in range(n) if j != i and not A_r[j][i]]
        l0p_X = None
        for mask in range(1 << len(cands)):
            J = [cands[idx] for idx in range(len(cands)) if (mask >> idx) & 1]
            XI = {v for v in range(n) if (v != i and A_r[i][v]) or any(A_r[j][v] for j in J)}
            YI = {z for v in XI for z in range(n) if B_r[v][z]}
            if 3 * len(XI) - len(YI) - 2 * len(J) == 0:
                l0p_X = [i] + J
                break
        # Check L1 (full W)
        others = [j for j in range(n) if j != i]
        l1_J = None
        for mask in range(1, 1 << len(others)):
            J = [others[idx] for idx in range(len(others)) if (mask >> idx) & 1]
            target = a_vec[i] + sum(a_vec[j] for j in J)
            I_list, _, W_b = build_W_spaces(A_r, i, J)
            if eval_subspace_tuple(W_b, B_r, 3, len(I_list), PRIMES[0]) >= target:
                l1_J = J
                break
        print(f"    root {i} (a={a_vec[i]}): L0={ht} ({tx}), L0+={l0p_X is not None} ({l0p_X}), L1={l1_J is not None} ({l1_J})")


def sweep_venn_diagram():
    print("\n" + "=" * 78)
    print("PART 2: SWEEP OF GENERAL SC COMPATIBLE (A, B) — VENN DIAGRAM OF L0/L0+/L1/L3 vs DM-L2")
    print("=" * 78)
    rng = random.Random(20270202)
    p = PRIMES[0]
    counts = {}
    bridge_failures = 0
    uniq_min_failures = 0
    lattice_failures = 0
    total_roots = 0
    pq_graphs = 0
    non_pq_graphs = 0
    examples = {}

    for n, trials in [(5, 200), (6, 250), (7, 250)]:
        for _ in range(trials):
            strict = random_sc_qfree(n, 3, rng.uniform(0.35, 0.9), rng)
            if strict is None:
                continue
            A_r = make_reflexive(strict)
            A2_r = rel_mul(A_r, A_r)
            B_r = [row[:] for row in A_r]
            prob = rng.uniform(0.25, 0.85)
            for i in range(n):
                for j in range(n):
                    if A2_r[i][j] and not A_r[i][j] and rng.random() < prob:
                        B_r[i][j] = 1
            if not check_compatible(A_r, B_r):
                continue
            ok_onto, a_vec = check_local_onto(A_r, B_r, 3)
            if not ok_onto or max(a_vec) == 0:
                continue

            res = compute_dm_structure(A_r, B_r, 3, 1, p, rng)
            if not res["dims_L_ok"] or not res["dims_K_ok"]:
                continue
            if not res["has_rado_pq"]:
                non_pq_graphs += 1
                continue
            pq_graphs += 1
            if not res["lattice_closed"]:
                lattice_failures += 1

            for i in range(n):
                if a_vec[i] == 0:
                    continue
                total_roots += 1
                ri = res["root_info"][i]
                if not ri["bridge_match"]:
                    bridge_failures += 1
                if not ri["unique_min_is_Jlt"]:
                    uniq_min_failures += 1

                # Classify level among L0, L0+, L1, L3/ThmC, FAIL
                ht, _ = check_tight_rooted_set(A_r, B_r, 3, i)
                if ht:
                    lvl = "L0"
                else:
                    # Check L0+
                    cands = [j for j in range(n) if j != i and not A_r[j][i]]
                    has_l0p = False
                    for mask in range(1 << len(cands)):
                        J = [cands[idx] for idx in range(len(cands)) if (mask >> idx) & 1]
                        XI = {v for v in range(n) if (v != i and A_r[i][v]) or any(A_r[j][v] for j in J)}
                        YI = {z for v in XI for z in range(n) if B_r[v][z]}
                        if 3 * len(XI) - len(YI) - 2 * len(J) == 0:
                            has_l0p = True
                            break
                    if has_l0p:
                        lvl = "L0+"
                    else:
                        others = [j for j in range(n) if j != i]
                        has_l1 = False
                        for mask in range(1, 1 << len(others)):
                            J = [others[idx] for idx in range(len(others)) if (mask >> idx) & 1]
                            target = a_vec[i] + sum(a_vec[j] for j in J)
                            I_list, _, W_b = build_W_spaces(A_r, i, J)
                            if eval_subspace_tuple(W_b, B_r, 3, len(I_list), p) >= target:
                                has_l1 = True
                                break
                        if has_l1:
                            lvl = "L1"
                        elif ri["ThmC_closes"]:
                            lvl = "L3+"
                        else:
                            lvl = "FAIL"

                dm_cat = (
                    "DM_L2"
                    if ri["DM_L2_fires"]
                    else ("SING_IN_A" if ri["is_singleton_DM"] else f"NON_SING({len(ri['comp'])})")
                )
                key = (lvl, dm_cat)
                counts[key] = counts.get(key, 0) + 1

                # Record special separating examples!
                if lvl == "FAIL" and ri["is_singleton_DM"] and "SING_DM_FAIL_THMC" not in examples:
                    examples["SING_DM_FAIL_THMC"] = {
                        "n": n, "strict": strict, "B_r": B_r, "root": i, "a_vec": a_vec, "ri": ri,
                        "tight_sets": res["tight_sets"],
                    }
                if lvl == "L3+" and ri["DM_L2_fires"] and "DM_L2_REQUIRES_L3" not in examples:
                    examples["DM_L2_REQUIRES_L3"] = {
                        "n": n, "strict": strict, "B_r": B_r, "root": i, "a_vec": a_vec, "ri": ri,
                        "tight_sets": res["tight_sets"],
                    }
                if lvl == "L3+" and not ri["DM_L2_fires"] and "L3_BEATS_DM_L2" not in examples:
                    examples["L3_BEATS_DM_L2"] = {
                        "n": n, "strict": strict, "B_r": B_r, "root": i, "a_vec": a_vec, "ri": ri,
                        "tight_sets": res["tight_sets"],
                    }
                if lvl == "L1" and not ri["DM_L2_fires"] and "L1_BEATS_DM_L2" not in examples:
                    examples["L1_BEATS_DM_L2"] = {
                        "n": n, "strict": strict, "B_r": B_r, "root": i, "a_vec": a_vec, "ri": ri,
                        "tight_sets": res["tight_sets"],
                    }

    print(f"  PQ-admitting graphs={pq_graphs}, non-PQ graphs={non_pq_graphs}, total a_i>0 roots={total_roots}")
    print(f"  L1 lattice failures={lattice_failures}, Bridge theorem failures={bridge_failures}, uniq_min failures={uniq_min_failures}")
    print("\n  Cross-tabulation (Witness Level, DM Category) -> count:")
    for k, v in sorted(counts.items()):
        print(f"    {str(k):35s}: {v}")

    print("\n  Special Venn-diagram separating examples found:")
    for tag, ex in examples.items():
        print(f"    [{tag}] n={ex['n']}, root={ex['root']}, a={ex['a_vec']}, ri={ex['ri']}")

    with open("cloud_ch_closure/scripts/w2_b_dm_bridge_results.json", "w") as f:
        json.dump(
            {
                "pq_graphs": pq_graphs,
                "non_pq_graphs": non_pq_graphs,
                "total_roots": total_roots,
                "lattice_failures": lattice_failures,
                "bridge_failures": bridge_failures,
                "uniq_min_failures": uniq_min_failures,
                "counts": {f"{k[0]}|{k[1]}": v for k, v in sorted(counts.items())},
                "examples": examples,
            },
            f,
            indent=2,
        )


if __name__ == "__main__":
    t0 = time.time()
    analyze_7v_witness()
    sweep_venn_diagram()
    print(f"\nDone in {time.time() - t0:.1f}s")

#!/usr/bin/env python3
r"""Instant (<2s) 100% EXACT exhaustive verification of Theorem 4.1 for ALL strict
rank-5 cographic matroids (15 elements, rank 5 => 2vc loopless H_0 on v_0 in 4..8,
e_0 = v_0 + 4, with s = 15 - e_0 in 3..7 edges subdivided once = duplicated in M*(H_0)!).

Uses the 3-parallel-pair shortcut:
  If B is a basis of M*(H) disjoint from 3 disjoint parallel pairs P_1, P_2, P_3
  and R = E \ B splits into 2 bases, then R is AUTOMATICALLY GOOD by Rank-1 Gluing x 3
  (since the remaining rank-2 2-base matroid on 4 elements is always good)!
Pure stdlib, zero floats.
"""
from collections import Counter
from itertools import combinations


def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b


def is_good(n, bases):
    full = (1 << n) - 1
    both = sorted(b for b in bases if (full ^ b) in bases and (b & 1))
    if not both:
        return False
    split = {}
    for u in range(n):
        for v in range(u + 1, n):
            m = 0
            for idx, b in enumerate(both):
                if ((b >> u) ^ (b >> v)) & 1:
                    m |= 1 << idx
            split[(u, v)] = m
    all_ok = (1 << len(both)) - 1

    def dfs(rem, alive):
        if alive == 0:
            return False
        if rem == 0:
            return True
        u = (rem & -rem).bit_length() - 1
        rest = rem ^ (1 << u)
        for v in bits(rest):
            if not dfs(rest ^ (1 << v), alive & split[(u, v)]):
                return False
        return True

    return dfs(full, all_ok)


def cographic_bases_h0(nv, edges):
    """Exact cotrees of H_0 (size = e_0 - v_0 + 1 = 5!)."""
    m = len(edges)
    full = (1 << m) - 1
    res = []
    for t in combinations(range(m), nv - 1):
        ad = [0] * nv
        for i in t:
            u, v = edges[i]
            ad[u] |= 1 << v
            ad[v] |= 1 << u
        vis = front = 1
        while front:
            nxt = 0
            mm = front
            while mm:
                b = mm & -mm
                nxt |= ad[b.bit_length() - 1]
                mm ^= b
            front = nxt & ~vis
            vis |= front
        if vis == (1 << nv) - 1:
            res.append(full ^ sum(1 << i for i in t))
    return set(res)


def has_good_via_3_pairs(e0, bases0, s_mask):
    """Given bases of M*(H_0) (rank 5, e0 edges) and s_mask of s >= 3 duplicated edges:
    Check if there exists a subset P of 3 edges from s_mask and a basis B of M*(H_0)
    disjoint from P such that the complement E(H) minus B (with duplicates in s_mask)
    splits into 2 bases!
    Equivalently:
      - B is in bases0 and (B & p_mask) == 0.
      - Remaining (e0 - 5 + s) = 10 elems contain the 3 parallel pairs P (6 elems)
        and 4 other elems (from rest_mask = (full0 ^ B ^ p_mask) plus duplicates in s_mask minus p_mask).
      - Those 4 other elems split into 2 bases of M*(H) / P!
      - Equivalently, there exists Q1 (size 2) subset of those 4 elems such that
        there exist Q1_lift, Q2_lift in bases(M*(H)) partitioning rest!
        Even simpler: pick 1 copy from each of the 3 pairs in P to go to side 1, other copy to side 2!
        For the 4 remaining elems, we need a 2-subset A (from the remaining 4) such that
        (A u P) projected to H_0? Wait: a basis of M*(H) takes at most 1 copy of each duplicated edge!
        So pick B in bases0 with (B & p_mask) == 0, and check if (full0 ^ B ^ p_mask)
        plus duplicates (s_mask & ~p_mask) — call this 4-element multiset W — splits into
        two 2-sets A1, A2 such that for some choice of copies in bases0:
          (A1 | q1) in bases0 AND (A2 | q2) in bases0, where q1 u q2 = p_mask?
        No! In a parallel pair {e_i, e_i'}, replacing e_i by e_i' preserves being a basis!
        So A1 u {e_1, e_2, e_3} is a basis of M*(H) IFF (A1 | p_mask) is a basis of M*(H_0)!!
        AND A2 u {e_1', e_2', e_3'} is a basis of M*(H) IFF (A2 | p_mask) is a basis of M*(H_0)!!
        And since A1, A2 partition the 4-element multiset W, they only overlap on edges in (s_mask & ~p_mask) \\ B!
        Even simpler: represent each element of s_mask \\ p_mask as two elements in W.
    """
    full0 = (1 << e0) - 1
    s_list = list(bits(s_mask))
    for p_tuple in combinations(s_list, 3):
        pmask = (1 << p_tuple[0]) | (1 << p_tuple[1]) | (1 << p_tuple[2])
        # All 2-subsets A (as bitmask in full0) with (A & pmask) == 0 and (A | pmask) in bases0
        good_pairs = []
        for b in bases0:
            if (b & pmask) == pmask:
                good_pairs.append(b ^ pmask)
        if not good_pairs:
            continue
        good_set = set(good_pairs)
        # Now check any B in bases0 with (B & pmask) == 0:
        for B in bases0:
            if B & pmask:
                continue
            # What is the 4-element multiset W = (full0 ^ B ^ pmask) + duplicates from (s_mask & ~pmask)?
            # Note: any edge e in B that is in s_mask & ~pmask STILL has 1 remaining copy in W!
            # Any edge e NOT in B that is in s_mask & ~pmask has 2 remaining copies in W!
            # Any edge e NOT in B and NOT in s_mask has 1 remaining copy in W!
            once = (full0 ^ B ^ pmask) & ~s_mask
            twice = (s_mask & ~pmask) & ~B
            once_dup = (s_mask & ~pmask) & B
            # Represent W as a list of 4 edge indices in 0..e0-1:
            w = list(bits(once | once_dup)) + [x for x in bits(twice) for _ in range(2)]
            assert len(w) == 4
            # Check if W splits into two 2-sets in good_set (must have distinct elements inside each 2-set!)
            for c in ((0, 1), (0, 2), (0, 3)):
                i, j = c
                k, l = [t for t in range(4) if t != i and t != j]
                if w[i] == w[j] or w[k] == w[l]:
                    continue
                if ((1 << w[i]) | (1 << w[j])) in good_set and ((1 << w[k]) | (1 << w[l])) in good_set:
                    return True
    return False


def has_good_via_2_pairs(e0, bases0, s_mask):
    """Shortcut 2: keep 2 disjoint parallel pairs P1, P2 in R (leaving rank 3 on 6 elems!).
    By Rank-1 Gluing x 2 + Astra #117 §4.1, R is GOOD iff that 6-elem rank-3 matroid
    is 2-base-partitionable AND NOT isomorphic to K_4 (i.e., either has a parallel pair OR
    has a 4-point line OR is NOT 4-triangles, e.g. |bases_6| != 16 — actually K_4 has 16 bases
    out of 20 triples, so |bases_6| > 16 immediately implies NOT K_4!!)!
    """
    full0 = (1 << e0) - 1
    s_list = list(bits(s_mask))
    for p_tuple in combinations(s_list, 2):
        pmask = (1 << p_tuple[0]) | (1 << p_tuple[1])
        good_triples = {b ^ pmask for b in bases0 if (b & pmask) == pmask}
        if not good_triples:
            continue
        for B in bases0:
            if B & pmask:
                continue
            once = (full0 ^ B ^ pmask) & ~s_mask
            twice = (s_mask & ~pmask) & ~B
            once_dup = (s_mask & ~pmask) & B
            w = list(bits(once | once_dup)) + [x for x in bits(twice) for _ in range(2)]
            assert len(w) == 6
            # Check if 2-base partitionable AND not K_4 (i.e. contains a parallel pair OR >16 bases out of 20!)
            bases6 = set()
            for idxs in combinations(range(6), 3):
                a, b, c = w[idxs[0]], w[idxs[1]], w[idxs[2]]
                if a == b or b == c or a == c:
                    continue
                if ((1 << a) | (1 << b) | (1 << c)) in good_triples:
                    bases6.add(sum(1 << t for t in idxs))
            if not any((63 ^ q) in bases6 for q in bases6):
                continue
            if len(bases6) != 16 or twice:
                return True
            # Check directly if bases6 is NOT K_4 (just call is_good(6, bases6)!)
            if is_good(6, bases6):
                return True
    return False


def has_good_exact_general(e0, bases0, s_mask):
    """Exact full check using fast lift of bases0 (zero C(15,5) scan!)."""
    s_list = list(bits(s_mask))
    dup_of = {e: e0 + k for k, e in enumerate(s_list)}
    bases = set()
    for b0 in bases0:
        ov = [e for e in s_list if (b0 >> e) & 1]
        for m in range(1 << len(ov)):
            nb = b0
            for j, e in enumerate(ov):
                if (m >> j) & 1:
                    nb ^= (1 << e) ^ (1 << dup_of[e])
            bases.add(nb)
    full = (1 << 15) - 1
    # Check bases leaving most parallel pairs in complement FIRST!
    def sort_key(b):
        rem = full ^ b
        return -sum(1 for e in s_list if ((rem >> e) & 1) and ((rem >> dup_of[e]) & 1))
    # Deduplicate symmetric choices: only pick one canonical copy per pair in B!
    seen_b0 = set()
    for b in sorted(bases, key=sort_key):
        # Canonicalize b by collapsing dup_of[e] -> e
        b_key = b & ((1 << e0) - 1)
        for e in s_list:
            if (b >> dup_of[e]) & 1:
                b_key |= 1 << e
        if b_key in seen_b0:
            continue
        seen_b0.add(b_key)
        rem = full ^ b
        elems = list(bits(rem))
        pos = {e: i for i, e in enumerate(elems)}
        rb = {sum(1 << pos[e] for e in bits(q)) for q in bases if (q & rem) == q}
        if not any((1023 ^ q) in rb for q in rb):
            continue
        if is_good(10, rb):
            return True
    return False


def skeleton_ranks(e0, bases0):
    """Exact cographic rank r(mask) = max_{b in bases0} popcount(b & mask) for all proper nonempty skeleton supports."""
    ranks = [0] * (1 << e0)
    b_list = list(bases0)
    for mask in range(1, (1 << e0) - 1):
        best = 0
        for b in b_list:
            c = (b & mask).bit_count()
            if c > best:
                best = c
                if best == 5:
                    break
        ranks[mask] = best
    return ranks


def min_proper_slack(e0, ranks0, s_mask):
    """Exact min_{empty != X subsetneq E} (3 * r_{M*(H)}(X) - |X|).
    Parallel duplication leaves cographic rank invariant, so the worst subset X on each
    proper nonempty skeleton support takes all copies of every selected skeleton edge.
    A proper subset supported on all e0 skeleton edges has rank 5 and |X| <= 14 (slack >= 1).
    """
    best = 1
    for mask in range(1, (1 << e0) - 1):
        sz = mask.bit_count() + (mask & s_mask).bit_count()
        sl = 3 * ranks0[mask] - sz
        if sl < best:
            best = sl
    return best


def main():
    from check_rank5_cographic_clean import gen_cubic_2ec, gen_all_h0
    print("=== INSTANT EXHAUSTIVE RANK-5 COGRAPHIC CHECK (Theorem 4.1) ===")
    by_v = gen_cubic_2ec()
    levels = gen_all_h0(by_v[8])
    expected_rows = {
        8: (1394, 613, 512, 269, 1010, 80, 35),
        7: (2827, 652, 1326, 849, 1686, 292, 0),
        6: (3827, 760, 1818, 1249, 2483, 95, 0),
        5: (867, 126, 502, 239, 600, 28, 0),
        4: (55, 8, 42, 5, 50, 0, 0),
    }
    tot_sub = tot_strict = tot_tight = tot_inelig = 0
    tot_s3 = tot_s2 = tot_gen_pass = tot_bad = 0
    for v0 in (8, 7, 6, 5, 4):
        e0 = v0 + 4
        s = 15 - e0
        vs = v_strict = v_tight = v_inelig = 0
        vs3 = vs2 = vg_pass = vb = 0
        for h0 in sorted(levels[v0]):
            bases0 = cographic_bases_h0(v0, h0)
            par = list(range(e0))
            def find(x):
                while par[x] != x: x = par[x]
                return x
            for i, j in combinations(range(e0), 2):
                mij = (1 << i) | (1 << j)
                if not any((b & mij) == mij for b in bases0):
                    ri, rj = find(i), find(j)
                    if ri != rj:
                        par[ri] = rj
            cls_sz = Counter(find(i) for i in range(e0))
            if max(cls_sz.values()) >= 3:
                continue
            forbidden = {i for i in range(e0) if cls_sz[find(i)] == 2}
            allowed = [i for i in range(e0) if i not in forbidden]
            if len(allowed) < s:
                continue
            ranks0 = skeleton_ranks(e0, bases0)
            sub_seen = set()
            for pick in combinations(allowed, s):
                sset = set(pick)
                key = tuple(sorted((h0[i], i in sset) for i in range(e0)))
                if key in sub_seen:
                    continue
                sub_seen.add(key)
                s_mask = sum(1 << i for i in pick)
                vs += 1; tot_sub += 1
                sl = min_proper_slack(e0, ranks0, s_mask)
                if sl < 0:
                    v_inelig += 1; tot_inelig += 1
                    continue
                if sl > 0:
                    v_strict += 1; tot_strict += 1
                else:
                    v_tight += 1; tot_tight += 1
                if has_good_via_3_pairs(e0, bases0, s_mask):
                    vs3 += 1; tot_s3 += 1
                    continue
                if has_good_via_2_pairs(e0, bases0, s_mask):
                    vs2 += 1; tot_s2 += 1
                    continue
                if has_good_exact_general(e0, bases0, s_mask):
                    vg_pass += 1; tot_gen_pass += 1
                    continue
                vb += 1; tot_bad += 1
                print(f"  !!! ELIGIBLE ALL-BAD COGRAPHIC v0={v0} slack={sl} h0={h0} pick={pick} !!!")
        assert (vs, v_strict, v_tight, v_inelig, vs3, vs2, vg_pass) == expected_rows[v0], (
            f"Row mismatch at v0={v0}: got {(vs, v_strict, v_tight, v_inelig, vs3, vs2, vg_pass)}"
        )
        assert vb == 0, f"Found {vb} eligible counterexamples at v0={v0}!"
        print(
            f"  v0={v0} e0={e0} s={s}: cands={vs} (strict={v_strict}, tight={v_tight}, inelig={v_inelig}) "
            f"| good={vs3+vs2+vg_pass} (3pair={vs3}, 2pair={vs2}, 945pair={vg_pass}), ELIG_BAD={vb}",
            flush=True,
        )
    assert tot_sub == 8970 and tot_strict == 2159 and tot_tight == 4200 and tot_inelig == 2611
    assert tot_strict + tot_tight + tot_inelig == tot_sub
    assert tot_s3 == 5829 and tot_s2 == 495 and tot_gen_pass == 35
    assert tot_s3 + tot_s2 + tot_gen_pass == tot_strict + tot_tight == 6359
    assert tot_bad == 0
    print(
        f"TOTAL RANK-5 COGRAPHIC: cands={tot_sub} = {tot_strict} strict + {tot_tight} tight + {tot_inelig} inelig "
        f"| ALL {tot_s3+tot_s2+tot_gen_pass}/6359 ELIGIBLE PASS (3pair={tot_s3}, 2pair={tot_s2}, 945pair={tot_gen_pass}), ELIG_BAD={tot_bad}"
    )


if __name__ == "__main__":
    main()

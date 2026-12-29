# Standalone Papers (`papers/`)

Six self-contained `amsart` manuscripts extracted from the DATG library. Every `.tex` source compiles cleanly with zero LaTeX errors, zero overfull boxes, and zero undefined references.

| # | Paper | PDF | Pages | Summary |
| :-: | :--- | :--- | ---: | :--- |
| 1 | **Planar Oriented $\vec C_3$-TU, Zero-4CT Weighted Planar Tuza, and Partial-4-Tree Neumann–Lara Bounds** | [`planar_c3_tu_tuza_and_neumann_lara.pdf`](tuza/planar_c3_tu_tuza_and_neumann_lara.pdf) | 22 | Proves unconditional total unimodularity of directed triangles in planar orientations and weighted undirected planar Tuza ($\tau \le 2\nu$) without the Four-Color Theorem; establishes $5\tau \le 7\nu$ for exact-2-regular triangle families, $\vec\chi_f \le 7/3$ on oriented partial $4$-trees, and sharp small-order fractional dichromatic bounds. |
| 2 | **Strong-Prime Renormalization, Low-Indegree Half-Bounds, and Total-Bipartite Slot-Burning for Erdős–Székely** | [`strong_prime_renormalization_erdos_szekely.pdf`](erdos_szekely/strong_prime_renormalization_erdos_szekely.pdf) | 20 | Develops coupled-polytope substitution and strong-prime renormalization for small $2$-quasi-kernels; certifies half-bounds ($2q_2 \le \lvert V \rvert$) for low in-degree classes, prime-power Singer and Kautz families, equivariant minimax bounds, Lovász Local Lemma bounds, and spectral bounds. |
| 3 | **All-$q$ Left-Galois Residuals, Weighted Submodular-Hall Saturation, and a Zero-Blowup Formal Proof of Real-Weighted SNC** | [`galois_residuals_and_weighted_snc.pdf`](snc/galois_residuals_and_weighted_snc.pdf) | 19 | Introduces left-Galois residual operators on $q$-cycle-free digraphs, derives an explicit closed-form Lovász extension for $k$-step neighborhood boundaries, and gives a direct real-weighted proof of Seymour's Second Neighborhood Theorem without vertex blowups. |
| 4 | **All-$q$ Caccetta–Häggkvist Bounds via Exact-Rational Flag-SOS, Non-Normal Singular Values, Signed-Inverse Minimax, and Two-Weight Interval Stability** | [`allq_caccetta_haggkvist_flag_svd_signed_inverse.pdf`](allq_ch/allq_caccetta_haggkvist_flag_svd_signed_inverse.pdf) | 25 | Proves certified flag-algebra bounds ($200r \le 69\lvert V \rvert$ at $q = 3$, universal $3qr \le 4\lvert V \rvert$, and $25qr \le 32\lvert V \rvert$ for large $q$), non-normal singular-value bounds via complex Schur triangularization, signed-inverse equivalence for weighted CH, and two-weight cyclic-interval stability. |
| 5 | **Exact Woodall $k = 3$ via Planar Duality, Bridge-Component Peeling, and Rank-$5$ Matroid Packing** | [`exact_woodall_k3_matroids_and_planar_duality.pdf`](woodall/exact_woodall_k3_matroids_and_planar_duality.pdf) | 20 | Combines weighted polymatroid intersection, planar $90^\circ$-CW dual dijoin packing, and bridge-component peeling to prove Woodall's conjecture at $k = 3$ for rank-$\le 4$ dicut systems (globally and per $2$-connected block), triangle-free planar digraphs, and partial $3$-trees, alongside rank-$5$ structural reductions and obstructions. |
| 6 | **A Short Proof of the Caccetta–Häggkvist Conjecture Through the First Subdiagonal via Backward Separators and Continuous Weight Transfer** | [`ch_upper_half_plane_datg.pdf`](upper_half_plane/ch_upper_half_plane_datg.pdf) | 19 | Gives a short, table-free proof of Caccetta–Häggkvist across the entire upper half-plane and first subdiagonal ($1 \le d \le q + 1$, all $q \ge 1$) together with continuous real-weighted generalizations ($w_v \ge 1$, unbounded $w_{\max}$), sharp layered-power pullbacks, and a full Lean 4.35 verification ledger in the appendices. |

All principal theorems in these six papers are formally verified in Lean 4.35 under [`DATG/`](../DATG/CATALOG.md).

---

## Building the PDFs Locally

Compile any manuscript with `tectonic` (recommended) or `pdflatex` (running twice so cross-references settle):

```bash
# Single paper with tectonic
(cd papers/upper_half_plane && tectonic --print ch_upper_half_plane_datg.tex)

# All six papers with pdflatex (matches CI)
for tex in papers/*/*.tex; do
  dir="$(dirname "$tex")"
  base="$(basename "$tex")"
  (cd "$dir" && pdflatex -interaction=nonstopmode -halt-on-error "$base" && pdflatex -interaction=nonstopmode -halt-on-error "$base")
done
```

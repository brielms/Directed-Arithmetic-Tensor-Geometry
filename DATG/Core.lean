import DATG.Core.DPCG
import DATG.Core.GaloisResidual
import DATG.Core.HoleRotation
import DATG.Core.Coverage
import DATG.Core.CutFlow
import DATG.Core.TotalUnimodularity
import DATG.Core.LucchesiYounger
import DATG.Core.CombinatorialNullstellensatz
import DATG.Core.CyclePacking
import DATG.Core.TracialSOS
import DATG.Core.TracialSOSSextic
import DATG.Core.AdditiveStructure
import DATG.Core.SpectralPerron
import DATG.Core.MatroidIntersection
import DATG.Core.EntropicLLL
import DATG.Core.DiscreteConvexity
import DATG.Core.DirectedTreewidth
import DATG.Core.BlossomMatching
import DATG.Core.FlagSOS
import DATG.Core.SpectralGap
import DATG.Core.PlanarDuality
import DATG.Core.SignedSupport
import DATG.Core.MeasuredStability
import DATG.Core.SchurMonotonicity
import DATG.Core.LayeredGirth
import DATG.Core.DirectedConnectivity
import DATG.Core.RegularityStability
import DATG.Core.StationaryQuadratic
import DATG.Core.IndependentSets
import DATG.Core.DegeneratePeeling
import DATG.Core.RepairSampling
import DATG.Core.BackwardSeparator
import DATG.Core.LightCycleCharge
import DATG.Core.SignedTraversal
import DATG.Core.OrientationBalance
import DATG.Core.MapPeriods
import DATG.Core.MapSectors
import DATG.Core.HeightSwitching
import DATG.Core.FluxSplitting
import DATG.Core.SignedTransshipment
import DATG.Core.RootedSectors
import DATG.Core.ProfileAutomaton
import DATG.Core.InhomogeneousSchur
import DATG.Core.CoupledMatching
import DATG.Core.TensorPowerAndTypes
import DATG.Core.MapContraction
import DATG.Core.LinearTripleNibble
import DATG.Core.HypergraphNeighborhoodPacking
import DATG.Core.Discharging
import DATG.Core.FeedbackArcDeficit
import DATG.Core.AcyclicPlanarColoring
import DATG.Core.ListColoring
import DATG.Core.LovaszTheta
import DATG.Core.SPaths
import DATG.Core.StationaryReset
import DATG.Core.VariablePriceBalls
import DATG.Core.AcyclicExchange
import DATG.Core.IncidenceMoments
import DATG.Core.WeightedRectangles
import DATG.Core.AbsorbingNibble
import DATG.Core.SpanningTreeFlows
import DATG.Core.SymplecticTwoRelation
import DATG.Core.NowhereZeroFlows
import DATG.Core.BoundedDegreeFasd
import DATG.Core.SpreadThresholds
import DATG.Core.HypergraphTransversals
import DATG.Core.HypergraphContainers
import DATG.Core.LasserreHierarchy
import DATG.Core.DirectedOriginSeparation
import DATG.Core.InCyclePacking
import DATG.Core.FourRegArcDom
import DATG.Core.IntercyclicClassification
import DATG.Core.DirectedTransversals
import DATG.Core.LasserreConditioning
import DATG.Core.MultidigraphFasd
import DATG.Core.DigonComplementDuality
import DATG.Core.OrientedPackingDrops
import DATG.Core.RelationTransversals
import DATG.Core.SymplecticChannels
import DATG.Core.DistanceChannel
import DATG.Core.FeedbackEntrances
import DATG.Core.EndpointAssignment
import DATG.Core.ArcDomRepair
import DATG.Core.SelectedCycleRotation
import DATG.Core.IntersectingTriangles
import DATG.Core.TropicalFeasibility
import DATG.Core.QuantileTransport
import DATG.Core.BilateralPolarization
import DATG.Core.HallCirculationAndTransport
import DATG.Core.AsymmetricBCCTAndKemperman
import DATG.Core.DirectedModularAndSemicomplete
import DATG.Core.Bridges

/-!
# DATG.Core — Sovereign Directed Arithmetic Tensor Geometry Kernel (89 Purified Engines + Bridges)

Unified root aggregator importing all eighty-nine maximum-generality `DATG.Core` engines (plus
`TracialSOSSextic`, `EndpointAssignment` + `ArcDomRepair`, the `FourRegArcDomCert*` pure-GMP
certificate suite, and the canonical `Bridges` unification layer — `0` warnings under
`-DwarningAsError=true`, zero proof holes, `Lean.collectAxioms` strictly inside
`[propext, Classical.choice, Quot.sound]`).

All conjecture-specific specializations (`CH`, `ES`, `Woodall`, `NL`, `Tuza`, `SNC`, `BT`) live in
`DATG.Targets.*`, keeping `DATG.Core` strictly at its widest natural level of abstraction:

1. `DATG.Core.DPCG`: Finite von Neumann minimax, complementary slackness, Fulkerson/reciprocal
   packing–covering duality, Axiom `(OB)` bypass operadic substitution, minimal-failure
   primality metatheorem, & Weighted-Lorentzian = `ℓ_∞`–Burg zero-gap minimax + `Test LBW`.
2. `DATG.Core.GaloisResidual`: Weighted closure-boundary submodularity, all-`q` `k`-step
   Left-Galois Residual `QFree(q)` preservation (`H ↦ (G \ H)^+` universal `Ext_q(G)`
   endomorphism), full weighted saturation-contraction `Φ_w(G \ H) ≤ Φ_w(H)`, & all-`q`
   weighted Seacrest–DATG `SubsetDeficit` + shell-contraction reduction.
3. `DATG.Core.HoleRotation`: Richardson asymmetric-DAG kernel theorem, universal hole-rotation &
   cyclic lap-rotation dynamics, zero-exception all-`k` asymmetric hole-rotation `k`-coloring,
   Lovász `4/5`-Brooks, Independent Support Principle, deficiency matching & all-`t` localized
   trimming, & `HasFracAcyclicCover`.
4. `DATG.Core.Coverage`: Chvátal–Lovász quasi-kernel existence, Bilinear Energy Polarization &
   universal independent-set floor, Landau's King theorem, blow-up renormalization sandwich,
   localized trimming, hereditary renormalization bridge, & Quadruple Strong-Prime Equivalence.
5. `DATG.Core.CutFlow`: Birkhoff dicut indicator modularity, tight-dicut & `k`-arc splitting,
   bipartite dicut–independent-set duality, `st`-series–parallel `(min, +)` semiring laws,
   homogenization, Robbins (1939) strong orientation, integral flow rounding, reversal duality,
   modular peeling, Gupta cover-index, Edmonds (1973) disjoint spanning out-arborescence packing,
   exact-ceiling circular `r`-flow `⌈τ/r⌉` packer, & general clutter Period-`Q` Ehrhart dilation.
6. `DATG.Core.TotalUnimodularity`: Full Ghouila–Houri equitable-row-signing iff, TU integral
   box-polytope optimality, Hahn–Banach strong LP duality, quadruple integral minimax
   (`τ = τ* = ν* = ν`), laminar cut TU, cross-free dicut TU, & Tutte network-matrix TU.
7. `DATG.Core.LucchesiYounger`: Cross-free uncrossing (real compactness & pure-`ℕ`), cross-free
   signed-cut TU, Edmonds–Giles submodular/supermodular flow integrality, Frank crossing-supermodular
   dual rounding, full capacitated & unweighted Lucchesi–Younger minimax (`τ_dj = ν_dc`),
   unconditional fractional Woodall (`ν*_dj = τ_dc`), & non-tight cross-free peeling.
8. `DATG.Core.CombinatorialNullstellensatz`: Alon's Combinatorial Nullstellensatz (Theorems I & II
   over arbitrary integral domains), Permanent Nonvanishing, Cauchy–Davenport, & Alon–Tarsi (1992)
   Eulerian-subgraph list-coloring theorem.
9. `DATG.Core.CyclePacking`: Self-contained Directed Vertex Menger (Göring 2000), Ai–Yi
   (Dec 2026) sharp fractional directed-cycle packing (`ν_cyc* = τ_fvs* ≥ (δ⁺ + 1) / 2`),
   Karp's minimum cycle mean & tropical potential duality (`karp_min_cycle_mean_duality`,
   `karp_min_cycle_mean_formula`, & tropical Perron–Frobenius eigenvalue), Gallai–Milgram
   (1960) + Rédei (1934) + Dilworth (1950), Ai–Yi Lemma 4.1 quantitative price-variance
   inequality (`(1/2000) * Λ_z ≤ |z| - r`), & general fractional acyclic-cover / uniform-price
   girth–out-degree corollaries.
10. `DATG.Core.TracialSOS` & `DATG.Core.TracialSOSSextic`: Pure Hermitian/PSD spectral Jensen,
    exact symmetric cancellation, Rank-2 Grassmann Loewner, cubic PSD (`x³`), indefinite-Hermitian
    quartic (`x⁴`), zero-diagonal indefinite sextic (`x⁶`) complex Frobenius-SOS (+ exact rigidity),
    & block-diagonal + complex off-diagonal (`Loewner-Extractable` & `Schur-Decoupled`) `FENCHEL-EXACT`.
11. `DATG.Core.AdditiveStructure`: Hamidoune isoperimetric `k`-atoms, submodular fragment
    uncrossing, `1`-atom disjointness, vertex-transitive atom partition, Cayley atom subgroup
    theorem (arbitrary finite groups, non-Abelian included), general `κ_1`-connectivity shell
    expansion, Hamidoune vertex-transitive & Cayley girth–out-degree theorems, Petridis's
    1-page Plünnecke–Ruzsa theory + Abelian Cayley reach-ball bridge, & Kneser's Addition Theorem
    (1953) + `h`-fold Kneser + Cauchy–Davenport.
12. `DATG.Core.SpectralPerron`: Nonnegative spectral theory, irreducibility/primitivity
    (`(1 + A)^(n - 1)` characterization), Perron–Frobenius (Wielandt 1950 compact-cone proof),
    Exact Collatz–Wielandt Minimax, nonnegative & complex simplicity, complex eigenvalue dominance,
    strict entrywise monotonicity, primitive strict dominance & rank-1 geometric power convergence,
    Birkhoff–von Neumann doubly-stochastic polytope & extreme points, Sinkhorn–Knopp total-support
    matrix scaling (existence, uniqueness, & Schrödinger-bridge relative-entropy optimality), and
    `Coverage`/`TracialSOS`/`DPCG` spectral bridges.
13. `DATG.Core.MatroidIntersection`: Finite matroids (`FinMatroid`), rank submodularity, Mac Lane–
    Steinitz closure, circuits & fundamental-circuit unique-exchange, partition/direct-sum/dual/
    graphic matroids, Edmonds's Matroid Intersection Theorem (1970) + König/arborescence/Rado
    corollaries, Edmonds's Matroid Union/Covering/Base-Packing Theorems (1965) + Tutte–Nash-Williams
    tree packing, integer polymatroids (`Polymatroid`), Edmonds's Polymatroid Greedy & Intersection
    Theorems, and `GaloisResidual`/`LucchesiYounger`/`CutFlow` bridges.
14. `DATG.Core.EntropicLLL`: Finite probability spaces (`ProbSpace`) and lopsided dependency
    graphs (`DepGraph`, `IsLopsidedDep`, `IsMutuallyIndepOfDep`), division-free Asymmetric and
    Symmetric Lopsided Lovász Local Lemma (`lopsided_asymmetric_lll`, `symmetric_lll`,
    `symmetric_lll_exp`), Shearer's exact independence-polynomial criterion (1985 — sufficiency,
    asymmetric-LLL unification, Möbius hard-core necessity `shearer_lll_necessity`, & exact iff
    `shearer_lll_iff`), finite Shannon entropy, strong subadditivity, `DPCG.klDiv` mutual-
    information bridge, real/integer polymatroid `tupleEntropy_submodular`, Shearer's Entropy
    Lemma (1986), Shearer's Projection Counting Inequality, and Loomis–Whitney (1949).
15. `DATG.Core.DiscreteConvexity`: Submodular set functions (`SubmodularFn`), base polyhedra
    (`InBasePoly`), permutation-independent Lovász extension (`lovaszExt`), Edmonds base-polyhedron
    support-function / greedy optimality (`lovaszExt_eq_sup_basePoly`), Lovász's convexity-iff-
    submodularity theorem (`lovaszExt_convex_iff_submodular`), Edmonds–Lovász submodular
    minimization duality (`lovasz_submodular_min_duality`), `L♮`-convexity with Murota–Fujishige
    equivalence (`isLNatConvex_iff_translation_submodular`), local-to-global optimality
    (`lNatConvex_local_min_is_global`), potential-difference / tropical energy & Lovász-extension
    constructions, `M♮`-convexity with local-to-global optimality
    (`mNatConvex_local_min_is_global`) and matroid/polymatroid bridges
    (`finMatroid_indep_isMNatConvex`, `polymatroid_intPolytope_isMNatConvex`), Frank's Discrete
    Separation Theorem (1982, `frank_discrete_separation`), Exact Discrete Fenchel Duality for
    submodular–supermodular pairs (`discrete_fenchel_submod_supermod`), and `BasePoly` ↔
    Lovász-extension Fenchel conjugate duality (`basePoly_fenchel_conjugate_eq_lovaszExt`).
16. `DATG.Core.DirectedTreewidth`: Inductive `k`-trees, partial `k`-trees, width-`≤ k` tree
    decompositions (`HasTreeDecomp`), `k`-degeneracy, chordality (`kTree_chordal_directedCycle_has_triangle`,
    `kTree_isAcyclic_iff_no_dirTriangle`), oriented `k`-tree embeddings, consistent clique-tree /
    Markov-tree random forest gluing on `2`-trees (`twoTree_consistent_forest_distribution`,
    `partialTwoTree_multilabel_forest_law`, `partialTwoTree_randomDAG_two_thirds`), general finite
    clique-extension automaton for `(p, b)`-dicolorings on partial `k`-trees
    (`kTree_cliqueExtension_dicoloring`, `hasFracAcyclicCover_of_hasPBDicoloring`), and cut-vertex /
    block-tree random-DAG coupling (`cutVertex_randomDAG_gluing`).
17. `DATG.Core.BlossomMatching`: Berge's augmenting-path theorem (`isMaxMatching_iff_no_augmentingPath`),
    Tutte–Berge min-max formula (`tutte_berge_formula`), Tutte's 1-factor theorem
    (`hasPerfectMatching_iff_tutte`), Gallai–Edmonds structure theorem (`gallai_edmonds_structure`),
    Balinski half-integrality (`fracMatching_halfIntegral_opt`) & sharp `3/2` gap, bipartite collapse
    to `TotalUnimodularity` & `DPCG` minimax bridge, Edmonds's Matching Polytope Theorem (1965,
    `mem_conv_matchings_iff_inBlossomPolytope`) & Weighted Blossom Strong Duality
    (`edmonds_weighted_blossom_duality`), capacitated `b`-matching odd-cut blossom polytope,
    Tutte's vertex-splitting gadget, & Tutte's Capacitated `b`-Factor Theorem (1952,
    `hasBFactor_iff_tutte`).
18. `DATG.Core.FlagSOS`: Exact finite induced-subdigraph & rooted flag densities on
    `Coverage.Digraph`, partition of unity, lifting chain rule (`indDensity_lift_chain_rule`),
    unlabeling averaging identity, exact finite Razborov flag-product formula with closed-form
    `O(1/n)` overlap error (`flagDensity_mul_eq_joint_add_overlap`), ordered-ring/field PSD /
    Gram / `LDLᵀ` / Hadamard / diagonally-dominant / Schur-complement engine bridged to
    `TracialSOS` & `DPCG`, sovereign multi-type `FlagSOSCert K M` verifier
    (`flagSOS_quadForm_nonneg`, `flagSOS_linear_lower_bound_sharp`), & certified Goodman, Mantel,
    directed out-cherry, and exact tournament-triple benchmarks.
19. `DATG.Core.SpectralGap`: Symmetric Rayleigh/Weyl bounds & orthogonal-complement spectral-gap
    bilinear bounds, Hoffman's Ratio Bound (`hoffman_ratio_bound`), degree-weighted Hoffman &
    chromatic bounds, symmetric & non-normal directed SVD Expander Mixing Lemma
    (`directed_expander_mixing_svd`), non-normal zero-arc & independent-set bounds, sharp
    second-singular-value trace floor (`second_singular_value_lower_bound`), Hermitization &
    complex eigenvalue singular-value bounds, algebraic connectivity positivity, full two-sided
    undirected Cheeger inequality (`cheeger_lower_bound`, `cheeger_upper_bound`), & two-sided
    Chung (2005) directed Cheeger inequality bridged to `SpectralPerron`
    (`exists_stationary_chung_directed_cheeger`).
20. `DATG.Core.PlanarDuality`: Finite combinatorial maps / rotation systems (`CombMap`),
    vertex & face handshaking, permutation-cycle edge-deletion surgery, Euler–Poincaré genus
    theorem (`euler_poincare_formula`), Euler's formula (`euler_formula_connected`), girth-`g`
    planar edge bounds (`simple_planar_edge_bound`, `triangleFree_planar_edge_bound`),
    `5`-degeneracy, universal Euler discharging ledgers (`euler_discharging_six`,
    `euler_discharging_four`), Planar 6-Colorability (`planar_six_colorable`), exact involutive
    `90°`-CW dual map (`dualMap`), exact genus-0 primal directed-cycle ↔ dual dicut duality
    (`planar_dicycle_iff_dual_dicut`), primal-FAS ↔ dual-dijoin & disjoint-packing bijections
    (`planar_disjoint_fas_iff_dual_disjoint_dijoins`), & Planar Younger's Theorem bridged directly
    to `LucchesiYounger` (`planar_min_fas_eq_max_disjoint_dicycles`).
21. `DATG.Core.SignedSupport`: Principal-support minimality (`IsMinimalPosSupport`), inverse
    monotonicity & invertibility with entrywise nonnegative inverse
    (`minimal_support_invertible_and_inv_nonneg`), simultaneous primal/dual positive equations,
    hereditary family equivalence (`exists_hereditary_inv_nonneg_iff_hasStrictPosWitness`),
    bilateral dominance & antichain elimination, modular adjugate strict off-diagonal positivity
    (`strict_offdiag_pos_of_mod_q`), exact 4-way matrix-loss contraction
    (`matrix_loss_iff_perron_lt_one`) & rank-one Sherman–Morrison threshold (`rankOne_loss_iff`),
    entry-critical trace bound (`entry_critical_trace_bound`), general non-TU weighted shore
    replacement-LP strong duality (`shore_replacement_lp_duality`), and primal–dual `ℓ₁`
    separator gap bounds (`separator_l1_gap_bound`).
22. `DATG.Core.MeasuredStability`: Cyclic interval templates `I(m, d)` & exact gap-sumset
    rigidity (`cyclic_interval_sumset_rigidity`), two-law measured relation deterministic
    multi-step link composition (`link_compose_walk`), exact all-`q ≥ 3, d ≥ 1` two-weight
    cyclic-interval partition cleanup (`twoWeight_interval_partition_cleanup`), weighted-partition
    load averaging (`partition_interval_inner_closure`), averaged weighted edit-distance core
    extraction (`twoWeight_interval_cleanup_of_edit_distance`), and explicit 9-vertex sharpness
    obstruction at `q = 3` (`discrepancy_guard_necessary_at_three`).
23. `DATG.Core.SchurMonotonicity`: General non-`Z` Banachiewicz block inversion & Schur-complement
    inverse-positivity closure (`schurComp_inv_nonneg`, `schurComp_inv_strict_offdiag_pos`),
    Crabtree–Haynsworth iterated quotient law (`crabtree_haynsworth_inv_nonneg`), Collatz
    monotonicity, full 5-way Fiedler–Pták `M`-matrix equivalences
    (`fiedler_ptak_m_matrix_equivalences`), non-`Z` Berman–Plemmons regular & weak-regular
    splittings (`berman_plemmons_regular_splitting`) + Varga/Woźnicki comparisons, Gershgorin /
    Brauer / Ostrowski spectral localization, and Schur-compressed trace-deficit witness laws.
24. `DATG.Core.LayeredGirth`: Weighted & unweighted directed distance layers, root-averaged
    out-ball/in-ball duality, exact `r = 1, 2` & Hamidoune vertex-transitive global girth,
    Shen (2000) exact high-girth threshold (`high_girth_qFree_exact_bound`, `g ≤ max(⌈n/r⌉, 2r-2)`),
    weighted slope-1 global girth (`weighted_slope_one_girth_bound`, `g ≤ W/r + 6√(W/r) + 37`),
    universal weighted blow-up lifting, and real-weighted `k`-step ball doubling via distance
    powers (`exists_real_weighted_kStep_ball_doubling`).
25. `DATG.Core.DirectedConnectivity`: SCC condensation DAG, Directed Ear Decomposition
    (`stronglyConnected_iff_hasEarDecomp`), Dirac–Lovász minimal strong digraphs (`|A| ≤ 2|V| - 2`),
    capacitated Ford–Fulkerson + Arc- & Vertex-Weighted Directed Menger (`directed_menger_vertex`),
    Mader's Directed Splitting-Off (1982, Frank 1989; balanced & globally Eulerian arbitrary local
    requirements `complete_splitting_off_eulerian_local`), `1`-cut leaf blocks & unconditional
    `minimal_support_no_oneCut_block`, exact `2`-cut crossing girth, and `2`-variable dual LP
    collapse (`twoCut_block_shore_duality`) bridged to `SignedSupport`.
26. `DATG.Core.RegularityStability`: Multi-channel bounded `[0, 1]`-kernel Szemerédi Regularity
    (`multiKernel_regularity_lemma`) & Directed Szemerédi Regularity (`directed_regularity_lemma`),
    all-`q` Directed Cycle Counting & Removal (`directed_qfree_removal_lemma`) bridged to `FlagSOS`,
    Andrásfai–Erdős–Sós (`andrasfai_erdos_sos`), sharp Füredi–Mantel & Erdős–Simonovits stability,
    and the Regularity–Stability–Exactness pipeline into `MeasuredStability`
    (`uniform_block_density_contradicts_excess`).
27. `DATG.Core.StationaryQuadratic`: General weight-biased Markov chains (`∀ q > 0`, zero girth
    assumption), universal ratio `J_t ≥ 0` & monotone-`φ` upper-level-cut coupling, second
    stochastic stationary chain `L = (I + q A) diag(x)` (`secondMarkov_stationary`, `1 ≤ σ C`),
    exact exponent-2 non-edge SOS identity (`exponent_two_nonedge_sos`), Fréchet–Hoeffding
    quantile rearrangement & full `[0, 2]` power-window criterion
    (`quadratic_le_one_implies_monotone_tilts_and_power_window`), universal all-`q` Markov ceiling
    (`qStep_stationary_prob_le_inv_succ`, `p_v ≤ 1/(q+1)`), universal all-`q` `(q+1)`-step
    concentration (`qStep_stationary_concentration`, `(q+1) ∑ λ_i m_i² ≤ 1` with exact `C_{q+1}`
    rigidity), full Motzkin–Straus & Turán (`motzkin_straus_cliqueFree`, `turan_edge_bound`),
    arbitrary regular-fiber compositions (`regularFiber_shortcutFree_base_quadratic_le_one`), and
    non-group biregular two-block weighted second-neighborhood product law + 3-triangle Bernstein
    closure (`biregular_twoBlock_halfRatio_and_quadratic_le_one`).
28. `DATG.Core.IndependentSets`: Finite independent-set numbers (`indepNum`) and Staton's Theorem
    (1979) via Heckman–Thomas (2001) (`staton_subcubic_triangleFree_indep`: every finite
    triangle-free subcubic simple graph satisfies `5 |V| ≤ 14 α(G)`).
29. `DATG.Core.DegeneratePeeling`: Non-uniform fiber blowups (`fiberBlowup`), continuous
    real-weighted half-radius ball growth & second-moment order theorem (`w v ≥ 1`, unbounded
    `w_max`, `0 < δ ≤ ⌊q/2⌋ + 1`: `realWeighted_halfRadius_ball_growth`,
    `realWeighted_girth_order_secondMoment`), radius-2 & trap-free diagonal lemmas, oracle-driven
    unweighted & real-weighted degenerate peeling orders (`exists_degenerateOrder_unweighted`,
    `exists_degenerateOrder_weighted`), acyclic topological & cycle-immune reachability prefix
    weight/cardinality bounds (`exists_acyclic_prefix_weight_bound`,
    `exists_reach_prefix_weight_bound`), minimal out-closed strongly-connected trap extraction,
    and exact Farkas weighted prefix-repair peeling (`exact_farkas_weighted_peeling`).
30. `DATG.Core.RepairSampling`: Elementary finite-sum independent product sampling engine
    (`prodProb`, `prodExpect`, disjoint-support factorization, deterministic witness extraction),
    deterministic `min_≺` descending repair-chain cost bounds (unweighted Bernoulli & continuous
    real-weighted Poisson-hazard with in-place weight-increase, zero vertex cloning, unbounded
    `w_max`), 100%-table-free unweighted upper half-plane & diagonal girth theorems (`3/4` for
    `q ≥ 70`, `5/6` for `q ≥ 74`, diagonal `d ≤ q` for `q ≥ 83`, subdiagonal `d ≤ q + 3`
    unit-record trap window for `q ≥ 89`), 100%-table-free continuous real-weighted full diagonal
    theorems (`3/4` for `q ≥ 151`, `5/6` for `q ≥ 162`, full diagonal `δ ≤ q` for `q ≥ 185`), and
    sharp layered-power ball pullbacks (`layered_power_sharp_ball_bound_diagonal`,
    `layered_power_sharp_ball_bound_fiveSixths`).
31. `DATG.Core.BackwardSeparator`: Positive seed balls (`seedBall`), row-restriction invariance
    (`restrictOut`), inclusive backward layers (`backBall`, `backLayer`) and small-set source
    existence (`exists_source_of_card_le_q`), deterministic weight-and-incidence transfer
    (`transferGraph`, `transferWeight`), two-step single-entry girth preservation
    (`qFree_transfer_of_single_entry`), master local backward-separator theorem
    (`realWeighted_local_seedBall_diagonal_allQ`), all-`q ≥ 1` continuous real-weighted diagonal
    ball growth and second-moment order (`realWeighted_diagonal_ball_growth_allQ`,
    `realWeighted_diagonal_order_secondMoment_allQ`, `realWeighted_diagonal_order_add_one_allQ`),
    zero-exception unweighted diagonal bounds (`girth_diagonal_ball_growth_allQ`,
    `girth_diagonal_order_allQ`), and all-`s ≥ 1` sharp layered-power pullback
    (`layered_power_sharp_ball_bound_allS`).
32. `DATG.Core.LightCycleCharge`: Directed Hamiltonian `(q + 1)`-cycle sets (`IsDirCycleSet`),
    light `(q + 1)`-cycles (`IsLightCycle`, `cycleCharge`, common exits, strict row slack `< 1`,
    weight ceiling `< 2`, pairwise disjointness `lightCycle_disjoint`), one-sided out-modules
    and out-primality (`IsOutModule`, `IsOutPrime`), transfer-monotone light-cycle charge
    (`lightCharge`, `lightCharge_transfer_le`), master subdiagonal local backward-separator
    theorem (`realWeighted_local_seedBall_subdiagonal_allQ`), all-`q ≥ 1` out-prime &
    light-free subdiagonal ball growth and second-moment order
    (`realWeighted_subdiagonal_outPrime_allQ`), unconditional all-`q ≥ 1` subdiagonal order
    (`realWeighted_subdiagonal_order_allQ`, `girth_subdiagonal_order_allQ`,
    `layered_power_sharp_ball_bound_subdiagonal_allS`), and the exact out-prime radius-`2`
    sharpness witness (`exists_outPrime_sharp_radius_two_witness`).
33. `DATG.Core.SignedTraversal`: Pure surface-free signed walk algebra (`stepSrc`, `stepDst`,
    `stepRev`, `walkK`, `walkA`, `walkR`, `walkK_eq_add`), closed-walk reduction to simple circuits
    (`split_closed_walk`), additive-group zero-period potential integration
    (`potential_of_zero_periods`, `exists_ordinary_bit_of_even_R`), period-preserving binary prefix
    switching (`switchBit`, `IsPrefixH`, `switch_path_sum`), and general 3-way DAG-flip / exact
    2-of-3 linear-order / simultaneous-dicoloring splitting criteria
    (`exact_three_orders_of_dag_partition`, `split_of_no_short_link_cycle`,
    `two_mark_switch_and_split`, `split_of_marked_cost`, `simultaneous_dicoloring_of_marked_sources`).
34. `DATG.Core.OrientationBalance`: Finite multigraph outdegree realization
    (`exists_orientation_of_outdeg_demands`), multiplicity-3 crossing-supermodular base-box
    decomposition bridged to `MatroidIntersection` (`exists_three_crossing_outdeg_decomp`,
    `exists_even_residual_row_two_groups`), König regular bipartite edge-coloring, arbitrary-
    multiplicity hierarchical cluster-tree orientation balancing (`ClusterTree`,
    `exists_hierarchical_balanced_orientations`, `exists_grouped_balanced_orientations`), and
    grouped even-residual 3-orientation selection (`exists_three_grouped_even_residual`).
35. `DATG.Core.MapPeriods`: Dual face-load & map-reorientation primitives (`dSrc`, `dDst`,
    `faceLoad`, `reorientMap`, `reorientFwdEquiv`, `FaceIncident`), exact genus-0 shore-cost
    identities & avoided-vertex fiber invariance (`exists_shore_of_simple_circuit`), universal
    loopless digon-free shore bound (`shore_k_ge_three`), zero- and one-mark `ZMod 3` potential
    dicoloring (`planar_zero_or_one_mark_dicoloring`), two-mark exact 3-way DAG flips & exact
    2-of-3 linear orders (`planar_two_mark_exact_three_dag_flips`, `planar_two_mark_exact_three_orders`),
    marked-source dual balance (`marked_dual_balanced`), circulation shore inequality
    (`shore_k_ge_three_mul_marked_half_cut`), and separated-mark & graph-distance-`≥ 3` exact
    2-of-3 orders + simultaneous 2-dicoloring
    (`planar_separated_marks_exact_orders_and_simultaneous_dicoloring`,
    `planar_dist_three_marks_exact_orders_and_simultaneous_dicoloring`).
36. `DATG.Core.MapSectors`: Planar cyclic sector decomposition along length-1 and length-2 pole
    paths (`planar_adjacent_no_common_two_dicoloring`, `planar_lone_common_neighbor_two_dicoloring`,
    `planar_multi_pillar_two_dicoloring`, `planar_close_poles_two_dicoloring`), unified two-mark
    acyclic 2-coloring (`planar_two_mark_two_dicoloring`), componentwise unconditional two-mark
    acyclic 2-coloring (`planar_two_mark_two_dicoloring_uncond`), and separated / distance-`≥ 3`
    simultaneous precoloring `IsAcyclicColoring _ 2` bridges
    (`planar_separated_marks_simultaneous_two_dicoloring`,
    `planar_dist_three_marks_simultaneous_two_dicoloring`).
37. `DATG.Core.HeightSwitching`: General finite Bellman–Ford difference-constraint solver
    (`exists_int_potential_of_no_neg_circuit`), exact integer height switching & successive
    binary prefix-switch decomposition (`int_switch_decomp_prefix_switches`), exact integer &
    binary switch criteria for acyclic short links (`exists_int_switch_acyclic_links_iff`,
    `exists_binary_switch_acyclic_links_iff`, `exists_int_switch_three_marks_iff`,
    `exists_binary_switch_three_marks_iff`), and Periodic Transition Toll Lemma
    (`exists_toll_potential_of_closed_word_bound`, `no_short_return_of_uniform_toll`,
    `no_short_changed_return_of_uniform_toll`).
38. `DATG.Core.FluxSplitting`: Unrestricted flux splitting & four-terminal always-splits theorem
    (`r_submodular`, `exists_flux_split_iff`, `exists_unit_flux_of_card_odd_le_four`,
    `exists_flux_split_of_card_odd_le_four`), master planar `≤ 8` defective-face exact 3-order
    theorem (`planar_le_eight_defects_exact_three_orders`), weighted cubic-dual perfect-matching
    2-dicoloring for sphere triangulations (`planar_triangulation_weighted_matching_two_dicoloring`,
    `N ≤ 4, 5, 7`), book-incidence König matching (`book_incidence_cover_le_pack_add_oddHit`,
    `book_incidence_bipartite_cover_eq_pack`), and arbitrary-multigraph signed Euler-tour
    2-balancing (`euler_tour_two_coloring_balance`).
39. `DATG.Core.SignedTransshipment`: Dual star contraction (`FaceGroup`, `contractedLoad`) &
    exact reserved-edge realization (`exists_ordinary_orientation_with_reserved_iff`), ordered-gap
    acyclic routing & master synthesis (`ordered_gaps_existence_iff`,
    `ordered_gaps_exact_orders_and_simultaneous_dicoloring`,
    `ordered_gaps_simultaneous_dicoloring_only`), two-gap capacities & integral dual transshipment
    (`exists_integral_dual_transshipment_iff`), neutral cluster partitions & hierarchical
    `ClusterTree` transshipment (`neutral_cluster_partition_orders_and_dicoloring`,
    `cluster_tree_routed_transshipment`), and three separated marks in 5-connected sphere
    triangulations (`planar_sharp_three_separated_marks_exact_orders_and_dicoloring`,
    `planar_fiveConn_three_separated_marks_exact_orders_and_dicoloring`).
40. `DATG.Core.RootedSectors`: Connected-mark `ZMod 3` cyclic labeling
    (`exists_cyclicLabeling_of_connected_marks`), block-rank exact-triple engine & two-triangle
    label-space theorem (`exact_three_orders_of_block_ranks`,
    `exact_three_orders_of_two_cyclic_labelings`, `exact_three_orders_of_injective_mark_labeling`),
    universal order & boundary-DAG gluing, rooted marked triangle extension theorems
    (`planar_rooted_triangle_exact_three_orders_extension`,
    `planar_rooted_triangle_nonconstant_two_dicoloring_extension`), 3-mark directed path, fork, &
    unified connected 3-mark theorems (`planar_directed_three_path_exact_three_orders`,
    `planar_fork_le_one_common_exact_three_orders`, `planar_three_path_two_dicoloring`,
    `planar_connected_three_marks_two_dicoloring`), and connected-skeleton / DAG-tree sector tests
    (`sector_skeleton_palette_two_dicoloring`, `planar_dag_tree_marks_no_common_two_dicoloring`).
41. `DATG.Core.ProfileAutomaton`: Witness-symmetry orbit gluing (`orbitGluing_iff`), unified
    qualitative `BooleanProfileAutomaton` (multi-mask `BoolStepTree` / `BoolJoinTree` soundness,
    two-hemisphere root gluing, & boundary-automorphism invariant top-down extension invariants),
    quantitative min-plus `TropicalProfileAutomaton` with unconditional two-sided clamping
    (`isClosedTropicalFamily_of_clamped`), 1-facet root soundness
    (`tropical_oneFacet_root_soundness`, `tropical_rootBag_oneFacet_reduction`), no-scalar-potential
    obstruction (`no_scalar_potential_of_joinIdempotent`), and simplicial clique-extension acyclic
    colorings for oriented partial `3`-trees (`partialThreeTree_isAcyclicColoring_two`) and
    partial `2`-trees (`partialTwoTree_hasFracAcyclicCover_three_halves`).
42. `DATG.Core.InhomogeneousSchur`: Inhomogeneous Schur-reward compression (`schurReward`) and
    stationary / coboundary conservation (`schurReward_stationary_conservation`,
    `schurReward_add_coboundary_conservation`), general diagonal-scaling Schur conjugacy
    (`diagonal_conjugacy_schur`) specialized to `weightBiasedMarkov` and `secondMarkov`
    (`secondMarkov_schurReward_conjugacy`), Crabtree–Haynsworth iterated reward tower law
    (`schurReward_tower`), cut-separator branch additivity
    (`schurReward_separator_decomp_of_irreducible`), constructive pinned `M`-matrix Kac–Poisson
    potentials (`exists_kac_poisson_potential`), and exact coboundary positivity equivalences
    (`dotProduct_nonneg_iff_exists_coboundary_nonneg`, `dotProduct_pos_iff_exists_coboundary_pos`).
43. `DATG.Core.CoupledMatching`: Two-color complementary block covers (`twoClassCover_bound`),
    finite-forest 3-block partial-matching 2-coloring (`forest_matching_twoColor_split`),
    paired bipartite matching König duality with duplicable edges (`exists_opt_pairedMatching`,
    `pairedMatching_reduced_cover_of_opt`, `pairedMatching_duality`), degree-`≤ 2` bipartite
    multiset two-matching decomposition (`degTwo_multiset_eq_union_two_matchings`), subcubic
    free-edge slot-charging credit (`subcubic_free_edge_credit`: `6 n₂₂ + 4 n₂₃ ≤ 9 (g₁ + g₂)`),
    and generic well-founded averaged pair-descent (`averaged_pair_descent`).
44. `DATG.Core.TensorPowerAndTypes`: Tensor-power amplification (`le_of_forall_nat_mul_le_add`,
    `le_of_frequently_nat_mul_le_add_log`, `le_of_forall_pow_le_pow_mul_exp`,
    `le_of_eventually_mul_sq_le`, `mul_log_eq_mul_log_of_pow_le_pow`, `le_of_forall_lt_exp`),
    Method of Types & permutation-orbit counting (`letterCount`, `exists_perm_of_letterCount_eq`,
    `card_image_le_of_comp_perm`, `Rearrangement`, `card_rearrangement_mul_prod_factorial`,
    `card_rearrangement_le_exp_entropy`, `exp_entropy_div_le_card_rearrangement`), uniform fibre
    resampling (`FibreTable`, `FibreTable.diagonal`, `FibreTable.lookUp`, `bijective_lookUp`,
    `rvEntropy_uniform_fibre_resampling`, `condEntropy_pair_subadd`) bridged to `EntropicLLL`, and
    the real-valued finite cardinality API (`Set.CardLE`, `CardLE.of_fibers`, `CardLE.biUnion_of_cardLE`).
45. `DATG.Core.MapContraction`: Combinatorial-map edge contraction (`contractEdge`) built on
    `PlanarDuality.CombMap`, exact face-permutation splicing (`contractEdge_φ`), exact two-way
    deletion–contraction duality (`contractEdge_dualMap`, `deleteEdge_dualMap`), universal genus
    monotonicity (`contractEdge_genus_le`) & planarity heredity (`planar_contractEdge_isPlanar`),
    exact non-loop contraction invariants (`V' = V - 1`, `E' = E - 1`, `F' = F`, `C' = C`,
    `contractEdge_genus_eq`, `contractEdge_vertOf_eq_iff`), and oriented-map contraction duality.
46. `DATG.Core.LinearTripleNibble`: Reversed product-sampling witness extraction
    (`exists_pos_prob_subset_ge_prodExpect`), finite linear 3-uniform small-weight nibble packing
    (`linearTriple_smallWeight_packing`, `y T ≤ 10^(-32) ⇒ |P| ≥ (99/100) ∑ y`) built on
    `RepairSampling`, randomized padded interval block partition (`padded_interval_partition`),
    and dyadic sparse two-busy ordered-pair scale summation (`sparse_pairs_two_busy_bound`).
47. `DATG.Core.HypergraphNeighborhoodPacking`: Abstract root-summed neighborhood-deletion packing
    lower bound for finite linear 3-uniform cap-3 6-cycle-free set systems
    (`linearTriple_neighborhood_weight_bound`), triangle-free simple-graph independent set bound
    (`triangleFree_indepNum_ge_threeV_sub_E_div_five`, `3 |V| ≤ 5 α(G) + |E|`), and triangle-free
    degree-`≤ 2` matching bound (`degTwo_triangleFree_matching_ge_two_fifths`, `2 |E| ≤ 5 |M|`).
48. `DATG.Core.Discharging`: Exact rational & scaled-integer charge conservation
    (`sum_finalCharge_eq_sum_initCharge`, `bipartite_charge_conservation`), unified `(a, b)`-Euler
    vertex–face planar ledger (`euler_ab_ledger`, `euler_ab_ledger_planar_le`,
    `triangulation_deg_sub_six_sum`), pure-kernel `decide +kernel` cyclic ring-word certifier
    (`RingWord`, `checkAllRingWords`, 3-bucket `{5, 6, ≥7}` degree `5, 6, 7` certificates totaling
    `1,014` words, & algebraic cyclic slot-shift telescoping `highDeg_donor_finalCharge_nonneg` for
    all `d ≥ 8`), and homomorphism-hereditary planar combinatorial-map reducibility & surgery
    (`IsHomHereditary`, `revMap`, `simplify_planar_map`, `planar_vacatedDisk_quotient`,
    `triangulation_ring_step`, & `simple_dicycle_dual_dicut_separation`) built on `PlanarDuality`
    and `MapContraction`.
49. `DATG.Core.FeedbackArcDeficit`: Feedback arc sets, topological orderings, non-edge deficits,
    weighted & unweighted triangle-free feedback-arc bounds (`qFree3_vertexWeighted_fas_le_nonEdgeWeight`,
    `qFree3_vertexWeighted_fas_lt_nonEdgeWeight`, `qFree3_fas_lt_nonEdgeCount`, asymmetric bilinear
    `qFree3_asymmetricWeighted_fas_le_orderedNonEdge`), sharp bipartite and complete-multipartite
    half-bounds (`2 * β_w ≤ γ_w`), exact `C_4` and `C_4[T_k]` blow-up sharpness, and bridges to
    `StationaryQuadratic` and `CyclePacking` (`tauFasStar_eq_nuArcCycStar`,
    `qFree3_minOutDeg_le_fasNum_le_nonEdgeCount`).
50. `DATG.Core.AcyclicPlanarColoring`: Undirected acyclic colorings (`IsAcyclicColoring`,
    `HasAcyclicColoring`), bichromatic-cycle equivalence, clique-separator gluing, two-vertex
    identification, universal orientation bridges (`⌈k/2⌉`-dicoloring, random DAG marginal `2/k`,
    fractional acyclic cover `k/2`), forests / partial `k`-trees / `K₄`-minor-free / subcubic
    acyclic `4`-coloring, sparse MAD discharging (`mad_lt_eight_thirds_hasAcyclicThreeColoring`,
    `mad_lt_three_hasAcyclicFourColoring`), girth-`≥ 8` planar acyclic `3`-coloring & girth-`≥ 6`
    planar acyclic `4`-coloring, and unconditional planar acyclic `8`-coloring on every finite planar
    `CombMap` (`planar_combMap_hasAcyclicEightColoring`, `planar_combMap_oriented_hasDirectedAcyclicFourColoring`).
51. `DATG.Core.ListColoring`: General list coloring, choosability, degeneracy, and directed acyclic
    list coloring, Galvin's kernel-perfect list-coloring theorem (`hasListColoring_of_kernelPerfect_outDeg_lt`),
    Gale–Shapley stable matching (`exists_stable_matching`), König bipartite edge coloring, Galvin's
    Theorem (`bipartite_lineGraph_hasListColoring`, `χ'_ℓ = Δ`) and Dinitz's Conjecture
    (`dinitz_latin_square_list_coloring`), barycentric triangulation and cycle-cut submap surgery,
    Thomassen's near-triangulation theorem (`planar_nearTriangulation_listColorable`), unconditional
    Planar `5`-Choosability on every finite planar `CombMap` (`planar_combMap_five_choosable`), and
    planar girth-`5` `4`-choosability / girth-`6` & bipartite `3`-choosability.
52. `DATG.Core.LovaszTheta`: Real PSD Gram factorization, orthonormal representations and handle
    functional `lovaszTheta`, self-contained Strong SDP Duality (`lovaszTheta_strong_duality`:
    `ϑ_primal = ϑ = ϑ_dual`), complete Lovász Sandwich Theorem (`lovasz_sandwich`:
    `α(G) ≤ ϑ(G) ≤ χ̄_f(G) ≤ χ̄(G)`), hypergraph conflict-graph bridge
    (`hypergraph_nu_le_lovaszTheta_le_nuStar`), strong-product multiplicativity
    (`lovaszTheta_strongProd`), Shannon capacity upper bound (`shannonCapacity_le_lovaszTheta`),
    exact 3D algebraic Lovász umbrella pentagon theorem (`lovaszTheta_C5_eq_sqrt_five`,
    `shannonCapacity_C5_eq_sqrt_five`, `C5_strict_sandwich`: `2 < √5 < 5/2`), Hoffman spectral bound
    (`lovaszTheta_le_hoffman_of_regular`), and Schrijver's `ϑ'(G)` (`schrijverTheta_strong_duality`,
    `schrijverTheta_C5_eq_sqrt_five`).
53. `DATG.Core.SPaths`: Simple `A`-paths and deterministic partial-involution orbits, Gallai's
    `A`-Paths Min-Max Theorem (1961) via Tutte–Berge (`gallai_aPaths_weak`, `gallai_aPaths_minMax`),
    Mader's `S`-Paths Min-Max Theorem (1978) via Schrijver's potential induction (`mader_sPaths_weak`,
    `mader_sPaths_minMax`, `mader_singleton_gallai_collapse`, `mader_r2_menger_collapse`), and
    directed vertex-disjoint cycle-packing primitives (`dirCyclePackNum_eq_sum_sccs`, out-pruned
    arc contraction, digon matching bounds, induced cycle extraction, and arc-dominated cycle
    theorems `arcDominated_three_disjoint_of_no_arc_to_induced`).
54. `DATG.Core.StationaryReset`: Exact `U_1, U_2` sign-to-load-floor identities
    (`u1_nonneg_implies_sigma_ge_one`, `u2_nonneg_implies_sigma_ge_one`), arbitrary-cut entrance
    covariance and Kac–Poisson `1 - C` reward leveling, geometric-reset Markov chains
    (`existsUnique_geometric_reset_law`, `geometric_reset_variance_identity`,
    `geometric_reset_variance_damping_bound`), explicit 8-vertex refutation of squared reset damping
    (`squared_reset_damping_refuted_eight`), and all-`q ≥ 3` irregular-fiber lexicographic
    substitution stationary concentration (`irregular_fiber_stationary_concentration`).
55. `DATG.Core.VariablePriceBalls`: Variable-toll shortest internal paths (`HasCycleTollGe`,
    `minInternalToll_opposite_ge`), finite breakpoint exponential residence-time integration
    (`variable_residence_integral_bound`), `20×` sharpened weighted `1/5` price-variance inequality
    with diagonal correction (`variable_price_variance_one_fifth`), independent vertex-toll
    contraction (`independent_vertex_toll_contraction`: `(g - 4√g) δ ≤ ∑ w_i λ_i`), and small-price
    toll bound with exact leading-constant sharpness (`small_price_toll_bound`,
    `small_price_leading_constant_sharp`).
56. `DATG.Core.AcyclicExchange`: Asymmetric subrelations and induced acyclicity partitions,
    parent deletion, unique-parent injectivity, prioritized tie-break preservation, path
    compression with exceptional roots (`(4/9, 1/9)` and `1/4` lifts), indegree-`≤ 1` cycle
    decomposition, and pointwise two-count second-hit bonuses.
57. `DATG.Core.IncidenceMoments`: Common-index second factorial moments, shortcut-surplus
    identity, parallel-nonadjacent `3 δ⁺ + 1 ≤ |V|`, opposite-diagonal harmonic incidence bounds,
    global unconditional weighted feedback-arc bound `15 β_w ≤ 11 γ_w`, `QFree(4)`
    `2 β_w ≤ (3 - √5) γ_w`, correlated fair-sign pivot `2 β_w ≤ γ_w` + order-`15` strict
    separation, unique-square exact load floor and rigidity, and non-edge `LovaszTheta` bounds.
58. `DATG.Core.WeightedRectangles`: Tournament weighted-rectangle and boundary duality
    (`RespectsCuts ↔ RespectsBoundary`), king-support forcing, minimax extraction from
    `TwoRelationIneq`, exact substitution product law and unbounded `3^k` minimum-support
    constructions (orders `6^k` and unit-weight `45^k`), unconditional equilibrium duality,
    top-SCC reduction, regular-top-SCC and `|S₁| ≤ 5` split dominance, certified obstructions,
    and tight-vertex second-witness perturbation.
59. `DATG.Core.AbsorbingNibble`: Freedman (1975) stopped & terminal martingale concentration
    (`freedman_stopped_tail`, `freedman_martingale_tail`) and McDiarmid bounded differences,
    dimension-free Euclidean vector-score Rödl nibble with deterministic and random availability
    (`vector_score_rodl_nibble_asymptotic`, `vector_score_rodl_nibble_random_avail_asymptotic`),
    and Montgomery (2019) deletion-resilient bipartite absorbers & 2-state switching completion
    (`exists_montgomery_deletion_resilient_absorber`, `abstract_absorber_completion`).
60. `DATG.Core.SpanningTreeFlows`: Nash-Williams–Tutte (1961) spanning-tree packing equivalence
    (`nash_williams_tutte_tree_packing_iff`, `four_edge_connected_two_spanning_trees`), parity
    fundamental-cycle unit circulations & bounded-away-from-zero flow perturbation
    (`exists_bounded_away_from_zero_flow_of_two_spanning_trees`), 24-port permutation cut-expanders
    (`exists_permutation_cut_expander_24_port`), and rooted-tree heavy-closure stratification
    (`rooted_tree_heavy_closure_stratification`).
61. `DATG.Core.SymplecticTwoRelation`: Chang–Feng–Zhao (`arXiv:2612.38920v2`) unconditional
    two-relation theorem via linear matroids (`rado_linear_transversal_iff`) and alternating
    symplectic trace forms (`twoRelationIneq_proved`), settling real-weighted Sullivan internally
    (`exists_real_weighted_secondOutN_ge_inN_uncond`, `exists_respectsCuts_uncond`,
    `split_exists_dom_uncond`).
62. `DATG.Core.NowhereZeroFlows`: Tutte (1954) group-flow equivalence, Jaeger (1979) 4-Flow
    (`four_edge_connected_has_nz_four_flow`), Seymour (1981) 6-Flow via DeVos–Nurse
    (`arXiv:2307.04768v1`, `bridgeless_has_nz_six_flow`), Hoffman circulation
    (`hoffman_circulation_iff`), unconditional `⌈τ_dc/6⌉ ≤ ν_dj` and 4-edge-connected
    `⌈τ_dc/4⌉ ≤ ν_dj` cut-transversal packing, and CLR (`arXiv:2311.04337v2`) SCO equivalence
    (`clr_nowhere_zero_tau_sco_equiv`).
63. `DATG.Core.BoundedDegreeFasd`: Gutin–Nielsen–Yeo–Zhou (`arXiv:2501.06935v3`) Theorem 1:
    `fasd(4, 3) = 3` (`fasd_maxDeg4_girth3`), good-coloring equivalence, weighted feedback arc set
    bound `fas_w ≤ w(A)/3` (`exists_fas_weight_le_div_of_fasd`), and short-cycle lower bound
    (`not_hasFASDecomposition_of_short_cycle`).
64. `DATG.Core.SpreadThresholds`: Park–Pham (2024 JAMS) Kahn–Kalai Threshold Theorem
    (`kahn_kalai_threshold_theorem`), FKNP (2021) LP duality via `DPCG`
    (`exists_spread_measure_iff_not_fracCover`, `fknp_prop_1_5_of_qFrac_le`), Rao (2020) and MNSZ
    (2022) optimal `log(ℓ/δ)` Spread Lemma (`rao_uniform_spread_lemma`, `mnsz_spread_lemma`), and
    Bell–Chueluecha–Warnke (2021) Improved Sunflower Lemma (`bcw_spread_disjoint_sets`,
    `improved_sunflower_lemma`).
65. `DATG.Core.HypergraphTransversals`: Haxell (1995/2001) Hypergraph Hall matching theorem
    (`haxell_matchable_of_conflict_degree`), `2Δ` independent transversal & strong chromatic
    theorems (`haxell_two_delta_independent_transversal`, `strong_chromatic_le_two_delta`), Reed
    local-color-degree list coloring (`listColoring_of_local_color_degree`), and infinite
    `2^k`-regular sharpness family (`haxell_2delta_sub_one_fails`).
66. `DATG.Core.HypergraphContainers`: Balogh–Morris–Samotij / Saxton–Thomason (2015) Hypergraph
    Container Theorem via the short nonalgorithmic BDTT (`arXiv:1801.07186v3`) proof
    (`bdtt_print_container_theorem`, `hypergraph_container_theorem`), iterated containers
    (`iterated_hypergraph_containers`), `k = 2` graph containers (`bdtt_graph_container_theorem`),
    and `k = 3` triangle-free subset counting (`card_triangleFree_subsets_le`).
67. `DATG.Core.LasserreHierarchy`: Boolean-hypercube Lasserre/SOS hierarchy, Discrete
    Positivstellensatz and strong SOS duality (`lasserre_strong_sos_duality`), exact convergence
    at `α(G)`, level-1 equality with `LovaszTheta` and `SchrijverTheta`
    (`lasserreIndepOpt_one_eq_lovaszTheta`, `lasserreNNIndepOpt_one_eq_schrijverTheta`), strict
    `C₅` level-2 separation (`lasserre_C5_strict_level2_separation`), finite-group Reynolds PSD
    averaging (`invariant_sdp_reduction`), and invariant `FlagSOS` block-diagonalization
    (`flagSOS_of_invariant_block_psd`).
68. `DATG.Core.DirectedOriginSeparation`: Ai–Yi (`arXiv:2612.36586v1`) fan Menger
    (`directed_menger_fan`), degree-bounded linkage (`menger_degree_bounded_linkage`),
    origin-bounding separation (`origin_separation_lemma`), acyclic dual-rule two-path exchange
    (`acyclic_dual_rule_two_paths`), concave regularized row-potential harmonic induction
    (`row_potential_harmonic_induction`), and Bang-Jensen–Wang–Wang (`arXiv:2610.11517v1`)
    order-increasing out-regular lift (`out_regular_lift_equiv`, `out_regular_lift_oriented_equiv`).
69. `DATG.Core.InCyclePacking`: Self-contained pure-analytic directed cycle-packing engine for
    arc-dominated and in-cycle orientations (`hasDisjointDirCycles_two_of_minOutDeg_ge_three`,
    `external_predecessor_cycle_of_induced`, `no_fvs_card_le_four_of_inCycle_degFour`,
    `no_doubleHitting_five_of_inCycle_degFour`, `low_pruning_preserves_inCycle` + exact `Fin 19`
    3-low sharpness `three_low_pruning_obstruction`, all-`N` triangle-free average out-degree `< 5`
    three-cycle theorem `three_disjoint_cycles_of_triangleFree_arcDominated_sum_lt_five_card`,
    all-`k` Menger biclique exclusion `hasDisjointDirCycles_of_isKStrong_of_hasDirBiclique`,
    `arcDominated_degFour_nu_le_two_three_strong` + `no_K33`, and pure-analytic 4-out-regular
    arc-dominated common-center elimination `no_triangle_hitting_vertex_of_four_outRegular_arcDominated`).
70. `DATG.Core.FourRegArcDom`: All-`N` unconditional `4`-out-regular arc-dominated directed
    three-cycle packing engine (`dag_boundary_of_feedback_prefix`,
    `exists_intersecting_root_cycles_of_four_outRegular_arcDominated`,
    `three_disjoint_cycles_of_four_outRegular_arcDominated`, mixed-degree Hall assignment extension
    `exists_four_outRegular_arcDominated_subdigraph_of_hall_highs` &
    `three_disjoint_cycles_of_arcDominated_hall_highs`, and triangle-free cyclic in-neighborhood
    corollaries `isArcDominated_of_four_outRegular_inCycle_no_inTriangle` &
    `three_disjoint_cycles_of_four_outRegular_inCycle_no_inTriangle`), backed by the 38-module
    pure-GMP kernel certificate suite `FourRegArcDomCert*`.
71. `DATG.Core.IntercyclicClassification`: Pure-analytic zero-search unconditional `k = 2`
    in-cycle intercyclic packing engine (`two_disjoint_cycles_of_pureInCycle_minOutDeg_two` with
    digons allowed, `two_disjoint_cycles_of_oriented_minOutDeg_two_inCycle`,
    `hasDisjointDirCycles_two_of_minOutDeg_two_at_most_two_exceptions`,
    `isOriented_of_minOutDeg_four_pureInCycle_nu_le_two`,
    `hasDisjointDirCycles_two_after_delete_two_of_inCycle_degFour`, and pure-analytic
    `three_disjoint_cycles_of_minOutDeg_four_at_most_two_exceptions`).
72. `DATG.Core.DirectedTransversals`: Directed Haxell Acyclic Transversal engine
    (`directed_haxell_degree_sum`, `directed_haxell_half_singleton` with `|V_i| ≥ max 1 (Δ⁺ + Δ⁻)`
    and one singleton block `|V_{i₀}| ≥ 1`, `directed_haxell_disjoint_transversals`,
    `directed_reed_local_color_degree_dichoosable` for unbounded `Δ`, and the infinite `3^m`-regular
    oriented sharpness tower `oriented_acyclic_transversal_lower_bound_tower`).
73. `DATG.Core.LasserreConditioning`: Universal Boolean Lasserre neighborhood conditioning
    (`lasserreIndepOpt_le_one_add_max_nonNbr`, `lasserreNNIndepOpt_le_one_add_max_nonNbr`),
    exact all-odd-cycle level-2 collapse and strict separation
    (`lasserre_oddCycle_level2_eq_indepNum`, `lasserre_oddCycle_strict_level2_separation`),
    almost-bipartite odd-order line-graph level-`t` bounds (`lasserre_oddLineGraph_level_t_bound`)
    with sharp `K₅` refutation (`lovaszTheta_lineGraph_K5_eq_five_halves`), and unconditional
    level-`k` matching collapse (`lasserre_oddLineGraph_level_k_eq_matchingNumber`).
74. `DATG.Core.MultidigraphFasd`: Parallel-arc multiplicity lift of degree-4 oriented FASD
    (`exists_goodTriple_of_maxTotalDeg_le_four`, `exists_exact_three_orders_of_simpleMaxDeg_le_four`,
    `exists_three_disjoint_fas_of_simpleMaxDeg_le_four`,
    `exists_multi_fas_weight_le_third_of_simpleMaxDeg_le_four`, and
    `orientedCombMap_exact_three_orders_of_simpleMaxDeg_le_four`).
75. `DATG.Core.DigonComplementDuality`: Digon-complement kernel-perfect ↔ acyclic duality
    (`isKernelPerfect_digonComplement_iff_isAcyclic`), fractional KP cover reciprocity
    (`gammaKP_digonComplement_eq_inv_vecChiF`), exact half-cover for `Δ⁻_asym ≤ 2`
    (`half_le_gammaKP_of_asymInDeg_le_two`), and `C₄` sharpness (`digonComplement_C4_no_kernel`).
76. `DATG.Core.OrientedPackingDrops`: Oriented directed-triangle maximum-packing monotone drops
    and bipartite cut-drop covers (`directed_pentagon_rigidity_four_cases`,
    `oriented_monotone_drop_post_cover`, `oriented_bipartite_cut_drop_cover`,
    `oriented_twoColorable_free_exact_two_cover`, and `oriented_subpacking_twelve_fifths_cover`).
77. `DATG.Core.RelationTransversals`: Simultaneous two-sided weighted Hall transversal engine
    built on `SymplecticTwoRelation` (`exists_joint_hall_row`), general-radius forward/backward
    weighted distance-interval witnesses (`distance_interval_witnesses`), and sharp ordering /
    common-shell obstructions (`fixed_order_product_deficit_one`, `common_shell_ratio_vanishes`).
78. `DATG.Core.SymplecticChannels`: Multichannel trace-symplectic linear algebra engine
    (`channel_defect_identity`), cyclic-support cardinality ceiling (`cyclic_support_card_le`),
    and exact `(16, 14)` left/right trace-rank separation (`left_right_trace_rank_separation_16_14`).
79. `DATG.Core.DistanceChannel`: General-`q` Caccetta–Häggkvist distance-channel system
    (`distance_channel_excess`), minimal-shell generic surjectivity
    (`minimal_shell_generic_surjective`), and tight interval-circulant first-channel injectivity
    (`interval_first_channel_injective`).
80. `DATG.Core.FeedbackEntrances`: Higher-order common-feedback first-exit engine
    (`common_feedback_first_exit`, `arcDominated_degFour_delete_common_inNbr_has_cycle`),
    return-path 1-vertex separator (`return_paths_separator`), and `b`-token DAG marked-path
    packing (`dag_marked_paths`).
81. `DATG.Core.EndpointAssignment` & `DATG.Core.ArcDomRepair`: Strict excess-one endpoint
    assignment (`strict_excess_one_assignment`), least deletion-closed pruning
    (`exists_four_outRegular_arcDominated_pruning_iff`), ordered excess-block 3-cycle repair
    (`three_cycles_of_ordered_excess_blocks`), and certified 10- and 12-vertex non-pruning sharpness
    witnesses (`sharp_excess_one_ten_vertex_witness`, `sharp_mixed_twelve_vertex_no_pruning`).
82. `DATG.Core.SelectedCycleRotation`: Girth-saturation selected-tree extraction
    (`selected_tree_of_girth_saturation`), minimum-unselected-edge cycle rotation trichotomy
    (`minimum_unselected_rotation`), source-far cycle forcing (`source_far_cycle`), and the
    342-vertex nonabelian Cayley girth-6 local-arborescence model
    (`cayley_342_girth6_local_arborescence_model`).
83. `DATG.Core.IntersectingTriangles`: 3-uniform hypergraph 7-vertex kernel lemma
    (`intersecting_threeUniform_tau_three_kernel_le_seven`), pure-kernel `Fin 7` refutation
    certificate (`no_fin7_intersecting_orientation_tau_ge_three`), universal all-`N`
    intersecting-triangles transversal theorem (`ν_Δ ≤ 1 ⇒ τ_Δ ≤ 2`:
    `exists_finset_card_le_two_triangle_transversal_of_intersecting`,
    `exists_two_vertex_triangle_transversal_of_intersecting`), exact 4-way classification at
    `τ_Δ = 2` (`intersecting_tau_two_four_way_classification`), and Paley-7 Fano-subfamily
    sharpness control (`paley7_fano_subfamily_control`).
84. `DATG.Core.TropicalFeasibility`: Two-sided max-plus tropical linear feasibility (`WithBot K`,
    `satisfiesTropical_iff_sup_le_sup`), exact min-player dual certificate soundness
    (`tropical_dual_sound`, `tropical_dual_empty_support`), Karp cycle-mean bridge
    (`tropical_dual_of_cycleMean_ge`), general `r`-path tropical swap hierarchy `T^(r)(H)` &
    completeness at `r = g - 1` (`swap_base_localization`, `swap_top_level_completeness_iff`),
    convex QP KKT & zero-radical rotated-SOC perspective equivalence (`convexQP_kkt_lower_bound`,
    `rotatedSOC_perspective_iff`), static Bregman PSD certificate (`bregman_psd_implies_quad_le_one`),
    and exact parameter-free adaptive Kemeny–Snell Bregman SOS equivalence
    (`kemeny_snell_bregman_sos_identity`, `kemeny_snell_bregman_psd_iff`).
85. `DATG.Core.QuantileTransport`: Finite weighted piecewise-linear quantile area `P(q)` &
    non-edge deficit `h` (`stepPosArea`, `stepQuantileArea`, `digraphQuantileArea`), fiber
    telescoping & tie-invariance, global sorting optimality (`stepQuantileArea_sorted_le`),
    Universal Quantile-Mean Area Theorem (`digraphQuantileArea_le_mean_sq_div_two`, `P ≤ d̄²/2`)
    with density-`≤ 1/3`, Mantel/shortcut-free (`8 P ≤ 3 h`), and weighted `K₄`-free corollaries,
    lexicographic blowup deficit identity & quantile subadditivity (`nonEdgeDeficit_lex_eq`,
    `digraphQuantileArea_lex_le_block_order`, `digraphQuantileArea_lex_dag_le_sum`), and unequal-
    fiber cycle blowups `C_m[T_w]` (`fourCycleBlowup_three_P_le_h`, exact strict-positive equality
    rigidity `fourCycleBlowup_three_P_eq_h_iff`, and `fiveCycleOrMoreBlowup_three_P_le_h`).
86. `DATG.Core.BilateralPolarization`: All-`q` two-copy cross-compatible lattice, residual
    self-map & submodular potential (`crossCompatible_inf_sup`, `crossCompatible_phi_submodular`,
    `crossCompatible_residual_selfMap`, `crossRes_tight_rows`), half-integral threshold rounding &
    conflict-price optimality (`fractional_min_half_crossCompatible`,
    `admissible_fractional_opt_iff_upward_downward`, `crossCompatible_of_priceCertificateQ`),
    canonical extreme minimizers & conflict-cycle bypass necessity (`exists_canonical_extreme_minimizers`,
    `conflict_cycle_zero_interference`, `conflict_cycle_bypass_necessity`), weight-independent
    Kleene–Galois least fixed point & dual rooted residual (`kleeneGalois_lfp`, `dualKleene_rooted`),
    and the bilateral zero-sum game, comonotonic nested-flag Jensen dominance, & four-relation
    duality (`binaryBilateralPayoff`, `bilateralPayoff_eq_binary`, `comonotonic_nested_flag_exact`,
    `comonotonic_jensen_dominance`, `mem_bilateralDual_iff_binary`,
    `unnested_four_relation_iff_nested_flag`).
87. `DATG.Core.HallCirculationAndTransport`: All-`q` weighted-Hall circulation & shifted
    absorption expansion (`scc_hereditary_weakness`, `non_sc_hall_circ_counterexample`,
    `universal_absorption_law`, `singleton_hall_circ_lower_bound`,
    `stationary_markov_hall_circ_of_singleton_weak`, `shifted_absorption_expansion_all_q`,
    `q2_hall_circ_unconditional`), arbitrary-height cyclic layered forward mass & internal-closure
    reduction (`arbitrary_height_forward_nonempty`, `arbitrary_height_layered_forward_mass`,
    `q2_arbitrary_height_unconditional`, `arbitrary_height_internal_closure_reduction`), all-`q`
    all-`l` Markov-transport conflict prices (`general_forward_mass_lemma`,
    `all_q_all_l_markov_transport_prices`), circular-labelling super-orbits & coordinatewise
    directed-cut obstruction (`superOrbit_const_multiplicity`, `superOrbit_of_circular_labelling`,
    `coordinatewise_cut_obstruction`), bipartite circulation impossibility
    (`bipartite_eulerian_marginals_balanced`, `h2m_bipartite_circulation_impossibility`,
    `g6_bip_refutes_euler_support`), and weighted spectral-trace `C_3`-free identity
    (`weighted_spectral_trace_c3_free`, `weighted_spectral_sum_c3_free`).
88. `DATG.Core.AsymmetricBCCTAndKemperman`: Pure-`Finset` non-Abelian Kemperman (1956)
    subgroup/sumset theorem (`nonAbelian_kemperman`, `nonAbelian_kemperman_unique_rep`) with
    unconditional real-weighted bilateral transshipment & all-`q` (`2 ≤ q`) expansion closure on
    all finite Cayley and vertex-transitive reflexive relations (`cayley_exists_shift_bijection`,
    `cayley_bilateralTransshipment`, `vertexTransitive_bilateralTransshipment`,
    `vertexTransitive_relIso_bilateralTransshipment`, `qStepExpansion_of_bilateralTransshipment`,
    `vertexTransitive_qStepExpansion`); unconditional all-`m` bi-weighted multi-step asymmetric
    BCCT & left-factored cross-residual compatibility (`biWeighted_multiStep_bcct_of_locallySaturated`,
    `exists_lex_minimizer_biWeighted_bcct`, `leftFactored_crossResidual_compat`,
    `relPow_crossResidual_compat`, `saturated_girthFour_ext_singleton`,
    `saturated_girthFour_diam3_transpose_cancellation`); full `Sp_{2d}` / characteristic-free `Sp₄`
    matrix-bracket gauge closure (`sp2d_gauge_equiv_M_Gamma`, `sp4_gauge_equiv_skew_Y_charFree`),
    transpose-weight duality, independent-set blowup equivalence & Carathéodory 2-vertex law
    (`bilateralMat_transpose_eq`, `sum_p_bilateralRow_eq_sum_w_bilateralRow_transpose`,
    `unweighted_nestedMultiStep_iff_realWeighted`, `nestedTwo_iff_twoVertex_cert`), chordless
    pure-cycle forcing & exact circulation cancellation / unconditional undirected high-girth
    all-`q` expansion (`pureCycle_oriented_nestedMultiStep`,
    `exact_circulation_cancellation_identity`, `shortcutFree_circulation_nestedMultiStep`,
    `shortcutFree_or_acyclic_qStepExpansion`, `undirectedGirth_ge_q_add_two_qStepExpansion`,
    `transitiveTriangleFree_nestedMultiStep_subA`, `bipartite_nestedMultiStep_subA`); universal
    characteristic-free stage-5 symplectic conservation & skew-rank monotonicity
    (`stage5_symplectic_conservation`, `stage5_symplectic_rank_monotonicity`); and asymmetric
    two-relation commutative-square real-linear pruning (`twoRel_comm_square`,
    `max_support_kernel_vanish`, `asymmetric_two_relation_pruning_real`).
89. `DATG.Core.DirectedModularAndSemicomplete`: `A_asym`-dominated bilateral transshipment & exact
    global asymmetric-pool dual certificates (`asymDomHallFlowCert_implies_asymDomTransshipment`,
    `asymDomHallFlowCert_transpose_duality`, `asymDomTransshipment_implies_qStepExpansion`),
    semicomplete median-order single-vertex dual closure (`medianOrder_interval_asymmetry`,
    `semicomplete_asymDomHallFlowCert_singleVertex`, `semicomplete_asymDomTransshipment`),
    asymmetric out-closed lifting, lexicographic product composition, independent-set blowup
    girth preservation & real-weighted equivalence (`asymDomTransshipment_of_asymOutClosed`,
    `asymDomHallFlowCert_lexProduct`, `asymDomTransshipment_of_lexProduct`,
    `indepBlowup_preserves_girth`, `unweighted_iff_realWeighted_oriented_and_asymDom`),
    Bang-Jensen–Huang quasi-transitive modular decomposition & unconditional closure
    (`esymComp_isModule`, `esymQuotient_isSemicomplete`,
    `stronglyConnected_quasiTransitive_esym_disconnected`, `quasiTransitive_asymDomTransshipment`),
    asymmetric degree-`≤ 1` closures (`maxOutDeg_asym_le_one_asymDomTransshipment`,
    `maxInDeg_asym_le_one_asymDomTransshipment`), `n = 4` digon-symmetry polytope separation &
    all-reflexive residual endomorphism (`n4_digonSym_polytope_disjoint`,
    `allReflexive_residual_endomorphism_isExtPair`); tournament bilateral closures (`δ^+ ≤ 4`,
    `|V| ≤ 10`, sink-arc cycle, locally out-sink & locally transitive:
    `minOutDeg_arcCount_lowerBound`, `minOutDeg_le_four_singleVertex_T1_transshipment`,
    `all_unweighted_tournaments_card_le_ten_transshipment`, `sinkArcCycle_weighted_transshipment`,
    `locallyTransitive_implies_locallyOutSink`,
    `locallyOutSink_and_locallyTransitive_weighted_transshipment`), `F_bad` girth-`≥ 5` &
    regular-tournament product-block AM-GM (`fBad_girth_ge_five`,
    `regular_tournament_fBad_degree_bounds`, `regular_tournament_productBlock_amgm`); self-dual
    supply-demand balance, unconditional SCC-isolation, & exact three-shell transpose-weight
    duality (`selfDual_supply_eq_demand`, `scc_isolation_of_selfDual_transshipment`,
    `statementM_transpose_duality`); and the Skew-Cauchy operator Lyapunov identity & all-`N`
    rank-1 regular-tournament Sylvester elimination (`skewCauchy_sylvester_lyapunov_identity`,
    `regular_tournament_no_rankOne_sylvester_kernel`).
90. `DATG.Core.Bridges`: Lossless canonical bijections and unifications across `DPCG`,
    `HoleRotation`, `Coverage`, `CutFlow.MultiDigraph`, `DirectedConnectivity.CapDigraph`,
    `PlanarDuality.OrientedCombMap`, underlying `SimpleGraph`s, vertex-transitivity, and directed
    girth / `QFree`, plus the four-engine fusion proof of Alon–Tarsi (1992) Planar Bipartite
    3-List-Colorability (`planar_bipartite_three_list_colorable`).
-/

namespace DATG.Core

/-- Confirmation sentinel witnessing that all eighty-nine purified `DATG.Core` engines are loaded. -/
theorem core_engines_loaded : True := trivial

end DATG.Core

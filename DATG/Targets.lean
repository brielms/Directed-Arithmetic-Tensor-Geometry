import DATG.Targets.CH
import DATG.Targets.CH.V2Strike
import DATG.Targets.CH.BallGrowthAndSpectral
import DATG.Targets.CH.FlagSOSCertData
import DATG.Targets.CH.FlagSOSCerts
import DATG.Targets.CH.SignedInverseAndStability
import DATG.Targets.CH.ConnectivityAndStationary
import DATG.Targets.CH.UpperHalfPlane
import DATG.Targets.CH.PeriodicTolls
import DATG.Targets.CH.SecondSubdiagonalAndSchur
import DATG.Targets.CH.DenseBridgeRigidity
import DATG.Targets.CH.SecondSubdiagonalOutModules
import DATG.Targets.CH.IrregularFibersAndRecurrence
import DATG.Targets.CH.DistanceChannelCriterion
import DATG.Targets.CH.GlobalStructureAndSpectral
import DATG.Targets.CH.BilateralClosureEngines
import DATG.Targets.CH.UniversalTransshipmentClosures
import DATG.Targets.ES
import DATG.Targets.ES.RenormalizationClosures
import DATG.Targets.ES.TotalBipartite
import DATG.Targets.ES.IndegreeFive
import DATG.Targets.ES.AsymmetricIndegreeEight
import DATG.Targets.ES.ClosuresAndPaper2Complete
import DATG.Targets.ES.MarkedAsym
import DATG.Targets.ES.MarkedRegions
import DATG.Targets.ES.BoundedTreewidth
import DATG.Targets.ES.BrooksAndPlanar
import DATG.Targets.ES.ObligationPruning
import DATG.Targets.ES.AsymFiveAndWeightedDAG
import DATG.Targets.ES.LocalPaletteAndTwoFoldPlanar
import DATG.Targets.ES.UnconditionalSixReselection
import DATG.Targets.ES.TwoFoldThresholdPlanar
import DATG.Targets.ES.RescuedSixColorAndGlobalSix
import DATG.Targets.ES.DeltaSixExactHalf
import DATG.Targets.ES.ZeroFourCTPlanarThreeSevenths
import DATG.Targets.Woodall
import DATG.Targets.Woodall.ExactK3
import DATG.Targets.Woodall.Rank4And5
import DATG.Targets.Woodall.TwoFaces
import DATG.Targets.Woodall.MarkedRegions
import DATG.Targets.Woodall.FaceSimpleDegFour
import DATG.Targets.NL
import DATG.Targets.NL.PartialFourTrees
import DATG.Targets.NL.ThreeColorPlanar
import DATG.Targets.NL.Paper1Complete
import DATG.Targets.NL.MarkedFaces
import DATG.Targets.NL.MarkedRegions
import DATG.Targets.NL.HereditaryAndC4Free
import DATG.Targets.NL.TightCoreAndOrderBounds
import DATG.Targets.NL.DeltaSixBelowFiveHalvesAndAcyclicSeven
import DATG.Targets.NL.DirectedReedDichoosability
import DATG.Targets.Tuza
import DATG.Targets.Tuza.OrientedTuzaThreeHalves
import DATG.Targets.Tuza.DirectedBooks
import DATG.Targets.Tuza.BoundedTreewidth
import DATG.Targets.Tuza.MultLeThree
import DATG.Targets.Tuza.ActiveExchangeAndMultiplicityGap
import DATG.Targets.Tuza.WidthThreeFourThirdsCert
import DATG.Targets.Tuza.WidthThreeFourThirds
import DATG.Targets.Tuza.CapThreeCoupledPivot
import DATG.Targets.Tuza.InactiveCenterCompression
import DATG.Targets.Tuza.FractionalAndTournamentGap
import DATG.Targets.Tuza.CapThreeFortyNineTwentyFifths
import DATG.Targets.Tuza.UndirectedFrontier
import DATG.Targets.Tuza.PotentialRoundingFortyTwo
import DATG.Targets.Tuza.InterfaceCoupledNibble
import DATG.Targets.Tuza.UndirectedCapThreeAndRounding
import DATG.Targets.Tuza.K4FreeGlobalFiftyNine
import DATG.Targets.Tuza.FractionalEightFifths
import DATG.Targets.Tuza.ConeALevelTwoSeparation
import DATG.Targets.SNC
import DATG.Targets.SNC.TwoSeymourAndSullivan
import DATG.Targets.BT
import DATG.Targets.BT.ExactK3
import DATG.Targets.BT.AllKSevenAndHighGirth
import DATG.Targets.BT.FractionalGapRigidity
import DATG.Targets.BT.K3OneExceptionBase
import DATG.Targets.BT.K3OneExceptionPair
import DATG.Targets.BT.K3OneExceptionCenterCert
import DATG.Targets.BT.K3OneExceptionCenter
import DATG.Targets.BT.K3OneException
import DATG.Targets.BT.K4InCycleStructure
import DATG.Targets.BT.K4FourExceptionsCert
import DATG.Targets.BT.K4FourExceptions
import DATG.Targets.BT.K4TriangleExchange
import DATG.Targets.BT.K4TriangleFreeMiracle
import DATG.Targets.BT.K4Rotation
import DATG.Targets.BT.K4BoundedDamage
import DATG.Targets.BT.K4GirthSixCollapse
import DATG.Targets.BT.K4EmbeddedAndGirthSix

/-!
# DATG.Targets — Extensible Registry of Target Problems & Domains

Every conjecture, theorem family, or combinatorial domain attacked by
Directed Arithmetic Tensor Geometry plugs in here as a modular submodule
`DATG.Targets.<Name>`. To add a new target:

1. Create `DATG/Targets/<Name>.lean` (and optional `DATG/Targets/<Name>/` submodules).
2. Import it below and expose curated master theorems in `DATG/Capstone.lean`.
3. Add matching directories under `studies/targets/<name>/` and (optionally) `papers/<name>/`.
-/

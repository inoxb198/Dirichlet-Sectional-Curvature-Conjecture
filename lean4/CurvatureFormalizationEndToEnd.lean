import BetaCurvature.BoundaryIdentity
import CurvatureFormalization.FiniteExteriorSquare
import CurvatureFormalization.LorentzianEmbeddingDerivatives
import CurvatureFormalization.SmoothDirichletThirdVariationV18
import CurvatureFormalization.CoordinateGaussEquation
import CurvatureFormalization.GaussWeingartenVectorDerivationV18
import CurvatureFormalization.GaussWeingartenDifferentiateV20
import CurvatureFormalization.DirichletGraphFrameDecompositionV18
import CurvatureFormalization.ConcreteDirichletGaussBridge
import CurvatureFormalization.ScalarRegionAssemblyV17
import CurvatureFormalization.ScaledRegionalScalarCertificatesV17
import CurvatureFormalization.SmallB4ScalarCertificatesV18
import CurvatureFormalization.ScalarRegionAssemblyV18
import CurvatureFormalization.DirichletGraphDefectPathV22
import CurvatureFormalization.DirichletGraphTangentPathV22
import CurvatureFormalization.DirichletGraphGaussWeingartenPathV23
import CurvatureFormalization.PhiSecondConcavityGlobalV23
import CurvatureFormalization.SmallAScaledEndpointAuditV23
import CurvatureFormalization.SmallAScaledDataV23
import CurvatureFormalization.SmallAScaledEndpointReplayV23
import CurvatureFormalization.SmallB4EndpointAuditV23
import CurvatureFormalization.SmallB4EndpointReplayV23
import CurvatureFormalization.AnalyticTailAndSmallSquareRegionsV23

/-!
# Root for the End-to-End Dirichlet Curvature Formalization (v23)

This module assembles the complete geometric and analytic pipeline:
1. The finite exterior-square contraction and Schur-gap positivity (`FiniteExteriorSquare`, `ExteriorSquareSchur`).
2. The concrete Gauss--Weingarten path construction for the Dirichlet graph in flat Minkowski space,
   including positive-domain third-variation specialization and the concrete `BetaCurvature.fSeriesModel`
   instantiation (`DirichletGraphGaussWeingartenPathV23`).
3. The coordinate Gauss equation matching the ambient connection curvature to the second fundamental form product.
4. Global strict concavity of `phiSeriesModel` on `(0, ∞)` (`phiSecondSeriesModel_neg_all` in
   `PhiSecondConcavityGlobalV23`).
5. Complete endpoint-enclosure replay of all 10,567 small-`a` leaves (`SmallAScaledEndpointReplayV23`),
   all 29 small-`b` leaves (`SmallB4EndpointReplayV23`), the 77-interval `jLargeACover`, and the
   analytic tail / small-square regions (`AnalyticTailAndSmallSquareRegionsV23`), culminating in the
   unconditional global positivity theorem `auxiliaryIOnSeriesModel_positive_all`.
-/

namespace CurvatureFormalization

open BetaCurvature

/--
End-to-end theorem (generic smooth model): the concrete Dirichlet graph embedding
produces a verified `GaussWeingartenPathData` structure whose differentiated frame
decomposition directly satisfies the coordinate Gauss equation with the explicit
second fundamental form.
-/
theorem end_to_end_dirichlet_graph_coordinate_gauss
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi chiDD chiDDD : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ)
    (hA : 0 < A)
    (hAdef : A = f (∑ j, alpha j) - ∑ j, f (alpha j))
    (hfCoord : ∀ j, 0 < f (alpha j))
    (hfSum : 0 < f (∑ j, alpha j))
    (halpha : ∀ j, 0 < alpha j)
    (halphaSum : 0 < ∑ j, alpha j)
    (hf : ∀ x : ℝ, 0 < x → HasDerivAt f (phi x) x)
    (hchiDD : ∀ x : ℝ, 0 < x → HasDerivAt chiDD (chiDDD x) x)
    (hchiDD_eq : ∀ x, chiDD x = -phi x / (2 * (Real.sqrt (f x)) ^ 3)) :
    let P := dirichletGraphGaussWeingartenPathData f phi chiDD chiDDD alpha A
      hA hAdef hfCoord hfSum halpha halphaSum hf hchiDD hchiDD_eq
    let D := P.toVectorData
    ∀ i j k l,
      coordinateConnectionCurvatureLower D.metric D.connection
        D.connectionDerivative i j k l =
      dirichletGraphSecondForm f phi alpha A i k *
          dirichletGraphSecondForm f phi alpha A j l -
        dirichletGraphSecondForm f phi alpha A j k *
          dirichletGraphSecondForm f phi alpha A i l := by
  dsimp only
  intro i j k l
  exact dirichlet_graph_coordinate_gauss_equation_concrete
    f phi chiDD chiDDD alpha A hA hAdef hfCoord hfSum halpha halphaSum hf hchiDD hchiDD_eq i j k l

/--
End-to-end theorem (concrete reciprocal-trigamma series model): for any positive
parameter vector `alpha : ι → ℝ` with positive Defect `A`, the concrete reciprocal-trigamma
series model `fSeriesModel` and `phiSeriesModel` satisfies the coordinate Gauss equation
with zero unproved derivative hypotheses.
-/
theorem end_to_end_dirichlet_graph_coordinate_gauss_seriesModel
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (alpha : ι → ℝ) (A : ℝ)
    (hA : 0 < A)
    (hAdef : A = fSeriesModel (∑ j, alpha j) - ∑ j, fSeriesModel (alpha j))
    (halpha : ∀ j, 0 < alpha j)
    (halphaSum : 0 < ∑ j, alpha j) :
    let P := dirichletGraphGaussWeingartenPathData_seriesModel alpha A hA hAdef halpha halphaSum
    let D := P.toVectorData
    ∀ i j k l,
      coordinateConnectionCurvatureLower D.metric D.connection
        D.connectionDerivative i j k l =
      dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha A i k *
          dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha A j l -
        dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha A j k *
          dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha A i l := by
  dsimp only
  intro i j k l
  exact dirichlet_graph_coordinate_gauss_equation_seriesModel
    alpha A hA hAdef halpha halphaSum i j k l

/--
End-to-end theorem (unconditional global strict concavity of `phiSeriesModel` on `(0, ∞)`):
`phiSecondSeriesModel x < 0` for all `x > 0`.
-/
theorem end_to_end_phiSecondSeriesModel_neg_all :
    ∀ {x : ℝ}, 0 < x → phiSecondSeriesModel x < 0 :=
  phiSecondSeriesModel_neg_all

/--
End-to-end theorem (unconditional global positivity of the reciprocal-trigamma
auxiliary scalar `I(a, b)` on the entire open first quadrant `(0, ∞)²`).
-/
theorem end_to_end_auxiliaryIOnSeriesModel_positive_all :
    ∀ a b : ℝ, 0 < a → 0 < b → 0 < auxiliaryIOnSeriesModel a b :=
  auxiliaryIOnSeriesModel_positive_all

/--
Unconditional boundary Schur-term dominance `boundaryT₁ < δ` and `boundaryT₂ < δ`
for `fSeriesModel` and `phiSeriesModel` on `(0, ∞)²`: whenever `0 < δ = f(a+b) - f(a) - f(b)`,
both boundary correction terms `boundaryT₁` and `boundaryT₂` are strictly bounded above by `δ`.
-/
theorem end_to_end_boundaryT_lt_delta_seriesModel
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hδ : 0 < additiveIncrement fSeriesModel a b) :
    BetaCurvature.boundaryT₁
        (additiveIncrement fSeriesModel a b)
        (phiSeriesModel a) (fSeriesModel b)
        (phiSeriesModel (a + b)) (phiSeriesModel b) <
      additiveIncrement fSeriesModel a b ∧
    BetaCurvature.boundaryT₂
        (additiveIncrement fSeriesModel a b)
        (phiSeriesModel b) (fSeriesModel a)
        (phiSeriesModel (a + b)) (phiSeriesModel a) <
      additiveIncrement fSeriesModel a b := by
  have hI_ab := auxiliaryIOnSeriesModel_positive_all a b ha hb
  have hI_ba := auxiliaryIOnSeriesModel_positive_all b a hb ha
  have hδ_symm : additiveIncrement fSeriesModel b a = additiveIncrement fSeriesModel a b := by
    unfold additiveIncrement; ring
  have hadd_symm : b + a = a + b := by ring
  unfold auxiliaryIOnSeriesModel reciprocalTrigammaAuxiliaryI at hI_ab hI_ba
  rw [sq] at hI_ab hI_ba
  rw [hδ_symm, hadd_symm] at hI_ba
  unfold BetaCurvature.boundaryT₁ BetaCurvature.boundaryT₂
  constructor
  · rw [div_lt_iff₀ hδ]
    linarith
  · rw [div_lt_iff₀ hδ]
    linarith

end CurvatureFormalization

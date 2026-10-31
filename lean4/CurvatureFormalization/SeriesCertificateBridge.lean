import CurvatureFormalization.IntervalCertificates
import BetaCurvature.SeriesModel

/-!
# Bridge from the series-defined functions to proof-carrying scalar leaves

This file connects the named reciprocal-trigamma series model to the generic
rational-box certificate soundness theorem.  A leaf is accepted only when all
endpoint inequalities are actual Lean hypotheses; a rational diagnostic alone
is not sufficient.  This bridge does not yet instantiate the archival leaf
margins with proofs of their analytic endpoint bounds.
-/

namespace CurvatureFormalization

/-- The auxiliary two-variable scalar expression using the series-defined f and φ. -/
noncomputable def auxiliaryIOnSeriesModel (a b : ℝ) : ℝ :=
  reciprocalTrigammaAuxiliaryI BetaCurvature.fSeriesModel
    BetaCurvature.phiSeriesModel a b

/--
A fully proof-carrying leaf for the actual series-defined scalar expression
proves positivity throughout its box.  This is the analytic-model instance of
the generic `ScalarBoxCertificate` theorem, not a claim that archive leaf data
already satisfy the endpoint fields.
-/
theorem series_model_positive_on_certified_box
    {box : RationalBox}
    (cert : ScalarBoxCertificate BetaCurvature.fSeriesModel
      BetaCurvature.phiSeriesModel box) :
    ∀ a b : ℝ, InRationalBox box a b → 0 < auxiliaryIOnSeriesModel a b := by
  intro a b hab
  simpa [auxiliaryIOnSeriesModel] using cert.positive_on_box a b hab

/--
Regional assembly for certified series-model boxes.  The root-box coverage
proof and each analytic leaf certificate are separate data; this theorem makes
their composition explicit and prevents the coverage tree alone from being
mistaken for proof of the scalar inequality.
-/
theorem series_model_positive_on_certified_cover
    {box : RationalBox}
    (cover : CertifiedPositivityCover auxiliaryIOnSeriesModel box) :
    ∀ a b : ℝ, InRationalBox box a b → 0 < auxiliaryIOnSeriesModel a b := by
  exact positive_on_certified_cover cover

end CurvatureFormalization

import ArchiveCertificateData
import CurvatureFormalization.SeriesCertifiedLeaves

/-!
# Bridge from the archived rational subdivision trees to series-verified leaves

The archive already contains kernel-checkable root-cover trees.  This module
connects those trees to the proof-carrying series leaf predicate: if every
terminal box is supplied with a `SeriesScalarPositivityLeaf`, then the original
series-model auxiliary inequality follows on the complete root rectangle.
This is a composition theorem, not a claim that every archive leaf has already
been instantiated.  A concrete first leaf is supplied in
`RegionalSeriesLeafExamples.lean`.
-/

namespace CurvatureFormalization

open BetaCurvature
open ArchiveCertificateData

namespace ArchiveCertificateData.RationalBoxBisection

/-- Every terminal rectangle carries a positivity certificate for the series model. -/
def AllLeavesHaveSeriesScalarLeaf
    {xLo xHi yLo yHi : ℚ} :
    RationalBoxBisection xLo xHi yLo yHi → Prop
  | .leaf _ _ _ _ =>
      Nonempty (SeriesScalarPositivityLeaf
        ({ xLo := xLo, xHi := xHi, yLo := yLo, yHi := yHi } : RationalBox))
  | .splitX left right =>
      AllLeavesHaveSeriesScalarLeaf left ∧ AllLeavesHaveSeriesScalarLeaf right
  | .splitY lower upper =>
      AllLeavesHaveSeriesScalarLeaf lower ∧ AllLeavesHaveSeriesScalarLeaf upper

/-- A point covered by an archived subdivision tree is positive if all its leaves are certified. -/
theorem positive_at_of_CoversPoint
    {xLo xHi yLo yHi : ℚ}
    (tree : RationalBoxBisection xLo xHi yLo yHi)
    (hcert : AllLeavesHaveSeriesScalarLeaf tree)
    {a b : ℝ}
    (hcovered : RationalBoxBisection.CoversPoint tree a b) :
    0 < auxiliaryIOnSeriesModel a b := by
  induction tree with
  | leaf xl xu yl yu =>
      rcases hcert with ⟨cert⟩
      rcases hcovered with ⟨haLo, haHi, hbLo, hbHi⟩
      exact cert.positive a b ⟨haLo, haHi, hbLo, hbHi⟩
  | @splitX xLo xHi yLo yHi left right ihLeft ihRight =>
      rcases hcert with ⟨hleft, hright⟩
      rcases hcovered with hleftCover | hrightCover
      · exact ihLeft hleft hleftCover
      · exact ihRight hright hrightCover
  | @splitY xLo xHi yLo yHi lower upper ihLower ihUpper =>
      rcases hcert with ⟨hlower, hupper⟩
      rcases hcovered with hlowerCover | hupperCover
      · exact ihLower hlower hlowerCover
      · exact ihUpper hupper hupperCover

end ArchiveCertificateData.RationalBoxBisection

/-- The compact `[1/10,100]²` cover proves the scalar inequality once each archived leaf is certified. -/
theorem auxiliaryI_positive_on_mid100_from_leaf_certificates
    (hcert : ArchiveCertificateData.RationalBoxBisection.AllLeavesHaveSeriesScalarLeaf
      ArchiveCertificateData.auxiliaryIMid100Cover) :
    ∀ a b : ℝ,
      (1 / 10 : ℝ) ≤ a → a ≤ 100 →
      (1 / 10 : ℝ) ≤ b → b ≤ 100 →
      0 < auxiliaryIOnSeriesModel a b := by
  intro a b haLo haHi hbLo hbHi
  have hcovered := ArchiveCertificateData.auxiliaryIMid100Cover_covers_root
    a b (by norm_num; exact haLo) (by norm_num; exact haHi)
      (by norm_num; exact hbLo) (by norm_num; exact hbHi)
  exact ArchiveCertificateData.RationalBoxBisection.positive_at_of_CoversPoint
    ArchiveCertificateData.auxiliaryIMid100Cover hcert hcovered

/-- The mixed `[1/20,1/10]×[1/10,100]` cover is similarly connected to the analytic leaf schema. -/
theorem auxiliaryI_positive_on_a005_from_leaf_certificates
    (hcert : ArchiveCertificateData.RationalBoxBisection.AllLeavesHaveSeriesScalarLeaf
      ArchiveCertificateData.auxiliaryIA005Cover) :
    ∀ a b : ℝ,
      (1 / 20 : ℝ) ≤ a → a ≤ (1 / 10 : ℝ) →
      (1 / 10 : ℝ) ≤ b → b ≤ 100 →
      0 < auxiliaryIOnSeriesModel a b := by
  intro a b haLo haHi hbLo hbHi
  have hcovered := ArchiveCertificateData.auxiliaryIA005Cover_covers_root
    a b (by norm_num; exact haLo) (by norm_num; exact haHi)
      (by norm_num; exact hbLo) (by norm_num; exact hbHi)
  exact ArchiveCertificateData.RationalBoxBisection.positive_at_of_CoversPoint
    ArchiveCertificateData.auxiliaryIA005Cover hcert hcovered

end CurvatureFormalization

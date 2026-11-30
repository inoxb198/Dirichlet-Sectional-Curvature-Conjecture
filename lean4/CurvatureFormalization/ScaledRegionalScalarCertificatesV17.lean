import CurvatureFormalization.SeriesCertifiedLeaves
import ArchiveCertificateData

/-!
# Proof-carrying regional certificates for the cancellation-sensitive scalar

The compact direct-I leaf schema is unsuitable near `a=0`: the expression has
large cancellations, and the archived small-a verifier instead certifies
`I/a^2`.  This file formalizes that normalization and gives a sound leaf type
whose fields are precisely the four interval estimates used by that verifier.
It also recursively connects such leaves to the three archived small-a cover
textures.  The numerical leaf instances still have to prove these endpoint
fields; region coverage is not silently treated as a positivity proof.
-/

namespace CurvatureFormalization

open BetaCurvature
open ArchiveCertificateData

/-- Algebraic cancellation-free normalization used by the small-a certificate. -/
theorem auxiliaryIOnSeriesModel_div_a_sq_identity {a b : ℝ} (ha : a ≠ 0) :
    auxiliaryIOnSeriesModel a b / a ^ 2 =
      (additiveIncrement fSeriesModel a b / a) ^ 2 -
        (phiSeriesModel a / a) * fSeriesModel b *
          ((phiSeriesModel (a + b) - phiSeriesModel b) / a) := by
  unfold auxiliaryIOnSeriesModel reciprocalTrigammaAuxiliaryI
  field_simp [ha]
  ring

/-- A proof-carrying `I/a²` leaf matching the small-first-coordinate archive. -/
structure SmallAScaledScalarLeaf (box : RationalBox) where
  deltaRatioLower : ℚ
  phiRatioUpper : ℚ
  fUpper : ℚ
  gapRatioUpper : ℚ
  deltaRatioLower_pos : 0 < deltaRatioLower
  phiRatioUpper_nonneg : 0 ≤ phiRatioUpper
  fUpper_nonneg : 0 ≤ fUpper
  corner_margin_pos :
    0 < (deltaRatioLower : ℝ) ^ 2 -
      (phiRatioUpper : ℝ) * (fUpper : ℝ) * max (gapRatioUpper : ℝ) 0
  deltaRatio_lower_bound : ∀ a b : ℝ, InRationalBox box a b → 0 < a →
    (deltaRatioLower : ℝ) ≤ additiveIncrement fSeriesModel a b / a
  phiRatio_upper_bound : ∀ a b : ℝ, InRationalBox box a b → 0 < a →
    phiSeriesModel a / a ≤ (phiRatioUpper : ℝ)
  f_upper_bound : ∀ a b : ℝ, InRationalBox box a b →
    fSeriesModel b ≤ (fUpper : ℝ)
  gapRatio_upper_bound : ∀ a b : ℝ, InRationalBox box a b → 0 < a →
    (phiSeriesModel (a + b) - phiSeriesModel b) / a ≤
      (gapRatioUpper : ℝ)

/-- Soundness of a regional `I/a²` certificate. -/
theorem SmallAScaledScalarLeaf.positive
    {box : RationalBox} (cert : SmallAScaledScalarLeaf box)
    {a b : ℝ} (hab : InRationalBox box a b) (ha : 0 < a) (hb : 0 < b) :
    0 < auxiliaryIOnSeriesModel a b := by
  let u : ℝ := cert.deltaRatioLower
  let v : ℝ := cert.phiRatioUpper
  let F : ℝ := cert.fUpper
  let W : ℝ := cert.gapRatioUpper
  have hu : 0 < u := by
    show (0 : ℝ) < ((cert.deltaRatioLower : ℚ) : ℝ)
    exact_mod_cast cert.deltaRatioLower_pos
  have hv : 0 ≤ v := by
    show (0 : ℝ) ≤ ((cert.phiRatioUpper : ℚ) : ℝ)
    exact_mod_cast cert.phiRatioUpper_nonneg
  have hmargin : 0 < u ^ 2 - v * F * max W 0 := by
    show (0 : ℝ) < ((cert.deltaRatioLower : ℚ) : ℝ) ^ 2 -
      ((cert.phiRatioUpper : ℚ) : ℝ) * ((cert.fUpper : ℚ) : ℝ) *
        max ((cert.gapRatioUpper : ℚ) : ℝ) 0
    exact_mod_cast cert.corner_margin_pos
  have hdeltaLower : u ≤ additiveIncrement fSeriesModel a b / a := by
    exact cert.deltaRatio_lower_bound a b hab ha
  have hphiUpper : phiSeriesModel a / a ≤ v := by
    exact cert.phiRatio_upper_bound a b hab ha
  have hfUpper : fSeriesModel b ≤ F := cert.f_upper_bound a b hab
  have hgapUpper :
      (phiSeriesModel (a + b) - phiSeriesModel b) / a ≤ W :=
    cert.gapRatio_upper_bound a b hab ha
  have hphiNonneg : 0 ≤ phiSeriesModel a / a :=
    div_nonneg (le_of_lt (phiSeriesModel_pos ha)) (le_of_lt ha)
  have hfNonneg : 0 ≤ fSeriesModel b := le_of_lt (fSeriesModel_pos hb)
  have hdeltaPos : 0 < additiveIncrement fSeriesModel a b / a :=
    lt_of_lt_of_le hu hdeltaLower
  have hdeltaSq : u ^ 2 ≤ (additiveIncrement fSeriesModel a b / a) ^ 2 := by
    have hdiff : 0 ≤ additiveIncrement fSeriesModel a b / a - u :=
      sub_nonneg.mpr hdeltaLower
    have hsum : 0 ≤ additiveIncrement fSeriesModel a b / a + u := by
      linarith [hdeltaPos, hu]
    have hprod := mul_nonneg hdiff hsum
    nlinarith [hprod]
  have hPF : (phiSeriesModel a / a) * fSeriesModel b ≤ v * F := by
    calc
      (phiSeriesModel a / a) * fSeriesModel b ≤ v * fSeriesModel b :=
        mul_le_mul_of_nonneg_right hphiUpper hfNonneg
      _ ≤ v * F := mul_le_mul_of_nonneg_left hfUpper hv
  have hgapEff :
      (phiSeriesModel (a + b) - phiSeriesModel b) / a ≤ max W 0 :=
    le_trans hgapUpper (le_max_left W 0)
  have hprodNonneg : 0 ≤ (phiSeriesModel a / a) * fSeriesModel b :=
    mul_nonneg hphiNonneg hfNonneg
  have hterm :
      (phiSeriesModel a / a) * fSeriesModel b *
          ((phiSeriesModel (a + b) - phiSeriesModel b) / a) ≤
        v * F * max W 0 := by
    calc
      (phiSeriesModel a / a) * fSeriesModel b *
          ((phiSeriesModel (a + b) - phiSeriesModel b) / a) ≤
        (phiSeriesModel a / a) * fSeriesModel b * max W 0 :=
          mul_le_mul_of_nonneg_left hgapEff hprodNonneg
      _ ≤ v * F * max W 0 :=
        mul_le_mul_of_nonneg_right hPF (le_max_right W 0)
  have hscaled : 0 < auxiliaryIOnSeriesModel a b / a ^ 2 := by
    rw [auxiliaryIOnSeriesModel_div_a_sq_identity (ne_of_gt ha)]
    nlinarith [hdeltaSq, hterm, hmargin]
  have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero (ne_of_gt ha)
  calc
    0 < (auxiliaryIOnSeriesModel a b / a ^ 2) * a ^ 2 := mul_pos hscaled ha2
    _ = auxiliaryIOnSeriesModel a b := by field_simp [ne_of_gt ha]

namespace ArchiveCertificateData.RationalBoxBisection

/-- Every leaf in a small-a archived cover carries a normalized scalar leaf. -/
def AllLeavesHaveSmallAScaledScalarLeaf
    {xLo xHi yLo yHi : ℚ} :
    RationalBoxBisection xLo xHi yLo yHi → Prop
  | .leaf _ _ _ _ =>
      Nonempty (SmallAScaledScalarLeaf
        ({ xLo := xLo, xHi := xHi, yLo := yLo, yHi := yHi } : RationalBox))
  | .splitX left right =>
      AllLeavesHaveSmallAScaledScalarLeaf left ∧
        AllLeavesHaveSmallAScaledScalarLeaf right
  | .splitY lower upper =>
      AllLeavesHaveSmallAScaledScalarLeaf lower ∧
        AllLeavesHaveSmallAScaledScalarLeaf upper

/-- Positivity at a point covered by a tree, assuming every terminal box has
its actual normalized endpoint bounds. -/
theorem positive_at_of_small_a_scaled_leaves
    {xLo xHi yLo yHi : ℚ}
    (tree : RationalBoxBisection xLo xHi yLo yHi)
    (hcert : AllLeavesHaveSmallAScaledScalarLeaf tree)
    {a b : ℝ} (hcovered : RationalBoxBisection.CoversPoint tree a b)
    (ha : 0 < a) (hb : 0 < b) :
    0 < auxiliaryIOnSeriesModel a b := by
  induction tree with
  | leaf xl xu yl yu =>
      rcases hcert with ⟨cert⟩
      rcases hcovered with ⟨haLo, haHi, hbLo, hbHi⟩
      exact cert.positive ⟨haLo, haHi, hbLo, hbHi⟩ ha hb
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

/-- The first archived small-a tree is connected to the scaled leaf theorem. -/
theorem auxiliaryI_positive_on_smallA01_from_scaled_leaves
    (hcert : ArchiveCertificateData.RationalBoxBisection.AllLeavesHaveSmallAScaledScalarLeaf
      ArchiveCertificateData.auxiliaryISmallA01To1Cover) :
    ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 20 →
      (1 : ℝ) / 10 ≤ b → b ≤ 1 → 0 < auxiliaryIOnSeriesModel a b := by
  intro a b ha haHi hb hbHi
  have hcovered := ArchiveCertificateData.auxiliaryISmallA01To1Cover_covers_root
    a b (by linarith : (0 : ℝ) ≤ a) (by norm_num; exact haHi)
      (by norm_num; exact hb) (by norm_num; exact hbHi)
  exact ArchiveCertificateData.RationalBoxBisection.positive_at_of_small_a_scaled_leaves
    ArchiveCertificateData.auxiliaryISmallA01To1Cover hcert hcovered ha (by linarith)

/-- The second archived small-a tree is connected to the scaled leaf theorem. -/
theorem auxiliaryI_positive_on_smallA1To10_from_scaled_leaves
    (hcert : ArchiveCertificateData.RationalBoxBisection.AllLeavesHaveSmallAScaledScalarLeaf
      ArchiveCertificateData.auxiliaryISmallA1To10Cover) :
    ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 20 →
      1 ≤ b → b ≤ 10 → 0 < auxiliaryIOnSeriesModel a b := by
  intro a b ha haHi hb hbHi
  have hcovered := ArchiveCertificateData.auxiliaryISmallA1To10Cover_covers_root
    a b (by linarith : (0 : ℝ) ≤ a) (by norm_num; exact haHi)
      (by norm_num; exact hb) (by norm_num; exact hbHi)
  exact ArchiveCertificateData.RationalBoxBisection.positive_at_of_small_a_scaled_leaves
    ArchiveCertificateData.auxiliaryISmallA1To10Cover hcert hcovered ha (by linarith)

/-- The third archived small-a tree is connected to the scaled leaf theorem. -/
theorem auxiliaryI_positive_on_smallA10To100_from_scaled_leaves
    (hcert : ArchiveCertificateData.RationalBoxBisection.AllLeavesHaveSmallAScaledScalarLeaf
      ArchiveCertificateData.auxiliaryISmallA10To100Cover) :
    ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 20 →
      10 ≤ b → b ≤ 100 → 0 < auxiliaryIOnSeriesModel a b := by
  intro a b ha haHi hb hbHi
  have hcovered := ArchiveCertificateData.auxiliaryISmallA10To100Cover_covers_root
    a b (by linarith : (0 : ℝ) ≤ a) (by norm_num; exact haHi)
      (by norm_num; exact hb) (by norm_num; exact hbHi)
  exact ArchiveCertificateData.RationalBoxBisection.positive_at_of_small_a_scaled_leaves
    ArchiveCertificateData.auxiliaryISmallA10To100Cover hcert hcovered ha (by linarith)

end CurvatureFormalization

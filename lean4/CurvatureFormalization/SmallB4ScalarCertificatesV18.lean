import CurvatureFormalization.ScaledRegionalScalarCertificatesV17
import BetaCurvature.SeriesModel
import CurvatureFormalization.PhiMonotonicity

/-!
# Cancellation-free small-b scalar identity and proof-carrying leaves

This module records the exact algebraic normalization used by the two archived
small-b interval covers.  Each terminal rectangle must provide lower bounds
for the positive terms and a lower bound for the single signed correction.
That requirement is stronger than the archived margin-only tree: a positive
number attached to a box does not by itself prove it bounds the analytic
expression on that box.

The analytic interval obligations are represented explicitly as fields on each
leaf.  The module proves that those fields plus a positive rational margin imply
positivity of the actual series-model scalar, and recursively composes these
leaf facts over `RationalBoxCutCover`.
-/

namespace CurvatureFormalization

open BetaCurvature
open _root_.ArchiveCertificateData

/-- `P = φ(a)` in the cancellation-free `I/b⁴` normalization. -/
noncomputable def b4P (a : ℝ) : ℝ := phiSeriesModel a

/-- `F = f(b)/b²`. -/
noncomputable def b4F (b : ℝ) : ℝ := fSeriesModel b / b ^ 2

/-- `q = (1-F)/b² = (1-f(b)/b²)/b²`. -/
noncomputable def b4Q (b : ℝ) : ℝ := (1 - b4F b) / b ^ 2

/-- `ω = (φ(b)-2b)/b³`. -/
noncomputable def b4Omega (b : ℝ) : ℝ := (phiSeriesModel b - 2 * b) / b ^ 3

/-- Taylor remainder coefficient K in `f(a+b)-f(a)-f(b)=bP+b²(K-F)`. -/
noncomputable def b4K (a b : ℝ) : ℝ :=
  (additiveIncrement fSeriesModel a b - b * b4P a) / b ^ 2 + b4F b

/-- First divided difference `L=(φ(a+b)-φ(a))/b`. -/
noncomputable def b4L (a b : ℝ) : ℝ :=
  (phiSeriesModel (a + b) - phiSeriesModel a) / b

/-- Second cancellation coefficient `V=(2K-L)/b`; analytically it equals
`-∫₀¹ t(1-t) φ''(a+bt) dt` when the derivative chain is applied. -/
noncomputable def b4V (a b : ℝ) : ℝ := (2 * b4K a b - b4L a b) / b

/-- Exact finite-algebra identity underlying both archived small-b covers. -/
theorem auxiliaryIOnSeriesModel_div_b4_identity {a b : ℝ} (hb : b ≠ 0) :
    auxiliaryIOnSeriesModel a b / b ^ 4 =
      b4P a ^ 2 * b4Q b + b4P a * b4V a b +
        b4P a * b * b4Q b * b4L a b +
        (b4K a b - b4F b) ^ 2 +
        b4P a * b4F b * b * b4Omega b := by
  simp only [auxiliaryIOnSeriesModel, reciprocalTrigammaAuxiliaryI, additiveIncrement, b4P, b4F, b4Q, b4Omega, b4K, b4L, b4V]
  field_simp [hb]
  ring

/-- One leaf of a small-b `I/b⁴` certificate.  The first five fields lower-bound
nonnegative factors, `squareLower` bounds the square term, and `correctionLower`
bounds the only potentially negative term.  Unlike the archived margin-only
tree, `corner_margin_pos` is paired with analytic pointwise enclosure fields. -/
structure SmallB4ScalarLeaf (box : RationalBox) where
  pLower : ℚ
  qLower : ℚ
  vLower : ℚ
  bLower : ℚ
  lLower : ℚ
  squareLower : ℚ
  correctionLower : ℚ
  pLower_pos : 0 < pLower
  qLower_nonneg : 0 ≤ qLower
  vLower_nonneg : 0 ≤ vLower
  bLower_nonneg : 0 ≤ bLower
  lLower_nonneg : 0 ≤ lLower
  squareLower_nonneg : 0 ≤ squareLower
  corner_margin_pos :
    0 < (pLower : ℝ) ^ 2 * (qLower : ℝ) +
      (pLower : ℝ) * (vLower : ℝ) +
      (pLower : ℝ) * (bLower : ℝ) * (qLower : ℝ) * (lLower : ℝ) +
      (squareLower : ℝ) + (correctionLower : ℝ)
  p_lower_bound : ∀ a b : ℝ, InRationalBox box a b → 0 < b →
    (pLower : ℝ) ≤ b4P a
  q_lower_bound : ∀ a b : ℝ, InRationalBox box a b → 0 < b →
    (qLower : ℝ) ≤ b4Q b
  v_lower_bound : ∀ a b : ℝ, InRationalBox box a b → 0 < b →
    (vLower : ℝ) ≤ b4V a b
  b_lower_bound : ∀ a b : ℝ, InRationalBox box a b → 0 < b →
    (bLower : ℝ) ≤ b
  l_lower_bound : ∀ a b : ℝ, InRationalBox box a b → 0 < b →
    (lLower : ℝ) ≤ b4L a b
  square_lower_bound : ∀ a b : ℝ, InRationalBox box a b → 0 < b →
    (squareLower : ℝ) ≤ (b4K a b - b4F b) ^ 2
  correction_lower_bound : ∀ a b : ℝ, InRationalBox box a b → 0 < b →
    (correctionLower : ℝ) ≤ b4P a * b4F b * b * b4Omega b

/-- Soundness of a fully populated cancellation-free small-b leaf. -/
theorem SmallB4ScalarLeaf.positive
    {box : RationalBox} (cert : SmallB4ScalarLeaf box)
    {a b : ℝ} (hab : InRationalBox box a b) (hb : 0 < b) :
    0 < auxiliaryIOnSeriesModel a b := by
  let p₀ : ℝ := cert.pLower
  let q₀ : ℝ := cert.qLower
  let v₀ : ℝ := cert.vLower
  let b₀ : ℝ := cert.bLower
  let l₀ : ℝ := cert.lLower
  let s₀ : ℝ := cert.squareLower
  let c₀ : ℝ := cert.correctionLower
  have hp₀ : 0 < p₀ := by
    show (0 : ℝ) < ((cert.pLower : ℚ) : ℝ)
    exact_mod_cast cert.pLower_pos
  have hq₀ : 0 ≤ q₀ := by
    show (0 : ℝ) ≤ ((cert.qLower : ℚ) : ℝ)
    exact_mod_cast cert.qLower_nonneg
  have hv₀ : 0 ≤ v₀ := by
    show (0 : ℝ) ≤ ((cert.vLower : ℚ) : ℝ)
    exact_mod_cast cert.vLower_nonneg
  have hb₀ : 0 ≤ b₀ := by
    show (0 : ℝ) ≤ ((cert.bLower : ℚ) : ℝ)
    exact_mod_cast cert.bLower_nonneg
  have hl₀ : 0 ≤ l₀ := by
    show (0 : ℝ) ≤ ((cert.lLower : ℚ) : ℝ)
    exact_mod_cast cert.lLower_nonneg
  have hmargin : 0 < p₀ ^ 2 * q₀ + p₀ * v₀ + p₀ * b₀ * q₀ * l₀ + s₀ + c₀ := by
    show (0 : ℝ) < ((cert.pLower : ℚ) : ℝ) ^ 2 * ((cert.qLower : ℚ) : ℝ) +
      ((cert.pLower : ℚ) : ℝ) * ((cert.vLower : ℚ) : ℝ) +
      ((cert.pLower : ℚ) : ℝ) * ((cert.bLower : ℚ) : ℝ) *
        ((cert.qLower : ℚ) : ℝ) * ((cert.lLower : ℚ) : ℝ) +
      ((cert.squareLower : ℚ) : ℝ) + ((cert.correctionLower : ℚ) : ℝ)
    exact_mod_cast cert.corner_margin_pos
  have hp : p₀ ≤ b4P a := cert.p_lower_bound a b hab hb
  have hq : q₀ ≤ b4Q b := cert.q_lower_bound a b hab hb
  have hv : v₀ ≤ b4V a b := cert.v_lower_bound a b hab hb
  have hbLow : b₀ ≤ b := cert.b_lower_bound a b hab hb
  have hl : l₀ ≤ b4L a b := cert.l_lower_bound a b hab hb
  have hs : s₀ ≤ (b4K a b - b4F b) ^ 2 :=
    cert.square_lower_bound a b hab hb
  have hc : c₀ ≤ b4P a * b4F b * b * b4Omega b :=
    cert.correction_lower_bound a b hab hb
  have hpNonneg : 0 ≤ b4P a := le_trans (le_of_lt hp₀) hp
  have hqNonneg : 0 ≤ b4Q b := le_trans hq₀ hq
  have hbNonneg : 0 ≤ b := le_of_lt hb
  have hpSq : p₀ ^ 2 ≤ (b4P a) ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hp)
      (show 0 ≤ b4P a + p₀ by linarith)
    nlinarith [hprod]
  have hterm1 : p₀ ^ 2 * q₀ ≤ (b4P a) ^ 2 * b4Q b := by
    calc
      p₀ ^ 2 * q₀ ≤ (b4P a) ^ 2 * q₀ :=
        mul_le_mul_of_nonneg_right hpSq hq₀
      _ ≤ (b4P a) ^ 2 * b4Q b :=
        mul_le_mul_of_nonneg_left hq (sq_nonneg (b4P a))
  have hterm2 : p₀ * v₀ ≤ b4P a * b4V a b := by
    calc
      p₀ * v₀ ≤ b4P a * v₀ := mul_le_mul_of_nonneg_right hp hv₀
      _ ≤ b4P a * b4V a b := mul_le_mul_of_nonneg_left hv hpNonneg
  have hpb : p₀ * b₀ ≤ b4P a * b := by
    calc
      p₀ * b₀ ≤ b4P a * b₀ := mul_le_mul_of_nonneg_right hp hb₀
      _ ≤ b4P a * b := mul_le_mul_of_nonneg_left hbLow hpNonneg
  have hpbq : p₀ * b₀ * q₀ ≤ b4P a * b * b4Q b := by
    calc
      p₀ * b₀ * q₀ ≤ (b4P a * b) * q₀ := mul_le_mul_of_nonneg_right hpb hq₀
      _ ≤ (b4P a * b) * b4Q b := mul_le_mul_of_nonneg_left hq (mul_nonneg hpNonneg hbNonneg)
  have hterm3 : p₀ * b₀ * q₀ * l₀ ≤ b4P a * b * b4Q b * b4L a b := by
    calc
      p₀ * b₀ * q₀ * l₀ ≤ (b4P a * b * b4Q b) * l₀ :=
        mul_le_mul_of_nonneg_right hpbq hl₀
      _ ≤ (b4P a * b * b4Q b) * b4L a b :=
        mul_le_mul_of_nonneg_left hl
          (mul_nonneg (mul_nonneg hpNonneg hbNonneg) hqNonneg)
  have hterms :
      p₀ ^ 2 * q₀ + p₀ * v₀ + p₀ * b₀ * q₀ * l₀ + s₀ + c₀ ≤
        (b4P a) ^ 2 * b4Q b + b4P a * b4V a b +
          b4P a * b * b4Q b * b4L a b +
          (b4K a b - b4F b) ^ 2 +
          b4P a * b4F b * b * b4Omega b := by
    linarith [hterm1, hterm2, hterm3, hs, hc]
  have hscaled : 0 < auxiliaryIOnSeriesModel a b / b ^ 4 := by
    rw [auxiliaryIOnSeriesModel_div_b4_identity (ne_of_gt hb)]
    exact lt_of_lt_of_le hmargin hterms
  have hb4 : 0 < b ^ 4 := by positivity
  calc
    0 < (auxiliaryIOnSeriesModel a b / b ^ 4) * b ^ 4 := mul_pos hscaled hb4
    _ = auxiliaryIOnSeriesModel a b := by
      field_simp [ne_of_gt hb]

namespace ArchiveCertificateData.RationalBoxCutCover

/-- Every leaf of a small-b cover is supplied with an analytic component
certificate for the exact `I/b⁴` identity above. -/
def AllLeavesHaveSmallB4ScalarLeaf
    {xLo xHi yLo yHi : ℚ} :
    RationalBoxCutCover xLo xHi yLo yHi → Prop
  | .leaf xl xh yl yh =>
      Nonempty (SmallB4ScalarLeaf
        ({ xLo := xl, xHi := xh, yLo := yl, yHi := yh } : RationalBox))
  | .splitXAt _ left right =>
      AllLeavesHaveSmallB4ScalarLeaf left ∧ AllLeavesHaveSmallB4ScalarLeaf right
  | .splitYAt _ lower upper =>
      AllLeavesHaveSmallB4ScalarLeaf lower ∧ AllLeavesHaveSmallB4ScalarLeaf upper

/-- Compose every component-certified leaf over the rational cut tree. -/
theorem positive_at_of_small_b4_scaled_leaves
    {xLo xHi yLo yHi : ℚ}
    (tree : RationalBoxCutCover xLo xHi yLo yHi)
    (hcert : AllLeavesHaveSmallB4ScalarLeaf tree)
    {a b : ℝ} (hcovered : RationalBoxCutCover.CoversPoint tree a b)
    (hb : 0 < b) :
    0 < auxiliaryIOnSeriesModel a b := by
  induction tree with
  | leaf xl xh yl yh =>
      rcases hcert with ⟨cert⟩
      rcases hcovered with ⟨hxl, hxh, hyl, hyh⟩
      exact cert.positive ⟨hxl, hxh, hyl, hyh⟩ hb
  | @splitXAt xLo xHi yLo yHi cut left right ihLeft ihRight =>
      rcases hcert with ⟨hleft, hright⟩
      rcases hcovered with hleftCover | hrightCover
      · exact ihLeft hleft hleftCover
      · exact ihRight hright hrightCover
  | @splitYAt xLo xHi yLo yHi cut lower upper ihLower ihUpper =>
      rcases hcert with ⟨hlower, hupper⟩
      rcases hcovered with hlowerCover | hupperCover
      · exact ihLower hlower hlowerCover
      · exact ihUpper hupper hupperCover

end ArchiveCertificateData.RationalBoxCutCover

/-- The 0<b≤1/20 archive tree proves the low small-b strip once all component
bounds on its terminal boxes are supplied. -/
theorem auxiliaryI_positive_on_b4_corrected_from_leaf_certificates
    (hcert : ArchiveCertificateData.RationalBoxCutCover.AllLeavesHaveSmallB4ScalarLeaf
      ArchiveCertificateData.auxiliaryIB4CorrectedCover) :
    ∀ a b : ℝ, (1 : ℝ) / 10 ≤ a → a ≤ 100 → 0 < b →
      b ≤ (1 : ℝ) / 20 → 0 < auxiliaryIOnSeriesModel a b := by
  intro a b haLo haHi hb hbHi
  have hcovered := ArchiveCertificateData.auxiliaryIB4CorrectedCover_covers_root
    a b (by norm_num; exact haLo) (by norm_num; exact haHi)
      (by linarith : (0 : ℝ) ≤ b) (by norm_num; exact hbHi)
  exact ArchiveCertificateData.RationalBoxCutCover.positive_at_of_small_b4_scaled_leaves
    ArchiveCertificateData.auxiliaryIB4CorrectedCover hcert hcovered hb

/-- The 1/20≤b≤1/10 archive tree proves the upper small-b strip once all
component bounds on its terminal boxes are supplied. -/
theorem auxiliaryI_positive_on_b4_pairing_from_leaf_certificates
    (hcert : ArchiveCertificateData.RationalBoxCutCover.AllLeavesHaveSmallB4ScalarLeaf
      ArchiveCertificateData.auxiliaryIB4PairingCover) :
    ∀ a b : ℝ, (1 : ℝ) / 10 ≤ a → a ≤ 100 →
      (1 : ℝ) / 20 ≤ b → b ≤ (1 : ℝ) / 10 →
      0 < auxiliaryIOnSeriesModel a b := by
  intro a b haLo haHi hbLo hbHi
  have hb : 0 < b := by linarith
  have hcovered := ArchiveCertificateData.auxiliaryIB4PairingCover_covers_root
    a b (by norm_num; exact haLo) (by norm_num; exact haHi)
      (by norm_num; exact hbLo) (by norm_num; exact hbHi)
  exact ArchiveCertificateData.RationalBoxCutCover.positive_at_of_small_b4_scaled_leaves
    ArchiveCertificateData.auxiliaryIB4PairingCover hcert hcovered hb

end CurvatureFormalization

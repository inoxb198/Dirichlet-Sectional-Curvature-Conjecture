import CurvatureFormalization.SeriesCertificateBridge
import CurvatureFormalization.PhiPrimeIntervalEnclosureV22
import CurvatureFormalization.PhiMonotonicity

/-!
# End-to-end soundness for reciprocal-series scalar leaves

This layer bridges a rational rectangular leaf to the *actual* convergent
series model.  All analytic bounds on `S₂`, `S₃`, `f=1/S₂`, and
`φ=2S₃/S₂²` are derived from `SeriesModel.series_model_EM_enclosure_on_interval`,
so the signed Euler–Maclaurin tail endpoints match the rational certificate evaluator.
The only leaf-specific data are rational corner constants, a positive rational
margin, and exact rational comparisons against those derived endpoint bounds.
Thus no endpoint estimate for an infinite series is accepted without a proof.

The endpoint schema here uses the signed Euler--Maclaurin enclosures actually
used by the rational archive.  The row data still have to pass the exact Lean
replay, but the rational and real endpoint formulas are deliberately aligned.
-/

namespace CurvatureFormalization

open BetaCurvature

/-- Lower Euler--Maclaurin endpoint enclosure for `f=1/S₂`. -/
def seriesFLower (x₀ : ℝ) (N₂ : ℕ) : ℝ :=
  1 / squareSeriesEMUpperAt x₀ N₂

/-- Upper Euler--Maclaurin endpoint enclosure for `f=1/S₂`. -/
def seriesFUpper (x₁ : ℝ) (N₂ : ℕ) : ℝ :=
  1 / squareSeriesEMLowerAt x₁ N₂

/-- Lower Euler--Maclaurin interval enclosure for `φ=2S₃/S₂²`.
The numerator is bounded at the upper endpoint and the denominator at the
lower endpoint in the direction required for a lower bound. -/
def seriesPhiLower (x₀ x₁ : ℝ) (N₂ N₃ : ℕ) : ℝ :=
  2 * cubeSeriesEMLowerAt x₁ N₃ / (squareSeriesEMUpperAt x₀ N₂) ^ 2

/-- Upper Euler--Maclaurin interval enclosure for `φ=2S₃/S₂²`.
The numerator is bounded at the lower endpoint and the denominator at the
upper endpoint in the direction required for an upper bound. -/
def seriesPhiUpper (x₀ x₁ : ℝ) (N₂ N₃ : ℕ) : ℝ :=
  2 * cubeSeriesEMUpperAt x₀ N₃ / (squareSeriesEMLowerAt x₁ N₂) ^ 2

/-- The proven endpoint bounds for `f` on an interval. -/
theorem fSeriesModel_interval_bounds
    {x₀ x x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁)
    (N₂ N₃ : ℕ) (hN₂ : 0 < N₂) (hN₃ : 0 < N₃) :
    seriesFLower x₀ N₂ ≤ fSeriesModel x ∧
      fSeriesModel x ≤ seriesFUpper x₁ N₂ := by
  rcases series_model_EM_enclosure_on_interval hx₀ hx₀x hxx₁ N₂ N₃ hN₂ hN₃ with
    ⟨_, _, _, _, hfLo, hfHi, _, _⟩
  exact ⟨by simpa [seriesFLower] using hfLo,
    by simpa [seriesFUpper] using hfHi⟩

/-- The proven endpoint bounds for `φ` on an interval. -/
theorem phiSeriesModel_interval_bounds
    {x₀ x x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁)
    (N₂ N₃ : ℕ) (hN₂ : 0 < N₂) (hN₃ : 0 < N₃) :
    seriesPhiLower x₀ x₁ N₂ N₃ ≤ phiSeriesModel x ∧
      phiSeriesModel x ≤ seriesPhiUpper x₀ x₁ N₂ N₃ := by
  rcases series_model_EM_enclosure_on_interval hx₀ hx₀x hxx₁ N₂ N₃ hN₂ hN₃ with
    ⟨_, _, _, _, _, _, hphiLo, hphiHi⟩
  exact ⟨by simpa [seriesPhiLower] using hphiLo,
    by simpa [seriesPhiUpper] using hphiHi⟩

/-- Lower bound for the additive increment over a rational box. -/
def seriesBoxDeltaLower (box : RationalBox) (N₂ : ℕ) : ℝ :=
  seriesFLower ((box.xLo : ℝ) + (box.yLo : ℝ)) N₂
    - seriesFUpper (box.xLo : ℝ) N₂
    - seriesFUpper (box.yLo : ℝ) N₂

/-- Upper bound for `φ(a)` over the `x` interval of a box. -/
def seriesBoxPhiUpper (box : RationalBox) (N₂ N₃ : ℕ) : ℝ :=
  seriesPhiUpper (box.xHi : ℝ) (box.xHi : ℝ) N₂ N₃

/-- Upper bound for `f(b)` over the `y` interval of a box. -/
def seriesBoxFUpper (box : RationalBox) (N₂ : ℕ) : ℝ :=
  seriesFUpper (box.yHi : ℝ) N₂

/-- Upper bound for `φ(a+b)-φ(b)` over a rational box. -/
def seriesBoxGapUpper (box : RationalBox) (N₂ N₃ : ℕ) : ℝ :=
  seriesPhiUpper ((box.xHi : ℝ) + (box.yHi : ℝ))
      ((box.xHi : ℝ) + (box.yHi : ℝ)) N₂ N₃
    - seriesPhiLower (box.yLo : ℝ) (box.yLo : ℝ) N₂ N₃

/--
A scalar leaf whose endpoint constants are rational.  The four comparison
fields compare those constants with bounds *computed from finite reciprocal
power sums plus proved Euler--Maclaurin tail enclosures*.  They are therefore exact-arithmetic
obligations, rather than assumptions about values of infinite series.
-/
structure SeriesScalarPositivityLeaf (box : RationalBox) where
  N₂ : ℕ
  N₃ : ℕ
  N₂_pos : 0 < N₂
  N₃_pos : 0 < N₃
  x_order : box.xLo ≤ box.xHi
  y_order : box.yLo ≤ box.yHi
  x_lo_pos : 0 < box.xLo
  y_lo_pos : 0 < box.yLo
  deltaLower : ℚ
  phiUpper : ℚ
  fUpper : ℚ
  gapUpper : ℚ
  deltaLower_pos : 0 < deltaLower
  phiUpper_nonneg : 0 ≤ phiUpper
  fUpper_nonneg : 0 ≤ fUpper
  corner_margin_pos :
    0 < (deltaLower : ℝ) ^ 2 - (phiUpper : ℝ) * (fUpper : ℝ) *
      max (gapUpper : ℝ) 0
  delta_corner_bound :
    (deltaLower : ℝ) ≤ seriesBoxDeltaLower box N₂
  phi_corner_bound :
    seriesBoxPhiUpper box N₂ N₃ ≤ (phiUpper : ℝ)
  f_corner_bound :
    seriesBoxFUpper box N₂ ≤ (fUpper : ℝ)
  gap_corner_bound :
    seriesBoxGapUpper box N₂ N₃ ≤ (gapUpper : ℝ)

/--
Soundness of the scalar leaf.  The proof derives the actual interval bounds for
`f` and `φ`, then uses the rational corner margin to prove the target
`I(a,b)>0` for every real point in the box. The additive increment is bounded
from below at the lower-left corner and transported to the box by the proven
monotonicity of `Δ`. The upper bound for `φ` and the signed gap use the proven
monotonicity of `φ`. The `max gapUpper 0` term handles either sign of the gap.
-/
theorem SeriesScalarPositivityLeaf.positive
    {box : RationalBox} (cert : SeriesScalarPositivityLeaf box) :
    ∀ a b : ℝ, InRationalBox box a b →
      0 < auxiliaryIOnSeriesModel a b := by
  intro a b hab
  rcases hab with ⟨haLo, haHi, hbLo, hbHi⟩
  have hx₀ : 0 < (box.xLo : ℝ) := by exact_mod_cast cert.x_lo_pos
  have hy₀ : 0 < (box.yLo : ℝ) := by exact_mod_cast cert.y_lo_pos
  have hxord : (box.xLo : ℝ) ≤ (box.xHi : ℝ) := by exact_mod_cast cert.x_order
  have hyord : (box.yLo : ℝ) ≤ (box.yHi : ℝ) := by exact_mod_cast cert.y_order
  have habLo : (box.xLo : ℝ) + (box.yLo : ℝ) ≤ a + b := add_le_add haLo hbLo
  have habHi : a + b ≤ (box.xHi : ℝ) + (box.yHi : ℝ) := add_le_add haHi hbHi
  have hsumLo : 0 < (box.xLo : ℝ) + (box.yLo : ℝ) := add_pos hx₀ hy₀
  have hfb := fSeriesModel_interval_bounds hy₀ hbLo hbHi cert.N₂ cert.N₃
    cert.N₂_pos cert.N₃_pos
  have hsumAtLo := fSeriesModel_interval_bounds hsumLo le_rfl le_rfl
    cert.N₂ cert.N₃ cert.N₂_pos cert.N₃_pos
  have hfaAtLo := fSeriesModel_interval_bounds hx₀ le_rfl le_rfl
    cert.N₂ cert.N₃ cert.N₂_pos cert.N₃_pos
  have hfbAtLo := fSeriesModel_interval_bounds hy₀ le_rfl le_rfl
    cert.N₂ cert.N₃ cert.N₂_pos cert.N₃_pos
  have hdeltaAtLo : (cert.deltaLower : ℝ) ≤
      additiveIncrement fSeriesModel (box.xLo : ℝ) (box.yLo : ℝ) := by
    have hcorner := cert.delta_corner_bound
    unfold seriesBoxDeltaLower at hcorner
    dsimp [additiveIncrement]
    linarith [hsumAtLo.1, hfaAtLo.2, hfbAtLo.2]
  have hdeltaMonoA := BetaCurvature.additiveIncrement_mono_left
    hx₀ haLo hy₀
  have hdeltaMonoB := BetaCurvature.additiveIncrement_mono_right
    (lt_of_lt_of_le hx₀ haLo) hy₀ hbLo
  have hdeltaLower : (cert.deltaLower : ℝ) ≤
      additiveIncrement fSeriesModel a b := by
    exact le_trans hdeltaAtLo (le_trans hdeltaMonoA hdeltaMonoB)
  have hxHiPos : 0 < (box.xHi : ℝ) := lt_of_lt_of_le hx₀ hxord
  have hphiAtHi := phiSeriesModel_interval_bounds hxHiPos le_rfl le_rfl
    cert.N₂ cert.N₃ cert.N₂_pos cert.N₃_pos
  have hphiMono := BetaCurvature.phiSeriesModel_le_of_le_positive
    (lt_of_lt_of_le hx₀ haLo) hxHiPos haHi
  have hphiUpper : phiSeriesModel a ≤ (cert.phiUpper : ℝ) := by
    calc
      phiSeriesModel a ≤ phiSeriesModel (box.xHi : ℝ) := hphiMono
      _ ≤ seriesPhiUpper (box.xHi : ℝ) (box.xHi : ℝ) cert.N₂ cert.N₃ := hphiAtHi.2
      _ = seriesBoxPhiUpper box cert.N₂ cert.N₃ := by
        simp [seriesBoxPhiUpper]
      _ ≤ (cert.phiUpper : ℝ) := cert.phi_corner_bound
  have hfUpper : fSeriesModel b ≤ (cert.fUpper : ℝ) := by
    have hcorner := cert.f_corner_bound
    unfold seriesBoxFUpper seriesFUpper at hcorner
    exact le_trans hfb.2 hcorner
  have hyHiPos : 0 < (box.yHi : ℝ) := lt_of_lt_of_le hy₀ hyord
  have hsumHiPos : 0 < (box.xHi : ℝ) + (box.yHi : ℝ) := add_pos hxHiPos hyHiPos
  have hsumAtHi := phiSeriesModel_interval_bounds hsumHiPos le_rfl le_rfl
    cert.N₂ cert.N₃ cert.N₂_pos cert.N₃_pos
  have hsumHiLe : a + b ≤ (box.xHi : ℝ) + (box.yHi : ℝ) := add_le_add haHi hbHi
  have hsumMono := BetaCurvature.phiSeriesModel_le_of_le_positive
    (add_pos (lt_of_lt_of_le hx₀ haLo) (lt_of_lt_of_le hy₀ hbLo)) hsumHiPos hsumHiLe
  have hyLoPos : 0 < (box.yLo : ℝ) := hy₀
  have hphiAtYLo := phiSeriesModel_interval_bounds hyLoPos le_rfl le_rfl
    cert.N₂ cert.N₃ cert.N₂_pos cert.N₃_pos
  have hbLoMono := BetaCurvature.phiSeriesModel_le_of_le_positive
    hyLoPos (lt_of_lt_of_le hy₀ hbLo) hbLo
  have hgapUpper : phiSeriesModel (a + b) - phiSeriesModel b ≤
      (cert.gapUpper : ℝ) := by
    calc
      phiSeriesModel (a + b) - phiSeriesModel b ≤
          seriesPhiUpper ((box.xHi : ℝ) + (box.yHi : ℝ))
            ((box.xHi : ℝ) + (box.yHi : ℝ)) cert.N₂ cert.N₃ -
            seriesPhiLower (box.yLo : ℝ) (box.yLo : ℝ) cert.N₂ cert.N₃ := by
              have hlow : seriesPhiLower (box.yLo : ℝ) (box.yLo : ℝ)
                  cert.N₂ cert.N₃ ≤ phiSeriesModel b :=
                le_trans hphiAtYLo.1 hbLoMono
              have hsumUpper : phiSeriesModel (a + b) ≤
                  seriesPhiUpper ((box.xHi : ℝ) + (box.yHi : ℝ))
                    ((box.xHi : ℝ) + (box.yHi : ℝ)) cert.N₂ cert.N₃ :=
                le_trans hsumMono hsumAtHi.2
              linarith
      _ = seriesBoxGapUpper box cert.N₂ cert.N₃ := by
            simp [seriesBoxGapUpper]
      _ ≤ (cert.gapUpper : ℝ) := cert.gap_corner_bound
  have hdeltaPos : 0 < additiveIncrement fSeriesModel a b :=
    lt_of_lt_of_le (by exact_mod_cast cert.deltaLower_pos) hdeltaLower
  have hdeltaSq : (cert.deltaLower : ℝ) ^ 2 ≤
      (additiveIncrement fSeriesModel a b) ^ 2 := by
    have hdiff : 0 ≤ additiveIncrement fSeriesModel a b - (cert.deltaLower : ℝ) :=
      sub_nonneg.mpr hdeltaLower
    have hsum : 0 ≤ additiveIncrement fSeriesModel a b + (cert.deltaLower : ℝ) := by
      have hDpos : 0 < (cert.deltaLower : ℝ) := by exact_mod_cast cert.deltaLower_pos
      linarith [hdeltaPos, hDpos]
    have hmul := mul_nonneg hdiff hsum
    nlinarith [hmul]
  have hphiNonneg : 0 ≤ phiSeriesModel a := le_of_lt (phiSeriesModel_pos (lt_of_lt_of_le hx₀ haLo))
  have hfNonneg : 0 ≤ fSeriesModel b := le_of_lt (fSeriesModel_pos (lt_of_lt_of_le hy₀ hbLo))
  have hPnonneg : 0 ≤ (cert.phiUpper : ℝ) := by exact_mod_cast cert.phiUpper_nonneg
  have hFnonneg : 0 ≤ (cert.fUpper : ℝ) := by exact_mod_cast cert.fUpper_nonneg
  have hPF : phiSeriesModel a * fSeriesModel b ≤
      (cert.phiUpper : ℝ) * (cert.fUpper : ℝ) := by
    calc
      phiSeriesModel a * fSeriesModel b ≤
          (cert.phiUpper : ℝ) * fSeriesModel b :=
        mul_le_mul_of_nonneg_right hphiUpper hfNonneg
      _ ≤ (cert.phiUpper : ℝ) * (cert.fUpper : ℝ) :=
        mul_le_mul_of_nonneg_left hfUpper hPnonneg
  have hGapEff : phiSeriesModel (a + b) - phiSeriesModel b ≤
      max (cert.gapUpper : ℝ) 0 := le_trans hgapUpper (le_max_left _ _)
  have hProductNonneg : 0 ≤ phiSeriesModel a * fSeriesModel b :=
    mul_nonneg (le_of_lt (phiSeriesModel_pos (lt_of_lt_of_le hx₀ haLo)))
      (le_of_lt (fSeriesModel_pos (lt_of_lt_of_le hy₀ hbLo)))
  have hterm : phiSeriesModel a * fSeriesModel b *
      (phiSeriesModel (a + b) - phiSeriesModel b) ≤
      (cert.phiUpper : ℝ) * (cert.fUpper : ℝ) * max (cert.gapUpper : ℝ) 0 := by
    calc
      phiSeriesModel a * fSeriesModel b *
          (phiSeriesModel (a + b) - phiSeriesModel b) ≤
        phiSeriesModel a * fSeriesModel b * max (cert.gapUpper : ℝ) 0 :=
          mul_le_mul_of_nonneg_left hGapEff hProductNonneg
      _ ≤ (cert.phiUpper : ℝ) * (cert.fUpper : ℝ) * max (cert.gapUpper : ℝ) 0 :=
        mul_le_mul_of_nonneg_right hPF (le_max_right _ _)
  have hmargin : 0 < (cert.deltaLower : ℝ) ^ 2 -
      (cert.phiUpper : ℝ) * (cert.fUpper : ℝ) * max (cert.gapUpper : ℝ) 0 := by
    exact_mod_cast cert.corner_margin_pos
  unfold auxiliaryIOnSeriesModel reciprocalTrigammaAuxiliaryI
  nlinarith [hdeltaSq, hterm, hmargin]


/--
If a recursive rational cover is supplied with a `SeriesScalarPositivityLeaf`
for every terminal box, the actual series-defined auxiliary inequality holds
throughout the root box.  This is the precise theorem that archived leaf data
must instantiate after their rational corner bounds are replayed.
-/
theorem series_model_positive_on_series_cover
    {root : RationalBox} (tree : SplitCover root)
    (hcert : AllLeavesSatisfy tree
      (fun leaf => Nonempty (SeriesScalarPositivityLeaf leaf))) :
    ∀ a b : ℝ, InRationalBox root a b → 0 < auxiliaryIOnSeriesModel a b := by
  have hconverted : AllLeavesSatisfy tree
      (fun leaf => ∀ a b : ℝ, InRationalBox leaf a b →
        0 < auxiliaryIOnSeriesModel a b) := by
    apply AllLeavesSatisfy_mono tree
    · intro leaf hleaf
      rcases hleaf with ⟨cert⟩
      exact cert.positive
    · exact hcert
  exact positive_on_split_cover tree auxiliaryIOnSeriesModel hconverted

end CurvatureFormalization

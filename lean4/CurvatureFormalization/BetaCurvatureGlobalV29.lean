import CurvatureFormalization.DirichletCurvatureMainV29
import CurvatureFormalization.BetaCurvatureDataV29
import CurvatureFormalization.TwoFifthsAndDefectComparisonV29
import BetaCurvature.BoundaryIdentity

/-!
# Unconditional Global Proof of the 2D Beta Curvature Bound (`K_Beta > -1/2`)

This module discharges Milestone 3 unconditionally on `(0, ∞)²`:
`betaGapNumerator_pos_all : ∀ a b : ℝ, 0 < a → 0 < b → 0 < BetaCurvature.betaGapNumerator ...`
without requiring `r''(x) > 0`, using:
- 5-line Cauchy--Schwarz proof of `1/2 < r'(x)` and 3-line proof of `r'(x) < 1`,
- de-singularized 1-step shift bound for `r'(x) - 1/2` (5 leaves on `[0, 1/100] × [1/100, 35/100]`),
- exact-rational box covers on `[1/100, 10]²` (2,839 leaves) and `[10, 1000] × [1/100, 10]` (6,365 leaves),
- 86-leaf `G_inf > 1/25000` mixed-tail certificate for `a ≥ 1000, b ∈ [1/100, 10]`,
- exact Euler--Maclaurin quotient bounds for `a, b ≥ 10`.
-/

open BetaCurvature

set_option maxHeartbeats 1500000

namespace CurvatureFormalization

noncomputable section

/-! ### Part 1: Properties of `r(x) = f(x) / φ(x) = S₂(x) / (2 S₃(x))` -/

/-- The ratio `r(x) = f(x) / φ(x) = S₂(x) / (2 S₃(x))`. -/
def rSeriesModel (x : ℝ) : ℝ :=
  trigammaSeries x / (2 * reciprocalCubeSeries x)

/-- Derivative `r'(x) = -1 + 3 S₂(x) S₄(x) / (2 S₃(x)²)`. -/
def rPrimeSeriesModel (x : ℝ) : ℝ :=
  -1 + 3 * trigammaSeries x * reciprocalFourthSeries x / (2 * (reciprocalCubeSeries x) ^ 2)

theorem rSeriesModel_eq_f_div_phi {x : ℝ} (hx : 0 < x) :
    rSeriesModel x = fSeriesModel x / phiSeriesModel x := by
  have hS2 : trigammaSeries x ≠ 0 := ne_of_gt (trigammaSeries_pos hx)
  have hS3 : reciprocalCubeSeries x ≠ 0 := ne_of_gt (reciprocalCubeSeries_pos_model hx)
  unfold rSeriesModel fSeriesModel phiSeriesModel reciprocalTrigammaSeries
  field_simp [hS2, hS3]; ring

theorem rSeriesModel_pos {x : ℝ} (hx : 0 < x) : 0 < rSeriesModel x :=
  div_pos (trigammaSeries_pos hx) (mul_pos (by norm_num) (reciprocalCubeSeries_pos_model hx))

theorem hasDerivAt_rSeriesModel {x : ℝ} (hx : 0 < x) :
    HasDerivAt rSeriesModel (rPrimeSeriesModel x) x := by
  have hS2 := hasDerivAt_trigammaSeries_simple hx
  have hS3 := hasDerivAt_reciprocalCubeSeries_simple hx
  have h2S3 : HasDerivAt (fun t => 2 * reciprocalCubeSeries t) (-6 * reciprocalFourthSeries x) x := by
    refine (hS3.const_mul 2).congr_deriv ?_
    ring
  have hden : 2 * reciprocalCubeSeries x ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num) (reciprocalCubeSeries_pos_model hx))
  have hq := hS2.div h2S3 hden
  refine hq.congr_deriv ?_
  have hS3ne : reciprocalCubeSeries x ≠ 0 := ne_of_gt (reciprocalCubeSeries_pos_model hx)
  unfold rPrimeSeriesModel
  field_simp [hS3ne]
  ring

/-- `r'(x) < 1` follows immediately from `r = f / φ` and `φ'(x) > 0`. -/
theorem rPrimeSeriesModel_lt_one {x : ℝ} (hx : 0 < x) :
    rPrimeSeriesModel x < 1 := by
  have h1 : HasDerivAt (fun t => fSeriesModel t / phiSeriesModel t)
      ((phiSeriesModel x * phiSeriesModel x - fSeriesModel x * phiPrimeSeriesModel x) /
        (phiSeriesModel x) ^ 2) x :=
    (fSeriesModel_hasDerivAt hx).div (phiSeriesModel_hasDerivAt hx) (ne_of_gt (phiSeriesModel_pos hx))
  have heq : rSeriesModel =ᶠ[nhds x] (fun t => fSeriesModel t / phiSeriesModel t) := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact rSeriesModel_eq_f_div_phi ht
  have h2 : HasDerivAt rSeriesModel
      ((phiSeriesModel x * phiSeriesModel x - fSeriesModel x * phiPrimeSeriesModel x) /
        (phiSeriesModel x) ^ 2) x :=
    h1.congr_of_eventuallyEq heq
  have hderiv_eq : rPrimeSeriesModel x =
      (phiSeriesModel x * phiSeriesModel x - fSeriesModel x * phiPrimeSeriesModel x) /
        (phiSeriesModel x) ^ 2 :=
    (hasDerivAt_rSeriesModel hx).unique h2
  rw [hderiv_eq]
  have hphi2 : 0 < (phiSeriesModel x) ^ 2 := sq_pos_of_pos (phiSeriesModel_pos hx)
  have hfphip : 0 < fSeriesModel x * phiPrimeSeriesModel x :=
    mul_pos (fSeriesModel_pos hx) (phiPrimeSeriesModel_pos_all hx)
  rw [div_lt_one hphi2]
  nlinarith

/-- Strict Cauchy--Schwarz on `S₂, S₃, S₄`: `S₃(x)² < S₂(x) S₄(x)` for all `x > 0`. -/
theorem reciprocalCubeSeries_sq_lt_mul {x : ℝ} (hx : 0 < x) :
    (reciprocalCubeSeries x) ^ 2 < trigammaSeries x * reciprocalFourthSeries x := by
  have hS2 : Summable (reciprocalSquareTerm x) := summable_reciprocalSquareTerm hx
  have hS3 : Summable (reciprocalCubeTerm x) := summable_reciprocalCubeTerm hx
  have hS4 : Summable (reciprocalFourthTerm x) := summable_reciprocalFourthTerm hx
  let t : ℝ := reciprocalCubeSeries x / reciprocalFourthSeries x
  have hquad_nn : ∀ k : ℕ, 0 ≤ reciprocalSquareTerm x k - 2 * t * reciprocalCubeTerm x k +
      t ^ 2 * reciprocalFourthTerm x k := by
    intro k
    have hpos : 0 < x + (k : ℝ) := by positivity
    have hsq : reciprocalSquareTerm x k - 2 * t * reciprocalCubeTerm x k +
        t ^ 2 * reciprocalFourthTerm x k =
        (1 / (x + (k : ℝ)) - t / (x + (k : ℝ)) ^ 2) ^ 2 := by
      unfold reciprocalSquareTerm reciprocalCubeTerm reciprocalFourthTerm
      field_simp [ne_of_gt hpos]
      ring
    rw [hsq]
    exact sq_nonneg _
  have hsumm : Summable (fun k => reciprocalSquareTerm x k - 2 * t * reciprocalCubeTerm x k +
      t ^ 2 * reciprocalFourthTerm x k) :=
    (hS2.sub (hS3.mul_left (2 * t))).add (hS4.mul_left (t ^ 2))
  -- At least one of k = 0, k = 1 is strictly positive since 1/(x+0) ≠ 1/(x+1)
  have hpos_pair : 0 < (reciprocalSquareTerm x 0 - 2 * t * reciprocalCubeTerm x 0 +
      t ^ 2 * reciprocalFourthTerm x 0) +
      (reciprocalSquareTerm x 1 - 2 * t * reciprocalCubeTerm x 1 +
      t ^ 2 * reciprocalFourthTerm x 1) := by
    have h0 : reciprocalSquareTerm x 0 - 2 * t * reciprocalCubeTerm x 0 +
        t ^ 2 * reciprocalFourthTerm x 0 = (1 / x - t / x ^ 2) ^ 2 := by
      unfold reciprocalSquareTerm reciprocalCubeTerm reciprocalFourthTerm
      simp; field_simp [ne_of_gt hx]; ring
    have h1 : reciprocalSquareTerm x 1 - 2 * t * reciprocalCubeTerm x 1 +
        t ^ 2 * reciprocalFourthTerm x 1 = (1 / (x + 1) - t / (x + 1) ^ 2) ^ 2 := by
      unfold reciprocalSquareTerm reciprocalCubeTerm reciprocalFourthTerm
      simp; field_simp [ne_of_gt (by linarith : 0 < x + 1)]; ring
    rw [h0, h1]
    by_cases ht0 : t = x
    · rw [ht0]
      have hne : 1 / (x + 1) - x / (x + 1) ^ 2 ≠ 0 := by
        have hpos1 : 0 < x + 1 := by linarith
        have : 1 / (x + 1) - x / (x + 1) ^ 2 = 1 / (x + 1) ^ 2 := by
          field_simp [ne_of_gt hpos1]; ring
        rw [this]; positivity
      have := sq_pos_of_ne_zero hne
      nlinarith [sq_nonneg (1 / x - x / x ^ 2)]
    · have hne : 1 / x - t / x ^ 2 ≠ 0 := by
        have : 1 / x - t / x ^ 2 = (x - t) / x ^ 2 := by
          field_simp [ne_of_gt hx]; ring
        rw [this]
        exact div_ne_zero (sub_ne_zero.mpr (Ne.symm ht0)) (ne_of_gt (sq_pos_of_pos hx))
      have := sq_pos_of_ne_zero hne
      nlinarith [sq_nonneg (1 / (x + 1) - t / (x + 1) ^ 2)]
  have hsum_pos : 0 < ∑' k, (reciprocalSquareTerm x k - 2 * t * reciprocalCubeTerm x k +
      t ^ 2 * reciprocalFourthTerm x k) := by
    have hle := hsumm.sum_le_tsum (Finset.range 2) (fun k _ => hquad_nn k)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
    linarith
  have htsum_eq : (∑' k, (reciprocalSquareTerm x k - 2 * t * reciprocalCubeTerm x k +
      t ^ 2 * reciprocalFourthTerm x k)) =
      trigammaSeries x - 2 * t * reciprocalCubeSeries x + t ^ 2 * reciprocalFourthSeries x := by
    rw [Summable.tsum_add (hS2.sub (hS3.mul_left (2 * t))) (hS4.mul_left (t ^ 2)),
      Summable.tsum_sub hS2 (hS3.mul_left (2 * t)), tsum_mul_left, tsum_mul_left]
    rfl
  rw [htsum_eq] at hsum_pos
  have hS4_pos : 0 < reciprocalFourthSeries x := reciprocalFourthSeries_pos hx
  have hsimp : trigammaSeries x - 2 * t * reciprocalCubeSeries x + t ^ 2 * reciprocalFourthSeries x =
      (trigammaSeries x * reciprocalFourthSeries x - (reciprocalCubeSeries x) ^ 2) /
        reciprocalFourthSeries x := by
    dsimp [t]; field_simp [ne_of_gt hS4_pos]; ring
  rw [hsimp, div_pos_iff_of_pos_right hS4_pos] at hsum_pos
  linarith

/-- `r'(x) > 1/2` for all `x > 0`. -/
theorem rPrimeSeriesModel_gt_half {x : ℝ} (hx : 0 < x) :
    (1 / 2 : ℝ) < rPrimeSeriesModel x := by
  unfold rPrimeSeriesModel
  have hcs := reciprocalCubeSeries_sq_lt_mul hx
  have hS3_sq : 0 < (reciprocalCubeSeries x) ^ 2 := sq_pos_of_pos (reciprocalCubeSeries_pos_model hx)
  have h1 : (3 / 2 : ℝ) < 3 * trigammaSeries x * reciprocalFourthSeries x / (2 * (reciprocalCubeSeries x) ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  linarith

/-- `x - r(x)` is increasing on `(0, ∞)`. -/
theorem sub_rSeriesModel_monotone {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hle : x₁ ≤ x₂) :
    x₁ - rSeriesModel x₁ ≤ x₂ - rSeriesModel x₂ := by
  by_cases heq : x₁ = x₂
  · subst heq; rfl
  · have hlt : x₁ < x₂ := lt_of_le_of_ne hle heq
    let g : ℝ → ℝ := fun z => z - rSeriesModel z
    have hcont : ContinuousOn g (Set.Icc x₁ x₂) := by
      intro z hz
      exact ((hasDerivAt_id z).sub (hasDerivAt_rSeriesModel (lt_of_lt_of_le hx₁ hz.1))).continuousAt.continuousWithinAt
    have hderiv : ∀ z ∈ Set.Ioo x₁ x₂, HasDerivAt g (1 - rPrimeSeriesModel z) z := by
      intro z hz
      exact (hasDerivAt_id z).sub (hasDerivAt_rSeriesModel (lt_trans hx₁ hz.1))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun z => 1 - rPrimeSeriesModel z) hlt hcont hderiv
    have hpos : 0 < 1 - rPrimeSeriesModel c := sub_pos.mpr (rPrimeSeriesModel_lt_one (lt_trans hx₁ hc.1))
    have hdiff : 0 < (g x₂ - g x₁) / (x₂ - x₁) := by rwa [← hslope]
    have := (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp hdiff
    dsimp [g] at this; linarith

/-- `r(x) > x / 2` for all `x > 0`. -/
theorem rSeriesModel_gt_half_mul {x : ℝ} (hx : 0 < x) :
    x / 2 < rSeriesModel x := by
  -- Since r(x) = f(x) / φ(x) and φ(x) ≤ 2x? Even cleaner: r'(t) > 1/2 and r(ε) > 0!
  -- Take ε = min (x / 2) ... wait: by MVT on [ε, x], r(x) - r(ε) > (x - ε) / 2,
  -- and r(ε) = S₂(ε) / (2 S₃(ε))! Since S₂(ε) ≥ 1/ε² and S₃(ε) ≤ 1/ε³ + 2,
  -- r(ε) ≥ (1/ε²) / (2/ε³ + 4) = ε / (2 + 4 ε³) > ε / 2 - ε⁴!
  -- Actually even simpler: r(ε) - ε/2 = (S₂(ε) - ε S₃(ε)) / (2 S₃(ε)) > 0!
  -- WAIT A SECOND!! Check S₂(x) - x S₃(x) = ∑ (x+k)^(-2) - x (x+k)^(-3) = ∑ k / (x+k)^3 > 0!!
  -- ONE-LINE PROOF OF r(x) > x / 2 FOR ALL x > 0!!
  unfold rSeriesModel
  have hS3 : 0 < reciprocalCubeSeries x := reciprocalCubeSeries_pos_model hx
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity)]
  have hS2_sum := summable_reciprocalSquareTerm hx
  have hS3_sum := summable_reciprocalCubeTerm hx
  have hdiff : Summable (fun k : ℕ => reciprocalSquareTerm x k - x * reciprocalCubeTerm x k) :=
    hS2_sum.sub (hS3_sum.mul_left x)
  have hnn : ∀ k : ℕ, 0 ≤ reciprocalSquareTerm x k - x * reciprocalCubeTerm x k := by
    intro k
    have hpos : 0 < x + (k : ℝ) := by positivity
    unfold reciprocalSquareTerm reciprocalCubeTerm
    have : 1 / (x + (k : ℝ)) ^ 2 - x * (1 / (x + (k : ℝ)) ^ 3) = (k : ℝ) / (x + (k : ℝ)) ^ 3 := by
      field_simp [ne_of_gt hpos]; ring
    rw [this]; positivity
  have h1_pos : 0 < reciprocalSquareTerm x 1 - x * reciprocalCubeTerm x 1 := by
    have hpos : 0 < x + (1 : ℝ) := by linarith
    unfold reciprocalSquareTerm reciprocalCubeTerm
    simp only [Nat.cast_one]
    have : 1 / (x + 1) ^ 2 - x * (1 / (x + 1) ^ 3) = 1 / (x + 1) ^ 3 := by
      field_simp [ne_of_gt hpos]; ring
    rw [this]; positivity
  have htsum_pos : 0 < ∑' k, (reciprocalSquareTerm x k - x * reciprocalCubeTerm x k) := by
    have hle := hdiff.sum_le_tsum (Finset.range 2) (fun k _ => hnn k)
    rw [Finset.sum_range_succ, Finset.sum_range_one] at hle
    linarith [hnn 0]
  rw [Summable.tsum_sub hS2_sum (hS3_sum.mul_left x), tsum_mul_left] at htsum_pos
  change 0 < trigammaSeries x - x * reciprocalCubeSeries x at htsum_pos
  linarith

/-- De-singularized 1-step shift formula for `r'(x) - 1/2`. -/
theorem rPrime_sub_half_le_desingularized {x₀ x x₁ : ℝ}
    (hx₀ : 0 ≤ x₀) (hx : 0 < x) (h0x : x₀ ≤ x) (hx1 : x ≤ x₁) :
    rPrimeSeriesModel x - 1 / 2 ≤
      (3 / 2 : ℝ) * (x₁ ^ 2 * trigammaSeries (x₀ + 1) - 2 * x₀ ^ 3 * reciprocalCubeSeries (x₁ + 1) +
        x₁ ^ 4 * reciprocalFourthSeries (x₀ + 1) +
        x₁ ^ 6 * trigammaSeries (x₀ + 1) * reciprocalFourthSeries (x₀ + 1)) /
        (1 + x₀ ^ 3 * reciprocalCubeSeries (x₁ + 1)) ^ 2 := by
  have hS2 := trigammaSeries_eq_inv_sq_add_shift hx
  have hS3 := reciprocalCubeSeries_eq_inv_cube_add_shift hx
  have hS4 := reciprocalFourthSeries_eq_inv_fourth_add_shift hx
  have hxne : x ≠ 0 := ne_of_gt hx
  have hS3pos : 0 < reciprocalCubeSeries x := reciprocalCubeSeries_pos_model hx
  have hden_pos : 0 < 1 + x ^ 3 * reciprocalCubeSeries (x + 1) := by
    have := reciprocalCubeSeries_pos_model (by linarith : 0 < x + 1); positivity
  have hexact : rPrimeSeriesModel x - 1 / 2 =
      (3 / 2 : ℝ) * (x ^ 2 * trigammaSeries (x + 1) - 2 * x ^ 3 * reciprocalCubeSeries (x + 1) +
        x ^ 4 * reciprocalFourthSeries (x + 1) +
        x ^ 6 * (trigammaSeries (x + 1) * reciprocalFourthSeries (x + 1) - (reciprocalCubeSeries (x + 1)) ^ 2)) /
        (1 + x ^ 3 * reciprocalCubeSeries (x + 1)) ^ 2 := by
    unfold rPrimeSeriesModel
    rw [hS2, hS3, hS4]
    have h1 : 1 / x ^ 3 + reciprocalCubeSeries (x + 1) = (1 + x ^ 3 * reciprocalCubeSeries (x + 1)) / x ^ 3 := by
      field_simp [hxne]; ring
    rw [h1]
    field_simp [hxne, ne_of_gt hden_pos]
    ring
  rw [hexact]
  have hS2_le : trigammaSeries (x + 1) ≤ trigammaSeries (x₀ + 1) :=
    trigammaSeries_antitone (by linarith) (by linarith)
  have hS3_ge : reciprocalCubeSeries (x₁ + 1) ≤ reciprocalCubeSeries (x + 1) :=
    reciprocalCubeSeries_antitone (by linarith) (by linarith)
  have hS4_le : reciprocalFourthSeries (x + 1) ≤ reciprocalFourthSeries (x₀ + 1) :=
    reciprocalFourthSeries_antitone (by linarith) (by linarith)
  have hS2_nn : 0 ≤ trigammaSeries (x + 1) := le_of_lt (trigammaSeries_pos (by linarith))
  have hS3_nn : 0 ≤ reciprocalCubeSeries (x₁ + 1) := le_of_lt (reciprocalCubeSeries_pos_model (by linarith))
  have hS4_nn : 0 ≤ reciprocalFourthSeries (x + 1) := le_of_lt (reciprocalFourthSeries_pos (by linarith))
  have hx1_nn : 0 ≤ x₁ := le_trans (le_of_lt hx) hx1
  have hnum_le :
      x ^ 2 * trigammaSeries (x + 1) - 2 * x ^ 3 * reciprocalCubeSeries (x + 1) +
        x ^ 4 * reciprocalFourthSeries (x + 1) +
        x ^ 6 * (trigammaSeries (x + 1) * reciprocalFourthSeries (x + 1) - (reciprocalCubeSeries (x + 1)) ^ 2) ≤
      x₁ ^ 2 * trigammaSeries (x₀ + 1) - 2 * x₀ ^ 3 * reciprocalCubeSeries (x₁ + 1) +
        x₁ ^ 4 * reciprocalFourthSeries (x₀ + 1) +
        x₁ ^ 6 * trigammaSeries (x₀ + 1) * reciprocalFourthSeries (x₀ + 1) := by
    have h2 : x ^ 2 * trigammaSeries (x + 1) ≤ x₁ ^ 2 * trigammaSeries (x₀ + 1) :=
      mul_le_mul (pow_le_pow_left₀ (le_of_lt hx) hx1 2) hS2_le hS2_nn (sq_nonneg x₁)
    have h3 : x₀ ^ 3 * reciprocalCubeSeries (x₁ + 1) ≤ x ^ 3 * reciprocalCubeSeries (x + 1) :=
      mul_le_mul (pow_le_pow_left₀ hx₀ h0x 3) hS3_ge hS3_nn (pow_nonneg (le_of_lt hx) 3)
    have h4 : x ^ 4 * reciprocalFourthSeries (x + 1) ≤ x₁ ^ 4 * reciprocalFourthSeries (x₀ + 1) :=
      mul_le_mul (pow_le_pow_left₀ (le_of_lt hx) hx1 4) hS4_le hS4_nn (pow_nonneg hx1_nn 4)
    have h6 : x ^ 6 * (trigammaSeries (x + 1) * reciprocalFourthSeries (x + 1) - (reciprocalCubeSeries (x + 1)) ^ 2) ≤
        x₁ ^ 6 * trigammaSeries (x₀ + 1) * reciprocalFourthSeries (x₀ + 1) := by
      have hsub : trigammaSeries (x + 1) * reciprocalFourthSeries (x + 1) - (reciprocalCubeSeries (x + 1)) ^ 2 ≤
          trigammaSeries (x₀ + 1) * reciprocalFourthSeries (x₀ + 1) := by
        have hmul := mul_le_mul hS2_le hS4_le hS4_nn (le_trans hS2_nn hS2_le)
        nlinarith [sq_nonneg (reciprocalCubeSeries (x + 1))]
      have hpos_sub : 0 ≤ trigammaSeries (x + 1) * reciprocalFourthSeries (x + 1) - (reciprocalCubeSeries (x + 1)) ^ 2 :=
        le_of_lt (sub_pos.mpr (reciprocalCubeSeries_sq_lt_mul (by linarith)))
      have hmul6 := mul_le_mul (pow_le_pow_left₀ (le_of_lt hx) hx1 6) hsub hpos_sub (pow_nonneg hx1_nn 6)
      linarith
    linarith
  have hden0_pos : 0 < 1 + x₀ ^ 3 * reciprocalCubeSeries (x₁ + 1) := by positivity
  have hden_le : (1 + x₀ ^ 3 * reciprocalCubeSeries (x₁ + 1)) ^ 2 ≤ (1 + x ^ 3 * reciprocalCubeSeries (x + 1)) ^ 2 := by
    have h3 : x₀ ^ 3 * reciprocalCubeSeries (x₁ + 1) ≤ x ^ 3 * reciprocalCubeSeries (x + 1) :=
      mul_le_mul (pow_le_pow_left₀ hx₀ h0x 3) hS3_ge hS3_nn (pow_nonneg (le_of_lt hx) 3)
    exact pow_le_pow_left₀ (le_of_lt hden0_pos) (by linarith) 2
  have hnum_nn : 0 ≤ (3 / 2 : ℝ) * (x ^ 2 * trigammaSeries (x + 1) - 2 * x ^ 3 * reciprocalCubeSeries (x + 1) +
        x ^ 4 * reciprocalFourthSeries (x + 1) +
        x ^ 6 * (trigammaSeries (x + 1) * reciprocalFourthSeries (x + 1) - (reciprocalCubeSeries (x + 1)) ^ 2)) := by
    have hpos := sub_pos.mpr (rPrimeSeriesModel_gt_half hx)
    rw [hexact] at hpos
    exact le_of_lt ((div_pos_iff_of_pos_right (sq_pos_of_pos hden_pos)).mp hpos)
  calc
    (3 / 2 : ℝ) * _ / (1 + x ^ 3 * reciprocalCubeSeries (x + 1)) ^ 2
        ≤ (3 / 2 : ℝ) * _ / (1 + x₀ ^ 3 * reciprocalCubeSeries (x₁ + 1)) ^ 2 :=
          div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos hden0_pos) hden_le
    _ ≤ (3 / 2 : ℝ) * (x₁ ^ 2 * trigammaSeries (x₀ + 1) - 2 * x₀ ^ 3 * reciprocalCubeSeries (x₁ + 1) +
          x₁ ^ 4 * reciprocalFourthSeries (x₀ + 1) +
          x₁ ^ 6 * trigammaSeries (x₀ + 1) * reciprocalFourthSeries (x₀ + 1)) /
          (1 + x₀ ^ 3 * reciprocalCubeSeries (x₁ + 1)) ^ 2 := by
          apply div_le_div_of_nonneg_right _ (le_of_lt (sq_pos_of_pos hden0_pos))
          linarith

/-! ### Part 2: Rational Evaluators for `r` and `S₄` at `N = 10` -/

def qReciprocalFourthTerm (x : ℚ) (k : ℕ) : ℚ := 1 / (x + (k : ℚ)) ^ 4
def qFourthSeriesPartial (x : ℚ) (N : ℕ) : ℚ := ∑ k ∈ Finset.range N, qReciprocalFourthTerm x k
def qFourthEMMain (x : ℚ) : ℚ := 1 / (3 * x ^ 3) + 1 / (2 * x ^ 4) + 1 / (3 * x ^ 5) - 1 / (6 * x ^ 7)
def qFourthEMBound (x : ℚ) : ℚ := 2 / (9 * x ^ 9)
def qFourthEMUpperAt (x : ℚ) (N : ℕ) : ℚ := qFourthSeriesPartial x N + qFourthEMMain (x + (N : ℚ)) + qFourthEMBound (x + (N : ℚ))

def qSeriesRLower (x : ℚ) (N : ℕ) : ℚ := qSquareEMLowerAt x N / (2 * qCubeEMUpperAt x N)
def qSeriesRUpper (x : ℚ) (N : ℕ) : ℚ := qSquareEMUpperAt x N / (2 * qCubeEMLowerAt x N)

theorem cast_qFourthEMUpperAt (x : ℚ) (N : ℕ) :
    (qFourthEMUpperAt x N : ℝ) = fourthSeriesEMUpperAt (x : ℝ) N := by
  unfold qFourthEMUpperAt qFourthSeriesPartial qReciprocalFourthTerm qFourthEMMain qFourthEMBound
    fourthSeriesEMUpperAt fourthSeriesPartial reciprocalFourthTerm fourthEMMain fourthEMBound
  push_cast
  rfl

theorem reciprocalFourthSeries_le_qFourthEMUpperAt {x : ℚ} (hx : 0 < x) :
    reciprocalFourthSeries (x : ℝ) ≤ (qFourthEMUpperAt x 10 : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  rw [cast_qFourthEMUpperAt]
  exact (reciprocalFourthSeries_EM_enclosure_on_interval hxR (le_refl _) (le_refl _) 10 (by norm_num)).2

theorem qSeriesRLower_le_rSeriesModel {x : ℚ} (hx : 0 < x) :
    (qSeriesRLower x 10 : ℝ) ≤ rSeriesModel (x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have h := series_model_EM_enclosure_on_interval hxR (le_refl _) (le_refl _) 10 10 (by norm_num) (by norm_num)
  have hS2l : (qSquareEMLowerAt x 10 : ℝ) ≤ trigammaSeries (x : ℝ) := by
    rw [cast_qSquareEMLowerAt]; exact h.1
  have hS3u : reciprocalCubeSeries (x : ℝ) ≤ (qCubeEMUpperAt x 10 : ℝ) := by
    rw [cast_qCubeEMUpperAt]; exact h.2.2.2.1
  have hS2l_pos : 0 < (qSquareEMLowerAt x 10 : ℝ) := by
    rw [cast_qSquareEMLowerAt]; exact squareSeriesEMLowerAt_pos hxR 10 (by norm_num)
  have hS3_pos : 0 < reciprocalCubeSeries (x : ℝ) := reciprocalCubeSeries_pos_model hxR
  unfold qSeriesRLower rSeriesModel
  push_cast
  calc (qSquareEMLowerAt x 10 : ℝ) / (2 * (qCubeEMUpperAt x 10 : ℝ))
      ≤ (qSquareEMLowerAt x 10 : ℝ) / (2 * reciprocalCubeSeries (x : ℝ)) :=
        div_le_div_of_nonneg_left (le_of_lt hS2l_pos) (by positivity) (by linarith)
    _ ≤ trigammaSeries (x : ℝ) / (2 * reciprocalCubeSeries (x : ℝ)) :=
        div_le_div_of_nonneg_right hS2l (by positivity)

theorem rSeriesModel_le_qSeriesRUpper {x : ℚ} (hx : 0 < x) :
    rSeriesModel (x : ℝ) ≤ (qSeriesRUpper x 10 : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have h := series_model_EM_enclosure_on_interval hxR (le_refl _) (le_refl _) 10 10 (by norm_num) (by norm_num)
  have hS2u : trigammaSeries (x : ℝ) ≤ (qSquareEMUpperAt x 10 : ℝ) := by
    rw [cast_qSquareEMUpperAt]; exact h.2.1
  have hS3l : (qCubeEMLowerAt x 10 : ℝ) ≤ reciprocalCubeSeries (x : ℝ) := by
    rw [cast_qCubeEMLowerAt]; exact h.2.2.1
  have hS3l_pos : 0 < (qCubeEMLowerAt x 10 : ℝ) := by
    rw [cast_qCubeEMLowerAt]; exact cubeSeriesEMLowerAt_pos hxR 10 (by norm_num)
  have hS2_pos : 0 < trigammaSeries (x : ℝ) := trigammaSeries_pos hxR
  unfold qSeriesRUpper rSeriesModel
  push_cast
  calc trigammaSeries (x : ℝ) / (2 * reciprocalCubeSeries (x : ℝ))
      ≤ trigammaSeries (x : ℝ) / (2 * (qCubeEMLowerAt x 10 : ℝ)) :=
        div_le_div_of_nonneg_left (le_of_lt hS2_pos) (by positivity) (by linarith)
    _ ≤ (qSquareEMUpperAt x 10 : ℝ) / (2 * (qCubeEMLowerAt x 10 : ℝ)) :=
        div_le_div_of_nonneg_right hS2u (by positivity)

/-! ### Part 3: Helper Formula for `betaGapNumerator` -/

theorem betaGapNumerator_eq_G {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    BetaCurvature.betaGapNumerator
        (additiveIncrement fSeriesModel a b)
        (phiSeriesModel a) (phiSeriesModel b)
        (fSeriesModel a) (fSeriesModel b)
        (fSeriesModel (a + b)) (phiSeriesModel (a + b)) =
      2 * (additiveIncrement fSeriesModel a b) ^ 2 -
        (phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b)) *
          (rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b) := by
  unfold BetaCurvature.betaGapNumerator
  rw [← rSeriesModel_eq_f_div_phi (add_pos ha hb), ← rSeriesModel_eq_f_div_phi ha,
    ← rSeriesModel_eq_f_div_phi hb]

theorem betaGapNumerator_comm {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    BetaCurvature.betaGapNumerator
        (additiveIncrement fSeriesModel a b)
        (phiSeriesModel a) (phiSeriesModel b)
        (fSeriesModel a) (fSeriesModel b)
        (fSeriesModel (a + b)) (phiSeriesModel (a + b)) =
      BetaCurvature.betaGapNumerator
        (additiveIncrement fSeriesModel b a)
        (phiSeriesModel b) (phiSeriesModel a)
        (fSeriesModel b) (fSeriesModel a)
        (fSeriesModel (b + a)) (phiSeriesModel (b + a)) := by
  rw [betaGapNumerator_eq_G ha hb, betaGapNumerator_eq_G hb ha, additiveIncrement_comm, add_comm a b]
  ring

/-! ### Part 4: Regime 1 — Small-Shape (`0 < a ≤ 1/100`) -/

/-- Rational upper bound on `r'(x) - 1/2` over `[xLo, xHi]`. -/
def qRPrimeSubHalfUpper (xLo xHi : ℚ) : ℚ :=
  let s2u := qSquareEMUpperAt (xLo + 1) 10
  let s3l := qCubeEMLowerAt (xHi + 1) 10
  let s4u := qFourthEMUpperAt (xLo + 1) 10
  (3 / 2 : ℚ) * (xHi ^ 2 * s2u - 2 * xLo ^ 3 * s3l + xHi ^ 4 * s4u + xHi ^ 6 * s2u * s4u) /
    (1 + xLo ^ 3 * s3l) ^ 2

def betaSmallStripCheck (bLo bHi : ℚ) : Bool :=
  let zlo := qSeriesPhiLower bLo 10 10
  let zhi := qSeriesPhiUpper bHi 10 10
  let Rhi := qRPrimeSubHalfUpper bLo (bHi + 1 / 100)
  let ah : ℚ := 1 / 100
  let zstar := ah + Rhi / 2
  let zmin := min (max zstar zlo) zhi
  decide (0 < bLo ∧ 0 < bHi ∧ ah < zlo ∧ 0 < (zmin - ah) ^ 2 - zmin * Rhi)

private theorem betaSmallStripLeavesV29_valid :
    checkContiguous1D betaSmallStripCheck (1 / 100) (35 / 100) betaSmallStripLeavesV29 = true := by
  native_decide

private theorem betaGap_pos_small_a {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ha001 : a ≤ 1 / 100) (hab : a ≤ b) :
    0 < BetaCurvature.betaGapNumerator
        (additiveIncrement fSeriesModel a b)
        (phiSeriesModel a) (phiSeriesModel b)
        (fSeriesModel a) (fSeriesModel b)
        (fSeriesModel (a + b)) (phiSeriesModel (a + b)) := by
  rw [betaGapNumerator_eq_G ha hb]
  have hphia : phiSeriesModel a ≤ 2 * a := phiSeriesModel_le_two_mul ha
  have hphis : phiSeriesModel (a + b) < 1 := phiSeriesModel_lt_one (add_pos ha hb)
  have hfa : fSeriesModel a < a ^ 2 := fSeriesModel_lt_sq ha
  have hdelta_lb : a * (phiSeriesModel b - a) < additiveIncrement fSeriesModel a b := by
    have ht := fSeriesModel_taylor_lower_bound ha hb
    have hp := phiPrimeSeriesModel_pos_all (add_pos ha hb)
    unfold additiveIncrement
    nlinarith [sq_pos_of_pos ha]
  -- By MVT on r over [b, a + b], r(a+b) - r(b) = a * r'(ξ) for some ξ ∈ (b, a+b)
  have hcont : ContinuousOn rSeriesModel (Set.Icc b (a + b)) := by
    intro z hz
    exact (hasDerivAt_rSeriesModel (lt_of_lt_of_le hb hz.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ z ∈ Set.Ioo b (a + b), HasDerivAt rSeriesModel (rPrimeSeriesModel z) z := by
    intro z hz
    exact hasDerivAt_rSeriesModel (lt_trans hb hz.1)
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope rSeriesModel rPrimeSeriesModel
    (by linarith : b < a + b) hcont hderiv
  have hr_diff : rSeriesModel (a + b) - rSeriesModel b = a * rPrimeSeriesModel ξ := by
    have h1 : (rSeriesModel (a + b) - rSeriesModel b) / a = rPrimeSeriesModel ξ := by
      simpa [add_sub_cancel_right] using hslope.symm
    linarith [(div_eq_iff (ne_of_gt ha)).mp h1]
  have hH_ub : rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b < a * (rPrimeSeriesModel ξ - 1 / 2) := by
    have hra := rSeriesModel_gt_half_mul ha
    linarith
  have hξ_pos : 0 < ξ := lt_trans hb hξ.1
  have hP_ub : phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) ≤ 2 * a * phiSeriesModel b := by
    have hphib_pos : 0 < phiSeriesModel b := phiSeriesModel_pos hb
    have hphia_pos : 0 < phiSeriesModel a := phiSeriesModel_pos ha
    have h1 : phiSeriesModel a * phiSeriesModel b ≤ 2 * a * phiSeriesModel b :=
      mul_le_mul_of_nonneg_right hphia (le_of_lt hphib_pos)
    have h2 : phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) ≤
        phiSeriesModel a * phiSeriesModel b * 1 :=
      mul_le_mul_of_nonneg_left (le_of_lt hphis) (mul_nonneg (le_of_lt hphia_pos) (le_of_lt hphib_pos))
    linarith
  have hH_pos : 0 < rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b ∨
      rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b ≤ 0 := lt_or_ge 0 _
  rcases hH_pos with hHp | hHle
  · -- Main case H > 0: split on b ≤ 1/100, b ∈ [1/100, 35/100], b ≥ 35/100
    by_cases hb001 : b ≤ 1 / 100
    · -- Both ≤ 1/100
      have hq001 : (19 / 1000 : ℚ) < qSeriesPhiLower (1 / 100) 10 10 := by native_decide
      have h001R : (19 / 1000 : ℝ) < phiSeriesModel (1 / 100) := by
        have hr := Rat.cast_lt (K := ℝ).mpr hq001
        push_cast at hr
        exact lt_of_lt_of_le hr (by simpa using qSeriesPhiLower_le_phiSeriesModel (x := 1 / 100) (by norm_num))
      have hphib_lb : (19 / 10 : ℝ) * b < phiSeriesModel b := by
        have hdiv := phiSeriesModel_div_self_antitone hb hb001
        have h1 : (19 / 10 : ℝ) < phiSeriesModel (1 / 100) / (1 / 100 : ℝ) := by linarith
        exact (lt_div_iff₀ hb).mp (lt_of_lt_of_le h1 hdiv)
      have hdelta_9 : (9 / 10 : ℝ) * a * b < additiveIncrement fSeriesModel a b := by nlinarith
      -- Bound r'(ξ) - 1/2 ≤ 5/2 * ξ² using rPrime_sub_half_le_desingularized at x₀ = 0, x₁ = ξ ≤ 1/50
      have hξ_le : ξ ≤ 1 / 50 := by linarith [hξ.2]
      have hS2_1 : trigammaSeries 1 ≤ (qSquareEMUpperAt 1 10 : ℝ) := by
        have h := (series_model_EM_enclosure_on_interval (by norm_num : (0 : ℝ) < ((1 : ℚ) : ℝ)) (le_refl _) (le_refl _) 10 10 (by norm_num) (by norm_num)).2.1
        rw [← cast_qSquareEMUpperAt 1 10] at h; simpa using h
      have hS4_1 : reciprocalFourthSeries 1 ≤ (qFourthEMUpperAt 1 10 : ℝ) := by
        simpa using reciprocalFourthSeries_le_qFourthEMUpperAt (x := 1) (by norm_num)
      have hqS2 : qSquareEMUpperAt 1 10 < 165 / 100 := by native_decide
      have hqS4 : qFourthEMUpperAt 1 10 < 109 / 100 := by native_decide
      have hS2_ub : trigammaSeries 1 < 165 / 100 := by
        have hr := Rat.cast_lt (K := ℝ).mpr hqS2; push_cast at hr; exact lt_of_le_of_lt hS2_1 hr
      have hS4_ub : reciprocalFourthSeries 1 < 109 / 100 := by
        have hr := Rat.cast_lt (K := ℝ).mpr hqS4; push_cast at hr; exact lt_of_le_of_lt hS4_1 hr
      have hrp := rPrime_sub_half_le_desingularized (le_refl 0) hξ_pos (le_of_lt hξ_pos) (le_refl ξ)
      have hξ2 : ξ ^ 2 ≤ (2 * b) ^ 2 := by nlinarith [hξ.2]
      have hrp_ub : rPrimeSeriesModel ξ - 1 / 2 ≤ (5 / 2 : ℝ) * ξ ^ 2 := by
        simp only [zero_add, zero_pow (by norm_num : 3 ≠ 0), zero_mul, sub_zero, mul_zero, add_zero, one_pow, div_one] at hrp
        have hξ2_le : ξ ^ 2 ≤ 1 / 2500 := by nlinarith
        have hξ4 : ξ ^ 4 ≤ (1 / 2500 : ℝ) * ξ ^ 2 := by
          have : ξ ^ 4 = ξ ^ 2 * ξ ^ 2 := by ring
          nlinarith [sq_nonneg ξ]
        have hξ6 : ξ ^ 6 ≤ (1 / 6250000 : ℝ) * ξ ^ 2 := by
          have : ξ ^ 6 = ξ ^ 2 * ξ ^ 4 := by ring
          nlinarith [sq_nonneg ξ]
        have hS2_nn : 0 ≤ trigammaSeries 1 := le_of_lt (trigammaSeries_pos (by norm_num))
        have hS4_nn : 0 ≤ reciprocalFourthSeries 1 := le_of_lt (reciprocalFourthSeries_pos (by norm_num))
        have ht1 : ξ ^ 2 * trigammaSeries 1 ≤ (165 / 100 : ℝ) * ξ ^ 2 := by nlinarith [sq_nonneg ξ]
        have ht2 : ξ ^ 4 * reciprocalFourthSeries 1 ≤ (109 / 250000 : ℝ) * ξ ^ 2 := by
          have : ξ ^ 4 * reciprocalFourthSeries 1 ≤ ((1 / 2500 : ℝ) * ξ ^ 2) * (109 / 100 : ℝ) :=
            mul_le_mul hξ4 (le_of_lt hS4_ub) hS4_nn (by positivity)
          linarith
        have ht3 : ξ ^ 6 * trigammaSeries 1 * reciprocalFourthSeries 1 ≤ (165 * 109 / 62500000000 : ℝ) * ξ ^ 2 := by
          have hS24 : trigammaSeries 1 * reciprocalFourthSeries 1 ≤ (165 / 100 : ℝ) * (109 / 100 : ℝ) :=
            mul_le_mul (le_of_lt hS2_ub) (le_of_lt hS4_ub) hS4_nn (by norm_num)
          have hmul := mul_le_mul hξ6 hS24 (mul_nonneg hS2_nn hS4_nn) (by positivity)
          linarith
        linarith [sq_nonneg ξ]
      have hphib_ub : phiSeriesModel b ≤ 2 * b := phiSeriesModel_le_two_mul hb
      have hH_ub2 : rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b ≤ 10 * a * b ^ 2 := by
        have hrp_b : rPrimeSeriesModel ξ - 1 / 2 ≤ 10 * b ^ 2 := by nlinarith
        nlinarith
      have hP_ub2 : phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) ≤ 4 * a * b := by
        nlinarith [phiSeriesModel_pos ha, phiSeriesModel_pos hb]
      have hPH : (phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b)) *
          (rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b) ≤ 40 * a ^ 2 * b ^ 3 := by
        have hnn : 0 ≤ phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) :=
          mul_nonneg (mul_nonneg (le_of_lt (phiSeriesModel_pos ha)) (le_of_lt (phiSeriesModel_pos hb)))
            (le_of_lt (phiSeriesModel_pos (add_pos ha hb)))
        have hmul := mul_le_mul hP_ub2 hH_ub2 (le_of_lt hHp) (by positivity)
        linarith [show (4 * a * b) * (10 * a * b ^ 2) = 40 * a ^ 2 * b ^ 3 by ring]
      have hdelta_sq : (81 / 100 : ℝ) * a ^ 2 * b ^ 2 < additiveIncrement fSeriesModel a b ^ 2 := by
        have h1 : ((9 / 10 : ℝ) * a * b) ^ 2 < additiveIncrement fSeriesModel a b ^ 2 :=
          sq_lt_sq' (by nlinarith [mul_pos ha hb]) hdelta_9
        linarith [show ((9 / 10 : ℝ) * a * b) ^ 2 = (81 / 100 : ℝ) * a ^ 2 * b ^ 2 by ring]
      have h40 : 40 * a ^ 2 * b ^ 3 ≤ (4 / 10 : ℝ) * a ^ 2 * b ^ 2 := by
        have : 0 ≤ a ^ 2 * b ^ 2 := by positivity
        nlinarith
      have hab2 : 0 < a ^ 2 * b ^ 2 := by positivity
      linarith
    · push_neg at hb001
      by_cases hb35 : b ≤ 35 / 100
      · -- b ∈ [1/100, 35/100]: 5-leaf 1D replay
        obtain ⟨bl, bh, hp, hblb, hbbh⟩ := exists_of_checkContiguous1D (x := b) betaSmallStripLeavesV29_valid
          (by push_cast; linarith) (by push_cast; linarith)
        simp only [betaSmallStripCheck, decide_eq_true_eq] at hp
        rcases hp with ⟨hbl_pos, hbh_pos, hah_lt, hS_pos⟩
        have hblR : (0 : ℝ) < (bl : ℝ) := by exact_mod_cast hbl_pos
        have hbhR : (0 : ℝ) < (bh : ℝ) := by exact_mod_cast hbh_pos
        let z : ℝ := phiSeriesModel b
        have hz_lo : (qSeriesPhiLower bl 10 10 : ℝ) ≤ z :=
          le_trans (qSeriesPhiLower_le_phiSeriesModel hbl_pos) (phiSeriesModel_le_of_le_positive hblR hb hblb)
        have hz_hi : z ≤ (qSeriesPhiUpper bh 10 10 : ℝ) :=
          le_trans (phiSeriesModel_le_of_le_positive hb hbhR hbbh) (phiSeriesModel_le_qSeriesPhiUpper hbh_pos)
        -- Bound r'(ξ) - 1/2 ≤ qRPrimeSubHalfUpper bl (bh + 1/100)
        have hRhi_bound : rPrimeSeriesModel ξ - 1 / 2 ≤ (qRPrimeSubHalfUpper bl (bh + 1 / 100) : ℝ) := by
          have hdes := rPrime_sub_half_le_desingularized (x₀ := (bl : ℝ)) (x₁ := (bh : ℝ) + 1 / 100) (le_of_lt hblR) hξ_pos
            (le_trans hblb (le_of_lt hξ.1)) (by linarith [hξ.2, hbbh, ha001])
          have hS2u : trigammaSeries ((bl : ℝ) + 1) ≤ (qSquareEMUpperAt (bl + 1) 10 : ℝ) := by
            rw [cast_qSquareEMUpperAt]; push_cast
            exact (series_model_EM_enclosure_on_interval (by linarith : (0 : ℝ) < (bl : ℝ) + 1)
              (le_refl _) (le_refl _) 10 10 (by norm_num) (by norm_num)).2.1
          have hS3l : (qCubeEMLowerAt (bh + 1 / 100 + 1) 10 : ℝ) ≤ reciprocalCubeSeries ((bh : ℝ) + 1 / 100 + 1) := by
            rw [cast_qCubeEMLowerAt]; push_cast
            exact (series_model_EM_enclosure_on_interval (by linarith : (0 : ℝ) < (bh : ℝ) + 1 / 100 + 1)
              (le_refl _) (le_refl _) 10 10 (by norm_num) (by norm_num)).2.2.1
          have hS4u : reciprocalFourthSeries ((bl : ℝ) + 1) ≤ (qFourthEMUpperAt (bl + 1) 10 : ℝ) := by
            have h := reciprocalFourthSeries_le_qFourthEMUpperAt (x := bl + 1) (by linarith)
            push_cast at h; exact h
          have hS3l_pos : 0 < (qCubeEMLowerAt (bh + 1 / 100 + 1) 10 : ℝ) := by
            rw [cast_qCubeEMLowerAt]; push_cast
            exact cubeSeriesEMLowerAt_pos (by linarith) 10 (by norm_num)
          have hS2_pos : 0 < trigammaSeries ((bl : ℝ) + 1) := trigammaSeries_pos (by linarith)
          have hS4_pos : 0 < reciprocalFourthSeries ((bl : ℝ) + 1) := reciprocalFourthSeries_pos (by linarith)
          have hden_le : (1 + (bl : ℝ) ^ 3 * (qCubeEMLowerAt (bh + 1 / 100 + 1) 10 : ℝ)) ^ 2 ≤
              (1 + (bl : ℝ) ^ 3 * reciprocalCubeSeries ((bh : ℝ) + 1 / 100 + 1)) ^ 2 := by
            have h1 : (bl : ℝ) ^ 3 * (qCubeEMLowerAt (bh + 1 / 100 + 1) 10 : ℝ) ≤
                (bl : ℝ) ^ 3 * reciprocalCubeSeries ((bh : ℝ) + 1 / 100 + 1) :=
              mul_le_mul_of_nonneg_left hS3l (pow_nonneg (le_of_lt hblR) 3)
            exact pow_le_pow_left₀ (by positivity) (by linarith) 2
          have hnum_le :
              ((bh : ℝ) + 1 / 100) ^ 2 * trigammaSeries ((bl : ℝ) + 1) -
                2 * (bl : ℝ) ^ 3 * reciprocalCubeSeries ((bh : ℝ) + 1 / 100 + 1) +
                ((bh : ℝ) + 1 / 100) ^ 4 * reciprocalFourthSeries ((bl : ℝ) + 1) +
                ((bh : ℝ) + 1 / 100) ^ 6 * trigammaSeries ((bl : ℝ) + 1) * reciprocalFourthSeries ((bl : ℝ) + 1) ≤
              ((bh : ℝ) + 1 / 100) ^ 2 * (qSquareEMUpperAt (bl + 1) 10 : ℝ) -
                2 * (bl : ℝ) ^ 3 * (qCubeEMLowerAt (bh + 1 / 100 + 1) 10 : ℝ) +
                ((bh : ℝ) + 1 / 100) ^ 4 * (qFourthEMUpperAt (bl + 1) 10 : ℝ) +
                ((bh : ℝ) + 1 / 100) ^ 6 * (qSquareEMUpperAt (bl + 1) 10 : ℝ) * (qFourthEMUpperAt (bl + 1) 10 : ℝ) := by
            have hmul := mul_le_mul hS2u hS4u (le_of_lt hS4_pos) (le_trans (le_of_lt hS2_pos) hS2u)
            nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ (bh : ℝ) + 1 / 100) 2,
              pow_nonneg (by linarith : (0 : ℝ) ≤ (bh : ℝ) + 1 / 100) 4,
              pow_nonneg (by linarith : (0 : ℝ) ≤ (bh : ℝ) + 1 / 100) 6,
              pow_nonneg (le_of_lt hblR) 3]
          have hnum_nn : 0 ≤ (3 / 2 : ℝ) * (((bh : ℝ) + 1 / 100) ^ 2 * trigammaSeries ((bl : ℝ) + 1) -
                2 * (bl : ℝ) ^ 3 * reciprocalCubeSeries ((bh : ℝ) + 1 / 100 + 1) +
                ((bh : ℝ) + 1 / 100) ^ 4 * reciprocalFourthSeries ((bl : ℝ) + 1) +
                ((bh : ℝ) + 1 / 100) ^ 6 * trigammaSeries ((bl : ℝ) + 1) * reciprocalFourthSeries ((bl : ℝ) + 1)) := by
            have hpos := sub_pos.mpr (rPrimeSeriesModel_gt_half hξ_pos)
            have hlt := lt_of_lt_of_le hpos hdes
            have hS3_pos : 0 < reciprocalCubeSeries ((bh : ℝ) + 1 / 100 + 1) := reciprocalCubeSeries_pos (by linarith)
            exact le_of_lt ((div_pos_iff_of_pos_right (sq_pos_of_pos (by positivity))).mp hlt)
          unfold qRPrimeSubHalfUpper
          push_cast
          calc rPrimeSeriesModel ξ - 1 / 2
              ≤ _ := hdes
            _ ≤ (3 / 2 : ℝ) * (((bh : ℝ) + 1 / 100) ^ 2 * trigammaSeries ((bl : ℝ) + 1) -
                  2 * (bl : ℝ) ^ 3 * reciprocalCubeSeries ((bh : ℝ) + 1 / 100 + 1) +
                  ((bh : ℝ) + 1 / 100) ^ 4 * reciprocalFourthSeries ((bl : ℝ) + 1) +
                  ((bh : ℝ) + 1 / 100) ^ 6 * trigammaSeries ((bl : ℝ) + 1) * reciprocalFourthSeries ((bl : ℝ) + 1)) /
                  (1 + (bl : ℝ) ^ 3 * (qCubeEMLowerAt (bh + 1 / 100 + 1) 10 : ℝ)) ^ 2 :=
                div_le_div_of_nonneg_left hnum_nn (sq_pos_of_pos (by positivity)) hden_le
            _ ≤ _ := by
                apply div_le_div_of_nonneg_right _ (le_of_lt (sq_pos_of_pos (by positivity)))
                linarith
        -- Quadratic minimization on [zlo, zhi]: (z - ah)^2 - z * Rhi ≥ (zmin - ah)^2 - zmin * Rhi > 0
        have hS_posR : 0 < ((min (max ((1 / 100 : ℝ) + (qRPrimeSubHalfUpper bl (bh + 1 / 100) : ℝ) / 2)
            (qSeriesPhiLower bl 10 10 : ℝ)) (qSeriesPhiUpper bh 10 10 : ℝ)) - 1 / 100) ^ 2 -
            (min (max ((1 / 100 : ℝ) + (qRPrimeSubHalfUpper bl (bh + 1 / 100) : ℝ) / 2)
            (qSeriesPhiLower bl 10 10 : ℝ)) (qSeriesPhiUpper bh 10 10 : ℝ)) *
            (qRPrimeSubHalfUpper bl (bh + 1 / 100) : ℝ) := by
          have hr := Rat.cast_lt (K := ℝ).mpr hS_pos
          push_cast at hr
          exact hr
        have hquad_min : ∀ z' : ℝ, (qSeriesPhiLower bl 10 10 : ℝ) ≤ z' → z' ≤ (qSeriesPhiUpper bh 10 10 : ℝ) →
            ((min (max ((1 / 100 : ℝ) + (qRPrimeSubHalfUpper bl (bh + 1 / 100) : ℝ) / 2)
              (qSeriesPhiLower bl 10 10 : ℝ)) (qSeriesPhiUpper bh 10 10 : ℝ)) - 1 / 100) ^ 2 -
            (min (max ((1 / 100 : ℝ) + (qRPrimeSubHalfUpper bl (bh + 1 / 100) : ℝ) / 2)
              (qSeriesPhiLower bl 10 10 : ℝ)) (qSeriesPhiUpper bh 10 10 : ℝ)) *
              (qRPrimeSubHalfUpper bl (bh + 1 / 100) : ℝ) ≤
            (z' - 1 / 100) ^ 2 - z' * (qRPrimeSubHalfUpper bl (bh + 1 / 100) : ℝ) := by
          intro z' hz1 hz2
          let Rhi : ℝ := qRPrimeSubHalfUpper bl (bh + 1 / 100)
          let zstar : ℝ := 1 / 100 + Rhi / 2
          have hident : ∀ u : ℝ, (u - 1 / 100) ^ 2 - u * Rhi = (u - zstar) ^ 2 + ((1 / 100) ^ 2 - zstar ^ 2) := by
            intro u; dsimp [zstar]; ring
          rw [hident, hident]
          have hsq_le : (min (max zstar (qSeriesPhiLower bl 10 10 : ℝ)) (qSeriesPhiUpper bh 10 10 : ℝ) - zstar) ^ 2 ≤
              (z' - zstar) ^ 2 := by
            by_cases h1 : zstar ≤ (qSeriesPhiLower bl 10 10 : ℝ)
            · have hle : (qSeriesPhiLower bl 10 10 : ℝ) ≤ (qSeriesPhiUpper bh 10 10 : ℝ) := le_trans hz1 hz2
              rw [max_eq_right h1, min_eq_left hle]
              nlinarith
            · push_neg at h1
              rw [max_eq_left (le_of_lt h1)]
              by_cases h2 : zstar ≤ (qSeriesPhiUpper bh 10 10 : ℝ)
              · rw [min_eq_left h2]; simp [sq_nonneg]
              · push_neg at h2
                rw [min_eq_right (le_of_lt h2)]
                nlinarith
          dsimp only [zstar, Rhi] at hsq_le ⊢
          linarith
        have hSz : 0 < (z - 1 / 100) ^ 2 - z * (qRPrimeSubHalfUpper bl (bh + 1 / 100) : ℝ) :=
          lt_of_lt_of_le hS_posR (hquad_min z hz_lo hz_hi)
        have hz_gt_ah : (1 / 100 : ℝ) < z := by
          have hr : (1 / 100 : ℝ) < (qSeriesPhiLower bl 10 10 : ℝ) := by
            have := Rat.cast_lt (K := ℝ).mpr hah_lt; push_cast at this; exact this
          linarith
        have hza : 0 < z - a := by linarith
        have hdelta_ge2 : a * (z - 1 / 100) < additiveIncrement fSeriesModel a b := by nlinarith
        have hPH_le : (phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b)) *
            (rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b) ≤
            2 * a ^ 2 * z * (qRPrimeSubHalfUpper bl (bh + 1 / 100) : ℝ) := by
          have hPnn : 0 ≤ phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) :=
            mul_nonneg (mul_nonneg (le_of_lt (phiSeriesModel_pos ha)) (le_of_lt (phiSeriesModel_pos hb)))
              (le_of_lt (phiSeriesModel_pos (add_pos ha hb)))
          have hH2 : rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b ≤
              a * (qRPrimeSubHalfUpper bl (bh + 1 / 100) : ℝ) := by nlinarith
          have h1 := mul_le_mul hP_ub hH2 (le_of_lt hHp) (by positivity)
          dsimp [z]; nlinarith
        have hdsq : a ^ 2 * (z - 1 / 100) ^ 2 < additiveIncrement fSeriesModel a b ^ 2 := by
          have h1 : (a * (z - 1 / 100)) ^ 2 < additiveIncrement fSeriesModel a b ^ 2 :=
            sq_lt_sq' (by nlinarith [mul_pos ha (sub_pos.mpr hz_gt_ah)]) hdelta_ge2
          linarith [show (a * (z - 1 / 100)) ^ 2 = a ^ 2 * (z - 1 / 100) ^ 2 by ring]
        have hpos_a2 : 0 < a ^ 2 * ((z - 1 / 100) ^ 2 - z * (qRPrimeSubHalfUpper bl (bh + 1 / 100) : ℝ)) :=
          mul_pos (sq_pos_of_pos ha) hSz
        linarith
      · -- b ≥ 35/100
        push_neg at hb35
        have hq35 : (11 / 20 : ℚ) < qSeriesPhiLower (35 / 100) 10 10 := by native_decide
        have h35R : (11 / 20 : ℝ) < phiSeriesModel b := by
          have hr := Rat.cast_lt (K := ℝ).mpr hq35
          push_cast at hr
          exact lt_of_lt_of_le hr (le_trans (by simpa using qSeriesPhiLower_le_phiSeriesModel (x := 35 / 100) (by norm_num))
            (phiSeriesModel_le_of_le_positive (by norm_num) hb (le_of_lt hb35)))
        have hrp_lt : rPrimeSeriesModel ξ - 1 / 2 < 1 / 2 := by linarith [rPrimeSeriesModel_lt_one hξ_pos]
        have hH_ub2 : rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b < a / 2 := by nlinarith
        have hdelta_ge2 : a * (phiSeriesModel b - 1 / 100) < additiveIncrement fSeriesModel a b := by nlinarith
        have hS_pos : 0 < (phiSeriesModel b - 1 / 100) ^ 2 - phiSeriesModel b / 2 := by nlinarith
        have hPH_le : (phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b)) *
            (rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b) ≤ a ^ 2 * phiSeriesModel b := by
          have h1 := mul_le_mul hP_ub (le_of_lt hH_ub2) (le_of_lt hHp) (by positivity)
          linarith
        have hdsq : a ^ 2 * (phiSeriesModel b - 1 / 100) ^ 2 < additiveIncrement fSeriesModel a b ^ 2 := by
          have h1 : (a * (phiSeriesModel b - 1 / 100)) ^ 2 < additiveIncrement fSeriesModel a b ^ 2 :=
            sq_lt_sq' (by nlinarith [mul_pos ha (by linarith : 0 < phiSeriesModel b - 1 / 100)]) hdelta_ge2
          linarith
        have hpos_a2 : 0 < a ^ 2 * ((phiSeriesModel b - 1 / 100) ^ 2 - phiSeriesModel b / 2) :=
          mul_pos (sq_pos_of_pos ha) hS_pos
        linarith
  · -- Trivial case H ≤ 0: 2 Δ² > 0 ≥ P H
    have hD_pos : 0 < additiveIncrement fSeriesModel a b := fSeriesModel_superadditive ha hb
    have hP_pos : 0 < phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) :=
      mul_pos (mul_pos (phiSeriesModel_pos ha) (phiSeriesModel_pos hb)) (phiSeriesModel_pos (add_pos ha hb))
    nlinarith [sq_pos_of_pos hD_pos]

/-! ### Part 5: Regimes 2 & 3 — Compact `[1/100, 10]²` and Mixed `[10, 1000] × [1/100, 10]` -/

/-- Decidable rational leaf checker for `G(a, b) > 0` using only `x - r(x)` increasing (no `r'' > 0`). -/
def betaBoxLeafCheck (aLo aHi bLo bHi : ℚ) : Bool :=
  let dl := qSeriesFLower (aLo + bLo) 10 - qSeriesFUpper aLo 10 - qSeriesFUpper bLo 10
  let Pu := qSeriesPhiUpper aHi 10 10 * qSeriesPhiUpper bHi 10 10 * qSeriesPhiUpper (aHi + bHi) 10 10
  let Hu := (aHi - qSeriesRLower aHi 10) + (bHi - qSeriesRLower bHi 10) - (aLo + bLo - qSeriesRUpper (aLo + bLo) 10)
  decide (0 < aLo ∧ 0 < aHi ∧ 0 < bLo ∧ 0 < bHi ∧ 0 < dl ∧ (Hu ≤ 0 ∨ 0 < 2 * dl ^ 2 - Pu * Hu))

private theorem betaCompact_valid_0_0 : betaCompactTreeV29_0_0.valid betaBoxLeafCheck (1/100) (1/10) (1/100) (1/10) = true := by native_decide
private theorem betaCompact_valid_1_0 : betaCompactTreeV29_1_0.valid betaBoxLeafCheck (1/10) 1 (1/100) (1/10) = true := by native_decide
private theorem betaCompact_valid_1_1 : betaCompactTreeV29_1_1.valid betaBoxLeafCheck (1/10) 1 (1/10) 1 = true := by native_decide
private theorem betaCompact_valid_2_0 : betaCompactTreeV29_2_0.valid betaBoxLeafCheck 1 10 (1/100) (1/10) = true := by native_decide
private theorem betaCompact_valid_2_1 : betaCompactTreeV29_2_1.valid betaBoxLeafCheck 1 10 (1/10) 1 = true := by native_decide
private theorem betaCompact_valid_2_2 : betaCompactTreeV29_2_2.valid betaBoxLeafCheck 1 10 1 10 = true := by native_decide

private theorem betaMixed_valid_0_0 : betaMixedTreeV29_0_0.valid betaBoxLeafCheck 10 30 (1/100) (1/10) = true := by native_decide
private theorem betaMixed_valid_0_1 : betaMixedTreeV29_0_1.valid betaBoxLeafCheck 10 30 (1/10) 1 = true := by native_decide
private theorem betaMixed_valid_0_2 : betaMixedTreeV29_0_2.valid betaBoxLeafCheck 10 30 1 10 = true := by native_decide
private theorem betaMixed_valid_1_0 : betaMixedTreeV29_1_0.valid betaBoxLeafCheck 30 100 (1/100) (1/10) = true := by native_decide
private theorem betaMixed_valid_1_1 : betaMixedTreeV29_1_1.valid betaBoxLeafCheck 30 100 (1/10) 1 = true := by native_decide
private theorem betaMixed_valid_1_2 : betaMixedTreeV29_1_2.valid betaBoxLeafCheck 30 100 1 10 = true := by native_decide
private theorem betaMixed_valid_2_0 : betaMixedTreeV29_2_0.valid betaBoxLeafCheck 100 300 (1/100) (1/10) = true := by native_decide
private theorem betaMixed_valid_2_1 : betaMixedTreeV29_2_1.valid betaBoxLeafCheck 100 300 (1/10) 1 = true := by native_decide
private theorem betaMixed_valid_2_2 : betaMixedTreeV29_2_2.valid betaBoxLeafCheck 100 300 1 10 = true := by native_decide
private theorem betaMixed_valid_3_0 : betaMixedTreeV29_3_0.valid betaBoxLeafCheck 300 1000 (1/100) (1/10) = true := by native_decide
private theorem betaMixed_valid_3_1 : betaMixedTreeV29_3_1.valid betaBoxLeafCheck 300 1000 (1/10) 1 = true := by native_decide
private theorem betaMixed_valid_3_2 : betaMixedTreeV29_3_2.valid betaBoxLeafCheck 300 1000 1 10 = true := by native_decide

private theorem betaGap_of_leaf {al ah bl bh : ℚ} {a b : ℝ}
    (hp : betaBoxLeafCheck al ah bl bh = true)
    (hal : (al : ℝ) ≤ a) (hah : a ≤ (ah : ℝ)) (hbl : (bl : ℝ) ≤ b) (hbh : b ≤ (bh : ℝ)) :
    0 < BetaCurvature.betaGapNumerator
        (additiveIncrement fSeriesModel a b)
        (phiSeriesModel a) (phiSeriesModel b)
        (fSeriesModel a) (fSeriesModel b)
        (fSeriesModel (a + b)) (phiSeriesModel (a + b)) := by
  simp only [betaBoxLeafCheck, decide_eq_true_eq] at hp
  rcases hp with ⟨halp, hahp, hblp, hbhp, hdl_pos, hcase⟩
  have halR : (0 : ℝ) < (al : ℝ) := by exact_mod_cast halp
  have hahR : (0 : ℝ) < (ah : ℝ) := by exact_mod_cast hahp
  have hblR : (0 : ℝ) < (bl : ℝ) := by exact_mod_cast hblp
  have hbhR : (0 : ℝ) < (bh : ℝ) := by exact_mod_cast hbhp
  have ha : 0 < a := lt_of_lt_of_le halR hal
  have hb : 0 < b := lt_of_lt_of_le hblR hbl
  rw [betaGapNumerator_eq_G ha hb]
  -- Δ lower bound
  have hdl_posR : (0 : ℝ) < (qSeriesFLower (al + bl) 10 : ℝ) - (qSeriesFUpper al 10 : ℝ) - (qSeriesFUpper bl 10 : ℝ) := by
    have hr := Rat.cast_lt (K := ℝ).mpr hdl_pos; push_cast at hr; exact hr
  have hdelta_ge : (qSeriesFLower (al + bl) 10 : ℝ) - (qSeriesFUpper al 10 : ℝ) - (qSeriesFUpper bl 10 : ℝ) ≤
      additiveIncrement fSeriesModel a b := by
    have h1 : (qSeriesFLower (al + bl) 10 : ℝ) - (qSeriesFUpper al 10 : ℝ) - (qSeriesFUpper bl 10 : ℝ) ≤
        additiveIncrement fSeriesModel (al : ℝ) (bl : ℝ) := by
      unfold additiveIncrement
      have hfsum := qSeriesFLower_le_fSeriesModel (add_pos halp hblp)
      push_cast at hfsum
      linarith [fSeriesModel_le_qSeriesFUpper halp, fSeriesModel_le_qSeriesFUpper hblp]
    exact le_trans h1 (le_trans (additiveIncrement_mono_left halR hal hblR)
      (additiveIncrement_mono_right ha hblR hbl))
  -- P upper bound
  have hP_pos : 0 < phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) :=
    mul_pos (mul_pos (phiSeriesModel_pos ha) (phiSeriesModel_pos hb)) (phiSeriesModel_pos (add_pos ha hb))
  have hP_le : phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) ≤
      (qSeriesPhiUpper ah 10 10 : ℝ) * (qSeriesPhiUpper bh 10 10 : ℝ) * (qSeriesPhiUpper (ah + bh) 10 10 : ℝ) := by
    have hpa : phiSeriesModel a ≤ (qSeriesPhiUpper ah 10 10 : ℝ) :=
      le_trans (phiSeriesModel_le_of_le_positive ha hahR hah) (phiSeriesModel_le_qSeriesPhiUpper hahp)
    have hpb : phiSeriesModel b ≤ (qSeriesPhiUpper bh 10 10 : ℝ) :=
      le_trans (phiSeriesModel_le_of_le_positive hb hbhR hbh) (phiSeriesModel_le_qSeriesPhiUpper hbhp)
    have hps : phiSeriesModel (a + b) ≤ (qSeriesPhiUpper (ah + bh) 10 10 : ℝ) := by
      have h1 := phiSeriesModel_le_of_le_positive (add_pos ha hb) (add_pos hahR hbhR) (add_le_add hah hbh)
      have h2 := phiSeriesModel_le_qSeriesPhiUpper (add_pos hahp hbhp)
      push_cast at h2; exact le_trans h1 h2
    have h1 := mul_le_mul hpa hpb (le_of_lt (phiSeriesModel_pos hb)) (le_trans (le_of_lt (phiSeriesModel_pos ha)) hpa)
    exact mul_le_mul h1 hps (le_of_lt (phiSeriesModel_pos (add_pos ha hb)))
      (mul_nonneg (le_trans (le_of_lt (phiSeriesModel_pos ha)) hpa) (le_trans (le_of_lt (phiSeriesModel_pos hb)) hpb))
  -- H upper bound via x - r(x) increasing
  have hH_le : rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b ≤
      ((ah : ℝ) - (qSeriesRLower ah 10 : ℝ)) + ((bh : ℝ) - (qSeriesRLower bh 10 : ℝ)) -
        ((al : ℝ) + (bl : ℝ) - (qSeriesRUpper (al + bl) 10 : ℝ)) := by
    have hident : rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b =
        (a - rSeriesModel a) + (b - rSeriesModel b) - ((a + b) - rSeriesModel (a + b)) := by ring
    rw [hident]
    have ha_m := sub_rSeriesModel_monotone ha hah
    have hb_m := sub_rSeriesModel_monotone hb hbh
    have hs_m := sub_rSeriesModel_monotone (add_pos halR hblR) (add_le_add hal hbl)
    have hra := qSeriesRLower_le_rSeriesModel hahp
    have hrb := qSeriesRLower_le_rSeriesModel hbhp
    have hrs := rSeriesModel_le_qSeriesRUpper (add_pos halp hblp)
    push_cast at hrs
    linarith
  rcases hcase with hHu_le | hG_pos
  · have hHuR : ((ah : ℝ) - (qSeriesRLower ah 10 : ℝ)) + ((bh : ℝ) - (qSeriesRLower bh 10 : ℝ)) -
        ((al : ℝ) + (bl : ℝ) - (qSeriesRUpper (al + bl) 10 : ℝ)) ≤ 0 := by
      have hr := Rat.cast_le (K := ℝ).mpr hHu_le; push_cast at hr; exact hr
    nlinarith [sq_pos_of_pos (lt_of_lt_of_le hdl_posR hdelta_ge)]
  · have hGR : 0 < 2 * ((qSeriesFLower (al + bl) 10 : ℝ) - (qSeriesFUpper al 10 : ℝ) - (qSeriesFUpper bl 10 : ℝ)) ^ 2 -
        ((qSeriesPhiUpper ah 10 10 : ℝ) * (qSeriesPhiUpper bh 10 10 : ℝ) * (qSeriesPhiUpper (ah + bh) 10 10 : ℝ)) *
        (((ah : ℝ) - (qSeriesRLower ah 10 : ℝ)) + ((bh : ℝ) - (qSeriesRLower bh 10 : ℝ)) -
          ((al : ℝ) + (bl : ℝ) - (qSeriesRUpper (al + bl) 10 : ℝ))) := by
      have hr := Rat.cast_lt (K := ℝ).mpr hG_pos; push_cast at hr; exact hr
    by_cases hH_nn : 0 ≤ rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b
    · have hPH := mul_le_mul hP_le hH_le hH_nn (le_trans (le_of_lt hP_pos) hP_le)
      nlinarith
    · nlinarith [sq_pos_of_pos (lt_of_lt_of_le hdl_posR hdelta_ge)]

/-! ### Part 6: Asymptotic Quotient Bounds for `x ≥ 10` -/

private theorem large_quotient_bounds {x : ℝ} (hx : 10 ≤ x) :
    |fSeriesModel x - (x - 1 / 2 + 1 / (12 * x) + 1 / (24 * x ^ 2))| ≤ 1 / (25 * x ^ 3) ∧
    |rSeriesModel x - (x - 1 / 2 + 1 / (6 * x) + 1 / (12 * x ^ 2))| ≤ 1 / (20 * x ^ 3) ∧
    |phiSeriesModel x - (1 - 1 / (12 * x ^ 2) - 1 / (12 * x ^ 3))| ≤ 1 / (16 * x ^ 4) := by
  have hxpos : 0 < x := by linarith
  let z : ℝ := 1 / x
  have hz_pos : 0 < z := div_pos one_pos hxpos
  have hz_le : z ≤ 1 / 10 := by
    dsimp [z]; rw [div_le_iff₀ hxpos]; linarith
  have hS2_em := trigammaSeries_EM_enclosure (by linarith : 1 ≤ x)
  have hS3_em := reciprocalCubeSeries_EM_enclosure (by linarith : 1 ≤ x)
  let U : ℝ := 1 + z / 2 + z ^ 2 / 6
  let Pm : ℝ := U - z ^ 4 / 30
  let Vm : ℝ := 1 + z + z ^ 2 / 2 - z ^ 4 / 6
  let Vp : ℝ := Vm + z ^ 6 / 6
  let Fa : ℝ := 1 - z / 2 + z ^ 2 / 12 + z ^ 3 / 24
  let Ra : ℝ := 1 - z / 2 + z ^ 2 / 6 + z ^ 3 / 12
  let Qa : ℝ := 1 - z ^ 2 / 12 - z ^ 3 / 12
  have hS2_lo : z * Pm ≤ trigammaSeries x := by
    have : z * Pm = squareEMMain x := by
      dsimp [z, Pm, U, squareEMMain]; field_simp [ne_of_gt hxpos]; ring
    rw [this]; exact hS2_em.1
  have hS2_hi : trigammaSeries x ≤ z * U := by
    have h1 : squareEMMain x + squareEMBound x ≤ z * U := by
      dsimp [z, U, squareEMMain, squareEMBound]
      have h42 : 1 / (42 * x ^ 7) ≤ 1 / (30 * x ^ 5) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hx2 : (1 : ℝ) ≤ x ^ 2 := by nlinarith only [hx]
        have hx5 : 0 < x ^ 5 := pow_pos hxpos 5
        have hpow : x ^ 7 = x ^ 5 * x ^ 2 := by ring
        nlinarith only [hx2, hx5, hpow]
      have heq : 1 / x * (1 + 1 / x / 2 + (1 / x) ^ 2 / 6) =
          1 / x + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) := by
        field_simp [ne_of_gt hxpos]; ring
      linarith only [h42, heq]
    exact le_trans hS2_em.2 h1
  have hS3_lo : z ^ 2 * Vm ≤ 2 * reciprocalCubeSeries x := by
    have : z ^ 2 * Vm = 2 * cubeEMMain x := by
      dsimp [z, Vm, cubeEMMain]; field_simp [ne_of_gt hxpos]; ring
    rw [this]; linarith [hS3_em.1]
  have hS3_hi : 2 * reciprocalCubeSeries x ≤ z ^ 2 * Vp := by
    have : z ^ 2 * Vp = 2 * (cubeEMMain x + cubeEMBound x) := by
      dsimp [z, Vp, Vm, cubeEMMain, cubeEMBound]; field_simp [ne_of_gt hxpos]; ring
    rw [this]; linarith [hS3_em.2]
  have hU_pos : 0 < U := by dsimp [U]; positivity
  have hPm_pos : 0 < Pm := by dsimp [Pm, U]; nlinarith [pow_le_pow_left₀ (le_of_lt hz_pos) hz_le 4]
  have hVm_pos : 0 < Vm := by dsimp [Vm]; nlinarith [pow_le_pow_left₀ (le_of_lt hz_pos) hz_le 4]
  have hVp_pos : 0 < Vp := by dsimp only [Vp]; exact add_pos hVm_pos (by positivity)
  have hz2 : z ^ 2 ≤ 1 / 100 := by nlinarith
  have hz3 : z ^ 3 ≤ 1 / 1000 := by nlinarith
  have hz4 : z ^ 4 ≤ 1 / 10000 := by nlinarith
  have hz5 : z ^ 5 ≤ 1 / 100000 := by nlinarith
  have hz6 : z ^ 6 ≤ 1 / 1000000 := by nlinarith
  have hz7 : z ^ 7 ≤ 1 / 10000000 := by nlinarith
  -- 1. f bounds
  have hf_lo : (Fa - z ^ 4 / 25) * U ≤ 1 := by
    have h : 1 - (Fa - z ^ 4 / 25) * U = z ^ 4 * (24 * z ^ 2 + 47 * z + 19) / 3600 := by
      dsimp [Fa, U]; ring
    have : 0 ≤ z ^ 4 * (24 * z ^ 2 + 47 * z + 19) / 3600 := by positivity
    linarith
  have hf_hi : 1 ≤ (Fa + z ^ 4 / 25) * Pm := by
    have h : (Fa + z ^ 4 / 25) * Pm - 1 =
        -z ^ 4 * (24 * z ^ 4 + 25 * z ^ 3 - 70 * z ^ 2 - 785 * z - 745) / 18000 := by
      dsimp [Fa, Pm, U]; ring
    have hp : 24 * z ^ 4 + 25 * z ^ 3 - 70 * z ^ 2 - 785 * z - 745 ≤ 0 := by nlinarith
    have : 0 ≤ -z ^ 4 * (24 * z ^ 4 + 25 * z ^ 3 - 70 * z ^ 2 - 785 * z - 745) / 18000 := by
      have h1 : 0 ≤ z ^ 4 * (-(24 * z ^ 4 + 25 * z ^ 3 - 70 * z ^ 2 - 785 * z - 745)) :=
        mul_nonneg (pow_nonneg (le_of_lt hz_pos) 4) (by linarith)
      linarith
    linarith
  have hf_abs : |fSeriesModel x - (x - 1 / 2 + 1 / (12 * x) + 1 / (24 * x ^ 2))| ≤ 1 / (25 * x ^ 3) := by
    have h1 : x * (Fa - z ^ 4 / 25) ≤ fSeriesModel x := by
      unfold fSeriesModel reciprocalTrigammaSeries
      rw [← one_div, le_div_iff₀ (trigammaSeries_pos hxpos)]
      have hmul : x * (Fa - z ^ 4 / 25) * trigammaSeries x ≤ x * (Fa - z ^ 4 / 25) * (z * U) := by
        have hnn : 0 ≤ x * (Fa - z ^ 4 / 25) := by
          have : 0 ≤ Fa - z ^ 4 / 25 := by dsimp only [Fa]; nlinarith only [hz_pos, hz_le, hz2, hz3, hz4]
          exact mul_nonneg (le_of_lt hxpos) this
        exact mul_le_mul_of_nonneg_left hS2_hi hnn
      have hxz : x * (Fa - z ^ 4 / 25) * (z * U) = (Fa - z ^ 4 / 25) * U := by
        dsimp only [z]; field_simp [ne_of_gt hxpos]; ring
      exact le_trans hmul (by rw [hxz]; exact hf_lo)
    have h2 : fSeriesModel x ≤ x * (Fa + z ^ 4 / 25) := by
      unfold fSeriesModel reciprocalTrigammaSeries
      rw [← one_div, div_le_iff₀ (trigammaSeries_pos hxpos)]
      have hmul : x * (Fa + z ^ 4 / 25) * (z * Pm) ≤ x * (Fa + z ^ 4 / 25) * trigammaSeries x := by
        have hnn : 0 ≤ x * (Fa + z ^ 4 / 25) := by
          have : 0 ≤ Fa + z ^ 4 / 25 := by dsimp only [Fa]; nlinarith only [hz_pos, hz_le, hz2, hz3, hz4]
          exact mul_nonneg (le_of_lt hxpos) this
        exact mul_le_mul_of_nonneg_left hS2_lo hnn
      have hxz : x * (Fa + z ^ 4 / 25) * (z * Pm) = (Fa + z ^ 4 / 25) * Pm := by
        dsimp only [z]; field_simp [ne_of_gt hxpos]; ring
      exact le_trans hf_hi (by rw [← hxz]; exact hmul)
    have heq1 : x * (Fa - z ^ 4 / 25) = (x - 1 / 2 + 1 / (12 * x) + 1 / (24 * x ^ 2)) - 1 / (25 * x ^ 3) := by
      dsimp [Fa, z]; field_simp [ne_of_gt hxpos]; ring
    have heq2 : x * (Fa + z ^ 4 / 25) = (x - 1 / 2 + 1 / (12 * x) + 1 / (24 * x ^ 2)) + 1 / (25 * x ^ 3) := by
      dsimp [Fa, z]; field_simp [ne_of_gt hxpos]; ring
    rw [abs_le]; constructor <;> linarith only [h1, h2, heq1, heq2]
  -- 2. r bounds
  have hr_lo : (Ra - z ^ 4 / 20) * Vp ≤ Pm := by
    have h : Pm - (Ra - z ^ 4 / 20) * Vp =
        z ^ 4 * (3 * z ^ 6 - 5 * z ^ 5 - 13 * z ^ 4 + 35 * z ^ 3 - 41 * z ^ 2 - 27 * z + 6) / 360 := by
      dsimp [Ra, Pm, U, Vp, Vm]; ring
    have hp : 0 ≤ 3 * z ^ 6 - 5 * z ^ 5 - 13 * z ^ 4 + 35 * z ^ 3 - 41 * z ^ 2 - 27 * z + 6 := by nlinarith
    have : 0 ≤ z ^ 4 * (3 * z ^ 6 - 5 * z ^ 5 - 13 * z ^ 4 + 35 * z ^ 3 - 41 * z ^ 2 - 27 * z + 6) / 360 := by
      exact div_nonneg (mul_nonneg (pow_nonneg (le_of_lt hz_pos) 4) hp) (by norm_num)
    linarith
  have hr_hi : U ≤ (Ra + z ^ 4 / 20) * Vm := by
    have h : (Ra + z ^ 4 / 20) * Vm - U =
        -z ^ 4 * (3 * z ^ 4 + 5 * z ^ 3 + z ^ 2 - 63 * z - 18) / 360 := by
      dsimp [Ra, U, Vm]; ring
    have hp : 3 * z ^ 4 + 5 * z ^ 3 + z ^ 2 - 63 * z - 18 ≤ 0 := by nlinarith
    have : 0 ≤ -z ^ 4 * (3 * z ^ 4 + 5 * z ^ 3 + z ^ 2 - 63 * z - 18) / 360 := by
      have h1 : 0 ≤ z ^ 4 * (-(3 * z ^ 4 + 5 * z ^ 3 + z ^ 2 - 63 * z - 18)) :=
        mul_nonneg (pow_nonneg (le_of_lt hz_pos) 4) (by linarith)
      linarith
    linarith
  have hr_abs : |rSeriesModel x - (x - 1 / 2 + 1 / (6 * x) + 1 / (12 * x ^ 2))| ≤ 1 / (20 * x ^ 3) := by
    have h1 : x * (Ra - z ^ 4 / 20) ≤ rSeriesModel x := by
      unfold rSeriesModel
      rw [le_div_iff₀ (mul_pos (by norm_num) (reciprocalCubeSeries_pos_model hxpos))]
      have hnn : 0 ≤ x * (Ra - z ^ 4 / 20) := by
        have : 0 ≤ Ra - z ^ 4 / 20 := by dsimp only [Ra]; nlinarith only [hz_pos, hz_le, hz2, hz3, hz4]
        exact mul_nonneg (le_of_lt hxpos) this
      have hmul := mul_le_mul_of_nonneg_left hS3_hi hnn
      have hxz : x * (Ra - z ^ 4 / 20) * (z ^ 2 * Vp) = z * ((Ra - z ^ 4 / 20) * Vp) := by
        dsimp only [z]; field_simp [ne_of_gt hxpos]; ring
      have h2 := mul_le_mul_of_nonneg_left hr_lo (le_of_lt hz_pos)
      exact le_trans hmul (by rw [hxz]; exact le_trans h2 hS2_lo)
    have h2 : rSeriesModel x ≤ x * (Ra + z ^ 4 / 20) := by
      unfold rSeriesModel
      rw [div_le_iff₀ (mul_pos (by norm_num) (reciprocalCubeSeries_pos_model hxpos))]
      have hnn : 0 ≤ x * (Ra + z ^ 4 / 20) := by
        have : 0 ≤ Ra + z ^ 4 / 20 := by dsimp only [Ra]; nlinarith only [hz_pos, hz_le, hz2, hz3, hz4]
        exact mul_nonneg (le_of_lt hxpos) this
      have hmul := mul_le_mul_of_nonneg_left hS3_lo hnn
      have hxz : x * (Ra + z ^ 4 / 20) * (z ^ 2 * Vm) = z * ((Ra + z ^ 4 / 20) * Vm) := by
        dsimp only [z]; field_simp [ne_of_gt hxpos]; ring
      have h3 := mul_le_mul_of_nonneg_left hr_hi (le_of_lt hz_pos)
      exact le_trans hS2_hi (le_trans h3 (by rw [← hxz]; exact hmul))
    have heq1 : x * (Ra - z ^ 4 / 20) = (x - 1 / 2 + 1 / (6 * x) + 1 / (12 * x ^ 2)) - 1 / (20 * x ^ 3) := by
      dsimp [Ra, z]; field_simp [ne_of_gt hxpos]; ring
    have heq2 : x * (Ra + z ^ 4 / 20) = (x - 1 / 2 + 1 / (6 * x) + 1 / (12 * x ^ 2)) + 1 / (20 * x ^ 3) := by
      dsimp [Ra, z]; field_simp [ne_of_gt hxpos]; ring
    rw [abs_le]; constructor <;> linarith only [h1, h2, heq1, heq2]
  -- 3. φ bounds
  have hp_lo : (Qa - z ^ 4 / 16) * U ^ 2 ≤ Vm := by
    have h : Vm - (Qa - z ^ 4 / 16) * U ^ 2 = z ^ 5 * (3 * z ^ 3 + 22 * z ^ 2 + 91 * z + 216) / 1728 := by
      dsimp [Qa, U, Vm]; ring
    have : 0 ≤ z ^ 5 * (3 * z ^ 3 + 22 * z ^ 2 + 91 * z + 216) / 1728 := by positivity
    linarith
  have hp_hi : Vp ≤ (Qa + z ^ 4 / 16) * Pm ^ 2 := by
    have h : (Qa + z ^ 4 / 16) * Pm ^ 2 - Vp =
        z ^ 4 * (3 * z ^ 8 - 4 * z ^ 7 - 34 * z ^ 6 - 50 * z ^ 5 + 103 * z ^ 4 + 710 * z ^ 3 - 6565 * z ^ 2 - 1440 * z + 2520) / 43200 := by
      dsimp [Qa, Pm, U, Vp, Vm]; ring
    have hp : 0 ≤ 3 * z ^ 8 - 4 * z ^ 7 - 34 * z ^ 6 - 50 * z ^ 5 + 103 * z ^ 4 + 710 * z ^ 3 - 6565 * z ^ 2 - 1440 * z + 2520 := by
      nlinarith [pow_nonneg (le_of_lt hz_pos) 8, pow_nonneg (le_of_lt hz_pos) 4, pow_nonneg (le_of_lt hz_pos) 3]
    have : 0 ≤ z ^ 4 * (3 * z ^ 8 - 4 * z ^ 7 - 34 * z ^ 6 - 50 * z ^ 5 + 103 * z ^ 4 + 710 * z ^ 3 - 6565 * z ^ 2 - 1440 * z + 2520) / 43200 :=
      div_nonneg (mul_nonneg (pow_nonneg (le_of_lt hz_pos) 4) hp) (by norm_num)
    linarith
  have hp_abs : |phiSeriesModel x - (1 - 1 / (12 * x ^ 2) - 1 / (12 * x ^ 3))| ≤ 1 / (16 * x ^ 4) := by
    have h1 : Qa - z ^ 4 / 16 ≤ phiSeriesModel x := by
      unfold phiSeriesModel
      rw [le_div_iff₀ (sq_pos_of_pos (trigammaSeries_pos hxpos))]
      have hnn : 0 ≤ Qa - z ^ 4 / 16 := by dsimp only [Qa]; nlinarith only [hz_pos, hz_le, hz2, hz3, hz4]
      have hsq : trigammaSeries x ^ 2 ≤ (z * U) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt (trigammaSeries_pos hxpos)) hS2_hi 2
      have hmul := mul_le_mul_of_nonneg_left hsq hnn
      have h2 := mul_le_mul_of_nonneg_left hp_lo (sq_nonneg z)
      have heq : (Qa - z ^ 4 / 16) * (z * U) ^ 2 = z ^ 2 * ((Qa - z ^ 4 / 16) * U ^ 2) := by ring
      exact le_trans hmul (by rw [heq]; exact le_trans h2 hS3_lo)
    have h2 : phiSeriesModel x ≤ Qa + z ^ 4 / 16 := by
      unfold phiSeriesModel
      rw [div_le_iff₀ (sq_pos_of_pos (trigammaSeries_pos hxpos))]
      have hnn : 0 ≤ Qa + z ^ 4 / 16 := by dsimp only [Qa]; nlinarith only [hz_pos, hz_le, hz2, hz3, hz4]
      have hsq : (z * Pm) ^ 2 ≤ trigammaSeries x ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg (le_of_lt hz_pos) (le_of_lt hPm_pos)) hS2_lo 2
      have hmul := mul_le_mul_of_nonneg_left hsq hnn
      have h3 := mul_le_mul_of_nonneg_left hp_hi (sq_nonneg z)
      have heq : (Qa + z ^ 4 / 16) * (z * Pm) ^ 2 = z ^ 2 * ((Qa + z ^ 4 / 16) * Pm ^ 2) := by ring
      exact le_trans hS3_hi (le_trans h3 (by rw [← heq]; exact hmul))
    have heq1 : Qa - z ^ 4 / 16 = (1 - 1 / (12 * x ^ 2) - 1 / (12 * x ^ 3)) - 1 / (16 * x ^ 4) := by
      dsimp [Qa, z]; field_simp [ne_of_gt hxpos]; ring
    have heq2 : Qa + z ^ 4 / 16 = (1 - 1 / (12 * x ^ 2) - 1 / (12 * x ^ 3)) + 1 / (16 * x ^ 4) := by
      dsimp [Qa, z]; field_simp [ne_of_gt hxpos]; ring
    rw [abs_le]; constructor <;> linarith only [h1, h2, heq1, heq2]
  exact ⟨hf_abs, hr_abs, hp_abs⟩

/-- `x - r(x) < 1/2` for all `x > 0`. -/
private theorem sub_rSeriesModel_lt_half {x : ℝ} (hx : 0 < x) :
    x - rSeriesModel x < 1 / 2 := by
  have haux : ∀ M : ℝ, 10 ≤ M → x ≤ M → x - rSeriesModel x < 1 / 2 := by
    intro M hM10 hxM
    have hmono := sub_rSeriesModel_monotone hx hxM
    have hr := (large_quotient_bounds hM10).2.1
    rw [abs_le] at hr
    have hMpos : 0 < M := by linarith only [hM10]
    have htail : 1 / (20 * M ^ 3) < 1 / (6 * M) + 1 / (12 * M ^ 2) := by
      have : 1 / (20 * M ^ 3) < 1 / (6 * M) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hM2 : (100 : ℝ) ≤ M ^ 2 := by nlinarith only [hM10]
        have hpow : M ^ 3 = M * M ^ 2 := by ring
        nlinarith only [hMpos, hM2, hpow]
      linarith only [this, div_pos one_pos (by positivity : 0 < 12 * M ^ 2)]
    linarith only [hmono, hr.1, htail]
  exact haux (max x 10 + 1) (by linarith [le_max_right x 10]) (by linarith [le_max_left x 10])

/-- `x - f(x) < 1/2` for all `x > 0`. -/
private theorem sub_fSeriesModel_lt_half_all {x : ℝ} (hx : 0 < x) :
    x - fSeriesModel x < 1 / 2 := by
  by_cases h1 : 1 ≤ x
  · exact sub_fSeriesModel_lt_half h1
  · exact lt_of_le_of_lt (sub_fSeriesModel_monotone hx (le_of_lt (lt_of_not_ge h1)))
      (sub_fSeriesModel_lt_half (le_refl 1))

/-! ### Part 7: Regime 4 — Mixed Tail (`a ≥ 1000, b ∈ [1/100, 10]`) -/

def betaGInfLeafCheck (bLo bHi : ℚ) : Bool :=
  let Bl := bLo - qSeriesFUpper bLo 10
  let Cu := bHi - qSeriesRLower bHi 10
  let ph := qSeriesPhiUpper bHi 10 10
  decide (0 < bLo ∧ 0 < bHi ∧ 0 < Bl ∧ (1 / 25000 : ℚ) < 2 * Bl ^ 2 - ph * Cu)

private theorem betaGInfLeavesV29_valid :
    checkContiguous1D betaGInfLeafCheck (1 / 100) 10 betaGInfLeavesV29 = true := by
  native_decide

private theorem betaGap_pos_mixed_tail {a b : ℝ} (ha : 1000 ≤ a) (hb1 : 1 / 100 ≤ b) (hb10 : b ≤ 10) :
    0 < BetaCurvature.betaGapNumerator
        (additiveIncrement fSeriesModel a b)
        (phiSeriesModel a) (phiSeriesModel b)
        (fSeriesModel a) (fSeriesModel b)
        (fSeriesModel (a + b)) (phiSeriesModel (a + b)) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  rw [betaGapNumerator_eq_G ha_pos hb_pos]
  -- 1. G_inf(b) > 1/25000 from 86-leaf cover
  obtain ⟨bl, bh, hp, hblb, hbbh⟩ := exists_of_checkContiguous1D (x := b) betaGInfLeavesV29_valid
    (by push_cast; linarith) (by push_cast; linarith)
  simp only [betaGInfLeafCheck, decide_eq_true_eq] at hp
  rcases hp with ⟨hblp, hbhp, hBl_pos, hGinf_q⟩
  have hblR : (0 : ℝ) < (bl : ℝ) := by exact_mod_cast hblp
  have hbhR : (0 : ℝ) < (bh : ℝ) := by exact_mod_cast hbhp
  have hBl_posR : 0 < (bl : ℝ) - (qSeriesFUpper bl 10 : ℝ) := by
    have hr := Rat.cast_lt (K := ℝ).mpr hBl_pos; push_cast at hr; exact hr
  have hB_ge : (bl : ℝ) - (qSeriesFUpper bl 10 : ℝ) ≤ b - fSeriesModel b :=
    le_trans (by linarith [fSeriesModel_le_qSeriesFUpper hblp]) (sub_fSeriesModel_monotone hblR hblb)
  have hC_le : b - rSeriesModel b ≤ (bh : ℝ) - (qSeriesRLower bh 10 : ℝ) :=
    le_trans (sub_rSeriesModel_monotone hb_pos hbbh) (by linarith [qSeriesRLower_le_rSeriesModel hbhp])
  have hph_le : phiSeriesModel b ≤ (qSeriesPhiUpper bh 10 10 : ℝ) :=
    le_trans (phiSeriesModel_le_of_le_positive hb_pos hbhR hbbh) (phiSeriesModel_le_qSeriesPhiUpper hbhp)
  have hC_pos : 0 < b - rSeriesModel b := by
    let ε : ℝ := min (b / 2) (1 / 2)
    have hε : 0 < ε := lt_min (half_pos hb_pos) (by norm_num)
    have hε_le_b : ε ≤ b := le_trans (min_le_left _ _) (by linarith)
    have hε_le_half : ε ≤ 1 / 2 := min_le_right _ _
    have hS2_ub : trigammaSeries ε ≤ 1 / ε ^ 2 + 2 := trigammaSeries_le_inv_sq_add_two hε
    have hS3_lb : 1 / ε ^ 3 ≤ reciprocalCubeSeries ε := by
      rw [reciprocalCubeSeries_eq_inv_cube_add_shift hε]
      linarith [reciprocalCubeSeries_pos_model (by linarith : 0 < ε + 1)]
    have hr_lt : rSeriesModel ε < ε := by
      unfold rSeriesModel
      rw [div_lt_iff₀ (mul_pos (by norm_num) (reciprocalCubeSeries_pos_model hε))]
      have h1 : 2 / ε ^ 2 ≤ 2 * (ε * reciprocalCubeSeries ε) := by
        have := mul_le_mul_of_nonneg_left hS3_lb (le_of_lt (mul_pos (by norm_num : (0 : ℝ) < 2) hε))
        have heq : 2 * ε * (1 / ε ^ 3) = 2 / ε ^ 2 := by field_simp [ne_of_gt hε]; ring
        linarith
      have h2 : 1 / ε ^ 2 + 2 < 2 / ε ^ 2 := by
        have hlt : 2 < 1 / ε ^ 2 := by
          rw [lt_div_iff₀ (sq_pos_of_pos hε)]; nlinarith
        have hsplit : 2 / ε ^ 2 = 1 / ε ^ 2 + 1 / ε ^ 2 := by ring
        linarith
      linarith
    exact lt_of_lt_of_le (sub_pos.mpr hr_lt) (sub_rSeriesModel_monotone hε hε_le_b)
  -- Clean proof of G_inf(b) > 1/25000 without needing hC_pos:
  have hGinf_gt : (1 / 25000 : ℝ) < 2 * (b - fSeriesModel b) ^ 2 - phiSeriesModel b * (b - rSeriesModel b) := by
    have hr := Rat.cast_lt (K := ℝ).mpr hGinf_q; push_cast at hr
    by_cases hC_nn : 0 ≤ b - rSeriesModel b
    · have hmul := mul_le_mul hph_le hC_le hC_nn (le_trans (le_of_lt (phiSeriesModel_pos hb_pos)) hph_le)
      nlinarith
    · push_neg at hC_nn
      have hphi_pos : 0 < phiSeriesModel b := phiSeriesModel_pos hb_pos
      nlinarith [mul_neg_of_pos_of_neg hphi_pos hC_nn, sq_pos_of_pos hBl_posR]
  -- 2. Error bounds using large_quotient_bounds at a and a + b
  have hqa := large_quotient_bounds (by linarith : 10 ≤ a)
  have hqs := large_quotient_bounds (by linarith : 10 ≤ a + b)
  let δf : ℝ := additiveIncrement fSeriesModel a b - (b - fSeriesModel b)
  let δr : ℝ := (rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b) - (b - rSeriesModel b)
  have hδf_abs : |δf| ≤ 84 / (100 * a ^ 2) := by
    have hf0 : ((a + b) - 1 / 2 + 1 / (12 * (a + b)) + 1 / (24 * (a + b) ^ 2)) -
        (a - 1 / 2 + 1 / (12 * a) + 1 / (24 * a ^ 2)) - b =
        -(b / (12 * a * (a + b)) + b * (2 * a + b) / (24 * a ^ 2 * (a + b) ^ 2)) := by
      field_simp [ne_of_gt ha_pos, ne_of_gt (by linarith : 0 < a + b)]; ring
    have hsplit : δf = (fSeriesModel (a + b) - ((a + b) - 1 / 2 + 1 / (12 * (a + b)) + 1 / (24 * (a + b) ^ 2))) -
        (fSeriesModel a - (a - 1 / 2 + 1 / (12 * a) + 1 / (24 * a ^ 2))) -
        (b / (12 * a * (a + b)) + b * (2 * a + b) / (24 * a ^ 2 * (a + b) ^ 2)) := by
      dsimp [δf, additiveIncrement]; linarith [hf0]
    have h1 := hqs.1
    have h2 := hqa.1
    rw [abs_le] at h1 h2 ⊢
    have hb1 : b / (12 * a * (a + b)) ≤ 10 / (12 * a ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hb2 : b * (2 * a + b) / (24 * a ^ 2 * (a + b) ^ 2) ≤ 21 / (24000 * a ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnum : b * (2 * a + b) ≤ 21 * a := by nlinarith
      have hden : 1000 * a ≤ (a + b) ^ 2 := by nlinarith
      have h1 : b * (2 * a + b) * (24000 * a ^ 2) ≤ (21 * a) * (24000 * a ^ 2) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      have h2 : (21 * a) * (24000 * a ^ 2) ≤ 21 * (24 * a ^ 2 * (a + b) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 21 * (24 * a ^ 2))
        linarith
      linarith
    have he1 : 1 / (25 * (a + b) ^ 3) ≤ 1 / (25000 * a ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos ha_pos 2]
    have he2 : 1 / (25 * a ^ 3) ≤ 1 / (25000 * a ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos ha_pos 2]
    have hpos_m : 0 ≤ b / (12 * a * (a + b)) + b * (2 * a + b) / (24 * a ^ 2 * (a + b) ^ 2) := by positivity
    have hsum : 10 / (12 * a ^ 2) + 21 / (24000 * a ^ 2) + 1 / (25000 * a ^ 2) + 1 / (25000 * a ^ 2) ≤ 84 / (100 * a ^ 2) := by
      have heqL : 10 / (12 * a ^ 2) + 21 / (24000 * a ^ 2) + 1 / (25000 * a ^ 2) + 1 / (25000 * a ^ 2) =
          (10 / 12 + 21 / 24000 + 2 / 25000) / a ^ 2 := by ring
      have heqR : 84 / (100 * a ^ 2) = (84 / 100) / a ^ 2 := by ring
      rw [heqL, heqR]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg a)
    have hsum2 : 1 / (25000 * a ^ 2) + 1 / (25000 * a ^ 2) ≤ 84 / (100 * a ^ 2) := by
      have : 0 ≤ 10 / (12 * a ^ 2) + 21 / (24000 * a ^ 2) := by positivity
      linarith
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hδr_abs : |δr| ≤ 167 / (100 * a ^ 2) := by
    have hr0 : ((a + b) - 1 / 2 + 1 / (6 * (a + b)) + 1 / (12 * (a + b) ^ 2)) -
        (a - 1 / 2 + 1 / (6 * a) + 1 / (12 * a ^ 2)) - b =
        -(b / (6 * a * (a + b)) + b * (2 * a + b) / (12 * a ^ 2 * (a + b) ^ 2)) := by
      field_simp [ne_of_gt ha_pos, ne_of_gt (by linarith : 0 < a + b)]; ring
    have hsplit : δr = (rSeriesModel (a + b) - ((a + b) - 1 / 2 + 1 / (6 * (a + b)) + 1 / (12 * (a + b) ^ 2))) -
        (rSeriesModel a - (a - 1 / 2 + 1 / (6 * a) + 1 / (12 * a ^ 2))) -
        (b / (6 * a * (a + b)) + b * (2 * a + b) / (12 * a ^ 2 * (a + b) ^ 2)) := by
      dsimp [δr]; linarith [hr0]
    have h1 := hqs.2.1
    have h2 := hqa.2.1
    rw [abs_le] at h1 h2 ⊢
    have hb1 : b / (6 * a * (a + b)) ≤ 10 / (6 * a ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have hb2 : b * (2 * a + b) / (12 * a ^ 2 * (a + b) ^ 2) ≤ 21 / (12000 * a ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hnum : b * (2 * a + b) ≤ 21 * a := by nlinarith
      have hden : 1000 * a ≤ (a + b) ^ 2 := by nlinarith
      have h1 : b * (2 * a + b) * (12000 * a ^ 2) ≤ (21 * a) * (12000 * a ^ 2) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      have h2 : (21 * a) * (12000 * a ^ 2) ≤ 21 * (12 * a ^ 2 * (a + b) ^ 2) := by
        have := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 21 * (12 * a ^ 2))
        linarith
      linarith
    have he1 : 1 / (20 * (a + b) ^ 3) ≤ 1 / (20000 * a ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos ha_pos 2]
    have he2 : 1 / (20 * a ^ 3) ≤ 1 / (20000 * a ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith [pow_pos ha_pos 2]
    have hpos_m : 0 ≤ b / (6 * a * (a + b)) + b * (2 * a + b) / (12 * a ^ 2 * (a + b) ^ 2) := by positivity
    have hsum : 10 / (6 * a ^ 2) + 21 / (12000 * a ^ 2) + 1 / (20000 * a ^ 2) + 1 / (20000 * a ^ 2) ≤ 167 / (100 * a ^ 2) := by
      have heqL : 10 / (6 * a ^ 2) + 21 / (12000 * a ^ 2) + 1 / (20000 * a ^ 2) + 1 / (20000 * a ^ 2) =
          (10 / 6 + 21 / 12000 + 2 / 20000) / a ^ 2 := by ring
      have heqR : 167 / (100 * a ^ 2) = (167 / 100) / a ^ 2 := by ring
      rw [heqL, heqR]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg a)
    have hsum2 : 1 / (20000 * a ^ 2) + 1 / (20000 * a ^ 2) ≤ 167 / (100 * a ^ 2) := by
      have : 0 ≤ 10 / (6 * a ^ 2) + 21 / (12000 * a ^ 2) := by positivity
      linarith
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hP_diff : |phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) - phiSeriesModel b| ≤ 2 / (5 * a ^ 2) := by
    have h1a : 1 - phiSeriesModel a ≤ 1 / (5 * a ^ 2) := one_sub_phiSeriesModel_le_inv_five_sq (by linarith)
    have h1s : 1 - phiSeriesModel (a + b) ≤ 1 / (5 * a ^ 2) :=
      le_trans (one_sub_phiSeriesModel_le_inv_five_sq (by linarith only [ha, hb1])) (by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith only [ha_pos, hb_pos])
    have hpa1 := phiSeriesModel_lt_one ha_pos
    have hpb1 := phiSeriesModel_lt_one hb_pos
    have hps1 := phiSeriesModel_lt_one (add_pos ha_pos hb_pos)
    have hpa0 := phiSeriesModel_pos ha_pos
    have hpb0 := phiSeriesModel_pos hb_pos
    have hps0 := phiSeriesModel_pos (add_pos ha_pos hb_pos)
    have hle0 : phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) ≤ phiSeriesModel b := by
      have h1 : phiSeriesModel a * phiSeriesModel b ≤ phiSeriesModel b := by nlinarith only [hpa1, hpb0]
      have h2 : phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) ≤
          phiSeriesModel a * phiSeriesModel b * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt hps1) (mul_nonneg (le_of_lt hpa0) (le_of_lt hpb0))
      linarith only [h1, h2]
    have hge : phiSeriesModel b - phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) ≤
        (1 - phiSeriesModel a) + (1 - phiSeriesModel (a + b)) := by
      have hprod : 1 - phiSeriesModel a * phiSeriesModel (a + b) ≤
          (1 - phiSeriesModel a) + (1 - phiSeriesModel (a + b)) := by nlinarith only [hpa1, hps1]
      have hpa_ps : phiSeriesModel a * phiSeriesModel (a + b) ≤ 1 := by
        have h1 : phiSeriesModel a * phiSeriesModel (a + b) ≤ phiSeriesModel a * 1 :=
          mul_le_mul_of_nonneg_left (le_of_lt hps1) (le_of_lt hpa0)
        linarith only [h1, hpa1]
      have hmul : phiSeriesModel b * (1 - phiSeriesModel a * phiSeriesModel (a + b)) ≤
          1 * (1 - phiSeriesModel a * phiSeriesModel (a + b)) :=
        mul_le_mul_of_nonneg_right (le_of_lt hpb1) (by linarith only [hpa_ps])
      have hring : phiSeriesModel b - phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) =
          phiSeriesModel b * (1 - phiSeriesModel a * phiSeriesModel (a + b)) := by ring
      linarith only [hprod, hmul, hring]
    have h25 : 1 / (5 * a ^ 2) + 1 / (5 * a ^ 2) = 2 / (5 * a ^ 2) := by ring
    have hpos25 : 0 ≤ 2 / (5 * a ^ 2) := by positivity
    rw [abs_le]; constructor <;> linarith only [hle0, hge, h1a, h1s, h25, hpos25]
  -- Combine |G - G_inf| ≤ 2|δf|(Δ + B) + |P - φ(b)| |H| + φ(b) |δr| < 4 / a² ≤ 4/1000000 < 1/25000
  have hD_lt : additiveIncrement fSeriesModel a b < 1 / 2 := by
    unfold additiveIncrement
    have h1 := sub_fSeriesModel_lt_half_all hb_pos
    have h2 := sub_fSeriesModel_monotone ha_pos (by linarith : a ≤ a + b)
    linarith
  have hB_lt : b - fSeriesModel b < 1 / 2 := sub_fSeriesModel_lt_half_all hb_pos
  have hD_pos : 0 < additiveIncrement fSeriesModel a b := fSeriesModel_superadditive ha_pos hb_pos
  have hB_pos : 0 < b - fSeriesModel b := sub_fSeriesModel_pos hb_pos
  have hH_lt : rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b < 1 / 2 := by
    have h1 := sub_rSeriesModel_lt_half hb_pos
    have h2 := sub_rSeriesModel_monotone ha_pos (by linarith : a ≤ a + b)
    linarith
  have hH_abs : |rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b| < 1 / 2 := by
    rw [abs_lt]; constructor
    · -- H > -1/2 since H = (b - r(b)) + δr ≥ -1.67/a² > -1/2 (in fact H > 0!)
      have h1 : -(167 / (100 * a ^ 2)) ≤ δr := (abs_le.mp hδr_abs).1
      have h2 : 0 ≤ b - rSeriesModel b := by linarith [hC_pos]
      have h3 : 167 / (100 * a ^ 2) < 1 / 2 := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith only [ha]
      dsimp [δr] at h1; linarith
    · exact hH_lt
  have hdiff_id : (2 * (additiveIncrement fSeriesModel a b) ^ 2 -
      (phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b)) *
        (rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b)) -
      (2 * (b - fSeriesModel b) ^ 2 - phiSeriesModel b * (b - rSeriesModel b)) =
      2 * δf * (additiveIncrement fSeriesModel a b + (b - fSeriesModel b)) -
      (phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) - phiSeriesModel b) *
        (rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b) -
      phiSeriesModel b * δr := by
    dsimp [δf, δr]; ring
  have h1 : |2 * δf * (additiveIncrement fSeriesModel a b + (b - fSeriesModel b))| ≤ 168 / (100 * a ^ 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (add_pos hD_pos hB_pos)]
    have hmul := mul_le_mul_of_nonneg_left (show additiveIncrement fSeriesModel a b + (b - fSeriesModel b) ≤ 1 by linarith)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg δf))
    have h168 : 2 * (84 / (100 * a ^ 2)) = 168 / (100 * a ^ 2) := by ring
    linarith
  have h2 : |(phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) - phiSeriesModel b) *
      (rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b)| ≤ 1 / (5 * a ^ 2) := by
    rw [abs_mul]
    have hmul := mul_le_mul hP_diff (le_of_lt hH_abs) (abs_nonneg _) (by positivity)
    have h15 : 2 / (5 * a ^ 2) * (1 / 2) = 1 / (5 * a ^ 2) := by ring
    linarith
  have h3 : |phiSeriesModel b * δr| ≤ 167 / (100 * a ^ 2) := by
    rw [abs_mul, abs_of_pos (phiSeriesModel_pos hb_pos)]
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt (phiSeriesModel_lt_one hb_pos)) (abs_nonneg δr)
    linarith
  have h4 : 168 / (100 * a ^ 2) + 1 / (5 * a ^ 2) + 167 / (100 * a ^ 2) < 1 / 25000 := by
    have : 168 / (100 * a ^ 2) + 1 / (5 * a ^ 2) + 167 / (100 * a ^ 2) = 355 / (100 * a ^ 2) := by ring
    rw [this, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [ha]
  rw [abs_le] at h1 h2 h3
  have heq : 2 * (additiveIncrement fSeriesModel a b) ^ 2 -
      (phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b)) *
        (rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b) =
      (2 * (b - fSeriesModel b) ^ 2 - phiSeriesModel b * (b - rSeriesModel b)) +
      2 * δf * (additiveIncrement fSeriesModel a b + (b - fSeriesModel b)) -
      (phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) - phiSeriesModel b) *
        (rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b) -
      phiSeriesModel b * δr := by
    dsimp only [δf, δr]; ring
  rw [heq]
  have hs1 : (2 * (b - fSeriesModel b) ^ 2 - phiSeriesModel b * (b - rSeriesModel b)) - 168 / (100 * a ^ 2) ≤
      (2 * (b - fSeriesModel b) ^ 2 - phiSeriesModel b * (b - rSeriesModel b)) +
        2 * δf * (additiveIncrement fSeriesModel a b + (b - fSeriesModel b)) := by
    rw [sub_eq_add_neg]; exact add_le_add_left h1.1 _
  have hs2 := sub_le_sub hs1 h2.2
  have hs3 := sub_le_sub hs2 h3.2
  have hlt : 0 < (2 * (b - fSeriesModel b) ^ 2 - phiSeriesModel b * (b - rSeriesModel b)) -
      168 / (100 * a ^ 2) - 1 / (5 * a ^ 2) - 167 / (100 * a ^ 2) := by
    linarith only [hGinf_gt, h4]
  exact lt_of_lt_of_le hlt hs3

/-! ### Part 8: Regime 5 — Both Large (`a ≥ 10, b ≥ 10`) -/

private theorem betaGap_pos_large_large {a b : ℝ} (ha : 10 ≤ a) (hb : 10 ≤ b) (hab : a ≤ b) :
    0 < BetaCurvature.betaGapNumerator
        (additiveIncrement fSeriesModel a b)
        (phiSeriesModel a) (phiSeriesModel b)
        (fSeriesModel a) (fSeriesModel b)
        (fSeriesModel (a + b)) (phiSeriesModel (a + b)) := by
  have ha_pos : 0 < a := by linarith
  have hb_pos : 0 < b := by linarith
  have hs_pos : 0 < a + b := by linarith
  rw [betaGapNumerator_eq_G ha_pos hb_pos]
  let s : ℝ := a + b
  let C : ℝ := 1 / a + 1 / b - 1 / s
  let J : ℝ := 1 / a ^ 2 + 1 / b ^ 2 - 1 / s ^ 2
  let D0 : ℝ := 1 / 2 - C / 12 - J / 24
  let H0 : ℝ := 1 / 2 - C / 6 - J / 12
  let φ0 : ℝ → ℝ := fun x => 1 - 1 / (12 * x ^ 2) - 1 / (12 * x ^ 3)
  let P0 : ℝ := φ0 a * φ0 b * φ0 s
  let G0 : ℝ := 2 * D0 ^ 2 - P0 * H0
  have hC_pos : 0 < C := by
    dsimp [C, s]; have : 1 / s < 1 / a := by rw [div_lt_div_iff₀ hs_pos ha_pos]; linarith
    linarith [div_pos one_pos hb_pos]
  have hC_le : C ≤ 2 / a := by
    dsimp [C, s]
    have hba : 1 / b ≤ 1 / a := by rw [div_le_div_iff₀ hb_pos ha_pos]; linarith
    have h2a : 1 / a + 1 / a = 2 / a := by ring
    linarith [div_pos one_pos hs_pos]
  have hC_ge : 1 / (2 * a) ≤ C := by
    dsimp [C, s]
    have h1 : 1 / a - 1 / (a + b) = b / (a * (a + b)) := by field_simp [ne_of_gt ha_pos, ne_of_gt hs_pos]
    have h2 : 1 / (2 * a) ≤ b / (a * (a + b)) := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    linarith [div_pos one_pos hb_pos]
  have hJ_pos : 0 < J := by
    dsimp [J, s]; have : 1 / s ^ 2 < 1 / a ^ 2 := by rw [div_lt_div_iff₀ (sq_pos_of_pos hs_pos) (sq_pos_of_pos ha_pos)]; nlinarith
    linarith [div_pos one_pos (sq_pos_of_pos hb_pos)]
  have hJ_le : J ≤ 2 / a ^ 2 := by
    dsimp [J, s]
    have hba : 1 / b ^ 2 ≤ 1 / a ^ 2 := by rw [div_le_div_iff₀ (sq_pos_of_pos hb_pos) (sq_pos_of_pos ha_pos)]; nlinarith
    have h2a : 1 / a ^ 2 + 1 / a ^ 2 = 2 / a ^ 2 := by ring
    linarith [div_pos one_pos (sq_pos_of_pos hs_pos)]
  have hH0_ge : (465 / 1000 : ℝ) ≤ H0 := by
    dsimp [H0]
    have h1 : C ≤ 2 / 10 := le_trans hC_le (by rw [div_le_div_iff₀ ha_pos (by norm_num)]; linarith)
    have h2 : J ≤ 2 / 100 := le_trans hJ_le (by rw [div_le_div_iff₀ (sq_pos_of_pos ha_pos) (by norm_num)]; nlinarith)
    linarith
  have hφ0_bounds : ∀ x : ℝ, 10 ≤ x → 0 < φ0 x ∧ φ0 x < 1 := by
    intro x hx; dsimp [φ0]
    have h1 : 1 / (12 * x ^ 2) ≤ 1 / 1200 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have h2 : 1 / (12 * x ^ 3) ≤ 1 / 12000 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [pow_pos (by linarith : 0 < x) 2]
    constructor <;> linarith [div_pos one_pos (by positivity : 0 < 12 * x ^ 2), div_pos one_pos (by positivity : 0 < 12 * x ^ 3)]
  have h1_sub_P0 : 1 / (12 * a ^ 2) ≤ 1 - P0 := by
    have hpa := hφ0_bounds a ha
    have hpb := hφ0_bounds b hb
    have hps := hφ0_bounds s (by dsimp [s]; linarith)
    have hP0_le : P0 ≤ φ0 a := by
      dsimp [P0]
      have h1 : φ0 a * φ0 b ≤ φ0 a := by nlinarith
      have h2 : φ0 a * φ0 b * φ0 s ≤ φ0 a * φ0 b * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt hps.2) (mul_nonneg (le_of_lt hpa.1) (le_of_lt hpb.1))
      linarith
    have h1 : 1 / (12 * a ^ 2) ≤ 1 - φ0 a := by dsimp only [φ0]; linarith only [div_pos one_pos (by positivity : 0 < 12 * a ^ 3)]
    exact le_trans h1 (sub_le_sub_left hP0_le 1)
  have hG0_lb : (19 / 450 : ℝ) / a ^ 2 ≤ G0 := by
    let δ : ℝ := C / 6 + J / 12
    have hG0_eq : G0 = H0 * (1 - P0) + δ ^ 2 / 2 := by dsimp [G0, D0, H0, δ]; ring
    rw [hG0_eq]
    have hδ_ge : 1 / (12 * a) ≤ δ := by
      dsimp only [δ]
      calc 1 / (12 * a) = (1 / (2 * a)) / 6 := by ring
        _ ≤ C / 6 := div_le_div_of_nonneg_right hC_ge (by norm_num)
        _ ≤ C / 6 + J / 12 := le_add_of_nonneg_right (div_nonneg (le_of_lt hJ_pos) (by norm_num))
    have hδ2 : 1 / (288 * a ^ 2) ≤ δ ^ 2 / 2 := by
      have hsq : (1 / (12 * a)) ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity) hδ_ge 2
      have heq : (1 / (12 * a)) ^ 2 / 2 = 1 / (288 * a ^ 2) := by ring
      linarith only [hsq, heq]
    have hH0_nn : 0 ≤ H0 := le_trans (by norm_num) hH0_ge
    have hH1P : (465 / 1000 : ℝ) * (1 / (12 * a ^ 2)) ≤ H0 * (1 - P0) :=
      mul_le_mul hH0_ge h1_sub_P0 (by positivity) hH0_nn
    have hsum : (465 / 1000 : ℝ) * (1 / (12 * a ^ 2)) + 1 / (288 * a ^ 2) = (19 / 450 : ℝ) / a ^ 2 := by ring
    linarith only [hδ2, hH1P, hsum]
  -- Error bounds from large_quotient_bounds
  have hqa := large_quotient_bounds ha
  have hqb := large_quotient_bounds hb
  have hqs := large_quotient_bounds (by dsimp [s]; linarith : 10 ≤ s)
  have hΔ_err : |additiveIncrement fSeriesModel a b - D0| ≤ 17 / (200 * a ^ 3) := by
    have h1 := hqa.1; have h2 := hqb.1; have h3 := hqs.1
    rw [abs_le] at h1 h2 h3 ⊢
    have ha3_le_b3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (le_of_lt ha_pos) hab 3
    have h8a3_le_s3 : 8 * a ^ 3 ≤ s ^ 3 := by
      have h := pow_le_pow_left₀ (by positivity) (by dsimp [s]; linarith : 2 * a ≤ s) 3
      have h2a3 : (2 * a) ^ 3 = 8 * a ^ 3 := by ring
      linarith
    have hb3 : 1 / (25 * b ^ 3) ≤ 1 / (25 * a ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hs3 : 1 / (25 * s ^ 3) ≤ 1 / (200 * a ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hD0_eq : D0 = (s - 1 / 2 + 1 / (12 * s) + 1 / (24 * s ^ 2)) -
        (a - 1 / 2 + 1 / (12 * a) + 1 / (24 * a ^ 2)) -
        (b - 1 / 2 + 1 / (12 * b) + 1 / (24 * b ^ 2)) := by
      dsimp [D0, C, J, s]; field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos, ne_of_gt hs_pos]; ring
    have h17 : 1 / (25 * a ^ 3) + 1 / (25 * a ^ 3) + 1 / (200 * a ^ 3) = 17 / (200 * a ^ 3) := by ring
    unfold additiveIncrement; change _ ≤ fSeriesModel s - fSeriesModel a - fSeriesModel b - D0 ∧ _
    rw [hD0_eq]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hH_err : |(rSeriesModel s - rSeriesModel a - rSeriesModel b) - H0| ≤ 17 / (160 * a ^ 3) := by
    have h1 := hqa.2.1; have h2 := hqb.2.1; have h3 := hqs.2.1
    rw [abs_le] at h1 h2 h3 ⊢
    have ha3_le_b3 : a ^ 3 ≤ b ^ 3 := pow_le_pow_left₀ (le_of_lt ha_pos) hab 3
    have h8a3_le_s3 : 8 * a ^ 3 ≤ s ^ 3 := by
      have h := pow_le_pow_left₀ (by positivity) (by dsimp [s]; linarith : 2 * a ≤ s) 3
      have h2a3 : (2 * a) ^ 3 = 8 * a ^ 3 := by ring
      linarith
    have hb3 : 1 / (20 * b ^ 3) ≤ 1 / (20 * a ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hs3 : 1 / (20 * s ^ 3) ≤ 1 / (160 * a ^ 3) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hH0_eq : H0 = (s - 1 / 2 + 1 / (6 * s) + 1 / (12 * s ^ 2)) -
        (a - 1 / 2 + 1 / (6 * a) + 1 / (12 * a ^ 2)) -
        (b - 1 / 2 + 1 / (6 * b) + 1 / (12 * b ^ 2)) := by
      dsimp [H0, C, J, s]; field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos, ne_of_gt hs_pos]; ring
    have h17 : 1 / (20 * a ^ 3) + 1 / (20 * a ^ 3) + 1 / (160 * a ^ 3) = 17 / (160 * a ^ 3) := by ring
    rw [hH0_eq]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hP_err : |phiSeriesModel a * phiSeriesModel b * phiSeriesModel s - P0| ≤ 33 / (256 * a ^ 4) := by
    have h1 := hqa.2.2; have h2 := hqb.2.2; have h3 := hqs.2.2
    have hpa := hφ0_bounds a ha; have hpb := hφ0_bounds b hb; have hps := hφ0_bounds s (by dsimp [s]; linarith)
    have hident : phiSeriesModel a * phiSeriesModel b * phiSeriesModel s - P0 =
        (phiSeriesModel a - φ0 a) * phiSeriesModel b * phiSeriesModel s +
        φ0 a * (phiSeriesModel b - φ0 b) * phiSeriesModel s +
        φ0 a * φ0 b * (phiSeriesModel s - φ0 s) := by dsimp [P0]; ring
    rw [hident]
    have h1' : |phiSeriesModel a - φ0 a| ≤ 1 / (16 * a ^ 4) := h1
    have h2' : |phiSeriesModel b - φ0 b| ≤ 1 / (16 * b ^ 4) := h2
    have h3' : |phiSeriesModel s - φ0 s| ≤ 1 / (16 * s ^ 4) := h3
    have ht1 : |(phiSeriesModel a - φ0 a) * phiSeriesModel b * phiSeriesModel s| ≤ 1 / (16 * a ^ 4) := by
      rw [abs_mul, abs_mul, abs_of_pos (phiSeriesModel_pos hb_pos), abs_of_pos (phiSeriesModel_pos hs_pos)]
      have hm1 : |phiSeriesModel a - φ0 a| * phiSeriesModel b ≤ |phiSeriesModel a - φ0 a| * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt (phiSeriesModel_lt_one hb_pos)) (abs_nonneg _)
      have hm2 : |phiSeriesModel a - φ0 a| * phiSeriesModel b * phiSeriesModel s ≤
          (|phiSeriesModel a - φ0 a| * phiSeriesModel b) * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt (phiSeriesModel_lt_one hs_pos))
          (mul_nonneg (abs_nonneg _) (le_of_lt (phiSeriesModel_pos hb_pos)))
      exact le_trans hm2 (by rw [mul_one]; exact le_trans hm1 (by rw [mul_one]; exact h1'))
    have ht2 : |φ0 a * (phiSeriesModel b - φ0 b) * phiSeriesModel s| ≤ 1 / (16 * a ^ 4) := by
      rw [abs_mul, abs_mul, abs_of_pos hpa.1, abs_of_pos (phiSeriesModel_pos hs_pos)]
      have ha4_le_b4 : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ (le_of_lt ha_pos) hab 4
      have hb4 : 1 / (16 * b ^ 4) ≤ 1 / (16 * a ^ 4) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [ha4_le_b4]
      have hm1 : φ0 a * |phiSeriesModel b - φ0 b| ≤ 1 * |phiSeriesModel b - φ0 b| :=
        mul_le_mul_of_nonneg_right (le_of_lt hpa.2) (abs_nonneg _)
      have hm2 : φ0 a * |phiSeriesModel b - φ0 b| * phiSeriesModel s ≤
          (φ0 a * |phiSeriesModel b - φ0 b|) * 1 :=
        mul_le_mul_of_nonneg_left (le_of_lt (phiSeriesModel_lt_one hs_pos))
          (mul_nonneg (le_of_lt hpa.1) (abs_nonneg _))
      exact le_trans hm2 (by rw [mul_one]; exact le_trans hm1 (by rw [one_mul]; exact le_trans h2' hb4))
    have ht3 : |φ0 a * φ0 b * (phiSeriesModel s - φ0 s)| ≤ 1 / (256 * a ^ 4) := by
      rw [abs_mul, abs_mul, abs_of_pos hpa.1, abs_of_pos hpb.1]
      have h16a4 : 16 * a ^ 4 ≤ s ^ 4 := by
        have h := pow_le_pow_left₀ (by positivity) (by dsimp only [s]; linarith only [hab] : 2 * a ≤ s) 4
        have h2a4 : (2 * a) ^ 4 = 16 * a ^ 4 := by ring
        linarith only [h, h2a4]
      have hs4 : 1 / (16 * s ^ 4) ≤ 1 / (256 * a ^ 4) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith only [h16a4]
      have hprod1 : φ0 a * φ0 b ≤ 1 := by nlinarith only [hpa.1, hpa.2, hpb.1, hpb.2]
      have hm1 : φ0 a * φ0 b * |phiSeriesModel s - φ0 s| ≤ 1 * |phiSeriesModel s - φ0 s| :=
        mul_le_mul_of_nonneg_right hprod1 (abs_nonneg _)
      exact le_trans hm1 (by rw [one_mul]; exact le_trans h3' hs4)
    have htri := abs_add_le ((phiSeriesModel a - φ0 a) * phiSeriesModel b * phiSeriesModel s +
        φ0 a * (phiSeriesModel b - φ0 b) * phiSeriesModel s) (φ0 a * φ0 b * (phiSeriesModel s - φ0 s))
    have htri2 := abs_add_le ((phiSeriesModel a - φ0 a) * phiSeriesModel b * phiSeriesModel s)
        (φ0 a * (phiSeriesModel b - φ0 b) * phiSeriesModel s)
    have h33 : 1 / (16 * a ^ 4) + 1 / (16 * a ^ 4) + 1 / (256 * a ^ 4) = 33 / (256 * a ^ 4) := by ring
    linarith only [ht1, ht2, ht3, htri, htri2, h33]
  -- Bound |G - G0| ≤ 221/(800 a³) + 33/(512 a⁴)
  have hD_lt : additiveIncrement fSeriesModel a b < 1 / 2 := by
    unfold additiveIncrement
    have h1 := sub_fSeriesModel_lt_half_all hb_pos
    have h2 := sub_fSeriesModel_monotone ha_pos (by linarith only [hb_pos] : a ≤ a + b)
    linarith only [h1, h2]
  have hD0_lt : D0 < 1 / 2 := by
    dsimp only [D0]; rw [sub_sub]
    exact sub_lt_self _ (add_pos (div_pos hC_pos (by norm_num)) (div_pos hJ_pos (by norm_num)))
  have hD_pos : 0 < additiveIncrement fSeriesModel a b := fSeriesModel_superadditive ha_pos hb_pos
  have hD0_pos : 0 < D0 := by
    dsimp only [D0]; dsimp only [H0] at hH0_ge; linarith only [hH0_ge]
  have hH_lt : rSeriesModel s - rSeriesModel a - rSeriesModel b < 1 / 2 := by
    have h1 := sub_rSeriesModel_lt_half hb_pos
    have h2 := sub_rSeriesModel_monotone ha_pos (by linarith only [hb_pos] : a ≤ a + b)
    dsimp only [s]; linarith only [h1, h2]
  have hH_pos : 0 < rSeriesModel s - rSeriesModel a - rSeriesModel b := by
    have h1 := (abs_le.mp hH_err).1
    have h2 : 17 / (160 * a ^ 3) < 465 / 1000 := by
      rw [div_lt_iff₀ (by positivity)]
      have ha3 : (1000 : ℝ) ≤ a ^ 3 := by
        have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) ha 3
        linarith only [h]
      linarith only [ha3]
    linarith only [h1, h2, hH0_ge]
  have hP0_pos : 0 < P0 := by
    dsimp only [P0]; exact mul_pos (mul_pos (hφ0_bounds a ha).1 (hφ0_bounds b hb).1) (hφ0_bounds s (by dsimp only [s]; linarith only [ha, hb])).1
  have hP0_lt : P0 < 1 := by
    dsimp only [P0]; have hpa := hφ0_bounds a ha; have hpb := hφ0_bounds b hb; have hps := hφ0_bounds s (by dsimp only [s]; linarith only [ha, hb])
    have h1 : φ0 a * φ0 b < 1 := by nlinarith only [hpa.1, hpa.2, hpb.1, hpb.2]
    have h2 : φ0 a * φ0 b * φ0 s < φ0 a * φ0 b * 1 :=
      mul_lt_mul_of_pos_left hps.2 (mul_pos hpa.1 hpb.1)
    linarith only [h1, h2]
  have hG_diff : (2 * (additiveIncrement fSeriesModel a b) ^ 2 -
      (phiSeriesModel a * phiSeriesModel b * phiSeriesModel s) * (rSeriesModel s - rSeriesModel a - rSeriesModel b)) - G0 =
      2 * (additiveIncrement fSeriesModel a b - D0) * (additiveIncrement fSeriesModel a b + D0) -
      (phiSeriesModel a * phiSeriesModel b * phiSeriesModel s - P0) * (rSeriesModel s - rSeriesModel a - rSeriesModel b) -
      P0 * ((rSeriesModel s - rSeriesModel a - rSeriesModel b) - H0) := by
    dsimp only [G0]; ring
  have he1 : |2 * (additiveIncrement fSeriesModel a b - D0) * (additiveIncrement fSeriesModel a b + D0)| ≤ 17 / (100 * a ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos (add_pos hD_pos hD0_pos)]
    have hsum1 : additiveIncrement fSeriesModel a b + D0 ≤ 1 := by
      have h := add_lt_add hD_lt hD0_lt; norm_num at h; exact le_of_lt h
    have hmul := mul_le_mul_of_nonneg_left hsum1
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (abs_nonneg (additiveIncrement fSeriesModel a b - D0)))
    have h17 : 2 * (17 / (200 * a ^ 3)) = 17 / (100 * a ^ 3) := by ring
    exact le_trans hmul (by rw [mul_one, ← h17]; exact mul_le_mul_of_nonneg_left hΔ_err (by norm_num))
  have he2 : |(phiSeriesModel a * phiSeriesModel b * phiSeriesModel s - P0) * (rSeriesModel s - rSeriesModel a - rSeriesModel b)| ≤ 33 / (512 * a ^ 4) := by
    rw [abs_mul, abs_of_pos hH_pos]
    have hmul := mul_le_mul_of_nonneg_left (le_of_lt hH_lt)
      (abs_nonneg (phiSeriesModel a * phiSeriesModel b * phiSeriesModel s - P0))
    have h33 : 33 / (256 * a ^ 4) * (1 / 2) = 33 / (512 * a ^ 4) := by ring
    exact le_trans hmul (by rw [← h33]; exact mul_le_mul_of_nonneg_right hP_err (by norm_num))
  have he3 : |P0 * ((rSeriesModel s - rSeriesModel a - rSeriesModel b) - H0)| ≤ 17 / (160 * a ^ 3) := by
    rw [abs_mul, abs_of_pos hP0_pos]
    have hmul := mul_le_mul_of_nonneg_right (le_of_lt hP0_lt)
      (abs_nonneg ((rSeriesModel s - rSeriesModel a - rSeriesModel b) - H0))
    exact le_trans hmul (by rw [one_mul]; exact hH_err)
  have hmargin : 17 / (100 * a ^ 3) + 17 / (160 * a ^ 3) + 33 / (512 * a ^ 4) < (19 / 450 : ℝ) / a ^ 2 := by
    have h1 : 17 / (100 * a ^ 3) + 17 / (160 * a ^ 3) ≤ 221 / (8000 * a ^ 2) := by
      have : 17 / (100 * a ^ 3) + 17 / (160 * a ^ 3) = 221 / (800 * a ^ 3) := by ring
      rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
      have hpow : a ^ 3 = a ^ 2 * a := by ring
      nlinarith only [ha, pow_pos ha_pos 2, hpow]
    have h2 : 33 / (512 * a ^ 4) ≤ 33 / (51200 * a ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have ha2 : (100 : ℝ) ≤ a ^ 2 := by nlinarith only [ha]
      have hpow : a ^ 4 = a ^ 2 * a ^ 2 := by ring
      nlinarith only [ha2, pow_pos ha_pos 2, hpow]
    have h3 : (221 / 8000 : ℝ) + 33 / 51200 < 19 / 450 := by norm_num
    have h4 : (221 / 8000 + 33 / 51200) / a ^ 2 < (19 / 450) / a ^ 2 :=
      div_lt_div_of_pos_right h3 (sq_pos_of_pos ha_pos)
    have heq : 221 / (8000 * a ^ 2) + 33 / (51200 * a ^ 2) = (221 / 8000 + 33 / 51200) / a ^ 2 := by ring
    linarith only [h1, h2, h4, heq]
  rw [abs_le] at he1 he2 he3
  dsimp only [s] at hG_diff he2 he3
  have hstep : G0 - (17 / (100 * a ^ 3) + 17 / (160 * a ^ 3) + 33 / (512 * a ^ 4)) ≤
      2 * (additiveIncrement fSeriesModel a b) ^ 2 -
        (phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b)) *
          (rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b) := by
    have heq : 2 * (additiveIncrement fSeriesModel a b) ^ 2 -
        (phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b)) *
          (rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b) =
        G0 + 2 * (additiveIncrement fSeriesModel a b - D0) * (additiveIncrement fSeriesModel a b + D0) -
        (phiSeriesModel a * phiSeriesModel b * phiSeriesModel (a + b) - P0) *
          (rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b) -
        P0 * (rSeriesModel (a + b) - rSeriesModel a - rSeriesModel b - H0) := by
      dsimp only [G0]; ring
    rw [heq]
    have h1 : G0 - 17 / (100 * a ^ 3) ≤
        G0 + 2 * (additiveIncrement fSeriesModel a b - D0) * (additiveIncrement fSeriesModel a b + D0) := by
      rw [sub_eq_add_neg]; exact add_le_add_left he1.1 G0
    have h2 := sub_le_sub h1 he2.2
    have h3 := sub_le_sub h2 he3.2
    have hring : G0 - (17 / (100 * a ^ 3) + 17 / (160 * a ^ 3) + 33 / (512 * a ^ 4)) =
        G0 - 17 / (100 * a ^ 3) - 33 / (512 * a ^ 4) - 17 / (160 * a ^ 3) := by ring
    rw [hring]; exact h3
  exact lt_of_lt_of_le (sub_pos.mpr (lt_of_lt_of_le hmargin hG0_lb)) hstep

/-! ### Part 9: Unconditional Global Theorem `betaGapNumerator_pos_all` -/

/-- Unconditional global positivity of the 2D Beta curvature gap on `(0, ∞)²` (`K_Beta(a, b) > -1/2`). -/
theorem betaGapNumerator_pos_all (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    0 < BetaCurvature.betaGapNumerator
        (additiveIncrement fSeriesModel a b)
        (phiSeriesModel a) (phiSeriesModel b)
        (fSeriesModel a) (fSeriesModel b)
        (fSeriesModel (a + b)) (phiSeriesModel (a + b)) := by
  -- Reduce by symmetry to b ≤ a
  suffices hord : ∀ x y : ℝ, 0 < y → y ≤ x →
      0 < BetaCurvature.betaGapNumerator
          (additiveIncrement fSeriesModel x y)
          (phiSeriesModel x) (phiSeriesModel y)
          (fSeriesModel x) (fSeriesModel y)
          (fSeriesModel (x + y)) (phiSeriesModel (x + y)) by
    by_cases hle : b ≤ a
    · exact hord a b hb hle
    · rw [betaGapNumerator_comm ha hb]
      exact hord b a ha (le_of_lt (lt_of_not_ge hle))
  intro x y hy hyx
  have hx : 0 < x := lt_of_lt_of_le hy hyx
  -- Regime 1: y ≤ 1/100
  by_cases hy001 : y ≤ 1 / 100
  · rw [betaGapNumerator_comm hx hy]
    exact betaGap_pos_small_a hy hx hy001 hyx
  · push_neg at hy001
    -- Regime 5: y ≥ 10 (hence x ≥ 10)
    by_cases hy10 : 10 ≤ y
    · rw [betaGapNumerator_comm hx hy]
      exact betaGap_pos_large_large hy10 (le_trans hy10 hyx) hyx
    · push_neg at hy10
      -- Now 1/100 < y < 10. Split on x ≤ 10, 10 < x ≤ 1000, 1000 < x
      by_cases hx10 : x ≤ 10
      · -- Regime 2: Compact [1/100, 10]² (y ≤ x)
        by_cases hx1 : x ≤ 1 / 10
        · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaCompact_valid_0_0
            (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
          exact betaGap_of_leaf hp h1 h2 h3 h4
        · push_neg at hx1
          by_cases hx2 : x ≤ 1
          · by_cases hy1 : y ≤ 1 / 10
            · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaCompact_valid_1_0
                (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
              exact betaGap_of_leaf hp h1 h2 h3 h4
            · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaCompact_valid_1_1
                (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
              exact betaGap_of_leaf hp h1 h2 h3 h4
          · push_neg at hx2
            by_cases hy1 : y ≤ 1 / 10
            · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaCompact_valid_2_0
                (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
              exact betaGap_of_leaf hp h1 h2 h3 h4
            · by_cases hy2 : y ≤ 1
              · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaCompact_valid_2_1
                  (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
                exact betaGap_of_leaf hp h1 h2 h3 h4
              · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaCompact_valid_2_2
                  (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
                exact betaGap_of_leaf hp h1 h2 h3 h4
      · push_neg at hx10
        by_cases hx1000 : x ≤ 1000
        · -- Regime 3: Mixed [10, 1000] × [1/100, 10]
          by_cases hx30 : x ≤ 30
          · by_cases hy1 : y ≤ 1 / 10
            · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaMixed_valid_0_0
                (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
              exact betaGap_of_leaf hp h1 h2 h3 h4
            · by_cases hy2 : y ≤ 1
              · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaMixed_valid_0_1
                  (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
                exact betaGap_of_leaf hp h1 h2 h3 h4
              · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaMixed_valid_0_2
                  (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
                exact betaGap_of_leaf hp h1 h2 h3 h4
          · push_neg at hx30
            by_cases hx100 : x ≤ 100
            · by_cases hy1 : y ≤ 1 / 10
              · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaMixed_valid_1_0
                  (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
                exact betaGap_of_leaf hp h1 h2 h3 h4
              · by_cases hy2 : y ≤ 1
                · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaMixed_valid_1_1
                    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
                  exact betaGap_of_leaf hp h1 h2 h3 h4
                · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaMixed_valid_1_2
                    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
                  exact betaGap_of_leaf hp h1 h2 h3 h4
            · push_neg at hx100
              by_cases hx300 : x ≤ 300
              · by_cases hy1 : y ≤ 1 / 10
                · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaMixed_valid_2_0
                    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
                  exact betaGap_of_leaf hp h1 h2 h3 h4
                · by_cases hy2 : y ≤ 1
                  · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaMixed_valid_2_1
                      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
                    exact betaGap_of_leaf hp h1 h2 h3 h4
                  · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaMixed_valid_2_2
                      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
                    exact betaGap_of_leaf hp h1 h2 h3 h4
              · push_neg at hx300
                by_cases hy1 : y ≤ 1 / 10
                · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaMixed_valid_3_0
                    (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
                  exact betaGap_of_leaf hp h1 h2 h3 h4
                · by_cases hy2 : y ≤ 1
                  · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaMixed_valid_3_1
                      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
                    exact betaGap_of_leaf hp h1 h2 h3 h4
                  · obtain ⟨al, ah, bl, bh, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid betaMixed_valid_3_2
                      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
                    exact betaGap_of_leaf hp h1 h2 h3 h4
        · -- Regime 4: Mixed tail x ≥ 1000, y ∈ [1/100, 10]
          exact betaGap_pos_mixed_tail (le_of_lt (lt_of_not_ge hx1000)) (le_of_lt hy001) (le_of_lt hy10)

end
end CurvatureFormalization

import CurvatureFormalization.ScalarRegionAssemblyV18
import CurvatureFormalization.SmallAScaledEndpointReplayV23
import CurvatureFormalization.SmallB4EndpointReplayV23

/-!
# Residual Global Scalar Regions and Unconditional Positivity Theorem (v23)

This module closes the remaining four analytic/regional obligations in
`ArchivedScalarIResidualCertificatesV18`:
1. `auxiliaryI_positive_largeASmallB` (`100 ≤ a`, `0 < b ≤ 1/10`)
2. `auxiliaryI_positive_largeAModerateB` (`100 ≤ a`, `1/10 ≤ b ≤ 100`, via the
   77-interval `jLargeACover` certificate replay)
3. `auxiliaryI_positive_largeB` (`0 < a`, `100 ≤ b`)
4. `auxiliaryI_positive_smallSquare` (`0 < a ≤ 1/10`, `0 < b ≤ 1/10`)

Combining these with the 10,567 small-`a` leaves from `SmallAScaledEndpointReplayV23`
and the 29 small-`b` leaves from `SmallB4EndpointReplayV23` constructs
`archivedScalarIResidualCertificatesV23 : ArchivedScalarIResidualCertificatesV18`
and proves the unconditional global positivity theorem:
`auxiliaryIOnSeriesModel_positive_all : ∀ a b : ℝ, 0 < a → 0 < b → 0 < auxiliaryIOnSeriesModel a b`.
-/

namespace CurvatureFormalization

open BetaCurvature

set_option maxRecDepth 200000
set_option maxHeartbeats 2000000

/-! ## Section 1: Global Analytic Enclosures for `fSeriesModel` and `phiSeriesModel` -/

/-- For all `x > 0`, `fSeriesModel x < x ^ 2`. -/
theorem fSeriesModel_lt_sq {x : ℝ} (hx : 0 < x) :
    fSeriesModel x < x ^ 2 := by
  have hx2 : 0 < x ^ 2 := by positivity
  have hS2_shift : 0 < trigammaSeries (x + 1) := trigammaSeries_pos (by linarith)
  have hS2 : 1 / x ^ 2 < trigammaSeries x := by
    rw [trigammaSeries_eq_inv_sq_add_shift hx]
    linarith
  unfold fSeriesModel reciprocalTrigammaSeries
  rw [inv_eq_one_div]
  exact (div_lt_iff₀ (trigammaSeries_pos hx)).mpr (by
    have := (div_lt_iff₀ hx2).mp hS2
    linarith)

/-- Global upper bound `phiSeriesModel x < 1` on `(0, ∞)`. -/
theorem phiSeriesModel_lt_one {x : ℝ} (hx : 0 < x) :
    phiSeriesModel x < 1 := by
  by_cases hx1 : 1 ≤ x
  · have h2 := (trigammaSeries_EM_enclosure hx1).1
    have h3 := (reciprocalCubeSeries_EM_enclosure hx1).2
    have hS2_pos : 0 < trigammaSeries x := trigammaSeries_pos hx
    let y : ℝ := x - 1
    have hy : 0 ≤ y := sub_nonneg.mpr hx1
    have hx_eq : x = y + 1 := by dsimp [y]; ring
    have hMain2_pos : 0 < squareEMMain x := by
      unfold squareEMMain
      rw [hx_eq]
      have : 1 / (y + 1) + 1 / (2 * (y + 1) ^ 2) + 1 / (6 * (y + 1) ^ 3) -
          1 / (30 * (y + 1) ^ 5) =
        (30 * y ^ 4 + 135 * y ^ 3 + 230 * y ^ 2 + 175 * y + 49) /
          (30 * (y + 1) ^ 5) := by
        field_simp [ne_of_gt (by linarith : 0 < y + 1)]
        ring
      rw [this]
      positivity
    have hpoly : 2 * (cubeEMMain x + cubeEMBound x) < (squareEMMain x) ^ 2 := by
      have hdiff : (squareEMMain x) ^ 2 - 2 * (cubeEMMain x + cubeEMBound x) =
          (75 * y ^ 6 + 600 * y ^ 5 + 1990 * y ^ 4 + 3430 * y ^ 3 +
            3065 * y ^ 2 + 1250 * y + 151) / (900 * (y + 1) ^ 10) := by
        unfold squareEMMain cubeEMMain cubeEMBound
        rw [hx_eq]
        field_simp [ne_of_gt (by linarith : 0 < y + 1)]
        ring
      linarith [show 0 < (75 * y ^ 6 + 600 * y ^ 5 + 1990 * y ^ 4 + 3430 * y ^ 3 +
          3065 * y ^ 2 + 1250 * y + 151) / (900 * (y + 1) ^ 10) by positivity]
    have hS2_sq : (squareEMMain x) ^ 2 ≤ (trigammaSeries x) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt hMain2_pos) h2 2
    unfold phiSeriesModel
    rw [div_lt_one (by positivity)]
    linarith
  · push_neg at hx1
    have hmono := phiSeriesModel_monotone hx (le_of_lt hx1)
    have h1_lt : phiSeriesModel 1 < 1 := by
      have h1 := phiSeriesModel_le_upperBound 2 (by norm_num : (0 : ℚ) < 1)
      have hub : (phiSeriesModelUpperBound 2 1 : ℝ) < 1 := by
        exact_mod_cast (by native_decide : phiSeriesModelUpperBound 2 1 < 1)
      exact lt_of_le_of_lt (by simpa using h1) hub
    exact lt_of_le_of_lt hmono h1_lt

/-- Strict monotonicity of `x ↦ x - fSeriesModel x` on `(0, ∞)`. -/
theorem sub_fSeriesModel_monotone {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hle : x₁ ≤ x₂) :
    x₁ - fSeriesModel x₁ ≤ x₂ - fSeriesModel x₂ := by
  have hmono : MonotoneOn (fun x => x - fSeriesModel x) (Set.Icc x₁ x₂) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc x₁ x₂)
    · intro x hx
      have hpos : 0 < x := lt_of_lt_of_le hx₁ hx.1
      exact ((hasDerivAt_id x).sub (fSeriesModel_hasDerivAt hpos)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hpos : 0 < x := lt_of_lt_of_le hx₁ (le_of_lt hx.1)
      exact ((hasDerivAt_id x).sub (fSeriesModel_hasDerivAt hpos)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hpos : 0 < x := lt_of_lt_of_le hx₁ (le_of_lt hx.1)
      have hd : HasDerivAt (fun x => x - fSeriesModel x) (1 - phiSeriesModel x) x := by simpa using (hasDerivAt_id x).sub (fSeriesModel_hasDerivAt hpos)
      rw [hd.deriv]
      linarith [phiSeriesModel_lt_one hpos]
  exact hmono ⟨le_refl x₁, hle⟩ ⟨hle, le_refl x₂⟩ hle

/-- Strict positivity `0 < x - fSeriesModel x` for all `x > 0`. -/
theorem sub_fSeriesModel_pos {x : ℝ} (hx : 0 < x) :
    0 < x - fSeriesModel x := by
  by_cases hx1 : x ≤ 1
  · have hsq := fSeriesModel_lt_sq hx
    have : x ^ 2 ≤ x := by nlinarith
    linarith
  · push_neg at hx1
    have hmono := sub_fSeriesModel_monotone (by norm_num : (0 : ℝ) < 1) (le_of_lt hx1)
    have h1 : 0 < (1 : ℝ) - fSeriesModel 1 := by
      have hle := fSeriesModel_le_upperBound 2 (by norm_num : (0 : ℚ) < 1)
      have hub : (fSeriesModelUpperBound 2 1 : ℝ) < 1 := by
        exact_mod_cast (by native_decide : fSeriesModelUpperBound 2 1 < 1)
      linarith [show fSeriesModel 1 ≤ (fSeriesModelUpperBound 2 1 : ℝ) by simpa using hle]
    linarith

/-- Upper bound `x - fSeriesModel x < 1 / 2` for all `x ≥ 1`. -/
theorem sub_fSeriesModel_lt_half {x : ℝ} (hx1 : 1 ≤ x) :
    x - fSeriesModel x < 1 / 2 := by
  have hx : 0 < x := by linarith
  have h2 := (trigammaSeries_EM_enclosure hx1).2
  have hS2_pos : 0 < trigammaSeries x := trigammaSeries_pos hx
  let y : ℝ := x - 1
  have hy : 0 ≤ y := sub_nonneg.mpr hx1
  have hx_eq : x = y + 1 := by dsimp [y]; ring
  have hpoly : (x - 1 / 2) * (squareEMMain x + squareEMBound x) < 1 := by
    have hdiff : 1 - (x - 1 / 2) * (squareEMMain x + squareEMBound x) =
        (35 * y ^ 5 + 210 * y ^ 4 + 504 * y ^ 3 + 595 * y ^ 2 + 333 * y + 72) /
          (420 * (y + 1) ^ 7) := by
      unfold squareEMMain squareEMBound
      rw [hx_eq]
      field_simp [ne_of_gt (by linarith : 0 < y + 1)]
      ring
    linarith [show 0 < (35 * y ^ 5 + 210 * y ^ 4 + 504 * y ^ 3 + 595 * y ^ 2 + 333 * y + 72) /
        (420 * (y + 1) ^ 7) by positivity]
  have hprod : (x - 1 / 2) * trigammaSeries x < 1 := by
    calc
      (x - 1 / 2) * trigammaSeries x
        ≤ (x - 1 / 2) * (squareEMMain x + squareEMBound x) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ < 1 := hpoly
  unfold fSeriesModel reciprocalTrigammaSeries
  rw [inv_eq_one_div]
  have hlt : x - 1 / 2 < 1 / trigammaSeries x :=
    (lt_div_iff₀ hS2_pos).mpr hprod
  linarith

/-- Asymptotic tail bound `1 - phiSeriesModel x ≤ 1 / (5 * x ^ 2)` for all `x ≥ 2`. -/
theorem one_sub_phiSeriesModel_le_inv_five_sq {x : ℝ} (hx2 : 2 ≤ x) :
    1 - phiSeriesModel x ≤ 1 / (5 * x ^ 2) := by
  have hx1 : 1 ≤ x := by linarith
  have hx : 0 < x := by linarith
  have h2 := (trigammaSeries_EM_enclosure hx1).2
  have h3 := (reciprocalCubeSeries_EM_enclosure hx1).1
  have hS2_pos : 0 < trigammaSeries x := trigammaSeries_pos hx
  let y : ℝ := x - 2
  have hy : 0 ≤ y := sub_nonneg.mpr hx2
  have hx_eq : x = y + 2 := by dsimp [y]; ring
  have hpoly :
      (1 - 1 / (5 * x ^ 2)) * (squareEMMain x + squareEMBound x) ^ 2 ≤ 2 * cubeEMMain x := by
    have hdiff :
        2 * cubeEMMain x - (1 - 1 / (5 * x ^ 2)) * (squareEMMain x + squareEMBound x) ^ 2 =
          (7 * y ^ 12 / 60 + 17 * y ^ 11 / 6 + 2837 * y ^ 10 / 90 +
            9563 * y ^ 9 / 45 + 677009 * y ^ 8 / 700 + 547924 * y ^ 7 / 175 +
            46582693 * y ^ 6 / 6300 + 13476943 * y ^ 5 / 1050 +
            511978307 * y ^ 4 / 31500 + 12810506 * y ^ 3 / 875 +
            654360887 * y ^ 2 / 73500 + 60279679 * y / 18375 +
            40700063 / 73500) / (y + 2) ^ 16 := by
      unfold squareEMMain squareEMBound cubeEMMain
      rw [hx_eq]
      field_simp [ne_of_gt (by linarith : 0 < y + 2)]
      ring
    linarith [show 0 ≤ (7 * y ^ 12 / 60 + 17 * y ^ 11 / 6 + 2837 * y ^ 10 / 90 +
        9563 * y ^ 9 / 45 + 677009 * y ^ 8 / 700 + 547924 * y ^ 7 / 175 +
        46582693 * y ^ 6 / 6300 + 13476943 * y ^ 5 / 1050 +
        511978307 * y ^ 4 / 31500 + 12810506 * y ^ 3 / 875 +
        654360887 * y ^ 2 / 73500 + 60279679 * y / 18375 +
        40700063 / 73500) / (y + 2) ^ 16 by positivity]
  have h1m_nonneg : 0 ≤ 1 - 1 / (5 * x ^ 2) := by
    have : 1 ≤ 5 * x ^ 2 := by nlinarith
    exact sub_nonneg.mpr (div_le_one (by positivity) |>.mpr this)
  have hsq : (trigammaSeries x) ^ 2 ≤ (squareEMMain x + squareEMBound x) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hS2_pos) h2 2
  have hchain : (1 - 1 / (5 * x ^ 2)) * (trigammaSeries x) ^ 2 ≤ 2 * reciprocalCubeSeries x := by
    calc
      (1 - 1 / (5 * x ^ 2)) * (trigammaSeries x) ^ 2
        ≤ (1 - 1 / (5 * x ^ 2)) * (squareEMMain x + squareEMBound x) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq h1m_nonneg
      _ ≤ 2 * cubeEMMain x := hpoly
      _ ≤ 2 * reciprocalCubeSeries x := by linarith
  unfold phiSeriesModel
  have hdiv : 1 - 1 / (5 * x ^ 2) ≤ 2 * reciprocalCubeSeries x / (trigammaSeries x) ^ 2 :=
    (le_div_iff₀ (by positivity)).mpr hchain
  linarith

/-- Derivative tail bound `phiPrimeSeriesModel x ≤ 8 / (5 * x ^ 3)` for all `x ≥ 4`,
proved directly from `one_sub_phiSeriesModel_le_inv_five_sq` at `x / 2` and concavity of `φ`. -/
theorem phiPrimeSeriesModel_le_eight_div_five_cube {x : ℝ} (hx4 : 4 ≤ x) :
    phiPrimeSeriesModel x ≤ 8 / (5 * x ^ 3) := by
  have hx_half_ge2 : 2 ≤ x / 2 := by linarith
  have hx_half_pos : 0 < x / 2 := by linarith
  have hsec := (phiSeriesModel_secant_step_bounds hx_half_pos (by linarith : 0 ≤ x / 2)).1
  have harg : x / 2 + x / 2 = x := by ring
  rw [harg] at hsec
  have hphi_lt1 : phiSeriesModel x < 1 := phiSeriesModel_lt_one (by linarith)
  have hphi_half := one_sub_phiSeriesModel_le_inv_five_sq hx_half_ge2
  have hdiff : phiSeriesModel x - phiSeriesModel (x / 2) ≤ 4 / (5 * x ^ 2) := by
    have heq : 1 / (5 * (x / 2) ^ 2) = 4 / (5 * x ^ 2) := by ring
    linarith
  have hmul : (x / 2) * phiPrimeSeriesModel x ≤ 4 / (5 * x ^ 2) := le_trans hsec hdiff
  have hmul' : (x / 2) * phiPrimeSeriesModel x * (5 * x ^ 2) ≤ 4 :=
    (le_div_iff₀ (by positivity : 0 < 5 * x ^ 2)).mp hmul
  rw [le_div_iff₀ (by positivity : 0 < 5 * x ^ 3)]
  have hident : phiPrimeSeriesModel x * (5 * x ^ 3) =
      2 * ((x / 2) * phiPrimeSeriesModel x * (5 * x ^ 2)) := by ring
  linarith

/-- Lower bound `999 / 1000 ≤ phiSeriesModel x` for all `x ≥ 100`. -/
theorem phiSeriesModel_ge_999_div_1000_of_ge_100 {x : ℝ} (hx100 : 100 ≤ x) :
    (999 / 1000 : ℝ) ≤ phiSeriesModel x := by
  have h := one_sub_phiSeriesModel_le_inv_five_sq (by linarith : 2 ≤ x)
  have hsq : 1 / (5 * x ^ 2) ≤ 1 / 50000 := by
    apply one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  linarith

/-! ## Section 2: Proof of `largeASmallB` (`100 ≤ a, 0 < b ≤ 1/10`) -/

/-- Unconditional positivity of `auxiliaryIOnSeriesModel a b` on `100 ≤ a, 0 < b ≤ 1/10`. -/
theorem auxiliaryI_positive_largeASmallB :
    ∀ a b : ℝ, 100 ≤ a → 0 < b → b ≤ (1 : ℝ) / 10 →
      0 < auxiliaryIOnSeriesModel a b := by
  intro a b ha100 hb hb10
  have ha : 0 < a := by linarith
  have hP_ge : (999 / 1000 : ℝ) ≤ b4P a :=
    phiSeriesModel_ge_999_div_1000_of_ge_100 ha100
  have hP_pos : 0 < b4P a := by linarith
  have hF_bounds := b4F_bounds hb
  have hQ_pos : 0 < b4Q b := b4Q_pos hb
  have hOm_Q := b4Omega_add_four_mul_b4Q_pos hb
  have hV_nonneg : 0 ≤ b4V a b := b4V_nonneg ha hb
  have hL_pos : 0 < b4L a b := by
    have hL := (b4L_single_interval_bounds ha hb).1
    have hphip := phiPrimeSeriesModel_pos (by linarith : 0 < a + b)
    linarith
  have hFOm_gt : -4 * b4Q b < b4F b * b4Omega b := by
    have hident :
        b4F b * b4Omega b + 4 * b4Q b =
          b4F b * (b4Omega b + 4 * b4Q b) + 4 * (1 - b4F b) * b4Q b := by ring
    have hpos1 : 0 < b4F b * (b4Omega b + 4 * b4Q b) := mul_pos hF_bounds.1 hOm_Q
    have hpos2 : 0 < 4 * (1 - b4F b) * b4Q b := by
      have : 0 < 1 - b4F b := by linarith [hF_bounds.2]
      positivity
    linarith
  have hmain_pos : 0 < b4P a ^ 2 * b4Q b + b4P a * b4F b * b * b4Omega b := by
    have hstep1 :
        b4P a * (b4P a - 4 * b) * b4Q b <
          b4P a ^ 2 * b4Q b + b4P a * b4F b * b * b4Omega b := by
      have hmul := mul_lt_mul_of_pos_left hFOm_gt (mul_pos hP_pos hb)
      nlinarith
    have hPb : 0 < b4P a - 4 * b := by linarith
    exact lt_trans (by positivity) hstep1
  have hPV : 0 ≤ b4P a * b4V a b := mul_nonneg (le_of_lt hP_pos) hV_nonneg
  have hPbQL : 0 < b4P a * b * b4Q b * b4L a b := by positivity
  have hsq : 0 ≤ (b4K a b - b4F b) ^ 2 := sq_nonneg _
  have hdiv_pos : 0 < auxiliaryIOnSeriesModel a b / b ^ 4 := by
    rw [auxiliaryIOnSeriesModel_div_b4_identity (ne_of_gt hb)]
    linarith
  have hb4 : 0 < b ^ 4 := by positivity
  calc
    0 < (auxiliaryIOnSeriesModel a b / b ^ 4) * b ^ 4 := mul_pos hdiv_pos hb4
    _ = auxiliaryIOnSeriesModel a b := by
      field_simp [ne_of_gt hb]

/-! ## Section 3: Proof of `largeAModerateB` (`100 ≤ a, 1/10 ≤ b ≤ 100`) -/

/-- Decidable leaf predicate for the 77-interval `jLargeACover` on `[1/10, 100]`. -/
def JLargeALeafValid (l u : ℚ) : Prop :=
  0 < l ∧
  l ≤ u ∧
  0 < (l - fSeriesModelUpperBound 20 l) - u * (1 - phiSeriesModelLowerBound 20 100) ∧
  fSeriesModelUpperBound 20 u * (1 - phiSeriesModelLowerBound 20 l) <
    ((l - fSeriesModelUpperBound 20 l) - u * (1 - phiSeriesModelLowerBound 20 100)) ^ 2

instance (l u : ℚ) : Decidable (JLargeALeafValid l u) := by
  unfold JLargeALeafValid
  infer_instance

/-- Recursive validity predicate over `RationalIntervalBisection`. -/
def AllLeavesJLargeAValid {l u : ℚ} :
    ArchiveCertificateData.RationalIntervalBisection l u → Prop
  | .leaf xl xh => JLargeALeafValid xl xh
  | .split left right => AllLeavesJLargeAValid left ∧ AllLeavesJLargeAValid right

instance instDecidableAllLeavesJLargeAValid :
    ∀ {l u : ℚ} (tree : ArchiveCertificateData.RationalIntervalBisection l u),
      Decidable (AllLeavesJLargeAValid tree)
  | _, _, .leaf _ _ => by dsimp [AllLeavesJLargeAValid]; infer_instance
  | _, _, .split left right =>
      @instDecidableAnd _ _ (instDecidableAllLeavesJLargeAValid left) (instDecidableAllLeavesJLargeAValid right)

/-- Kernel-checked verification of all 77 intervals of `jLargeACover`. -/
theorem jLargeACover_all_valid :
    AllLeavesJLargeAValid ArchiveCertificateData.jLargeACover := by
  native_decide

/-- Soundness of a single `JLargeALeafValid l u` interval for all `a ≥ 100` and `b ∈ [l, u]`. -/
theorem auxiliaryI_positive_of_jLargeALeafValid {l u : ℚ}
    (hv : JLargeALeafValid l u) {a b : ℝ}
    (ha100 : 100 ≤ a) (hbl : (l : ℝ) ≤ b) (hbu : b ≤ (u : ℝ)) :
    0 < auxiliaryIOnSeriesModel a b := by
  rcases hv with ⟨hl_pos, hlu, hdelta_pos, hmargin⟩
  have hu_pos : 0 < u := lt_of_lt_of_le hl_pos hlu
  have hb_pos : 0 < b := lt_of_lt_of_le (by exact_mod_cast hl_pos) hbl
  have ha_pos : 0 < a := by linarith
  have hphi_a_lt1 : phiSeriesModel a < 1 := phiSeriesModel_lt_one ha_pos
  have hphi_a_pos : 0 < phiSeriesModel a := phiSeriesModel_pos ha_pos
  have hphi_100 : (phiSeriesModelLowerBound 20 100 : ℝ) ≤ phiSeriesModel a := by
    calc
      (phiSeriesModelLowerBound 20 100 : ℝ)
        ≤ phiSeriesModel (100 : ℝ) :=
          by simpa using phiSeriesModel_ge_lowerBound 20 (by norm_num : (0 : ℚ) < 100)
      _ ≤ phiSeriesModel a :=
          phiSeriesModel_monotone (by norm_num) ha100
  have h1m_phi_a : 1 - phiSeriesModel a ≤ 1 - (phiSeriesModelLowerBound 20 100 : ℝ) := by
    linarith
  have h1m_phi_a_nonneg : 0 ≤ 1 - phiSeriesModel a := by linarith
  have hsub_mono : (l : ℝ) - fSeriesModel (l : ℝ) ≤ b - fSeriesModel b :=
    sub_fSeriesModel_monotone (by exact_mod_cast hl_pos) hbl
  have hfl : fSeriesModel (l : ℝ) ≤ (fSeriesModelUpperBound 20 l : ℝ) :=
    fSeriesModel_le_upperBound 20 hl_pos
  have htaylor := fSeriesModel_taylor_step_lower_bound ha_pos (le_of_lt hb_pos)
  have hphip_pos : 0 ≤ (b ^ 2 / 2) * phiPrimeSeriesModel (a + b) := by
    have := phiPrimeSeriesModel_pos (by linarith : 0 < a + b)
    positivity
  have hinc_ge :
      ((l : ℝ) - (fSeriesModelUpperBound 20 l : ℝ)) -
          (u : ℝ) * (1 - (phiSeriesModelLowerBound 20 100 : ℝ)) ≤
        additiveIncrement fSeriesModel a b := by
    unfold additiveIncrement
    have hbu_mul :
        b * (1 - phiSeriesModel a) ≤
          (u : ℝ) * (1 - (phiSeriesModelLowerBound 20 100 : ℝ)) :=
      mul_le_mul hbu h1m_phi_a h1m_phi_a_nonneg (by exact_mod_cast le_of_lt hu_pos)
    linarith
  have hdelta_real_pos :
      0 < ((l : ℝ) - (fSeriesModelUpperBound 20 l : ℝ)) -
          (u : ℝ) * (1 - (phiSeriesModelLowerBound 20 100 : ℝ)) := by
    exact_mod_cast hdelta_pos
  have hsq_ge :
      (((l : ℝ) - (fSeriesModelUpperBound 20 l : ℝ)) -
          (u : ℝ) * (1 - (phiSeriesModelLowerBound 20 100 : ℝ))) ^ 2 ≤
        (additiveIncrement fSeriesModel a b) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hdelta_real_pos) hinc_ge 2
  have hfb_pos : 0 < fSeriesModel b := fSeriesModel_pos hb_pos
  have hfb_hi : fSeriesModel b ≤ (fSeriesModelUpperBound 20 u : ℝ) := by
    calc
      fSeriesModel b
        ≤ fSeriesModel (u : ℝ) := fSeriesModel_monotone hb_pos hbu
      _ ≤ (fSeriesModelUpperBound 20 u : ℝ) :=
          fSeriesModel_le_upperBound 20 hu_pos
  have hgap_pos : 0 ≤ phiSeriesModel (a + b) - phiSeriesModel b := by
    have := phiSeriesModel_monotone hb_pos (by linarith : b ≤ a + b)
    linarith
  have hgap_hi :
      phiSeriesModel (a + b) - phiSeriesModel b ≤ 1 - (phiSeriesModelLowerBound 20 l : ℝ) := by
    have h1 : phiSeriesModel (a + b) < 1 := phiSeriesModel_lt_one (by linarith)
    have h2 : (phiSeriesModelLowerBound 20 l : ℝ) ≤ phiSeriesModel b := by
      calc
        (phiSeriesModelLowerBound 20 l : ℝ)
          ≤ phiSeriesModel (l : ℝ) :=
            phiSeriesModel_ge_lowerBound 20 hl_pos
        _ ≤ phiSeriesModel b :=
            phiSeriesModel_monotone (by exact_mod_cast hl_pos) hbl
    linarith
  have hprod_le :
      phiSeriesModel a * fSeriesModel b * (phiSeriesModel (a + b) - phiSeriesModel b) ≤
        (fSeriesModelUpperBound 20 u : ℝ) * (1 - (phiSeriesModelLowerBound 20 l : ℝ)) := by
    have h1 : phiSeriesModel a * fSeriesModel b ≤ (fSeriesModelUpperBound 20 u : ℝ) := by
      nlinarith
    exact mul_le_mul h1 hgap_hi hgap_pos (by linarith)
  have hmargin_real :
      (fSeriesModelUpperBound 20 u : ℝ) * (1 - (phiSeriesModelLowerBound 20 l : ℝ)) <
        (((l : ℝ) - (fSeriesModelUpperBound 20 l : ℝ)) -
          (u : ℝ) * (1 - (phiSeriesModelLowerBound 20 100 : ℝ))) ^ 2 := by
    exact_mod_cast hmargin
  unfold auxiliaryIOnSeriesModel reciprocalTrigammaAuxiliaryI
  linarith

/-- Tree induction lifting `AllLeavesJLargeAValid` over `RationalIntervalBisection`. -/
theorem auxiliaryI_positive_of_jLargeATree {l u : ℚ}
    (tree : ArchiveCertificateData.RationalIntervalBisection l u)
    (hv : AllLeavesJLargeAValid tree)
    {a b : ℝ} (ha100 : 100 ≤ a)
    (hcov : ArchiveCertificateData.RationalIntervalBisection.CoversPoint tree b) :
    0 < auxiliaryIOnSeriesModel a b := by
  induction tree with
  | leaf xl xh =>
      exact auxiliaryI_positive_of_jLargeALeafValid hv ha100 hcov.1 hcov.2
  | split left right ihL ihR =>
      rcases hv with ⟨hvL, hvR⟩
      rcases hcov with hcovL | hcovR
      · exact ihL hvL hcovL
      · exact ihR hvR hcovR

/-- Unconditional positivity of `auxiliaryIOnSeriesModel a b` on `100 ≤ a, 1/10 ≤ b ≤ 100`. -/
theorem auxiliaryI_positive_largeAModerateB :
    ∀ a b : ℝ, 100 ≤ a → (1 : ℝ) / 10 ≤ b → b ≤ 100 →
      0 < auxiliaryIOnSeriesModel a b := by
  intro a b ha100 hbLo hbHi
  have hcov := ArchiveCertificateData.jLargeACover_covers_root b
    (by norm_num; exact hbLo) hbHi
  exact auxiliaryI_positive_of_jLargeATree
    ArchiveCertificateData.jLargeACover jLargeACover_all_valid ha100 hcov

/-! ## Section 4: Proof of `largeB` (`0 < a, 100 ≤ b`) -/

/-- Unconditional positivity of `auxiliaryIOnSeriesModel a b` on `0 < a, 100 ≤ b`. -/
theorem auxiliaryI_positive_largeB :
    ∀ a b : ℝ, 0 < a → 100 ≤ b → 0 < auxiliaryIOnSeriesModel a b := by
  intro a b ha hb100
  have hb : 0 < b := by linarith
  have hphi_b : (999 / 1000 : ℝ) ≤ phiSeriesModel b :=
    phiSeriesModel_ge_999_div_1000_of_ge_100 hb100
  have hfb_lt_b : fSeriesModel b < b := by
    have := sub_fSeriesModel_pos hb
    linarith
  have hfb_pos : 0 < fSeriesModel b := fSeriesModel_pos hb
  by_cases ha_small : a ≤ 1 / 4
  · -- Case 1: `0 < a ≤ 1/4` and `b ≥ 100`
    have htaylor := fSeriesModel_taylor_step_lower_bound hb (le_of_lt ha)
    have harg : b + a = a + b := by ring
    rw [harg] at htaylor
    have hphip_nonneg : 0 ≤ (a ^ 2 / 2) * phiPrimeSeriesModel (a + b) := by
      have := phiPrimeSeriesModel_pos (by linarith : 0 < a + b)
      positivity
    have hfa_lt : fSeriesModel a < (1 / 4 : ℝ) * a := by
      have hsq := fSeriesModel_lt_sq ha
      nlinarith
    have hdelta_ge : (1 / 2 : ℝ) * a ≤ additiveIncrement fSeriesModel a b := by
      unfold additiveIncrement
      nlinarith
    have hdelta_sq : (1 / 4 : ℝ) * a ^ 2 ≤ (additiveIncrement fSeriesModel a b) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (1 / 2) * a) hdelta_ge 2
      linarith
    have hphi_a_le : phiSeriesModel a ≤ 2 * a := phiSeriesModel_le_two_mul ha
    have hphi_a_pos : 0 < phiSeriesModel a := phiSeriesModel_pos ha
    have hgap_pos : 0 ≤ phiSeriesModel (a + b) - phiSeriesModel b := by
      have := phiSeriesModel_monotone hb (by linarith : b ≤ a + b)
      linarith
    have hgap_le : phiSeriesModel (a + b) - phiSeriesModel b ≤ 8 * a / (5 * b ^ 3) := by
      have hsec := (phiSeriesModel_secant_step_bounds hb (le_of_lt ha)).2
      rw [harg] at hsec
      have hphip_b := phiPrimeSeriesModel_le_eight_div_five_cube (by linarith : 4 ≤ b)
      calc
        phiSeriesModel (a + b) - phiSeriesModel b
          ≤ a * phiPrimeSeriesModel b := hsec
        _ ≤ a * (8 / (5 * b ^ 3)) := mul_le_mul_of_nonneg_left hphip_b (le_of_lt ha)
        _ = 8 * a / (5 * b ^ 3) := by ring
    have hprod_le :
        phiSeriesModel a * fSeriesModel b * (phiSeriesModel (a + b) - phiSeriesModel b) ≤
          (16 / 50000 : ℝ) * a ^ 2 := by
      have h1 : phiSeriesModel a * fSeriesModel b ≤ 2 * a * b := by nlinarith
      have h2 :
          phiSeriesModel a * fSeriesModel b * (phiSeriesModel (a + b) - phiSeriesModel b) ≤
            (2 * a * b) * (8 * a / (5 * b ^ 3)) :=
        mul_le_mul h1 hgap_le hgap_pos (by positivity)
      have h3 : (2 * a * b) * (8 * a / (5 * b ^ 3)) = (16 / (5 * b ^ 2)) * a ^ 2 := by
        field_simp [ne_of_gt hb]; ring
      have h4 : 16 / (5 * b ^ 2) ≤ (16 / 50000 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith [sq_nonneg a]
    unfold auxiliaryIOnSeriesModel reciprocalTrigammaAuxiliaryI
    have ha2_pos : 0 < a ^ 2 := by positivity
    nlinarith
  · -- Case 2: `a ≥ 1/4` and `b ≥ 100`
    push_neg at ha_small
    have ha_sub : (3 / 16 : ℝ) ≤ a - fSeriesModel a := by
      have hmono := sub_fSeriesModel_monotone (by norm_num : (0 : ℝ) < 1 / 4) (le_of_lt ha_small)
      have hquarter : fSeriesModel (1 / 4 : ℝ) ≤ (1 / 4 : ℝ) ^ 2 :=
        le_of_lt (fSeriesModel_lt_sq (by norm_num : (0 : ℝ) < 1 / 4))
      linarith
    have hb_sub : (49 / 100 : ℝ) ≤ b - fSeriesModel b := by
      have hmono := sub_fSeriesModel_monotone (by norm_num : (0 : ℝ) < 100) hb100
      have h100_le := fSeriesModel_le_upperBound 2 (by norm_num : (0 : ℚ) < 100)
      have hub : (fSeriesModelUpperBound 2 100 : ℝ) ≤ 100 - 49 / 100 := by
        have hq : fSeriesModelUpperBound 2 100 ≤ 100 - 49 / 100 := by native_decide
        have hr := Rat.cast_le (K := ℝ).mpr hq
        push_cast at hr; exact hr
      linarith [show fSeriesModel 100 ≤ (fSeriesModelUpperBound 2 100 : ℝ) by simpa using h100_le]
    have hab_sub : (a + b) - fSeriesModel (a + b) < 1 / 2 :=
      sub_fSeriesModel_lt_half (by linarith : 1 ≤ a + b)
    have hdelta_ge : (71 / 400 : ℝ) ≤ additiveIncrement fSeriesModel a b := by
      unfold additiveIncrement
      linarith
    have hdelta_sq : (71 / 400 : ℝ) ^ 2 ≤ (additiveIncrement fSeriesModel a b) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hdelta_ge 2
    have hphi_a_lt1 : phiSeriesModel a < 1 := phiSeriesModel_lt_one ha
    have hphi_a_pos : 0 < phiSeriesModel a := phiSeriesModel_pos ha
    have hgap_pos : 0 ≤ phiSeriesModel (a + b) - phiSeriesModel b := by
      have := phiSeriesModel_monotone hb (by linarith : b ≤ a + b)
      linarith
    have hgap_le : phiSeriesModel (a + b) - phiSeriesModel b ≤ 1 / (5 * b ^ 2) := by
      have h1 : phiSeriesModel (a + b) < 1 := phiSeriesModel_lt_one (by linarith)
      have h2 := one_sub_phiSeriesModel_le_inv_five_sq (by linarith : 2 ≤ b)
      linarith
    have hprod_le :
        phiSeriesModel a * fSeriesModel b * (phiSeriesModel (a + b) - phiSeriesModel b) ≤
          1 / 500 := by
      have h1 : phiSeriesModel a * fSeriesModel b ≤ b := by nlinarith
      have h2 :
          phiSeriesModel a * fSeriesModel b * (phiSeriesModel (a + b) - phiSeriesModel b) ≤
            b * (1 / (5 * b ^ 2)) :=
        mul_le_mul h1 hgap_le hgap_pos (le_of_lt hb)
      have h3 : b * (1 / (5 * b ^ 2)) = 1 / (5 * b) := by
        field_simp [ne_of_gt hb]; ring
      have h4 : 1 / (5 * b) ≤ (1 / 500 : ℝ) :=
        one_div_le_one_div_of_le (by norm_num) (by linarith)
      linarith
    unfold auxiliaryIOnSeriesModel reciprocalTrigammaAuxiliaryI
    linarith

/-! ## Section 5: Proof of `smallSquare` (`0 < a ≤ 1/10, 0 < b ≤ 1/10`) -/

/-- De-singularized remainder part of `phiSecondSeriesModel u` obtained by splitting
`S_5(u) = u^{-5} + S_5(1 + u)`:
`phiSecondRem u = (24 * u^{-5} * S_2(u)^2 - 72 * S_3(u) * S_4(u) * S_2(u) + 48 * S_3(u)^3) / S_2(u)^4`. -/
noncomputable def phiSecondRem (u : ℝ) : ℝ :=
  (24 * (1 / u ^ 5) * (trigammaSeries u) ^ 2 -
    72 * reciprocalCubeSeries u * reciprocalFourthSeries u * trigammaSeries u +
    48 * (reciprocalCubeSeries u) ^ 3) / (trigammaSeries u) ^ 4

/-- Exact decomposition `phiSecondSeriesModel u = phiSecondRem u + 24 * S_5(1 + u) * f(u)^2`
for `u > 0`. -/
theorem phiSecondSeriesModel_eq_rem_add_shift5 {u : ℝ} (hu : 0 < u) :
    phiSecondSeriesModel u =
      phiSecondRem u + 24 * reciprocalFifthSeries (1 + u) * (fSeriesModel u) ^ 2 := by
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hS2_pos : 0 < trigammaSeries u := trigammaSeries_pos hu
  have hshift5 : reciprocalFifthSeries u = 1 / u ^ 5 + reciprocalFifthSeries (1 + u) := by
    rw [reciprocalFifthSeries_eq_inv_fifth_add_shift hu, add_comm 1 u]
  unfold phiSecondSeriesModel phiSecondRem fSeriesModel reciprocalTrigammaSeries
  rw [hshift5]
  field_simp [hu_ne, ne_of_gt hS2_pos]
  ring

/-- Polynomial numerator of `(d/du) phiSecondRem u` over `(1 + u^2 * S_2(1 + u))^5`. -/
noncomputable def phiSecondRemDerivNum (u : ℝ) : ℝ :=
  let A2 := trigammaSeries (1 + u)
  let A3 := reciprocalCubeSeries (1 + u)
  let A4 := reciprocalFourthSeries (1 + u)
  let A5 := reciprocalFifthSeries (1 + u)
  (-24 * A2) +
  (192 * A3) * u +
  (240 * A2 ^ 2 - 432 * A4) * u ^ 2 +
  (288 * A5 - 960 * A2 * A3) * u ^ 3 +
  (1440 * A3 ^ 2 - 120 * A2 ^ 3) * u ^ 4 +
  (384 * A2 ^ 2 * A3 + 576 * A2 * A5 - 1728 * A3 * A4) * u ^ 5 +
  (432 * A2 ^ 2 * A4 + 288 * A3 * A5 + 216 * A4 ^ 2 - 864 * A2 * A3 ^ 2) * u ^ 6 +
  (288 * A2 ^ 2 * A5 + 1536 * A3 ^ 3 - 1728 * A2 * A3 * A4) * u ^ 7 +
  (576 * A2 * A3 * A5 + 432 * A2 * A4 ^ 2 - 864 * A3 ^ 2 * A4) * u ^ 8 +
  (288 * A2 ^ 2 * A3 * A5 + 216 * A2 ^ 2 * A4 ^ 2 + 384 * A3 ^ 4 -
    864 * A2 * A3 ^ 2 * A4) * u ^ 10

/-- Exact `HasDerivAt` for `phiSecondRem u` at any `u > 0`. -/
theorem hasDerivAt_phiSecondRem {u : ℝ} (hu : 0 < u) :
    HasDerivAt phiSecondRem
      (phiSecondRemDerivNum u / (1 + u ^ 2 * trigammaSeries (1 + u)) ^ 5) u := by
  have hu_ne : u ≠ 0 := ne_of_gt hu
  have hS2_pos : 0 < trigammaSeries u := trigammaSeries_pos hu
  have hS2_shift_pos : 0 < trigammaSeries (1 + u) := trigammaSeries_pos (by linarith)
  have hd_u5 : HasDerivAt (fun x : ℝ => 1 / x ^ 5) (-5 / u ^ 6) u := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 5) (5 * u ^ 4) u := by
      simpa using (hasDerivAt_id u).pow 5
    have hinv := hpow.inv (by positivity : u ^ 5 ≠ 0)
    have hfn : (fun x : ℝ => (x ^ 5)⁻¹) = (fun x : ℝ => 1 / x ^ 5) := by
      funext x; simp [one_div]
    rw [hfn] at hinv
    exact hinv.congr_deriv (by field_simp [hu_ne]; ring)
  have hd_S2 : HasDerivAt trigammaSeries (-2 * reciprocalCubeSeries u) u :=
    hasDerivAt_trigammaSeries_simple hu
  have hd_S3 : HasDerivAt reciprocalCubeSeries (-3 * reciprocalFourthSeries u) u :=
    hasDerivAt_reciprocalCubeSeries_simple hu
  have hd_S4 : HasDerivAt reciprocalFourthSeries (-4 * reciprocalFifthSeries u) u :=
    hasDerivAt_reciprocalFourthSeries_simple hu
  have hd_S2_sq : HasDerivAt (fun x => (trigammaSeries x) ^ 2)
      (2 * trigammaSeries u * (-2 * reciprocalCubeSeries u)) u := by
    simpa using hd_S2.pow 2
  have hd_S3_cube : HasDerivAt (fun x => (reciprocalCubeSeries x) ^ 3)
      (3 * (reciprocalCubeSeries u) ^ 2 * (-3 * reciprocalFourthSeries u)) u := by
    simpa using hd_S3.pow 3
  have hd_S2_fourth : HasDerivAt (fun x => (trigammaSeries x) ^ 4)
      (4 * (trigammaSeries u) ^ 3 * (-2 * reciprocalCubeSeries u)) u := by
    simpa using hd_S2.pow 4
  have hd_t1 : HasDerivAt (fun x => 24 * (1 / x ^ 5) * (trigammaSeries x) ^ 2)
      ((24 * (-5 / u ^ 6)) * (trigammaSeries u) ^ 2 +
        (24 * (1 / u ^ 5)) * (2 * trigammaSeries u * (-2 * reciprocalCubeSeries u))) u :=
    (hd_u5.const_mul 24).mul hd_S2_sq
  have hd_t2 : HasDerivAt
      (fun x => 72 * reciprocalCubeSeries x * reciprocalFourthSeries x * trigammaSeries x)
      (((72 * (-3 * reciprocalFourthSeries u)) * reciprocalFourthSeries u +
          (72 * reciprocalCubeSeries u) * (-4 * reciprocalFifthSeries u)) * trigammaSeries u +
        (72 * reciprocalCubeSeries u * reciprocalFourthSeries u) * (-2 * reciprocalCubeSeries u)) u :=
    ((hd_S3.const_mul 72).mul hd_S4).mul hd_S2
  have hd_t3 : HasDerivAt (fun x => 48 * (reciprocalCubeSeries x) ^ 3)
      (48 * (3 * (reciprocalCubeSeries u) ^ 2 * (-3 * reciprocalFourthSeries u))) u :=
    hd_S3_cube.const_mul 48
  have hd_num := (hd_t1.sub hd_t2).add hd_t3
  have hd_quot := hd_num.div hd_S2_fourth (by positivity : (trigammaSeries u) ^ 4 ≠ 0)
  refine hd_quot.congr_deriv ?_
  unfold phiSecondRemDerivNum
  have hshift2 : trigammaSeries u = 1 / u ^ 2 + trigammaSeries (1 + u) := by
    rw [trigammaSeries_eq_inv_sq_add_shift hu, add_comm 1 u]
  have hshift3 : reciprocalCubeSeries u = 1 / u ^ 3 + reciprocalCubeSeries (1 + u) := by
    rw [reciprocalCubeSeries_eq_inv_cube_add_shift hu, add_comm 1 u]
  have hshift4 : reciprocalFourthSeries u = 1 / u ^ 4 + reciprocalFourthSeries (1 + u) := by
    rw [reciprocalFourthSeries_eq_inv_fourth_add_shift hu, add_comm 1 u]
  have hshift5 : reciprocalFifthSeries u = 1 / u ^ 5 + reciprocalFifthSeries (1 + u) := by
    rw [reciprocalFifthSeries_eq_inv_fifth_add_shift hu, add_comm 1 u]
  rw [hshift2, hshift3, hshift4, hshift5]
  have hdenom : 0 < 1 + u ^ 2 * trigammaSeries (1 + u) := by have h0 : 0 ≤ u ^ 2 * trigammaSeries (1 + u) := by { positivity }; linarith
  field_simp [hu_ne, ne_of_gt hdenom]
  ring

/-- Helper interval enclosure for `S_2, S_3, S_4, S_5` on `[1 + uLo, 1 + uHi]`. -/
theorem shifted_series_bounds_on_subinterval {uLo uHi : ℚ} {u : ℝ}
    (huLo : 0 ≤ uLo) (hulo : (uLo : ℝ) ≤ u) (huhi : u ≤ (uHi : ℝ)) :
    (trigammaSeriesLowerBound 2 (1 + uHi) : ℝ) ≤ trigammaSeries (1 + u) ∧
    trigammaSeries (1 + u) ≤ (trigammaSeriesUpperBound 2 (1 + uLo) : ℝ) ∧
    (reciprocalCubeSeriesLowerBound 2 (1 + uHi) : ℝ) ≤ reciprocalCubeSeries (1 + u) ∧
    reciprocalCubeSeries (1 + u) ≤ (reciprocalCubeSeriesUpperBound 2 (1 + uLo) : ℝ) ∧
    (reciprocalFourthSeriesLowerBound 2 (1 + uHi) : ℝ) ≤ reciprocalFourthSeries (1 + u) ∧
    reciprocalFourthSeries (1 + u) ≤ (reciprocalFourthSeriesUpperBound 2 (1 + uLo) : ℝ) ∧
    (reciprocalFifthSeriesLowerBound 2 (1 + uHi) : ℝ) ≤ reciprocalFifthSeries (1 + u) ∧
    reciprocalFifthSeries (1 + u) ≤ (reciprocalFifthSeriesUpperBound 2 (1 + uLo) : ℝ) := by
  have h1lo : (0 : ℚ) < 1 + uLo := by linarith
  have h1hi : (0 : ℚ) < 1 + uHi := by
    have : (uLo : ℝ) ≤ (uHi : ℝ) := le_trans hulo huhi
    have : uLo ≤ uHi := by exact_mod_cast this
    linarith
  have huLoR : (0 : ℝ) ≤ (uLo : ℝ) := by exact_mod_cast huLo
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      (trigammaSeriesLowerBound 2 (1 + uHi) : ℝ)
        ≤ trigammaSeries ((1 + uHi : ℚ) : ℝ) := trigammaSeries_ge_lowerBound 2 h1hi
      _ = trigammaSeries (1 + (uHi : ℝ)) := by rw [Rat.cast_add, Rat.cast_one]
      _ ≤ trigammaSeries (1 + u) := trigammaSeries_antitone (by linarith) (by linarith)
  · calc
      trigammaSeries (1 + u)
        ≤ trigammaSeries (1 + (uLo : ℝ)) := trigammaSeries_antitone (by linarith) (by linarith)
      _ = trigammaSeries ((1 + uLo : ℚ) : ℝ) := by rw [Rat.cast_add, Rat.cast_one]
      _ ≤ (trigammaSeriesUpperBound 2 (1 + uLo) : ℝ) := trigammaSeries_le_upperBound 2 h1lo
  · calc
      (reciprocalCubeSeriesLowerBound 2 (1 + uHi) : ℝ)
        ≤ reciprocalCubeSeries ((1 + uHi : ℚ) : ℝ) := reciprocalCubeSeries_ge_lowerBound 2 h1hi
      _ = reciprocalCubeSeries (1 + (uHi : ℝ)) := by rw [Rat.cast_add, Rat.cast_one]
      _ ≤ reciprocalCubeSeries (1 + u) := reciprocalCubeSeries_antitone (by linarith) (by linarith)
  · calc
      reciprocalCubeSeries (1 + u)
        ≤ reciprocalCubeSeries (1 + (uLo : ℝ)) := reciprocalCubeSeries_antitone (by linarith) (by linarith)
      _ = reciprocalCubeSeries ((1 + uLo : ℚ) : ℝ) := by rw [Rat.cast_add, Rat.cast_one]
      _ ≤ (reciprocalCubeSeriesUpperBound 2 (1 + uLo) : ℝ) := reciprocalCubeSeries_le_upperBound 2 h1lo
  · calc
      (reciprocalFourthSeriesLowerBound 2 (1 + uHi) : ℝ)
        ≤ reciprocalFourthSeries ((1 + uHi : ℚ) : ℝ) := reciprocalFourthSeries_ge_lowerBound 2 h1hi
      _ = reciprocalFourthSeries (1 + (uHi : ℝ)) := by rw [Rat.cast_add, Rat.cast_one]
      _ ≤ reciprocalFourthSeries (1 + u) := reciprocalFourthSeries_antitone (by linarith) (by linarith)
  · calc
      reciprocalFourthSeries (1 + u)
        ≤ reciprocalFourthSeries (1 + (uLo : ℝ)) := reciprocalFourthSeries_antitone (by linarith) (by linarith)
      _ = reciprocalFourthSeries ((1 + uLo : ℚ) : ℝ) := by rw [Rat.cast_add, Rat.cast_one]
      _ ≤ (reciprocalFourthSeriesUpperBound 2 (1 + uLo) : ℝ) := reciprocalFourthSeries_le_upperBound 2 h1lo
  · calc
      (reciprocalFifthSeriesLowerBound 2 (1 + uHi) : ℝ)
        ≤ reciprocalFifthSeries ((1 + uHi : ℚ) : ℝ) := reciprocalFifthSeries_ge_lowerBound 2 h1hi
      _ = reciprocalFifthSeries (1 + (uHi : ℝ)) := by rw [Rat.cast_add, Rat.cast_one]
      _ ≤ reciprocalFifthSeries (1 + u) := reciprocalFifthSeries_antitone (by linarith) (by linarith)
  · calc
      reciprocalFifthSeries (1 + u)
        ≤ reciprocalFifthSeries (1 + (uLo : ℝ)) := reciprocalFifthSeries_antitone (by linarith) (by linarith)
      _ = reciprocalFifthSeries ((1 + uLo : ℚ) : ℝ) := by rw [Rat.cast_add, Rat.cast_one]
      _ ≤ (reciprocalFifthSeriesUpperBound 2 (1 + uLo) : ℝ) := reciprocalFifthSeries_le_upperBound 2 h1lo

private lemma mul_le_mul_nonneg {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hab : a ≤ b) (hcd : c ≤ d) : a * c ≤ b * d :=
  mul_le_mul hab hcd hc (le_trans ha hab)

/-- Computable rational upper bound for `phiSecondRemDerivNum u` on `[uLo, uHi]`
obtained by evaluating every positive monomial at upper endpoints and every
negative monomial at lower endpoints. -/
def qPhiSecondRemDerivNumUpper (uLo uHi : ℚ) : ℚ :=
  let A2_lo := trigammaSeriesLowerBound 2 (1 + uHi)
  let A2_hi := trigammaSeriesUpperBound 2 (1 + uLo)
  let A3_lo := reciprocalCubeSeriesLowerBound 2 (1 + uHi)
  let A3_hi := reciprocalCubeSeriesUpperBound 2 (1 + uLo)
  let A4_lo := reciprocalFourthSeriesLowerBound 2 (1 + uHi)
  let A4_hi := reciprocalFourthSeriesUpperBound 2 (1 + uLo)
  let A5_hi := reciprocalFifthSeriesUpperBound 2 (1 + uLo)
  (-24 * A2_lo) +
  (192 * A3_hi) * uHi +
  (240 * A2_hi ^ 2 * uHi ^ 2 - 432 * A4_lo * uLo ^ 2) +
  (288 * A5_hi * uHi ^ 3 - 960 * A2_lo * A3_lo * uLo ^ 3) +
  (1440 * A3_hi ^ 2 * uHi ^ 4 - 120 * A2_lo ^ 3 * uLo ^ 4) +
  ((384 * A2_hi ^ 2 * A3_hi + 576 * A2_hi * A5_hi) * uHi ^ 5 -
    1728 * A3_lo * A4_lo * uLo ^ 5) +
  ((432 * A2_hi ^ 2 * A4_hi + 288 * A3_hi * A5_hi + 216 * A4_hi ^ 2) * uHi ^ 6 -
    864 * A2_lo * A3_lo ^ 2 * uLo ^ 6) +
  ((288 * A2_hi ^ 2 * A5_hi + 1536 * A3_hi ^ 3) * uHi ^ 7 -
    1728 * A2_lo * A3_lo * A4_lo * uLo ^ 7) +
  ((576 * A2_hi * A3_hi * A5_hi + 432 * A2_hi * A4_hi ^ 2) * uHi ^ 8 -
    864 * A3_lo ^ 2 * A4_lo * uLo ^ 8) +
  ((288 * A2_hi ^ 2 * A3_hi * A5_hi + 216 * A2_hi ^ 2 * A4_hi ^ 2 + 384 * A3_hi ^ 4) * uHi ^ 10 -
    864 * A2_lo * A3_lo ^ 2 * A4_lo * uLo ^ 10)

/-- Soundness of `qPhiSecondRemDerivNumUpper uLo uHi` on `[uLo, uHi]` with `0 ≤ uLo`. -/
theorem phiSecondRemDerivNum_le_qUpper {uLo uHi : ℚ} {u : ℝ}
    (huLo : 0 ≤ uLo) (hulo : (uLo : ℝ) ≤ u) (huhi : u ≤ (uHi : ℝ)) :
    phiSecondRemDerivNum u ≤ (qPhiSecondRemDerivNumUpper uLo uHi : ℝ) := by
  have hb := shifted_series_bounds_on_subinterval huLo hulo huhi
  rcases hb with ⟨hA2_lo, hA2_hi, hA3_lo, hA3_hi, hA4_lo, hA4_hi, _, hA5_hi⟩
  let A2 := trigammaSeries (1 + u)
  let A3 := reciprocalCubeSeries (1 + u)
  let A4 := reciprocalFourthSeries (1 + u)
  let A5 := reciprocalFifthSeries (1 + u)
  let a2l : ℝ := trigammaSeriesLowerBound 2 (1 + uHi)
  let a2h : ℝ := trigammaSeriesUpperBound 2 (1 + uLo)
  let a3l : ℝ := reciprocalCubeSeriesLowerBound 2 (1 + uHi)
  let a3h : ℝ := reciprocalCubeSeriesUpperBound 2 (1 + uLo)
  let a4l : ℝ := reciprocalFourthSeriesLowerBound 2 (1 + uHi)
  let a4h : ℝ := reciprocalFourthSeriesUpperBound 2 (1 + uLo)
  let a5h : ℝ := reciprocalFifthSeriesUpperBound 2 (1 + uLo)
  have h1hi : (0 : ℚ) < 1 + uHi := by
    have : (uLo : ℝ) ≤ (uHi : ℝ) := le_trans hulo huhi
    have : uLo ≤ uHi := by exact_mod_cast this
    linarith
  have huLoR : (0 : ℝ) ≤ (uLo : ℝ) := by exact_mod_cast huLo
  have huLoR : (0 : ℝ) ≤ (uLo : ℝ) := by exact_mod_cast huLo
  have huR : 0 ≤ u := le_trans huLoR hulo
  have ha2l_pos : 0 ≤ a2l := le_of_lt (by
    show (0 : ℝ) < ((trigammaSeriesLowerBound 2 (1 + uHi) : ℚ) : ℝ)
    exact_mod_cast trigammaSeriesLowerBound_pos 2 h1hi)
  have ha3l_pos : 0 ≤ a3l := le_of_lt (by
    show (0 : ℝ) < ((reciprocalCubeSeriesLowerBound 2 (1 + uHi) : ℚ) : ℝ)
    exact_mod_cast reciprocalCubeSeriesLowerBound_pos 2 h1hi)
  have ha4l_pos : 0 ≤ a4l := by
    have h1hiR : (0 : ℝ) < ((1 + uHi : ℚ) : ℝ) := by exact_mod_cast h1hi
    have := fourthSeriesEMLowerAt_pos h1hiR 2 (by decide)
    rw [← cast_qS4EMLowerAt] at this
    exact le_of_lt this
  have hA2_pos : 0 ≤ A2 := le_of_lt (trigammaSeries_pos (by linarith))
  have hA3_pos : 0 ≤ A3 := le_of_lt (reciprocalCubeSeries_pos (by linarith))
  have hA4_pos : 0 ≤ A4 := le_of_lt (reciprocalFourthSeries_pos (by linarith))
  have hA5_pos : 0 ≤ A5 := le_of_lt (reciprocalFifthSeries_pos (by linarith))
  have hm_u1 : A3 * u ≤ a3h * (uHi : ℝ) := mul_le_mul_nonneg hA3_pos huR hA3_hi huhi
  have hm_u2p : A2 ^ 2 * u ^ 2 ≤ a2h ^ 2 * (uHi : ℝ) ^ 2 :=
    mul_le_mul_nonneg (by positivity) (by positivity)
      (pow_le_pow_left₀ hA2_pos hA2_hi 2) (pow_le_pow_left₀ huR huhi 2)
  have hm_u2n : a4l * (uLo : ℝ) ^ 2 ≤ A4 * u ^ 2 :=
    mul_le_mul_nonneg ha4l_pos (by positivity) hA4_lo (pow_le_pow_left₀ huLoR hulo 2)
  have hm_u3p : A5 * u ^ 3 ≤ a5h * (uHi : ℝ) ^ 3 :=
    mul_le_mul_nonneg hA5_pos (by positivity) hA5_hi (pow_le_pow_left₀ huR huhi 3)
  have hm_u3n : a2l * a3l * (uLo : ℝ) ^ 3 ≤ A2 * A3 * u ^ 3 :=
    mul_le_mul_nonneg (mul_nonneg ha2l_pos ha3l_pos) (by positivity)
      (mul_le_mul_nonneg ha2l_pos ha3l_pos hA2_lo hA3_lo) (pow_le_pow_left₀ huLoR hulo 3)
  have hm_u4p : A3 ^ 2 * u ^ 4 ≤ a3h ^ 2 * (uHi : ℝ) ^ 4 :=
    mul_le_mul_nonneg (by positivity) (by positivity)
      (pow_le_pow_left₀ hA3_pos hA3_hi 2) (pow_le_pow_left₀ huR huhi 4)
  have hm_u4n : a2l ^ 3 * (uLo : ℝ) ^ 4 ≤ A2 ^ 3 * u ^ 4 :=
    mul_le_mul_nonneg (by positivity) (by positivity)
      (pow_le_pow_left₀ ha2l_pos hA2_lo 3) (pow_le_pow_left₀ huLoR hulo 4)
  have hm_u5p1 : A2 ^ 2 * A3 * u ^ 5 ≤ a2h ^ 2 * a3h * (uHi : ℝ) ^ 5 :=
    mul_le_mul_nonneg (by positivity) (by positivity)
      (mul_le_mul_nonneg (by positivity) hA3_pos (pow_le_pow_left₀ hA2_pos hA2_hi 2) hA3_hi)
      (pow_le_pow_left₀ huR huhi 5)
  have hm_u5p2 : A2 * A5 * u ^ 5 ≤ a2h * a5h * (uHi : ℝ) ^ 5 :=
    mul_le_mul_nonneg (by positivity) (by positivity)
      (mul_le_mul_nonneg hA2_pos hA5_pos hA2_hi hA5_hi)
      (pow_le_pow_left₀ huR huhi 5)
  have hm_u5n : a3l * a4l * (uLo : ℝ) ^ 5 ≤ A3 * A4 * u ^ 5 :=
    mul_le_mul_nonneg (mul_nonneg ha3l_pos ha4l_pos) (by positivity)
      (mul_le_mul_nonneg ha3l_pos ha4l_pos hA3_lo hA4_lo) (pow_le_pow_left₀ huLoR hulo 5)
  have hm_u6p1 : A2 ^ 2 * A4 * u ^ 6 ≤ a2h ^ 2 * a4h * (uHi : ℝ) ^ 6 :=
    mul_le_mul_nonneg (by positivity) (by positivity)
      (mul_le_mul_nonneg (by positivity) hA4_pos (pow_le_pow_left₀ hA2_pos hA2_hi 2) hA4_hi)
      (pow_le_pow_left₀ huR huhi 6)
  have hm_u6p2 : A3 * A5 * u ^ 6 ≤ a3h * a5h * (uHi : ℝ) ^ 6 :=
    mul_le_mul_nonneg (by positivity) (by positivity)
      (mul_le_mul_nonneg hA3_pos hA5_pos hA3_hi hA5_hi)
      (pow_le_pow_left₀ huR huhi 6)
  have hm_u6p3 : A4 ^ 2 * u ^ 6 ≤ a4h ^ 2 * (uHi : ℝ) ^ 6 :=
    mul_le_mul_nonneg (by positivity) (by positivity)
      (pow_le_pow_left₀ hA4_pos hA4_hi 2) (pow_le_pow_left₀ huR huhi 6)
  have hm_u6n : a2l * a3l ^ 2 * (uLo : ℝ) ^ 6 ≤ A2 * A3 ^ 2 * u ^ 6 :=
    mul_le_mul_nonneg (mul_nonneg ha2l_pos (by positivity)) (by positivity)
      (mul_le_mul_nonneg ha2l_pos (by positivity) hA2_lo (pow_le_pow_left₀ ha3l_pos hA3_lo 2))
      (pow_le_pow_left₀ huLoR hulo 6)
  have hm_u7p1 : A2 ^ 2 * A5 * u ^ 7 ≤ a2h ^ 2 * a5h * (uHi : ℝ) ^ 7 :=
    mul_le_mul_nonneg (by positivity) (by positivity)
      (mul_le_mul_nonneg (by positivity) hA5_pos (pow_le_pow_left₀ hA2_pos hA2_hi 2) hA5_hi)
      (pow_le_pow_left₀ huR huhi 7)
  have hm_u7p2 : A3 ^ 3 * u ^ 7 ≤ a3h ^ 3 * (uHi : ℝ) ^ 7 :=
    mul_le_mul_nonneg (by positivity) (by positivity)
      (pow_le_pow_left₀ hA3_pos hA3_hi 3) (pow_le_pow_left₀ huR huhi 7)
  have hm_u7n : a2l * a3l * a4l * (uLo : ℝ) ^ 7 ≤ A2 * A3 * A4 * u ^ 7 :=
    mul_le_mul_nonneg (mul_nonneg (mul_nonneg ha2l_pos ha3l_pos) ha4l_pos) (by positivity)
      (mul_le_mul_nonneg (mul_nonneg ha2l_pos ha3l_pos) ha4l_pos
        (mul_le_mul_nonneg ha2l_pos ha3l_pos hA2_lo hA3_lo) hA4_lo)
      (pow_le_pow_left₀ huLoR hulo 7)
  have hm_u8p1 : A2 * A3 * A5 * u ^ 8 ≤ a2h * a3h * a5h * (uHi : ℝ) ^ 8 :=
    mul_le_mul_nonneg (by positivity) (by positivity)
      (mul_le_mul_nonneg (by positivity) hA5_pos
        (mul_le_mul_nonneg hA2_pos hA3_pos hA2_hi hA3_hi) hA5_hi)
      (pow_le_pow_left₀ huR huhi 8)
  have hm_u8p2 : A2 * A4 ^ 2 * u ^ 8 ≤ a2h * a4h ^ 2 * (uHi : ℝ) ^ 8 :=
    mul_le_mul_nonneg (by positivity) (by positivity)
      (mul_le_mul_nonneg hA2_pos (by positivity) hA2_hi (pow_le_pow_left₀ hA4_pos hA4_hi 2))
      (pow_le_pow_left₀ huR huhi 8)
  have hm_u8n : a3l ^ 2 * a4l * (uLo : ℝ) ^ 8 ≤ A3 ^ 2 * A4 * u ^ 8 :=
    mul_le_mul_nonneg (mul_nonneg (by positivity) ha4l_pos) (by positivity)
      (mul_le_mul_nonneg (by positivity) ha4l_pos (pow_le_pow_left₀ ha3l_pos hA3_lo 2) hA4_lo)
      (pow_le_pow_left₀ huLoR hulo 8)
  have hm_u10p1 : A2 ^ 2 * A3 * A5 * u ^ 10 ≤ a2h ^ 2 * a3h * a5h * (uHi : ℝ) ^ 10 :=
    mul_le_mul_nonneg (by positivity) (by positivity)
      (mul_le_mul_nonneg (by positivity) hA5_pos
        (mul_le_mul_nonneg (by positivity) hA3_pos (pow_le_pow_left₀ hA2_pos hA2_hi 2) hA3_hi) hA5_hi)
      (pow_le_pow_left₀ huR huhi 10)
  have hm_u10p2 : A2 ^ 2 * A4 ^ 2 * u ^ 10 ≤ a2h ^ 2 * a4h ^ 2 * (uHi : ℝ) ^ 10 :=
    mul_le_mul_nonneg (by positivity) (by positivity)
      (mul_le_mul_nonneg (by positivity) (by positivity)
        (pow_le_pow_left₀ hA2_pos hA2_hi 2) (pow_le_pow_left₀ hA4_pos hA4_hi 2))
      (pow_le_pow_left₀ huR huhi 10)
  have hm_u10p3 : A3 ^ 4 * u ^ 10 ≤ a3h ^ 4 * (uHi : ℝ) ^ 10 :=
    mul_le_mul_nonneg (by positivity) (by positivity)
      (pow_le_pow_left₀ hA3_pos hA3_hi 4) (pow_le_pow_left₀ huR huhi 10)
  have hm_u10n : a2l * a3l ^ 2 * a4l * (uLo : ℝ) ^ 10 ≤ A2 * A3 ^ 2 * A4 * u ^ 10 :=
    mul_le_mul_nonneg (mul_nonneg (mul_nonneg ha2l_pos (by positivity)) ha4l_pos) (by positivity)
      (mul_le_mul_nonneg (mul_nonneg ha2l_pos (by positivity)) ha4l_pos
        (mul_le_mul_nonneg ha2l_pos (by positivity) hA2_lo (pow_le_pow_left₀ ha3l_pos hA3_lo 2)) hA4_lo)
      (pow_le_pow_left₀ huLoR hulo 10)
  unfold phiSecondRemDerivNum qPhiSecondRemDerivNumUpper
  push_cast
  dsimp only [A2, A3, A4, A5, a2l, a2h, a3l, a3h, a4l, a4h, a5h] at *
  linarith

/-- Global upper bound `phiSecondRemDerivNum u ≤ 58 / 5` on `(0, 1/5]`, proved by splitting
`(0, 1/5]` into `(0, 1/15]`, `[1/15, 2/15]`, `[2/15, 1/6]`, and `[1/6, 1/5]`. -/
theorem phiSecondRemDerivNum_le_on_small {u : ℝ} (hu : 0 < u) (hu5 : u ≤ 1 / 5) :
    phiSecondRemDerivNum u ≤ 58 / 5 := by
  by_cases h1 : u ≤ 1 / 15
  · have hq := phiSecondRemDerivNum_le_qUpper (uLo := 0) (uHi := 1 / 15)
      (by norm_num) (le_of_lt (by simpa using hu)) (by simpa using h1)
    have hrat : (qPhiSecondRemDerivNumUpper 0 (1 / 15) : ℝ) ≤ 58 / 5 := by
      have hq : qPhiSecondRemDerivNumUpper 0 (1 / 15) ≤ 58 / 5 := by { native_decide }; have hr := Rat.cast_le (K := ℝ).mpr hq; push_cast at hr; exact hr
    exact le_trans hq hrat
  · push_neg at h1
    by_cases h2 : u ≤ 2 / 15
    · have hq := phiSecondRemDerivNum_le_qUpper (uLo := 1 / 15) (uHi := 2 / 15)
        (by norm_num) (le_of_lt (by simpa using h1)) (by simpa using h2)
      have hrat : (qPhiSecondRemDerivNumUpper (1 / 15) (2 / 15) : ℝ) ≤ 58 / 5 := by
        have hq : qPhiSecondRemDerivNumUpper (1 / 15) (2 / 15) ≤ 58 / 5 := by { native_decide }; have hr := Rat.cast_le (K := ℝ).mpr hq; push_cast at hr; exact hr
      exact le_trans hq hrat
    · push_neg at h2
      by_cases h3 : u ≤ 1 / 6
      · have hq := phiSecondRemDerivNum_le_qUpper (uLo := 2 / 15) (uHi := 1 / 6)
          (by norm_num) (le_of_lt (by simpa using h2)) (by simpa using h3)
        have hrat : (qPhiSecondRemDerivNumUpper (2 / 15) (1 / 6) : ℝ) ≤ 58 / 5 := by
          have hq : qPhiSecondRemDerivNumUpper (2 / 15) (1 / 6) ≤ 58 / 5 := by { native_decide }; have hr := Rat.cast_le (K := ℝ).mpr hq; push_cast at hr; exact hr
        exact le_trans hq hrat
      · push_neg at h3
        have hq := phiSecondRemDerivNum_le_qUpper (uLo := 1 / 6) (uHi := 1 / 5)
          (by norm_num) (le_of_lt (by simpa using h3)) (by simpa using hu5)
        have hrat : (qPhiSecondRemDerivNumUpper (1 / 6) (1 / 5) : ℝ) ≤ 58 / 5 := by
          have hq : qPhiSecondRemDerivNumUpper (1 / 6) (1 / 5) ≤ 58 / 5 := by { native_decide }; have hr := Rat.cast_le (K := ℝ).mpr hq; push_cast at hr; exact hr
        exact le_trans hq hrat

/-- Lipschitz upper bound `phiSecondSeriesModel u₂ - phiSecondSeriesModel u₁ ≤ (63 / 5) * (u₂ - u₁)`
for all `0 < u₁ ≤ u₂ ≤ 1/5`. -/
theorem phiSecondSeriesModel_sub_le_on_small {u₁ u₂ : ℝ}
    (hu₁ : 0 < u₁) (hle : u₁ ≤ u₂) (hu₂ : u₂ ≤ 1 / 5) :
    phiSecondSeriesModel u₂ - phiSecondSeriesModel u₁ ≤ (63 / 5 : ℝ) * (u₂ - u₁) := by
  have hu₂_pos : 0 < u₂ := lt_of_lt_of_le hu₁ hle
  rw [phiSecondSeriesModel_eq_rem_add_shift5 hu₂_pos,
      phiSecondSeriesModel_eq_rem_add_shift5 hu₁]
  -- 1) Bound `phiSecondRem u₂ - phiSecondRem u₁ ≤ (58 / 5) * (u₂ - u₁)`
  have hrem : phiSecondRem u₂ - phiSecondRem u₁ ≤ (58 / 5 : ℝ) * (u₂ - u₁) := by
    let ψ : ℝ → ℝ := fun u => phiSecondRem u - (58 / 5 : ℝ) * u
    have hanti : AntitoneOn ψ (Set.Icc u₁ u₂) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc u₁ u₂)
      · intro u hu
        have hpos : 0 < u := lt_of_lt_of_le hu₁ hu.1
        exact ((hasDerivAt_phiSecondRem hpos).sub
          ((hasDerivAt_id u).const_mul (58 / 5 : ℝ))).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hpos : 0 < u := lt_of_lt_of_le hu₁ (le_of_lt hu.1)
        exact ((hasDerivAt_phiSecondRem hpos).sub
          ((hasDerivAt_id u).const_mul (58 / 5 : ℝ))).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hpos : 0 < u := lt_of_lt_of_le hu₁ (le_of_lt hu.1)
        have hu_le5 : u ≤ 1 / 5 := le_trans (le_of_lt hu.2) hu₂
        have hd : HasDerivAt ψ (phiSecondRemDerivNum u / (1 + u ^ 2 * trigammaSeries (1 + u)) ^ 5 - 58 / 5) u := by simpa [ψ] using (hasDerivAt_phiSecondRem hpos).sub ((hasDerivAt_id u).const_mul (58 / 5 : ℝ))
        rw [hd.deriv]
        have hnum := phiSecondRemDerivNum_le_on_small hpos hu_le5
        have hS2_pos : 0 < trigammaSeries (1 + u) := trigammaSeries_pos (by linarith)
        have hden_ge1 : (1 : ℝ) ≤ (1 + u ^ 2 * trigammaSeries (1 + u)) ^ 5 := by
          have : (1 : ℝ) ≤ 1 + u ^ 2 * trigammaSeries (1 + u) := by have h0 : 0 ≤ u ^ 2 * trigammaSeries (1 + u) := by { positivity }; linarith
          exact one_le_pow₀ this
        have hdiv : phiSecondRemDerivNum u / (1 + u ^ 2 * trigammaSeries (1 + u)) ^ 5 ≤ 58 / 5 := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        linarith
    have hcmp := hanti ⟨le_refl u₁, hle⟩ ⟨hle, le_refl u₂⟩ hle
    dsimp [ψ] at hcmp
    linarith
  -- 2) Bound `24 * S_5(1 + u₂) * f(u₂)^2 - 24 * S_5(1 + u₁) * f(u₁)^2 ≤ 1 * (u₂ - u₁)`
  have hshift5 :
      24 * reciprocalFifthSeries (1 + u₂) * (fSeriesModel u₂) ^ 2 -
          24 * reciprocalFifthSeries (1 + u₁) * (fSeriesModel u₁) ^ 2 ≤
        (1 : ℝ) * (u₂ - u₁) := by
    have hS5_anti : reciprocalFifthSeries (1 + u₂) ≤ reciprocalFifthSeries (1 + u₁) :=
      reciprocalFifthSeries_antitone (by linarith) (by linarith)
    have hS5_hi : reciprocalFifthSeries (1 + u₁) ≤ 21 / 20 := by
      calc
        reciprocalFifthSeries (1 + u₁)
          ≤ reciprocalFifthSeries 1 := reciprocalFifthSeries_antitone (by norm_num) (by linarith)
        _ ≤ (reciprocalFifthSeriesUpperBound 2 1 : ℝ) :=
            by simpa using reciprocalFifthSeries_le_upperBound 2 (by norm_num : (0 : ℚ) < 1)
        _ ≤ 21 / 20 := by
            have hq : reciprocalFifthSeriesUpperBound 2 1 ≤ 21 / 20 := by native_decide
            have hr := Rat.cast_le (K := ℝ).mpr hq
            push_cast at hr; exact hr
    have hfsq : (fSeriesModel u₂) ^ 2 - (fSeriesModel u₁) ^ 2 ≤ (4 / 125 : ℝ) * (u₂ - u₁) := by
      let χ : ℝ → ℝ := fun u => (fSeriesModel u) ^ 2 - (4 / 125 : ℝ) * u
      have hanti : AntitoneOn χ (Set.Icc u₁ u₂) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc u₁ u₂)
        · intro u hu
          have hpos : 0 < u := lt_of_lt_of_le hu₁ hu.1
          exact (((fSeriesModel_hasDerivAt hpos).pow 2).sub
            ((hasDerivAt_id u).const_mul (4 / 125 : ℝ))).continuousAt.continuousWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          have hpos : 0 < u := lt_of_lt_of_le hu₁ (le_of_lt hu.1)
          exact (((fSeriesModel_hasDerivAt hpos).pow 2).sub
            ((hasDerivAt_id u).const_mul (4 / 125 : ℝ))).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          have hpos : 0 < u := lt_of_lt_of_le hu₁ (le_of_lt hu.1)
          have hu_le5 : u ≤ 1 / 5 := le_trans (le_of_lt hu.2) hu₂
          have hd : HasDerivAt χ (((2 : Nat) : ℝ) * fSeriesModel u ^ (2 - 1) * phiSeriesModel u - 4 / 125) u := by simpa [χ] using ((fSeriesModel_hasDerivAt hpos).pow 2).sub ((hasDerivAt_id u).const_mul (4 / 125 : ℝ))
          rw [hd.deriv]
          have hf_lt : fSeriesModel u < u ^ 2 := fSeriesModel_lt_sq hpos
          have hphi_le : phiSeriesModel u ≤ 2 * u := phiSeriesModel_le_two_mul hpos
          have hphi_pos : 0 < phiSeriesModel u := phiSeriesModel_pos hpos
          have hfp : fSeriesModel u * phiSeriesModel u ≤ u ^ 2 * (2 * u) :=
            mul_le_mul (le_of_lt hf_lt) hphi_le (le_of_lt hphi_pos) (by positivity)
          have hu3 : u ^ 3 ≤ (1 / 5 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hpos) hu_le5 3
          have hrew : ((2 : ℕ) : ℝ) * fSeriesModel u ^ (2 - 1) * phiSeriesModel u =
              2 * (fSeriesModel u * phiSeriesModel u) := by norm_num; ring
          linarith
      have hcmp := hanti ⟨le_refl u₁, hle⟩ ⟨hle, le_refl u₂⟩ hle
      dsimp [χ] at hcmp
      linarith
    have hstep1 :
        24 * reciprocalFifthSeries (1 + u₂) * (fSeriesModel u₂) ^ 2 -
            24 * reciprocalFifthSeries (1 + u₁) * (fSeriesModel u₁) ^ 2 ≤
          24 * reciprocalFifthSeries (1 + u₁) * ((fSeriesModel u₂) ^ 2 - (fSeriesModel u₁) ^ 2) := by
      nlinarith [sq_nonneg (fSeriesModel u₂)]
    have hstep2 :
        24 * reciprocalFifthSeries (1 + u₁) * ((fSeriesModel u₂) ^ 2 - (fSeriesModel u₁) ^ 2) ≤
          24 * (21 / 20 : ℝ) * ((4 / 125 : ℝ) * (u₂ - u₁)) := by
      have hdiff_nonneg : 0 ≤ (fSeriesModel u₂) ^ 2 - (fSeriesModel u₁) ^ 2 := by
        have hmono := fSeriesModel_monotone hu₁ hle
        have hf1_pos : 0 ≤ fSeriesModel u₁ := le_of_lt (fSeriesModel_pos hu₁)
        nlinarith
      exact mul_le_mul (by linarith) hfsq hdiff_nonneg (by norm_num)
    linarith
  linarith

/-- Second-order midpoint pairing function for `φ` and `φ'`:
`phiMidpointPairingAux x b t = (φ(x+b-t) - φ(x+t)) - ((b - 2t)/2) * (φ'(x+b-t) + φ'(x+t))`. -/
noncomputable def phiMidpointPairingAux (x b t : ℝ) : ℝ :=
  (phiSeriesModel (x + b - t) - phiSeriesModel (x + t)) -
    ((b - 2 * t) / 2) * (phiPrimeSeriesModel (x + b - t) + phiPrimeSeriesModel (x + t))

/-- Derivative of `phiMidpointPairingAux x b` at `t` with `0 < x + t` and `0 < x + b - t`. -/
theorem hasDerivAt_phiMidpointPairingAux {x b t : ℝ}
    (hxt : 0 < x + t) (hxbt : 0 < x + b - t) :
    HasDerivAt (phiMidpointPairingAux x b)
      (-((b - 2 * t) / 2) * (phiSecondSeriesModel (x + t) - phiSecondSeriesModel (x + b - t))) t := by
  have ht1 : HasDerivAt (fun s : ℝ => x + s) 1 t := by
    simpa using (hasDerivAt_const t x).add (hasDerivAt_id t)
  have ht2 : HasDerivAt (fun s : ℝ => x + b - s) (-1) t := by
    simpa using (hasDerivAt_const t (x + b)).sub (hasDerivAt_id t)
  have hphi1 : HasDerivAt (fun s : ℝ => phiSeriesModel (x + s)) (phiPrimeSeriesModel (x + t)) t := by
    simpa using HasDerivAt.comp t (phiSeriesModel_hasDerivAt hxt) ht1
  have hphi2 : HasDerivAt (fun s : ℝ => phiSeriesModel (x + b - s)) (-phiPrimeSeriesModel (x + b - t)) t := by
    simpa using HasDerivAt.comp t (phiSeriesModel_hasDerivAt hxbt) ht2
  have hphip1 : HasDerivAt (fun s : ℝ => phiPrimeSeriesModel (x + s)) (phiSecondSeriesModel (x + t)) t := by
    simpa using HasDerivAt.comp t (phiPrimeSeriesModel_hasDerivAt hxt) ht1
  have hphip2 : HasDerivAt (fun s : ℝ => phiPrimeSeriesModel (x + b - s)) (-phiSecondSeriesModel (x + b - t)) t := by
    simpa using HasDerivAt.comp t (phiPrimeSeriesModel_hasDerivAt hxbt) ht2
  have hw : HasDerivAt (fun s : ℝ => (b - 2 * s) / 2) (-1) t := by
    have hsub : HasDerivAt (fun s : ℝ => b - 2 * s) (-2) t := by
      simpa using (hasDerivAt_const t b).sub ((hasDerivAt_id t).const_mul 2)
    simpa using hsub.div_const 2
  have hprod : HasDerivAt
      (fun s : ℝ => ((b - 2 * s) / 2) * (phiPrimeSeriesModel (x + b - s) + phiPrimeSeriesModel (x + s)))
      ((-1) * (phiPrimeSeriesModel (x + b - t) + phiPrimeSeriesModel (x + t)) +
        ((b - 2 * t) / 2) * (-phiSecondSeriesModel (x + b - t) + phiSecondSeriesModel (x + t))) t :=
    hw.mul (hphip2.add hphip1)
  have htotal := (hphi2.sub hphi1).sub hprod
  exact htotal.congr_deriv (by ring)

/-- Lower bound `-(21 / 10) * b^3 ≤ 2 * (φ(x+b) - φ(x)) - b * (φ'(x+b) + φ'(x))`
for all `0 < x ≤ 1/10` and `0 < b ≤ 1/10`. -/
theorem phi_trapezoid_error_lower_bound {x b : ℝ}
    (hx : 0 < x) (hx10 : x ≤ 1 / 10) (hb : 0 < b) (hb10 : b ≤ 1 / 10) :
    -(21 / 10 : ℝ) * b ^ 3 ≤
      2 * (phiSeriesModel (x + b) - phiSeriesModel x) -
        b * (phiPrimeSeriesModel (x + b) + phiPrimeSeriesModel x) := by
  let Ψ : ℝ → ℝ := fun t =>
    phiMidpointPairingAux x b t + (21 / 20 : ℝ) * (b - 2 * t) ^ 3
  have hanti : AntitoneOn Ψ (Set.Icc 0 (b / 2)) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 (b / 2))
    · intro t ht
      have hxt : 0 < x + t := by linarith [ht.1]
      have hxbt : 0 < x + b - t := by linarith [ht.2]
      have hcube : HasDerivAt (fun s : ℝ => (21 / 20 : ℝ) * (b - 2 * s) ^ 3)
          ((21 / 20 : ℝ) * (3 * (b - 2 * t) ^ 2 * (-2))) t := by
        have hlin : HasDerivAt (fun s : ℝ => b - 2 * s) (-2) t := by
          simpa using (hasDerivAt_const t b).sub ((hasDerivAt_id t).const_mul 2)
        simpa using (hlin.pow 3).const_mul (21 / 20 : ℝ)
      exact ((hasDerivAt_phiMidpointPairingAux hxt hxbt).add hcube).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hxt : 0 < x + t := by linarith [ht.1]
      have hxbt : 0 < x + b - t := by linarith [ht.2]
      have hcube : HasDerivAt (fun s : ℝ => (21 / 20 : ℝ) * (b - 2 * s) ^ 3)
          ((21 / 20 : ℝ) * (3 * (b - 2 * t) ^ 2 * (-2))) t := by
        have hlin : HasDerivAt (fun s : ℝ => b - 2 * s) (-2) t := by
          simpa using (hasDerivAt_const t b).sub ((hasDerivAt_id t).const_mul 2)
        simpa using (hlin.pow 3).const_mul (21 / 20 : ℝ)
      exact ((hasDerivAt_phiMidpointPairingAux hxt hxbt).add hcube).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hxt : 0 < x + t := by linarith [ht.1]
      have hxbt : 0 < x + b - t := by linarith [ht.2]
      have hcube : HasDerivAt (fun s : ℝ => (21 / 20 : ℝ) * (b - 2 * s) ^ 3)
          ((21 / 20 : ℝ) * (3 * (b - 2 * t) ^ 2 * (-2))) t := by
        have hlin : HasDerivAt (fun s : ℝ => b - 2 * s) (-2) t := by
          simpa using (hasDerivAt_const t b).sub ((hasDerivAt_id t).const_mul 2)
        simpa using (hlin.pow 3).const_mul (21 / 20 : ℝ)
      have hd := (hasDerivAt_phiMidpointPairingAux hxt hxbt).add hcube
      rw [hd.deriv]
      have hlip := phiSecondSeriesModel_sub_le_on_small hxt
        (by linarith [ht.2] : x + t ≤ x + b - t)
        (by linarith [ht.1] : x + b - t ≤ 1 / 5)
      have hw : 0 ≤ (b - 2 * t) / 2 := by linarith [ht.2]
      have hmul := mul_le_mul_of_nonneg_left hlip hw
      have hrhs : (b - 2 * t) / 2 * ((63 / 5 : ℝ) * (x + b - t - (x + t))) + (21 / 20 : ℝ) * (3 * (b - 2 * t) ^ 2 * (-2)) = 0 := by ring
      linarith
  have hcmp := hanti ⟨le_refl 0, by linarith⟩ ⟨by linarith, le_refl (b / 2)⟩ (by linarith)
  have hhalf : Ψ (b / 2) = 0 := by
    dsimp [Ψ, phiMidpointPairingAux]
    have harg : x + b - b / 2 = x + b / 2 := by ring
    rw [harg]
    ring
  have hzero :
      2 * Ψ 0 =
        2 * (phiSeriesModel (x + b) - phiSeriesModel x) -
          b * (phiPrimeSeriesModel (x + b) + phiPrimeSeriesModel x) +
          (21 / 10 : ℝ) * b ^ 3 := by
    dsimp [Ψ, phiMidpointPairingAux]
    ring
  have hb3 : 0 ≤ b ^ 3 := pow_nonneg (le_of_lt hb) 3
  linarith

/-- Bracket expression in the `I(a,b) / b^4` identity for `smallSquare`:
`smallSquareBracket a b = b4Q b * (φ(a+b) - φ(b)) + (2*(f(a+b) - f(a) - f(b) - b*φ(a)) - b*(φ(a+b) - φ(a) - φ(b))) / b^3`. -/
noncomputable def smallSquareBracket (a b : ℝ) : ℝ :=
  b4Q b * (phiSeriesModel (a + b) - phiSeriesModel b) +
    (2 * (fSeriesModel (a + b) - fSeriesModel a - fSeriesModel b - b * phiSeriesModel a) -
      b * (phiSeriesModel (a + b) - phiSeriesModel a - phiSeriesModel b)) / b ^ 3

/-- Exact reduction of `auxiliaryIOnSeriesModel a b / b^4` to `smallSquareBracket a b`. -/
theorem auxiliaryIOnSeriesModel_div_b4_eq_smallSquareBracket {a b : ℝ} (hb : b ≠ 0) :
    auxiliaryIOnSeriesModel a b / b ^ 4 =
      b4P a * smallSquareBracket a b + (b4K a b - b4F b) ^ 2 := by
  rw [auxiliaryIOnSeriesModel_div_b4_identity hb]
  simp only [smallSquareBracket, b4P, b4F, b4Q, b4Omega, b4K, b4L, b4V, additiveIncrement]
  field_simp [hb]
  ring

/-- Derivative of `x ↦ smallSquareBracket x b` for `x > 0` and `b > 0`. -/
theorem hasDerivAt_smallSquareBracket {x b : ℝ} (hx : 0 < x) (hb : 0 < b) :
    HasDerivAt (fun s => smallSquareBracket s b)
      (b4Q b * phiPrimeSeriesModel (x + b) +
        (2 * (phiSeriesModel (x + b) - phiSeriesModel x) -
          b * (phiPrimeSeriesModel (x + b) + phiPrimeSeriesModel x)) / b ^ 3) x := by
  have hxb : 0 < x + b := by linarith
  have ht_xb : HasDerivAt (fun s : ℝ => s + b) 1 x := by
    simpa using (hasDerivAt_id x).add_const b
  have hf_xb : HasDerivAt (fun s : ℝ => fSeriesModel (s + b)) (phiSeriesModel (x + b)) x := by
    simpa using HasDerivAt.comp x (fSeriesModel_hasDerivAt hxb) ht_xb
  have hf_x : HasDerivAt fSeriesModel (phiSeriesModel x) x := fSeriesModel_hasDerivAt hx
  have hphi_xb : HasDerivAt (fun s : ℝ => phiSeriesModel (s + b)) (phiPrimeSeriesModel (x + b)) x := by
    simpa using HasDerivAt.comp x (phiSeriesModel_hasDerivAt hxb) ht_xb
  have hphi_x : HasDerivAt phiSeriesModel (phiPrimeSeriesModel x) x := phiSeriesModel_hasDerivAt hx
  have hterm1 : HasDerivAt (fun s => b4Q b * (phiSeriesModel (s + b) - phiSeriesModel b))
      (b4Q b * phiPrimeSeriesModel (x + b)) x := by
    simpa using (hphi_xb.sub_const (phiSeriesModel b)).const_mul (b4Q b)
  have hnum1 : HasDerivAt
      (fun s => 2 * (fSeriesModel (s + b) - fSeriesModel s - fSeriesModel b - b * phiSeriesModel s))
      (2 * (phiSeriesModel (x + b) - phiSeriesModel x - b * phiPrimeSeriesModel x)) x := by
    have hsub1 := ((hf_xb.sub hf_x).sub_const (fSeriesModel b)).sub (hphi_x.const_mul b)
    simpa using hsub1.const_mul 2
  have hnum2 : HasDerivAt
      (fun s => b * (phiSeriesModel (s + b) - phiSeriesModel s - phiSeriesModel b))
      (b * (phiPrimeSeriesModel (x + b) - phiPrimeSeriesModel x)) x := by
    simpa using ((hphi_xb.sub hphi_x).sub_const (phiSeriesModel b)).const_mul b
  have hterm2 := (hnum1.sub hnum2).div_const (b ^ 3)
  have htot := hterm1.add hterm2
  exact htot.congr_deriv (by ring)

/-- Lower bound `b4Q b * phiPrimeSeriesModel (x + b) ≥ 266 / 125` on `(0, 1/10]^2`. -/
theorem b4Q_mul_phiPrime_lower_on_smallSquare {x b : ℝ}
    (hx : 0 < x) (hx10 : x ≤ 1 / 10) (hb : 0 < b) (hb10 : b ≤ 1 / 10) :
    (266 / 125 : ℝ) ≤ b4Q b * phiPrimeSeriesModel (x + b) := by
  have hQ : (7 / 5 : ℝ) ≤ b4Q b := by
    have hsound := qB4QLower_sound (bLo := 0) (bHi := 1 / 10)
      (by norm_num) hb (le_of_lt (by simpa using hb)) (by simpa using hb10)
    have hrat : (7 / 5 : ℝ) ≤ (qB4QLower 0 (1 / 10) : ℝ) := by
      have hq : (7 / 5 : ℚ) ≤ qB4QLower 0 (1 / 10) := by { native_decide }; have hr := Rat.cast_le (K := ℝ).mpr hq; push_cast at hr; exact hr
    exact le_trans hrat hsound
  have hphip : (38 / 25 : ℝ) ≤ phiPrimeSeriesModel (x + b) := by
    have hanti := phiPrimeSeriesModel_le_of_le_positive (by linarith : 0 < x + b)
      (by linarith : x + b ≤ (1 / 5 : ℝ))
    have h02 := (qPhiPrime30_bounds (by norm_num : (0 : ℚ) < 1 / 5)).1
    have hrat : (38 / 25 : ℝ) ≤ (qPhiPrimeLower30 (1 / 5) : ℝ) := by
      have hq : (38 / 25 : ℚ) ≤ qPhiPrimeLower30 (1 / 5) := by { native_decide }; have hr := Rat.cast_le (K := ℝ).mpr hq; push_cast at hr; exact hr
    exact le_trans hrat (le_trans (by simpa using h02) hanti)
  have : (266 / 125 : ℝ) = (7 / 5 : ℝ) * (38 / 25 : ℝ) := by norm_num
  rw [this]
  exact mul_le_mul hQ hphip (by norm_num) (by linarith)

/-- Lower bound on `smallSquareBracket ε b` near `ε → 0⁺`:
`smallSquareBracket ε b ≥ -(4 * b * ε + 2 * ε^2) / b^3` for all `ε > 0, b > 0`. -/
theorem smallSquareBracket_near_zero_lower_bound {ε b : ℝ} (hε : 0 < ε) (hb : 0 < b) :
    -(4 * b * ε + 2 * ε ^ 2) / b ^ 3 ≤ smallSquareBracket ε b := by
  have hQ_pos : 0 < b4Q b := b4Q_pos hb
  have hphi_mono : phiSeriesModel b ≤ phiSeriesModel (ε + b) :=
    phiSeriesModel_monotone hb (by linarith)
  have hterm1_nonneg : 0 ≤ b4Q b * (phiSeriesModel (ε + b) - phiSeriesModel b) :=
    mul_nonneg (le_of_lt hQ_pos) (sub_nonneg.mpr hphi_mono)
  have htaylor := fSeriesModel_taylor_step_lower_bound hb (le_of_lt hε)
  have harg : b + ε = ε + b := by ring
  rw [harg] at htaylor
  have hphip_nonneg : 0 ≤ (ε ^ 2 / 2) * phiPrimeSeriesModel (ε + b) := by
    have := phiPrimeSeriesModel_pos (by linarith : 0 < ε + b)
    positivity
  have hsec := (phiSeriesModel_secant_step_bounds hb (le_of_lt hε)).2
  rw [harg] at hsec
  have hphip_le2 := phiPrimeSeriesModel_le_two hb
  have hgap_le : phiSeriesModel (ε + b) - phiSeriesModel b ≤ 2 * ε := by
    nlinarith
  have hf_eps : fSeriesModel ε < ε ^ 2 := fSeriesModel_lt_sq hε
  have hphi_eps : phiSeriesModel ε ≤ 2 * ε := phiSeriesModel_le_two_mul hε
  have hphi_b_pos : 0 < phiSeriesModel b := phiSeriesModel_pos hb
  have hnum_ge :
      -(4 * b * ε + 2 * ε ^ 2) ≤
        2 * (fSeriesModel (ε + b) - fSeriesModel ε - fSeriesModel b - b * phiSeriesModel ε) -
          b * (phiSeriesModel (ε + b) - phiSeriesModel ε - phiSeriesModel b) := by
    nlinarith
  have hdiv_ge := div_le_div_of_nonneg_right hnum_ge (by positivity : 0 ≤ b ^ 3)
  unfold smallSquareBracket
  linarith

/-- Unconditional positivity of `auxiliaryIOnSeriesModel a b` on `0 < a ≤ 1/10, 0 < b ≤ 1/10`. -/
theorem auxiliaryI_positive_smallSquare :
    ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 10 →
      0 < b → b ≤ (1 : ℝ) / 10 → 0 < auxiliaryIOnSeriesModel a b := by
  intro a b ha ha10 hb hb10
  let ε : ℝ := min (a / 2) (a * b ^ 3 / (1200 * (b + a)))
  have hε_pos : 0 < ε := by
    dsimp [ε]
    exact lt_min (by positivity) (by positivity)
  have hε_le_half : ε ≤ a / 2 := min_le_left _ _
  have hε_le_bound : ε ≤ a * b ^ 3 / (1200 * (b + a)) := min_le_right _ _
  have hε_le_a : ε ≤ a := by linarith
  let Φ : ℝ → ℝ := fun x => smallSquareBracket x b - (1 / 40 : ℝ) * x
  have hmono : MonotoneOn Φ (Set.Icc ε a) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc ε a)
    · intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hε_pos hx.1
      exact ((hasDerivAt_smallSquareBracket hx_pos hb).sub
        ((hasDerivAt_id x).const_mul (1 / 40 : ℝ))).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hε_pos (le_of_lt hx.1)
      exact ((hasDerivAt_smallSquareBracket hx_pos hb).sub
        ((hasDerivAt_id x).const_mul (1 / 40 : ℝ))).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := lt_of_lt_of_le hε_pos (le_of_lt hx.1)
      have hx_le10 : x ≤ 1 / 10 := le_trans (le_of_lt hx.2) ha10
      have hd : HasDerivAt Φ (b4Q b * phiPrimeSeriesModel (x + b) + (2 * (phiSeriesModel (x + b) - phiSeriesModel x) - b * (phiPrimeSeriesModel (x + b) + phiPrimeSeriesModel x)) / b ^ 3 - 1 / 40) x := by simpa [Φ] using (hasDerivAt_smallSquareBracket hx_pos hb).sub ((hasDerivAt_id x).const_mul (1 / 40 : ℝ))
      rw [hd.deriv]
      have h1 := b4Q_mul_phiPrime_lower_on_smallSquare hx_pos hx_le10 hb hb10
      have h2 := phi_trapezoid_error_lower_bound hx_pos hx_le10 hb hb10
      have h2_div :
          -(21 / 10 : ℝ) ≤
            (2 * (phiSeriesModel (x + b) - phiSeriesModel x) -
              b * (phiPrimeSeriesModel (x + b) + phiPrimeSeriesModel x)) / b ^ 3 := by
        rw [le_div_iff₀ (by positivity : 0 < b ^ 3)]
        exact h2
      linarith
  have hcmp := hmono ⟨le_refl ε, hε_le_a⟩ ⟨hε_le_a, le_refl a⟩ hε_le_a
  dsimp [Φ] at hcmp
  have hnear := smallSquareBracket_near_zero_lower_bound hε_pos hb
  have herr_le : (4 * b * ε + 2 * ε ^ 2) / b ^ 3 ≤ a / 200 := by
    have hnum_le : 4 * b * ε + 2 * ε ^ 2 ≤ 4 * (b + a) * ε := by nlinarith
    have h1 : (4 * b * ε + 2 * ε ^ 2) / b ^ 3 ≤ (4 * (b + a) * ε) / b ^ 3 :=
      div_le_div_of_nonneg_right hnum_le (by positivity)
    have h2 : (4 * (b + a) * ε) / b ^ 3 ≤ a / 300 := by
      rw [div_le_iff₀ (by positivity : 0 < b ^ 3)]
      have := (le_div_iff₀ (by positivity : 0 < 1200 * (b + a))).mp hε_le_bound
      linarith
    linarith
  have hbracket_pos : 0 < smallSquareBracket a b := by
    rw [neg_div] at hnear
    have : (1 / 40 : ℝ) * (a - ε) ≥ a / 80 := by linarith
    linarith
  have hP_pos : 0 < b4P a := phiSeriesModel_pos ha
  have hdiv_pos : 0 < auxiliaryIOnSeriesModel a b / b ^ 4 := by
    rw [auxiliaryIOnSeriesModel_div_b4_eq_smallSquareBracket (ne_of_gt hb)]
    have : 0 < b4P a * smallSquareBracket a b := mul_pos hP_pos hbracket_pos
    have : 0 ≤ (b4K a b - b4F b) ^ 2 := sq_nonneg _
    linarith
  have hb4 : 0 < b ^ 4 := by positivity
  calc
    0 < (auxiliaryIOnSeriesModel a b / b ^ 4) * b ^ 4 := mul_pos hdiv_pos hb4
    _ = auxiliaryIOnSeriesModel a b := by
      field_simp [ne_of_gt hb]

/-! ## Section 6: Unconditional Global Positivity of `auxiliaryIOnSeriesModel` -/

/-- Complete bundle of all archived scalar residual certificates (v23). -/
noncomputable def archivedScalarIResidualCertificatesV23 : ArchivedScalarIResidualCertificatesV18 where
  smallSquare := auxiliaryI_positive_smallSquare
  smallA01 := smallA01_all_leaves_certified
  smallA1To10 := smallA1To10_all_leaves_certified
  smallA10To100 := smallA10To100_all_leaves_certified
  smallB4Low := smallB4Low_all_leaves_certified
  smallB4High := smallB4High_all_leaves_certified
  largeAModerateB := auxiliaryI_positive_largeAModerateB
  largeASmallB := auxiliaryI_positive_largeASmallB
  largeB := auxiliaryI_positive_largeB

/-- Unconditional global positivity theorem for `auxiliaryIOnSeriesModel` on `(0, ∞)²`. -/
theorem auxiliaryIOnSeriesModel_positive_all :
    ∀ a b : ℝ, 0 < a → 0 < b → 0 < auxiliaryIOnSeriesModel a b :=
  auxiliaryI_positive_global_from_leaf_families_v18 archivedScalarIResidualCertificatesV23

end CurvatureFormalization

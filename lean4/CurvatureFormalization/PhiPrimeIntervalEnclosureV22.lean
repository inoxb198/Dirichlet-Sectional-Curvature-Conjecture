import BetaCurvature.SeriesModel

/-!
# Interval enclosures for the derivative of the scalar series model

This file isolates a missing analytic bridge used by the small-coordinate
certificates.  It turns the signed Euler--Maclaurin enclosures for S₂, S₃ and
S₄ into lower and upper bounds for

  φ'(x) = 8 S₃(x)^2 / S₂(x)^3 - 6 S₄(x) / S₂(x)^2.

Unlike a pointwise numerical estimate, the interval theorem below applies to
all real x in [x₀,x₁].  The proof only uses the already-proved monotonicity of
individual reciprocal-power series and the signed tail enclosures.  It does
not assume φ'' ≤ 0.

This is a source-level addition; the current runtime has no Lean/Lake binary,
so the file still needs elaboration under the pinned v4.19.0 + Mathlib toolchain.
-/

namespace CurvatureFormalization

open BetaCurvature

/-- Lower interval enclosure for φ′ from the lower S₃ endpoint and upper S₂,S₄
endpoints. -/
def phiPrimeSeriesIntervalLower (x₀ x₁ : ℝ) (N₂ N₃ N₄ : ℕ) : ℝ :=
  8 * (cubeSeriesEMLowerAt x₁ N₃) ^ 2 /
      (squareSeriesEMUpperAt x₀ N₂) ^ 3 -
    6 * fourthSeriesEMUpperAt x₀ N₄ /
      (squareSeriesEMLowerAt x₁ N₂) ^ 2

/-- Upper interval enclosure for φ′ from the upper S₃ endpoint and lower S₂,S₄
endpoints. -/
def phiPrimeSeriesIntervalUpper (x₀ x₁ : ℝ) (N₂ N₃ N₄ : ℕ) : ℝ :=
  8 * (cubeSeriesEMUpperAt x₀ N₃) ^ 2 /
      (squareSeriesEMLowerAt x₁ N₂) ^ 3 -
    6 * fourthSeriesEMLowerAt x₁ N₄ /
      (squareSeriesEMUpperAt x₀ N₂) ^ 2

/-- On a positive interval, the EM lower/upper expressions enclose φ′ at every
point.  The truncation indices need only be positive; all endpoint values are
exact finite rational expressions whenever x₀,x₁ are rational. -/
theorem phiPrimeSeriesModel_interval_bounds
    {x₀ x x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁)
    (N₂ N₃ N₄ : ℕ) (hN₂ : 0 < N₂) (hN₃ : 0 < N₃) (hN₄ : 0 < N₄) :
    phiPrimeSeriesIntervalLower x₀ x₁ N₂ N₃ N₄ ≤ phiPrimeSeriesModel x ∧
      phiPrimeSeriesModel x ≤ phiPrimeSeriesIntervalUpper x₀ x₁ N₂ N₃ N₄ := by
  have hx : 0 < x := lt_of_lt_of_le hx₀ hx₀x
  have h₂ := trigammaSeries_EM_enclosure_on_interval hx₀ hx₀x hxx₁ N₂ hN₂
  have h₃ := reciprocalCubeSeries_EM_enclosure_on_interval hx₀ hx₀x hxx₁ N₃ hN₃
  have h₄ := reciprocalFourthSeries_EM_enclosure_on_interval hx₀ hx₀x hxx₁ N₄ hN₄
  let S₂ : ℝ := trigammaSeries x
  let S₃ : ℝ := reciprocalCubeSeries x
  let S₄ : ℝ := reciprocalFourthSeries x
  let L₂ : ℝ := squareSeriesEMLowerAt x₁ N₂
  let U₂ : ℝ := squareSeriesEMUpperAt x₀ N₂
  let L₃ : ℝ := cubeSeriesEMLowerAt x₁ N₃
  let U₃ : ℝ := cubeSeriesEMUpperAt x₀ N₃
  let L₄ : ℝ := fourthSeriesEMLowerAt x₁ N₄
  let U₄ : ℝ := fourthSeriesEMUpperAt x₀ N₄
  have hS₂pos : 0 < S₂ := by dsimp [S₂]; exact trigammaSeries_pos hx
  have hS₃pos : 0 < S₃ := by dsimp [S₃]; exact reciprocalCubeSeries_pos_model hx
  have hS₄pos : 0 < S₄ := by
    dsimp [S₄, reciprocalFourthSeries]
    have hterm : 0 < reciprocalFourthTerm x 0 := by
      unfold reciprocalFourthTerm
      positivity
    have hsum := (summable_reciprocalFourthTerm hx).sum_le_tsum
      ({0} : Finset ℕ) (by intro k hk; unfold reciprocalFourthTerm; positivity)
    have hfirst : reciprocalFourthTerm x 0 ≤ reciprocalFourthSeries x := by
      simpa [reciprocalFourthSeries] using hsum
    exact lt_of_lt_of_le hterm hfirst
  have hL₂pos : 0 < L₂ := by
    dsimp [L₂]
    exact squareSeriesEMLowerAt_pos (lt_of_lt_of_le hx₀ (le_trans hx₀x hxx₁)) N₂ hN₂
  have hU₂pos : 0 < U₂ := by
    dsimp [U₂]
    exact squareSeriesEMUpperAt_pos hx₀ N₂ hN₂
  have hL₃pos : 0 < L₃ := by
    dsimp [L₃]
    exact cubeSeriesEMLowerAt_pos (lt_of_lt_of_le hx₀ (le_trans hx₀x hxx₁)) N₃ hN₃
  have hU₃pos : 0 < U₃ := by
    dsimp [U₃]
    exact cubeSeriesEMUpperAt_pos hx₀ N₃ hN₃
  have hL₄pos : 0 < L₄ := by
    dsimp [L₄]
    exact fourthSeriesEMLowerAt_pos (lt_of_lt_of_le hx₀ (le_trans hx₀x hxx₁)) N₄ hN₄
  have hU₄pos : 0 < U₄ := by
    dsimp [U₄]
    exact fourthSeriesEMUpperAt_pos hx₀ N₄ hN₄
  have hL₂S₂ : L₂ ≤ S₂ := by dsimp [L₂, S₂]; exact h₂.1
  have hS₂U₂ : S₂ ≤ U₂ := by dsimp [S₂, U₂]; exact h₂.2
  have hL₃S₃ : L₃ ≤ S₃ := by dsimp [L₃, S₃]; exact h₃.1
  have hS₃U₃ : S₃ ≤ U₃ := by dsimp [S₃, U₃]; exact h₃.2
  have hL₄S₄ : L₄ ≤ S₄ := by dsimp [L₄, S₄]; exact h₄.1
  have hS₄U₄ : S₄ ≤ U₄ := by dsimp [S₄, U₄]; exact h₄.2
  have hL₂sq : L₂ ^ 2 ≤ S₂ ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hL₂S₂) (by positivity : 0 ≤ S₂ + L₂)
    nlinarith [hprod]
  have hS₂Usq : S₂ ^ 2 ≤ U₂ ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hS₂U₂) (by positivity : 0 ≤ U₂ + S₂)
    nlinarith [hprod]
  have hL₃sq : L₃ ^ 2 ≤ S₃ ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hL₃S₃) (by positivity : 0 ≤ S₃ + L₃)
    nlinarith [hprod]
  have hS₃Usq : S₃ ^ 2 ≤ U₃ ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hS₃U₃) (by positivity : 0 ≤ U₃ + S₃)
    nlinarith [hprod]
  have hS₂Ucube : S₂ ^ 3 ≤ U₂ ^ 3 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hS₂U₂)
      (by positivity : 0 ≤ U₂ ^ 2 + U₂ * S₂ + S₂ ^ 2)
    nlinarith [hprod]
  have hL₂Scube : L₂ ^ 3 ≤ S₂ ^ 3 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hL₂S₂)
      (by positivity : 0 ≤ S₂ ^ 2 + S₂ * L₂ + L₂ ^ 2)
    nlinarith [hprod]
  have hterm1Lower :
      8 * L₃ ^ 2 / U₂ ^ 3 ≤ 8 * S₃ ^ 2 / S₂ ^ 3 := by
    apply (div_le_div_iff₀ (pow_pos hU₂pos 3) (pow_pos hS₂pos 3)).2
    have hprod₁ : L₃ ^ 2 * S₂ ^ 3 ≤ S₃ ^ 2 * S₂ ^ 3 :=
      mul_le_mul_of_nonneg_right hL₃sq (by positivity)
    have hprod₂ : S₃ ^ 2 * S₂ ^ 3 ≤ S₃ ^ 2 * U₂ ^ 3 :=
      mul_le_mul_of_nonneg_left hS₂Ucube (by positivity)
    nlinarith [le_trans hprod₁ hprod₂]
  have hterm2Lower : S₄ / S₂ ^ 2 ≤ U₄ / L₂ ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hS₂pos) (sq_pos_of_pos hL₂pos)).2
    have hprod₁ : S₄ * L₂ ^ 2 ≤ U₄ * L₂ ^ 2 :=
      mul_le_mul_of_nonneg_right hS₄U₄ (sq_nonneg L₂)
    have hprod₂ : U₄ * L₂ ^ 2 ≤ U₄ * S₂ ^ 2 :=
      mul_le_mul_of_nonneg_left hL₂sq (le_of_lt hU₄pos)
    exact le_trans hprod₁ hprod₂
  have hterm1Upper :
      8 * S₃ ^ 2 / S₂ ^ 3 ≤ 8 * U₃ ^ 2 / L₂ ^ 3 := by
    apply (div_le_div_iff₀ (pow_pos hS₂pos 3) (pow_pos hL₂pos 3)).2
    have hprod₁ : S₃ ^ 2 * L₂ ^ 3 ≤ U₃ ^ 2 * L₂ ^ 3 :=
      mul_le_mul_of_nonneg_right hS₃Usq (by positivity)
    have hprod₂ : U₃ ^ 2 * L₂ ^ 3 ≤ U₃ ^ 2 * S₂ ^ 3 :=
      mul_le_mul_of_nonneg_left hL₂Scube (by positivity)
    nlinarith [le_trans hprod₁ hprod₂]
  have hterm2Upper : L₄ / U₂ ^ 2 ≤ S₄ / S₂ ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hU₂pos) (sq_pos_of_pos hS₂pos)).2
    have hprod₁ : L₄ * S₂ ^ 2 ≤ S₄ * S₂ ^ 2 :=
      mul_le_mul_of_nonneg_right hL₄S₄ (sq_nonneg S₂)
    have hprod₂ : S₄ * S₂ ^ 2 ≤ S₄ * U₂ ^ 2 :=
      mul_le_mul_of_nonneg_left hS₂Usq (le_of_lt hS₄pos)
    exact le_trans hprod₁ hprod₂
  have hformula : phiPrimeSeriesModel x =
      8 * S₃ ^ 2 / S₂ ^ 3 - 6 * S₄ / S₂ ^ 2 := by
    dsimp [S₂, S₃, S₄]
    unfold phiPrimeSeriesModel
    field_simp [ne_of_gt (trigammaSeries_pos hx)]
    <;> ring
  rw [hformula]
  constructor
  · have hneg :=
      (mul_le_mul_of_nonpos_left hterm2Lower (by norm_num : (-6 : ℝ) ≤ 0))
    change
      8 * L₃ ^ 2 / U₂ ^ 3 - 6 * U₄ / L₂ ^ 2 ≤
        8 * S₃ ^ 2 / S₂ ^ 3 - 6 * S₄ / S₂ ^ 2
    nlinarith [hterm1Lower, hneg]
  · have hneg :=
      (mul_le_mul_of_nonpos_left hterm2Upper (by norm_num : (-6 : ℝ) ≤ 0))
    change
      8 * S₃ ^ 2 / S₂ ^ 3 - 6 * S₄ / S₂ ^ 2 ≤
        8 * U₃ ^ 2 / L₂ ^ 3 - 6 * L₄ / U₂ ^ 2
    nlinarith [hterm1Upper, hneg]

/-- The secant slope of `φ` is bounded by any uniform upper bound for `φ′`
on the open segment.  This is the mean-value-theorem step needed to turn the
interval enclosure above into a rigorous bound for the scaled gap
`(φ(b+a)-φ(b))/a`. -/
theorem phiSeriesModel_secant_slope_le_of_deriv_le
    {b c M : ℝ} (hb : 0 < b) (hbc : b < c)
    (hupper : ∀ x : ℝ, b < x → x < c → phiPrimeSeriesModel x ≤ M) :
    (phiSeriesModel c - phiSeriesModel b) / (c - b) ≤ M := by
  have hcont : ContinuousOn phiSeriesModel (Set.Icc b c) := by
    intro x hx
    exact (phiSeriesModel_hasDerivAt (lt_of_lt_of_le hb hx.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo b c,
      HasDerivAt phiSeriesModel (phiPrimeSeriesModel x) x := by
    intro x hx
    exact phiSeriesModel_hasDerivAt (lt_trans hb hx.1)
  obtain ⟨x, hx, hslope⟩ :=
    exists_hasDerivAt_eq_slope phiSeriesModel phiPrimeSeriesModel hbc hcont hderiv
  rw [← hslope]
  exact hupper x hx.1 hx.2

/-- The scaled increment of `φ` is bounded by the interval-certified upper
endpoint for `φ′`.  Unlike a heuristic finite difference, this follows from
`phiPrimeSeriesModel_interval_bounds` and the mean value theorem. -/
theorem phiSeriesModel_gap_ratio_le_interval_upper
    {a b x₀ x₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx₀ : 0 < x₀) (hx₀b : x₀ ≤ b) (hsumHi : a + b ≤ x₁)
    (N₂ N₃ N₄ : ℕ) (hN₂ : 0 < N₂) (hN₃ : 0 < N₃) (hN₄ : 0 < N₄) :
    (phiSeriesModel (a + b) - phiSeriesModel b) / a ≤
      phiPrimeSeriesIntervalUpper x₀ x₁ N₂ N₃ N₄ := by
  let U : ℝ := phiPrimeSeriesIntervalUpper x₀ x₁ N₂ N₃ N₄
  have hbc : b < a + b := by linarith
  have hupper : ∀ x : ℝ, b < x → x < a + b → phiPrimeSeriesModel x ≤ U := by
    intro x hbx hxc
    have hx₀x : x₀ ≤ x := le_trans hx₀b (le_of_lt hbx)
    have hxx₁ : x ≤ x₁ := le_trans (le_of_lt hxc) hsumHi
    exact (phiPrimeSeriesModel_interval_bounds hx₀ hx₀x hxx₁
      N₂ N₃ N₄ hN₂ hN₃ hN₄).2
  have hslope := phiSeriesModel_secant_slope_le_of_deriv_le hb hbc hupper
  have hden : (a + b) - b = a := by ring
  calc
    (phiSeriesModel (a + b) - phiSeriesModel b) / a =
        (phiSeriesModel (a + b) - phiSeriesModel b) / ((a + b) - b) := by
          congr 1 <;> linarith [hden]
    _ ≤ U := by simpa [U] using hslope

/-- A strictly positive exact interval lower margin immediately yields
pointwise positivity of the derivative throughout that interval.  This is the
certificate-facing corollary: a rational leaf only needs to prove the lower
endpoint expression positive by exact arithmetic. -/
theorem phiPrimeSeriesModel_pos_of_interval_margin
    {x₀ x x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁)
    (N₂ N₃ N₄ : ℕ) (hN₂ : 0 < N₂) (hN₃ : 0 < N₃) (hN₄ : 0 < N₄)
    (hmargin : 0 < phiPrimeSeriesIntervalLower x₀ x₁ N₂ N₃ N₄) :
    0 < phiPrimeSeriesModel x := by
  exact lt_of_lt_of_le hmargin
    (phiPrimeSeriesModel_interval_bounds hx₀ hx₀x hxx₁
      N₂ N₃ N₄ hN₂ hN₃ hN₄).1

end CurvatureFormalization

import CurvatureFormalization.SmallB4ScalarCertificatesV18
import CurvatureFormalization.SmallAScaledEndpointAuditV23

/-!
# Exact Endpoint Audit and Soundness Bridge for the 29 Small-`b` (`I / b^4`) Leaves (v23)

This module formalizes the exact 1-step shift identities for `b4F`, `b4Q`, and `b4Omega`,
the global inequality `b4Omega b > -4 * b4Q b`, the midpoint Mean Value Theorem bound
for `b4V`, the finite telescoping Mean Value Theorem bounds for `b4K`, `b4L`, and `b4V`,
and the computable rational record verifier `SmallB4Record.Valid` that lifts the 29 rows
of `certificates/v20_leaf_constants/small_b4_component_leaves.tsv` into
`SmallB4ScalarLeaf` certificates over `auxiliaryIB4CorrectedCover` and
`auxiliaryIB4PairingCover`.
-/

namespace CurvatureFormalization

open BetaCurvature
open scoped BigOperators

/-! ## Section 0: Rational Series Bound Wrappers and Monotonicity / Step Helpers -/

theorem cast_qS5EMLowerAt (x : ℚ) (N : ℕ) :
    ((qS5EMLowerAt x N : ℚ) : ℝ) =
      BetaCurvature.fifthSeriesEMLowerAt (x : ℝ) N := by
  simp [qS5EMLowerAt, qReciprocalPowerPartial, BetaCurvature.fifthSeriesEMLowerAt,
    BetaCurvature.fifthSeriesPartial, BetaCurvature.reciprocalFifthTerm,
    cast_qS5EMMain]

/-- Rational lower and upper Euler--Maclaurin endpoint bounds indexed by `(N : ℕ) (x : ℚ)`. -/
def trigammaSeriesLowerBound (N : ℕ) (x : ℚ) : ℚ := qS2EMLowerAt x N
def trigammaSeriesUpperBound (N : ℕ) (x : ℚ) : ℚ := qS2EMUpperAt x N
def reciprocalCubeSeriesLowerBound (N : ℕ) (x : ℚ) : ℚ := qS3EMLowerAt x N
def reciprocalCubeSeriesUpperBound (N : ℕ) (x : ℚ) : ℚ := qS3EMUpperAt x N
def reciprocalFourthSeriesLowerBound (N : ℕ) (x : ℚ) : ℚ := qS4EMLowerAt x N
def reciprocalFourthSeriesUpperBound (N : ℕ) (x : ℚ) : ℚ := qS4EMUpperAt x N
def reciprocalFifthSeriesLowerBound (N : ℕ) (x : ℚ) : ℚ := qS5EMLowerAt x N
def reciprocalFifthSeriesUpperBound (N : ℕ) (x : ℚ) : ℚ := qS5EMUpperAt x N

def fSeriesModelLowerBound (N : ℕ) (x : ℚ) : ℚ := qSeriesFLower x N
def fSeriesModelUpperBound (N : ℕ) (x : ℚ) : ℚ := qSeriesFUpper x N
def phiSeriesModelLowerBound (N : ℕ) (x : ℚ) : ℚ := qSeriesPhiLower x N N
def phiSeriesModelUpperBound (N : ℕ) (x : ℚ) : ℚ := qSeriesPhiUpper x N N

/-- 30-term rational endpoint enclosures for `φ'(x)`. -/
def qPhiPrimeLower30 (x : ℚ) : ℚ := qPhiPrimeLower x 30 30 30
def qPhiPrimeUpper30 (x : ℚ) : ℚ := qPhiPrimeUpper x 30 30 30

theorem trigammaSeries_ge_lowerBound (N : ℕ) [NeZero N] {x : ℚ} (hx : 0 < x) :
    (trigammaSeriesLowerBound N x : ℝ) ≤ trigammaSeries (x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [trigammaSeriesLowerBound, cast_qS2EMLowerAt]
  exact (trigammaSeries_EM_enclosure_on_interval hxR le_rfl le_rfl N hN).1

theorem trigammaSeries_le_upperBound (N : ℕ) [NeZero N] {x : ℚ} (hx : 0 < x) :
    trigammaSeries (x : ℝ) ≤ (trigammaSeriesUpperBound N x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [trigammaSeriesUpperBound, cast_qS2EMUpperAt]
  exact (trigammaSeries_EM_enclosure_on_interval hxR le_rfl le_rfl N hN).2

theorem trigammaSeriesLowerBound_pos (N : ℕ) [NeZero N] {x : ℚ} (hx : 0 < x) :
    0 < trigammaSeriesLowerBound N x := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hposR : 0 < (trigammaSeriesLowerBound N x : ℝ) := by
    rw [trigammaSeriesLowerBound, cast_qS2EMLowerAt]
    exact squareSeriesEMLowerAt_pos hxR N hN
  exact_mod_cast hposR

theorem reciprocalCubeSeries_ge_lowerBound (N : ℕ) [NeZero N] {x : ℚ} (hx : 0 < x) :
    (reciprocalCubeSeriesLowerBound N x : ℝ) ≤ reciprocalCubeSeries (x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [reciprocalCubeSeriesLowerBound, cast_qS3EMLowerAt]
  exact (reciprocalCubeSeries_EM_enclosure_on_interval hxR le_rfl le_rfl N hN).1

theorem reciprocalCubeSeries_le_upperBound (N : ℕ) [NeZero N] {x : ℚ} (hx : 0 < x) :
    reciprocalCubeSeries (x : ℝ) ≤ (reciprocalCubeSeriesUpperBound N x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [reciprocalCubeSeriesUpperBound, cast_qS3EMUpperAt]
  exact (reciprocalCubeSeries_EM_enclosure_on_interval hxR le_rfl le_rfl N hN).2

theorem reciprocalCubeSeriesLowerBound_pos (N : ℕ) [NeZero N] {x : ℚ} (hx : 0 < x) :
    0 < reciprocalCubeSeriesLowerBound N x := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hposR : 0 < (reciprocalCubeSeriesLowerBound N x : ℝ) := by
    rw [reciprocalCubeSeriesLowerBound, cast_qS3EMLowerAt]
    exact cubeSeriesEMLowerAt_pos hxR N hN
  exact_mod_cast hposR

theorem reciprocalFourthSeries_ge_lowerBound (N : ℕ) [NeZero N] {x : ℚ} (hx : 0 < x) :
    (reciprocalFourthSeriesLowerBound N x : ℝ) ≤ reciprocalFourthSeries (x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [reciprocalFourthSeriesLowerBound, cast_qS4EMLowerAt]
  exact (reciprocalFourthSeries_EM_enclosure_on_interval hxR le_rfl le_rfl N hN).1

theorem reciprocalFourthSeries_le_upperBound (N : ℕ) [NeZero N] {x : ℚ} (hx : 0 < x) :
    reciprocalFourthSeries (x : ℝ) ≤ (reciprocalFourthSeriesUpperBound N x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [reciprocalFourthSeriesUpperBound, cast_qS4EMUpperAt]
  exact (reciprocalFourthSeries_EM_enclosure_on_interval hxR le_rfl le_rfl N hN).2

theorem reciprocalFifthSeries_ge_lowerBound (N : ℕ) [NeZero N] {x : ℚ} (hx : 0 < x) :
    (reciprocalFifthSeriesLowerBound N x : ℝ) ≤ reciprocalFifthSeries (x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [reciprocalFifthSeriesLowerBound, cast_qS5EMLowerAt]
  exact (reciprocalFifthSeries_EM_enclosure_on_interval hxR le_rfl le_rfl N hN).1

theorem reciprocalFifthSeries_le_upperBound (N : ℕ) [NeZero N] {x : ℚ} (hx : 0 < x) :
    reciprocalFifthSeries (x : ℝ) ≤ (reciprocalFifthSeriesUpperBound N x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [reciprocalFifthSeriesUpperBound, cast_qS5EMUpperAt]
  exact (reciprocalFifthSeries_EM_enclosure_on_interval hxR le_rfl le_rfl N hN).2

theorem fSeriesModel_le_upperBound (N : ℕ) [NeZero N] {x : ℚ} (hx : 0 < x) :
    fSeriesModel (x : ℝ) ≤ (fSeriesModelUpperBound N x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [fSeriesModelUpperBound, cast_qSeriesFUpper]
  exact (fSeriesModel_interval_bounds hxR le_rfl le_rfl N N hN hN).2

theorem phiSeriesModel_ge_lowerBound (N : ℕ) [NeZero N] {x : ℚ} (hx : 0 < x) :
    (phiSeriesModelLowerBound N x : ℝ) ≤ phiSeriesModel (x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [phiSeriesModelLowerBound, cast_qSeriesPhiLower]
  exact (phiSeriesModel_interval_bounds hxR le_rfl le_rfl N N hN hN).1

theorem phiSeriesModel_le_upperBound (N : ℕ) [NeZero N] {x : ℚ} (hx : 0 < x) :
    phiSeriesModel (x : ℝ) ≤ (phiSeriesModelUpperBound N x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  rw [phiSeriesModelUpperBound, cast_qSeriesPhiUpper]
  exact (phiSeriesModel_interval_bounds hxR le_rfl le_rfl N N hN hN).2

theorem qPhiPrime30_bounds {x : ℚ} (hx : 0 < x) :
    (qPhiPrimeLower30 x : ℝ) ≤ phiPrimeSeriesModel (x : ℝ) ∧
      phiPrimeSeriesModel (x : ℝ) ≤ (qPhiPrimeUpper30 x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  rw [qPhiPrimeLower30, qPhiPrimeUpper30, cast_qPhiPrimeLower, cast_qPhiPrimeUpper]
  exact phiPrimeSeriesModel_interval_bounds hxR le_rfl le_rfl 30 30 30
    (by norm_num) (by norm_num) (by norm_num)

theorem reciprocalCubeSeries_pos {x : ℝ} (hx : 0 < x) :
    0 < reciprocalCubeSeries x :=
  reciprocalCubeSeries_pos_model hx

theorem phiPrimeSeriesModel_pos {x : ℝ} (hx : 0 < x) :
    0 < phiPrimeSeriesModel x :=
  phiPrimeSeriesModel_pos_all hx

theorem phiSeriesModel_monotone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    phiSeriesModel x ≤ phiSeriesModel y :=
  phiSeriesModel_le_of_le_positive hx (lt_of_lt_of_le hx hxy) hxy

theorem fSeriesModel_monotone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    fSeriesModel x ≤ fSeriesModel y := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hS2 := trigammaSeries_antitone hx hxy
  unfold fSeriesModel reciprocalTrigammaSeries
  rw [inv_eq_one_div, inv_eq_one_div]
  exact one_div_le_one_div_of_le (trigammaSeries_pos hy) hS2

theorem phiSeriesModel_secant_step_bounds {u d : ℝ} (hu : 0 < u) (hd : 0 ≤ d) :
    d * phiPrimeSeriesModel (u + d) ≤ phiSeriesModel (u + d) - phiSeriesModel u ∧
      phiSeriesModel (u + d) - phiSeriesModel u ≤ d * phiPrimeSeriesModel u := by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · have hd_pos : 0 < d := lt_of_le_of_ne hd (Ne.symm hd0)
    have hsec := phiSeriesModel_secant_bounds hu (by linarith : u < u + d)
    have hsub : (u + d) - u = d := by ring
    rw [hsub] at hsec
    exact ⟨by rw [mul_comm]; exact (le_div_iff₀ hd_pos).mp hsec.1,
           by rw [mul_comm]; exact (div_le_iff₀ hd_pos).mp hsec.2⟩

theorem fSeriesModel_taylor_step_lower_bound {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    b * phiSeriesModel a + (b ^ 2 / 2) * phiPrimeSeriesModel (a + b) ≤
      fSeriesModel (a + b) - fSeriesModel a := by
  by_cases hb0 : b = 0
  · subst hb0; simp
  · have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    have ht := fSeriesModel_taylor_lower_bound hb_pos ha
    have hcomm : b + a = a + b := by ring
    rw [hcomm] at ht
    linarith

/-! ## Section 1: Exact 1-Step Shift Identities for `b4F`, `b4Q`, and `b4Omega` -/

/-- Exact 1-step shift representation of `b4F b = f(b) / b^2` removing the `b = 0` singularity:
`b4F b = 1 / (1 + b^2 * S_2(1 + b))`. -/
theorem b4F_eq_one_shift {b : ℝ} (hb : 0 < b) :
    b4F b = 1 / (1 + b ^ 2 * trigammaSeries (1 + b)) := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hS2_shift_pos : 0 < trigammaSeries (1 + b) := trigammaSeries_pos (by linarith)
  have hshift : trigammaSeries b = 1 / b ^ 2 + trigammaSeries (1 + b) := by
    rw [trigammaSeries_eq_inv_sq_add_shift hb, add_comm 1 b]
  unfold b4F fSeriesModel reciprocalTrigammaSeries
  rw [hshift]
  have hdenom : 0 < 1 + b ^ 2 * trigammaSeries (1 + b) := by positivity
  field_simp [hb_ne, ne_of_gt hdenom]
  ring

/-- Strict positivity and unit upper bound of `b4F b` on `(0, ∞)`. -/
theorem b4F_bounds {b : ℝ} (hb : 0 < b) :
    0 < b4F b ∧ b4F b < 1 := by
  rw [b4F_eq_one_shift hb]
  have hS2 : 0 < trigammaSeries (1 + b) := trigammaSeries_pos (by linarith)
  have hprod : 0 < b ^ 2 * trigammaSeries (1 + b) := by positivity
  refine ⟨by positivity, ?_⟩
  exact (div_lt_one (by linarith)).mpr (by linarith)

/-- Exact 1-step shift representation of `b4Q b = (1 - b4F b) / b^2`:
`b4Q b = S_2(1 + b) / (1 + b^2 * S_2(1 + b))`. -/
theorem b4Q_eq_one_shift {b : ℝ} (hb : 0 < b) :
    b4Q b = trigammaSeries (1 + b) / (1 + b ^ 2 * trigammaSeries (1 + b)) := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hS2_shift_pos : 0 < trigammaSeries (1 + b) := trigammaSeries_pos (by linarith)
  have hdenom : 0 < 1 + b ^ 2 * trigammaSeries (1 + b) := by positivity
  unfold b4Q
  rw [b4F_eq_one_shift hb]
  field_simp [hb_ne, ne_of_gt hdenom]
  ring

/-- Strict positivity of `b4Q b` on `(0, ∞)`. -/
theorem b4Q_pos {b : ℝ} (hb : 0 < b) : 0 < b4Q b := by
  rw [b4Q_eq_one_shift hb]
  have hS2 : 0 < trigammaSeries (1 + b) := trigammaSeries_pos (by linarith)
  positivity

/-- Exact 1-step shift representation of `b4Omega b = (φ(b) - 2b) / b^3`:
`b4Omega b = (2*b*S_3(1+b) - 4*S_2(1+b) - 2*b^2*S_2(1+b)^2) / (1 + b^2*S_2(1+b))^2`. -/
theorem b4Omega_eq_one_shift {b : ℝ} (hb : 0 < b) :
    b4Omega b =
      (2 * b * reciprocalCubeSeries (1 + b) - 4 * trigammaSeries (1 + b) -
        2 * b ^ 2 * trigammaSeries (1 + b) ^ 2) /
        (1 + b ^ 2 * trigammaSeries (1 + b)) ^ 2 := by
  have hb_ne : b ≠ 0 := ne_of_gt hb
  have hS2_shift_pos : 0 < trigammaSeries (1 + b) := trigammaSeries_pos (by linarith)
  have hshift2 : trigammaSeries b = 1 / b ^ 2 + trigammaSeries (1 + b) := by
    rw [trigammaSeries_eq_inv_sq_add_shift hb, add_comm 1 b]
  have hshift3 : reciprocalCubeSeries b = 1 / b ^ 3 + reciprocalCubeSeries (1 + b) := by
    rw [reciprocalCubeSeries_eq_inv_cube_add_shift hb, add_comm 1 b]
  have hdenom : 0 < 1 + b ^ 2 * trigammaSeries (1 + b) := by positivity
  unfold b4Omega phiSeriesModel
  rw [hshift2, hshift3]
  field_simp [hb_ne, ne_of_gt hdenom]
  ring

/-- Exact algebraic identity:
`b4Omega b + 4 * b4Q b = 2 * b * (b * S_2(1+b)^2 + S_3(1+b)) / (1 + b^2 * S_2(1+b))^2`. -/
theorem b4Omega_add_four_mul_b4Q_eq {b : ℝ} (hb : 0 < b) :
    b4Omega b + 4 * b4Q b =
      2 * b * (b * trigammaSeries (1 + b) ^ 2 + reciprocalCubeSeries (1 + b)) /
        (1 + b ^ 2 * trigammaSeries (1 + b)) ^ 2 := by
  have hS2_shift_pos : 0 < trigammaSeries (1 + b) := trigammaSeries_pos (by linarith)
  have hdenom : 0 < 1 + b ^ 2 * trigammaSeries (1 + b) := by positivity
  rw [b4Omega_eq_one_shift hb, b4Q_eq_one_shift hb]
  field_simp [ne_of_gt hdenom]
  ring

/-- Global lower bound `b4Omega b > -4 * b4Q b` on `(0, ∞)`. -/
theorem b4Omega_add_four_mul_b4Q_pos {b : ℝ} (hb : 0 < b) :
    0 < b4Omega b + 4 * b4Q b := by
  rw [b4Omega_add_four_mul_b4Q_eq hb]
  have hS2 : 0 < trigammaSeries (1 + b) := trigammaSeries_pos (by linarith)
  have hS3 : 0 < reciprocalCubeSeries (1 + b) := reciprocalCubeSeries_pos (by linarith)
  positivity

/-! ## Section 2: Midpoint Mean Value Theorem Bound for `b4V` and Taylor Remainder for `b4K` -/

/-- Auxiliary midpoint pairing function
`g(t) = (f(a+b-t) - f(a+t)) - ((b - 2t)/2) * (φ(a+b-t) + φ(a+t))`. -/
noncomputable def b4MidpointPairingAux (a b t : ℝ) : ℝ :=
  (fSeriesModel (a + b - t) - fSeriesModel (a + t)) -
    ((b - 2 * t) / 2) * (phiSeriesModel (a + b - t) + phiSeriesModel (a + t))

/-- Derivative of `b4MidpointPairingAux a b` at any `t` with `0 < a + t` and `0 < a + b - t`. -/
theorem hasDerivAt_b4MidpointPairingAux {a b t : ℝ}
    (hat : 0 < a + t) (habt : 0 < a + b - t) :
    HasDerivAt (b4MidpointPairingAux a b)
      (-((b - 2 * t) / 2) * (phiPrimeSeriesModel (a + t) - phiPrimeSeriesModel (a + b - t))) t := by
  have ht1 : HasDerivAt (fun s : ℝ => a + s) 1 t := by
    simpa using (hasDerivAt_const t a).add (hasDerivAt_id t)
  have ht2 : HasDerivAt (fun s : ℝ => a + b - s) (-1) t := by
    simpa using (hasDerivAt_const t (a + b)).sub (hasDerivAt_id t)
  have hf1 : HasDerivAt (fun s : ℝ => fSeriesModel (a + s)) (phiSeriesModel (a + t)) t := by
    simpa using HasDerivAt.comp t (fSeriesModel_hasDerivAt hat) ht1
  have hf2 : HasDerivAt (fun s : ℝ => fSeriesModel (a + b - s)) (-phiSeriesModel (a + b - t)) t := by
    simpa using HasDerivAt.comp t (fSeriesModel_hasDerivAt habt) ht2
  have hphi1 : HasDerivAt (fun s : ℝ => phiSeriesModel (a + s)) (phiPrimeSeriesModel (a + t)) t := by
    simpa using HasDerivAt.comp t (phiSeriesModel_hasDerivAt hat) ht1
  have hphi2 : HasDerivAt (fun s : ℝ => phiSeriesModel (a + b - s)) (-phiPrimeSeriesModel (a + b - t)) t := by
    simpa using HasDerivAt.comp t (phiSeriesModel_hasDerivAt habt) ht2
  have hw : HasDerivAt (fun s : ℝ => (b - 2 * s) / 2) (-1) t := by
    have hsub : HasDerivAt (fun s : ℝ => b - 2 * s) (-2) t := by
      simpa using (hasDerivAt_const t b).sub ((hasDerivAt_id t).const_mul 2)
    simpa using hsub.div_const 2
  have hprod : HasDerivAt
      (fun s : ℝ => ((b - 2 * s) / 2) * (phiSeriesModel (a + b - s) + phiSeriesModel (a + s)))
      ((-1) * (phiSeriesModel (a + b - t) + phiSeriesModel (a + t)) +
        ((b - 2 * t) / 2) * (-phiPrimeSeriesModel (a + b - t) + phiPrimeSeriesModel (a + t))) t :=
    hw.mul (hphi2.add hphi1)
  have htotal := (hf2.sub hf1).sub hprod
  exact htotal.congr_deriv (by ring)

/-- Value of `b4MidpointPairingAux a b` at `t = 0` equals `(b^3 / 2) * b4V a b`. -/
theorem b4MidpointPairingAux_zero {a b : ℝ} (hb : b ≠ 0) :
    b4MidpointPairingAux a b 0 = (b ^ 3 / 2) * b4V a b := by
  unfold b4MidpointPairingAux b4V b4K b4L b4P b4F additiveIncrement
  field_simp [hb]
  ring

/-- Value of `b4MidpointPairingAux a b` at `t = b / 2` equals `0`. -/
theorem b4MidpointPairingAux_half (a b : ℝ) :
    b4MidpointPairingAux a b (b / 2) = 0 := by
  unfold b4MidpointPairingAux
  have harg : a + b - b / 2 = a + b / 2 := by ring
  rw [harg]
  ring

/-- Subinterval increment bound for `b4MidpointPairingAux`: on `[t_0, t_1] ⊆ [0, b/2]`,
`b4MidpointPairingAux a b t_0 - b4MidpointPairingAux a b t_1 ≥ (t_1 - t_0) * ((b - 2*t_1)/2) * (φ'(a + t_1) - φ'(a + b - t_1))`. -/
theorem b4MidpointPairingAux_sub_ge {a b t₀ t₁ : ℝ}
    (ha : 0 < a) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ b / 2) :
    (t₁ - t₀) * (((b - 2 * t₁) / 2) *
        (phiPrimeSeriesModel (a + t₁) - phiPrimeSeriesModel (a + b - t₁))) ≤
      b4MidpointPairingAux a b t₀ - b4MidpointPairingAux a b t₁ := by
  let c : ℝ := ((b - 2 * t₁) / 2) *
    (phiPrimeSeriesModel (a + t₁) - phiPrimeSeriesModel (a + b - t₁))
  let ψ : ℝ → ℝ := fun t => b4MidpointPairingAux a b t + c * t
  have hderiv : ∀ t ∈ Set.Icc t₀ t₁,
      HasDerivAt ψ
        (-((b - 2 * t) / 2) * (phiPrimeSeriesModel (a + t) - phiPrimeSeriesModel (a + b - t)) + c) t := by
    intro t ht
    have hat : 0 < a + t := by linarith [ht.1]
    have habt : 0 < a + b - t := by linarith [ht.2]
    simpa using (hasDerivAt_b4MidpointPairingAux hat habt).add ((hasDerivAt_id t).const_mul c)
  have hanti : AntitoneOn ψ (Set.Icc t₀ t₁) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht_mem : t ∈ Set.Icc t₀ t₁ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      rw [(hderiv t ht_mem).deriv]
      have hw_le : (b - 2 * t₁) / 2 ≤ (b - 2 * t) / 2 := by linarith [ht_mem.2]
      have hat_pos : 0 < a + t := by linarith [ht_mem.1]
      have hat1_pos : 0 < a + t₁ := by linarith [ht_mem.1, ht_mem.2]
      have habt1_pos : 0 < a + b - t₁ := by linarith [ht₁]
      have hphi_left : phiPrimeSeriesModel (a + t₁) ≤ phiPrimeSeriesModel (a + t) :=
        phiPrimeSeriesModel_le_of_le_positive hat_pos (by linarith [ht_mem.2])
      have hphi_right : phiPrimeSeriesModel (a + b - t) ≤ phiPrimeSeriesModel (a + b - t₁) :=
        phiPrimeSeriesModel_le_of_le_positive habt1_pos (by linarith [ht_mem.2])
      have hdiff_le :
          phiPrimeSeriesModel (a + t₁) - phiPrimeSeriesModel (a + b - t₁) ≤
            phiPrimeSeriesModel (a + t) - phiPrimeSeriesModel (a + b - t) := by
        linarith
      have hdiff_nonneg :
          0 ≤ phiPrimeSeriesModel (a + t₁) - phiPrimeSeriesModel (a + b - t₁) := by
        have hle : a + t₁ ≤ a + b - t₁ := by linarith [ht₁]
        have := phiPrimeSeriesModel_le_of_le_positive hat1_pos hle
        linarith
      have hmul :
          c ≤ ((b - 2 * t) / 2) *
            (phiPrimeSeriesModel (a + t) - phiPrimeSeriesModel (a + b - t)) := by
        exact mul_le_mul hw_le hdiff_le hdiff_nonneg (by linarith [ht_mem.2, ht₁])
      linarith
  have hle := hanti ⟨le_refl t₀, ht₀₁⟩ ⟨ht₀₁, le_refl t₁⟩ ht₀₁
  dsimp [ψ] at hle
  change (t₁ - t₀) * c ≤ _
  linarith [hle, show (t₁ - t₀) * c = c * t₁ - c * t₀ by ring]

/-- Global nonnegativity of `b4V a b` on the positive quadrant `a > 0, b > 0`. -/
theorem b4V_nonneg {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 ≤ b4V a b := by
  have hsub := b4MidpointPairingAux_sub_ge ha (le_refl 0) (by linarith : (0 : ℝ) ≤ b / 2) (le_refl (b / 2))
  rw [b4MidpointPairingAux_zero (ne_of_gt hb), b4MidpointPairingAux_half] at hsub
  have hzero :
      (b / 2 - 0) * (((b - 2 * (b / 2)) / 2) *
        (phiPrimeSeriesModel (a + b / 2) - phiPrimeSeriesModel (a + b - b / 2))) = 0 := by
    ring
  rw [hzero, sub_zero] at hsub
  have hb3 : 0 < b ^ 3 / 2 := by positivity
  exact nonneg_of_mul_nonneg_right hsub hb3

/-- Exact representation of `b4K a b` after cancelling `f(b) / b^2`. -/
theorem b4K_eq_taylor_ratio {a b : ℝ} (hb : b ≠ 0) :
    b4K a b = (fSeriesModel (a + b) - fSeriesModel a - b * phiSeriesModel a) / b ^ 2 := by
  unfold b4K b4P b4F additiveIncrement
  field_simp [hb]
  ring

/-- Auxiliary integration-by-parts function for `b4K`:
`h(t) = f(a+t) - f(a) - t*φ(a) + (b - t)*(φ(a+t) - φ(a))`. -/
noncomputable def b4KTaylorAux (a b t : ℝ) : ℝ :=
  fSeriesModel (a + t) - fSeriesModel a - t * phiSeriesModel a +
    (b - t) * (phiSeriesModel (a + t) - phiSeriesModel a)

/-- Derivative of `b4KTaylorAux a b` at `t` with `0 < a + t` is `(b - t) * φ'(a + t)`. -/
theorem hasDerivAt_b4KTaylorAux {a b t : ℝ} (hat : 0 < a + t) :
    HasDerivAt (b4KTaylorAux a b) ((b - t) * phiPrimeSeriesModel (a + t)) t := by
  have ht1 : HasDerivAt (fun s : ℝ => a + s) 1 t := by
    simpa using (hasDerivAt_const t a).add (hasDerivAt_id t)
  have hf : HasDerivAt (fun s : ℝ => fSeriesModel (a + s)) (phiSeriesModel (a + t)) t := by
    simpa using HasDerivAt.comp t (fSeriesModel_hasDerivAt hat) ht1
  have hphi : HasDerivAt (fun s : ℝ => phiSeriesModel (a + s) - phiSeriesModel a)
      (phiPrimeSeriesModel (a + t)) t := by
    simpa using (HasDerivAt.comp t (phiSeriesModel_hasDerivAt hat) ht1).sub_const (phiSeriesModel a)
  have hw : HasDerivAt (fun s : ℝ => b - s) (-1) t := by
    simpa using (hasDerivAt_const t b).sub (hasDerivAt_id t)
  have hlin : HasDerivAt (fun s : ℝ => s * phiSeriesModel a) (phiSeriesModel a) t := by
    simpa using (hasDerivAt_id t).mul_const (phiSeriesModel a)
  have htotal := ((hf.sub_const (fSeriesModel a)).sub hlin).add (hw.mul hphi)
  exact htotal.congr_deriv (by ring)

/-- Subinterval enclosure for `b4KTaylorAux a b` on `[t_0, t_1] ⊆ [0, b]`. -/
theorem b4KTaylorAux_sub_bounds {a b t₀ t₁ : ℝ}
    (ha : 0 < a) (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ ≤ b) :
    (t₁ - t₀) * ((b - t₁) * phiPrimeSeriesModel (a + t₁)) ≤
        b4KTaylorAux a b t₁ - b4KTaylorAux a b t₀ ∧
      b4KTaylorAux a b t₁ - b4KTaylorAux a b t₀ ≤
        (t₁ - t₀) * ((b - t₀) * phiPrimeSeriesModel (a + t₀)) := by
  let cLo : ℝ := (b - t₁) * phiPrimeSeriesModel (a + t₁)
  let cHi : ℝ := (b - t₀) * phiPrimeSeriesModel (a + t₀)
  constructor
  · let ψ₁ : ℝ → ℝ := fun t => b4KTaylorAux a b t - cLo * t
    have hmono : MonotoneOn ψ₁ (Set.Icc t₀ t₁) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc t₀ t₁)
      · intro t ht
        have hat : 0 < a + t := by linarith [ht.1]
        exact ((hasDerivAt_b4KTaylorAux (b := b) hat).sub ((hasDerivAt_id t).const_mul cLo)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hat : 0 < a + t := by linarith [ht.1]
        exact ((hasDerivAt_b4KTaylorAux (b := b) hat).sub ((hasDerivAt_id t).const_mul cLo)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_mem : t ∈ Set.Icc t₀ t₁ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        have hat : 0 < a + t := by linarith [ht_mem.1]
        have hd : HasDerivAt ψ₁ ((b - t) * phiPrimeSeriesModel (a + t) - cLo) t := by simpa [ψ₁] using (hasDerivAt_b4KTaylorAux (b := b) hat).sub ((hasDerivAt_id t).const_mul cLo)
        rw [hd.deriv]
        have hphi : phiPrimeSeriesModel (a + t₁) ≤ phiPrimeSeriesModel (a + t) :=
          phiPrimeSeriesModel_le_of_le_positive hat (by linarith [ht_mem.2])
        have hphi_pos : 0 ≤ phiPrimeSeriesModel (a + t₁) :=
          le_of_lt (phiPrimeSeriesModel_pos (by linarith [ht_mem.2]))
        have hmul : cLo ≤ (b - t) * phiPrimeSeriesModel (a + t) :=
          mul_le_mul (by linarith [ht_mem.2]) hphi hphi_pos (by linarith [ht_mem.2, ht₁])
        linarith
    have hle := hmono ⟨le_refl t₀, ht₀₁⟩ ⟨ht₀₁, le_refl t₁⟩ ht₀₁
    dsimp [ψ₁] at hle
    change (t₁ - t₀) * cLo ≤ _
    linarith [hle, show (t₁ - t₀) * cLo = cLo * t₁ - cLo * t₀ by ring]
  · let ψ₂ : ℝ → ℝ := fun t => b4KTaylorAux a b t - cHi * t
    have hanti : AntitoneOn ψ₂ (Set.Icc t₀ t₁) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc t₀ t₁)
      · intro t ht
        have hat : 0 < a + t := by linarith [ht.1]
        exact ((hasDerivAt_b4KTaylorAux (b := b) hat).sub ((hasDerivAt_id t).const_mul cHi)).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hat : 0 < a + t := by linarith [ht.1]
        exact ((hasDerivAt_b4KTaylorAux (b := b) hat).sub ((hasDerivAt_id t).const_mul cHi)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht_mem : t ∈ Set.Icc t₀ t₁ := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
        have hat : 0 < a + t := by linarith [ht_mem.1]
        have hat0 : 0 < a + t₀ := by linarith [ht₀]
        have hd : HasDerivAt ψ₂ ((b - t) * phiPrimeSeriesModel (a + t) - cHi) t := by simpa [ψ₂] using (hasDerivAt_b4KTaylorAux (b := b) hat).sub ((hasDerivAt_id t).const_mul cHi)
        rw [hd.deriv]
        have hphi : phiPrimeSeriesModel (a + t) ≤ phiPrimeSeriesModel (a + t₀) :=
          phiPrimeSeriesModel_le_of_le_positive hat0 (by linarith [ht_mem.1])
        have hphi_pos : 0 ≤ phiPrimeSeriesModel (a + t) :=
          le_of_lt (phiPrimeSeriesModel_pos hat)
        have hmul : (b - t) * phiPrimeSeriesModel (a + t) ≤ cHi :=
          mul_le_mul (by linarith [ht_mem.1]) hphi hphi_pos (by linarith [ht₀, ht₀₁, ht₁])
        linarith
    have hle := hanti ⟨le_refl t₀, ht₀₁⟩ ⟨ht₀₁, le_refl t₁⟩ ht₀₁
    dsimp [ψ₂] at hle
    change _ ≤ (t₁ - t₀) * cHi
    linarith [hle, show (t₁ - t₀) * cHi = cHi * t₁ - cHi * t₀ by ring]

/-- Single-interval bounds on `b4K a b` and `b4L a b` for `a > 0, b > 0`:
`(1/2) * φ'(a + b) ≤ b4K a b ≤ (1/2) * φ'(a)` and `φ'(a + b) ≤ b4L a b ≤ φ'(a)`. -/
theorem b4K_single_interval_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 / 2 : ℝ) * phiPrimeSeriesModel (a + b) ≤ b4K a b ∧
      b4K a b ≤ (1 / 2 : ℝ) * phiPrimeSeriesModel a := by
  have h1 : b4K a b = (fSeriesModel (a + b) - fSeriesModel a - b * phiSeriesModel a) / b ^ 2 :=
    b4K_eq_taylor_ratio (ne_of_gt hb)
  rw [h1]
  have hlo := fSeriesModel_taylor_step_lower_bound ha (le_of_lt hb)
  have hb2 : 0 < b ^ 2 := by positivity
  constructor
  · rw [le_div_iff₀ hb2]
    linarith
  · rw [div_le_iff₀ hb2]
    let r : ℝ → ℝ := fun t =>
      fSeriesModel (a + t) - fSeriesModel a - t * phiSeriesModel a - (t ^ 2 / 2) * phiPrimeSeriesModel a
    have hanti : AntitoneOn r (Set.Icc 0 b) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 b)
      · intro t ht
        have hat : 0 < a + t := by linarith [ht.1]
        have ht1 : HasDerivAt (fun s : ℝ => a + s) 1 t := by
          simpa using (hasDerivAt_const t a).add (hasDerivAt_id t)
        have hf : HasDerivAt (fun s : ℝ => fSeriesModel (a + s)) (phiSeriesModel (a + t)) t := by
          simpa using HasDerivAt.comp t (fSeriesModel_hasDerivAt hat) ht1
        have hlin : HasDerivAt (fun s : ℝ => s * phiSeriesModel a) (phiSeriesModel a) t := by
          simpa using (hasDerivAt_id t).mul_const (phiSeriesModel a)
        have hquad : HasDerivAt (fun s : ℝ => (s ^ 2 / 2) * phiPrimeSeriesModel a)
            (t * phiPrimeSeriesModel a) t := by
          have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
            have := ((hasDerivAt_id t).pow 2).div_const 2
            exact this.congr_deriv (by simp)
          simpa using hsq.mul_const (phiPrimeSeriesModel a)
        exact (((hf.sub_const (fSeriesModel a)).sub hlin).sub hquad).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hat : 0 < a + t := by linarith [ht.1]
        have ht1 : HasDerivAt (fun s : ℝ => a + s) 1 t := by
          simpa using (hasDerivAt_const t a).add (hasDerivAt_id t)
        have hf : HasDerivAt (fun s : ℝ => fSeriesModel (a + s)) (phiSeriesModel (a + t)) t := by
          simpa using HasDerivAt.comp t (fSeriesModel_hasDerivAt hat) ht1
        have hlin : HasDerivAt (fun s : ℝ => s * phiSeriesModel a) (phiSeriesModel a) t := by
          simpa using (hasDerivAt_id t).mul_const (phiSeriesModel a)
        have hquad : HasDerivAt (fun s : ℝ => (s ^ 2 / 2) * phiPrimeSeriesModel a)
            (t * phiPrimeSeriesModel a) t := by
          have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
            have := ((hasDerivAt_id t).pow 2).div_const 2
            exact this.congr_deriv (by simp)
          simpa using hsq.mul_const (phiPrimeSeriesModel a)
        exact (((hf.sub_const (fSeriesModel a)).sub hlin).sub hquad).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have hat : 0 < a + t := by linarith [ht.1]
        have ht1 : HasDerivAt (fun s : ℝ => a + s) 1 t := by
          simpa using (hasDerivAt_const t a).add (hasDerivAt_id t)
        have hf : HasDerivAt (fun s : ℝ => fSeriesModel (a + s)) (phiSeriesModel (a + t)) t := by
          simpa using HasDerivAt.comp t (fSeriesModel_hasDerivAt hat) ht1
        have hlin : HasDerivAt (fun s : ℝ => s * phiSeriesModel a) (phiSeriesModel a) t := by
          simpa using (hasDerivAt_id t).mul_const (phiSeriesModel a)
        have hquad : HasDerivAt (fun s : ℝ => (s ^ 2 / 2) * phiPrimeSeriesModel a)
            (t * phiPrimeSeriesModel a) t := by
          have hsq : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
            have := ((hasDerivAt_id t).pow 2).div_const 2
            exact this.congr_deriv (by simp)
          simpa using hsq.mul_const (phiPrimeSeriesModel a)
        have hd := ((hf.sub_const (fSeriesModel a)).sub hlin).sub hquad
        rw [hd.deriv]
        have hsec := (phiSeriesModel_secant_step_bounds ha (le_of_lt ht.1)).2
        linarith
    have hle := hanti ⟨le_refl 0, le_of_lt hb⟩ ⟨le_of_lt hb, le_refl b⟩ (le_of_lt hb)
    dsimp [r] at hle
    rw [add_zero] at hle
    linarith

theorem b4L_single_interval_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    phiPrimeSeriesModel (a + b) ≤ b4L a b ∧ b4L a b ≤ phiPrimeSeriesModel a := by
  unfold b4L
  have hsec := phiSeriesModel_secant_step_bounds ha (le_of_lt hb)
  constructor
  · rw [le_div_iff₀ hb]
    linarith [hsec.1]
  · rw [div_le_iff₀ hb]
    linarith [hsec.2]

/-! ## Section 3: Finite `M = 32` Telescoping Enclosures for `b4K`, `b4L`, and `b4V` -/

/-- Exact telescoping identity over `Fin M` for any function `G : ℕ → ℝ`:
`∑ j : Fin M, (G (j.1 + 1) - G j.1) = G M - G 0`. -/
theorem sum_fin_sub_telescope (M : ℕ) (G : ℕ → ℝ) :
    (∑ j : Fin M, (G (j.1 + 1) - G j.1)) = G M - G 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => G (k + 1) - G k) M]
  exact Finset.sum_range_sub G M

/-- Finite `M`-step lower and upper bounds for `b4L a b` on `[aLo, aHi] × [bLo, bHi]`. -/
theorem b4L_fin_sum_bounds (M : ℕ) (hM : 0 < M)
    {aLo aHi bLo bHi a b : ℝ}
    (haLo : 0 < aLo) (hbLo : 0 ≤ bLo) (hb : 0 < b)
    (ha_lo : aLo ≤ a) (ha_hi : a ≤ aHi) (hb_lo : bLo ≤ b) (hb_hi : b ≤ bHi) :
    (1 / (M : ℝ)) * ∑ j : Fin M,
        phiPrimeSeriesModel (aHi + (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi) ≤ b4L a b ∧
      b4L a b ≤ (1 / (M : ℝ)) * ∑ j : Fin M,
        phiPrimeSeriesModel (aLo + ((j.1 : ℝ) / (M : ℝ)) * bLo) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let G : ℕ → ℝ := fun k => phiSeriesModel (a + ((k : ℝ) / (M : ℝ)) * b)
  have htel : (∑ j : Fin M, (G (j.1 + 1) - G j.1)) = phiSeriesModel (a + b) - phiSeriesModel a := by
    rw [sum_fin_sub_telescope M G]
    dsimp [G]
    have h1 : ((M : ℝ) / (M : ℝ)) * b = b := by field_simp [ne_of_gt hM_pos]
    have h0 : ((0 : ℕ) : ℝ) / (M : ℝ) * b = 0 := by ring
    rw [h1, h0, add_zero]
  have hstep : ∀ j : Fin M,
      (b / (M : ℝ)) * phiPrimeSeriesModel (aHi + (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi) ≤
        G (j.1 + 1) - G j.1 ∧
      G (j.1 + 1) - G j.1 ≤
        (b / (M : ℝ)) * phiPrimeSeriesModel (aLo + ((j.1 : ℝ) / (M : ℝ)) * bLo) := by
    intro j
    have hbase_pos : 0 < a + ((j.1 : ℝ) / (M : ℝ)) * b := by
      have : 0 ≤ ((j.1 : ℝ) / (M : ℝ)) * b := by positivity
      linarith
    have hstep_pos : 0 ≤ b / (M : ℝ) := by positivity
    have harg_eq : a + (((j.1 + 1 : ℕ) : ℝ) / (M : ℝ)) * b =
        (a + ((j.1 : ℝ) / (M : ℝ)) * b) + b / (M : ℝ) := by
      push_cast; ring
    have hsec := phiSeriesModel_secant_step_bounds hbase_pos hstep_pos
    dsimp [G]
    rw [harg_eq]
    have hphi_lo :
        phiPrimeSeriesModel (aHi + (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi) ≤
          phiPrimeSeriesModel ((a + ((j.1 : ℝ) / (M : ℝ)) * b) + b / (M : ℝ)) := by
      apply phiPrimeSeriesModel_le_of_le_positive (by linarith)
      have hmul : (((j.1 : ℝ) + 1) / (M : ℝ)) * b ≤ (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi :=
        mul_le_mul_of_nonneg_left hb_hi (by positivity)
      have hsum_j : ((j.1 : ℝ) / (M : ℝ)) * b + b / (M : ℝ) = (((j.1 : ℝ) + 1) / (M : ℝ)) * b := by ring
      linarith
    have hphi_hi :
        phiPrimeSeriesModel (a + ((j.1 : ℝ) / (M : ℝ)) * b) ≤
          phiPrimeSeriesModel (aLo + ((j.1 : ℝ) / (M : ℝ)) * bLo) := by
      have hlo_pos : 0 < aLo + ((j.1 : ℝ) / (M : ℝ)) * bLo := by
        have : 0 ≤ ((j.1 : ℝ) / (M : ℝ)) * bLo := by positivity
        linarith
      apply phiPrimeSeriesModel_le_of_le_positive hlo_pos
      have hmul : ((j.1 : ℝ) / (M : ℝ)) * bLo ≤ ((j.1 : ℝ) / (M : ℝ)) * b :=
        mul_le_mul_of_nonneg_left hb_lo (by positivity)
      linarith
    constructor
    · exact le_trans (mul_le_mul_of_nonneg_left hphi_lo hstep_pos) hsec.1
    · exact le_trans hsec.2 (mul_le_mul_of_nonneg_left hphi_hi hstep_pos)
  unfold b4L
  rw [← htel]
  constructor
  · rw [le_div_iff₀ hb]
    calc
      (1 / (M : ℝ)) * (∑ j : Fin M, phiPrimeSeriesModel (aHi + (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi)) * b
        = ∑ j : Fin M, (b / (M : ℝ)) * phiPrimeSeriesModel (aHi + (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi) := by
          rw [mul_comm _ b, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ ≤ ∑ j : Fin M, (G (j.1 + 1) - G j.1) :=
          Finset.sum_le_sum (fun j _ => (hstep j).1)
  · rw [div_le_iff₀ hb]
    calc
      (∑ j : Fin M, (G (j.1 + 1) - G j.1))
        ≤ ∑ j : Fin M, (b / (M : ℝ)) * phiPrimeSeriesModel (aLo + ((j.1 : ℝ) / (M : ℝ)) * bLo) :=
          Finset.sum_le_sum (fun j _ => (hstep j).2)
      _ = (1 / (M : ℝ)) * (∑ j : Fin M, phiPrimeSeriesModel (aLo + ((j.1 : ℝ) / (M : ℝ)) * bLo)) * b := by
          rw [mul_comm _ b, ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)

/-- Finite `M`-step lower and upper bounds for `b4K a b` on `[aLo, aHi] × [bLo, bHi]`. -/
theorem b4K_fin_sum_bounds (M : ℕ) (hM : 0 < M)
    {aLo aHi bLo bHi a b : ℝ}
    (haLo : 0 < aLo) (hbLo : 0 ≤ bLo) (hb : 0 < b)
    (ha_lo : aLo ≤ a) (ha_hi : a ≤ aHi) (hb_lo : bLo ≤ b) (hb_hi : b ≤ bHi) :
    (1 / (M : ℝ)) * ∑ j : Fin M,
        (1 - (((j.1 : ℝ) + 1) / (M : ℝ))) *
          phiPrimeSeriesModel (aHi + (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi) ≤ b4K a b ∧
      b4K a b ≤ (1 / (M : ℝ)) * ∑ j : Fin M,
        (1 - ((j.1 : ℝ) / (M : ℝ))) *
          phiPrimeSeriesModel (aLo + ((j.1 : ℝ) / (M : ℝ)) * bLo) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let H : ℕ → ℝ := fun k => b4KTaylorAux a b (((k : ℝ) / (M : ℝ)) * b)
  have htel : (∑ j : Fin M, (H (j.1 + 1) - H j.1)) =
      fSeriesModel (a + b) - fSeriesModel a - b * phiSeriesModel a := by
    rw [sum_fin_sub_telescope M H]
    dsimp [H, b4KTaylorAux]
    have h1 : ((M : ℝ) / (M : ℝ)) * b = b := by field_simp [ne_of_gt hM_pos]
    have h0 : ((0 : ℕ) : ℝ) / (M : ℝ) * b = 0 := by ring
    rw [h1, h0]
    ring
  have hstep : ∀ j : Fin M,
      (b ^ 2 / (M : ℝ)) * ((1 - (((j.1 : ℝ) + 1) / (M : ℝ))) *
          phiPrimeSeriesModel (aHi + (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi)) ≤
        H (j.1 + 1) - H j.1 ∧
      H (j.1 + 1) - H j.1 ≤
        (b ^ 2 / (M : ℝ)) * ((1 - ((j.1 : ℝ) / (M : ℝ))) *
          phiPrimeSeriesModel (aLo + ((j.1 : ℝ) / (M : ℝ)) * bLo)) := by
    intro j
    have hj_lt : (j.1 : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.2
    let t₀ : ℝ := ((j.1 : ℝ) / (M : ℝ)) * b
    let t₁ : ℝ := ((((j.1 + 1 : ℕ) : ℝ) / (M : ℝ))) * b
    have ht₀ : 0 ≤ t₀ := by positivity
    have ht₀₁ : t₀ ≤ t₁ := by
      dsimp [t₀, t₁]; push_cast
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (le_of_lt hM_pos)) (le_of_lt hb)
    have ht₁ : t₁ ≤ b := by
      dsimp [t₁]; push_cast
      have : ((j.1 : ℝ) + 1) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hj_lt
      nlinarith
    have hbounds := b4KTaylorAux_sub_bounds (by linarith : 0 < a) ht₀ ht₀₁ ht₁
    have hw₁_nonneg : 0 ≤ 1 - (((j.1 : ℝ) + 1) / (M : ℝ)) := by
      have : ((j.1 : ℝ) + 1) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr hj_lt
      linarith
    have hw₀_nonneg : 0 ≤ 1 - ((j.1 : ℝ) / (M : ℝ)) := by
      have : (j.1 : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hM_pos).mpr (by linarith)
      linarith
    have hphi_lo :
        phiPrimeSeriesModel (aHi + (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi) ≤
          phiPrimeSeriesModel (a + t₁) := by
      apply phiPrimeSeriesModel_le_of_le_positive (by linarith)
      dsimp [t₁]; push_cast
      have hmul : (((j.1 : ℝ) + 1) / (M : ℝ)) * b ≤ (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi :=
        mul_le_mul_of_nonneg_left hb_hi (by positivity)
      have hsum_j : ((j.1 : ℝ) / (M : ℝ)) * b + b / (M : ℝ) = (((j.1 : ℝ) + 1) / (M : ℝ)) * b := by ring
      linarith
    have hphi_hi :
        phiPrimeSeriesModel (a + t₀) ≤
          phiPrimeSeriesModel (aLo + ((j.1 : ℝ) / (M : ℝ)) * bLo) := by
      have hlo_pos : 0 < aLo + ((j.1 : ℝ) / (M : ℝ)) * bLo := by
        have : 0 ≤ ((j.1 : ℝ) / (M : ℝ)) * bLo := by positivity
        linarith
      apply phiPrimeSeriesModel_le_of_le_positive hlo_pos
      dsimp [t₀]
      have hmul : ((j.1 : ℝ) / (M : ℝ)) * bLo ≤ ((j.1 : ℝ) / (M : ℝ)) * b :=
        mul_le_mul_of_nonneg_left hb_lo (by positivity)
      linarith
    constructor
    · calc
        (b ^ 2 / (M : ℝ)) * ((1 - (((j.1 : ℝ) + 1) / (M : ℝ))) *
            phiPrimeSeriesModel (aHi + (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi))
          ≤ (b ^ 2 / (M : ℝ)) * ((1 - (((j.1 : ℝ) + 1) / (M : ℝ))) *
              phiPrimeSeriesModel (a + t₁)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hphi_lo hw₁_nonneg) (by positivity)
        _ = (t₁ - t₀) * ((b - t₁) * phiPrimeSeriesModel (a + t₁)) := by
            dsimp [t₀, t₁]; push_cast; ring
        _ ≤ H (j.1 + 1) - H j.1 := hbounds.1
    · calc
        H (j.1 + 1) - H j.1
          ≤ (t₁ - t₀) * ((b - t₀) * phiPrimeSeriesModel (a + t₀)) := hbounds.2
        _ = (b ^ 2 / (M : ℝ)) * ((1 - ((j.1 : ℝ) / (M : ℝ))) *
              phiPrimeSeriesModel (a + t₀)) := by
            dsimp [t₀, t₁]; push_cast; ring
        _ ≤ (b ^ 2 / (M : ℝ)) * ((1 - ((j.1 : ℝ) / (M : ℝ))) *
              phiPrimeSeriesModel (aLo + ((j.1 : ℝ) / (M : ℝ)) * bLo)) := by
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hphi_hi hw₀_nonneg) (by positivity)
  rw [b4K_eq_taylor_ratio (ne_of_gt hb), ← htel]
  have hb2 : 0 < b ^ 2 := by positivity
  constructor
  · rw [le_div_iff₀ hb2]
    calc
      (1 / (M : ℝ)) * (∑ j : Fin M,
          (1 - (((j.1 : ℝ) + 1) / (M : ℝ))) *
            phiPrimeSeriesModel (aHi + (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi)) * b ^ 2
        = ∑ j : Fin M, (b ^ 2 / (M : ℝ)) * ((1 - (((j.1 : ℝ) + 1) / (M : ℝ))) *
            phiPrimeSeriesModel (aHi + (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi)) := by
          rw [mul_comm _ (b ^ 2), ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)
      _ ≤ ∑ j : Fin M, (H (j.1 + 1) - H j.1) :=
          Finset.sum_le_sum (fun j _ => (hstep j).1)
  · rw [div_le_iff₀ hb2]
    calc
      (∑ j : Fin M, (H (j.1 + 1) - H j.1))
        ≤ ∑ j : Fin M, (b ^ 2 / (M : ℝ)) * ((1 - ((j.1 : ℝ) / (M : ℝ))) *
            phiPrimeSeriesModel (aLo + ((j.1 : ℝ) / (M : ℝ)) * bLo)) :=
          Finset.sum_le_sum (fun j _ => (hstep j).2)
      _ = (1 / (M : ℝ)) * (∑ j : Fin M,
            (1 - ((j.1 : ℝ) / (M : ℝ))) *
              phiPrimeSeriesModel (aLo + ((j.1 : ℝ) / (M : ℝ)) * bLo)) * b ^ 2 := by
          rw [mul_comm _ (b ^ 2), ← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl (fun j _ => by ring)

/-- Finite `M = 2 * K`-step midpoint pairing lower bound for `b4V a b` on `[aLo, aHi] × [bLo, bHi]`. -/
theorem b4V_fin_sum_lower_bound (K : ℕ) (hK : 0 < K)
    {aLo aHi bLo bHi a b : ℝ}
    (haLo : 0 < aLo) (hbLo : 0 ≤ bLo) (hb : 0 < b)
    (ha_lo : aLo ≤ a) (ha_hi : a ≤ aHi) (hb_lo : bLo ≤ b) (hb_hi : b ≤ bHi) :
    (1 / bHi) * ∑ j : Fin K,
        (1 / ((2 * K : ℕ) : ℝ)) * (1 - 2 * (((j.1 : ℝ) + 1) / ((2 * K : ℕ) : ℝ))) *
          max 0 (phiPrimeSeriesModel (aHi + (((j.1 : ℝ) + 1) / ((2 * K : ℕ) : ℝ)) * bHi) -
            phiPrimeSeriesModel (aLo + (1 - (((j.1 : ℝ) + 1) / ((2 * K : ℕ) : ℝ))) * bLo)) ≤
      b4V a b := by
  let M : ℕ := 2 * K
  have hM : 0 < M := Nat.mul_pos (by decide) hK
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let G : ℕ → ℝ := fun k => b4MidpointPairingAux a b (((k : ℝ) / (M : ℝ)) * b)
  have htel : (∑ j : Fin K, (G j.1 - G (j.1 + 1))) = (b ^ 3 / 2) * b4V a b := by
    have hneg := sum_fin_sub_telescope K (fun k => -G k)
    have hsum_eq : (∑ j : Fin K, (G j.1 - G (j.1 + 1))) = G 0 - G K := by
      calc
        (∑ j : Fin K, (G j.1 - G (j.1 + 1)))
          = ∑ j : Fin K, ((-G (j.1 + 1)) - (-G j.1)) :=
            Finset.sum_congr rfl (fun j _ => by ring)
        _ = (-G K) - (-G 0) := hneg
        _ = G 0 - G K := by ring
    rw [hsum_eq]
    dsimp [G, M]
    have h0 : ((0 : ℕ) : ℝ) / ((2 * K : ℕ) : ℝ) * b = 0 := by ring
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
    have hhalf : ((K : ℝ) / ((2 * K : ℕ) : ℝ)) * b = b / 2 := by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      calc ((K : ℝ) / (2 * (K : ℝ))) * b
        _ = ((1 * (K : ℝ)) / (2 * (K : ℝ))) * b := by ring
        _ = (1 / 2) * b := by rw [mul_div_mul_right 1 2 (ne_of_gt hK_pos)]
        _ = b / 2 := by ring
    rw [h0, hhalf, b4MidpointPairingAux_zero (ne_of_gt hb), b4MidpointPairingAux_half, sub_zero]
  have hstep : ∀ j : Fin K,
      (b ^ 2 / 2) * ((1 / (M : ℝ)) * (1 - 2 * (((j.1 : ℝ) + 1) / (M : ℝ))) *
          max 0 (phiPrimeSeriesModel (aHi + (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi) -
            phiPrimeSeriesModel (aLo + (1 - (((j.1 : ℝ) + 1) / (M : ℝ))) * bLo))) ≤
        G j.1 - G (j.1 + 1) := by
    intro j
    have hj_le : j.1 + 1 ≤ K := Nat.succ_le_of_lt j.2
    have hj_2le : 2 * (j.1 + 1) ≤ M := by dsimp [M]; omega
    have hj_real : 2 * ((j.1 : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hj_2le
    let tr : ℝ := ((j.1 : ℝ) + 1) / (M : ℝ)
    let tl : ℝ := (j.1 : ℝ) / (M : ℝ)
    have htr_le_half : tr ≤ 1 / 2 := by
      dsimp [tr]
      rw [div_le_iff₀ hM_pos]
      linarith
    have htl_nonneg : 0 ≤ tl * b := by dsimp [tl]; positivity
    have htl_tr : tl * b ≤ tr * b := by
      dsimp [tl, tr]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (le_of_lt hM_pos)) (le_of_lt hb)
    have htr_b : tr * b ≤ b / 2 := by nlinarith
    have hsub := b4MidpointPairingAux_sub_ge (by linarith : 0 < a) htl_nonneg htl_tr htr_b
    have hdiff_real :
        max 0 (phiPrimeSeriesModel (aHi + tr * bHi) - phiPrimeSeriesModel (aLo + (1 - tr) * bLo)) ≤
          phiPrimeSeriesModel (a + tr * b) - phiPrimeSeriesModel (a + b - tr * b) := by
      apply max_le
      · have hle : a + tr * b ≤ a + b - tr * b := by nlinarith
        have := phiPrimeSeriesModel_le_of_le_positive (by linarith) hle
        linarith
      · have h1 : phiPrimeSeriesModel (aHi + tr * bHi) ≤ phiPrimeSeriesModel (a + tr * b) := by
          apply phiPrimeSeriesModel_le_of_le_positive (by linarith)
          have : tr * b ≤ tr * bHi := mul_le_mul_of_nonneg_left hb_hi (by dsimp [tr]; positivity)
          linarith
        have h2 : phiPrimeSeriesModel (a + b - tr * b) ≤ phiPrimeSeriesModel (aLo + (1 - tr) * bLo) := by
          have h1mr : 0 ≤ 1 - tr := by linarith
          have hlo_pos : 0 < aLo + (1 - tr) * bLo := by
            have : 0 ≤ (1 - tr) * bLo := mul_nonneg h1mr hbLo
            linarith
          apply phiPrimeSeriesModel_le_of_le_positive hlo_pos
          have : (1 - tr) * bLo ≤ (1 - tr) * b := mul_le_mul_of_nonneg_left hb_lo h1mr
          linarith
        linarith
    calc
      (b ^ 2 / 2) * ((1 / (M : ℝ)) * (1 - 2 * tr) *
          max 0 (phiPrimeSeriesModel (aHi + tr * bHi) - phiPrimeSeriesModel (aLo + (1 - tr) * bLo)))
        = ((tr * b - tl * b) * ((b - 2 * (tr * b)) / 2)) *
            max 0 (phiPrimeSeriesModel (aHi + tr * bHi) - phiPrimeSeriesModel (aLo + (1 - tr) * bLo)) := by
          dsimp [tl, tr]; ring
      _ ≤ ((tr * b - tl * b) * ((b - 2 * (tr * b)) / 2)) *
            (phiPrimeSeriesModel (a + tr * b) - phiPrimeSeriesModel (a + b - tr * b)) := by
          have hfactor_nonneg : 0 ≤ (tr * b - tl * b) * ((b - 2 * (tr * b)) / 2) :=
            mul_nonneg (by linarith) (by linarith)
          exact mul_le_mul_of_nonneg_left hdiff_real hfactor_nonneg
      _ = (tr * b - tl * b) * (((b - 2 * (tr * b)) / 2) *
            (phiPrimeSeriesModel (a + tr * b) - phiPrimeSeriesModel (a + b - tr * b))) := by ring
      _ ≤ G j.1 - G (j.1 + 1) := by
          dsimp [G, tl, tr]
          have hcast : ((j.1 + 1 : ℕ) : ℝ) = (j.1 : ℝ) + 1 := Nat.cast_add_one j.1
          rw [hcast]
          exact hsub
  have hsum_le :
      (b ^ 2 / 2) * (∑ j : Fin K,
        (1 / (M : ℝ)) * (1 - 2 * (((j.1 : ℝ) + 1) / (M : ℝ))) *
          max 0 (phiPrimeSeriesModel (aHi + (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi) -
            phiPrimeSeriesModel (aLo + (1 - (((j.1 : ℝ) + 1) / (M : ℝ))) * bLo))) ≤
        (b ^ 3 / 2) * b4V a b := by
    rw [← htel, Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => hstep j)
  have hsum_nonneg :
      0 ≤ ∑ j : Fin K,
        (1 / (M : ℝ)) * (1 - 2 * (((j.1 : ℝ) + 1) / (M : ℝ))) *
          max 0 (phiPrimeSeriesModel (aHi + (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi) -
            phiPrimeSeriesModel (aLo + (1 - (((j.1 : ℝ) + 1) / (M : ℝ))) * bLo)) := by
    apply Finset.sum_nonneg
    intro j _
    have hj_le : j.1 + 1 ≤ K := Nat.succ_le_of_lt j.2
    have hj_2le : 2 * (j.1 + 1) ≤ M := by dsimp [M]; omega
    have hj_real : 2 * ((j.1 : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast hj_2le
    have hw : 0 ≤ 1 - 2 * (((j.1 : ℝ) + 1) / (M : ℝ)) := by
      have : (((j.1 : ℝ) + 1) / (M : ℝ)) ≤ 1 / 2 := by
        rw [div_le_iff₀ hM_pos]; linarith
      linarith
    positivity
  have hdiv_b :
      (1 / b) * (∑ j : Fin K,
        (1 / (M : ℝ)) * (1 - 2 * (((j.1 : ℝ) + 1) / (M : ℝ))) *
          max 0 (phiPrimeSeriesModel (aHi + (((j.1 : ℝ) + 1) / (M : ℝ)) * bHi) -
            phiPrimeSeriesModel (aLo + (1 - (((j.1 : ℝ) + 1) / (M : ℝ))) * bLo))) ≤ b4V a b := by
    have hb2_pos : 0 < b ^ 2 / 2 := by positivity
    rw [one_div_mul_eq_div, div_le_iff₀ hb]
    have hrew : (b ^ 3 / 2) * b4V a b = (b ^ 2 / 2) * (b4V a b * b) := by ring
    rw [hrew] at hsum_le
    exact le_of_mul_le_mul_left hsum_le hb2_pos
  have hinv_le : 1 / bHi ≤ 1 / b := one_div_le_one_div_of_le hb hb_hi
  exact le_trans (mul_le_mul_of_nonneg_right hinv_le hsum_nonneg) hdiv_b

/-! ## Section 4: Computable Rational Evaluators for `SmallB4ScalarLeaf` -/

/-- Computable rational lower bound on `b4F b` on `[bLo, bHi]`:
`1 / (1 + bHi^2 * S_{2,upper}(1 + bLo))`. -/
def qB4FLower (bLo bHi : ℚ) : ℚ :=
  1 / (1 + bHi ^ 2 * trigammaSeriesUpperBound 30 (1 + bLo))

/-- Computable rational upper bound on `b4F b` on `[bLo, bHi]`:
`1 / (1 + bLo^2 * S_{2,lower}(1 + bHi))`. -/
def qB4FUpper (bLo bHi : ℚ) : ℚ :=
  1 / (1 + bLo ^ 2 * trigammaSeriesLowerBound 30 (1 + bHi))

/-- Computable rational lower bound on `b4Q b` on `[bLo, bHi]`:
`S_{2,lower}(1 + bHi) / (1 + bHi^2 * S_{2,upper}(1 + bLo))`. -/
def qB4QLower (bLo bHi : ℚ) : ℚ :=
  trigammaSeriesLowerBound 30 (1 + bHi) /
    (1 + bHi ^ 2 * trigammaSeriesUpperBound 30 (1 + bLo))

/-- Computable rational lower bound on `b4Omega b` on `[bLo, bHi]` (where `b4Omega b ≤ 0`):
`(2*bLo*S_{3,lower}(1+bHi) - 4*S_{2,upper}(1+bLo) - 2*bHi^2*S_{2,upper}(1+bLo)^2) / (1 + bLo^2*S_{2,lower}(1+bHi))^2`. -/
def qB4OmegaLower (bLo bHi : ℚ) : ℚ :=
  (2 * bLo * reciprocalCubeSeriesLowerBound 30 (1 + bHi) -
    4 * trigammaSeriesUpperBound 30 (1 + bLo) -
    2 * bHi ^ 2 * trigammaSeriesUpperBound 30 (1 + bLo) ^ 2) /
    (1 + bLo ^ 2 * trigammaSeriesLowerBound 30 (1 + bHi)) ^ 2

/-- Computable rational upper bound on `b4K a b` using `M = 32` telescoping subintervals
(for `isHigh = true`) or the single-interval Taylor bound `qPhiPrimeUpper30 aLo / 2` (for `isHigh = false`). -/
def qB4KUpper (isHigh : Bool) (aLo bLo : ℚ) : ℚ :=
  if isHigh then
    (1 / 32 : ℚ) * ∑ j : Fin 32,
      (1 - ((j.1 : ℚ) / 32)) * qPhiPrimeUpper30 (aLo + ((j.1 : ℚ) / 32) * bLo)
  else
    qPhiPrimeUpper30 aLo / 2

/-- Computable rational lower bound on `b4L a b` using `M = 32` telescoping subintervals
(for `isHigh = true`) or `qPhiPrimeLower30 (aHi + bHi)` (for `isHigh = false`). -/
def qB4LLower (isHigh : Bool) (aHi bHi : ℚ) : ℚ :=
  if isHigh then
    (1 / 32 : ℚ) * ∑ j : Fin 32,
      qPhiPrimeLower30 (aHi + (((j.1 : ℚ) + 1) / 32) * bHi)
  else
    qPhiPrimeLower30 (aHi + bHi)

/-- Computable rational lower bound on `b4V a b` using `M = 32` (`K = 16`) midpoint subintervals
(for `isHigh = true`) or `0` (for `isHigh = false`). -/
def qB4VLower (isHigh : Bool) (aLo aHi bLo bHi : ℚ) : ℚ :=
  if isHigh then
    (1 / bHi) * ∑ j : Fin 16,
      (1 / 32 : ℚ) * (1 - 2 * (((j.1 : ℚ) + 1) / 32)) *
        max 0 (qPhiPrimeLower30 (aHi + (((j.1 : ℚ) + 1) / 32) * bHi) -
          qPhiPrimeUpper30 (aLo + (1 - (((j.1 : ℚ) + 1) / 32)) * bLo))
  else
    0

/-- Soundness of `qB4FLower` and `qB4FUpper` on `[bLo, bHi]` with `0 ≤ bLo` and `0 < b`. -/
theorem qB4F_bounds_sound {bLo bHi : ℚ} {b : ℝ}
    (hbLo : 0 ≤ bLo) (hb : 0 < b) (hblo : (bLo : ℝ) ≤ b) (hbhi : b ≤ (bHi : ℝ)) :
    (qB4FLower bLo bHi : ℝ) ≤ b4F b ∧ b4F b ≤ (qB4FUpper bLo bHi : ℝ) := by
  rw [b4F_eq_one_shift hb]
  have h1b_lo : (0 : ℚ) < 1 + bLo := by linarith
  have h1b_hi : (0 : ℚ) < 1 + bHi := by
    have : (bLo : ℝ) ≤ (bHi : ℝ) := le_trans hblo hbhi
    have : bLo ≤ bHi := by exact_mod_cast this
    linarith
  have hS2_lo : (trigammaSeriesLowerBound 30 (1 + bHi) : ℝ) ≤ trigammaSeries (1 + b) := by
    calc
      (trigammaSeriesLowerBound 30 (1 + bHi) : ℝ)
        ≤ trigammaSeries ((1 + bHi : ℚ) : ℝ) :=
          trigammaSeries_ge_lowerBound 30 h1b_hi
      _ = trigammaSeries (1 + (bHi : ℝ)) := by rw [Rat.cast_add, Rat.cast_one]
      _ ≤ trigammaSeries (1 + b) :=
          trigammaSeries_antitone (by linarith) (by linarith)
  have hS2_hi : trigammaSeries (1 + b) ≤ (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) := by
    calc
      trigammaSeries (1 + b)
        ≤ trigammaSeries (1 + (bLo : ℝ)) :=
          trigammaSeries_antitone (by have : (0 : ℝ) ≤ (bLo : ℝ) := by { exact_mod_cast hbLo }; linarith) (by linarith)
      _ = trigammaSeries ((1 + bLo : ℚ) : ℝ) := by rw [Rat.cast_add, Rat.cast_one]
      _ ≤ (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) :=
          trigammaSeries_le_upperBound 30 h1b_lo
  have hS2_lo_pos : 0 < (trigammaSeriesLowerBound 30 (1 + bHi) : ℝ) := by
    exact_mod_cast trigammaSeriesLowerBound_pos 30 h1b_hi
  have hS2_real_pos : 0 < trigammaSeries (1 + b) := trigammaSeries_pos (by linarith)
  have hb2_lo : (bLo : ℝ) ^ 2 ≤ b ^ 2 :=
    pow_le_pow_left₀ (by exact_mod_cast hbLo) hblo 2
  have hb2_hi : b ^ 2 ≤ (bHi : ℝ) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hb) hbhi 2
  have hdenom_lo :
      1 + (bLo : ℝ) ^ 2 * (trigammaSeriesLowerBound 30 (1 + bHi) : ℝ) ≤
        1 + b ^ 2 * trigammaSeries (1 + b) := by
    have := mul_le_mul hb2_lo hS2_lo (le_of_lt hS2_lo_pos) (by positivity)
    linarith
  have hdenom_hi :
      1 + b ^ 2 * trigammaSeries (1 + b) ≤
        1 + (bHi : ℝ) ^ 2 * (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) := by
    have := mul_le_mul hb2_hi hS2_hi (le_of_lt hS2_real_pos) (by positivity)
    linarith
  unfold qB4FLower qB4FUpper
  push_cast
  constructor
  · exact one_div_le_one_div_of_le (by positivity) hdenom_hi
  · exact one_div_le_one_div_of_le (by positivity) hdenom_lo

/-- Soundness of `qB4QLower` on `[bLo, bHi]` with `0 ≤ bLo` and `0 < b`. -/
theorem qB4QLower_sound {bLo bHi : ℚ} {b : ℝ}
    (hbLo : 0 ≤ bLo) (hb : 0 < b) (hblo : (bLo : ℝ) ≤ b) (hbhi : b ≤ (bHi : ℝ)) :
    (qB4QLower bLo bHi : ℝ) ≤ b4Q b := by
  rw [b4Q_eq_one_shift hb]
  have h1b_lo : (0 : ℚ) < 1 + bLo := by linarith
  have h1b_hi : (0 : ℚ) < 1 + bHi := by
    have : (bLo : ℝ) ≤ (bHi : ℝ) := le_trans hblo hbhi
    have : bLo ≤ bHi := by exact_mod_cast this
    linarith
  have hS2_lo : (trigammaSeriesLowerBound 30 (1 + bHi) : ℝ) ≤ trigammaSeries (1 + b) := by
    calc
      (trigammaSeriesLowerBound 30 (1 + bHi) : ℝ)
        ≤ trigammaSeries ((1 + bHi : ℚ) : ℝ) :=
          trigammaSeries_ge_lowerBound 30 h1b_hi
      _ = trigammaSeries (1 + (bHi : ℝ)) := by rw [Rat.cast_add, Rat.cast_one]
      _ ≤ trigammaSeries (1 + b) :=
          trigammaSeries_antitone (by linarith) (by linarith)
  have hS2_hi : trigammaSeries (1 + b) ≤ (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) := by
    calc
      trigammaSeries (1 + b)
        ≤ trigammaSeries (1 + (bLo : ℝ)) :=
          trigammaSeries_antitone (by have : (0 : ℝ) ≤ (bLo : ℝ) := by { exact_mod_cast hbLo }; linarith) (by linarith)
      _ = trigammaSeries ((1 + bLo : ℚ) : ℝ) := by rw [Rat.cast_add, Rat.cast_one]
      _ ≤ (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) :=
          trigammaSeries_le_upperBound 30 h1b_lo
  have hS2_lo_pos : 0 < (trigammaSeriesLowerBound 30 (1 + bHi) : ℝ) := by
    exact_mod_cast trigammaSeriesLowerBound_pos 30 h1b_hi
  have hS2_real_pos : 0 < trigammaSeries (1 + b) := trigammaSeries_pos (by linarith)
  have hb2_hi : b ^ 2 ≤ (bHi : ℝ) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hb) hbhi 2
  have hdenom_hi :
      1 + b ^ 2 * trigammaSeries (1 + b) ≤
        1 + (bHi : ℝ) ^ 2 * (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) := by
    have := mul_le_mul hb2_hi hS2_hi (le_of_lt hS2_real_pos) (by positivity)
    linarith
  unfold qB4QLower
  push_cast
  calc
    (trigammaSeriesLowerBound 30 (1 + bHi) : ℝ) /
        (1 + (bHi : ℝ) ^ 2 * (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ))
      ≤ (trigammaSeriesLowerBound 30 (1 + bHi) : ℝ) /
          (1 + b ^ 2 * trigammaSeries (1 + b)) := by
        exact div_le_div_of_nonneg_left (le_of_lt hS2_lo_pos) (by positivity) hdenom_hi
    _ ≤ trigammaSeries (1 + b) / (1 + b ^ 2 * trigammaSeries (1 + b)) :=
        div_le_div_of_nonneg_right hS2_lo (by positivity)

/-- Soundness of `qB4OmegaLower` on `[bLo, bHi]` when its numerator is nonpositive. -/
theorem qB4OmegaLower_sound {bLo bHi : ℚ} {b : ℝ}
    (hbLo : 0 ≤ bLo) (hb : 0 < b) (hblo : (bLo : ℝ) ≤ b) (hbhi : b ≤ (bHi : ℝ))
    (hnum_neg : 2 * bLo * reciprocalCubeSeriesLowerBound 30 (1 + bHi) -
      4 * trigammaSeriesUpperBound 30 (1 + bLo) -
      2 * bHi ^ 2 * trigammaSeriesUpperBound 30 (1 + bLo) ^ 2 ≤ 0) :
    (qB4OmegaLower bLo bHi : ℝ) ≤ b4Omega b := by
  rw [b4Omega_eq_one_shift hb]
  have h1b_lo : (0 : ℚ) < 1 + bLo := by linarith
  have h1b_hi : (0 : ℚ) < 1 + bHi := by
    have : (bLo : ℝ) ≤ (bHi : ℝ) := le_trans hblo hbhi
    have : bLo ≤ bHi := by exact_mod_cast this
    linarith
  have hS2_lo : (trigammaSeriesLowerBound 30 (1 + bHi) : ℝ) ≤ trigammaSeries (1 + b) := by
    calc
      (trigammaSeriesLowerBound 30 (1 + bHi) : ℝ)
        ≤ trigammaSeries ((1 + bHi : ℚ) : ℝ) :=
          trigammaSeries_ge_lowerBound 30 h1b_hi
      _ = trigammaSeries (1 + (bHi : ℝ)) := by rw [Rat.cast_add, Rat.cast_one]
      _ ≤ trigammaSeries (1 + b) :=
          trigammaSeries_antitone (by linarith) (by linarith)
  have hS2_hi : trigammaSeries (1 + b) ≤ (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) := by
    calc
      trigammaSeries (1 + b)
        ≤ trigammaSeries (1 + (bLo : ℝ)) :=
          trigammaSeries_antitone (by have : (0 : ℝ) ≤ (bLo : ℝ) := by { exact_mod_cast hbLo }; linarith) (by linarith)
      _ = trigammaSeries ((1 + bLo : ℚ) : ℝ) := by rw [Rat.cast_add, Rat.cast_one]
      _ ≤ (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) :=
          trigammaSeries_le_upperBound 30 h1b_lo
  have hS3_lo : (reciprocalCubeSeriesLowerBound 30 (1 + bHi) : ℝ) ≤ reciprocalCubeSeries (1 + b) := by
    calc
      (reciprocalCubeSeriesLowerBound 30 (1 + bHi) : ℝ)
        ≤ reciprocalCubeSeries ((1 + bHi : ℚ) : ℝ) :=
          reciprocalCubeSeries_ge_lowerBound 30 h1b_hi
      _ = reciprocalCubeSeries (1 + (bHi : ℝ)) := by rw [Rat.cast_add, Rat.cast_one]
      _ ≤ reciprocalCubeSeries (1 + b) :=
          reciprocalCubeSeries_antitone (by linarith) (by linarith)
  have hS2_lo_pos : 0 < (trigammaSeriesLowerBound 30 (1 + bHi) : ℝ) := by
    exact_mod_cast trigammaSeriesLowerBound_pos 30 h1b_hi
  have hS3_lo_pos : 0 < (reciprocalCubeSeriesLowerBound 30 (1 + bHi) : ℝ) := by
    exact_mod_cast reciprocalCubeSeriesLowerBound_pos 30 h1b_hi
  have hS2_real_pos : 0 < trigammaSeries (1 + b) := trigammaSeries_pos (by linarith)
  have hb2_lo : (bLo : ℝ) ^ 2 ≤ b ^ 2 :=
    pow_le_pow_left₀ (by exact_mod_cast hbLo) hblo 2
  have hb2_hi : b ^ 2 ≤ (bHi : ℝ) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hb) hbhi 2
  have hS2_sq_hi :
      trigammaSeries (1 + b) ^ 2 ≤ (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (le_of_lt hS2_real_pos) hS2_hi 2
  have hterm1 :
      2 * (bLo : ℝ) * (reciprocalCubeSeriesLowerBound 30 (1 + bHi) : ℝ) ≤
        2 * b * reciprocalCubeSeries (1 + b) := by
    have := mul_le_mul hblo hS3_lo (le_of_lt hS3_lo_pos) (le_of_lt hb)
    linarith
  have hterm3 :
      b ^ 2 * trigammaSeries (1 + b) ^ 2 ≤
        (bHi : ℝ) ^ 2 * (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) ^ 2 :=
    mul_le_mul hb2_hi hS2_sq_hi (by positivity) (by positivity)
  have hnum_le :
      2 * (bLo : ℝ) * (reciprocalCubeSeriesLowerBound 30 (1 + bHi) : ℝ) -
          4 * (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) -
          2 * (bHi : ℝ) ^ 2 * (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) ^ 2 ≤
        2 * b * reciprocalCubeSeries (1 + b) - 4 * trigammaSeries (1 + b) -
          2 * b ^ 2 * trigammaSeries (1 + b) ^ 2 := by
    linarith [hterm1, hS2_hi, hterm3]
  have hdenom_lo :
      1 + (bLo : ℝ) ^ 2 * (trigammaSeriesLowerBound 30 (1 + bHi) : ℝ) ≤
        1 + b ^ 2 * trigammaSeries (1 + b) := by
    have := mul_le_mul hb2_lo hS2_lo (le_of_lt hS2_lo_pos) (by positivity)
    linarith
  have hdenom_sq_lo :
      (1 + (bLo : ℝ) ^ 2 * (trigammaSeriesLowerBound 30 (1 + bHi) : ℝ)) ^ 2 ≤
        (1 + b ^ 2 * trigammaSeries (1 + b)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hdenom_lo 2
  have hnum_neg_real :
      2 * (bLo : ℝ) * (reciprocalCubeSeriesLowerBound 30 (1 + bHi) : ℝ) -
          4 * (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) -
          2 * (bHi : ℝ) ^ 2 * (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) ^ 2 ≤ 0 := by
    exact_mod_cast hnum_neg
  unfold qB4OmegaLower
  push_cast
  calc
    (2 * (bLo : ℝ) * (reciprocalCubeSeriesLowerBound 30 (1 + bHi) : ℝ) -
        4 * (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) -
        2 * (bHi : ℝ) ^ 2 * (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) ^ 2) /
        (1 + (bLo : ℝ) ^ 2 * (trigammaSeriesLowerBound 30 (1 + bHi) : ℝ)) ^ 2
      ≤ (2 * (bLo : ℝ) * (reciprocalCubeSeriesLowerBound 30 (1 + bHi) : ℝ) -
          4 * (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) -
          2 * (bHi : ℝ) ^ 2 * (trigammaSeriesUpperBound 30 (1 + bLo) : ℝ) ^ 2) /
          (1 + b ^ 2 * trigammaSeries (1 + b)) ^ 2 := by
        have hpos1 : 0 < (1 + (bLo : ℝ) ^ 2 * (trigammaSeriesLowerBound 30 (1 + bHi) : ℝ)) ^ 2 := by positivity
        have hpos2 : 0 < (1 + b ^ 2 * trigammaSeries (1 + b)) ^ 2 := by positivity
        rw [div_le_div_iff₀ hpos1 hpos2]
        nlinarith
    _ ≤ (2 * b * reciprocalCubeSeries (1 + b) - 4 * trigammaSeries (1 + b) -
          2 * b ^ 2 * trigammaSeries (1 + b) ^ 2) /
          (1 + b ^ 2 * trigammaSeries (1 + b)) ^ 2 :=
        div_le_div_of_nonneg_right hnum_le (by positivity)

/-- Soundness of `qB4KUpper` on `box`. -/
theorem qB4KUpper_sound (isHigh : Bool) {box : RationalBox} {a b : ℝ}
    (haLo : 0 < box.xLo) (hbLo : 0 ≤ box.yLo)
    (hab : InRationalBox box a b) (hb : 0 < b) :
    b4K a b ≤ (qB4KUpper isHigh box.xLo box.yLo : ℝ) := by
  rcases hab with ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩
  unfold qB4KUpper
  cases isHigh
  · simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_div, Rat.cast_ofNat]
    have ha : 0 < a := lt_of_lt_of_le (by exact_mod_cast haLo) ha_lo
    have hK := (b4K_single_interval_bounds ha hb).2
    have hphi : phiPrimeSeriesModel a ≤ (qPhiPrimeUpper30 box.xLo : ℝ) := by
      calc
        phiPrimeSeriesModel a
          ≤ phiPrimeSeriesModel (box.xLo : ℝ) :=
            phiPrimeSeriesModel_le_of_le_positive (by exact_mod_cast haLo) ha_lo
        _ ≤ (qPhiPrimeUpper30 box.xLo : ℝ) :=
            (qPhiPrime30_bounds haLo).2
    linarith
  · simp only [↓reduceIte, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_sum]
    have hfin := (b4K_fin_sum_bounds 32 (by decide) (by exact_mod_cast haLo)
      (by exact_mod_cast hbLo) hb ha_lo ha_hi hb_lo hb_hi).2
    refine le_trans hfin (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity))
    intro j _
    push_cast
    have hj_le : (j.1 : ℝ) ≤ 32 := by exact_mod_cast le_of_lt j.2
    have hw : 0 ≤ 1 - (j.1 : ℝ) / 32 := by linarith
    have hpt_pos : 0 < box.xLo + ((j.1 : ℚ) / 32) * box.yLo := by
      have : (0 : ℚ) ≤ ((j.1 : ℚ) / 32) * box.yLo := by positivity
      linarith
    have hphi := (qPhiPrime30_bounds hpt_pos).2
    push_cast at hphi
    exact mul_le_mul_of_nonneg_left hphi hw

/-- Soundness of `qB4LLower` on `box`. -/
theorem qB4LLower_sound (isHigh : Bool) {box : RationalBox} {a b : ℝ}
    (haLo : 0 < box.xLo) (hbLo : 0 ≤ box.yLo)
    (hab : InRationalBox box a b) (hb : 0 < b) :
    (qB4LLower isHigh box.xHi box.yHi : ℝ) ≤ b4L a b := by
  rcases hab with ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩
  have ha : 0 < a := lt_of_lt_of_le (by exact_mod_cast haLo) ha_lo
  have haHi : 0 < box.xHi := by
    have : (box.xLo : ℝ) ≤ (box.xHi : ℝ) := le_trans ha_lo ha_hi
    have : box.xLo ≤ box.xHi := by exact_mod_cast this
    linarith
  have hbHi : 0 < box.yHi := by
    have : (0 : ℝ) < (box.yHi : ℝ) := lt_of_lt_of_le hb hb_hi
    exact_mod_cast this
  unfold qB4LLower
  cases isHigh
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hL := (b4L_single_interval_bounds ha hb).1
    have hpt_pos : 0 < box.xHi + box.yHi := add_pos haHi hbHi
    have hphi : (qPhiPrimeLower30 (box.xHi + box.yHi) : ℝ) ≤ phiPrimeSeriesModel (a + b) := by
      calc
        (qPhiPrimeLower30 (box.xHi + box.yHi) : ℝ)
          ≤ phiPrimeSeriesModel ((box.xHi + box.yHi : ℚ) : ℝ) :=
            (qPhiPrime30_bounds hpt_pos).1
        _ = phiPrimeSeriesModel ((box.xHi : ℝ) + (box.yHi : ℝ)) := by rw [Rat.cast_add]
        _ ≤ phiPrimeSeriesModel (a + b) :=
            phiPrimeSeriesModel_le_of_le_positive (by linarith) (by linarith)
    linarith
  · simp only [↓reduceIte, Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, Rat.cast_sum]
    have hfin := (b4L_fin_sum_bounds 32 (by decide) (by exact_mod_cast haLo)
      (by exact_mod_cast hbLo) hb ha_lo ha_hi hb_lo hb_hi).1
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity)) hfin
    intro j _
    have hpt_pos : 0 < box.xHi + (((j.1 : ℚ) + 1) / 32) * box.yHi := by
      have : (0 : ℚ) < (((j.1 : ℚ) + 1) / 32) * box.yHi := by positivity
      linarith
    have hphi := (qPhiPrime30_bounds hpt_pos).1
    push_cast at hphi ⊢
    exact hphi

/-- Soundness of `qB4VLower` on `box`. -/
theorem qB4VLower_sound (isHigh : Bool) {box : RationalBox} {a b : ℝ}
    (haLo : 0 < box.xLo) (hbLo : 0 ≤ box.yLo)
    (hab : InRationalBox box a b) (hb : 0 < b) :
    (qB4VLower isHigh box.xLo box.xHi box.yLo box.yHi : ℝ) ≤ b4V a b := by
  rcases hab with ⟨ha_lo, ha_hi, hb_lo, hb_hi⟩
  have ha : 0 < a := lt_of_lt_of_le (by exact_mod_cast haLo) ha_lo
  have haHi : 0 < box.xHi := by
    have : (box.xLo : ℝ) ≤ (box.xHi : ℝ) := le_trans ha_lo ha_hi
    have : box.xLo ≤ box.xHi := by exact_mod_cast this
    linarith
  have hbHi : 0 < box.yHi := by
    have : (0 : ℝ) < (box.yHi : ℝ) := lt_of_lt_of_le hb hb_hi
    exact_mod_cast this
  unfold qB4VLower
  cases isHigh
  · simp only [Bool.false_eq_true, ↓reduceIte, Rat.cast_zero]
    exact b4V_nonneg ha hb
  · simp only [↓reduceIte]
    have hfin := b4V_fin_sum_lower_bound 16 (by decide) (by exact_mod_cast haLo)
      (by exact_mod_cast hbLo) hb ha_lo ha_hi hb_lo hb_hi
    have hcast32 : ((2 * 16 : ℕ) : ℝ) = 32 := by norm_num
    rw [hcast32] at hfin
    push_cast
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) (by positivity)) hfin
    intro j _
    have hj_le : j.1 + 1 ≤ 16 := Nat.succ_le_of_lt j.2
    have hj_real : 2 * ((j.1 : ℝ) + 1) ≤ 32 := by exact_mod_cast Nat.mul_le_mul_left 2 hj_le
    have hw : 0 ≤ 1 - 2 * (((j.1 : ℝ) + 1) / 32) := by linarith
    have hpt1_pos : 0 < box.xHi + (((j.1 : ℚ) + 1) / 32) * box.yHi := by
      have : (0 : ℚ) < (((j.1 : ℚ) + 1) / 32) * box.yHi := by positivity
      linarith
    have hpt2_pos : 0 < box.xLo + (1 - (((j.1 : ℚ) + 1) / 32)) * box.yLo := by
      have h1mr : (0 : ℚ) ≤ 1 - (((j.1 : ℚ) + 1) / 32) := by
        have : (j.1 : ℚ) + 1 ≤ 16 := by exact_mod_cast hj_le
        linarith
      have : (0 : ℚ) ≤ (1 - (((j.1 : ℚ) + 1) / 32)) * box.yLo := mul_nonneg h1mr hbLo
      linarith
    have hphi1 := (qPhiPrime30_bounds hpt1_pos).1
    have hphi2 := (qPhiPrime30_bounds hpt2_pos).2
    push_cast at hphi1 hphi2 ⊢
    have hmax :
        max (0 : ℝ)
          ((qPhiPrimeLower30 (box.xHi + ((j.1 : ℚ) + 1) / 32 * box.yHi) : ℝ) -
            (qPhiPrimeUpper30 (box.xLo + (1 - ((j.1 : ℚ) + 1) / 32) * box.yLo) : ℝ)) ≤
          max 0
            (phiPrimeSeriesModel ((box.xHi : ℝ) + ((j.1 : ℝ) + 1) / 32 * (box.yHi : ℝ)) -
              phiPrimeSeriesModel ((box.xLo : ℝ) + (1 - ((j.1 : ℝ) + 1) / 32) * (box.yLo : ℝ))) := by
      apply max_le_max (le_refl 0)
      linarith [hphi1, hphi2]
    exact mul_le_mul_of_nonneg_left hmax (by positivity)

/-! ## Section 5: Record Structure, Soundness Theorem, and Tree Lift for `RationalBoxCutCover` -/

/-- Rational certificate record for one leaf of `small_b4_component_leaves.tsv`. -/
structure SmallB4Record where
  isHigh : Bool
  box : RationalBox
  pLower : ℚ
  qLower : ℚ
  vLower : ℚ
  bLower : ℚ
  lLower : ℚ
  squareLower : ℚ
  correctionLower : ℚ

/-- Decidable rational validity predicate for `SmallB4Record`. -/
def SmallB4Record.Valid (r : SmallB4Record) : Prop :=
  0 < r.box.xLo ∧
  r.box.xLo ≤ r.box.xHi ∧
  0 ≤ r.box.yLo ∧
  r.box.yLo < r.box.yHi ∧
  0 < r.pLower ∧
  0 ≤ r.qLower ∧
  0 ≤ r.vLower ∧
  0 ≤ r.bLower ∧
  0 ≤ r.lLower ∧
  0 ≤ r.squareLower ∧
  0 < r.pLower ^ 2 * r.qLower + r.pLower * r.vLower +
        r.pLower * r.bLower * r.qLower * r.lLower +
        r.squareLower + r.correctionLower ∧
  r.pLower ≤ phiSeriesModelLowerBound 30 r.box.xLo ∧
  r.qLower ≤ qB4QLower r.box.yLo r.box.yHi ∧
  r.vLower ≤ qB4VLower r.isHigh r.box.xLo r.box.xHi r.box.yLo r.box.yHi ∧
  r.bLower ≤ r.box.yLo ∧
  r.lLower ≤ qB4LLower r.isHigh r.box.xHi r.box.yHi ∧
  qB4KUpper r.isHigh r.box.xLo r.box.yLo ≤ qB4FLower r.box.yLo r.box.yHi ∧
  r.squareLower ≤
    (qB4FLower r.box.yLo r.box.yHi - qB4KUpper r.isHigh r.box.xLo r.box.yLo) ^ 2 ∧
  2 * r.box.yLo * reciprocalCubeSeriesLowerBound 30 (1 + r.box.yHi) -
    4 * trigammaSeriesUpperBound 30 (1 + r.box.yLo) -
    2 * r.box.yHi ^ 2 * trigammaSeriesUpperBound 30 (1 + r.box.yLo) ^ 2 ≤ 0 ∧
  qB4OmegaLower r.box.yLo r.box.yHi ≤ 0 ∧
  r.correctionLower ≤
    phiSeriesModelUpperBound 30 r.box.xHi *
      qB4FUpper r.box.yLo r.box.yHi *
      r.box.yHi *
      qB4OmegaLower r.box.yLo r.box.yHi

instance (r : SmallB4Record) : Decidable (SmallB4Record.Valid r) := by
  unfold SmallB4Record.Valid
  infer_instance

/-- Soundness bridge: any valid `SmallB4Record` yields a `SmallB4ScalarLeaf r.box`. -/
noncomputable def smallB4LeafOfRecord (r : SmallB4Record) (hv : SmallB4Record.Valid r) :
    SmallB4ScalarLeaf r.box := by
  rcases hv with ⟨hxLo, hxLe, hyLo, _, hpPos, hqNonneg, hvNonneg, hbNonneg,
    hlNonneg, hsqNonneg, hmargin, hpBound, hqBound, hvBound, hbBound, hlBound,
    hKF, hsqBound, hOmNum, hOmNeg, hcorrBound⟩
  have hxHi : 0 < r.box.xHi := lt_of_lt_of_le hxLo hxLe
  refine {
    pLower := r.pLower
    qLower := r.qLower
    vLower := r.vLower
    bLower := r.bLower
    lLower := r.lLower
    squareLower := r.squareLower
    correctionLower := r.correctionLower
    pLower_pos := hpPos
    qLower_nonneg := hqNonneg
    vLower_nonneg := hvNonneg
    bLower_nonneg := hbNonneg
    lLower_nonneg := hlNonneg
    squareLower_nonneg := hsqNonneg
    corner_margin_pos := by exact_mod_cast hmargin
    p_lower_bound := ?_
    q_lower_bound := ?_
    v_lower_bound := ?_
    b_lower_bound := ?_
    l_lower_bound := ?_
    square_lower_bound := ?_
    correction_lower_bound := ?_
  }
  · intro a b hab _hb
    unfold b4P
    calc
      (r.pLower : ℝ)
        ≤ (phiSeriesModelLowerBound 30 r.box.xLo : ℝ) := by exact_mod_cast hpBound
      _ ≤ phiSeriesModel (r.box.xLo : ℝ) :=
          phiSeriesModel_ge_lowerBound 30 hxLo
      _ ≤ phiSeriesModel a :=
          phiSeriesModel_monotone (by exact_mod_cast hxLo) hab.1
  · intro a b hab hb
    calc
      (r.qLower : ℝ)
        ≤ (qB4QLower r.box.yLo r.box.yHi : ℝ) := by exact_mod_cast hqBound
      _ ≤ b4Q b := qB4QLower_sound hyLo hb hab.2.2.1 hab.2.2.2
  · intro a b hab hb
    calc
      (r.vLower : ℝ)
        ≤ (qB4VLower r.isHigh r.box.xLo r.box.xHi r.box.yLo r.box.yHi : ℝ) := by
          exact_mod_cast hvBound
      _ ≤ b4V a b := qB4VLower_sound r.isHigh hxLo hyLo hab hb
  · intro a b hab _hb
    calc
      (r.bLower : ℝ) ≤ (r.box.yLo : ℝ) := by exact_mod_cast hbBound
      _ ≤ b := hab.2.2.1
  · intro a b hab hb
    calc
      (r.lLower : ℝ)
        ≤ (qB4LLower r.isHigh r.box.xHi r.box.yHi : ℝ) := by exact_mod_cast hlBound
      _ ≤ b4L a b := qB4LLower_sound r.isHigh hxLo hyLo hab hb
  · intro a b hab hb
    have hK_hi : b4K a b ≤ (qB4KUpper r.isHigh r.box.xLo r.box.yLo : ℝ) :=
      qB4KUpper_sound r.isHigh hxLo hyLo hab hb
    have hF_lo : (qB4FLower r.box.yLo r.box.yHi : ℝ) ≤ b4F b :=
      (qB4F_bounds_sound hyLo hb hab.2.2.1 hab.2.2.2).1
    have hKF_real :
        (qB4KUpper r.isHigh r.box.xLo r.box.yLo : ℝ) ≤
          (qB4FLower r.box.yLo r.box.yHi : ℝ) := by
      exact_mod_cast hKF
    have hdiff_nonneg :
        0 ≤ (qB4FLower r.box.yLo r.box.yHi : ℝ) -
          (qB4KUpper r.isHigh r.box.xLo r.box.yLo : ℝ) := by
      linarith
    have hdiff_le :
        (qB4FLower r.box.yLo r.box.yHi : ℝ) -
          (qB4KUpper r.isHigh r.box.xLo r.box.yLo : ℝ) ≤
          b4F b - b4K a b := by
      linarith
    have hsq_le :
        ((qB4FLower r.box.yLo r.box.yHi : ℝ) -
          (qB4KUpper r.isHigh r.box.xLo r.box.yLo : ℝ)) ^ 2 ≤
          (b4K a b - b4F b) ^ 2 := by
      have h1 := pow_le_pow_left₀ hdiff_nonneg hdiff_le 2
      have h2 : (b4F b - b4K a b) ^ 2 = (b4K a b - b4F b) ^ 2 := by ring
      linarith
    have hsq_rat :
        (r.squareLower : ℝ) ≤
          ((qB4FLower r.box.yLo r.box.yHi : ℝ) -
            (qB4KUpper r.isHigh r.box.xLo r.box.yLo : ℝ)) ^ 2 := by
      exact_mod_cast hsqBound
    exact le_trans hsq_rat hsq_le
  · intro a b hab hb
    have ha : 0 < a := lt_of_lt_of_le (by exact_mod_cast hxLo) hab.1
    have hP_pos : 0 ≤ b4P a := le_of_lt (phiSeriesModel_pos ha)
    have hP_hi : b4P a ≤ (phiSeriesModelUpperBound 30 r.box.xHi : ℝ) := by
      unfold b4P
      calc
        phiSeriesModel a
          ≤ phiSeriesModel (r.box.xHi : ℝ) :=
            phiSeriesModel_monotone ha hab.2.1
        _ ≤ (phiSeriesModelUpperBound 30 r.box.xHi : ℝ) :=
            phiSeriesModel_le_upperBound 30 hxHi
    have hF_pos : 0 ≤ b4F b := le_of_lt (b4F_bounds hb).1
    have hF_hi : b4F b ≤ (qB4FUpper r.box.yLo r.box.yHi : ℝ) :=
      (qB4F_bounds_sound hyLo hb hab.2.2.1 hab.2.2.2).2
    have hPFb_pos : 0 ≤ b4P a * b4F b * b := by positivity
    have hPFb_hi :
        b4P a * b4F b * b ≤
          (phiSeriesModelUpperBound 30 r.box.xHi : ℝ) *
            (qB4FUpper r.box.yLo r.box.yHi : ℝ) *
            (r.box.yHi : ℝ) := by
      have hPF :
          b4P a * b4F b ≤
            (phiSeriesModelUpperBound 30 r.box.xHi : ℝ) *
              (qB4FUpper r.box.yLo r.box.yHi : ℝ) :=
        mul_le_mul hP_hi hF_hi hF_pos (le_trans hP_pos hP_hi)
      exact mul_le_mul hPF hab.2.2.2 (le_of_lt hb)
        (mul_nonneg (le_trans hP_pos hP_hi) (le_trans hF_pos hF_hi))
    have hOm_lo : (qB4OmegaLower r.box.yLo r.box.yHi : ℝ) ≤ b4Omega b :=
      qB4OmegaLower_sound hyLo hb hab.2.2.1 hab.2.2.2 hOmNum
    have hOm_neg_real : (qB4OmegaLower r.box.yLo r.box.yHi : ℝ) ≤ 0 := by
      exact_mod_cast hOmNeg
    have hcorr_rat :
        (r.correctionLower : ℝ) ≤
          (phiSeriesModelUpperBound 30 r.box.xHi : ℝ) *
            (qB4FUpper r.box.yLo r.box.yHi : ℝ) *
            (r.box.yHi : ℝ) *
            (qB4OmegaLower r.box.yLo r.box.yHi : ℝ) := by
      exact_mod_cast hcorrBound
    calc
      (r.correctionLower : ℝ)
        ≤ (phiSeriesModelUpperBound 30 r.box.xHi : ℝ) *
            (qB4FUpper r.box.yLo r.box.yHi : ℝ) *
            (r.box.yHi : ℝ) *
            (qB4OmegaLower r.box.yLo r.box.yHi : ℝ) := hcorr_rat
      _ ≤ b4P a * b4F b * b * (qB4OmegaLower r.box.yLo r.box.yHi : ℝ) :=
          mul_le_mul_of_nonpos_right hPFb_hi hOm_neg_real
      _ ≤ b4P a * b4F b * b * b4Omega b :=
          mul_le_mul_of_nonneg_left hOm_lo hPFb_pos

/-- Flatten a `RationalBoxCutCover` into its ordered list of leaf boxes. -/
def cutCoverLeafBoxes {xLo xHi yLo yHi : ℚ} :
    ArchiveCertificateData.RationalBoxCutCover xLo xHi yLo yHi → List RationalBox
  | .leaf xl xh yl yh => [{ xLo := xl, xHi := xh, yLo := yl, yHi := yh }]
  | .splitXAt _ left right => cutCoverLeafBoxes left ++ cutCoverLeafBoxes right
  | .splitYAt _ lower upper => cutCoverLeafBoxes lower ++ cutCoverLeafBoxes upper

/-- If every box in `cutCoverLeafBoxes tree` has a `SmallB4ScalarLeaf`, then
`ArchiveCertificateData.RationalBoxCutCover.AllLeavesHaveSmallB4ScalarLeaf tree` holds. -/
theorem allLeavesHaveSmallB4ScalarLeaf_of_leaf_list
    {xLo xHi yLo yHi : ℚ}
    (tree : ArchiveCertificateData.RationalBoxCutCover xLo xHi yLo yHi)
    (hlist : ∀ b ∈ cutCoverLeafBoxes tree, Nonempty (SmallB4ScalarLeaf b)) :
    ArchiveCertificateData.RationalBoxCutCover.AllLeavesHaveSmallB4ScalarLeaf tree := by
  induction tree with
  | leaf xl xh yl yh =>
      exact hlist { xLo := xl, xHi := xh, yLo := yl, yHi := yh } (by simp [cutCoverLeafBoxes])
  | splitXAt _ left right ihLeft ihRight =>
      refine ⟨ihLeft ?_, ihRight ?_⟩
      · intro b hb
        exact hlist b (by simp [cutCoverLeafBoxes, hb])
      · intro b hb
        exact hlist b (by simp [cutCoverLeafBoxes, hb])
  | splitYAt _ lower upper ihLower ihUpper =>
      refine ⟨ihLower ?_, ihUpper ?_⟩
      · intro b hb
        exact hlist b (by simp [cutCoverLeafBoxes, hb])
      · intro b hb
        exact hlist b (by simp [cutCoverLeafBoxes, hb])

/-- Lift a verified list of `SmallB4Record` rows whose `.box` projection equals
`cutCoverLeafBoxes tree` directly into `ArchiveCertificateData.RationalBoxCutCover.AllLeavesHaveSmallB4ScalarLeaf tree`. -/
theorem allLeavesHaveSmallB4ScalarLeaf_of_verified_rows
    {xLo xHi yLo yHi : ℚ}
    (tree : ArchiveCertificateData.RationalBoxCutCover xLo xHi yLo yHi)
    (rows : List SmallB4Record)
    (hboxes : rows.map SmallB4Record.box = cutCoverLeafBoxes tree)
    (hvalid : ∀ r ∈ rows, SmallB4Record.Valid r) :
    ArchiveCertificateData.RationalBoxCutCover.AllLeavesHaveSmallB4ScalarLeaf tree := by
  apply allLeavesHaveSmallB4ScalarLeaf_of_leaf_list tree
  rw [← hboxes]
  intro b hb
  rcases List.mem_map.mp hb with ⟨r, hr_mem, rfl⟩
  exact ⟨smallB4LeafOfRecord r (hvalid r hr_mem)⟩

end CurvatureFormalization

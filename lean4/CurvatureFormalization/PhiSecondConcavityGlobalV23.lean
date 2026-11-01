import CurvatureFormalization.PhiSecondConcavityReplay
import CurvatureFormalization.PhiPrimeIntervalEnclosureV22
import CurvatureFormalization.PhiMonotonicity

/-!
# Global Strict Concavity of `φ` and Concavity Secant / Taylor Bridges

This module joins the compact 17,207-leaf certificate (`phiSecondSeriesModel_neg_on_compact`
on `[1/20, 10]`) with analytic proofs on `(0, 1/20]` and `[10, ∞)` to establish
`phiSecondSeriesModel_neg_all : ∀ {x : ℝ}, 0 < x → phiSecondSeriesModel x < 0`.

From global negativity of `φ''`, it derives:
1. Strict antitonicity of `φ'` on `(0, ∞)` (`phiPrimeSeriesModel_strictAntiOn_positive`
   and `phiPrimeSeriesModel_le_of_le_positive`).
2. The elementary bound `φ(x) ≤ 2 x` (`phiSeriesModel_le_two_mul`).
3. Two-sided MVT secant bounds `φ'(v) ≤ (φ(v) - φ(u)) / (v - u) ≤ φ'(u)`.
4. Antitonicity of `φ(x) / x` (`phiSeriesModel_div_self_antitone`) and of the two-variable
   secant slope `(φ(a + b) - φ(b)) / a` in both `a` and `b`.
5. The second-order Taylor lower bound
   `a * φ(b) + (a^2 / 2) * φ'(a + b) ≤ f(a + b) - f(b)` and the resulting rescaled
   increment bound `φ(b) + (a / 2) * (φ'(a + b) - 2) ≤ Δ(a, b) / a`.
-/

namespace CurvatureFormalization

open BetaCurvature

noncomputable section

/-- Degree-16 polynomial bounding `-1058400 * x^24 * W_upper(x)` from below for `x ≥ 10`. -/
def phiSecondLargePolynomial (x : ℝ) : ℝ :=
  22050 * x ^ 16 + 88200 * x ^ 15 + 132300 * x ^ 14 - 711340 * x ^ 12 -
    828240 * x ^ 11 - 595084 * x ^ 10 - 232848 * x ^ 9 + 42980 * x ^ 8 +
    69930 * x ^ 7 - 16222 * x ^ 6 - 34950 * x ^ 5 - 20228 * x ^ 4 +
    4690 * x ^ 2 - 1525

/-- For `x ≥ 10`, expanding `phiSecondLargePolynomial x` in `x - 10 ≥ 0` yields
strictly positive coefficients, proving strict positivity. -/
theorem phiSecondLargePolynomial_pos {x : ℝ} (hx : 10 ≤ x) :
    0 < phiSecondLargePolynomial x := by
  have hy : 0 ≤ x - 10 := by linarith
  have hexpand :
      phiSecondLargePolynomial x =
        22050 * (x - 10) ^ 16 + 3616200 * (x - 10) ^ 15 + 277962300 * (x - 10) ^ 14 +
          13292622000 * (x - 10) ^ 13 + 442644218660 * (x - 10) ^ 12 +
          10883441010960 * (x - 10) ^ 11 + 204382396454516 * (x - 10) ^ 10 +
          2990286350138752 * (x - 10) ^ 9 + 34447656408608660 * (x - 10) ^ 8 +
          313490092435175530 * (x - 10) ^ 7 + 2246237878041590878 * (x - 10) ^ 6 +
          12538918853367444730 * (x - 10) ^ 5 + 53456550608982649272 * (x - 10) ^ 4 +
          168255825844771300880 * (x - 10) ^ 3 + 368731502044218067890 * (x - 10) ^ 2 +
          502671129113148481800 * (x - 10) + 321129657289381187475 := by
    unfold phiSecondLargePolynomial
    ring
  rw [hexpand]
  positivity

/-- Asymptotic P=2 Euler--Maclaurin upper bound for `phiSecondNumerator x`. -/
def phiSecondAsymptoticUpper (x : ℝ) : ℝ :=
  (fifthEMMain x + fifthEMBound x) * (squareEMMain x + squareEMBound x) ^ 2
    - 3 * cubeEMMain x * fourthEMMain x * squareEMMain x
    + 2 * (cubeEMMain x + cubeEMBound x) ^ 3

theorem phiSecondAsymptoticUpper_eq_neg_polynomial {x : ℝ} (hx : 0 < x) :
    phiSecondAsymptoticUpper x = -phiSecondLargePolynomial x / (1058400 * x ^ 24) := by
  unfold phiSecondAsymptoticUpper phiSecondLargePolynomial
    squareEMMain squareEMBound cubeEMMain cubeEMBound
    fourthEMMain fifthEMMain fifthEMBound
  field_simp [ne_of_gt hx]
  ring

/-- For `x ≥ 10`, the P=2 Euler--Maclaurin enclosures prove `phiSecondSeriesModel x < 0`. -/
theorem phiSecondSeriesModel_neg_large {x : ℝ} (hx : 10 ≤ x) :
    phiSecondSeriesModel x < 0 := by
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have hx1 : 1 ≤ x := by linarith
  have h₂ := trigammaSeries_EM_enclosure hx1
  have h₃ := reciprocalCubeSeries_EM_enclosure hx1
  have h₄ := reciprocalFourthSeries_EM_enclosure hx1
  have h₅ := reciprocalFifthSeries_EM_enclosure hx1
  have hS₂pos : 0 < trigammaSeries x := trigammaSeries_pos hxpos
  have hS₃pos : 0 < reciprocalCubeSeries x := reciprocalCubeSeries_pos_model hxpos
  have hS₄pos : 0 < reciprocalFourthSeries x := by
    unfold reciprocalFourthSeries
    have hterm : 0 < reciprocalFourthTerm x 0 := by unfold reciprocalFourthTerm; positivity
    have hle := (summable_reciprocalFourthTerm hxpos).sum_le_tsum
      ({0} : Finset ℕ) (by intro k _hk; unfold reciprocalFourthTerm; positivity)
    exact lt_of_lt_of_le hterm (by simpa [reciprocalFourthSeries] using hle)
  have _hS₅pos : 0 < reciprocalFifthSeries x := by
    unfold reciprocalFifthSeries
    have hterm : 0 < reciprocalFifthTerm x 0 := by unfold reciprocalFifthTerm; positivity
    have hle := (summable_reciprocalFifthTerm hxpos).sum_le_tsum
      ({0} : Finset ℕ) (by intro k _hk; unfold reciprocalFifthTerm; positivity)
    exact lt_of_lt_of_le hterm (by simpa [reciprocalFifthSeries] using hle)
  have hS₂loPos : 0 < squareEMMain x := squareEMMain_pos hx1
  have _hS₃loPos : 0 < cubeEMMain x := cubeEMMain_pos hx1
  have hS₄loPos : 0 < fourthEMMain x := fourthEMMain_pos hx1
  have hS₅upPos : 0 < fifthEMMain x + fifthEMBound x := by
    have hm := fifthEMMain_pos hx1
    have hb : 0 ≤ fifthEMBound x := by unfold fifthEMBound; positivity
    linarith
  have hS₂sq : (trigammaSeries x) ^ 2 ≤ (squareEMMain x + squareEMBound x) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₂.2)
      (by linarith [h₂.2, hS₂pos] : 0 ≤ squareEMMain x + squareEMBound x + trigammaSeries x)]
  have hfirst : reciprocalFifthSeries x * (trigammaSeries x) ^ 2 ≤
      (fifthEMMain x + fifthEMBound x) * (squareEMMain x + squareEMBound x) ^ 2 := by
    calc
      reciprocalFifthSeries x * (trigammaSeries x) ^ 2 ≤
          (fifthEMMain x + fifthEMBound x) * (trigammaSeries x) ^ 2 :=
        mul_le_mul_of_nonneg_right h₅.2 (sq_nonneg _)
      _ ≤ (fifthEMMain x + fifthEMBound x) * (squareEMMain x + squareEMBound x) ^ 2 :=
        mul_le_mul_of_nonneg_left hS₂sq (le_of_lt hS₅upPos)
  have h34 : cubeEMMain x * fourthEMMain x ≤
      reciprocalCubeSeries x * reciprocalFourthSeries x := by
    calc
      cubeEMMain x * fourthEMMain x ≤ reciprocalCubeSeries x * fourthEMMain x :=
        mul_le_mul_of_nonneg_right h₃.1 (le_of_lt hS₄loPos)
      _ ≤ reciprocalCubeSeries x * reciprocalFourthSeries x :=
        mul_le_mul_of_nonneg_left h₄.1 (le_of_lt hS₃pos)
  have h342 : cubeEMMain x * fourthEMMain x * squareEMMain x ≤
      reciprocalCubeSeries x * reciprocalFourthSeries x * trigammaSeries x := by
    calc
      cubeEMMain x * fourthEMMain x * squareEMMain x ≤
          (reciprocalCubeSeries x * reciprocalFourthSeries x) * squareEMMain x :=
        mul_le_mul_of_nonneg_right h34 (le_of_lt hS₂loPos)
      _ ≤ (reciprocalCubeSeries x * reciprocalFourthSeries x) * trigammaSeries x :=
        mul_le_mul_of_nonneg_left h₂.1 (le_of_lt (mul_pos hS₃pos hS₄pos))
  have hS₃sq : (reciprocalCubeSeries x) ^ 2 ≤ (cubeEMMain x + cubeEMBound x) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h₃.2)
      (by linarith [h₃.2, hS₃pos] : 0 ≤ cubeEMMain x + cubeEMBound x + reciprocalCubeSeries x)]
  have hS₃cube : (reciprocalCubeSeries x) ^ 3 ≤ (cubeEMMain x + cubeEMBound x) ^ 3 := by
    calc
      (reciprocalCubeSeries x) ^ 3 = (reciprocalCubeSeries x) ^ 2 * reciprocalCubeSeries x := by ring
      _ ≤ (cubeEMMain x + cubeEMBound x) ^ 2 * reciprocalCubeSeries x :=
        mul_le_mul_of_nonneg_right hS₃sq (le_of_lt hS₃pos)
      _ ≤ (cubeEMMain x + cubeEMBound x) ^ 2 * (cubeEMMain x + cubeEMBound x) :=
        mul_le_mul_of_nonneg_left h₃.2 (sq_nonneg _)
      _ = (cubeEMMain x + cubeEMBound x) ^ 3 := by ring
  have hWle : phiSecondNumerator x ≤ phiSecondAsymptoticUpper x := by
    unfold phiSecondNumerator phiSecondAsymptoticUpper
    nlinarith [hfirst, h342, hS₃cube]
  have hAsympNeg : phiSecondAsymptoticUpper x < 0 := by
    rw [phiSecondAsymptoticUpper_eq_neg_polynomial hxpos]
    apply div_neg_of_neg_of_pos
    · linarith [phiSecondLargePolynomial_pos hx]
    · positivity
  have hWneg : phiSecondNumerator x < 0 := lt_of_le_of_lt hWle hAsympNeg
  rw [phiSecondSeriesModel_eq_numerator hxpos]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hWneg) (pow_pos hS₂pos 4)

/-- One-step shift identity for `trigammaSeries`. -/
theorem trigammaSeries_eq_inv_sq_add_shift {x : ℝ} (hx : 0 < x) :
    trigammaSeries x = 1 / x ^ 2 + trigammaSeries (x + 1) := by
  have hdecomp := trigammaSeries_eq_partial_add_tail hx 1
  have hshift : trigammaSeries (x + 1) = ∑' k : ℕ, reciprocalSquareTerm x (1 + k) := by
    unfold trigammaSeries
    apply tsum_congr
    intro k
    simp [reciprocalSquareTerm, Nat.cast_add, add_assoc, add_left_comm, add_comm]
  rw [← hshift] at hdecomp
  have h0 : (∑ k ∈ Finset.range 1, reciprocalSquareTerm x k) = 1 / x ^ 2 := by
    simp [reciprocalSquareTerm]
  linarith [hdecomp, h0]

/-- One-step shift identity for `reciprocalCubeSeries`. -/
theorem reciprocalCubeSeries_eq_inv_cube_add_shift {x : ℝ} (hx : 0 < x) :
    reciprocalCubeSeries x = 1 / x ^ 3 + reciprocalCubeSeries (x + 1) := by
  have hdecomp := reciprocalCubeSeries_eq_partial_add_tail hx 1
  have hshift : reciprocalCubeSeries (x + 1) = ∑' k : ℕ, reciprocalCubeTerm x (1 + k) := by
    unfold reciprocalCubeSeries
    apply tsum_congr
    intro k
    simp [reciprocalCubeTerm, Nat.cast_add, add_assoc, add_left_comm, add_comm]
  rw [← hshift] at hdecomp
  have h0 : (∑ k ∈ Finset.range 1, reciprocalCubeTerm x k) = 1 / x ^ 3 := by
    simp [reciprocalCubeTerm]
  linarith [hdecomp, h0]

/-- One-step shift identity for `reciprocalFourthSeries`. -/
theorem reciprocalFourthSeries_eq_inv_fourth_add_shift {x : ℝ} (hx : 0 < x) :
    reciprocalFourthSeries x = 1 / x ^ 4 + reciprocalFourthSeries (x + 1) := by
  have hdecomp := reciprocalFourthSeries_eq_partial_add_tail hx 1
  have hshift : reciprocalFourthSeries (x + 1) = ∑' k : ℕ, reciprocalFourthTerm x (1 + k) := by
    unfold reciprocalFourthSeries
    apply tsum_congr
    intro k
    simp [reciprocalFourthTerm, Nat.cast_add, add_assoc, add_left_comm, add_comm]
  rw [← hshift] at hdecomp
  have h0 : (∑ k ∈ Finset.range 1, reciprocalFourthTerm x k) = 1 / x ^ 4 := by
    simp [reciprocalFourthTerm]
  linarith [hdecomp, h0]

/-- One-step shift identity for `reciprocalFifthSeries`. -/
theorem reciprocalFifthSeries_eq_inv_fifth_add_shift {x : ℝ} (hx : 0 < x) :
    reciprocalFifthSeries x = 1 / x ^ 5 + reciprocalFifthSeries (x + 1) := by
  have hdecomp := reciprocalFifthSeries_eq_partial_add_tail hx 1
  have hshift : reciprocalFifthSeries (x + 1) = ∑' k : ℕ, reciprocalFifthTerm x (1 + k) := by
    unfold reciprocalFifthSeries
    apply tsum_congr
    intro k
    simp [reciprocalFifthTerm, Nat.cast_add, add_assoc, add_left_comm, add_comm]
  rw [← hshift] at hdecomp
  have h0 : (∑ k ∈ Finset.range 1, reciprocalFifthTerm x k) = 1 / x ^ 5 := by
    simp [reciprocalFifthTerm]
  linarith [hdecomp, h0]

/-- For `0 < x ≤ 1/20`, the exact 1-step shift cancels `x⁻⁹` down to `-S₂(x+1) x⁻⁷ + O(x⁻⁶)`,
proving `phiSecondSeriesModel x < 0` by elementary algebra. -/
theorem phiSecondSeriesModel_neg_small {x : ℝ} (hx : 0 < x) (hsmall : x ≤ (1 : ℝ) / 20) :
    phiSecondSeriesModel x < 0 := by
  let T₂ := trigammaSeries (x + 1)
  let T₃ := reciprocalCubeSeries (x + 1)
  let T₄ := reciprocalFourthSeries (x + 1)
  let T₅ := reciprocalFifthSeries (x + 1)
  have hx1pos : 0 < x + 1 := by linarith
  have hx1ge1 : 1 ≤ x + 1 := by linarith
  have hT₂pos : 0 < T₂ := trigammaSeries_pos hx1pos
  have hT₃pos : 0 < T₃ := reciprocalCubeSeries_pos_model hx1pos
  have hT₄pos : 0 < T₄ := by
    dsimp [T₄, reciprocalFourthSeries]
    have hterm : 0 < reciprocalFourthTerm (x + 1) 0 := by unfold reciprocalFourthTerm; positivity
    have hle := (summable_reciprocalFourthTerm hx1pos).sum_le_tsum
      ({0} : Finset ℕ) (by intro k _hk; unfold reciprocalFourthTerm; positivity)
    exact lt_of_lt_of_le hterm (by simpa [reciprocalFourthSeries] using hle)
  have hT₅pos : 0 < T₅ := by
    dsimp [T₅, reciprocalFifthSeries]
    have hterm : 0 < reciprocalFifthTerm (x + 1) 0 := by unfold reciprocalFifthTerm; positivity
    have hle := (summable_reciprocalFifthTerm hx1pos).sum_le_tsum
      ({0} : Finset ℕ) (by intro k _hk; unfold reciprocalFifthTerm; positivity)
    exact lt_of_lt_of_le hterm (by simpa [reciprocalFifthSeries] using hle)
  have hT₂lo : (400 : ℝ) / 441 ≤ T₂ := by
    have hge := trigammaSeries_ge_inv_sq hx1pos
    have hle21 : (x + 1) ^ 2 ≤ (21 / 20 : ℝ) ^ 2 := by nlinarith
    have hdiv : (400 : ℝ) / 441 ≤ 1 / (x + 1) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hx1pos)]
      nlinarith
    exact le_trans hdiv hge
  have hT₂hi : T₂ ≤ 2 := by
    have hm := trigammaSeries_antitone (by norm_num : (0 : ℝ) < 1) hx1ge1
    have hem := (trigammaSeries_EM_enclosure (by norm_num : (1 : ℝ) ≤ 1)).2
    have hnum : squareEMMain 1 + squareEMBound 1 ≤ 2 := by norm_num [squareEMMain, squareEMBound]
    exact le_trans hm (le_trans hem hnum)
  have hT₃hi : T₃ ≤ 2 := by
    have hm := reciprocalCubeSeries_antitone (by norm_num : (0 : ℝ) < 1) hx1ge1
    have hem := (reciprocalCubeSeries_EM_enclosure (by norm_num : (1 : ℝ) ≤ 1)).2
    have hnum : cubeEMMain 1 + cubeEMBound 1 ≤ 2 := by norm_num [cubeEMMain, cubeEMBound]
    exact le_trans hm (le_trans hem hnum)
  have hT₅hi : T₅ ≤ 2 := by
    have hm := reciprocalFifthSeries_antitone (by norm_num : (0 : ℝ) < 1) hx1ge1
    have hem := (reciprocalFifthSeries_EM_enclosure (by norm_num : (1 : ℝ) ≤ 1)).2
    have hnum : fifthEMMain 1 + fifthEMBound 1 ≤ 2 := by norm_num [fifthEMMain, fifthEMBound]
    exact le_trans hm (le_trans hem hnum)
  have hW_id : x ^ 7 * phiSecondNumerator x =
      (-T₂ + 3 * T₃ * x + T₂ ^ 2 * x ^ 2 + T₅ * x ^ 3 + 6 * T₃ ^ 2 * x ^ 4 +
        2 * T₂ * T₅ * x ^ 5 + (T₂ ^ 2 * T₅ + 2 * T₃ ^ 3) * x ^ 7) -
      x ^ 2 * (3 * T₄ + 3 * T₂ * T₃ * x + 3 * T₂ * T₄ * x ^ 2 +
        3 * T₃ * T₄ * x ^ 3 + 3 * T₂ * T₃ * T₄ * x ^ 5) := by
    unfold phiSecondNumerator
    rw [trigammaSeries_eq_inv_sq_add_shift hx,
      reciprocalCubeSeries_eq_inv_cube_add_shift hx,
      reciprocalFourthSeries_eq_inv_fourth_add_shift hx,
      reciprocalFifthSeries_eq_inv_fifth_add_shift hx]
    dsimp [T₂, T₃, T₄, T₅]
    field_simp [ne_of_gt hx]
    ring
  have hneg_part : 0 ≤ x ^ 2 * (3 * T₄ + 3 * T₂ * T₃ * x + 3 * T₂ * T₄ * x ^ 2 +
      3 * T₃ * T₄ * x ^ 3 + 3 * T₂ * T₃ * T₄ * x ^ 5) := by
    have hpos_inner : 0 ≤ 3 * T₄ + 3 * T₂ * T₃ * x + 3 * T₂ * T₄ * x ^ 2 +
        3 * T₃ * T₄ * x ^ 3 + 3 * T₂ * T₃ * T₄ * x ^ 5 := by
      have ht1 : 0 ≤ 3 * T₄ := by linarith
      have ht2 : 0 ≤ 3 * T₂ * T₃ * x := mul_nonneg (mul_nonneg (by linarith) (le_of_lt hT₃pos)) (le_of_lt hx)
      have ht3 : 0 ≤ 3 * T₂ * T₄ * x ^ 2 := mul_nonneg (mul_nonneg (by linarith) (le_of_lt hT₄pos)) (sq_nonneg x)
      have ht4 : 0 ≤ 3 * T₃ * T₄ * x ^ 3 := mul_nonneg (mul_nonneg (by linarith) (le_of_lt hT₄pos)) (pow_nonneg (le_of_lt hx) 3)
      have ht5 : 0 ≤ 3 * T₂ * T₃ * T₄ * x ^ 5 := mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hT₃pos)) (le_of_lt hT₄pos)) (pow_nonneg (le_of_lt hx) 5)
      linarith
    exact mul_nonneg (sq_nonneg x) hpos_inner
  have hT₂sq : T₂ ^ 2 ≤ 4 := by nlinarith [hT₂hi, hT₂pos]
  have hT₃sq : T₃ ^ 2 ≤ 4 := by nlinarith [hT₃hi, hT₃pos]
  have hT₃cube : T₃ ^ 3 ≤ 8 := by nlinarith [hT₃sq, hT₃hi, hT₃pos]
  have hT₂T₅ : T₂ * T₅ ≤ 4 := by nlinarith [hT₂hi, hT₅hi, hT₂pos, hT₅pos]
  have hT₂sqT₅ : T₂ ^ 2 * T₅ ≤ 8 := by nlinarith [hT₂sq, hT₅hi, hT₅pos]
  have hx2 : x ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ (le_of_lt hx) hsmall 2
  have hx3 : x ^ 3 ≤ (1 / 20 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hx) hsmall 3
  have hx4 : x ^ 4 ≤ (1 / 20 : ℝ) ^ 4 := pow_le_pow_left₀ (le_of_lt hx) hsmall 4
  have hx5 : x ^ 5 ≤ (1 / 20 : ℝ) ^ 5 := pow_le_pow_left₀ (le_of_lt hx) hsmall 5
  have hx7 : x ^ 7 ≤ (1 / 20 : ℝ) ^ 7 := pow_le_pow_left₀ (le_of_lt hx) hsmall 7
  norm_num at hx2 hx3 hx4 hx5 hx7
  have hmain_neg :
      -T₂ + 3 * T₃ * x + T₂ ^ 2 * x ^ 2 + T₅ * x ^ 3 + 6 * T₃ ^ 2 * x ^ 4 +
        2 * T₂ * T₅ * x ^ 5 + (T₂ ^ 2 * T₅ + 2 * T₃ ^ 3) * x ^ 7 < 0 := by
    have h1 : 3 * T₃ * x ≤ 3 * 2 * (1 / 20) := by nlinarith [hT₃hi, hT₃pos, hsmall, hx]
    have h2 : T₂ ^ 2 * x ^ 2 ≤ 4 * (1 / 400) := by nlinarith [hT₂sq, sq_nonneg x, hx2]
    have h3 : T₅ * x ^ 3 ≤ 2 * (1 / 8000) := by nlinarith [hT₅hi, hT₅pos, pow_nonneg (le_of_lt hx) 3, hx3]
    have h4 : 6 * T₃ ^ 2 * x ^ 4 ≤ 6 * 4 * (1 / 160000) := by nlinarith [hT₃sq, pow_nonneg (le_of_lt hx) 4, hx4]
    have h5 : 2 * T₂ * T₅ * x ^ 5 ≤ 2 * 4 * (1 / 3200000) := by nlinarith [hT₂T₅, pow_nonneg (le_of_lt hx) 5, hx5]
    have h7 : (T₂ ^ 2 * T₅ + 2 * T₃ ^ 3) * x ^ 7 ≤ (8 + 2 * 8) * (1 / 1280000000) := by
      nlinarith [hT₂sqT₅, hT₃cube, pow_nonneg (le_of_lt hx) 7, hx7]
    linarith [hT₂lo, h1, h2, h3, h4, h5, h7]
  have hx7W : x ^ 7 * phiSecondNumerator x < 0 := by
    rw [hW_id]
    linarith
  have hx7pos : 0 < x ^ 7 := pow_pos hx 7
  have hWneg : phiSecondNumerator x < 0 := by
    by_contra hge
    push_neg at hge
    have : 0 ≤ x ^ 7 * phiSecondNumerator x := mul_nonneg (le_of_lt hx7pos) hge
    linarith
  rw [phiSecondSeriesModel_eq_numerator hx]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hWneg)
    (pow_pos (trigammaSeries_pos hx) 4)

/-- Global strict concavity of `φ`: `phiSecondSeriesModel x < 0` for every `x > 0`. -/
theorem phiSecondSeriesModel_neg_all {x : ℝ} (hx : 0 < x) :
    phiSecondSeriesModel x < 0 := by
  by_cases hsmall : x ≤ (1 : ℝ) / 20
  · exact phiSecondSeriesModel_neg_small hx hsmall
  · have hxLo : ((1 / 20 : ℚ) : ℝ) ≤ x := by norm_num; linarith
    by_cases hmid : x ≤ 10
    · exact phiSecondSeriesModel_neg_on_compact hxLo hmid
    · exact phiSecondSeriesModel_neg_large (by linarith)

/-- `phiPrimeSeriesModel` is strictly decreasing on `(0, ∞)`. -/
theorem phiPrimeSeriesModel_strictAntiOn_positive :
    StrictAntiOn phiPrimeSeriesModel (Set.Ioi (0 : ℝ)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
  · intro x hx
    have hxpos : 0 < x := by simpa using hx
    exact (phiPrimeSeriesModel_hasDerivAt hxpos).continuousAt.continuousWithinAt
  · intro x hx
    have hxpos : 0 < x := by simpa [interior_Ioi] using hx
    rw [(phiPrimeSeriesModel_hasDerivAt hxpos).deriv]
    exact phiSecondSeriesModel_neg_all hxpos

/-- Non-strict antitonicity of `phiPrimeSeriesModel` on `(0, ∞)`. -/
theorem phiPrimeSeriesModel_le_of_le_positive
    {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    phiPrimeSeriesModel y ≤ phiPrimeSeriesModel x := by
  by_cases hEq : x = y
  · subst hEq; rfl
  · have hlt : x < y := lt_of_le_of_ne hxy hEq
    exact le_of_lt (phiPrimeSeriesModel_strictAntiOn_positive
      (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr (lt_trans hx hlt)) hlt)

/-- Termwise comparison `S₃(x) ≤ S₂(x) / x` for `x > 0`. -/
theorem reciprocalCubeSeries_le_div_mul_trigammaSeries {x : ℝ} (hx : 0 < x) :
    reciprocalCubeSeries x ≤ (1 / x) * trigammaSeries x := by
  unfold reciprocalCubeSeries trigammaSeries
  rw [← tsum_mul_left]
  apply Summable.tsum_le_tsum
  · intro k
    unfold reciprocalCubeTerm reciprocalSquareTerm
    have hxk : 0 < x + (k : ℝ) := by positivity
    have hle : x ≤ x + (k : ℝ) := by positivity
    rw [div_mul_div_comm, one_mul]
    apply (div_le_div_iff₀ (pow_pos hxk 3) (mul_pos hx (sq_pos_of_pos hxk))).2
    nlinarith [sq_pos_of_pos hxk, hle]
  · exact summable_reciprocalCubeTerm hx
  · exact (summable_reciprocalSquareTerm hx).mul_left (1 / x)

/-- Elementary global bound `φ(x) ≤ 2 x` for all `x > 0`. -/
theorem phiSeriesModel_le_two_mul {x : ℝ} (hx : 0 < x) :
    phiSeriesModel x ≤ 2 * x := by
  have hS₂pos : 0 < trigammaSeries x := trigammaSeries_pos hx
  have hS₂ge : 1 / x ^ 2 ≤ trigammaSeries x := trigammaSeries_ge_inv_sq hx
  have hS₃le : reciprocalCubeSeries x ≤ (1 / x) * trigammaSeries x :=
    reciprocalCubeSeries_le_div_mul_trigammaSeries hx
  unfold phiSeriesModel
  apply (div_le_iff₀ (sq_pos_of_pos hS₂pos)).2
  have h1 : 2 * reciprocalCubeSeries x ≤ (2 / x) * trigammaSeries x := by
    calc
      2 * reciprocalCubeSeries x ≤ 2 * ((1 / x) * trigammaSeries x) := by linarith
      _ = (2 / x) * trigammaSeries x := by ring
  have h2 : 1 ≤ x ^ 2 * trigammaSeries x := by
    have := (div_le_iff₀ (sq_pos_of_pos hx)).1 hS₂ge
    linarith
  have h3 : (2 / x) * trigammaSeries x ≤ 2 * x * (trigammaSeries x) ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hx]
    nlinarith [h2, hS₂pos]
  exact le_trans h1 h3

/-- Two-sided Mean Value Theorem secant bounds for the concave function `φ`. -/
theorem phiSeriesModel_secant_bounds {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    phiPrimeSeriesModel v ≤ (phiSeriesModel v - phiSeriesModel u) / (v - u) ∧
      (phiSeriesModel v - phiSeriesModel u) / (v - u) ≤ phiPrimeSeriesModel u := by
  have hcont : ContinuousOn phiSeriesModel (Set.Icc u v) := by
    intro x hx
    exact (phiSeriesModel_hasDerivAt (lt_of_lt_of_le hu hx.1)).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo u v, HasDerivAt phiSeriesModel (phiPrimeSeriesModel x) x := by
    intro x hx
    exact phiSeriesModel_hasDerivAt (lt_trans hu hx.1)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope phiSeriesModel phiPrimeSeriesModel
    huv hcont hdiff
  rw [← hslope]
  exact ⟨phiPrimeSeriesModel_le_of_le_positive (lt_trans hu hc.1) (le_of_lt hc.2),
    phiPrimeSeriesModel_le_of_le_positive hu (le_of_lt hc.1)⟩

/-- Concavity inequality `x * φ'(x) ≤ φ(x)` for `x > 0`. -/
theorem mul_phiPrimeSeriesModel_le_phiSeriesModel {x : ℝ} (hx : 0 < x) :
    x * phiPrimeSeriesModel x ≤ phiSeriesModel x := by
  by_contra hgt
  push_neg at hgt
  have hgp : 0 < phiPrimeSeriesModel x := phiPrimeSeriesModel_pos_all hx
  let ε := min (x / 2) ((x * phiPrimeSeriesModel x - phiSeriesModel x) / (2 * phiPrimeSeriesModel x))
  have hεpos : 0 < ε := by
    dsimp [ε]
    apply lt_min (by linarith)
    exact div_pos (by linarith) (by positivity)
  have hεlt : ε < x := by
    have : ε ≤ x / 2 := min_le_left _ _
    linarith
  have hsec := (phiSeriesModel_secant_bounds hεpos hεlt).1
  have hmul : (x - ε) * phiPrimeSeriesModel x ≤ phiSeriesModel x - phiSeriesModel ε :=
    (le_div_iff₀ (sub_pos.mpr hεlt)).1 hsec
  have hphiε : 0 < phiSeriesModel ε := phiSeriesModel_pos hεpos
  have hεbound : ε ≤ (x * phiPrimeSeriesModel x - phiSeriesModel x) / (2 * phiPrimeSeriesModel x) :=
    min_le_right _ _
  have hεmul : ε * (2 * phiPrimeSeriesModel x) ≤ x * phiPrimeSeriesModel x - phiSeriesModel x :=
    (le_div_iff₀ (by positivity)).mp hεbound
  nlinarith

/-- Global upper bound `φ'(x) ≤ 2` for `x > 0`. -/
theorem phiPrimeSeriesModel_le_two {x : ℝ} (hx : 0 < x) :
    phiPrimeSeriesModel x ≤ 2 := by
  have h1 := mul_phiPrimeSeriesModel_le_phiSeriesModel hx
  have h2 := phiSeriesModel_le_two_mul hx
  nlinarith

/-- Antitonicity of `φ(x) / x` on `(0, ∞)`. -/
theorem phiSeriesModel_div_self_antitone {x₀ x₁ : ℝ} (hx₀ : 0 < x₀) (hle : x₀ ≤ x₁) :
    phiSeriesModel x₁ / x₁ ≤ phiSeriesModel x₀ / x₀ := by
  by_cases hEq : x₀ = x₁
  · subst hEq; rfl
  · have hlt : x₀ < x₁ := lt_of_le_of_ne hle hEq
    have hx₁ : 0 < x₁ := lt_trans hx₀ hlt
    have hsec := (phiSeriesModel_secant_bounds hx₀ hlt).2
    have hdiff : phiSeriesModel x₁ - phiSeriesModel x₀ ≤ (x₁ - x₀) * phiPrimeSeriesModel x₀ :=
      (div_le_iff₀ (sub_pos.mpr hlt)).1 hsec
    have htan := mul_phiPrimeSeriesModel_le_phiSeriesModel hx₀
    rw [div_le_div_iff₀ hx₁ hx₀]
    nlinarith

/-- Antitonicity of the secant slope `(φ(b + a) - φ(b)) / a` in `a > 0`. -/
theorem phiSeriesModel_secant_antitone_left
    {a₀ a b : ℝ} (ha₀ : 0 < a₀) (haa : a₀ ≤ a) (hb : 0 < b) :
    (phiSeriesModel (a + b) - phiSeriesModel b) / a ≤
      (phiSeriesModel (a₀ + b) - phiSeriesModel b) / a₀ := by
  by_cases hEq : a₀ = a
  · subst hEq; rfl
  · have hlt : a₀ < a := lt_of_le_of_ne haa hEq
    have ha : 0 < a := lt_trans ha₀ hlt
    have hsec1 := (phiSeriesModel_secant_bounds hb (by linarith : b < a₀ + b)).1
    have hsec2 := (phiSeriesModel_secant_bounds (by positivity : 0 < a₀ + b) (by linarith : a₀ + b < a + b)).2
    have hm1 : a₀ * phiPrimeSeriesModel (a₀ + b) ≤ phiSeriesModel (a₀ + b) - phiSeriesModel b := by
      have := (le_div_iff₀ (by linarith : 0 < (a₀ + b) - b)).1 hsec1
      linarith
    have hm2 : phiSeriesModel (a + b) - phiSeriesModel (a₀ + b) ≤ (a - a₀) * phiPrimeSeriesModel (a₀ + b) := by
      have := (div_le_iff₀ (by linarith : 0 < (a + b) - (a₀ + b))).1 hsec2
      linarith
    rw [div_le_div_iff₀ ha ha₀]
    nlinarith

/-- Antitonicity of `φ(a + b) - φ(b)` in `b > 0` for fixed `a > 0`. -/
theorem phiSeriesModel_gap_antitone_right
    {a b₀ b : ℝ} (ha : 0 < a) (hb₀ : 0 < b₀) (hbb : b₀ ≤ b) :
    phiSeriesModel (a + b) - phiSeriesModel b ≤
      phiSeriesModel (a + b₀) - phiSeriesModel b₀ := by
  by_cases hEq : b₀ = b
  · subst hEq; rfl
  · have hlt : b₀ < b := lt_of_le_of_ne hbb hEq
    let g : ℝ → ℝ := fun y => phiSeriesModel (a + y) - phiSeriesModel y
    have hcont : ContinuousOn g (Set.Icc b₀ b) := by
      intro y hy
      have hypos : 0 < y := lt_of_lt_of_le hb₀ hy.1
      exact ((phiSeriesModel_hasDerivAt (add_pos ha hypos)).comp y
        (show HasDerivAt (fun w : ℝ => a + w) 1 y by simpa using (hasDerivAt_const y a).add (hasDerivAt_id y))).continuousAt.continuousWithinAt.sub
        (phiSeriesModel_hasDerivAt hypos).continuousAt.continuousWithinAt
    have hdiff : ∀ y ∈ Set.Ioo b₀ b,
        HasDerivAt g (phiPrimeSeriesModel (a + y) - phiPrimeSeriesModel y) y := by
      intro y hy
      have hypos : 0 < y := lt_trans hb₀ hy.1
      have h1 : HasDerivAt (fun w => phiSeriesModel (a + w)) (phiPrimeSeriesModel (a + y)) y := by
        simpa using (phiSeriesModel_hasDerivAt (add_pos ha hypos)).comp y (show HasDerivAt (fun w : ℝ => a + w) 1 y by simpa using (hasDerivAt_const y a).add (hasDerivAt_id y))
      exact h1.sub (phiSeriesModel_hasDerivAt hypos)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
      (fun y => phiPrimeSeriesModel (a + y) - phiPrimeSeriesModel y) hlt hcont hdiff
    have hcpos : 0 < c := lt_trans hb₀ hc.1
    have hderiv_le : phiPrimeSeriesModel (a + c) - phiPrimeSeriesModel c ≤ 0 := by
      have := phiPrimeSeriesModel_le_of_le_positive hcpos (by linarith : c ≤ a + c)
      linarith
    have hdiv_le : (g b - g b₀) / (b - b₀) ≤ 0 := by linarith [hslope, hderiv_le]
    have hnum_le : g b - g b₀ ≤ 0 := by
      have hpos : 0 < b - b₀ := sub_pos.mpr hlt
      nlinarith [(div_le_iff₀ hpos).1 hdiv_le]
    dsimp [g] at hnum_le
    linarith

/-- Second-order Taylor lower bound for `f(a + b) - f(b)` using decreasing `φ'`. -/
theorem fSeriesModel_taylor_lower_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a * phiSeriesModel b + a ^ 2 / 2 * phiPrimeSeriesModel (a + b) ≤
      fSeriesModel (a + b) - fSeriesModel b := by
  let g₁ : ℝ → ℝ := fun t => phiSeriesModel (b + t) - phiSeriesModel b - t * phiPrimeSeriesModel (a + b)
  have hg₁_nonneg : ∀ t ∈ Set.Ioo 0 a, 0 ≤ g₁ t := by
    intro t ht
    have hcont₁ : ContinuousOn g₁ (Set.Icc 0 t) := by
      intro u hu
      have hbu : 0 < b + u := by linarith [hu.1]
      exact (((phiSeriesModel_hasDerivAt hbu).comp u (show HasDerivAt (fun w : ℝ => b + w) 1 u by simpa using (hasDerivAt_const u b).add (hasDerivAt_id u))).sub_const
        (phiSeriesModel b)).sub ((hasDerivAt_id u).mul_const (phiPrimeSeriesModel (a + b)))
        |>.continuousAt.continuousWithinAt
    have hdiff₁ : ∀ u ∈ Set.Ioo 0 t,
        HasDerivAt g₁ (phiPrimeSeriesModel (b + u) - phiPrimeSeriesModel (a + b)) u := by
      intro u hu
      have hbu : 0 < b + u := by linarith [hu.1]
      have h1 : HasDerivAt (fun w => phiSeriesModel (b + w) - phiSeriesModel b)
          (phiPrimeSeriesModel (b + u)) u := by
        simpa using ((phiSeriesModel_hasDerivAt hbu).comp u (show HasDerivAt (fun w : ℝ => b + w) 1 u by simpa using (hasDerivAt_const u b).add (hasDerivAt_id u))).sub_const (phiSeriesModel b)
      have h2 : HasDerivAt (fun w => w * phiPrimeSeriesModel (a + b)) (phiPrimeSeriesModel (a + b)) u := by
        simpa using (hasDerivAt_id u).mul_const (phiPrimeSeriesModel (a + b))
      exact h1.sub h2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g₁
      (fun u => phiPrimeSeriesModel (b + u) - phiPrimeSeriesModel (a + b)) ht.1 hcont₁ hdiff₁
    have hderiv_nonneg : 0 ≤ phiPrimeSeriesModel (b + c) - phiPrimeSeriesModel (a + b) := by
      have := phiPrimeSeriesModel_le_of_le_positive (by linarith [hc.1] : 0 < b + c)
        (by linarith [hc.2, ht.2] : b + c ≤ a + b)
      linarith
    have hg₁0 : g₁ 0 = 0 := by simp [g₁]
    have hdiv : 0 ≤ (g₁ t - g₁ 0) / (t - 0) := by linarith [hslope, hderiv_nonneg]
    have hmul := (le_div_iff₀ (by linarith [ht.1] : 0 < t - 0)).1 hdiv
    linarith
  let g₀ : ℝ → ℝ := fun t =>
    fSeriesModel (b + t) - fSeriesModel b - t * phiSeriesModel b -
      t ^ 2 / 2 * phiPrimeSeriesModel (a + b)
  have hcont₀ : ContinuousOn g₀ (Set.Icc 0 a) := by
    intro t ht
    have hbt : 0 < b + t := by linarith [ht.1]
    have h1 := ((fSeriesModel_hasDerivAt hbt).comp t (show HasDerivAt (fun w : ℝ => b + w) 1 t by simpa using (hasDerivAt_const t b).add (hasDerivAt_id t))).sub_const (fSeriesModel b)
    have h2 := (hasDerivAt_id t).mul_const (phiSeriesModel b)
    have h3 := (((hasDerivAt_id t).pow 2).div_const 2).mul_const (phiPrimeSeriesModel (a + b))
    exact ((h1.sub h2).sub h3).continuousAt.continuousWithinAt
  have hdiff₀ : ∀ t ∈ Set.Ioo 0 a, HasDerivAt g₀ (g₁ t) t := by
    intro t ht
    have hbt : 0 < b + t := by linarith [ht.1]
    have h1 : HasDerivAt (fun w => fSeriesModel (b + w) - fSeriesModel b) (phiSeriesModel (b + t)) t := by
      simpa using ((fSeriesModel_hasDerivAt hbt).comp t (show HasDerivAt (fun w : ℝ => b + w) 1 t by simpa using (hasDerivAt_const t b).add (hasDerivAt_id t))).sub_const (fSeriesModel b)
    have h2 : HasDerivAt (fun w => w * phiSeriesModel b) (phiSeriesModel b) t := by
      simpa using (hasDerivAt_id t).mul_const (phiSeriesModel b)
    have h3 : HasDerivAt (fun w => w ^ 2 / 2 * phiPrimeSeriesModel (a + b))
        (t * phiPrimeSeriesModel (a + b)) t := by
      have hpow := (((hasDerivAt_id t).pow 2).div_const 2).mul_const (phiPrimeSeriesModel (a + b))
      have hderiv_eq : ((2 : ℝ) * t ^ (2 - 1) * 1) / 2 * phiPrimeSeriesModel (a + b) =
          t * phiPrimeSeriesModel (a + b) := by ring
      rw [← hderiv_eq]
      exact hpow
    exact (h1.sub h2).sub h3
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g₀ g₁ ha hcont₀ hdiff₀
  have hg₁c : 0 ≤ g₁ c := hg₁_nonneg c hc
  have hg₀0 : g₀ 0 = 0 := by simp [g₀]
  have hdiv : 0 ≤ (g₀ a - g₀ 0) / (a - 0) := by linarith [hslope, hg₁c]
  have hmul := (le_div_iff₀ (by linarith : 0 < a - 0)).1 hdiv
  dsimp [g₀] at hmul hg₀0
  rw [show b + a = a + b by ring] at hmul
  linarith

/-- Rescaled increment lower bound `φ(b) + (a / 2) * (φ'(a + b) - 2) ≤ Δ(a, b) / a`. -/
theorem additiveIncrement_div_a_lower_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    phiSeriesModel b + a / 2 * (phiPrimeSeriesModel (a + b) - 2) ≤
      additiveIncrement fSeriesModel a b / a := by
  have htaylor := fSeriesModel_taylor_lower_bound ha hb
  have hfa := fSeriesModel_le_sq ha
  have hnum : a * (phiSeriesModel b + a / 2 * (phiPrimeSeriesModel (a + b) - 2)) ≤
      additiveIncrement fSeriesModel a b := by
    unfold additiveIncrement
    nlinarith [htaylor, hfa]
  exact (le_div_iff₀ ha).2 (by linarith)

end

end CurvatureFormalization

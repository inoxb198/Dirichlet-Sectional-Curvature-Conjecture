import BetaCurvature.SeriesModel
import BetaCurvature.FifthPowerTailEnclosure

/-!
# Scalar enclosure criterion for strict concavity of the reciprocal-trigamma model

This file turns signed-tail interval enclosures into a proof of `φ'' < 0` on a
box.  The only box-specific premise is an exact strict-negative rational
numerator margin; the analytic endpoint-to-series inequalities are proved here.
-/

namespace BetaCurvature

noncomputable section

/-- Finite head of the reciprocal-fifth-power series. -/
def fifthSeriesPartial (x : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, reciprocalFifthTerm x k

/-- Lower signed-tail enclosure for the reciprocal-fifth series. -/
def fifthSeriesEMLowerAt (x : ℝ) (N : ℕ) : ℝ :=
  fifthSeriesPartial x N + fifthEMMain (x + (N : ℝ))

/-- Upper signed-tail enclosure for the reciprocal-fifth series. -/
def fifthSeriesEMUpperAt (x : ℝ) (N : ℕ) : ℝ :=
  fifthSeriesPartial x N + fifthEMMain (x + (N : ℝ)) + fifthEMBound (x + (N : ℝ))

/-- The reciprocal-fifth series is antitone on the positive half-line. -/
theorem reciprocalFifthSeries_antitone
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    reciprocalFifthSeries v ≤ reciprocalFifthSeries u := by
  unfold reciprocalFifthSeries
  exact Summable.tsum_le_tsum
    (fun k => reciprocalFifthTerm_antitone hu huv k)
    (summable_reciprocalFifthTerm (lt_of_lt_of_le hu huv))
    (summable_reciprocalFifthTerm hu)

/-- Lower enclosure for `S₅` using a finite head and the signed tail. -/
theorem reciprocalFifthSeries_EM_enclosure_on_interval
    {x₀ x x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁)
    (N : ℕ) (hN : 0 < N) :
    fifthSeriesEMLowerAt x₁ N ≤ reciprocalFifthSeries x ∧
      reciprocalFifthSeries x ≤ fifthSeriesEMUpperAt x₀ N := by
  have hx : 0 < x := lt_of_lt_of_le hx₀ hx₀x
  have hx₁ : 0 < x₁ := lt_of_lt_of_le hx hxx₁
  have hlowerPoint := reciprocalFifthSeries_partial_EM_enclosure hx₁ N hN
  have hmonoLower : reciprocalFifthSeries x₁ ≤ reciprocalFifthSeries x :=
    reciprocalFifthSeries_antitone hx hxx₁
  have hshift : reciprocalFifthSeries (x + (N : ℝ)) =
      ∑' k : ℕ, reciprocalFifthTerm x (N + k) := by
    unfold reciprocalFifthSeries
    apply tsum_congr
    intro k
    simp [reciprocalFifthTerm, Nat.cast_add, add_assoc, add_left_comm, add_comm]
  have hsplit :
      (∑ k ∈ Finset.range N, reciprocalFifthTerm x k) +
        reciprocalFifthSeries (x + (N : ℝ)) = reciprocalFifthSeries x := by
    rw [← hshift]
    exact reciprocalFifthSeries_eq_partial_add_tail hx N
  have hpartialCmp :
      (∑ k ∈ Finset.range N, reciprocalFifthTerm x k) ≤
        ∑ k ∈ Finset.range N, reciprocalFifthTerm x₀ k := by
    apply Finset.sum_le_sum
    intro k _hk
    exact reciprocalFifthTerm_antitone hx₀ hx₀x k
  have htailMono : reciprocalFifthSeries (x + (N : ℝ)) ≤
      reciprocalFifthSeries (x₀ + (N : ℝ)) := by
    apply reciprocalFifthSeries_antitone
    · positivity
    · linarith
  have htailArg : 1 ≤ x₀ + (N : ℝ) := by
    have hNcast : (1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN))
    linarith
  have htail := reciprocalFifthSeries_EM_enclosure htailArg
  constructor
  · dsimp [fifthSeriesEMLowerAt, fifthSeriesPartial] at hlowerPoint ⊢
    exact le_trans hlowerPoint.1 hmonoLower
  · dsimp [fifthSeriesEMUpperAt, fifthSeriesPartial]
    calc
      reciprocalFifthSeries x =
          (∑ k ∈ Finset.range N, reciprocalFifthTerm x k) +
            reciprocalFifthSeries (x + (N : ℝ)) := hsplit.symm
      _ ≤ (∑ k ∈ Finset.range N, reciprocalFifthTerm x₀ k) +
            reciprocalFifthSeries (x₀ + (N : ℝ)) := add_le_add hpartialCmp htailMono
      _ ≤ (∑ k ∈ Finset.range N, reciprocalFifthTerm x₀ k) +
            fifthEMMain (x₀ + (N : ℝ)) + fifthEMBound (x₀ + (N : ℝ)) := by
        linarith [htail.2]

/-- Positivity of the lower signed-tail enclosure for `S₅`. -/
theorem fifthSeriesEMLowerAt_pos {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    0 < fifthSeriesEMLowerAt x N := by
  unfold fifthSeriesEMLowerAt fifthSeriesPartial
  have htail : 1 ≤ x + (N : ℝ) := by
    have hNcast : (1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN))
    linarith
  have hmain := fifthEMMain_pos htail
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, reciprocalFifthTerm x k := by
    apply Finset.sum_nonneg
    intro k _hk
    unfold reciprocalFifthTerm
    positivity
  linarith

/-- Positivity of the upper signed-tail enclosure for `S₅`. -/
theorem fifthSeriesEMUpperAt_pos {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    0 < fifthSeriesEMUpperAt x N := by
  unfold fifthSeriesEMUpperAt
  have hlo := fifthSeriesEMLowerAt_pos hx N hN
  have hbound : 0 ≤ fifthEMBound (x + (N : ℝ)) := by unfold fifthEMBound; positivity
  unfold fifthSeriesEMLowerAt at hlo
  linarith

/-- The numerator whose sign determines `φ''` in the reciprocal-power model. -/
def phiSecondNumerator (x : ℝ) : ℝ :=
  reciprocalFifthSeries x * (trigammaSeries x) ^ 2
    - 3 * reciprocalCubeSeries x * reciprocalFourthSeries x * trigammaSeries x
    + 2 * (reciprocalCubeSeries x) ^ 3

/-- Exact endpoint expression bounding that numerator on a positive interval. -/
def phiSecondNumeratorEMUpper (x₀ x₁ : ℝ) (N₂ N₃ N₄ N₅ : ℕ) : ℝ :=
  fifthSeriesEMUpperAt x₀ N₅ * (squareSeriesEMUpperAt x₀ N₂) ^ 2
    - 3 * cubeSeriesEMLowerAt x₁ N₃ * fourthSeriesEMLowerAt x₁ N₄
        * squareSeriesEMLowerAt x₁ N₂
    + 2 * (cubeSeriesEMUpperAt x₀ N₃) ^ 3

/-- The endpoint expression is an upper bound for the `φ''` numerator. -/
theorem phiSecondNumerator_le_EMUpper
    {x₀ x x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁)
    (N₂ N₃ N₄ N₅ : ℕ)
    (hN₂ : 0 < N₂) (hN₃ : 0 < N₃) (hN₄ : 0 < N₄) (hN₅ : 0 < N₅) :
    phiSecondNumerator x ≤ phiSecondNumeratorEMUpper x₀ x₁ N₂ N₃ N₄ N₅ := by
  have h₂ := trigammaSeries_EM_enclosure_on_interval hx₀ hx₀x hxx₁ N₂ hN₂
  have h₃ := reciprocalCubeSeries_EM_enclosure_on_interval hx₀ hx₀x hxx₁ N₃ hN₃
  have h₄ := reciprocalFourthSeries_EM_enclosure_on_interval hx₀ hx₀x hxx₁ N₄ hN₄
  have h₅ := reciprocalFifthSeries_EM_enclosure_on_interval hx₀ hx₀x hxx₁ N₅ hN₅
  have hS₂pos : 0 < trigammaSeries x := trigammaSeries_pos (lt_of_lt_of_le hx₀ hx₀x)
  have hS₃pos : 0 < reciprocalCubeSeries x := reciprocalCubeSeries_pos_model (lt_of_lt_of_le hx₀ hx₀x)
  have hS₄pos : 0 < reciprocalFourthSeries x := by
    unfold reciprocalFourthSeries
    have hterm : 0 < reciprocalFourthTerm x 0 := by unfold reciprocalFourthTerm; positivity
    have hle := (summable_reciprocalFourthTerm (lt_of_lt_of_le hx₀ hx₀x)).sum_le_tsum
      ({0} : Finset ℕ) (by intro k _hk; unfold reciprocalFourthTerm; positivity)
    exact lt_of_lt_of_le hterm (by simpa [reciprocalFourthSeries] using hle)
  have _hS₅pos : 0 < reciprocalFifthSeries x := by
    unfold reciprocalFifthSeries
    have hterm : 0 < reciprocalFifthTerm x 0 := by unfold reciprocalFifthTerm; positivity
    have hle := (summable_reciprocalFifthTerm (lt_of_lt_of_le hx₀ hx₀x)).sum_le_tsum
      ({0} : Finset ℕ) (by intro k _hk; unfold reciprocalFifthTerm; positivity)
    exact lt_of_lt_of_le hterm (by simpa [reciprocalFifthSeries] using hle)
  have hS₂loPos : 0 < squareSeriesEMLowerAt x₁ N₂ :=
    squareSeriesEMLowerAt_pos (lt_of_lt_of_le hx₀ (le_trans hx₀x hxx₁)) N₂ hN₂
  have hS₂upPos : 0 < squareSeriesEMUpperAt x₀ N₂ :=
    squareSeriesEMUpperAt_pos hx₀ N₂ hN₂
  have _hS₃loPos : 0 < cubeSeriesEMLowerAt x₁ N₃ :=
    cubeSeriesEMLowerAt_pos (lt_of_lt_of_le hx₀ (le_trans hx₀x hxx₁)) N₃ hN₃
  have hS₃upPos : 0 < cubeSeriesEMUpperAt x₀ N₃ :=
    cubeSeriesEMUpperAt_pos hx₀ N₃ hN₃
  have hS₄loPos : 0 < fourthSeriesEMLowerAt x₁ N₄ :=
    fourthSeriesEMLowerAt_pos (lt_of_lt_of_le hx₀ (le_trans hx₀x hxx₁)) N₄ hN₄
  have hS₅upPos : 0 < fifthSeriesEMUpperAt x₀ N₅ := fifthSeriesEMUpperAt_pos hx₀ N₅ hN₅
  have hS₂sq : (trigammaSeries x) ^ 2 ≤ (squareSeriesEMUpperAt x₀ N₂) ^ 2 := by
    have hgap : 0 ≤ (squareSeriesEMUpperAt x₀ N₂ - trigammaSeries x) *
        (squareSeriesEMUpperAt x₀ N₂ + trigammaSeries x) :=
      mul_nonneg (sub_nonneg.mpr h₂.2) (add_nonneg (le_of_lt hS₂upPos) (le_of_lt hS₂pos))
    nlinarith
  have hfirst : reciprocalFifthSeries x * (trigammaSeries x)^2 ≤
      fifthSeriesEMUpperAt x₀ N₅ * (squareSeriesEMUpperAt x₀ N₂)^2 := by
    calc
      reciprocalFifthSeries x * (trigammaSeries x)^2 ≤
          fifthSeriesEMUpperAt x₀ N₅ * (trigammaSeries x)^2 :=
        mul_le_mul_of_nonneg_right h₅.2 (sq_nonneg (trigammaSeries x))
      _ ≤ fifthSeriesEMUpperAt x₀ N₅ * (squareSeriesEMUpperAt x₀ N₂)^2 :=
        mul_le_mul_of_nonneg_left hS₂sq (le_of_lt hS₅upPos)
  have h34 : cubeSeriesEMLowerAt x₁ N₃ * fourthSeriesEMLowerAt x₁ N₄ ≤
      reciprocalCubeSeries x * reciprocalFourthSeries x := by
    calc
      cubeSeriesEMLowerAt x₁ N₃ * fourthSeriesEMLowerAt x₁ N₄ ≤
          reciprocalCubeSeries x * fourthSeriesEMLowerAt x₁ N₄ :=
        mul_le_mul_of_nonneg_right h₃.1 (le_of_lt hS₄loPos)
      _ ≤ reciprocalCubeSeries x * reciprocalFourthSeries x :=
        mul_le_mul_of_nonneg_left h₄.1 (le_of_lt hS₃pos)
  have h342 : (cubeSeriesEMLowerAt x₁ N₃ * fourthSeriesEMLowerAt x₁ N₄)
        * squareSeriesEMLowerAt x₁ N₂ ≤
      (reciprocalCubeSeries x * reciprocalFourthSeries x) * trigammaSeries x := by
    calc
      (cubeSeriesEMLowerAt x₁ N₃ * fourthSeriesEMLowerAt x₁ N₄)
          * squareSeriesEMLowerAt x₁ N₂ ≤
          (reciprocalCubeSeries x * reciprocalFourthSeries x) *
            squareSeriesEMLowerAt x₁ N₂ :=
        mul_le_mul_of_nonneg_right h34 (le_of_lt hS₂loPos)
      _ ≤ (reciprocalCubeSeries x * reciprocalFourthSeries x) * trigammaSeries x :=
        mul_le_mul_of_nonneg_left h₂.1
          (le_of_lt (mul_pos hS₃pos hS₄pos))
  have hS₃sq : (reciprocalCubeSeries x)^2 ≤ (cubeSeriesEMUpperAt x₀ N₃)^2 := by
    have hgap : 0 ≤ (cubeSeriesEMUpperAt x₀ N₃ - reciprocalCubeSeries x) *
        (cubeSeriesEMUpperAt x₀ N₃ + reciprocalCubeSeries x) :=
      mul_nonneg (sub_nonneg.mpr h₃.2) (add_nonneg (le_of_lt hS₃upPos) (le_of_lt hS₃pos))
    nlinarith
  have hS₃cube : (reciprocalCubeSeries x)^3 ≤ (cubeSeriesEMUpperAt x₀ N₃)^3 := by
    calc
      (reciprocalCubeSeries x)^3 =
          (reciprocalCubeSeries x)^2 * reciprocalCubeSeries x := by ring
      _ ≤ (cubeSeriesEMUpperAt x₀ N₃)^2 * reciprocalCubeSeries x :=
        mul_le_mul_of_nonneg_right hS₃sq (le_of_lt hS₃pos)
      _ ≤ (cubeSeriesEMUpperAt x₀ N₃)^2 * cubeSeriesEMUpperAt x₀ N₃ :=
        mul_le_mul_of_nonneg_left h₃.2 (sq_nonneg (cubeSeriesEMUpperAt x₀ N₃))
      _ = (cubeSeriesEMUpperAt x₀ N₃)^3 := by ring
  unfold phiSecondNumerator phiSecondNumeratorEMUpper
  nlinarith [hfirst, h342, hS₃cube]

/-- The `φ''` model has the exact numerator representation `24 W / S₂⁴`. -/
theorem phiSecondSeriesModel_eq_numerator
    {x : ℝ} (hx : 0 < x) :
    phiSecondSeriesModel x = 24 * phiSecondNumerator x / (trigammaSeries x)^4 := by
  have hS₂ : 0 < trigammaSeries x := trigammaSeries_pos hx
  unfold phiSecondSeriesModel phiSecondNumerator
  field_simp [ne_of_gt hS₂]
  ring

/-- Strict concavity follows on any interval with a strictly negative exact EM margin. -/
theorem phiSecondSeriesModel_neg_of_EM_margin
    {x₀ x x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁)
    (N₂ N₃ N₄ N₅ : ℕ)
    (hN₂ : 0 < N₂) (hN₃ : 0 < N₃) (hN₄ : 0 < N₄) (hN₅ : 0 < N₅)
    (hmargin : phiSecondNumeratorEMUpper x₀ x₁ N₂ N₃ N₄ N₅ < 0) :
    phiSecondSeriesModel x < 0 := by
  have hnum := phiSecondNumerator_le_EMUpper hx₀ hx₀x hxx₁ N₂ N₃ N₄ N₅ hN₂ hN₃ hN₄ hN₅
  have hW : phiSecondNumerator x < 0 := lt_of_le_of_lt hnum hmargin
  rw [phiSecondSeriesModel_eq_numerator (lt_of_lt_of_le hx₀ hx₀x)]
  apply div_neg_of_neg_of_pos
  · exact mul_neg_of_pos_of_neg (by norm_num) hW
  · exact pow_pos (trigammaSeries_pos (lt_of_lt_of_le hx₀ hx₀x)) 4

end

end BetaCurvature

import BetaCurvature.SeriesDifferentiation
import BetaCurvature.SharpTailEnclosures

/-!
# Named reciprocal-trigamma series model and its derivative chain

This module puts names on the series-defined functions used throughout the
calculation.  It deliberately defines the working reciprocal-trigamma model
from the convergent reciprocal-power series rather than assuming an external
special-function API.  The formulas are derived from the termwise-series
results in `SeriesDifferentiation.lean`.

`fSeriesModel`, `phiSeriesModel`, `phiPrimeSeriesModel`, and
`phiSecondSeriesModel` are respectively the reciprocal of S₂ and its first,
second, and third derivatives. The S₂/S₃/S₄ endpoint enclosures use exact
signed-tail identities proved in `SharpTailEnclosures`.  The connection to the classical trigamma
notation is the standard series representation S₂(x)=Σₖ (x+k)⁻²; it is not a
claim about an independently imported Mathlib `trigamma` declaration.
-/

namespace BetaCurvature

/-- The reciprocal-trigamma function model `f = 1/S₂`. -/
noncomputable def fSeriesModel (x : ℝ) : ℝ := reciprocalTrigammaSeries x

/-- The first derivative model `φ = 2 S₃ / S₂²`. -/
noncomputable def phiSeriesModel (x : ℝ) : ℝ :=
  2 * reciprocalCubeSeries x / (trigammaSeries x) ^ 2

/-- The second derivative model `f'' = φ'`, expressed in S₂,S₃,S₄. -/
noncomputable def phiPrimeSeriesModel (x : ℝ) : ℝ :=
  -(6 * reciprocalFourthSeries x) / (trigammaSeries x) ^ 2
    + (8 * (reciprocalCubeSeries x) ^ 2) / (trigammaSeries x) ^ 3

/-- The derivative of `φ'`, expressed in S₂,S₃,S₄,S₅. -/
noncomputable def phiSecondSeriesModel (x : ℝ) : ℝ :=
  24 * reciprocalFifthSeries x / (trigammaSeries x) ^ 2
    - 72 * reciprocalCubeSeries x * reciprocalFourthSeries x / (trigammaSeries x) ^ 3
    + 48 * (reciprocalCubeSeries x) ^ 3 / (trigammaSeries x) ^ 4

/-- Finite partial sum for the reciprocal-square series. -/
def squareSeriesPartial (x : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, reciprocalSquareTerm x k

/-- Partial sum plus the exact telescoping tail majorant for S₂. -/
def squareSeriesUpperAt (x : ℝ) (N : ℕ) : ℝ :=
  squareSeriesPartial x N + 1 / (x + (N : ℝ) - 1)

/-- Finite partial sum for the reciprocal-cube series. -/
def cubeSeriesPartial (x : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, reciprocalCubeTerm x k

/-- Partial sum plus the exact telescoping tail majorant for S₃. -/
def cubeSeriesUpperAt (x : ℝ) (N : ℕ) : ℝ :=
  cubeSeriesPartial x N + 1 / (x + (N : ℝ) - 1) ^ 2

/-- Sharp lower enclosure obtained by adding the signed Bernoulli tail main term. -/
def squareSeriesEMLowerAt (x : ℝ) (N : ℕ) : ℝ :=
  squareSeriesPartial x N + squareEMMain (x + (N : ℝ))

/-- Sharp upper enclosure obtained from the signed tail and its positive remainder. -/
def squareSeriesEMUpperAt (x : ℝ) (N : ℕ) : ℝ :=
  squareSeriesPartial x N + squareEMMain (x + (N : ℝ)) +
    squareEMBound (x + (N : ℝ))

/-- Sharp lower enclosure for the reciprocal-cube series. -/
def cubeSeriesEMLowerAt (x : ℝ) (N : ℕ) : ℝ :=
  cubeSeriesPartial x N + cubeEMMain (x + (N : ℝ))

/-- Sharp upper enclosure for the reciprocal-cube series. -/
def cubeSeriesEMUpperAt (x : ℝ) (N : ℕ) : ℝ :=
  cubeSeriesPartial x N + cubeEMMain (x + (N : ℝ)) +
    cubeEMBound (x + (N : ℝ))

/-- Finite partial sum for the reciprocal-fourth-power series. -/
def fourthSeriesPartial (x : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, reciprocalFourthTerm x k

/-- Sharp lower enclosure for S₄ from the signed tail formula. -/
def fourthSeriesEMLowerAt (x : ℝ) (N : ℕ) : ℝ :=
  fourthSeriesPartial x N + fourthEMMain (x + (N : ℝ))

/-- Sharp upper enclosure for S₄ from the signed tail and positive remainder bound. -/
def fourthSeriesEMUpperAt (x : ℝ) (N : ℕ) : ℝ :=
  fourthSeriesPartial x N + fourthEMMain (x + (N : ℝ)) +
    fourthEMBound (x + (N : ℝ))

/--
The reciprocal-cube series has the same monotone-endpoint enclosure as the
reciprocal-square series, with its own telescoping tail bound.  It is useful
for interval bounds on `φ = 2 S₃/S₂²`.
-/
theorem reciprocalCubeSeries_enclosure_on_interval
    {x₀ x x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁)
    (N : ℕ) (hN : 0 < N) :
    cubeSeriesPartial x₁ N ≤ reciprocalCubeSeries x ∧
      reciprocalCubeSeries x ≤ cubeSeriesUpperAt x₀ N := by
  have hx : 0 < x := lt_of_lt_of_le hx₀ hx₀x
  have hLowerTerm : ∀ k ∈ Finset.range N,
      reciprocalCubeTerm x₁ k ≤ reciprocalCubeTerm x k := by
    intro k hk
    exact reciprocalCubeTerm_antitone hx hxx₁ k
  have hLowerSum : cubeSeriesPartial x₁ N ≤
      ∑ k ∈ Finset.range N, reciprocalCubeTerm x k := by
    exact Finset.sum_le_sum hLowerTerm
  have hPartial :
      (∑ k ∈ Finset.range N, reciprocalCubeTerm x k) ≤ reciprocalCubeSeries x :=
    reciprocalCube_partial_le_series hx N
  have hUpperPartial :
      (∑ k ∈ Finset.range N, reciprocalCubeTerm x k) ≤ cubeSeriesPartial x₀ N := by
    apply Finset.sum_le_sum
    intro k hk
    exact reciprocalCubeTerm_antitone hx₀ hx₀x k
  have hleft : 0 < x₀ + (N : ℝ) - 1 := by
    have hNcast : (1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN))
    linarith
  have hright : 0 < x + (N : ℝ) - 1 := by
    linarith [hleft, hx₀x]
  have hden : x₀ + (N : ℝ) - 1 ≤ x + (N : ℝ) - 1 := by
    linarith
  have hUpperTail :
      1 / (x + (N : ℝ) - 1) ^ 2 ≤ 1 / (x₀ + (N : ℝ) - 1) ^ 2 := by
    apply (div_le_div_iff₀ (sq_pos_of_pos hright) (sq_pos_of_pos hleft)).2
    nlinarith [hden]
  have hUpperAtX := reciprocalCubeSeries_le_partial_plus_tail_bound hx N hN
  constructor
  · exact le_trans hLowerSum hPartial
  · calc
      reciprocalCubeSeries x ≤ cubeSeriesPartial x N +
          1 / (x + (N : ℝ) - 1) ^ 2 := hUpperAtX
      _ ≤ cubeSeriesPartial x₀ N +
          1 / (x₀ + (N : ℝ) - 1) ^ 2 := add_le_add hUpperPartial hUpperTail

/-- The reciprocal-square series model is decreasing in its positive argument. -/
theorem trigammaSeries_antitone
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    trigammaSeries v ≤ trigammaSeries u := by
  unfold trigammaSeries
  exact Summable.tsum_le_tsum
    (fun k => reciprocalSquareTerm_antitone hu huv k)
    (summable_reciprocalSquareTerm (lt_of_lt_of_le hu huv))
    (summable_reciprocalSquareTerm hu)

/-- The reciprocal-cube series model is decreasing in its positive argument. -/
theorem reciprocalCubeSeries_antitone
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    reciprocalCubeSeries v ≤ reciprocalCubeSeries u := by
  unfold reciprocalCubeSeries
  exact Summable.tsum_le_tsum
    (fun k => reciprocalCubeTerm_antitone hu huv k)
    (summable_reciprocalCubeTerm (lt_of_lt_of_le hu huv))
    (summable_reciprocalCubeTerm hu)

/-- Two-sided sharp enclosure for S₂ across a positive interval. -/
theorem trigammaSeries_EM_enclosure_on_interval
    {x₀ x x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁)
    (N : ℕ) (hN : 0 < N) :
    squareSeriesEMLowerAt x₁ N ≤ trigammaSeries x ∧
      trigammaSeries x ≤ squareSeriesEMUpperAt x₀ N := by
  have hx : 0 < x := lt_of_lt_of_le hx₀ hx₀x
  have hlowerPoint := trigammaSeries_partial_EM_enclosure
    (x := x₁) (lt_of_lt_of_le hx hxx₁) N hN
  have hupperPoint := trigammaSeries_partial_EM_enclosure hx₀ N hN
  have hmonoLower : trigammaSeries x₁ ≤ trigammaSeries x :=
    trigammaSeries_antitone hx hxx₁
  have hmonoUpper : trigammaSeries x ≤ trigammaSeries x₀ :=
    trigammaSeries_antitone hx₀ hx₀x
  constructor
  · dsimp [squareSeriesEMLowerAt] at hlowerPoint ⊢
    exact le_trans hlowerPoint.1 hmonoLower
  · dsimp [squareSeriesEMUpperAt] at hupperPoint ⊢
    exact le_trans hmonoUpper hupperPoint.2

/-- Two-sided sharp enclosure for S₃ across a positive interval. -/
theorem reciprocalCubeSeries_EM_enclosure_on_interval
    {x₀ x x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁)
    (N : ℕ) (hN : 0 < N) :
    cubeSeriesEMLowerAt x₁ N ≤ reciprocalCubeSeries x ∧
      reciprocalCubeSeries x ≤ cubeSeriesEMUpperAt x₀ N := by
  have hx : 0 < x := lt_of_lt_of_le hx₀ hx₀x
  have hlowerPoint := reciprocalCubeSeries_partial_EM_enclosure
    (x := x₁) (lt_of_lt_of_le hx hxx₁) N hN
  have hupperPoint := reciprocalCubeSeries_partial_EM_enclosure hx₀ N hN
  have hmonoLower : reciprocalCubeSeries x₁ ≤ reciprocalCubeSeries x :=
    reciprocalCubeSeries_antitone hx hxx₁
  have hmonoUpper : reciprocalCubeSeries x ≤ reciprocalCubeSeries x₀ :=
    reciprocalCubeSeries_antitone hx₀ hx₀x
  constructor
  · dsimp [cubeSeriesEMLowerAt] at hlowerPoint ⊢
    exact le_trans hlowerPoint.1 hmonoLower
  · dsimp [cubeSeriesEMUpperAt] at hupperPoint ⊢
    exact le_trans hmonoUpper hupperPoint.2



/-- Strict positivity of the sharp signed-tail lower enclosure for S₂. -/
theorem squareSeriesEMLowerAt_pos {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    0 < squareSeriesEMLowerAt x N := by
  unfold squareSeriesEMLowerAt squareSeriesPartial
  have hNcast : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN))
  have htail : 1 ≤ x + (N : ℝ) := by linarith
  have hmain := squareEMMain_pos htail
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, reciprocalSquareTerm x k := by
    apply Finset.sum_nonneg
    intro k hk
    unfold reciprocalSquareTerm
    positivity
  linarith

/-- Strict positivity of the sharp signed-tail upper enclosure for S₂. -/
theorem squareSeriesEMUpperAt_pos {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    0 < squareSeriesEMUpperAt x N := by
  unfold squareSeriesEMUpperAt
  have hlo := squareSeriesEMLowerAt_pos hx N hN
  have hbound : 0 ≤ squareEMBound (x + (N : ℝ)) := by positivity
  linarith

/-- Strict positivity of the sharp signed-tail lower enclosure for S₃. -/
theorem cubeSeriesEMLowerAt_pos {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    0 < cubeSeriesEMLowerAt x N := by
  unfold cubeSeriesEMLowerAt cubeSeriesPartial
  have hNcast : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN))
  have htail : 1 ≤ x + (N : ℝ) := by linarith
  have hmain := cubeEMMain_pos htail
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, reciprocalCubeTerm x k := by
    apply Finset.sum_nonneg
    intro k hk
    unfold reciprocalCubeTerm
    positivity
  linarith

/-- Strict positivity of the sharp signed-tail upper enclosure for S₃. -/
theorem cubeSeriesEMUpperAt_pos {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    0 < cubeSeriesEMUpperAt x N := by
  unfold cubeSeriesEMUpperAt
  have hlo := cubeSeriesEMLowerAt_pos hx N hN
  have hbound : 0 ≤ cubeEMBound (x + (N : ℝ)) := by positivity
  linarith

/-- Positivity of the reciprocal-cube series model. -/
theorem reciprocalCubeSeries_pos_model {x : ℝ} (hx : 0 < x) :
    0 < reciprocalCubeSeries x := by
  have hs : Summable (reciprocalCubeTerm x) := summable_reciprocalCubeTerm hx
  have hterm : 0 < reciprocalCubeTerm x 0 := by
    unfold reciprocalCubeTerm
    positivity
  have hle : reciprocalCubeTerm x 0 ≤ ∑' k : ℕ, reciprocalCubeTerm x k := by
    have hsum := hs.sum_le_tsum ({0} : Finset ℕ) (by
      intro k hk
      unfold reciprocalCubeTerm
      positivity)
    simpa using hsum
  unfold reciprocalCubeSeries
  exact lt_of_lt_of_le hterm hle

/-- The reciprocal series model is positive. -/
theorem fSeriesModel_pos {x : ℝ} (hx : 0 < x) :
    0 < fSeriesModel x := by
  exact reciprocalTrigammaSeries_pos hx

/-- The reciprocal series model obeys the strict elementary bound `f(x)<x`. -/
theorem fSeriesModel_lt_arg {x : ℝ} (hx : 0 < x) :
    fSeriesModel x < x := by
  exact reciprocalTrigammaSeries_lt_arg hx

/-- The reciprocal series model obeys `f(x)≤x²`. -/
theorem fSeriesModel_le_sq {x : ℝ} (hx : 0 < x) :
    fSeriesModel x ≤ x ^ 2 := by
  exact reciprocalTrigammaSeries_le_sq hx

/-- The derivative of the reciprocal series model is exactly `φSeriesModel`. -/
theorem fSeriesModel_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt fSeriesModel (phiSeriesModel x) x := by
  simpa [fSeriesModel, phiSeriesModel] using
    (hasDerivAt_reciprocalTrigammaSeries hx)

/-- The first derivative model `φ` is strictly positive. -/
theorem phiSeriesModel_pos {x : ℝ} (hx : 0 < x) :
    0 < phiSeriesModel x := by
  have hS2 : 0 < trigammaSeries x := trigammaSeries_pos hx
  have hS3 : 0 < reciprocalCubeSeries x := reciprocalCubeSeries_pos_model hx
  unfold phiSeriesModel
  positivity

/-- The derivative of `φSeriesModel` is `φPrimeSeriesModel`. -/
theorem phiSeriesModel_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt phiSeriesModel (phiPrimeSeriesModel x) x := by
  simpa [phiSeriesModel, phiPrimeSeriesModel] using
    (hasDerivAt_derivativeSeries_formula hx)

/-- The derivative of `φPrimeSeriesModel` is `φSecondSeriesModel`. -/
theorem phiPrimeSeriesModel_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt phiPrimeSeriesModel (phiSecondSeriesModel x) x := by
  simpa [phiPrimeSeriesModel, phiSecondSeriesModel] using
    (hasDerivAt_phiSecondDerivativeSeries_formula hx)

/-- The model `f` has three successive derivative formulas on `(0,∞)`. -/
theorem fSeriesModel_derivative_chain {x : ℝ} (hx : 0 < x) :
    HasDerivAt fSeriesModel (phiSeriesModel x) x ∧
    HasDerivAt phiSeriesModel (phiPrimeSeriesModel x) x ∧
    HasDerivAt phiPrimeSeriesModel (phiSecondSeriesModel x) x := by
  exact ⟨fSeriesModel_hasDerivAt hx,
    phiSeriesModel_hasDerivAt hx,
    phiPrimeSeriesModel_hasDerivAt hx⟩

/--
A simultaneous enclosure for S₂, S₃, `f=1/S₂`, and `φ=2 S₃/S₂²` on a
positive interval.  The four endpoint approximations are finite rational sums
when the endpoints are rational and the truncation lengths are natural numbers.
This is a proof-producing alternative to relying on floating-point endpoint
samples; callers still have to choose truncations whose resulting rational
corner margin is positive.
-/
theorem series_model_enclosure_on_interval
    {x₀ x x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁)
    (N₂ N₃ : ℕ) (hN₂ : 0 < N₂) (hN₃ : 0 < N₃) :
    squareSeriesPartial x₁ N₂ ≤ trigammaSeries x ∧
    trigammaSeries x ≤ squareSeriesUpperAt x₀ N₂ ∧
    cubeSeriesPartial x₁ N₃ ≤ reciprocalCubeSeries x ∧
    reciprocalCubeSeries x ≤ cubeSeriesUpperAt x₀ N₃ ∧
    1 / squareSeriesUpperAt x₀ N₂ ≤ fSeriesModel x ∧
    fSeriesModel x ≤ 1 / squareSeriesPartial x₁ N₂ ∧
    2 * cubeSeriesPartial x₁ N₃ / (squareSeriesUpperAt x₀ N₂) ^ 2 ≤
      phiSeriesModel x ∧
    phiSeriesModel x ≤
      2 * cubeSeriesUpperAt x₀ N₃ / (squareSeriesPartial x₁ N₂) ^ 2 := by
  have hx : 0 < x := lt_of_lt_of_le hx₀ hx₀x
  have hS₂ := trigammaSeries_enclosure_on_interval hx₀ hx₀x hxx₁ N₂ hN₂
  have hS₃ := reciprocalCubeSeries_enclosure_on_interval hx₀ hx₀x hxx₁ N₃ hN₃
  have hS₂lo : 0 < squareSeriesPartial x₁ N₂ := by
    have hmem : 0 ∈ Finset.range N₂ := Finset.mem_range.mpr hN₂
    have hterm : 0 < reciprocalSquareTerm x₁ 0 := by
      unfold reciprocalSquareTerm
      positivity
    have hsingle := Finset.single_le_sum
      (s := Finset.range N₂) (f := fun k : ℕ => reciprocalSquareTerm x₁ k)
      (fun k hk => by unfold reciprocalSquareTerm; positivity) hmem
    exact lt_of_lt_of_le hterm (by simpa [squareSeriesPartial] using hsingle)
  have hS₂hi : 0 < squareSeriesUpperAt x₀ N₂ := by
    unfold squareSeriesUpperAt squareSeriesPartial
    have hNcast : (1 : ℝ) ≤ (N₂ : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN₂))
    have hden : 0 < x₀ + (N₂ : ℝ) - 1 := by linarith
    have hsum : 0 ≤ ∑ k ∈ Finset.range N₂, reciprocalSquareTerm x₀ k := by
      apply Finset.sum_nonneg
      intro k hk
      unfold reciprocalSquareTerm
      positivity
    have htail : 0 < 1 / (x₀ + (N₂ : ℝ) - 1) := by positivity
    exact add_pos_of_nonneg_of_pos hsum htail
  have hS₃lo : 0 < cubeSeriesPartial x₁ N₃ := by
    have hmem : 0 ∈ Finset.range N₃ := Finset.mem_range.mpr hN₃
    have hterm : 0 < reciprocalCubeTerm x₁ 0 := by
      unfold reciprocalCubeTerm
      positivity
    have hsingle := Finset.single_le_sum
      (s := Finset.range N₃) (f := fun k : ℕ => reciprocalCubeTerm x₁ k)
      (fun k hk => by unfold reciprocalCubeTerm; positivity) hmem
    exact lt_of_lt_of_le hterm (by simpa [cubeSeriesPartial] using hsingle)
  have hS₃hi : 0 < cubeSeriesUpperAt x₀ N₃ := by
    unfold cubeSeriesUpperAt cubeSeriesPartial
    have hNcast : (1 : ℝ) ≤ (N₃ : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN₃))
    have hden : 0 < x₀ + (N₃ : ℝ) - 1 := by linarith
    have hsum : 0 ≤ ∑ k ∈ Finset.range N₃, reciprocalCubeTerm x₀ k := by
      apply Finset.sum_nonneg
      intro k hk
      unfold reciprocalCubeTerm
      positivity
    have htail : 0 < 1 / (x₀ + (N₃ : ℝ) - 1) ^ 2 := by positivity
    exact add_pos_of_nonneg_of_pos hsum htail
  have hS₂pos : 0 < trigammaSeries x := trigammaSeries_pos hx
  have hS₃pos : 0 < reciprocalCubeSeries x := reciprocalCubeSeries_pos_model hx
  have hS₂lo' : squareSeriesPartial x₁ N₂ ≤ trigammaSeries x := by
    simpa [squareSeriesPartial] using hS₂.1
  have hS₂hi' : trigammaSeries x ≤ squareSeriesUpperAt x₀ N₂ := by
    simpa [squareSeriesUpperAt, squareSeriesPartial] using hS₂.2
  have hS₃lo' : cubeSeriesPartial x₁ N₃ ≤ reciprocalCubeSeries x := by
    simpa [cubeSeriesPartial] using hS₃.1
  have hS₃hi' : reciprocalCubeSeries x ≤ cubeSeriesUpperAt x₀ N₃ := by
    simpa [cubeSeriesUpperAt, cubeSeriesPartial] using hS₃.2
  have hfLo : 1 / squareSeriesUpperAt x₀ N₂ ≤ fSeriesModel x := by
    unfold fSeriesModel reciprocalTrigammaSeries
    apply (div_le_div_iff₀ hS₂hi hS₂pos).2
    nlinarith [hS₂hi']
  have hfHi : fSeriesModel x ≤ 1 / squareSeriesPartial x₁ N₂ := by
    unfold fSeriesModel reciprocalTrigammaSeries
    apply (div_le_div_iff₀ hS₂pos hS₂lo).2
    nlinarith [hS₂lo']
  have hS₂hiSq : (trigammaSeries x) ^ 2 ≤ (squareSeriesUpperAt x₀ N₂) ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hS₂hi') (by positivity : 0 ≤ squareSeriesUpperAt x₀ N₂ + trigammaSeries x)
    nlinarith [hprod]
  have hS₂loSq : (squareSeriesPartial x₁ N₂) ^ 2 ≤ (trigammaSeries x) ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hS₂lo') (by positivity : 0 ≤ trigammaSeries x + squareSeriesPartial x₁ N₂)
    nlinarith [hprod]
  have hphiLo :
      2 * cubeSeriesPartial x₁ N₃ / (squareSeriesUpperAt x₀ N₂) ^ 2 ≤
        phiSeriesModel x := by
    unfold phiSeriesModel
    apply (div_le_div_iff₀ (sq_pos_of_pos hS₂hi) (sq_pos_of_pos hS₂pos)).2
    have hnum : 2 * cubeSeriesPartial x₁ N₃ ≤ 2 * reciprocalCubeSeries x := by
      nlinarith [hS₃lo']
    calc
      (2 * cubeSeriesPartial x₁ N₃) * (trigammaSeries x) ^ 2 ≤
          (2 * reciprocalCubeSeries x) * (trigammaSeries x) ^ 2 :=
        mul_le_mul_of_nonneg_right hnum (sq_nonneg (trigammaSeries x))
      _ ≤ (2 * reciprocalCubeSeries x) * (squareSeriesUpperAt x₀ N₂) ^ 2 :=
        mul_le_mul_of_nonneg_left hS₂hiSq (by positivity)
  have hphiHi :
      phiSeriesModel x ≤
        2 * cubeSeriesUpperAt x₀ N₃ / (squareSeriesPartial x₁ N₂) ^ 2 := by
    unfold phiSeriesModel
    apply (div_le_div_iff₀ (sq_pos_of_pos hS₂pos) (sq_pos_of_pos hS₂lo)).2
    have hnum : 2 * reciprocalCubeSeries x ≤ 2 * cubeSeriesUpperAt x₀ N₃ := by
      nlinarith [hS₃hi']
    calc
      (2 * reciprocalCubeSeries x) * (squareSeriesPartial x₁ N₂) ^ 2 ≤
          (2 * cubeSeriesUpperAt x₀ N₃) * (squareSeriesPartial x₁ N₂) ^ 2 :=
        mul_le_mul_of_nonneg_right hnum (sq_nonneg (squareSeriesPartial x₁ N₂))
      _ ≤ (2 * cubeSeriesUpperAt x₀ N₃) * (trigammaSeries x) ^ 2 :=
        mul_le_mul_of_nonneg_left hS₂loSq (by positivity)
  exact ⟨hS₂lo', hS₂hi', hS₃lo', hS₃hi', hfLo, hfHi, hphiLo, hphiHi⟩


/-- Same interval enclosure with sharp signed Euler--Maclaurin tail bounds. -/
/--
A simultaneous enclosure for S₂, S₃, `f=1/S₂`, and `φ=2 S₃/S₂²` on a
positive interval.  The four endpoint approximations are finite rational sums
when the endpoints are rational and the truncation lengths are natural numbers.
This is a proof-producing alternative to relying on floating-point endpoint
samples; callers still have to choose truncations whose resulting rational
corner margin is positive.
-/
theorem series_model_EM_enclosure_on_interval
    {x₀ x x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁)
    (N₂ N₃ : ℕ) (hN₂ : 0 < N₂) (hN₃ : 0 < N₃) :
    squareSeriesEMLowerAt x₁ N₂ ≤ trigammaSeries x ∧
    trigammaSeries x ≤ squareSeriesEMUpperAt x₀ N₂ ∧
    cubeSeriesEMLowerAt x₁ N₃ ≤ reciprocalCubeSeries x ∧
    reciprocalCubeSeries x ≤ cubeSeriesEMUpperAt x₀ N₃ ∧
    1 / squareSeriesEMUpperAt x₀ N₂ ≤ fSeriesModel x ∧
    fSeriesModel x ≤ 1 / squareSeriesEMLowerAt x₁ N₂ ∧
    2 * cubeSeriesEMLowerAt x₁ N₃ / (squareSeriesEMUpperAt x₀ N₂) ^ 2 ≤
      phiSeriesModel x ∧
    phiSeriesModel x ≤
      2 * cubeSeriesEMUpperAt x₀ N₃ / (squareSeriesEMLowerAt x₁ N₂) ^ 2 := by
  have hx : 0 < x := lt_of_lt_of_le hx₀ hx₀x
  have hS₂ := trigammaSeries_EM_enclosure_on_interval hx₀ hx₀x hxx₁ N₂ hN₂
  have hS₃ := reciprocalCubeSeries_EM_enclosure_on_interval hx₀ hx₀x hxx₁ N₃ hN₃
  have hS₂lo : 0 < squareSeriesEMLowerAt x₁ N₂ :=
    squareSeriesEMLowerAt_pos (lt_of_lt_of_le hx₀ (le_trans hx₀x hxx₁)) N₂ hN₂
  have hS₂hi : 0 < squareSeriesEMUpperAt x₀ N₂ :=
    squareSeriesEMUpperAt_pos hx₀ N₂ hN₂
  have hS₃lo : 0 < cubeSeriesEMLowerAt x₁ N₃ :=
    cubeSeriesEMLowerAt_pos (lt_of_lt_of_le hx₀ (le_trans hx₀x hxx₁)) N₃ hN₃
  have hS₃hi : 0 < cubeSeriesEMUpperAt x₀ N₃ :=
    cubeSeriesEMUpperAt_pos hx₀ N₃ hN₃
  have hS₂pos : 0 < trigammaSeries x := trigammaSeries_pos hx
  have hS₃pos : 0 < reciprocalCubeSeries x := reciprocalCubeSeries_pos_model hx
  have hS₂lo' : squareSeriesEMLowerAt x₁ N₂ ≤ trigammaSeries x := by
    simpa using hS₂.1
  have hS₂hi' : trigammaSeries x ≤ squareSeriesEMUpperAt x₀ N₂ := by
    simpa using hS₂.2
  have hS₃lo' : cubeSeriesEMLowerAt x₁ N₃ ≤ reciprocalCubeSeries x := by
    simpa using hS₃.1
  have hS₃hi' : reciprocalCubeSeries x ≤ cubeSeriesEMUpperAt x₀ N₃ := by
    simpa using hS₃.2
  have hfLo : 1 / squareSeriesEMUpperAt x₀ N₂ ≤ fSeriesModel x := by
    unfold fSeriesModel reciprocalTrigammaSeries
    apply (div_le_div_iff₀ hS₂hi hS₂pos).2
    nlinarith [hS₂hi']
  have hfHi : fSeriesModel x ≤ 1 / squareSeriesEMLowerAt x₁ N₂ := by
    unfold fSeriesModel reciprocalTrigammaSeries
    apply (div_le_div_iff₀ hS₂pos hS₂lo).2
    nlinarith [hS₂lo']
  have hS₂hiSq : (trigammaSeries x) ^ 2 ≤ (squareSeriesEMUpperAt x₀ N₂) ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hS₂hi') (by positivity : 0 ≤ squareSeriesEMUpperAt x₀ N₂ + trigammaSeries x)
    nlinarith [hprod]
  have hS₂loSq : (squareSeriesEMLowerAt x₁ N₂) ^ 2 ≤ (trigammaSeries x) ^ 2 := by
    have hprod := mul_nonneg (sub_nonneg.mpr hS₂lo') (by positivity : 0 ≤ trigammaSeries x + squareSeriesEMLowerAt x₁ N₂)
    nlinarith [hprod]
  have hphiLo :
      2 * cubeSeriesEMLowerAt x₁ N₃ / (squareSeriesEMUpperAt x₀ N₂) ^ 2 ≤
        phiSeriesModel x := by
    unfold phiSeriesModel
    apply (div_le_div_iff₀ (sq_pos_of_pos hS₂hi) (sq_pos_of_pos hS₂pos)).2
    have hnum : 2 * cubeSeriesEMLowerAt x₁ N₃ ≤ 2 * reciprocalCubeSeries x := by
      nlinarith [hS₃lo']
    calc
      (2 * cubeSeriesEMLowerAt x₁ N₃) * (trigammaSeries x) ^ 2 ≤
          (2 * reciprocalCubeSeries x) * (trigammaSeries x) ^ 2 :=
        mul_le_mul_of_nonneg_right hnum (sq_nonneg (trigammaSeries x))
      _ ≤ (2 * reciprocalCubeSeries x) * (squareSeriesEMUpperAt x₀ N₂) ^ 2 :=
        mul_le_mul_of_nonneg_left hS₂hiSq (by positivity)
  have hphiHi :
      phiSeriesModel x ≤
        2 * cubeSeriesEMUpperAt x₀ N₃ / (squareSeriesEMLowerAt x₁ N₂) ^ 2 := by
    unfold phiSeriesModel
    apply (div_le_div_iff₀ (sq_pos_of_pos hS₂pos) (sq_pos_of_pos hS₂lo)).2
    have hnum : 2 * reciprocalCubeSeries x ≤ 2 * cubeSeriesEMUpperAt x₀ N₃ := by
      nlinarith [hS₃hi']
    calc
      (2 * reciprocalCubeSeries x) * (squareSeriesEMLowerAt x₁ N₂) ^ 2 ≤
          (2 * cubeSeriesEMUpperAt x₀ N₃) * (squareSeriesEMLowerAt x₁ N₂) ^ 2 :=
        mul_le_mul_of_nonneg_right hnum (sq_nonneg (squareSeriesEMLowerAt x₁ N₂))
      _ ≤ (2 * cubeSeriesEMUpperAt x₀ N₃) * (trigammaSeries x) ^ 2 :=
        mul_le_mul_of_nonneg_left hS₂loSq (by positivity)
  exact ⟨hS₂lo', hS₂hi', hS₃lo', hS₃hi', hfLo, hfHi, hphiLo, hphiHi⟩


/-- Strict positivity of the sharp signed-tail lower enclosure for S₄. -/
theorem fourthSeriesEMLowerAt_pos {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    0 < fourthSeriesEMLowerAt x N := by
  unfold fourthSeriesEMLowerAt fourthSeriesPartial
  have hNcast : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN))
  have htail : 1 ≤ x + (N : ℝ) := by linarith
  have hmain := fourthEMMain_pos htail
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, reciprocalFourthTerm x k := by
    apply Finset.sum_nonneg
    intro k hk
    unfold reciprocalFourthTerm
    positivity
  linarith

/-- Strict positivity of the sharp signed-tail upper enclosure for S₄. -/
theorem fourthSeriesEMUpperAt_pos {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    0 < fourthSeriesEMUpperAt x N := by
  unfold fourthSeriesEMUpperAt
  have hlo := fourthSeriesEMLowerAt_pos hx N hN
  have hbound : 0 ≤ fourthEMBound (x + (N : ℝ)) := by positivity
  linarith

/-- The reciprocal-fourth-power series decreases on the positive half-line. -/
theorem reciprocalFourthSeries_antitone
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    reciprocalFourthSeries v ≤ reciprocalFourthSeries u := by
  unfold reciprocalFourthSeries
  exact Summable.tsum_le_tsum
    (fun k => reciprocalFourthTerm_antitone hu huv k)
    (summable_reciprocalFourthTerm (lt_of_lt_of_le hu huv))
    (summable_reciprocalFourthTerm hu)

/-- Two-sided sharp enclosure for S₄ across a positive interval. -/
theorem reciprocalFourthSeries_EM_enclosure_on_interval
    {x₀ x x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁)
    (N : ℕ) (hN : 0 < N) :
    fourthSeriesEMLowerAt x₁ N ≤ reciprocalFourthSeries x ∧
      reciprocalFourthSeries x ≤ fourthSeriesEMUpperAt x₀ N := by
  have hx : 0 < x := lt_of_lt_of_le hx₀ hx₀x
  have hx1 : 0 < x₁ := lt_of_lt_of_le hx hxx₁
  have hNcast : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN))
  have hlowerPoint := reciprocalFourthSeries_partial_EM_enclosure hx1 N hN
  have hmonoLower := reciprocalFourthSeries_antitone hx hxx₁
  have hshift : reciprocalFourthSeries (x + (N : ℝ)) =
      ∑' k : ℕ, reciprocalFourthTerm x (N + k) := by
    unfold reciprocalFourthSeries
    apply tsum_congr
    intro k
    simp [reciprocalFourthTerm, Nat.cast_add, add_assoc, add_left_comm, add_comm]
  have hsplit :
      (∑ k ∈ Finset.range N, reciprocalFourthTerm x k) +
        reciprocalFourthSeries (x + (N : ℝ)) = reciprocalFourthSeries x := by
    rw [← hshift]
    exact reciprocalFourthSeries_eq_partial_add_tail hx N
  have hpartialCmp :
      (∑ k ∈ Finset.range N, reciprocalFourthTerm x k) ≤
        ∑ k ∈ Finset.range N, reciprocalFourthTerm x₀ k := by
    apply Finset.sum_le_sum
    intro k hk
    exact reciprocalFourthTerm_antitone hx₀ hx₀x k
  have htailMono : reciprocalFourthSeries (x + (N : ℝ)) ≤
      reciprocalFourthSeries (x₀ + (N : ℝ)) := by
    apply reciprocalFourthSeries_antitone
    · positivity
    · linarith
  have htailArg : 1 ≤ x₀ + (N : ℝ) := by linarith
  have htail := reciprocalFourthSeries_EM_enclosure htailArg
  constructor
  · dsimp [fourthSeriesEMLowerAt, fourthSeriesPartial] at hlowerPoint ⊢
    exact le_trans hlowerPoint.1 hmonoLower
  · calc
      reciprocalFourthSeries x =
          (∑ k ∈ Finset.range N, reciprocalFourthTerm x k) +
            reciprocalFourthSeries (x + (N : ℝ)) := hsplit.symm
      _ ≤ (∑ k ∈ Finset.range N, reciprocalFourthTerm x₀ k) +
            reciprocalFourthSeries (x₀ + (N : ℝ)) := add_le_add hpartialCmp htailMono
      _ ≤ (∑ k ∈ Finset.range N, reciprocalFourthTerm x₀ k) +
            fourthEMMain (x₀ + (N : ℝ)) + fourthEMBound (x₀ + (N : ℝ)) := by
        linarith [htail.2]

/-- Elementary global tail bound for S₂: after the zeroth term the total is < 2. -/
theorem trigammaSeries_le_inv_sq_add_two {x : ℝ} (hx : 0 < x) :
    trigammaSeries x ≤ 1 / x ^ 2 + 2 := by
  have hdecomp := trigammaSeries_eq_partial_add_tail hx 2
  have hshift : trigammaSeries (x + 2) =
      ∑' k : ℕ, reciprocalSquareTerm x (2 + k) := by
    unfold trigammaSeries
    apply tsum_congr
    intro k
    simp [reciprocalSquareTerm, Nat.cast_add, add_assoc, add_left_comm, add_comm]
  rw [← hshift] at hdecomp
  have hpartial :
      (∑ k ∈ Finset.range 2, reciprocalSquareTerm x k) =
        1 / x ^ 2 + 1 / (x + 1) ^ 2 := by
    norm_num [reciprocalSquareTerm]
  have hfirst : reciprocalSquareTerm x 1 ≤ 1 := by
    unfold reciprocalSquareTerm
    apply (div_le_iff₀ (by positivity : 0 < (x + 1) ^ 2)).2
    nlinarith [hx]
  have hmono : trigammaSeries (x + 2) ≤ trigammaSeries 2 := by
    apply trigammaSeries_antitone (by norm_num : (0 : ℝ) < 2)
    linarith
  have hEM := trigammaSeries_EM_enclosure (x := 2) (by norm_num : (1 : ℝ) ≤ 2)
  have hEMnum : squareEMMain 2 + squareEMBound 2 < 1 := by
    norm_num [squareEMMain, squareEMBound]
  have htail : trigammaSeries (x + 2) < 1 :=
    lt_of_le_of_lt (le_trans hmono hEM.2) hEMnum
  calc
    trigammaSeries x =
        (∑ k ∈ Finset.range 2, reciprocalSquareTerm x k) +
          trigammaSeries (x + 2) := hdecomp.symm
    _ = (1 / x ^ 2 + 1 / (x + 1) ^ 2) + trigammaSeries (x + 2) := by rw [hpartial]
    _ ≤ 1 / x ^ 2 + 1 + 1 := by nlinarith [hfirst, htail.le]
    _ = 1 / x ^ 2 + 2 := by ring

/-- Elementary global tail bound for S₄: after the zeroth term the total is < 2. -/
theorem reciprocalFourthSeries_le_inv_fourth_add_two {x : ℝ} (hx : 0 < x) :
    reciprocalFourthSeries x ≤ 1 / x ^ 4 + 2 := by
  have hdecomp := reciprocalFourthSeries_eq_partial_add_tail hx 2
  have hshift : reciprocalFourthSeries (x + 2) =
      ∑' k : ℕ, reciprocalFourthTerm x (2 + k) := by
    unfold reciprocalFourthSeries
    apply tsum_congr
    intro k
    simp [reciprocalFourthTerm, Nat.cast_add, add_assoc, add_left_comm, add_comm]
  rw [← hshift] at hdecomp
  have hpartial :
      (∑ k ∈ Finset.range 2, reciprocalFourthTerm x k) =
        1 / x ^ 4 + 1 / (x + 1) ^ 4 := by
    norm_num [reciprocalFourthTerm]
  have hfirst : reciprocalFourthTerm x 1 ≤ 1 := by
    unfold reciprocalFourthTerm
    apply (div_le_iff₀ (by positivity : 0 < (x + 1) ^ 4)).2
    nlinarith [hx]
  have hmono : reciprocalFourthSeries (x + 2) ≤ reciprocalFourthSeries 2 := by
    apply reciprocalFourthSeries_antitone (by norm_num : (0 : ℝ) < 2)
    linarith
  have hEM := reciprocalFourthSeries_EM_enclosure (x := 2) (by norm_num : (1 : ℝ) ≤ 2)
  have hEMnum : fourthEMMain 2 + fourthEMBound 2 < 1 := by
    norm_num [fourthEMMain, fourthEMBound]
  have htail : reciprocalFourthSeries (x + 2) < 1 :=
    lt_of_le_of_lt (le_trans hmono hEM.2) hEMnum
  calc
    reciprocalFourthSeries x =
        (∑ k ∈ Finset.range 2, reciprocalFourthTerm x k) +
          reciprocalFourthSeries (x + 2) := hdecomp.symm
    _ = (1 / x ^ 4 + 1 / (x + 1) ^ 4) + reciprocalFourthSeries (x + 2) := by rw [hpartial]
    _ ≤ 1 / x ^ 4 + 1 + 1 := by nlinarith [hfirst, htail.le]
    _ = 1 / x ^ 4 + 2 := by ring

/-- The reciprocal-power derivative numerator used to prove `φ' > 0`. -/
def phiPrimeLargePolynomial (x : ℝ) : ℝ :=
  105 * x ^ 10 + 315 * x ^ 9 + 357 * x ^ 8 - 42 * x ^ 7 -
    933 * x ^ 6 - 465 * x ^ 5 - 156 * x ^ 4 + 43 * x ^ 2 - 20

/-- For x≥2 the exact polynomial arising from signed tail bounds is positive. -/
theorem phiPrimeLargePolynomial_pos {x : ℝ} (hx : 2 ≤ x) :
    0 < phiPrimeLargePolynomial x := by
  let y : ℝ := x - 2
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hxrep : x = y + 2 := by dsimp [y]; ring
  have hexpand :
      105 * (y + 2) ^ 10 + 315 * (y + 2) ^ 9 + 357 * (y + 2) ^ 8 -
        42 * (y + 2) ^ 7 - 933 * (y + 2) ^ 6 - 465 * (y + 2) ^ 5 -
        156 * (y + 2) ^ 4 + 43 * (y + 2) ^ 2 - 20 =
      105 * y ^ 10 + 2415 * y ^ 9 + 24927 * y ^ 8 + 151830 * y ^ 7 +
        602943 * y ^ 6 + 1626507 * y ^ 5 + 3008574 * y ^ 4 +
        3753336 * y ^ 3 + 3007819 * y ^ 2 + 1388956 * y + 277880 := by ring
  unfold phiPrimeLargePolynomial
  rw [hxrep, hexpand]
  positivity

/-- The large-x signed-tail lower expression is exactly a rational polynomial. -/
def phiPrimeAsymptoticLower (x : ℝ) : ℝ :=
  8 * (cubeEMMain x) ^ 2 -
    6 * (squareEMMain x + squareEMBound x) *
      (fourthEMMain x + fourthEMBound x)

theorem phiPrimeAsymptoticLower_eq_polynomial {x : ℝ} (hx : 0 < x) :
    phiPrimeAsymptoticLower x = phiPrimeLargePolynomial x / (630 * x ^ 16) := by
  unfold phiPrimeAsymptoticLower phiPrimeLargePolynomial
    cubeEMMain squareEMMain squareEMBound fourthEMMain fourthEMBound
  field_simp [ne_of_gt hx]
  <;> ring

theorem phiPrimeAsymptoticLower_pos {x : ℝ} (hx : 2 ≤ x) :
    0 < phiPrimeAsymptoticLower x := by
  have hxpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  rw [phiPrimeAsymptoticLower_eq_polynomial hxpos]
  exact div_pos (phiPrimeLargePolynomial_pos hx)
    (mul_pos (by norm_num) (pow_pos hxpos 16))

/-- For x≥2, the signed Euler--Maclaurin lower bounds prove `φ'(x)>0`. -/
theorem phiPrimeSeriesModel_pos_large {x : ℝ} (hx : 2 ≤ x) :
    0 < phiPrimeSeriesModel x := by
  have hx1 : 1 ≤ x := by linarith
  have h₂ := trigammaSeries_EM_enclosure hx1
  have h₃ := reciprocalCubeSeries_EM_enclosure hx1
  have h₄ := reciprocalFourthSeries_EM_enclosure hx1
  have hS₂pos : 0 < trigammaSeries x := trigammaSeries_pos (lt_of_lt_of_le (by norm_num) hx)
  have hS₃pos : 0 < reciprocalCubeSeries x := reciprocalCubeSeries_pos_model (lt_of_lt_of_le (by norm_num) hx)
  have hS₄pos : 0 < reciprocalFourthSeries x := by
    unfold reciprocalFourthSeries
    have hterm : 0 < reciprocalFourthTerm x 0 := by unfold reciprocalFourthTerm; positivity
    have hle := (summable_reciprocalFourthTerm (lt_of_lt_of_le (by norm_num) hx)).sum_le_tsum
      ({0} : Finset ℕ) (by intro k hk; unfold reciprocalFourthTerm; positivity)
    exact lt_of_lt_of_le hterm (by simpa [reciprocalFourthSeries] using hle)
  have hS₃loPos : 0 < cubeEMMain x := cubeEMMain_pos hx1
  have hS₂up : trigammaSeries x ≤ squareEMMain x + squareEMBound x := h₂.2
  have hS₃lo : cubeEMMain x ≤ reciprocalCubeSeries x := h₃.1
  have hS₄up : reciprocalFourthSeries x ≤ fourthEMMain x + fourthEMBound x := h₄.2
  have hS₃sq : (cubeEMMain x) ^ 2 ≤ (reciprocalCubeSeries x) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hS₃lo)
      (by positivity : 0 ≤ cubeEMMain x + reciprocalCubeSeries x)]
  have hprod1 : trigammaSeries x * reciprocalFourthSeries x ≤
      (squareEMMain x + squareEMBound x) * reciprocalFourthSeries x :=
    mul_le_mul_of_nonneg_right hS₂up (le_of_lt hS₄pos)
  have hUpos : 0 < squareEMMain x + squareEMBound x := by
    have hm := squareEMMain_pos hx1
    have hb : 0 ≤ squareEMBound x := by positivity
    linarith
  have hprod2 : (squareEMMain x + squareEMBound x) * reciprocalFourthSeries x ≤
      (squareEMMain x + squareEMBound x) * (fourthEMMain x + fourthEMBound x) :=
    mul_le_mul_of_nonneg_left hS₄up (le_of_lt hUpos)
  have hprod : trigammaSeries x * reciprocalFourthSeries x ≤
      (squareEMMain x + squareEMBound x) * (fourthEMMain x + fourthEMBound x) := le_trans hprod1 hprod2
  have hnum : 0 < 8 * (reciprocalCubeSeries x) ^ 2 -
      6 * trigammaSeries x * reciprocalFourthSeries x := by
    have hmargin := phiPrimeAsymptoticLower_pos hx
    have heq := phiPrimeAsymptoticLower_eq_polynomial (lt_of_lt_of_le (by norm_num) hx)
    unfold phiPrimeAsymptoticLower at hmargin
    nlinarith [hmargin, hS₃sq, hprod]
  have hEq : phiPrimeSeriesModel x =
      (8 * (reciprocalCubeSeries x) ^ 2 -
        6 * trigammaSeries x * reciprocalFourthSeries x) /
          (trigammaSeries x) ^ 3 := by
    unfold phiPrimeSeriesModel
    field_simp [ne_of_gt hS₂pos]
    <;> ring
  rw [hEq]
  exact div_pos hnum (pow_pos hS₂pos 3)

/-- For x≤1/20, elementary finite-head/tail comparisons prove `φ'(x)>0`. -/
theorem phiPrimeSeriesModel_pos_small {x : ℝ} (hx : 0 < x) (hsmall : x ≤ 1 / 20) :
    0 < phiPrimeSeriesModel x := by
  have hS₂ := trigammaSeries_le_inv_sq_add_two hx
  have hS₄ := reciprocalFourthSeries_le_inv_fourth_add_two hx
  have hS₃lo : 1 / x ^ 3 ≤ reciprocalCubeSeries x := by
    have h := reciprocalCube_partial_le_series hx 1
    simpa [reciprocalCubeTerm] using h
  have hS₂pos : 0 < trigammaSeries x := trigammaSeries_pos hx
  have hS₃pos : 0 < reciprocalCubeSeries x := reciprocalCubeSeries_pos_model hx
  have hS₄pos : 0 < reciprocalFourthSeries x := by
    unfold reciprocalFourthSeries
    have hterm : 0 < reciprocalFourthTerm x 0 := by unfold reciprocalFourthTerm; positivity
    have hle := (summable_reciprocalFourthTerm hx).sum_le_tsum
      ({0} : Finset ℕ) (by intro k hk; unfold reciprocalFourthTerm; positivity)
    exact lt_of_lt_of_le hterm (by simpa [reciprocalFourthSeries] using hle)
  have hS₃sq : (1 / x ^ 3) ^ 2 ≤ (reciprocalCubeSeries x) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hS₃lo)
      (by positivity : 0 ≤ 1 / x ^ 3 + reciprocalCubeSeries x)]
  have hprod : trigammaSeries x * reciprocalFourthSeries x ≤
      (1 / x ^ 2 + 2) * (1 / x ^ 4 + 2) := by
    have hprod1 : trigammaSeries x * reciprocalFourthSeries x ≤
        (1 / x ^ 2 + 2) * reciprocalFourthSeries x :=
      mul_le_mul_of_nonneg_right hS₂ (le_of_lt hS₄pos)
    have hprod2 : (1 / x ^ 2 + 2) * reciprocalFourthSeries x ≤
        (1 / x ^ 2 + 2) * (1 / x ^ 4 + 2) :=
      mul_le_mul_of_nonneg_left hS₄ (by positivity)
    exact le_trans hprod1 hprod2
  have hpoly : 0 < 2 - 12 * x ^ 2 - 12 * x ^ 4 - 24 * x ^ 6 := by
    have hx2 : x ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by nlinarith
    have hx4 : x ^ 4 ≤ (1 / 20 : ℝ) ^ 4 := by
      have hmul := mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx2)
      nlinarith [hmul]
    have hx6 : x ^ 6 ≤ (1 / 20 : ℝ) ^ 6 := by
      have hmul := mul_le_mul hx4 hx2 (sq_nonneg x) (by positivity)
      nlinarith [hmul]
    norm_num at hx2 hx4 hx6
    nlinarith
  have hsimple :
      0 < 8 * (1 / x ^ 3) ^ 2 - 6 * (1 / x ^ 2 + 2) * (1 / x ^ 4 + 2) := by
    have hx6pos : 0 < x ^ 6 := pow_pos hx 6
    have heq :
        8 * (1 / x ^ 3) ^ 2 - 6 * (1 / x ^ 2 + 2) * (1 / x ^ 4 + 2) =
          (2 - 12 * x ^ 2 - 12 * x ^ 4 - 24 * x ^ 6) / x ^ 6 := by
      field_simp [ne_of_gt hx]
      <;> ring
    rw [heq]
    exact div_pos hpoly hx6pos
  have hnum : 0 < 8 * (reciprocalCubeSeries x) ^ 2 -
      6 * trigammaSeries x * reciprocalFourthSeries x := by
    nlinarith [hS₃sq, hprod, hsimple]
  have hEq : phiPrimeSeriesModel x =
      (8 * (reciprocalCubeSeries x) ^ 2 -
        6 * trigammaSeries x * reciprocalFourthSeries x) /
          (trigammaSeries x) ^ 3 := by
    unfold phiPrimeSeriesModel
    field_simp [ne_of_gt hS₂pos]
    <;> ring
  rw [hEq]
  exact div_pos hnum (pow_pos hS₂pos 3)

/-- Lower bound for the numerator of `φ'` on an interval using S₂,S₃,S₄ enclosures. -/
def phiPrimeNumeratorEMLower (x₀ x₁ : ℝ) (N₂ N₃ N₄ : ℕ) : ℝ :=
  8 * (cubeSeriesEMLowerAt x₁ N₃) ^ 2 -
    6 * squareSeriesEMUpperAt x₀ N₂ * fourthSeriesEMUpperAt x₀ N₄

/-- The EM lower expression really bounds `8 S₃² - 6 S₂ S₄` below. -/
theorem phiPrimeNumeratorEMLower_le
    {x₀ x x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁)
    (N₂ N₃ N₄ : ℕ) (hN₂ : 0 < N₂) (hN₃ : 0 < N₃) (hN₄ : 0 < N₄) :
    phiPrimeNumeratorEMLower x₀ x₁ N₂ N₃ N₄ ≤
      8 * (reciprocalCubeSeries x) ^ 2 -
        6 * trigammaSeries x * reciprocalFourthSeries x := by
  have h₂ := trigammaSeries_EM_enclosure_on_interval hx₀ hx₀x hxx₁ N₂ hN₂
  have h₃ := reciprocalCubeSeries_EM_enclosure_on_interval hx₀ hx₀x hxx₁ N₃ hN₃
  have h₄ := reciprocalFourthSeries_EM_enclosure_on_interval hx₀ hx₀x hxx₁ N₄ hN₄
  have hS₂up : trigammaSeries x ≤ squareSeriesEMUpperAt x₀ N₂ := h₂.2
  have hS₃lo : cubeSeriesEMLowerAt x₁ N₃ ≤ reciprocalCubeSeries x := h₃.1
  have hS₄up : reciprocalFourthSeries x ≤ fourthSeriesEMUpperAt x₀ N₄ := h₄.2
  have hS₂pos : 0 < trigammaSeries x := trigammaSeries_pos (lt_of_lt_of_le hx₀ hx₀x)
  have hS₃loPos : 0 < cubeSeriesEMLowerAt x₁ N₃ :=
    cubeSeriesEMLowerAt_pos (lt_of_lt_of_le hx₀ (le_trans hx₀x hxx₁)) N₃ hN₃
  have hS₃ : 0 < reciprocalCubeSeries x := reciprocalCubeSeries_pos_model (lt_of_lt_of_le hx₀ hx₀x)
  have hS₄ : 0 < reciprocalFourthSeries x := by
    unfold reciprocalFourthSeries
    have hterm : 0 < reciprocalFourthTerm x 0 := by
      unfold reciprocalFourthTerm
      positivity
    have hle := (summable_reciprocalFourthTerm (lt_of_lt_of_le hx₀ hx₀x)).sum_le_tsum
      ({0} : Finset ℕ) (by intro k hk; unfold reciprocalFourthTerm; positivity)
    have hsum : reciprocalFourthTerm x 0 ≤ reciprocalFourthSeries x := by simpa using hle
    exact lt_of_lt_of_le hterm hsum
  have hS₂upperPos : 0 < squareSeriesEMUpperAt x₀ N₂ := squareSeriesEMUpperAt_pos hx₀ N₂ hN₂
  have hS₄upperPos : 0 < fourthSeriesEMUpperAt x₀ N₄ :=
    fourthSeriesEMUpperAt_pos hx₀ N₄ hN₄
  have hS₃sq : (cubeSeriesEMLowerAt x₁ N₃) ^ 2 ≤ (reciprocalCubeSeries x) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hS₃lo) (by positivity : 0 ≤ cubeSeriesEMLowerAt x₁ N₃ + reciprocalCubeSeries x)]
  have hprod1 : trigammaSeries x * reciprocalFourthSeries x ≤
      squareSeriesEMUpperAt x₀ N₂ * reciprocalFourthSeries x :=
    mul_le_mul_of_nonneg_right hS₂up (le_of_lt hS₄)
  have hprod2 : squareSeriesEMUpperAt x₀ N₂ * reciprocalFourthSeries x ≤
      squareSeriesEMUpperAt x₀ N₂ * fourthSeriesEMUpperAt x₀ N₄ :=
    mul_le_mul_of_nonneg_left hS₄up (le_of_lt hS₂upperPos)
  have hprod : trigammaSeries x * reciprocalFourthSeries x ≤
      squareSeriesEMUpperAt x₀ N₂ * fourthSeriesEMUpperAt x₀ N₄ := le_trans hprod1 hprod2
  unfold phiPrimeNumeratorEMLower
  nlinarith [hS₃sq, hprod]

/-- The derivative model `φ'` is positive wherever its exact EM numerator margin is positive. -/
theorem phiPrimeSeriesModel_pos_of_EM_margin
    {x₀ x x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁)
    (N₂ N₃ N₄ : ℕ) (hN₂ : 0 < N₂) (hN₃ : 0 < N₃) (hN₄ : 0 < N₄)
    (hmargin : 0 < phiPrimeNumeratorEMLower x₀ x₁ N₂ N₃ N₄) :
    0 < phiPrimeSeriesModel x := by
  have hnum := phiPrimeNumeratorEMLower_le hx₀ hx₀x hxx₁ N₂ N₃ N₄ hN₂ hN₃ hN₄
  have hN : 0 < 8 * (reciprocalCubeSeries x) ^ 2 -
      6 * trigammaSeries x * reciprocalFourthSeries x := lt_of_lt_of_le hmargin hnum
  have hS₂ : 0 < trigammaSeries x := trigammaSeries_pos (lt_of_lt_of_le hx₀ hx₀x)
  have hEq : phiPrimeSeriesModel x =
      (8 * (reciprocalCubeSeries x) ^ 2 -
        6 * trigammaSeries x * reciprocalFourthSeries x) /
          (trigammaSeries x) ^ 3 := by
    unfold phiPrimeSeriesModel
    field_simp [ne_of_gt hS₂]
    <;> ring
  rw [hEq]
  exact div_pos hN (pow_pos hS₂ 3)

end BetaCurvature

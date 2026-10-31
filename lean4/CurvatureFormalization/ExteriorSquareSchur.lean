import CurvatureFormalization.SchurScalar

/-!
# Concrete two distinguished coordinates in the exterior-square Schur reduction

This module instantiates the finite-sum Schur estimate with the denominators
`2*A - d₁*dⱼ` and `2*A - d₂*dⱼ` that occur after the (1,2) exterior-square
coordinate is isolated.  The remaining nonnegative coordinates are kept as an
explicit remainder.  No special-function estimate is hidden in this file.
-/

namespace CurvatureFormalization

/-- The bare diagonal coefficient for a pair involving a distinguished index. -/
def exteriorTailWeight (A d : ℝ) (dTail : ι → ℝ) (i : ι) : ℝ :=
  2 * A - d * dTail i

/-- The Schur denominator sum `Σ pⱼ²/(2A-d*dⱼ)`. -/
def exteriorTailQ (s : Finset ι) (eta coeff : ι → ℝ) : ℝ :=
  ∑ i ∈ s, coeff i ^ 2 / eta i

/-- The diagonal quadratic contribution of one nuisance-coordinate block. -/
def exteriorTailMass (s : Finset ι) (eta z : ι → ℝ) : ℝ :=
  ∑ i ∈ s, eta i * z i ^ 2

/-- The rank-one linear contribution of one nuisance-coordinate block. -/
def exteriorTailLinear (s : Finset ι) (coeff z : ι → ℝ) : ℝ :=
  ∑ i ∈ s, coeff i * z i


/--
Finite superadditivity: if `f` is superadditive on nonnegative arguments and
vanishes at zero, then the sum of its values is at most its value at the sum.
This is the exact finite combinatorial step used for `Σ f(αⱼ) ≤ f(Σ αⱼ)`.
-/
theorem finite_sum_le_function_of_superadditive
    {ι : Type*} (s : Finset ι) (f : ℝ → ℝ) (x : ι → ℝ)
    (hf0 : f 0 = 0)
    (hsuper : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f u + f v ≤ f (u + v))
    (hx : ∀ i ∈ s, 0 ≤ x i) :
    (∑ i ∈ s, f (x i)) ≤ f (∑ i ∈ s, x i) := by
  classical
  revert hx
  induction s using Finset.induction_on with
  | empty =>
      intro hx
      simp [hf0]
  | @insert a s ha ih =>
      intro hx
      have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
      have hxrest : ∀ i ∈ s, 0 ≤ x i := by
        intro i hi
        exact hx i (Finset.mem_insert_of_mem hi)
      have hxsum : 0 ≤ ∑ i ∈ s, x i := by
        apply Finset.sum_nonneg
        intro i hi
        exact hxrest i hi
      have ih' := ih hxrest
      calc
        (∑ i ∈ insert a s, f (x i)) = f (x a) + ∑ i ∈ s, f (x i) := by
          rw [Finset.sum_insert ha]
        _ ≤ f (x a) + f (∑ i ∈ s, x i) := add_le_add_left ih' _
        _ ≤ f (x a + ∑ i ∈ s, x i) := hsuper (x a) (∑ i ∈ s, x i) hxa hxsum
        _ = f (∑ i ∈ insert a s, x i) := by rw [Finset.sum_insert ha]

/-- The scalar coefficient left after eliminating the two nuisance blocks. -/
def exteriorPairSchurGap
    (A d₁ d₂ p₁ p₂ Q₁ Q₂ : ℝ) : ℝ :=
  2 * A - d₁ * d₂ + d₁ * p₂ ^ 2 / (A + d₁ * Q₁) +
    d₂ * p₁ ^ 2 / (A + d₂ * Q₂)

/--
The actual separated-coordinate quadratic expression from the exterior-square
identity, with all coordinates except the distinguished `(1,2)` coordinate
collected into two Schur blocks and a nonnegative remainder.
-/
def exteriorPairSchurForm
    (s : Finset ι) (A d₁ d₂ p₁ p₂ x : ℝ)
    (dTail coeff z₁ z₂ : ι → ℝ) (R : ℝ) : ℝ :=
  (2 * A - d₁ * d₂) * x ^ 2
    + (exteriorTailMass s (exteriorTailWeight A d₁ dTail) z₁
       + d₁ / A * (p₂ * x + exteriorTailLinear s coeff z₁) ^ 2)
    + (exteriorTailMass s (exteriorTailWeight A d₂ dTail) z₂
       + d₂ / A * (p₁ * x + exteriorTailLinear s coeff z₂) ^ 2)
    + R

/--
For positive weights, the sum of each coordinate's coefficient-square ratio
is positive, and the finite-sum Schur estimate lower-bounds each nuisance
block.  This theorem gives the concrete scalar coefficient `Sₙ` in the paper.
-/
theorem exterior_pair_schur_lower_bound
    {ι : Type*} (s : Finset ι)
    (A d₁ d₂ p₁ p₂ x : ℝ)
    (dTail coeff z₁ z₂ : ι → ℝ) (R : ℝ)
    (hA : 0 < A) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hη₁ : ∀ i ∈ s, 0 < exteriorTailWeight A d₁ dTail i)
    (hη₂ : ∀ i ∈ s, 0 < exteriorTailWeight A d₂ dTail i)
    (hR : 0 ≤ R) :
    exteriorPairSchurForm s A d₁ d₂ p₁ p₂ x dTail coeff z₁ z₂ R ≥
      exteriorPairSchurGap A d₁ d₂ p₁ p₂
        (exteriorTailQ s (exteriorTailWeight A d₁ dTail) coeff)
        (exteriorTailQ s (exteriorTailWeight A d₂ dTail) coeff) * x ^ 2 := by
  let η₁ := exteriorTailWeight A d₁ dTail
  let η₂ := exteriorTailWeight A d₂ dTail
  let Q₁ := exteriorTailQ s η₁ coeff
  let Q₂ := exteriorTailQ s η₂ coeff
  have hden₁ : 0 < A + d₁ * Q₁ := by
    have hQ₁nonneg : 0 ≤ Q₁ := by
      dsimp [Q₁, exteriorTailQ]
      apply Finset.sum_nonneg
      intro i hi
      exact div_nonneg (sq_nonneg (coeff i)) (le_of_lt (hη₁ i hi))
    positivity
  have hden₂ : 0 < A + d₂ * Q₂ := by
    have hQ₂nonneg : 0 ≤ Q₂ := by
      dsimp [Q₂, exteriorTailQ]
      apply Finset.sum_nonneg
      intro i hi
      exact div_nonneg (sq_nonneg (coeff i)) (le_of_lt (hη₂ i hi))
    positivity
  have hblock₁ := finite_sum_schur_lower_bound_nonneg_q s η₁ coeff z₁ hη₁ hA hd₁
  have hblock₂ := finite_sum_schur_lower_bound_nonneg_q s η₂ coeff z₂ hη₂ hA hd₂
  have hnormal₁ :
      d₁ * (p₂ * x) ^ 2 / (A + d₁ * Q₁) =
        (d₁ * p₂ ^ 2 / (A + d₁ * Q₁)) * x ^ 2 := by
    field_simp [ne_of_gt hden₁]
    <;> ring
  have hnormal₂ :
      d₂ * (p₁ * x) ^ 2 / (A + d₂ * Q₂) =
        (d₂ * p₁ ^ 2 / (A + d₂ * Q₂)) * x ^ 2 := by
    field_simp [ne_of_gt hden₂]
    <;> ring
  have hblock₁' :
      (d₁ * p₂ ^ 2 / (A + d₁ * Q₁)) * x ^ 2 ≤
        exteriorTailMass s η₁ z₁ +
          d₁ / A * (p₂ * x + exteriorTailLinear s coeff z₁) ^ 2 := by
    simpa [Q₁, η₁, exteriorTailQ, exteriorTailMass, exteriorTailLinear,
      exteriorTailWeight, hnormal₁] using hblock₁
  have hblock₂' :
      (d₂ * p₁ ^ 2 / (A + d₂ * Q₂)) * x ^ 2 ≤
        exteriorTailMass s η₂ z₂ +
          d₂ / A * (p₁ * x + exteriorTailLinear s coeff z₂) ^ 2 := by
    simpa [Q₂, η₂, exteriorTailQ, exteriorTailMass, exteriorTailLinear,
      exteriorTailWeight, hnormal₂] using hblock₂
  change
    (2 * A - d₁ * d₂) * x ^ 2
      + (exteriorTailMass s (exteriorTailWeight A d₁ dTail) z₁ +
          d₁ / A * (p₂ * x + exteriorTailLinear s coeff z₁) ^ 2)
      + (exteriorTailMass s (exteriorTailWeight A d₂ dTail) z₂ +
          d₂ / A * (p₁ * x + exteriorTailLinear s coeff z₂) ^ 2)
      + R ≥
    (2 * A - d₁ * d₂
      + d₁ * p₂ ^ 2 /
          (A + d₁ * exteriorTailQ s (exteriorTailWeight A d₁ dTail) coeff)
      + d₂ * p₁ ^ 2 /
          (A + d₂ * exteriorTailQ s (exteriorTailWeight A d₂ dTail) coeff)) * x ^ 2
  calc
    _ ≥ (2 * A - d₁ * d₂) * x ^ 2
        + (d₁ * p₂ ^ 2 / (A + d₁ * Q₁)) * x ^ 2
        + (d₂ * p₁ ^ 2 / (A + d₂ * Q₂)) * x ^ 2 := by
          dsimp [η₁, η₂, exteriorTailWeight] at hη₁ hη₂
          dsimp [η₁, η₂]
          linarith [hblock₁', hblock₂', hR]
    _ = (2 * A - d₁ * d₂
        + d₁ * p₂ ^ 2 /
            (A + d₁ * exteriorTailQ s (exteriorTailWeight A d₁ dTail) coeff)
        + d₂ * p₁ ^ 2 /
            (A + d₂ * exteriorTailQ s (exteriorTailWeight A d₂ dTail) coeff)) * x ^ 2 := by
          dsimp [Q₁, Q₂, η₁, exteriorTailQ, exteriorTailWeight]
          <;> ring

/--
A smaller Schur denominator gives a larger nonnegative correction term. This
is the monotonicity step used to replace `Qᵢ` by the aggregate upper bounds.
-/
theorem schurCorrection_antitone_in_Q
    {A d p q₁ q₂ : ℝ}
    (hA : 0 < A) (hd : 0 ≤ d) (hq : q₁ ≤ q₂)
    (hden₁ : 0 < A + d * q₁) (hden₂ : 0 < A + d * q₂) :
    d * p ^ 2 / (A + d * q₂) ≤ d * p ^ 2 / (A + d * q₁) := by
  have hnum : 0 ≤ d * p ^ 2 := mul_nonneg hd (sq_nonneg p)
  have hden : A + d * q₁ ≤ A + d * q₂ := by
    have hmul := mul_le_mul_of_nonneg_left hq hd
    linarith
  apply (div_le_div_iff₀ hden₂ hden₁).2
  exact mul_le_mul_of_nonneg_left hden hnum

/--
The Schur coefficient improves when each `Qᵢ` is replaced by a known upper
bound `Uᵢ`. This is the exact denominator-monotonicity implication used in
passing from `Sₙ` to the scalar `L` in equation (4.6).
-/
theorem exterior_pair_gap_ge_of_Q_upper_bounds
    {A d₁ d₂ p₁ p₂ Q₁ Q₂ U₁ U₂ : ℝ}
    (hA : 0 < A) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hQ₁ : Q₁ ≤ U₁) (hQ₂ : Q₂ ≤ U₂)
    (hden₁ : 0 < A + d₁ * Q₁) (hden₂ : 0 < A + d₁ * U₁)
    (hden₃ : 0 < A + d₂ * Q₂) (hden₄ : 0 < A + d₂ * U₂) :
    exteriorPairSchurGap A d₁ d₂ p₁ p₂ U₁ U₂ ≤
      exteriorPairSchurGap A d₁ d₂ p₁ p₂ Q₁ Q₂ := by
  have h₁ := schurCorrection_antitone_in_Q hA hd₁ hQ₁ hden₁ hden₂
  have h₂ := schurCorrection_antitone_in_Q hA hd₂ hQ₂ hden₃ hden₄
  unfold exteriorPairSchurGap
  linarith

/--
Generic exact upper bound for a tail Schur sum. It isolates the precise
componentwise facts needed for the manuscript's `Qᵢ ≤ d_s f(t)/(2A-dᵢd_c)`
reduction. `coeff i ^ 2 = fTail i * delta i` is the identity
`pᵢ²=f(αᵢ)(d_s-dᵢ)`; the sum bound is the superadditivity estimate
`Σ f(αᵢ) ≤ f(t)`.
-/
theorem exterior_tail_Q_upper_bound
    {ι : Type*} (s : Finset ι)
    (A d dc ds fTot : ℝ) (dTail fTail delta coeff : ι → ℝ)
    (hD : 0 < 2 * A - d * dc)
    (hd : 0 ≤ d)
    (horder : ∀ i ∈ s, dTail i ≤ dc)
    (hden : ∀ i ∈ s, 0 < 2 * A - d * dTail i)
    (hf : ∀ i ∈ s, 0 ≤ fTail i)
    (hdelta : ∀ i ∈ s, 0 ≤ delta i)
    (hdeltaUpper : ∀ i ∈ s, delta i ≤ ds)
    (hds : 0 ≤ ds)
    (hsum : ∑ i ∈ s, fTail i ≤ fTot)
    (hcoeff : ∀ i ∈ s, coeff i ^ 2 = fTail i * delta i) :
    exteriorTailQ s (exteriorTailWeight A d dTail) coeff ≤
      ds * fTot / (2 * A - d * dc) := by
  have hDle : ∀ i ∈ s, 2 * A - d * dc ≤ 2 * A - d * dTail i := by
    intro i hi
    have hmul : d * dTail i ≤ d * dc := mul_le_mul_of_nonneg_left (horder i hi) hd
    linarith
  have hterm : ∀ i ∈ s,
      coeff i ^ 2 / (2 * A - d * dTail i) ≤
        (fTail i * ds) / (2 * A - d * dc) := by
    intro i hi
    have hnumEq := hcoeff i hi
    have hnumNonneg : 0 ≤ fTail i * delta i := mul_nonneg (hf i hi) (hdelta i hi)
    have hnumLe : fTail i * delta i ≤ fTail i * ds :=
      mul_le_mul_of_nonneg_left (hdeltaUpper i hi) (hf i hi)
    have hdenPos := hden i hi
    have hdenLe := hDle i hi
    have hcross :
        (fTail i * delta i) * (2 * A - d * dc) ≤
        (fTail i * ds) * (2 * A - d * dTail i) := by
      calc
        (fTail i * delta i) * (2 * A - d * dc) ≤
            (fTail i * ds) * (2 * A - d * dc) :=
          mul_le_mul_of_nonneg_right hnumLe (le_of_lt hD)
        _ ≤ (fTail i * ds) * (2 * A - d * dTail i) :=
          mul_le_mul_of_nonneg_left hdenLe
            (mul_nonneg (hf i hi) hds)
    rw [hnumEq]
    exact (div_le_div_iff₀ hdenPos hD).2 hcross
  calc
    exteriorTailQ s (exteriorTailWeight A d dTail) coeff =
        ∑ i ∈ s, coeff i ^ 2 / (2 * A - d * dTail i) := by
          rfl
    _ ≤ ∑ i ∈ s, (fTail i * ds) / (2 * A - d * dc) := by
          exact Finset.sum_le_sum hterm
    _ = (∑ i ∈ s, fTail i) * ds / (2 * A - d * dc) := by
          rw [Finset.sum_div]
          congr 1
          rw [Finset.sum_mul]
    _ ≤ fTot * ds / (2 * A - d * dc) := by
          apply div_le_div_of_nonneg_right
          · exact mul_le_mul_of_nonneg_right hsum hds
          · exact le_of_lt hD
    _ = ds * fTot / (2 * A - d * dc) := by ring

/--
If the aggregate estimates from the preceding theorem are supplied for both
nuisance blocks, then the paper's `L`-type corner coefficient is a lower bound
for the concrete Schur coefficient `Sₙ`. The positivity conclusion then follows
from `L > 0` and a nonzero distinguished coordinate.
-/
theorem exterior_pair_gap_positive_of_L_positive
    {A d₁ d₂ p₁ p₂ Q₁ Q₂ U₁ U₂ L : ℝ}
    (hA : 0 < A) (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂)
    (hQ₁ : Q₁ ≤ U₁) (hQ₂ : Q₂ ≤ U₂)
    (hden₁ : 0 < A + d₁ * Q₁) (hden₂ : 0 < A + d₁ * U₁)
    (hden₃ : 0 < A + d₂ * Q₂) (hden₄ : 0 < A + d₂ * U₂)
    (hL : 0 < L)
    (hLU : L ≤ exteriorPairSchurGap A d₁ d₂ p₁ p₂ U₁ U₂) :
    0 < exteriorPairSchurGap A d₁ d₂ p₁ p₂ Q₁ Q₂ := by
  have hgap := exterior_pair_gap_ge_of_Q_upper_bounds hA hd₁ hd₂ hQ₁ hQ₂
    hden₁ hden₂ hden₃ hden₄
  exact lt_of_lt_of_le hL (le_trans hLU hgap)


/--
Specialized aggregate estimate with the paper's coefficient
`pⱼ = sqrt(f(αⱼ) * (d_s-dⱼ))`.  The only function-level inputs are
superadditivity of `f` on nonnegative arguments and the componentwise order
facts needed for the common denominator.
-/
theorem exterior_tail_Q_upper_bound_of_superadditive
    {ι : Type*} (s : Finset ι)
    (f : ℝ → ℝ) (x dTail : ι → ℝ) (A d dc ds t : ℝ)
    (hf0 : f 0 = 0)
    (hsuper : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f u + f v ≤ f (u + v))
    (hx : ∀ i ∈ s, 0 ≤ x i)
    (hsumX : (∑ i ∈ s, x i) = t)
    (hfnonneg : ∀ i ∈ s, 0 ≤ f (x i))
    (hD : 0 < 2 * A - d * dc)
    (hd : 0 ≤ d)
    (horder : ∀ i ∈ s, dTail i ≤ dc)
    (hdtail : ∀ i ∈ s, 0 ≤ dTail i)
    (hds : 0 ≤ ds)
    (hdelta : ∀ i ∈ s, 0 ≤ ds - dTail i)
    (hden : ∀ i ∈ s, 0 < 2 * A - d * dTail i) :
    exteriorTailQ s (exteriorTailWeight A d dTail)
      (fun i => Real.sqrt (f (x i) * (ds - dTail i))) ≤
      ds * f t / (2 * A - d * dc) := by
  have hdeltaUpper : ∀ i ∈ s, ds - dTail i ≤ ds := by
    intro i hi
    linarith [hdtail i hi]
  have hsumF : (∑ i ∈ s, f (x i)) ≤ f t := by
    have h := finite_sum_le_function_of_superadditive s f x hf0 hsuper hx
    rw [hsumX] at h
    exact h
  have hcoeff : ∀ i ∈ s,
      (Real.sqrt (f (x i) * (ds - dTail i))) ^ 2 =
        f (x i) * (ds - dTail i) := by
    intro i hi
    rw [Real.sq_sqrt]
    exact mul_nonneg (hfnonneg i hi) (hdelta i hi)
  exact exterior_tail_Q_upper_bound s A d dc ds (f t) dTail
    (fun i => f (x i)) (fun i => ds - dTail i)
    (fun i => Real.sqrt (f (x i) * (ds - dTail i)))
    hD hd horder hden hfnonneg hdelta hdeltaUpper hds hsumF hcoeff


/--
The aggregate corner expression in equation (4.6).  The two denominators have
been cleared only in the displayed fractions; this form is useful because its
positivity is the exact scalar statement transferred from the Beta boundary.
-/
def exteriorAggregateCornerGap
    (A d₁ d₂ dC ds fA fB ft : ℝ) : ℝ :=
  2 * A - d₁ * d₂
    + (d₁ * fB * (ds - d₂) * (2 * A - d₁ * dC)) /
        (A * (2 * A - d₁ * dC) + d₁ * ds * ft)
    + (d₂ * fA * (ds - d₁) * (2 * A - d₂ * dC)) /
        (A * (2 * A - d₂ * dC) + d₂ * ds * ft)

/--
The Schur coefficient with the paper's aggregate substitutions is exactly the
corner expression `L(a,b,t,c,q)`.  This is an algebraic identity; it uses only
`p₂²=f(b)(dₛ-d₂)` and `p₁²=f(a)(dₛ-d₁)`, not any special-function estimate.
-/
theorem exterior_pair_gap_eq_aggregate_corner_gap
    {A d₁ d₂ dC ds fA fB ft p₁ p₂ : ℝ}
    (hD₁ : 0 < 2 * A - d₁ * dC)
    (hD₂ : 0 < 2 * A - d₂ * dC)
    (hN₁ : 0 < A * (2 * A - d₁ * dC) + d₁ * ds * ft)
    (hN₂ : 0 < A * (2 * A - d₂ * dC) + d₂ * ds * ft)
    (hp₂ : p₂ ^ 2 = fB * (ds - d₂))
    (hp₁ : p₁ ^ 2 = fA * (ds - d₁)) :
    exteriorPairSchurGap A d₁ d₂ p₁ p₂
      (ds * ft / (2 * A - d₁ * dC))
      (ds * ft / (2 * A - d₂ * dC)) =
      exteriorAggregateCornerGap A d₁ d₂ dC ds fA fB ft := by
  have hD₁ne : 2 * A - d₁ * dC ≠ 0 := ne_of_gt hD₁
  have hD₂ne : 2 * A - d₂ * dC ≠ 0 := ne_of_gt hD₂
  have hN₁ne : A * (2 * A - d₁ * dC) + d₁ * ds * ft ≠ 0 := ne_of_gt hN₁
  have hN₂ne : A * (2 * A - d₂ * dC) + d₂ * ds * ft ≠ 0 := ne_of_gt hN₂
  have hUden₁ : A + d₁ * (ds * ft / (2 * A - d₁ * dC)) ≠ 0 := by
    have hEq : A + d₁ * (ds * ft / (2 * A - d₁ * dC)) =
        (A * (2 * A - d₁ * dC) + d₁ * ds * ft) / (2 * A - d₁ * dC) := by
      field_simp [hD₁ne]
      <;> ring
    rw [hEq]
    exact div_ne_zero hN₁ne hD₁ne
  have hUden₂ : A + d₂ * (ds * ft / (2 * A - d₂ * dC)) ≠ 0 := by
    have hEq : A + d₂ * (ds * ft / (2 * A - d₂ * dC)) =
        (A * (2 * A - d₂ * dC) + d₂ * ds * ft) / (2 * A - d₂ * dC) := by
      field_simp [hD₂ne]
      <;> ring
    rw [hEq]
    exact div_ne_zero hN₂ne hD₂ne
  unfold exteriorPairSchurGap exteriorAggregateCornerGap
  rw [hp₂, hp₁]
  field_simp [hD₁ne, hD₂ne, hN₁ne, hN₂ne, hUden₁, hUden₂]
  <;> ring

/--
If the two tail Schur sums are bounded by the manuscript's aggregate upper
bounds and its aggregate corner expression is positive, then the separated
exterior-square quadratic form is strictly positive on every nonzero
`(1,2)` coordinate.  This composes the finite-sum Schur theorem, denominator
monotonicity, and the exact algebraic identity above.
-/
theorem exterior_pair_schur_form_positive_of_aggregate_corner_gap
    {ι : Type*} (s : Finset ι)
    (A d₁ d₂ dC ds fA fB ft p₁ p₂ x : ℝ)
    (dTail coeff z₁ z₂ : ι → ℝ) (R : ℝ)
    (hA : 0 < A) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hη₁ : ∀ i ∈ s, 0 < exteriorTailWeight A d₁ dTail i)
    (hη₂ : ∀ i ∈ s, 0 < exteriorTailWeight A d₂ dTail i)
    (hR : 0 ≤ R)
    (hD₁ : 0 < 2 * A - d₁ * dC)
    (hD₂ : 0 < 2 * A - d₂ * dC)
    (hds : 0 ≤ ds) (hft : 0 ≤ ft)
    (hQ₁ : exteriorTailQ s (exteriorTailWeight A d₁ dTail) coeff ≤
      ds * ft / (2 * A - d₁ * dC))
    (hQ₂ : exteriorTailQ s (exteriorTailWeight A d₂ dTail) coeff ≤
      ds * ft / (2 * A - d₂ * dC))
    (hp₂ : p₂ ^ 2 = fB * (ds - d₂))
    (hp₁ : p₁ ^ 2 = fA * (ds - d₁))
    (hL : 0 < exteriorAggregateCornerGap A d₁ d₂ dC ds fA fB ft)
    (hx : x ≠ 0) :
    0 < exteriorPairSchurForm s A d₁ d₂ p₁ p₂ x dTail coeff z₁ z₂ R := by
  have hQ₁nonneg : 0 ≤ exteriorTailQ s (exteriorTailWeight A d₁ dTail) coeff := by
    unfold exteriorTailQ
    apply Finset.sum_nonneg
    intro i hi
    exact div_nonneg (sq_nonneg (coeff i))
      (le_of_lt (hη₁ i hi))
  have hQ₂nonneg : 0 ≤ exteriorTailQ s (exteriorTailWeight A d₂ dTail) coeff := by
    unfold exteriorTailQ
    apply Finset.sum_nonneg
    intro i hi
    exact div_nonneg (sq_nonneg (coeff i))
      (le_of_lt (hη₂ i hi))
  have hU₁nonneg : 0 ≤ ds * ft / (2 * A - d₁ * dC) :=
    div_nonneg (mul_nonneg hds hft) (le_of_lt hD₁)
  have hU₂nonneg : 0 ≤ ds * ft / (2 * A - d₂ * dC) :=
    div_nonneg (mul_nonneg hds hft) (le_of_lt hD₂)
  have hdenQ₁ : 0 < A + d₁ * exteriorTailQ s (exteriorTailWeight A d₁ dTail) coeff := by
    positivity
  have hdenQ₂ : 0 < A + d₂ * exteriorTailQ s (exteriorTailWeight A d₂ dTail) coeff := by
    positivity
  have hdenU₁ : 0 < A + d₁ * (ds * ft / (2 * A - d₁ * dC)) := by positivity
  have hdenU₂ : 0 < A + d₂ * (ds * ft / (2 * A - d₂ * dC)) := by positivity
  have hGapEq := exterior_pair_gap_eq_aggregate_corner_gap hD₁ hD₂
    (by positivity) (by positivity) hp₂ hp₁
  have hGapU : 0 < exteriorPairSchurGap A d₁ d₂ p₁ p₂
      (ds * ft / (2 * A - d₁ * dC))
      (ds * ft / (2 * A - d₂ * dC)) := by
    rw [hGapEq]
    exact hL
  have hGapOrder := exterior_pair_gap_ge_of_Q_upper_bounds hA
    (le_of_lt hd₁) (le_of_lt hd₂) hQ₁ hQ₂
    hdenQ₁ hdenU₁ hdenQ₂ hdenU₂
  have hGapQ : 0 < exteriorPairSchurGap A d₁ d₂ p₁ p₂
      (exteriorTailQ s (exteriorTailWeight A d₁ dTail) coeff)
      (exteriorTailQ s (exteriorTailWeight A d₂ dTail) coeff) :=
    lt_of_lt_of_le hGapU hGapOrder
  have hFormLower := exterior_pair_schur_lower_bound s A d₁ d₂ p₁ p₂ x
    dTail coeff z₁ z₂ R hA hd₁ hd₂ hη₁ hη₂ hR
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  exact lt_of_lt_of_le (mul_pos hGapQ hx2) hFormLower

/--
Full composition of the abstract superadditivity lemma, the componentwise
Schur-sum estimate, the aggregate-corner identity, and the finite-sum Schur
lower bound. The remaining hypotheses are exactly the analytic/order-theoretic
facts about the concrete reciprocal-trigamma functions, plus positivity of the
aggregate corner expression (which is the Beta-boundary transfer target).
-/
theorem exterior_pair_schur_form_positive_of_superadditive_corner_gap
    {ι : Type*} (s : Finset ι)
    (f xTail dTail coeff z₁ z₂ : ι → ℝ)
    (A d₁ d₂ dC ds t fA fB p₁ p₂ x R : ℝ)
    (hf0 : f 0 = 0)
    (hsuper : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f u + f v ≤ f (u + v))
    (hxTail : ∀ i ∈ s, 0 ≤ xTail i)
    (hsumX : (∑ i ∈ s, xTail i) = t)
    (hfTail : ∀ i ∈ s, 0 ≤ f (xTail i))
    (hA : 0 < A) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hds : 0 ≤ ds)
    (horder : ∀ i ∈ s, dTail i ≤ dC)
    (hdtail : ∀ i ∈ s, 0 ≤ dTail i)
    (hdelta : ∀ i ∈ s, 0 ≤ ds - dTail i)
    (hden₁ : ∀ i ∈ s, 0 < 2 * A - d₁ * dTail i)
    (hden₂ : ∀ i ∈ s, 0 < 2 * A - d₂ * dTail i)
    (hD₁ : 0 < 2 * A - d₁ * dC)
    (hD₂ : 0 < 2 * A - d₂ * dC)
    (hcoeff : ∀ i ∈ s, coeff i ^ 2 = f (xTail i) * (ds - dTail i))
    (hp₂ : p₂ ^ 2 = fB * (ds - d₂))
    (hp₁ : p₁ ^ 2 = fA * (ds - d₁))
    (hR : 0 ≤ R)
    (hL : 0 < exteriorAggregateCornerGap A d₁ d₂ dC ds fA fB (f t))
    (hx : x ≠ 0) :
    0 < exteriorPairSchurForm s A d₁ d₂ p₁ p₂ x dTail coeff z₁ z₂ R := by
  have hsumF : (∑ i ∈ s, f (xTail i)) ≤ f t := by
    have hs := finite_sum_le_function_of_superadditive s f xTail hf0 hsuper hxTail
    rw [hsumX] at hs
    exact hs
  have hsumFnonneg : 0 ≤ ∑ i ∈ s, f (xTail i) := by
    apply Finset.sum_nonneg
    intro i hi
    exact hfTail i hi
  have hft : 0 ≤ f t := le_trans hsumFnonneg hsumF
  have hdeltaUpper : ∀ i ∈ s, ds - dTail i ≤ ds := by
    intro i hi
    linarith [hdtail i hi]
  have hQ₁ := exterior_tail_Q_upper_bound s A d₁ dC ds (f t) dTail
    (fun i => f (xTail i)) (fun i => ds - dTail i) coeff
    hD₁ (le_of_lt hd₁) horder hden₁ hfTail hdelta hdeltaUpper hds hsumF hcoeff
  have hQ₂ := exterior_tail_Q_upper_bound s A d₂ dC ds (f t) dTail
    (fun i => f (xTail i)) (fun i => ds - dTail i) coeff
    hD₂ (le_of_lt hd₂) horder hden₂ hfTail hdelta hdeltaUpper hds hsumF hcoeff
  exact exterior_pair_schur_form_positive_of_aggregate_corner_gap s
    A d₁ d₂ dC ds fA fB (f t) p₁ p₂ x dTail coeff z₁ z₂ R
    hA hd₁ hd₂ hden₁ hden₂ hR hD₁ hD₂ hds hft hQ₁ hQ₂ hp₂ hp₁ hL hx


/--
Strict positivity of the separated Schur form on *all* nonzero support cases.
The earlier aggregate-corner theorem used `x ≠ 0`, because that is the case
where the scalar Schur coefficient is needed. If the distinguished coordinate
vanishes, strict positivity instead follows directly from a positive nuisance
mass, or from the positive remainder. This is the exact case split needed to
upgrade positivity on the `(1,2)` coordinate to positive definiteness.
-/
theorem exterior_pair_schur_form_positive_of_support
    {ι : Type*} (s : Finset ι)
    (A d₁ d₂ p₁ p₂ x : ℝ)
    (dTail coeff z₁ z₂ : ι → ℝ) (R : ℝ)
    (hA : 0 < A) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hη₁ : ∀ i ∈ s, 0 < exteriorTailWeight A d₁ dTail i)
    (hη₂ : ∀ i ∈ s, 0 < exteriorTailWeight A d₂ dTail i)
    (hR : 0 ≤ R)
    (hgap : 0 < exteriorPairSchurGap A d₁ d₂ p₁ p₂
      (exteriorTailQ s (exteriorTailWeight A d₁ dTail) coeff)
      (exteriorTailQ s (exteriorTailWeight A d₂ dTail) coeff))
    (hsupport : x ≠ 0 ∨
      (∃ i ∈ s, z₁ i ≠ 0) ∨
      (∃ i ∈ s, z₂ i ≠ 0) ∨ 0 < R) :
    0 < exteriorPairSchurForm s A d₁ d₂ p₁ p₂ x dTail coeff z₁ z₂ R := by
  have hMass₁nonneg : 0 ≤ exteriorTailMass s (exteriorTailWeight A d₁ dTail) z₁ := by
    unfold exteriorTailMass
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (le_of_lt (hη₁ i hi)) (sq_nonneg (z₁ i))
  have hMass₂nonneg : 0 ≤ exteriorTailMass s (exteriorTailWeight A d₂ dTail) z₂ := by
    unfold exteriorTailMass
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (le_of_lt (hη₂ i hi)) (sq_nonneg (z₂ i))
  have hSquare₁nonneg : 0 ≤ d₁ / A *
      (p₂ * x + exteriorTailLinear s coeff z₁) ^ 2 :=
    mul_nonneg (le_of_lt (div_pos hd₁ hA)) (sq_nonneg _)
  have hSquare₂nonneg : 0 ≤ d₂ / A *
      (p₁ * x + exteriorTailLinear s coeff z₂) ^ 2 :=
    mul_nonneg (le_of_lt (div_pos hd₂ hA)) (sq_nonneg _)
  have hMass₁pos_of_support (hz : ∃ i ∈ s, z₁ i ≠ 0) :
      0 < exteriorTailMass s (exteriorTailWeight A d₁ dTail) z₁ := by
    obtain ⟨i, his, hzi⟩ := hz
    have hterm : 0 < exteriorTailWeight A d₁ dTail i * z₁ i ^ 2 :=
      mul_pos (hη₁ i his) (sq_pos_of_ne_zero hzi)
    have hle : exteriorTailWeight A d₁ dTail i * z₁ i ^ 2 ≤
        exteriorTailMass s (exteriorTailWeight A d₁ dTail) z₁ := by
      unfold exteriorTailMass
      exact Finset.single_le_sum
        (s := s)
        (f := fun j => exteriorTailWeight A d₁ dTail j * z₁ j ^ 2)
        (fun j hj => mul_nonneg (le_of_lt (hη₁ j hj)) (sq_nonneg (z₁ j))) his
    exact lt_of_lt_of_le hterm hle
  have hMass₂pos_of_support (hz : ∃ i ∈ s, z₂ i ≠ 0) :
      0 < exteriorTailMass s (exteriorTailWeight A d₂ dTail) z₂ := by
    obtain ⟨i, his, hzi⟩ := hz
    have hterm : 0 < exteriorTailWeight A d₂ dTail i * z₂ i ^ 2 :=
      mul_pos (hη₂ i his) (sq_pos_of_ne_zero hzi)
    have hle : exteriorTailWeight A d₂ dTail i * z₂ i ^ 2 ≤
        exteriorTailMass s (exteriorTailWeight A d₂ dTail) z₂ := by
      unfold exteriorTailMass
      exact Finset.single_le_sum
        (s := s)
        (f := fun j => exteriorTailWeight A d₂ dTail j * z₂ j ^ 2)
        (fun j hj => mul_nonneg (le_of_lt (hη₂ j hj)) (sq_nonneg (z₂ j))) his
    exact lt_of_lt_of_le hterm hle
  by_cases hx : x ≠ 0
  · have hFormLower := exterior_pair_schur_lower_bound s A d₁ d₂ p₁ p₂ x
      dTail coeff z₁ z₂ R hA hd₁ hd₂ hη₁ hη₂ hR
    exact lt_of_lt_of_le (mul_pos hgap (sq_pos_of_ne_zero hx)) hFormLower
  · have hx0 : x = 0 := by
      by_contra hxne
      exact hx hxne
    have hbare : (2 * A - d₁ * d₂) * x ^ 2 = 0 := by rw [hx0]; simp
    rcases hsupport with hx' | hz₁ | hz₂ | hRpos
    · exact (hx hx').elim
    · have hMass₁pos := hMass₁pos_of_support hz₁
      have hBlock₁pos : 0 <
          exteriorTailMass s (exteriorTailWeight A d₁ dTail) z₁ +
            d₁ / A * (p₂ * x + exteriorTailLinear s coeff z₁) ^ 2 :=
        add_pos_of_pos_of_nonneg hMass₁pos hSquare₁nonneg
      unfold exteriorPairSchurForm
      rw [hbare]
      linarith
    · have hMass₂pos := hMass₂pos_of_support hz₂
      have hBlock₂pos : 0 <
          exteriorTailMass s (exteriorTailWeight A d₂ dTail) z₂ +
            d₂ / A * (p₁ * x + exteriorTailLinear s coeff z₂) ^ 2 :=
        add_pos_of_pos_of_nonneg hMass₂pos hSquare₂nonneg
      unfold exteriorPairSchurForm
      rw [hbare]
      linarith
    · have hBlock₁nonneg : 0 ≤
          exteriorTailMass s (exteriorTailWeight A d₁ dTail) z₁ +
            d₁ / A * (p₂ * x + exteriorTailLinear s coeff z₁) ^ 2 :=
        add_nonneg hMass₁nonneg hSquare₁nonneg
      have hBlock₂nonneg : 0 ≤
          exteriorTailMass s (exteriorTailWeight A d₂ dTail) z₂ +
            d₂ / A * (p₁ * x + exteriorTailLinear s coeff z₂) ^ 2 :=
        add_nonneg hMass₂nonneg hSquare₂nonneg
      unfold exteriorPairSchurForm
      rw [hbare]
      linarith


/--
The aggregate-corner positivity theorem with the missing zero-distinguished-
coordinate cases included.  The corner bound first makes the actual Schur gap
strictly positive; `exterior_pair_schur_form_positive_of_support` then handles
all possible supports of the full separated quadratic form.
-/
theorem exterior_pair_schur_form_positive_of_aggregate_corner_gap_support
    {ι : Type*} (s : Finset ι)
    (A d₁ d₂ dC ds fA fB ft p₁ p₂ x : ℝ)
    (dTail coeff z₁ z₂ : ι → ℝ) (R : ℝ)
    (hA : 0 < A) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hη₁ : ∀ i ∈ s, 0 < exteriorTailWeight A d₁ dTail i)
    (hη₂ : ∀ i ∈ s, 0 < exteriorTailWeight A d₂ dTail i)
    (hR : 0 ≤ R)
    (hD₁ : 0 < 2 * A - d₁ * dC)
    (hD₂ : 0 < 2 * A - d₂ * dC)
    (hds : 0 ≤ ds) (hft : 0 ≤ ft)
    (hQ₁ : exteriorTailQ s (exteriorTailWeight A d₁ dTail) coeff ≤
      ds * ft / (2 * A - d₁ * dC))
    (hQ₂ : exteriorTailQ s (exteriorTailWeight A d₂ dTail) coeff ≤
      ds * ft / (2 * A - d₂ * dC))
    (hp₂ : p₂ ^ 2 = fB * (ds - d₂))
    (hp₁ : p₁ ^ 2 = fA * (ds - d₁))
    (hL : 0 < exteriorAggregateCornerGap A d₁ d₂ dC ds fA fB ft)
    (hsupport : x ≠ 0 ∨
      (∃ i ∈ s, z₁ i ≠ 0) ∨
      (∃ i ∈ s, z₂ i ≠ 0) ∨ 0 < R) :
    0 < exteriorPairSchurForm s A d₁ d₂ p₁ p₂ x dTail coeff z₁ z₂ R := by
  have hQ₁nonneg : 0 ≤ exteriorTailQ s (exteriorTailWeight A d₁ dTail) coeff := by
    unfold exteriorTailQ
    apply Finset.sum_nonneg
    intro i hi
    exact div_nonneg (sq_nonneg (coeff i))
      (le_of_lt (hη₁ i hi))
  have hQ₂nonneg : 0 ≤ exteriorTailQ s (exteriorTailWeight A d₂ dTail) coeff := by
    unfold exteriorTailQ
    apply Finset.sum_nonneg
    intro i hi
    exact div_nonneg (sq_nonneg (coeff i))
      (le_of_lt (hη₂ i hi))
  have hU₁nonneg : 0 ≤ ds * ft / (2 * A - d₁ * dC) :=
    div_nonneg (mul_nonneg hds hft) (le_of_lt hD₁)
  have hU₂nonneg : 0 ≤ ds * ft / (2 * A - d₂ * dC) :=
    div_nonneg (mul_nonneg hds hft) (le_of_lt hD₂)
  have hdenQ₁ : 0 < A + d₁ * exteriorTailQ s (exteriorTailWeight A d₁ dTail) coeff := by
    positivity
  have hdenQ₂ : 0 < A + d₂ * exteriorTailQ s (exteriorTailWeight A d₂ dTail) coeff := by
    positivity
  have hdenU₁ : 0 < A + d₁ * (ds * ft / (2 * A - d₁ * dC)) := by
    positivity
  have hdenU₂ : 0 < A + d₂ * (ds * ft / (2 * A - d₂ * dC)) := by
    positivity
  have hGapEq := exterior_pair_gap_eq_aggregate_corner_gap hD₁ hD₂
    (by positivity) (by positivity) hp₂ hp₁
  have hLU : exteriorAggregateCornerGap A d₁ d₂ dC ds fA fB ft ≤
      exteriorPairSchurGap A d₁ d₂ p₁ p₂
        (ds * ft / (2 * A - d₁ * dC))
        (ds * ft / (2 * A - d₂ * dC)) := by
    rw [hGapEq]
    exact le_rfl
  have hgap : 0 < exteriorPairSchurGap A d₁ d₂ p₁ p₂
      (exteriorTailQ s (exteriorTailWeight A d₁ dTail) coeff)
      (exteriorTailQ s (exteriorTailWeight A d₂ dTail) coeff) :=
    exterior_pair_gap_positive_of_L_positive hA (le_of_lt hd₁) (le_of_lt hd₂)
      hQ₁ hQ₂ hdenQ₁ hdenU₁ hdenQ₂ hdenU₂ hL hLU
  exact exterior_pair_schur_form_positive_of_support s A d₁ d₂ p₁ p₂ x
    dTail coeff z₁ z₂ R hA hd₁ hd₂ hη₁ hη₂ hR hgap hsupport

/--
Full composition of the finite superadditivity bound, componentwise tail
Schur estimates, the aggregate-corner identity, and the all-support positivity
lemma.  Compared with the preceding nonzero-coordinate theorem, this version
proves strict positivity without assuming the distinguished coordinate is
nonzero; the support hypothesis states exactly that the represented quadratic
vector is nonzero.
-/
theorem exterior_pair_schur_form_positive_of_superadditive_corner_gap_support
    {ι : Type*} (s : Finset ι)
    (f xTail dTail coeff z₁ z₂ : ι → ℝ)
    (A d₁ d₂ dC ds t fA fB p₁ p₂ x R : ℝ)
    (hf0 : f 0 = 0)
    (hsuper : ∀ u v : ℝ, 0 ≤ u → 0 ≤ v → f u + f v ≤ f (u + v))
    (hxTail : ∀ i ∈ s, 0 ≤ xTail i)
    (hsumX : (∑ i ∈ s, xTail i) = t)
    (hfTail : ∀ i ∈ s, 0 ≤ f (xTail i))
    (hA : 0 < A) (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (hds : 0 ≤ ds)
    (horder : ∀ i ∈ s, dTail i ≤ dC)
    (hdtail : ∀ i ∈ s, 0 ≤ dTail i)
    (hdelta : ∀ i ∈ s, 0 ≤ ds - dTail i)
    (hden₁ : ∀ i ∈ s, 0 < 2 * A - d₁ * dTail i)
    (hden₂ : ∀ i ∈ s, 0 < 2 * A - d₂ * dTail i)
    (hD₁ : 0 < 2 * A - d₁ * dC)
    (hD₂ : 0 < 2 * A - d₂ * dC)
    (hcoeff : ∀ i ∈ s, coeff i ^ 2 = f (xTail i) * (ds - dTail i))
    (hp₂ : p₂ ^ 2 = fB * (ds - d₂))
    (hp₁ : p₁ ^ 2 = fA * (ds - d₁))
    (hR : 0 ≤ R)
    (hL : 0 < exteriorAggregateCornerGap A d₁ d₂ dC ds fA fB (f t))
    (hsupport : x ≠ 0 ∨
      (∃ i ∈ s, z₁ i ≠ 0) ∨
      (∃ i ∈ s, z₂ i ≠ 0) ∨ 0 < R) :
    0 < exteriorPairSchurForm s A d₁ d₂ p₁ p₂ x dTail coeff z₁ z₂ R := by
  have hsumF : (∑ i ∈ s, f (xTail i)) ≤ f t := by
    have hs := finite_sum_le_function_of_superadditive s f xTail hf0 hsuper hxTail
    rw [hsumX] at hs
    exact hs
  have hsumFnonneg : 0 ≤ ∑ i ∈ s, f (xTail i) := by
    apply Finset.sum_nonneg
    intro i hi
    exact hfTail i hi
  have hft : 0 ≤ f t := le_trans hsumFnonneg hsumF
  have hdeltaUpper : ∀ i ∈ s, ds - dTail i ≤ ds := by
    intro i hi
    linarith [hdtail i hi]
  have hQ₁ := exterior_tail_Q_upper_bound s A d₁ dC ds (f t) dTail
    (fun i => f (xTail i)) (fun i => ds - dTail i) coeff
    hD₁ (le_of_lt hd₁) horder hden₁ hfTail hdelta hdeltaUpper hds hsumF hcoeff
  have hQ₂ := exterior_tail_Q_upper_bound s A d₂ dC ds (f t) dTail
    (fun i => f (xTail i)) (fun i => ds - dTail i) coeff
    hD₂ (le_of_lt hd₂) horder hden₂ hfTail hdelta hdeltaUpper hds hsumF hcoeff
  exact exterior_pair_schur_form_positive_of_aggregate_corner_gap_support s
    A d₁ d₂ dC ds fA fB (f t) p₁ p₂ x dTail coeff z₁ z₂ R
    hA hd₁ hd₂ hden₁ hden₂ hR hD₁ hD₂ hds hft hQ₁ hQ₂ hp₂ hp₁ hL hsupport

end CurvatureFormalization

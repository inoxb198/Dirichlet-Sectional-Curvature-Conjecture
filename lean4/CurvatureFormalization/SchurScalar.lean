import Mathlib

/-!
# Scalar Schur-complement minimization bound

This module proves a general weighted two-block minimization inequality.  It is
an algebraic form of the scalar estimate used when eliminating nuisance
coordinates in the exterior-square quadratic form.  The weighted finite-sum Cauchy--Schwarz lemma and a finite-sum instantiation
of this bound are included below. Mapping the resulting generic estimate to the
concrete exterior-square coordinates remains a separate geometric step.
-/

namespace CurvatureFormalization

/--
Weighted scalar Schur bound.  If `p² ≤ q*m`, then

`d*u²/(A+d*q) ≤ m + (d/A)*(u+p)²`.

The proof is by an exact sum-of-nonnegative-terms identity, not by numerical
approximation.  The inequality is sharp, as the next theorem records.
-/
theorem schur_scalar_lower_bound
    {A d q u p m : ℝ}
    (hA : 0 < A) (hd : 0 < d) (hq : 0 < q)
    (hCS : p ^ 2 ≤ q * m) :
    d * u ^ 2 / (A + d * q) ≤ m + d / A * (u + p) ^ 2 := by
  have hAne : A ≠ 0 := ne_of_gt hA
  have hqne : q ≠ 0 := ne_of_gt hq
  have hAq : 0 < A * q := mul_pos hA hq
  have hAqne : A * q ≠ 0 := ne_of_gt hAq
  have hden : 0 < A + d * q := by positivity
  have hdenne : A + d * q ≠ 0 := ne_of_gt hden
  have hpDiv : p ^ 2 / q ≤ m :=
    (div_le_iff₀ hq).2 (by nlinarith [hCS])
  have hfirst : 0 ≤ m - p ^ 2 / q := sub_nonneg.mpr hpDiv
  have hcoeff : 0 ≤ (A + d * q) / (A * q) :=
    div_nonneg (le_of_lt hden) (le_of_lt hAq)
  have hsquare :
      0 ≤ ((A + d * q) / (A * q)) *
        (p + d * q * u / (A + d * q)) ^ 2 :=
    mul_nonneg hcoeff (sq_nonneg _)
  have hidentity :
      m + d / A * (u + p) ^ 2 - d * u ^ 2 / (A + d * q) =
        (m - p ^ 2 / q) +
          ((A + d * q) / (A * q)) *
            (p + d * q * u / (A + d * q)) ^ 2 := by
    field_simp [hAne, hqne, hAqne, hdenne]
    ring
  linarith

/--
Sharpness of `schur_scalar_lower_bound`: the aggregate lower-bound problem
attains equality at `p = -d*q*u/(A+d*q)` and `m = p²/q`.
-/
theorem schur_scalar_lower_bound_attained
    {A d q u : ℝ}
    (hA : 0 < A) (hd : 0 < d) (hq : 0 < q) :
    (d * q * u / (A + d * q)) ^ 2 / q +
      d / A * (u - d * q * u / (A + d * q)) ^ 2 =
        d * u ^ 2 / (A + d * q) := by
  have hAne : A ≠ 0 := ne_of_gt hA
  have hqne : q ≠ 0 := ne_of_gt hq
  have hden : A + d * q ≠ 0 := ne_of_gt (show 0 < A + d * q by positivity)
  field_simp [hAne, hqne, hden]
  ring

/--
Weighted Cauchy--Schwarz for a finite set. This proves the concrete bridge
`(sum coeff_i*z_i)^2 ≤ (sum coeff_i^2/eta_i) * (sum eta_i*z_i^2)`
from strict positivity of each weight. It is the finite-sum instantiation of
the aggregate hypothesis used by `schur_scalar_lower_bound`.
-/
theorem weighted_sum_cauchy_schwarz
    {ι : Type*} (s : Finset ι) (eta coeff z : ι → ℝ)
    (heta : ∀ i ∈ s, 0 < eta i) :
    (∑ i ∈ s, coeff i * z i) ^ 2 ≤
      (∑ i ∈ s, coeff i ^ 2 / eta i) *
        (∑ i ∈ s, eta i * z i ^ 2) := by
  classical
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul s
    (r := fun i => coeff i * z i)
    (f := fun i => coeff i ^ 2 / eta i)
    (g := fun i => eta i * z i ^ 2)
    ?_ ?_ ?_
  · intro i hi
    exact div_nonneg (sq_nonneg _) (le_of_lt (heta i hi))
  · intro i hi
    exact mul_nonneg (le_of_lt (heta i hi)) (sq_nonneg _)
  · intro i hi
    have hη : eta i ≠ 0 := ne_of_gt (heta i hi)
    calc
      (coeff i * z i) ^ 2 = coeff i ^ 2 * (eta i / eta i) * z i ^ 2 := by
        rw [div_self hη]
        ring
      _ = coeff i ^ 2 / eta i * (eta i * z i ^ 2) := by ring

/--
Finite-sum form of the scalar Schur bound. The weighted Cauchy--Schwarz
inequality is now discharged in Lean rather than supplied as a separate
hypothesis.
-/
theorem finite_sum_schur_lower_bound
    {ι : Type*} (s : Finset ι) (eta coeff z : ι → ℝ)
    (heta : ∀ i ∈ s, 0 < eta i)
    {A d u : ℝ} (hA : 0 < A) (hd : 0 < d)
    (hQ : 0 < ∑ i ∈ s, coeff i ^ 2 / eta i) :
    d * u ^ 2 / (A + d * (∑ i ∈ s, coeff i ^ 2 / eta i)) ≤
      (∑ i ∈ s, eta i * z i ^ 2) +
        d / A * (u + ∑ i ∈ s, coeff i * z i) ^ 2 := by
  have hCS := weighted_sum_cauchy_schwarz s eta coeff z heta
  exact schur_scalar_lower_bound
    (A := A) (d := d)
    (q := ∑ i ∈ s, coeff i ^ 2 / eta i)
    (u := u)
    (p := ∑ i ∈ s, coeff i * z i)
    (m := ∑ i ∈ s, eta i * z i ^ 2)
    hA hd hQ hCS


/--
Degenerate-safe Schur bound.  Unlike `schur_scalar_lower_bound`, this version
allows `q = 0`.  The zero case is important for empty/sparse coordinate blocks:
`p^2 ≤ q*m` forces `p = 0`, and the conclusion follows directly from `m ≥ 0`.
-/
theorem schur_scalar_lower_bound_nonneg_q
    {A d q u p m : ℝ}
    (hA : 0 < A) (hd : 0 < d) (hq : 0 ≤ q) (hm : 0 ≤ m)
    (hCS : p ^ 2 ≤ q * m) :
    d * u ^ 2 / (A + d * q) ≤ m + d / A * (u + p) ^ 2 := by
  by_cases hqpos : 0 < q
  · exact schur_scalar_lower_bound hA hd hqpos hCS
  · have hq0 : q = 0 := le_antisymm (not_lt.mp hqpos) hq
    have hp2 : p ^ 2 ≤ 0 := by simpa [hq0] using hCS
    have hp0 : p = 0 := by nlinarith [sq_nonneg p]
    subst q
    subst p
    have hratio : d * u ^ 2 / (A + d * 0) = d / A * u ^ 2 := by ring
    rw [hratio]
    nlinarith [hm]

/--
Finite-sum Schur bound without a strict-positivity side condition on `Q`.
The finite weighted Cauchy--Schwarz inequality gives `P² ≤ Q*M`; if `Q=0`,
then `P=0`, so the same estimate remains valid.
-/
theorem finite_sum_schur_lower_bound_nonneg_q
    {ι : Type*} (s : Finset ι) (eta coeff z : ι → ℝ)
    (heta : ∀ i ∈ s, 0 < eta i)
    {A d u : ℝ} (hA : 0 < A) (hd : 0 < d) :
    d * u ^ 2 / (A + d * (∑ i ∈ s, coeff i ^ 2 / eta i)) ≤
      (∑ i ∈ s, eta i * z i ^ 2) +
        d / A * (u + ∑ i ∈ s, coeff i * z i) ^ 2 := by
  let Q : ℝ := ∑ i ∈ s, coeff i ^ 2 / eta i
  let M : ℝ := ∑ i ∈ s, eta i * z i ^ 2
  let P : ℝ := ∑ i ∈ s, coeff i * z i
  have hQnonneg : 0 ≤ Q := by
    dsimp [Q]
    apply Finset.sum_nonneg
    intro i hi
    exact div_nonneg (sq_nonneg (coeff i)) (le_of_lt (heta i hi))
  have hMnonneg : 0 ≤ M := by
    dsimp [M]
    apply Finset.sum_nonneg
    intro i hi
    exact mul_nonneg (le_of_lt (heta i hi)) (sq_nonneg (z i))
  have hCS := weighted_sum_cauchy_schwarz s eta coeff z heta
  have hCS' : P ^ 2 ≤ Q * M := by simpa [P, Q, M] using hCS
  have hmain := schur_scalar_lower_bound_nonneg_q (u := u) hA hd hQnonneg hMnonneg hCS'
  simpa [P, Q, M] using hmain

end CurvatureFormalization

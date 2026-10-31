import Mathlib

/-!
# Coordinate Gauss equation from flat ambient mixed partials

This is the formal coordinate-algebra part of the hypersurface Gauss argument.
The symbols `Γ` are the tangent connection coefficients, `dΓ` their coordinate
derivatives, and `B` is the coefficient of the timelike normal in the ambient
derivative of a tangent frame.  For a Lorentzian unit normal, its derivative's
tangent component is the metric-dual of `B`; after pairing with a tangent frame,
that contribution is `B j k * B i l` (the timelike sign has already been
accounted for by using the normal coefficient convention).

`ambientSecondDerivativePairing` is the tangent-frame pairing obtained by
substituting the Gauss--Weingarten decomposition into the ambient second
derivative.  The hypothesis that the mixed ambient partials commute is the
flatness input.  The Gauss equation below is derived from that input by finite
algebra; it is not itself assumed.  Instantiating the decomposition fields for
the particular Dirichlet embedding is a separate compatibility theorem.
-/

namespace CurvatureFormalization

/-- Tangent connection coefficients: direction, differentiated frame index, output index. -/
def coordinateConnectionCurvatureLower {ι : Type*} [Fintype ι]
    (g : ι → ι → ℝ) (Γ : ι → ι → ι → ℝ)
    (dΓ : ι → ι → ι → ι → ℝ)
    (i j k l : ι) : ℝ :=
  ∑ m,
    (dΓ i j k m - dΓ j i k m
      + (∑ r, Γ j k r * Γ i r m)
      - (∑ r, Γ i k r * Γ j r m)) * g m l

/--
The tangent-frame pairing of an ambient second derivative after inserting
`DᵢEⱼ = Γᵢⱼᵏ Eₖ + Bᵢⱼ N` and the timelike Weingarten relation.
-/
def ambientSecondDerivativePairing {ι : Type*} [Fintype ι]
    (g : ι → ι → ℝ) (Γ : ι → ι → ι → ℝ)
    (dΓ : ι → ι → ι → ι → ℝ) (B : ι → ι → ℝ)
    (i j k l : ι) : ℝ :=
  (∑ m, (dΓ i j k m + ∑ r, Γ j k r * Γ i r m) * g m l)
    + B j k * B i l

/--
Rewriting the difference of ambient second-derivative pairings gives the
coordinate curvature plus the two normal-product terms.  This is a pure finite
sum identity and is proved independently of any commutation premise.
-/
theorem coordinate_curvature_eq_pairing_difference
    {ι : Type*} [Fintype ι]
    (g : ι → ι → ℝ) (Γ : ι → ι → ι → ℝ)
    (dΓ : ι → ι → ι → ι → ℝ) (B : ι → ι → ℝ)
    (i j k l : ι) :
    coordinateConnectionCurvatureLower g Γ dΓ i j k l =
      (ambientSecondDerivativePairing g Γ dΓ B i j k l
        - ambientSecondDerivativePairing g Γ dΓ B j i k l)
        - B j k * B i l + B i k * B j l := by
  classical
  unfold coordinateConnectionCurvatureLower ambientSecondDerivativePairing
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    add_mul, sub_mul, mul_add, mul_sub]
  ring

/--
Gauss equation for a hypersurface with timelike unit normal.  If the ambient
second derivatives commute, then the induced curvature is the negative of the
usual positive-definite-normal quadratic expression.  In a diagonal principal
frame, taking `k=j,l=i` gives `Rᵢⱼⱼᵢ = Bᵢⱼ² - Bᵢᵢ Bⱼⱼ`, hence negative sectional
curvature when the second fundamental form is diagonal and positive.
-/
theorem coordinate_gauss_equation_of_mixed_partials
    {ι : Type*} [Fintype ι]
    (g : ι → ι → ℝ) (Γ : ι → ι → ι → ℝ)
    (dΓ : ι → ι → ι → ι → ℝ) (B : ι → ι → ℝ)
    (hcommute : ∀ i j k l,
      ambientSecondDerivativePairing g Γ dΓ B i j k l =
        ambientSecondDerivativePairing g Γ dΓ B j i k l) :
    ∀ i j k l,
      coordinateConnectionCurvatureLower g Γ dΓ i j k l =
        B i k * B j l - B j k * B i l := by
  intro i j k l
  rw [coordinate_curvature_eq_pairing_difference]
  rw [hcommute i j k l]
  ring

/-- The sectional numerator in a principal frame under the timelike Gauss sign. -/
def timelikePrincipalSectionalNumerator {ι : Type*} (kappa : ι → ℝ) (i j : ι) : ℝ :=
  -kappa i * kappa j

theorem timelike_principal_sectional_numerator_negative
    {ι : Type*} (kappa : ι → ℝ) (i j : ι)
    (hi : 0 < kappa i) (hj : 0 < kappa j) :
    timelikePrincipalSectionalNumerator kappa i j < 0 := by
  unfold timelikePrincipalSectionalNumerator
  exact neg_neg_of_pos (mul_pos hi hj)

end CurvatureFormalization

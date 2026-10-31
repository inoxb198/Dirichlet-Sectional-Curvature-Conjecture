import Mathlib

/-!
# Formal Schur-complement tail-transfer algebra

This file proves the algebraic heart of the transfer lemma from the Dirichlet
preprint.  The analytic work still has to establish the hypotheses
`A₀ * Yᵢ ≤ E^2` and `Tᵢ ≥ Tᵢ₀ A₀/(A₀+E+Yᵢ)` from the reciprocal-trigamma
inequalities.  No special-function claims are assumed to be proved here.
-/

namespace CurvatureFormalization

/-- One loss term in the boundary-to-interior transfer is at most `E`. -/
theorem transfer_loss_le_E
    {A E Y T0 T : ℝ}
    (hA : 0 < A)
    (hE : 0 ≤ E)
    (hY : 0 ≤ Y)
    (hT0 : 0 ≤ T0)
    (hT0A : T0 ≤ A)
    (hAY : A * Y ≤ E ^ 2)
    (hT : T0 * A / (A + E + Y) ≤ T) :
    T0 - T ≤ E := by
  have hden : 0 < A + E + Y := by linarith
  have hnum : T0 * (E + Y) ≤ A * (E + Y) :=
    mul_le_mul_of_nonneg_right hT0A (by linarith)
  have hratio : T0 * (E + Y) / (A + E + Y) ≤
      A * (E + Y) / (A + E + Y) :=
    div_le_div_of_nonneg_right hnum (le_of_lt hden)
  have hmul : A * (E + Y) ≤ E * (A + E + Y) := by
    nlinarith [hAY, mul_nonneg hE hY]
  have hratio2 : A * (E + Y) / (A + E + Y) ≤ E :=
    (div_le_iff₀ hden).2 hmul
  have halgebra : T0 - T ≤ T0 * (E + Y) / (A + E + Y) := by
    calc
      T0 - T ≤ T0 - T0 * A / (A + E + Y) := by linarith
      _ = T0 * (E + Y) / (A + E + Y) := by
        have hne : A + E + Y ≠ 0 := ne_of_gt hden
        field_simp [hne]
        <;> ring
  exact le_trans halgebra (le_trans hratio hratio2)

/--
Two loss terms add to at most `2E`, yielding `L ≥ L₀`.  All hypotheses are
explicit, so the lemma can be reused without suppressing the scalar estimate
that supplies them.
-/
theorem tail_transfer_L_ge_L0
    {A0 E Y1 Y2 X T10 T20 T1 T2 : ℝ}
    (hA0 : 0 < A0)
    (hE : 0 ≤ E)
    (hY1 : 0 ≤ Y1)
    (hY2 : 0 ≤ Y2)
    (hT10_nonneg : 0 ≤ T10)
    (hT20_nonneg : 0 ≤ T20)
    (hT10_le : T10 ≤ A0)
    (hT20_le : T20 ≤ A0)
    (hY1_bound : A0 * Y1 ≤ E ^ 2)
    (hY2_bound : A0 * Y2 ≤ E ^ 2)
    (hT1 : T10 * A0 / (A0 + E + Y1) ≤ T1)
    (hT2 : T20 * A0 / (A0 + E + Y2) ≤ T2) :
    2 * A0 - X + T10 + T20 ≤
      2 * (A0 + E) - X + T1 + T2 := by
  have hdrop1 : T10 - T1 ≤ E :=
    transfer_loss_le_E hA0 hE hY1 hT10_nonneg hT10_le hY1_bound hT1
  have hdrop2 : T20 - T2 ≤ E :=
    transfer_loss_le_E hA0 hE hY2 hT20_nonneg hT20_le hY2_bound hT2
  nlinarith [hdrop1, hdrop2]

/-- Positivity transfers from the Beta-boundary scalar to the interior scalar. -/
theorem tail_transfer_positive
    {A0 E Y1 Y2 X T10 T20 T1 T2 : ℝ}
    (hA0 : 0 < A0)
    (hE : 0 ≤ E)
    (hY1 : 0 ≤ Y1)
    (hY2 : 0 ≤ Y2)
    (hT10_nonneg : 0 ≤ T10)
    (hT20_nonneg : 0 ≤ T20)
    (hT10_le : T10 ≤ A0)
    (hT20_le : T20 ≤ A0)
    (hY1_bound : A0 * Y1 ≤ E ^ 2)
    (hY2_bound : A0 * Y2 ≤ E ^ 2)
    (hT1 : T10 * A0 / (A0 + E + Y1) ≤ T1)
    (hT2 : T20 * A0 / (A0 + E + Y2) ≤ T2)
    (hL0 : 0 < 2 * A0 - X + T10 + T20) :
    0 < 2 * (A0 + E) - X + T1 + T2 := by
  have hle := tail_transfer_L_ge_L0 (X := X) hA0 hE hY1 hY2
    hT10_nonneg hT20_nonneg hT10_le hT20_le
    hY1_bound hY2_bound hT1 hT2
  exact lt_of_lt_of_le hL0 hle

/--
The analytic bridge needed by the previous theorem is algebraically enough to
prove the normalized denominator estimate `A₀ * (X/D) ≤ E²`.
-/
theorem transfer_ratio_bound
    {A0 X D E : ℝ}
    (hD : 0 < D)
    (hbridge : A0 * X ≤ E ^ 2 * D) :
    A0 * (X / D) ≤ E ^ 2 := by
  calc
    A0 * (X / D) = (A0 * X) / D := by ring
    _ ≤ (E ^ 2 * D) / D :=
      div_le_div_of_nonneg_right hbridge (le_of_lt hD)
    _ = E ^ 2 := by field_simp [ne_of_gt hD]

/--
Cancel the common positive/ nonzero Schur denominator in the displayed tail
term. This is the exact algebraic rewrite from
`C*U*D/(A*D+N)` to `C*U/(A+N/D)` used with
`D = 2*A - d_i*d_c` and `N = d_i*d_s*f(t)`.
-/
theorem simplify_schur_tail_term
    {A D N C U : ℝ}
    (hD : D ≠ 0)
    (hden : A * D + N ≠ 0)
    (hden' : A + N / D ≠ 0) :
    C * U * D / (A * D + N) = C * U / (A + N / D) := by
  field_simp [hD, hden, hden']
  <;> ring

/--
The monotone-numerator part of the boundary-to-tail estimate. Once both terms
are written in their simplified denominators, the only order input is
`du ≤ ds` and a nonnegative coefficient. The geometric application uses
`du = phi(a+b)`, `ds = phi(a+b+t)`.
-/
theorem transfer_term_lower_bound_of_monotone_numerator
    {A0 E Y A coeff du ds db T0 T : ℝ}
    (hA0 : 0 < A0) (hE : 0 ≤ E) (hY : 0 ≤ Y)
    (hAeq : A = A0 + E)
    (hcoeff : 0 ≤ coeff) (hmono : du ≤ ds)
    (hT0eq : T0 = coeff * (du - db) / A0)
    (hTeq : T = coeff * (ds - db) / (A + Y)) :
    T0 * A0 / (A0 + E + Y) ≤ T := by
  have hden : 0 < A0 + E + Y := by linarith
  have hnum : coeff * (du - db) ≤ coeff * (ds - db) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hmono db) hcoeff
  calc
    T0 * A0 / (A0 + E + Y) =
        (coeff * (du - db) / A0 * A0) / (A0 + E + Y) := by rw [hT0eq]
    _ = coeff * (du - db) / (A0 + E + Y) := by
      rw [div_mul_cancel₀ _ (ne_of_gt hA0)]
    _ ≤ coeff * (ds - db) / (A0 + E + Y) :=
      div_le_div_of_nonneg_right hnum (le_of_lt hden)
    _ = T := by rw [hTeq, hAeq]

end CurvatureFormalization

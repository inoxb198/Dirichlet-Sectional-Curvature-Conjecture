import Mathlib

/-!
# Exact rational identities used in the large-argument enclosures

All identities in this file are polynomial identities over `ℚ`.  They are
proved by Lean's kernel after `ring` normalization.  Positivity of the
resulting polynomials on `0 ≤ z ≤ 1/10` is handled in the accompanying
paper by elementary rational estimates; the full analytic Hurwitz-zeta
remainder theorem is not formalized in this module.
-/

namespace BetaCurvature

open Rat

def U (z : ℚ) : ℚ := 1 + z / 2 + z ^ 2 / 6
def Pminus (z : ℚ) : ℚ := U z - z ^ 4 / 30
def Vminus (z : ℚ) : ℚ := 1 + z + z ^ 2 / 2 - z ^ 4 / 6
def Vplus (z : ℚ) : ℚ := Vminus z + z ^ 6 / 6
def Fapprox (z : ℚ) : ℚ := 1 - z / 2 + z ^ 2 / 12 + z ^ 3 / 24
def Rapprox (z : ℚ) : ℚ := 1 - z / 2 + z ^ 2 / 6 + z ^ 3 / 12
def Qapprox (z : ℚ) : ℚ := 1 - z ^ 2 / 12 - z ^ 3 / 12

theorem f_lower_quotient_identity (z : ℚ) :
    1 - (Fapprox z - z ^ 4 / 25) * U z =
      z ^ 4 * (24 * z ^ 2 + 47 * z + 19) / 3600 := by
  dsimp [Fapprox, U]
  ring

theorem f_upper_quotient_identity (z : ℚ) :
    (Fapprox z + z ^ 4 / 25) * Pminus z - 1 =
      -z ^ 4 * (24 * z ^ 4 + 25 * z ^ 3 - 70 * z ^ 2 - 785 * z - 745) / 18000 := by
  dsimp [Fapprox, U, Pminus]
  ring

theorem r_lower_quotient_identity (z : ℚ) :
    Pminus z - (Rapprox z - z ^ 4 / 20) * Vplus z =
      z ^ 4 * (3 * z ^ 6 - 5 * z ^ 5 - 13 * z ^ 4 + 35 * z ^ 3 - 41 * z ^ 2 - 27 * z + 6) / 360 := by
  dsimp [Rapprox, U, Pminus, Vplus, Vminus]
  ring

theorem r_upper_quotient_identity (z : ℚ) :
    (Rapprox z + z ^ 4 / 20) * Vminus z - U z =
      -z ^ 4 * (3 * z ^ 4 + 5 * z ^ 3 + z ^ 2 - 63 * z - 18) / 360 := by
  dsimp [Rapprox, U, Vminus]
  ring

theorem phi_lower_quotient_identity (z : ℚ) :
    Vminus z - (Qapprox z - z ^ 4 / 16) * U z ^ 2 =
      z ^ 5 * (3 * z ^ 3 + 22 * z ^ 2 + 91 * z + 216) / 1728 := by
  dsimp [Qapprox, U, Vminus]
  ring

theorem phi_upper_quotient_identity (z : ℚ) :
    (Qapprox z + z ^ 4 / 16) * Pminus z ^ 2 - Vplus z =
      z ^ 4 * (3 * z ^ 8 - 4 * z ^ 7 - 34 * z ^ 6 - 50 * z ^ 5 +
        103 * z ^ 4 + 710 * z ^ 3 - 6565 * z ^ 2 - 1440 * z + 2520) / 43200 := by
  dsimp [Qapprox, U, Pminus, Vplus, Vminus]
  ring

theorem large_large_margin_identity :
    (19 : ℚ) / 450 - (221 : ℚ) / 8000 - (33 : ℚ) / 51200 =
      (32147 : ℚ) / 2304000 := by
  norm_num

theorem large_large_margin_positive :
    0 < (19 : ℚ) / 450 - (221 : ℚ) / 8000 - (33 : ℚ) / 51200 := by
  norm_num

end BetaCurvature

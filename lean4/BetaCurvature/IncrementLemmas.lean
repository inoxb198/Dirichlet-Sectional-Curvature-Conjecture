import Mathlib

/-!
# Order-theoretic formalization of the three-coordinate increment step

The preprint derives the three-coordinate estimate by splitting an increment
into two two-coordinate increments and comparing both with the increment at
`(a,c)`.  This module formalizes that deduction independently of the analytic
proof that the reciprocal-trigamma increment has the required monotonicity and
lower bound.
-/

namespace BetaCurvature

/-- The additive increment associated with a real-valued function. -/
def additiveIncrement (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  f (x + y) - f x - f y

/--
Two-increment lower bounds imply the corresponding three-coordinate lower
bound, provided the increment is monotone in each coordinate and strictly
monotone in its first coordinate when required.
-/
theorem three_coordinate_increment_lower_bound
    {f phi : ℝ → ℝ} {a b c : ℝ}
    (hbc : c ≤ b) (hbpos : 0 < b)
    (hmono_right : ∀ x y z : ℝ, y ≤ z →
      additiveIncrement f x y ≤ additiveIncrement f x z)
    (hstrict_left : ∀ x y z : ℝ, x < y →
      additiveIncrement f x z < additiveIncrement f y z)
    (htwo : additiveIncrement f a c > phi a * phi c / 4) :
    f (a + b + c) - f a - f b - f c > phi a * phi c / 2 := by
  have hfirst : additiveIncrement f a c ≤ additiveIncrement f a b :=
    hmono_right a c b hbc
  have hab : a < a + b := by linarith
  have hsecond : additiveIncrement f a c < additiveIncrement f (a + b) c :=
    hstrict_left a (a + b) c hab
  have hsum :
      2 * additiveIncrement f a c <
        additiveIncrement f a b + additiveIncrement f (a + b) c := by
    linarith
  have hbase : phi a * phi c / 2 < 2 * additiveIncrement f a c := by
    linarith
  calc
    phi a * phi c / 2 < 2 * additiveIncrement f a c := hbase
    _ < additiveIncrement f a b + additiveIncrement f (a + b) c := hsum
    _ = f (a + b + c) - f a - f b - f c := by
      unfold additiveIncrement
      ring

/--
The increment splitting identity used above is exact and does not require any
monotonicity or positivity assumptions.
-/
theorem three_coordinate_increment_split
    (f : ℝ → ℝ) (a b c : ℝ) :
    f (a + b + c) - f a - f b - f c =
      additiveIncrement f a b + additiveIncrement f (a + b) c := by
  unfold additiveIncrement
  ring

end BetaCurvature

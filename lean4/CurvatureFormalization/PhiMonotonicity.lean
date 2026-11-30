import CurvatureFormalization.PhiPrimeCertificate
import CurvatureFormalization.IntervalCertificates

/-!
# Global positivity of φ' and monotonicity of the increment

The small, compact, and large regimes are joined to prove `φ'(x)>0` for every
positive `x`.  The compact regime is supplied by the finite exact-rational
certificate in `PhiPrimeCertificate.lean`; the other two regimes are analytic
series estimates.  From this, the mean-value theorem yields that `φ` is
strictly increasing and that the additive increment
`Δ(a,b)=f(a+b)-f(a)-f(b)` is increasing in each positive argument.

These theorems concern the explicit reciprocal-power series model.  No claim
is made here about a separately imported special-function implementation.
-/

namespace BetaCurvature

/-- The three regional proofs give `φ'(x)>0` on the entire positive axis. -/
theorem phiPrimeSeriesModel_pos_all {x : ℝ} (hx : 0 < x) :
    0 < phiPrimeSeriesModel x := by
  by_cases hsmall : x ≤ (1 : ℝ) / 20
  · exact phiPrimeSeriesModel_pos_small hx hsmall
  · have hxlo : (1 : ℝ) / 20 ≤ x := le_of_lt (lt_of_not_ge hsmall)
    by_cases hmid : x ≤ 2
    · exact CurvatureFormalization.phiPrimeSeriesModel_pos_compact hxlo hmid
    · exact phiPrimeSeriesModel_pos_large (le_of_lt (lt_of_not_ge hmid))

/-- `φ` is strictly increasing on the positive half-line. -/
theorem phiSeriesModel_strictMonoOn_positive :
    StrictMonoOn phiSeriesModel (Set.Ioi (0 : ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
  · intro x hx
    have hxpos : 0 < x := by simpa using hx
    exact (phiSeriesModel_hasDerivAt hxpos).continuousAt.continuousWithinAt
  · intro x hx
    have hxpos : 0 < x := by simpa [interior_Ioi] using hx
    have hderiv : deriv phiSeriesModel x = phiPrimeSeriesModel x :=
      (phiSeriesModel_hasDerivAt hxpos).deriv
    rw [hderiv]
    exact phiPrimeSeriesModel_pos_all hxpos

/-- Monotonicity with a non-strict input order, on positive arguments. -/
theorem phiSeriesModel_le_of_le_positive
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) :
    phiSeriesModel x ≤ phiSeriesModel y := by
  by_cases hEq : x = y
  · simpa [hEq]
  · have hlt : x < y := lt_of_le_of_ne hxy hEq
    exact le_of_lt (phiSeriesModel_strictMonoOn_positive
      (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hy) hlt)

/-- Symmetry of the two-coordinate additive increment. -/
theorem additiveIncrement_comm (f : ℝ → ℝ) (x y : ℝ) :
    CurvatureFormalization.additiveIncrement f x y =
      CurvatureFormalization.additiveIncrement f y x := by
  unfold CurvatureFormalization.additiveIncrement
  ring

/-- The additive increment increases in its first argument on positive inputs. -/
theorem additiveIncrement_mono_left
    {x₀ x₁ y : ℝ} (hx₀ : 0 < x₀) (hxx : x₀ ≤ x₁) (hy : 0 < y) :
    CurvatureFormalization.additiveIncrement fSeriesModel x₀ y ≤
      CurvatureFormalization.additiveIncrement fSeriesModel x₁ y := by
  let g : ℝ → ℝ := fun z => fSeriesModel (z + y) - fSeriesModel z
  have hgcont : ContinuousOn g (Set.Ioi (0 : ℝ)) := by
    intro z hz
    have hzpos : 0 < z := by simpa using hz
    change ContinuousWithinAt
      (fun w : ℝ => fSeriesModel (w + y) - fSeriesModel w)
      (Set.Ioi (0 : ℝ)) z
    have hinner : HasDerivAt (fun w : ℝ => w + y) 1 z := by
      simpa using (hasDerivAt_id z).add_const y
    have hshift : HasDerivAt (fun w : ℝ => fSeriesModel (w + y)) (phiSeriesModel (z + y)) z := by
      simpa using (fSeriesModel_hasDerivAt (add_pos hzpos hy)).comp z hinner
    exact hshift.continuousAt.continuousWithinAt.sub
      (fSeriesModel_hasDerivAt hzpos).continuousAt.continuousWithinAt
  have hgderiv : ∀ z ∈ interior (Set.Ioi (0 : ℝ)), 0 < deriv g z := by
    intro z hz
    have hzpos : 0 < z := by simpa [interior_Ioi] using hz
    have hzplus : 0 < z + y := add_pos hzpos hy
    have hinner : HasDerivAt (fun w : ℝ => w + y) 1 z := by
      simpa using (hasDerivAt_id z).add_const y
    have hshift0 := (fSeriesModel_hasDerivAt hzplus).comp z hinner
    have hshift : HasDerivAt
        (fun w : ℝ => fSeriesModel (w + y)) (phiSeriesModel (z + y)) z := by
      simpa using hshift0
    have hsub : HasDerivAt g
        (phiSeriesModel (z + y) - phiSeriesModel z) z := by
      simpa [g] using hshift.sub (fSeriesModel_hasDerivAt hzpos)
    have hderiv : deriv g z = phiSeriesModel (z + y) - phiSeriesModel z := hsub.deriv
    rw [hderiv]
    have hlt : z < z + y := by linarith
    exact sub_pos.mpr
      (phiSeriesModel_strictMonoOn_positive
        (Set.mem_Ioi.mpr hzpos)
        (Set.mem_Ioi.mpr hzplus) hlt)
  have hgmono : StrictMonoOn g (Set.Ioi (0 : ℝ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) hgcont hgderiv
  have hx₁ : 0 < x₁ := lt_of_lt_of_le hx₀ hxx
  have hgxy : g x₀ ≤ g x₁ := by
    by_cases hEq : x₀ = x₁
    · subst x₁
      rfl
    · have hlt : x₀ < x₁ := lt_of_le_of_ne hxx hEq
      exact le_of_lt (hgmono (Set.mem_Ioi.mpr hx₀) (Set.mem_Ioi.mpr hx₁) hlt)
  unfold CurvatureFormalization.additiveIncrement
  dsimp [g] at hgxy
  linarith

/-- The additive increment increases in its second argument by symmetry. -/
theorem additiveIncrement_mono_right
    {x y₀ y₁ : ℝ} (hx : 0 < x) (hy₀ : 0 < y₀) (hyy : y₀ ≤ y₁) :
    CurvatureFormalization.additiveIncrement fSeriesModel x y₀ ≤
      CurvatureFormalization.additiveIncrement fSeriesModel x y₁ := by
  rw [additiveIncrement_comm fSeriesModel x y₀,
      additiveIncrement_comm fSeriesModel x y₁]
  exact additiveIncrement_mono_left hy₀ hyy hx

end BetaCurvature

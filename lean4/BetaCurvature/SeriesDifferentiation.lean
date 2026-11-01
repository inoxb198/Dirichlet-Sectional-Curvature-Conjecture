import Mathlib
import BetaCurvature.TrigammaTailBounds

/-!
# Termwise differentiation of the reciprocal-power series models

This module proves, from local uniform summable derivative bounds, that the
reciprocal-square series model is differentiable on `(0,∞)` and that its
derivative is the corresponding reciprocal-cube series.  It also proves the
analogous identity for the cube series and a reciprocal-series derivative
formula.  These results concern the explicitly defined series models.  They
do not identify the series with Mathlib's named `trigamma` function, nor do
they establish the two-variable positivity certificates in the preprint.
-/

open Set

namespace BetaCurvature

noncomputable section

/-- One reciprocal fourth-power term. -/
def reciprocalFourthTerm (x : ℝ) (k : ℕ) : ℝ :=
  1 / (x + (k : ℝ)) ^ 4

/-- The absolute-power version used to invoke the shifted p-series theorem. -/
def reciprocalFourthRpowTerm (x : ℝ) (k : ℕ) : ℝ :=
  1 / |(k : ℝ) + x| ^ (4 : ℝ)

/-- The shifted reciprocal-fourth-power p-series is summable. -/
theorem summable_reciprocalFourthRpowTerm (x : ℝ) :
    Summable (reciprocalFourthRpowTerm x) := by
  exact (Real.summable_one_div_nat_add_rpow x 4).2 (by norm_num)

/-- The natural-power and real-power forms of the fourth-power term agree. -/
theorem reciprocalFourthRpowTerm_eq_term
    {x : ℝ} (hx : 0 < x) (k : ℕ) :
    reciprocalFourthRpowTerm x k = reciprocalFourthTerm x k := by
  have hbase : 0 < (k : ℝ) + x := by positivity
  have hpow : ((k : ℝ) + x) ^ (4 : ℝ) = (x + (k : ℝ)) ^ 4 := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  unfold reciprocalFourthRpowTerm reciprocalFourthTerm
  rw [abs_of_pos hbase, hpow]

/-- Summability of the fourth-power series on the positive half-line. -/
theorem summable_reciprocalFourthTerm
    {x : ℝ} (hx : 0 < x) : Summable (reciprocalFourthTerm x) := by
  apply (summable_reciprocalFourthRpowTerm x).congr
  intro k
  exact reciprocalFourthRpowTerm_eq_term hx k

/-- The convergent reciprocal-fourth-power series model. -/
noncomputable def reciprocalFourthSeries (x : ℝ) : ℝ :=
  ∑' k : ℕ, reciprocalFourthTerm x k

/-- One reciprocal fifth-power term. -/
def reciprocalFifthTerm (x : ℝ) (k : ℕ) : ℝ :=
  1 / (x + (k : ℝ)) ^ 5

/-- The absolute-power form used for the shifted p-series theorem. -/
def reciprocalFifthRpowTerm (x : ℝ) (k : ℕ) : ℝ :=
  1 / |(k : ℝ) + x| ^ (5 : ℝ)

/-- Summability of the shifted reciprocal-fifth-power series. -/
theorem summable_reciprocalFifthRpowTerm (x : ℝ) :
    Summable (reciprocalFifthRpowTerm x) := by
  exact (Real.summable_one_div_nat_add_rpow x 5).2 (by norm_num)

/-- The real-power and natural-power fifth terms agree for positive arguments. -/
theorem reciprocalFifthRpowTerm_eq_term
    {x : ℝ} (hx : 0 < x) (k : ℕ) :
    reciprocalFifthRpowTerm x k = reciprocalFifthTerm x k := by
  have hbase : 0 < (k : ℝ) + x := by positivity
  have hpow : ((k : ℝ) + x) ^ (5 : ℝ) = (x + (k : ℝ)) ^ 5 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  unfold reciprocalFifthRpowTerm reciprocalFifthTerm
  rw [abs_of_pos hbase, hpow]

/-- Summability of the natural-power reciprocal-fifth series on `(0,∞)`. -/
theorem summable_reciprocalFifthTerm
    {x : ℝ} (hx : 0 < x) : Summable (reciprocalFifthTerm x) := by
  apply (summable_reciprocalFifthRpowTerm x).congr
  intro k
  exact reciprocalFifthRpowTerm_eq_term hx k

/-- The convergent reciprocal-fifth-power series model. -/
noncomputable def reciprocalFifthSeries (x : ℝ) : ℝ :=
  ∑' k : ℕ, reciprocalFifthTerm x k

/-- A reciprocal-cube term is differentiable, with derivative a fourth-power term. -/
theorem reciprocalCubeTerm_hasDerivAt
    {x : ℝ} (hx : 0 < x) (k : ℕ) :
    HasDerivAt (fun y : ℝ => reciprocalCubeTerm y k)
      (-3 * reciprocalFourthTerm x k) x := by
  have hlin : HasDerivAt (fun y : ℝ => y + (k : ℝ)) 1 x := by
    simpa using (hasDerivAt_id x).add_const (k : ℝ)
  have hpow : HasDerivAt (fun y : ℝ => (y + (k : ℝ)) ^ 3)
      (3 * (x + (k : ℝ)) ^ 2) x := by
    simpa using hlin.pow 3
  have hbase : 0 < x + (k : ℝ) := by positivity
  have hden : (x + (k : ℝ)) ^ 3 ≠ 0 :=
    ne_of_gt (pow_pos hbase 3)
  have hinv := hpow.inv hden
  have hfun : (fun y : ℝ => reciprocalCubeTerm y k) =
      (fun y : ℝ => ((y + (k : ℝ)) ^ 3)⁻¹) := by
    funext y
    simp [reciprocalCubeTerm, one_div]
  have hcoef :
      -(3 * (x + (k : ℝ)) ^ 2) / ((x + (k : ℝ)) ^ 3) ^ 2 =
        -3 * reciprocalFourthTerm x k := by
    unfold reciprocalFourthTerm
    field_simp [ne_of_gt hbase]
    ring
  rw [hfun, ← hcoef]
  exact hinv

/-- A reciprocal-square term is differentiable, with derivative a cube term. -/
theorem reciprocalSquareTerm_hasDerivAt
    {x : ℝ} (hx : 0 < x) (k : ℕ) :
    HasDerivAt (fun y : ℝ => reciprocalSquareTerm y k)
      (-2 * reciprocalCubeTerm x k) x := by
  have hlin : HasDerivAt (fun y : ℝ => y + (k : ℝ)) 1 x := by
    simpa using (hasDerivAt_id x).add_const (k : ℝ)
  have hpow : HasDerivAt (fun y : ℝ => (y + (k : ℝ)) ^ 2)
      (2 * (x + (k : ℝ))) x := by
    simpa using hlin.pow 2
  have hbase : 0 < x + (k : ℝ) := by positivity
  have hden : (x + (k : ℝ)) ^ 2 ≠ 0 :=
    ne_of_gt (pow_pos hbase 2)
  have hinv := hpow.inv hden
  have hfun : (fun y : ℝ => reciprocalSquareTerm y k) =
      (fun y : ℝ => ((y + (k : ℝ)) ^ 2)⁻¹) := by
    funext y
    simp [reciprocalSquareTerm, one_div]
  have hcoef :
      -(2 * (x + (k : ℝ))) / ((x + (k : ℝ)) ^ 2) ^ 2 =
        -2 * reciprocalCubeTerm x k := by
    unfold reciprocalCubeTerm
    field_simp [ne_of_gt hbase]
    ring
  rw [hfun, ← hcoef]
  exact hinv

/-- The reciprocal-cube term decreases with its positive base. -/
theorem reciprocalCubeTerm_antitone
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (k : ℕ) :
    reciprocalCubeTerm v k ≤ reciprocalCubeTerm u k := by
  have ha : 0 < u + (k : ℝ) := by positivity
  have hb : 0 < v + (k : ℝ) := by linarith
  have hab : u + (k : ℝ) ≤ v + (k : ℝ) := by linarith
  have hcube : (u + (k : ℝ)) ^ 3 ≤ (v + (k : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (le_of_lt ha) hab 3
  unfold reciprocalCubeTerm
  rw [div_le_div_iff₀ (pow_pos hb 3) (pow_pos ha 3)]
  linarith

/--
Termwise differentiation of the reciprocal-square series.  The derivative
series converges uniformly on each half-line `(x/2,∞)` because its absolute
terms are bounded by twice the summable reciprocal-cube series at `x/2`.
-/
theorem hasDerivAt_trigammaSeries
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt trigammaSeries
      (∑' k : ℕ, (-2 : ℝ) * reciprocalCubeTerm x k) x := by
  let g : ℕ → ℝ → ℝ := fun k y => reciprocalSquareTerm y k
  let g' : ℕ → ℝ → ℝ := fun k y => (-2 : ℝ) * reciprocalCubeTerm y k
  let t : Set ℝ := Set.Ioi (x / 2)
  let u : ℕ → ℝ := fun k => 2 * reciprocalCubeTerm (x / 2) k
  have hxhalf : 0 < x / 2 := by linarith
  have hu : Summable u := by
    simpa [u, smul_eq_mul] using
      (Summable.const_smul (2 : ℝ) (summable_reciprocalCubeTerm hxhalf))
  have htOpen : IsOpen t := isOpen_Ioi
  have htPre : IsPreconnected t := isPreconnected_Ioi
  have hxmem : x ∈ t := by
    change x / 2 < x
    linarith
  have hs0 : Summable (fun k : ℕ => g k x) :=
    summable_reciprocalSquareTerm hx
  have hderiv : ∀ k y, y ∈ t → HasDerivAt (g k) (g' k y) y := by
    intro k y hy
    have hyhalf : x / 2 < y := hy
    have hypos : 0 < y := by linarith
    exact reciprocalSquareTerm_hasDerivAt hypos k
  have hbound : ∀ k y, y ∈ t → ‖g' k y‖ ≤ u k := by
    intro k y hy
    have hyhalf : x / 2 < y := hy
    have hypos : 0 < y := by linarith
    have hterm : 0 ≤ reciprocalCubeTerm y k := by
      unfold reciprocalCubeTerm
      positivity
    have htermMono : reciprocalCubeTerm y k ≤ reciprocalCubeTerm (x / 2) k :=
      reciprocalCubeTerm_antitone hxhalf (le_of_lt hyhalf) k
    have hnorm : ‖g' k y‖ = 2 * reciprocalCubeTerm y k := by
      change ‖(-2 : ℝ) * reciprocalCubeTerm y k‖ = 2 * reciprocalCubeTerm y k
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hterm]
      norm_num
    calc
      ‖g' k y‖ = 2 * reciprocalCubeTerm y k := hnorm
      _ ≤ 2 * reciprocalCubeTerm (x / 2) k :=
        mul_le_mul_of_nonneg_left htermMono (by norm_num)
      _ = u k := rfl
  have hsum := hasDerivAt_tsum_of_isPreconnected
    (u := u) hu htOpen htPre hderiv hbound hxmem hs0 hxmem
  exact hsum

/-- A reciprocal-fourth-power term differentiates to a fifth-power term. -/
theorem reciprocalFourthTerm_hasDerivAt
    {x : ℝ} (hx : 0 < x) (k : ℕ) :
    HasDerivAt (fun y : ℝ => reciprocalFourthTerm y k)
      (-4 * reciprocalFifthTerm x k) x := by
  have hlin : HasDerivAt (fun y : ℝ => y + (k : ℝ)) 1 x := by
    simpa using (hasDerivAt_id x).add_const (k : ℝ)
  have hpow : HasDerivAt (fun y : ℝ => (y + (k : ℝ)) ^ 4)
      (4 * (x + (k : ℝ)) ^ 3) x := by
    simpa using hlin.pow 4
  have hbase : 0 < x + (k : ℝ) := by positivity
  have hden : (x + (k : ℝ)) ^ 4 ≠ 0 :=
    ne_of_gt (pow_pos hbase 4)
  have hinv := hpow.inv hden
  have hfun : (fun y : ℝ => reciprocalFourthTerm y k) =
      (fun y : ℝ => ((y + (k : ℝ)) ^ 4)⁻¹) := by
    funext y
    simp [reciprocalFourthTerm, one_div]
  have hcoef :
      -(4 * (x + (k : ℝ)) ^ 3) / ((x + (k : ℝ)) ^ 4) ^ 2 =
        -4 * reciprocalFifthTerm x k := by
    unfold reciprocalFifthTerm
    field_simp [ne_of_gt hbase]
    ring
  rw [hfun, ← hcoef]
  exact hinv

/-- Reciprocal fifth-power terms decrease with their positive base. -/
theorem reciprocalFifthTerm_antitone
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (k : ℕ) :
    reciprocalFifthTerm v k ≤ reciprocalFifthTerm u k := by
  have ha : 0 < u + (k : ℝ) := by positivity
  have hb : 0 < v + (k : ℝ) := by linarith
  have hab : u + (k : ℝ) ≤ v + (k : ℝ) := by linarith
  have hpow : (u + (k : ℝ)) ^ 5 ≤ (v + (k : ℝ)) ^ 5 :=
    pow_le_pow_left₀ (le_of_lt ha) hab 5
  unfold reciprocalFifthTerm
  rw [div_le_div_iff₀ (pow_pos hb 5) (pow_pos ha 5)]
  linarith

/-- Reciprocal fourth-power terms decrease with their positive base. -/
theorem reciprocalFourthTerm_antitone
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (k : ℕ) :
    reciprocalFourthTerm v k ≤ reciprocalFourthTerm u k := by
  have ha : 0 < u + (k : ℝ) := by positivity
  have hb : 0 < v + (k : ℝ) := by linarith
  have hab : u + (k : ℝ) ≤ v + (k : ℝ) := by linarith
  have hpow : (u + (k : ℝ)) ^ 4 ≤ (v + (k : ℝ)) ^ 4 :=
    pow_le_pow_left₀ (le_of_lt ha) hab 4
  unfold reciprocalFourthTerm
  rw [div_le_div_iff₀ (pow_pos hb 4) (pow_pos ha 4)]
  linarith

/--
Termwise differentiation of the reciprocal-cube series. The derivative series
is uniformly dominated on `(x/2,∞)` by three times the summable reciprocal-
fourth-power series at `x/2`.
-/
theorem hasDerivAt_reciprocalCubeSeries
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt reciprocalCubeSeries
      (∑' k : ℕ, (-3 : ℝ) * reciprocalFourthTerm x k) x := by
  let g : ℕ → ℝ → ℝ := fun k y => reciprocalCubeTerm y k
  let g' : ℕ → ℝ → ℝ := fun k y => (-3 : ℝ) * reciprocalFourthTerm y k
  let t : Set ℝ := Set.Ioi (x / 2)
  let u : ℕ → ℝ := fun k => 3 * reciprocalFourthTerm (x / 2) k
  have hxhalf : 0 < x / 2 := by linarith
  have hu : Summable u := by
    simpa [u, smul_eq_mul] using
      (Summable.const_smul (3 : ℝ) (summable_reciprocalFourthTerm hxhalf))
  have htOpen : IsOpen t := isOpen_Ioi
  have htPre : IsPreconnected t := isPreconnected_Ioi
  have hxmem : x ∈ t := by
    change x / 2 < x
    linarith
  have hs0 : Summable (fun k : ℕ => g k x) :=
    summable_reciprocalCubeTerm hx
  have hderiv : ∀ k y, y ∈ t → HasDerivAt (g k) (g' k y) y := by
    intro k y hy
    have hyhalf : x / 2 < y := hy
    have hypos : 0 < y := by linarith
    exact reciprocalCubeTerm_hasDerivAt hypos k
  have hbound : ∀ k y, y ∈ t → ‖g' k y‖ ≤ u k := by
    intro k y hy
    have hyhalf : x / 2 < y := hy
    have hypos : 0 < y := by linarith
    have hterm : 0 ≤ reciprocalFourthTerm y k := by
      unfold reciprocalFourthTerm
      positivity
    have htermMono : reciprocalFourthTerm y k ≤ reciprocalFourthTerm (x / 2) k :=
      reciprocalFourthTerm_antitone hxhalf (le_of_lt hyhalf) k
    have hnorm : ‖g' k y‖ = 3 * reciprocalFourthTerm y k := by
      change ‖(-3 : ℝ) * reciprocalFourthTerm y k‖ = 3 * reciprocalFourthTerm y k
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hterm]
      norm_num
    calc
      ‖g' k y‖ = 3 * reciprocalFourthTerm y k := hnorm
      _ ≤ 3 * reciprocalFourthTerm (x / 2) k :=
        mul_le_mul_of_nonneg_left htermMono (by norm_num)
      _ = u k := rfl
  have hsum := hasDerivAt_tsum_of_isPreconnected
    (u := u) hu htOpen htPre hderiv hbound hxmem hs0 hxmem
  exact hsum

/-- Termwise differentiation of the reciprocal-fourth-power series. -/
theorem hasDerivAt_reciprocalFourthSeries
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt reciprocalFourthSeries
      (∑' k : ℕ, (-4 : ℝ) * reciprocalFifthTerm x k) x := by
  let g : ℕ → ℝ → ℝ := fun k y => reciprocalFourthTerm y k
  let g' : ℕ → ℝ → ℝ := fun k y => (-4 : ℝ) * reciprocalFifthTerm y k
  let t : Set ℝ := Set.Ioi (x / 2)
  let u : ℕ → ℝ := fun k => 4 * reciprocalFifthTerm (x / 2) k
  have hxhalf : 0 < x / 2 := by linarith
  have hu : Summable u := by
    simpa [u, smul_eq_mul] using
      (Summable.const_smul (4 : ℝ) (summable_reciprocalFifthTerm hxhalf))
  have htOpen : IsOpen t := isOpen_Ioi
  have htPre : IsPreconnected t := isPreconnected_Ioi
  have hxmem : x ∈ t := by
    change x / 2 < x
    linarith
  have hs0 : Summable (fun k : ℕ => g k x) :=
    summable_reciprocalFourthTerm hx
  have hderiv : ∀ k y, y ∈ t → HasDerivAt (g k) (g' k y) y := by
    intro k y hy
    have hyhalf : x / 2 < y := hy
    have hypos : 0 < y := by linarith
    exact reciprocalFourthTerm_hasDerivAt hypos k
  have hbound : ∀ k y, y ∈ t → ‖g' k y‖ ≤ u k := by
    intro k y hy
    have hyhalf : x / 2 < y := hy
    have hypos : 0 < y := by linarith
    have hterm : 0 ≤ reciprocalFifthTerm y k := by
      unfold reciprocalFifthTerm
      positivity
    have htermMono : reciprocalFifthTerm y k ≤ reciprocalFifthTerm (x / 2) k :=
      reciprocalFifthTerm_antitone hxhalf (le_of_lt hyhalf) k
    have hnorm : ‖g' k y‖ = 4 * reciprocalFifthTerm y k := by
      change ‖(-4 : ℝ) * reciprocalFifthTerm y k‖ = 4 * reciprocalFifthTerm y k
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hterm]
      norm_num
    calc
      ‖g' k y‖ = 4 * reciprocalFifthTerm y k := hnorm
      _ ≤ 4 * reciprocalFifthTerm (x / 2) k :=
        mul_le_mul_of_nonneg_left htermMono (by norm_num)
      _ = u k := rfl
  have hsum := hasDerivAt_tsum_of_isPreconnected
    (u := u) hu htOpen htPre hderiv hbound hxmem hs0 hxmem
  exact hsum

/-- Pull a constant scalar through the convergent reciprocal-cube series. -/
theorem tsum_neg_two_reciprocalCubeTerm
    {x : ℝ} (hx : 0 < x) :
    (∑' k : ℕ, (-2 : ℝ) * reciprocalCubeTerm x k) =
      (-2 : ℝ) * reciprocalCubeSeries x := by
  simpa [smul_eq_mul, reciprocalCubeSeries] using
    (Summable.tsum_const_smul (-2 : ℝ) (summable_reciprocalCubeTerm hx))

/-- Pull the factor `-3` through the convergent reciprocal-fourth-power series. -/
theorem tsum_neg_three_reciprocalFourthTerm
    {x : ℝ} (hx : 0 < x) :
    (∑' k : ℕ, (-3 : ℝ) * reciprocalFourthTerm x k) =
      (-3 : ℝ) * reciprocalFourthSeries x := by
  simpa [smul_eq_mul, reciprocalFourthSeries] using
    (Summable.tsum_const_smul (-3 : ℝ) (summable_reciprocalFourthTerm hx))

/-- Pull the factor `-4` through the convergent reciprocal-fifth-power series. -/
theorem tsum_neg_four_reciprocalFifthTerm
    {x : ℝ} (hx : 0 < x) :
    (∑' k : ℕ, (-4 : ℝ) * reciprocalFifthTerm x k) =
      (-4 : ℝ) * reciprocalFifthSeries x := by
  simpa [smul_eq_mul, reciprocalFifthSeries] using
    (Summable.tsum_const_smul (-4 : ℝ) (summable_reciprocalFifthTerm hx))

/-- The derivative of the reciprocal-fourth-power series model is `-4 S₅`. -/
theorem hasDerivAt_reciprocalFourthSeries_simple
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt reciprocalFourthSeries
      (-4 * reciprocalFifthSeries x) x := by
  have hs := hasDerivAt_reciprocalFourthSeries hx
  rw [tsum_neg_four_reciprocalFifthTerm hx] at hs
  exact hs

/-- The derivative of the reciprocal-square series model is `-2 S₃`. -/
theorem hasDerivAt_trigammaSeries_simple
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt trigammaSeries
      (-2 * reciprocalCubeSeries x) x := by
  have hs := hasDerivAt_trigammaSeries hx
  rw [tsum_neg_two_reciprocalCubeTerm hx] at hs
  exact hs

/-- The derivative of the reciprocal-cube series model is `-3 S₄`. -/
theorem hasDerivAt_reciprocalCubeSeries_simple
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt reciprocalCubeSeries
      (-3 * reciprocalFourthSeries x) x := by
  have hs := hasDerivAt_reciprocalCubeSeries hx
  rw [tsum_neg_three_reciprocalFourthTerm hx] at hs
  exact hs

/-- The reciprocal series model has derivative `2 S₃ / S₂²`. -/
theorem hasDerivAt_reciprocalTrigammaSeries
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => reciprocalTrigammaSeries y)
      (2 * reciprocalCubeSeries x / (trigammaSeries x) ^ 2) x := by
  have hs := hasDerivAt_trigammaSeries_simple hx
  have hpos : trigammaSeries x ≠ 0 := ne_of_gt (trigammaSeries_pos hx)
  have hinv := hs.inv hpos
  have hfun : (fun y : ℝ => reciprocalTrigammaSeries y) =
      (fun y : ℝ => (trigammaSeries y)⁻¹) := by
    funext y
    simp [reciprocalTrigammaSeries, one_div]
  have hcoeff : -(-2 * reciprocalCubeSeries x) / (trigammaSeries x) ^ 2 =
      2 * reciprocalCubeSeries x / (trigammaSeries x) ^ 2 := by
    field_simp [hpos]
    ring
  rw [hfun, ← hcoeff]
  exact hinv

/-- The reciprocal-series derivative is differentiable once `S₃` and `S₂` are. -/
theorem hasDerivAt_derivativeSeries_formula
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ =>
      2 * reciprocalCubeSeries y / (trigammaSeries y) ^ 2)
      (-(6 * reciprocalFourthSeries x) / (trigammaSeries x) ^ 2
        + (8 * (reciprocalCubeSeries x) ^ 2) / (trigammaSeries x) ^ 3) x := by
  have hS : HasDerivAt trigammaSeries
      (-2 * reciprocalCubeSeries x) x := hasDerivAt_trigammaSeries_simple hx
  have hC : HasDerivAt reciprocalCubeSeries
      (-3 * reciprocalFourthSeries x) x := hasDerivAt_reciprocalCubeSeries_simple hx
  have hSpos : 0 < trigammaSeries x := trigammaSeries_pos hx
  have hSne : trigammaSeries x ≠ 0 := ne_of_gt hSpos
  have hS2 : HasDerivAt (fun y : ℝ => (trigammaSeries y) ^ 2)
      (2 * trigammaSeries x * (-2 * reciprocalCubeSeries x)) x := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hS.pow 2
  have hInvRaw := hS2.inv (ne_of_gt (pow_pos hSpos 2))
  have hInvCoeff :
      -(2 * trigammaSeries x * (-2 * reciprocalCubeSeries x)) /
          ((trigammaSeries x) ^ 2) ^ 2 =
        4 * reciprocalCubeSeries x / (trigammaSeries x) ^ 3 := by
    field_simp [hSne]
    ring
  have hInv : HasDerivAt (fun y : ℝ => ((trigammaSeries y) ^ 2)⁻¹)
      (4 * reciprocalCubeSeries x / (trigammaSeries x) ^ 3) x := by
    rw [← hInvCoeff]
    exact hInvRaw
  have hprod := hC.mul hInv
  have hconst := hprod.const_mul 2
  have hfun :
      (fun y : ℝ => 2 * reciprocalCubeSeries y / (trigammaSeries y) ^ 2) =
      (fun y : ℝ => 2 * (reciprocalCubeSeries y * ((trigammaSeries y) ^ 2)⁻¹)) := by
    funext y
    ring
  have hcoeff :
      2 * ((-3 * reciprocalFourthSeries x) * ((trigammaSeries x) ^ 2)⁻¹ +
        reciprocalCubeSeries x * (4 * reciprocalCubeSeries x / (trigammaSeries x) ^ 3)) =
        -(6 * reciprocalFourthSeries x) / (trigammaSeries x) ^ 2 +
          (8 * (reciprocalCubeSeries x) ^ 2) / (trigammaSeries x) ^ 3 := by
    field_simp [hSne]
    ring
  rw [hfun, ← hcoeff]
  exact hconst

/--
The derivative of the second-derivative expression for the reciprocal-square
series model.  In the notation of the preprint, this proves the algebraic
series identity for `ϕ''`, namely
`24 S₅/S₂² - 72 S₃ S₄/S₂³ + 48 S₃³/S₂⁴`.
This is a theorem about the explicitly defined series model, not yet an
identification with an external named trigamma API.
-/
theorem hasDerivAt_phiSecondDerivativeSeries_formula
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun y : ℝ =>
        -(6 * reciprocalFourthSeries y) / (trigammaSeries y) ^ 2
          + (8 * (reciprocalCubeSeries y) ^ 2) / (trigammaSeries y) ^ 3)
      (24 * reciprocalFifthSeries x / (trigammaSeries x) ^ 2
        - 72 * reciprocalCubeSeries x * reciprocalFourthSeries x / (trigammaSeries x) ^ 3
        + 48 * (reciprocalCubeSeries x) ^ 3 / (trigammaSeries x) ^ 4) x := by
  have hS : HasDerivAt trigammaSeries
      (-2 * reciprocalCubeSeries x) x := hasDerivAt_trigammaSeries_simple hx
  have hC : HasDerivAt reciprocalCubeSeries
      (-3 * reciprocalFourthSeries x) x := hasDerivAt_reciprocalCubeSeries_simple hx
  have hF : HasDerivAt reciprocalFourthSeries
      (-4 * reciprocalFifthSeries x) x := hasDerivAt_reciprocalFourthSeries_simple hx
  have hSpos : 0 < trigammaSeries x := trigammaSeries_pos hx
  have hSne : trigammaSeries x ≠ 0 := ne_of_gt hSpos
  have hS2 : HasDerivAt (fun y : ℝ => (trigammaSeries y) ^ 2)
      (2 * trigammaSeries x * (-2 * reciprocalCubeSeries x)) x := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hS.pow 2
  have hInv2Raw := hS2.inv (ne_of_gt (pow_pos hSpos 2))
  have hInv2Coeff :
      -(2 * trigammaSeries x * (-2 * reciprocalCubeSeries x)) /
          ((trigammaSeries x) ^ 2) ^ 2 =
        4 * reciprocalCubeSeries x / (trigammaSeries x) ^ 3 := by
    field_simp [hSne]
    ring
  have hInv2 : HasDerivAt (fun y : ℝ => ((trigammaSeries y) ^ 2)⁻¹)
      (4 * reciprocalCubeSeries x / (trigammaSeries x) ^ 3) x := by
    rw [← hInv2Coeff]
    exact hInv2Raw
  have hS3 : HasDerivAt (fun y : ℝ => (trigammaSeries y) ^ 3)
      (3 * (trigammaSeries x) ^ 2 * (-2 * reciprocalCubeSeries x)) x := by
    simpa using hS.pow 3
  have hInv3Raw := hS3.inv (ne_of_gt (pow_pos hSpos 3))
  have hInv3Coeff :
      -(3 * (trigammaSeries x) ^ 2 * (-2 * reciprocalCubeSeries x)) /
          ((trigammaSeries x) ^ 3) ^ 2 =
        6 * reciprocalCubeSeries x / (trigammaSeries x) ^ 4 := by
    field_simp [hSne]
    ring
  have hInv3 : HasDerivAt (fun y : ℝ => ((trigammaSeries y) ^ 3)⁻¹)
      (6 * reciprocalCubeSeries x / (trigammaSeries x) ^ 4) x := by
    rw [← hInv3Coeff]
    exact hInv3Raw
  have hS3sq : HasDerivAt (fun y : ℝ => (reciprocalCubeSeries y) ^ 2)
      (2 * reciprocalCubeSeries x * (-3 * reciprocalFourthSeries x)) x := by
    simpa using hC.pow 2
  have htermA := (hF.mul hInv2).const_mul (-6 : ℝ)
  have htermB := (hS3sq.mul hInv3).const_mul (8 : ℝ)
  have hsum := htermA.add htermB
  have hfun :
      (fun y : ℝ =>
        -(6 * reciprocalFourthSeries y) / (trigammaSeries y) ^ 2 +
          (8 * (reciprocalCubeSeries y) ^ 2) / (trigammaSeries y) ^ 3) =
      (fun y : ℝ =>
        (-6 : ℝ) * (reciprocalFourthSeries y * ((trigammaSeries y) ^ 2)⁻¹) +
          8 * ((reciprocalCubeSeries y) ^ 2 * ((trigammaSeries y) ^ 3)⁻¹)) := by
    funext y
    ring
  have hcoeff :
      (-6 : ℝ) *
          ((-4 * reciprocalFifthSeries x) * ((trigammaSeries x) ^ 2)⁻¹ +
            reciprocalFourthSeries x * (4 * reciprocalCubeSeries x /
              (trigammaSeries x) ^ 3)) +
        8 * ((2 * reciprocalCubeSeries x * (-3 * reciprocalFourthSeries x)) *
              ((trigammaSeries x) ^ 3)⁻¹ +
            (reciprocalCubeSeries x) ^ 2 *
              (6 * reciprocalCubeSeries x / (trigammaSeries x) ^ 4)) =
        24 * reciprocalFifthSeries x / (trigammaSeries x) ^ 2
          - 72 * reciprocalCubeSeries x * reciprocalFourthSeries x /
            (trigammaSeries x) ^ 3
          + 48 * (reciprocalCubeSeries x) ^ 3 / (trigammaSeries x) ^ 4 := by
    field_simp [hSne]
    ring
  rw [hfun, ← hcoeff]
  exact hsum

end
end BetaCurvature

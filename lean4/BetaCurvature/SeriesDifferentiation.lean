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
  unfold reciprocalFourthRpowTerm reciprocalFourthTerm
  rw [abs_of_pos hbase]
  rw [show x + (k : ℝ) = (k : ℝ) + x by ring]
  rw [← Real.rpow_natCast ((k : ℝ) + x) 4]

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
  unfold reciprocalFifthRpowTerm reciprocalFifthTerm
  rw [abs_of_pos hbase]
  rw [show x + (k : ℝ) = (k : ℝ) + x by ring]
  rw [← Real.rpow_natCast ((k : ℝ) + x) 5]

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
  have hpow0 := hlin.pow 3
  have hpow : HasDerivAt (fun y : ℝ => (y + (k : ℝ)) ^ 3)
      (3 * (x + (k : ℝ)) ^ 2) x := by
    simpa using hpow0
  have hbase : 0 < x + (k : ℝ) := by positivity
  have hden : (x + (k : ℝ)) ^ 3 ≠ 0 :=
    ne_of_gt (pow_pos hbase 3)
  have hinv := hpow.inv hden
  have hcoef :
      -(3 * (x + (k : ℝ)) ^ 2) / ((x + (k : ℝ)) ^ 3) ^ 2 =
        -3 * reciprocalFourthTerm x k := by
    unfold reciprocalFourthTerm
    field_simp [ne_of_gt hbase]
    <;> ring
  convert hinv using 1
  · ext y
    simp [reciprocalCubeTerm, div_eq_mul_inv]
  · exact hcoef

/-- A reciprocal-square term is differentiable, with derivative a cube term. -/
theorem reciprocalSquareTerm_hasDerivAt
    {x : ℝ} (hx : 0 < x) (k : ℕ) :
    HasDerivAt (fun y : ℝ => reciprocalSquareTerm y k)
      (-2 * reciprocalCubeTerm x k) x := by
  have hlin : HasDerivAt (fun y : ℝ => y + (k : ℝ)) 1 x := by
    simpa using (hasDerivAt_id x).add_const (k : ℝ)
  have hpow0 := hlin.pow 2
  have hpow : HasDerivAt (fun y : ℝ => (y + (k : ℝ)) ^ 2)
      (2 * (x + (k : ℝ))) x := by
    simpa using hpow0
  have hbase : 0 < x + (k : ℝ) := by positivity
  have hden : (x + (k : ℝ)) ^ 2 ≠ 0 :=
    ne_of_gt (pow_pos hbase 2)
  have hinv := hpow.inv hden
  have hcoef :
      -(2 * (x + (k : ℝ))) / ((x + (k : ℝ)) ^ 2) ^ 2 =
        -2 * reciprocalCubeTerm x k := by
    unfold reciprocalCubeTerm
    field_simp [ne_of_gt hbase]
    <;> ring
  convert hinv using 1
  · ext y
    simp [reciprocalSquareTerm, div_eq_mul_inv]
  · exact hcoef

/-- The reciprocal-cube term decreases with its positive base. -/
theorem reciprocalCubeTerm_antitone
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (k : ℕ) :
    reciprocalCubeTerm v k ≤ reciprocalCubeTerm u k := by
  let a : ℝ := u + (k : ℝ)
  let b : ℝ := v + (k : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hcube : a ^ 3 ≤ b ^ 3 := by
    have hdiff : 0 ≤ b - a := sub_nonneg.mpr hab
    have hid : b ^ 3 - a ^ 3 = (b - a) * (b ^ 2 + b * a + a ^ 2) := by ring
    rw [show a ^ 3 ≤ b ^ 3 ↔ 0 ≤ b ^ 3 - a ^ 3 by linarith]
    rw [hid]
    exact mul_nonneg hdiff (by positivity)
  unfold reciprocalCubeTerm
  change 1 / b ^ 3 ≤ 1 / a ^ 3
  apply (div_le_div_iff₀ (pow_pos hb 3) (pow_pos ha 3)).2
  nlinarith [hcube]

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
  have htOpen : IsOpen t := by
    dsimp [t]
    exact isOpen_Ioi
  have htPre : IsPreconnected t := by
    dsimp [t]
    exact isPreconnected_Ioi
  have hxmem : x ∈ t := by
    dsimp [t]
    linarith
  have hs0 : Summable (fun k : ℕ => g k x) := by
    simpa [g] using summable_reciprocalSquareTerm hx
  have hderiv : ∀ k y, y ∈ t → HasDerivAt (g k) (g' k y) y := by
    intro k y hy
    have hypos : 0 < y := by
      dsimp [t] at hy
      linarith
    simpa [g, g'] using reciprocalSquareTerm_hasDerivAt hypos k
  have hbound : ∀ k y, y ∈ t → ‖g' k y‖ ≤ u k := by
    intro k y hy
    have hyhalf : x / 2 < y := by
      dsimp [t] at hy
      exact hy
    have hterm : 0 ≤ reciprocalCubeTerm y k := by
      unfold reciprocalCubeTerm
      positivity
    have htermMono : reciprocalCubeTerm y k ≤ reciprocalCubeTerm (x / 2) k :=
      reciprocalCubeTerm_antitone hxhalf (le_of_lt hyhalf) k
    have hnorm : ‖g' k y‖ = 2 * reciprocalCubeTerm y k := by
      dsimp [g']
      rw [norm_mul]
      simp [Real.norm_eq_abs, abs_of_nonneg hterm]
    calc
      ‖g' k y‖ = 2 * reciprocalCubeTerm y k := hnorm
      _ ≤ 2 * reciprocalCubeTerm (x / 2) k :=
        mul_le_mul_of_nonneg_left htermMono (by norm_num)
      _ = u k := rfl
  have hsum := hasDerivAt_tsum_of_isPreconnected
    (u := u) hu htOpen htPre hderiv hbound hxmem hs0 hxmem
  simpa [g, trigammaSeries] using hsum

/-- A reciprocal-fourth-power term differentiates to a fifth-power term. -/
theorem reciprocalFourthTerm_hasDerivAt
    {x : ℝ} (hx : 0 < x) (k : ℕ) :
    HasDerivAt (fun y : ℝ => reciprocalFourthTerm y k)
      (-4 * reciprocalFifthTerm x k) x := by
  have hlin : HasDerivAt (fun y : ℝ => y + (k : ℝ)) 1 x := by
    simpa using (hasDerivAt_id x).add_const (k : ℝ)
  have hpow0 := hlin.pow 4
  have hpow : HasDerivAt (fun y : ℝ => (y + (k : ℝ)) ^ 4)
      (4 * (x + (k : ℝ)) ^ 3) x := by
    simpa using hpow0
  have hbase : 0 < x + (k : ℝ) := by positivity
  have hden : (x + (k : ℝ)) ^ 4 ≠ 0 :=
    ne_of_gt (pow_pos hbase 4)
  have hinv := hpow.inv hden
  have hcoef :
      -(4 * (x + (k : ℝ)) ^ 3) / ((x + (k : ℝ)) ^ 4) ^ 2 =
        -4 * reciprocalFifthTerm x k := by
    unfold reciprocalFifthTerm
    field_simp [ne_of_gt hbase]
    <;> ring
  convert hinv using 1
  · ext y
    simp [reciprocalFourthTerm, div_eq_mul_inv]
  · exact hcoef

/-- Reciprocal fifth-power terms decrease with their positive base. -/
theorem reciprocalFifthTerm_antitone
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (k : ℕ) :
    reciprocalFifthTerm v k ≤ reciprocalFifthTerm u k := by
  let a : ℝ := u + (k : ℝ)
  let b : ℝ := v + (k : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hpow : a ^ 5 ≤ b ^ 5 := by
    have hdiff : 0 ≤ b - a := sub_nonneg.mpr hab
    have hfact : b ^ 5 - a ^ 5 =
        (b - a) * (b ^ 4 + b ^ 3 * a + b ^ 2 * a ^ 2 + b * a ^ 3 + a ^ 4) := by ring
    rw [show a ^ 5 ≤ b ^ 5 ↔ 0 ≤ b ^ 5 - a ^ 5 by linarith]
    rw [hfact]
    exact mul_nonneg hdiff (by positivity)
  unfold reciprocalFifthTerm
  change 1 / b ^ 5 ≤ 1 / a ^ 5
  apply (div_le_div_iff₀ (pow_pos hb 5) (pow_pos ha 5)).2
  nlinarith [hpow]

/-- Reciprocal fourth-power terms decrease with their positive base. -/
theorem reciprocalFourthTerm_antitone
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (k : ℕ) :
    reciprocalFourthTerm v k ≤ reciprocalFourthTerm u k := by
  let a : ℝ := u + (k : ℝ)
  let b : ℝ := v + (k : ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have hpow : a ^ 4 ≤ b ^ 4 := by
    have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith [hab, ha, hb]
    have hprod : a ^ 2 * a ^ 2 ≤ b ^ 2 * b ^ 2 :=
      mul_le_mul hsq hsq (sq_nonneg a) (sq_nonneg b)
    simpa [pow_mul] using hprod
  unfold reciprocalFourthTerm
  change 1 / b ^ 4 ≤ 1 / a ^ 4
  apply (div_le_div_iff₀ (pow_pos hb 4) (pow_pos ha 4)).2
  nlinarith [hpow]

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
  have htOpen : IsOpen t := by
    dsimp [t]
    exact isOpen_Ioi
  have htPre : IsPreconnected t := by
    dsimp [t]
    exact isPreconnected_Ioi
  have hxmem : x ∈ t := by
    dsimp [t]
    linarith
  have hs0 : Summable (fun k : ℕ => g k x) := by
    simpa [g, reciprocalCubeSeries] using summable_reciprocalCubeTerm hx
  have hderiv : ∀ k y, y ∈ t → HasDerivAt (g k) (g' k y) y := by
    intro k y hy
    have hypos : 0 < y := by
      dsimp [t] at hy
      linarith
    simpa [g, g'] using reciprocalCubeTerm_hasDerivAt hypos k
  have hbound : ∀ k y, y ∈ t → ‖g' k y‖ ≤ u k := by
    intro k y hy
    have hyhalf : x / 2 < y := by
      dsimp [t] at hy
      exact hy
    have hterm : 0 ≤ reciprocalFourthTerm y k := by
      unfold reciprocalFourthTerm
      positivity
    have htermMono : reciprocalFourthTerm y k ≤ reciprocalFourthTerm (x / 2) k :=
      reciprocalFourthTerm_antitone hxhalf (le_of_lt hyhalf) k
    have hnorm : ‖g' k y‖ = 3 * reciprocalFourthTerm y k := by
      dsimp [g']
      rw [norm_mul]
      simp [Real.norm_eq_abs, abs_of_nonneg hterm]
    calc
      ‖g' k y‖ = 3 * reciprocalFourthTerm y k := hnorm
      _ ≤ 3 * reciprocalFourthTerm (x / 2) k :=
        mul_le_mul_of_nonneg_left htermMono (by norm_num)
      _ = u k := rfl
  have hsum := hasDerivAt_tsum_of_isPreconnected
    (u := u) hu htOpen htPre hderiv hbound hxmem hs0 hxmem
  simpa [g, reciprocalCubeSeries] using hsum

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
  have htOpen : IsOpen t := by
    dsimp [t]
    exact isOpen_Ioi
  have htPre : IsPreconnected t := by
    dsimp [t]
    exact isPreconnected_Ioi
  have hxmem : x ∈ t := by
    dsimp [t]
    linarith
  have hs0 : Summable (fun k : ℕ => g k x) := by
    simpa [g, reciprocalFourthSeries] using summable_reciprocalFourthTerm hx
  have hderiv : ∀ k y, y ∈ t → HasDerivAt (g k) (g' k y) y := by
    intro k y hy
    have hypos : 0 < y := by
      dsimp [t] at hy
      linarith
    simpa [g, g'] using reciprocalFourthTerm_hasDerivAt hypos k
  have hbound : ∀ k y, y ∈ t → ‖g' k y‖ ≤ u k := by
    intro k y hy
    have hyhalf : x / 2 < y := by
      dsimp [t] at hy
      exact hy
    have hterm : 0 ≤ reciprocalFifthTerm y k := by
      unfold reciprocalFifthTerm
      positivity
    have htermMono : reciprocalFifthTerm y k ≤ reciprocalFifthTerm (x / 2) k :=
      reciprocalFifthTerm_antitone hxhalf (le_of_lt hyhalf) k
    have hnorm : ‖g' k y‖ = 4 * reciprocalFifthTerm y k := by
      dsimp [g']
      rw [norm_mul]
      simp [Real.norm_eq_abs, abs_of_nonneg hterm]
    calc
      ‖g' k y‖ = 4 * reciprocalFifthTerm y k := hnorm
      _ ≤ 4 * reciprocalFifthTerm (x / 2) k :=
        mul_le_mul_of_nonneg_left htermMono (by norm_num)
      _ = u k := rfl
  have hsum := hasDerivAt_tsum_of_isPreconnected
    (u := u) hu htOpen htPre hderiv hbound hxmem hs0 hxmem
  simpa [g, reciprocalFourthSeries] using hsum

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
  have hcoeff : -(-2 * reciprocalCubeSeries x) / (trigammaSeries x) ^ 2 =
      2 * reciprocalCubeSeries x / (trigammaSeries x) ^ 2 := by
    field_simp [hpos]
    <;> ring
  convert hinv using 1
  · rfl
  · exact hcoeff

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
    <;> ring
  have hInv : HasDerivAt (fun y : ℝ => ((trigammaSeries y) ^ 2)⁻¹)
      (4 * reciprocalCubeSeries x / (trigammaSeries x) ^ 3) x := by
    convert hInvRaw using 1
    · rfl
    · exact hInvCoeff
  have hprod := hC.mul hInv
  have hconst := hprod.const_mul 2
  have hfun :
      (fun y : ℝ => 2 * (reciprocalCubeSeries y * ((trigammaSeries y) ^ 2)⁻¹)) =
      (fun y : ℝ => 2 * reciprocalCubeSeries y / (trigammaSeries y) ^ 2) := by
    funext y
    simp [div_eq_mul_inv]
  have hcoeff :
      2 * ((-3 * reciprocalFourthSeries x) * ((trigammaSeries x) ^ 2)⁻¹ +
        reciprocalCubeSeries x * (4 * reciprocalCubeSeries x / (trigammaSeries x) ^ 3)) =
        -(6 * reciprocalFourthSeries x) / (trigammaSeries x) ^ 2 +
          (8 * (reciprocalCubeSeries x) ^ 2) / (trigammaSeries x) ^ 3 := by
    field_simp [hSne]
    <;> ring
  convert hconst using 1
  · exact hfun
  · exact hcoeff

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
    <;> ring
  have hInv2 : HasDerivAt (fun y : ℝ => ((trigammaSeries y) ^ 2)⁻¹)
      (4 * reciprocalCubeSeries x / (trigammaSeries x) ^ 3) x := by
    convert hInv2Raw using 1
    · rfl
    · exact hInv2Coeff
  have hS3 : HasDerivAt (fun y : ℝ => (trigammaSeries y) ^ 3)
      (3 * (trigammaSeries x) ^ 2 * (-2 * reciprocalCubeSeries x)) x := by
    simpa using hS.pow 3
  have hInv3Raw := hS3.inv (ne_of_gt (pow_pos hSpos 3))
  have hInv3Coeff :
      -(3 * (trigammaSeries x) ^ 2 * (-2 * reciprocalCubeSeries x)) /
          ((trigammaSeries x) ^ 3) ^ 2 =
        6 * reciprocalCubeSeries x / (trigammaSeries x) ^ 4 := by
    field_simp [hSne]
    <;> ring
  have hInv3 : HasDerivAt (fun y : ℝ => ((trigammaSeries y) ^ 3)⁻¹)
      (6 * reciprocalCubeSeries x / (trigammaSeries x) ^ 4) x := by
    convert hInv3Raw using 1
    · rfl
    · exact hInv3Coeff
  have hS3sq : HasDerivAt (fun y : ℝ => (reciprocalCubeSeries y) ^ 2)
      (2 * reciprocalCubeSeries x * (-3 * reciprocalFourthSeries x)) x := by
    simpa using hC.pow 2
  have htermA := (hF.mul hInv2).const_mul (-6 : ℝ)
  have htermB := (hS3sq.mul hInv3).const_mul (8 : ℝ)
  have hfunA :
      (fun y : ℝ => (-6 : ℝ) *
        (reciprocalFourthSeries y * ((trigammaSeries y) ^ 2)⁻¹)) =
      (fun y : ℝ => -(6 * reciprocalFourthSeries y) / (trigammaSeries y) ^ 2) := by
    funext y
    simp [div_eq_mul_inv]
    <;> ring
  have hfunB :
      (fun y : ℝ => (8 : ℝ) *
        ((reciprocalCubeSeries y) ^ 2 * ((trigammaSeries y) ^ 3)⁻¹)) =
      (fun y : ℝ => (8 * (reciprocalCubeSeries y) ^ 2) / (trigammaSeries y) ^ 3) := by
    funext y
    simp [div_eq_mul_inv]
  have hcoeffA :
      (-6 : ℝ) *
        ((-4 * reciprocalFifthSeries x) * ((trigammaSeries x) ^ 2)⁻¹ +
          reciprocalFourthSeries x * (4 * reciprocalCubeSeries x /
            (trigammaSeries x) ^ 3)) =
        24 * reciprocalFifthSeries x / (trigammaSeries x) ^ 2
          - 24 * reciprocalCubeSeries x * reciprocalFourthSeries x /
            (trigammaSeries x) ^ 3 := by
    field_simp [hSne]
    <;> ring
  have hcoeffB :
      (8 : ℝ) *
        ((2 * reciprocalCubeSeries x * (-3 * reciprocalFourthSeries x)) *
            ((trigammaSeries x) ^ 3)⁻¹ +
          (reciprocalCubeSeries x) ^ 2 *
            (6 * reciprocalCubeSeries x / (trigammaSeries x) ^ 4)) =
        -48 * reciprocalCubeSeries x * reciprocalFourthSeries x /
            (trigammaSeries x) ^ 3
          + 48 * (reciprocalCubeSeries x) ^ 3 / (trigammaSeries x) ^ 4 := by
    field_simp [hSne]
    <;> ring
  have hsum := htermA.add htermB
  have hfun :
      (fun y : ℝ =>
        (-6 : ℝ) * (reciprocalFourthSeries y * ((trigammaSeries y) ^ 2)⁻¹) +
          8 * ((reciprocalCubeSeries y) ^ 2 * ((trigammaSeries y) ^ 3)⁻¹)) =
      (fun y : ℝ =>
        -(6 * reciprocalFourthSeries y) / (trigammaSeries y) ^ 2 +
          (8 * (reciprocalCubeSeries y) ^ 2) / (trigammaSeries y) ^ 3) := by
    funext y
    rw [hfunA, hfunB]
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
    rw [hcoeffA, hcoeffB]
    ring
  convert hsum using 1
  · exact hfun
  · exact hcoeff

end BetaCurvature

import BetaCurvature.SeriesDifferentiation

/-!
# Sharp rational tail enclosures for the reciprocal-power series

This module formalizes the signed Euler--Maclaurin-style tails used by the
independent exact-rational verifier for the compact certificates.  No
floating-point arithmetic occurs.  The remainder estimates are proved from
exact rational identities with positive polynomial numerators.

The estimates concern the explicitly defined series models `trigammaSeries`
and `reciprocalCubeSeries`.  This file does not identify those series with an
external special-function constant, and it does not by itself replay all
archived bivariate leaves.
-/

open Filter Finset Topology

namespace BetaCurvature

noncomputable section

/-- Two-term Bernoulli tail polynomial for the reciprocal-square series. -/
def squareEMMain (x : ℝ) : ℝ :=
  1 / x + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) - 1 / (30 * x ^ 5)

/-- Positive signed-remainder majorant for the reciprocal-square tail. -/
def squareEMBound (x : ℝ) : ℝ := 1 / (42 * x ^ 7)

/-- Exact one-step residual after the square-tail main polynomial. -/
def squareEMRemainder (x : ℝ) : ℝ :=
  1 / x ^ 2 - (squareEMMain x - squareEMMain (x + 1))

/-- Bernoulli tail polynomial for the reciprocal-cube series. -/
def cubeEMMain (x : ℝ) : ℝ :=
  1 / (2 * x ^ 2) + 1 / (2 * x ^ 3) + 1 / (4 * x ^ 4) - 1 / (12 * x ^ 6)

/-- Positive signed-remainder majorant for the reciprocal-cube tail. -/
def cubeEMBound (x : ℝ) : ℝ := 1 / (12 * x ^ 8)

/-- Exact one-step residual after the cube-tail main polynomial. -/
def cubeEMRemainder (x : ℝ) : ℝ :=
  1 / x ^ 3 - (cubeEMMain x - cubeEMMain (x + 1))

/-- Closed rational expression for the square residual. -/
theorem squareEMRemainder_formula {x : ℝ} (hx : 0 < x) :
    squareEMRemainder x =
      (5 * x ^ 2 + 5 * x + 1) / (30 * x ^ 5 * (x + 1) ^ 5) := by
  unfold squareEMRemainder squareEMMain
  have hx1 : x + 1 ≠ 0 := ne_of_gt (by linarith)
  field_simp [ne_of_gt hx, hx1]
  ring

/-- Closed rational expression for the square majorant gap minus its residual. -/
theorem squareEMBound_gap_sub_remainder_formula {x : ℝ} (hx : 0 < x) :
    squareEMBound x - squareEMBound (x + 1) - squareEMRemainder x =
      (63 * x ^ 4 + 126 * x ^ 3 + 98 * x ^ 2 + 35 * x + 5) /
        (210 * x ^ 7 * (x + 1) ^ 7) := by
  unfold squareEMBound squareEMRemainder squareEMMain
  have hx1 : x + 1 ≠ 0 := ne_of_gt (by linarith)
  field_simp [ne_of_gt hx, hx1]
  ring

/-- The square residual is strictly positive for every positive argument. -/
theorem squareEMRemainder_pos {x : ℝ} (hx : 0 < x) :
    0 < squareEMRemainder x := by
  rw [squareEMRemainder_formula hx]
  positivity

/-- The square residual is below the exact one-step majorant gap. -/
theorem squareEMRemainder_le_bound_gap {x : ℝ} (hx : 0 < x) :
    squareEMRemainder x ≤ squareEMBound x - squareEMBound (x + 1) := by
  have h := squareEMBound_gap_sub_remainder_formula hx
  have hpos : 0 <
      (63 * x ^ 4 + 126 * x ^ 3 + 98 * x ^ 2 + 35 * x + 5) /
        (210 * x ^ 7 * (x + 1) ^ 7) := by positivity
  have h' : 0 < squareEMBound x - squareEMBound (x + 1) - squareEMRemainder x := by
    rw [h]
    exact hpos
  linarith

/-- Closed rational expression for the cube residual. -/
theorem cubeEMRemainder_formula {x : ℝ} (hx : 0 < x) :
    cubeEMRemainder x = (2 * x + 1) ^ 3 / (12 * x ^ 6 * (x + 1) ^ 6) := by
  unfold cubeEMRemainder cubeEMMain
  have hx1 : x + 1 ≠ 0 := ne_of_gt (by linarith)
  field_simp [ne_of_gt hx, hx1]
  ring

/-- Closed rational expression for the cube majorant gap minus its residual. -/
theorem cubeEMBound_gap_sub_remainder_formula {x : ℝ} (hx : 0 < x) :
    cubeEMBound x - cubeEMBound (x + 1) - cubeEMRemainder x =
      (2 * x + 1) * (3 * x ^ 2 + 3 * x + 1) ^ 2 /
        (12 * x ^ 8 * (x + 1) ^ 8) := by
  unfold cubeEMBound cubeEMRemainder cubeEMMain
  have hx1 : x + 1 ≠ 0 := ne_of_gt (by linarith)
  field_simp [ne_of_gt hx, hx1]
  ring

/-- The cube residual is strictly positive for every positive argument. -/
theorem cubeEMRemainder_pos {x : ℝ} (hx : 0 < x) :
    0 < cubeEMRemainder x := by
  rw [cubeEMRemainder_formula hx]
  positivity

/-- The cube residual is below the exact one-step majorant gap. -/
theorem cubeEMRemainder_le_bound_gap {x : ℝ} (hx : 0 < x) :
    cubeEMRemainder x ≤ cubeEMBound x - cubeEMBound (x + 1) := by
  have h := cubeEMBound_gap_sub_remainder_formula hx
  have hpos : 0 <
      (2 * x + 1) * (3 * x ^ 2 + 3 * x + 1) ^ 2 /
        (12 * x ^ 8 * (x + 1) ^ 8) := by positivity
  have h' : 0 < cubeEMBound x - cubeEMBound (x + 1) - cubeEMRemainder x := by
    rw [h]
    exact hpos
  linarith


/-- Decomposition of the reciprocal-fourth-power series into a finite head and tail. -/
theorem reciprocalFourthSeries_pos {x : ℝ} (hx : 0 < x) :
    0 < reciprocalFourthSeries x := by
  have hs : Summable (reciprocalFourthTerm x) := summable_reciprocalFourthTerm hx
  have hterm : 0 < reciprocalFourthTerm x 0 := by
    unfold reciprocalFourthTerm
    positivity
  have hle : reciprocalFourthTerm x 0 ≤ ∑' k : ℕ, reciprocalFourthTerm x k := by
    have hsum := hs.sum_le_tsum ({0} : Finset ℕ) (by
      intro k _hk
      unfold reciprocalFourthTerm
      positivity)
    simpa using hsum
  unfold reciprocalFourthSeries
  exact lt_of_lt_of_le hterm hle

theorem tendsto_const_add_natCast_atTop (x : ℝ) :
    Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro b
  rw [Filter.eventually_atTop]
  obtain ⟨N, hN⟩ := exists_nat_gt (b - x)
  refine ⟨N, fun n hn => ?_⟩
  have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  linarith

theorem reciprocalFourthSeries_eq_partial_add_tail
    {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (∑ k ∈ Finset.range N, reciprocalFourthTerm x k) +
      ∑' k : ℕ, reciprocalFourthTerm x (N + k) = reciprocalFourthSeries x := by
  unfold reciprocalFourthSeries
  have h := (summable_reciprocalFourthTerm hx).sum_add_tsum_nat_add N
  have e : ∀ k : ℕ, reciprocalFourthTerm x (k + N) = reciprocalFourthTerm x (N + k) :=
    fun k => by rw [Nat.add_comm]
  simp only [e] at h
  exact h

/-- Every finite initial reciprocal-fourth-power sum is below its full series. -/
theorem reciprocalFourth_partial_le_series
    {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (∑ k ∈ Finset.range N, reciprocalFourthTerm x k) ≤ reciprocalFourthSeries x := by
  have hs := summable_reciprocalFourthTerm hx
  have hnonneg : ∀ k : ℕ, k ∉ Finset.range N → 0 ≤ reciprocalFourthTerm x k := by
    intro k _hk
    unfold reciprocalFourthTerm
    positivity
  have hle := hs.sum_le_tsum (Finset.range N) hnonneg
  simpa [reciprocalFourthSeries] using hle

/-- Bernoulli tail polynomial for the reciprocal-fourth-power series. -/
def fourthEMMain (x : ℝ) : ℝ :=
  1 / (3 * x ^ 3) + 1 / (2 * x ^ 4) + 1 / (3 * x ^ 5) - 1 / (6 * x ^ 7)

/-- Positive signed-remainder majorant for the reciprocal-fourth-power tail. -/
def fourthEMBound (x : ℝ) : ℝ := 2 / (9 * x ^ 9)

/-- Exact one-step residual after the fourth-power tail main polynomial. -/
def fourthEMRemainder (x : ℝ) : ℝ :=
  1 / x ^ 4 - (fourthEMMain x - fourthEMMain (x + 1))

/-- Closed rational expression for the fourth-power residual. -/
theorem fourthEMRemainder_formula {x : ℝ} (hx : 0 < x) :
    fourthEMRemainder x =
      (2 * x + 1) ^ 2 * (3 * x ^ 2 + 3 * x + 1) /
        (6 * x ^ 7 * (x + 1) ^ 7) := by
  unfold fourthEMRemainder fourthEMMain
  have hx1 : x + 1 ≠ 0 := ne_of_gt (by linarith)
  field_simp [ne_of_gt hx, hx1]
  ring

/-- Closed rational expression for the fourth-power majorant gap minus residual. -/
theorem fourthEMBound_gap_sub_remainder_formula {x : ℝ} (hx : 0 < x) :
    fourthEMBound x - fourthEMBound (x + 1) - fourthEMRemainder x =
      (3 * x ^ 2 + 3 * x + 1) *
        (33 * x ^ 4 + 66 * x ^ 3 + 57 * x ^ 2 + 24 * x + 4) /
          (18 * x ^ 9 * (x + 1) ^ 9) := by
  unfold fourthEMBound fourthEMRemainder fourthEMMain
  have hx1 : x + 1 ≠ 0 := ne_of_gt (by linarith)
  field_simp [ne_of_gt hx, hx1]
  ring

/-- The fourth-power residual is strictly positive. -/
theorem fourthEMRemainder_pos {x : ℝ} (hx : 0 < x) :
    0 < fourthEMRemainder x := by
  rw [fourthEMRemainder_formula hx]
  positivity

/-- The fourth-power residual is below its exact one-step majorant gap. -/
theorem fourthEMRemainder_le_bound_gap {x : ℝ} (hx : 0 < x) :
    fourthEMRemainder x ≤ fourthEMBound x - fourthEMBound (x + 1) := by
  have h := fourthEMBound_gap_sub_remainder_formula hx
  have hpos : 0 <
      (3 * x ^ 2 + 3 * x + 1) *
        (33 * x ^ 4 + 66 * x ^ 3 + 57 * x ^ 2 + 24 * x + 4) /
          (18 * x ^ 9 * (x + 1) ^ 9) := by positivity
  have h' : 0 < fourthEMBound x - fourthEMBound (x + 1) - fourthEMRemainder x := by
    rw [h]
    exact hpos
  linarith

/-- For arguments at least one, the fourth-power main tail polynomial is positive. -/
theorem fourthEMMain_pos {x : ℝ} (hx : 1 ≤ x) : 0 < fourthEMMain x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx4 : 1 ≤ x ^ 4 := one_le_pow₀ hx
  have hx4le7 : x ^ 3 ≤ x ^ 7 := by
    calc
      x ^ 3 = x ^ 3 * 1 := by ring
      _ ≤ x ^ 3 * x ^ 4 := mul_le_mul_of_nonneg_left hx4 (by positivity)
      _ = x ^ 7 := by ring
  have hcmp : 1 / (6 * x ^ 7) ≤ 1 / (6 * x ^ 3) := by
    apply (div_le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 6) (pow_pos hxpos 7))
      (mul_pos (by norm_num : (0 : ℝ) < 6) (pow_pos hxpos 3))).2
    nlinarith [hx4le7]
  have hbase : 0 < 1 / (3 * x ^ 3) - 1 / (6 * x ^ 3) := by
    have heq : 1 / (3 * x ^ 3) - 1 / (6 * x ^ 3) = 1 / (6 * x ^ 3) := by
      field_simp [ne_of_gt (pow_pos hxpos 3)]
      ring
    rw [heq]
    positivity
  have hmainbase : 0 < 1 / (3 * x ^ 3) - 1 / (6 * x ^ 7) := by linarith
  unfold fourthEMMain
  rw [show 1 / (3 * x ^ 3) + 1 / (2 * x ^ 4) + 1 / (3 * x ^ 5) - 1 / (6 * x ^ 7) =
      (1 / (3 * x ^ 3) - 1 / (6 * x ^ 7)) + 1 / (2 * x ^ 4) + 1 / (3 * x ^ 5) by ring]
  exact add_pos (add_pos hmainbase (by positivity)) (by positivity)

/-- Exact finite decomposition of a fourth-power partial sum. -/
theorem fourthEM_finite_tail_identity (x : ℝ) (M : ℕ) :
    (∑ k ∈ Finset.range M, reciprocalFourthTerm x k) =
      fourthEMMain x - fourthEMMain (x + (M : ℝ)) +
        ∑ k ∈ Finset.range M, fourthEMRemainder (x + (k : ℝ)) := by
  calc
    (∑ k ∈ Finset.range M, reciprocalFourthTerm x k) =
        ∑ k ∈ Finset.range M,
          ((fourthEMMain (x + (k : ℝ)) -
              fourthEMMain (x + (k : ℝ) + 1)) +
            fourthEMRemainder (x + (k : ℝ))) := by
          apply Finset.sum_congr rfl
          intro k _hk
          unfold reciprocalFourthTerm fourthEMRemainder
          ring
    _ = (∑ k ∈ Finset.range M,
          (fourthEMMain (x + (k : ℝ)) -
            fourthEMMain (x + (k : ℝ) + 1))) +
        ∑ k ∈ Finset.range M, fourthEMRemainder (x + (k : ℝ)) := by
          rw [Finset.sum_add_distrib]
    _ = fourthEMMain x - fourthEMMain (x + (M : ℝ)) +
        ∑ k ∈ Finset.range M, fourthEMRemainder (x + (k : ℝ)) := by
          have htel := sum_range_sub_shift
            (fun k : ℕ => fourthEMMain (x + (k : ℝ))) M
          simpa [Nat.cast_succ, add_assoc] using htel

/-- The fourth-power residual sum is nonnegative. -/
theorem fourthEM_remainder_sum_nonneg {x : ℝ} (hx : 0 < x) (M : ℕ) :
    0 ≤ ∑ k ∈ Finset.range M, fourthEMRemainder (x + (k : ℝ)) := by
  apply Finset.sum_nonneg
  intro k _hk
  exact le_of_lt (fourthEMRemainder_pos (by positivity : 0 < x + (k : ℝ)))

/-- The fourth-power residual sum is bounded by the telescoping majorant gap. -/
theorem fourthEM_remainder_sum_le {x : ℝ} (hx : 0 < x) (M : ℕ) :
    (∑ k ∈ Finset.range M, fourthEMRemainder (x + (k : ℝ))) ≤
      fourthEMBound x - fourthEMBound (x + (M : ℝ)) := by
  calc
    (∑ k ∈ Finset.range M, fourthEMRemainder (x + (k : ℝ))) ≤
        ∑ k ∈ Finset.range M,
          (fourthEMBound (x + (k : ℝ)) - fourthEMBound (x + (k : ℝ) + 1)) := by
          apply Finset.sum_le_sum
          intro k _hk
          exact fourthEMRemainder_le_bound_gap (by positivity : 0 < x + (k : ℝ))
    _ = fourthEMBound x - fourthEMBound (x + (M : ℝ)) := by
          have htel := sum_range_sub_shift
            (fun k : ℕ => fourthEMBound (x + (k : ℝ))) M
          simpa [Nat.cast_succ, add_assoc] using htel

/-- The fourth-power main tail tends to zero along integer shifts. -/
private theorem tendsto_fourthEMMain_atTop {x : ℝ} (_hx : 0 < x) :
    Tendsto (fun n : ℕ => fourthEMMain (x + (n : ℝ))) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
    tendsto_const_add_natCast_atTop x
  have hinv : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hbase
  have h3 : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹ ^ 3) atTop (𝓝 0) := by
    simpa using hinv.pow 3
  have h4 : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹ ^ 4) atTop (𝓝 0) := by
    simpa using hinv.pow 4
  have h5 : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹ ^ 5) atTop (𝓝 0) := by
    simpa using hinv.pow 5
  have h7 : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹ ^ 7) atTop (𝓝 0) := by
    simpa using hinv.pow 7
  have hterm3 : Tendsto (fun n : ℕ => (1 / 3 : ℝ) * (x + (n : ℝ))⁻¹ ^ 3) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h3
  have hterm4 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (x + (n : ℝ))⁻¹ ^ 4) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h4
  have hterm5 : Tendsto (fun n : ℕ => (1 / 3 : ℝ) * (x + (n : ℝ))⁻¹ ^ 5) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h5
  have hterm7 : Tendsto (fun n : ℕ => (1 / 6 : ℝ) * (x + (n : ℝ))⁻¹ ^ 7) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h7
  have hsum : Tendsto
      (fun n : ℕ => (1 / 3 : ℝ) * (x + (n : ℝ))⁻¹ ^ 3 +
        (1 / 2 : ℝ) * (x + (n : ℝ))⁻¹ ^ 4 +
        (1 / 3 : ℝ) * (x + (n : ℝ))⁻¹ ^ 5 -
        (1 / 6 : ℝ) * (x + (n : ℝ))⁻¹ ^ 7)
      atTop (𝓝 0) := by
    simpa using ((hterm3.add hterm4).add hterm5).sub hterm7
  refine hsum.congr (fun n => ?_)
  simp only [fourthEMMain, one_div, mul_inv_rev, inv_pow]
  ring

/-- Sharp two-sided tail enclosure for the positive reciprocal-fourth series. -/
theorem reciprocalFourthSeries_EM_enclosure {x : ℝ} (hx : 1 ≤ x) :
    fourthEMMain x ≤ reciprocalFourthSeries x ∧
      reciprocalFourthSeries x ≤ fourthEMMain x + fourthEMBound x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpartialLower : ∀ M : ℕ,
      fourthEMMain x - fourthEMMain (x + (M : ℝ)) ≤
        (∑ k ∈ Finset.range M, reciprocalFourthTerm x k) := by
    intro M
    rw [fourthEM_finite_tail_identity]
    have hrem := fourthEM_remainder_sum_nonneg hxpos M
    linarith
  have hpartialUpper : ∀ M : ℕ,
      (∑ k ∈ Finset.range M, reciprocalFourthTerm x k) ≤
        fourthEMMain x + fourthEMBound x := by
    intro M
    rw [fourthEM_finite_tail_identity]
    have hrem := fourthEM_remainder_sum_le hxpos M
    have hmainEnd : 0 ≤ fourthEMMain (x + (M : ℝ)) := by
      apply le_of_lt
      apply fourthEMMain_pos
      have hM : 0 ≤ (M : ℝ) := by positivity
      linarith
    have hboundEnd : 0 ≤ fourthEMBound (x + (M : ℝ)) := by unfold fourthEMBound; positivity
    linarith
  have hlowerLimit :
      Tendsto (fun M : ℕ => fourthEMMain x - fourthEMMain (x + (M : ℝ)))
        atTop (𝓝 (fourthEMMain x)) := by
    simpa using tendsto_const_nhds.sub (tendsto_fourthEMMain_atTop hxpos)
  have hlowerEventually : ∀ᶠ M : ℕ in atTop,
      fourthEMMain x - fourthEMMain (x + (M : ℝ)) ∈
        Set.Iic (reciprocalFourthSeries x) :=
    Filter.Eventually.of_forall (fun M =>
      le_trans (hpartialLower M) (reciprocalFourth_partial_le_series hxpos M))
  have hlowerMem : fourthEMMain x ∈ Set.Iic (reciprocalFourthSeries x) :=
    isClosed_Iic.mem_of_tendsto hlowerLimit hlowerEventually
  have hupper : reciprocalFourthSeries x ≤ fourthEMMain x + fourthEMBound x := by
    apply Real.tsum_le_of_sum_range_le
    · intro k
      unfold reciprocalFourthTerm
      positivity
    · exact hpartialUpper
  exact ⟨hlowerMem, hupper⟩

/-- Sharp partial-head plus signed-tail enclosure for `S₄`. -/
theorem reciprocalFourthSeries_partial_EM_enclosure
    {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    (∑ k ∈ Finset.range N, reciprocalFourthTerm x k) +
        fourthEMMain (x + (N : ℝ)) ≤ reciprocalFourthSeries x ∧
      reciprocalFourthSeries x ≤
        (∑ k ∈ Finset.range N, reciprocalFourthTerm x k) +
          fourthEMMain (x + (N : ℝ)) + fourthEMBound (x + (N : ℝ)) := by
  have htailArg : 1 ≤ x + (N : ℝ) := by
    have hNcast : (1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN))
    linarith
  have htail := reciprocalFourthSeries_EM_enclosure htailArg
  have hshift : reciprocalFourthSeries (x + (N : ℝ)) =
      ∑' k : ℕ, reciprocalFourthTerm x (N + k) := by
    unfold reciprocalFourthSeries
    apply tsum_congr
    intro k
    simp [reciprocalFourthTerm, Nat.cast_add, add_assoc, add_left_comm, add_comm]
  rw [hshift] at htail
  rw [← reciprocalFourthSeries_eq_partial_add_tail hx N]
  constructor
  · linarith [htail.1]
  · linarith [htail.2]


/-- For arguments at least one, the square main tail polynomial is positive. -/
theorem squareEMMain_pos {x : ℝ} (hx : 1 ≤ x) : 0 < squareEMMain x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx4 : 1 ≤ x ^ 4 := one_le_pow₀ hx
  have hx5 : x ≤ x ^ 5 := by
    calc
      x = x * 1 := by ring
      _ ≤ x * x ^ 4 := mul_le_mul_of_nonneg_left hx4 (le_of_lt hxpos)
      _ = x ^ 5 := by ring
  have hcmp : 1 / (30 * x ^ 5) ≤ 1 / (30 * x) := by
    apply (div_le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 30) (pow_pos hxpos 5))
      (mul_pos (by norm_num : (0 : ℝ) < 30) hxpos)).2
    nlinarith [hx5]
  have hbase : 0 < 1 / x - 1 / (30 * x) := by
    have heq : 1 / x - 1 / (30 * x) = 29 / (30 * x) := by
      field_simp [ne_of_gt hxpos]
      ring
    rw [heq]
    positivity
  have hmainbase : 0 < 1 / x - 1 / (30 * x ^ 5) := by linarith
  unfold squareEMMain
  rw [show 1 / x + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) - 1 / (30 * x ^ 5) =
      (1 / x - 1 / (30 * x ^ 5)) + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) by ring]
  exact add_pos (add_pos hmainbase (by positivity)) (by positivity)

/-- For arguments at least one, the cube main tail polynomial is positive. -/
theorem cubeEMMain_pos {x : ℝ} (hx : 1 ≤ x) : 0 < cubeEMMain x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx4 : 1 ≤ x ^ 4 := one_le_pow₀ hx
  have hx6 : x ^ 2 ≤ x ^ 6 := by
    calc
      x ^ 2 = x ^ 2 * 1 := by ring
      _ ≤ x ^ 2 * x ^ 4 := mul_le_mul_of_nonneg_left hx4 (sq_nonneg x)
      _ = x ^ 6 := by ring
  have hcmp : 1 / (12 * x ^ 6) ≤ 1 / (12 * x ^ 2) := by
    apply (div_le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 12) (pow_pos hxpos 6))
      (mul_pos (by norm_num : (0 : ℝ) < 12) (sq_pos_of_pos hxpos))).2
    nlinarith [hx6]
  have hbase : 0 < 1 / (2 * x ^ 2) - 1 / (12 * x ^ 2) := by
    have heq : 1 / (2 * x ^ 2) - 1 / (12 * x ^ 2) = 5 / (12 * x ^ 2) := by
      field_simp [ne_of_gt (sq_pos_of_pos hxpos)]
      ring
    rw [heq]
    positivity
  have hmainbase : 0 < 1 / (2 * x ^ 2) - 1 / (12 * x ^ 6) := by linarith
  unfold cubeEMMain
  rw [show 1 / (2 * x ^ 2) + 1 / (2 * x ^ 3) + 1 / (4 * x ^ 4) - 1 / (12 * x ^ 6) =
      (1 / (2 * x ^ 2) - 1 / (12 * x ^ 6)) + 1 / (2 * x ^ 3) + 1 / (4 * x ^ 4) by ring]
  exact add_pos (add_pos hmainbase (by positivity)) (by positivity)

/-- Exact finite decomposition of a square-series partial tail. -/
theorem squareEM_finite_tail_identity (x : ℝ) (M : ℕ) :
    (∑ k ∈ Finset.range M, reciprocalSquareTerm x k) =
      squareEMMain x - squareEMMain (x + (M : ℝ)) +
        ∑ k ∈ Finset.range M, squareEMRemainder (x + (k : ℝ)) := by
  calc
    (∑ k ∈ Finset.range M, reciprocalSquareTerm x k) =
        ∑ k ∈ Finset.range M,
          ((squareEMMain (x + (k : ℝ)) -
              squareEMMain (x + (k : ℝ) + 1)) +
            squareEMRemainder (x + (k : ℝ))) := by
          apply Finset.sum_congr rfl
          intro k _hk
          unfold reciprocalSquareTerm squareEMRemainder
          ring
    _ = (∑ k ∈ Finset.range M,
          (squareEMMain (x + (k : ℝ)) -
            squareEMMain (x + (k : ℝ) + 1))) +
        ∑ k ∈ Finset.range M, squareEMRemainder (x + (k : ℝ)) := by
          rw [Finset.sum_add_distrib]
    _ = squareEMMain x - squareEMMain (x + (M : ℝ)) +
        ∑ k ∈ Finset.range M, squareEMRemainder (x + (k : ℝ)) := by
          have htel := sum_range_sub_shift
            (fun k : ℕ => squareEMMain (x + (k : ℝ))) M
          simpa [Nat.cast_succ, add_assoc] using htel

/-- Exact finite decomposition of a cube-series partial tail. -/
theorem cubeEM_finite_tail_identity (x : ℝ) (M : ℕ) :
    (∑ k ∈ Finset.range M, reciprocalCubeTerm x k) =
      cubeEMMain x - cubeEMMain (x + (M : ℝ)) +
        ∑ k ∈ Finset.range M, cubeEMRemainder (x + (k : ℝ)) := by
  calc
    (∑ k ∈ Finset.range M, reciprocalCubeTerm x k) =
        ∑ k ∈ Finset.range M,
          ((cubeEMMain (x + (k : ℝ)) -
              cubeEMMain (x + (k : ℝ) + 1)) +
            cubeEMRemainder (x + (k : ℝ))) := by
          apply Finset.sum_congr rfl
          intro k _hk
          unfold reciprocalCubeTerm cubeEMRemainder
          ring
    _ = (∑ k ∈ Finset.range M,
          (cubeEMMain (x + (k : ℝ)) -
            cubeEMMain (x + (k : ℝ) + 1))) +
        ∑ k ∈ Finset.range M, cubeEMRemainder (x + (k : ℝ)) := by
          rw [Finset.sum_add_distrib]
    _ = cubeEMMain x - cubeEMMain (x + (M : ℝ)) +
        ∑ k ∈ Finset.range M, cubeEMRemainder (x + (k : ℝ)) := by
          have htel := sum_range_sub_shift
            (fun k : ℕ => cubeEMMain (x + (k : ℝ))) M
          simpa [Nat.cast_succ, add_assoc] using htel

/-- The square residual sum is nonnegative. -/
theorem squareEM_remainder_sum_nonneg {x : ℝ} (hx : 0 < x) (M : ℕ) :
    0 ≤ ∑ k ∈ Finset.range M, squareEMRemainder (x + (k : ℝ)) := by
  apply Finset.sum_nonneg
  intro k _hk
  exact le_of_lt (squareEMRemainder_pos (by positivity : 0 < x + (k : ℝ)))

/-- The square residual sum is bounded by the telescoping majorant gap. -/
theorem squareEM_remainder_sum_le {x : ℝ} (hx : 0 < x) (M : ℕ) :
    (∑ k ∈ Finset.range M, squareEMRemainder (x + (k : ℝ))) ≤
      squareEMBound x - squareEMBound (x + (M : ℝ)) := by
  calc
    (∑ k ∈ Finset.range M, squareEMRemainder (x + (k : ℝ))) ≤
        ∑ k ∈ Finset.range M,
          (squareEMBound (x + (k : ℝ)) - squareEMBound (x + (k : ℝ) + 1)) := by
          apply Finset.sum_le_sum
          intro k _hk
          exact squareEMRemainder_le_bound_gap (by positivity : 0 < x + (k : ℝ))
    _ = squareEMBound x - squareEMBound (x + (M : ℝ)) := by
      have htel := sum_range_sub_shift
        (fun k : ℕ => squareEMBound (x + (k : ℝ))) M
      simpa [Nat.cast_succ, add_assoc] using htel

/-- The cube residual sum is nonnegative. -/
theorem cubeEM_remainder_sum_nonneg {x : ℝ} (hx : 0 < x) (M : ℕ) :
    0 ≤ ∑ k ∈ Finset.range M, cubeEMRemainder (x + (k : ℝ)) := by
  apply Finset.sum_nonneg
  intro k _hk
  exact le_of_lt (cubeEMRemainder_pos (by positivity : 0 < x + (k : ℝ)))

/-- The cube residual sum is bounded by its telescoping majorant gap. -/
theorem cubeEM_remainder_sum_le {x : ℝ} (hx : 0 < x) (M : ℕ) :
    (∑ k ∈ Finset.range M, cubeEMRemainder (x + (k : ℝ))) ≤
      cubeEMBound x - cubeEMBound (x + (M : ℝ)) := by
  calc
    (∑ k ∈ Finset.range M, cubeEMRemainder (x + (k : ℝ))) ≤
        ∑ k ∈ Finset.range M,
          (cubeEMBound (x + (k : ℝ)) - cubeEMBound (x + (k : ℝ) + 1)) := by
          apply Finset.sum_le_sum
          intro k _hk
          exact cubeEMRemainder_le_bound_gap (by positivity : 0 < x + (k : ℝ))
    _ = cubeEMBound x - cubeEMBound (x + (M : ℝ)) := by
      have htel := sum_range_sub_shift
        (fun k : ℕ => cubeEMBound (x + (k : ℝ))) M
      simpa [Nat.cast_succ, add_assoc] using htel

private theorem tendsto_squareEMMain_atTop {x : ℝ} (_hx : 0 < x) :
    Tendsto (fun n : ℕ => squareEMMain (x + (n : ℝ))) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
    tendsto_const_add_natCast_atTop x
  have hinv : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.comp hbase
  have h2 : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using hinv.pow 2
  have h3 : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹ ^ 3) atTop (𝓝 0) := by
    simpa using hinv.pow 3
  have h5 : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹ ^ 5) atTop (𝓝 0) := by
    simpa using hinv.pow 5
  have ht : Tendsto
      (fun n : ℕ => (x + (n : ℝ))⁻¹ +
        (1 / 2 : ℝ) * (x + (n : ℝ))⁻¹ ^ 2 +
        (1 / 6 : ℝ) * (x + (n : ℝ))⁻¹ ^ 3 -
        (1 / 30 : ℝ) * (x + (n : ℝ))⁻¹ ^ 5)
      atTop (𝓝 0) := by
    have hterm2 : Tendsto
        (fun n : ℕ => (1 / 2 : ℝ) * (x + (n : ℝ))⁻¹ ^ 2) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul h2
    have hterm3 : Tendsto
        (fun n : ℕ => (1 / 6 : ℝ) * (x + (n : ℝ))⁻¹ ^ 3) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul h3
    have hterm5 : Tendsto
        (fun n : ℕ => (1 / 30 : ℝ) * (x + (n : ℝ))⁻¹ ^ 5) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul h5
    have hsum := ((hinv.add hterm2).add hterm3).sub hterm5
    simpa using hsum
  refine ht.congr (fun n => ?_)
  simp only [squareEMMain, one_div, mul_inv_rev, inv_pow]
  ring

private theorem tendsto_cubeEMMain_atTop {x : ℝ} (_hx : 0 < x) :
    Tendsto (fun n : ℕ => cubeEMMain (x + (n : ℝ))) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
    tendsto_const_add_natCast_atTop x
  have hinv : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.comp hbase
  have h2 : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using hinv.pow 2
  have h3 : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹ ^ 3) atTop (𝓝 0) := by
    simpa using hinv.pow 3
  have h4 : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹ ^ 4) atTop (𝓝 0) := by
    simpa using hinv.pow 4
  have h6 : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹ ^ 6) atTop (𝓝 0) := by
    simpa using hinv.pow 6
  have hterm2 : Tendsto
      (fun n : ℕ => (1 / 2 : ℝ) * (x + (n : ℝ))⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h2
  have hterm3 : Tendsto
      (fun n : ℕ => (1 / 2 : ℝ) * (x + (n : ℝ))⁻¹ ^ 3) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h3
  have hterm4 : Tendsto
      (fun n : ℕ => (1 / 4 : ℝ) * (x + (n : ℝ))⁻¹ ^ 4) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h4
  have hterm6 : Tendsto
      (fun n : ℕ => (1 / 12 : ℝ) * (x + (n : ℝ))⁻¹ ^ 6) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h6
  have hsum : Tendsto
      (fun n : ℕ => (1 / 2 : ℝ) * (x + (n : ℝ))⁻¹ ^ 2 +
        (1 / 2 : ℝ) * (x + (n : ℝ))⁻¹ ^ 3 +
        (1 / 4 : ℝ) * (x + (n : ℝ))⁻¹ ^ 4 -
        (1 / 12 : ℝ) * (x + (n : ℝ))⁻¹ ^ 6)
      atTop (𝓝 0) := by
    simpa using ((hterm2.add hterm3).add hterm4).sub hterm6
  refine hsum.congr (fun n => ?_)
  simp only [cubeEMMain, one_div, mul_inv_rev, inv_pow]
  ring

/-- Sharp two-sided tail enclosure for the positive reciprocal-square series. -/
theorem trigammaSeries_EM_enclosure {x : ℝ} (hx : 1 ≤ x) :
    squareEMMain x ≤ trigammaSeries x ∧
      trigammaSeries x ≤ squareEMMain x + squareEMBound x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpartialLower : ∀ M : ℕ,
      squareEMMain x - squareEMMain (x + (M : ℝ)) ≤
        (∑ k ∈ Finset.range M, reciprocalSquareTerm x k) := by
    intro M
    rw [squareEM_finite_tail_identity]
    have hrem := squareEM_remainder_sum_nonneg hxpos M
    linarith
  have hpartialUpper : ∀ M : ℕ,
      (∑ k ∈ Finset.range M, reciprocalSquareTerm x k) ≤
        squareEMMain x + squareEMBound x := by
    intro M
    rw [squareEM_finite_tail_identity]
    have hrem := squareEM_remainder_sum_le hxpos M
    have hmainEnd : 0 ≤ squareEMMain (x + (M : ℝ)) := by
      apply le_of_lt
      apply squareEMMain_pos
      have hM : 0 ≤ (M : ℝ) := by positivity
      linarith
    have hboundEnd : 0 ≤ squareEMBound (x + (M : ℝ)) := by unfold squareEMBound; positivity
    linarith
  have hlowerLimit :
      Tendsto (fun M : ℕ => squareEMMain x - squareEMMain (x + (M : ℝ)))
        atTop (𝓝 (squareEMMain x)) := by
    simpa using tendsto_const_nhds.sub (tendsto_squareEMMain_atTop hxpos)
  have hlowerEventually : ∀ᶠ M : ℕ in atTop,
      squareEMMain x - squareEMMain (x + (M : ℝ)) ∈ Set.Iic (trigammaSeries x) :=
    Filter.Eventually.of_forall (fun M =>
      le_trans (hpartialLower M) (reciprocalSquare_partial_le_series hxpos M))
  have hlowerMem : squareEMMain x ∈ Set.Iic (trigammaSeries x) :=
    isClosed_Iic.mem_of_tendsto hlowerLimit hlowerEventually
  have hupper : trigammaSeries x ≤ squareEMMain x + squareEMBound x := by
    apply Real.tsum_le_of_sum_range_le
    · intro k
      unfold reciprocalSquareTerm
      positivity
    · exact hpartialUpper
  exact ⟨hlowerMem, hupper⟩

/-- Sharp two-sided tail enclosure for the positive reciprocal-cube series. -/
theorem reciprocalCubeSeries_EM_enclosure {x : ℝ} (hx : 1 ≤ x) :
    cubeEMMain x ≤ reciprocalCubeSeries x ∧
      reciprocalCubeSeries x ≤ cubeEMMain x + cubeEMBound x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpartialLower : ∀ M : ℕ,
      cubeEMMain x - cubeEMMain (x + (M : ℝ)) ≤
        (∑ k ∈ Finset.range M, reciprocalCubeTerm x k) := by
    intro M
    rw [cubeEM_finite_tail_identity]
    have hrem := cubeEM_remainder_sum_nonneg hxpos M
    linarith
  have hpartialUpper : ∀ M : ℕ,
      (∑ k ∈ Finset.range M, reciprocalCubeTerm x k) ≤
        cubeEMMain x + cubeEMBound x := by
    intro M
    rw [cubeEM_finite_tail_identity]
    have hrem := cubeEM_remainder_sum_le hxpos M
    have hmainEnd : 0 ≤ cubeEMMain (x + (M : ℝ)) := by
      apply le_of_lt
      apply cubeEMMain_pos
      have hM : 0 ≤ (M : ℝ) := by positivity
      linarith
    have hboundEnd : 0 ≤ cubeEMBound (x + (M : ℝ)) := by unfold cubeEMBound; positivity
    linarith
  have hlowerLimit :
      Tendsto (fun M : ℕ => cubeEMMain x - cubeEMMain (x + (M : ℝ)))
        atTop (𝓝 (cubeEMMain x)) := by
    simpa using tendsto_const_nhds.sub (tendsto_cubeEMMain_atTop hxpos)
  have hlowerEventually : ∀ᶠ M : ℕ in atTop,
      cubeEMMain x - cubeEMMain (x + (M : ℝ)) ∈ Set.Iic (reciprocalCubeSeries x) :=
    Filter.Eventually.of_forall (fun M =>
      le_trans (hpartialLower M) (reciprocalCube_partial_le_series hxpos M))
  have hlowerMem : cubeEMMain x ∈ Set.Iic (reciprocalCubeSeries x) :=
    isClosed_Iic.mem_of_tendsto hlowerLimit hlowerEventually
  have hupper : reciprocalCubeSeries x ≤ cubeEMMain x + cubeEMBound x := by
    apply Real.tsum_le_of_sum_range_le
    · intro k
      unfold reciprocalCubeTerm
      positivity
    · exact hpartialUpper
  exact ⟨hlowerMem, hupper⟩

/-- Sharp partial-sum plus signed-tail enclosure for `S₂`. -/
theorem trigammaSeries_partial_EM_enclosure
    {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    (∑ k ∈ Finset.range N, reciprocalSquareTerm x k) +
        squareEMMain (x + (N : ℝ)) ≤ trigammaSeries x ∧
      trigammaSeries x ≤
        (∑ k ∈ Finset.range N, reciprocalSquareTerm x k) +
          squareEMMain (x + (N : ℝ)) + squareEMBound (x + (N : ℝ)) := by
  have htailArg : 1 ≤ x + (N : ℝ) := by
    have hNcast : (1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN))
    linarith
  have htail := trigammaSeries_EM_enclosure htailArg
  have hshift : trigammaSeries (x + (N : ℝ)) =
      ∑' k : ℕ, reciprocalSquareTerm x (N + k) := by
    unfold trigammaSeries
    apply tsum_congr
    intro k
    simp [reciprocalSquareTerm, Nat.cast_add, add_assoc, add_left_comm, add_comm]
  rw [hshift] at htail
  rw [← trigammaSeries_eq_partial_add_tail hx N]
  constructor
  · linarith [htail.1]
  · linarith [htail.2]

/-- Sharp partial-sum plus signed-tail enclosure for `S₃`. -/
theorem reciprocalCubeSeries_partial_EM_enclosure
    {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    (∑ k ∈ Finset.range N, reciprocalCubeTerm x k) +
        cubeEMMain (x + (N : ℝ)) ≤ reciprocalCubeSeries x ∧
      reciprocalCubeSeries x ≤
        (∑ k ∈ Finset.range N, reciprocalCubeTerm x k) +
          cubeEMMain (x + (N : ℝ)) + cubeEMBound (x + (N : ℝ)) := by
  have htailArg : 1 ≤ x + (N : ℝ) := by
    have hNcast : (1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN))
    linarith
  have htail := reciprocalCubeSeries_EM_enclosure htailArg
  have hshift : reciprocalCubeSeries (x + (N : ℝ)) =
      ∑' k : ℕ, reciprocalCubeTerm x (N + k) := by
    unfold reciprocalCubeSeries
    apply tsum_congr
    intro k
    simp [reciprocalCubeTerm, Nat.cast_add, add_assoc, add_left_comm, add_comm]
  rw [hshift] at htail
  rw [← reciprocalCubeSeries_eq_partial_add_tail hx N]
  constructor
  · linarith [htail.1]
  · linarith [htail.2]

end

end BetaCurvature

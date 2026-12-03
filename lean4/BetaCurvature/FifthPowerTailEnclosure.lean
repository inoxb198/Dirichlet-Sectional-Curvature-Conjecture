import BetaCurvature.SharpTailEnclosures

/-!
# A telescoping Euler--Maclaurin enclosure for the reciprocal-fifth series

This module supplies a rigorously proved fifth-power tail estimate.  The tail
is intentionally only first-order beyond the Bernoulli correction: this is
sufficient for the archived compact `φ'' < 0` certificate, and avoids importing
any unproved asymptotic statement.
-/

open Filter Finset Topology

namespace BetaCurvature

noncomputable section

/-- The Bernoulli main expression for `Σ (x+k)⁻⁵`, retaining the B₂ and B₄ terms. -/
def fifthEMMain (x : ℝ) : ℝ :=
  1 / (4 * x ^ 4) + 1 / (2 * x ^ 5) + 5 / (12 * x ^ 6) - 7 / (24 * x ^ 8)

/-- Positive B₆ remainder majorant for the reciprocal-fifth series. -/
def fifthEMBound (x : ℝ) : ℝ := 1 / (2 * x ^ 10)

/-- Exact one-step error after subtracting the fifth-power main expression. -/
def fifthEMRemainder (x : ℝ) : ℝ :=
  1 / x ^ 5 - (fifthEMMain x - fifthEMMain (x + 1))

/-- Closed rational identity for the fifth-power residual. -/
theorem fifthEMRemainder_formula {x : ℝ} (hx : 0 < x) :
    fifthEMRemainder x =
      (2 * x + 1) *
        (60 * x ^ 4 + 120 * x ^ 3 + 102 * x ^ 2 + 42 * x + 7) /
        (24 * x ^ 8 * (x + 1) ^ 8) := by
  unfold fifthEMRemainder fifthEMMain
  have hx1 : x + 1 ≠ 0 := ne_of_gt (by linarith)
  field_simp [ne_of_gt hx, hx1]
  ring

/-- The B₆ majorant gap dominates the exact fifth-power residual. -/
theorem fifthEMBound_gap_sub_remainder_formula {x : ℝ} (hx : 0 < x) :
    fifthEMBound x - fifthEMBound (x + 1) - fifthEMRemainder x =
      (2 * x + 1) *
        (198 * x ^ 6 + 594 * x ^ 5 + 839 * x ^ 4 + 688 * x ^ 3 +
          341 * x ^ 2 + 96 * x + 12) /
        (24 * x ^ 10 * (x + 1) ^ 10) := by
  unfold fifthEMBound fifthEMRemainder fifthEMMain
  have hx1 : x + 1 ≠ 0 := ne_of_gt (by linarith)
  field_simp [ne_of_gt hx, hx1]
  ring

/-- The fifth-power residual is strictly positive. -/
theorem fifthEMRemainder_pos {x : ℝ} (hx : 0 < x) :
    0 < fifthEMRemainder x := by
  rw [fifthEMRemainder_formula hx]
  positivity

/-- The residual is bounded by the telescoping B₆ remainder gap. -/
theorem fifthEMRemainder_le_bound_gap {x : ℝ} (hx : 0 < x) :
    fifthEMRemainder x ≤ fifthEMBound x - fifthEMBound (x + 1) := by
  have h := fifthEMBound_gap_sub_remainder_formula hx
  have hpos : 0 <
      (2 * x + 1) *
        (198 * x ^ 6 + 594 * x ^ 5 + 839 * x ^ 4 + 688 * x ^ 3 +
          341 * x ^ 2 + 96 * x + 12) /
        (24 * x ^ 10 * (x + 1) ^ 10) := by positivity
  have h' : 0 < fifthEMBound x - fifthEMBound (x + 1) - fifthEMRemainder x := by
    rw [h]
    exact hpos
  linarith

/-- The fifth-power main expression is positive for every `x ≥ 1`. -/
theorem fifthEMMain_pos {x : ℝ} (hx : 1 ≤ x) : 0 < fifthEMMain x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hx2 : 1 ≤ x ^ 2 := one_le_pow₀ hx
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx
  have hx4 : 1 ≤ x ^ 4 := one_le_pow₀ hx
  have hnum : 0 < 6 * x ^ 4 + 12 * x ^ 3 + 10 * x ^ 2 - 7 := by nlinarith
  have hform : fifthEMMain x =
      (6 * x ^ 4 + 12 * x ^ 3 + 10 * x ^ 2 - 7) / (24 * x ^ 8) := by
    unfold fifthEMMain
    field_simp [ne_of_gt hxpos]
    ring
  rw [hform]
  positivity

/-- Exact finite decomposition of a fifth-power partial sum. -/
theorem fifthEM_finite_tail_identity (x : ℝ) (M : ℕ) :
    (∑ k ∈ Finset.range M, reciprocalFifthTerm x k) =
      fifthEMMain x - fifthEMMain (x + (M : ℝ)) +
        ∑ k ∈ Finset.range M, fifthEMRemainder (x + (k : ℝ)) := by
  calc
    (∑ k ∈ Finset.range M, reciprocalFifthTerm x k) =
        ∑ k ∈ Finset.range M,
          ((fifthEMMain (x + (k : ℝ)) -
              fifthEMMain (x + (k : ℝ) + 1)) +
            fifthEMRemainder (x + (k : ℝ))) := by
          apply Finset.sum_congr rfl
          intro k _hk
          unfold reciprocalFifthTerm fifthEMRemainder
          ring
    _ = (∑ k ∈ Finset.range M,
          (fifthEMMain (x + (k : ℝ)) -
            fifthEMMain (x + (k : ℝ) + 1))) +
        ∑ k ∈ Finset.range M, fifthEMRemainder (x + (k : ℝ)) := by
          rw [Finset.sum_add_distrib]
    _ = fifthEMMain x - fifthEMMain (x + (M : ℝ)) +
        ∑ k ∈ Finset.range M, fifthEMRemainder (x + (k : ℝ)) := by
          have htel := sum_range_sub_shift
            (fun k : ℕ => fifthEMMain (x + (k : ℝ))) M
          simpa [Nat.cast_succ, add_assoc] using htel

/-- The sum of fifth-power residuals is nonnegative. -/
theorem fifthEM_remainder_sum_nonneg {x : ℝ} (hx : 0 < x) (M : ℕ) :
    0 ≤ ∑ k ∈ Finset.range M, fifthEMRemainder (x + (k : ℝ)) := by
  apply Finset.sum_nonneg
  intro k _hk
  exact le_of_lt (fifthEMRemainder_pos (by positivity : 0 < x + (k : ℝ)))

/-- The residual sum is bounded by the telescoping B₆ remainder gap. -/
theorem fifthEM_remainder_sum_le {x : ℝ} (hx : 0 < x) (M : ℕ) :
    (∑ k ∈ Finset.range M, fifthEMRemainder (x + (k : ℝ))) ≤
      fifthEMBound x - fifthEMBound (x + (M : ℝ)) := by
  calc
    (∑ k ∈ Finset.range M, fifthEMRemainder (x + (k : ℝ)) ) ≤
        ∑ k ∈ Finset.range M,
          (fifthEMBound (x + (k : ℝ)) - fifthEMBound (x + (k : ℝ) + 1)) := by
          apply Finset.sum_le_sum
          intro k _hk
          exact fifthEMRemainder_le_bound_gap (by positivity : 0 < x + (k : ℝ))
    _ = fifthEMBound x - fifthEMBound (x + (M : ℝ)) := by
          have htel := sum_range_sub_shift
            (fun k : ℕ => fifthEMBound (x + (k : ℝ))) M
          simpa [Nat.cast_succ, add_assoc] using htel

private theorem tendsto_fifthEMMain_atTop {x : ℝ} (_hx : 0 < x) :
    Tendsto (fun n : ℕ => fifthEMMain (x + (n : ℝ))) atTop (𝓝 0) := by
  have hbase : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
    tendsto_const_add_natCast_atTop x
  have hinv : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hbase
  have h4 : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹ ^ 4) atTop (𝓝 0) := by
    simpa using hinv.pow 4
  have h5 : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹ ^ 5) atTop (𝓝 0) := by
    simpa using hinv.pow 5
  have h6 : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹ ^ 6) atTop (𝓝 0) := by
    simpa using hinv.pow 6
  have h8 : Tendsto (fun n : ℕ => (x + (n : ℝ))⁻¹ ^ 8) atTop (𝓝 0) := by
    simpa using hinv.pow 8
  have ht4 : Tendsto (fun n : ℕ => (1 / 4 : ℝ) * (x + (n : ℝ))⁻¹ ^ 4) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h4
  have ht5 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (x + (n : ℝ))⁻¹ ^ 5) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h5
  have ht6 : Tendsto (fun n : ℕ => (5 / 12 : ℝ) * (x + (n : ℝ))⁻¹ ^ 6) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h6
  have ht8 : Tendsto (fun n : ℕ => (7 / 24 : ℝ) * (x + (n : ℝ))⁻¹ ^ 8) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul h8
  have hsum : Tendsto
      (fun n : ℕ => (1 / 4 : ℝ) * (x + (n : ℝ))⁻¹ ^ 4 +
        (1 / 2 : ℝ) * (x + (n : ℝ))⁻¹ ^ 5 +
        (5 / 12 : ℝ) * (x + (n : ℝ))⁻¹ ^ 6 -
        (7 / 24 : ℝ) * (x + (n : ℝ))⁻¹ ^ 8)
      atTop (𝓝 0) := by
    simpa using ((ht4.add ht5).add ht6).sub ht8
  refine hsum.congr (fun n => ?_)
  simp only [fifthEMMain, one_div, div_eq_mul_inv, mul_inv_rev, inv_pow]
  ring

/-- The fifth-power series is the sum of a finite head and its shifted tail. -/
theorem reciprocalFifthSeries_pos {x : ℝ} (hx : 0 < x) :
    0 < reciprocalFifthSeries x := by
  have hs : Summable (reciprocalFifthTerm x) := summable_reciprocalFifthTerm hx
  have hterm : 0 < reciprocalFifthTerm x 0 := by
    unfold reciprocalFifthTerm
    positivity
  have hle : reciprocalFifthTerm x 0 ≤ ∑' k : ℕ, reciprocalFifthTerm x k := by
    have hsum := hs.sum_le_tsum ({0} : Finset ℕ) (by
      intro k _hk
      unfold reciprocalFifthTerm
      positivity)
    simpa using hsum
  unfold reciprocalFifthSeries
  exact lt_of_lt_of_le hterm hle

theorem reciprocalFifthSeries_eq_partial_add_tail
    {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (∑ k ∈ Finset.range N, reciprocalFifthTerm x k) +
        ∑' k : ℕ, reciprocalFifthTerm x (N + k) = reciprocalFifthSeries x := by
  unfold reciprocalFifthSeries
  have h := (summable_reciprocalFifthTerm hx).sum_add_tsum_nat_add N
  have e : ∀ k : ℕ, reciprocalFifthTerm x (k + N) = reciprocalFifthTerm x (N + k) :=
    fun k => by rw [Nat.add_comm]
  simp only [e] at h
  exact h

/-- Each finite partial sum is bounded above by the positive fifth-power series. -/
theorem reciprocalFifth_partial_le_series
    {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (∑ k ∈ Finset.range N, reciprocalFifthTerm x k) ≤ reciprocalFifthSeries x := by
  have hs := summable_reciprocalFifthTerm hx
  have hnonneg : ∀ k : ℕ, k ∉ Finset.range N → 0 ≤ reciprocalFifthTerm x k := by
    intro k _hk
    unfold reciprocalFifthTerm
    positivity
  have hle := hs.sum_le_tsum (Finset.range N) hnonneg
  simpa [reciprocalFifthSeries] using hle

/-- Sharp two-sided tail enclosure for the fifth-power series for `x ≥ 1`. -/
theorem reciprocalFifthSeries_EM_enclosure {x : ℝ} (hx : 1 ≤ x) :
    fifthEMMain x ≤ reciprocalFifthSeries x ∧
      reciprocalFifthSeries x ≤ fifthEMMain x + fifthEMBound x := by
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hpartialLower : ∀ M : ℕ,
      fifthEMMain x - fifthEMMain (x + (M : ℝ)) ≤
        (∑ k ∈ Finset.range M, reciprocalFifthTerm x k) := by
    intro M
    rw [fifthEM_finite_tail_identity]
    have hrem := fifthEM_remainder_sum_nonneg hxpos M
    linarith
  have hpartialUpper : ∀ M : ℕ,
      (∑ k ∈ Finset.range M, reciprocalFifthTerm x k) ≤
        fifthEMMain x + fifthEMBound x := by
    intro M
    rw [fifthEM_finite_tail_identity]
    have hrem := fifthEM_remainder_sum_le hxpos M
    have hmainEnd : 0 ≤ fifthEMMain (x + (M : ℝ)) := by
      exact le_of_lt (fifthEMMain_pos (by
        have hM : 0 ≤ (M : ℝ) := by positivity
        linarith))
    have hboundEnd : 0 ≤ fifthEMBound (x + (M : ℝ)) := by unfold fifthEMBound; positivity
    linarith
  have hlowerLimit :
      Tendsto (fun M : ℕ => fifthEMMain x - fifthEMMain (x + (M : ℝ)))
        atTop (𝓝 (fifthEMMain x)) := by
    simpa using tendsto_const_nhds.sub (tendsto_fifthEMMain_atTop hxpos)
  have hlowerEventually : ∀ᶠ M : ℕ in atTop,
      fifthEMMain x - fifthEMMain (x + (M : ℝ)) ∈
        Set.Iic (reciprocalFifthSeries x) :=
    Filter.Eventually.of_forall (fun M =>
      le_trans (hpartialLower M) (reciprocalFifth_partial_le_series hxpos M))
  have hlowerMem : fifthEMMain x ∈ Set.Iic (reciprocalFifthSeries x) :=
    isClosed_Iic.mem_of_tendsto hlowerLimit hlowerEventually
  have hupper : reciprocalFifthSeries x ≤ fifthEMMain x + fifthEMBound x := by
    apply Real.tsum_le_of_sum_range_le
    · intro k
      unfold reciprocalFifthTerm
      positivity
    · exact hpartialUpper
  exact ⟨hlowerMem, hupper⟩

/-- Sharp finite-head plus signed-tail enclosure for the fifth-power series. -/
theorem reciprocalFifthSeries_partial_EM_enclosure
    {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    (∑ k ∈ Finset.range N, reciprocalFifthTerm x k) +
        fifthEMMain (x + (N : ℝ)) ≤ reciprocalFifthSeries x ∧
      reciprocalFifthSeries x ≤
        (∑ k ∈ Finset.range N, reciprocalFifthTerm x k) +
          fifthEMMain (x + (N : ℝ)) + fifthEMBound (x + (N : ℝ)) := by
  have htailArg : 1 ≤ x + (N : ℝ) := by
    have hNcast : (1 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN))
    linarith
  have htail := reciprocalFifthSeries_EM_enclosure htailArg
  have hshift : reciprocalFifthSeries (x + (N : ℝ)) =
      ∑' k : ℕ, reciprocalFifthTerm x (N + k) := by
    unfold reciprocalFifthSeries
    apply tsum_congr
    intro k
    simp [reciprocalFifthTerm, Nat.cast_add, add_assoc, add_left_comm, add_comm]
  rw [hshift] at htail
  rw [← reciprocalFifthSeries_eq_partial_add_tail hx N]
  constructor
  · linarith [htail.1]
  · linarith [htail.2]

end

end BetaCurvature

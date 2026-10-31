import Mathlib

/-!
# Exact telescoping bounds for the reciprocal-power tails

The scalar certificates ultimately enclose the sums
`S₂(x) = ∑ k, (x+k)⁻²` and `S₃(x) = ∑ k, (x+k)⁻³`.
This file formalizes a simple exact-rational tail comparison used as a
foundation for endpoint enclosures.  It proves finite-tail estimates by
termwise comparison with a telescoping sequence.  It does *not* by itself
establish the sharper Euler--Maclaurin bounds used by the archived certificate
files or the derivative/monotonicity facts for `1/S₂`.
-/

namespace BetaCurvature

/-- One term in the reciprocal-square series. -/
noncomputable def reciprocalSquareTerm (x : ℝ) (k : ℕ) : ℝ :=
  1 / (x + (k : ℝ)) ^ 2

/-- One term in the reciprocal-cube series. -/
noncomputable def reciprocalCubeTerm (x : ℝ) (k : ℕ) : ℝ :=
  1 / (x + (k : ℝ)) ^ 3

/-- Exact telescoping domination of one reciprocal-square term. -/
theorem inv_sq_le_telescope {z : ℝ} (hz : 1 < z) :
    1 / z ^ 2 ≤ 1 / (z - 1) - 1 / z := by
  have hz0 : 0 < z := lt_trans zero_lt_one hz
  have hzm1 : 0 < z - 1 := sub_pos.mpr hz
  have hdiff : 1 / (z - 1) - 1 / z = 1 / (z * (z - 1)) := by
    field_simp [ne_of_gt hz0, ne_of_gt hzm1]
    <;> ring
  rw [hdiff]
  apply (div_le_div_iff₀ (sq_pos_of_pos hz0) (mul_pos hz0 hzm1)).2
  nlinarith [hz]

/-- Exact telescoping domination of one reciprocal-cube term. -/
theorem inv_cube_le_telescope {z : ℝ} (hz : 1 < z) :
    1 / z ^ 3 ≤ 1 / (z - 1) ^ 2 - 1 / z ^ 2 := by
  have hz0 : 0 < z := lt_trans zero_lt_one hz
  have hzm1 : 0 < z - 1 := sub_pos.mpr hz
  have hdiff : 1 / (z - 1) ^ 2 - 1 / z ^ 2 =
      (2 * z - 1) / (z ^ 2 * (z - 1) ^ 2) := by
    field_simp [ne_of_gt hz0, ne_of_gt hzm1]
    <;> ring
  rw [hdiff]
  apply (div_le_div_iff₀ (by positivity : 0 < z ^ 3)
    (mul_pos (sq_pos_of_pos hz0) (sq_pos_of_pos hzm1))).2
  have hquad : 0 < z ^ 2 + z - 1 := by nlinarith [hz]
  have hfact : 0 < z ^ 2 * (z ^ 2 + z - 1) :=
    mul_pos (sq_pos_of_pos hz0) hquad
  nlinarith [hfact]

/--
The real-power presentation of the reciprocal-square series.  This is the
shifted p-series form accepted by Mathlib's general convergence theorem.
-/
noncomputable def reciprocalSquareRpowTerm (x : ℝ) (k : ℕ) : ℝ :=
  1 / |(k : ℝ) + x| ^ (2 : ℝ)

/-- The real-power presentation of the reciprocal-cube series. -/
noncomputable def reciprocalCubeRpowTerm (x : ℝ) (k : ℕ) : ℝ :=
  1 / |(k : ℝ) + x| ^ (3 : ℝ)

/--
The shifted reciprocal-square series is summable.  This is the classical
p-series convergence theorem, applied with exponent two, rather than a
finite-truncation assertion.
-/
theorem summable_reciprocalSquareRpowTerm (x : ℝ) :
    Summable (reciprocalSquareRpowTerm x) := by
  exact (Real.summable_one_div_nat_add_rpow x 2).2 (by norm_num)

/-- The shifted reciprocal-cube series is summable. -/
theorem summable_reciprocalCubeRpowTerm (x : ℝ) :
    Summable (reciprocalCubeRpowTerm x) := by
  exact (Real.summable_one_div_nat_add_rpow x 3).2 (by norm_num)

/-- For positive `x`, the real-power term is exactly the natural-power term. -/
theorem reciprocalSquareRpowTerm_eq_term
    {x : ℝ} (hx : 0 < x) (k : ℕ) :
    reciprocalSquareRpowTerm x k = reciprocalSquareTerm x k := by
  have hbase : 0 < (k : ℝ) + x := by positivity
  unfold reciprocalSquareRpowTerm reciprocalSquareTerm
  rw [abs_of_pos hbase]
  rw [show x + (k : ℝ) = (k : ℝ) + x by ring]
  rw [← Real.rpow_natCast ((k : ℝ) + x) 2]
  norm_num

/-- The same identification for reciprocal cubes. -/
theorem reciprocalCubeRpowTerm_eq_term
    {x : ℝ} (hx : 0 < x) (k : ℕ) :
    reciprocalCubeRpowTerm x k = reciprocalCubeTerm x k := by
  have hbase : 0 < (k : ℝ) + x := by positivity
  unfold reciprocalCubeRpowTerm reciprocalCubeTerm
  rw [abs_of_pos hbase]
  rw [show x + (k : ℝ) = (k : ℝ) + x by ring]
  rw [← Real.rpow_natCast ((k : ℝ) + x) 3]
  norm_num

/--
A series model for the trigamma function, represented as a convergent real
`tsum`.  Its equality with Mathlib's named trigamma special function is not
asserted here; this module formalizes the series analysis needed for the
certificate remainders.
-/
noncomputable def trigammaSeries (x : ℝ) : ℝ :=
  ∑' k : ℕ, reciprocalSquareTerm x k

/-- The absolutely convergent reciprocal-cube series used in derivative estimates. -/
noncomputable def reciprocalCubeSeries (x : ℝ) : ℝ :=
  ∑' k : ℕ, reciprocalCubeTerm x k

/-- Summability of the natural-power representation of the trigamma series for `x>0`. -/
theorem summable_reciprocalSquareTerm
    {x : ℝ} (hx : 0 < x) : Summable (reciprocalSquareTerm x) := by
  apply (summable_reciprocalSquareRpowTerm x).congr
  intro k
  exact reciprocalSquareRpowTerm_eq_term hx k

/-- Summability of the reciprocal-cube series for `x>0`. -/
theorem summable_reciprocalCubeTerm
    {x : ℝ} (hx : 0 < x) : Summable (reciprocalCubeTerm x) := by
  apply (summable_reciprocalCubeRpowTerm x).congr
  intro k
  exact reciprocalCubeRpowTerm_eq_term hx k

/-- Positivity of the standard trigamma series on the positive half-line. -/
theorem trigammaSeries_pos {x : ℝ} (hx : 0 < x) : 0 < trigammaSeries x := by
  have hs : Summable (reciprocalSquareTerm x) := summable_reciprocalSquareTerm hx
  have hterm : 0 < reciprocalSquareTerm x 0 := by
    unfold reciprocalSquareTerm
    positivity
  have hle : reciprocalSquareTerm x 0 ≤ ∑' k : ℕ, reciprocalSquareTerm x k := by
    have hsum := hs.sum_le_tsum ({0} : Finset ℕ) (by
      intro k hk
      exact div_nonneg (by positivity) (sq_nonneg (x + (k : ℝ))))
    simpa using hsum
  unfold trigammaSeries
  exact lt_of_lt_of_le hterm hle

/--
Exact decomposition of the trigamma series into a finite head and a shifted
infinite tail.  This connects the finite rational tail certificates to the
actual convergent reciprocal-square series.
-/
theorem trigammaSeries_eq_partial_add_tail
    {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (∑ k ∈ Finset.range N, reciprocalSquareTerm x k) +
      ∑' k : ℕ, reciprocalSquareTerm x (N + k) = trigammaSeries x := by
  unfold trigammaSeries
  have h := (summable_reciprocalSquareTerm hx).sum_add_tsum_nat_add N
  have e : ∀ k : ℕ, reciprocalSquareTerm x (k + N) = reciprocalSquareTerm x (N + k) :=
    fun k => by rw [Nat.add_comm]
  simp only [e] at h
  exact h

/-- The same finite-head/tail decomposition for the reciprocal-cube series. -/
theorem reciprocalCubeSeries_eq_partial_add_tail
    {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (∑ k ∈ Finset.range N, reciprocalCubeTerm x k) +
      ∑' k : ℕ, reciprocalCubeTerm x (N + k) = reciprocalCubeSeries x := by
  unfold reciprocalCubeSeries
  have h := (summable_reciprocalCubeTerm hx).sum_add_tsum_nat_add N
  have e : ∀ k : ℕ, reciprocalCubeTerm x (k + N) = reciprocalCubeTerm x (N + k) :=
    fun k => by rw [Nat.add_comm]
  simp only [e] at h
  exact h

/-- Every finite initial reciprocal-square sum is bounded above by the series. -/
theorem reciprocalSquare_partial_le_series
    {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (∑ k ∈ Finset.range N, reciprocalSquareTerm x k) ≤ trigammaSeries x := by
  have hs := summable_reciprocalSquareTerm hx
  have hnonneg : ∀ k : ℕ, k ∉ Finset.range N → 0 ≤ reciprocalSquareTerm x k := by
    intro k hk
    unfold reciprocalSquareTerm
    positivity
  have hle := hs.sum_le_tsum (Finset.range N) hnonneg
  simpa [trigammaSeries] using hle

/-- Every finite initial reciprocal-cube sum is bounded above by its series. -/
theorem reciprocalCube_partial_le_series
    {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (∑ k ∈ Finset.range N, reciprocalCubeTerm x k) ≤ reciprocalCubeSeries x := by
  have hs := summable_reciprocalCubeTerm hx
  have hnonneg : ∀ k : ℕ, k ∉ Finset.range N → 0 ≤ reciprocalCubeTerm x k := by
    intro k hk
    unfold reciprocalCubeTerm
    positivity
  have hle := hs.sum_le_tsum (Finset.range N) hnonneg
  simpa [reciprocalCubeSeries] using hle

/-- The reciprocal of the positive series model defined above. -/
noncomputable def reciprocalTrigammaSeries (x : ℝ) : ℝ :=
  (trigammaSeries x)⁻¹

/-- The series is at least its zeroth reciprocal-square term. -/
theorem trigammaSeries_ge_inv_sq {x : ℝ} (hx : 0 < x) :
    1 / x ^ 2 ≤ trigammaSeries x := by
  have hs : Summable (reciprocalSquareTerm x) := summable_reciprocalSquareTerm hx
  have hterm : 0 ≤ reciprocalSquareTerm x 0 := by
    unfold reciprocalSquareTerm
    positivity
  have hle : reciprocalSquareTerm x 0 ≤
      ∑' k : ℕ, reciprocalSquareTerm x k := by
    have hsum := hs.sum_le_tsum ({0} : Finset ℕ) (by
      intro k hk
      unfold reciprocalSquareTerm
      positivity)
    simpa using hsum
  simpa [trigammaSeries, reciprocalSquareTerm] using hle

/--
The reciprocal of the series model satisfies the elementary upper bound
`f(x)≤x²`. This is a genuine analytic consequence of the series definition,
not an input assumption about a placeholder function. The identification with
the reciprocal of Mathlib's named trigamma function is a separate obligation.
-/
theorem reciprocalTrigammaSeries_le_sq {x : ℝ} (hx : 0 < x) :
    reciprocalTrigammaSeries x ≤ x ^ 2 := by
  have hSpos : 0 < trigammaSeries x := trigammaSeries_pos hx
  have hfirst := trigammaSeries_ge_inv_sq hx
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero (ne_of_gt hx)
  have hmul : 1 ≤ trigammaSeries x * x ^ 2 :=
    (div_le_iff₀ hx2).1 hfirst
  unfold reciprocalTrigammaSeries
  rw [inv_eq_one_div, div_le_iff₀ hSpos]
  linarith [hmul, mul_comm (trigammaSeries x) (x ^ 2)]

/-- The reciprocal trigamma series is positive. -/
theorem reciprocalTrigammaSeries_pos {x : ℝ} (hx : 0 < x) :
    0 < reciprocalTrigammaSeries x := by
  unfold reciprocalTrigammaSeries
  exact inv_pos.mpr (trigammaSeries_pos hx)

/-- A finite telescoping sum identity. -/
theorem sum_range_sub_shift (g : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, (g k - g (k + 1))) = g 0 - g N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/--
Finite part of a reciprocal-square tail, starting at index `N`, is bounded by
the first telescoping term.  This is exact over `ℝ`; for rational `x`, all
quantities on the right are rational.
-/
theorem finite_reciprocal_square_tail_bound
    {x : ℝ} (hx : 0 < x) (N M : ℕ) (hN : 0 < N) :
    (∑ k ∈ Finset.range M, reciprocalSquareTerm x (N + k)) ≤
      1 / (x + (N : ℝ) - 1) := by
  have hNcast : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN))
  let g : ℕ → ℝ := fun k => 1 / (x + (N : ℝ) + (k : ℝ) - 1)
  have hterm : ∀ k ∈ Finset.range M,
      reciprocalSquareTerm x (N + k) ≤ g k - g (k + 1) := by
    intro k hk
    have hkcast : 0 ≤ (k : ℝ) := by positivity
    have hz : 1 < x + (N : ℝ) + (k : ℝ) := by linarith
    have ht := inv_sq_le_telescope hz
    have hg0 : g k = 1 / (x + (N : ℝ) + (k : ℝ) - 1) := rfl
    have hg1 : g (k + 1) = 1 / (x + (N : ℝ) + (k : ℝ)) := by
      dsimp [g]; push_cast; ring
    have hr : reciprocalSquareTerm x (N + k) = 1 / (x + (N : ℝ) + (k : ℝ)) ^ 2 := by
      unfold reciprocalSquareTerm; push_cast; ring
    calc reciprocalSquareTerm x (N + k) = 1 / (x + (N : ℝ) + (k : ℝ)) ^ 2 := hr
      _ ≤ 1 / (x + (N : ℝ) + (k : ℝ) - 1) - 1 / (x + (N : ℝ) + (k : ℝ)) := ht
      _ = g k - g (k + 1) := by rw [hg0, hg1]
  have htel := sum_range_sub_shift g M
  have hgM : 0 ≤ g M := by
    have hMn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    dsimp [g]
    apply div_nonneg zero_le_one
    linarith
  calc
    (∑ k ∈ Finset.range M, reciprocalSquareTerm x (N + k)) ≤
        ∑ k ∈ Finset.range M, (g k - g (k + 1)) := by
          exact Finset.sum_le_sum hterm
    _ = g 0 - g M := htel
    _ ≤ g 0 := by linarith
    _ = 1 / (x + (N : ℝ) - 1) := by
          dsimp [g]
          congr 1
          ring

/--
Finite part of the reciprocal-cube tail, again dominated by a telescoping
rational endpoint bound.
-/
theorem finite_reciprocal_cube_tail_bound
    {x : ℝ} (hx : 0 < x) (N M : ℕ) (hN : 0 < N) :
    (∑ k ∈ Finset.range M, reciprocalCubeTerm x (N + k)) ≤
      1 / (x + (N : ℝ) - 1) ^ 2 := by
  have hNcast : (1 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN))
  let g : ℕ → ℝ := fun k => 1 / (x + (N : ℝ) + (k : ℝ) - 1) ^ 2
  have hterm : ∀ k ∈ Finset.range M,
      reciprocalCubeTerm x (N + k) ≤ g k - g (k + 1) := by
    intro k hk
    have hkcast : 0 ≤ (k : ℝ) := by positivity
    have hz : 1 < x + (N : ℝ) + (k : ℝ) := by linarith
    have ht := inv_cube_le_telescope hz
    have hg0 : g k = 1 / (x + (N : ℝ) + (k : ℝ) - 1) ^ 2 := rfl
    have hg1 : g (k + 1) = 1 / (x + (N : ℝ) + (k : ℝ)) ^ 2 := by
      dsimp [g]; push_cast; ring
    have hr : reciprocalCubeTerm x (N + k) = 1 / (x + (N : ℝ) + (k : ℝ)) ^ 3 := by
      unfold reciprocalCubeTerm; push_cast; ring
    calc reciprocalCubeTerm x (N + k) = 1 / (x + (N : ℝ) + (k : ℝ)) ^ 3 := hr
      _ ≤ 1 / (x + (N : ℝ) + (k : ℝ) - 1) ^ 2 - 1 / (x + (N : ℝ) + (k : ℝ)) ^ 2 := ht
      _ = g k - g (k + 1) := by rw [hg0, hg1]
  have htel := sum_range_sub_shift g M
  have hgM : 0 ≤ g M := by
    dsimp [g]
    positivity
  calc
    (∑ k ∈ Finset.range M, reciprocalCubeTerm x (N + k)) ≤
        ∑ k ∈ Finset.range M, (g k - g (k + 1)) := by
          exact Finset.sum_le_sum hterm
    _ = g 0 - g M := htel
    _ ≤ g 0 := by linarith
    _ = 1 / (x + (N : ℝ) - 1) ^ 2 := by
          dsimp [g]
          congr 1
          ring

/--
The infinite reciprocal-square tail is bounded by the first endpoint of its
telescoping majorant.  Unlike `finite_reciprocal_square_tail_bound`, this is a
statement about the actual `tsum`, obtained from bounds for every finite partial
sum by Mathlib's order theorem for summable real series.
-/
theorem reciprocalSquare_tsum_tail_bound
    {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    (∑' k : ℕ, reciprocalSquareTerm x (N + k)) ≤
      1 / (x + (N : ℝ) - 1) := by
  apply Real.tsum_le_of_sum_range_le
  · intro k
    unfold reciprocalSquareTerm
    positivity
  · intro M
    exact finite_reciprocal_square_tail_bound hx N M hN

/-- Infinite reciprocal-cube tails have the analogous telescoping bound. -/
theorem reciprocalCube_tsum_tail_bound
    {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    (∑' k : ℕ, reciprocalCubeTerm x (N + k)) ≤
      1 / (x + (N : ℝ) - 1) ^ 2 := by
  apply Real.tsum_le_of_sum_range_le
  · intro k
    unfold reciprocalCubeTerm
    positivity
  · intro M
    exact finite_reciprocal_cube_tail_bound hx N M hN

/-- Reciprocal-square terms decrease as the positive argument increases. -/
theorem reciprocalSquareTerm_antitone
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (k : ℕ) :
    reciprocalSquareTerm v k ≤ reciprocalSquareTerm u k := by
  have huK : 0 < u + (k : ℝ) := by positivity
  have hvK : 0 < v + (k : ℝ) := by
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hbase : u + (k : ℝ) ≤ v + (k : ℝ) := by linarith
  have hsq : (u + (k : ℝ)) ^ 2 ≤ (v + (k : ℝ)) ^ 2 := by
    nlinarith [hbase, huK, hvK]
  unfold reciprocalSquareTerm
  apply (div_le_div_iff₀ (sq_pos_of_pos hvK) (sq_pos_of_pos huK)).2
  nlinarith [hsq]

/-- A finite-head plus explicit-tail upper enclosure for the trigamma series. -/
theorem trigammaSeries_le_partial_plus_tail_bound
    {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    trigammaSeries x ≤
      (∑ k ∈ Finset.range N, reciprocalSquareTerm x k) +
        1 / (x + (N : ℝ) - 1) := by
  rw [← trigammaSeries_eq_partial_add_tail hx N]
  exact add_le_add_left (reciprocalSquare_tsum_tail_bound hx N hN) _

/-- A finite-head plus explicit-tail upper enclosure for the reciprocal-cube series. -/
theorem reciprocalCubeSeries_le_partial_plus_tail_bound
    {x : ℝ} (hx : 0 < x) (N : ℕ) (hN : 0 < N) :
    reciprocalCubeSeries x ≤
      (∑ k ∈ Finset.range N, reciprocalCubeTerm x k) +
        1 / (x + (N : ℝ) - 1) ^ 2 := by
  rw [← reciprocalCubeSeries_eq_partial_add_tail hx N]
  exact add_le_add_left (reciprocalCube_tsum_tail_bound hx N hN) _

/--
A rigorous interval enclosure for the series model on a positive interval.
The lower endpoint is evaluated at the right endpoint using a finite partial
sum; the upper endpoint is evaluated at the left endpoint with an explicit
telescoping remainder.  This is a reusable bridge from rational endpoint data
to the actual infinite series, though it does not by itself provide the
Euler--Maclaurin enclosures used in every archived certificate.
-/
theorem trigammaSeries_enclosure_on_interval
    {x₀ x x₁ : ℝ} (hx₀ : 0 < x₀) (hx₀x : x₀ ≤ x) (hxx₁ : x ≤ x₁)
    (N : ℕ) (hN : 0 < N) :
    (∑ k ∈ Finset.range N, reciprocalSquareTerm x₁ k) ≤ trigammaSeries x ∧
      trigammaSeries x ≤
        (∑ k ∈ Finset.range N, reciprocalSquareTerm x₀ k) +
          1 / (x₀ + (N : ℝ) - 1) := by
  have hx : 0 < x := lt_of_lt_of_le hx₀ hx₀x
  have hLowerTerm : ∀ k ∈ Finset.range N,
      reciprocalSquareTerm x₁ k ≤ reciprocalSquareTerm x k := by
    intro k hk
    exact reciprocalSquareTerm_antitone hx hxx₁ k
  have hLowerSum :
      (∑ k ∈ Finset.range N, reciprocalSquareTerm x₁ k) ≤
        ∑ k ∈ Finset.range N, reciprocalSquareTerm x k :=
    Finset.sum_le_sum hLowerTerm
  have hPartial :
      (∑ k ∈ Finset.range N, reciprocalSquareTerm x k) ≤ trigammaSeries x :=
    reciprocalSquare_partial_le_series hx N
  have hUpperPartial :
      (∑ k ∈ Finset.range N, reciprocalSquareTerm x k) ≤
        ∑ k ∈ Finset.range N, reciprocalSquareTerm x₀ k := by
    apply Finset.sum_le_sum
    intro k hk
    exact reciprocalSquareTerm_antitone hx₀ hx₀x k
  have hUpperTail :
      1 / (x + (N : ℝ) - 1) ≤ 1 / (x₀ + (N : ℝ) - 1) := by
    have hleft : 0 < x₀ + (N : ℝ) - 1 := by
      have hNcast : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hN))
      linarith
    have hright : 0 < x + (N : ℝ) - 1 := by linarith [hleft, hx₀x]
    have hden : x₀ + (N : ℝ) - 1 ≤ x + (N : ℝ) - 1 := by linarith
    apply (div_le_div_iff₀ hright hleft).2
    nlinarith [hden]
  have hUpperAtX := trigammaSeries_le_partial_plus_tail_bound hx N hN
  constructor
  · exact le_trans hLowerSum hPartial
  · calc
      trigammaSeries x ≤
          (∑ k ∈ Finset.range N, reciprocalSquareTerm x k) +
            1 / (x + (N : ℝ) - 1) := hUpperAtX
      _ ≤ (∑ k ∈ Finset.range N, reciprocalSquareTerm x₀ k) +
            1 / (x₀ + (N : ℝ) - 1) := add_le_add hUpperPartial hUpperTail

end BetaCurvature

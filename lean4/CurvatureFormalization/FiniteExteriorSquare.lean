import CurvatureFormalization.RankOneGeometry
import CurvatureFormalization.ExteriorSquareSchur

/-!
# Full finite-index contraction of the exterior-square gap

This file records the contraction on *all ordered indices*.  Using all ordered
pairs avoids hiding orientation conventions in a pair-index subtype.  The
antisymmetric coordinates are `x i j - x j i`; each unoriented bivector is
therefore counted twice in each pair slot.  Consequently the identity below is
four times the customary `i < j` quadratic-form identity.

The pointwise coefficient identity is imported from `RankOneGeometry`; the
proof below performs the finite sums and retains every cross term.
-/

namespace CurvatureFormalization

noncomputable section

/-- Antisymmetric coordinates obtained from an arbitrary array. -/
def skewExteriorCoordinate {ι : Type*} (x : ι → ι → ℝ) (i j : ι) : ℝ :=
  x i j - x j i

@[simp] theorem skewExteriorCoordinate_swap {ι : Type*}
    (x : ι → ι → ℝ) (i j : ι) :
    skewExteriorCoordinate x j i = -skewExteriorCoordinate x i j := by
  simp [skewExteriorCoordinate]
  ring

@[simp] theorem skewExteriorCoordinate_diag {ι : Type*}
    (x : ι → ι → ℝ) (i : ι) :
    skewExteriorCoordinate x i i = 0 := by
  simp [skewExteriorCoordinate]

/-- The complete four-index contraction of the exterior-square gap. -/
def exteriorGapFullContraction {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ) (d p : ι → ℝ) (x : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    skewExteriorCoordinate x i j * exteriorGapEntry A d p i j k l *
      skewExteriorCoordinate x k l

/-- The full ordered-index diagonal mass. -/
def exteriorGapFullDiagonalMass {ι : Type*} [Fintype ι]
    (A : ℝ) (d : ι → ℝ) (x : ι → ι → ℝ) : ℝ :=
  ∑ i, ∑ j, (2 * A - d i * d j) * (skewExteriorCoordinate x i j) ^ 2

/-- The row-square mass in the rank-one correction. -/
def exteriorGapFullRowSquareMass {ι : Type*} [Fintype ι]
    (d p : ι → ℝ) (x : ι → ι → ℝ) : ℝ :=
  ∑ i, d i * (∑ j, p j * skewExteriorCoordinate x i j) ^ 2

private lemma sum_four_kronecker_ik {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, kroneckerDelta i k * F i j k l) =
      ∑ i, ∑ j, ∑ l, F i j i l := by
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have hcongr : (∑ k, ∑ l, kroneckerDelta i k * F i j k l) =
      ∑ k, if i = k then ∑ l, F i j k l else 0 := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hik : i = k <;> simp [kroneckerDelta, hik]
  rw [hcongr, Finset.sum_ite_eq Finset.univ i]
  simp [Finset.mem_univ]

private lemma sum_four_kronecker_jl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, kroneckerDelta j l * F i j k l) =
      ∑ i, ∑ j, ∑ k, F i j k j := by
  refine Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_)))
  have hcongr : (∑ l, kroneckerDelta j l * F i j k l) =
      ∑ l, if j = l then F i j k l else 0 := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    by_cases hjl : j = l <;> simp [kroneckerDelta, hjl]
  rw [hcongr, Finset.sum_ite_eq Finset.univ j]
  simp [Finset.mem_univ]

private lemma sum_four_kronecker_il {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, kroneckerDelta i l * F i j k l) =
      ∑ i, ∑ j, ∑ k, F i j k i := by
  refine Finset.sum_congr rfl (fun i _ =>
    Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_)))
  have hcongr : (∑ l, kroneckerDelta i l * F i j k l) =
      ∑ l, if i = l then F i j k l else 0 := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    by_cases hil : i = l <;> simp [kroneckerDelta, hil]
  rw [hcongr, Finset.sum_ite_eq Finset.univ i]
  simp [Finset.mem_univ]

private lemma sum_four_kronecker_jk {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : ι → ι → ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, kroneckerDelta j k * F i j k l) =
      ∑ i, ∑ j, ∑ l, F i j j l := by
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have hcongr : (∑ k, ∑ l, kroneckerDelta j k * F i j k l) =
      ∑ k, if j = k then ∑ l, F i j k l else 0 := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    by_cases hjk : j = k <;> simp [kroneckerDelta, hjk]
  rw [hcongr, Finset.sum_ite_eq Finset.univ j]
  simp [Finset.mem_univ]

/--
The diagonal term in the full contraction is twice the full ordered-index
diagonal mass.
-/
theorem exterior_gap_full_diagonal_contraction_identity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ) (d : ι → ℝ) (x : ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l,
      skewExteriorCoordinate x i j *
        ((2 * A - d i * d j) *
          (kroneckerDelta i k * kroneckerDelta j l -
            kroneckerDelta i l * kroneckerDelta j k)) *
        skewExteriorCoordinate x k l) =
      2 * exteriorGapFullDiagonalMass A d x := by
  classical
  let y := skewExteriorCoordinate x
  have hskew : ∀ i j, y j i = -y i j := skewExteriorCoordinate_swap x
  have hsplit : ∀ i j k l,
      y i j *
        ((2 * A - d i * d j) *
          (kroneckerDelta i k * kroneckerDelta j l -
            kroneckerDelta i l * kroneckerDelta j k)) *
        y k l =
      kroneckerDelta i k * (kroneckerDelta j l * ((2 * A - d i * d j) * y i j * y k l)) -
      kroneckerDelta i l * (kroneckerDelta j k * ((2 * A - d i * d j) * y i j * y k l)) := by
    intro i j k l
    ring
  change (∑ i, ∑ j, ∑ k, ∑ l,
      y i j *
        ((2 * A - d i * d j) *
          (kroneckerDelta i k * kroneckerDelta j l -
            kroneckerDelta i l * kroneckerDelta j k)) *
        y k l) =
    2 * exteriorGapFullDiagonalMass A d x
  simp_rw [hsplit, Finset.sum_sub_distrib]
  rw [sum_four_kronecker_ik, sum_four_kronecker_il]
  have hterm1 :
      (∑ i, ∑ j, ∑ l, kroneckerDelta j l * ((2 * A - d i * d j) * y i j * y i l)) =
        exteriorGapFullDiagonalMass A d x := by
    unfold exteriorGapFullDiagonalMass
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
    have hcongr : (∑ l, kroneckerDelta j l * ((2 * A - d i * d j) * y i j * y i l)) =
        ∑ l, if j = l then (2 * A - d i * d j) * y i j * y i l else 0 := by
      refine Finset.sum_congr rfl (fun l _ => ?_)
      by_cases hjl : j = l <;> simp [kroneckerDelta, hjl]
    rw [hcongr, Finset.sum_ite_eq Finset.univ j]
    simp [Finset.mem_univ]
    dsimp [y]
    ring
  have hterm2 :
      (∑ i, ∑ j, ∑ k, kroneckerDelta j k * ((2 * A - d i * d j) * y i j * y k i)) =
        -exteriorGapFullDiagonalMass A d x := by
    unfold exteriorGapFullDiagonalMass
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hcongr : (∑ k, kroneckerDelta j k * ((2 * A - d i * d j) * y i j * y k i)) =
        ∑ k, if j = k then (2 * A - d i * d j) * y i j * y k i else 0 := by
      refine Finset.sum_congr rfl (fun k _ => ?_)
      by_cases hjk : j = k <;> simp [kroneckerDelta, hjk]
    rw [hcongr, Finset.sum_ite_eq Finset.univ j]
    simp [Finset.mem_univ]
    rw [hskew j i]
    dsimp [y]
    ring
  rw [hterm1, hterm2]
  ring

/--
The rank-one term in the full contraction is exactly four copies of the row
square.  This intermediate statement makes the cancellation of the four
Kronecker-delta cross terms independently reusable.
-/
theorem exterior_gap_full_rank_one_contraction_identity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ} (hA : A ≠ 0) (d p : ι → ℝ) (x : ι → ι → ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l,
      skewExteriorCoordinate x i j *
        ((d i * kroneckerDelta i k * p j * p l
            + p i * p k * d j * kroneckerDelta j l
            - d i * kroneckerDelta i l * p j * p k
            - p i * p l * d j * kroneckerDelta j k) / A) *
        skewExteriorCoordinate x k l) =
      (4 / A) * exteriorGapFullRowSquareMass d p x := by
  classical
  let y := skewExteriorCoordinate x
  have hskew : ∀ i j, y j i = -y i j := skewExteriorCoordinate_swap x
  change (∑ i, ∑ j, ∑ k, ∑ l,
      y i j *
        ((d i * kroneckerDelta i k * p j * p l
            + p i * p k * d j * kroneckerDelta j l
            - d i * kroneckerDelta i l * p j * p k
            - p i * p l * d j * kroneckerDelta j k) / A) *
        y k l) =
      (4 / A) * exteriorGapFullRowSquareMass d p x
  have hsplit : ∀ i j k l,
      y i j *
        ((d i * kroneckerDelta i k * p j * p l
            + p i * p k * d j * kroneckerDelta j l
            - d i * kroneckerDelta i l * p j * p k
            - p i * p l * d j * kroneckerDelta j k) / A) *
        y k l =
      (kroneckerDelta i k * (y i j * d i * p j * p l * y k l)) / A +
      (kroneckerDelta j l * (y i j * p i * p k * d j * y k l)) / A -
      (kroneckerDelta i l * (y i j * d i * p j * p k * y k l)) / A -
      (kroneckerDelta j k * (y i j * p i * p l * d j * y k l)) / A := by
    intro i j k l
    ring
  simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [sum_four_kronecker_ik, sum_four_kronecker_jl, sum_four_kronecker_il, sum_four_kronecker_jk]
  have hR : exteriorGapFullRowSquareMass d p x = ∑ i, ∑ j, ∑ l, d i * p j * p l * y i j * y i l := by
    unfold exteriorGapFullRowSquareMass
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => ?_))
    dsimp [y]; ring
  have h1 : (∑ i, ∑ j, ∑ l, y i j * d i * p j * p l * y i l) = exteriorGapFullRowSquareMass d p x := by
    rw [hR]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun l _ => by ring)))
  have h2 : (∑ i, ∑ j, ∑ k, y i j * p i * p k * d j * y k j) = exteriorGapFullRowSquareMass d p x := by
    rw [hR, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun k _ => ?_))
    rw [hskew i j, hskew k j]; ring
  have h3 : (∑ i, ∑ j, ∑ k, y i j * d i * p j * p k * y k i) = -exteriorGapFullRowSquareMass d p x := by
    rw [hR, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [hskew k i]; ring
  have h4 : (∑ i, ∑ j, ∑ l, y i j * p i * p l * d j * y j l) = -exteriorGapFullRowSquareMass d p x := by
    rw [hR, Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [hskew i j]; ring
  rw [h1, h2, h3, h4]
  field_simp [hA]
  ring

/--
Full finite-index contraction identity for `2 A I_{∧²} - ∧²(D - ppᵀ/A)`.

The right-hand side is four times the standard oriented-pair formula:
`Σ_{i<j}(2A-dᵢdⱼ)xᵢⱼ² + A⁻¹ Σᵢ dᵢ(Σⱼ pⱼxᵢⱼ)²`.
No termwise sign or cross-term condition is assumed: antisymmetry is built into
`skewExteriorCoordinate`.
-/
theorem exterior_gap_full_contraction_identity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ} (hA : A ≠ 0) (d p : ι → ℝ) (x : ι → ι → ℝ) :
    exteriorGapFullContraction A d p x =
      2 * exteriorGapFullDiagonalMass A d x +
        (4 / A) * exteriorGapFullRowSquareMass d p x := by
  unfold exteriorGapFullContraction
  have hentry : ∀ i j k l,
      skewExteriorCoordinate x i j * exteriorGapEntry A d p i j k l *
        skewExteriorCoordinate x k l =
      skewExteriorCoordinate x i j *
        ((2 * A - d i * d j) *
          (kroneckerDelta i k * kroneckerDelta j l -
            kroneckerDelta i l * kroneckerDelta j k)) *
        skewExteriorCoordinate x k l +
      skewExteriorCoordinate x i j *
        ((d i * kroneckerDelta i k * p j * p l
            + p i * p k * d j * kroneckerDelta j l
            - d i * kroneckerDelta i l * p j * p k
            - p i * p l * d j * kroneckerDelta j k) / A) *
        skewExteriorCoordinate x k l := by
    intro i j k l
    rw [exterior_gap_entry_identity hA d p i j k l]
    ring
  simp_rw [hentry, Finset.sum_add_distrib]
  rw [exterior_gap_full_diagonal_contraction_identity A d x,
      exterior_gap_full_rank_one_contraction_identity hA d p x]

/-- The full contraction is nonnegative when the diagonal coefficients and
rank-one weights have the natural signs.  This is the direct positivity
corollary of the ordered-index identity, with no change to an `i < j` indexing
convention. -/
theorem exterior_gap_full_contraction_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ} (hA : 0 < A) (d p : ι → ℝ) (x : ι → ι → ℝ)
    (hd : ∀ i, 0 ≤ d i)
    (hdiag : ∀ i j, 0 ≤ 2 * A - d i * d j) :
    0 ≤ exteriorGapFullContraction A d p x := by
  rw [exterior_gap_full_contraction_identity (ne_of_gt hA)]
  have hmass : 0 ≤ exteriorGapFullDiagonalMass A d x := by
    unfold exteriorGapFullDiagonalMass
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (hdiag i j) (sq_nonneg _)
  have hrow : 0 ≤ exteriorGapFullRowSquareMass d p x := by
    unfold exteriorGapFullRowSquareMass
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hd i) (sq_nonneg _)
  have hscale : 0 ≤ (4 : ℝ) / A := by positivity
  exact add_nonneg (mul_nonneg (by norm_num) hmass) (mul_nonneg hscale hrow)

/-- Strict positivity of the full exterior-square contraction follows if at
least one antisymmetric coordinate has a strictly positive diagonal gap, while
all other diagonal gaps and all rank-one weights are nonnegative. -/
theorem exterior_gap_full_contraction_pos_of_positive_skew_pair
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ} (hA : 0 < A) (d p : ι → ℝ) (x : ι → ι → ℝ)
    (hd : ∀ i, 0 ≤ d i)
    (hdiag : ∀ i j, 0 ≤ 2 * A - d i * d j)
    (i₀ j₀ : ι)
    (hcoef : 0 < 2 * A - d i₀ * d j₀)
    (hskew : skewExteriorCoordinate x i₀ j₀ ≠ 0) :
    0 < exteriorGapFullContraction A d p x := by
  rw [exterior_gap_full_contraction_identity (ne_of_gt hA)]
  let term : ι → ι → ℝ := fun i j =>
    (2 * A - d i * d j) * (skewExteriorCoordinate x i j) ^ 2
  have htermNonneg : ∀ i j, 0 ≤ term i j := by
    intro i j
    dsimp [term]
    exact mul_nonneg (hdiag i j) (sq_nonneg _)
  have htermPos : 0 < term i₀ j₀ := by
    dsimp [term]
    exact mul_pos hcoef (sq_pos_of_ne_zero hskew)
  have hinnerNonneg : ∀ i, 0 ≤ ∑ j, term i j := by
    intro i
    apply Finset.sum_nonneg
    intro j _
    exact htermNonneg i j
  have hinnerLe : term i₀ j₀ ≤ ∑ j, term i₀ j := by
    simpa using (Finset.single_le_sum (s := Finset.univ)
      (f := fun j => term i₀ j) (fun j _ => htermNonneg i₀ j)
      (Finset.mem_univ j₀))
  have hinnerPos : 0 < ∑ j, term i₀ j := lt_of_lt_of_le htermPos hinnerLe
  have hmassLe : (∑ j, term i₀ j) ≤ ∑ i, ∑ j, term i j := by
    simpa using (Finset.single_le_sum (s := Finset.univ)
      (f := fun i => ∑ j, term i j) (fun i _ => hinnerNonneg i)
      (Finset.mem_univ i₀))
  have hmassPos : 0 < ∑ i, ∑ j, term i j := lt_of_lt_of_le hinnerPos hmassLe
  have hmass : 0 < exteriorGapFullDiagonalMass A d x := by
    unfold exteriorGapFullDiagonalMass
    simpa [term] using hmassPos
  have hrow : 0 ≤ exteriorGapFullRowSquareMass d p x := by
    unfold exteriorGapFullRowSquareMass
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hd i) (sq_nonneg _)
  have hscale : 0 < (4 : ℝ) / A := by positivity
  have hdiagPos : 0 < 2 * exteriorGapFullDiagonalMass A d x := by positivity
  have hrowPos : 0 ≤ (4 / A) * exteriorGapFullRowSquareMass d p x :=
    mul_nonneg (le_of_lt hscale) hrow
  linarith

end

end CurvatureFormalization

import Mathlib
import CurvatureFormalization.RankOneGeometry

/-!
# Coordinate derivatives and first/second fundamental-form data for the
# Lorentzian embedding used in the Dirichlet geometry argument

The file works componentwise for finite parameter index types.  Keeping the
coordinate curves explicit lets Lean check the scalar chain rule without
introducing an unverified manifold API wrapper.  `chiD` and `chiDD` are the
first and second derivatives of the graph primitive; their derivative facts
are supplied as ordinary `HasDerivAt` hypotheses, so no axiom is introduced.
-/

namespace CurvatureFormalization

noncomputable section

/-- The graph map `alpha ↦ (chi(alphaᵢ), chi(Σ alphaᵢ))` into Minkowski space. -/
def dirichletLorentzianEmbedding {ι : Type*} [Fintype ι]
    (chi : ℝ → ℝ) (alpha : ι → ℝ) : (ι → ℝ) × ℝ :=
  (fun i => chi (alpha i), chi (∑ i, alpha i))

/-- A straight coordinate path through `alpha` with tangent `v`. -/
def dirichletLorentzianEmbeddingPath {ι : Type*} [Fintype ι]
    (chi : ℝ → ℝ) (alpha v : ι → ℝ) (t : ℝ) : (ι → ℝ) × ℝ :=
  dirichletLorentzianEmbedding chi (fun i => t * v i + alpha i)

/-- First variation of the embedding when `chiD = chi'`. -/
def dirichletLorentzianFirstVariation {ι : Type*} [Fintype ι]
    (chiD : ℝ → ℝ) (alpha v : ι → ℝ) : (ι → ℝ) × ℝ :=
  (fun i => chiD (alpha i) * v i, chiD (∑ i, alpha i) * ∑ i, v i)

/-- First variation at `alpha + t*w`, in a fixed tangent direction `v`. -/
def dirichletLorentzianFirstVariationPath {ι : Type*} [Fintype ι]
    (chiD : ℝ → ℝ) (alpha v w : ι → ℝ) (t : ℝ) : (ι → ℝ) × ℝ :=
  dirichletLorentzianFirstVariation chiD (fun i => t * w i + alpha i) v

/-- The mixed second variation determined by `chiDD = chi''`. -/
def dirichletLorentzianSecondVariation {ι : Type*} [Fintype ι]
    (chiDD : ℝ → ℝ) (alpha v w : ι → ℝ) : (ι → ℝ) × ℝ :=
  (fun i => chiDD (alpha i) * v i * w i,
    chiDD (∑ i, alpha i) * (∑ i, v i) * (∑ i, w i))

/-- The spatial coordinate of a straight embedding path has the expected derivative. -/
theorem dirichlet_embedding_path_spatial_hasDerivAt
    {ι : Type*} [Fintype ι]
    (chi chiD : ℝ → ℝ)
    (hchi : ∀ x, HasDerivAt chi (chiD x) x)
    (alpha v : ι → ℝ) (i : ι) :
    HasDerivAt
      (fun t : ℝ => (dirichletLorentzianEmbeddingPath chi alpha v t).1 i)
      (chiD (alpha i) * v i) 0 := by
  change HasDerivAt (fun t : ℝ => chi (t * v i + alpha i)) _ _
  have hmul : HasDerivAt (fun t : ℝ => t * v i) (v i) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (v i)
  have hlin : HasDerivAt (fun t : ℝ => t * v i + alpha i) (v i) 0 :=
    hmul.add_const (alpha i)
  have hchiAt : HasDerivAt chi (chiD (alpha i)) (0 * v i + alpha i) := by
    simpa using hchi (alpha i)
  simpa using hchiAt.comp 0 hlin

/-- The time coordinate has derivative `chi'(Σ alphaᵢ) Σ vᵢ`. -/
theorem dirichlet_embedding_path_time_hasDerivAt
    {ι : Type*} [Fintype ι]
    (chi chiD : ℝ → ℝ)
    (hchi : ∀ x, HasDerivAt chi (chiD x) x)
    (alpha v : ι → ℝ) :
    HasDerivAt
      (fun t : ℝ => (dirichletLorentzianEmbeddingPath chi alpha v t).2)
      (chiD (∑ i, alpha i) * ∑ i, v i) 0 := by
  change HasDerivAt (fun t : ℝ => chi (∑ i, (t * v i + alpha i))) _ _
  have hmul : HasDerivAt (fun t : ℝ => t * (∑ i, v i)) (∑ i, v i) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (∑ i, v i)
  have hlinear : HasDerivAt
      (fun t : ℝ => t * (∑ i, v i) + ∑ i, alpha i)
      (∑ i, v i) 0 := hmul.add_const (∑ i, alpha i)
  have hsum : (fun t : ℝ => ∑ i, (t * v i + alpha i)) =
      (fun t : ℝ => t * (∑ i, v i) + ∑ i, alpha i) := by
    funext t
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hlinear' : HasDerivAt
      (fun t : ℝ => ∑ i, (t * v i + alpha i)) (∑ i, v i) 0 := by
    simpa only [hsum] using hlinear
  have hchiAt : HasDerivAt chi (chiD (∑ i, alpha i))
      (∑ i, (0 * v i + alpha i)) := by
    simpa using hchi (∑ i, alpha i)
  simpa using hchiAt.comp 0 hlinear'

/-- When `chi' = 1/√f`, the explicit embedding derivative is the tangent map
used in the Fisher--Rao pullback identity. -/
theorem dirichlet_embedding_path_spatial_derivative_is_tangent
    {ι : Type*} [Fintype ι]
    (f chi chiD : ℝ → ℝ)
    (hchi : ∀ x, HasDerivAt chi (chiD x) x)
    (hchiD : ∀ x, chiD x = 1 / Real.sqrt (f x))
    (alpha v : ι → ℝ) (i : ι) :
    HasDerivAt
      (fun t : ℝ => (dirichletLorentzianEmbeddingPath chi alpha v t).1 i)
      (v i / Real.sqrt (f (alpha i))) 0 := by
  simpa only [hchiD (alpha i), one_div, div_eq_mul_inv,
    one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm] using
    dirichlet_embedding_path_spatial_hasDerivAt chi chiD hchi alpha v i

/-- The time derivative of the same embedding is the aggregate tangent coordinate. -/
theorem dirichlet_embedding_path_time_derivative_is_tangent
    {ι : Type*} [Fintype ι]
    (f chi chiD : ℝ → ℝ)
    (hchi : ∀ x, HasDerivAt chi (chiD x) x)
    (hchiD : ∀ x, chiD x = 1 / Real.sqrt (f x))
    (alpha v : ι → ℝ) :
    HasDerivAt
      (fun t : ℝ => (dirichletLorentzianEmbeddingPath chi alpha v t).2)
      ((∑ i, v i) / Real.sqrt (f (∑ i, alpha i))) 0 := by
  simpa only [hchiD (∑ i, alpha i), one_div, div_eq_mul_inv,
    one_mul, mul_one, mul_assoc, mul_comm, mul_left_comm] using
    dirichlet_embedding_path_time_hasDerivAt chi chiD hchi alpha v

/-- The derivative of the first variation in direction `w` is the mixed second variation. -/
theorem dirichlet_first_variation_path_spatial_hasDerivAt
    {ι : Type*} [Fintype ι]
    (chiD chiDD : ℝ → ℝ)
    (hchiD : ∀ x, HasDerivAt chiD (chiDD x) x)
    (alpha v w : ι → ℝ) (i : ι) :
    HasDerivAt
      (fun t : ℝ => (dirichletLorentzianFirstVariationPath chiD alpha v w t).1 i)
      (chiDD (alpha i) * w i * v i) 0 := by
  change HasDerivAt (fun t : ℝ => chiD (t * w i + alpha i) * v i) _ _
  have hmul : HasDerivAt (fun t : ℝ => t * w i) (w i) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (w i)
  have hlin : HasDerivAt (fun t : ℝ => t * w i + alpha i) (w i) 0 :=
    hmul.add_const (alpha i)
  have hchiDAt : HasDerivAt chiD (chiDD (alpha i)) (0 * w i + alpha i) := by
    simpa using hchiD (alpha i)
  have hcomp := hchiDAt.comp 0 hlin
  simpa [mul_assoc] using hcomp.mul_const (v i)

/-- The derivative of the time component of the first variation is the mixed second variation. -/
theorem dirichlet_first_variation_path_time_hasDerivAt
    {ι : Type*} [Fintype ι]
    (chiD chiDD : ℝ → ℝ)
    (hchiD : ∀ x, HasDerivAt chiD (chiDD x) x)
    (alpha v w : ι → ℝ) :
    HasDerivAt
      (fun t : ℝ => (dirichletLorentzianFirstVariationPath chiD alpha v w t).2)
      (chiDD (∑ i, alpha i) * (∑ i, w i) * (∑ i, v i)) 0 := by
  change HasDerivAt
    (fun t : ℝ => chiD (∑ i, (t * w i + alpha i)) * (∑ i, v i)) _ _
  have hmul : HasDerivAt (fun t : ℝ => t * (∑ i, w i)) (∑ i, w i) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (∑ i, w i)
  have hlinear : HasDerivAt
      (fun t : ℝ => t * (∑ i, w i) + ∑ i, alpha i)
      (∑ i, w i) 0 := hmul.add_const (∑ i, alpha i)
  have hsum : (fun t : ℝ => ∑ i, (t * w i + alpha i)) =
      (fun t : ℝ => t * (∑ i, w i) + ∑ i, alpha i) := by
    funext t
    simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hlinear' : HasDerivAt
      (fun t : ℝ => ∑ i, (t * w i + alpha i)) (∑ i, w i) 0 := by
    simpa only [hsum] using hlinear
  have hchiDAt : HasDerivAt chiD (chiDD (∑ i, alpha i))
      (∑ i, (0 * w i + alpha i)) := by
    simpa using hchiD (∑ i, alpha i)
  have hcomp := hchiDAt.comp 0 hlinear'
  simpa [mul_assoc] using hcomp.mul_const (∑ i, v i)

/-- Minkowski bilinear form with one negative time coordinate. -/
def lorentzianMinkowskiInner {ι : Type*} [Fintype ι]
    (u v : (ι → ℝ) × ℝ) : ℝ :=
  (∑ i, u.1 i * v.1 i) - u.2 * v.2

/-- The pointwise tangent vector in embedding coordinates when `chi'=1/√f`. -/
def dirichletLorentzianTangent {ι : Type*} [Fintype ι]
    (f : ℝ → ℝ) (alpha v : ι → ℝ) : (ι → ℝ) × ℝ :=
  (fun i => v i / Real.sqrt (f (alpha i)),
    (∑ i, v i) / Real.sqrt (f (∑ i, alpha i)))

/-- The bilinear version of the Dirichlet Fisher metric. -/
def dirichletMetricBilinear {ι : Type*} [Fintype ι]
    (f : ℝ → ℝ) (alpha v w : ι → ℝ) : ℝ :=
  (∑ i, v i * w i / f (alpha i)) -
    (∑ i, v i) * (∑ i, w i) / f (∑ i, alpha i)

/--
The pointwise pullback of the Minkowski bilinear form is the Dirichlet Fisher
metric, not merely for squared vectors but for two arbitrary tangent vectors.
-/
theorem dirichletLorentzianTangent_pairing_identity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (alpha v w : ι → ℝ)
    (hfCoord : ∀ i, 0 < f (alpha i))
    (hfSum : 0 < f (∑ i, alpha i)) :
    lorentzianMinkowskiInner
      (dirichletLorentzianTangent f alpha v)
      (dirichletLorentzianTangent f alpha w) =
      dirichletMetricBilinear f alpha v w := by
  have hcoord : ∀ i,
      (v i / Real.sqrt (f (alpha i))) * (w i / Real.sqrt (f (alpha i))) =
        v i * w i / f (alpha i) := by
    intro i
    rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt (hfCoord i))]
  have htime :
      ((∑ i, v i) / Real.sqrt (f (∑ i, alpha i))) *
        ((∑ i, w i) / Real.sqrt (f (∑ i, alpha i))) =
        (∑ i, v i) * (∑ i, w i) / f (∑ i, alpha i) := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt hfSum)]
  unfold lorentzianMinkowskiInner dirichletLorentzianTangent dirichletMetricBilinear
  have hspace :
      (∑ i, (v i / Real.sqrt (f (alpha i))) *
        (w i / Real.sqrt (f (alpha i)))) = ∑ i, v i * w i / f (alpha i) := by
    apply Finset.sum_congr rfl
    intro i _
    exact hcoord i
  rw [hspace, htime]

/-- A unit timelike normal for the explicit Lorentzian graph at `alpha`. -/
def dirichletLorentzianNormal {ι : Type*} [Fintype ι]
    (f : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ) : (ι → ℝ) × ℝ :=
  (fun i => Real.sqrt (f (alpha i)) / Real.sqrt A,
    Real.sqrt (f (∑ i, alpha i)) / Real.sqrt A)

/-- Tangent vectors are Minkowski-orthogonal to the candidate graph normal. -/
theorem dirichletLorentzianNormal_orthogonal
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (alpha v : ι → ℝ) (A : ℝ)
    (hA : 0 < A) (hfCoord : ∀ i, 0 < f (alpha i))
    (hfSum : 0 < f (∑ i, alpha i)) :
    lorentzianMinkowskiInner
      (dirichletLorentzianTangent f alpha v)
      (dirichletLorentzianNormal f alpha A) = 0 := by
  have hrootA : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hA)
  have hcoord : ∀ i,
      (v i / Real.sqrt (f (alpha i))) *
        (Real.sqrt (f (alpha i)) / Real.sqrt A) = v i / Real.sqrt A := by
    intro i
    have hroot : Real.sqrt (f (alpha i)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (hfCoord i))
    field_simp [hroot, hrootA]
  have htime :
      ((∑ i, v i) / Real.sqrt (f (∑ i, alpha i))) *
        (Real.sqrt (f (∑ i, alpha i)) / Real.sqrt A) =
        (∑ i, v i) / Real.sqrt A := by
    have hroot : Real.sqrt (f (∑ i, alpha i)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 hfSum)
    field_simp [hroot, hrootA]
  unfold lorentzianMinkowskiInner dirichletLorentzianTangent dirichletLorentzianNormal
  have hspace :
      (∑ i, (v i / Real.sqrt (f (alpha i))) *
        (Real.sqrt (f (alpha i)) / Real.sqrt A)) =
      (∑ i, v i) / Real.sqrt A := by
    calc
      _ = ∑ i, v i / Real.sqrt A := by
        apply Finset.sum_congr rfl
        intro i _
        exact hcoord i
      _ = (∑ i, v i) / Real.sqrt A := by rw [Finset.sum_div]
  rw [hspace, htime]
  ring

/-- The normal is unit timelike when `A` is the additive increment of `f`. -/
theorem dirichletLorentzianNormal_timelike_unit
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ)
    (hA : 0 < A) (hfCoord : ∀ i, 0 < f (alpha i))
    (hfSum : 0 < f (∑ i, alpha i))
    (hAdef : A = f (∑ i, alpha i) - ∑ i, f (alpha i)) :
    lorentzianMinkowskiInner
      (dirichletLorentzianNormal f alpha A)
      (dirichletLorentzianNormal f alpha A) = -1 := by
  have hAne : A ≠ 0 := ne_of_gt hA
  have hcoord : ∀ i,
      (Real.sqrt (f (alpha i)) / Real.sqrt A) *
        (Real.sqrt (f (alpha i)) / Real.sqrt A) = f (alpha i) / A := by
    intro i
    rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt (hfCoord i)),
        Real.mul_self_sqrt (le_of_lt hA)]
  have htime :
      (Real.sqrt (f (∑ i, alpha i)) / Real.sqrt A) *
        (Real.sqrt (f (∑ i, alpha i)) / Real.sqrt A) =
        f (∑ i, alpha i) / A := by
    rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt hfSum),
        Real.mul_self_sqrt (le_of_lt hA)]
  unfold lorentzianMinkowskiInner dirichletLorentzianNormal
  have hspace :
      (∑ i, (Real.sqrt (f (alpha i)) / Real.sqrt A) *
        (Real.sqrt (f (alpha i)) / Real.sqrt A)) =
      (∑ i, f (alpha i)) / A := by
    calc
      _ = ∑ i, f (alpha i) / A := by
        apply Finset.sum_congr rfl
        intro i _
        exact hcoord i
      _ = (∑ i, f (alpha i)) / A := by rw [Finset.sum_div]
  rw [hspace, htime]
  have hnum : (∑ i, f (alpha i)) - f (∑ i, alpha i) = -A := by
    linarith [hAdef]
  rw [← sub_div, hnum, neg_div, div_self hAne]

/-- Swap symmetry of the concrete mixed second variation. -/
theorem dirichletLorentzianSecondVariation_swap
    {ι : Type*} [Fintype ι]
    (chiDD : ℝ → ℝ) (alpha v w : ι → ℝ) :
    dirichletLorentzianSecondVariation chiDD alpha v w =
      dirichletLorentzianSecondVariation chiDD alpha w v := by
  apply Prod.ext
  · funext i
    simp [dirichletLorentzianSecondVariation, mul_comm, mul_left_comm, mul_assoc]
  · simp [dirichletLorentzianSecondVariation, mul_comm, mul_left_comm, mul_assoc]

/-- The explicit second-form coefficient matrix associated with the graph normal. -/
def dirichletLorentzianSecondFormEntry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ) (i j : ι) : ℝ :=
  (phi (∑ k, alpha k) / f (∑ k, alpha k)) / (2 * Real.sqrt A) -
    kroneckerDelta i j *
      ((phi (alpha i) / f (alpha i)) / (2 * Real.sqrt A))

/-- The second-form matrix contracts to the normal pairing of the mixed variation. -/
theorem dirichletLorentzianSecondFormEntry_pairing
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi : ℝ → ℝ) (alpha v w : ι → ℝ) (A : ℝ)
    (hA : 0 < A) (_hfCoord : ∀ i, 0 < f (alpha i))
    (_hfSum : 0 < f (∑ i, alpha i)) :
    (∑ i, ∑ j,
      dirichletLorentzianSecondFormEntry f phi alpha A i j * v i * w j) =
      ((phi (∑ i, alpha i) / f (∑ i, alpha i)) *
          (∑ i, v i) * (∑ i, w i) -
        ∑ i, (phi (alpha i) / f (alpha i)) * v i * w i) /
        (2 * Real.sqrt A) := by
  classical
  have hrootA : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hA)
  have hmain :
      (∑ i, ∑ j,
        (phi (∑ k, alpha k) / f (∑ k, alpha k)) /
          (2 * Real.sqrt A) * v i * w j) =
      ((phi (∑ k, alpha k) / f (∑ k, alpha k)) *
        (∑ i, v i) * (∑ j, w j)) / (2 * Real.sqrt A) := by
    simp [Finset.mul_sum, Finset.sum_mul, div_eq_mul_inv,
      mul_assoc, mul_left_comm, mul_comm]
  have hdiag :
      (∑ i, ∑ j,
        (kroneckerDelta i j *
          ((phi (alpha i) / f (alpha i)) / (2 * Real.sqrt A))) * v i * w j) =
      (∑ i, (phi (alpha i) / f (alpha i)) * v i * w i) /
        (2 * Real.sqrt A) := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hinner :
        (∑ j, (kroneckerDelta i j *
          ((phi (alpha i) / f (alpha i)) / (2 * Real.sqrt A))) * v i * w j) =
        ∑ j, if i = j then ((phi (alpha i) / f (alpha i)) / (2 * Real.sqrt A)) * v i * w j else 0 := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases hij : i = j <;> simp [kroneckerDelta, hij]
    rw [hinner, Finset.sum_ite_eq Finset.univ i]
    simp [Finset.mem_univ]
    ring
  unfold dirichletLorentzianSecondFormEntry
  simp only [sub_mul]
  simp_rw [Finset.sum_sub_distrib]
  rw [hmain, hdiag]
  field_simp [hrootA]; ring

/--
Second fundamental form as the Minkowski normal component of the mixed second
variation.  The supplied identity for `chiDD` is the scalar chain-rule formula
`chi''(x) = -phi(x)/(2 f(x)^(3/2))`; the derivative hypotheses above ensure the
variation itself comes from the concrete embedding map.
-/
theorem dirichletLorentzian_second_form_pairing
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi chiDD : ℝ → ℝ) (alpha v w : ι → ℝ) (A : ℝ)
    (hA : 0 < A) (hfCoord : ∀ i, 0 < f (alpha i))
    (hfSum : 0 < f (∑ i, alpha i))
    (hchiDD : ∀ x, chiDD x =
      -phi x / (2 * (Real.sqrt (f x)) ^ 3)) :
    lorentzianMinkowskiInner
      (dirichletLorentzianSecondVariation chiDD alpha v w)
      (dirichletLorentzianNormal f alpha A) =
      ((phi (∑ i, alpha i) / f (∑ i, alpha i)) *
          (∑ i, v i) * (∑ i, w i) -
        ∑ i, (phi (alpha i) / f (alpha i)) * v i * w i) /
        (2 * Real.sqrt A) := by
  have hrootA : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hA)
  have hcoord : ∀ i,
      (chiDD (alpha i) * v i * w i) *
        (Real.sqrt (f (alpha i)) / Real.sqrt A) =
        -((phi (alpha i) / f (alpha i)) * v i * w i) /
          (2 * Real.sqrt A) := by
    intro i
    have hroot : Real.sqrt (f (alpha i)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (hfCoord i))
    have hf_ne : f (alpha i) ≠ 0 := ne_of_gt (hfCoord i)
    have hcube : (Real.sqrt (f (alpha i))) ^ 3 =
        f (alpha i) * Real.sqrt (f (alpha i)) := by
      calc (Real.sqrt (f (alpha i))) ^ 3
        _ = (Real.sqrt (f (alpha i))) ^ 2 * Real.sqrt (f (alpha i)) := by ring
        _ = f (alpha i) * Real.sqrt (f (alpha i)) := by
            rw [Real.sq_sqrt (le_of_lt (hfCoord i))]
    rw [hchiDD, hcube]
    field_simp [hroot, hrootA, hf_ne]; ring
  have htime :
      (chiDD (∑ i, alpha i) * (∑ i, v i) * (∑ i, w i)) *
        (Real.sqrt (f (∑ i, alpha i)) / Real.sqrt A) =
        -((phi (∑ i, alpha i) / f (∑ i, alpha i)) *
          (∑ i, v i) * (∑ i, w i)) / (2 * Real.sqrt A) := by
    have hroot : Real.sqrt (f (∑ i, alpha i)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 hfSum)
    have hf_ne : f (∑ i, alpha i) ≠ 0 := ne_of_gt hfSum
    have hcube : (Real.sqrt (f (∑ i, alpha i))) ^ 3 =
        f (∑ i, alpha i) * Real.sqrt (f (∑ i, alpha i)) := by
      calc (Real.sqrt (f (∑ i, alpha i))) ^ 3
        _ = (Real.sqrt (f (∑ i, alpha i))) ^ 2 * Real.sqrt (f (∑ i, alpha i)) := by ring
        _ = f (∑ i, alpha i) * Real.sqrt (f (∑ i, alpha i)) := by
            rw [Real.sq_sqrt (le_of_lt hfSum)]
    rw [hchiDD, hcube]
    field_simp [hroot, hrootA, hf_ne]; ring
  unfold lorentzianMinkowskiInner dirichletLorentzianSecondVariation
    dirichletLorentzianNormal
  have hspace :
      (∑ i, (chiDD (alpha i) * v i * w i) *
        (Real.sqrt (f (alpha i)) / Real.sqrt A)) =
      (∑ i, -((phi (alpha i) / f (alpha i)) * v i * w i) /
        (2 * Real.sqrt A)) := by
    apply Finset.sum_congr rfl
    intro i _
    exact hcoord i
  rw [hspace, htime, ← Finset.sum_div, Finset.sum_neg_distrib]
  ring


/-- The coefficient matrix and the actual Minkowski normal pairing are identical.
This is the bridge that lets the coordinate Gauss theorem use the concrete
second fundamental form of the graph rather than an unrelated matrix. -/
theorem dirichletLorentzianSecondFormEntry_is_normal_pairing
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi chiDD : ℝ → ℝ) (alpha v w : ι → ℝ) (A : ℝ)
    (hA : 0 < A) (hfCoord : ∀ i, 0 < f (alpha i))
    (hfSum : 0 < f (∑ i, alpha i))
    (hchiDD : ∀ x, chiDD x =
      -phi x / (2 * (Real.sqrt (f x)) ^ 3)) :
    (∑ i, ∑ j,
      dirichletLorentzianSecondFormEntry f phi alpha A i j * v i * w j) =
      lorentzianMinkowskiInner
        (dirichletLorentzianSecondVariation chiDD alpha v w)
        (dirichletLorentzianNormal f alpha A) := by
  rw [dirichletLorentzianSecondFormEntry_pairing f phi alpha v w A hA hfCoord hfSum,
    dirichletLorentzian_second_form_pairing f phi chiDD alpha v w A hA hfCoord hfSum hchiDD]

end

end CurvatureFormalization

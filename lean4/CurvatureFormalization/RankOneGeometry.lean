import CurvatureFormalization.SchurScalar
import CurvatureFormalization.Algebra

/-!
# Exact rank-one and exterior-square algebra for the Lorentzian model

This file formalizes matrix-entry identities and the algebraic principal-frame
Gauss estimate used by the geometric argument. It does not define a smooth
Dirichlet embedding or prove a differential-geometric Gauss equation; those
remain semantic/geometric interfaces, listed explicitly in the formalization
map.
-/

namespace CurvatureFormalization

/-- Kronecker delta, represented as an exact real-valued function. -/
def kroneckerDelta {ι : Type*} [DecidableEq ι] (i j : ι) : ℝ :=
  if i = j then 1 else 0

/-- Entries of the rank-one corrected diagonal matrix `D - p pᵀ/A`. -/
def rankOneCorrectedEntry {ι : Type*} [DecidableEq ι]
    (A : ℝ) (d p : ι → ℝ) (i j : ι) : ℝ :=
  d i * kroneckerDelta i j - p i * p j / A

/-- The `(ij,kl)` entry of the second compound matrix, i.e. the exterior-square action. -/
def compoundTwoEntry {ι : Type*} [DecidableEq ι]
    (C : ι → ι → ℝ) (i j k l : ι) : ℝ :=
  C i k * C j l - C i l * C j k

/--
Exact second-compound expansion for a diagonal matrix minus a rank-one matrix.
The quadratic-in-`p pᵀ` terms cancel identically in every 2-by-2 minor.
-/
theorem compound_rank_one_entry_identity
    {ι : Type*} [DecidableEq ι]
    {A : ℝ} (hA : A ≠ 0) (d p : ι → ℝ) (i j k l : ι) :
    compoundTwoEntry (rankOneCorrectedEntry A d p) i j k l =
      d i * d j *
          (kroneckerDelta i k * kroneckerDelta j l -
            kroneckerDelta i l * kroneckerDelta j k)
      - (d i * kroneckerDelta i k * p j * p l
          + p i * p k * d j * kroneckerDelta j l
          - d i * kroneckerDelta i l * p j * p k
          - p i * p l * d j * kroneckerDelta j k) / A := by
  unfold compoundTwoEntry rankOneCorrectedEntry
  field_simp [hA]
  <;> ring

/--
The exterior-square gap matrix entry `2A I - ∧²(D - ppᵀ/A)` written using
Kronecker deltas.  Pair indices need not be assumed ordered for this identity.
-/
def exteriorGapEntry {ι : Type*} [DecidableEq ι]
    (A : ℝ) (d p : ι → ℝ) (i j k l : ι) : ℝ :=
  2 * A * (kroneckerDelta i k * kroneckerDelta j l -
      kroneckerDelta i l * kroneckerDelta j k) -
    compoundTwoEntry (rankOneCorrectedEntry A d p) i j k l

/--
Entrywise expansion of `2A I∧² - ∧² C` for the rank-one-corrected diagonal
matrix.  This is the exact matrix coefficient counterpart of the sum-of-squares
formula in the manuscript; it is derived directly from the 2-by-2 minor identity.
-/
theorem exterior_gap_entry_identity
    {ι : Type*} [DecidableEq ι] {A : ℝ} (hA : A ≠ 0)
    (d p : ι → ℝ) (i j k l : ι) :
    exteriorGapEntry A d p i j k l =
      (2 * A - d i * d j) *
          (kroneckerDelta i k * kroneckerDelta j l -
            kroneckerDelta i l * kroneckerDelta j k) +
        (d i * kroneckerDelta i k * p j * p l
          + p i * p k * d j * kroneckerDelta j l
          - d i * kroneckerDelta i l * p j * p k
          - p i * p l * d j * kroneckerDelta j k) / A := by
  unfold exteriorGapEntry
  rw [compound_rank_one_entry_identity hA d p i j k l]
  <;> ring

/-- The diagonal pair coefficient in the exterior-square gap matrix. -/
theorem exterior_gap_diagonal_entry
    {ι : Type*} [DecidableEq ι] {A : ℝ} (hA : A ≠ 0)
    (d p : ι → ℝ) {i j : ι} (hij : i ≠ j) :
    exteriorGapEntry A d p i j i j =
      2 * A - d i * d j + (d i * p j ^ 2 + p i ^ 2 * d j) / A := by
  rw [exterior_gap_entry_identity hA d p i j i j]
  simp [kroneckerDelta, hij]
  <;> ring

/-- The diagonal part of the second fundamental form in the coordinates used by the embedding. -/
def lorentzianSecondFundamentalEntry {ι : Type*} [DecidableEq ι]
    (F ds : ℝ) (d v : ι → ℝ) (i j : ι) : ℝ :=
  d i * kroneckerDelta i j - ds * v i * v j / F

/-- The model second-fundamental-form matrix is symmetric. -/
theorem lorentzianSecondFundamental_symmetric
    {ι : Type*} [DecidableEq ι]
    (F ds : ℝ) (d v : ι → ℝ) (i j : ι) :
    lorentzianSecondFundamentalEntry F ds d v i j =
      lorentzianSecondFundamentalEntry F ds d v j i := by
  unfold lorentzianSecondFundamentalEntry kroneckerDelta
  by_cases hij : i = j <;> simp [hij, eq_comm] <;> ring

/-- Rank-one quadratic form associated with `D - p pᵀ/A`. -/
def rankOneQuadratic {ι : Type*}
    (s : Finset ι) (A : ℝ) (d p x : ι → ℝ) : ℝ :=
  (∑ i ∈ s, d i * x i ^ 2) -
    (∑ i ∈ s, p i * x i) ^ 2 / A

/--
Strict positive-definiteness criterion for the rank-one correction, expressed
as a quadratic-form theorem. This is the finite-dimensional Cauchy--Schwarz
step behind the positive-definiteness of the Lorentzian shape data.
-/
theorem rank_one_quadratic_pos_of_inverse_weight_sum
    {ι : Type*} (s : Finset ι) (A : ℝ) (d p x : ι → ℝ)
    (hA : 0 < A)
    (hd : ∀ i ∈ s, 0 < d i)
    (hQ : (∑ i ∈ s, p i ^ 2 / d i) < A)
    (hMass : 0 < ∑ i ∈ s, d i * x i ^ 2) :
    0 < rankOneQuadratic s A d p x := by
  let Q : ℝ := ∑ i ∈ s, p i ^ 2 / d i
  let M : ℝ := ∑ i ∈ s, d i * x i ^ 2
  let P : ℝ := ∑ i ∈ s, p i * x i
  have hQnonneg : 0 ≤ Q := by
    dsimp [Q]
    apply Finset.sum_nonneg
    intro i hi
    exact div_nonneg (sq_nonneg _) (le_of_lt (hd i hi))
  have hMpos : 0 < M := by simpa [M] using hMass
  have hQlt : Q < A := by simpa [Q] using hQ
  have hCS := weighted_sum_cauchy_schwarz s d p x hd
  have hCS' : P ^ 2 ≤ Q * M := by simpa [P, Q, M] using hCS
  have hQA : Q / A < 1 := (div_lt_one hA).2 hQlt
  have hQAnonneg : 0 ≤ Q / A := div_nonneg hQnonneg (le_of_lt hA)
  have hratio : (P ^ 2) / A ≤ (Q / A) * M := by
    calc
      P ^ 2 / A ≤ (Q * M) / A := div_le_div_of_nonneg_right hCS' (le_of_lt hA)
      _ = (Q / A) * M := by
        field_simp [ne_of_gt hA]
        <;> ring
  have hstrict : (Q / A) * M < M := by
    calc
      (Q / A) * M < 1 * M := mul_lt_mul_of_pos_right hQA hMpos
      _ = M := by ring
  have hPM : P ^ 2 / A < M := lt_of_le_of_lt hratio hstrict
  unfold rankOneQuadratic
  dsimp [M, P]
  linarith

/--
The Lorentzian Gram matrix `I - vvᵀ/(A+‖v‖²)` is positive definite when
`A>0`.  This proves the pointwise Gram positivity used by the hypersurface
model directly from the rank-one quadratic-form estimate, rather than assuming
positive definiteness of the Gram matrix.
-/
theorem lorentzian_gram_quadratic_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ) (v x : ι → ℝ) (hA : 0 < A)
    (hx : ∃ i, x i ≠ 0) :
    0 < (∑ i, x i ^ 2) -
      (∑ i, v i * x i) ^ 2 / (A + ∑ i, v i ^ 2) := by
  classical
  let s : Finset ι := Finset.univ
  let F : ℝ := A + ∑ i, v i ^ 2
  have hF : 0 < F := by
    dsimp [F]
    positivity
  have hd : ∀ i ∈ s, 0 < (1 : ℝ) := by
    intro i hi
    norm_num
  have hQ : (∑ i ∈ s, v i ^ 2 / (1 : ℝ)) < F := by
    have hsum : (∑ i ∈ s, v i ^ 2 / (1 : ℝ)) = ∑ i, v i ^ 2 := by
      simp [s]
    rw [hsum]
    dsimp [F]
    linarith [hA]
  obtain ⟨i, hxi⟩ := hx
  have hterm : 0 < x i ^ 2 := sq_pos_of_ne_zero hxi
  have hsumLower : x i ^ 2 ≤ ∑ k ∈ s, x k ^ 2 := by
    have hsingle := Finset.single_le_sum
      (s := s) (f := fun k => x k ^ 2)
      (fun k hk => sq_nonneg (x k)) (Finset.mem_univ i)
    simpa [s] using hsingle
  have hMass : 0 < ∑ k ∈ s, (1 : ℝ) * x k ^ 2 := by
    have hmass' : 0 < ∑ k ∈ s, x k ^ 2 := lt_of_lt_of_le hterm hsumLower
    simpa [s] using hmass'
  have hRank := rank_one_quadratic_pos_of_inverse_weight_sum
    s F (fun _ => (1 : ℝ)) v x hF hd hQ hMass
  simpa [rankOneQuadratic, s, F] using hRank

/-- Pullback of the Fisher metric in concentration coordinates. -/
def dirichletPullbackMetric {ι : Type*} [Fintype ι]
    (f : ℝ → ℝ) (alpha v : ι → ℝ) : ℝ :=
  (∑ i, v i ^ 2 / f (alpha i)) -
    (∑ i, v i) ^ 2 / f (∑ i, alpha i)

/-- Lorentzian quadratic form of the tangent vector in embedding coordinates. -/
def lorentzianTangentQuadratic {ι : Type*} [Fintype ι]
    (f : ℝ → ℝ) (alpha v : ι → ℝ) : ℝ :=
  (∑ i, (v i / Real.sqrt (f (alpha i))) ^ 2) -
    ((∑ i, v i) / Real.sqrt (f (∑ i, alpha i))) ^ 2

/--
The concentration-coordinate Fisher metric is exactly the Lorentzian quadratic
form of its proposed tangent-coordinate differential. The analytic construction
of a global embedding primitive is separate; this identity is the complete
pointwise pullback-metric algebra.
-/
theorem lorentzian_tangent_pullback_identity
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (alpha v : ι → ℝ)
    (hfCoord : ∀ i, 0 < f (alpha i))
    (hfSum : 0 < f (∑ i, alpha i)) :
    lorentzianTangentQuadratic f alpha v = dirichletPullbackMetric f alpha v := by
  have hcoord : ∀ i,
      (v i / Real.sqrt (f (alpha i))) ^ 2 = v i ^ 2 / f (alpha i) := by
    intro i
    have hsquare := Real.sq_sqrt (le_of_lt (hfCoord i))
    have hroot : Real.sqrt (f (alpha i)) ≠ 0 := by
      intro hz
      have hz' : f (alpha i) = 0 := by
        calc
          f (alpha i) = Real.sqrt (f (alpha i)) ^ 2 := hsquare.symm
          _ = 0 := by simp [hz]
      linarith [hfCoord i]
    calc
      (v i / Real.sqrt (f (alpha i))) ^ 2 =
          v i ^ 2 / (Real.sqrt (f (alpha i))) ^ 2 := by
            field_simp [hroot]
            <;> ring
      _ = v i ^ 2 / f (alpha i) := by rw [hsquare]
  have htime :
      ((∑ i, v i) / Real.sqrt (f (∑ i, alpha i))) ^ 2 =
        (∑ i, v i) ^ 2 / f (∑ i, alpha i) := by
    have hsquare := Real.sq_sqrt (le_of_lt hfSum)
    have hroot : Real.sqrt (f (∑ i, alpha i)) ≠ 0 := by
      intro hz
      have hz' : f (∑ i, alpha i) = 0 := by
        calc
          f (∑ i, alpha i) = Real.sqrt (f (∑ i, alpha i)) ^ 2 := hsquare.symm
          _ = 0 := by simp [hz]
      linarith [hfSum]
    calc
      ((∑ i, v i) / Real.sqrt (f (∑ i, alpha i))) ^ 2 =
          (∑ i, v i) ^ 2 / (Real.sqrt (f (∑ i, alpha i))) ^ 2 := by
            field_simp [hroot]
            <;> ring
      _ = (∑ i, v i) ^ 2 / f (∑ i, alpha i) := by rw [hsquare]
  unfold lorentzianTangentQuadratic dirichletPullbackMetric
  have hspace :
      (∑ i, (v i / Real.sqrt (f (alpha i))) ^ 2) =
        ∑ i, v i ^ 2 / f (alpha i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hcoord i
  rw [hspace, htime]

/--
Entries of the Lorentzian first fundamental form in the natural concentration
coordinates. The denominator is `F = A + Σ vᵢ²`, matching the paper's
`f(s)` once `A = f(s)-Σ f(αᵢ)` and `vᵢ²=f(αᵢ)` are substituted.
-/
def lorentzianGramEntry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ) (v : ι → ℝ) (i j : ι) : ℝ :=
  kroneckerDelta i j - v i * v j / (A + ∑ k, v k ^ 2)

/-- Candidate inverse entries from the rank-one inverse formula. -/
def lorentzianGramInverseEntry {ι : Type*} [DecidableEq ι]
    (A : ℝ) (v : ι → ℝ) (i j : ι) : ℝ :=
  kroneckerDelta i j + v i * v j / A

/-- The elementary scalar cancellation behind the rank-one inverse formula. -/
theorem rank_one_inverse_scalar_cancellation
    {A S : ℝ} (hA : A ≠ 0) (hAS : A + S ≠ 0) :
    1 / A - 1 / (A + S) - S / (A * (A + S)) = 0 := by
  field_simp [hA, hAS]
  <;> ring

/--
The Gram and candidate-inverse entries multiply to the identity. This is the
rank-one Sherman--Morrison identity proved at entry level with exact finite
sums, before specializing `vᵢ²=f(αᵢ)`.
-/
theorem lorentzian_gram_left_inverse_entry
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ) (v : ι → ℝ) (hA : 0 < A) (i j : ι) :
    (∑ k, lorentzianGramEntry A v i k * lorentzianGramInverseEntry A v k j) =
      kroneckerDelta i j := by
  classical
  let F : ℝ := A + ∑ k, v k ^ 2
  have hF : F ≠ 0 := ne_of_gt (by
    dsimp [F]
    positivity)
  have hAne : A ≠ 0 := ne_of_gt hA
  have hδδ : (∑ k, kroneckerDelta i k * kroneckerDelta k j) = kroneckerDelta i j := by
    simp [kroneckerDelta]
  have hδv : (∑ k, kroneckerDelta i k * (v k * v j)) = v i * v j := by
    simp [kroneckerDelta, eq_comm]
  have hvδ : (∑ k, (v i * v k) * kroneckerDelta k j) = v i * v j := by
    simp [kroneckerDelta, eq_comm]
  have hvv :
      (∑ k, (v i * v k) * (v k * v j)) =
        v i * v j * (∑ k, v k ^ 2) := by
    calc
      (∑ k, (v i * v k) * (v k * v j)) =
          ∑ k, (v i * v j) * (v k ^ 2) := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
      _ = v i * v j * (∑ k, v k ^ 2) := by rw [Finset.mul_sum]
  have hExpanded :
      (∑ k, (kroneckerDelta i k - v i * v k / F) *
        (kroneckerDelta k j + v k * v j / A)) =
      (∑ k, kroneckerDelta i k * kroneckerDelta k j)
        + (∑ k, kroneckerDelta i k * (v k * v j)) / A
        - (∑ k, (v i * v k) * kroneckerDelta k j) / F
        - (∑ k, (v i * v k) * (v k * v j)) / (F * A) := by
    calc
      _ = ∑ k,
          (kroneckerDelta i k * kroneckerDelta k j
            + (kroneckerDelta i k * (v k * v j)) / A
            - ((v i * v k) * kroneckerDelta k j) / F
            - ((v i * v k) * (v k * v j)) / (F * A)) := by
              apply Finset.sum_congr rfl
              intro k hk
              field_simp [hAne, hF]
              <;> ring
      _ = _ := by
          simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_div]
  have hFinal :
      kroneckerDelta i j + (v i * v j) / A - (v i * v j) / F
        - (v i * v j * (∑ k, v k ^ 2)) / (F * A) = kroneckerDelta i j := by
    dsimp [F]
    field_simp [hAne, hF]
    <;> ring
  unfold lorentzianGramEntry lorentzianGramInverseEntry
  simp_rw [show A + ∑ k, v k ^ 2 = F by rfl]
  rw [hExpanded, hδδ, hδv, hvδ, hvv]
  exact hFinal

/--
The candidate inverse is also a right inverse.  This is not inferred from a
floating-point matrix computation: it follows by transposing the exact entrywise
left-inverse identity and using symmetry of both rank-one matrices.
-/
theorem lorentzian_gram_right_inverse_entry
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ℝ) (v : ι → ℝ) (hA : 0 < A) (i j : ι) :
    (∑ k, lorentzianGramInverseEntry A v i k * lorentzianGramEntry A v k j) =
      kroneckerDelta i j := by
  classical
  have hleft := lorentzian_gram_left_inverse_entry A v hA j i
  calc
    (∑ k, lorentzianGramInverseEntry A v i k * lorentzianGramEntry A v k j) =
        ∑ k, lorentzianGramEntry A v j k * lorentzianGramInverseEntry A v k i := by
          apply Finset.sum_congr rfl
          intro k hk
          simp [lorentzianGramEntry, lorentzianGramInverseEntry, kroneckerDelta, eq_comm]
          <;> ring
    _ = kroneckerDelta j i := hleft
    _ = kroneckerDelta i j := by simp [kroneckerDelta, eq_comm]

/-- The set of ordered coordinate pairs indexing a principal-frame bivector. -/
def orderedCoordinatePairs {ι : Type*} [Fintype ι] [LinearOrder ι] : Finset (ι × ι) :=
  Finset.univ.filter (fun q => q.1 < q.2)

/-- Squared bivector norm in principal coordinates. -/
def gaussBivectorNormSq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (x : ι × ι → ℝ) : ℝ :=
  ∑ q ∈ orderedCoordinatePairs, x q ^ 2

/-- Gauss-equation curvature quotient in a principal frame. -/
def gaussPrincipalFrameCurvature {ι : Type*} [Fintype ι] [LinearOrder ι]
    (pairCoefficient : ι × ι → ℝ) (x : ι × ι → ℝ) : ℝ :=
  - (∑ q ∈ orderedCoordinatePairs,
        pairCoefficient q * x q ^ 2) / gaussBivectorNormSq x

/--
A strict upper bound on every principal-plane coefficient yields the same strict
bound on every sectional quotient in the principal-frame Gauss model. The proof
is a finite weighted-average argument; nonzero bivector support guarantees a
strict inequality in the sum.
-/
theorem gauss_principal_frame_curvature_gt_neg_half
    {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (pairCoefficient x : ι × ι → ℝ)
    (hPair : ∀ q ∈ orderedCoordinatePairs, pairCoefficient q < (1 : ℝ) / 2)
    (hNorm : 0 < gaussBivectorNormSq x)
    (hSupport : ∃ q ∈ orderedCoordinatePairs, x q ≠ 0) :
    gaussPrincipalFrameCurvature pairCoefficient x > -(1 : ℝ) / 2 := by
  let P := orderedCoordinatePairs (ι := ι)
  have hle : ∀ q ∈ P,
      pairCoefficient q * x q ^ 2 ≤ (1 : ℝ) / 2 * x q ^ 2 := by
    intro q hq
    exact mul_le_mul_of_nonneg_right (le_of_lt (hPair q hq)) (sq_nonneg (x q))
  have hstrict : ∃ q ∈ P,
      pairCoefficient q * x q ^ 2 < (1 : ℝ) / 2 * x q ^ 2 := by
    obtain ⟨q, hq, hx⟩ := hSupport
    refine ⟨q, hq, ?_⟩
    exact mul_lt_mul_of_pos_right (hPair q hq) (sq_pos_of_ne_zero hx)
  have hsum :
      (∑ q ∈ P, pairCoefficient q * x q ^ 2) <
        (1 : ℝ) / 2 * (∑ q ∈ P, x q ^ 2) := by
    calc
      (∑ q ∈ P, pairCoefficient q * x q ^ 2) <
          ∑ q ∈ P, ((1 : ℝ) / 2 * x q ^ 2) := Finset.sum_lt_sum hle hstrict
      _ = (1 : ℝ) / 2 * (∑ q ∈ P, x q ^ 2) := by rw [Finset.mul_sum]
  change -(∑ q ∈ P, pairCoefficient q * x q ^ 2) /
      (∑ q ∈ P, x q ^ 2) > -(1 : ℝ) / 2
  rw [gt_iff_lt, lt_div_iff₀ hNorm]
  linarith

/--
Apply the principal-frame Gauss estimate to the shape-spectrum coefficient
`μᵢ μⱼ/(4A)`. `hTop` is the spectral domination statement that the first two
shape eigenvalues dominate every ordered pair; deriving it for the concrete
Dirichlet shape operator is a separate spectral theorem.
-/
theorem gauss_curvature_bound_from_top_spectral_product
    {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A mu : ℝ) (lambda : ι → ℝ) (x : ι × ι → ℝ)
    (hA : 0 < A)
    (hTop : ∀ q ∈ orderedCoordinatePairs,
      lambda q.1 * lambda q.2 ≤ mu)
    (hMu : mu < 2 * A)
    (hNorm : 0 < gaussBivectorNormSq x)
    (hSupport : ∃ q ∈ orderedCoordinatePairs, x q ≠ 0) :
    gaussPrincipalFrameCurvature
      (fun q => lambda q.1 * lambda q.2 / (4 * A)) x > -(1 : ℝ) / 2 := by
  apply gauss_principal_frame_curvature_gt_neg_half
  · intro q hq
    have hden : 0 < (4 : ℝ) * A := by positivity
    have hnum : lambda q.1 * lambda q.2 < 2 * A :=
      lt_of_le_of_lt (hTop q hq) hMu
    exact (div_lt_iff₀ hden).2 (by nlinarith)
  · exact hNorm
  · exact hSupport


/--
The generally non-symmetric matrix `G⁻¹ B` obtained from the Lorentzian Gram
matrix and second fundamental form.  Here `delta j = ds - d j` is the diagonal
gap.  The formula is written entrywise so that the subsequent diagonal
similarity can be checked independently of any manifold library.
-/
def lorentzianShapeOperatorEntry {ι : Type*} [DecidableEq ι]
    (A : ℝ) (d v delta : ι → ℝ) (i j : ι) : ℝ :=
  d i * kroneckerDelta i j - v i * v j * delta j / A

/-- The symmetric rank-one representative of the shape operator. -/
def symmetricShapeRepresentativeEntry {ι : Type*} [DecidableEq ι]
    (A : ℝ) (d v delta : ι → ℝ) (i j : ι) : ℝ :=
  d i * kroneckerDelta i j -
    (v i * Real.sqrt (delta i)) * (v j * Real.sqrt (delta j)) / A

/--
Entrywise diagonal similarity: conjugating `G⁻¹B = D-v(v*delta)ᵀ/A` by the
diagonal scaling `diag(1/sqrt(deltaᵢ))` yields the symmetric matrix
`D-(v*sqrt(delta))(v*sqrt(delta))ᵀ/A`.  This is the exact algebraic step that
justifies using the symmetric rank-one representative for the principal
curvatures; positivity of every `deltaᵢ` is stated explicitly.
-/
theorem lorentzian_shape_operator_diagonal_similarity_entry
    {ι : Type*} [DecidableEq ι]
    (A : ℝ) (d v delta : ι → ℝ)
    (hA : A ≠ 0) (hdelta : ∀ i, 0 < delta i) (i j : ι) :
    Real.sqrt (delta i) * lorentzianShapeOperatorEntry A d v delta i j /
        Real.sqrt (delta j) =
      symmetricShapeRepresentativeEntry A d v delta i j := by
  have hiSq : Real.sqrt (delta i) * Real.sqrt (delta i) = delta i := by
    nlinarith [Real.sq_sqrt (le_of_lt (hdelta i))]
  have hjSq : Real.sqrt (delta j) * Real.sqrt (delta j) = delta j := by
    nlinarith [Real.sq_sqrt (le_of_lt (hdelta j))]
  have hjRoot : Real.sqrt (delta j) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (hdelta j))
  by_cases hij : i = j
  · subst j
    simp [lorentzianShapeOperatorEntry, symmetricShapeRepresentativeEntry,
      kroneckerDelta]
    field_simp [hA, hjRoot]
    rw [hiSq]
    <;> ring
  · have hij0 : kroneckerDelta i j = 0 := by simp [kroneckerDelta, hij]
    have hji0 : kroneckerDelta j i = 0 := by
      simp [kroneckerDelta, Ne.symm hij]
    unfold lorentzianShapeOperatorEntry symmetricShapeRepresentativeEntry
    rw [hij0, hji0]
    field_simp [hA, hjRoot]
    rw [hjSq]
    <;> ring

/--
The entry-level matrix product `G⁻¹B` has the shape-operator formula above.
The assumptions are only `A>0`; `F=A+Σvᵢ²` is positive automatically.
-/
theorem lorentzian_inverse_gram_times_second_fundamental_entry
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A ds : ℝ) (d v : ι → ℝ) (hA : 0 < A) (i j : ι) :
    (∑ k, lorentzianGramInverseEntry A v i k *
      lorentzianSecondFundamentalEntry (A + ∑ m, v m ^ 2) ds d v k j) =
        lorentzianShapeOperatorEntry A d v (fun k => ds - d k) i j := by
  classical
  let S : ℝ := ∑ k, v k ^ 2
  let F : ℝ := A + S
  have hAne : A ≠ 0 := ne_of_gt hA
  have hFne : F ≠ 0 := ne_of_gt (by dsimp [F, S]; positivity)
  have hδd : (∑ k, d k * kroneckerDelta i k * kroneckerDelta k j) =
      d i * kroneckerDelta i j := by
    by_cases hij : i = j
    · subst j
      simp [kroneckerDelta]
    · have h0 : kroneckerDelta i j = 0 := by simp [kroneckerDelta, hij]
      simp [kroneckerDelta, hij, h0]
  have hδv : (∑ k, kroneckerDelta i k * (v k * v j)) = v i * v j := by
    simp [kroneckerDelta, eq_comm]
  have hvδ : (∑ k, (v i * v k) * d k * kroneckerDelta k j) =
      v i * v j * d j := by
    simp [kroneckerDelta, eq_comm]
  have hvv : (∑ k, (v i * v k) * (v k * v j)) = v i * v j * S := by
    dsimp [S]
    calc
      (∑ k, (v i * v k) * (v k * v j)) =
          ∑ k, (v i * v j) * (v k ^ 2) := by
            apply Finset.sum_congr rfl
            intro k hk
            ring
      _ = v i * v j * (∑ k, v k ^ 2) := by rw [Finset.mul_sum]
  unfold lorentzianGramInverseEntry lorentzianSecondFundamentalEntry
  simp_rw [show A + ∑ m, v m ^ 2 = F by rfl]
  have hExpanded :
      (∑ k, (kroneckerDelta i k + v i * v k / A) *
        (d k * kroneckerDelta k j - ds * v k * v j / F)) =
        (∑ k, d k * kroneckerDelta i k * kroneckerDelta k j)
          + (∑ k, (v i * v k) * d k * kroneckerDelta k j) / A
          - ds * (∑ k, kroneckerDelta i k * (v k * v j)) / F
          - ds * (∑ k, (v i * v k) * (v k * v j)) / (A * F) := by
    calc
      _ = ∑ k, (d k * kroneckerDelta i k * kroneckerDelta k j
          + ((v i * v k) * d k * kroneckerDelta k j) / A
          - ds * (kroneckerDelta i k * (v k * v j)) / F
          - ds * ((v i * v k) * (v k * v j)) / (A * F)) := by
            apply Finset.sum_congr rfl
            intro k hk
            field_simp [hAne, hFne]
            <;> ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_div]
        <;> ring
  rw [hExpanded, hδd, hvδ, hδv, hvv]
  dsimp [lorentzianShapeOperatorEntry, F, S]
  field_simp [hAne, hFne]
  <;> ring


/--
If `top₁` is a largest nonnegative coefficient and every other coefficient is
at most `top₂`, then every product of two distinct coefficients is bounded by
the product of the top two.  This discharges the pairwise spectral domination
condition used by the principal-frame Gauss estimate from an ordered-spectrum
hypothesis.
-/
theorem pair_product_le_top_two_of_sorted
    {ι : Type*} [DecidableEq ι]
    (lambda : ι → ℝ) (top₁ top₂ i j : ι)
    (hTop : lambda top₂ ≤ lambda top₁)
    (hTopNonneg : 0 ≤ lambda top₂)
    (hNonneg : ∀ k, 0 ≤ lambda k)
    (hOther : ∀ k, k ≠ top₁ → lambda k ≤ lambda top₂)
    (hDistinct : i ≠ j) :
    lambda i * lambda j ≤ lambda top₁ * lambda top₂ := by
  by_cases hi : i = top₁
  · subst i
    have hj : lambda j ≤ lambda top₂ := hOther j (by
      intro hjEq
      apply hDistinct
      simp [hjEq])
    exact mul_le_mul_of_nonneg_left hj (hNonneg top₁)
  · by_cases hj : j = top₁
    · subst j
      have hi' : lambda i ≤ lambda top₂ := hOther i hi
      calc
        lambda i * lambda top₁ ≤ lambda top₂ * lambda top₁ :=
          mul_le_mul_of_nonneg_right hi' (hNonneg top₁)
        _ = lambda top₁ * lambda top₂ := by ring
    · have hi' : lambda i ≤ lambda top₂ := hOther i hi
      have hj' : lambda j ≤ lambda top₂ := hOther j hj
      have hprod : lambda i * lambda j ≤ lambda top₂ * lambda top₂ :=
        mul_le_mul_nonneg_both hi' hj' (hNonneg j) hTopNonneg
      have htop : lambda top₂ * lambda top₂ ≤ lambda top₁ * lambda top₂ :=
        mul_le_mul_of_nonneg_right hTop hTopNonneg
      exact le_trans hprod htop

/--
Gauss curvature bound from an explicitly sorted nonnegative spectrum.
Rather than assume the pairwise product bound separately for every bivector,
this theorem derives it from a largest eigenvalue `top₁`, a second-largest
`top₂`, and the hypothesis that every eigenvalue other than `top₁` is at most
`lambda top₂`.  The hypotheses concern an abstract finite spectrum; proving
that the concrete shape operator has such a spectrum and ordering is separate.
-/
theorem gauss_curvature_bound_from_sorted_spectrum
    {ι : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq ι]
    (A : ℝ) (lambda : ι → ℝ) (top₁ top₂ : ι)
    (x : ι × ι → ℝ)
    (hA : 0 < A)
    (hTopOrder : lambda top₂ ≤ lambda top₁)
    (hTopNonneg : 0 ≤ lambda top₂)
    (hAllNonneg : ∀ i, 0 ≤ lambda i)
    (hOther : ∀ i, i ≠ top₁ → lambda i ≤ lambda top₂)
    (hProduct : lambda top₁ * lambda top₂ < 2 * A)
    (hNorm : 0 < gaussBivectorNormSq x)
    (hSupport : ∃ q ∈ orderedCoordinatePairs, x q ≠ 0) :
    gaussPrincipalFrameCurvature
      (fun q => lambda q.1 * lambda q.2 / (4 * A)) x > -(1 : ℝ) / 2 := by
  apply gauss_principal_frame_curvature_gt_neg_half
  · intro q hq
    have hqne : q.1 ≠ q.2 := by
      intro hEq
      have hlt := (Finset.mem_filter.mp hq).2
      simp [hEq] at hlt
    have hpair := pair_product_le_top_two_of_sorted
      lambda top₁ top₂ q.1 q.2 hTopOrder hTopNonneg hAllNonneg hOther hqne
    have hnum : lambda q.1 * lambda q.2 < 2 * A :=
      lt_of_le_of_lt hpair hProduct
    have hden : 0 < (4 : ℝ) * A := by positivity
    exact (div_lt_iff₀ hden).2 (by nlinarith)
  · exact hNorm
  · exact hSupport

end CurvatureFormalization

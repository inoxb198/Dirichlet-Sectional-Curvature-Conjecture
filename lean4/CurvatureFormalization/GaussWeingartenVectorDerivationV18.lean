import CurvatureFormalization.CoordinateGaussEquation
import CurvatureFormalization.LorentzianEmbeddingDerivatives

/-!
# Gauss equation from vector-level Gauss--Weingarten decomposition

This module moves the Gauss--Weingarten step one level below the scalar pairing
interface.  Its hypotheses are actual equalities between ambient vectors for
the first and second coordinate derivatives of a tangent frame, together with
the normal-derivative pairing and commutation of mixed second derivatives.
The tangent-frame pairing identity is then derived by Minkowski-bilinearity; it
is not assumed as an opaque equality of four-index scalar arrays.

The pointwise first-frame decomposition coefficients for the explicit graph
are now derived in `DirichletGraphFrameDecompositionV18.lean`.  The remaining
instantiation task is to differentiate those coefficients and the normal along
the graph paths, then prove the second-frame decomposition from the resulting
identities.  The generic theorem below derives coordinate Gauss once those
vector equations are supplied; it does not pretend that the derivative fields
are already constructed.
-/

namespace CurvatureFormalization

@[simp] theorem lorentzianMinkowskiInner_add_left
    {ι : Type*} [Fintype ι]
    (u v w : (ι → ℝ) × ℝ) :
    lorentzianMinkowskiInner (u + v) w =
      lorentzianMinkowskiInner u w + lorentzianMinkowskiInner v w := by
  simp [lorentzianMinkowskiInner, Finset.sum_add_distrib, add_mul, sub_mul]
  ring

@[simp] theorem lorentzianMinkowskiInner_smul_left
    {ι : Type*} [Fintype ι]
    (c : ℝ) (u v : (ι → ℝ) × ℝ) :
    lorentzianMinkowskiInner (c • u) v =
      c * lorentzianMinkowskiInner u v := by
  simp [lorentzianMinkowskiInner, Finset.mul_sum, Finset.sum_mul,
    mul_add, mul_sub, mul_assoc]

@[simp] theorem lorentzianMinkowskiInner_sum_left
    {ι : Type*} [Fintype ι]
    (u : ι → (ι → ℝ) × ℝ) (v : (ι → ℝ) × ℝ) :
    lorentzianMinkowskiInner (∑ i, u i) v =
      ∑ i, lorentzianMinkowskiInner (u i) v := by
  classical
  have h1 : ∀ s : Finset ι,
      (∑ j, (∑ i ∈ s, u i).1 j * v.1 j) - (∑ i ∈ s, u i).2 * v.2 =
        ∑ i ∈ s, ((∑ j, (u i).1 j * v.1 j) - (u i).2 * v.2) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha, Prod.fst_add, Pi.add_apply,
          Prod.snd_add, add_mul, Finset.sum_add_distrib]
        linarith [ih]
  exact h1 Finset.univ

/-- A vector-level coordinate Gauss--Weingarten datum in flat Lorentzian space. -/
structure GaussWeingartenVectorData (ι : Type*) [Fintype ι] where
  frame : ι → (ι → ℝ) × ℝ
  normal : (ι → ℝ) × ℝ
  firstFrameDerivative : ι → ι → (ι → ℝ) × ℝ
  normalDerivative : ι → (ι → ℝ) × ℝ
  secondFrameDerivative : ι → ι → ι → (ι → ℝ) × ℝ
  metric : ι → ι → ℝ
  connection : ι → ι → ι → ℝ
  connectionDerivative : ι → ι → ι → ι → ℝ
  /-- Coefficient of the timelike normal in `∂ᵢ frameⱼ`; this is minus
  the Minkowski normal pairing of that derivative because `<N,N> = -1`. -/
  secondForm : ι → ι → ℝ
  secondFormDerivative : ι → ι → ι → ℝ
  metric_pairing : ∀ i j,
    lorentzianMinkowskiInner (frame i) (frame j) = metric i j
  normal_tangent_orthogonal : ∀ j,
    lorentzianMinkowskiInner normal (frame j) = 0
  normal_unit_timelike : lorentzianMinkowskiInner normal normal = -1
  normal_derivative_pairing : ∀ i j,
    lorentzianMinkowskiInner (normalDerivative i) (frame j) = secondForm i j
  first_frame_decomposition : ∀ i j,
    firstFrameDerivative i j =
      (∑ k, connection i j k • frame k) + secondForm i j • normal
  second_frame_decomposition : ∀ i j k,
    secondFrameDerivative i j k =
      (∑ m, connectionDerivative i j k m • frame m) +
      (∑ r, connection j k r • firstFrameDerivative i r) +
      secondFormDerivative i j k • normal +
      secondForm j k • normalDerivative i
  mixed_second_derivatives_commute : ∀ i j k,
    secondFrameDerivative i j k = secondFrameDerivative j i k

/-- Pairing a first frame derivative with a tangent frame reduces to the metric
contraction of the connection coefficients. -/
theorem GaussWeingartenVectorData.first_derivative_pairing
    {ι : Type*} [Fintype ι] (D : GaussWeingartenVectorData ι)
    (i r l : ι) :
    lorentzianMinkowskiInner (D.firstFrameDerivative i r) (D.frame l) =
      ∑ m, D.connection i r m * D.metric m l := by
  rw [D.first_frame_decomposition i r]
  have hortho : lorentzianMinkowskiInner D.normal (D.frame l) = 0 :=
    D.normal_tangent_orthogonal l
  simp [D.metric_pairing, hortho]

/-- The pairing of an actual second frame derivative is the scalar expression
used in the coordinate curvature formula.  This is derived from the vector
second-derivative decomposition, first-derivative decomposition, metric pairings,
and the normal derivative pairing. -/
theorem GaussWeingartenVectorData.second_derivative_pairing
    {ι : Type*} [Fintype ι] (D : GaussWeingartenVectorData ι)
    (i j k l : ι) :
    lorentzianMinkowskiInner (D.secondFrameDerivative i j k) (D.frame l) =
      ambientSecondDerivativePairing D.metric D.connection
        D.connectionDerivative D.secondForm i j k l := by
  rw [D.second_frame_decomposition i j k]
  have hfirst : ∀ r,
      lorentzianMinkowskiInner (D.firstFrameDerivative i r) (D.frame l) =
        ∑ m, D.connection i r m * D.metric m l := by
    intro r
    exact D.first_derivative_pairing i r l
  have hortho : lorentzianMinkowskiInner D.normal (D.frame l) = 0 :=
    D.normal_tangent_orthogonal l
  simp only [lorentzianMinkowskiInner_add_left, lorentzianMinkowskiInner_sum_left,
    lorentzianMinkowskiInner_smul_left, hfirst, D.metric_pairing, hortho,
    D.normal_derivative_pairing, mul_zero, add_zero]
  unfold ambientSecondDerivativePairing
  have hcomm :
      (∑ x, D.connection j k x * ∑ m, D.connection i x m * D.metric m l) =
        ∑ m, (∑ r, D.connection j k r * D.connection i r m) * D.metric m l := by
    simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [hcomm, ← Finset.sum_add_distrib]
  have hcombine :
      (∑ m, (D.connectionDerivative i j k m * D.metric m l +
        (∑ r, D.connection j k r * D.connection i r m) * D.metric m l)) =
      ∑ m, (D.connectionDerivative i j k m +
        ∑ r, D.connection j k r * D.connection i r m) * D.metric m l := by
    refine Finset.sum_congr rfl (fun m _ => by ring)
  rw [hcombine]

/-- The actual vector-level mixed-partial equation induces the four-index
scalar commutation hypothesis. -/
theorem GaussWeingartenVectorData.scalar_pairings_commute
    {ι : Type*} [Fintype ι] (D : GaussWeingartenVectorData ι) :
    ∀ i j k l,
      ambientSecondDerivativePairing D.metric D.connection
        D.connectionDerivative D.secondForm i j k l =
      ambientSecondDerivativePairing D.metric D.connection
        D.connectionDerivative D.secondForm j i k l := by
  intro i j k l
  rw [← D.second_derivative_pairing i j k l,
      ← D.second_derivative_pairing j i k l]
  exact congrArg (fun z => lorentzianMinkowskiInner z (D.frame l))
    (D.mixed_second_derivatives_commute i j k)

/-- Gauss curvature follows from vector-valued Gauss--Weingarten decomposition
and commutation of actual ambient mixed second derivatives. -/
theorem GaussWeingartenVectorData.coordinate_gauss_equation
    {ι : Type*} [Fintype ι] (D : GaussWeingartenVectorData ι) :
    ∀ i j k l,
      coordinateConnectionCurvatureLower D.metric D.connection
        D.connectionDerivative i j k l =
      D.secondForm i k * D.secondForm j l -
        D.secondForm j k * D.secondForm i l := by
  exact coordinate_gauss_equation_of_mixed_partials D.metric D.connection
    D.connectionDerivative D.secondForm D.scalar_pairings_commute

end CurvatureFormalization

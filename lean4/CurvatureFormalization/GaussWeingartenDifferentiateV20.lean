import CurvatureFormalization.GaussWeingartenVectorDerivationV18

/-!
# Differentiating the first-frame decomposition

This file proves the finite-dimensional product-rule step that turns a
pathwise first-frame decomposition into the second-frame decomposition.  It
does not assume the target second-frame identity.  For the concrete Dirichlet
graph, `framePath` is the coordinate tangent frame along a coordinate path,
`firstPath` is its first derivative (the graph's mixed second variation), and
its path derivative is the graph's third variation.
The scalar paths `gammaPath` and `secondFormPath` are the explicit tangent and
timelike-normal coefficients from `DirichletGraphFrameDecompositionV18`.

After this product-rule theorem, the remaining graph-specific obligations are
only the derivative certificates for those coefficient paths and the normal
path, plus identifying their derivative values with the fields in
`GaussWeingartenVectorData`.  The theorem below removes the separate need to
postulate a second-frame decomposition.
-/

namespace CurvatureFormalization

/-- Differentiate a pathwise first-frame decomposition. The coefficient
`gammaPath t j k m` is the tangent-frame coefficient of `firstPath t j k`, and
`secondFormPath t j k` its timelike-normal coefficient. The derivatives in
coordinate direction `i` are supplied by the explicit derivative fields
`gammaDerivative i j k m`, `secondFormDerivative i j k`, and
`normalDerivative i`; the differentiated first variation is the vector `secondDerivative`.

The conclusion is exactly the second-frame Gauss--Weingarten formula, obtained
by differentiating the identity and applying the scalar/vector product rule.
-/
theorem differentiate_first_frame_decomposition
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (framePath : ℝ → ι → E)
    (normalPath : ℝ → E)
    (firstPath : ℝ → ι → ι → E)
    (secondDerivative : E)
    (gammaPath : ℝ → ι → ι → ι → ℝ)
    (secondFormPath : ℝ → ι → ι → ℝ)
    (gammaDerivative : ι → ι → ι → ι → ℝ)
    (secondFormDerivative : ι → ι → ι → ℝ)
    (normalDerivative : ι → E)
    (i j k : ι)
    (hfirst : (fun t : ℝ => firstPath t j k) =ᶠ[nhds (0 : ℝ)]
      (fun t : ℝ =>
        (∑ m, gammaPath t j k m • framePath t m) +
          secondFormPath t j k • normalPath t))
    (hfirstDeriv : HasDerivAt (fun t => firstPath t j k)
      secondDerivative 0)
    (hframeDeriv : ∀ m,
      HasDerivAt (fun t => framePath t m) (firstPath 0 i m) 0)
    (hnormalDeriv : HasDerivAt normalPath (normalDerivative i) 0)
    (hgammaDeriv : ∀ m,
      HasDerivAt (fun t => gammaPath t j k m)
        (gammaDerivative i j k m) 0)
    (hsecondFormDeriv : HasDerivAt (fun t => secondFormPath t j k)
      (secondFormDerivative i j k) 0) :
    secondDerivative =
      (∑ m, gammaDerivative i j k m • framePath 0 m) +
      (∑ m, gammaPath 0 j k m • firstPath 0 i m) +
      secondFormDerivative i j k • normalPath 0 +
      secondFormPath 0 j k • normalDerivative i := by
  classical
  let rhs : ℝ → E := fun t =>
    (∑ m, gammaPath t j k m • framePath t m) +
      secondFormPath t j k • normalPath t
  have hfirstDeriv' : HasDerivAt rhs secondDerivative 0 := by
    exact hfirstDeriv.congr_of_eventuallyEq hfirst.symm
  have hterm : ∀ m,
      HasDerivAt (fun t : ℝ => gammaPath t j k m • framePath t m)
        (gammaPath 0 j k m • firstPath 0 i m +
          gammaDerivative i j k m • framePath 0 m) 0 := by
    intro m
    convert (hgammaDeriv m).smul (hframeDeriv m) using 1 <;> simp
  have hsum : HasDerivAt
      (fun t : ℝ => ∑ m, gammaPath t j k m • framePath t m)
      (∑ m, gammaPath 0 j k m • firstPath 0 i m +
        gammaDerivative i j k m • framePath 0 m) 0 := by
    convert HasDerivAt.sum (u := Finset.univ)
      (fun m hm => hterm m) using 1 <;> simp
  have hnormal : HasDerivAt
      (fun t : ℝ => secondFormPath t j k • normalPath t)
      (secondFormPath 0 j k • normalDerivative i +
        secondFormDerivative i j k • normalPath 0) 0 := by
    convert (hsecondFormDeriv).smul hnormalDeriv using 1 <;> simp
  have hrhs : HasDerivAt rhs
      ((∑ m, gammaPath 0 j k m • firstPath 0 i m +
        gammaDerivative i j k m • framePath 0 m) +
        (secondFormPath 0 j k • normalDerivative i +
          secondFormDerivative i j k • normalPath 0)) 0 := by
    dsimp [rhs]
    exact hsum.add hnormal
  have hderivEq : secondDerivative =
      ((∑ m, gammaPath 0 j k m • firstPath 0 i m +
        gammaDerivative i j k m • framePath 0 m) +
        (secondFormPath 0 j k • normalDerivative i +
          secondFormDerivative i j k • normalPath 0)) :=
    hfirstDeriv'.unique hrhs
  calc
    secondDerivative =
      ((∑ m, gammaPath 0 j k m • firstPath 0 i m +
        gammaDerivative i j k m • framePath 0 m) +
        (secondFormPath 0 j k • normalDerivative i +
          secondFormDerivative i j k • normalPath 0)) := hderivEq
    _ = (∑ m, gammaDerivative i j k m • framePath 0 m) +
        (∑ m, gammaPath 0 j k m • firstPath 0 i m) +
        secondFormDerivative i j k • normalPath 0 +
        secondFormPath 0 j k • normalDerivative i := by
      rw [Finset.sum_add_distrib]
      simp only [add_assoc, add_comm, add_left_comm]




@[simp] theorem lorentzianMinkowskiInner_comm
    {ι : Type*} [Fintype ι]
    (u v : (ι → ℝ) × ℝ) :
    lorentzianMinkowskiInner u v = lorentzianMinkowskiInner v u := by
  unfold lorentzianMinkowskiInner
  simp [mul_comm]

/--
Differentiate the flat Minkowski pairing from componentwise derivatives.  This
is the bilinear product rule, with the negative sign of the time component
retained explicitly.
-/
theorem lorentzianMinkowskiInner_path_hasDerivAt
    {ι : Type*} [Fintype ι]
    (uPath vPath : ℝ → (ι → ℝ) × ℝ)
    (uDerivative vDerivative : (ι → ℝ) × ℝ)
    (huSpatial : ∀ i, HasDerivAt (fun t => (uPath t).1 i)
      (uDerivative.1 i) 0)
    (huTime : HasDerivAt (fun t => (uPath t).2) uDerivative.2 0)
    (hvSpatial : ∀ i, HasDerivAt (fun t => (vPath t).1 i)
      (vDerivative.1 i) 0)
    (hvTime : HasDerivAt (fun t => (vPath t).2) vDerivative.2 0) :
    HasDerivAt (fun t => lorentzianMinkowskiInner (uPath t) (vPath t))
      (lorentzianMinkowskiInner uDerivative (vPath 0) +
        lorentzianMinkowskiInner (uPath 0) vDerivative) 0 := by
  classical
  have hterm : ∀ i,
      HasDerivAt (fun t => (uPath t).1 i * (vPath t).1 i)
        (uDerivative.1 i * (vPath 0).1 i +
          (uPath 0).1 i * vDerivative.1 i) 0 := by
    intro i
    convert (huSpatial i).mul (hvSpatial i) using 1 <;> simp
  have hspace : HasDerivAt
      (fun t => ∑ i, (uPath t).1 i * (vPath t).1 i)
      (∑ i, (uDerivative.1 i * (vPath 0).1 i +
        (uPath 0).1 i * vDerivative.1 i)) 0 := by
    convert HasDerivAt.sum (u := Finset.univ) (fun i hi => hterm i) using 1 <;> simp
  have htime : HasDerivAt (fun t => (uPath t).2 * (vPath t).2)
      (uDerivative.2 * (vPath 0).2 + (uPath 0).2 * vDerivative.2) 0 := by
    convert huTime.mul hvTime using 1 <;> simp
  have hpair : HasDerivAt
      (fun t => (∑ i, (uPath t).1 i * (vPath t).1 i) -
        (uPath t).2 * (vPath t).2)
      ((∑ i, (uDerivative.1 i * (vPath 0).1 i +
        (uPath 0).1 i * vDerivative.1 i)) -
        (uDerivative.2 * (vPath 0).2 + (uPath 0).2 * vDerivative.2)) 0 :=
    hspace.sub htime
  have hformula :
      (∑ i, (uDerivative.1 i * (vPath 0).1 i +
        (uPath 0).1 i * vDerivative.1 i)) -
        (uDerivative.2 * (vPath 0).2 + (uPath 0).2 * vDerivative.2) =
      lorentzianMinkowskiInner uDerivative (vPath 0) +
        lorentzianMinkowskiInner (uPath 0) vDerivative := by
    unfold lorentzianMinkowskiInner
    simp only [Finset.sum_add_distrib]
    ring
  change HasDerivAt
    (fun t => (∑ i, (uPath t).1 i * (vPath t).1 i) -
      (uPath t).2 * (vPath t).2) _ _
  exact hpair.congr_deriv hformula

/--
If a normal path remains orthogonal to a tangent path on a neighbourhood, the
derivative of that orthogonality identity determines the normal derivative's
tangent pairing.  The timelike sign is resolved by the first-frame
Gauss--Weingarten decomposition: with `<N,N> = -1`, its normal coefficient is
`-<∂ᵢEⱼ,N>`.
-/
theorem normal_derivative_pairing_of_pathwise_orthogonality
    {ι : Type*} [Fintype ι]
    (normalPath framePath : ℝ → (ι → ℝ) × ℝ)
    (normalDerivative frameDerivative normal frame : (ι → ℝ) × ℝ)
    (hNormalSpatial : ∀ i, HasDerivAt (fun t => (normalPath t).1 i)
      (normalDerivative.1 i) 0)
    (hNormalTime : HasDerivAt (fun t => (normalPath t).2)
      normalDerivative.2 0)
    (hFrameSpatial : ∀ i, HasDerivAt (fun t => (framePath t).1 i)
      (frameDerivative.1 i) 0)
    (hFrameTime : HasDerivAt (fun t => (framePath t).2)
      frameDerivative.2 0)
    (hNormalZero : normalPath 0 = normal)
    (hFrameZero : framePath 0 = frame)
    (hOrthogonal :
      (fun t : ℝ => lorentzianMinkowskiInner (normalPath t) (framePath t)) =ᶠ[
        nhds (0 : ℝ)] (fun _ => 0)) :
    lorentzianMinkowskiInner normalDerivative frame +
      lorentzianMinkowskiInner normal frameDerivative = 0 := by
  have hdiff := lorentzianMinkowskiInner_path_hasDerivAt normalPath framePath
    normalDerivative frameDerivative hNormalSpatial hNormalTime
    hFrameSpatial hFrameTime
  have hzero : HasDerivAt
      (fun t : ℝ => lorentzianMinkowskiInner (normalPath t) (framePath t)) 0 0 := by
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hOrthogonal
  have hsum := hdiff.unique hzero
  simpa [hNormalZero, hFrameZero] using hsum

/--
All pathwise data needed to construct the vector-level Gauss--Weingarten
record.  Unlike `GaussWeingartenVectorData`, this structure does **not** assume
its second-frame decomposition: the decomposition is derived from the
first-frame equality on a neighbourhood and the derivative witnesses below.

The paths are indexed by the coordinate direction of differentiation.  Thus
`framePath i t j` is the `j`th frame vector along the `i`th coordinate path,
`firstPath i t j k` is the `jk` first-frame derivative, and
the derivative of `firstPath i t j k` at zero is the third variation `secondFrameDerivative i j k`.  Graph-specific existence and derivative lemmas are kept as
fields so that no differentiability theorem is silently assumed.
-/
structure GaussWeingartenPathData (ι : Type*) [Fintype ι] where
  frame : ι → (ι → ℝ) × ℝ
  normal : (ι → ℝ) × ℝ
  firstFrameDerivative : ι → ι → (ι → ℝ) × ℝ
  secondFrameDerivative : ι → ι → ι → (ι → ℝ) × ℝ
  metric : ι → ι → ℝ
  connection : ι → ι → ι → ℝ
  connectionDerivative : ι → ι → ι → ι → ℝ
  secondForm : ι → ι → ℝ
  secondFormDerivative : ι → ι → ι → ℝ
  normalDerivative : ι → (ι → ℝ) × ℝ
  framePath : ι → ℝ → ι → (ι → ℝ) × ℝ
  normalPath : ι → ℝ → (ι → ℝ) × ℝ
  firstPath : ι → ℝ → ι → ι → (ι → ℝ) × ℝ
  connectionPath : ι → ℝ → ι → ι → ι → ℝ
  secondFormPath : ι → ℝ → ι → ι → ℝ
  metric_pairing : ∀ i j,
    lorentzianMinkowskiInner (frame i) (frame j) = metric i j
  normal_tangent_orthogonal : ∀ j,
    lorentzianMinkowskiInner normal (frame j) = 0
  normal_unit_timelike : lorentzianMinkowskiInner normal normal = -1
  first_frame_decomposition_at_zero : ∀ j k,
    firstFrameDerivative j k =
      (∑ m, connection j k m • frame m) + secondForm j k • normal
  framePath_at_zero : ∀ i j, framePath i 0 j = frame j
  normalPath_at_zero : ∀ i, normalPath i 0 = normal
  firstPath_at_zero : ∀ i j k,
    firstPath i 0 j k = firstFrameDerivative j k
  first_frame_decomposition_eventually : ∀ i j k,
    (fun t : ℝ => firstPath i t j k) =ᶠ[nhds (0 : ℝ)]
      (fun t : ℝ =>
        (∑ m, connectionPath i t j k m • framePath i t m) +
          secondFormPath i t j k • normalPath i t)
  framePath_hasDerivAt : ∀ i j,
    HasDerivAt (fun t : ℝ => framePath i t j)
      (firstFrameDerivative i j) 0
  normalPath_hasDerivAt : ∀ i,
    HasDerivAt (normalPath i) (normalDerivative i) 0
  framePath_spatial_hasDerivAt : ∀ i j k,
    HasDerivAt (fun t : ℝ => (framePath i t j).1 k)
      (firstFrameDerivative i j).1 k 0
  framePath_time_hasDerivAt : ∀ i j,
    HasDerivAt (fun t : ℝ => (framePath i t j).2)
      (firstFrameDerivative i j).2 0
  normalPath_spatial_hasDerivAt : ∀ i k,
    HasDerivAt (fun t : ℝ => (normalPath i t).1 k)
      (normalDerivative i).1 k 0
  normalPath_time_hasDerivAt : ∀ i,
    HasDerivAt (fun t : ℝ => (normalPath i t).2)
      (normalDerivative i).2 0
  normal_path_orthogonal_eventually : ∀ i j,
    (fun t : ℝ => lorentzianMinkowskiInner (normalPath i t) (framePath i t j)) =ᶠ[
      nhds (0 : ℝ)] (fun _ => 0)
  connectionPath_at_zero : ∀ i j k m,
    connectionPath i 0 j k m = connection j k m
  secondFormPath_at_zero : ∀ i j k,
    secondFormPath i 0 j k = secondForm j k
  firstPath_hasDerivAt : ∀ i j k,
    HasDerivAt (fun t : ℝ => firstPath i t j k)
      (secondFrameDerivative i j k) 0
  connectionPath_hasDerivAt : ∀ i j k m,
    HasDerivAt (fun t : ℝ => connectionPath i t j k m)
      (connectionDerivative i j k m) 0
  secondFormPath_hasDerivAt : ∀ i j k,
    HasDerivAt (fun t : ℝ => secondFormPath i t j k)
      (secondFormDerivative i j k) 0
  mixed_second_derivatives_commute : ∀ i j k,
    secondFrameDerivative i j k = secondFrameDerivative j i k

/--
Construct the vector-level Gauss--Weingarten datum from pathwise derivative
certificates.  The `second_frame_decomposition` field is filled by the
product-rule theorem above, not supplied as an assumption.
-/
def GaussWeingartenPathData.toVectorData
    {ι : Type*} [Fintype ι] (P : GaussWeingartenPathData ι) :
    GaussWeingartenVectorData ι := by
  classical
  refine {
    frame := P.frame
    normal := P.normal
    firstFrameDerivative := P.firstFrameDerivative
    normalDerivative := P.normalDerivative
    secondFrameDerivative := P.secondFrameDerivative
    metric := P.metric
    connection := P.connection
    connectionDerivative := P.connectionDerivative
    secondForm := P.secondForm
    secondFormDerivative := P.secondFormDerivative
    metric_pairing := P.metric_pairing
    normal_tangent_orthogonal := P.normal_tangent_orthogonal
    normal_unit_timelike := P.normal_unit_timelike
    normal_derivative_pairing := ?_
    first_frame_decomposition := ?_
    second_frame_decomposition := ?_
    mixed_second_derivatives_commute := P.mixed_second_derivatives_commute }
  · intro i j
    have hfirstDecomp := P.first_frame_decomposition_at_zero i j
    have hpair := normal_derivative_pairing_of_pathwise_orthogonality
      (P.normalPath i) (fun t => P.framePath i t j)
      (P.normalDerivative i) (P.firstFrameDerivative i j)
      P.normal (P.frame j)
      (P.normalPath_spatial_hasDerivAt i)
      (P.normalPath_time_hasDerivAt i)
      (P.framePath_spatial_hasDerivAt i j)
      (P.framePath_time_hasDerivAt i j)
      (P.normalPath_at_zero i) (P.framePath_at_zero i j)
      (P.normal_path_orthogonal_eventually i j)
    have hnormalPair :
        lorentzianMinkowskiInner P.normal (P.firstFrameDerivative i j) =
          -P.secondForm i j := by
      rw [hfirstDecomp]
      calc
        lorentzianMinkowskiInner P.normal
            ((∑ m, P.connection i j m • P.frame m) +
              P.secondForm i j • P.normal) =
          lorentzianMinkowskiInner
            ((∑ m, P.connection i j m • P.frame m) +
              P.secondForm i j • P.normal) P.normal := by
                rw [lorentzianMinkowskiInner_comm]
        _ = lorentzianMinkowskiInner
              (∑ m, P.connection i j m • P.frame m) P.normal +
            lorentzianMinkowskiInner (P.secondForm i j • P.normal) P.normal :=
              lorentzianMinkowskiInner_add_left _ _ _
        _ = (∑ m, P.connection i j m *
              lorentzianMinkowskiInner (P.frame m) P.normal) +
            P.secondForm i j * lorentzianMinkowskiInner P.normal P.normal := by
              simp [lorentzianMinkowskiInner_sum_left,
                lorentzianMinkowskiInner_smul_left]
        _ = -P.secondForm i j := by
              simp [P.normal_tangent_orthogonal, lorentzianMinkowskiInner_comm,
                P.normal_unit_timelike]
    have h := hpair
    rw [hnormalPair] at h
    linarith
  · intro i j
    exact P.first_frame_decomposition_at_zero i j
  · intro i j k
    have hformula := differentiate_first_frame_decomposition
      (fun t m => P.framePath i t m)
      (P.normalPath i)
      (fun t j k => P.firstPath i t j k)
      (P.secondFrameDerivative i j k)
      (fun t j k m => P.connectionPath i t j k m)
      (fun t j k => P.secondFormPath i t j k)
      P.connectionDerivative P.secondFormDerivative P.normalDerivative
      i j k (P.first_frame_decomposition_eventually i j k)
      (P.firstPath_hasDerivAt i j k)
      (fun m => (P.framePath_hasDerivAt i m).congr_deriv
        (P.firstPath_at_zero i i m).symm) (P.normalPath_hasDerivAt i)
      (P.connectionPath_hasDerivAt i) (P.secondFormPath_hasDerivAt i)
    simpa [P.framePath_at_zero, P.normalPath_at_zero,
      P.firstPath_at_zero, P.connectionPath_at_zero,
      P.secondFormPath_at_zero] using hformula

/-- End-to-end vector-level Gauss equation from neighbourhood identities and
pathwise first derivatives: the second-frame decomposition and the normal
pairing have both been derived in `toVectorData`, not taken as input fields. -/
theorem GaussWeingartenPathData.coordinate_gauss_equation
    {ι : Type*} [Fintype ι] (P : GaussWeingartenPathData ι) :
    ∀ i j k l,
      coordinateConnectionCurvatureLower P.metric P.connection
        P.connectionDerivative i j k l =
      P.secondForm i k * P.secondForm j l -
        P.secondForm j k * P.secondForm i l := by
  exact P.toVectorData.coordinate_gauss_equation

end CurvatureFormalization

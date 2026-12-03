import CurvatureFormalization.CoordinateGaussEquation
import CurvatureFormalization.LorentzianEmbeddingDerivatives
import CurvatureFormalization.GaussWeingartenVectorDerivationV18

/-!
# Concrete second-form input to the coordinate Gauss theorem

This module aligns the coefficient matrix computed from the explicit
Dirichlet Lorentzian graph with the `B` slot in the coordinate Gauss equation.
It then derives the Gauss identity from (i) the flat-ambient commutation of
second derivatives and (ii) the Gauss--Weingarten decomposition identity.  The
coefficient of the timelike unit normal in that decomposition is the negative
of the Minkowski normal pairing, because the normal has norm `-1`.
Those geometric identities are explicit proof inputs: the file does not claim
to derive Christoffel symbols or the decomposition from a manifold API.
-/

namespace CurvatureFormalization

/-- The actual graph second-form matrix, in coordinates of the Dirichlet model. -/
noncomputable def dirichletGraphSecondForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ) : ι → ι → ℝ :=
  dirichletLorentzianSecondFormEntry f phi alpha A

/-- The coordinate Gauss equation with the concrete second-form matrix inserted.
The ambient mixed-partial pairing is denoted by `P`.  The two compatibility
hypotheses are kept explicit so their later proof cannot be hidden in notation. -/
theorem dirichlet_graph_coordinate_gauss_equation
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ)
    (g : ι → ι → ℝ) (Γ : ι → ι → ι → ℝ)
    (dΓ : ι → ι → ι → ι → ℝ)
    (P : ι → ι → ι → ι → ℝ)
    (hflat : ∀ i j k l, P i j k l = P j i k l)
    (hGaussWeingarten : ∀ i j k l,
      ambientSecondDerivativePairing g Γ dΓ
          (dirichletGraphSecondForm f phi alpha A) i j k l = P i j k l) :
    ∀ i j k l,
      coordinateConnectionCurvatureLower g Γ dΓ i j k l =
        dirichletGraphSecondForm f phi alpha A i k *
            dirichletGraphSecondForm f phi alpha A j l -
          dirichletGraphSecondForm f phi alpha A j k *
            dirichletGraphSecondForm f phi alpha A i l := by
  apply coordinate_gauss_equation_of_mixed_partials
  intro i j k l
  rw [hGaussWeingarten i j k l, hGaussWeingarten j i k l, hflat i j k l]

/-- Explicit decomposition of the requested end-to-end chain into four bridges.
The final proof applies the preceding theorem; the fields are named to make
missing geometric instantiation obligations mechanically visible. -/
structure DirichletGaussBridgeData
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ)
    (g : ι → ι → ℝ) (Γ : ι → ι → ι → ℝ)
    (dΓ : ι → ι → ι → ι → ℝ) where
  ambientPairing : ι → ι → ι → ι → ℝ
  mixed_partials_commute : ∀ i j k l,
    ambientPairing i j k l = ambientPairing j i k l
  gauss_weingarten_pairing : ∀ i j k l,
    ambientSecondDerivativePairing g Γ dΓ
        (dirichletGraphSecondForm f phi alpha A) i j k l =
      ambientPairing i j k l

/-- Packaged coordinate curvature theorem from the explicitly stated bridge data. -/
theorem dirichlet_graph_coordinate_gauss_equation_of_data
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ)
    (g : ι → ι → ℝ) (Γ : ι → ι → ι → ℝ)
    (dΓ : ι → ι → ι → ι → ℝ)
    (D : DirichletGaussBridgeData f phi alpha A g Γ dΓ) :
    ∀ i j k l,
      coordinateConnectionCurvatureLower g Γ dΓ i j k l =
        dirichletGraphSecondForm f phi alpha A i k *
            dirichletGraphSecondForm f phi alpha A j l -
          dirichletGraphSecondForm f phi alpha A j k *
            dirichletGraphSecondForm f phi alpha A i l := by
  apply dirichlet_graph_coordinate_gauss_equation f phi alpha A g Γ dΓ
    D.ambientPairing D.mixed_partials_commute D.gauss_weingarten_pairing


/-- Coordinate Gauss equation for the concrete Dirichlet second-form matrix,
now obtained from vector-level frame decompositions rather than assuming the
four-index scalar pairing identity.  Filling `D` still requires proving the
actual tangent/normal decompositions and the mixed-partial equality for the
explicit graph. -/
theorem dirichlet_graph_gauss_equation_from_vector_data
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ)
    (D : GaussWeingartenVectorData ι)
    (hB : ∀ i j, D.secondForm i j = -dirichletGraphSecondForm f phi alpha A i j) :
    ∀ i j k l,
      coordinateConnectionCurvatureLower D.metric D.connection
        D.connectionDerivative i j k l =
      dirichletGraphSecondForm f phi alpha A i k *
          dirichletGraphSecondForm f phi alpha A j l -
        dirichletGraphSecondForm f phi alpha A j k *
          dirichletGraphSecondForm f phi alpha A i l := by
  intro i j k l
  rw [D.coordinate_gauss_equation i j k l, hB i k, hB j l, hB j k, hB i l]
  ring

end CurvatureFormalization

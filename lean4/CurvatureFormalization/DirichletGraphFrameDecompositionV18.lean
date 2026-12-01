import CurvatureFormalization.SmoothDirichletThirdVariationV18

/-!
# Explicit frame-plus-normal decomposition for the Dirichlet graph

For the concrete graph frame `E_i = (e_i / sqrt(f(alpha_i), 1/sqrt(f(sum alpha)))`
and the candidate timelike unit normal, this file gives *explicit coefficients*
which decompose any ambient vector into its tangent-frame and normal components.
The proof is coordinate algebra and uses the defining relation
`A = f(sum alpha) - sum_i f(alpha_i)`.  Applied to the mixed second variation,
these coefficients provide the first Gauss--Weingarten decomposition without
an abstract inverse-Gram or spanning assumption.

Differentiating the coefficient functions and the normal is still required to
construct the full `GaussWeingartenVectorData` record; this file closes only
the pointwise frame decomposition.
-/

namespace CurvatureFormalization

/-- Coefficient of the timelike normal in the graph-frame decomposition. -/
noncomputable def dirichletGraphNormalCoefficient {ι : Type*} [Fintype ι]
    (f : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ)
    (W : (ι → ℝ) × ℝ) : ℝ :=
  -lorentzianMinkowskiInner W (dirichletLorentzianNormal f alpha A)

/-- Tangent-frame coefficient obtained by solving the spatial-coordinate equations. -/
noncomputable def dirichletGraphTangentCoefficient {ι : Type*} [Fintype ι]
    (f : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ)
    (W : (ι → ℝ) × ℝ) (i : ι) : ℝ :=
  Real.sqrt (f (alpha i)) * W.1 i -
    dirichletGraphNormalCoefficient f alpha A W * f (alpha i) / Real.sqrt A

@[simp] theorem coordinateBasisVector_sum_eq_one
    {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    (∑ j, coordinateBasisVector i j) = 1 := by
  classical
  have hcongr :
      (∑ j, coordinateBasisVector i j) =
      ∑ j, if j = i then (1 : ℝ) else 0 := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j = i
    · subst hji; simp [coordinateBasisVector]
    · have hij : i ≠ j := Ne.symm hji
      simp [coordinateBasisVector, hji, hij]
  rw [hcongr]
  simp

/-- Expanded formula for the normal coefficient. -/
theorem dirichletGraphNormalCoefficient_formula
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ)
    (W : (ι → ℝ) × ℝ) (hA : 0 < A) :
    dirichletGraphNormalCoefficient f alpha A W =
      (W.2 * Real.sqrt (f (∑ i, alpha i)) -
        ∑ i, W.1 i * Real.sqrt (f (alpha i))) / Real.sqrt A := by
  classical
  have hrootA : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hA)
  have hspace :
      (∑ i, W.1 i * (Real.sqrt (f (alpha i)) / Real.sqrt A)) =
        (∑ i, W.1 i * Real.sqrt (f (alpha i))) / Real.sqrt A := by
    calc
      (∑ i, W.1 i * (Real.sqrt (f (alpha i)) / Real.sqrt A)) =
          ∑ i, (W.1 i * Real.sqrt (f (alpha i))) / Real.sqrt A := by
        apply Finset.sum_congr rfl
        intro i _
        field_simp [hrootA]
      _ = (∑ i, W.1 i * Real.sqrt (f (alpha i))) / Real.sqrt A := by
        rw [Finset.sum_div]
  unfold dirichletGraphNormalCoefficient lorentzianMinkowskiInner
    dirichletLorentzianNormal
  rw [hspace]
  field_simp [hrootA]

/-- Any ambient vector splits uniquely into the coordinate tangent frame and
its timelike graph normal.  This proves the existence of the pointwise
Gauss--Weingarten coefficients by explicit coordinate reconstruction. -/
theorem dirichlet_graph_vector_frame_normal_decomposition
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ)
    (W : (ι → ℝ) × ℝ)
    (hA : 0 < A)
    (hfCoord : ∀ i, 0 < f (alpha i))
    (hfSum : 0 < f (∑ i, alpha i))
    (hAdef : A = f (∑ i, alpha i) - ∑ i, f (alpha i)) :
    W =
      (∑ i, dirichletGraphTangentCoefficient f alpha A W i •
        dirichletLorentzianTangent f alpha (coordinateBasisVector i)) +
      dirichletGraphNormalCoefficient f alpha A W •
        dirichletLorentzianNormal f alpha A := by
  classical
  let beta : ℝ := dirichletGraphNormalCoefficient f alpha A W
  let F : ℝ := f (∑ i, alpha i)
  let Q : ℝ := ∑ i, f (alpha i)
  have hFpos : 0 < F := by simpa [F] using hfSum
  have hrootA : Real.sqrt A ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hA)
  have hrootF : Real.sqrt F ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hFpos)
  have hbeta : beta =
      (W.2 * Real.sqrt F -
        ∑ i, W.1 i * Real.sqrt (f (alpha i))) / Real.sqrt A := by
    dsimp [beta, F]
    exact dirichletGraphNormalCoefficient_formula f alpha A W hA
  have hgammaSum :
      (∑ i, dirichletGraphTangentCoefficient f alpha A W i) =
        (∑ i, Real.sqrt (f (alpha i)) * W.1 i) -
          beta * Q / Real.sqrt A := by
    calc
      (∑ i, dirichletGraphTangentCoefficient f alpha A W i) =
          ∑ i, (Real.sqrt (f (alpha i)) * W.1 i -
            beta * f (alpha i) / Real.sqrt A) := by
              rfl
      _ = (∑ i, Real.sqrt (f (alpha i)) * W.1 i) -
            ∑ i, beta * f (alpha i) / Real.sqrt A := by
              rw [Finset.sum_sub_distrib]
      _ = (∑ i, Real.sqrt (f (alpha i)) * W.1 i) -
            beta * Q / Real.sqrt A := by
              congr 1
              calc
                (∑ i, beta * f (alpha i) / Real.sqrt A) =
                    (∑ i, beta * f (alpha i)) / Real.sqrt A := by
                      rw [Finset.sum_div]
                _ = beta * Q / Real.sqrt A := by
                      rw [Finset.mul_sum]
  have hbetaTime :
      beta * Real.sqrt A / Real.sqrt F =
        W.2 - (∑ i, W.1 i * Real.sqrt (f (alpha i))) / Real.sqrt F := by
    rw [hbeta]
    field_simp [hrootA, hrootF]
  have htimeRegroup :
      (∑ i, dirichletGraphTangentCoefficient f alpha A W i) / Real.sqrt F +
          beta * Real.sqrt F / Real.sqrt A =
        (∑ i, Real.sqrt (f (alpha i)) * W.1 i) / Real.sqrt F +
          beta * Real.sqrt A / Real.sqrt F := by
    rw [hgammaSum, sub_div, div_div]
    have h1 : beta * Real.sqrt F / Real.sqrt A =
        (beta * F) / (Real.sqrt A * Real.sqrt F) := by
      calc beta * Real.sqrt F / Real.sqrt A
        _ = (beta * Real.sqrt F) * Real.sqrt F / (Real.sqrt A * Real.sqrt F) :=
            (mul_div_mul_right (beta * Real.sqrt F) (Real.sqrt A) hrootF).symm
        _ = (beta * (Real.sqrt F * Real.sqrt F)) / (Real.sqrt A * Real.sqrt F) := by ring
        _ = (beta * F) / (Real.sqrt A * Real.sqrt F) := by
            rw [Real.mul_self_sqrt (le_of_lt hFpos)]
    have h2 : beta * Real.sqrt A / Real.sqrt F =
        (beta * A) / (Real.sqrt A * Real.sqrt F) := by
      calc beta * Real.sqrt A / Real.sqrt F
        _ = (beta * Real.sqrt A) * Real.sqrt A / (Real.sqrt F * Real.sqrt A) :=
            (mul_div_mul_right (beta * Real.sqrt A) (Real.sqrt F) hrootA).symm
        _ = (beta * (Real.sqrt A * Real.sqrt A)) / (Real.sqrt A * Real.sqrt F) := by ring
        _ = (beta * A) / (Real.sqrt A * Real.sqrt F) := by
            rw [Real.mul_self_sqrt (le_of_lt hA)]
    rw [h1, h2, hAdef]
    ring
  apply Prod.ext
  · funext i
    have hrootI : Real.sqrt (f (alpha i)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.2 (hfCoord i))
    have hsum :
        (∑ k, dirichletGraphTangentCoefficient f alpha A W k *
          (coordinateBasisVector k i / Real.sqrt (f (alpha i)))) =
            dirichletGraphTangentCoefficient f alpha A W i /
              Real.sqrt (f (alpha i)) := by
      have hcongr :
          (∑ k, dirichletGraphTangentCoefficient f alpha A W k *
            (coordinateBasisVector k i / Real.sqrt (f (alpha i)))) =
          ∑ k, if k = i then dirichletGraphTangentCoefficient f alpha A W i /
            Real.sqrt (f (alpha i)) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        by_cases hki : k = i
        · subst hki; simp [coordinateBasisVector, div_eq_mul_inv]
        · have hik : i ≠ k := Ne.symm hki
          simp [coordinateBasisVector, hki, hik]
      rw [hcongr]
      simp
    simp only [Prod.fst_add, Pi.add_apply, Prod.fst_sum, Finset.sum_apply,
      Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      dirichletLorentzianTangent, dirichletLorentzianNormal]
    try simp only [Prod.fst_add, Pi.add_apply, Prod.fst_sum, Finset.sum_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul, dirichletLorentzianTangent, dirichletLorentzianNormal]
    change W.1 i =
      (∑ k, dirichletGraphTangentCoefficient f alpha A W k *
        (coordinateBasisVector k i / Real.sqrt (f (alpha i)))) +
        beta * (Real.sqrt (f (alpha i)) / Real.sqrt A)
    rw [hsum]
    unfold dirichletGraphTangentCoefficient
    dsimp [beta]
    have hmulI : Real.sqrt (f (alpha i)) * W.1 i / Real.sqrt (f (alpha i)) = W.1 i :=
      mul_div_cancel_left₀ (W.1 i) hrootI
    have hdivI : (beta * f (alpha i) / Real.sqrt A) / Real.sqrt (f (alpha i)) =
        beta * (Real.sqrt (f (alpha i)) / Real.sqrt A) := by
      calc (beta * f (alpha i) / Real.sqrt A) / Real.sqrt (f (alpha i))
        _ = (beta * (Real.sqrt (f (alpha i)) * Real.sqrt (f (alpha i))) / Real.sqrt A) /
              Real.sqrt (f (alpha i)) := by
            rw [Real.mul_self_sqrt (le_of_lt (hfCoord i))]
        _ = (beta * (Real.sqrt (f (alpha i)) / Real.sqrt A)) * Real.sqrt (f (alpha i)) /
              Real.sqrt (f (alpha i)) := by ring
        _ = beta * (Real.sqrt (f (alpha i)) / Real.sqrt A) :=
            mul_div_cancel_right₀ _ hrootI
    rw [sub_div, hmulI, hdivI]
    ring
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul,
      dirichletLorentzianTangent, dirichletLorentzianNormal]
    try simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_eq_mul, dirichletLorentzianTangent, dirichletLorentzianNormal]
    change W.2 =
      (∑ k, dirichletGraphTangentCoefficient f alpha A W k *
        ((∑ j, coordinateBasisVector k j) / Real.sqrt F)) +
        beta * (Real.sqrt F / Real.sqrt A)
    simp only [coordinateBasisVector_sum_eq_one]
    have htimeSum :
        (∑ k, dirichletGraphTangentCoefficient f alpha A W k *
          (1 / Real.sqrt F)) =
          (∑ k, dirichletGraphTangentCoefficient f alpha A W k) / Real.sqrt F := by
      calc
        (∑ k, dirichletGraphTangentCoefficient f alpha A W k *
            (1 / Real.sqrt F)) =
            ∑ k, dirichletGraphTangentCoefficient f alpha A W k / Real.sqrt F := by
              apply Finset.sum_congr rfl
              intro k _
              simp [div_eq_mul_inv]
        _ = _ := by rw [Finset.sum_div]
    rw [htimeSum, ← mul_div_assoc, htimeRegroup, hbetaTime]
    have hcomm : (Finset.univ.sum fun x => Real.sqrt (f (alpha x)) * W.1 x) = Finset.univ.sum fun x => W.1 x * Real.sqrt (f (alpha x)) := Finset.sum_congr rfl (fun x _ => mul_comm _ _)
    rw [hcomm]; ring

/-- The tangent coefficient of the actual mixed second variation.  This is the
coordinate connection coefficient obtained by solving the graph-frame
reconstruction equations, rather than an independently postulated symbol. -/
noncomputable def dirichletGraphConnectionCoefficient
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (chiDD : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ)
    (i j k : ι) : ℝ :=
  dirichletGraphTangentCoefficient f alpha A
    (dirichletLorentzianSecondVariation chiDD alpha
      (coordinateBasisVector i) (coordinateBasisVector j)) k

/-- The timelike-normal coefficient of the actual mixed second variation. -/
noncomputable def dirichletGraphWeingartenSecondFormCoefficient
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℝ → ℝ) (chiDD : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ)
    (i j : ι) : ℝ :=
  dirichletGraphNormalCoefficient f alpha A
    (dirichletLorentzianSecondVariation chiDD alpha
      (coordinateBasisVector i) (coordinateBasisVector j))

/-- The mixed second variation of the explicit graph has the coordinate
Gauss--Weingarten decomposition with the coefficients just constructed.
This closes the *pointwise first-frame decomposition* for the concrete graph;
only differentiating these coefficient functions and the normal remains. -/
theorem dirichlet_graph_second_variation_weingarten_decomposition
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f chiDD : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ)
    (hA : 0 < A)
    (hfCoord : ∀ i, 0 < f (alpha i))
    (hfSum : 0 < f (∑ i, alpha i))
    (hAdef : A = f (∑ i, alpha i) - ∑ i, f (alpha i))
    (i j : ι) :
    dirichletLorentzianSecondVariation chiDD alpha
        (coordinateBasisVector i) (coordinateBasisVector j) =
      (∑ k, dirichletGraphConnectionCoefficient f chiDD alpha A i j k •
        dirichletLorentzianTangent f alpha (coordinateBasisVector k)) +
      dirichletGraphWeingartenSecondFormCoefficient f chiDD alpha A i j •
        dirichletLorentzianNormal f alpha A := by
  exact dirichlet_graph_vector_frame_normal_decomposition f alpha A
    (dirichletLorentzianSecondVariation chiDD alpha
      (coordinateBasisVector i) (coordinateBasisVector j))
    hA hfCoord hfSum hAdef

/-- Contracting a matrix against two coordinate basis vectors extracts the `(i, j)` entry. -/
theorem sum_double_coordinateBasisVector
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → ι → ℝ) (i j : ι) :
    (∑ r, ∑ s, M r s * coordinateBasisVector i r * coordinateBasisVector j s) = M i j := by
  classical
  have hinner : ∀ r,
      (∑ s, M r s * coordinateBasisVector i r * coordinateBasisVector j s) =
      M r j * coordinateBasisVector i r := by
    intro r
    have hcongr :
        (∑ s, M r s * coordinateBasisVector i r * coordinateBasisVector j s) =
        ∑ s, if s = j then M r j * coordinateBasisVector i r else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      by_cases hsj : s = j
      · subst hsj; simp [coordinateBasisVector]
      · have hjs : j ≠ s := Ne.symm hsj
        simp [coordinateBasisVector, hsj, hjs]
    rw [hcongr]
    simp
  have houter :
      (∑ r, M r j * coordinateBasisVector i r) = M i j := by
    have hcongr :
        (∑ r, M r j * coordinateBasisVector i r) =
        ∑ r, if r = i then M i j else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      by_cases hri : r = i
      · subst hri; simp [coordinateBasisVector]
      · have hir : i ≠ r := Ne.symm hri
        simp [coordinateBasisVector, hri, hir]
    rw [hcongr]
    simp
  simp_rw [hinner]
  exact houter

/-- Under the derivative identity `chi''=-φ/(2 f^(3/2))`, the normal
coefficient produced by the decomposition agrees with minus the explicit
Dirichlet second-form entry.  The minus sign is forced by the timelike normal's
norm `-1`; it is not a convention that can be chosen independently. -/
theorem dirichletGraphWeingartenSecondFormCoefficient_eq_neg_entry
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f phi chiDD : ℝ → ℝ) (alpha : ι → ℝ) (A : ℝ)
    (hA : 0 < A)
    (hfCoord : ∀ i, 0 < f (alpha i))
    (hfSum : 0 < f (∑ i, alpha i))
    (hchiDD : ∀ x, chiDD x =
      -phi x / (2 * (Real.sqrt (f x)) ^ 3))
    (i j : ι) :
    dirichletGraphWeingartenSecondFormCoefficient f chiDD alpha A i j =
      -dirichletLorentzianSecondFormEntry f phi alpha A i j := by
  have hpair := dirichletLorentzianSecondFormEntry_is_normal_pairing
    f phi chiDD alpha (coordinateBasisVector i) (coordinateBasisVector j) A
    hA hfCoord hfSum hchiDD
  have hsum := sum_double_coordinateBasisVector
    (dirichletLorentzianSecondFormEntry f phi alpha A) i j
  have hpair' :
      dirichletLorentzianSecondFormEntry f phi alpha A i j =
        lorentzianMinkowskiInner
          (dirichletLorentzianSecondVariation chiDD alpha
            (coordinateBasisVector i) (coordinateBasisVector j))
          (dirichletLorentzianNormal f alpha A) := by
    rw [← hsum, hpair]
  unfold dirichletGraphWeingartenSecondFormCoefficient dirichletGraphNormalCoefficient
  rw [← hpair']

end CurvatureFormalization

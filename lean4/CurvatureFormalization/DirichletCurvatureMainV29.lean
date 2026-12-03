import CurvatureFormalizationEndToEnd
import CurvatureFormalization.Boundary
import BetaCurvature.IncrementLemmas
import CurvatureFormalization.Spectral

/-!
# End-to-End Dirichlet Sectional Curvature Lower Bound (`K > -1/2`)

This module assembles the complete geometric, spectral, exterior-square, and
Schur-complement proof of the all-dimensional Dirichlet Fisher--Rao sectional
curvature lower bound `K_α(v, w) > -1/2` on top of the unconditionally verified
v23/v28 theorems:

1. **Unconditional superadditivity and defect positivity**:
   `fSeriesModel_superadditive`, `fSeriesModel_sum_lt`, `dirichletDefect_pos`.
2. **Unconditional spectral and Gauss--Weingarten bridge**:
   `dirichlet_sectional_curvature_gt_neg_half_of_exterior_gap_pos` connects the
   concrete coordinate Gauss equation (`end_to_end_dirichlet_graph_coordinate_gauss_seriesModel`)
   directly to `exteriorGapFullContraction A d p x > 0` via the explicit rank-one
   metric square root `R = I + u uᵀ / (√A (√F + √A))` and `Matrix.IsHermitian.spectral_theorem`.
3. **Unconditional inactive-region bound**:
   `dirichlet_sectional_curvature_gt_neg_half_of_ge_half` proves `K > -1/2`
   unconditionally whenever `A ≥ 1/2` (and more generally whenever `d₁ d₂ ≤ 2 A`).
4. **Master all-dimensional theorem**:
   `dirichlet_sectional_curvature_gt_neg_half_of_scalar_bounds` proves `K > -1/2`
   for all `n ≥ 2`, `α : ι → ℝ_{>0}`, and linearly independent `v, w`, requiring
   only the two remaining scalar inequalities not yet replayed in Lean:
   - `hTwoFifths`: `∀ x y > 0, (2/5) * φ(x) * φ(y) < Δ(x, y)` (3,832 leaves + tails)
   - `hBetaGap`: `∀ a b > 0, 0 < βGap(a, b)` (2D Beta curvature `K_Beta > -1/2`)
-/

open BetaCurvature
open scoped Matrix

set_option maxHeartbeats 1500000

namespace CurvatureFormalization

noncomputable section

/-! ### Part 1: Unconditional Superadditivity and Defect Positivity -/

/-- Strict superadditivity of `fSeriesModel`: `f(a + b) - f(a) - f(b) > 0` for all `a, b > 0`. -/
theorem fSeriesModel_superadditive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < additiveIncrement fSeriesModel a b := by
  have hphib : 0 < phiSeriesModel b := phiSeriesModel_pos hb
  let ε : ℝ := min (a / 2) (phiSeriesModel b / 2)
  have hε_pos : 0 < ε := lt_min (half_pos ha) (half_pos hphib)
  have hε_le_a : ε ≤ a := le_trans (min_le_left _ _) (by linarith)
  have hε_le_phi : ε ≤ phiSeriesModel b / 2 := min_le_right _ _
  have hmono : additiveIncrement fSeriesModel ε b ≤ additiveIncrement fSeriesModel a b :=
    additiveIncrement_mono_left hε_pos hε_le_a hb
  have htaylor := fSeriesModel_taylor_lower_bound hε_pos hb
  have hphip : 0 < phiPrimeSeriesModel (ε + b) := phiPrimeSeriesModel_pos_all (add_pos hε_pos hb)
  have hfε : fSeriesModel ε < ε ^ 2 := fSeriesModel_lt_sq hε_pos
  have hpos_ε : 0 < additiveIncrement fSeriesModel ε b := by
    unfold additiveIncrement
    have hquad : 0 < ε ^ 2 / 2 * phiPrimeSeriesModel (ε + b) := by positivity
    have hdiff : 0 < ε * phiSeriesModel b - ε ^ 2 := by nlinarith
    linarith
  exact lt_of_lt_of_le hpos_ε hmono

/-- Strict monotonicity of `additiveIncrement fSeriesModel` in its first argument. -/
theorem additiveIncrement_strictMono_left {x₀ x₁ y : ℝ}
    (hx₀ : 0 < x₀) (hlt : x₀ < x₁) (hy : 0 < y) :
    additiveIncrement fSeriesModel x₀ y < additiveIncrement fSeriesModel x₁ y := by
  let g : ℝ → ℝ := fun z => fSeriesModel (z + y) - fSeriesModel z
  have hcont : ContinuousOn g (Set.Icc x₀ x₁) := by
    intro z hz
    have hzpos : 0 < z := lt_of_lt_of_le hx₀ hz.1
    have hshift : HasDerivAt (fun w : ℝ => fSeriesModel (w + y)) (phiSeriesModel (z + y)) z := by
      simpa using (fSeriesModel_hasDerivAt (add_pos hzpos hy)).comp z
        ((hasDerivAt_id z).add_const y)
    exact (hshift.sub (fSeriesModel_hasDerivAt hzpos)).continuousAt.continuousWithinAt
  have hderiv : ∀ z ∈ Set.Ioo x₀ x₁,
      HasDerivAt g (phiSeriesModel (z + y) - phiSeriesModel z) z := by
    intro z hz
    have hzpos : 0 < z := lt_trans hx₀ hz.1
    have hshift : HasDerivAt (fun w : ℝ => fSeriesModel (w + y)) (phiSeriesModel (z + y)) z := by
      simpa using (fSeriesModel_hasDerivAt (add_pos hzpos hy)).comp z
        ((hasDerivAt_id z).add_const y)
    simpa [g] using hshift.sub (fSeriesModel_hasDerivAt hzpos)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g
    (fun z => phiSeriesModel (z + y) - phiSeriesModel z) hlt hcont hderiv
  have hcpos : 0 < c := lt_trans hx₀ hc.1
  have hpos_slope : 0 < phiSeriesModel (c + y) - phiSeriesModel c :=
    sub_pos.mpr (phiSeriesModel_strictMonoOn_positive
      (Set.mem_Ioi.mpr hcpos) (Set.mem_Ioi.mpr (add_pos hcpos hy)) (by linarith))
  have hdiff : 0 < g x₁ - g x₀ := by
    have h1 : 0 < (g x₁ - g x₀) / (x₁ - x₀) := by rwa [← hslope]
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hlt)).mp h1
  unfold additiveIncrement
  dsimp [g] at hdiff
  linarith

/-- Weak finite-sum superadditivity of `fSeriesModel` on nonempty finite sets. -/
theorem fSeriesModel_sum_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (alpha : ι → ℝ)
    (halpha : ∀ i ∈ s, 0 < alpha i) :
    ∑ i ∈ s, fSeriesModel (alpha i) ≤ fSeriesModel (∑ i ∈ s, alpha i) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
      simp
  | cons a t ha ht ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      have ha_pos : 0 < alpha a := halpha a (Finset.mem_cons_self a t)
      have ht_pos : ∀ i ∈ t, 0 < alpha i := fun i hi => halpha i (Finset.mem_cons_of_mem hi)
      have hsum_pos : 0 < ∑ i ∈ t, alpha i := Finset.sum_pos ht_pos ht
      have hih := ih ht_pos
      have hsup := fSeriesModel_superadditive ha_pos hsum_pos
      unfold additiveIncrement at hsup
      linarith

/-- Strict finite-sum superadditivity of `fSeriesModel` on sets of cardinality at least 2. -/
theorem fSeriesModel_sum_lt {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (hs : 2 ≤ s.card) (alpha : ι → ℝ)
    (halpha : ∀ i ∈ s, 0 < alpha i) :
    ∑ i ∈ s, fSeriesModel (alpha i) < fSeriesModel (∑ i ∈ s, alpha i) := by
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  let t := s.erase a
  have ht_ne : t.Nonempty := by
    have hcard : 1 ≤ t.card := by
      dsimp [t]; rw [Finset.card_erase_of_mem ha]; omega
    exact Finset.card_pos.mp hcard
  have ha_pos : 0 < alpha a := halpha a ha
  have ht_pos : ∀ i ∈ t, 0 < alpha i := fun i hi => halpha i (Finset.mem_of_mem_erase hi)
  have hsum_pos : 0 < ∑ i ∈ t, alpha i := Finset.sum_pos ht_pos ht_ne
  have hle := fSeriesModel_sum_le t ht_ne alpha ht_pos
  have hsup := fSeriesModel_superadditive ha_pos hsum_pos
  unfold additiveIncrement at hsup
  have hs1 : ∑ i ∈ s, fSeriesModel (alpha i) = fSeriesModel (alpha a) + ∑ i ∈ t, fSeriesModel (alpha i) :=
    (Finset.add_sum_erase s (fun i => fSeriesModel (alpha i)) ha).symm
  have hs2 : ∑ i ∈ s, alpha i = alpha a + ∑ i ∈ t, alpha i :=
    (Finset.add_sum_erase s alpha ha).symm
  rw [hs1, hs2]
  linarith

/-- The Dirichlet scalar defect `A = f(∑ αᵢ) - ∑ f(αᵢ)`. -/
def dirichletDefect {ι : Type*} [Fintype ι] (alpha : ι → ℝ) : ℝ :=
  fSeriesModel (∑ i, alpha i) - ∑ i, fSeriesModel (alpha i)

/-- The Dirichlet scalar defect is strictly positive for all `|ι| ≥ 2` and `α > 0`. -/
theorem dirichletDefect_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (alpha : ι → ℝ) (halpha : ∀ i, 0 < alpha i) :
    0 < dirichletDefect alpha := by
  unfold dirichletDefect
  have h := fSeriesModel_sum_lt Finset.univ (by simpa using hcard) alpha (fun i _ => halpha i)
  linarith

/-! ### Part 2: Fisher--Rao Metric, Curvature Tensor, and Sectional Curvature -/

/-- The Dirichlet Fisher--Rao metric matrix `gᵢⱼ = δᵢⱼ / f(αᵢ) - 1 / f(∑ αₖ)`. -/
def dirichletMetricMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (alpha : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j =>
    kroneckerDelta i j / fSeriesModel (alpha i) - 1 / fSeriesModel (∑ k, alpha k)

/-- Metric bilinear pairing `g(v, w)` of two tangent vectors at `α`. -/
def dirichletMetricPairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (alpha v w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, dirichletMetricMatrix alpha i j * v i * w j

/-- Squared `g`-area of the bivector `v ∧ w`: `g(v,v) g(w,w) - g(v,w)²`. -/
def dirichletBivectorAreaSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (alpha v w : ι → ℝ) : ℝ :=
  dirichletMetricPairing alpha v v * dirichletMetricPairing alpha w w -
    (dirichletMetricPairing alpha v w) ^ 2

/-- Coordinate Riemann curvature tensor `Rᵢⱼₖₗ` from the concrete Gauss--Weingarten path data. -/
def dirichletCurvatureTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (alpha : ι → ℝ) (halpha : ∀ i, 0 < alpha i)
    (i j k l : ι) : ℝ :=
  let hA := dirichletDefect_pos hcard alpha halpha
  let hsum : 0 < ∑ m, alpha m :=
    Finset.sum_pos (fun m _ => halpha m) (Finset.card_pos.mp (by rw [Finset.card_univ]; omega))
  let P := dirichletGraphGaussWeingartenPathData_seriesModel alpha (dirichletDefect alpha)
    hA rfl halpha hsum
  let D := P.toVectorData
  coordinateConnectionCurvatureLower D.metric D.connection D.connectionDerivative i j k l

/-- Sectional curvature numerator `R(v, w, w, v)`. -/
def dirichletCurvatureQuad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (alpha : ι → ℝ) (halpha : ∀ i, 0 < alpha i)
    (v w : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l,
    v i * w j * w k * v l * dirichletCurvatureTensor hcard alpha halpha i j k l

/-- Sectional curvature `K_α(v, w) = R(v, w, w, v) / (g(v,v) g(w,w) - g(v,w)²)`. -/
def dirichletSectionalCurvature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (alpha : ι → ℝ) (halpha : ∀ i, 0 < alpha i)
    (v w : ι → ℝ) : ℝ :=
  dirichletCurvatureQuad hcard alpha halpha v w / dirichletBivectorAreaSq alpha v w

/-! ### Part 3: Explicit Rank-One Square Root and Spectral Curvature Bridge -/

/-- Exact factorization of `R(v, w, w, v)` into `B(v,w)² - B(v,v)B(w,w)` via the
unconditional coordinate Gauss equation `end_to_end_dirichlet_graph_coordinate_gauss_seriesModel`. -/
theorem dirichletCurvatureQuad_eq_secondForm_minor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (alpha : ι → ℝ) (halpha : ∀ i, 0 < alpha i)
    (v w : ι → ℝ) :
    let B := dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha (dirichletDefect alpha)
    dirichletCurvatureQuad hcard alpha halpha v w =
      (∑ i, ∑ k, B i k * v i * w k) ^ 2 -
        (∑ i, ∑ l, B i l * v i * v l) * (∑ j, ∑ k, B j k * w j * w k) := by
  dsimp only
  let A := dirichletDefect alpha
  have hA : 0 < A := dirichletDefect_pos hcard alpha halpha
  have hsum : 0 < ∑ m, alpha m :=
    Finset.sum_pos (fun m _ => halpha m) (Finset.card_pos.mp (by rw [Finset.card_univ]; omega))
  let B := dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha A
  have hgauss := end_to_end_dirichlet_graph_coordinate_gauss_seriesModel alpha A hA rfl halpha hsum
  unfold dirichletCurvatureQuad dirichletCurvatureTensor
  have hrew : ∀ i j k l,
      v i * w j * w k * v l *
        (let P := dirichletGraphGaussWeingartenPathData_seriesModel alpha A hA rfl halpha hsum
         let D := P.toVectorData
         coordinateConnectionCurvatureLower D.metric D.connection D.connectionDerivative i j k l) =
      (B i k * v i * w k) * (B j l * w j * v l) -
        (B j k * w j * w k) * (B i l * v i * v l) := by
    intro i j k l
    have hg := hgauss i j k l
    dsimp only at hg ⊢
    rw [hg]
    ring
  have hrew_sum :
      (∑ i, ∑ j, ∑ k, ∑ l, v i * w j * w k * v l *
        (let P := dirichletGraphGaussWeingartenPathData_seriesModel alpha A hA rfl halpha hsum
         let D := P.toVectorData
         coordinateConnectionCurvatureLower D.metric D.connection D.connectionDerivative i j k l)) =
      (∑ i, ∑ j, ∑ k, ∑ l, (B i k * v i * w k) * (B j l * w j * v l)) -
        (∑ i, ∑ j, ∑ k, ∑ l, (B j k * w j * w k) * (B i l * v i * v l)) := by
    calc (∑ i, ∑ j, ∑ k, ∑ l, v i * w j * w k * v l *
          (let P := dirichletGraphGaussWeingartenPathData_seriesModel alpha A hA rfl halpha hsum
           let D := P.toVectorData
           coordinateConnectionCurvatureLower D.metric D.connection D.connectionDerivative i j k l))
        = ∑ i, ∑ j, ∑ k, ∑ l, ((B i k * v i * w k) * (B j l * w j * v l) -
            (B j k * w j * w k) * (B i l * v i * v l)) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => hrew i j k l
      _ = _ := by simp only [Finset.sum_sub_distrib]
  change (∑ i, ∑ j, ∑ k, ∑ l, v i * w j * w k * v l *
        (let P := dirichletGraphGaussWeingartenPathData_seriesModel alpha A hA rfl halpha hsum
         let D := P.toVectorData
         coordinateConnectionCurvatureLower D.metric D.connection D.connectionDerivative i j k l)) = _
  rw [hrew_sum]
  have hsymm : ∀ a b, B a b = B b a := by
    intro a b
    dsimp [B, dirichletGraphSecondForm, dirichletLorentzianSecondFormEntry, kroneckerDelta]
    by_cases hab : a = b
    · subst hab; ring
    · simp [hab, Ne.symm hab]
  have hterm1 :
      (∑ i, ∑ j, ∑ k, ∑ l, (B i k * v i * w k) * (B j l * w j * v l)) =
        (∑ i, ∑ k, B i k * v i * w k) ^ 2 := by
    symm
    rw [sq]
    have hswap : (∑ j, ∑ l, B j l * w j * v l) = ∑ i, ∑ k, B i k * v i * w k := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
      rw [hsymm k i]; ring
    calc (∑ i, ∑ k, B i k * v i * w k) * (∑ i, ∑ k, B i k * v i * w k)
        = (∑ i, ∑ k, B i k * v i * w k) * (∑ j, ∑ l, B j l * w j * v l) := by rw [hswap]
      _ = ∑ i, (∑ k, B i k * v i * w k) * (∑ j, ∑ l, B j l * w j * v l) := Finset.sum_mul _ _ _
      _ = ∑ i, ∑ k, (B i k * v i * w k) * (∑ j, ∑ l, B j l * w j * v l) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
      _ = ∑ i, ∑ k, ∑ j, ∑ l, (B i k * v i * w k) * (B j l * w j * v l) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by simp_rw [Finset.mul_sum]
      _ = ∑ i, ∑ j, ∑ k, ∑ l, (B i k * v i * w k) * (B j l * w j * v l) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have hterm2 :
      (∑ i, ∑ j, ∑ k, ∑ l, (B j k * w j * w k) * (B i l * v i * v l)) =
        (∑ i, ∑ l, B i l * v i * v l) * (∑ j, ∑ k, B j k * w j * w k) := by
    symm
    calc (∑ i, ∑ l, B i l * v i * v l) * (∑ j, ∑ k, B j k * w j * w k)
        = ∑ i, (∑ l, B i l * v i * v l) * (∑ j, ∑ k, B j k * w j * w k) := Finset.sum_mul _ _ _
      _ = ∑ i, ∑ l, (B i l * v i * v l) * (∑ j, ∑ k, B j k * w j * w k) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
      _ = ∑ i, ∑ l, ∑ j, ∑ k, (B i l * v i * v l) * (B j k * w j * w k) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by simp_rw [Finset.mul_sum]
      _ = ∑ i, ∑ j, ∑ l, ∑ k, (B i l * v i * v l) * (B j k * w j * w k) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ l, (B i l * v i * v l) * (B j k * w j * w k) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ l, (B j k * w j * w k) * (B i l * v i * v l) :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [hterm1, hterm2]

/-- Core spectral bridge: strict positivity of `exteriorGapFullContraction A d p` on all
nonzero skew-symmetric arrays implies `2 A * (G-area) > (B₀-area)` for every linearly
independent pair `ṽ, w̃`, and hence `K_α(v, w) > -1/2`. -/
theorem dirichlet_sectional_curvature_gt_neg_half_of_exterior_gap_pos
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (alpha : ι → ℝ) (halpha : ∀ i, 0 < alpha i)
    (hH : ∀ x : ι → ι → ℝ,
      (∃ i j, skewExteriorCoordinate x i j ≠ 0) →
      0 < exteriorGapFullContraction (dirichletDefect alpha)
        (fun i => phiSeriesModel (alpha i))
        (fun i => Real.sqrt (fSeriesModel (alpha i) *
          (phiSeriesModel (∑ k, alpha k) - phiSeriesModel (alpha i)))) x)
    (v w : ι → ℝ) (harea : 0 < dirichletBivectorAreaSq alpha v w) :
    dirichletSectionalCurvature hcard alpha halpha v w > -(1 : ℝ) / 2 := by
  let A : ℝ := dirichletDefect alpha
  let S : ℝ := ∑ k, alpha k
  let F : ℝ := fSeriesModel S
  let ds : ℝ := phiSeriesModel S
  let d : ι → ℝ := fun i => phiSeriesModel (alpha i)
  let u : ι → ℝ := fun i => Real.sqrt (fSeriesModel (alpha i))
  let delta : ι → ℝ := fun i => ds - d i
  let p : ι → ℝ := fun i => Real.sqrt (fSeriesModel (alpha i) * delta i)
  have hA : 0 < A := dirichletDefect_pos hcard alpha halpha
  have hS : 0 < S := Finset.sum_pos (fun m _ => halpha m) (Finset.card_pos.mp (by rw [Finset.card_univ]; omega))
  have hF : 0 < F := fSeriesModel_pos hS
  have hfCoord : ∀ i, 0 < fSeriesModel (alpha i) := fun i => fSeriesModel_pos (halpha i)
  have hsum_u2 : ∑ m, u m ^ 2 = ∑ m, fSeriesModel (alpha m) := by
    refine Finset.sum_congr rfl fun m _ => Real.sq_sqrt (le_of_lt (hfCoord m))
  have hF_eq : F = A + ∑ m, u m ^ 2 := by
    rw [hsum_u2]; dsimp [A, dirichletDefect, F, S]; ring
  have hdelta_pos : ∀ i, 0 < delta i := by
    intro i
    dsimp [delta, ds, d, S]
    have hlt : alpha i < ∑ k, alpha k := by
      have hne : (Finset.univ.erase i).Nonempty := by
        have : 1 ≤ (Finset.univ.erase i).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
        exact Finset.card_pos.mp this
      have hrest : 0 < ∑ k ∈ Finset.univ.erase i, alpha k :=
        Finset.sum_pos (fun k _ => halpha k) hne
      have hsplit : ∑ k, alpha k = alpha i + ∑ k ∈ Finset.univ.erase i, alpha k :=
        (Finset.add_sum_erase Finset.univ alpha (Finset.mem_univ i)).symm
      linarith
    exact sub_pos.mpr (phiSeriesModel_strictMonoOn_positive
      (Set.mem_Ioi.mpr (halpha i)) (Set.mem_Ioi.mpr hS) hlt)
  have hrootA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
  have hrootF : 0 < Real.sqrt F := Real.sqrt_pos.mpr hF
  have hdenFA : Real.sqrt F + Real.sqrt A ≠ 0 := ne_of_gt (add_pos hrootF hrootA)
  -- Explicit symmetric matrices G, Ginv, B0, C, R, Rinv
  let G : Matrix ι ι ℝ := Matrix.of fun i j => lorentzianGramEntry A u i j
  let Ginv : Matrix ι ι ℝ := Matrix.of fun i j => lorentzianGramInverseEntry A u i j
  let B0 : Matrix ι ι ℝ := Matrix.of fun i j => lorentzianSecondFundamentalEntry F ds d u i j
  let C : Matrix ι ι ℝ := Matrix.of fun i j => rankOneCorrectedEntry A d p i j
  let γ : ℝ := 1 / (Real.sqrt A * (Real.sqrt F + Real.sqrt A))
  let β : ℝ := 1 / (Real.sqrt F * (Real.sqrt F + Real.sqrt A))
  let R : Matrix ι ι ℝ := Matrix.of fun i j => kroneckerDelta i j + γ * u i * u j
  let Rinv : Matrix ι ι ℝ := Matrix.of fun i j => kroneckerDelta i j - β * u i * u j
  have hSu : ∑ m, u m ^ 2 = F - A := by linarith
  have hγ_id : 2 * γ + γ ^ 2 * (F - A) = 1 / A := by
    have hA_ne : A ≠ 0 := ne_of_gt hA
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt (le_of_lt hA)
    have hsqF : Real.sqrt F ^ 2 = F := Real.sq_sqrt (le_of_lt hF)
    have hFA : F - A = (Real.sqrt F - Real.sqrt A) * (Real.sqrt F + Real.sqrt A) := by
      nlinarith [hsqA, hsqF]
    have hnum_eq : 2 * Real.sqrt A * (Real.sqrt F + Real.sqrt A) +
        (Real.sqrt F - Real.sqrt A) * (Real.sqrt F + Real.sqrt A) =
        (Real.sqrt F + Real.sqrt A) ^ 2 := by ring
    have hstep1 : 2 * γ + γ ^ 2 * (F - A) =
        (2 * Real.sqrt A * (Real.sqrt F + Real.sqrt A) +
          (Real.sqrt F - Real.sqrt A) * (Real.sqrt F + Real.sqrt A)) /
        (A * (Real.sqrt F + Real.sqrt A) ^ 2) := by
      dsimp [γ]; rw [hFA]
      have h1 : 2 * (1 / (Real.sqrt A * (Real.sqrt F + Real.sqrt A))) =
          (2 * Real.sqrt A * (Real.sqrt F + Real.sqrt A)) / (A * (Real.sqrt F + Real.sqrt A) ^ 2) := by
        have hsq : A * (Real.sqrt F + Real.sqrt A) ^ 2 =
            (Real.sqrt A * (Real.sqrt F + Real.sqrt A)) * (Real.sqrt A * (Real.sqrt F + Real.sqrt A)) := by
          nlinarith [hsqA]
        rw [hsq]
        field_simp [ne_of_gt hrootA, hdenFA]
        ring
      have h2 : (1 / (Real.sqrt A * (Real.sqrt F + Real.sqrt A))) ^ 2 *
          ((Real.sqrt F - Real.sqrt A) * (Real.sqrt F + Real.sqrt A)) =
          ((Real.sqrt F - Real.sqrt A) * (Real.sqrt F + Real.sqrt A)) / (A * (Real.sqrt F + Real.sqrt A) ^ 2) := by
        rw [div_pow, one_pow, mul_pow, hsqA]; ring
      rw [h1, h2, ← add_div]
    rw [hstep1, hnum_eq]
    field_simp [hA_ne, hdenFA]
    ring
  have hγβ_id : γ - β - γ * β * (F - A) = 0 := by
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt (le_of_lt hA)
    have hsqF : Real.sqrt F ^ 2 = F := Real.sq_sqrt (le_of_lt hF)
    have hFA : F - A = (Real.sqrt F - Real.sqrt A) * (Real.sqrt F + Real.sqrt A) := by
      nlinarith [hsqA, hsqF]
    dsimp [γ, β]
    rw [hFA]
    field_simp [ne_of_gt hrootA, ne_of_gt hrootF, hdenFA]
    ring
  have hR_mul_R : R * R = Ginv := by
    ext i j
    rw [Matrix.mul_apply]
    dsimp [R, Ginv, lorentzianGramInverseEntry]
    have hcalc : (∑ k, (kroneckerDelta i k + γ * u i * u k) * (kroneckerDelta k j + γ * u k * u j)) =
        kroneckerDelta i j + (2 * γ + γ ^ 2 * ∑ k, u k ^ 2) * u i * u j := by
      have h1 : ∀ k, (kroneckerDelta i k + γ * u i * u k) * (kroneckerDelta k j + γ * u k * u j) =
          kroneckerDelta i k * kroneckerDelta k j +
          γ * u i * (u k * kroneckerDelta k j) +
          γ * u j * (kroneckerDelta i k * u k) +
          γ ^ 2 * u i * u j * u k ^ 2 := fun k => by ring
      simp_rw [h1, Finset.sum_add_distrib]
      have hd1 : (∑ k, kroneckerDelta i k * kroneckerDelta k j) = kroneckerDelta i j := by
        simp [kroneckerDelta]
      have hd2 : (∑ k, γ * u i * (u k * kroneckerDelta k j)) = γ * u i * u j := by
        rw [← Finset.mul_sum]; simp [kroneckerDelta]
      have hd3 : (∑ k, γ * u j * (kroneckerDelta i k * u k)) = γ * u j * u i := by
        rw [← Finset.mul_sum]; simp [kroneckerDelta]
      have hd4 : (∑ k, γ ^ 2 * u i * u j * u k ^ 2) = γ ^ 2 * u i * u j * ∑ k, u k ^ 2 := by
        rw [← Finset.mul_sum]
      rw [hd1, hd2, hd3, hd4]; ring
    rw [hcalc, hSu, hγ_id]; ring
  have hR_mul_Rinv : R * Rinv = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp [R, Rinv]
    have hcalc : (∑ k, (kroneckerDelta i k + γ * u i * u k) * (kroneckerDelta k j - β * u k * u j)) =
        kroneckerDelta i j + (γ - β - γ * β * ∑ k, u k ^ 2) * u i * u j := by
      have h1 : ∀ k, (kroneckerDelta i k + γ * u i * u k) * (kroneckerDelta k j - β * u k * u j) =
          kroneckerDelta i k * kroneckerDelta k j -
          β * u j * (kroneckerDelta i k * u k) +
          γ * u i * (u k * kroneckerDelta k j) -
          γ * β * u i * u j * u k ^ 2 := fun k => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hd1 : (∑ k, kroneckerDelta i k * kroneckerDelta k j) = kroneckerDelta i j := by
        simp [kroneckerDelta]
      have hd2 : (∑ k, β * u j * (kroneckerDelta i k * u k)) = β * u j * u i := by
        rw [← Finset.mul_sum]; simp [kroneckerDelta]
      have hd3 : (∑ k, γ * u i * (u k * kroneckerDelta k j)) = γ * u i * u j := by
        rw [← Finset.mul_sum]; simp [kroneckerDelta]
      have hd4 : (∑ k, γ * β * u i * u j * u k ^ 2) = γ * β * u i * u j * ∑ k, u k ^ 2 := by
        rw [← Finset.mul_sum]
      rw [hd1, hd2, hd3, hd4]; ring
    rw [hcalc, hSu, hγβ_id]
    simp [kroneckerDelta]
  have hRinv_mul_R : Rinv * R = 1 := by
    have hsymR : Rᵀ = R := by
      ext i j; simp [R, kroneckerDelta_comm, mul_comm, mul_left_comm, mul_assoc]
    have hsymRi : Rinvᵀ = Rinv := by
      ext i j; simp [Rinv, kroneckerDelta_comm, mul_comm, mul_left_comm, mul_assoc]
    calc Rinv * R = Rinvᵀ * Rᵀ := by rw [hsymR, hsymRi]
      _ = (R * Rinv)ᵀ := (Matrix.transpose_mul R Rinv).symm
      _ = (1 : Matrix ι ι ℝ)ᵀ := by rw [hR_mul_Rinv]
      _ = 1 := Matrix.transpose_one
  have hRG_comm : R * G = G * R := by
    ext i j
    simp only [Matrix.mul_apply, R, G, lorentzianGramEntry, Matrix.of_apply]
    have hL : (∑ k, (kroneckerDelta i k + γ * u i * u k) *
        (kroneckerDelta k j - u k * u j / (A + ∑ m, u m ^ 2))) =
        kroneckerDelta i j + (γ - 1 / (A + ∑ m, u m ^ 2) - γ * (∑ m, u m ^ 2) / (A + ∑ m, u m ^ 2)) * u i * u j := by
      have h1 : ∀ k, (kroneckerDelta i k + γ * u i * u k) *
          (kroneckerDelta k j - u k * u j / (A + ∑ m, u m ^ 2)) =
          kroneckerDelta i k * kroneckerDelta k j -
          (u j / (A + ∑ m, u m ^ 2)) * (kroneckerDelta i k * u k) +
          γ * u i * (u k * kroneckerDelta k j) -
          (γ * u i * u j / (A + ∑ m, u m ^ 2)) * u k ^ 2 := fun k => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hd1 : (∑ k, kroneckerDelta i k * kroneckerDelta k j) = kroneckerDelta i j := by
        simp [kroneckerDelta]
      have hd2 : (∑ k, (u j / (A + ∑ m, u m ^ 2)) * (kroneckerDelta i k * u k)) =
          (u j / (A + ∑ m, u m ^ 2)) * u i := by rw [← Finset.mul_sum]; simp [kroneckerDelta]
      have hd3 : (∑ k, γ * u i * (u k * kroneckerDelta k j)) = γ * u i * u j := by
        rw [← Finset.mul_sum]; simp [kroneckerDelta]
      have hd4 : (∑ k, (γ * u i * u j / (A + ∑ m, u m ^ 2)) * u k ^ 2) =
          (γ * u i * u j / (A + ∑ m, u m ^ 2)) * ∑ m, u m ^ 2 := by rw [← Finset.mul_sum]
      rw [hd1, hd2, hd3, hd4]; ring
    have hR : (∑ k, (kroneckerDelta i k - u i * u k / (A + ∑ m, u m ^ 2)) *
        (kroneckerDelta k j + γ * u k * u j)) =
        kroneckerDelta i j + (γ - 1 / (A + ∑ m, u m ^ 2) - γ * (∑ m, u m ^ 2) / (A + ∑ m, u m ^ 2)) * u i * u j := by
      have h1 : ∀ k, (kroneckerDelta i k - u i * u k / (A + ∑ m, u m ^ 2)) *
          (kroneckerDelta k j + γ * u k * u j) =
          kroneckerDelta i k * kroneckerDelta k j +
          γ * u j * (kroneckerDelta i k * u k) -
          (u i / (A + ∑ m, u m ^ 2)) * (u k * kroneckerDelta k j) -
          (γ * u i * u j / (A + ∑ m, u m ^ 2)) * u k ^ 2 := fun k => by ring
      simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hd1 : (∑ k, kroneckerDelta i k * kroneckerDelta k j) = kroneckerDelta i j := by
        simp [kroneckerDelta]
      have hd2 : (∑ k, γ * u j * (kroneckerDelta i k * u k)) = γ * u j * u i := by
        rw [← Finset.mul_sum]; simp [kroneckerDelta]
      have hd3 : (∑ k, (u i / (A + ∑ m, u m ^ 2)) * (u k * kroneckerDelta k j)) =
          (u i / (A + ∑ m, u m ^ 2)) * u j := by rw [← Finset.mul_sum]; simp [kroneckerDelta]
      have hd4 : (∑ k, (γ * u i * u j / (A + ∑ m, u m ^ 2)) * u k ^ 2) =
          (γ * u i * u j / (A + ∑ m, u m ^ 2)) * ∑ m, u m ^ 2 := by rw [← Finset.mul_sum]
      rw [hd1, hd2, hd3, hd4]; ring
    rw [hL, hR]
  have hGinv_G : Ginv * G = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    dsimp [Ginv, G]
    rw [lorentzian_gram_right_inverse_entry A u hA i j]
    simp [kroneckerDelta]
  have hRGR : R * G * R = 1 := by
    calc R * G * R = R * (G * R) := Matrix.mul_assoc R G R
      _ = R * (R * G) := by rw [hRG_comm]
      _ = (R * R) * G := (Matrix.mul_assoc R R G).symm
      _ = Ginv * G := by rw [hR_mul_R]
      _ = 1 := hGinv_G
  -- Symmetric matrix S = R * B0 * R
  let Smat : Matrix ι ι ℝ := R * B0 * R
  have hSmat_herm : Smat.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    have hsymR : Rᵀ = R := by
      ext i j; simp [R, kroneckerDelta_comm, mul_comm, mul_left_comm, mul_assoc]
    have hsymB0 : B0ᵀ = B0 := by
      ext i j; exact lorentzianSecondFundamental_symmetric F ds d u j i
    dsimp [Smat]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hsymR, hsymB0, Matrix.mul_assoc]
  let U : Matrix ι ι ℝ := hSmat_herm.eigenvectorUnitary.1
  let lam : ι → ℝ := hSmat_herm.eigenvalues
  have hU_ortho_left : Uᵀ * U = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff').mp hSmat_herm.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hU_ortho_right : U * Uᵀ = 1 := by
    have h := (Matrix.mem_unitaryGroup_iff).mp hSmat_herm.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hSmat_spec : Smat = U * Matrix.diagonal lam * Uᵀ := by
    have h := hSmat_herm.spectral_theorem
    change Smat = U * Matrix.diagonal (RCLike.ofReal ∘ lam) * star U at h
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp] using h
  have hSmat_U : Smat * U = U * Matrix.diagonal lam := by
    calc Smat * U = (U * Matrix.diagonal lam * Uᵀ) * U := by rw [hSmat_spec]
      _ = U * Matrix.diagonal lam * (Uᵀ * U) := Matrix.mul_assoc _ _ _
      _ = U * Matrix.diagonal lam := by rw [hU_ortho_left, Matrix.mul_one]
  -- Diagonal similarity Λ * (Ginv * B0) * Λ⁻¹ = C
  let Λ : Matrix ι ι ℝ := Matrix.diagonal fun i => Real.sqrt (delta i)
  let Λinv : Matrix ι ι ℝ := Matrix.diagonal fun i => (Real.sqrt (delta i))⁻¹
  have hΛinv_Λ : Λinv * Λ = 1 := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp [inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.mpr (hdelta_pos i)))]
    · simp [hij]
  have hC_sim : Λ * Ginv * B0 = C * Λ := by
    ext i j
    rw [Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    dsimp [Ginv, B0, C, rankOneCorrectedEntry]
    rw [Matrix.mul_apply]
    have hGB := lorentzian_inverse_gram_times_second_fundamental_entry A ds d u hA i j
    rw [← hF_eq] at hGB
    have hsim := lorentzian_shape_operator_diagonal_similarity_entry A d u delta (ne_of_gt hA) hdelta_pos i j
    have hrootj : Real.sqrt (delta j) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hdelta_pos j))
    have hGB' : (∑ k, lorentzianGramInverseEntry A u i k * lorentzianSecondFundamentalEntry F ds d u k j) =
        lorentzianShapeOperatorEntry A d u delta i j := by
      simpa [delta] using hGB
    simp only [Matrix.of_apply]
    rw [hGB']
    have hpeq : ∀ m, u m * Real.sqrt (delta m) = p m := by
      intro m
      dsimp [u, p]
      rw [← Real.sqrt_mul (le_of_lt (hfCoord m))]
    have hrep : symmetricShapeRepresentativeEntry A d u delta i j = rankOneCorrectedEntry A d p i j := by
      dsimp [symmetricShapeRepresentativeEntry, rankOneCorrectedEntry]
      rw [← hpeq i, ← hpeq j]
    rw [hrep] at hsim
    have hmul := congrArg (· * Real.sqrt (delta j)) hsim
    dsimp at hmul
    rw [div_mul_cancel₀ _ hrootj] at hmul
    exact hmul
  -- Columns of Λ * R * U are eigenvectors of C with eigenvalues lam k
  let W : Matrix ι ι ℝ := Λ * R * U
  have hC_W : C * W = W * Matrix.diagonal lam := by
    calc C * W = (C * Λ) * (R * U) := by simp [W, Matrix.mul_assoc]
      _ = (Λ * Ginv * B0) * (R * U) := by rw [hC_sim]
      _ = Λ * (R * R) * B0 * (R * U) := by rw [← hR_mul_R]
      _ = Λ * R * (R * B0 * R) * U := by simp [Matrix.mul_assoc]
      _ = Λ * R * (Smat * U) := by simp [Smat, Matrix.mul_assoc]
      _ = Λ * R * (U * Matrix.diagonal lam) := by rw [hSmat_U]
      _ = W * Matrix.diagonal lam := by simp [W, Matrix.mul_assoc]
  have hWinv : (Uᵀ * Rinv * Λinv) * W = 1 := by
    calc (Uᵀ * Rinv * Λinv) * (Λ * R * U)
        = Uᵀ * Rinv * (Λinv * Λ) * R * U := by simp [Matrix.mul_assoc]
      _ = Uᵀ * (Rinv * R) * U := by rw [hΛinv_Λ, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = Uᵀ * U := by rw [hRinv_mul_R, Matrix.mul_one]
      _ = 1 := hU_ortho_left
  -- Key spectral inequality: lam k * lam m < 2 * A for all k ≠ m
  have hlam_prod : ∀ k m : ι, k ≠ m → lam k * lam m < 2 * A := by
    intro k m hkm
    let wk : ι → ℝ := fun i => W i k
    let wm : ι → ℝ := fun i => W i m
    let X : ι → ι → ℝ := fun i j => wk i * wm j
    have hCwk : ∀ i, ∑ r, C i r * wk r = lam k * wk i := by
      intro i
      have h := congrFun (congrFun hC_W i) k
      rw [Matrix.mul_apply, Matrix.mul_diagonal] at h
      dsimp [wk]; linarith
    have hCwm : ∀ j, ∑ s, C j s * wm s = lam m * wm j := by
      intro j
      have h := congrFun (congrFun hC_W j) m
      rw [Matrix.mul_apply, Matrix.mul_diagonal] at h
      dsimp [wm]; linarith
    have hX_ne : ∃ i j, skewExteriorCoordinate X i j ≠ 0 := by
      apply Classical.byContradiction
      intro hzero
      push_neg at hzero
      have hwk_ne : ∃ i₀, wk i₀ ≠ 0 := by
        apply Classical.byContradiction
        intro hwk0
        push_neg at hwk0
        have h1 := congrFun (congrFun hWinv k) k
        rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
        have hsum0 : (∑ r, (Uᵀ * Rinv * Λinv) k r * W r k) = 0 :=
          Finset.sum_eq_zero fun r _ => by simp [wk] at hwk0; rw [hwk0 r, mul_zero]
        linarith
      obtain ⟨i₀, hi₀⟩ := hwk_ne
      let c : ℝ := wm i₀ / wk i₀
      have hprop : ∀ j, wm j = c * wk j := by
        intro j
        have hskew := hzero i₀ j
        dsimp [skewExteriorCoordinate, X] at hskew
        have heq : wk i₀ * wm j = wk j * wm i₀ := by linarith
        dsimp [c]
        field_simp [hi₀]
        linarith
      have h1 := congrFun (congrFun hWinv m) m
      have h0 := congrFun (congrFun hWinv m) k
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      rw [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hkm)] at h0
      have hlin : (∑ r, (Uᵀ * Rinv * Λinv) m r * W r m) =
          c * ∑ r, (Uᵀ * Rinv * Λinv) m r * W r k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        change (Uᵀ * Rinv * Λinv) m r * wm r = c * ((Uᵀ * Rinv * Λinv) m r * wk r)
        rw [hprop r]; ring
      rw [h1, h0, mul_zero] at hlin
      linarith
    have hHpos : 0 < exteriorGapFullContraction A d p X := hH X hX_ne
    -- Evaluate exteriorGapFullContraction A d p X = 2 * (2A - lam k * lam m) * ∑ i j, X_skew(i,j)^2
    have hX_mass_pos : 0 < ∑ i, ∑ j, (skewExteriorCoordinate X i j) ^ 2 := by
      obtain ⟨i₀, j₀, hij₀⟩ := hX_ne
      have hge : (skewExteriorCoordinate X i₀ j₀) ^ 2 ≤ ∑ i, ∑ j, (skewExteriorCoordinate X i j) ^ 2 := by
        have h1 : (skewExteriorCoordinate X i₀ j₀) ^ 2 ≤ ∑ j, (skewExteriorCoordinate X i₀ j) ^ 2 :=
          Finset.single_le_sum (fun j _ => sq_nonneg _) (Finset.mem_univ j₀)
        have h2 : (∑ j, (skewExteriorCoordinate X i₀ j) ^ 2) ≤ ∑ i, ∑ j, (skewExteriorCoordinate X i j) ^ 2 :=
          Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i₀)
        exact le_trans h1 h2
      have hpos0 : 0 < (skewExteriorCoordinate X i₀ j₀) ^ 2 := sq_pos_of_ne_zero hij₀
      linarith
    have hC_skew : ∀ i j,
        (∑ r, ∑ s, (C i r * C j s - C i s * C j r) * skewExteriorCoordinate X r s) =
          2 * (lam k * lam m) * skewExteriorCoordinate X i j := by
      intro i j
      have h1 : (∑ r, ∑ s, C i r * C j s * skewExteriorCoordinate X r s) =
          lam k * lam m * skewExteriorCoordinate X i j := by
        dsimp [skewExteriorCoordinate, X]
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have ha : (∑ r, ∑ s, C i r * C j s * (wk r * wm s)) =
            (∑ r, C i r * wk r) * (∑ s, C j s * wm s) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
        have hb : (∑ r, ∑ s, C i r * C j s * (wk s * wm r)) =
            (∑ r, C i r * wm r) * (∑ s, C j s * wk s) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [ha, hb, hCwk i, hCwm j, hCwm i, hCwk j]; ring
      have h2 : (∑ r, ∑ s, C i s * C j r * skewExteriorCoordinate X r s) =
          -(lam k * lam m * skewExteriorCoordinate X i j) := by
        rw [Finset.sum_comm]
        have hswap : ∀ s r, C i s * C j r * skewExteriorCoordinate X r s =
            -(C i s * C j r * skewExteriorCoordinate X s r) := by
          intro s r; rw [skewExteriorCoordinate_swap]; ring
        simp_rw [hswap, Finset.sum_neg_distrib]
        rw [h1]
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      rw [h1, h2]; ring
    have hI_skew : ∀ i j,
        (∑ r, ∑ s, (kroneckerDelta i r * kroneckerDelta j s - kroneckerDelta i s * kroneckerDelta j r) *
          skewExteriorCoordinate X r s) = 2 * skewExteriorCoordinate X i j := by
      intro i j
      simp_rw [sub_mul, Finset.sum_sub_distrib]
      have h1 : (∑ r, ∑ s, kroneckerDelta i r * kroneckerDelta j s * skewExteriorCoordinate X r s) =
          skewExteriorCoordinate X i j := by
        simp [kroneckerDelta]
      have h2 : (∑ r, ∑ s, kroneckerDelta i s * kroneckerDelta j r * skewExteriorCoordinate X r s) =
          skewExteriorCoordinate X j i := by
        simp [kroneckerDelta]
      rw [h1, h2, skewExteriorCoordinate_swap]; ring
    have heval : exteriorGapFullContraction A d p X =
        2 * (2 * A - lam k * lam m) * ∑ i, ∑ j, (skewExteriorCoordinate X i j) ^ 2 := by
      unfold exteriorGapFullContraction exteriorGapEntry compoundTwoEntry
      have hinner : ∀ i j,
          (∑ r, ∑ s, skewExteriorCoordinate X i j *
            (2 * A * (kroneckerDelta i r * kroneckerDelta j s - kroneckerDelta i s * kroneckerDelta j r) -
              (C i r * C j s - C i s * C j r)) * skewExteriorCoordinate X r s) =
          2 * (2 * A - lam k * lam m) * (skewExteriorCoordinate X i j) ^ 2 := by
        intro i j
        have hpull : (∑ r, ∑ s, skewExteriorCoordinate X i j *
            (2 * A * (kroneckerDelta i r * kroneckerDelta j s - kroneckerDelta i s * kroneckerDelta j r) -
              (C i r * C j s - C i s * C j r)) * skewExteriorCoordinate X r s) =
            skewExteriorCoordinate X i j *
              (2 * A * (∑ r, ∑ s, (kroneckerDelta i r * kroneckerDelta j s - kroneckerDelta i s * kroneckerDelta j r) *
                skewExteriorCoordinate X r s) -
              (∑ r, ∑ s, (C i r * C j s - C i s * C j r) * skewExteriorCoordinate X r s)) := by
          rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hpull, hI_skew i j, hC_skew i j]; ring
      change (∑ i, ∑ j, ∑ r, ∑ s, skewExteriorCoordinate X i j *
        (2 * A * (kroneckerDelta i r * kroneckerDelta j s - kroneckerDelta i s * kroneckerDelta j r) -
          (C i r * C j s - C i s * C j r)) * skewExteriorCoordinate X r s) = _
      simp_rw [hinner, ← Finset.mul_sum]
    rw [heval] at hHpos
    nlinarith
  -- Transform v, w to orthonormalized coordinates ṽ, w̃ and eigen-coordinates a, b
  let vt : ι → ℝ := fun i => v i / u i
  let wt : ι → ℝ := fun i => w i / u i
  let a : ι → ℝ := (Uᵀ * Rinv).mulVec vt
  let b : ι → ℝ := (Uᵀ * Rinv).mulVec wt
  have hRU_a : (R * U).mulVec a = vt := by
    dsimp [a]
    rw [Matrix.mulVec_mulVec]
    have h1 : (R * U) * (Uᵀ * Rinv) = 1 := by
      calc R * U * (Uᵀ * Rinv) = R * (U * Uᵀ) * Rinv := by simp [Matrix.mul_assoc]
        _ = R * Rinv := by rw [hU_ortho_right, Matrix.mul_one]
        _ = 1 := hR_mul_Rinv
    rw [h1, Matrix.one_mulVec]
  have hRU_b : (R * U).mulVec b = wt := by
    dsimp [b]
    rw [Matrix.mulVec_mulVec]
    have h1 : (R * U) * (Uᵀ * Rinv) = 1 := by
      calc R * U * (Uᵀ * Rinv) = R * (U * Uᵀ) * Rinv := by simp [Matrix.mul_assoc]
        _ = R * Rinv := by rw [hU_ortho_right, Matrix.mul_one]
        _ = 1 := hR_mul_Rinv
    rw [h1, Matrix.one_mulVec]
  have hG_pair : ∀ x y : ι → ℝ,
      dirichletMetricPairing alpha x y =
        (fun i => x i / u i) ⬝ᵥ G.mulVec (fun j => y j / u j) := by
    intro x y
    unfold dirichletMetricPairing dirichletMetricMatrix
    simp only [dotProduct, Matrix.mulVec, G, lorentzianGramEntry, Matrix.of_apply, ← hF_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hui : u i ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hfCoord i))
    have huj : u j ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hfCoord j))
    have hsqi : u i ^ 2 = fSeriesModel (alpha i) := Real.sq_sqrt (le_of_lt (hfCoord i))
    by_cases hij : i = j
    · subst hij
      simp only [kroneckerDelta, ↓reduceIte]
      field_simp [hui, ne_of_gt hF, ne_of_gt (hfCoord i)]
      have hsqi' : fSeriesModel (alpha i) = u i ^ 2 := hsqi.symm
      dsimp only [F, S]; rw [hsqi']; ring
    · simp only [kroneckerDelta, hij, ↓reduceIte]
      field_simp [hui, huj, ne_of_gt hF]
      ring
  have hB_pair : ∀ x y : ι → ℝ,
      (∑ i, ∑ j, dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha A i j * x i * y j) =
        -((fun i => x i / u i) ⬝ᵥ B0.mulVec (fun j => y j / u j)) / (2 * Real.sqrt A) := by
    intro x y
    simp only [dotProduct, Matrix.mulVec, B0, lorentzianSecondFundamentalEntry,
      dirichletGraphSecondForm, dirichletLorentzianSecondFormEntry, Matrix.of_apply]
    rw [← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hui : u i ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hfCoord i))
    have huj : u j ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (hfCoord j))
    have hsqi : u i ^ 2 = fSeriesModel (alpha i) := Real.sq_sqrt (le_of_lt (hfCoord i))
    have h2A : 2 * Real.sqrt A ≠ 0 := ne_of_gt (by positivity)
    by_cases hij : i = j
    · subst hij
      simp only [kroneckerDelta, ↓reduceIte, d, ds, F, S]
      field_simp [hui, ne_of_gt hF, ne_of_gt (hfCoord i), h2A]
      have hsqi' : fSeriesModel (alpha i) = u i ^ 2 := hsqi.symm
      rw [hsqi']; ring
    · simp only [kroneckerDelta, hij, ↓reduceIte, d, ds, F, S]
      field_simp [hui, huj, ne_of_gt hF, h2A]
      ring
  -- Express G and B0 pairings in the eigenbasis (a, b)
  have hsymR : Rᵀ = R := by
    ext i j; simp [R, kroneckerDelta_comm, mul_comm, mul_left_comm, mul_assoc]
  have hG_ab : ∀ (c1 c2 : ι → ℝ),
      ((R * U).mulVec c1) ⬝ᵥ G.mulVec ((R * U).mulVec c2) = ∑ k, c1 k * c2 k := by
    intro c1 c2
    have h1 : ((R * U).mulVec c1) ⬝ᵥ G.mulVec ((R * U).mulVec c2) =
        c1 ⬝ᵥ ((R * U)ᵀ * G * (R * U)).mulVec c2 := by
      calc ((R * U).mulVec c1) ⬝ᵥ G.mulVec ((R * U).mulVec c2)
          = (G.mulVec ((R * U).mulVec c2)) ⬝ᵥ ((R * U).mulVec c1) := dotProduct_comm _ _
        _ = ((G.mulVec ((R * U).mulVec c2)) ᵥ* (R * U)) ⬝ᵥ c1 := Matrix.dotProduct_mulVec _ _ _
        _ = ((R * U)ᵀ.mulVec (G.mulVec ((R * U).mulVec c2))) ⬝ᵥ c1 := by rw [← Matrix.mulVec_transpose]
        _ = c1 ⬝ᵥ ((R * U)ᵀ.mulVec (G.mulVec ((R * U).mulVec c2))) := dotProduct_comm _ _
        _ = c1 ⬝ᵥ ((R * U)ᵀ * G * (R * U)).mulVec c2 := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hM : (R * U)ᵀ * G * (R * U) = 1 := by
      calc (R * U)ᵀ * G * (R * U) = Uᵀ * Rᵀ * G * R * U := by rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
        _ = Uᵀ * (R * G * R) * U := by rw [hsymR]; simp [Matrix.mul_assoc]
        _ = Uᵀ * U := by rw [hRGR, Matrix.mul_one]
        _ = 1 := hU_ortho_left
    rw [h1, hM, Matrix.one_mulVec]; rfl
  have hB0_ab : ∀ (c1 c2 : ι → ℝ),
      ((R * U).mulVec c1) ⬝ᵥ B0.mulVec ((R * U).mulVec c2) = ∑ k, lam k * c1 k * c2 k := by
    intro c1 c2
    have h1 : ((R * U).mulVec c1) ⬝ᵥ B0.mulVec ((R * U).mulVec c2) =
        c1 ⬝ᵥ ((R * U)ᵀ * B0 * (R * U)).mulVec c2 := by
      calc ((R * U).mulVec c1) ⬝ᵥ B0.mulVec ((R * U).mulVec c2)
          = (B0.mulVec ((R * U).mulVec c2)) ⬝ᵥ ((R * U).mulVec c1) := dotProduct_comm _ _
        _ = ((B0.mulVec ((R * U).mulVec c2)) ᵥ* (R * U)) ⬝ᵥ c1 := Matrix.dotProduct_mulVec _ _ _
        _ = ((R * U)ᵀ.mulVec (B0.mulVec ((R * U).mulVec c2))) ⬝ᵥ c1 := by rw [← Matrix.mulVec_transpose]
        _ = c1 ⬝ᵥ ((R * U)ᵀ.mulVec (B0.mulVec ((R * U).mulVec c2))) := dotProduct_comm _ _
        _ = c1 ⬝ᵥ ((R * U)ᵀ * B0 * (R * U)).mulVec c2 := by simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hM : (R * U)ᵀ * B0 * (R * U) = Matrix.diagonal lam := by
      calc (R * U)ᵀ * B0 * (R * U) = Uᵀ * Rᵀ * B0 * R * U := by rw [Matrix.transpose_mul]; simp [Matrix.mul_assoc]
        _ = Uᵀ * (Smat * U) := by rw [hsymR]; simp [Smat, Matrix.mul_assoc]
        _ = Uᵀ * (U * Matrix.diagonal lam) := by rw [hSmat_U]
        _ = (Uᵀ * U) * Matrix.diagonal lam := (Matrix.mul_assoc _ _ _).symm
        _ = Matrix.diagonal lam := by rw [hU_ortho_left, Matrix.one_mul]
    rw [h1, hM]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun k _ => by ring
  -- Lagrange identity for G-area and B0-area
  have hG_vv : dirichletMetricPairing alpha v v = ∑ k, a k * a k := by
    rw [hG_pair v v]; change vt ⬝ᵥ G.mulVec vt = _; rw [← hRU_a, hG_ab]
  have hG_ww : dirichletMetricPairing alpha w w = ∑ k, b k * b k := by
    rw [hG_pair w w]; change wt ⬝ᵥ G.mulVec wt = _; rw [← hRU_b, hG_ab]
  have hG_vw : dirichletMetricPairing alpha v w = ∑ k, a k * b k := by
    rw [hG_pair v w]; change vt ⬝ᵥ G.mulVec wt = _; rw [← hRU_a, ← hRU_b, hG_ab]
  have hArea_lagrange : 2 * dirichletBivectorAreaSq alpha v w =
      ∑ k, ∑ m, (a k * b m - a m * b k) ^ 2 := by
    unfold dirichletBivectorAreaSq
    rw [hG_vv, hG_ww, hG_vw]
    have hexp : ∀ k m, (a k * b m - a m * b k) ^ 2 =
        (a k * a k) * (b m * b m) + (a m * a m) * (b k * b k) - 2 * (a k * b k) * (a m * b m) :=
      fun k m => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ k, ∑ m, (a k * a k) * (b m * b m)) = (∑ k, a k * a k) * (∑ m, b m * b m) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    have hs2 : (∑ k, ∑ m, (a m * a m) * (b k * b k)) = (∑ k, a k * a k) * (∑ m, b m * b m) := by
      rw [Finset.sum_comm]; exact hs1
    have hs3 : (∑ k, ∑ m, 2 * (a k * b k) * (a m * b m)) = 2 * (∑ k, a k * b k) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hs1, hs2, hs3]; ring
  have hB_vv : (∑ i, ∑ j, dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha A i j * v i * v j) =
      -(∑ k, lam k * a k * a k) / (2 * Real.sqrt A) := by
    rw [hB_pair v v]; change -(vt ⬝ᵥ B0.mulVec vt) / _ = _; rw [← hRU_a, hB0_ab]
  have hB_ww : (∑ i, ∑ j, dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha A i j * w i * w j) =
      -(∑ k, lam k * b k * b k) / (2 * Real.sqrt A) := by
    rw [hB_pair w w]; change -(wt ⬝ᵥ B0.mulVec wt) / _ = _; rw [← hRU_b, hB0_ab]
  have hB_vw : (∑ i, ∑ j, dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha A i j * v i * w j) =
      -(∑ k, lam k * a k * b k) / (2 * Real.sqrt A) := by
    rw [hB_pair v w]; change -(vt ⬝ᵥ B0.mulVec wt) / _ = _; rw [← hRU_a, ← hRU_b, hB0_ab]
  have hQuad_lagrange : -8 * A * dirichletCurvatureQuad hcard alpha halpha v w =
      ∑ k, ∑ m, (lam k * lam m) * (a k * b m - a m * b k) ^ 2 := by
    rw [dirichletCurvatureQuad_eq_secondForm_minor hcard alpha halpha v w]
    change -8 * A * ((∑ i, ∑ k, dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha A i k * v i * w k) ^ 2 -
      (∑ i, ∑ l, dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha A i l * v i * v l) *
      (∑ j, ∑ k, dirichletGraphSecondForm fSeriesModel phiSeriesModel alpha A j k * w j * w k)) = _
    rw [hB_vw, hB_vv, hB_ww]
    have hsqA : Real.sqrt A ^ 2 = A := Real.sq_sqrt (le_of_lt hA)
    have hLHS : -8 * A * ((-(∑ k, lam k * a k * b k) / (2 * Real.sqrt A)) ^ 2 -
        -(∑ k, lam k * a k * a k) / (2 * Real.sqrt A) * (-(∑ k, lam k * b k * b k) / (2 * Real.sqrt A))) =
        2 * ((∑ k, lam k * a k * a k) * (∑ k, lam k * b k * b k) - (∑ k, lam k * a k * b k) ^ 2) := by
      have hA_ne : A ≠ 0 := ne_of_gt hA
      have hrA : Real.sqrt A ≠ 0 := ne_of_gt hrootA
      calc -8 * A * ((-(∑ k, lam k * a k * b k) / (2 * Real.sqrt A)) ^ 2 -
            -(∑ k, lam k * a k * a k) / (2 * Real.sqrt A) * (-(∑ k, lam k * b k * b k) / (2 * Real.sqrt A)))
          = (2 * ((∑ k, lam k * a k * a k) * (∑ k, lam k * b k * b k) - (∑ k, lam k * a k * b k) ^ 2)) *
              (A / Real.sqrt A ^ 2) := by
            field_simp [hrA]
            have h4 : Real.sqrt A ^ 4 = A * Real.sqrt A ^ 2 := by
              calc Real.sqrt A ^ 4 = Real.sqrt A ^ 2 * Real.sqrt A ^ 2 := by ring
                _ = A * Real.sqrt A ^ 2 := by rw [hsqA]
            rw [h4]; ring
        _ = 2 * ((∑ k, lam k * a k * a k) * (∑ k, lam k * b k * b k) - (∑ k, lam k * a k * b k) ^ 2) := by
            rw [hsqA, div_self hA_ne, mul_one]
    rw [hLHS]
    have hexp : ∀ k m, (lam k * lam m) * (a k * b m - a m * b k) ^ 2 =
        (lam k * a k * a k) * (lam m * b m * b m) + (lam m * a m * a m) * (lam k * b k * b k) -
          2 * (lam k * a k * b k) * (lam m * a m * b m) := fun k m => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hs1 : (∑ k, ∑ m, (lam k * a k * a k) * (lam m * b m * b m)) =
        (∑ k, lam k * a k * a k) * (∑ m, lam m * b m * b m) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
    have hs2 : (∑ k, ∑ m, (lam m * a m * a m) * (lam k * b k * b k)) =
        (∑ k, lam k * a k * a k) * (∑ m, lam m * b m * b m) := by
      rw [Finset.sum_comm]; exact hs1
    have hs3 : (∑ k, ∑ m, 2 * (lam k * a k * b k) * (lam m * a m * b m)) =
        2 * (∑ k, lam k * a k * b k) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hs1, hs2, hs3]; ring
  -- Conclude 4A * area + 8A * quad > 0, hence quad / area > -1/2
  have hsum_pos : 0 < ∑ k, ∑ m, (2 * A - lam k * lam m) * (a k * b m - a m * b k) ^ 2 := by
    have hne : ∃ k m, a k * b m - a m * b k ≠ 0 := by
      apply Classical.byContradiction
      intro h0
      push_neg at h0
      have hzero : (∑ k, ∑ m, (a k * b m - a m * b k) ^ 2) = 0 :=
        Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun m _ => by rw [h0 k m]; ring
      linarith
    obtain ⟨k₀, m₀, hkm₀⟩ := hne
    have hk₀m₀ : k₀ ≠ m₀ := by
      intro heq; subst heq; exact hkm₀ (by ring)
    have hnonneg : ∀ k m, 0 ≤ (2 * A - lam k * lam m) * (a k * b m - a m * b k) ^ 2 := by
      intro k m
      by_cases hkm : k = m
      · subst hkm; simp
      · exact mul_nonneg (le_of_lt (sub_pos.mpr (hlam_prod k m hkm))) (sq_nonneg _)
    have hterm_pos : 0 < (2 * A - lam k₀ * lam m₀) * (a k₀ * b m₀ - a m₀ * b k₀) ^ 2 :=
      mul_pos (sub_pos.mpr (hlam_prod k₀ m₀ hk₀m₀)) (sq_pos_of_ne_zero hkm₀)
    have hle1 : (2 * A - lam k₀ * lam m₀) * (a k₀ * b m₀ - a m₀ * b k₀) ^ 2 ≤
        ∑ m, (2 * A - lam k₀ * lam m) * (a k₀ * b m - a m * b k₀) ^ 2 :=
      Finset.single_le_sum (fun m _ => hnonneg k₀ m) (Finset.mem_univ m₀)
    have hle2 : (∑ m, (2 * A - lam k₀ * lam m) * (a k₀ * b m - a m * b k₀) ^ 2) ≤
        ∑ k, ∑ m, (2 * A - lam k * lam m) * (a k * b m - a m * b k) ^ 2 :=
      Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun m _ => hnonneg k m) (Finset.mem_univ k₀)
    linarith
  have hdiff : 4 * A * dirichletBivectorAreaSq alpha v w +
      8 * A * dirichletCurvatureQuad hcard alpha halpha v w =
      ∑ k, ∑ m, (2 * A - lam k * lam m) * (a k * b m - a m * b k) ^ 2 := by
    have h1 : (∑ k, ∑ m, (2 * A - lam k * lam m) * (a k * b m - a m * b k) ^ 2) =
        2 * A * (∑ k, ∑ m, (a k * b m - a m * b k) ^ 2) -
        ∑ k, ∑ m, (lam k * lam m) * (a k * b m - a m * b k) ^ 2 := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [h1, ← hArea_lagrange, ← hQuad_lagrange]; ring
  have hmain : -(1 : ℝ) / 2 * dirichletBivectorAreaSq alpha v w <
      dirichletCurvatureQuad hcard alpha halpha v w := by nlinarith
  unfold dirichletSectionalCurvature
  exact (lt_div_iff₀ harea).mpr hmain

/-! ### Part 4: Unconditional Large-Defect Theorem (`A ≥ 1/2`) -/

/-- Unconditional all-dimensional Dirichlet sectional curvature lower bound `K > -1/2`
whenever `A = f(∑ αᵢ) - ∑ f(αᵢ) ≥ 1/2`. -/
theorem dirichlet_sectional_curvature_gt_neg_half_of_ge_half
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (alpha : ι → ℝ) (halpha : ∀ i, 0 < alpha i)
    (hAge : (1 : ℝ) / 2 ≤ dirichletDefect alpha)
    (v w : ι → ℝ) (harea : 0 < dirichletBivectorAreaSq alpha v w) :
    dirichletSectionalCurvature hcard alpha halpha v w > -(1 : ℝ) / 2 := by
  apply dirichlet_sectional_curvature_gt_neg_half_of_exterior_gap_pos hcard alpha halpha _ v w harea
  intro x hx
  obtain ⟨i₀, j₀, hij₀⟩ := hx
  have hA : 0 < dirichletDefect alpha := dirichletDefect_pos hcard alpha halpha
  have hd_pos : ∀ i, 0 < phiSeriesModel (alpha i) := fun i => phiSeriesModel_pos (halpha i)
  have hdiag : ∀ i j, 0 < 2 * dirichletDefect alpha - phiSeriesModel (alpha i) * phiSeriesModel (alpha j) := by
    intro i j
    have hlt := product_lt_one_of_pos_lt_one
      (hd_pos i) (phiSeriesModel_lt_one (halpha i))
      (hd_pos j) (phiSeriesModel_lt_one (halpha j))
    linarith
  exact exterior_gap_full_contraction_pos_of_positive_skew_pair
    hA (fun i => phiSeriesModel (alpha i)) _ x
    (fun i => le_of_lt (hd_pos i))
    (fun i j => le_of_lt (hdiag i j))
    i₀ j₀ (hdiag i₀ j₀) hij₀

/-! ### Part 5: Master All-Dimensional Theorem from the Two Remaining Scalar Bounds -/

/-- Second tail-transfer inequality (`A₀ * φ(a) * φ(s) * f(t) < E² * (2 A - φ(a) * φ(c))`),
proved directly from `auxiliaryIOnSeriesModel_positive_all` and `hTwoFifths`. -/
theorem second_tail_transfer_of_two_fifths
    {a b c t q : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (hba : b ≤ a) (hct : c ≤ t) (htb : t < b)
    (hq : q ≤ fSeriesModel t)
    (hActive : 2 * (fSeriesModel (a + b + t) - fSeriesModel a - fSeriesModel b - q) <
      phiSeriesModel a * phiSeriesModel b)
    (hTwoFifths : ∀ x y : ℝ, 0 < x → 0 < y →
      (2 / 5 : ℝ) * phiSeriesModel x * phiSeriesModel y < additiveIncrement fSeriesModel x y) :
    let A0 := additiveIncrement fSeriesModel a b
    let A := fSeriesModel (a + b + t) - fSeriesModel a - fSeriesModel b - q
    let E := A - A0
    A0 * (phiSeriesModel a * phiSeriesModel (a + b + t) * fSeriesModel t) <
      E ^ 2 * (2 * A - phiSeriesModel a * phiSeriesModel c) ∧
    A0 * (phiSeriesModel b * phiSeriesModel (a + b + t) * fSeriesModel t) <
      E ^ 2 * (2 * A - phiSeriesModel b * phiSeriesModel c) := by
  dsimp only
  let u : ℝ := a + b
  let s : ℝ := u + t
  let A0 : ℝ := additiveIncrement fSeriesModel a b
  let A : ℝ := fSeriesModel s - fSeriesModel a - fSeriesModel b - q
  let E : ℝ := A - A0
  let E0 : ℝ := additiveIncrement fSeriesModel u t
  have hu : 0 < u := add_pos ha hb
  have hs : 0 < s := add_pos hu ht
  have hA0_pos : 0 < A0 := fSeriesModel_superadditive ha hb
  have hE0_pos : 0 < E0 := fSeriesModel_superadditive hu ht
  have hE_ge_E0 : E0 ≤ E := by
    dsimp [E, E0, A, A0, u, s, additiveIncrement]
    linarith
  have hE_pos : 0 < E := lt_of_lt_of_le hE0_pos hE_ge_E0
  have hA0_lb : (2 / 5 : ℝ) * phiSeriesModel a * phiSeriesModel b < A0 := hTwoFifths a b ha hb
  have hE_ub : E < (1 / 10 : ℝ) * phiSeriesModel a * phiSeriesModel b := by
    have hAeq : A = A0 + E := by dsimp [E]; ring
    have hAct : 2 * A < phiSeriesModel a * phiSeriesModel b := hActive
    linarith
  have hE0_ge_at : additiveIncrement fSeriesModel a t ≤ E0 :=
    additiveIncrement_mono_left ha (by dsimp [u]; linarith : a ≤ u) ht
  have hE0_lb : (2 / 5 : ℝ) * phiSeriesModel a * phiSeriesModel t < E0 :=
    lt_of_lt_of_le (hTwoFifths a t ha ht) hE0_ge_at
  have hphia : 0 < phiSeriesModel a := phiSeriesModel_pos ha
  have hphib : 0 < phiSeriesModel b := phiSeriesModel_pos hb
  have hphis : 0 < phiSeriesModel s := phiSeriesModel_pos hs
  have hphit_lt : phiSeriesModel t < (1 / 4 : ℝ) * phiSeriesModel b := by
    have hlt : (2 / 5 : ℝ) * phiSeriesModel a * phiSeriesModel t < (1 / 10 : ℝ) * phiSeriesModel a * phiSeriesModel b := lt_trans (lt_of_lt_of_le hE0_lb hE_ge_E0) hE_ub
    nlinarith
  have hphib_le_s : phiSeriesModel b ≤ phiSeriesModel s :=
    phiSeriesModel_le_of_le_positive hb hs (by dsimp [s, u]; linarith)
  have hphi_gap : (3 / 4 : ℝ) * phiSeriesModel s < phiSeriesModel s - phiSeriesModel t := by
    linarith
  have hA0_ge_at : additiveIncrement fSeriesModel a t ≤ A0 :=
    additiveIncrement_mono_right ha ht (le_of_lt htb)
  have hD0_lb : (3 / 2 : ℝ) * A0 < 2 * A0 + 2 * E0 - phiSeriesModel a * phiSeriesModel t := by
    have h5 : (2 : ℝ) * phiSeriesModel a * phiSeriesModel t < 5 * additiveIncrement fSeriesModel a t := by
      have := hTwoFifths a t ha ht; linarith
    linarith
  have hD0_pos : 0 < 2 * A0 + 2 * E0 - phiSeriesModel a * phiSeriesModel t := by linarith
  have hI_ut := auxiliaryIOnSeriesModel_positive_all u t hu ht
  unfold auxiliaryIOnSeriesModel reciprocalTrigammaAuxiliaryI at hI_ut
  have hE0_sq : phiSeriesModel u * fSeriesModel t * (phiSeriesModel s - phiSeriesModel t) < E0 ^ 2 := by
    change 0 < E0 ^ 2 - phiSeriesModel u * fSeriesModel t * (phiSeriesModel s - phiSeriesModel t) at hI_ut
    linarith
  have hft : 0 < fSeriesModel t := fSeriesModel_pos ht
  have hphia_le_u : phiSeriesModel a ≤ phiSeriesModel u :=
    phiSeriesModel_le_of_le_positive ha hu (by dsimp [u]; linarith)
  have hphic_le_t : phiSeriesModel c ≤ phiSeriesModel t :=
    phiSeriesModel_le_of_le_positive hc ht hct
  have hE_mono_a : E0 ^ 2 * (2 * A0 + 2 * E0 - phiSeriesModel a * phiSeriesModel t) ≤
      E ^ 2 * (2 * A - phiSeriesModel a * phiSeriesModel c) := by
    have hAeq : A = A0 + E := by dsimp [E]; ring
    have h1 : 2 * A0 + 2 * E - phiSeriesModel a * phiSeriesModel t ≤
        2 * A - phiSeriesModel a * phiSeriesModel c := by
      rw [hAeq]; nlinarith
    have h2 : E0 ^ 2 * (2 * A0 + 2 * E0 - phiSeriesModel a * phiSeriesModel t) ≤
        E ^ 2 * (2 * A0 + 2 * E - phiSeriesModel a * phiSeriesModel t) := by
      have hdiff : E ^ 2 * (2 * A0 + 2 * E - phiSeriesModel a * phiSeriesModel t) -
          E0 ^ 2 * (2 * A0 + 2 * E0 - phiSeriesModel a * phiSeriesModel t) =
          (E - E0) * ((E + E0) * (2 * A0 + 2 * E0 - phiSeriesModel a * phiSeriesModel t) + 2 * E ^ 2) := by
        ring
      have hnn : 0 ≤ (E - E0) * ((E + E0) * (2 * A0 + 2 * E0 - phiSeriesModel a * phiSeriesModel t) + 2 * E ^ 2) :=
        mul_nonneg (sub_nonneg.mpr hE_ge_E0) (by nlinarith)
      linarith
    have h3 : E ^ 2 * (2 * A0 + 2 * E - phiSeriesModel a * phiSeriesModel t) ≤
        E ^ 2 * (2 * A - phiSeriesModel a * phiSeriesModel c) :=
      mul_le_mul_of_nonneg_left h1 (sq_nonneg E)
    exact le_trans h2 h3
  have hpart1 : A0 * (phiSeriesModel a * phiSeriesModel s * fSeriesModel t) <
      E ^ 2 * (2 * A - phiSeriesModel a * phiSeriesModel c) := by
    have h1 : phiSeriesModel a * fSeriesModel t * ((3 / 4 : ℝ) * phiSeriesModel s) < E0 ^ 2 := by
      have hstep1 : phiSeriesModel a * fSeriesModel t * ((3 / 4 : ℝ) * phiSeriesModel s) <
          phiSeriesModel a * fSeriesModel t * (phiSeriesModel s - phiSeriesModel t) :=
        mul_lt_mul_of_pos_left hphi_gap (mul_pos hphia hft)
      have hstep2 : phiSeriesModel a * fSeriesModel t * (phiSeriesModel s - phiSeriesModel t) ≤
          phiSeriesModel u * fSeriesModel t * (phiSeriesModel s - phiSeriesModel t) := by
        have hgap_nn : 0 ≤ phiSeriesModel s - phiSeriesModel t := by linarith
        have hft_gap : 0 ≤ fSeriesModel t * (phiSeriesModel s - phiSeriesModel t) := mul_nonneg (le_of_lt hft) hgap_nn
        have hmul := mul_le_mul_of_nonneg_right hphia_le_u hft_gap
        linarith
      linarith
    have h2 : (9 / 8 : ℝ) * (A0 * (phiSeriesModel a * phiSeriesModel s * fSeriesModel t)) <
        E0 ^ 2 * (2 * A0 + 2 * E0 - phiSeriesModel a * phiSeriesModel t) := by
      have hmul := mul_lt_mul'' h1 hD0_lb (by positivity) (by positivity)
      nlinarith
    have hpos_lhs : 0 < A0 * (phiSeriesModel a * phiSeriesModel s * fSeriesModel t) := by positivity
    linarith
  have hpart2 : A0 * (phiSeriesModel b * phiSeriesModel s * fSeriesModel t) <
      E ^ 2 * (2 * A - phiSeriesModel b * phiSeriesModel c) := by
    have hphib_le_a : phiSeriesModel b ≤ phiSeriesModel a :=
      phiSeriesModel_le_of_le_positive hb ha hba
    have hlhs : A0 * (phiSeriesModel b * phiSeriesModel s * fSeriesModel t) ≤
        A0 * (phiSeriesModel a * phiSeriesModel s * fSeriesModel t) := by
      have : 0 ≤ A0 * (phiSeriesModel s * fSeriesModel t) := by positivity
      nlinarith
    have hrhs : E ^ 2 * (2 * A - phiSeriesModel a * phiSeriesModel c) ≤
        E ^ 2 * (2 * A - phiSeriesModel b * phiSeriesModel c) := by
      have hphic : 0 ≤ phiSeriesModel c := le_of_lt (phiSeriesModel_pos hc)
      have hdiff : phiSeriesModel b * phiSeriesModel c ≤ phiSeriesModel a * phiSeriesModel c :=
        mul_le_mul_of_nonneg_right hphib_le_a hphic
      nlinarith [sq_nonneg E]
    exact lt_of_le_of_lt hlhs (lt_of_lt_of_le hpart1 hrhs)
  exact ⟨hpart1, hpart2⟩


/-- Algebraic decomposition of `exteriorGapFullContraction A d p x / 4` into
`exteriorPairSchurForm` for any two distinct indices `i₁ ≠ i₂` and tail `s = (univ.erase i₁).erase i₂`. -/
theorem exteriorGapFullContraction_div_four_eq_schurForm
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : ℝ} (hA : A ≠ 0) (d p : ι → ℝ) (x : ι → ι → ℝ)
    {i₁ i₂ : ι} (h12 : i₁ ≠ i₂) :
    let s : Finset ι := (Finset.univ.erase i₁).erase i₂
    let X : ι → ι → ℝ := skewExteriorCoordinate x
    let R : ℝ :=
      (1 / 2 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, (2 * A - d i * d j) * X i j ^ 2) +
        (1 / A) * (∑ i ∈ s, d i * (∑ j, p j * X i j) ^ 2)
    exteriorGapFullContraction A d p x =
      4 * exteriorPairSchurForm s A (d i₁) (d i₂) (p i₁) (p i₂) (X i₁ i₂)
        d p (fun j => X i₁ j) (fun j => -X i₂ j) R := by
  dsimp only
  let s : Finset ι := (Finset.univ.erase i₁).erase i₂
  let X : ι → ι → ℝ := skewExteriorCoordinate x
  have hi₂_mem : i₂ ∈ Finset.univ.erase i₁ := Finset.mem_erase.mpr ⟨Ne.symm h12, Finset.mem_univ i₂⟩
  have hsplit_univ : ∀ f : ι → ℝ, ∑ i, f i = f i₁ + f i₂ + ∑ i ∈ s, f i := by
    intro f
    have h1 := (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₁)).symm
    have h2 := (Finset.add_sum_erase (Finset.univ.erase i₁) f hi₂_mem).symm
    rw [h1, h2]; ring
  rw [exterior_gap_full_contraction_identity hA d p x]
  unfold exteriorGapFullDiagonalMass exteriorGapFullRowSquareMass
    exteriorPairSchurForm exteriorTailMass exteriorTailWeight exteriorTailLinear
  -- Split diagonal mass
  have hdiag_split :
      (∑ i, ∑ j, (2 * A - d i * d j) * X i j ^ 2) =
        2 * (2 * A - d i₁ * d i₂) * X i₁ i₂ ^ 2 +
        2 * (∑ j ∈ s, (2 * A - d i₁ * d j) * X i₁ j ^ 2) +
        2 * (∑ j ∈ s, (2 * A - d i₂ * d j) * (-X i₂ j) ^ 2) +
        (∑ i ∈ s, ∑ j ∈ s, (2 * A - d i * d j) * X i j ^ 2) := by
    rw [hsplit_univ (fun i => ∑ j, (2 * A - d i * d j) * X i j ^ 2)]
    rw [hsplit_univ (fun j => (2 * A - d i₁ * d j) * X i₁ j ^ 2)]
    rw [hsplit_univ (fun j => (2 * A - d i₂ * d j) * X i₂ j ^ 2)]
    have htail_j : (∑ i ∈ s, ∑ j, (2 * A - d i * d j) * X i j ^ 2) =
        (∑ i ∈ s, (2 * A - d i * d i₁) * X i i₁ ^ 2) +
        (∑ i ∈ s, (2 * A - d i * d i₂) * X i i₂ ^ 2) +
        (∑ i ∈ s, ∑ j ∈ s, (2 * A - d i * d j) * X i j ^ 2) := by
      simp_rw [hsplit_univ (fun j => (2 * A - d _ * d j) * X _ j ^ 2), Finset.sum_add_distrib]
    rw [htail_j]
    have h11 : X i₁ i₁ = 0 := skewExteriorCoordinate_diag x i₁
    have h22 : X i₂ i₂ = 0 := skewExteriorCoordinate_diag x i₂
    have h21 : X i₂ i₁ = -X i₁ i₂ := skewExteriorCoordinate_swap x i₁ i₂
    have hs1 : (∑ i ∈ s, (2 * A - d i * d i₁) * X i i₁ ^ 2) =
        ∑ j ∈ s, (2 * A - d i₁ * d j) * X i₁ j ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hswap : X j i₁ = -X i₁ j := skewExteriorCoordinate_swap x i₁ j
      rw [hswap]; ring
    have hs2 : (∑ i ∈ s, (2 * A - d i * d i₂) * X i i₂ ^ 2) =
        ∑ j ∈ s, (2 * A - d i₂ * d j) * (-X i₂ j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hswap : X j i₂ = -X i₂ j := skewExteriorCoordinate_swap x i₂ j
      rw [hswap]; ring
    have hs2' : (∑ j ∈ s, (2 * A - d i₂ * d j) * X i₂ j ^ 2) =
        ∑ j ∈ s, (2 * A - d i₂ * d j) * (-X i₂ j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [h11, h22, h21, hs1, hs2, hs2']; ring
  -- Split row-square mass
  have hrow_split :
      (∑ i, d i * (∑ j, p j * X i j) ^ 2) =
        d i₁ * (p i₂ * X i₁ i₂ + ∑ j ∈ s, p j * X i₁ j) ^ 2 +
        d i₂ * (p i₁ * X i₁ i₂ + ∑ j ∈ s, p j * (-X i₂ j)) ^ 2 +
        (∑ i ∈ s, d i * (∑ j, p j * X i j) ^ 2) := by
    rw [hsplit_univ (fun i => d i * (∑ j, p j * X i j) ^ 2)]
    have hr1 : (∑ j, p j * X i₁ j) = p i₂ * X i₁ i₂ + ∑ j ∈ s, p j * X i₁ j := by
      rw [hsplit_univ (fun j => p j * X i₁ j)]
      have h11 : X i₁ i₁ = 0 := skewExteriorCoordinate_diag x i₁
      rw [h11]; ring
    have hr2 : (∑ j, p j * X i₂ j) = -(p i₁ * X i₁ i₂ + ∑ j ∈ s, p j * (-X i₂ j)) := by
      rw [hsplit_univ (fun j => p j * X i₂ j)]
      have h22 : X i₂ i₂ = 0 := skewExteriorCoordinate_diag x i₂
      have h21 : X i₂ i₁ = -X i₁ i₂ := skewExteriorCoordinate_swap x i₁ i₂
      rw [h22, h21]
      have hneg : (∑ j ∈ s, p j * (-X i₂ j)) = -(∑ j ∈ s, p j * X i₂ j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hneg]; ring
    rw [hr1, hr2]; ring
  rw [hdiag_split, hrow_split]
  ring

/-- Global strict positivity of `exteriorGapFullContraction` on all nonzero skew-symmetric
bivectors for all `n ≥ 2` and `α > 0`, assuming only `hTwoFifths` and `hBetaGap`. -/
theorem dirichlet_exterior_gap_pos_of_scalar_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (alpha : ι → ℝ) (halpha : ∀ i, 0 < alpha i)
    (hTwoFifths : ∀ x y : ℝ, 0 < x → 0 < y →
      (2 / 5 : ℝ) * phiSeriesModel x * phiSeriesModel y < additiveIncrement fSeriesModel x y)
    (hBetaGap : ∀ a b : ℝ, 0 < a → 0 < b →
      0 < BetaCurvature.betaGapNumerator
        (additiveIncrement fSeriesModel a b)
        (phiSeriesModel a) (phiSeriesModel b)
        (fSeriesModel a) (fSeriesModel b)
        (fSeriesModel (a + b)) (phiSeriesModel (a + b)))
    (x : ι → ι → ℝ) (hx : ∃ i j, skewExteriorCoordinate x i j ≠ 0) :
    0 < exteriorGapFullContraction (dirichletDefect alpha)
      (fun i => phiSeriesModel (alpha i))
      (fun i => Real.sqrt (fSeriesModel (alpha i) *
        (phiSeriesModel (∑ k, alpha k) - phiSeriesModel (alpha i)))) x := by
  let A : ℝ := dirichletDefect alpha
  let S : ℝ := ∑ k, alpha k
  let ds : ℝ := phiSeriesModel S
  let d : ι → ℝ := fun i => phiSeriesModel (alpha i)
  let p : ι → ℝ := fun i => Real.sqrt (fSeriesModel (alpha i) * (ds - d i))
  have hA : 0 < A := dirichletDefect_pos hcard alpha halpha
  have hS : 0 < S := Finset.sum_pos (fun m _ => halpha m) (Finset.card_pos.mp (by rw [Finset.card_univ]; omega))
  have hd_pos : ∀ i, 0 < d i := fun i => phiSeriesModel_pos (halpha i)
  have hdelta_pos : ∀ i, 0 < ds - d i := by
    intro i
    have hlt : alpha i < S := by
      have hne : (Finset.univ.erase i).Nonempty := by
        have : 1 ≤ (Finset.univ.erase i).card := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]; omega
        exact Finset.card_pos.mp this
      have hrest : 0 < ∑ k ∈ Finset.univ.erase i, alpha k :=
        Finset.sum_pos (fun k _ => halpha k) hne
      have hsplit : S = alpha i + ∑ k ∈ Finset.univ.erase i, alpha k :=
        (Finset.add_sum_erase Finset.univ alpha (Finset.mem_univ i)).symm
      linarith
    exact sub_pos.mpr (phiSeriesModel_strictMonoOn_positive
      (Set.mem_Ioi.mpr (halpha i)) (Set.mem_Ioi.mpr hS) hlt)
  have hp_sq : ∀ i, p i ^ 2 = fSeriesModel (alpha i) * (ds - d i) := by
    intro i
    exact Real.sq_sqrt (mul_nonneg (le_of_lt (fSeriesModel_pos (halpha i))) (le_of_lt (hdelta_pos i)))
  -- Pick top two indices i₁ ≠ i₂ maximizing α
  obtain ⟨i₁, _, hi₁_max⟩ := Finset.exists_max_image Finset.univ alpha (Finset.card_pos.mp (by rw [Finset.card_univ]; omega))
  have herase1_ne : (Finset.univ.erase i₁).Nonempty := by
    have : 1 ≤ (Finset.univ.erase i₁).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₁), Finset.card_univ]; omega
    exact Finset.card_pos.mp this
  obtain ⟨i₂, hi₂_mem, hi₂_max⟩ := Finset.exists_max_image (Finset.univ.erase i₁) alpha herase1_ne
  have h12 : i₁ ≠ i₂ := (Finset.mem_erase.mp hi₂_mem).1.symm
  let s : Finset ι := (Finset.univ.erase i₁).erase i₂
  let a : ℝ := alpha i₁
  let b : ℝ := alpha i₂
  have ha : 0 < a := halpha i₁
  have hb : 0 < b := halpha i₂
  have hba : b ≤ a := hi₁_max i₂ (Finset.mem_univ i₂)
  -- Case 1: n = 2 (s is empty)
  by_cases hs_empty : s = ∅
  · rw [exteriorGapFullContraction_div_four_eq_schurForm (ne_of_gt hA) d p x h12]
    have hS_eq : S = a + b := by
      have h1 := (Finset.add_sum_erase Finset.univ alpha (Finset.mem_univ i₁)).symm
      have h2 := (Finset.add_sum_erase (Finset.univ.erase i₁) alpha hi₂_mem).symm
      change ∑ k, alpha k = a + b
      rw [h1, h2, show (Finset.univ.erase i₁).erase i₂ = ∅ from hs_empty]; simp [a, b]
    have hA_eq : A = additiveIncrement fSeriesModel a b := by
      have h1 := (Finset.add_sum_erase Finset.univ (fun k => fSeriesModel (alpha k)) (Finset.mem_univ i₁)).symm
      have h2 := (Finset.add_sum_erase (Finset.univ.erase i₁) (fun k => fSeriesModel (alpha k)) hi₂_mem).symm
      dsimp [A, dirichletDefect, additiveIncrement]
      have hS_eq' : ∑ i, alpha i = a + b := hS_eq
      rw [hS_eq', h1, h2, show (Finset.univ.erase i₁).erase i₂ = ∅ from hs_empty]; simp [a, b]; ring
    have hX12_ne : skewExteriorCoordinate x i₁ i₂ ≠ 0 := by
      obtain ⟨i₀, j₀, hij₀⟩ := hx
      have hmem : ∀ k : ι, k = i₁ ∨ k = i₂ := by
        intro k
        by_cases hk1 : k = i₁
        · exact Or.inl hk1
        · by_cases hk2 : k = i₂
          · exact Or.inr hk2
          · exfalso
            have hk : k ∈ s := Finset.mem_erase.mpr ⟨hk2, Finset.mem_erase.mpr ⟨hk1, Finset.mem_univ k⟩⟩
            rw [hs_empty] at hk; exact Finset.not_mem_empty k hk
      rcases hmem i₀ with hi₀ | hi₀ <;> rcases hmem j₀ with hj₀ | hj₀
      · rw [hi₀, hj₀] at hij₀; exact (hij₀ (skewExteriorCoordinate_diag x i₁)).elim
      · rw [hi₀, hj₀] at hij₀; exact hij₀
      · rw [hi₀, hj₀] at hij₀; intro h0; apply hij₀; rw [skewExteriorCoordinate_swap, h0]; ring
      · rw [hi₀, hj₀] at hij₀; exact (hij₀ (skewExteriorCoordinate_diag x i₂)).elim
    have hform_eq :
        exteriorPairSchurForm s A (d i₁) (d i₂) (p i₁) (p i₂) (skewExteriorCoordinate x i₁ i₂)
          d p (fun j => skewExteriorCoordinate x i₁ j) (fun j => -skewExteriorCoordinate x i₂ j)
          ((1 / 2 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, (2 * A - d i * d j) * skewExteriorCoordinate x i j ^ 2) +
            (1 / A) * (∑ i ∈ s, d i * (∑ j, p j * skewExteriorCoordinate x i j) ^ 2)) =
        BetaCurvature.boundaryScalar A (phiSeriesModel a) (phiSeriesModel b)
          (fSeriesModel a) (fSeriesModel b) (phiSeriesModel (a + b)) *
          (skewExteriorCoordinate x i₁ i₂) ^ 2 := by
      rw [hs_empty]
      unfold exteriorPairSchurForm exteriorTailMass exteriorTailLinear
        BetaCurvature.boundaryScalar BetaCurvature.boundaryT₁ BetaCurvature.boundaryT₂
      simp only [Finset.sum_empty, add_zero, mul_zero]
      have hp1 : p i₁ ^ 2 = fSeriesModel a * (phiSeriesModel (a + b) - phiSeriesModel a) := by
        simpa [ds, d, hS_eq, a] using hp_sq i₁
      have hp2 : p i₂ ^ 2 = fSeriesModel b * (phiSeriesModel (a + b) - phiSeriesModel b) := by
        simpa [ds, d, hS_eq, b] using hp_sq i₂
      have hA_ne : A ≠ 0 := ne_of_gt hA
      have hd1 : d i₁ = phiSeriesModel a := rfl
      have hd2 : d i₂ = phiSeriesModel b := rfl
      rw [hd1, hd2]
      field_simp [hA_ne]
      rw [mul_pow, mul_pow, hp1, hp2]; ring
    rw [show (Finset.univ.erase i₁).erase i₂ = s from rfl, hform_eq]
    have hL0_pos : 0 < BetaCurvature.boundaryScalar A (phiSeriesModel a) (phiSeriesModel b)
        (fSeriesModel a) (fSeriesModel b) (phiSeriesModel (a + b)) := by
      rw [BetaCurvature.beta_boundary_scalar_eq_gap_div
        (by rw [hA_eq]; rfl) (ne_of_gt hA) (ne_of_gt (phiSeriesModel_pos ha))
        (ne_of_gt (phiSeriesModel_pos hb)) (ne_of_gt (phiSeriesModel_pos (add_pos ha hb)))]
      rw [hA_eq]
      exact div_pos (hBetaGap a b ha hb) (fSeriesModel_superadditive ha hb)
    have hsq_pos : 0 < (skewExteriorCoordinate x i₁ i₂) ^ 2 := sq_pos_of_ne_zero hX12_ne
    nlinarith [mul_pos hL0_pos hsq_pos]
  -- Case 2: n ≥ 3 (s is nonempty)
  · have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs_empty
    obtain ⟨i₃, hi₃_mem, hi₃_max⟩ := Finset.exists_max_image s alpha hs_ne
    let c : ℝ := alpha i₃
    let t : ℝ := ∑ j ∈ s, alpha j
    let q : ℝ := ∑ j ∈ s, fSeriesModel (alpha j)
    have hc : 0 < c := halpha i₃
    have ht : 0 < t := Finset.sum_pos (fun j _ => halpha j) hs_ne
    have hcb : c ≤ b := hi₂_max i₃ (Finset.mem_of_mem_erase hi₃_mem)
    have hct : c ≤ t := Finset.single_le_sum (fun j _ => le_of_lt (halpha j)) hi₃_mem
    have hq_le : q ≤ fSeriesModel t := fSeriesModel_sum_le s hs_ne alpha (fun j _ => halpha j)
    have hS_eq : S = a + b + t := by
      have h1 := (Finset.add_sum_erase Finset.univ alpha (Finset.mem_univ i₁)).symm
      have h2 := (Finset.add_sum_erase (Finset.univ.erase i₁) alpha hi₂_mem).symm
      dsimp [S, a, b, t, s]; rw [h1, h2]; ring
    have hA_eq : A = fSeriesModel (a + b + t) - fSeriesModel a - fSeriesModel b - q := by
      have h1 := (Finset.add_sum_erase Finset.univ (fun k => fSeriesModel (alpha k)) (Finset.mem_univ i₁)).symm
      have h2 := (Finset.add_sum_erase (Finset.univ.erase i₁) (fun k => fSeriesModel (alpha k)) hi₂_mem).symm
      dsimp [A, dirichletDefect, a, b, q, s]; rw [← hS_eq]; dsimp [S]; rw [h1, h2]; ring
    -- Non-principal bare weights 2A - d_i d_j > 0 for all (i,j) ≠ (i₁,i₂),(i₂,i₁)
    have hbare_ac : 0 < 2 * A - d i₁ * d i₃ := by
      have hA_ge_3 : fSeriesModel (a + b + c) - fSeriesModel a - fSeriesModel b - fSeriesModel c ≤ A := by
        have h1 : additiveIncrement fSeriesModel (a + b) c ≤ additiveIncrement fSeriesModel (a + b) t :=
          additiveIncrement_mono_right (add_pos ha hb) hc hct
        have h2 : fSeriesModel (a + b + c) - fSeriesModel a - fSeriesModel b - fSeriesModel c =
            additiveIncrement fSeriesModel a b + additiveIncrement fSeriesModel (a + b) c := by
          unfold additiveIncrement; ring
        have h3 : fSeriesModel (a + b + t) - fSeriesModel a - fSeriesModel b - fSeriesModel t =
            additiveIncrement fSeriesModel a b + additiveIncrement fSeriesModel (a + b) t := by
          unfold additiveIncrement; ring
        linarith
      have h3_lb : phiSeriesModel a * phiSeriesModel c / 2 <
          fSeriesModel (a + b + c) - fSeriesModel a - fSeriesModel b - fSeriesModel c := by
        have hfirst : additiveIncrement fSeriesModel a c ≤ additiveIncrement fSeriesModel a b :=
          additiveIncrement_mono_right ha hc hcb
        have hsecond : additiveIncrement fSeriesModel a c < additiveIncrement fSeriesModel (a + b) c :=
          additiveIncrement_strictMono_left ha (by linarith) hc
        have hquarter : phiSeriesModel a * phiSeriesModel c / 4 < additiveIncrement fSeriesModel a c := by
          have := hTwoFifths a c ha hc
          have hpos : 0 < phiSeriesModel a * phiSeriesModel c := mul_pos (phiSeriesModel_pos ha) (phiSeriesModel_pos hc)
          linarith
        have hsplit : fSeriesModel (a + b + c) - fSeriesModel a - fSeriesModel b - fSeriesModel c =
            additiveIncrement fSeriesModel a b + additiveIncrement fSeriesModel (a + b) c := by
          unfold additiveIncrement; ring
        linarith
      dsimp [d]; change 0 < 2 * A - phiSeriesModel a * phiSeriesModel c; linarith
    have hη₁ : ∀ j ∈ s, 0 < exteriorTailWeight A (d i₁) d j := by
      intro j hj
      unfold exteriorTailWeight
      have hj_le_c : d j ≤ d i₃ := phiSeriesModel_le_of_le_positive (halpha j) hc (hi₃_max j hj)
      have : d i₁ * d j ≤ d i₁ * d i₃ := mul_le_mul_of_nonneg_left hj_le_c (le_of_lt (hd_pos i₁))
      linarith
    have hη₂ : ∀ j ∈ s, 0 < exteriorTailWeight A (d i₂) d j := by
      intro j hj
      unfold exteriorTailWeight
      have h2_le_1 : d i₂ ≤ d i₁ := phiSeriesModel_le_of_le_positive hb ha hba
      have hj_le_c : d j ≤ d i₃ := phiSeriesModel_le_of_le_positive (halpha j) hc (hi₃_max j hj)
      have : d i₂ * d j ≤ d i₁ * d i₃ :=
        mul_le_mul h2_le_1 hj_le_c (le_of_lt (hd_pos j)) (le_of_lt (hd_pos i₁))
      linarith
    have hbare_ss : ∀ i ∈ s, ∀ j ∈ s, 0 < 2 * A - d i * d j := by
      intro i hi j hj
      have hi_le_c : d i ≤ d i₃ := phiSeriesModel_le_of_le_positive (halpha i) hc (hi₃_max i hi)
      have hj_le_a : d j ≤ d i₁ := phiSeriesModel_le_of_le_positive (halpha j) ha (hi₁_max j (Finset.mem_univ j))
      have : d i * d j ≤ d i₁ * d i₃ := by
        calc d i * d j ≤ d i₃ * d i₁ := mul_le_mul hi_le_c hj_le_a (le_of_lt (hd_pos j)) (le_of_lt (hd_pos i₃))
          _ = d i₁ * d i₃ := mul_comm _ _
      linarith
    -- Subcase 2a: Inactive region 2A ≥ d₁ d₂
    by_cases hInactive : d i₁ * d i₂ ≤ 2 * A
    · rw [exteriorGapFullContraction_div_four_eq_schurForm (ne_of_gt hA) d p x h12]
      change 0 < 4 * exteriorPairSchurForm s A (d i₁) (d i₂) (p i₁) (p i₂)
        (skewExteriorCoordinate x i₁ i₂) d p
        (fun j => skewExteriorCoordinate x i₁ j) (fun j => -skewExteriorCoordinate x i₂ j)
        ((1 / 2 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, (2 * A - d i * d j) * skewExteriorCoordinate x i j ^ 2) +
          (1 / A) * (∑ i ∈ s, d i * (∑ j, p j * skewExteriorCoordinate x i j) ^ 2))
      have hR_nn : 0 ≤ (1 / 2 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, (2 * A - d i * d j) * skewExteriorCoordinate x i j ^ 2) +
          (1 / A) * (∑ i ∈ s, d i * (∑ j, p j * skewExteriorCoordinate x i j) ^ 2) := by
        apply add_nonneg
        · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
            mul_nonneg (le_of_lt (hbare_ss i hi j hj)) (sq_nonneg _))
        · exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hA))
            (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hd_pos i)) (sq_nonneg _))
      have hD1 : 0 < 2 * A - d i₁ * d i₃ := hbare_ac
      have hD2 : 0 < 2 * A - d i₂ * d i₃ := by
        have h21 : d i₂ ≤ d i₁ := phiSeriesModel_le_of_le_positive hb ha hba
        have : d i₂ * d i₃ ≤ d i₁ * d i₃ := mul_le_mul_of_nonneg_right h21 (le_of_lt (hd_pos i₃))
        linarith
      have hQ1 : exteriorTailQ s (exteriorTailWeight A (d i₁) d) p ≤ ds * fSeriesModel t / (2 * A - d i₁ * d i₃) := by
        apply exterior_tail_Q_upper_bound s A (d i₁) (d i₃) ds (fSeriesModel t) d (fun j => fSeriesModel (alpha j)) (fun j => ds - d j) p
          hD1 (le_of_lt (hd_pos i₁))
          (fun j hj => phiSeriesModel_le_of_le_positive (halpha j) hc (hi₃_max j hj))
          (fun j hj => hη₁ j hj)
          (fun j _ => le_of_lt (fSeriesModel_pos (halpha j)))
          (fun j _ => le_of_lt (hdelta_pos j))
          (fun j _ => by dsimp; linarith [hd_pos j])
          (le_of_lt (phiSeriesModel_pos hS))
          hq_le
          (fun j _ => hp_sq j)
      have hQ2 : exteriorTailQ s (exteriorTailWeight A (d i₂) d) p ≤ ds * fSeriesModel t / (2 * A - d i₂ * d i₃) := by
        apply exterior_tail_Q_upper_bound s A (d i₂) (d i₃) ds (fSeriesModel t) d (fun j => fSeriesModel (alpha j)) (fun j => ds - d j) p
          hD2 (le_of_lt (hd_pos i₂))
          (fun j hj => phiSeriesModel_le_of_le_positive (halpha j) hc (hi₃_max j hj))
          (fun j hj => hη₂ j hj)
          (fun j _ => le_of_lt (fSeriesModel_pos (halpha j)))
          (fun j _ => le_of_lt (hdelta_pos j))
          (fun j _ => by dsimp; linarith [hd_pos j])
          (le_of_lt (phiSeriesModel_pos hS))
          hq_le
          (fun j _ => hp_sq j)
      have hL_pos : 0 < exteriorAggregateCornerGap A (d i₁) (d i₂) (d i₃) ds (fSeriesModel a) (fSeriesModel b) (fSeriesModel t) := by
        unfold exteriorAggregateCornerGap
        have ht1 : 0 < (d i₁ * fSeriesModel b * (ds - d i₂) * (2 * A - d i₁ * d i₃)) /
            (A * (2 * A - d i₁ * d i₃) + d i₁ * ds * fSeriesModel t) := by
          have hnum : 0 < d i₁ * fSeriesModel b * (ds - d i₂) * (2 * A - d i₁ * d i₃) :=
            mul_pos (mul_pos (mul_pos (hd_pos i₁) (fSeriesModel_pos hb)) (hdelta_pos i₂)) hD1
          have hden : 0 < A * (2 * A - d i₁ * d i₃) + d i₁ * ds * fSeriesModel t :=
            add_pos (mul_pos hA hD1) (mul_pos (mul_pos (hd_pos i₁) (phiSeriesModel_pos hS)) (fSeriesModel_pos ht))
          exact div_pos hnum hden
        have ht2 : 0 < (d i₂ * fSeriesModel a * (ds - d i₁) * (2 * A - d i₂ * d i₃)) /
            (A * (2 * A - d i₂ * d i₃) + d i₂ * ds * fSeriesModel t) := by
          have hnum : 0 < d i₂ * fSeriesModel a * (ds - d i₁) * (2 * A - d i₂ * d i₃) :=
            mul_pos (mul_pos (mul_pos (hd_pos i₂) (fSeriesModel_pos ha)) (hdelta_pos i₁)) hD2
          have hden : 0 < A * (2 * A - d i₂ * d i₃) + d i₂ * ds * fSeriesModel t :=
            add_pos (mul_pos hA hD2) (mul_pos (mul_pos (hd_pos i₂) (phiSeriesModel_pos hS)) (fSeriesModel_pos ht))
          exact div_pos hnum hden
        linarith
      have hsupp : skewExteriorCoordinate x i₁ i₂ ≠ 0 ∨
          (∃ i ∈ s, skewExteriorCoordinate x i₁ i ≠ 0) ∨
          (∃ i ∈ s, -skewExteriorCoordinate x i₂ i ≠ 0) ∨
          0 < (1 / 2 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, (2 * A - d i * d j) * skewExteriorCoordinate x i j ^ 2) +
            (1 / A) * (∑ i ∈ s, d i * (∑ j, p j * skewExteriorCoordinate x i j) ^ 2) := by
        obtain ⟨i₀, j₀, hij₀⟩ := hx
        by_cases h1 : skewExteriorCoordinate x i₁ i₂ ≠ 0
        · exact Or.inl h1
        · by_cases h2 : ∃ i ∈ s, skewExteriorCoordinate x i₁ i ≠ 0
          · exact Or.inr (Or.inl h2)
          · by_cases h3 : ∃ i ∈ s, -skewExteriorCoordinate x i₂ i ≠ 0
            · exact Or.inr (Or.inr (Or.inl h3))
            · right; right; right
              push_neg at h1 h2 h3
              have hi₀s : i₀ ∈ s := by
                by_cases hi1 : i₀ = i₁
                · exfalso; rw [hi1] at hij₀
                  by_cases hj1 : j₀ = i₁
                  · rw [hj1] at hij₀; exact hij₀ (skewExteriorCoordinate_diag x i₁)
                  · by_cases hj2 : j₀ = i₂
                    · rw [hj2] at hij₀; exact hij₀ h1
                    · exact hij₀ (h2 j₀ (Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j₀⟩⟩))
                · by_cases hi2 : i₀ = i₂
                  · exfalso; rw [hi2] at hij₀
                    by_cases hj1 : j₀ = i₁
                    · rw [hj1] at hij₀; exact hij₀ (by rw [skewExteriorCoordinate_swap, h1]; ring)
                    · by_cases hj2 : j₀ = i₂
                      · rw [hj2] at hij₀; exact hij₀ (skewExteriorCoordinate_diag x i₂)
                      · have := h3 j₀ (Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j₀⟩⟩)
                        exact hij₀ (by linarith)
                  · exact Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ i₀⟩⟩
              have hj₀s : j₀ ∈ s := by
                by_cases hj1 : j₀ = i₁
                · exfalso; rw [hj1] at hij₀
                  exact hij₀ (by rw [skewExteriorCoordinate_swap, h2 i₀ hi₀s]; ring)
                · by_cases hj2 : j₀ = i₂
                  · exfalso; rw [hj2] at hij₀
                    have := h3 i₀ hi₀s
                    exact hij₀ (by rw [skewExteriorCoordinate_swap]; linarith)
                  · exact Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j₀⟩⟩
              have hterm : 0 < (2 * A - d i₀ * d j₀) * skewExteriorCoordinate x i₀ j₀ ^ 2 :=
                mul_pos (hbare_ss i₀ hi₀s j₀ hj₀s) (sq_pos_of_ne_zero hij₀)
              have hle1 : (2 * A - d i₀ * d j₀) * skewExteriorCoordinate x i₀ j₀ ^ 2 ≤
                  ∑ j ∈ s, (2 * A - d i₀ * d j) * skewExteriorCoordinate x i₀ j ^ 2 :=
                Finset.single_le_sum (fun j hj => mul_nonneg (le_of_lt (hbare_ss i₀ hi₀s j hj)) (sq_nonneg _)) hj₀s
              have hle2 : (∑ j ∈ s, (2 * A - d i₀ * d j) * skewExteriorCoordinate x i₀ j ^ 2) ≤
                  ∑ i ∈ s, ∑ j ∈ s, (2 * A - d i * d j) * skewExteriorCoordinate x i j ^ 2 :=
                Finset.single_le_sum (fun i hi => Finset.sum_nonneg fun j hj =>
                  mul_nonneg (le_of_lt (hbare_ss i hi j hj)) (sq_nonneg _)) hi₀s
              have hrow_nn : 0 ≤ (1 / A) * (∑ i ∈ s, d i * (∑ j, p j * skewExteriorCoordinate x i j) ^ 2) :=
                mul_nonneg (div_nonneg (by norm_num) (le_of_lt hA))
                  (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hd_pos i)) (sq_nonneg _))
              linarith
      have hform := exterior_pair_schur_form_positive_of_aggregate_corner_gap_support
        s A (d i₁) (d i₂) (d i₃) ds (fSeriesModel a) (fSeriesModel b) (fSeriesModel t)
        (p i₁) (p i₂) (skewExteriorCoordinate x i₁ i₂) d p
        (fun j => skewExteriorCoordinate x i₁ j) (fun j => -skewExteriorCoordinate x i₂ j)
        ((1 / 2 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, (2 * A - d i * d j) * skewExteriorCoordinate x i j ^ 2) +
          (1 / A) * (∑ i ∈ s, d i * (∑ j, p j * skewExteriorCoordinate x i j) ^ 2))
        hA (hd_pos i₁) (hd_pos i₂) hη₁ hη₂ hR_nn hD1 hD2
        (le_of_lt (phiSeriesModel_pos hS)) (le_of_lt (fSeriesModel_pos ht))
        hQ1 hQ2 (hp_sq i₂) (hp_sq i₁) hL_pos hsupp
      linarith
    -- Subcase 2b: Active region 2A < d₁ d₂
    · push_neg at hInactive
      have htb : t < b := by
        by_contra hnot
        have hge : b ≤ t := le_of_not_gt hnot
        have hA_ge : fSeriesModel (a + b + b) - fSeriesModel a - fSeriesModel b - fSeriesModel b ≤ A := by
          have h1 : additiveIncrement fSeriesModel (a + b) b ≤ additiveIncrement fSeriesModel (a + b) t :=
            additiveIncrement_mono_right (add_pos ha hb) hb hge
          have h2 : fSeriesModel (a + b + b) - fSeriesModel a - fSeriesModel b - fSeriesModel b =
              additiveIncrement fSeriesModel a b + additiveIncrement fSeriesModel (a + b) b := by
            unfold additiveIncrement; ring
          have h3 : fSeriesModel (a + b + t) - fSeriesModel a - fSeriesModel b - fSeriesModel t =
              additiveIncrement fSeriesModel a b + additiveIncrement fSeriesModel (a + b) t := by
            unfold additiveIncrement; ring
          linarith
        have h3_lb : phiSeriesModel a * phiSeriesModel b / 2 <
            fSeriesModel (a + b + b) - fSeriesModel a - fSeriesModel b - fSeriesModel b := by
          have hsecond : additiveIncrement fSeriesModel a b < additiveIncrement fSeriesModel (a + b) b :=
            additiveIncrement_strictMono_left ha (by linarith) hb
          have hquarter : phiSeriesModel a * phiSeriesModel b / 4 < additiveIncrement fSeriesModel a b := by
            have := hTwoFifths a b ha hb
            have hpos : 0 < phiSeriesModel a * phiSeriesModel b := mul_pos (phiSeriesModel_pos ha) (phiSeriesModel_pos hb)
            linarith
          have hsplit : fSeriesModel (a + b + b) - fSeriesModel a - fSeriesModel b - fSeriesModel b =
              additiveIncrement fSeriesModel a b + additiveIncrement fSeriesModel (a + b) b := by
            unfold additiveIncrement; ring
          linarith
        dsimp [d] at hInactive
        change 2 * A < phiSeriesModel a * phiSeriesModel b at hInactive
        linarith
      -- Apply tail transfer to prove 0 < exteriorAggregateCornerGap
      let A0 : ℝ := additiveIncrement fSeriesModel a b
      let E : ℝ := A - A0
      have hA0_pos : 0 < A0 := fSeriesModel_superadditive ha hb
      have hE_ge : additiveIncrement fSeriesModel (a + b) t ≤ E := by
        dsimp [E, A0, additiveIncrement]; linarith
      have hE_pos : 0 < E := lt_of_lt_of_le (fSeriesModel_superadditive (add_pos ha hb) ht) hE_ge
      have hD1 : 0 < 2 * A - d i₁ * d i₃ := hbare_ac
      have hD2 : 0 < 2 * A - d i₂ * d i₃ := by
        have h21 : d i₂ ≤ d i₁ := phiSeriesModel_le_of_le_positive hb ha hba
        have : d i₂ * d i₃ ≤ d i₁ * d i₃ := mul_le_mul_of_nonneg_right h21 (le_of_lt (hd_pos i₃))
        linarith
      have hActive' : 2 * (fSeriesModel (a + b + t) - fSeriesModel a - fSeriesModel b - q) <
          phiSeriesModel a * phiSeriesModel b := by
        rw [← hA_eq]; exact hInactive
      obtain ⟨hY1_bridge, hY2_bridge⟩ := second_tail_transfer_of_two_fifths
        ha hb hc ht hba hct htb hq_le hActive' hTwoFifths
      let Y1 : ℝ := (phiSeriesModel a * phiSeriesModel (a + b + t) * fSeriesModel t) / (2 * A - phiSeriesModel a * phiSeriesModel c)
      let Y2 : ℝ := (phiSeriesModel b * phiSeriesModel (a + b + t) * fSeriesModel t) / (2 * A - phiSeriesModel b * phiSeriesModel c)
      have hY1_nn : 0 ≤ Y1 := div_nonneg (mul_nonneg (mul_nonneg (le_of_lt (phiSeriesModel_pos ha)) (le_of_lt (phiSeriesModel_pos (add_pos (add_pos ha hb) ht)))) (le_of_lt (fSeriesModel_pos ht))) (le_of_lt hD1)
      have hY2_nn : 0 ≤ Y2 := div_nonneg (mul_nonneg (mul_nonneg (le_of_lt (phiSeriesModel_pos hb)) (le_of_lt (phiSeriesModel_pos (add_pos (add_pos ha hb) ht)))) (le_of_lt (fSeriesModel_pos ht))) (le_of_lt hD2)
      have hAY1 : A0 * Y1 ≤ E ^ 2 :=
        transfer_ratio_bound hD1 (le_of_lt (by simpa [A0, E, hA_eq] using hY1_bridge))
      have hAY2 : A0 * Y2 ≤ E ^ 2 :=
        transfer_ratio_bound hD2 (le_of_lt (by simpa [A0, E, hA_eq] using hY2_bridge))
      obtain ⟨hT10_lt, hT20_lt⟩ := end_to_end_boundaryT_lt_delta_seriesModel ha hb hA0_pos
      let T10 : ℝ := BetaCurvature.boundaryT₁ A0 (phiSeriesModel a) (fSeriesModel b) (phiSeriesModel (a + b)) (phiSeriesModel b)
      let T20 : ℝ := BetaCurvature.boundaryT₂ A0 (phiSeriesModel b) (fSeriesModel a) (phiSeriesModel (a + b)) (phiSeriesModel a)
      have hT10_nn : 0 ≤ T10 := by
        dsimp [T10, BetaCurvature.boundaryT₁]
        have hgap : 0 ≤ phiSeriesModel (a + b) - phiSeriesModel b :=
          sub_nonneg.mpr (phiSeriesModel_le_of_le_positive hb (add_pos ha hb) (by linarith))
        exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt (phiSeriesModel_pos ha)) (le_of_lt (fSeriesModel_pos hb))) hgap) (le_of_lt hA0_pos)
      have hT20_nn : 0 ≤ T20 := by
        dsimp [T20, BetaCurvature.boundaryT₂]
        have hgap : 0 ≤ phiSeriesModel (a + b) - phiSeriesModel a :=
          sub_nonneg.mpr (phiSeriesModel_le_of_le_positive ha (add_pos ha hb) (by linarith))
        exact div_nonneg (mul_nonneg (mul_nonneg (le_of_lt (phiSeriesModel_pos hb)) (le_of_lt (fSeriesModel_pos ha))) hgap) (le_of_lt hA0_pos)
      let T1 : ℝ := (phiSeriesModel a * fSeriesModel b * (phiSeriesModel (a + b + t) - phiSeriesModel b) * (2 * A - phiSeriesModel a * phiSeriesModel c)) /
          (A * (2 * A - phiSeriesModel a * phiSeriesModel c) + phiSeriesModel a * phiSeriesModel (a + b + t) * fSeriesModel t)
      let T2 : ℝ := (phiSeriesModel b * fSeriesModel a * (phiSeriesModel (a + b + t) - phiSeriesModel a) * (2 * A - phiSeriesModel b * phiSeriesModel c)) /
          (A * (2 * A - phiSeriesModel b * phiSeriesModel c) + phiSeriesModel b * phiSeriesModel (a + b + t) * fSeriesModel t)
      have hT1_eq : T1 = (phiSeriesModel a * fSeriesModel b) * (phiSeriesModel (a + b + t) - phiSeriesModel b) / (A + Y1) := by
        dsimp [T1, Y1]
        have hden1 : A * (2 * A - phiSeriesModel a * phiSeriesModel c) + phiSeriesModel a * phiSeriesModel (a + b + t) * fSeriesModel t ≠ 0 :=
          ne_of_gt (add_pos (mul_pos hA hD1) (mul_pos (mul_pos (phiSeriesModel_pos ha) (phiSeriesModel_pos (add_pos (add_pos ha hb) ht))) (fSeriesModel_pos ht)))
        have hden2 : A + phiSeriesModel a * phiSeriesModel (a + b + t) * fSeriesModel t / (2 * A - phiSeriesModel a * phiSeriesModel c) ≠ 0 :=
          ne_of_gt (add_pos_of_pos_of_nonneg hA hY1_nn)
        exact simplify_schur_tail_term (ne_of_gt hD1) hden1 hden2
      have hT2_eq : T2 = (phiSeriesModel b * fSeriesModel a) * (phiSeriesModel (a + b + t) - phiSeriesModel a) / (A + Y2) := by
        dsimp [T2, Y2]
        have hden1 : A * (2 * A - phiSeriesModel b * phiSeriesModel c) + phiSeriesModel b * phiSeriesModel (a + b + t) * fSeriesModel t ≠ 0 :=
          ne_of_gt (add_pos (mul_pos hA hD2) (mul_pos (mul_pos (phiSeriesModel_pos hb) (phiSeriesModel_pos (add_pos (add_pos ha hb) ht))) (fSeriesModel_pos ht)))
        have hden2 : A + phiSeriesModel b * phiSeriesModel (a + b + t) * fSeriesModel t / (2 * A - phiSeriesModel b * phiSeriesModel c) ≠ 0 :=
          ne_of_gt (add_pos_of_pos_of_nonneg hA hY2_nn)
        exact simplify_schur_tail_term (ne_of_gt hD2) hden1 hden2
      have hT1_lb : T10 * A0 / (A0 + E + Y1) ≤ T1 :=
        transfer_term_lower_bound_of_monotone_numerator hA0_pos (le_of_lt hE_pos) hY1_nn
          (by dsimp [E]; ring)
          (mul_nonneg (le_of_lt (phiSeriesModel_pos ha)) (le_of_lt (fSeriesModel_pos hb)))
          (phiSeriesModel_le_of_le_positive (add_pos ha hb) (add_pos (add_pos ha hb) ht) (by linarith))
          rfl hT1_eq
      have hT2_lb : T20 * A0 / (A0 + E + Y2) ≤ T2 :=
        transfer_term_lower_bound_of_monotone_numerator hA0_pos (le_of_lt hE_pos) hY2_nn
          (by dsimp [E]; ring)
          (mul_nonneg (le_of_lt (phiSeriesModel_pos hb)) (le_of_lt (fSeriesModel_pos ha)))
          (phiSeriesModel_le_of_le_positive (add_pos ha hb) (add_pos (add_pos ha hb) ht) (by linarith))
          rfl hT2_eq
      have hL0_pos : 0 < 2 * A0 - phiSeriesModel a * phiSeriesModel b + T10 + T20 := by
        have hbd := BetaCurvature.beta_boundary_scalar_eq_gap_div
          (by rfl : A0 = fSeriesModel (a + b) - fSeriesModel a - fSeriesModel b)
          (ne_of_gt hA0_pos) (ne_of_gt (phiSeriesModel_pos ha))
          (ne_of_gt (phiSeriesModel_pos hb)) (ne_of_gt (phiSeriesModel_pos (add_pos ha hb)))
        change 0 < BetaCurvature.boundaryScalar A0 (phiSeriesModel a) (phiSeriesModel b)
          (fSeriesModel a) (fSeriesModel b) (phiSeriesModel (a + b))
        rw [hbd]
        exact div_pos (hBetaGap a b ha hb) hA0_pos
      have hL_pos : 0 < exteriorAggregateCornerGap A (d i₁) (d i₂) (d i₃) ds (fSeriesModel a) (fSeriesModel b) (fSeriesModel t) := by
        have htrans := tail_transfer_positive hA0_pos (le_of_lt hE_pos) hY1_nn hY2_nn
          hT10_nn hT20_nn (le_of_lt hT10_lt) (le_of_lt hT20_lt) hAY1 hAY2 hT1_lb hT2_lb hL0_pos
        have hA0E : A0 + E = A := by dsimp [E]; ring
        rw [hA0E] at htrans
        simpa [exteriorAggregateCornerGap, d, ds, hS_eq, T1, T2, a, b, c] using htrans
      -- Apply exterior_pair_schur_form_positive_of_aggregate_corner_gap_support
      rw [exteriorGapFullContraction_div_four_eq_schurForm (ne_of_gt hA) d p x h12]
      change 0 < 4 * exteriorPairSchurForm s A (d i₁) (d i₂) (p i₁) (p i₂)
        (skewExteriorCoordinate x i₁ i₂) d p
        (fun j => skewExteriorCoordinate x i₁ j) (fun j => -skewExteriorCoordinate x i₂ j)
        ((1 / 2 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, (2 * A - d i * d j) * skewExteriorCoordinate x i j ^ 2) +
          (1 / A) * (∑ i ∈ s, d i * (∑ j, p j * skewExteriorCoordinate x i j) ^ 2))
      have hR_nn : 0 ≤ (1 / 2 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, (2 * A - d i * d j) * skewExteriorCoordinate x i j ^ 2) +
          (1 / A) * (∑ i ∈ s, d i * (∑ j, p j * skewExteriorCoordinate x i j) ^ 2) := by
        apply add_nonneg
        · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun j hj =>
            mul_nonneg (le_of_lt (hbare_ss i hi j hj)) (sq_nonneg _))
        · exact mul_nonneg (div_nonneg (by norm_num) (le_of_lt hA))
            (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hd_pos i)) (sq_nonneg _))
      have hQ1 : exteriorTailQ s (exteriorTailWeight A (d i₁) d) p ≤ ds * fSeriesModel t / (2 * A - d i₁ * d i₃) := by
        apply exterior_tail_Q_upper_bound s A (d i₁) (d i₃) ds (fSeriesModel t) d (fun j => fSeriesModel (alpha j)) (fun j => ds - d j) p
          hD1 (le_of_lt (hd_pos i₁))
          (fun j hj => phiSeriesModel_le_of_le_positive (halpha j) hc (hi₃_max j hj))
          (fun j hj => hη₁ j hj)
          (fun j _ => le_of_lt (fSeriesModel_pos (halpha j)))
          (fun j _ => le_of_lt (hdelta_pos j))
          (fun j _ => by dsimp; linarith [hd_pos j])
          (le_of_lt (phiSeriesModel_pos hS))
          hq_le
          (fun j _ => hp_sq j)
      have hQ2 : exteriorTailQ s (exteriorTailWeight A (d i₂) d) p ≤ ds * fSeriesModel t / (2 * A - d i₂ * d i₃) := by
        apply exterior_tail_Q_upper_bound s A (d i₂) (d i₃) ds (fSeriesModel t) d (fun j => fSeriesModel (alpha j)) (fun j => ds - d j) p
          hD2 (le_of_lt (hd_pos i₂))
          (fun j hj => phiSeriesModel_le_of_le_positive (halpha j) hc (hi₃_max j hj))
          (fun j hj => hη₂ j hj)
          (fun j _ => le_of_lt (fSeriesModel_pos (halpha j)))
          (fun j _ => le_of_lt (hdelta_pos j))
          (fun j _ => by dsimp; linarith [hd_pos j])
          (le_of_lt (phiSeriesModel_pos hS))
          hq_le
          (fun j _ => hp_sq j)
      have hsupp : skewExteriorCoordinate x i₁ i₂ ≠ 0 ∨
          (∃ i ∈ s, skewExteriorCoordinate x i₁ i ≠ 0) ∨
          (∃ i ∈ s, -skewExteriorCoordinate x i₂ i ≠ 0) ∨
          0 < (1 / 2 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, (2 * A - d i * d j) * skewExteriorCoordinate x i j ^ 2) +
            (1 / A) * (∑ i ∈ s, d i * (∑ j, p j * skewExteriorCoordinate x i j) ^ 2) := by
        obtain ⟨i₀, j₀, hij₀⟩ := hx
        by_cases h1 : skewExteriorCoordinate x i₁ i₂ ≠ 0
        · exact Or.inl h1
        · by_cases h2 : ∃ i ∈ s, skewExteriorCoordinate x i₁ i ≠ 0
          · exact Or.inr (Or.inl h2)
          · by_cases h3 : ∃ i ∈ s, -skewExteriorCoordinate x i₂ i ≠ 0
            · exact Or.inr (Or.inr (Or.inl h3))
            · right; right; right
              push_neg at h1 h2 h3
              have hi₀s : i₀ ∈ s := by
                by_cases hi1 : i₀ = i₁
                · exfalso; rw [hi1] at hij₀
                  by_cases hj1 : j₀ = i₁
                  · rw [hj1] at hij₀; exact hij₀ (skewExteriorCoordinate_diag x i₁)
                  · by_cases hj2 : j₀ = i₂
                    · rw [hj2] at hij₀; exact hij₀ h1
                    · exact hij₀ (h2 j₀ (Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j₀⟩⟩))
                · by_cases hi2 : i₀ = i₂
                  · exfalso; rw [hi2] at hij₀
                    by_cases hj1 : j₀ = i₁
                    · rw [hj1] at hij₀; exact hij₀ (by rw [skewExteriorCoordinate_swap, h1]; ring)
                    · by_cases hj2 : j₀ = i₂
                      · rw [hj2] at hij₀; exact hij₀ (skewExteriorCoordinate_diag x i₂)
                      · have := h3 j₀ (Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j₀⟩⟩)
                        exact hij₀ (by linarith)
                  · exact Finset.mem_erase.mpr ⟨hi2, Finset.mem_erase.mpr ⟨hi1, Finset.mem_univ i₀⟩⟩
              have hj₀s : j₀ ∈ s := by
                by_cases hj1 : j₀ = i₁
                · exfalso; rw [hj1] at hij₀
                  exact hij₀ (by rw [skewExteriorCoordinate_swap, h2 i₀ hi₀s]; ring)
                · by_cases hj2 : j₀ = i₂
                  · exfalso; rw [hj2] at hij₀
                    have := h3 i₀ hi₀s
                    exact hij₀ (by rw [skewExteriorCoordinate_swap]; linarith)
                  · exact Finset.mem_erase.mpr ⟨hj2, Finset.mem_erase.mpr ⟨hj1, Finset.mem_univ j₀⟩⟩
              have hterm : 0 < (2 * A - d i₀ * d j₀) * skewExteriorCoordinate x i₀ j₀ ^ 2 :=
                mul_pos (hbare_ss i₀ hi₀s j₀ hj₀s) (sq_pos_of_ne_zero hij₀)
              have hle1 : (2 * A - d i₀ * d j₀) * skewExteriorCoordinate x i₀ j₀ ^ 2 ≤
                  ∑ j ∈ s, (2 * A - d i₀ * d j) * skewExteriorCoordinate x i₀ j ^ 2 :=
                Finset.single_le_sum (fun j hj => mul_nonneg (le_of_lt (hbare_ss i₀ hi₀s j hj)) (sq_nonneg _)) hj₀s
              have hle2 : (∑ j ∈ s, (2 * A - d i₀ * d j) * skewExteriorCoordinate x i₀ j ^ 2) ≤
                  ∑ i ∈ s, ∑ j ∈ s, (2 * A - d i * d j) * skewExteriorCoordinate x i j ^ 2 :=
                Finset.single_le_sum (fun i hi => Finset.sum_nonneg fun j hj =>
                  mul_nonneg (le_of_lt (hbare_ss i hi j hj)) (sq_nonneg _)) hi₀s
              have hrow_nn : 0 ≤ (1 / A) * (∑ i ∈ s, d i * (∑ j, p j * skewExteriorCoordinate x i j) ^ 2) :=
                mul_nonneg (div_nonneg (by norm_num) (le_of_lt hA))
                  (Finset.sum_nonneg fun i _ => mul_nonneg (le_of_lt (hd_pos i)) (sq_nonneg _))
              linarith
      have hform := exterior_pair_schur_form_positive_of_aggregate_corner_gap_support
        s A (d i₁) (d i₂) (d i₃) ds (fSeriesModel a) (fSeriesModel b) (fSeriesModel t)
        (p i₁) (p i₂) (skewExteriorCoordinate x i₁ i₂) d p
        (fun j => skewExteriorCoordinate x i₁ j) (fun j => -skewExteriorCoordinate x i₂ j)
        ((1 / 2 : ℝ) * (∑ i ∈ s, ∑ j ∈ s, (2 * A - d i * d j) * skewExteriorCoordinate x i j ^ 2) +
          (1 / A) * (∑ i ∈ s, d i * (∑ j, p j * skewExteriorCoordinate x i j) ^ 2))
        hA (hd_pos i₁) (hd_pos i₂) hη₁ hη₂ hR_nn hD1 hD2
        (le_of_lt (phiSeriesModel_pos hS)) (le_of_lt (fSeriesModel_pos ht))
        hQ1 hQ2 (hp_sq i₂) (hp_sq i₁) hL_pos hsupp
      linarith

/-- Master all-dimensional Dirichlet Fisher--Rao sectional curvature lower bound:
`K_α(v, w) > -1/2` for every `n ≥ 2`, every `α ∈ (0, ∞)ⁿ`, and every linearly
independent tangent pair `v, w`, modulo only the two remaining scalar inequalities
`hTwoFifths` (`Δ(x,y) > (2/5) φ(x) φ(y)`) and `hBetaGap` (`K_Beta > -1/2`). -/
theorem dirichlet_sectional_curvature_gt_neg_half_of_scalar_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hcard : 2 ≤ Fintype.card ι) (alpha : ι → ℝ) (halpha : ∀ i, 0 < alpha i)
    (hTwoFifths : ∀ x y : ℝ, 0 < x → 0 < y →
      (2 / 5 : ℝ) * phiSeriesModel x * phiSeriesModel y < additiveIncrement fSeriesModel x y)
    (hBetaGap : ∀ a b : ℝ, 0 < a → 0 < b →
      0 < BetaCurvature.betaGapNumerator
        (additiveIncrement fSeriesModel a b)
        (phiSeriesModel a) (phiSeriesModel b)
        (fSeriesModel a) (fSeriesModel b)
        (fSeriesModel (a + b)) (phiSeriesModel (a + b)))
    (v w : ι → ℝ) (harea : 0 < dirichletBivectorAreaSq alpha v w) :
    dirichletSectionalCurvature hcard alpha halpha v w > -(1 : ℝ) / 2 :=
  dirichlet_sectional_curvature_gt_neg_half_of_exterior_gap_pos hcard alpha halpha
    (dirichlet_exterior_gap_pos_of_scalar_bounds hcard alpha halpha hTwoFifths hBetaGap)
    v w harea

end
end CurvatureFormalization

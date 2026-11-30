import CurvatureFormalization.SeriesCertifiedLeaves
import CurvatureFormalization.DirectIScalarMarginAudit

/-!
# Lean replay of the archived direct-I endpoint enclosures

This module complements `DirectIScalarMarginAudit`: it checks that the stored
outward-rounded D/P/F/G corner constants dominate the exact finite rational
Euler--Maclaurin expressions which define the model-series endpoint enclosures.
The infinite-series inequalities themselves are proved in `SharpTailEnclosures`
and `SeriesModel`; the finite computations below are checked by `native_decide`.
The final root-box theorems use the archived recursive bisection trees and the
pointwise soundness theorem for `SeriesScalarPositivityLeaf`.
-/

namespace CurvatureFormalization

open BetaCurvature
open DirectIScalarCornerRecord

/-- Rational reciprocal-square summand used by the certificate evaluator. -/
def qReciprocalSquareTerm (x : ℚ) (k : ℕ) : ℚ :=
  1 / (x + (k : ℚ)) ^ 2

/-- Rational reciprocal-cube summand used by the certificate evaluator. -/
def qReciprocalCubeTerm (x : ℚ) (k : ℕ) : ℚ :=
  1 / (x + (k : ℚ)) ^ 3

/-- Finite reciprocal-square sum, computed entirely in `ℚ`. -/
def qSquareSeriesPartial (x : ℚ) (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.range N, qReciprocalSquareTerm x k

/-- Finite reciprocal-cube sum, computed entirely in `ℚ`. -/
def qCubeSeriesPartial (x : ℚ) (N : ℕ) : ℚ :=
  ∑ k ∈ Finset.range N, qReciprocalCubeTerm x k

/-- Rational square-tail main term. -/
def qSquareEMMain (x : ℚ) : ℚ :=
  1 / x + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) - 1 / (30 * x ^ 5)

/-- Rational square-tail positive remainder bound. -/
def qSquareEMBound (x : ℚ) : ℚ := 1 / (42 * x ^ 7)

/-- Rational cube-tail main term. -/
def qCubeEMMain (x : ℚ) : ℚ :=
  1 / (2 * x ^ 2) + 1 / (2 * x ^ 3) + 1 / (4 * x ^ 4) - 1 / (12 * x ^ 6)

/-- Rational cube-tail positive remainder bound. -/
def qCubeEMBound (x : ℚ) : ℚ := 1 / (12 * x ^ 8)

/-- Lower rational enclosure of the square series at an endpoint. -/
def qSquareEMLowerAt (x : ℚ) (N : ℕ) : ℚ :=
  qSquareSeriesPartial x N + qSquareEMMain (x + (N : ℚ))

/-- Upper rational enclosure of the square series at an endpoint. -/
def qSquareEMUpperAt (x : ℚ) (N : ℕ) : ℚ :=
  qSquareSeriesPartial x N + qSquareEMMain (x + (N : ℚ)) +
    qSquareEMBound (x + (N : ℚ))

/-- Lower rational enclosure of the cube series at an endpoint. -/
def qCubeEMLowerAt (x : ℚ) (N : ℕ) : ℚ :=
  qCubeSeriesPartial x N + qCubeEMMain (x + (N : ℚ))

/-- Upper rational enclosure of the cube series at an endpoint. -/
def qCubeEMUpperAt (x : ℚ) (N : ℕ) : ℚ :=
  qCubeSeriesPartial x N + qCubeEMMain (x + (N : ℚ)) +
    qCubeEMBound (x + (N : ℚ))

/-- Rational lower enclosure for `f=1/S₂`. -/
def qSeriesFLower (x : ℚ) (N : ℕ) : ℚ := 1 / qSquareEMUpperAt x N

/-- Rational upper enclosure for `f=1/S₂`. -/
def qSeriesFUpper (x : ℚ) (N : ℕ) : ℚ := 1 / qSquareEMLowerAt x N

/-- Rational lower enclosure for `φ=2S₃/S₂²`. -/
def qSeriesPhiLower (x : ℚ) (N₂ N₃ : ℕ) : ℚ :=
  2 * qCubeEMLowerAt x N₃ / (qSquareEMUpperAt x N₂) ^ 2

/-- Rational upper enclosure for `φ=2S₃/S₂²`. -/
def qSeriesPhiUpper (x : ℚ) (N₂ N₃ : ℕ) : ℚ :=
  2 * qCubeEMUpperAt x N₃ / (qSquareEMLowerAt x N₂) ^ 2

/-- Exact rational lower corner used for the additive increment `Δ`. -/
def qSeriesBoxDeltaLower (box : RationalBox) : ℚ :=
  qSeriesFLower (box.xLo + box.yLo) 20 -
    qSeriesFUpper box.xLo 20 - qSeriesFUpper box.yLo 20

/-- Exact rational upper corner for `φ(a)` on the box. -/
def qSeriesBoxPhiUpper (box : RationalBox) : ℚ :=
  qSeriesPhiUpper box.xHi 20 20

/-- Exact rational upper corner for `f(b)` on the box. -/
def qSeriesBoxFUpper (box : RationalBox) : ℚ :=
  qSeriesFUpper box.yHi 20

/-- Exact rational upper corner for `φ(a+b)-φ(b)` on the box. -/
def qSeriesBoxGapUpper (box : RationalBox) : ℚ :=
  qSeriesPhiUpper (box.xHi + box.yHi) 20 20 -
    qSeriesPhiLower box.yLo 20 20

/-! ## Cast bridges from rational certificate arithmetic to the real series model -/

theorem cast_qReciprocalSquareTerm (x : ℚ) (k : ℕ) :
    ((qReciprocalSquareTerm x k : ℚ) : ℝ) =
      BetaCurvature.reciprocalSquareTerm (x : ℝ) k := by
  simp [qReciprocalSquareTerm, BetaCurvature.reciprocalSquareTerm]

theorem cast_qReciprocalCubeTerm (x : ℚ) (k : ℕ) :
    ((qReciprocalCubeTerm x k : ℚ) : ℝ) =
      BetaCurvature.reciprocalCubeTerm (x : ℝ) k := by
  simp [qReciprocalCubeTerm, BetaCurvature.reciprocalCubeTerm]

theorem cast_qSquareSeriesPartial (x : ℚ) (N : ℕ) :
    ((qSquareSeriesPartial x N : ℚ) : ℝ) =
      BetaCurvature.squareSeriesPartial (x : ℝ) N := by
  simp [qSquareSeriesPartial, qReciprocalSquareTerm,
    BetaCurvature.squareSeriesPartial, BetaCurvature.reciprocalSquareTerm]

theorem cast_qCubeSeriesPartial (x : ℚ) (N : ℕ) :
    ((qCubeSeriesPartial x N : ℚ) : ℝ) =
      BetaCurvature.cubeSeriesPartial (x : ℝ) N := by
  simp [qCubeSeriesPartial, qReciprocalCubeTerm,
    BetaCurvature.cubeSeriesPartial, BetaCurvature.reciprocalCubeTerm]

theorem cast_qSquareEMMain (x : ℚ) :
    ((qSquareEMMain x : ℚ) : ℝ) = BetaCurvature.squareEMMain (x : ℝ) := by
  simp [qSquareEMMain, BetaCurvature.squareEMMain]

theorem cast_qSquareEMBound (x : ℚ) :
    ((qSquareEMBound x : ℚ) : ℝ) = BetaCurvature.squareEMBound (x : ℝ) := by
  simp [qSquareEMBound, BetaCurvature.squareEMBound]

theorem cast_qCubeEMMain (x : ℚ) :
    ((qCubeEMMain x : ℚ) : ℝ) = BetaCurvature.cubeEMMain (x : ℝ) := by
  simp [qCubeEMMain, BetaCurvature.cubeEMMain]

theorem cast_qCubeEMBound (x : ℚ) :
    ((qCubeEMBound x : ℚ) : ℝ) = BetaCurvature.cubeEMBound (x : ℝ) := by
  simp [qCubeEMBound, BetaCurvature.cubeEMBound]

theorem cast_qSquareEMLowerAt (x : ℚ) (N : ℕ) :
    ((qSquareEMLowerAt x N : ℚ) : ℝ) =
      BetaCurvature.squareSeriesEMLowerAt (x : ℝ) N := by
  simp [qSquareEMLowerAt, BetaCurvature.squareSeriesEMLowerAt,
    cast_qSquareSeriesPartial, cast_qSquareEMMain]

theorem cast_qSquareEMUpperAt (x : ℚ) (N : ℕ) :
    ((qSquareEMUpperAt x N : ℚ) : ℝ) =
      BetaCurvature.squareSeriesEMUpperAt (x : ℝ) N := by
  simp [qSquareEMUpperAt, BetaCurvature.squareSeriesEMUpperAt,
    cast_qSquareSeriesPartial, cast_qSquareEMMain, cast_qSquareEMBound]

theorem cast_qCubeEMLowerAt (x : ℚ) (N : ℕ) :
    ((qCubeEMLowerAt x N : ℚ) : ℝ) =
      BetaCurvature.cubeSeriesEMLowerAt (x : ℝ) N := by
  simp [qCubeEMLowerAt, BetaCurvature.cubeSeriesEMLowerAt,
    cast_qCubeSeriesPartial, cast_qCubeEMMain]

theorem cast_qCubeEMUpperAt (x : ℚ) (N : ℕ) :
    ((qCubeEMUpperAt x N : ℚ) : ℝ) =
      BetaCurvature.cubeSeriesEMUpperAt (x : ℝ) N := by
  simp [qCubeEMUpperAt, BetaCurvature.cubeSeriesEMUpperAt,
    cast_qCubeSeriesPartial, cast_qCubeEMMain, cast_qCubeEMBound]

theorem cast_qSeriesFLower (x : ℚ) (N : ℕ) :
    ((qSeriesFLower x N : ℚ) : ℝ) =
      CurvatureFormalization.seriesFLower (x : ℝ) N := by
  simp [qSeriesFLower, CurvatureFormalization.seriesFLower, cast_qSquareEMUpperAt]

theorem cast_qSeriesFUpper (x : ℚ) (N : ℕ) :
    ((qSeriesFUpper x N : ℚ) : ℝ) =
      CurvatureFormalization.seriesFUpper (x : ℝ) N := by
  simp [qSeriesFUpper, CurvatureFormalization.seriesFUpper, cast_qSquareEMLowerAt]

theorem cast_qSeriesPhiLower (x : ℚ) (N₂ N₃ : ℕ) :
    ((qSeriesPhiLower x N₂ N₃ : ℚ) : ℝ) =
      CurvatureFormalization.seriesPhiLower (x : ℝ) (x : ℝ) N₂ N₃ := by
  simp [qSeriesPhiLower, CurvatureFormalization.seriesPhiLower,
    cast_qCubeEMLowerAt, cast_qSquareEMUpperAt]

theorem cast_qSeriesPhiUpper (x : ℚ) (N₂ N₃ : ℕ) :
    ((qSeriesPhiUpper x N₂ N₃ : ℚ) : ℝ) =
      CurvatureFormalization.seriesPhiUpper (x : ℝ) (x : ℝ) N₂ N₃ := by
  simp [qSeriesPhiUpper, CurvatureFormalization.seriesPhiUpper,
    cast_qCubeEMUpperAt, cast_qSquareEMLowerAt]

theorem cast_qSeriesBoxDeltaLower (box : RationalBox) :
    ((qSeriesBoxDeltaLower box : ℚ) : ℝ) =
      CurvatureFormalization.seriesBoxDeltaLower box 20 := by
  simp [qSeriesBoxDeltaLower, CurvatureFormalization.seriesBoxDeltaLower,
    cast_qSeriesFLower, cast_qSeriesFUpper]

theorem cast_qSeriesBoxPhiUpper (box : RationalBox) :
    ((qSeriesBoxPhiUpper box : ℚ) : ℝ) =
      CurvatureFormalization.seriesBoxPhiUpper box 20 20 := by
  simp [qSeriesBoxPhiUpper, CurvatureFormalization.seriesBoxPhiUpper, cast_qSeriesPhiUpper]

theorem cast_qSeriesBoxFUpper (box : RationalBox) :
    ((qSeriesBoxFUpper box : ℚ) : ℝ) =
      CurvatureFormalization.seriesBoxFUpper box 20 := by
  simp [qSeriesBoxFUpper, CurvatureFormalization.seriesBoxFUpper, cast_qSeriesFUpper]

theorem cast_qSeriesBoxGapUpper (box : RationalBox) :
    ((qSeriesBoxGapUpper box : ℚ) : ℝ) =
      CurvatureFormalization.seriesBoxGapUpper box 20 20 := by
  simp [qSeriesBoxGapUpper, CurvatureFormalization.seriesBoxGapUpper,
    cast_qSeriesPhiUpper, cast_qSeriesPhiLower]

/-- All four rational outward-rounding inequalities used by an `I` certificate. -/
def DirectIScalarEndpointBounds (r : DirectIScalarCornerRecord) : Prop :=
  ((r.deltaTicks : ℚ) / (DirectIScalarCornerRecord.grid : ℚ)) ≤
      qSeriesBoxDeltaLower r.box ∧
    qSeriesBoxPhiUpper r.box ≤
      ((r.phiTicks : ℚ) / (DirectIScalarCornerRecord.grid : ℚ)) ∧
    qSeriesBoxFUpper r.box ≤
      ((r.fTicks : ℚ) / (DirectIScalarCornerRecord.grid : ℚ)) ∧
    qSeriesBoxGapUpper r.box ≤
      ((r.gapTicks : ℚ) / (DirectIScalarCornerRecord.grid : ℚ))

theorem directIScalarEndpointBounds_cast (r : DirectIScalarCornerRecord)
    (h : DirectIScalarEndpointBounds r) :
    ((r.deltaTicks : ℝ) / (DirectIScalarCornerRecord.grid : ℝ)) ≤
        CurvatureFormalization.seriesBoxDeltaLower r.box 20 ∧
      CurvatureFormalization.seriesBoxPhiUpper r.box 20 20 ≤
        ((r.phiTicks : ℝ) / (DirectIScalarCornerRecord.grid : ℝ)) ∧
      CurvatureFormalization.seriesBoxFUpper r.box 20 ≤
        ((r.fTicks : ℝ) / (DirectIScalarCornerRecord.grid : ℝ)) ∧
      CurvatureFormalization.seriesBoxGapUpper r.box 20 20 ≤
        ((r.gapTicks : ℝ) / (DirectIScalarCornerRecord.grid : ℝ)) := by
  rcases h with ⟨hd, hp, hf, hg⟩
  constructor
  · have h' : ((r.deltaTicks : ℚ) / (DirectIScalarCornerRecord.grid : ℚ) : ℝ) ≤
        (qSeriesBoxDeltaLower r.box : ℝ) := by exact_mod_cast hd
    simpa [cast_qSeriesBoxDeltaLower] using h'
  constructor
  · have h' : (qSeriesBoxPhiUpper r.box : ℝ) ≤
        ((r.phiTicks : ℚ) / (DirectIScalarCornerRecord.grid : ℚ) : ℝ) := by exact_mod_cast hp
    simpa [cast_qSeriesBoxPhiUpper] using h'
  constructor
  · have h' : (qSeriesBoxFUpper r.box : ℝ) ≤
        ((r.fTicks : ℚ) / (DirectIScalarCornerRecord.grid : ℚ) : ℝ) := by exact_mod_cast hf
    simpa [cast_qSeriesBoxFUpper] using h'
  · have h' : (qSeriesBoxGapUpper r.box : ℝ) ≤
        ((r.gapTicks : ℚ) / (DirectIScalarCornerRecord.grid : ℚ) : ℝ) := by exact_mod_cast hg
    simpa [cast_qSeriesBoxGapUpper] using h'

/-- The interval endpoints are ordered and both lower coordinates are positive. -/
def DirectIScalarBoxGeometry (r : DirectIScalarCornerRecord) : Prop :=
  r.box.xLo ≤ r.box.xHi ∧ r.box.yLo ≤ r.box.yHi ∧
    0 < r.box.xLo ∧ 0 < r.box.yLo

instance (r : DirectIScalarCornerRecord) : Decidable (DirectIScalarEndpointBounds r) := by
  unfold DirectIScalarEndpointBounds
  infer_instance

instance (r : DirectIScalarCornerRecord) : Decidable (DirectIScalarBoxGeometry r) := by
  unfold DirectIScalarBoxGeometry
  infer_instance

/-- Boolean endpoint checker for exact rational data. -/
def directIScalarEndpointInputOK (r : DirectIScalarCornerRecord) : Bool :=
  decide (DirectIScalarBoxGeometry r ∧ DirectIScalarEndpointBounds r)

theorem directIScalarEndpointInputCheck_spec (r : DirectIScalarCornerRecord) :
    directIScalarEndpointInputOK r = true ↔
      DirectIScalarBoxGeometry r ∧ DirectIScalarEndpointBounds r := by
  simp [directIScalarEndpointInputOK]

/-- List-level completeness of the Boolean certificate checker. -/
theorem directIScalarEndpointInputCheck_spec_rows
    (rows : List DirectIScalarCornerRecord) :
    rows.all directIScalarEndpointInputOK = true ↔
      ∀ r ∈ rows, DirectIScalarBoxGeometry r ∧ DirectIScalarEndpointBounds r := by
  simp [List.all_eq_true, directIScalarEndpointInputOK]

/-- Convert a verified rational record into an actual sound series scalar leaf. -/
def directIScalarLeafOfRecord (r : DirectIScalarCornerRecord)
    (hm : DirectIScalarCornerRecord.ValidMargin r)
    (hg : DirectIScalarBoxGeometry r)
    (he : DirectIScalarEndpointBounds r) :
    SeriesScalarPositivityLeaf r.box := by
  let d : ℚ := (r.deltaTicks : ℚ) / (DirectIScalarCornerRecord.grid : ℚ)
  let p : ℚ := (r.phiTicks : ℚ) / (DirectIScalarCornerRecord.grid : ℚ)
  let f : ℚ := (r.fTicks : ℚ) / (DirectIScalarCornerRecord.grid : ℚ)
  let g : ℚ := (r.gapTicks : ℚ) / (DirectIScalarCornerRecord.grid : ℚ)
  have hdpos : 0 < (r.deltaTicks : ℚ) := by exact_mod_cast hm.1
  have hppos : 0 < (r.phiTicks : ℚ) := by exact_mod_cast hm.2.1
  have hfpos : 0 < (r.fTicks : ℚ) := by exact_mod_cast hm.2.2.1
  have hgpos : 0 < (r.gapTicks : ℚ) := by exact_mod_cast hm.2.2.2.1
  have hgrid : (0 : ℚ) < DirectIScalarCornerRecord.grid := by norm_num [DirectIScalarCornerRecord.grid]
  have hdp : 0 < d := div_pos hdpos hgrid
  have hpp : 0 < p := div_pos hppos hgrid
  have hfp : 0 < f := div_pos hfpos hgrid
  have hgp : 0 < g := div_pos hgpos hgrid
  have hmargin := DirectIScalarCornerRecord.normalizedCornerMargin_pos r hm
  have hgapNonneg : (0 : ℝ) ≤ (g : ℝ) := le_of_lt (by exact_mod_cast hgp)
  have hreal := directIScalarEndpointBounds_cast r he
  rcases hg with ⟨hxord, hyord, hxpos, hypos⟩
  refine {
    N₂ := 20
    N₃ := 20
    N₂_pos := by norm_num
    N₃_pos := by norm_num
    x_order := hxord
    y_order := hyord
    x_lo_pos := hxpos
    y_lo_pos := hypos
    deltaLower := d
    phiUpper := p
    fUpper := f
    gapUpper := g
    deltaLower_pos := hdp
    phiUpper_nonneg := le_of_lt hpp
    fUpper_nonneg := le_of_lt hfp
    corner_margin_pos := ?_
    delta_corner_bound := ?_
    phi_corner_bound := ?_
    f_corner_bound := ?_
    gap_corner_bound := ?_
  }
  · simpa [d, p, f, g, DirectIScalarCornerRecord.grid,
      max_eq_left hgapNonneg] using hmargin
  · simpa [d] using hreal.1
  · simpa [p] using hreal.2.1
  · simpa [f] using hreal.2.2.1
  · simpa [g] using hreal.2.2.2

/-- Any exact data row with verified margin and endpoints proves `I>0` on its box. -/
theorem directIScalarLeaf_positive (r : DirectIScalarCornerRecord)
    (hm : DirectIScalarCornerRecord.ValidMargin r)
    (hg : DirectIScalarBoxGeometry r)
    (he : DirectIScalarEndpointBounds r) :
    ∀ a b : ℝ, InRationalBox r.box a b → 0 < auxiliaryIOnSeriesModel a b := by
  exact (directIScalarLeafOfRecord r hm hg he).positive

end CurvatureFormalization

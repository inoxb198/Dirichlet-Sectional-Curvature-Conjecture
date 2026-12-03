import BetaCurvature.ConcavityScalarBound
import ArchiveCertificateData

/-!
# Exact rational audit interface for the compact `phi'' < 0` certificate.

All endpoint calculations are over `ℚ`.  The real-analysis layer is supplied
by `ConcavityScalarBound`, which proves the signed-tail interval inequalities.
The table records a ceiling of `10^18 * W_upper`, where `W` is the numerator
for `phi''`.  Every row is checked by exact rational evaluation, not floating
point arithmetic.
-/

namespace CurvatureFormalization

/-- A finite partial sum of the reciprocal `m`-power series over `ℚ`. -/
def qReciprocalPowerPartial (x : ℚ) (m N : ℕ) : ℚ :=
  ∑ k ∈ Finset.range N, 1 / (x + (k : ℚ)) ^ m

/-- Signed-tail main terms, rational versions of the functions in
`SharpTailEnclosures` and `FifthPowerTailEnclosure`. -/
def qS2EMMain (x : ℚ) : ℚ :=
  1 / x + 1 / (2 * x ^ 2) + 1 / (6 * x ^ 3) - 1 / (30 * x ^ 5)
def qS2EMBound (x : ℚ) : ℚ := 1 / (42 * x ^ 7)
def qS3EMMain (x : ℚ) : ℚ :=
  1 / (2 * x ^ 2) + 1 / (2 * x ^ 3) + 1 / (4 * x ^ 4) - 1 / (12 * x ^ 6)
def qS3EMBound (x : ℚ) : ℚ := 1 / (12 * x ^ 8)
def qS4EMMain (x : ℚ) : ℚ :=
  1 / (3 * x ^ 3) + 1 / (2 * x ^ 4) + 1 / (3 * x ^ 5) - 1 / (6 * x ^ 7)
def qS4EMBound (x : ℚ) : ℚ := 2 / (9 * x ^ 9)
def qS5EMMain (x : ℚ) : ℚ :=
  1 / (4 * x ^ 4) + 1 / (2 * x ^ 5) + 5 / (12 * x ^ 6) - 7 / (24 * x ^ 8)
def qS5EMBound (x : ℚ) : ℚ := 1 / (2 * x ^ 10)

def qS2EMLowerAt (x : ℚ) (N : ℕ) : ℚ :=
  qReciprocalPowerPartial x 2 N + qS2EMMain (x + (N : ℚ))
def qS2EMUpperAt (x : ℚ) (N : ℕ) : ℚ :=
  qS2EMLowerAt x N + qS2EMBound (x + (N : ℚ))
def qS3EMLowerAt (x : ℚ) (N : ℕ) : ℚ :=
  qReciprocalPowerPartial x 3 N + qS3EMMain (x + (N : ℚ))
def qS3EMUpperAt (x : ℚ) (N : ℕ) : ℚ :=
  qS3EMLowerAt x N + qS3EMBound (x + (N : ℚ))
def qS4EMLowerAt (x : ℚ) (N : ℕ) : ℚ :=
  qReciprocalPowerPartial x 4 N + qS4EMMain (x + (N : ℚ))
def qS4EMUpperAt (x : ℚ) (N : ℕ) : ℚ :=
  qS4EMLowerAt x N + qS4EMBound (x + (N : ℚ))
def qS5EMLowerAt (x : ℚ) (N : ℕ) : ℚ :=
  qReciprocalPowerPartial x 5 N + qS5EMMain (x + (N : ℚ))
def qS5EMUpperAt (x : ℚ) (N : ℕ) : ℚ :=
  qS5EMLowerAt x N + qS5EMBound (x + (N : ℚ))

/-- Exact rational interval-corner upper bound for `W = S₅S₂² - 3S₃S₄S₂ + 2S₃³`. -/
def qPhiSecondNumeratorUpper (xLo xHi : ℚ) : ℚ :=
  qS5EMUpperAt xLo 20 * (qS2EMUpperAt xLo 20) ^ 2
    - 3 * qS3EMLowerAt xHi 20 * qS4EMLowerAt xHi 20 * qS2EMLowerAt xHi 20
    + 2 * (qS3EMUpperAt xLo 20) ^ 3

/-- Coercion of the finite reciprocal-power partial sums to `ℝ`. -/
theorem cast_qReciprocalPowerPartial (x : ℚ) (m N : ℕ) :
    ((qReciprocalPowerPartial x m N : ℚ) : ℝ) =
      ∑ k ∈ Finset.range N, 1 / ((x : ℝ) + (k : ℝ)) ^ m := by
  simp [qReciprocalPowerPartial]

theorem cast_qS2EMMain (x : ℚ) :
    ((qS2EMMain x : ℚ) : ℝ) = BetaCurvature.squareEMMain (x : ℝ) := by
  simp [qS2EMMain, BetaCurvature.squareEMMain]
theorem cast_qS2EMBound (x : ℚ) :
    ((qS2EMBound x : ℚ) : ℝ) = BetaCurvature.squareEMBound (x : ℝ) := by
  simp [qS2EMBound, BetaCurvature.squareEMBound]
theorem cast_qS3EMMain (x : ℚ) :
    ((qS3EMMain x : ℚ) : ℝ) = BetaCurvature.cubeEMMain (x : ℝ) := by
  simp [qS3EMMain, BetaCurvature.cubeEMMain]
theorem cast_qS3EMBound (x : ℚ) :
    ((qS3EMBound x : ℚ) : ℝ) = BetaCurvature.cubeEMBound (x : ℝ) := by
  simp [qS3EMBound, BetaCurvature.cubeEMBound]
theorem cast_qS4EMMain (x : ℚ) :
    ((qS4EMMain x : ℚ) : ℝ) = BetaCurvature.fourthEMMain (x : ℝ) := by
  simp [qS4EMMain, BetaCurvature.fourthEMMain]
theorem cast_qS4EMBound (x : ℚ) :
    ((qS4EMBound x : ℚ) : ℝ) = BetaCurvature.fourthEMBound (x : ℝ) := by
  simp [qS4EMBound, BetaCurvature.fourthEMBound]
theorem cast_qS5EMMain (x : ℚ) :
    ((qS5EMMain x : ℚ) : ℝ) = BetaCurvature.fifthEMMain (x : ℝ) := by
  simp [qS5EMMain, BetaCurvature.fifthEMMain]
theorem cast_qS5EMBound (x : ℚ) :
    ((qS5EMBound x : ℚ) : ℝ) = BetaCurvature.fifthEMBound (x : ℝ) := by
  simp [qS5EMBound, BetaCurvature.fifthEMBound]

theorem cast_qS2EMLowerAt (x : ℚ) (N : ℕ) :
    ((qS2EMLowerAt x N : ℚ) : ℝ) =
      BetaCurvature.squareSeriesEMLowerAt (x : ℝ) N := by
  simp [qS2EMLowerAt, qReciprocalPowerPartial, BetaCurvature.squareSeriesEMLowerAt,
    BetaCurvature.squareSeriesPartial, BetaCurvature.reciprocalSquareTerm,
    cast_qS2EMMain]
theorem cast_qS2EMUpperAt (x : ℚ) (N : ℕ) :
    ((qS2EMUpperAt x N : ℚ) : ℝ) =
      BetaCurvature.squareSeriesEMUpperAt (x : ℝ) N := by
  simp [qS2EMUpperAt, BetaCurvature.squareSeriesEMUpperAt,
    BetaCurvature.squareSeriesEMLowerAt,
    cast_qS2EMLowerAt, cast_qS2EMBound]
theorem cast_qS3EMLowerAt (x : ℚ) (N : ℕ) :
    ((qS3EMLowerAt x N : ℚ) : ℝ) =
      BetaCurvature.cubeSeriesEMLowerAt (x : ℝ) N := by
  simp [qS3EMLowerAt, qReciprocalPowerPartial, BetaCurvature.cubeSeriesEMLowerAt,
    BetaCurvature.cubeSeriesPartial, BetaCurvature.reciprocalCubeTerm,
    cast_qS3EMMain]
theorem cast_qS3EMUpperAt (x : ℚ) (N : ℕ) :
    ((qS3EMUpperAt x N : ℚ) : ℝ) =
      BetaCurvature.cubeSeriesEMUpperAt (x : ℝ) N := by
  simp [qS3EMUpperAt, BetaCurvature.cubeSeriesEMUpperAt,
    BetaCurvature.cubeSeriesEMLowerAt,
    cast_qS3EMLowerAt, cast_qS3EMBound]
theorem cast_qS4EMLowerAt (x : ℚ) (N : ℕ) :
    ((qS4EMLowerAt x N : ℚ) : ℝ) =
      BetaCurvature.fourthSeriesEMLowerAt (x : ℝ) N := by
  simp [qS4EMLowerAt, qReciprocalPowerPartial, BetaCurvature.fourthSeriesEMLowerAt,
    BetaCurvature.fourthSeriesPartial, BetaCurvature.reciprocalFourthTerm,
    cast_qS4EMMain]
theorem cast_qS5EMUpperAt (x : ℚ) (N : ℕ) :
    ((qS5EMUpperAt x N : ℚ) : ℝ) =
      BetaCurvature.fifthSeriesEMUpperAt (x : ℝ) N := by
  simp [qS5EMUpperAt, qS5EMLowerAt, qReciprocalPowerPartial,
    BetaCurvature.fifthSeriesEMUpperAt, BetaCurvature.fifthSeriesPartial,
    BetaCurvature.reciprocalFifthTerm, cast_qS5EMMain, cast_qS5EMBound]

/-- Cast bridge for the exact W upper expression in the row table. -/
theorem cast_qPhiSecondNumeratorUpper (xLo xHi : ℚ) :
    ((qPhiSecondNumeratorUpper xLo xHi : ℚ) : ℝ) =
      BetaCurvature.phiSecondNumeratorEMUpper (xLo : ℝ) (xHi : ℝ) 20 20 20 20 := by
  simp [qPhiSecondNumeratorUpper, BetaCurvature.phiSecondNumeratorEMUpper,
    cast_qS5EMUpperAt, cast_qS2EMUpperAt,
    cast_qS3EMLowerAt, cast_qS4EMLowerAt, cast_qS2EMLowerAt, cast_qS3EMUpperAt]

/-- A compact concavity corner record with an exact ceiling of its rational W bound. -/
structure PhiSecondCornerRecord where
  xLo : ℚ
  xHi : ℚ
  depth : Nat
  upperTicks : Int
  deriving DecidableEq, Repr

namespace PhiSecondCornerRecord

def grid : ℚ := 1000000000000000000

def Valid (r : PhiSecondCornerRecord) : Prop :=
  (1 / 20 : ℚ) ≤ r.xLo ∧ r.xLo < r.xHi ∧ r.xHi ≤ 10 ∧
    r.upperTicks < 0 ∧
    qPhiSecondNumeratorUpper r.xLo r.xHi ≤ (r.upperTicks : ℚ) / grid

instance (r : PhiSecondCornerRecord) : Decidable (Valid r) := by
  unfold Valid
  infer_instance

def inputOK (r : PhiSecondCornerRecord) : Bool := decide (Valid r)

theorem inputCheck_spec (r : PhiSecondCornerRecord) :
    inputOK r = true ↔ Valid r := by simp [inputOK]

/-- A verified record implies the actual real endpoint W margin is negative. -/
theorem emMargin_neg (r : PhiSecondCornerRecord) (h : Valid r) :
    BetaCurvature.phiSecondNumeratorEMUpper (r.xLo : ℝ) (r.xHi : ℝ) 20 20 20 20 < 0 := by
  have hupper :
      BetaCurvature.phiSecondNumeratorEMUpper (r.xLo : ℝ) (r.xHi : ℝ) 20 20 20 20 ≤
        (r.upperTicks : ℝ) / (grid : ℝ) := by
    rw [← cast_qPhiSecondNumeratorUpper]
    exact_mod_cast h.2.2.2.2
  have hticks : (r.upperTicks : ℝ) < 0 := by exact_mod_cast h.2.2.2.1
  have hgrid : (0 : ℝ) < (grid : ℝ) := by norm_num [grid]
  have hratio : (r.upperTicks : ℝ) / (grid : ℝ) < 0 := div_neg_of_neg_of_pos hticks hgrid
  exact lt_of_le_of_lt hupper hratio

end PhiSecondCornerRecord

/-- Boolean checker evaluated by `native_decide` on blocks of rows. -/
def phiSecondCornerInputOK (r : PhiSecondCornerRecord) : Bool :=
  PhiSecondCornerRecord.inputOK r

theorem phiSecondCornerInputCheck_spec_rows (rows : List PhiSecondCornerRecord) :
    rows.all phiSecondCornerInputOK = true ↔ ∀ r ∈ rows, PhiSecondCornerRecord.Valid r := by
  simp [List.all_eq_true, phiSecondCornerInputOK, PhiSecondCornerRecord.inputOK]

/-- Enumerate interval leaves of a recursive exact-rational cover, in DFS order. -/
def archiveIntervalLeaves {lo hi : ℚ} :
    ArchiveCertificateData.RationalIntervalBisection lo hi → List (ℚ × ℚ)
  | .leaf a b => [(a, b)]
  | .split left right => archiveIntervalLeaves left ++ archiveIntervalLeaves right

/-- The recursive tree coverage theorem gives a point in one enumerated leaf. -/
theorem archive_cover_point_has_interval
    {lo hi : ℚ} (tree : ArchiveCertificateData.RationalIntervalBisection lo hi)
    {x : ℝ} (hcover : ArchiveCertificateData.RationalIntervalBisection.CoversPoint tree x) :
    ∃ interval : ℚ × ℚ, interval ∈ archiveIntervalLeaves tree ∧
      (interval.1 : ℝ) ≤ x ∧ x ≤ (interval.2 : ℝ) := by
  induction tree with
  | leaf a b =>
      rcases hcover with ⟨hlo, hhi⟩
      refine ⟨(a, b), ?_, hlo, hhi⟩
      simp [archiveIntervalLeaves]
  | @split lo hi left right ihLeft ihRight =>
      rcases hcover with hleft | hright
      · obtain ⟨interval, hmem, hlo, hhi⟩ := ihLeft hleft
        exact ⟨interval, List.mem_append.mpr (Or.inl hmem), hlo, hhi⟩
      · obtain ⟨interval, hmem, hlo, hhi⟩ := ihRight hright
        exact ⟨interval, List.mem_append.mpr (Or.inr hmem), hlo, hhi⟩

end CurvatureFormalization

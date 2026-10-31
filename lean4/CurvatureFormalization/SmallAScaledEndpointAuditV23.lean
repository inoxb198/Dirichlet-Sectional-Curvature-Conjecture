import CurvatureFormalization.PhiSecondConcavityGlobalV23
import CurvatureFormalization.DirectIScalarEndpointAudit
import CurvatureFormalization.ScaledRegionalScalarCertificatesV17

/-!
# Exact Rational Audit and Soundness Bridge for the Small-`a` Rescaled Certificates

This module defines the exact rational endpoint formulas used by the 10,567-row
`small_a_scaled_leaves.tsv` table, proves their cast bridges to the real series
model, and proves that any record passing the boolean checker `smallAScaledInputOK`
produces a sound `SmallAScaledScalarLeaf` via the global concavity and Taylor
bridges in `PhiSecondConcavityGlobalV23`.
-/

namespace CurvatureFormalization

open BetaCurvature

theorem cast_qS4EMUpperAt (x : ℚ) (N : ℕ) :
    ((qS4EMUpperAt x N : ℚ) : ℝ) =
      BetaCurvature.fourthSeriesEMUpperAt (x : ℝ) N := by
  simp [qS4EMUpperAt, BetaCurvature.fourthSeriesEMUpperAt,
    cast_qS4EMLowerAt, cast_qS4EMBound]

/-- Exact rational lower endpoint enclosure for `φ'(x)`. -/
def qPhiPrimeLower (x : ℚ) (N₂ N₃ N₄ : ℕ) : ℚ :=
  8 * (qS3EMLowerAt x N₃) ^ 2 / (qS2EMUpperAt x N₂) ^ 3 -
    6 * qS4EMUpperAt x N₄ / (qS2EMLowerAt x N₂) ^ 2

/-- Exact rational upper endpoint enclosure for `φ'(x)`. -/
def qPhiPrimeUpper (x : ℚ) (N₂ N₃ N₄ : ℕ) : ℚ :=
  8 * (qS3EMUpperAt x N₃) ^ 2 / (qS2EMLowerAt x N₂) ^ 3 -
    6 * qS4EMLowerAt x N₄ / (qS2EMUpperAt x N₂) ^ 2

theorem cast_qPhiPrimeLower (x : ℚ) (N₂ N₃ N₄ : ℕ) :
    ((qPhiPrimeLower x N₂ N₃ N₄ : ℚ) : ℝ) =
      phiPrimeSeriesIntervalLower (x : ℝ) (x : ℝ) N₂ N₃ N₄ := by
  simp [qPhiPrimeLower, phiPrimeSeriesIntervalLower,
    cast_qS3EMLowerAt, cast_qS2EMUpperAt, cast_qS4EMUpperAt, cast_qS2EMLowerAt]

theorem cast_qPhiPrimeUpper (x : ℚ) (N₂ N₃ N₄ : ℕ) :
    ((qPhiPrimeUpper x N₂ N₃ N₄ : ℚ) : ℝ) =
      phiPrimeSeriesIntervalUpper (x : ℝ) (x : ℝ) N₂ N₃ N₄ := by
  simp [qPhiPrimeUpper, phiPrimeSeriesIntervalUpper,
    cast_qS3EMUpperAt, cast_qS2EMLowerAt, cast_qS4EMLowerAt, cast_qS2EMUpperAt]

/-- Exact rational lower bound on `Δ(a, b) / a` over `box`. -/
def qSmallABoxDeltaRatioLower (box : RationalBox) : ℚ :=
  qSeriesPhiLower box.yLo 20 20 +
    box.xHi * (qPhiPrimeLower (box.xHi + box.yHi) 20 20 20 - 2) / 2

/-- Exact rational upper bound on `φ(a) / a` over `box`. -/
def qSmallABoxPhiRatioUpper (box : RationalBox) : ℚ :=
  if box.xLo = 0 then 2 else qSeriesPhiUpper box.xLo 20 20 / box.xLo

/-- Exact rational upper bound on `f(b)` over `box`. -/
def qSmallABoxFUpper (box : RationalBox) : ℚ :=
  qSeriesFUpper box.yHi 20

/-- Exact rational upper bound on `(φ(a + b) - φ(b)) / a` over `box`. -/
def qSmallABoxGapRatioUpper (box : RationalBox) : ℚ :=
  if box.xLo = 0 then
    qPhiPrimeUpper box.yLo 20 20 20
  else
    (qSeriesPhiUpper (box.yLo + box.xLo) 20 20 - qSeriesPhiLower box.yLo 20 20) / box.xLo

/-- One row from `small_a_scaled_leaves.tsv`. -/
structure SmallAScaledRecord where
  box : RationalBox
  deltaRatioLower : ℚ
  phiRatioUpper : ℚ
  fUpper : ℚ
  gapRatioUpper : ℚ
  deriving DecidableEq, Repr

namespace SmallAScaledRecord

/-- Full rational validity predicate for a small-`a` leaf record. -/
def Valid (r : SmallAScaledRecord) : Prop :=
  0 ≤ r.box.xLo ∧ r.box.xLo < r.box.xHi ∧
  0 < r.box.yLo ∧ r.box.yLo ≤ r.box.yHi ∧
  0 < r.deltaRatioLower ∧ 0 ≤ r.phiRatioUpper ∧ 0 ≤ r.fUpper ∧
  0 < r.deltaRatioLower ^ 2 - r.phiRatioUpper * r.fUpper * max r.gapRatioUpper 0 ∧
  qPhiPrimeLower (r.box.xHi + r.box.yHi) 20 20 20 ≤ 2 ∧
  r.deltaRatioLower ≤ qSmallABoxDeltaRatioLower r.box ∧
  qSmallABoxPhiRatioUpper r.box ≤ r.phiRatioUpper ∧
  qSmallABoxFUpper r.box ≤ r.fUpper ∧
  qSmallABoxGapRatioUpper r.box ≤ r.gapRatioUpper

def inputOK (r : SmallAScaledRecord) : Bool := decide (Valid r)

theorem inputCheck_spec (r : SmallAScaledRecord) :
    inputOK r = true ↔ Valid r := by simp [inputOK]

end SmallAScaledRecord

def smallAScaledInputOK (r : SmallAScaledRecord) : Bool :=
  SmallAScaledRecord.inputOK r

theorem smallAScaledInputCheck_spec_rows (rows : List SmallAScaledRecord) :
    rows.all smallAScaledInputOK = true ↔ ∀ r ∈ rows, SmallAScaledRecord.Valid r := by
  induction rows with
  | nil => simp [smallAScaledInputOK, SmallAScaledRecord.inputOK, SmallAScaledRecord.Valid]
  | cons r rs ih =>
      simp [smallAScaledInputOK, SmallAScaledRecord.inputOK, ih,
        and_assoc, and_left_comm, and_comm, List.mem_cons]

/-- Construct a proof-carrying `SmallAScaledScalarLeaf` from a verified `SmallAScaledRecord`. -/
def smallAScaledLeafOfRecord (r : SmallAScaledRecord) (h : SmallAScaledRecord.Valid r) :
    SmallAScaledScalarLeaf r.box := by
  rcases h with ⟨hxLoNonneg, hxLt, hyLoPos, hyLe, hdPos, hpNonneg, hfNonneg,
    hmargin, hppLe2, hdBound, hpBound, hfBound, hgBound⟩
  have hxHiPosQ : 0 < r.box.xHi := lt_of_le_of_lt hxLoNonneg hxLt
  have hyHiPosQ : 0 < r.box.yHi := lt_of_lt_of_le hyLoPos hyLe
  have hxLoNonnegR : (0 : ℝ) ≤ (r.box.xLo : ℝ) := by exact_mod_cast hxLoNonneg
  have hxHiPosR : (0 : ℝ) < (r.box.xHi : ℝ) := by exact_mod_cast hxHiPosQ
  have hyLoPosR : (0 : ℝ) < (r.box.yLo : ℝ) := by exact_mod_cast hyLoPos
  have hyHiPosR : (0 : ℝ) < (r.box.yHi : ℝ) := by exact_mod_cast hyHiPosQ
  refine {
    deltaRatioLower := r.deltaRatioLower
    phiRatioUpper := r.phiRatioUpper
    fUpper := r.fUpper
    gapRatioUpper := r.gapRatioUpper
    deltaRatioLower_pos := hdPos
    phiRatioUpper_nonneg := hpNonneg
    fUpper_nonneg := hfNonneg
    corner_margin_pos := by exact_mod_cast hmargin
    deltaRatio_lower_bound := ?_
    phiRatio_upper_bound := ?_
    f_upper_bound := ?_
    gapRatio_upper_bound := ?_
  }
  · intro a b hab ha
    rcases hab with ⟨haLo, haHi, hbLo, hbHi⟩
    have hb : 0 < b := lt_of_lt_of_le hyLoPosR hbLo
    have htaylor := additiveIncrement_div_a_lower_bound ha hb
    have hphiAtYLo := (phiSeriesModel_interval_bounds hyLoPosR le_rfl le_rfl 20 20
      (by norm_num) (by norm_num)).1
    have hphiMono := phiSeriesModel_le_of_le_positive hyLoPosR hb hbLo
    have hphiLower : ((qSeriesPhiLower r.box.yLo 20 20 : ℚ) : ℝ) ≤ phiSeriesModel b := by
      rw [cast_qSeriesPhiLower]
      exact le_trans hphiAtYLo hphiMono
    have hsumPosR : 0 < ((r.box.xHi + r.box.yHi : ℚ) : ℝ) := by
      push_cast
      linarith
    have hppAtHi := (phiPrimeSeriesModel_interval_bounds hsumPosR le_rfl le_rfl 20 20 20
      (by norm_num) (by norm_num) (by norm_num)).1
    have hppMono := phiPrimeSeriesModel_le_of_le_positive (add_pos ha hb)
      (by push_cast; linarith : a + b ≤ ((r.box.xHi + r.box.yHi : ℚ) : ℝ))
    have hppLower : ((qPhiPrimeLower (r.box.xHi + r.box.yHi) 20 20 20 : ℚ) : ℝ) ≤
        phiPrimeSeriesModel (a + b) := by
      rw [cast_qPhiPrimeLower]
      exact le_trans hppAtHi hppMono
    have hppLe2R : ((qPhiPrimeLower (r.box.xHi + r.box.yHi) 20 20 20 : ℚ) : ℝ) ≤ 2 := by
      exact_mod_cast hppLe2
    have hdBoundR : (r.deltaRatioLower : ℝ) ≤
        ((qSeriesPhiLower r.box.yLo 20 20 : ℚ) : ℝ) +
          (r.box.xHi : ℝ) * (((qPhiPrimeLower (r.box.xHi + r.box.yHi) 20 20 20 : ℚ) : ℝ) - 2) / 2 := by
      have h' : (r.deltaRatioLower : ℝ) ≤ (qSmallABoxDeltaRatioLower r.box : ℝ) := by
        exact_mod_cast hdBound
      simpa [qSmallABoxDeltaRatioLower] using h'
    nlinarith [htaylor, hphiLower, hppLower, hppLe2R, hdBoundR, haHi, ha]
  · intro a b hab ha
    rcases hab with ⟨haLo, haHi, hbLo, hbHi⟩
    by_cases hx0 : r.box.xLo = 0
    · have hpBoundR : (2 : ℝ) ≤ (r.phiRatioUpper : ℝ) := by
        have h' : (qSmallABoxPhiRatioUpper r.box : ℝ) ≤ (r.phiRatioUpper : ℝ) := by
          exact_mod_cast hpBound
        simpa [qSmallABoxPhiRatioUpper, hx0] using h'
      have hle2 : phiSeriesModel a / a ≤ 2 :=
        (div_le_iff₀ ha).2 (by linarith [phiSeriesModel_le_two_mul ha])
      exact le_trans hle2 hpBoundR
    · have hxLoPosQ : 0 < r.box.xLo := lt_of_le_of_ne hxLoNonneg (Ne.symm hx0)
      have hxLoPosR : (0 : ℝ) < (r.box.xLo : ℝ) := by exact_mod_cast hxLoPosQ
      have hanti := phiSeriesModel_div_self_antitone hxLoPosR haLo
      have hphiAtXLo := (phiSeriesModel_interval_bounds hxLoPosR le_rfl le_rfl 20 20
        (by norm_num) (by norm_num)).2
      have hdiv : phiSeriesModel (r.box.xLo : ℝ) / (r.box.xLo : ℝ) ≤
          ((qSeriesPhiUpper r.box.xLo 20 20 : ℚ) : ℝ) / (r.box.xLo : ℝ) := by
        rw [cast_qSeriesPhiUpper]
        exact div_le_div_of_nonneg_right hphiAtXLo (le_of_lt hxLoPosR)
      have hpBoundR : ((qSeriesPhiUpper r.box.xLo 20 20 : ℚ) : ℝ) / (r.box.xLo : ℝ) ≤
          (r.phiRatioUpper : ℝ) := by
        have h' : (qSmallABoxPhiRatioUpper r.box : ℝ) ≤ (r.phiRatioUpper : ℝ) := by
          exact_mod_cast hpBound
        simpa [qSmallABoxPhiRatioUpper, hx0] using h'
      exact le_trans hanti (le_trans hdiv hpBoundR)
  · intro a b hab
    rcases hab with ⟨_, _, hbLo, hbHi⟩
    have hfAtB := (fSeriesModel_interval_bounds hyLoPosR hbLo hbHi 20 20
      (by norm_num) (by norm_num)).2
    have hfBoundR : ((qSeriesFUpper r.box.yHi 20 : ℚ) : ℝ) ≤ (r.fUpper : ℝ) := by
      have h' : (qSmallABoxFUpper r.box : ℝ) ≤ (r.fUpper : ℝ) := by exact_mod_cast hfBound
      simpa [qSmallABoxFUpper] using h'
    rw [cast_qSeriesFUpper] at hfBoundR
    exact le_trans hfAtB hfBoundR
  · intro a b hab ha
    rcases hab with ⟨haLo, haHi, hbLo, hbHi⟩
    have hb : 0 < b := lt_of_lt_of_le hyLoPosR hbLo
    by_cases hx0 : r.box.xLo = 0
    · have hsec := (phiSeriesModel_secant_bounds hb (by linarith : b < a + b)).2
      have hsec' : (phiSeriesModel (a + b) - phiSeriesModel b) / a ≤ phiPrimeSeriesModel b := by
        simpa [add_sub_cancel_right] using hsec
      have hppMono := phiPrimeSeriesModel_le_of_le_positive hyLoPosR hbLo
      have hppAtYLo := (phiPrimeSeriesModel_interval_bounds hyLoPosR le_rfl le_rfl 20 20 20
        (by norm_num) (by norm_num) (by norm_num)).2
      have hgBoundR : ((qPhiPrimeUpper r.box.yLo 20 20 20 : ℚ) : ℝ) ≤ (r.gapRatioUpper : ℝ) := by
        have h' : (qSmallABoxGapRatioUpper r.box : ℝ) ≤ (r.gapRatioUpper : ℝ) := by
          exact_mod_cast hgBound
        simpa [qSmallABoxGapRatioUpper, hx0] using h'
      rw [cast_qPhiPrimeUpper] at hgBoundR
      exact le_trans hsec' (le_trans hppMono (le_trans hppAtYLo hgBoundR))
    · have hxLoPosQ : 0 < r.box.xLo := lt_of_le_of_ne hxLoNonneg (Ne.symm hx0)
      have hxLoPosR : (0 : ℝ) < (r.box.xLo : ℝ) := by exact_mod_cast hxLoPosQ
      have hgapB := phiSeriesModel_gap_antitone_right ha hyLoPosR hbLo
      have hdivB : (phiSeriesModel (a + b) - phiSeriesModel b) / a ≤
          (phiSeriesModel (a + (r.box.yLo : ℝ)) - phiSeriesModel (r.box.yLo : ℝ)) / a :=
        div_le_div_of_nonneg_right hgapB (le_of_lt ha)
      have hsecA := phiSeriesModel_secant_antitone_left hxLoPosR haLo hyLoPosR
      have hsumLoPosR : 0 < ((r.box.yLo + r.box.xLo : ℚ) : ℝ) := by
        push_cast; linarith
      have hphiAtSum := (phiSeriesModel_interval_bounds hsumLoPosR le_rfl le_rfl 20 20
        (by norm_num) (by norm_num)).2
      have hphiAtYLo := (phiSeriesModel_interval_bounds hyLoPosR le_rfl le_rfl 20 20
        (by norm_num) (by norm_num)).1
      have hnumBound : phiSeriesModel ((r.box.xLo : ℝ) + (r.box.yLo : ℝ)) -
          phiSeriesModel (r.box.yLo : ℝ) ≤
          ((qSeriesPhiUpper (r.box.yLo + r.box.xLo) 20 20 : ℚ) : ℝ) -
            ((qSeriesPhiLower r.box.yLo 20 20 : ℚ) : ℝ) := by
        rw [cast_qSeriesPhiUpper, cast_qSeriesPhiLower]
        have hcomm : ((r.box.yLo + r.box.xLo : ℚ) : ℝ) = (r.box.xLo : ℝ) + (r.box.yLo : ℝ) := by
          push_cast; ring
        rw [hcomm] at hphiAtSum
        linarith
      have hdivBound :
          (phiSeriesModel ((r.box.xLo : ℝ) + (r.box.yLo : ℝ)) -
            phiSeriesModel (r.box.yLo : ℝ)) / (r.box.xLo : ℝ) ≤
          (((qSeriesPhiUpper (r.box.yLo + r.box.xLo) 20 20 : ℚ) : ℝ) -
            ((qSeriesPhiLower r.box.yLo 20 20 : ℚ) : ℝ)) / (r.box.xLo : ℝ) :=
        div_le_div_of_nonneg_right hnumBound (le_of_lt hxLoPosR)
      have hgBoundR :
          (((qSeriesPhiUpper (r.box.yLo + r.box.xLo) 20 20 : ℚ) : ℝ) -
            ((qSeriesPhiLower r.box.yLo 20 20 : ℚ) : ℝ)) / (r.box.xLo : ℝ) ≤
          (r.gapRatioUpper : ℝ) := by
        have h' : (qSmallABoxGapRatioUpper r.box : ℝ) ≤ (r.gapRatioUpper : ℝ) := by
          exact_mod_cast hgBound
        simpa [qSmallABoxGapRatioUpper, hx0] using h'
      exact le_trans hdivB (le_trans hsecA (le_trans hdivBound hgBoundR))

/-- Lift leaf-list certification to `AllLeavesHaveSmallAScaledScalarLeaf` on a bisection tree. -/
theorem allLeavesHaveSmallAScaledScalarLeaf_of_leaf_list
    {xLo xHi yLo yHi : ℚ}
    (tree : ArchiveCertificateData.RationalBoxBisection xLo xHi yLo yHi)
    (h : ∀ box ∈ archiveBoxLeaves tree, Nonempty (SmallAScaledScalarLeaf box)) :
    ArchiveCertificateData.RationalBoxBisection.AllLeavesHaveSmallAScaledScalarLeaf tree := by
  induction tree with
  | leaf xl xh yl yh =>
      exact h { xLo := xl, xHi := xh, yLo := yl, yHi := yh } (by simp [archiveBoxLeaves])
  | splitX left right ihLeft ihRight =>
      exact ⟨ihLeft (fun b hb => h b (List.mem_append.mpr (Or.inl hb))),
        ihRight (fun b hb => h b (List.mem_append.mpr (Or.inr hb)))⟩
  | splitY lower upper ihLower ihUpper =>
      exact ⟨ihLower (fun b hb => h b (List.mem_append.mpr (Or.inl hb))),
        ihUpper (fun b hb => h b (List.mem_append.mpr (Or.inr hb)))⟩

/-- Convert a verified list of `SmallAScaledRecord`s matching `archiveBoxLeaves tree`
into `AllLeavesHaveSmallAScaledScalarLeaf tree`. -/
theorem allLeavesHaveSmallAScaledScalarLeaf_of_verified_rows
    {xLo xHi yLo yHi : ℚ}
    (tree : ArchiveCertificateData.RationalBoxBisection xLo xHi yLo yHi)
    (rows : List SmallAScaledRecord)
    (hvalid : rows.all smallAScaledInputOK = true)
    (hmatch : rows.map SmallAScaledRecord.box = archiveBoxLeaves tree) :
    ArchiveCertificateData.RationalBoxBisection.AllLeavesHaveSmallAScaledScalarLeaf tree := by
  apply allLeavesHaveSmallAScaledScalarLeaf_of_leaf_list tree
  intro box hbox
  rw [← hmatch] at hbox
  obtain ⟨r, hrMem, rfl⟩ := List.mem_map.mp hbox
  have hrValid := (smallAScaledInputCheck_spec_rows rows).mp hvalid r hrMem
  exact ⟨smallAScaledLeafOfRecord r hrValid⟩

end CurvatureFormalization

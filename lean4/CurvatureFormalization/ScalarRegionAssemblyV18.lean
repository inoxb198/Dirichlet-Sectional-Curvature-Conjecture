import CurvatureFormalization.ScalarRegionAssemblyV17
import CurvatureFormalization.SmallB4ScalarCertificatesV18

/-!
# Scalar global theorem with archived cover-level obligations

The central direct-I rectangles are already proved by exact endpoint replay.
The small-a and small-b regions below are no longer opaque region-level
positivity assumptions: they require a sound proof-carrying certificate on
all leaves of the exact archived bisection trees.  The small-square and analytic
tail regimes still appear as explicit residual lemmas because their archived
certificates have not been translated into the relevant Lean analytic schemas.
-/

namespace CurvatureFormalization

/-- Remaining proof obligations with interval regions represented by their
archived per-leaf covers instead of one global positivity hypothesis. -/
structure ArchivedScalarIResidualCertificatesV18 where
  smallSquare : ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 10 →
    0 < b → b ≤ (1 : ℝ) / 10 → 0 < auxiliaryIOnSeriesModel a b
  smallA01 : ArchiveCertificateData.RationalBoxBisection.AllLeavesHaveSmallAScaledScalarLeaf
    ArchiveCertificateData.auxiliaryISmallA01To1Cover
  smallA1To10 : ArchiveCertificateData.RationalBoxBisection.AllLeavesHaveSmallAScaledScalarLeaf
    ArchiveCertificateData.auxiliaryISmallA1To10Cover
  smallA10To100 : ArchiveCertificateData.RationalBoxBisection.AllLeavesHaveSmallAScaledScalarLeaf
    ArchiveCertificateData.auxiliaryISmallA10To100Cover
  smallB4Low : ArchiveCertificateData.RationalBoxCutCover.AllLeavesHaveSmallB4ScalarLeaf
    ArchiveCertificateData.auxiliaryIB4CorrectedCover
  smallB4High : ArchiveCertificateData.RationalBoxCutCover.AllLeavesHaveSmallB4ScalarLeaf
    ArchiveCertificateData.auxiliaryIB4PairingCover
  largeAModerateB : ∀ a b : ℝ, 100 ≤ a → (1 : ℝ) / 10 ≤ b → b ≤ 100 →
    0 < auxiliaryIOnSeriesModel a b
  largeASmallB : ∀ a b : ℝ, 100 ≤ a → 0 < b → b ≤ (1 : ℝ) / 10 →
    0 < auxiliaryIOnSeriesModel a b
  largeB : ∀ a b : ℝ, 0 < a → 100 ≤ b → 0 < auxiliaryIOnSeriesModel a b

/-- Assemble the actual direct-I rectangle theorems, the archived small-a and
small-b leaf-certificate families, the small-square theorem, and the residual
analytic tail theorems into positivity on the whole positive quadrant.

This theorem reduces the unresolved scalar proof to explicit leaf endpoint
fields for 10,533 + 33 + 1 small-a leaves and 11 + 18 small-b leaves, plus the
small-square and three analytic tail regions.  It does not treat the archive's
margin-only data as if they were analytic enclosures. -/
theorem auxiliaryI_positive_global_from_leaf_families_v18
    (R : ArchivedScalarIResidualCertificatesV18) :
    ∀ a b : ℝ, 0 < a → 0 < b → 0 < auxiliaryIOnSeriesModel a b := by
  intro a b ha hb
  by_cases hbLarge : 100 ≤ b
  · exact R.largeB a b ha hbLarge
  by_cases hbSmall : b ≤ (1 : ℝ) / 10
  · by_cases haSmallSquare : a ≤ (1 : ℝ) / 10
    · exact R.smallSquare a b ha haSmallSquare hb hbSmall
    · by_cases ha100 : a ≤ 100
      · by_cases hbLow : b ≤ (1 : ℝ) / 20
        · exact auxiliaryI_positive_on_b4_corrected_from_leaf_certificates
            R.smallB4Low a b (by linarith) ha100 hb hbLow
        · exact auxiliaryI_positive_on_b4_pairing_from_leaf_certificates
            R.smallB4High a b (by linarith) ha100 (by linarith) hbSmall
      · exact R.largeASmallB a b (by linarith) hb hbSmall
  have hbLower : (1 : ℝ) / 10 ≤ b := by linarith
  have hbUpper : b ≤ 100 := by linarith
  by_cases haLarge : 100 ≤ a
  · exact R.largeAModerateB a b haLarge hbLower hbUpper
  by_cases haTiny : a ≤ (1 : ℝ) / 20
  · by_cases hb1 : b ≤ 1
    · exact auxiliaryI_positive_on_smallA01_from_scaled_leaves
        R.smallA01 a b ha haTiny hbLower hb1
    · by_cases hb10 : b ≤ 10
      · exact auxiliaryI_positive_on_smallA1To10_from_scaled_leaves
          R.smallA1To10 a b ha haTiny (by linarith) hb10
      · exact auxiliaryI_positive_on_smallA10To100_from_scaled_leaves
          R.smallA10To100 a b ha haTiny (by linarith) hbUpper
  by_cases haNarrow : a ≤ (1 : ℝ) / 10
  · exact directIScalar_positive_on_a005
      (by exact_mod_cast (show (1 : ℝ) / 20 ≤ a by linarith))
      (by exact_mod_cast haNarrow)
      (by exact_mod_cast hbLower)
      (by exact_mod_cast hbUpper)
  · exact directIScalar_positive_on_mid100
      (by exact_mod_cast (show (1 : ℝ) / 10 ≤ a by linarith))
      (by exact_mod_cast (show a ≤ (100 : ℝ) by linarith))
      (by exact_mod_cast hbLower)
      (by exact_mod_cast hbUpper)

end CurvatureFormalization

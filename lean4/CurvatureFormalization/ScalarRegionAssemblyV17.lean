import CurvatureFormalization.DirectIScalarEndpointReplay

/-!
# Global scalar-inequality composition with explicit residual regional goals

The 41,229-row exact rational replay proves the direct-I inequality on
`[1/10,100]^2` and `[1/20,1/10] × [1/10,100]`.  This file connects those
actual theorems to the full positive quadrant and isolates the six remaining
regional Lean theorems.  The latter correspond to certificates in the archive;
they are deliberately hypotheses here until their analytic enclosures are
replayed in Lean, rather than being smuggled in as proved facts.
-/

namespace CurvatureFormalization

/--
Global positivity of the series-defined auxiliary expression, conditional on
the remaining region-specific proof terms.  The two direct-I boxes use the
actual theorem conclusions from `DirectIScalarEndpointReplay` and are not
repeated among the assumptions.
-/
theorem auxiliaryI_positive_global_from_region_certificates
    (hSmallSquare : ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 10 →
      0 < b → b ≤ (1 : ℝ) / 10 → 0 < auxiliaryIOnSeriesModel a b)
    (hSmallA : ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 20 →
      (1 : ℝ) / 10 ≤ b → b ≤ 100 → 0 < auxiliaryIOnSeriesModel a b)
    (hSmallB : ∀ a b : ℝ, (1 : ℝ) / 10 ≤ a → a ≤ 100 →
      0 < b → b ≤ (1 : ℝ) / 10 → 0 < auxiliaryIOnSeriesModel a b)
    (hLargeA : ∀ a b : ℝ, 100 ≤ a →
      (1 : ℝ) / 10 ≤ b → b ≤ 100 → 0 < auxiliaryIOnSeriesModel a b)
    (hLargeASmallB : ∀ a b : ℝ, 100 ≤ a →
      0 < b → b ≤ (1 : ℝ) / 10 → 0 < auxiliaryIOnSeriesModel a b)
    (hLargeB : ∀ a b : ℝ, 0 < a → 100 ≤ b →
      0 < auxiliaryIOnSeriesModel a b) :
    ∀ a b : ℝ, 0 < a → 0 < b → 0 < auxiliaryIOnSeriesModel a b := by
  intro a b ha hb
  by_cases hb100 : 100 ≤ b
  · exact hLargeB a b ha hb100
  by_cases hbSmall : b ≤ (1 : ℝ) / 10
  · by_cases ha100 : a ≤ 100
    · by_cases haSmall : a ≤ (1 : ℝ) / 10
      · exact hSmallSquare a b ha haSmall hb hbSmall
      · exact hSmallB a b (by linarith) ha100 hb hbSmall
    · exact hLargeASmallB a b (by linarith) hb hbSmall
  have hbLower : (1 : ℝ) / 10 ≤ b := by linarith
  have hbUpper : b ≤ 100 := by linarith
  by_cases haLarge : 100 ≤ a
  · exact hLargeA a b haLarge hbLower hbUpper
  by_cases haTiny : a ≤ (1 : ℝ) / 20
  · exact hSmallA a b ha haTiny hbLower hbUpper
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

/--
Named proof obligations matching the actual archived region decomposition.  Each
field is the theorem statement required from the corresponding certificate or
analytic regime; the bisection-tree coverage itself is already present in
`ArchiveCertificateData`.  This avoids compressing several nonidentical
certificate mechanisms into one misleading “small coordinate” assumption.
-/
structure ArchivedScalarIRegionTheorems where
  smallSquare : ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 10 →
    0 < b → b ≤ (1 : ℝ) / 10 → 0 < auxiliaryIOnSeriesModel a b
  smallA01 : ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 20 →
    (1 : ℝ) / 10 ≤ b → b ≤ 1 → 0 < auxiliaryIOnSeriesModel a b
  smallA1To10 : ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 20 →
    1 ≤ b → b ≤ 10 → 0 < auxiliaryIOnSeriesModel a b
  smallA10To100 : ∀ a b : ℝ, 0 < a → a ≤ (1 : ℝ) / 20 →
    10 ≤ b → b ≤ 100 → 0 < auxiliaryIOnSeriesModel a b
  smallB4Low : ∀ a b : ℝ, (1 : ℝ) / 10 ≤ a → a ≤ 100 →
    0 < b → b ≤ (1 : ℝ) / 20 → 0 < auxiliaryIOnSeriesModel a b
  smallB4High : ∀ a b : ℝ, (1 : ℝ) / 10 ≤ a → a ≤ 100 →
    (1 : ℝ) / 20 ≤ b → b ≤ (1 : ℝ) / 10 →
    0 < auxiliaryIOnSeriesModel a b
  largeAModerateB : ∀ a b : ℝ, 100 ≤ a →
    (1 : ℝ) / 10 ≤ b → b ≤ 100 → 0 < auxiliaryIOnSeriesModel a b
  largeASmallB : ∀ a b : ℝ, 100 ≤ a →
    0 < b → b ≤ (1 : ℝ) / 10 → 0 < auxiliaryIOnSeriesModel a b
  largeB : ∀ a b : ℝ, 0 < a → 100 ≤ b →
    0 < auxiliaryIOnSeriesModel a b

/--
Global positivity assembled from the *named archived regimes*.  The two
central rectangles are not fields: they are discharged by the exact rational
`directIScalar_positive_on_a005` and `directIScalar_positive_on_mid100` Lean
replay theorems.  This theorem is an assembly theorem, not a claim that the
other archive margins have already been replayed into those fields.
-/
theorem auxiliaryI_positive_global_from_archived_region_theorems
    (R : ArchivedScalarIRegionTheorems) :
    ∀ a b : ℝ, 0 < a → 0 < b → 0 < auxiliaryIOnSeriesModel a b := by
  intro a b ha hb
  by_cases hbLarge : 100 ≤ b
  · exact R.largeB a b ha hbLarge
  by_cases hbSmall : b ≤ (1 : ℝ) / 10
  · by_cases haSmallSquare : a ≤ (1 : ℝ) / 10
    · exact R.smallSquare a b ha haSmallSquare hb hbSmall
    · by_cases ha100 : a ≤ 100
      · by_cases hbLow : b ≤ (1 : ℝ) / 20
        · exact R.smallB4Low a b (by linarith) ha100 hb hbLow
        · exact R.smallB4High a b (by linarith) ha100
            (by linarith) hbSmall
      · exact R.largeASmallB a b (by linarith) hb hbSmall
  have hbLower : (1 : ℝ) / 10 ≤ b := by linarith
  have hbUpper : b ≤ 100 := by linarith
  by_cases haLarge : 100 ≤ a
  · exact R.largeAModerateB a b haLarge hbLower hbUpper
  by_cases haTiny : a ≤ (1 : ℝ) / 20
  · by_cases hb1 : b ≤ 1
    · exact R.smallA01 a b ha haTiny hbLower hb1
    · by_cases hb10 : b ≤ 10
      · exact R.smallA1To10 a b ha haTiny (by linarith) hb10
      · exact R.smallA10To100 a b ha haTiny (by linarith) hbUpper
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

/-- The exact two direct-I regions already discharged by the endpoint replay. -/
theorem auxiliaryI_positive_on_the_two_formalized_direct_regions :
    (∀ a b : ℝ, (1 : ℝ) / 10 ≤ a → a ≤ 100 →
      (1 : ℝ) / 10 ≤ b → b ≤ 100 → 0 < auxiliaryIOnSeriesModel a b) ∧
    (∀ a b : ℝ, (1 : ℝ) / 20 ≤ a → a ≤ (1 : ℝ) / 10 →
      (1 : ℝ) / 10 ≤ b → b ≤ 100 → 0 < auxiliaryIOnSeriesModel a b) := by
  constructor
  · intro a b haLo haHi hbLo hbHi
    exact directIScalar_positive_on_mid100
      (by exact_mod_cast haLo) (by exact_mod_cast haHi)
      (by exact_mod_cast hbLo) (by exact_mod_cast hbHi)
  · intro a b haLo haHi hbLo hbHi
    exact directIScalar_positive_on_a005
      (by exact_mod_cast haLo) (by exact_mod_cast haHi)
      (by exact_mod_cast hbLo) (by exact_mod_cast hbHi)

end CurvatureFormalization

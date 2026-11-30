import BetaCurvature.Core

/-!
# Region-coverage assembly for the global gap proof

This module formalizes the covering argument on `(0,∞)^2`.  Its hypotheses
are the regional positivity theorems proved analytically or by the rational
checker in the preprint; the module proves that these regions exhaust the
positive quadrant and hence that their conclusions assemble globally.
-/

namespace BetaCurvature

theorem global_gap_from_regional_certificates
    (G : ℝ → ℝ → ℝ)
    (hsmall : ∀ a b : ℝ, 0 < a → 0 < b →
      (a ≤ (1 : ℝ) / 100 ∨ b ≤ (1 : ℝ) / 100) → 0 < G a b)
    (hcompact : ∀ a b : ℝ,
      (1 : ℝ) / 100 ≤ a → a ≤ 10 →
      (1 : ℝ) / 100 ≤ b → b ≤ 10 → 0 < G a b)
    (hmixed : ∀ a b : ℝ,
      ((10 ≤ a ∧ a ≤ 1000 ∧ (1 : ℝ) / 100 ≤ b ∧ b ≤ 10) ∨
       (10 ≤ b ∧ b ≤ 1000 ∧ (1 : ℝ) / 100 ≤ a ∧ a ≤ 10)) →
      0 < G a b)
    (htail : ∀ a b : ℝ,
      ((1000 ≤ a ∧ (1 : ℝ) / 100 ≤ b ∧ b ≤ 10) ∨
       (1000 ≤ b ∧ (1 : ℝ) / 100 ≤ a ∧ a ≤ 10)) →
      0 < G a b)
    (hlarge : ∀ a b : ℝ, 10 ≤ a → 10 ≤ b → 0 < G a b) :
    ∀ a b : ℝ, 0 < a → 0 < b → 0 < G a b := by
  intro a b ha hb
  by_cases hasmall : a ≤ (1 : ℝ) / 100
  · exact hsmall a b ha hb (Or.inl hasmall)
  by_cases hbsmall : b ≤ (1 : ℝ) / 100
  · exact hsmall a b ha hb (Or.inr hbsmall)
  have haLower : (1 : ℝ) / 100 ≤ a := by linarith
  have hbLower : (1 : ℝ) / 100 ≤ b := by linarith
  by_cases ha10 : a ≤ 10
  · by_cases hb10 : b ≤ 10
    · exact hcompact a b haLower ha10 hbLower hb10
    · by_cases hb1000 : b ≤ 1000
      · exact hmixed a b (Or.inr ⟨by linarith, hb1000, haLower, ha10⟩)
      · exact htail a b (Or.inr ⟨by linarith, haLower, ha10⟩)
  · by_cases hb10 : b ≤ 10
    · by_cases ha1000 : a ≤ 1000
      · exact hmixed a b (Or.inl ⟨by linarith, ha1000, hbLower, hb10⟩)
      · exact htail a b (Or.inl ⟨by linarith, hbLower, hb10⟩)
    · exact hlarge a b (by linarith) (by linarith)

end BetaCurvature

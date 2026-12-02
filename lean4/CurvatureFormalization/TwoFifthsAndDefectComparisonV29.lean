import CurvatureFormalization.TwoFifthsDataV29
import CurvatureFormalization.DirectIScalarEndpointAudit
import CurvatureFormalization.AnalyticTailAndSmallSquareRegionsV23

/-!
# Global Proof of `φ(x) < (12/5)(x - f(x))` and `Δ(x,y) > (2/5) φ(x) φ(y)`

This module discharges Milestone 2 unconditionally on `(0, ∞)` and `(0, ∞)²`:
1. `phiSeriesModel_lt_twelve_fifths_sub_f`:
   `∀ {x : ℝ}, 0 < x → phiSeriesModel x < (12 / 5) * (x - fSeriesModel x)`
2. `additiveIncrement_gt_two_fifths_phi_mul`:
   `∀ x y : ℝ, 0 < x → 0 < y → (2 / 5) * phiSeriesModel x * phiSeriesModel y < additiveIncrement fSeriesModel x y`
-/

open BetaCurvature

namespace CurvatureFormalization

noncomputable section

/-! ### Part 1: Generic Soundness Lemmas for 1D Contiguous Covers and 2D Box Trees -/

/-- If `checkContiguous1D P lo hi L = true`, then any real `x ∈ [lo, hi]` lies in some
subinterval `(a, b)` of `L` satisfying `P a b = true`. -/
theorem exists_of_checkContiguous1D {P : ℚ → ℚ → Bool} :
    ∀ {L : List (ℚ × ℚ)} {lo hi : ℚ} {x : ℝ},
      checkContiguous1D P lo hi L = true →
      (lo : ℝ) ≤ x → x ≤ (hi : ℝ) →
      ∃ a b : ℚ, P a b = true ∧ (a : ℝ) ≤ x ∧ x ≤ (b : ℝ)
  | [], _, _, _, h, _, _ => by simp [checkContiguous1D] at h
  | [(a, b)], lo, hi, x, h, hlo, hhi => by
      simp only [checkContiguous1D, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hp⟩
      exact ⟨a, b, hp, hlo, hhi⟩
  | (a, b) :: (c, d) :: rest, lo, hi, x, h, hlo, hhi => by
      simp only [checkContiguous1D, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with ⟨⟨rfl, hp⟩, hrest⟩
      by_cases hxb : x ≤ (b : ℝ)
      · exact ⟨a, b, hp, hlo, hxb⟩
      · exact exists_of_checkContiguous1D (L := (c, d) :: rest) hrest (le_of_lt (lt_of_not_ge hxb)) hhi

/-- If `t.valid P xLo xHi yLo yHi = true`, then any real point `(x, y) ∈ [xLo, xHi] × [yLo, yHi]`
with `y ≤ x` lies in some leaf `(a, b, c, d)` of `t` with `P a b c d = true`. -/
theorem exists_leaf_of_V29BoxTree_valid {P : ℚ → ℚ → ℚ → ℚ → Bool} :
    ∀ {t : V29BoxTree} {xLo xHi yLo yHi : ℚ} {x y : ℝ},
      t.valid P xLo xHi yLo yHi = true →
      (xLo : ℝ) ≤ x → x ≤ (xHi : ℝ) →
      (yLo : ℝ) ≤ y → y ≤ (yHi : ℝ) →
      y ≤ x →
      ∃ a b c d : ℚ, P a b c d = true ∧
        (a : ℝ) ≤ x ∧ x ≤ (b : ℝ) ∧ (c : ℝ) ≤ y ∧ y ≤ (d : ℝ)
  | .leaf a b c d, xLo, xHi, yLo, yHi, x, y, hv, hxlo, hxhi, hylo, hyhi, _ => by
      simp only [V29BoxTree.valid, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hp⟩
      exact ⟨a, b, c, d, hp, hxlo, hxhi, hylo, hyhi⟩
  | .skip a b c d, xLo, xHi, yLo, yHi, x, y, hv, _, hxhi, hylo, _, hyx => by
      simp only [V29BoxTree.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hbc⟩
      have hbcR : (b : ℝ) < (c : ℝ) := by exact_mod_cast hbc
      linarith
  | .splitX a m b c d l r, xLo, xHi, yLo, yHi, x, y, hv, hxlo, hxhi, hylo, hyhi, hyx => by
      simp only [V29BoxTree.valid, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, hr⟩
      by_cases hxm : x ≤ (m : ℝ)
      · exact exists_leaf_of_V29BoxTree_valid hl hxlo hxm hylo hyhi hyx
      · exact exists_leaf_of_V29BoxTree_valid hr (le_of_lt (lt_of_not_ge hxm)) hxhi hylo hyhi hyx
  | .splitY a b c m d l u, xLo, xHi, yLo, yHi, x, y, hv, hxlo, hxhi, hylo, hyhi, hyx => by
      simp only [V29BoxTree.valid, Bool.and_eq_true, beq_iff_eq] at hv
      rcases hv with ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, hl⟩, hu⟩
      by_cases hym : y ≤ (m : ℝ)
      · exact exists_leaf_of_V29BoxTree_valid hl hxlo hxhi hylo hym hyx
      · exact exists_leaf_of_V29BoxTree_valid hu hxlo hxhi (le_of_lt (lt_of_not_ge hym)) hyhi hyx

/-! ### Part 2: Pointwise Rational Enclosure Bridges at `N = 10` -/

theorem qSeriesFLower_le_fSeriesModel {x : ℚ} (hx : 0 < x) :
    (qSeriesFLower x 10 : ℝ) ≤ fSeriesModel (x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have h := (series_model_EM_enclosure_on_interval hxR (le_refl _) (le_refl _) 10 10 (by norm_num) (by norm_num)).2.2.2.2.1
  rw [cast_qSeriesFLower]; simpa [seriesFLower] using h

theorem fSeriesModel_le_qSeriesFUpper {x : ℚ} (hx : 0 < x) :
    fSeriesModel (x : ℝ) ≤ (qSeriesFUpper x 10 : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have h := (series_model_EM_enclosure_on_interval hxR (le_refl _) (le_refl _) 10 10 (by norm_num) (by norm_num)).2.2.2.2.2.1
  rw [cast_qSeriesFUpper]; simpa [seriesFUpper] using h

theorem qSeriesPhiLower_le_phiSeriesModel {x : ℚ} (hx : 0 < x) :
    (qSeriesPhiLower x 10 10 : ℝ) ≤ phiSeriesModel (x : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have h := (series_model_EM_enclosure_on_interval hxR (le_refl _) (le_refl _) 10 10 (by norm_num) (by norm_num)).2.2.2.2.2.2.1
  rw [cast_qSeriesPhiLower]; simpa [seriesPhiLower] using h

theorem phiSeriesModel_le_qSeriesPhiUpper {x : ℚ} (hx : 0 < x) :
    phiSeriesModel (x : ℝ) ≤ (qSeriesPhiUpper x 10 10 : ℝ) := by
  have hxR : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
  have h := (series_model_EM_enclosure_on_interval hxR (le_refl _) (le_refl _) 10 10 (by norm_num) (by norm_num)).2.2.2.2.2.2.2
  rw [cast_qSeriesPhiUpper]; simpa [seriesPhiUpper] using h

/-! ### Part 3: Global Comparison `φ(x) < (12/5)(x - f(x))` on `(0, ∞)` -/

/-- Decidable rational leaf checker for `(12/5)(xLo - fHi(xLo)) > phiHi(xHi)`. -/
def phiHLeafCheck (xLo xHi : ℚ) : Bool :=
  decide (0 < xLo ∧ 0 < xHi ∧ (12 / 5 : ℚ) * (xLo - qSeriesFUpper xLo 10) > qSeriesPhiUpper xHi 10 10)

private theorem phiHLeavesV29_valid :
    checkContiguous1D phiHLeafCheck (1 / 100) 100 phiHLeavesV29 = true := by
  native_decide

/-- Unconditional global comparison: `φ(x) < (12/5)(x - f(x))` for all `x > 0`. -/
theorem phiSeriesModel_lt_twelve_fifths_sub_f {x : ℝ} (hx : 0 < x) :
    phiSeriesModel x < (12 / 5 : ℝ) * (x - fSeriesModel x) := by
  by_cases hsmall : x ≤ 1 / 100
  · have hphi : phiSeriesModel x ≤ 2 * x := phiSeriesModel_le_two_mul hx
    have hf : fSeriesModel x < x ^ 2 := fSeriesModel_lt_sq hx
    nlinarith
  · push_neg at hsmall
    by_cases hmid : x ≤ 100
    · obtain ⟨a, b, hp, hax, hxb⟩ := exists_of_checkContiguous1D (x := x) phiHLeavesV29_valid
        (by push_cast; linarith) (by push_cast; linarith)
      simp only [phiHLeafCheck, decide_eq_true_eq] at hp
      rcases hp with ⟨ha_pos, hb_pos, hineq⟩
      have hineqR : (qSeriesPhiUpper b 10 10 : ℝ) <
          (12 / 5 : ℝ) * ((a : ℝ) - (qSeriesFUpper a 10 : ℝ)) := by
        have hr := Rat.cast_lt (K := ℝ).mpr hineq
        push_cast at hr
        exact hr
      have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
      have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
      have hphi_le : phiSeriesModel x ≤ (qSeriesPhiUpper b 10 10 : ℝ) :=
        le_trans (phiSeriesModel_le_of_le_positive hx hbR hxb) (phiSeriesModel_le_qSeriesPhiUpper hb_pos)
      have hh_ge : (a : ℝ) - (qSeriesFUpper a 10 : ℝ) ≤ x - fSeriesModel x := by
        have h1 : (a : ℝ) - (qSeriesFUpper a 10 : ℝ) ≤ (a : ℝ) - fSeriesModel (a : ℝ) := by
          linarith [fSeriesModel_le_qSeriesFUpper ha_pos]
        exact le_trans h1 (sub_fSeriesModel_monotone haR hax)
      linarith
    · push_neg at hmid
      have h100q : (49 / 100 : ℚ) < 100 - qSeriesFUpper 100 10 := by native_decide
      have h100R : (49 / 100 : ℝ) < 100 - (qSeriesFUpper 100 10 : ℝ) := by
        have hr := Rat.cast_lt (K := ℝ).mpr h100q
        push_cast at hr
        exact hr
      have hf100 : fSeriesModel 100 ≤ (qSeriesFUpper 100 10 : ℝ) := by
        simpa using fSeriesModel_le_qSeriesFUpper (x := 100) (by norm_num)
      have hh_ge : (49 / 100 : ℝ) < x - fSeriesModel x := by
        have hmono := sub_fSeriesModel_monotone (by norm_num : (0 : ℝ) < 100) (le_of_lt hmid)
        linarith
      have hphi_lt : phiSeriesModel x < 1 := phiSeriesModel_lt_one hx
      linarith

/-! ### Part 4: Global Increment Bound `Δ(x,y) > (2/5) φ(x) φ(y)` on `(0, ∞)²` -/

/-- Decidable rational leaf checker for `fLo(xLo+yLo) - fHi(xLo) - fHi(yLo) > (2/5) φHi(xHi) φHi(yHi)`. -/
def twoFifthsLeafCheck (xLo xHi yLo yHi : ℚ) : Bool :=
  decide (0 < xLo ∧ 0 < xHi ∧ 0 < yLo ∧ 0 < yHi ∧
    qSeriesFLower (xLo + yLo) 10 - qSeriesFUpper xLo 10 - qSeriesFUpper yLo 10 >
      (2 / 5 : ℚ) * qSeriesPhiUpper xHi 10 10 * qSeriesPhiUpper yHi 10 10)

private theorem twoFifthsTree_valid_0_0 : twoFifthsTreeV29_0_0.valid twoFifthsLeafCheck (1/100) (1/10) (1/100) (1/10) = true := by native_decide
private theorem twoFifthsTree_valid_1_0 : twoFifthsTreeV29_1_0.valid twoFifthsLeafCheck (1/10) 1 (1/100) (1/10) = true := by native_decide
private theorem twoFifthsTree_valid_1_1 : twoFifthsTreeV29_1_1.valid twoFifthsLeafCheck (1/10) 1 (1/10) 1 = true := by native_decide
private theorem twoFifthsTree_valid_2_0 : twoFifthsTreeV29_2_0.valid twoFifthsLeafCheck 1 10 (1/100) (1/10) = true := by native_decide
private theorem twoFifthsTree_valid_2_1 : twoFifthsTreeV29_2_1.valid twoFifthsLeafCheck 1 10 (1/10) 1 = true := by native_decide
private theorem twoFifthsTree_valid_2_2 : twoFifthsTreeV29_2_2.valid twoFifthsLeafCheck 1 10 1 10 = true := by native_decide
private theorem twoFifthsTree_valid_3_0 : twoFifthsTreeV29_3_0.valid twoFifthsLeafCheck 10 100 (1/100) (1/10) = true := by native_decide
private theorem twoFifthsTree_valid_3_1 : twoFifthsTreeV29_3_1.valid twoFifthsLeafCheck 10 100 (1/10) 1 = true := by native_decide
private theorem twoFifthsTree_valid_3_2 : twoFifthsTreeV29_3_2.valid twoFifthsLeafCheck 10 100 1 10 = true := by native_decide
private theorem twoFifthsTree_valid_3_3 : twoFifthsTreeV29_3_3.valid twoFifthsLeafCheck 10 100 10 100 = true := by native_decide

private theorem twoFifths_of_leaf {a b c d : ℚ} {x y : ℝ}
    (hp : twoFifthsLeafCheck a b c d = true)
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ)) (hcy : (c : ℝ) ≤ y) (hyd : y ≤ (d : ℝ)) :
    (2 / 5 : ℝ) * phiSeriesModel x * phiSeriesModel y < additiveIncrement fSeriesModel x y := by
  simp only [twoFifthsLeafCheck, decide_eq_true_eq] at hp
  rcases hp with ⟨ha, hb, hc, hd, hineq⟩
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hx : 0 < x := lt_of_lt_of_le haR hax
  have hy : 0 < y := lt_of_lt_of_le hcR hcy
  have hineqR : (2 / 5 : ℝ) * (qSeriesPhiUpper b 10 10 : ℝ) * (qSeriesPhiUpper d 10 10 : ℝ) <
      (qSeriesFLower (a + c) 10 : ℝ) - (qSeriesFUpper a 10 : ℝ) - (qSeriesFUpper c 10 : ℝ) := by
    have hr := Rat.cast_lt (K := ℝ).mpr hineq
    push_cast at hr
    exact hr
  have hdelta_ge : (qSeriesFLower (a + c) 10 : ℝ) - (qSeriesFUpper a 10 : ℝ) - (qSeriesFUpper c 10 : ℝ) ≤
      additiveIncrement fSeriesModel x y := by
    have h1 : (qSeriesFLower (a + c) 10 : ℝ) - (qSeriesFUpper a 10 : ℝ) - (qSeriesFUpper c 10 : ℝ) ≤
        additiveIncrement fSeriesModel (a : ℝ) (c : ℝ) := by
      unfold additiveIncrement
      have hfsum := qSeriesFLower_le_fSeriesModel (add_pos ha hc)
      push_cast at hfsum
      linarith [fSeriesModel_le_qSeriesFUpper ha, fSeriesModel_le_qSeriesFUpper hc]
    have h2 : additiveIncrement fSeriesModel (a : ℝ) (c : ℝ) ≤ additiveIncrement fSeriesModel x (c : ℝ) :=
      additiveIncrement_mono_left haR hax hcR
    have h3 : additiveIncrement fSeriesModel x (c : ℝ) ≤ additiveIncrement fSeriesModel x y :=
      additiveIncrement_mono_right hx hcR hcy
    exact le_trans h1 (le_trans h2 h3)
  have hpx : phiSeriesModel x ≤ (qSeriesPhiUpper b 10 10 : ℝ) :=
    le_trans (phiSeriesModel_le_of_le_positive hx hbR hxb) (phiSeriesModel_le_qSeriesPhiUpper hb)
  have hpy : phiSeriesModel y ≤ (qSeriesPhiUpper d 10 10 : ℝ) :=
    le_trans (phiSeriesModel_le_of_le_positive hy hdR hyd) (phiSeriesModel_le_qSeriesPhiUpper hd)
  have hprod : (2 / 5 : ℝ) * phiSeriesModel x * phiSeriesModel y ≤
      (2 / 5 : ℝ) * (qSeriesPhiUpper b 10 10 : ℝ) * (qSeriesPhiUpper d 10 10 : ℝ) := by
    have hpx_nn : 0 ≤ phiSeriesModel x := le_of_lt (phiSeriesModel_pos hx)
    have hpy_nn : 0 ≤ phiSeriesModel y := le_of_lt (phiSeriesModel_pos hy)
    have h1 : phiSeriesModel x * phiSeriesModel y ≤
        (qSeriesPhiUpper b 10 10 : ℝ) * (qSeriesPhiUpper d 10 10 : ℝ) :=
      mul_le_mul hpx hpy hpy_nn (le_trans hpx_nn hpx)
    linarith
  linarith

private theorem twoFifths_compact_ordered {x y : ℝ}
    (hylo : (1 / 100 : ℝ) ≤ y) (hyx : y ≤ x) (hxhi : x ≤ 100) :
    (2 / 5 : ℝ) * phiSeriesModel x * phiSeriesModel y < additiveIncrement fSeriesModel x y := by
  by_cases hx1 : x ≤ 1 / 10
  · obtain ⟨a, b, c, d, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid twoFifthsTree_valid_0_0
      (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
    exact twoFifths_of_leaf hp h1 h2 h3 h4
  · push_neg at hx1
    by_cases hx2 : x ≤ 1
    · by_cases hy1 : y ≤ 1 / 10
      · obtain ⟨a, b, c, d, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid twoFifthsTree_valid_1_0
          (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
        exact twoFifths_of_leaf hp h1 h2 h3 h4
      · obtain ⟨a, b, c, d, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid twoFifthsTree_valid_1_1
          (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
        exact twoFifths_of_leaf hp h1 h2 h3 h4
    · push_neg at hx2
      by_cases hx3 : x ≤ 10
      · by_cases hy1 : y ≤ 1 / 10
        · obtain ⟨a, b, c, d, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid twoFifthsTree_valid_2_0
            (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
          exact twoFifths_of_leaf hp h1 h2 h3 h4
        · by_cases hy2 : y ≤ 1
          · obtain ⟨a, b, c, d, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid twoFifthsTree_valid_2_1
              (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
            exact twoFifths_of_leaf hp h1 h2 h3 h4
          · obtain ⟨a, b, c, d, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid twoFifthsTree_valid_2_2
              (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
            exact twoFifths_of_leaf hp h1 h2 h3 h4
      · push_neg at hx3
        by_cases hy1 : y ≤ 1 / 10
        · obtain ⟨a, b, c, d, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid twoFifthsTree_valid_3_0
            (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
          exact twoFifths_of_leaf hp h1 h2 h3 h4
        · by_cases hy2 : y ≤ 1
          · obtain ⟨a, b, c, d, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid twoFifthsTree_valid_3_1
              (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
            exact twoFifths_of_leaf hp h1 h2 h3 h4
          · by_cases hy3 : y ≤ 10
            · obtain ⟨a, b, c, d, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid twoFifthsTree_valid_3_2
                (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
              exact twoFifths_of_leaf hp h1 h2 h3 h4
            · obtain ⟨a, b, c, d, hp, h1, h2, h3, h4⟩ := exists_leaf_of_V29BoxTree_valid twoFifthsTree_valid_3_3
                (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith) hyx
              exact twoFifths_of_leaf hp h1 h2 h3 h4

/-- Unconditional global increment bound: `Δ(x, y) > (2/5) φ(x) φ(y)` for all `x, y > 0`. -/
theorem additiveIncrement_gt_two_fifths_phi_mul (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (2 / 5 : ℝ) * phiSeriesModel x * phiSeriesModel y < additiveIncrement fSeriesModel x y := by
  -- Reduce by symmetry to y ≤ x
  suffices hord : ∀ u v : ℝ, 0 < v → v ≤ u →
      (2 / 5 : ℝ) * phiSeriesModel u * phiSeriesModel v < additiveIncrement fSeriesModel u v by
    by_cases hle : y ≤ x
    · exact hord x y hy hle
    · rw [additiveIncrement_comm]
      have := hord y x hx (le_of_lt (lt_of_not_ge hle))
      linarith
  intro u v hv hvu
  have hu : 0 < u := lt_of_lt_of_le hv hvu
  -- Case 1: v ≤ 1/100
  by_cases hv_small : v ≤ 1 / 100
  · have hphiv_ub : phiSeriesModel v ≤ 2 * v := phiSeriesModel_le_two_mul hv
    have hfv_ub : fSeriesModel v < v ^ 2 := fSeriesModel_lt_sq hv
    have htaylor := fSeriesModel_taylor_lower_bound hv hu
    have htaylor' : v * phiSeriesModel u + v ^ 2 / 2 * phiPrimeSeriesModel (u + v) ≤
        fSeriesModel (u + v) - fSeriesModel u := by
      simpa [add_comm] using htaylor
    by_cases hu_small : u ≤ 1 / 10
    · -- φ(v) > (19/10) v via concavity
      have hq001 : (19 / 1000 : ℚ) < qSeriesPhiLower (1 / 100) 10 10 := by native_decide
      have h001R : (19 / 1000 : ℝ) < phiSeriesModel (1 / 100) := by
        have hr := Rat.cast_lt (K := ℝ).mpr hq001
        push_cast at hr
        exact lt_of_lt_of_le hr (by simpa using qSeriesPhiLower_le_phiSeriesModel (x := 1 / 100) (by norm_num))
      have hdiv := phiSeriesModel_div_self_antitone hv hv_small
      have hphiv_lb : (19 / 10 : ℝ) * v < phiSeriesModel v := by
        have h1 : (19 / 10 : ℝ) < phiSeriesModel (1 / 100) / (1 / 100 : ℝ) := by linarith
        have h2 : (19 / 10 : ℝ) < phiSeriesModel v / v := lt_of_lt_of_le h1 hdiv
        exact (lt_div_iff₀ hv).mp h2
      have hphiu_lb : (19 / 10 : ℝ) * v < phiSeriesModel u :=
        lt_of_lt_of_le hphiv_lb (phiSeriesModel_le_of_le_positive hv hu hvu)
      -- φ'(u + v) ≥ φ'(1/5) ≥ 38/25 > 3/2
      have h02 := (qPhiPrime30_bounds (by norm_num : (0 : ℚ) < 1 / 5)).1
      have hq38 : (38 / 25 : ℚ) ≤ qPhiPrimeLower30 (1 / 5) := by native_decide
      have h38R : (38 / 25 : ℝ) ≤ phiPrimeSeriesModel (1 / 5) := by
        have hr := Rat.cast_le (K := ℝ).mpr hq38
        push_cast at hr
        exact le_trans hr (by simpa using h02)
      have hphip_lb : (3 / 2 : ℝ) ≤ phiPrimeSeriesModel (u + v) := by
        have hanti := phiPrimeSeriesModel_le_of_le_positive (add_pos hu hv) (by linarith : u + v ≤ 1 / 5)
        linarith
      unfold additiveIncrement
      have hphiu_pos : 0 < phiSeriesModel u := phiSeriesModel_pos hu
      nlinarith
    · push_neg at hu_small
      have hq01 : (1 / 20 : ℚ) < qSeriesPhiLower (1 / 10) 10 10 := by native_decide
      have h01R : (1 / 20 : ℝ) < phiSeriesModel (1 / 10) := by
        have hr := Rat.cast_lt (K := ℝ).mpr hq01
        push_cast at hr
        exact lt_of_lt_of_le hr (by simpa using qSeriesPhiLower_le_phiSeriesModel (x := 1 / 10) (by norm_num))
      have hphiu_lb : (1 / 20 : ℝ) < phiSeriesModel u :=
        lt_of_lt_of_le h01R (phiSeriesModel_le_of_le_positive (by norm_num) hu (le_of_lt hu_small))
      have hphip_pos : 0 < phiPrimeSeriesModel (u + v) := phiPrimeSeriesModel_pos_all (add_pos hu hv)
      unfold additiveIncrement
      nlinarith
  · push_neg at hv_small
    -- Case 2: u ≥ 100
    by_cases hu_large : 100 ≤ u
    · -- MVT on h(z) = z - f(z) over [u, u + v]: h(u + v) - h(u) ≤ v * (1 - φ(u))
      let h : ℝ → ℝ := fun z => z - fSeriesModel z
      have hcont : ContinuousOn h (Set.Icc u (u + v)) := by
        intro z hz
        have hzpos : 0 < z := lt_of_lt_of_le hu hz.1
        exact ((hasDerivAt_id z).sub (fSeriesModel_hasDerivAt hzpos)).continuousAt.continuousWithinAt
      have hderiv : ∀ z ∈ Set.Ioo u (u + v), HasDerivAt h (1 - phiSeriesModel z) z := by
        intro z hz
        exact (hasDerivAt_id z).sub (fSeriesModel_hasDerivAt (lt_trans hu hz.1))
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h (fun z => 1 - phiSeriesModel z)
        (by linarith : u < u + v) hcont hderiv
      have hphi_le : phiSeriesModel u ≤ phiSeriesModel c :=
        phiSeriesModel_le_of_le_positive hu (lt_trans hu hc.1) (le_of_lt hc.1)
      have hh_diff : h (u + v) - h u ≤ v * (1 - phiSeriesModel u) := by
        have h1 : (h (u + v) - h u) / v = 1 - phiSeriesModel c := by
          simpa [add_sub_cancel_left] using hslope.symm
        have h2 : (h (u + v) - h u) / v ≤ 1 - phiSeriesModel u := by linarith
        linarith [(div_le_iff₀ hv).mp h2]
      have hdelta_ge : (v - fSeriesModel v) - v * (1 - phiSeriesModel u) ≤ additiveIncrement fSeriesModel u v := by
        unfold additiveIncrement; dsimp [h] at hh_diff; linarith
      have hh_v : (5 / 12 : ℝ) * phiSeriesModel v < v - fSeriesModel v := by
        have := phiSeriesModel_lt_twelve_fifths_sub_f hv; linarith
      have hone_sub : 1 - phiSeriesModel u ≤ 1 / (5 * u ^ 2) :=
        one_sub_phiSeriesModel_le_inv_five_sq (by linarith)
      have hphiu_lt1 : phiSeriesModel u < 1 := phiSeriesModel_lt_one hu
      have hq10 : (9 / 10 : ℚ) < qSeriesPhiLower 10 10 10 := by native_decide
      have h10R : (9 / 10 : ℝ) < phiSeriesModel 10 := by
        have hr := Rat.cast_lt (K := ℝ).mpr hq10
        push_cast at hr
        exact lt_of_lt_of_le hr (by simpa using qSeriesPhiLower_le_phiSeriesModel (x := 10) (by norm_num))
      have hkey : 12 * v / u ^ 2 < phiSeriesModel v := by
        by_cases hv10 : v ≤ 10
        · have hdiv := phiSeriesModel_div_self_antitone hv hv10
          have h1 : (9 / 100 : ℝ) < phiSeriesModel 10 / 10 := by linarith
          have h2 : (9 / 100 : ℝ) * v < phiSeriesModel v := (lt_div_iff₀ hv).mp (lt_of_lt_of_le h1 hdiv)
          have h3 : 12 * v / u ^ 2 ≤ (12 / 10000 : ℝ) * v := by
            rw [div_le_iff₀ (sq_pos_of_pos hu)]
            have hu2 : (10000 : ℝ) ≤ u ^ 2 := by nlinarith
            nlinarith
          linarith
        · push_neg at hv10
          have hphiv_ge : (9 / 10 : ℝ) < phiSeriesModel v :=
            lt_of_lt_of_le h10R (phiSeriesModel_le_of_le_positive (by norm_num) hv (le_of_lt hv10))
          have h3 : 12 * v / u ^ 2 ≤ 12 / 100 := by
            rw [div_le_iff₀ (sq_pos_of_pos hu)]; nlinarith
          linarith
      have hphiv_pos : 0 < phiSeriesModel v := phiSeriesModel_pos hv
      have hstep : v * (1 - phiSeriesModel u) ≤ v / (5 * u ^ 2) := by
        calc v * (1 - phiSeriesModel u) ≤ v * (1 / (5 * u ^ 2)) := mul_le_mul_of_nonneg_left hone_sub (le_of_lt hv)
          _ = v / (5 * u ^ 2) := by ring
      have hgap : (1 / 60 : ℝ) * phiSeriesModel v - v / (5 * u ^ 2) > 0 := by
        have : v / (5 * u ^ 2) = (12 * v / u ^ 2) / 60 := by ring
        linarith
      nlinarith
    -- Case 3: 1/100 ≤ v ≤ u ≤ 100
    · exact twoFifths_compact_ordered (le_of_lt hv_small) hvu (le_of_lt (lt_of_not_ge hu_large))

end
end CurvatureFormalization

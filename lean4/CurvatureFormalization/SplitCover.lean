import Mathlib

/-!
# Kernel-checkable recursive covers of rational rectangles

This module supplies a proof-producing structure for adaptive rectangle
subdivision.  A split node carries the order facts that its split coordinate
lies inside the parent interval.  The coverage theorem proves that every point
in the root box belongs to at least one leaf.  The theorem is infrastructure:
the supplied preprint's large leaf files have not yet been translated into a
`SplitCover` term, and no analytic leaf bounds are claimed here.
-/

namespace CurvatureFormalization

/-- A closed axis-aligned box with rational endpoints. -/
structure RationalBox where
  xLo : ℚ
  xHi : ℚ
  yLo : ℚ
  yHi : ℚ
  deriving Repr, DecidableEq

/-- Membership of a real point in the real interpretation of a rational box. -/
def InRationalBox (b : RationalBox) (x y : ℝ) : Prop :=
  (b.xLo : ℝ) ≤ x ∧ x ≤ (b.xHi : ℝ) ∧
  (b.yLo : ℝ) ≤ y ∧ y ≤ (b.yHi : ℝ)

/--
A recursively checked subdivision tree. `splitX` and `splitY` require the
split point to lie between the corresponding endpoints of the parent box.
Children inherit all other endpoints definitionally.
-/
inductive SplitCover : RationalBox → Type
  | leaf (b : RationalBox) : SplitCover b
  | splitX (b : RationalBox) (m : ℚ)
      (hlo : b.xLo ≤ m) (hhi : m ≤ b.xHi)
      (left : SplitCover { b with xHi := m })
      (right : SplitCover { b with xLo := m }) : SplitCover b
  | splitY (b : RationalBox) (m : ℚ)
      (hlo : b.yLo ≤ m) (hhi : m ≤ b.yHi)
      (lower : SplitCover { b with yHi := m })
      (upper : SplitCover { b with yLo := m }) : SplitCover b

/-- Every terminal leaf satisfies the supplied local certificate predicate. -/
def AllLeavesSatisfy : {b : RationalBox} → SplitCover b →
    (RationalBox → Prop) → Prop
  | _, .leaf b, P => P b
  | _, .splitX _ _ _ _ left right, P =>
      AllLeavesSatisfy left P ∧ AllLeavesSatisfy right P
  | _, .splitY _ _ _ _ lower upper, P =>
      AllLeavesSatisfy lower P ∧ AllLeavesSatisfy upper P

/-- A point of a parent box lies in at least one child after an `x` split. -/
theorem inBox_left_or_right_of_splitX
    {b : RationalBox} {m : ℚ}
    (hlo : b.xLo ≤ m) (hhi : m ≤ b.xHi)
    {x y : ℝ} (hxy : InRationalBox b x y) :
    InRationalBox { b with xHi := m } x y ∨
      InRationalBox { b with xLo := m } x y := by
  rcases hxy with ⟨hxlo, hxhi, hylo, hyhi⟩
  by_cases hxm : x ≤ (m : ℝ)
  · exact Or.inl ⟨hxlo, hxm, hylo, hyhi⟩
  · have hmx : (m : ℝ) ≤ x := le_of_lt (lt_of_not_ge hxm)
    have hloR : (b.xLo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlo
    exact Or.inr ⟨le_trans hloR hmx, hxhi, hylo, hyhi⟩

/-- A point of a parent box lies in at least one child after a `y` split. -/
theorem inBox_lower_or_upper_of_splitY
    {b : RationalBox} {m : ℚ}
    (hlo : b.yLo ≤ m) (hhi : m ≤ b.yHi)
    {x y : ℝ} (hxy : InRationalBox b x y) :
    InRationalBox { b with yHi := m } x y ∨
      InRationalBox { b with yLo := m } x y := by
  rcases hxy with ⟨hxlo, hxhi, hylo, hyhi⟩
  by_cases hym : y ≤ (m : ℝ)
  · exact Or.inl ⟨hxlo, hxhi, hylo, hym⟩
  · have hmy : (m : ℝ) ≤ y := le_of_lt (lt_of_not_ge hym)
    have hloR : (b.yLo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hlo
    exact Or.inr ⟨hxlo, hxhi, le_trans hloR hmy, hyhi⟩

/-!
If every terminal leaf has a pointwise positivity certificate, then the root
box inherits positivity. The theorem quantifies the target function and point
inside the motive; this makes the recursive dependencies explicit.
-/
theorem positive_on_split_cover
    {b : RationalBox} (tree : SplitCover b) :
    ∀ (G : ℝ → ℝ → ℝ),
      AllLeavesSatisfy tree
        (fun leaf => ∀ x y : ℝ, InRationalBox leaf x y → 0 < G x y) →
      ∀ x y : ℝ, InRationalBox b x y → 0 < G x y := by
  induction tree with
  | leaf box =>
      intro G hcert x y hin
      exact hcert x y hin
  | splitX box m hlo hhi left right ihLeft ihRight =>
      intro G hcert x y hin
      rcases hcert with ⟨hleft, hright⟩
      rcases inBox_left_or_right_of_splitX hlo hhi hin with h | h
      · exact ihLeft G hleft x y h
      · exact ihRight G hright x y h
  | splitY box m hlo hhi lower upper ihLower ihUpper =>
      intro G hcert x y hin
      rcases hcert with ⟨hlower, hupper⟩
      rcases inBox_lower_or_upper_of_splitY hlo hhi hin with h | h
      · exact ihLower G hlower x y h
      · exact ihUpper G hupper x y h


/--
Monotonicity of terminal-leaf predicates: any proof that each leaf satisfies
`P` can be mapped to proofs of `Q` whenever `P box → Q box` is available for
every terminal box.  This supports composition with proof-carrying analytic
leaf structures without weakening the cover theorem.
-/
theorem AllLeavesSatisfy_mono
    {b : RationalBox} (tree : SplitCover b)
    {P Q : RationalBox → Prop} (hPQ : ∀ leaf, P leaf → Q leaf)
    (hP : AllLeavesSatisfy tree P) : AllLeavesSatisfy tree Q := by
  induction tree with
  | leaf box => exact hPQ box hP
  | splitX box m hlo hhi left right ihLeft ihRight =>
      rcases hP with ⟨hleft, hright⟩
      exact ⟨ihLeft hleft, ihRight hright⟩
  | splitY box m hlo hhi lower upper ihLower ihUpper =>
      rcases hP with ⟨hlower, hupper⟩
      exact ⟨ihLower hlower, ihUpper hupper⟩

end CurvatureFormalization

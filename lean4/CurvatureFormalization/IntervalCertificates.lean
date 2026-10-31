import CurvatureFormalization.SplitCover

/-!
# Exact rational interval arithmetic and proof-carrying box covers

All arithmetic endpoints are rational, so endpoint comparisons reduce to exact
arithmetic.  The interval operations below have kernel proofs of soundness.
The `CertifiedPositivityCover` tree can therefore be populated with leaves whose
`lowerBound` is proved strictly positive and whose soundness proof establishes
that bound on the complete real box.  The archived trigamma leaves are *not yet*
instantiated by this module: their Euler--Maclaurin remainder enclosures still
have to be translated and proved.
-/

namespace CurvatureFormalization

/-- A closed rational interval with a proof that its endpoints are ordered. -/
structure RationalInterval where
  lo : ℚ
  hi : ℚ
  ordered : lo ≤ hi
  deriving Repr, DecidableEq

/-- Membership in a rational interval. -/
def InRationalInterval (I : RationalInterval) (x : ℚ) : Prop :=
  I.lo ≤ x ∧ x ≤ I.hi

/-- Addition of rational intervals. -/
def RationalInterval.add (I J : RationalInterval) : RationalInterval where
  lo := I.lo + J.lo
  hi := I.hi + J.hi
  ordered := add_le_add I.ordered J.ordered

/-- Negation of a rational interval. -/
def RationalInterval.neg (I : RationalInterval) : RationalInterval where
  lo := -I.hi
  hi := -I.lo
  ordered := neg_le_neg I.ordered

/-- Subtraction of rational intervals. -/
def RationalInterval.sub (I J : RationalInterval) : RationalInterval :=
  I.add J.neg

/-- A coarse but always sound absolute-value radius for a rational interval. -/
def RationalInterval.radius (I : RationalInterval) : ℚ :=
  max |I.lo| |I.hi|

/-- The symmetric interval `[-radius(I)*radius(J), radius(I)*radius(J)]`. -/
def RationalInterval.mulAbs (I J : RationalInterval) : RationalInterval where
  lo := -(I.radius * J.radius)
  hi := I.radius * J.radius
  ordered := by
    have hI : 0 ≤ I.radius := le_trans (abs_nonneg I.lo) (le_max_left _ _)
    have hJ : 0 ≤ J.radius := le_trans (abs_nonneg J.lo) (le_max_left _ _)
    nlinarith

/-- Every point of an interval is bounded in absolute value by its radius. -/
theorem RationalInterval.abs_le_radius
    {I : RationalInterval} {x : ℚ} (hx : InRationalInterval I x) :
    |x| ≤ I.radius := by
  rcases hx with ⟨hlo, hhi⟩
  have hLoAbs : |I.lo| ≤ I.radius := le_max_left _ _
  have hHiAbs : |I.hi| ≤ I.radius := le_max_right _ _
  have hleft : -I.radius ≤ I.lo := by
    have h := (abs_le.mp (le_refl |I.lo|)).1
    linarith
  have hright : I.hi ≤ I.radius := by
    exact le_trans (le_abs_self I.hi) hHiAbs
  have hbox : -I.radius ≤ x ∧ x ≤ I.radius :=
    ⟨le_trans hleft hlo, le_trans hhi hright⟩
  exact (abs_le).2 hbox

/-- Soundness of interval addition. -/
theorem RationalInterval.contains_add
    {I J : RationalInterval} {x y : ℚ}
    (hx : InRationalInterval I x) (hy : InRationalInterval J y) :
    InRationalInterval (I.add J) (x + y) := by
  rcases hx with ⟨hxl, hxu⟩
  rcases hy with ⟨hyl, hyu⟩
  exact ⟨add_le_add hxl hyl, add_le_add hxu hyu⟩

/-- Soundness of interval negation. -/
theorem RationalInterval.contains_neg
    {I : RationalInterval} {x : ℚ} (hx : InRationalInterval I x) :
    InRationalInterval I.neg (-x) := by
  rcases hx with ⟨hlo, hhi⟩
  exact ⟨neg_le_neg hhi, neg_le_neg hlo⟩

/-- Soundness of interval subtraction. -/
theorem RationalInterval.contains_sub
    {I J : RationalInterval} {x y : ℚ}
    (hx : InRationalInterval I x) (hy : InRationalInterval J y) :
    InRationalInterval (I.sub J) (x - y) := by
  have hneg := J.contains_neg hy
  have hadd := I.contains_add hx hneg
  simpa [RationalInterval.sub, sub_eq_add_neg] using hadd

/--
Soundness of the coarse product interval.  It deliberately uses absolute-value
radii rather than sign-sensitive endpoint products; that makes the proof small
and robust, at the cost of a wider enclosure.
-/
theorem RationalInterval.contains_mulAbs
    {I J : RationalInterval} {x y : ℚ}
    (hx : InRationalInterval I x) (hy : InRationalInterval J y) :
    InRationalInterval (I.mulAbs J) (x * y) := by
  have hxabs : |x| ≤ I.radius := I.abs_le_radius hx
  have hyabs : |y| ≤ J.radius := J.abs_le_radius hy
  have hradI : 0 ≤ I.radius := le_trans (abs_nonneg I.lo) (le_max_left _ _)
  have hradJ : 0 ≤ J.radius := le_trans (abs_nonneg J.lo) (le_max_left _ _)
  have habs : |x * y| ≤ I.radius * J.radius := by
    calc
      |x * y| = |x| * |y| := abs_mul x y
      _ ≤ I.radius * |y| := mul_le_mul_of_nonneg_right hxabs (abs_nonneg y)
      _ ≤ I.radius * J.radius := mul_le_mul_of_nonneg_left hyabs hradI
  have hprod := (abs_le).mp habs
  exact ⟨hprod.1, hprod.2⟩

/--
A positive-margin leaf certificate. `sound` is the proof obligation produced by
the interval evaluator: throughout this box, the real target is at least the
rational margin.  The structure does not pretend that an unverified numerical
margin is itself a proof.
-/
structure RationalPositivityLeaf (G : ℝ → ℝ → ℝ) where
  box : RationalBox
  lowerBound : ℚ
  lowerBound_pos : 0 < lowerBound
  sound : ∀ x y : ℝ, InRationalBox box x y → (lowerBound : ℝ) ≤ G x y

/-- Every certified leaf proves strict positivity on its entire box. -/
theorem RationalPositivityLeaf.positive
    {G : ℝ → ℝ → ℝ} (leaf : RationalPositivityLeaf G)
    {x y : ℝ} (hxy : InRationalBox leaf.box x y) : 0 < G x y := by
  have hm : (0 : ℝ) < (leaf.lowerBound : ℝ) := by exact_mod_cast leaf.lowerBound_pos
  exact lt_of_lt_of_le hm (leaf.sound x y hxy)


/-- The two-coordinate additive increment `Δ_f(a,b)`. -/
def additiveIncrement (f : ℝ → ℝ) (a b : ℝ) : ℝ :=
  f (a + b) - f a - f b

/-- The pointwise auxiliary expression certified in the scalar preprint. -/
def reciprocalTrigammaAuxiliaryI (f phi : ℝ → ℝ) (a b : ℝ) : ℝ :=
  (additiveIncrement f a b) ^ 2 -
    phi a * f b * (phi (a + b) - phi b)

/--
A fully proof-carrying regional certificate for the auxiliary scalar expression.
Every endpoint enclosure is a theorem field; the rational margin is checked
exactly. To turn the archived leaves into kernel-checked certificates, the
remaining work is to prove these endpoint fields from the trigamma series and
its Euler--Maclaurin remainder bounds.
-/
structure ScalarBoxCertificate (f phi : ℝ → ℝ) (box : RationalBox) where
  deltaLower : ℚ
  phiUpper : ℚ
  fUpper : ℚ
  gapUpper : ℚ
  deltaLower_pos : 0 < deltaLower
  phiUpper_nonneg : 0 ≤ phiUpper
  fUpper_nonneg : 0 ≤ fUpper
  gapUpper_nonneg : 0 ≤ gapUpper
  rational_margin_pos :
    0 < deltaLower ^ 2 - phiUpper * fUpper * gapUpper
  delta_lower_bound : ∀ a b : ℝ, InRationalBox box a b →
    (deltaLower : ℝ) ≤ additiveIncrement f a b
  phi_nonneg : ∀ a b : ℝ, InRationalBox box a b → 0 ≤ phi a
  phi_upper_bound : ∀ a b : ℝ, InRationalBox box a b → phi a ≤ phiUpper
  f_nonneg : ∀ a b : ℝ, InRationalBox box a b → 0 ≤ f b
  f_upper_bound : ∀ a b : ℝ, InRationalBox box a b → f b ≤ fUpper
  gap_nonneg : ∀ a b : ℝ, InRationalBox box a b →
    0 ≤ phi (a + b) - phi b
  gap_upper_bound : ∀ a b : ℝ, InRationalBox box a b →
    phi (a + b) - phi b ≤ gapUpper

/--
Soundness theorem for one rational interval leaf: the exact positive rational
corner margin and its proved endpoint enclosures imply `I(a,b)>0` at every point
of the real box. No floating-point or unchecked numerical comparison appears.
-/
theorem ScalarBoxCertificate.positive_on_box
    {f phi : ℝ → ℝ} {box : RationalBox}
    (cert : ScalarBoxCertificate f phi box) :
    ∀ a b : ℝ, InRationalBox box a b →
      0 < reciprocalTrigammaAuxiliaryI f phi a b := by
  intro a b hab
  let D : ℝ := cert.deltaLower
  let P : ℝ := cert.phiUpper
  let F : ℝ := cert.fUpper
  let G : ℝ := cert.gapUpper
  have hDpos : 0 < D := by
    show (0 : ℝ) < ((cert.deltaLower : ℚ) : ℝ)
    exact_mod_cast cert.deltaLower_pos
  have hPnonneg : 0 ≤ P := by
    show (0 : ℝ) ≤ ((cert.phiUpper : ℚ) : ℝ)
    exact_mod_cast cert.phiUpper_nonneg
  have hFnonneg : 0 ≤ F := by
    show (0 : ℝ) ≤ ((cert.fUpper : ℚ) : ℝ)
    exact_mod_cast cert.fUpper_nonneg
  have hGnonneg : 0 ≤ G := by
    show (0 : ℝ) ≤ ((cert.gapUpper : ℚ) : ℝ)
    exact_mod_cast cert.gapUpper_nonneg
  have hmargin : 0 < D ^ 2 - P * F * G := by
    show (0 : ℝ) < ((cert.deltaLower : ℚ) : ℝ) ^ 2 - ((cert.phiUpper : ℚ) : ℝ) * ((cert.fUpper : ℚ) : ℝ) * ((cert.gapUpper : ℚ) : ℝ)
    exact_mod_cast cert.rational_margin_pos
  have hD : D ≤ additiveIncrement f a b := cert.delta_lower_bound a b hab
  have hDeltaPos : 0 < additiveIncrement f a b := lt_of_lt_of_le hDpos hD
  have hDeltaSq : D ^ 2 ≤ (additiveIncrement f a b) ^ 2 := by
    nlinarith [sq_nonneg (additiveIncrement f a b - D)]
  have hphi0 : 0 ≤ phi a := cert.phi_nonneg a b hab
  have hphi : phi a ≤ P := cert.phi_upper_bound a b hab
  have hf0 : 0 ≤ f b := cert.f_nonneg a b hab
  have hf : f b ≤ F := cert.f_upper_bound a b hab
  have hgap0 : 0 ≤ phi (a + b) - phi b := cert.gap_nonneg a b hab
  have hgap : phi (a + b) - phi b ≤ G := cert.gap_upper_bound a b hab
  have hpf : phi a * f b ≤ P * F := by
    calc
      phi a * f b ≤ P * f b := mul_le_mul_of_nonneg_right hphi hf0
      _ ≤ P * F := mul_le_mul_of_nonneg_left hf hPnonneg
  have hpf0 : 0 ≤ phi a * f b := mul_nonneg hphi0 hf0
  have hprod :
      phi a * f b * (phi (a + b) - phi b) ≤ P * F * G := by
    calc
      phi a * f b * (phi (a + b) - phi b) ≤
          P * F * (phi (a + b) - phi b) :=
        mul_le_mul_of_nonneg_right hpf hgap0
      _ ≤ P * F * G :=
        mul_le_mul_of_nonneg_left hgap (mul_nonneg hPnonneg hFnonneg)
  have hI : D ^ 2 - P * F * G ≤
      reciprocalTrigammaAuxiliaryI f phi a b := by
    unfold reciprocalTrigammaAuxiliaryI
    unfold additiveIncrement at hDeltaSq ⊢
    nlinarith [hDeltaSq, hprod]
  exact lt_of_lt_of_le hmargin hI

/--
A proof-carrying recursive subdivision. Every leaf stores an exact positive
rational margin and a proof that the margin is a valid lower bound on that leaf.
-/
inductive CertifiedPositivityCover (G : ℝ → ℝ → ℝ) : RationalBox → Type
  | leaf {b : RationalBox} (lower : ℚ) (hpositive : 0 < lower)
      (hsound : ∀ x y : ℝ, InRationalBox b x y → (lower : ℝ) ≤ G x y) :
      CertifiedPositivityCover G b
  | splitX {b : RationalBox} (m : ℚ)
      (hlo : b.xLo ≤ m) (hhi : m ≤ b.xHi)
      (left : CertifiedPositivityCover G { b with xHi := m })
      (right : CertifiedPositivityCover G { b with xLo := m }) :
      CertifiedPositivityCover G b
  | splitY {b : RationalBox} (m : ℚ)
      (hlo : b.yLo ≤ m) (hhi : m ≤ b.yHi)
      (lower : CertifiedPositivityCover G { b with yHi := m })
      (upper : CertifiedPositivityCover G { b with yLo := m }) :
      CertifiedPositivityCover G b

/--
The root of a certified recursive cover inherits positivity from its leaves.
Both rational split locations and leaf margins are proof-carrying data checked
by Lean's kernel.
-/
theorem positive_on_certified_cover
    {G : ℝ → ℝ → ℝ} {b : RationalBox}
    (tree : CertifiedPositivityCover G b) :
    ∀ x y : ℝ, InRationalBox b x y → 0 < G x y := by
  induction tree with
  | leaf lower hpositive hsound =>
      intro x y hxy
      have hm : (0 : ℝ) < (lower : ℝ) := by exact_mod_cast hpositive
      exact lt_of_lt_of_le hm (hsound x y hxy)
  | splitX m hlo hhi left right ihLeft ihRight =>
      intro x y hxy
      rcases inBox_left_or_right_of_splitX hlo hhi hxy with hleft | hright
      · exact ihLeft x y hleft
      · exact ihRight x y hright
  | splitY m hlo hhi lower upper ihLower ihUpper =>
      intro x y hxy
      rcases inBox_lower_or_upper_of_splitY hlo hhi hxy with hlower | hupper
      · exact ihLower x y hlower
      · exact ihUpper x y hupper

end CurvatureFormalization

# Continuation v16: exterior-square identity and Lorentzian curvature chain

**Scope.** This document closes the concrete *mathematical* derivations from the rank-one matrix `C` to the exterior-square sum of squares, its Schur reduction, and the Lorentzian hypersurface curvature criterion. It is not a claim that the corresponding Lean sources have been compiled: this environment has neither `lean` nor `lake`. The exact-rational scalar certificates are a separate proof layer and are audited in the accompanying certificate archive.

Throughout, let `n ≥ 2`, let `A > 0`, let `d_i ≥ 0`, and put

\[
D=\operatorname{diag}(d_1,\ldots,d_n),\qquad
C=D-\frac{pp^\top}{A}.
\]

For an antisymmetric coordinate array, write `x_{ij}=-x_{ji}`, `x_{ii}=0`, and use the independent coordinates `x_{ij}` with `i<j`.

## 1. Exact entrywise exterior-square expansion

For any matrix `C`, the matrix of its second exterior power in the ordered-pair basis is

\[
(\wedge^2 C)_{ij,kl}=C_{ik}C_{jl}-C_{il}C_{jk},\qquad i<j,\;k<l.
\]

Here
\[
C_{ik}=d_i\mathbf 1_{i=k}-\frac{p_i p_k}{A}.
\]
Expanding the two products gives

\[
\begin{aligned}
(\wedge^2 C)_{ij,kl}
={}&d_i d_j(\mathbf 1_{i=k}\mathbf 1_{j=l}-\mathbf 1_{i=l}\mathbf 1_{j=k})\\
&-\frac1A\bigl(
 d_i\mathbf 1_{i=k}p_jp_l+p_i p_kd_j\mathbf 1_{j=l}
 -d_i\mathbf 1_{i=l}p_jp_k-p_i p_l d_j\mathbf 1_{j=k}
\bigr).
\end{aligned}
\]
The term quadratic in `ppᵀ/A` cancels exactly:
\[
\frac{p_ip_kp_jp_l-p_ip_lp_jp_k}{A^2}=0.
\]
Thus, with `H=2A I_{\wedge^2}-\wedge^2 C`,

\[
\boxed{
\begin{aligned}
H_{ij,kl}={}&(2A-d_id_j)(\mathbf 1_{i=k}\mathbf 1_{j=l}-\mathbf 1_{i=l}\mathbf 1_{j=k})\\
&+\frac1A\bigl(
 d_i\mathbf 1_{i=k}p_jp_l+p_ip_kd_j\mathbf 1_{j=l}
 -d_i\mathbf 1_{i=l}p_jp_k-p_ip_ld_j\mathbf 1_{j=k}
\bigr).
\end{aligned}}
\]
This is the entry formula formalized by `compound_rank_one_entry_identity` and `exterior_gap_entry_identity` in `RankOneGeometry.lean`.

## 2. Full quadratic-form identity (including every cross term)

Set
\[
U_i=\sum_{j>i}p_jx_{ij},\qquad
L_i=\sum_{j<i}p_jx_{ji}.
\]
The diagonal part of the entry formula contributes exactly
\[
\sum_{i<j}(2A-d_id_j)x_{ij}^2.
\]
For the rank-one correction, group terms by the shared index selected by the Kronecker delta:

- `d_i 1_{i=k} p_j p_l` sums the pairs with a common *first* index and contributes `d_i U_i²`;
- `p_i p_k d_j 1_{j=l}` sums the pairs with a common *second* index and contributes `d_j L_j²`;
- `-d_i 1_{i=l} p_j p_k` and `-p_i p_l d_j 1_{j=k}` each contribute one copy of `-d_i U_i L_i`; together their contribution is `-2d_iU_iL_i`.

There are no other cases: each Kronecker delta identifies the shared coordinate shown above, and the strict order constraints on the pair basis rule out the identity term's reversed-pair delta. Therefore the rank-one part grouped at coordinate `i` is
\[
\frac{d_i}{A}(U_i^2+L_i^2-2U_iL_i)=\frac{d_i}{A}(U_i-L_i)^2.
\]
Antisymmetry gives
\[
U_i-L_i=\sum_{j\ne i}p_jx_{ij},
\]
so the full identity is

\[
\boxed{
x^\top Hx=
\sum_{i<j}(2A-d_id_j)x_{ij}^2+
\frac1A\sum_{i=1}^n d_i\left(\sum_{j\ne i}p_jx_{ij}\right)^2.
}\tag{ES}
\]

This derivation is an identity, not an inequality; it requires only `A ≠ 0` to define `C`, and no sign condition on the `d_i`. Positivity of `A` and the `d_i` is used only later.

## 3. The concrete Schur reduction and its equality minimizers

Order the parameters so that `a=α₁ ≥ b=α₂ ≥ α₃ ≥ …`, and write `d_x=φ(x)`, `p_i²=f(α_i)(d_s-d_i)`, with `s=Σα_i`. The strict three-coordinate increment bound gives
\[
A\ge f(a+b+c)-f(a)-f(b)-f(c)>\tfrac12d_ad_c,
\]
so `2A-d_i d_j>0` for all `(i,j)≠(1,2)`. In particular, for every `j≥3`, the weights
\[
\eta_{1j}=2A-d_ad_j>0,\qquad \eta_{2j}=2A-d_bd_j>0
\]
are strictly positive.

In (ES), retain the two squares centred at indices 1 and 2, and drop the other nonnegative squares only after recording them in a nonnegative remainder. Reflecting the nuisance coordinates in the second block (`z_{2j}=-x_{2j}`) puts the two relevant blocks in the common form
\[
\sum_{j\ge3}\eta_{1j}z_{1j}^2+\frac{d_a}{A}\left(p_bx_{12}+\sum_{j\ge3}p_jz_{1j}\right)^2,
\]
\[
\sum_{j\ge3}\eta_{2j}z_{2j}^2+\frac{d_b}{A}\left(p_ax_{12}+\sum_{j\ge3}p_jz_{2j}\right)^2.
\]
The sign reflection does not change any diagonal mass or square.

For positive `A,d,η_j`, put `Q=Σ p_j²/η_j`. The weighted Cauchy--Schwarz inequality yields
\[
\left(\sum_jp_jz_j\right)^2\le
\left(\sum_j\frac{p_j^2}{\eta_j}\right)
\left(\sum_j\eta_jz_j^2\right)=QM.
\]
A direct scalar minimization then gives the sharp bound
\[
\boxed{
\sum_j\eta_jz_j^2+\frac dA\left(u+\sum_jp_jz_j\right)^2
\ge \frac{du^2}{A+dQ}.}
\tag{S}
\]
For completeness, equality is attained at
\[
z_j^*=-\frac{du\,p_j}{\eta_j(A+dQ)}.
\]
Indeed `Σp_j z_j^*=-duQ/(A+dQ)` and `Ση_j(z_j^*)²=d²u²Q/(A+dQ)²`, and substitution gives `du²/(A+dQ)`. Thus this is the exact minimum, not just a convenient Cauchy--Schwarz estimate.

With
\[
Q_1=\sum_{j\ge3}\frac{p_j^2}{2A-d_ad_j},\qquad
Q_2=\sum_{j\ge3}\frac{p_j^2}{2A-d_bd_j},
\]
(S) yields
\[
x^\top Hx\ge S_nx_{12}^2+R,\qquad
S_n=2A-d_ad_b+\frac{d_ap_b^2}{A+d_aQ_1}
+\frac{d_bp_a^2}{A+d_bQ_2},
\]
where `R` includes all remaining positive diagonal masses and the remaining nonnegative squares. This proves positive definiteness when `S_n>0`: if `x₁₂≠0`, the first term is positive; if `x₁₂=0`, every remaining nonzero pair coordinate appears in a strictly positive diagonal mass, so the full form is positive. This last zero-coordinate case is essential for the implication `S_n>0 ⇒ H ≻ 0`.

To instantiate the tail sums, let `t=Σ_{j≥3}α_j`, `q=Σ_{j≥3}f(α_j)`, and `c=α₃`. Since `d_j≤d_c`, `d_s-d_j≤d_s`, and `Σf(α_j)≤f(t)`,
\[
\begin{aligned}
Q_1&\le \sum_{j\ge3}\frac{d_sf(\alpha_j)}{2A-d_ad_c}
\le\frac{d_sf(t)}{2A-d_ad_c},\\
Q_2&\le\frac{d_sf(t)}{2A-d_bd_c}.
\end{aligned}
\]
The correction `d p²/(A+dQ)` is decreasing as a function of `Q≥0`; hence substituting these upper bounds gives `S_n ≥ L(a,b,t,c,q)`, with
\[
\begin{aligned}
L={}&2A-d_ad_b\\
&+\frac{d_af(b)(d_s-d_b)(2A-d_ad_c)}
{A(2A-d_ad_c)+d_ad_sf(t)}\\
&+\frac{d_bf(a)(d_s-d_a)(2A-d_bd_c)}
{A(2A-d_bd_c)+d_bd_sf(t)}.
\end{aligned}
\]
This is precisely the aggregate corner expression in `exteriorAggregateCornerGap`; the equality after denominator clearing is the identity `exterior_pair_gap_eq_aggregate_corner_gap`.

## 4. Construction of the Lorentzian hypersurface

Assume the scalar facts established in the main proof: `f>0`, `f' = φ>0`, strict superadditivity of `f` and `r=f/φ`, and the required `φ`-monotonicity. Define a smooth increasing primitive
\[
\chi(x)=\int_{1}^{x}\frac{du}{\sqrt{f(u)}}.
\]
The map
\[
\Phi:(0,\infty)^n\to\mathbb R^{n,1},\qquad
\Phi(\alpha)=\bigl(\chi(\alpha_1),\ldots,\chi(\alpha_n),\chi(s)\bigr),
\quad s=\sum_i\alpha_i,
\]
lands in Minkowski space with bilinear form
\[
\langle(x,t),(y,u)\rangle_L=x\cdot y-tu.
\]
Since `χ'(x)=1/√f(x)`, its coordinate tangents are
\[
\partial_i\Phi=\left(0,\ldots,\frac1{\sqrt{f(\alpha_i)}},\ldots,0;
\frac1{\sqrt{f(s)}}\right).
\]
Therefore
\[
\langle\partial_i\Phi,\partial_j\Phi\rangle_L
=\frac{\mathbf1_{i=j}}{f(\alpha_i)}-\frac1{f(s)}
=\psi_1(\alpha_i)\mathbf1_{i=j}-\psi_1(s),
\]
which is exactly the Dirichlet Fisher metric. Positive definiteness follows from `A=f(s)-Σf(α_i)>0`: for `z≠0`, Cauchy--Schwarz gives
\[
\left(\sum_iv_i z_i\right)^2\le
\left(\sum_iv_i^2\right)\left(\sum_i z_i^2\right)
< f(s)\sum_i z_i^2,
\]
so `zᵀ(I-vvᵀ/f(s))z>0` in the reparameterized graph coordinates `y_i=χ(α_i)`.

In those graph coordinates, the image is `y₀=h(y₁,…,y_n)` with
\[
h(y)=\chi\left(\sum_i\chi^{-1}(y_i)\right),\qquad
\partial_i h=\frac{v_i}{\sqrt{f(s)}},\quad v_i=\sqrt{f(\alpha_i)}.
\]
Set `A=f(s)-Σ_i v_i²`. A unit timelike normal is
\[
\nu=\frac1{\sqrt A}(v_1,\ldots,v_n,\sqrt{f(s)}),
\qquad \langle\nu,\nu\rangle_L=-1.
\]
Indeed it is orthogonal to each tangent `(e_i,v_i/√f(s))`, and its norm is `(Σv_i²-f(s))/A=-1`.

Differentiating the graph slope in `y` coordinates uses `∂_{y_j}α_i=v_i 1_{i=j}` and `∂_{y_j}s=v_j`, hence
\[
\partial_{ij}h=\frac1{2\sqrt{f(s)}}
\left(d_i\mathbf1_{i=j}-\frac{d_s}{f(s)}v_iv_j\right),
\quad d_i=\phi(\alpha_i),\;d_s=\phi(s).
\]
The Lorentzian second fundamental form is `-√f(s)/√A` times the Hessian of the graph. Reversing the normal changes its sign, so, up to this irrelevant orientation sign, its matrix is
\[
\frac1{2\sqrt A}B,\qquad B=D-\frac{d_s}{f(s)}vv^\top.
\]
The graph metric is `G=I-vvᵀ/f(s)`. Using `A=f(s)-vᵀv`, direct multiplication proves
\[
G^{-1}=I+\frac{vv^\top}{A}.
\]
Consequently
\[
G^{-1}B=D-\frac{v(v\odot\delta)^\top}{A},
\qquad \delta_i=d_s-d_i.
\]
Because `φ` is strictly increasing and `s>α_i`, each `δ_i>0`. Let `Λ=diag(√δ_i)` and `p_i=v_i√δ_i`. Entrywise calculation gives
\[
\boxed{\Lambda(G^{-1}B)\Lambda^{-1}=D-\frac{pp^\top}{A}=C.}
\]
Thus `C` has the same eigenvalues as the shape operator before the common factor `1/(2√A)`. To see those eigenvalues are positive, first note `G` is positive definite from `A>0`. Next, the weighted rank-one criterion makes `B` positive definite whenever
\[
\frac{d_s}{f(s)}\sum_i\frac{f(\alpha_i)}{d_i}
=\frac{1}{r(s)}\sum_i r(\alpha_i)<1;
\]
this is exactly strict superadditivity of `r`. Hence `G^{-1}B` is similar to the symmetric positive-definite matrix `G^{-1/2}BG^{-1/2}`, and all eigenvalues `μ_i` of `C` are positive.

## 5. Gauss equation and the curvature criterion

Let `μ₁≥μ₂≥…>0` be the eigenvalues of `C`. The principal curvatures, up to a common sign, are `κ_i=μ_i/(2√A)`. The ambient Lorentzian normal has norm `−1`; the Gauss equation therefore has the timelike sign
\[
K(e_i,e_j)=-\kappa_i\kappa_j=-\frac{\mu_i\mu_j}{4A}
\]
for a principal two-plane. For an arbitrary plane with unit simple bivector coordinates `x_{ij}`, the sectional curvature is the weighted quotient
\[
K(\Pi)=-\frac{\sum_{i<j}(\mu_i\mu_j)/(4A)\,x_{ij}^2}
{\sum_{i<j}x_{ij}^2}.
\]
It follows that the minimum is attained in the top two principal directions:
\[
\inf_\Pi K(\Pi)=-\frac{\mu_1\mu_2}{4A}.
\]
Equivalently, all sectional curvatures exceed `−1/2` exactly when `μ₁μ₂<2A`. Since the eigenvalues of `∧²C` are the products `μ_iμ_j`, this is equivalent to
\[
2A I_{\wedge^2}-\wedge^2C\succ0.
\]
Combining this criterion with (ES), the concrete Schur bound `S_n≥L`, and the scalar transfer `L≥L₀`, the only boundary input left in the theorem is the Beta gap `L₀>0`.

## 6. What is and is not closed by this continuation

The calculations above give the full human-checkable derivation of the exterior-square quadratic form and the differential-geometric chain that were previously only represented by entrywise Lean lemmas and geometric interfaces. The existing Lean modules already cover many of the individual algebraic steps (`lorentzian_tangent_pullback_identity`, Gram inverse, shape-operator entry formula, diagonal similarity, ordered-spectrum Gauss bound, scalar Schur bound, and aggregate corner identity). The new source-level composition `exterior_pair_schur_form_positive_of_superadditive_corner_gap_support` now carries the abstract superadditivity and tail estimates through to every nonzero support case, conditional on the stated order, denominator, and aggregate-corner hypotheses.

The package is **not** described as end-to-end Lean-verified: the full finite-index exterior-square contraction proof has not been compiler-checked here; the smooth hypersurface/Gauss argument has not been encoded in Lean; archived endpoint enclosures and special-function identification remain incompletely connected to every scalar leaf; and `lake build` cannot be run because this runtime has no Lean/Lake executable. These are formalization limitations, not claims that the conventional derivations above rely on floating-point sampling.

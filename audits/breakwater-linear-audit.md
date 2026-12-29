# Breakwater · adversarial audit of the linear zero count

29 December 2026 · private research review · AI analysis, no human referee or formal certification

## 1. Reconstructing the claim

[Huang–Tong–Wei, arXiv:2209.08232v2](https://arxiv.org/html/2209.08232v2#S3) (HTW), §2 and §3.1, (3.1)–(3.4), use zero-supported odd $H^1$ functions on $I=[-1,1]$. Restriction gives precisely $X=H^1_{0,\mathrm{odd}}(I)$, with norm $\|w'\|_2$. Their $H$ has kernel $1/(\pi(x-y))$ and their $M$ restricts to
$$
Kw-xKw(1),\qquad Kw=-\pi^{-1}\int_I w(y)\log|x-y|\,dy.
$$
Only the pinned result is extended by zero. HTW's $c(w)=Kw(1)$, $\lambda_n=\mu_n$ is the $n$th **largest** eigenvalue. Breakwater uses $w=\lambda M w$, so its $\lambda=1/\mu_n$ increases with $n$. HTW Theorems 3.3–3.4 and Corollary 3.5 already give regularity, simple zeros and simple eigenvalues. Corollary 3.10 gives at least $\lfloor n/2\rfloor$ zeros in $(0,1)$. The paragraph after its proof asks for exactly $n-1$, equivalently $n$ positive-half lobes. Neither pinned zero counts. This is the basic class only.

I checked v2 directly (19 June 2023). The [journal DOI](https://doi.org/10.1007/s00220-023-04784-9) confirms the bibliographic record. The publisher article and PDF were inaccessible during this review, so I cannot confirm final numbering or wording.

| Argument | Verdict from my reconstruction | Decisive test |
|---|---|---|
| Period $2R$ from $2$ to infinity | **Survives this review** | The positive slope identity keeps its constant term and works on both sides of the joined endpoint. |
| Exponent $p$ from $0$ to $1$ | **Survives this review** | Both parity kernels are positive as quadratic forms. The critical limit is taken at a zero of one fixed function. |

These verdicts concern mathematical validity within the stated scope. They do not resolve priority. I reviewed the periodic argument before opening the fractional argument. The [standalone proof](breakwater-linear-note.md) uses a second continuity estimate and treats the circle and line together.

## 2. Period argument

Line numbers P refer to the frozen [all-k theorem](../study/all-k/docs/THEOREM.md). Real functions suffice since the operator commutes with conjugation.

**P3, 7–14, 20, 43–47, 79–85 · Wrong space, sign or pin? Pass.** Write $W$ for the zero extension on one period or on the line. Its first weak derivative is the extension of $w'$, since the value traces vanish. There is no assertion that $W$ is globally $H^2$. The Hilbert multiplier is $-i\operatorname{sgn}\xi$, with $\xi=\pi m/R$ on the circle. $H_RW$ is even. Its negative odd primitive is periodic because the mean vanishes. On the line it equals $K w$ by differentiation and the value at zero. For $P$ subtracting the mean on $I$, $(M_Rw)'=-P H_R W$ on $I$. Both pins follow from oddness and subtraction. Hence
$$
\|M_Rw\|_X\le\|w\|_2,\qquad \|(M_Rw)''\|_{L^2(I)}\le\|w'\|_2 .
$$
The first extends to odd $L^2$ inputs, which gives compactness from $X$ by compact embedding. The second gives uniform $H^2(I)$ control by Poincaré. Pairing with $v'$ kills the constant and integration by parts gives $\langle H_R W',V\rangle$. Its multiplier $|\xi|$ gives symmetry and strict positivity. The circle's constant mode is excluded by oddness, and the point $\xi=0$ has zero Lebesgue measure on the line. Strict positivity here does not mean a uniform positive lower bound on the unit sphere.

**P87 · Can an endpoint concentration break continuity? The stronger assertion fails. The stated one passes.** Let $t=1/R$. For smooth odd data supported in $[-1+\delta,1-\delta]$, the difference
$$
(t/2)\cot(\pi ts/2)-1/(\pi s)
$$
extends continuously across $s=0$ and $t=0$ on $|s|\le 2-\delta$. The joint extension follows from $u\cot u=1+O(u^2)$. This proves continuity for each test function, including at $t=1$. Density and the operator bound above give strong continuity $L^2_{\rm odd}\to X$. For the $X$ unit ball take a finite $L^2$ net of radius $\eta$. The supremum of the difference on that ball is bounded by its maximum on the net plus $2\eta$. This proves exactly the needed norm continuity $X\to X$.

Here is an explicit stress test. Put $h_\epsilon=\epsilon^{-1/2}$ on $[1-2\epsilon,1-\epsilon]$, extend oddly and set the rest to zero. Its $L^2$ norm is $\sqrt2$. Compare $R=1$ and $R=1+\epsilon$ at $x=1-\epsilon u$, $1\le u\le2$. The opposite bump $y=-1+\epsilon v$ gives
$$
\sqrt\epsilon\,(H_1-H_{1+\epsilon})h_\epsilon(x)
\longrightarrow \pi^{-1}\int_1^2\left(\frac1{u+v}-\frac1{u+v+2}\right)dv>0
$$
uniformly there, by expanding cotangent near $\pi$. The same-side singular parts cancel; their difference is $O(\epsilon)$ in the kernel. Subtracting an interval mean changes the scaled expression by $O(\sqrt\epsilon)$ by the uniform $L^2$ bound. Thus the norm difference $L^2_{\rm odd}\to X$ need not tend to zero. This input family is outside the compact set used in P87. The standalone proof instead moves the derivative onto the input and uses square-integrability of logarithms at **both** corners.

**P89–97 · Missing constant or wrong frequency? Pass.** With $b=K_R w(1)$, $g=-b-H_RW+iW$, the coefficient at $m\ne0$ is $i(1+\operatorname{sgn}m)\widehat W_m$. Oddness gives $\widehat W_0=0$. Absolute Fourier summability follows from $H^1$ and Cauchy–Schwarz. There is no positive/negative frequency pair to contribute to the mean of the square, hence $(g^2)_0=b^2$. For $F=W^2/2$,
$$
\operatorname{Im}g^2=2F'/\lambda,\qquad
\operatorname{Re}g^2=b^2-(2/\lambda)H_R F'.
$$
The first holds on the gap because both sides vanish. No equation for $w'$ outside $I$ is needed. $F'$ is piecewise Hölder with zero values at the joins. The Hilbert transform has the continuous representative supplied by the Fourier identity, and the principal value is pointwise valid by Hölder subtraction.

**P92–97 · Wrong sign, factor two or second pole? Pass.** At a zero $z$, $g(z)=w'(z)/\lambda$ from inside. The derivative in $y$ of $(2R)^{-1}\cot(\pi(z-y)/(2R))$ is **positive** $\pi(4R^2)^{-1}\csc^2(\pi(z-y)/(2R))$. Integration by parts therefore gives a minus sign in $H_RF'$ and a plus sign in the square:
$$
w'(z)^2=\lambda^2 b^2+\frac{\pi\lambda}{2R^2}\int_{-R}^R F(y)\csc^2\!\left(\frac{\pi(z-y)}{2R}\right)dy .
$$
Excise a circle arc of radius $\delta$ around $z$. At $R=1,z=\pm1$ this deletes both end pieces. Each boundary term is $O(\delta^2/\delta)$, and the new integrand is bounded at both ends. At $R>1$ the outside side of an edge lies in the zero gap. As a normalization check use $R=1,w=\sin(n\pi x),z=0$. Integrating the squared modulus of the $2n$-term geometric sum gives $\int_{-1}^1\sin^2(n\pi y)/\sin^2(\pi y/2)\,dy=4n$. With $\lambda=n\pi,b=0$ the formula returns $(n\pi)^2$.

**P49–73, 97 · Could positivity disappear at infinity? Pass.** Pointwise convergence of positive slopes alone would be insufficient. For $q=1$ the upper Cauchy boundary is $-b-HW+iW$. The square minus $b^2$ has imaginary part $2F'/\lambda$ and decays at infinity. The Cauchy integral of $-2F'/(\pi\lambda)$ with denominator $z-y$ has this imaginary boundary value. Compact Hölder data give continuous boundary limits. The maximum principle for the imaginary difference and decay determine the analytic function. Integration by parts gives (4), and $F(y)=O(|y-z|^2)$ allows dominated vertical passage at every zero. This yields
$$
w'(z)^2=\lambda^2b^2+\frac{\lambda}{\pi}\int_I\frac{w(y)^2}{(z-y)^2}dy,
$$
exactly HTW (3.7), including one-sided derivatives. Independently, $(\pi/4R^2)\csc^2(\pi s/(2R))\to1/(\pi s^2)$ with a bound $C/s^2$ for $R\ge2$, consistent with this formula. Expansion of (4) at infinity gives (6) and $b\ne0$ on the line. No claim that $b_R\ne0$ for the whole path is needed. In fact $b_1=0$.

**P99 · Wrong index, crossing, loss of zeros? Pass.** The sine functions divided by $n\pi$ have unit derivative norm on $I$ and form a basis by odd Fourier expansion. $H_1\sin(n\pi x)=-\cos(n\pi x)$, so $M_1$ acts by $1/(n\pi)$. At any parameter two independent eigenvectors for the same eigenvalue admit a nonzero combination with slope zero at $0$, impossible above. Compact self-adjointness and injectivity on infinite-dimensional $X$ give an infinite list of positive eigenvalues tending to zero. Min–max bounds each ordered eigenvalue change by the operator norm change. At fixed $n$ the gaps to adjacent eigenvalues and zero are positive locally (omit the upper neighbor at $n=1$). No uniform gap in $n$ is assumed. Unit eigenvectors have $H^2(I)$ bounds locally since $\mu_n$ stays positive. Every sequence converging in parameter has a subsequence converging in $C^1(I)$ to a unit eigenfunction at the limiting index. This follows from the $1/2$-Hölder derivative bound and passage in $X$. Simplicity gives the limit up to sign. Around each of finitely many zeros, strict monotonicity persists. Opposite signs ensure a unique interior crossing. The fixed zeros at $0,1$ exclude any other crossing nearby. The complement has positive minimum absolute value. Connectedness proves the count.

**Extra quantitative check.** For $\|w\|_X=1$ and $M_Rw=\mu w$, the positive kernel in the standalone proof is at least $1/(4\pi)$ for $|z-y|\le2$, by $|\sin u|\le|u|$. Thus $|w'(z)|^2\ge\|w\|_2^2/(4\pi\mu)\ge\mu/(4\pi)$. Consecutive zeros have opposite slopes and $\|w''\|_2\le1/\mu$. Cauchy–Schwarz gives separation at least $\mu^3/\pi$, including from the pins. This is uniform along the compact path for each fixed index.

## 3. Fractional argument

Line numbers F refer to the frozen [fractional theory](../nonlocal-singularities/docs/THEORY.md). I use $a=1$ throughout. No finite partition, prescribed orientation or finite zero set from F22–26 can be assumed when starting with an eigenvector.

**F7–26, 40–44, 115 · Does differentiation change the spectrum or leave a divergent constant? Pass.** Derivatives identify $H^1_0(0,1)$ isometrically with mean-zero $L^2(0,1)$. Odd reflection of the original and even reflection of its derivative multiply squared norms by two. The extension has no jump in value. Write
$$
\ell_p(s)=c_p\frac{1-|s|^{1-p}}{1-p},\qquad \ell_1(s)=-\pi^{-1}\log|s|.
$$
The added constant annihilates odd inputs and even mean-zero derivatives. The derivative operator is the mean-zero compression of the symmetric kernel $\ell_p(x-y)+\ell_p(x+y)$ on the half-square. Indeed $(K_p h)'=K_p h'$ and $\int_0^1 (K_p h)'=b(h)$. By the mean value theorem $|\ell_p(s)|\le 2(\max c_p)|\log|s||$ for $0<|s|\le2$. This handles the reflected corner too. Extend these one-variable kernels by zero beyond $[-2,2]$. Dominated convergence in $L^2$ and translation continuity imply joint row continuity in $(p,x)$ by the triangle inequality, uniformly on the compact parameter square. Cauchy–Schwarz, mean subtraction and integration give norm continuity into $C^1[0,1]$. The compression is compact by square integrability. This establishes regularity before using any node information.

**F117–124 · Incorrect multiplier or lost mode? Pass.** With full odd extension $h$, twice the half-interval form is $-\int h'H_p h=\int hH_p h'$. For $0<p<1$, damping by $e^{-\epsilon |s|}$ yields the multiplier for $H_p\partial_x$
$$
2c_p\Gamma(1-p)\xi\operatorname{Im}(\epsilon-i\xi)^{p-1}
\longrightarrow 2c_p\Gamma(1-p)\cos(\pi p/2)|\xi|^p .
$$
The absolute value is bounded by $2c_p\Gamma(1-p)|\xi|^p$ for fixed $p$. Duplication gives $\Gamma(1-p)=2^{-p}\Gamma((1-p)/2)\Gamma(1-p/2)/\sqrt\pi$. Reflection cancels the remaining cosine, giving coefficient one. Physical integrals converge by local integrability on compact support, first for smooth data. Density extends the form, and $(1+\xi^2)|\widehat h|^2$ dominates it at both parameter ends. Thus (9) is strictly positive for nonzero data. At $p=0$, $c_0=1/2$ and differentiating $-|s|/2$ twice gives $-\delta_0$, so $M_0$ inverts the Dirichlet negative second derivative and has eigenvalues $(n\pi)^{-2}$. At $p=1$, $c_1=1/\pi$ gives the required logarithm.

**F48–87 · Can a sign-changing input make the defect negative? Pass.** The danger is that a pointwise positive kernel can have negative quadratic form. For fixed $x$, put $r=y-x,s=z-x$, $k(r)=\operatorname{sgn}(r)|r|^{-p}$. The unsymmetrized singularities $|r|^{-p}|r-s|^{-p}$ are integrable on bounded squares for $p<1$. Swapping $r,s$ in half of the second term gives
$$
Q_f=(H_p f)^2-2H_p(fH_p f),\qquad
\text{kernel}/c_p^2=k(-r)k(-s)-[k(-r)-k(-s)]k(r-s).
$$
Factor $|rs|^{-p}$ and let $u=\min(|r|,|s|)/\max(|r|,|s|)$. The two remainders are $A=1-(1-u^p)/(1-u)^p$ on the same side and $B=(1+u^p)/(1+u)^p-1$ across sides. The log Jacobian supplies $F_\pm(v)=e^{(1-p)v}f(x\pm e^v)$ in $L^1\cap L^2$. The symmetric and antisymmetric combinations diagonalize the form, each with factor $c_p^2/2$.

Writing $d_j=(p)_j/j!$, $s_j=j+p,t_j=j+1$, the binomial series is
$$
A=\sum_{j\ge0}d_j(u^{s_j}-(s_j/t_j)u^{t_j}),\quad
B=\sum_{j\ge0}(-1)^j d_j(u^{s_j}-(s_j/t_j)u^{t_j}).
$$
Thus $A+B$ keeps even $j$ and $A-B$ odd $j$, with factor two. In the log difference $v$, $u=e^{-|v|}$. Paired terms are nonnegative, bounded in sum at the origin and integrable by exponential decay at infinity. Monotone convergence gives $L^1$ convergence. The Fourier transform of each parenthesis is
$$
\frac{2s_j(t_j^2-s_j^2)}{(s_j^2+\xi^2)(t_j^2+\xi^2)}>0 .
$$
Plancherel now handles arbitrary signs. Even the stronger F78–87 follows from $j=0,1$ by comparison with $(1+\xi^2)^{-2}$ and duality against the translated log-coordinate test. Only $Q_f\ge0$ is used. No uniform strict bound as $p\to1$ is available from these two terms.

**F91–101 · Boundary singularity or circular regularity? Pass.** A $C^1$ eigenfunction $f$ extends to a Lipschitz function. For $0<p<1$, subtracting $G(x)$ before integration by parts gives
$$
D_pG=H_pG'=c_p p\int_{\mathbb R}\frac{G(x)-G(y)}{|x-y|^{1+p}}dy.
$$
The discarded inner boundary term is $O(\epsilon^{1-p})$ and the outer one decays. The convolution with the bounded compact weak derivative is continuous by local $L^1$ translation. Globally $fH_pf=-\mu(f^2)'/2-b f$ almost everywhere. Substituting this into $Q_f$ gives, on $I$,
$$
\mu^2 f'^2=b^2+Q_f-\mu D_p(f^2).
$$
At any zero the last term is strictly positive by integration against $f(y)^2$, including at a pin. The identity uses no advance knowledge of the number of zeros.

**F126–131 · Can a family of simple zeros converge to a double zero? Pass for this reason only.** Fix a $p=1$ eigenfunction $f$ and one of its zeros $z$. For $x\in I$ integrate over $|s|\le2$ and subtract $f(x)$ on that whole symmetric range, including the exterior of the support. The absolute integrand is bounded by $c_p\operatorname{Lip}(f)|s|^{1-p}$. This gives convergence to $H_1 f$ and uniform boundedness on $I$. In $H_p(fH_pf)(z)$ the input factor satisfies $|f(y)H_pf(y)|\le C|y-z|$. Hence dominated convergence gives $Q_{1,f}(z)\ge0$. We never substitute the critical eigenfunction into a subcritical eigen-equation. Only now apply the $p=1$ equation and integrate $H_1((f^2)')(z)$ by parts. The boundary quotient is $O(|y-z|)$, giving the claimed lower bound $b^2+(\mu/\pi)\int_I f(y)^2/(z-y)^2\,dy$ for $\mu^2 f'(z)^2$. HTW (3.7) gives equality independently.

**F103–111, 124, 131–135 · Orientation, ordering and auxiliary claims. Pass.** Slope at $1$ is injective on any eigenspace. The same min–max argument applies. Compactness of $M_p$ and norm continuity give subsequential convergence of unit eigenvectors in $X$ via $\mu_j f_j=M_p f_j+o_X(1)$. The eigen-equation and F115 upgrade this to $C^1$. Negative terminal slope fixes sign. The same neighborhood argument as P99 proves the count. For the optional sign check, dilation gives $2\int xf'Kf=-(1+\beta)\int fKf$, while substitution gives $-\mu\int f^2-4b\int xf$. Thus $\beta\mu\int f^2=(3-\beta)b\int xf$. The logarithmic dilation constant drops out by oddness. At $p=0$, $b=-\mu f'(1)>0$, so it stays positive. For $0<p<1$, adding $\mu(2fD_pf-D_p(f^2))$ to $b^2+Q_f$ gives $\mu^2(f'^2-2ff'')$, strictly positive by the squared-difference integral. Neither auxiliary fact is required for the enumeration.

## 4. Independence, indexing and next checks

The original periodic proof needs no fractional positivity theorem. The fractional proof needs no periodic product formula or HTW slope theorem. Either route can lose its special identity without defeating the other. Both need the same target identification, a continuous family of compact symmetric positive operators, simplicity, fixed-index spectral continuity, and persistence of simple pinned zeros under $C^1$ convergence. An error in that common reasoning could defeat both. The alternative continuity estimate in the standalone note also uses derivative coordinates. The original P87 avoids that dependency.

**Sloshing cross-check.** For $g=w'$ on $I$, differentiation is a unitary identification with even mean-zero $L^2(I)$. The pin is $b=\tfrac12\int_I Kg$ and $Kg-b=\mu g$. Conversely integrate $g$ from zero and use oddness to recover $Mw=\mu w$. For the lower half-plane, extend the potential by integrating $-\pi^{-1}\log\sqrt{(x-s)^2+y^2}$ against $g(s)$ and subtract $b$. Its outward derivative at $y=0^-$ is the Poisson limit $g$ on the aperture and zero outside. Its aperture trace is $\mu g$. Thus the Steklov parameter in $\partial_\nu U=\sigma U$ is $\sigma=1/\mu$, ordered increasingly **within positive even modes**. This uses the finite-energy formulation allowing an additive far-field constant. Conversely the derivative data have mean zero in that formulation (nonzero total flux produces logarithmically divergent energy), and a harmonic remainder with zero Neumann data and finite energy is constant by even reflection and the mean-value property for its gradient. HTW (3.6) makes each positive critical point a strict maximum and each negative one a strict minimum. Rolle gives at least one per lobe and the strict sign of $w''$ there precludes two. No zero of $w$ contributes a zero of $g$. Thus the equivalent boundary target is $n$ zeros on $(0,1)$ or $2n$ on $(-1,1)$. This does not count nodal domains in the fluid.

**Review record.** Two GPT-6.3 Astra reviewers ran in persistent mode on Codex Biz 5 and Biz 3, each assigned a different original argument without the other report. Their [periodic](periodic-referee.md) and [fractional](fractional-referee.md) reports both return “survives this review.” The periodic reviewer also found a smooth version of the endpoint concentration test. These are same-model checks with correlated error risk. No repair was required. The standalone note is an alternative presentation.

**Lean feasibility.** Lean 4.35.0 runs locally. A bare workspace test of `import Mathlib` failed with unknown module prefix. No project or dependency was installed. Start with a lemma for jointly continuous values and first derivatives on the parameter square, fixed zeros at $0,1$, and nonvanishing one-sided slopes at every zero. Prove finite zero sets, unique continuations in disjoint monotonicity intervals, and local constancy of the interior cardinality. Next abstract the fixed-index argument with a subsequential convergence hypothesis up to sign. These two lemmas would test the shared logic. A full formalization must still supply the spectral theory, kernel continuity, Fourier product identity and endpoint integration. A proof assuming those facts would be conditional. No Lean verification is claimed.

**Specialist review brief.** Give a harmonic analyst the standalone note and HTW v2 first, withholding the verdict. Ask for a derivation of the trace identity at a joined endpoint and a check of the two logarithmic corners. Ask a spectral theorist to try to detach an ordered mode or lose a pinned zero under the stated topology. Separately ask a planar sloshing specialist about prior results for the even boundary trace with this precise indexing, especially unpublished work. No contact or distribution has occurred.

**Scope.** The novelty screen remains provisional. No nonlinear continuation, uniform estimates, computer-assisted witnesses or stability results were certified here. The cubic logarithmic asymptotic still requires bulk selection (S) at $q=3$. The transition near $0.751456058755$ versus Huang–Tong–Wang's $(0.751405,0.751406)$ remains a branch-identification discrepancy. Neither issue enters this proof.

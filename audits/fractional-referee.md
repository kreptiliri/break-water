# Fractional route to the exact linear count

**Survives this review.** For each $0\le p\le1$, the $n$th eigenfunction in decreasing positive eigenvalue order has exactly $n-1$ zeros in $(0,1)$. Both pinned zeros and all interior zeros are simple. At $p=1$ this gives the logarithmic problem in the handoff. I found no required repair.

Independent local review of [THEORY.md §§1–4](/Users/kreptiliri/Documents/new/breakwater/nonlocal-singularities/docs/THEORY.md:1), lines 1–136 only. The calculations below spell out the steps most vulnerable to failure. No other proof, external theorem about these eigenfunctions, or numerics enter the verdict.

## Lines 7–26, 40, 115–124 · Operator and normalization pass

Take $a=1$, $f=v$. No partition, finite zero count or orientation from line 26 is needed initially. Odd zero extension of $h\in X=H^1_0(0,1)$ is in $H^1(\mathbb R)$, with even extended derivative and no boundary masses. The full derivative inner product doubles the half-interval one. Write $g=h'$ on $(0,1)$, so $\int g=0$, and use
$$
\kappa_p(t)=c_p\frac{1-|t|^{1-p}}{1-p},\qquad
\kappa_1(t)=-\pi^{-1}\log|t|.
$$
The removed constant annihilates both extensions. Put $A_p g(x)=\int_0^1[\kappa_p(x-y)+\kappa_p(x+y)]g(y)\,dy$. Distributional convolution gives $(Kh)'=A_p g$. Oddness gives $Kh(0)=0$, hence $b(h)=\int_0^1 A_p g$ and $(Mh)'=P A_p g$ with $P$ the mean-zero projection. The compressed symmetric operator is self-adjoint.

For $0<|t|\le2$, $|\kappa_p(t)|\le 2\max c_p\,|\log|t||$ by the mean value theorem. Truncate to $[-2,2]$. Dominated convergence in $L^2$ and continuity of translations give joint row continuity in $(p,x)$, including the reflected corner $x+y=0$. Compactness of the parameter square gives uniformity in $x$. Thus the kernels are Hilbert–Schmidt, continuous in that norm, and $M_p$ is norm-continuous $X\to C^1$ by projection and integration from zero. This proves regularity before any zero argument.

Twice the half-interval form is $-\int_{\mathbb R}h'H_ph=\int hH_ph'$, since the pin pairs to zero. For $0<p<1$ exponential damping gives the multiplier
$$
2c_p\Gamma(1-p)\xi\,\operatorname{Im}(\epsilon-i\xi)^{p-1}
\longrightarrow 2c_p\Gamma(1-p)\cos(\pi p/2)|\xi|^p=|\xi|^p .
$$
The last equality uses duplication and reflection. At fixed $p$ the damped expression is bounded by $2c_p\Gamma(1-p)|\xi|^p$. Use smooth compact data first, then $H^1$ density. In (9) the undamped integrand is dominated by $(1+\xi^2)|\widehat h|^2$ at both parameter limits. Strict positivity follows for every nonzero $h$, so compactness on infinite-dimensional $X$ gives infinitely many positive eigenvalues. With $c_0=1/2$, $- (M_0h)''=h$ and the two traces vanish. This gives $\sin(n\pi x)$, $\mu_n=(n\pi)^{-2}$. At $p=1$, $c_1=1/\pi$.

## Lines 48–87 · Defect positivity passes

Before symmetrization the worst product is $|r|^{-p}|r-s|^{-p}$, integrable on bounded squares. For $u=\min(|r|,|s|)/\max(|r|,|s|)$, division by $c_p^2|rs|^{-p}$ gives $1-(1-u^p)/(1-u)^p$ on the same side and $(1+u^p)/(1+u)^p-1$ on opposite sides. The log Jacobian gives the stated $F_\pm$, in $L^1\cap L^2$ since $p<1$. Diagonalizing the two-by-two form gives the factor $1/2$ in (4).

Expanding in $u=e^{-|t|}$, the positive $u^{j+p}$ terms pair with negative $u^{j+1}$ terms for even $j$ in $A+B$, odd $j$ in $A-B$. Each difference is nonnegative because $s_j<t_j$. The sums are bounded near zero and decay as $O(e^{-p|t|})$, giving $L^1$ convergence. Crucially, each paired difference has Fourier transform
$$
\frac{2s_j(t_j^2-s_j^2)}{(s_j^2+\xi^2)(t_j^2+\xi^2)}>0 .
$$
Plancherel proves $Q_f\ge0$ even for sign-changing data. Writing $d_j=(p)_j/j!$ for the series coefficients, (5) holds with
$$
C_p=2c_p^2\min_{j\in\{0,1\}}
\frac{2d_j s_j(t_j^2-s_j^2)}{\max(1,s_j^2)\max(1,t_j^2)}.
$$
In (6) separation confines the dual test to a bounded log interval with uniformly bounded first two derivatives. Neither coercivity estimate needs to survive the parameter limits.

## Lines 91–101, 126–131 · No double zero, including at the edges

An eigenfunction is $C^1$ on the closed half-interval and globally Lipschitz after extension. For $0<p<1$ and compactly supported Lipschitz $G$, integrating $H_pG'$ by parts after subtracting $G(x)$ leaves an inner boundary term $O(\epsilon^{1-p})$ and gives line 93 with the positive coefficient $c_p p$. Convolution against the bounded compact weak derivative is continuous by local $L^1$ translation. On $[-1,1]$, $H_pf=-\mu f'-b$, using one-sided traces. Globally $fH_pf=-\mu(f^2)'/2-bf$ a.e. Thus $Q_f=(H_pf+b)^2-b^2+\mu D(f^2)$, and at any zero $z$
$$
\mu^2 f'(z)^2=b^2+Q_f(z)+\mu c_p p\int_{-1}^1\frac{f(y)^2}{|z-y|^{1+p}}\,dy>0 .
$$

At $p=1$ **fix the critical eigenfunction**. For $x\in[-1,1]$ use the symmetric integral on $|t|\le2$ with $f(x-t)-f(x)$. Its integrand is bounded by $c_p\operatorname{Lip}(f)|t|^{1-p}$. This works even at the edge because the subtraction uses the full symmetric interval. Convergence to $H_1 f$ is uniform by integrating $\operatorname{Lip}(f)|t|$ times the absolute kernel difference. Hence $(K_1 f)'=-H_1 f$ up to the edge by row continuity. At $z$, $|f(y)H_pf(y)|\le C|y-z|$, giving dominated convergence of the second transform there. Only $Q_f(z)\ge0$ is passed to the limit. No eigen-equation for this input at $p<1$ is used.

Now $H_1((f^2)')(z)=-\pi^{-1}\int_{-1}^1 f(y)^2/(z-y)^2\,dy$. The boundary quotient at $z$ is $O(|y-z|)$ even for one-sided integration, and the other endpoint terms vanish. Substituting the critical eigen-equation gives lines 128–129 with no half factor, using the left derivative at $1$,
$$
\mu^2 f'(z)^2\ge b^2+\frac{\mu}{\pi}\int_{-1}^1\frac{f(y)^2}{(z-y)^2}\,dy>0.
$$

## Lines 124, 133 · Ordering and count pass

The slope at $1$ is an injective linear functional on each real eigenspace, hence simplicity. Min–max gives $|\mu_n(p)-\mu_n(r)|\le\|M_p-M_r\|$. For fixed $n$ the eigenvalue stays positive and separated from its neighbors on the compact parameter interval. If $p_k\to p$, unit eigenvectors satisfy $\mu_n(p_k)f_k=M_p f_k+o_X(1)$. Compactness gives a convergent subsequence in $X$, then the equation upgrades convergence to $C^1$. The limiting slope is nonzero, so negative slope selects the same limit for every subsequence.

Accumulating zeros would force a zero derivative, also at either endpoint. Around each zero take disjoint intervals with derivative bounded away from zero. Small $C^1$ perturbations preserving both endpoint values keep one crossing in each interior interval and only the pinned zero in each endpoint interval. The complement has a positive minimum of $|f|$. Connectedness transfers the sine count to $p=1$.

Lines 103–111 and the sign claim at 133 are auxiliary. In (8), $2\int xf'Kf=-\mu\int f^2-4b\int xf$, consistent with dilation, including the logarithmic constant killed by oddness. The count uses neither the sign of $b$ nor the concavity assertion at 135. Nonlinear claims and priority are outside this review.

# Periodic linear proof · independent referee report

**Verdict — survives this review.** The $k$th largest eigenvalue gives exactly $k-1$ interior zeros on $(0,1)$. Concentration near the endpoints defeats norm continuity from $L^2$ into $X$. Line 87 needs only strong continuity there. No repair is needed.

Line numbers refer to [THEOREM.md](/Users/kreptiliri/Documents/new/breakwater/study/all-k/docs/THEOREM.md), §§1–3, restricted to $q=1$. HTW denotes the [local Huang–Tong–Wei v2 text](/Users/kreptiliri/Documents/new/breakwater/study/tmp/novelty/2209.08232.txt).

**Lines 3–20, 77–79 · target matches.** HTW lines 71–72, 200–218 give the same odd Dirichlet space $X$, derivative inner product, kernel $1/(\pi x)$ for $H$, and pinned map $M=K-xK(\cdot)(1)$ on $I=[-1,1]$. The zero extension applies to the density. The logarithmic potential is the odd primitive of $-Hh$. HTW's eigenvalue is $\mu=1/\lambda$ here. HTW lines 426–433 ask for the descending $\mu$ order and exclude both pins.

**Lines 47, 79–85 · bounds and positivity hold.** Let $E$ denote zero extension to the circle of length $2R$ or the line. Write $U=H_R Eh$ and $\bar U=\tfrac12\int_I U$. Evenness gives $K_Rh(1)=-\bar U$, hence

$$
(M_Rh)'=-U+\bar U,\qquad
\|M_Rh\|_X\le\|h\|_2,\qquad
\|(M_Rh)''\|_2\le\|h'\|_2 .
$$

Subtracting the mean contracts the $L^2(I)$ norm, and $\|U\|_{L^2(I)}\le\|Eh\|_2$. The second bound uses $(Eh)'=E(h')$ by zero trace, including at the seam. Thus $M_R:X\to H^2(I)$ is uniformly bounded and compact into $X$. Integration by parts gives $(M_Rh,j)_X=\langle H_R\partial_x Eh,Ej\rangle$. The multiplier is $|\pi n/R|$ or $|\xi|$. This form is symmetric and strictly positive since oddness excludes constants. Compactness and injectivity on infinite-dimensional $X$ give infinitely many positive eigenvalues.

**Line 87 · the corner is real, but the topology works.** Put $t=1/R$. For input supported in $[-1+\delta,1-\delta]$ the kernel difference

$$
\frac t2\cot(\pi ts/2)-\frac1{\pi s},\qquad s=x-y,
$$

extends continuously across $s=0$ and $t=0$ on $|s|\le 2-\delta$. This yields continuity into $X$ on a dense odd input class. The first bound above extends it pointwise to odd $L^2$. Rellich gives a finite $L^2$ net of radius $\eta$ for the $X$ unit ball. Replacing inputs by net points costs at most $2\eta$ in the difference estimate, proving $X\to X$ norm continuity at both ends.

In fact $L^2\to X$ norm continuity fails at $R=1$. Take odd $h_\epsilon$ with $h_\epsilon(1-\epsilon v)=\epsilon^{-1/2}\phi(v)$ on the positive half, $0\ne\phi\ge0$ smooth supported in $(1,2)$. Its $L^2$ norm is fixed. At $x=1-\epsilon u$, $1\le u\le2$, the opposite bump gives, uniformly,

$$
\sqrt\epsilon\,(H_1 E_1-H_{1+\epsilon}E_{1+\epsilon})h_\epsilon(x)
\longrightarrow \frac1\pi\int_1^2\phi(v)
\left(\frac1{u+v}-\frac1{u+v+2}\right)dv .
$$

This follows by expanding cotangent at the two shifted poles. The same-side diagonal singularities cancel. The limit is strictly decreasing, so subtracting any constant leaves positive $L^2(du)$ distance from zero. Rescaling gives the claimed obstruction. The inputs have unbounded $X$ norms.

**Lines 89–97 · (7) has the correct sign, constant and poles.** Set $W=Ew$, $F=W^2/2$, $g=-b_R-H_RW+iW$. With modes $e^{i\pi nx/R}$ the multiplier for $H_R$ is $-i\,\mathrm{sgn}(n)$. Indeed for $n>0$, $\sin(n\theta)\cot(\theta/2)=1+2\sum_{j=1}^{n-1}\cos(j\theta)+\cos(n\theta)$ has mean one. Thus $g+b_R$ has only strictly positive modes since $\widehat W(0)=0$. Products are legitimate in $H^1$ and $\widehat{g^2}(0)=b_R^2$. On the entire circle,

$$
\Im g^2=2F'/\lambda,\qquad \Re g^2=b_R^2-2H_RF'/\lambda .
$$

Indeed $w'=\lambda\Re g$ on $I$ up to the one-sided traces, and $W=0$ outside. Even if the extended derivative jumps, $F'=\lambda W\Re g\in H^1$, so the Hilbert identity holds pointwise by continuity.

At any zero $z$, let $d$ be circle distance to $z$. Bounded interval derivative gives $F=O(d^2)$ and $F'=O(d)$ without assuming simplicity. Excise a radius-$\epsilon$ arc. Each cut term $F\cot(\pi(z-y)/(2R))$ is $O(\epsilon)$, including **both** ends $-1,+1$ when $R=1$ and $z=\pm1$. Differentiating cotangent in $y$ gives **positive** $\pi\csc^2/(2R)$. Hence

$$
H_RF'(z)=-\frac{\pi}{4R^2}\int_{-R}^R F(y)\csc^2\!\frac{\pi(z-y)}{2R}\,dy .
$$

Multiplying $\Re g^2(z)$ by $\lambda^2$ gives (7), strictly positive even when $b_R=0$. As a normalization check, $R=1$, $w=\sin(k\pi x)$ gives integral $2k$ at each zero by integrating the squared modulus of a sum of $2k$ consecutive Fourier modes with weight $1/2$. This recovers $(k\pi)^2$.

**Lines 49–73, 97 · full-line check.** The upper trace $g+b=-HW+iW$ has nonnegative Fourier support, as does $g^2-b^2\in H^1(\mathbb R)$ by convolution. The same real–imaginary relation and integration by parts give $w'(z)^2=\lambda^2b^2+(\lambda/\pi)\int_I w(y)^2/(z-y)^2\,dy$, exactly HTW (3.7), lines 283–284, including endpoints. This bypasses any limit of periodic eigenfunctions in (7).

For (4), $g^2-b^2$ and $-2(\pi\lambda)^{-1}\int_I F'(y)/(z-y)\,dy$ have the same imaginary trace $2F'/\lambda$ and decay at infinity. Hölder boundary data justify harmonic uniqueness, then integration by parts gives the positive sign. The $z^{-2}$ coefficients are $2b\int_I yw(y)\,dy/\pi$ and $2\int_I F/(\pi\lambda)$, confirming (6). The exterior sign follows from (4) and $g(\infty)=-b$.

**Line 99 · ordered continuation holds.** Evaluation of $w'(0)$ is injective on each real eigenspace by the zero identity, forcing simplicity. Write $A(t)=M_{1/t}$ and $A(0)=M_\infty$. Min–max gives $|\mu_k(t)-\mu_k(s)|\le\|A(t)-A(s)\|$. Fix $k$. Near any $t_0$, $\mu_k$ stays positive and isolated. Unit eigenvectors are bounded in $H^2(I)$ by the eigen-equation. Along any $t_j\to t_0$ they have a $C^1$ convergent subsequence, hence an $X$ limit equal to the unit eigenvector at $t_0$ up to sign. Around the finitely many simple zeros choose disjoint intervals of strict derivative sign. Each interior sign change persists uniquely, each pin stays the only zero in its interval, and the complement stays away from zero. This proves local constancy by contradiction. At $R=1$, $H_1\sin(k\pi x)=-\cos(k\pi x)$, $b_1=0$, and the complete odd sine basis gives $\mu_k=1/(k\pi)$. Connectedness carries the count to $R=\infty$.

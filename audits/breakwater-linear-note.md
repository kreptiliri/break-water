# Counting the zeros of the odd pinned logarithmic eigenfunctions

Private proof note · 29 December 2026 · AI-assisted reconstruction of the Breakwater period argument

**Theorem.** On the real Hilbert space $X=H^1_{0,\mathrm{odd}}(-1,1)$ with inner product $\int_{-1}^1 u'v'$, put $I=[-1,1]$ and
$$
Kw(x)=-\frac1\pi\int_I\log|x-y|\,w(y)\,dy,\qquad
Mw(x)=Kw(x)-xKw(1).
$$
The eigenfunction for the $n$th largest eigenvalue of $M$, starting at $n=1$, has exactly $n-1$ zeros in $(0,1)$. All its zeros on $I$ are simple, using interior derivatives at the ends.

This is the conjecture immediately following Corollary 3.10 of Huang, Tong and Wei [1] for their basic class. Their $\lambda_n$ is our $\mu_n$. We interpolate from the sine basis by changing the period. Two facts keep the index and the count fixed along the way. Eigenvalues cannot collide, and every crossing of zero has nonzero slope.

## A continuous family on a fixed space

Set $t\in[0,1]$. For $t>0$ extend $w$ by zero to $[-R,R]$, $R=1/t$, and repeat with period $2R$. At $t=0$ use zero extension to the line. Write $H_t$ for the Hilbert transform on that domain, with multiplier $-i\operatorname{sgn}\xi$ (zero at zero), frequencies $\xi=\pi k/R$ on the circle. Define $K_t$ by integrating over $I$ against
$$
L_t(s)=-\pi^{-1}\log\left|\frac{2}{\pi t}\sin\frac{\pi t s}{2}\right|,
\qquad L_0(s)=-\pi^{-1}\log|s|.
$$
Let $M_t w=K_t w-xK_t w(1)$. Oddness gives both zero traces. Distributional differentiation gives $(K_t w)'=-H_t w$ on $I$ by the cotangent kernel $(2R)^{-1}\cot(\pi s/(2R))$ or the line kernel $1/(\pi s)$. The extension is in $H^1$ since the traces vanish.

Here is a way to check operator continuity even where the two ends meet. Differentiation $D$ is an isometry from $X$ onto even mean-zero $L^2(I)$, with inverse integration from zero. Write $P$ for subtraction of the interval mean. Moving the derivative to $w$ introduces no boundary mass, so
$$
D M_t w=P K_t Dw.
$$
Indeed the mean of $(K_t w)'$ is $K_t w(1)$. For $0<d=|s|<2$ the quantity inside the logarithm is between $(2/\pi)\min(d,2-d)$ and $d$, by the chord bound for sine. Thus $|L_t(x-y)|$ is bounded by a constant times $1+|\log d|+|\log(2-d)|$, square integrable on $I^2$. Dominated convergence in $L^2(I^2)$ gives operator-norm continuity of the compact integral operators $K_t$ on $L^2(I)$, hence of $M_t$ on $X$.

Integration by parts gives
$$
(M_t w,v)_X=-\int_I (H_t w)v'=\langle H_t\partial_x w,v\rangle_{L^2},
$$
where the last pairing uses the extended functions on one period or the line. The multiplier $|\xi|$ proves symmetry and strict positivity, since oddness excludes constants. Also $\|(M_t w)''\|_{L^2(I)}\le\|w'\|_2$ by commutation and the Hilbert transform bound. Thus $M_t:X\to H^2(I)$ is uniformly bounded by the Dirichlet condition. In particular eigenfunctions have continuous first derivatives up to both ends from inside.

## No zero can flatten

Take $M_t w=\mu w$, $w$ real and nonzero, and put $b=K_t w(1)$. Write $W$ for the extension and $g=-b-H_t W+iW$. With the above sign convention $g+b$ has only positive frequencies. On the circle the constant coefficient of $g^2$ is exactly $b^2$. On the line $g^2-b^2$ is in $H^1$ with Fourier support in $[0,\infty)$. Both assertions follow by multiplying Fourier series or transforms, which are absolutely summable or integrable for $H^1$ in one dimension. Consequently
$$
\operatorname{Re}(g^2)=b^2-H_t\operatorname{Im}(g^2),\qquad
\operatorname{Im}(g^2)=\mu(W^2)'.
$$
The second equality holds everywhere in the weak sense since $\operatorname{Re}g=\mu w'$ on $I$ and $W$ vanishes in the gap. The two sides have continuous representatives. In particular $(W^2)'$ is piecewise Hölder and agrees across the joins, vanishing there.

At a zero $z\in I$ use $g(z)=\mu w'(z)$ and integrate by parts to obtain
$$
\mu^2 w'(z)^2=b^2+\mu\int_I w(y)^2 J_t(z-y)\,dy,\qquad
J_t(s)=
\begin{cases}
\dfrac{\pi}{4R^2}\csc^2(\pi s/(2R)), & t>0,\\[3pt]
1/(\pi s^2), & t=0.
\end{cases}
$$
Indeed $J_t$ is the $y$-derivative of the Hilbert kernel at $z-y$. Excise a small neighborhood of the pole on the circle or line. The boundary term tends to zero since $W^2$ vanishes quadratically in the local distance. For $R=1$ and $z=1$ or $-1$ this removes a piece at **each** end of the period. Both contributions vanish. The integral is strictly positive. This also recovers [1, Theorem 3.4, (3.7)] on the line.

## Continuation

Two independent eigenfunctions for one eigenvalue would yield a nonzero combination with derivative zero at the common zero $0$. Hence every eigenvalue is simple. The compact spectral theorem and strict positivity on the infinite-dimensional space give infinitely many positive eigenvalues. Min–max gives continuity of each ordered $\mu_n(t)$. For fixed $n$ and $t_j\to t$, unit $n$th eigenfunctions are uniformly bounded in $H^2(I)$ since $\mu_n(t_j)$ stays away from zero. Every subsequence has a further subsequence converging in $C^1(I)$ to a unit $n$th eigenfunction at $t$ by compact embedding and operator continuity. Simplicity identifies this limit up to sign.

Each limit has finitely many zeros by compactness and nonzero slopes. In disjoint neighborhoods of them, derivatives keep a strict sign under small $C^1$ perturbations. Interior crossings persist by opposite signs on either side. At $0,1$ the pinned zeros exhaust their one-sided neighborhoods. The remaining compact set stays away from zero. Hence the count is locally constant, and therefore constant on $[0,1]$.

At $t=1$ the odd sine basis $\sin(n\pi x)/(n\pi)$ is orthonormal in $X$, and $H_1\sin(n\pi x)=-\cos(n\pi x)$. Thus the eigenvalues are $1/(n\pi)$ in decreasing order. Counting the sine zeros proves the theorem at $t=0$. $\square$

[1] D. Huang, J. Tong and D. Wei, [*On self-similar finite-time blowups of the De Gregorio model on the real line*, arXiv:2209.08232v2](https://arxiv.org/html/2209.08232v2#S3), §3, (3.1)–(3.4), Theorem 3.4, Corollary 3.5, (3.12), Corollary 3.10 and the paragraph after its proof. [Journal record](https://doi.org/10.1007/s00220-023-04784-9), *Commun. Math. Phys.* **402** (2023), 2791–2829. Numbering here refers to v2.

The period deformation and squared boundary function are from the frozen Breakwater all-k manuscript, §§2–3, especially (7). The proof above uses a logarithmic kernel estimate for continuity and handles the line directly. It makes no priority claim.

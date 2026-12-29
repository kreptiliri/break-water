#set document(title: "The nodal count for the Huang–Tong–Wei logarithmic operator", author: "Iliass El Hamdi")
#let ink = black
#set page(paper: "a4", margin: (x: 25mm, top: 24mm, bottom: 23mm),
 header: context if counter(page).get().first() > 1 [
   #set text(size: 9pt, fill: ink)
   #smallcaps[The Huang–Tong–Wei nodal count] #h(1fr) Iliass El Hamdi
   #v(-4pt)#line(length: 100%, stroke: 0.45pt + ink)
 ], footer: context align(center, text(size: 9pt, counter(page).display())))
#set text(font: "Libertinus Serif", size: 11.2pt, lang: "en")
#set par(justify: true, leading: 0.56em)
#set heading(numbering: "1")
#show heading: set text(size: 15pt, fill: ink)
#show link: set text(fill: ink)
#show raw: set text(size: 0.85em)
#let lead(body) = text(weight: "bold", fill: ink, body)
#let RR = $bb(R)$
#let H = math.op("H")
#let re = math.op("Re")
#let im = math.op("Im")
#let sg = math.op("sgn")
#let csc = math.op("csc")
#align(center)[
 #text(size: 19pt, weight: "bold", fill: ink)[The nodal count for the Huang–Tong–Wei\ logarithmic operator]
 #v(5pt)
 #text(size: 13pt)[Iliass El Hamdi] #h(6pt) · #h(6pt) #link("https://github.com/kreptiliri")[GitHub: kreptiliri]
]
#v(5pt)
#block(inset: (x: 12pt))[
 #set text(size: 10.8pt)
 *Abstract.* We prove the conjecture following Corollary 3.10 of Huang, Tong and Wei. The odd pinned eigenfunction of rank $n$ has exactly $n-1$ zeros in $(0,1)$. We vary the period of a logarithmic potential from two to infinity. A squared Hilbert transform identity rules out both multiple eigenvalues and flat zeros, including at the point where the ends of the shortest period meet. The count therefore agrees with that of the corresponding sine. We describe a Lean formalization of the result.
]
#block(inset: (x: 12pt, y: 2pt))[
 #set text(size: 10pt)
 *Disclosure.* The mathematical proof and Lean 4 formalization were produced with autonomous AI assistance. Lean 4.35.0 checked the formal proof and `leanchecker` replayed it. This note makes no priority claim and has not undergone external peer review.
]
= Introduction and main theorem
Let $I=[-1,1]$. On the real space $X=H^1_(0,"odd")(-1,1)$ with inner product
$⟨ u,v ⟩_X = integral_I u'(x)v'(x) dif x$, consider
$ K w(x) = -1/pi integral_I log abs(x-y) w(y) dif y, quad M w(x)=K w(x)-x K w(1). $
The equation $M w=mu w$ is (3.3) in the Springer HTML of Huang–Tong–Wei (HTW) and (3.4) in arXiv v2 \[1\]. Only the corrected expression is extended by zero. Our $mu_n$ is their $lambda_n$. In §3, Corollary 3.10 gives at least $floor(n/2)$ zeros on the positive open half. The next paragraph conjectures the following exact count.

#block(inset: (x: 10pt, y: 3pt))[
 #lead[Theorem 1.] _The nonzero spectrum of $M$ consists of a unique decreasing list of simple eigenvalues $mu_1 > mu_2 > dots > 0$ tending to zero. Zero belongs to the spectrum only as a limit point. Every eigenfunction of rank $n>=1$ has exactly $n-1$ zeros in $(0,1)$. Every zero on $I$ is simple, with nonzero one-sided slopes from inside at $plus.minus 1$._
]
#lead[Representatives.] Intrinsically, the zero extensions are precisely the odd functions $f$ vanishing outside $I$ for which one $p in L^2 (RR)$ satisfies
$ f(b)-f(a)=integral_a^b p(x) dif x quad "for every" a,b in RR. $
Indeed the absolutely continuous Sobolev representative extends with derivative zero off $I$ because its traces vanish. Conversely the increment identity gives local absolute continuity, derivative $p$ almost everywhere and, by continuity, zero traces. Thus pointwise zeros refer to a specified representative.
HTW already prove simplicity and regularity in the line problem. To transport the count we need a corresponding statement for every intermediate period. The common zero at the origin will serve twice, first to exclude multiplicity and then to fix the sign of each eigenvector.
#pagebreak()
= Periodic Hilbert deformation
For $0<t<=1$ put $R=1/t$. Extend $w$ by zero to $[-R,R]$ and repeat with period $2R$. For $t=0$ extend by zero to the line. Write $W$ for the extension on either domain. It belongs to $H^1$ since no jump in value creates a boundary mass. Define
$ L_t (s) = cases(-1/pi log abs(2/(pi t) sin (pi t s)/2) quad & t>0, -1/pi log abs(s) quad & t=0), $
$ K_t w(x)=integral_I L_t (x-y)w(y) dif y, quad M_t w(x)=K_t w(x)-x K_t w(1). $
Evenness of the kernel makes the potential odd, so both traces of $M_t w$ vanish. In particular $M_0=M$.

#lead[Proposition 2.] _The operators $M_t$ are compact, symmetric and strictly positive on $X$, and continuous in operator norm. Uniformly in $t$, they map $X$ boundedly into $H^2 (I)$._

#lead[Proof.] Differentiation $D$ identifies $X$ isometrically with the even mean-zero subspace of $L^2 (I)$. Its inverse integrates from zero, since for even data the integral on $[0,1]$ is half the total. Write $P h=h-1/2 integral_I h$. Transferring the distributional derivative onto $W$ gives $(K_t w)'=K_t D w$. Its mean is $K_t w(1)$ by oddness. Hence
$ D M_t w=P K_t D w. $
For $d=abs(x-y) in (0,2)$ the chord estimate for sine on $[0,pi]$ gives
$ 2/pi min(d,2-d) <= 2/(pi t) abs(sin (pi t d)/2) <= d $
for $t>0$, using $2/t-d>=2-d$. The middle quantity tends to $d$ at zero. Thus
$ abs(L_t (x-y)) <= C (1+abs(log d)+abs(log(2-d))). $
The square of this bound is integrable on $I^2$, since both squared logarithms are integrable in $d$. This includes the corners $(1,-1)$ and $(-1,1)$. Dominated convergence gives continuity in Hilbert–Schmidt norm for $K_t$, hence compactness and operator-norm continuity after compression.

Let $H_t$ denote the Hilbert transform with multiplier $-i sg xi$, zero at zero, with frequencies $xi=(pi k)/R$ on the circle. Its principal value kernel is
$ h_t (s)=cases((2R)^(-1) cot (pi s)/(2R) quad & t>0, 1/(pi s) quad & t=0). $
Since $(L_t)'=-h_t$ distributionally, $(K_t w)'=-H_t W$ on $I$. For $v in X$ with extension $V$, integration by parts yields
$ ⟨ M_t w,v ⟩_X=-integral_I (H_t W)v' = ⟨ H_t W', V ⟩_(L^2). $
The last pairing is on the line or one period. Its multiplier $abs(xi)$ gives symmetry and strict positivity by Plancherel. The circle constant is excluded by oddness and the line frequency zero has measure zero. Finally $norm((M_t w)'')_2 <= norm(w')_2$ by commutation and the multiplier bound. Poincaré’s inequality with the pins gives the claimed estimate. #h(1fr)$square$
#pagebreak()
= Squared slopes and simplicity
Fix $M_t w=mu w$ with $w!=0$. By Proposition 2, $mu>0$ and $w in H^2 (I)$, so $w'$ is $1/2$-Hölder up to the ends. Put $b=K_t w(1)$ and set
$ g=-b-H_t W+i W, quad F=W^2. $
Differentiating the eigen-equation gives $re g=mu w'$ on $I$, including the inward limits by continuity of $H_t W in H^1$. We only need this equality on $I$.

#lead[Lemma 3 (squared-slope identity).] _At any zero $z in I$ one has_
$ mu^2 w'(z)^2=b^2+mu integral_I w(y)^2 J_t (z-y) dif y, quad
 J_t (s)=cases(pi/(4R^2) csc^2 (pi s)/(2R) quad & t>0, 1/(pi s^2) quad & t=0). $
_In particular $w'(z)!=0$._

#lead[Proof.] Write $q=g+b$. The multiplier formula gives
$ hat(q)(xi)=i(1+sg xi) hat(W)(xi). $
On the circle the mean of $W$ vanishes by oddness. Thus $q$ has only strictly positive modes. Cauchy–Schwarz with weights $1+xi^2$ gives absolute summability of the Fourier coefficients of any $H^1$ function. Multiplication of the series shows that $g^2=b^2-2b q+q^2$ has no negative modes and $(g^2)_0=b^2$.

On the line the same estimate with $integral_RR (1+xi^2)^(-1) dif xi < infinity$ gives $hat(q) in L^1$. Since $q in H^1$ is bounded and $(q^2)'=2q q' in L^2$, the difference $g^2-b^2$ belongs to $H^1$. The convolution for $hat(q^2)$ has support in $[0,infinity)$, as does $hat(q)$. For either domain, writing $g^2-b^2=A+i B$ with $A,B$ real, vanishing at negative frequencies gives $hat(A)=-i hat(B)$ there. Conjugation gives the opposite sign at positive frequencies. Consequently
$ re(g^2)=b^2-H_t im(g^2), quad im(g^2)=2 W re g=mu F'. $
The second equality holds weakly everywhere. On the gap both sides vanish and the continuous $F$ has no jump. Its derivative $2w w'$ on $I$ tends to zero at the joins, so $F'$ is Hölder across them. Subtracting $F'(z)$ at the pole leaves an integrable singularity of order at most $abs(y-z)^(-1/2)$ in local coordinates. Thus the principal value gives the continuous representative pointwise.

At a zero $g(z)=mu w'(z)$. Excise the open ball of radius $delta$ about $z$ in the line or circle, and denote its complement by $E_delta$. Since $partial_y h_t (z-y)=J_t (z-y)$,
$ integral_(E_delta) h_t (z-y) F'(y) dif y
 = [h_t (z-y)F(y)]_(partial E_delta) - integral_(E_delta) J_t (z-y) F(y) dif y. $
The bracket denotes oriented endpoint differences. Outer terms cancel by periodicity or vanish by support. In local distance $r$ to the pole, $F=O(r^2)$ by the bounded one-sided slopes. Each cut contributes $O(delta^2/delta)$ and $J_t F=O(1)$. For $R=1$ and $z=plus.minus 1$ the cut removes *both* $[-1,-1+delta)$ and $(1-delta,1]$, with this estimate at each end. For $R>1$ the exterior side at a pin lies in the gap. Letting $delta$ decrease to zero gives the formula. Its integral is strictly positive since $w$ is nonzero and $J_t>0$ away from the poles. #h(1fr)$square$
#pagebreak()
= Spectral continuation from the sine basis
#lead[Proof of Theorem 1.] Every eigenfunction vanishes at the origin by oddness. On a fixed eigenspace the functional $w mapsto w'(0)$ is linear and, by Lemma 3, has trivial kernel. Hence the eigenspace is one-dimensional. This argument applies at every parameter, including the line, without assuming that the endpoint constant $b$ is nonzero.

#lead[Ordering.] The space $X$ is infinite dimensional, as witnessed by the sines. By the compact self-adjoint spectral theorem and Proposition 2 there are infinitely many positive eigenvalues
$ mu_1 (t)>mu_2 (t)>dots>0, quad mu_n (t) arrow.r 0 quad (n arrow.r infinity). $
Indeed strict positivity gives injectivity, so the rank is infinite and zero is not an eigenvalue. Compactness leaves only zero as a possible accumulation point. The list exhausts the nonzero spectrum, and zero is in the spectrum by closedness.

For each $n>=1$ the max–min formula gives
$ mu_n (t)= max_(dim E=n) min_(w in E, norm(w)_X=1) ⟨M_t w,w⟩_X. $
The span of the first $n$ modes attains this bound and every $n$-plane contains a unit vector orthogonal to the first $n-1$. Changing the operator changes each unit Rayleigh quotient by at most the norm of the difference. Taking both extrema yields
$ abs(mu_n (t)-mu_n (s)) <= norm(M_t-M_s)_(X arrow.r X). $
Thus each ordered value is continuous. No separation estimate uniform in $n$ is needed.

#lead[Orientation.] Fix $n$ and choose the unique unit eigenvector $w_t$ with $(w_t)'(0)>0$. If $t_j arrow.r t$, then $mu_n (t_j)$ stays bounded below by a positive number. The eigen-equation and Proposition 2 uniformly bound $w_(t_j)$ in $H^2(I)$. The derivatives are uniformly bounded and equicontinuous by Cauchy–Schwarz, so every subsequence has a further subsequence converging in $C^1(I)$. This implies convergence in $X$. Norm continuity of the operators passes the equation to the limit, which therefore has unit norm and rank $n$. Its slope at zero is nonnegative and Lemma 3 makes it positive. Simplicity identifies the limit as $w_t$. This proves continuity of the full branch in $C^1(I)$, or convergence up to sign without orientation.

#lead[Persistence.] On $[0,1]$ the zero set is closed and each zero is isolated by its nonzero slope, hence the set is finite. Take disjoint relative neighborhoods of its points on which the derivative stays bounded away from zero with fixed sign. For nearby parameters this persists. At each interior zero the two boundary values retain opposite signs, giving exactly one crossing. Near $0$ and $1$ strict monotonicity allows only the pinned zero. On the remaining compact set the absolute value has positive minimum. Thus the interior count is locally constant and hence constant on the connected parameter interval.

#lead[The periodic end.] At $t=1$ the functions $e_n (x)=(sin(n pi x))/(n pi)$ have derivatives $cos(n pi x)$, an orthonormal basis of the even mean-zero subspace by Fourier Parseval on $[-1,1]$. Hence they form an orthonormal basis of $X$. Since $H_1 sin(n pi x)=-cos(n pi x)$ and the cosine has mean zero, $D M_1 e_n = (D e_n) /(n pi)$. The eigenvalues $1/(n pi)$ are already in descending order. The zeros $k/n$ for $1<=k<n$ give exactly $n-1$ interior crossings. The same count holds at $t=0$ and for every nonzero scalar multiple. #h(1fr)$square$
#pagebreak()
= Lean 4 formalization and verification
The public theorem, with no additional hypotheses, is
#align(center)[`Breakwater.htw_zero_count : Breakwater.HTW.Conclusion`]
A positive rank is one plus the size of the explicitly finite set of distinct larger positive eigenvalues. The three fields assert the following.
- `ranked` gives exactly one eigenvalue at each positive integer rank.
- `classify` gives a unique positive rank to every nonzero profile solving the equation.
- `zeros` gives finiteness, cardinality $n-1$ on $(0,1)$ and a nonzero derivative within $I$ at every zero in $I$.

The equivalences `Breakwater.exists_dirichlet_iff` and `Breakwater.HTW.exists_profile_iff` prove both directions of the global primitive characterization in §1. Passage from an independently defined weak-derivative Sobolev space to these representatives uses the classical one-dimensional representative and trace theorem outside Lean.

#block[
#set text(size: 10.3pt)
*Table 1.* Proof correspondence. Module files are in `Breakwater/` with suffix `.lean`. Both columns omit the namespace prefix `Breakwater.`. Rows identify selected public results.
#v(3pt)
#set par(leading: 0.35em)
#let row(a,b,c) = (a,raw(b),raw(c))
#table(columns: (1fr,auto,auto), stroke: none, inset: (x: 3pt,y: 3pt),
 table.hline(stroke: 0.7pt),
 [*Argument*],[*Module*],[*Declaration*],table.hline(stroke: 0.4pt),
 ..row("§1 Primitives","Dirichlet","exists_dirichlet_iff"),
 ..row("Profiles","Target","HTW.exists_profile_iff"),
 ..row("§2 Chord bounds","LogKernel","logChord_bounds"),
 ..row("Kernel continuity","LogKernel","continuous_logKernelL2"),
 ..row("Compactness","LogOperator","isCompactOperator_logOperator"),
 ..row("Symmetry","LogOperator","isSymmetric_logOperator"),
 ..row("Compression","DirichletOperator","dirichletOperator_eval"),
 ..row("Positivity","Positive","dirichletOperator_strictlyPositive"),
 ..row("Kernel rows","Realization","continuous_logKernelRow"),
 ..row("Hilbert kernels","Deformation","hilbertKernel_sub_line"),
 ..row("§3 Slope identity","Identity","squared_slope_identity_of_pinned_eigen"),
 ..row("Integral bound","Slope","slope_integral_lower"),
 ..row("Simple zeros","Identity","slope_ne_zero_of_pinned_eigen"),
 ..row("§4 Simplicity","Eigen","eigenvector_proportional"),
 ..row("Exhaustion","Ordering","nthRayleigh_exhaustive"),
 ..row("Max–min estimate","Ordering","nthRayleigh_abs_sub_le"),
 ..row("Orientation","Eigen","continuous_oriented_eigenvector"),
 ..row("Sine action","Anchor","periodic_sine_eigenpair"),
 ..row("Completeness","SineBridge","PinnedSmoothing.sine_total"),
 ..row("Sine ordering","SineBridge","PinnedSmoothing.sine_spectrum"),
 ..row("Sine count","Sine","scaled_sine_count"),
 ..row("Local persistence","Local","local_unique_zero"),
 ..row("Pinned count","Counting","pinned_count"),
 ..row("Continuation","Continuation","continuation_count"),
 ..row("Family theorem","Bridge","PinnedSmoothing.log_spectrum"),
 ..row("Concrete family","Realization","dirichlet_log_spectrum"),
 ..row("Transfer","Target","PinnedSmoothing.htw_conclusion"),
 ..row("Theorem 1","Conclusion","htw_zero_count"),
 table.hline(stroke: 0.7pt))
]
#pagebreak()
#lead[Analytic choices in Lean.] The formalization obtains strict positivity by expanding the logarithmic kernel and using polynomial approximation. For regularity it cuts the kernel off at separation two. The bound in §2 gives continuity of this truncated kernel in $L^2(RR)$ as $t$ varies. Continuity of translations in $L^2$ and restriction to $I$ give joint continuity of the rows $y mapsto L_t (x-y)$ in $(t,x)$. Pairing with $D w$ and subtracting the mean gives continuous output derivatives, including the inward limits. Integration recovers the values. This gives the joint continuity needed for the $C^1$ argument without formalizing the uniform $H^2$ estimate.

For Lemma 3 the formal proof pairs two truncated Hilbert integrals, interchanges variables and uses the cotangent addition law. The periodic correction proportional to the square of the mean vanishes for odd data. This proves the slope identity directly, independently of the Fourier product calculation above.

#lead[Verification record.] The 29 December 2026 audit with Lean 4.35.0 checked 751 declarations in 21 modules, including 296 public theorems, with zero dependencies on `sorryAx`. The public theorem and both primitive equivalences each reported exactly `[propext, Classical.choice, Quot.sound]`. A separate `leanchecker` replay of all 21 compiled project modules against their imports exited successfully. From the repository root run
#align(center)[`cd lean && ./verify --bootstrap --final`]
For the separate replay run `LEAN_NUM_THREADS=1 lake env leanchecker -v Breakwater` from `lean/`. The recorded SHA-256 digests are
#block(inset: (left: 10pt))[
 #set text(size: 10pt)
 Sources and build manifest\
 `3d47595dfdec34a735051965eb4fee7ba9bea9f501d3523a2cfc84507c296f28`\
 Verifier\
 `a06c73293247c40787b85f94dc334b7ba9d28581474c9e37e0f13d0f89fe0a09`
]
= Related work and scope
The following bibliographic comparisons summarize the project’s targeted literature review. They establish no priority. The proof concerns only the linear HTW §3 problem. It certifies neither nonlinear Breakwater claims nor computer-assisted witnesses.

#set text(size: 10.4pt)
#let refitem(n,body) = block(inset: (left: 18pt))[
 #par(hanging-indent: 0pt)[#h(-18pt)#box(width: 18pt)[\[#n\]]#body]]
#refitem(1)[D. Huang, J. Tong and D. Wei. _On Self-similar Finite-Time Blowups of the De Gregorio Model on the Real Line._ #link("https://doi.org/10.1007/s00220-023-04784-9")[Commun. Math. Phys. *402* (2023), 2791–2829]. The review checked Springer HTML §3 and #link("https://arxiv.org/html/2209.08232v2#S3")[arXiv:2209.08232v2]. The Springer PDF returned HTTP 403. The line case of Lemma 3 recovers their (3.7).]
#refitem(2)[N. G. Kuznetsov and O. V. Motygin. _The Steklov Problem in a Half-Plane: the Dependence of Eigenvalues on a Piecewise-Constant Coefficient._ #link("https://www.mathnet.ru/eng/znsl1221")[Zap. Nauchn. Sem. POMI *297* (2003), 162–190], translated in #link("https://doi.org/10.1007/s10958-005-0192-1")[J. Math. Sci. *127* (2005), 2429–2445]. Theorem 5.1 gives simplicity at every index, including the single aperture (their $b=0$). The relevant trace is proportional to $w'$. The result statements checked in the original gave no exact all-index trace-zero count. The translation PDF returned HTTP 403.]
#refitem(3)[Felix Dongting Fei. #link("https://felixf.uk/papers/planar-sloshing-nodal-count/")[_Simple spectrum and exact nodal counts for planar sloshing_], 17 December 2026. The stated class of bounded simply connected planar containers excludes the unbounded half-plane problem. The partial Lean supplements explicitly leave the Part II spectral count outside their scope. Peer review unverified.]
#refitem(4)[Cheng Zhang. _Eigenvalues and eigenfunctions of the fractional Laplacian on the interval._ #link("https://arxiv.org/html/2608.23457v2")[arXiv:2608.23457v2], 8 September 2026. The count concerns the full spectrum of the zero-exterior fractional Laplacian on $(-1,1)$. Even at $alpha=1$ this differs from the pinned logarithmic operator on odd functions. Peer review unverified.]

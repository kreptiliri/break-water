# Does the Lean target match the HTW conjecture?

**Yes, using the standard one-dimensional Sobolev identification below.** HTW v2 asks for exactly $n-1$ zeros in $(0,1)$ at the $n$th largest eigenvalue of $M$ ([arXiv v2](https://arxiv.org/html/2209.08232v2), §3 after Corollary 3.10). I found no vacuity or excluded basic-class eigenfunctions. `HTW.Conclusion` also requires existence, exhaustion and simple zeros. This review covers §3 only.

## What the Lean statements enforce

Line references use [lean/Breakwater](../lean/Breakwater/).

- **Operator.** Target.lean 29–51, 108–152 matches HTW 200–205, 218, 230. With $I=[-1,1]$ and $Kf(x)=-\pi^{-1}\int_{\mathbb{R}}f(y)\log|x-y|\thinspace dy$, the formulas give $c(f)=Kf(1)$ and $Mf=\mathbf{1}_I(Kf-xc(f))$. Integrability holds for every profile and every $x$, including the endpoints. The assigned value at the single logarithmic pole changes no integral.
- **Rank.** Target.lean 48–67, 166–181 requires a unique eigenvalue with a witness at every $n\ge1$. Every nonzero real solution in the space gets a rank, forcing positivity. There is no normalization, orientation, extra smoothness or $c(f)\ne0$ assumption. Rank equals one plus the size of the **finite** set of distinct larger positive eigenvalues. HTW 305–311 establishes simplicity. Under the spectral hypotheses, Lean proves proportionality and agreement with the strictly ordered max–min indices (Target.lean 252–286, Ordering.lean 32–40, HTW 398–408).
- **Zeros.** Target.lean 64–67, 154–164 and Bridge.lean 219–223 cover every eigenfunction at the rank. Explicit finiteness prevents infinite zero sets passing with cardinality zero at $n=1$. The count excludes $0,1$. Nonzero derivatives within $I$ apply at all zeros in $I$, giving the inward slopes at $\pm1$ specified by HTW 282–284.

## Where ordinary mathematics enters

Dirichlet.lean 35–36, 69–103, 148–222, 238–289 and Target.lean 69–106 encode continuous, injectively represented primitives. For even mean-zero $p\in L^2(I)$, $f(x)=\int_0^x p$ is absolutely continuous, odd and zero at both ends. Its zero extension has weak derivative $\mathbf{1}_I p$ without boundary atoms. Conversely, an odd $H^1_0(I)$ class has a unique absolutely continuous representative. Its derivative is even a.e., integrates to zero by the traces and recovers $f$ from $f(0)=0$. The derivative inner product gives HTW's energy product. The identification uses the one-dimensional Sobolev representative and trace theorem outside this formalization. Arbitrary changes on null sets are excluded by choosing the continuous representative.

## Independent checks and scope

Read-only Lean tests passed with warnings treated as errors. From the target they derived existence at every positive rank and, for any eigenfunction, equality of the finite interior zero count and the number of larger eigenvalues. They also verified that the profile equation is equivalent both to a.e. equality on $\mathbb{R}$ and to the concrete compressed eigenvector equation. Both sides are continuous (Dirichlet.lean 248–257, DirichletOperator.lean 212–216, Target.lean 75–82, 136–152).

Target.lean 226–228, 290–304 proves a **conditional** transfer. It requires matching evaluations, realization and a spectrum that already includes zero counts. Bridge.lean 462–489 supplies the separate route to that premise. The concrete assembly (Realization.lean 191–217, Conclusion.lean 16–17) and final build are for the integration audit.

## Addendum · 29 December 2026

The [final audit](lean-final-verification.log) and [kernel replay](lean-kernel-replay.log) now include `Breakwater.exists_dirichlet_iff` and `Breakwater.HTW.exists_profile_iff`. Lean proves both directions between HTW profiles and odd functions vanishing outside $[-1,1]$ whose increments on every real interval are integrals of one $g\in L^2(\mathbb{R})$. Passing from an independently defined weak Sobolev class to this representative still uses the classical theorem above. The original line references predate these insertions.

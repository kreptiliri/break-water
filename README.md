# The Huang–Tong–Wei nodal count

Iliass El Hamdi · [Paper (PDF)](paper/htw-nodal-count.pdf) · [Typst source](paper/htw-nodal-count.typ) · [Lean proof map](lean/README.md) · [Interactive figure](https://kreptiliri.github.io/break-water/)

The conjecture following Corollary 3.10 of [Huang, Tong and Wei, §3](https://arxiv.org/html/2209.08232v2#S3) asks how many times an odd eigenfunction crosses zero on the positive half of the interval.

**Theorem.** On the real odd Dirichlet space $H^1_{0,\mathrm{odd}}(-1,1)$ with the derivative inner product $\langle u,v\rangle = \int_{-1}^1 u'(x)\thinspace v'(x)\thinspace dx$, let

$$
Kw(x)=-\frac{1}{\pi}\int_{-1}^1 \log|x-y|\thinspace w(y)\thinspace dy,
\qquad Mw(x)=Kw(x)-xKw(1).
$$

The nonzero spectrum consists of simple eigenvalues $\mu_1>\mu_2>\cdots>0$ tending to zero. Every eigenfunction of rank $n\ge 1$ has exactly **$n-1$ zeros in $(0,1)$**. All zeros on $[-1,1]$ are simple, including the endpoints with derivatives taken from inside.

The proof varies the period of a logarithmic potential from two to infinity. A positive integral formula for the squared slope at each zero prevents flat crossings. Applied at the origin, it also forces simple eigenvalues. The ordered modes therefore retain the zero counts of the sine basis.

## Formal statement

```lean
import Breakwater
#check Breakwater.htw_zero_count  -- Breakwater.HTW.Conclusion
```

[Target.lean](lean/Breakwater/Target.lean) defines the equation, ranks and zero count. [Dirichlet.lean](lean/Breakwater/Dirichlet.lean) identifies the representatives with odd, supported primitives of global square-integrable functions. [Conclusion.lean](lean/Breakwater/Conclusion.lean) proves the public theorem without additional hypotheses. The [target review](audits/lean-target-review.md) explains where the classical one-dimensional Sobolev representative theorem enters outside Lean.

## Reproduce the checks

With Git, Python 3 and [Elan](https://github.com/leanprover/elan) installed, run from the repository root. The first build downloads the pinned toolchain and dependencies.

```sh
cd lean
./verify --bootstrap --final
LEAN_NUM_THREADS=1 lake env leanchecker -v Breakwater
```

For a direct axiom check after building, run the following from `lean/`.

```sh
lake env lean --stdin <<'LEAN'
import Breakwater
#check Breakwater.htw_zero_count
#print axioms Breakwater.htw_zero_count
#print axioms Breakwater.exists_dirichlet_iff
#print axioms Breakwater.HTW.exists_profile_iff
LEAN
```

The [Lean 4.35.0 audit](audits/lean-final-verification.log) checked 751 declarations across 21 modules, including 296 public theorems. Each result above reports exactly `[propext, Classical.choice, Quot.sound]`. No declaration depends on `sorryAx`. The [kernel replay](audits/lean-kernel-replay.log) covers all 21 modules.

| Sealed input | SHA-256 |
| --- | --- |
| Source and build manifest | `3d47595dfdec34a735051965eb4fee7ba9bea9f501d3523a2cfc84507c296f28` |
| Verifier | `a06c73293247c40787b85f94dc334b7ba9d28581474c9e37e0f13d0f89fe0a09` |

## Scope and disclosure

The mathematical proof and Lean formalization were produced with autonomous AI assistance. Lean checked the formal proof and `leanchecker` replayed it. The paper has not undergone external peer review and makes no [priority claim](audits/priority.md). The result covers the linear §3 problem only. It does not certify nonlinear claims or computer-assisted witnesses.

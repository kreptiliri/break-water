# Agent 4 — Positive, Eigen and Ordering

Stopped at the user's request on 29 December 2026. Work from `lean/` and read `TEAM.md`. Preserve the shared checkout.

## Verified work

- `Breakwater/Eigen.lean` proves uniqueness from a nonvanishing functional, continuity of oriented unit eigenvectors, and existence of the unique continuous oriented branch.
- `Breakwater/Ordering.lean` proves 1-Lipschitz max–min values, positive eigenpair existence, decay, exhaustive indexing, strict order under the functional hypothesis, and identification from a complete strictly ordered eigenfamily. The concrete sine specialization belongs to Anchor.
- Last passing direct checks were `./check -DwarningAsError=true Breakwater/Eigen.lean`, `./check -DwarningAsError=true Breakwater/Ordering.lean`, and `./check -DwarningAsError=true .scratch/Eigen/Integration.lean`. `./check .scratch/Eigen/Audit.lean` reported only propext, Classical.choice and Quot.sound.

## Positivity in progress

`Breakwater/Positive.lean` has **not been created**. The checked draft is `.scratch/Positive/Geometry.lean`. The last command `sh .scratch/Positive/run Geometry` passed. The script concatenates named pieces into `.scratch/Positive/Test.lean`, appends the two namespace endings, and runs `./check -DwarningAsError=true`. Edit the pieces, not Test. No targeted Lake check for Positive yet.

Geometry defines unit-circle coordinates c,s using stereographic projection at t=0 and angle πtx otherwise. It proves continuity, bounds, oddness and a.e. nonvanishing of s, recovery of |x| from c via radius, and the identity
`1 - k(x,y) = logChord(t,x-y)^2 / (scale(x) * scale(y))` with `k = (1 + c(x)c(y) + s(x)s(y))/2 ∈ [0,1]`.

## Next steps, all still unproved

1. In a new scratch piece prove nonnegativity of `Bₙ(g) = ∫ k(x,y)^n g(x)g(y) d(μ×μ)` for integrable g. The base is the squared integral. Twice the successor equals `Bₙ(g) + Bₙ(cg) + Bₙ(sg)`. Equality forces each summand to vanish.
2. Apply `Real.hasSum_pow_div_log_of_abs_lt_one` off the null poles using `ae_logKernel_regular` and `logChord_pos`. The sum is `2π logKernel + log(scale x) + log(scale y)`. Use `hasSum_integral_of_dominated_convergence`, `logKernel_memLp_square`, and L² of the product f(x)f(y). The scale terms integrate to zero for mean-zero f. Use `logOperator_inner` from `Breakwater/LogOperator.lean`.
3. Zero energy forces every c-power moment of f and sf to vanish. Use `exists_polynomial_near_of_continuousOn` on [-1,1] and radius to test against g(x)+g(-x). For even f use reflection. For general f also test against g·s, combine with the sf moments and use `BoundedContinuousFunction.toLp_denseRange` to get sf=0, then f=0. The stronger all-mean-zero version is optional.
4. Transfer to `dirichletOperator t` via `dirichletProjection_inner`, `dirichletInclusion_integral`, and injectivity of inclusion. Agent 1's Dirichlet core was reported built. Agent 2 owns DirichletOperator, whose availability was not checked. All geometry imports were cached. No known setup blocker. Run direct checks and coordinate any targeted Lake build with the build lead under TEAM.md.

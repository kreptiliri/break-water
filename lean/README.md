# Breakwater Lean verification

[Conclusion.lean](Breakwater/Conclusion.lean) proves the zero-count theorem
from the [linear proof note](../audits/breakwater-linear-note.md) for the
basic odd Dirichlet class. The theorem has no additional hypotheses.

```lean
import Breakwater

#check Breakwater.htw_zero_count  -- Breakwater.HTW.Conclusion
#print axioms Breakwater.htw_zero_count
```

[Target.lean](Breakwater/Target.lean) defines the three claims in
`Breakwater.HTW.Conclusion`.

* Each positive integer rank has exactly one eigenvalue.
* Each nonzero eigenfunction of the whole-line equation has exactly one
  positive rank. Rank is one plus the number of **distinct** larger positive
  eigenvalues, with finiteness proved separately.
* Every eigenfunction at rank `n` has exactly `n - 1` zeros in `(0, 1)`.
  All zeros on `[-1, 1]` are simple. The derivative at either endpoint is
  taken within the closed interval.

The space is expressed in derivative coordinates. A `Dirichlet` vector is an
even, mean-zero real L² function on `[-1, 1]`. Its primitive from zero is an
odd pinned function. `HTW.profile` extends that primitive by zero to the line.
`HTW.Equation` uses the whole-line logarithmic integral, the endpoint correction
and the same eigenvalue as the original pinned equation.

`Breakwater.exists_dirichlet_iff` and `Breakwater.HTW.exists_profile_iff`
prove that these representatives are exactly the odd functions vanishing
outside `[-1, 1]` for which some global `g ∈ L²(ℝ)` satisfies
`f(b) - f(a) = ∫ x in a..b, g x` for every real pair `a, b`. This is the
one-dimensional primitive description of odd H¹₀. The identification with
a separately defined weak-derivative Sobolev space still uses the classical
representative and trace theorem outside Lean.

## Replay

Use Python 3, Git and [Elan](https://github.com/leanprover/elan) with `lean` and
`lake` on your path. Run the following from the project directory.

```sh
cd lean
./verify --bootstrap --final
```

The first run needs network access for the toolchain, dependencies and cache.
`lean-toolchain` selects Lean 4.35.0. `lake-manifest.json` pins Mathlib v4.35.0
and its dependencies. Keep the manifest. No `lake update`, prebuilt project
modules, local paths or `.scratch` files are required.

For subsequent runs use `./verify --final`. A missing direct Mathlib import
triggers a selective cache request. Use `--bootstrap` to request that cache
again if a transitive artifact is missing. Runs reuse existing Lake outputs.

The [29 December 2026 audit](../audits/lean-final-verification.log) passed on
unchanged inputs. It checked 751 declarations in 21 modules, including 296
public theorems. The public client confirmed the exact type
`Breakwater.htw_zero_count : Breakwater.HTW.Conclusion`. This theorem and
both primitive equivalences each printed exactly
`[propext, Classical.choice, Quot.sound]`.

## What the verifier checks

1. Lean's `--deps-json` parser reads the root and every Lean source under
   `Breakwater/`. Unreachable local files, missing local modules and umbrella
   Mathlib imports fail the check.
2. When needed, `lake exe cache get` requests the imported Mathlib modules
   and their dependencies. The script disables the automatic full-cache fetch.
3. `lake --wfail build` builds every local module. Warnings fail the check.
4. A Lean audit reads the compiled modules with private declarations visible.
   For every declaration it runs `Lean.collectAxioms`, the function behind
   `#print axioms`. Custom axioms, unsafe declarations and dependencies outside
   `propext`, `Classical.choice` and `Quot.sound` fail the audit. This excludes
   `sorryAx`. The report lists the public theorems and their axiom dependencies.
5. Whenever `Breakwater.Conclusion` is present, Lean checks the final theorem's
   declaring module and exact type. A separate client imports only the public
   root, uses the theorem at the stated type and checks the types and axioms
   of all three results above. The `--final` flag also rejects a tree missing
   the conclusion module.
6. A final comparison checks the sources, verifier, toolchain selection,
   Lake configuration and dependency manifest against the starting snapshot.

Check the exit status after the full run. The declaration count is printed
before the public import test. The pinned toolchain and Mathlib cache are
trusted inputs. A separate [Lean kernel replay](../audits/lean-kernel-replay.log)
checked all 21 compiled project modules against their imports. Reproduce
it with `LEAN_NUM_THREADS=1 lake env leanchecker -v Breakwater`.

Both logs record these SHA-256 fingerprints.

* Sources and build pins — `3d47595dfdec34a735051965eb4fee7ba9bea9f501d3523a2cfc84507c296f28`
* Verifier — `a06c73293247c40787b85f94dc334b7ba9d28581474c9e37e0f13d0f89fe0a09`

The sorted manifest excludes this README and the audit logs. Reproduce the
digests in `lean/` with the following commands.

```sh
shasum -a 256 verify
{
  printf '%s\n' Breakwater.lean lake-manifest.json lakefile.toml lean-toolchain
  find Breakwater -type f -name '*.lean'
} | LC_ALL=C sort | xargs shasum -a 256 | shasum -a 256
```

## Proof map

* [LogKernel](Breakwater/LogKernel.lean) and [LogOperator](Breakwater/LogOperator.lean)
  prove square integrability of the deformed kernels and norm continuity,
  compactness and symmetry of the integral operators.
  [Dirichlet](Breakwater/Dirichlet.lean) constructs the closed derivative
  space, projection, continuous evaluation and sine vectors.
  [DirichletOperator](Breakwater/DirichletOperator.lean) compresses the
  integral operator to that space and proves its pointwise identification
  with the pinned potential.
* [Positive](Breakwater/Positive.lean) proves strict positivity on mean-zero
  data throughout the deformation by expanding the logarithmic kernel and
  using polynomial approximation. [Realization](Breakwater/Realization.lean)
  proves joint continuity of the L² kernel rows and the required regularity
  of the output derivatives, including at the endpoints.
* [Deformation](Breakwater/Deformation.lean) defines the Hilbert kernels for
  the line and circle. [Identity](Breakwater/Identity.lean) derives the principal
  value and squared slope identity for pinned eigenfunctions. [Slope](Breakwater/Slope.lean)
  proves the positive lower bound that rules out a flat zero. The estimates
  include the two ends that meet when the period is two.
* [Ordering](Breakwater/Ordering.lean) identifies and exhausts the ordered
  max–min values. [Eigen](Breakwater/Eigen.lean) proves existence and
  uniqueness of the continuously oriented unit eigenvectors given a
  detecting functional. Here the functional is the slope at zero.
* [Anchor](Breakwater/Anchor.lean) evaluates the period-two logarithmic
  potential of each sine. [SineBridge](Breakwater/SineBridge.lean) uses
  Parseval, symmetry of the kernel and Riesz representation to prove
  completeness in the energy space. For a compact symmetric strictly positive
  realization containing the sine vectors, `PinnedSmoothing.sine_spectrum`
  proves that rank `n` has eigenvalue `1 / (nπ)` and all its eigenvectors are
  multiples of that sine. `sine_anchor` supplies both infinite dimension
  and the correctly ordered modes.
* [Sine](Breakwater/Sine.lean), [Local](Breakwater/Local.lean),
  [Counting](Breakwater/Counting.lean) and [Continuation](Breakwater/Continuation.lean)
  count the sine zeros and carry the count along a family with pinned endpoints,
  simple zeros and jointly continuous values and spatial derivatives.
* [Bridge](Breakwater/Bridge.lean) combines those steps for a realized
  `PinnedSmoothing` family. In [Realization](Breakwater/Realization.lean),
  `dirichlet_log_spectrum` supplies every hypothesis of
  `PinnedSmoothing.log_spectrum` for the concrete operator. The result includes
  strict ordering, decay to zero, continuously oriented unit eigenvectors
  and the zero count for every period. [Target](Breakwater/Target.lean)
  transfers the result at parameter zero to the whole-line equation and
  the intrinsic positive rank.

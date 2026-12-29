# Agent 5 — Target handoff

Stopped on request, 29 December 2026. I own `lean/Breakwater/Slope.lean`, `lean/Breakwater/Identity.lean` and the newly assigned `lean/Breakwater/Target.lean`. Work from `lean/` and read `TEAM.md`. Preserve the other agents’ files. The build lead manages Lake and cache.

## Checked work

- My last `./check Breakwater/Identity.lean` and `./check Breakwater/Slope.lean` both exited 0 without warnings. The parent reported a strict Lake build pass for Identity.
- `./check .scratch/Slope/Audit.lean` passed against the compiled public module. It tests the three pinned points and prints axioms for six results, all limited to `propext`, `Classical.choice`, `Quot.sound`.
- `slopeKernel_lower` proves the uniform bound. Integrability and pole cancellation include both ends at period two. `hilbertTrunc_tendsto_of_pinnedLogPotential` derives the principal value. `squared_slope_identity_of_pinned_eigen` and `slope_ne_zero_of_pinned_eigen` start with the actual pinned eigen-equation. The latter assumes positive eigenvalue, a nonzero odd function, and a continuous derivative including one-sided endpoint derivatives. The smoothing bridge supplies regularity.

## Target has not been implemented

I created only the empty `.scratch/Target/` directory. There is no Target source or unverified proof edit. I read the available Dirichlet and Bridge APIs and the local HTW v2 text in `../study/all-k/.tmp/htw.txt`, lines 199–218 and 426–435. The summary is in `../audits/breakwater-linear-audit.md`, §1. No external research needed.

## Resume here

1. Coordinate the target signature via the parent with agent 6. Read `Breakwater/Dirichlet.lean`, `LogKernel.lean` and `Bridge.lean`, especially `PinnedZeroConclusion`, `PinnedSmoothing.RealizesLog`, `log_equation_iff`, `OrderedConclusion` and `LogSpectrum`. The Dirichlet core and Bridge oleans were present. Concrete smoothing and evaluation lemmas were still in progress.
2. Define the literal whole-line HTW equation independently of the period parameter. A Dirichlet vector represents the derivative. Use its primitive `dirichletEval x w` on the interval, zero outside. HTW (3.1)–(3.4) use c(f) = −(1/π)∫ f(y) log|1−y| dy and M(f)(x) = −χ_{[-1,1]}(x)((1/π)∫ f(y) log|x−y| dy + c(f)x), with λf = M(f). Show equivalence on the interval via `logPotential_zero_param`, zero support and the indicator integral. The value λ is the eigenvalue, not its reciprocal.
3. Define one-based positive rank by positivity and eigenvalue membership, explicit finiteness of the set of strictly larger positive eigenvalues, and n = its ncard + 1. Prove rank transfer from a strictly decreasing exhaustive positive sequence by identifying that set with the image of the natural indices 0 < k < n. Do not infer finiteness from ncard.
4. Apply `LogSpectrum.strict`, `ordered` (positivity, oriented eigenvector existence, zeros), and `classify` at parameter zero with `RealizesLog` and evaluation agreement. Conclude n−1 zeros in (0,1) with simplicity including endpoints for every normalization. No rank-transfer lemma has been checked yet. Use `./check Breakwater/Target.lean` and coordinate its build with the parent.

# Agent 2 — LogOperator

I stopped implementation on 29 December 2026 at the user's request. Work in `lean/`. Read `TEAM.md` and `../audits/breakwater-linear-note.md` first. This is a shared checkout. Keep the other agents' edits intact.

## Last verified state

- `Breakwater/Counting.lean` proves the exact `pinned_count` contract, including endpoint handling. It passed `./check -DwarningAsError=true Breakwater/Counting.lean`.
- `Breakwater/LogKernel.lean` proves the chord estimates, the line limit, the L² majorant and norm continuity on the square, endpoint row integrability, potential parity and pinning, and the off-pole Hilbert derivative formulas.
- `Breakwater/LogOperator.lean` constructs the bounded map from real L² kernels to compact operators, proves the integral representative, norm continuity, symmetry, self-adjointness and symmetry of adjoint compressions. Both log files passed their individual `./check -DwarningAsError=true` runs. The last `lake --wfail build Breakwater.LogOperator` passed all 3047 jobs, including its dependencies.
- `Breakwater/DirichletOperator.lean` passed `./check Breakwater/DirichletOperator.lean` with no diagnostics just before stopping. It defines the compression, proves continuity, compactness, symmetry, its inner-product formula, evenness, triangular Fubini (`swap_primitive`), and the translated interval identity (`tail_difference`). The file ends there. No strict Lake build of this module was run by me.

There are no unverified edits after these checks. Scratch folders match the four module names under `lean/.scratch/`. `LogOperator/Contract.lean` checked the imported interface before the last symmetry additions. Its axiom checks showed only propext, Classical.choice and Quot.sound. The other scratch copies and early failure logs are superseded by the production files.

## First steps for the next session

1. Check Agent 1's latest `Breakwater/Dirichlet.lean` for `dirichletProjection_ae_of_even`, `dirichletEval_eq` (integral from zero), `dirichletEval_odd`, and `dirichletEval_pinned`. These were still being added. Keep DirichletOperator independent of Bridge. Agent 6 owns joint row continuity.
2. In DirichletOperator set `p = dirichletInclusion w`, `W y = dirichletEval y w`. Prove `logPotential t W x = ∫ r in (0 : ℝ)..x, logPotential t p r` on the closed interval. Subtract the two `swap_primitive` identities for rows at x and zero, apply `tail_difference`, and cancel its constant term by `dirichletInclusion_integral`. Oddness gives the value zero at the origin. Use `MeasureTheory.intervalIntegral_integral_swap` for the remaining integral. Product integrability follows from `logKernel_memLp_square` and the lifted L² input via `Integrable.comp_snd` on its square.
3. Apply the projection formula to `logOperator_even` and use `logOperator_apply_ae`. Integrating the resulting derivative from zero to one and using pinning identifies the subtracted constant as `logPotential t W 1`. Export `dirichletOperator_inclusion_ae (t) (w)` with the derivative equal a.e. on the interval to `fun x => logPotential t p x - logPotential t W 1`. Then export `dirichletOperator_eval (t) (w) (x) (hx : x ∈ Icc (-1 : ℝ) 1)` giving `dirichletEval x (dirichletOperator t w) = pinnedLogPotential t W x`. Agent 6 needs both names.
4. Run the project check and coordinate the strict build with the parent. The later adversarial review of the integrated theorem was a separate planned task and has not started.

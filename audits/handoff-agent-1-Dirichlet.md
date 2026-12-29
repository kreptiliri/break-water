# Agent 1 · Dirichlet and integration

I stopped implementation on request. Work from `lean/` and read `TEAM.md` first. Other agents share this checkout.

## What passed

- I own `Breakwater/Local.lean`, `Breakwater/Continuation.lean`, `Breakwater/Dirichlet.lean`, and the umbrella `Breakwater.lean`. Scratch work lives in `.scratch/Local/` and `.scratch/Dirichlet/`.
- `local_unique_zero` matches the exact interface, including both pins. `continuation_count` proves finiteness and exactly n − 1 interior zeros under the stated continuity, derivative, pinning, simple-zero and nonzero scaled-sine assumptions. Independent endpoint and varying-amplitude tests passed.
- The last unchanged-source `LEAN_NUM_THREADS=2 ./verify` passed 3,079 build jobs and checked 390 declarations in 14 modules, including 160 public theorems. See `.scratch/Local/audit.log`. This predates Dirichlet and subsequent changes to Identity, LogOperator, Bridge and other modules.
- The current Dirichlet core passed `./check Breakwater/Dirichlet.lean` and `LEAN_NUM_THREADS=2 lake --no-cache --no-ansi --wfail build +Breakwater.Dirichlet`. Its compiled module is available. The root import of Dirichlet was added afterward and has not been checked. No unfinished proof terms were left in my files.

## Remaining work

The core defines the closed even mean-zero subspace of real L² on [−1,1], its Hilbert-space carrier `Dirichlet`, inclusion, orthogonal projection, membership criterion, evenness, zero integral, projection inner-product identity and `dirichletEval` by integration over `Iic x` against restricted volume. Only the definition and `dirichletEval_eq_setIntegral` are in place for evaluation.

1. First prove `dirichletProjection_ae_of_even` for the DirichletOperator owner. For an a.e. even input v the projected derivative is v minus half the full integral. Subtract a constant L² vector, use `mem_dirichletSpace_iff`, then `dirichletProjection_inner` and orthogonality to constants. Reflection preserves the restricted measure by `dirichlet_neg_preserving`.
2. Prove `dirichletEval_odd`, `dirichletEval_pinned`, and `dirichletEval_eq (x) (hx : x ∈ Icc (-1 : ℝ) 1) (w : Dirichlet)` equating the evaluation to the ordinary interval integral of `dirichletInclusion w` from 0 to x. Useful lemmas include `MeasurePreserving.setIntegral_preimage_emb`, `setIntegral_compl` and `intervalIntegral.integral_Iic_sub_Iic`. Bound squared evaluation differences by |x−y| using `dirichletMoment_norm_sq` on `Ioc` and deduce `continuousOn_dirichletEval`.
3. For `dirichletEval_separates`, extend vanishing integrals from all lower half-lines to all Borel sets by `MeasurableSpace.induction_on_inter` with `borel_eq_generateFrom_Iic`, then use `Lp.induction` on the inner product with the derivative. The selective cache lacked `Mathlib.MeasureTheory.Function.AEEqOfIntegral`. These are untested proof plans.
4. Supply `exists_dirichlet_sine (n : ℕ) (hn : 0 < n) : ∃ u : Dirichlet, ∀ x ∈ Icc (-1 : ℝ) 1, dirichletEval x u = Real.sin (n * Real.pi * x)` using the derivative nπ cos(nπx). No spectral assumptions. Agent 3 owns SineBridge, agent 2 owns DirichletOperator, agent 4 positivity, agent 6 Bridge and smoothing, agent 5 Target and Identity. Preserve those files. A concrete application still requires their results and the remaining evaluation lemmas.
5. Relay new compiled interfaces through the parent. Add newly available modules to the root and rerun the strict verifier when all owners are ready. Include the strengthened Identity and LogOperator. Report only unchanged-source passes. The parent authorized targeted project builds with limited parallelism and the verifier. The build lead manages dependencies.

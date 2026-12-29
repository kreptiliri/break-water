# Agent 3 — SineBridge and build lead

Stopped on request, 29 December 2026. Work from `lean/` in the shared checkout.
Read `TEAM.md` and `../audits/breakwater-linear-note.md`. Preserve other agents'
files. The integrator owns `Breakwater.lean`. No commits were made.

## Passing work

- `Breakwater/Sine.lean` passed `./check Breakwater/Sine.lean` and
  `lake build Breakwater.Sine`. The import audit in `.scratch/Sine/ImportAudit.lean`
  checked all ten theorems, the first-mode empty set and both inward slopes.
  Only `propext`, `Classical.choice` and `Quot.sound` occurred.
- `Breakwater/Anchor.lean` passed `lake --wfail build +Breakwater.Anchor` after
  its final refactor. It proves the period-two Hilbert principal value, the
  logarithmic cosine coefficient, the concrete pinned sine eigenpair with
  eigenvalue `(nπ)⁻¹`, strict decrease, and vanishing endpoint correction for
  odd data. No assumed eigenvalue formula.
- The selective cache and `./check .scratch/Smoke.lean` passed, including
  `Mathlib.MeasureTheory.Integral.Prod`. Setup files include `TEAM.md`,
  `.scratch/modules`, `.scratch/Smoke.lean` and `.scratch/ready`. Leave the cache intact.
- `verify` and `README.md` are mine. `./verify --bootstrap` and `./verify` passed
  on an isolated eight-module snapshot reusing the installed dependencies,
  with 69 declarations and 45 public theorems. The final script revision
  passed `./verify` there. A live run correctly rejected two then-unimported
  modules. No fresh network checkout or final integrated replay was tested.

## Resume here

1. **The only SineBridge draft is `.scratch/Sine/SineBridge.lean`.** It is
   ignored by Git. Preserve it. The last command was
   `./check -DwarningAsError=true .scratch/Sine/SineBridge.lean`.
   Its only diagnostic was the deprecated `ContinuousLinearMap.smul_apply`
   at line 196. Replace with `smul_apply` and rerun. The prior Parseval
   portion passed separately. The latest draft through `R.sine_total` still
   needs a clean check. It uses Fubini and Riesz representation to transfer
   sine-moment separation to the energy space. See `.scratch/Sine/sinebridge.log`.
2. Add `PinnedSmoothing.sine_anchor` for a real Hilbert space with
   `R : PinnedSmoothing A`. Arguments in order are `hrep : R.RealizesLog`,
   `hmodes : ∀ n : ℕ, 0 < n → ∃ u : E, ∀ x ∈ Icc (-1 : ℝ) 1, R.ev x u = Real.sin (n * π * x)`,
   compactness, symmetry and strict positivity of `A 1`. Agent 6 needs
   `(¬FiniteDimensional ℝ E) ∧ ∀ n : ℕ, 0 < n → R.SineMode n (nthRayleigh n (A 1))`.
   Also expose the exact value and eigenvector classification if feasible.
   Choose `u k` from `hmodes (k+1)`. Use the draft's `sine_vector_ne_zero`,
   `sine_vector_action`, `sineValue_strictAnti` and `sine_total`, then agent 4's
   `infiniteDimensional_of_eigenfamily`, `nthRayleigh_eq_of_complete_eigenfamily`
   and `nthRayleigh_eigenvector_eq_smul` in `Breakwater/Ordering.lean`.
   Keep this general. The Dirichlet and realization agents supply concrete inputs.
3. Once clean, copy the draft to `Breakwater/SineBridge.lean`, run
   `lake --wfail build +Breakwater.SineBridge` and notify the parent to arrange
   the root import. A missing local `.olean` during another agent's build has
   been transient. The bridge and ordering APIs were already available.
4. After integration, update the README's proven and conditional scope for
   the new modules and run `./verify` on a stable tree. The verifier discovers
   all sources, rejects omitted root imports, treats warnings as errors and
   audits private and public declarations. No new axioms or unfinished proofs.

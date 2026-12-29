# Private Lean verification workspace

Read ../audits/breakwater-linear-note.md. All agents work inside lean/, same checkout. Each agent writes ONLY their assigned Breakwater/Name.lean plus own scratch files in .scratch/Name/. No changes to dependencies, project config, other agents' work, original studies, frozen data or git. No further agents, external research or uploads. Keep logs small.

Use Lean v4.35.0 and Mathlib v4.35.0. The build lead manages the selective Mathlib cache. Do NOT import all of Mathlib or Mathlib.Tactic. See .scratch/modules for the cache targets. Until .scratch/ready exists, work from source in .lake/packages/mathlib/Mathlib and draft proofs. Then use ./check Breakwater/Name.lean or ./check .scratch/Name/file.lean, no lake build/update/cache calls. Don't give up on transient setup. If an import is missing choose an available module.

Use #check sparingly. No sorry, admit, new axioms, unsafe code or hidden assumptions. Report exact proven scope and any residual assumptions. Use namespace Breakwater. Finish with compiling code and short handoff. No need to edit this file.

## Interface for Local, Counting and Sine
Open Set Filter Topology. Use t : unitInterval, x : ℝ, f d : unitInterval → ℝ → ℝ. Define no shared constants. The parent will compose your proofs. The following are the required theorem signatures (you can supply additional arguments only when truly necessary).

```lean
theorem local_unique_zero (f d : unitInterval → ℝ → ℝ)
    (hf : ContinuousOn (fun q : unitInterval × ℝ => f q.1 q.2) (Set.univ ×ˢ Set.Icc 0 1))
    (hd : ContinuousOn (fun q : unitInterval × ℝ => d q.1 q.2) (Set.univ ×ˢ Set.Icc 0 1))
    (hder : ∀ t x, x ∈ Set.Ioo (0:ℝ) 1 → HasDerivAt (f t) (d t x) x)
    (h0 : ∀ t, f t 0 = 0) (h1 : ∀ t, f t 1 = 0)
    (hs : ∀ t x, x ∈ Set.Icc (0:ℝ) 1 → f t x = 0 → d t x ≠ 0)
    (t : unitInterval) (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) (he : f t z = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0:ℝ) ε, ∀ᶠ s in 𝓝 t,
      ∃! y : ℝ, y ∈ Set.Icc (0:ℝ) 1 ∧ |y-z| < δ ∧ f s y = 0

theorem pinned_count (f : unitInterval → ℝ → ℝ)
    (hf : ContinuousOn (fun q : unitInterval × ℝ => f q.1 q.2) (Set.univ ×ˢ Set.Icc 0 1))
    (h0 : ∀ t, f t 0 = 0) (h1 : ∀ t, f t 1 = 0)
    (hl : ∀ t z, z ∈ Set.Icc (0:ℝ) 1 → f t z = 0 → ∀ ε : ℝ, 0 < ε →
      ∃ δ ∈ Set.Ioo (0:ℝ) ε, ∀ᶠ s in 𝓝 t,
        ∃! y : ℝ, y ∈ Set.Icc (0:ℝ) 1 ∧ |y-z| < δ ∧ f s y = 0)
    (t s : unitInterval) :
    {x : ℝ | x ∈ Set.Ioo (0:ℝ) 1 ∧ f t x = 0}.Finite ∧
    {x : ℝ | x ∈ Set.Ioo (0:ℝ) 1 ∧ f t x = 0}.ncard =
    {x : ℝ | x ∈ Set.Ioo (0:ℝ) 1 ∧ f s x = 0}.ncard

theorem sine_count (n : ℕ) (hn : 0 < n) :
    {x : ℝ | x ∈ Set.Ioo (0:ℝ) 1 ∧ Real.sin (n * Real.pi * x) = 0}.ncard = n - 1
```

module

public import Breakwater.Conclusion
public import Breakwater.Target
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Solution: nodal count for the Huang–Tong–Wei logarithmic operator

Bridges the standalone Mathlib-only statement in `Challenge.lean` to the main
formalization `Breakwater.htw_zero_count` in `../lean/Breakwater/Conclusion.lean`
using `Breakwater.HTW.exists_profile_iff`.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Real

namespace Breakwater.Palomar

/-- Odd functions supported on `[-1, 1]` that are primitives of a global
`L²(ℝ)` function on every real interval. By the classical one-dimensional
Sobolev representative and trace theorem, these are exactly the zero-extended
continuous representatives of `H^1_{0,odd}(-1, 1)`. -/
def BasicClass (f : ℝ → ℝ) : Prop :=
  (∀ x, f (-x) = -f x) ∧
  (∀ x ∉ Icc (-1 : ℝ) 1, f x = 0) ∧
  ∃ g : ℝ → ℝ, MemLp g 2 volume ∧ ∀ a b, f b - f a = ∫ x in a..b, g x

/-- The endpoint pinning constant `c(f) = -(1/π) ∫ f(y) log |1 - y| dy`
from HTW (3.2). -/
def c (f : ℝ → ℝ) : ℝ :=
  -(1 / π) * ∫ y, f y * Real.log |1 - y|

/-- The pinned logarithmic operator `M f` from HTW (3.1), supported on `[-1, 1]`:
`M f(x) = -((1/π) ∫ f(y) log |x - y| dy + c(f) x)` for `x ∈ [-1, 1]` and `0`
outside `[-1, 1]`. -/
def M (f : ℝ → ℝ) : ℝ → ℝ :=
  (Icc (-1 : ℝ) 1).indicator fun x =>
    -((1 / π) * (∫ y, f y * Real.log |x - y|) + c f * x)

/-- The pointwise eigenvalue equation `r f(x) = M f(x)` on `ℝ`, HTW (3.4). -/
def Equation (r : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x, r * f x = M f x

/-- A nontrivial eigenfunction in `BasicClass` for real eigenvalue `r`, with no
extra smoothness, orientation, or normalization assumptions. -/
def Eigenfunction (r : ℝ) (f : ℝ → ℝ) : Prop :=
  BasicClass f ∧ f ≠ 0 ∧ Equation r f

/-- Existence of a nontrivial eigenfunction in `BasicClass` at eigenvalue `r`. -/
def Eigenvalue (r : ℝ) : Prop :=
  ∃ f, Eigenfunction r f

/-- The set of distinct positive eigenvalues strictly larger than `r`. -/
def larger (r : ℝ) : Set ℝ :=
  {s | r < s ∧ 0 < s ∧ Eigenvalue s}

/-- One-based descending spectral rank: `r > 0` is an eigenvalue, the set of
strictly larger positive eigenvalues is finite, and `n` is one plus its
cardinality. -/
def PositiveRank (n : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ Eigenvalue r ∧ (larger r).Finite ∧ n = (larger r).ncard + 1

/-- Exact nodal count and simplicity: `f` has finitely many zeros in `(0, 1)`,
precisely `n - 1` of them, and every zero of `f` on `[-1, 1]` is simple (with
nonzero one-sided inward derivatives within `[-1, 1]` at `±1`). -/
def PinnedZeroConclusion (n : ℕ) (f : ℝ → ℝ) : Prop :=
  {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ f x = 0}.Finite ∧
  {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ f x = 0}.ncard = n - 1 ∧
  ∀ z ∈ Icc (-1 : ℝ) 1, f z = 0 →
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivWithinAt f d (Icc (-1 : ℝ) 1) z

private theorem eigenfunction_iff {r : ℝ} {f : ℝ → ℝ} :
    Eigenfunction r f ↔ Breakwater.HTW.Eigenfunction r f := by
  simp only [Eigenfunction, Breakwater.HTW.Eigenfunction, BasicClass,
    Breakwater.HTW.exists_profile_iff, Equation, Breakwater.HTW.Equation,
    M, Breakwater.HTW.M, c, Breakwater.HTW.c]

private theorem eigenvalue_iff {r : ℝ} :
    Eigenvalue r ↔ Breakwater.HTW.Eigenvalue r := by
  simp only [Eigenvalue, Breakwater.HTW.Eigenvalue, eigenfunction_iff]

private theorem larger_eq (r : ℝ) :
    larger r = Breakwater.HTW.larger r := by
  ext s
  simp only [larger, Breakwater.HTW.larger, mem_ofPred_eq, eigenvalue_iff]

private theorem positiveRank_iff {n : ℕ} {r : ℝ} :
    PositiveRank n r ↔ Breakwater.HTW.PositiveRank n r := by
  simp only [PositiveRank, Breakwater.HTW.PositiveRank, eigenvalue_iff, larger_eq]

/-- Main theorem (HTW §3 nodal-count conjecture):
1. Every positive rank `n ≥ 1` occurs for a unique eigenvalue `r`.
2. Every eigenfunction in `BasicClass` has a unique positive rank (in particular
   all eigenvalues are strictly positive).
3. Every eigenfunction of rank `n` has exactly `n - 1` simple zeros in `(0, 1)`
   and simple zeros on `[-1, 1]`, including nonzero inward slopes at `±1`. -/
theorem htw_nodal_count :
    (∀ n : ℕ, 0 < n → ∃! r, PositiveRank n r) ∧
    (∀ r f, Eigenfunction r f → ∃! n, PositiveRank n r) ∧
    (∀ n r f, PositiveRank n r → Eigenfunction r f → PinnedZeroConclusion n f) := by
  have h := Breakwater.htw_zero_count
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simpa only [positiveRank_iff] using h.ranked n hn
  · intro r f hf
    simpa only [positiveRank_iff] using h.classify r f (eigenfunction_iff.mp hf)
  · intro n r f hr hf
    exact h.zeros n r f (positiveRank_iff.mp hr) (eigenfunction_iff.mp hf)

end Breakwater.Palomar

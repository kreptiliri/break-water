module

public import Breakwater.Local
public import Breakwater.Counting
public import Breakwater.Sine

public section

open Set Filter Topology

namespace Breakwater

/-- A pinned family with simple zeros has the interior zero count of its sine mode
at parameter one. The normalization may have either sign, and the sine formula is
only needed on the open interval. -/
theorem continuation_count (f d : unitInterval → ℝ → ℝ)
    (hf : ContinuousOn (fun q : unitInterval × ℝ => f q.1 q.2) (Set.univ ×ˢ Set.Icc 0 1))
    (hd : ContinuousOn (fun q : unitInterval × ℝ => d q.1 q.2) (Set.univ ×ˢ Set.Icc 0 1))
    (hder : ∀ t x, x ∈ Set.Ioo (0:ℝ) 1 → HasDerivAt (f t) (d t x) x)
    (h0 : ∀ t, f t 0 = 0) (h1 : ∀ t, f t 1 = 0)
    (hs : ∀ t x, x ∈ Set.Icc (0:ℝ) 1 → f t x = 0 → d t x ≠ 0)
    (n : ℕ) (hn : 0 < n)
    (hsine : ∃ a : ℝ, a ≠ 0 ∧ ∀ x ∈ Set.Ioo (0:ℝ) 1,
      f 1 x = a * Real.sin (n * Real.pi * x))
    (t : unitInterval) :
    {x : ℝ | x ∈ Set.Ioo (0:ℝ) 1 ∧ f t x = 0}.Finite ∧
    {x : ℝ | x ∈ Set.Ioo (0:ℝ) 1 ∧ f t x = 0}.ncard = n - 1 := by
  obtain ⟨hfin, hcount⟩ :=
    pinned_count f hf h0 h1 (local_unique_zero f d hf hd hder h0 h1 hs) t 1
  obtain ⟨a, ha, hmode⟩ := hsine
  have hset : {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ f 1 x = 0} =
      {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ a * Real.sin (n * Real.pi * x) = 0} := by
    ext x
    simp only [mem_ofPred_eq]
    exact and_congr_right fun hx => by rw [hmode x hx]
  refine ⟨hfin, hcount.trans ?_⟩
  rw [hset, scaled_sine_count n hn a ha]

end Breakwater

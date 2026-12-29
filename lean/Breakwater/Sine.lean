module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Set.Card
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Data.Int.Interval

/-! The pinned sine modes at the periodic end of the deformation. -/

public section

open Set Filter Topology

namespace Breakwater

/-- The interior zeros are exactly the fractions `k / n` with `0 < k < n`. -/
theorem sine_zeros (n : ℕ) (hn : 0 < n) :
    {x : ℝ | x ∈ Set.Ioo (0:ℝ) 1 ∧ Real.sin (n * Real.pi * x) = 0} =
      (fun k : ℤ => (k : ℝ) / n) '' Set.Ioo (0 : ℤ) n := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hmem (k : ℤ) : (k : ℝ) / n ∈ Set.Ioo (0 : ℝ) 1 ↔ k ∈ Set.Ioo (0 : ℤ) n := by
    rw [Set.mem_Ioo, Set.mem_Ioo, div_pos_iff_of_pos_right hn', div_lt_one hn']
    norm_cast
  ext x
  constructor
  · rintro ⟨hx, hs⟩
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hs
    rw [mul_right_comm (n : ℝ) Real.pi x, mul_comm (n : ℝ) x] at hk
    have hkx : (k : ℝ) / n = x :=
      (div_eq_iff hn'.ne').mpr (mul_right_cancel₀ Real.pi_ne_zero hk)
    exact ⟨k, (hmem k).mp (hkx.symm ▸ hx), hkx⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨(hmem k).mpr hk, ?_⟩
    rw [mul_right_comm, mul_div_cancel₀ _ hn'.ne', Real.sin_int_mul_pi]

theorem sine_count (n : ℕ) (hn : 0 < n) :
    {x : ℝ | x ∈ Set.Ioo (0:ℝ) 1 ∧ Real.sin (n * Real.pi * x) = 0}.ncard = n - 1 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hi : Function.Injective (fun k : ℤ => (k : ℝ) / n) := by
    intro k l h
    exact Int.cast_injective ((div_left_inj' hn').mp h)
  rw [sine_zeros n hn, Set.ncard_image_of_injective _ hi, ← Finset.coe_Ioo,
    Set.ncard_coe_finset, Int.card_Ioo]
  omega

/-- Finiteness is explicit even for the first mode, where the count is zero. -/
theorem scaled_sine_zeros_finite (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : a ≠ 0) :
    {x : ℝ | x ∈ Set.Ioo (0:ℝ) 1 ∧ a * Real.sin (n * Real.pi * x) = 0}.Finite := by
  simp only [mul_eq_zero, ha, false_or]
  rw [sine_zeros n hn]
  exact (Set.finite_Ioo _ _).image _

/-- Counts are unchanged by the choice of sign or normalization of an eigenfunction. -/
theorem scaled_sine_count (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : a ≠ 0) :
    {x : ℝ | x ∈ Set.Ioo (0:ℝ) 1 ∧ a * Real.sin (n * Real.pi * x) = 0}.ncard = n - 1 := by
  simpa only [mul_eq_zero, ha, false_or] using sine_count n hn

theorem scaled_sine_zero (n : ℕ) (a : ℝ) :
    a * Real.sin (n * Real.pi * 0) = 0 := by
  simp

theorem scaled_sine_one (n : ℕ) (a : ℝ) :
    a * Real.sin (n * Real.pi * 1) = 0 := by
  rw [mul_one, Real.sin_nat_mul_pi, mul_zero]

/-- This formula also gives the one-sided slopes at both pins. -/
theorem scaled_sine_hasDerivAt (n : ℕ) (a x : ℝ) :
    HasDerivAt (fun y : ℝ => a * Real.sin (n * Real.pi * y))
      (a * (n * Real.pi) * Real.cos (n * Real.pi * x)) x := by
  rw [mul_assoc a, mul_comm ((n : ℝ) * Real.pi) (Real.cos _)]
  exact (hasDerivAt_const_mul (x := x) ((n : ℝ) * Real.pi)).sin.const_mul a

theorem scaled_sine_slope_ne_zero (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : a ≠ 0)
    (x : ℝ) (hx : a * Real.sin (n * Real.pi * x) = 0) :
    a * (n * Real.pi) * Real.cos (n * Real.pi * x) ≠ 0 := by
  have hs := (mul_eq_zero.mp hx).resolve_left ha
  have hc : Real.cos (n * Real.pi * x) ≠ 0 := by
    rcases Real.sin_eq_zero_iff_cos_eq.mp hs with h | h <;> simp [h]
  exact mul_ne_zero (mul_ne_zero ha (mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') Real.pi_ne_zero)) hc

theorem scaled_sine_deriv_ne_zero (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : a ≠ 0)
    (x : ℝ) (hx : a * Real.sin (n * Real.pi * x) = 0) :
    deriv (fun y : ℝ => a * Real.sin (n * Real.pi * y)) x ≠ 0 := by
  rw [(scaled_sine_hasDerivAt n a x).deriv]
  exact scaled_sine_slope_ne_zero n hn a ha x hx

/-- In particular the inward derivatives at the pinned endpoints are nonzero. -/
theorem scaled_sine_derivWithin_ne_zero (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : a ≠ 0)
    (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hz : a * Real.sin (n * Real.pi * x) = 0) :
    derivWithin (fun y : ℝ => a * Real.sin (n * Real.pi * y)) (Set.Icc 0 1) x ≠ 0 := by
  rw [(scaled_sine_hasDerivAt n a x).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc_zero_one x hx)]
  exact scaled_sine_slope_ne_zero n hn a ha x hz

end Breakwater

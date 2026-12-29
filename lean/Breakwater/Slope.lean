module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Positivity of the squared slope at a zero

The line and circle kernels are total functions. All comparisons that need a nonzero
denominator are made off the diagonal and the two possible period joins. The exceptional
points have zero Lebesgue measure, even for a zero at an endpoint.
-/

public section

open MeasureTheory Set
open scoped Real NNReal

namespace Breakwater

/-- The kernel in the squared slope formula, with inverse period parameter `t`. -/
@[expose] noncomputable def slopeKernel (t : unitInterval) (s : ℝ) : ℝ :=
  if (t : ℝ) = 0 then 1 / (π * s ^ 2)
  else π * (t : ℝ) ^ 2 / 4 / Real.sin (π * (t : ℝ) * s / 2) ^ 2

theorem slopeKernel_nonneg (t : unitInterval) (s : ℝ) : 0 ≤ slopeKernel t s := by
  unfold slopeKernel
  split <;> positivity

/-- Reflect the sine chord at the middle of a period. The short distance to either
end of the interval controls the denominator even when `t = 1`. -/
theorem slope_sin_chord (t : unitInterval) {s : ℝ} (hs : |s| ≤ 2) :
    (t : ℝ) * min |s| (2 - |s|) ≤ |Real.sin (π * (t : ℝ) * s / 2)| := by
  have ht := t.property.1
  have ht' := t.property.2
  have hd : (t : ℝ) * |s| ≤ 2 := (mul_le_of_le_one_left (abs_nonneg s) ht').trans hs
  have ha : |π * (t : ℝ) * s / 2| = π / 2 * ((t : ℝ) * |s|) := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ π * (t : ℝ)),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hap : |π * (t : ℝ) * s / 2| ≤ π := by
    rw [ha]
    linarith [mul_le_mul_of_nonneg_left hd Real.pi_pos.le]
  rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi hap, ha]
  by_cases hu : (t : ℝ) * |s| ≤ 1
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) ht).trans
      (Real.le_sin_mul (mul_nonneg ht (abs_nonneg _)) hu)
  · have hr := Real.le_sin_mul (sub_nonneg.mpr hd) (by linarith)
    rw [show π / 2 * (2 - (t : ℝ) * |s|) = π - π / 2 * ((t : ℝ) * |s|) by ring,
      Real.sin_pi_sub] at hr
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) ht).trans (le_trans ?_ hr)
    linarith

theorem slope_sin_ne_zero (t : unitInterval) (ht : (t : ℝ) ≠ 0)
    {s : ℝ} (h0 : 0 < |s|) (h2 : |s| < 2) :
    Real.sin (π * (t : ℝ) * s / 2) ≠ 0 := by
  have ht' := lt_of_le_of_ne t.property.1 (Ne.symm ht)
  exact abs_pos.mp ((mul_pos ht' (lt_min h0 (sub_pos.mpr h2))).trans_le
    (slope_sin_chord t h2.le))

/-- The periodic kernel dominates the line kernel at every regular separation. -/
theorem line_le_slopeKernel (t : unitInterval) {s : ℝ} (h0 : 0 < |s|) (h2 : |s| < 2) :
    1 / (π * s ^ 2) ≤ slopeKernel t s := by
  have hs := abs_pos.mp h0
  unfold slopeKernel
  split
  · exact le_rfl
  · rename_i ht
    have hsin := slope_sin_ne_zero t ht h0 h2
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact Real.sin_sq_le_sq.trans_eq (by ring)

/-- Uniform lower bound, independent of the period. -/
theorem slopeKernel_lower (t : unitInterval) {s : ℝ} (h0 : 0 < |s|) (h2 : |s| < 2) :
    1 / (4 * π) ≤ slopeKernel t s := by
  have hs := abs_pos.mp h0
  have hsq : s ^ 2 ≤ 4 := by
    have h := sq_le_sq.mpr (by simpa using h2.le : |s| ≤ |(2 : ℝ)|)
    norm_num at h
    exact h
  refine le_trans ?_ (line_le_slopeKernel t h0 h2)
  rw [mul_comm 4 π]
  exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le)

/-- Discard both endpoints and the point `z`. This also covers the double pole at
the identified endpoints of the shortest period. -/
theorem ae_regular_separation {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    ∀ᵐ y ∂volume.restrict (Icc (-1 : ℝ) 1), 0 < |z - y| ∧ |z - y| < 2 := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, Measure.ae_ne _ z] with y hy hyz
  exact ⟨abs_pos.mpr (sub_ne_zero.mpr hyz.symm),
    abs_lt.mpr ⟨by linarith [hz.1, hy.2], by linarith [hz.2, hy.1]⟩⟩

/-- An explicit lower bound for the integral in the squared slope formula. -/
theorem slope_integral_lower (t : unitInterval) (w : ℝ → ℝ)
    {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1)
    (hint : IntegrableOn (fun y => w y ^ 2 * slopeKernel t (z - y)) (Icc (-1 : ℝ) 1)) :
    (∫ y in Icc (-1 : ℝ) 1, w y ^ 2) * (1 / (4 * π)) ≤
      ∫ y in Icc (-1 : ℝ) 1, w y ^ 2 * slopeKernel t (z - y) := by
  rw [← integral_mul_const]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => ?_) hint ?_
  · exact mul_nonneg (sq_nonneg _) (by positivity)
  · filter_upwards [ae_regular_separation hz] with y hy
    exact mul_le_mul_of_nonneg_left (slopeKernel_lower t hy.1 hy.2) (sq_nonneg _)

/-- The scalar `d` is the interior slope at `z`, including the one-sided slope at either end.
The squared identity is an explicit premise here. -/
theorem slope_ne_zero_on_Icc (t : unitInterval) (w : ℝ → ℝ) {z μ b d : ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 1) (hμ : 0 < μ)
    (hw : 0 < ∫ y in Icc (-1 : ℝ) 1, w y ^ 2)
    (hint : IntegrableOn (fun y => w y ^ 2 * slopeKernel t (z - y)) (Icc (-1 : ℝ) 1))
    (hid : μ ^ 2 * d ^ 2 = b ^ 2 + μ * ∫ y in Icc (-1 : ℝ) 1,
      w y ^ 2 * slopeKernel t (z - y)) : d ≠ 0 := by
  have hI := (mul_pos hw (by positivity : (0 : ℝ) < 1 / (4 * π))).trans_le
    (slope_integral_lower t w hz hint)
  have hd : 0 < μ ^ 2 * d ^ 2 := by
    rw [hid]
    exact add_pos_of_nonneg_of_pos (sq_nonneg b) (mul_pos hμ hI)
  intro he
  simp [he] at hd

/-- Version for the pinned zero count on the positive half-interval. -/
theorem slope_ne_zero (t : unitInterval) (w : ℝ → ℝ) {z μ b d : ℝ}
    (hz : z ∈ Icc (0 : ℝ) 1) (hμ : 0 < μ)
    (hw : 0 < ∫ y in Icc (-1 : ℝ) 1, w y ^ 2)
    (hint : IntegrableOn (fun y => w y ^ 2 * slopeKernel t (z - y)) (Icc (-1 : ℝ) 1))
    (hid : μ ^ 2 * d ^ 2 = b ^ 2 + μ * ∫ y in Icc (-1 : ℝ) 1,
      w y ^ 2 * slopeKernel t (z - y)) : d ≠ 0 :=
  slope_ne_zero_on_Icc t w ⟨by linarith [hz.1], hz.2⟩ hμ hw hint hid

/-! ## Cancellation at poles and integrability -/

/-- At a zero of a pinned Lipschitz function the same linear estimate holds in the
ordinary distance and in the distance across the glued endpoints. -/
theorem pinned_lipschitz_bound {w : ℝ → ℝ} {K : ℝ≥0}
    (hw : LipschitzOnWith K w (Icc (-1 : ℝ) 1)) (hm : w (-1) = 0) (hp : w 1 = 0)
    {z y : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (hwz : w z = 0) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |w y| ≤ (K : ℝ) * min |z - y| (2 - |z - y|) := by
  have h (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) (hzero : w x = 0) :
      |w y| ≤ (K : ℝ) * |x - y| := by
    simpa [Real.dist_eq, hzero] using hw.dist_le_mul x hx y hy
  have hK : 0 ≤ (K : ℝ) := K.property
  rw [mul_min_of_nonneg _ _ hK]
  refine le_min (h z hz hwz) ?_
  rcases le_total y z with hle | hle
  · refine (h (-1) (by norm_num) hm).trans (mul_le_mul_of_nonneg_left ?_ K.property)
    rw [abs_of_nonpos (sub_nonpos.mpr hy.1), abs_of_nonneg (sub_nonneg.mpr hle)]
    linarith [hz.2]
  · refine (h 1 (by norm_num) hp).trans (mul_le_mul_of_nonneg_left ?_ K.property)
    rw [abs_of_nonneg (sub_nonneg.mpr hy.2), abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith [hz.1]

/-- A uniform bound on the weighted kernel after quadratic cancellation. -/
theorem sq_mul_slopeKernel_le (t : unitInterval) {K u s : ℝ} (hK : 0 ≤ K)
    (h0 : 0 < |s|) (h2 : |s| < 2) (hu : |u| ≤ K * min |s| (2 - |s|)) :
    u ^ 2 * slopeKernel t s ≤ π / 4 * K ^ 2 := by
  unfold slopeKernel
  split
  · have hs := abs_pos.mp h0
    have hu' := hu.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hK)
    have hsq := sq_le_sq.mpr (hu'.trans (le_abs_self _))
    rw [mul_pow, sq_abs] at hsq
    rw [mul_one_div, div_le_iff₀ (by positivity)]
    have hpi : 4 ≤ π ^ 2 := by nlinarith [Real.two_le_pi]
    linarith only [hsq, mul_le_mul_of_nonneg_right hpi (by positivity : 0 ≤ K ^ 2 * s ^ 2)]
  · rename_i ht
    have hsin := slope_sin_ne_zero t ht h0 h2
    have hmul : |(t : ℝ) * u| ≤ |K * Real.sin (π * (t : ℝ) * s / 2)| := by
      rw [abs_mul, abs_mul, abs_of_nonneg t.property.1, abs_of_nonneg hK]
      refine (mul_le_mul_of_nonneg_left hu t.property.1).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (slope_sin_chord t h2.le) hK
    have hsq := sq_le_sq.mpr hmul
    rw [mul_pow, mul_pow] at hsq
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hsq Real.pi_pos.le]

theorem measurable_slopeKernel (t : unitInterval) : Measurable (slopeKernel t) := by
  unfold slopeKernel
  by_cases ht : (t : ℝ) = 0
  · simp only [ite_eq_left ht]
    fun_prop
  · simp only [ite_eq_right ht]
    fun_prop

/-- The weighted kernel is integrable for every pinned Lipschitz function vanishing at
`z`. This includes both pieces of the period cut when `z = ±1` and `t = 1`. -/
theorem slope_integrable (t : unitInterval) {w : ℝ → ℝ} {K : ℝ≥0}
    (hw : LipschitzOnWith K w (Icc (-1 : ℝ) 1)) (hm : w (-1) = 0) (hp : w 1 = 0)
    {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (hwz : w z = 0) :
    IntegrableOn (fun y => w y ^ 2 * slopeKernel t (z - y)) (Icc (-1 : ℝ) 1) := by
  have hconst : IntegrableOn (fun _ : ℝ => π / 4 * (K : ℝ) ^ 2) (Icc (-1 : ℝ) 1) :=
    continuous_const.integrableOn_Icc
  refine Integrable.mono' hconst ?_ ?_
  · have hJ : Measurable (fun y : ℝ => slopeKernel t (z - y)) :=
      (measurable_slopeKernel t).comp (measurable_const.sub measurable_id)
    exact ((hw.continuousOn.pow 2).aestronglyMeasurable measurableSet_Icc).mul
      hJ.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc, ae_regular_separation hz] with y hy hs
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (slopeKernel_nonneg _ _))]
    exact sq_mul_slopeKernel_le t K.property hs.1 hs.2
      (pinned_lipschitz_bound hw hm hp hz hwz hy)

/-- Continuous derivatives up to the boundary (with one-sided values there) give the
Lipschitz estimate used above. -/
theorem pinned_lipschitz_of_deriv {w d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc (-1 : ℝ) 1))
    (hder : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt w (d x) (Icc (-1 : ℝ) 1) x) :
    ∃ K : ℝ≥0, LipschitzOnWith K w (Icc (-1 : ℝ) 1) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hd
  refine ⟨C.toNNReal, (convex_Icc _ _).lipschitzOnWith_of_nnnorm_hasDerivWithin_le hder ?_⟩
  intro x hx
  exact NNReal.coe_le_coe.mp ((hC x hx).trans (Real.le_coe_toNNReal C))

theorem slope_integrable_of_deriv (t : unitInterval) {w d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc (-1 : ℝ) 1))
    (hder : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt w (d x) (Icc (-1 : ℝ) 1) x)
    (hm : w (-1) = 0) (hp : w 1 = 0) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1)
    (hwz : w z = 0) :
    IntegrableOn (fun y => w y ^ 2 * slopeKernel t (z - y)) (Icc (-1 : ℝ) 1) := by
  obtain ⟨K, hK⟩ := pinned_lipschitz_of_deriv hd hder
  exact slope_integrable t hK hm hp hz hwz

end Breakwater

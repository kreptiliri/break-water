module

public import Breakwater.Deformation
public import Breakwater.LogKernel
public import Breakwater.Sine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The period-two sine modes

The same finite trigonometric sum removes the pole in the symmetric Hilbert
integral and gives the cosine coefficient of the logarithmic kernel. -/

public section

open Set MeasureTheory Filter Topology
open scoped Real Interval

namespace Breakwater

/-- Continuous quotient of `sin (n π x)` by `sin (π x / 2)` at every pole. -/
private noncomputable def sineRatio : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, x => sineRatio n x + 2 * Real.cos (n * π * x + π * x / 2)

private theorem continuous_sineRatio (n : ℕ) : Continuous (sineRatio n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    change Continuous fun x => sineRatio n x + 2 * Real.cos (n * π * x + π * x / 2)
    exact ih.add (by fun_prop)

private theorem sin_eq_sineRatio (n : ℕ) (x : ℝ) :
    Real.sin (n * π * x) = Real.sin (π * x / 2) * sineRatio n x := by
  induction n with
  | zero => simp [sineRatio]
  | succ n ih =>
    have h := Real.two_mul_sin_mul_cos (π * x / 2) (n * π * x + π * x / 2)
    rw [show π * x / 2 - (n * π * x + π * x / 2) = -(n * π * x) by ring, Real.sin_neg,
      show π * x / 2 + (n * π * x + π * x / 2) = (↑(n + 1) : ℝ) * π * x by
        push_cast; ring] at h
    rw [sineRatio, mul_add, ← ih]
    linarith only [h]

private noncomputable def cotSine (n : ℕ) (x : ℝ) : ℝ :=
  Real.cos (π * x / 2) * sineRatio n x

private theorem continuous_cotSine (n : ℕ) : Continuous (cotSine n) :=
  Continuous.mul (by fun_prop) (continuous_sineRatio n)

private theorem cotSine_succ (n : ℕ) (x : ℝ) :
    cotSine (n + 1) x = cotSine n x +
      (Real.cos (n * π * x) + Real.cos ((↑(n + 1) : ℝ) * π * x)) := by
  have h := Real.two_mul_cos_mul_cos (n * π * x + π * x / 2) (π * x / 2)
  rw [add_sub_cancel_right,
    show n * π * x + π * x / 2 + π * x / 2 = (↑(n + 1) : ℝ) * π * x by
      push_cast; ring] at h
  rw [cotSine, sineRatio, cotSine, ← h]
  ring

private theorem integral_mode_cos (n : ℕ) :
    (∫ x in (0 : ℝ)..1, Real.cos (n * π * x)) = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · simp [hn]
  have hnπ : (n : ℝ) * π ≠ 0 := by positivity
  rw [intervalIntegral.integral_comp_mul_left Real.cos hnπ, integral_cos, mul_zero, mul_one,
    Real.sin_nat_mul_pi, Real.sin_zero, sub_self, smul_zero, ite_eq_right hn]

private theorem integral_cotSine (n : ℕ) :
    (∫ x in (0 : ℝ)..1, cotSine n x) = if n = 0 then 0 else 1 := by
  have hc (k : ℕ) : IntervalIntegrable (fun x => Real.cos (k * π * x)) volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  induction n with
  | zero => simp [cotSine, sineRatio]
  | succ n ih =>
    simp only [cotSine_succ]
    rw [intervalIntegral.integral_add ((continuous_cotSine n).intervalIntegrable _ _)
      ((hc n).add (hc (n + 1))), intervalIntegral.integral_add (hc n) (hc (n + 1)),
      ih, integral_mode_cos, integral_mode_cos]
    by_cases hn : n = 0 <;> simp [hn]

private theorem sin_half_pos {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    0 < Real.sin (π * s / 2) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · exact div_pos (mul_pos Real.pi_pos hs.1) zero_lt_two
  · linarith only [mul_le_mul_of_nonneg_left hs.2 Real.pi_pos.le, Real.pi_pos]

/-- The symmetric principal value of the period-two Hilbert kernel on a sine.
The integration variable is the positive displacement from the evaluation point. -/
theorem periodic_hilbert_sine (n : ℕ) (hn : 0 < n) (a x : ℝ) :
    Tendsto (fun ε : ℝ => ∫ s in ε..1, hilbertKernel 1 s *
      (a * Real.sin (n * π * (x - s)) - a * Real.sin (n * π * (x + s))))
      (𝓝[>] 0) (𝓝 (-(a * Real.cos (n * π * x)))) := by
  have hc := continuous_cotSine n
  have hi := (intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable 0 1)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).continuousAt
  have hlim := (hi.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul
    (-(a * Real.cos (n * π * x)))
  rw [integral_cotSine, ite_eq_right hn.ne', mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with ε hε hε'
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le (show ε ≤ 1 from le_of_lt hε')] at hs
  have hsin := (sin_half_pos (s := s) ⟨lt_of_lt_of_le hε hs.1, hs.2⟩).ne'
  simp only [hilbertKernel, Set.Icc.coe_one,
    ite_eq_right one_ne_zero, mul_one, mul_sub, mul_add, Real.sin_sub, Real.sin_add,
    sin_eq_sineRatio n s, cotSine]
  field_simp
  ring

private theorem period_log_eq (s : ℝ) :
    logKernel 1 s = -(π⁻¹) * Real.log (2 / π * Real.sin (π * s / 2)) := by
  rw [logKernel_of_pos (by simp), Real.log_abs]
  simp

theorem logKernel_one_periodic : Function.Periodic (logKernel 1) 2 := by
  intro s
  rw [period_log_eq, period_log_eq, show π * (s + 2) / 2 = π * s / 2 + π by ring,
    Real.sin_add_pi, mul_neg, Real.log_neg_eq_log]

/-- The two endpoints coincide at period two. Odd inputs therefore require
no linear correction to their potential. -/
theorem logPotential_one_of_odd {w : ℝ → ℝ} (ho : ∀ y ∈ Icc (-1 : ℝ) 1, w (-y) = -w y) :
    logPotential 1 w 1 = 0 := by
  have h : logPotential 1 w 1 = logPotential 1 w (-1) := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro y _
    dsimp only
    rw [show 1 - y = -1 - y + 2 by ring, logKernel_one_periodic (-1 - y)]
  rw [logPotential_neg 1 ho 1] at h
  linarith only [h]

private theorem period_log_integrable (a b : ℝ) :
    IntervalIntegrable (logKernel 1) volume a b := by
  apply logKernel_one_periodic.intervalIntegrable two_ne_zero (t := -1) _ a b
  rw [show (-1 : ℝ) + 2 = 1 by norm_num,
    intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have h := (logKernel_memLp_section 1 (x := 0) (by norm_num)).integrable (by norm_num)
  simpa only [IntegrableOn, zero_sub, logKernel_neg] using h

private theorem continuous_period_log_sine (n : ℕ) :
    Continuous (fun s : ℝ => logKernel 1 s * Real.sin (n * π * s)) := by
  have hg : Continuous (fun s : ℝ => 2 / π * Real.sin (π * s / 2)) := by fun_prop
  have h := ((Real.continuous_mul_log.comp hg).mul (continuous_sineRatio n)).const_mul
    (-(1 / 2 : ℝ))
  convert! h using 1
  funext s
  rw [period_log_eq, sin_eq_sineRatio n s]
  simp only [Pi.mul_apply, Function.comp_apply]
  ring

private theorem period_log_deriv {s : ℝ} (hs : s ∈ Ioc (0 : ℝ) 1) :
    HasDerivAt (logKernel 1) (-(1 / 2) * (Real.cos (π * s / 2) / Real.sin (π * s / 2))) s := by
  have h0 : 0 < |s| := abs_pos.mpr hs.1.ne'
  have h2 : |s| < 2 := by rw [abs_of_pos hs.1]; linarith [hs.2]
  simpa [hilbertKernel, neg_mul] using hasDerivAt_logKernel 1 h0 h2

/-- With Lebesgue measure on the half-period, the cosine coefficient of the
logarithmic kernel is `1 / (2 n π)`. The product used in integration by parts
is continuous even at the logarithmic singularity. -/
theorem period_log_cos (n : ℕ) (hn : 0 < n) :
    (∫ s in (0 : ℝ)..1, logKernel 1 s * Real.cos (n * π * s)) = (2 * (n * π))⁻¹ := by
  have hi : IntervalIntegrable (fun s => logKernel 1 s * Real.cos (n * π * s)) volume 0 1 :=
    (period_log_integrable 0 1).mul_continuousOn (by fun_prop)
  have hi₁ := hi.const_mul (n * π)
  have hi₂ := ((continuous_cotSine n).intervalIntegrable (μ := volume) 0 1).const_mul (1 / 2)
  have hd (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (fun y => logKernel 1 y * Real.sin (n * π * y))
        (n * π * (logKernel 1 s * Real.cos (n * π * s)) - (1 / 2) * cotSine n s) s := by
    have hs' : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    have hsin := (sin_half_pos hs').ne'
    convert! (period_log_deriv hs').fun_mul (hasDerivAt_const_mul (x := s) (n * π)).sin using 1
    rw [sin_eq_sineRatio n s, cotSine]
    field_simp
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (continuous_period_log_sine n).continuousOn hd (hi₁.sub hi₂)
  rw [intervalIntegral.integral_sub hi₁ hi₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_cotSine, ite_eq_right hn.ne', mul_one,
    mul_one, Real.sin_nat_mul_pi, mul_zero, mul_zero, Real.sin_zero, mul_zero, sub_zero] at h
  have hnπ : (n : ℝ) * π ≠ 0 := by positivity
  apply mul_left_cancel₀ hnπ
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hnπ, one_mul]
  linarith only [h]

/-- Convolution over one full period, with the kernel and normalization of
`logPotential`. No input eigenvalue or transform formula is required. -/
theorem logPotential_sine (n : ℕ) (hn : 0 < n) (a x : ℝ) :
    logPotential 1 (fun y => a * Real.sin (n * π * y)) x =
      (n * π)⁻¹ * (a * Real.sin (n * π * x)) := by
  let f := fun s : ℝ => logKernel 1 s * (a * Real.sin (n * π * (x - s)))
  have hp : Function.Periodic f 2 := by
    intro s
    dsimp only [f]
    rw [logKernel_one_periodic s,
      show n * π * (x - (s + 2)) = n * π * (x - s) - n * (2 * π) by ring,
      Real.sin_sub_nat_mul_two_pi]
  have hi (b c : ℝ) : IntervalIntegrable f volume b c :=
    (period_log_integrable b c).mul_continuousOn (by fun_prop)
  have hj : IntervalIntegrable (fun s => f (-s)) volume 0 1 := by
    simpa only [neg_zero, neg_neg] using (IntervalIntegrable.iff_comp_neg (by simp)).mp (hi 0 (-1))
  calc
    _ = ∫ y in (-1 : ℝ)..1, f (x - y) := by
      rw [logPotential, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      simp only [f, sub_sub_cancel]
    _ = ∫ s in (-1 : ℝ)..1, f s := by
      rw [intervalIntegral.integral_comp_sub_left f x, show x - (-1) = x - 1 + 2 by ring,
        hp.intervalIntegral_add_eq (x - 1) (-1), show (-1 : ℝ) + 2 = 1 by norm_num]
    _ = ∫ s in (0 : ℝ)..1, f (-s) + f s := by
      rw [intervalIntegral.integral_add hj (hi 0 1), intervalIntegral.integral_comp_neg f,
        neg_zero, intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
    _ = 2 * (a * Real.sin (n * π * x)) *
        ∫ s in (0 : ℝ)..1, logKernel 1 s * Real.cos (n * π * s) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro s _
      simp only [f, logKernel_neg, mul_sub, Real.sin_sub, mul_neg, Real.sin_neg, Real.cos_neg]
      ring
    _ = _ := by
      rw [period_log_cos n hn, mul_inv_rev]
      ring

/-- The endpoint correction vanishes on every sine mode. -/
theorem pinnedLogPotential_sine (n : ℕ) (hn : 0 < n) (a x : ℝ) :
    pinnedLogPotential 1 (fun y => a * Real.sin (n * π * y)) x =
      (n * π)⁻¹ * (a * Real.sin (n * π * x)) := by
  rw [pinnedLogPotential, logPotential_sine n hn, logPotential_sine n hn,
    scaled_sine_one, mul_zero, mul_zero, sub_zero]

theorem sine_nonzero_point (n : ℕ) (hn : 0 < n) :
    ∃ x ∈ Ioo (0 : ℝ) 1, Real.sin (n * π * x) = 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨1 / (2 * n), ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩, ?_⟩
  rw [show n * π * (1 / (2 * n)) = π / 2 by field_simp, Real.sin_pi_div_two]

/-- A nonzero eigenfunction of the concrete pinned potential, as an equality
of functions on the real line. -/
theorem periodic_sine_eigenpair (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : a ≠ 0) :
    let w := fun y : ℝ => a * Real.sin (n * π * y)
    w ≠ 0 ∧ pinnedLogPotential 1 w = (n * π)⁻¹ • w := by
  constructor
  · obtain ⟨x, -, hx⟩ := sine_nonzero_point n hn
    intro he
    apply ha
    simpa only [hx, mul_one, Pi.zero_apply] using congrFun he x
  · funext x
    exact pinnedLogPotential_sine n hn a x

theorem sine_eigenvalue_strictAnti :
    StrictAntiOn (fun n : ℕ => (n * π)⁻¹) (Ioi 0) := by
  intro n hn m hm hnm
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  exact (inv_lt_inv₀ (by positivity) (by positivity)).mpr
    (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hnm) Real.pi_pos)

end Breakwater

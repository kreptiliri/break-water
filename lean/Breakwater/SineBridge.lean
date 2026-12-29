module

public import Breakwater.Anchor
public import Breakwater.Bridge
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Completeness and ordering of the sine modes at period two -/

public section

open Set MeasureTheory
open scoped Real RealInnerProductSpace Interval

namespace Breakwater

local notation "J" => Icc (-1 : ℝ) 1
local notation "ν" => volume.restrict J

private theorem odd_setIntegral_zero {f : ℝ → ℝ} (h : ∀ x ∈ J, f (-x) = -f x) :
    (∫ x in J, f x) = 0 := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hi : (∫ x in (-1 : ℝ)..1, f x) = -(∫ x in (-1 : ℝ)..1, f x) := by
    calc
      _ = ∫ x in (-1 : ℝ)..1, f (-x) := by
        rw [intervalIntegral.integral_comp_neg f, neg_neg]
      _ = _ := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact h
  linarith only [hi]

private theorem sine_moment_integer {f : ℝ → ℝ}
    (h : ∀ n : ℕ, 0 < n → (∫ x in J, Real.sin (n * π * x) * f x) = 0) (k : ℤ) :
    (∫ x in J, Real.sin (k * π * x) * f x) = 0 := by
  have hn (n : ℕ) : (∫ x in J, Real.sin (n * π * x) * f x) = 0 := by
    by_cases h0 : n = 0
    · simp [h0]
    exact h n (Nat.pos_of_ne_zero h0)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa only [Int.cast_natCast] using hn n
  · simp only [Int.cast_neg, Int.cast_natCast, neg_mul, Real.sin_neg, integral_neg, hn, neg_zero]

private theorem fourier_mode_real (k : ℤ) (x y : ℝ) :
    fourier (-k) (x : AddCircle ((1 : ℝ) - -1)) • (y : ℂ) =
      ((Real.cos (k * π * x) * y : ℝ) : ℂ) -
        ((Real.sin (k * π * x) * y : ℝ) : ℂ) * Complex.I := by
  rw [smul_eq_mul, fourier_coe_apply]
  rw [show (2 : ℂ) * π * Complex.I * ↑(-k) * x / ↑((1 : ℝ) - -1) =
    ↑(-((k : ℝ) * π * x)) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  push_cast
  ring

/-- Parseval on the full interval. Oddness kills all cosine moments including
the constant, so the positive sine moments alone detect the whole mass. -/
theorem odd_sine_moments_zero {f : ℝ → ℝ} (hf : ContinuousOn f J)
    (ho : ∀ x ∈ J, f (-x) = -f x)
    (h : ∀ n : ℕ, 0 < n → (∫ x in J, Real.sin (n * π * x) * f x) = 0) :
    (∫ x in J, f x ^ 2) = 0 := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hcoeff (k : ℤ) : fourierCoeffOn hab (fun x => (f x : ℂ)) k = 0 := by
    have hcos : (∫ x in J, Real.cos (k * π * x) * f x) = 0 := by
      apply odd_setIntegral_zero
      intro x hx
      rw [mul_neg, Real.cos_neg, ho x hx, mul_neg]
    have hc : ContinuousOn (fun x => ((Real.cos (k * π * x) * f x : ℝ) : ℂ)) J :=
      Complex.continuous_ofReal.comp_continuousOn ((by fun_prop : ContinuousOn
        (fun x : ℝ => Real.cos (k * π * x)) J).mul hf)
    have hs : ContinuousOn (fun x => ((Real.sin (k * π * x) * f x : ℝ) : ℂ) * Complex.I) J :=
      (Complex.continuous_ofReal.comp_continuousOn ((by fun_prop : ContinuousOn
        (fun x : ℝ => Real.sin (k * π * x)) J).mul hf)).mul continuousOn_const
    rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hab.le,
      ← integral_Icc_eq_integral_Ioc]
    simp_rw [fourier_mode_real]
    rw [integral_sub hc.integrableOn_Icc hs.integrableOn_Icc, integral_complex_ofReal,
      integral_mul_const, integral_complex_ofReal, hcos, sine_moment_integer h k]
    simp
  have hfc : ContinuousOn (fun x => (f x : ℂ)) J :=
    Complex.continuous_ofReal.comp_continuousOn hf
  have hl : MemLp (fun x => (f x : ℂ)) 2 ν :=
    (memLp_two_iff_integrable_sq_norm (hfc.aestronglyMeasurable measurableSet_Icc)).mpr
      (hfc.norm.pow 2).integrableOn_Icc
  have hp := tsum_sq_fourierCoeffOn hab
    (hl.mono_measure (Measure.restrict_mono_set _ Ioc_subset_Icc_self))
  simp only [hcoeff, norm_zero, zero_pow (by decide : 2 ≠ 0), tsum_zero, smul_eq_mul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, intervalIntegral.integral_of_le hab.le,
    ← integral_Icc_eq_integral_Ioc] at hp
  exact (mul_eq_zero.mp hp.symm).resolve_left (by norm_num)

/-- Symmetry of the kernel transfers its sine eigenvalue to the corresponding
moment of any continuous input. The product is integrable on the full square. -/
theorem logPotential_sine_moment (n : ℕ) (hn : 0 < n) {f : ℝ → ℝ} (hf : ContinuousOn f J) :
    (∫ x in J, Real.sin (n * π * x) * logPotential 1 f x) =
      (n * π)⁻¹ * ∫ x in J, Real.sin (n * π * x) * f x := by
  have hp : ContinuousOn (fun p : ℝ × ℝ => Real.sin (n * π * p.1) * f p.2) (J ×ˢ J) :=
    (by fun_prop : ContinuousOn (fun p : ℝ × ℝ => Real.sin (n * π * p.1)) (J ×ˢ J)).mul
      (hf.comp continuous_snd.continuousOn (fun _ h => h.2))
  have h₂ : MemLp (fun p : ℝ × ℝ => Real.sin (n * π * p.1) * f p.2) 2 ((ν).prod ν) := by
    rw [Measure.prod_restrict]
    exact (memLp_two_iff_integrable_sq (hp.aestronglyMeasurable
      (measurableSet_Icc.prod measurableSet_Icc))).mpr
      ((hp.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc))
  calc
    _ = ∫ x in J, ∫ y in J, logKernel 1 (x - y) * (Real.sin (n * π * x) * f y) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x _
      dsimp only [logPotential]
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro y _
      dsimp only
      ring
    _ = ∫ y in J, ∫ x in J, logKernel 1 (x - y) * (Real.sin (n * π * x) * f y) :=
      integral_integral_swap ((logKernel_memLp_square 1).integrable_mul h₂)
    _ = _ := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Icc
      intro y _
      dsimp only
      calc
        _ = logPotential 1 (fun x => 1 * Real.sin (n * π * x)) y * f y := by
          rw [logPotential, ← integral_mul_const]
          apply setIntegral_congr_fun measurableSet_Icc
          intro x _
          dsimp only
          rw [logKernel_sub_comm 1 x y, one_mul, mul_assoc (logKernel 1 (y - x))]
        _ = _ := by rw [logPotential_sine n hn, one_mul, mul_assoc]

/-- A separating system of eigenfunctionals with distinct eigenvalues gives a
complete eigenfamily for a symmetric operator. Riesz representation turns each
functional into an eigenvector, then separation identifies its one-dimensional
eigenspace. -/
private theorem complete_of_eigenfunctionals {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {T : E →L[ℝ] E} (hs : T.IsSymmetric)
    (u : ℕ → E) (r : ℕ → ℝ) (hr : StrictAnti r)
    (hu : ∀ i, u i ≠ 0) (he : ∀ i, T (u i) = r i • u i)
    (L : ℕ → E →L[ℝ] ℝ) (hL : ∀ i z, L i (T z) = r i * L i z)
    (hsep : ∀ z, (∀ i, L i z = 0) → z = 0) :
    ∀ x, (∀ i, ⟪u i, x⟫ = 0) → x = 0 := by
  intro x hx
  apply hsep
  intro i
  let v := (InnerProductSpace.toDual ℝ E).symm (L i)
  have hv (z : E) : ⟪v, z⟫ = L i z := InnerProductSpace.toDual_symm_apply
  have hev : T v = r i • v := by
    apply ext_inner_right ℝ
    intro z
    rw [show ⟪T v, z⟫ = ⟪v, T z⟫ from hs v z, hv, hL, real_inner_smul_left, hv]
  have hoff {j : ℕ} (hji : j ≠ i) {z : E} (hz : T z = r i • z) : L j z = 0 := by
    have h := hL j z
    rw [hz, map_smul, smul_eq_mul] at h
    exact (mul_eq_mul_right_iff.mp h).resolve_left (hr.injective.ne hji.symm)
  have hui : L i (u i) ≠ 0 := by
    intro h
    apply hu i
    apply hsep
    intro j
    rcases eq_or_ne j i with rfl | hji
    · exact h
    exact hoff hji (he i)
  have hprop : L i (u i) • v = L i v • u i := by
    apply sub_eq_zero.mp
    apply hsep
    intro j
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    rcases eq_or_ne j i with rfl | hji
    · rw [mul_comm, sub_self]
    rw [hoff hji hev, hoff hji (he i), mul_zero, mul_zero, sub_self]
  have hxx := congrArg (fun z => ⟪z, x⟫) hprop
  simp only [real_inner_smul_left, hv, hx, mul_zero] at hxx
  exact (mul_eq_zero.mp hxx).resolve_left hui

namespace PinnedSmoothing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {A : unitInterval → E →L[ℝ] E} (R : PinnedSmoothing A)

private noncomputable def sineMoment (n : ℕ) : E →L[ℝ] ℝ :=
  ∫ x in J, Real.sin (n * π * x) • R.ev x

private theorem sineMoment_apply (n : ℕ) (w : E) :
    R.sineMoment n w = ∫ x in J, Real.sin (n * π * x) * R.ev x w := by
  have hc : ContinuousOn (fun x : ℝ => Real.sin (n * π * x) • R.ev x) J :=
    (by fun_prop : ContinuousOn (fun x : ℝ => Real.sin (n * π * x)) J).smul R.continuous_ev
  rw [sineMoment, ContinuousLinearMap.integral_apply hc.integrableOn_Icc w]
  simp only [smul_apply, smul_eq_mul]

private theorem sineMoment_separates (w : E) (h : ∀ k, R.sineMoment (k + 1) w = 0) :
    w = 0 := by
  by_contra hw
  refine (R.mass_pos hw).ne' (odd_sine_moments_zero
    (R.continuous_ev.clm_apply continuousOn_const) (R.odd w) ?_)
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [← R.sineMoment_apply]
  exact h k

private theorem sineMoment_action (hrep : R.RealizesLog) (n : ℕ) (hn : 0 < n) (w : E) :
    R.sineMoment n (A 1 w) = (n * π)⁻¹ * R.sineMoment n w := by
  have hc : ContinuousOn (fun y => R.ev y w) J := R.continuous_ev.clm_apply continuousOn_const
  rw [sineMoment_apply, sineMoment_apply, ← logPotential_sine_moment n hn hc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  dsimp only
  rw [hrep 1 w x hx, pinnedLogPotential, logPotential_one_of_odd (R.odd w), mul_zero, sub_zero]

private theorem sine_vector_ne_zero {n : ℕ} (hn : 0 < n) {u : E}
    (h : ∀ x ∈ J, R.ev x u = Real.sin (n * π * x)) : u ≠ 0 := by
  obtain ⟨x, hx, hx'⟩ := sine_nonzero_point n hn
  have hv := h x ⟨by linarith [hx.1], hx.2.le⟩
  intro hu
  rw [hu, map_zero, hx'] at hv
  exact zero_ne_one hv

/-- A vector representing a sine is an eigenvector of the realized operator.
The pointwise formula for the potential is needed only on the closed interval. -/
theorem sine_vector_action (hrep : R.RealizesLog) {n : ℕ} (hn : 0 < n) {u : E}
    (h : ∀ x ∈ J, R.ev x u = Real.sin (n * π * x)) : A 1 u = (n * π)⁻¹ • u := by
  apply (R.log_equation_iff hrep 1 u _).mp
  intro x hx
  have he (z : ℝ) : logPotential 1 (fun y => R.ev y u) z =
      logPotential 1 (fun y => 1 * Real.sin (n * π * y)) z := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro y hy
    dsimp only
    rw [h y hy, one_mul]
  rw [pinnedLogPotential, he x, he 1, ← pinnedLogPotential,
    pinnedLogPotential_sine n hn, one_mul, h x hx]

private noncomputable def sineValue (i : ℕ) : ℝ := (↑(i + 1) * π)⁻¹

private theorem sineValue_strictAnti : StrictAnti sineValue := by
  intro i j hij
  exact sine_eigenvalue_strictAnti (Nat.succ_pos i) (Nat.succ_pos j) (Nat.succ_lt_succ hij)

variable [CompleteSpace E]

/-- The sine vectors are total in the energy space. Only symmetry and the
realization formula are used here, without an assumption that energy inner
products reproduce any prescribed Fourier moments. -/
theorem sine_total (hrep : R.RealizesLog) (hs : (A 1).IsSymmetric) (u : ℕ → E)
    (hu : ∀ k x, x ∈ J → R.ev x (u k) = Real.sin (↑(k + 1) * π * x)) :
    ∀ w, (∀ i, ⟪u i, w⟫ = 0) → w = 0 :=
  complete_of_eigenfunctionals hs u sineValue sineValue_strictAnti
    (fun i => R.sine_vector_ne_zero (Nat.succ_pos i) (hu i))
    (fun i => R.sine_vector_action hrep (Nat.succ_pos i) (hu i))
    (fun i => R.sineMoment (i + 1))
    (fun i => R.sineMoment_action hrep (i + 1) (Nat.succ_pos i))
    R.sineMoment_separates

/-- At period two the max–min values are exactly `1 / (nπ)`. Every nonzero
eigenvector at rank `n` represents a nonzero multiple of the corresponding
sine on the whole closed interval, with no normalization imposed. -/
theorem sine_spectrum (hrep : R.RealizesLog)
    (hmodes : ∀ n : ℕ, 0 < n → ∃ u : E, ∀ x ∈ J, R.ev x u = Real.sin (n * π * x))
    (hc : IsCompactOperator (A 1)) (hs : (A 1).IsSymmetric)
    (hp : ∀ w, w ≠ 0 → 0 < ⟪A 1 w, w⟫) :
    (¬FiniteDimensional ℝ E) ∧ ∀ n : ℕ, 0 < n →
      nthRayleigh n (A 1) = (n * π)⁻¹ ∧ R.SineMode n (nthRayleigh n (A 1)) ∧
      ∀ w, w ≠ 0 → A 1 w = nthRayleigh n (A 1) • w →
        ∃ a : ℝ, a ≠ 0 ∧ ∀ x ∈ J, R.ev x w = a * Real.sin (n * π * x) := by
  choose u hu using fun k => hmodes (k + 1) (Nat.succ_pos k)
  have hnz (k : ℕ) : u k ≠ 0 := R.sine_vector_ne_zero (Nat.succ_pos k) (hu k)
  have he (k : ℕ) : A 1 (u k) = sineValue k • u k :=
    R.sine_vector_action hrep (Nat.succ_pos k) (hu k)
  have htotal := R.sine_total hrep hs u hu
  refine ⟨infiniteDimensional_of_eigenfamily (A 1) u sineValue sineValue_strictAnti hnz he, ?_⟩
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hr := nthRayleigh_eq_of_complete_eigenfamily (A 1) hc hs hp u sineValue
    sineValue_strictAnti hnz he htotal k
  refine ⟨hr, ⟨u k, hnz k, hr.symm ▸ he k, 1, one_ne_zero, ?_⟩, ?_⟩
  · intro x hx
    rw [one_mul]
    exact hu k x ⟨by linarith [hx.1], hx.2.le⟩
  · intro w hw hew
    obtain ⟨a, ha, rfl⟩ := nthRayleigh_eigenvector_eq_smul (A 1) hc hs hp u sineValue
      sineValue_strictAnti hnz he htotal k hw hew
    refine ⟨a, ha, fun x hx => ?_⟩
    rw [map_smul, smul_eq_mul, hu k x hx]

/-- The two period-two inputs to `log_spectrum` follow from the existence
of vectors representing the sines. Neither completeness nor the ordering
of the modes is a hypothesis. -/
theorem sine_anchor (hrep : R.RealizesLog)
    (hmodes : ∀ n : ℕ, 0 < n → ∃ u : E, ∀ x ∈ J, R.ev x u = Real.sin (n * π * x))
    (hc : IsCompactOperator (A 1)) (hs : (A 1).IsSymmetric)
    (hp : ∀ w, w ≠ 0 → 0 < ⟪A 1 w, w⟫) :
    (¬FiniteDimensional ℝ E) ∧ ∀ n : ℕ, 0 < n → R.SineMode n (nthRayleigh n (A 1)) := by
  obtain ⟨hinf, hspec⟩ := R.sine_spectrum hrep hmodes hc hs hp
  exact ⟨hinf, fun n hn => (hspec n hn).2.1⟩

end PinnedSmoothing

end Breakwater

module

public import Breakwater.Deformation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UnitInterval
import Breakwater.Slope
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The logarithmic kernels on the fixed interval

Writing the normalized chord using `sinc` gives the line limit at parameter zero.
At the shortest period the two endpoints meet. The majorant accounts for the resulting
singularities at separations ±2 as well as the diagonal at separation zero.
-/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace Breakwater

/-- Absolute chord length with the scale removed, continuously extended to the line. -/
noncomputable def logChord (t : unitInterval) (s : ℝ) : ℝ :=
  |s * Real.sinc (π * (t : ℝ) * s / 2)|

/-- Kernel on differences. Lean's total logarithm assigns zero at the poles. -/
noncomputable def logKernel (t : unitInterval) (s : ℝ) : ℝ :=
  -(π⁻¹) * Real.log (logChord t s)

/-- The logarithmic integral on the fixed interval, evaluated pointwise. -/
noncomputable def logPotential (t : unitInterval) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in Icc (-1 : ℝ) 1, logKernel t (x - y) * w y

/-- Remove the linear term determined by the value at the right endpoint. -/
noncomputable def pinnedLogPotential (t : unitInterval) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  logPotential t w x - x * logPotential t w 1

@[simp] theorem pinnedLogPotential_one (t : unitInterval) (w : ℝ → ℝ) :
    pinnedLogPotential t w 1 = 0 := by
  simp [pinnedLogPotential]

@[simp] theorem logChord_zero (s : ℝ) : logChord 0 s = |s| := by
  simp [logChord]

@[simp] theorem logKernel_zero (s : ℝ) :
    logKernel 0 s = -(π⁻¹) * Real.log |s| := by
  rw [logKernel, logChord_zero]

theorem logChord_of_pos {t : unitInterval} (ht : 0 < (t : ℝ)) (s : ℝ) :
    logChord t s = |2 / (π * (t : ℝ)) * Real.sin (π * (t : ℝ) * s / 2)| := by
  by_cases hs : s = 0
  · simp [logChord, hs]
  rw [logChord, Real.sinc_of_ne_zero (by positivity)]
  congr 1
  field_simp

theorem logKernel_of_pos {t : unitInterval} (ht : 0 < (t : ℝ)) (s : ℝ) :
    logKernel t s = -(π⁻¹) * Real.log |2 / (π * (t : ℝ)) * Real.sin (π * (t : ℝ) * s / 2)| := by
  rw [logKernel, logChord_of_pos ht]

/-- Symmetry in the two variables of the potential. -/
theorem logKernel_neg (t : unitInterval) (s : ℝ) : logKernel t (-s) = logKernel t s := by
  simp [logKernel, logChord, mul_neg, neg_div]

theorem logKernel_sub_comm (t : unitInterval) (x y : ℝ) :
    logKernel t (x - y) = logKernel t (y - x) := by
  simpa only [neg_sub] using logKernel_neg t (y - x)

/-- At the line endpoint the operator uses the original logarithmic kernel. -/
theorem logPotential_zero_param (w : ℝ → ℝ) (x : ℝ) :
    logPotential 0 w x = -(1 / π) *
      ∫ y in Icc (-1 : ℝ) 1, Real.log |x - y| * w y := by
  simp only [logPotential, logKernel_zero, one_div, mul_assoc, integral_const_mul]

/-- Reflection preserves the integration interval. Thus odd data give an odd potential. -/
theorem logPotential_neg (t : unitInterval) {w : ℝ → ℝ}
    (hw : ∀ y ∈ Icc (-1 : ℝ) 1, w (-y) = -w y) (x : ℝ) :
    logPotential t w (-x) = -logPotential t w x := by
  have hreflect (f : ℝ → ℝ) :
      (∫ y in Icc (-1 : ℝ) 1, f y) = ∫ y in Icc (-1 : ℝ) 1, f (-y) := by
    have h : (-1 : ℝ) ≤ 1 := by norm_num
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h, ← intervalIntegral.integral_of_le h,
      intervalIntegral.integral_comp_neg, neg_neg]
  unfold logPotential
  rw [hreflect, ← integral_neg]
  refine setIntegral_congr_fun measurableSet_Icc ?_
  intro y hy
  dsimp only
  rw [hw y hy, show -x - -y = -(x - y) by ring, logKernel_neg, mul_neg]

theorem pinnedLogPotential_neg (t : unitInterval) {w : ℝ → ℝ}
    (hw : ∀ y ∈ Icc (-1 : ℝ) 1, w (-y) = -w y) (x : ℝ) :
    pinnedLogPotential t w (-x) = -pinnedLogPotential t w x := by
  rw [pinnedLogPotential, pinnedLogPotential, logPotential_neg t hw]
  ring

theorem pinnedLogPotential_pins (t : unitInterval) {w : ℝ → ℝ}
    (hw : ∀ y ∈ Icc (-1 : ℝ) 1, w (-y) = -w y) :
    pinnedLogPotential t w (-1) = 0 ∧ pinnedLogPotential t w 0 = 0 ∧
      pinnedLogPotential t w 1 = 0 := by
  have h := pinnedLogPotential_neg t hw 0
  rw [neg_zero] at h
  exact ⟨by rw [pinnedLogPotential_neg t hw, pinnedLogPotential_one, neg_zero],
    by linarith, pinnedLogPotential_one t w⟩

/-- Off the poles the derivative of the logarithmic kernel is minus the Hilbert kernel. -/
theorem hasDerivAt_logKernel (t : unitInterval) {s : ℝ} (h0 : 0 < |s|) (h2 : |s| < 2) :
    HasDerivAt (logKernel t) (-hilbertKernel t s) s := by
  rcases t.property.1.eq_or_lt with ht | ht
  · have ht0 : t = 0 := Subtype.ext ht.symm
    subst t
    have he : logKernel 0 = fun x : ℝ => -(π⁻¹) * Real.log x := by
      funext x
      rw [logKernel_zero, Real.log_abs]
    rw [he]
    simp only [hilbertKernel, Set.Icc.coe_zero, ↓reduceIte]
    convert (Real.hasDerivAt_log (abs_pos.mp h0)).const_mul (-(π⁻¹)) using 1
    simp [mul_comm]
  · have he : logKernel t = fun x : ℝ => -(π⁻¹) * Real.log
        (2 / (π * (t : ℝ)) * Real.sin (π * (t : ℝ) * x / 2)) := by
      funext x
      rw [logKernel_of_pos ht, Real.log_abs]
    have hs := slope_sin_ne_zero t ht.ne' h0 h2
    have hder := (((hasDerivAt_id' s).const_mul (π * (t : ℝ))).div_const 2).sin
    have hp : 2 / (π * (t : ℝ)) ≠ 0 := by positivity
    rw [he, hilbertKernel, ite_eq_right ht.ne']
    convert ((hder.const_mul (2 / (π * (t : ℝ)))).log
      (mul_ne_zero hp hs)).const_mul (-(π⁻¹)) using 1
    field_simp

/-- Differentiation in the integration variable reverses the sign. -/
theorem hasDerivAt_logKernel_sub (t : unitInterval) {x y : ℝ}
    (h0 : 0 < |x - y|) (h2 : |x - y| < 2) :
    HasDerivAt (fun z => logKernel t (x - z)) (hilbertKernel t (x - y)) y := by
  simpa using! (hasDerivAt_logKernel t h0 h2).comp y ((hasDerivAt_id' y).const_sub x)

/-- Both estimates are uniform, including the line and the period-two circle. -/
theorem logChord_bounds (t : unitInterval) {s : ℝ} (hs : |s| ≤ 2) :
    2 / π * min |s| (2 - |s|) ≤ logChord t s ∧ logChord t s ≤ |s| := by
  constructor
  · rcases t.property.1.eq_or_lt with ht | ht
    · have ht0 : t = 0 := Subtype.ext ht.symm
      rw [ht0, logChord_zero]
      exact (mul_le_of_le_one_left (le_min (abs_nonneg s) (sub_nonneg.mpr hs))
        ((div_le_one Real.pi_pos).mpr Real.two_le_pi)).trans (min_le_left _ _)
    · rw [logChord_of_pos ht, abs_mul, abs_of_pos (by positivity : 0 < 2 / (π * (t : ℝ)))]
      calc
        _ = 2 / (π * (t : ℝ)) * ((t : ℝ) * min |s| (2 - |s|)) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (slope_sin_chord t hs) (by positivity)
  · rw [logChord, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg s) (Real.abs_sinc_le_one _)

theorem logChord_pos (t : unitInterval) {s : ℝ} (h0 : 0 < |s|) (h2 : |s| < 2) :
    0 < logChord t s :=
  (mul_pos (div_pos zero_lt_two Real.pi_pos) (lt_min h0 (sub_pos.mpr h2))).trans_le
    (logChord_bounds t h2.le).1

@[fun_prop] theorem continuous_logChord :
    Continuous fun q : unitInterval × ℝ => logChord q.1 q.2 := by
  unfold logChord
  fun_prop

/-- Joint continuity away from the diagonal and the two possible endpoint joins. -/
theorem continuousAt_logKernel (t : unitInterval) {s : ℝ} (h0 : 0 < |s|) (h2 : |s| < 2) :
    ContinuousAt (fun q : unitInterval × ℝ => logKernel q.1 q.2) (t, s) := by
  exact continuousAt_const.mul
    (continuous_logChord.continuousAt.log (logChord_pos t h0 h2).ne')

theorem continuous_logKernel_param {s : ℝ} (h0 : 0 < |s|) (h2 : |s| < 2) :
    Continuous fun t : unitInterval => logKernel t s := by
  refine continuous_iff_continuousAt.mpr fun t => ?_
  exact (continuousAt_logKernel t h0 h2).comp (f := fun u : unitInterval => (u, s))
    (by fun_prop)

theorem measurable_logKernel (t : unitInterval) : Measurable (logKernel t) := by
  unfold logKernel logChord
  fun_prop

/-- A single envelope for all periods. -/
noncomputable def logKernelBound (s : ℝ) : ℝ :=
  π⁻¹ * (|Real.log (2 / π)| + |Real.log (|s|)| + |Real.log (2 - |s|)|)

theorem abs_logKernel_le (t : unitInterval) {s : ℝ} (h0 : 0 < |s|) (h2 : |s| < 2) :
    |logKernel t s| ≤ logKernelBound s := by
  have hc : 0 < 2 / π := div_pos zero_lt_two Real.pi_pos
  have hm := lt_min h0 (sub_pos.mpr h2)
  obtain ⟨hlo, hhi⟩ := logChord_bounds t h2.le
  have hl := Real.log_le_log (mul_pos hc hm) hlo
  rw [Real.log_mul hc.ne' hm.ne'] at hl
  have hu := Real.log_le_log (logChord_pos t h0 h2) hhi
  have hmin : |Real.log (min |s| (2 - |s|))| ≤ |Real.log (|s|)| + |Real.log (2 - |s|)| := by
    rcases min_choice |s| (2 - |s|) with h | h
    · rw [h]
      exact le_add_of_nonneg_right (abs_nonneg _)
    · rw [h]
      exact le_add_of_nonneg_left (abs_nonneg _)
  rw [logKernel, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr Real.pi_pos), logKernelBound]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr Real.pi_pos.le)
  refine abs_le.mpr ⟨?_, ?_⟩
  · linarith only [hl, hmin, neg_le_abs (Real.log (2 / π)),
      neg_le_abs (Real.log (min |s| (2 - |s|)))]
  · linarith only [hu, le_abs_self (Real.log |s|), abs_nonneg (Real.log (2 / π)),
      abs_nonneg (Real.log (2 - |s|))]

/-- The primitive of the squared logarithm is continuous through zero. -/
private theorem intervalIntegrable_log_sq (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ => Real.log x ^ 2) volume a b := by
  refine intervalIntegrable_of_even (fun x => by simp [Real.log_neg_eq_log]) ?_
  intro c hc
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc.le]
  refine intervalIntegral.integrableOn_deriv_of_nonneg
    (g := fun x => x * Real.log x ^ 2 - 2 * (x * Real.log x) + 2 * x) ?_ ?_
    (fun _ _ => sq_nonneg _)
  · have h : ContinuousOn (fun x : ℝ => x * Real.log x ^ 2) (Icc 0 c) := by
      have haux : Continuous fun x : ℝ => 4 * (√x * Real.log √x) ^ 2 :=
        continuous_const.mul ((Real.continuous_mul_log.comp Real.continuous_sqrt).pow 2)
      refine haux.continuousOn.congr ?_
      intro x hx
      dsimp only
      rw [mul_pow, Real.sq_sqrt hx.1, Real.log_sqrt hx.1]
      ring
    exact (h.sub (continuous_const.mul Real.continuous_mul_log).continuousOn).add
      (continuous_const.mul continuous_id').continuousOn
  · intro x hx
    have hi := hasDerivAt_id' x
    have hl := Real.hasDerivAt_log hx.1.ne'
    convert! ((hi.mul (hl.pow 2)).sub ((Real.hasDerivAt_mul_log hx.1.ne').const_mul 2)).add
      (hi.const_mul 2) using 1
    simp only [Pi.pow_apply]
    field_simp [hx.1.ne']
    ring

/-- Both logarithms have integrable squares on the whole separation interval. -/
theorem logKernelBound_memLp :
    MemLp logKernelBound 2 (volume.restrict (Icc (-2 : ℝ) 2)) := by
  have h₁ : MemLp Real.log 2 (volume.restrict (Icc (-2 : ℝ) 2)) := by
    apply (memLp_two_iff_integrable_sq Real.measurable_log.aestronglyMeasurable).mpr
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-2 : ℝ) ≤ 2)).mp
      (intervalIntegrable_log_sq _ _)
  have h₂ : MemLp (fun s : ℝ => Real.log (2 - |s|)) 2 (volume.restrict (Icc (-2 : ℝ) 2)) := by
    refine (memLp_two_iff_integrable_sq (Measurable.aestronglyMeasurable (by fun_prop))).mpr ?_
    change IntegrableOn (fun s : ℝ => Real.log (2 - |s|) ^ 2) (Icc (-2 : ℝ) 2)
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
    refine intervalIntegrable_of_even (fun x => by simp) ?_
    intro c hc
    have hv := (intervalIntegrable_log_sq 2 (2 - c)).comp_sub_left 2
    rw [sub_self, sub_sub_cancel] at hv
    refine hv.congr ?_
    intro x hx
    rw [uIoc_of_le hc.le] at hx
    simp only [abs_of_nonneg hx.1.le]
  unfold logKernelBound
  simp_rw [Real.log_abs]
  exact (((memLp_const |Real.log (2 / π)|).add h₁.norm).add h₂.norm).const_mul π⁻¹

local notation "μ" => (volume.restrict (Icc (-1 : ℝ) 1))

/-- The diagonal and both endpoint joins form a null set in the square. -/
theorem ae_logKernel_regular :
    ∀ᵐ p : ℝ × ℝ ∂(μ).prod μ, 0 < |p.1 - p.2| ∧ |p.1 - p.2| < 2 := by
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · exact (isOpen_Ioo.preimage (continuous_fst.sub continuous_snd).abs).measurableSet
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact ae_regular_separation hx

/-- Shearing the square by `(x,y) ↦ (x-y,y)` and enclosing the image in a rectangle
bounds the difference distribution by a finite multiple of Lebesgue measure. -/
private theorem map_sub_le :
    ((μ).prod μ).map (fun p : ℝ × ℝ => p.1 - p.2) ≤
      μ univ • (volume.restrict (Icc (-2 : ℝ) 2)) := by
  let d := fun p : ℝ × ℝ => p.1 - p.2
  have hd : Measurable d := measurable_fst.sub measurable_snd
  have hm : ((μ).prod μ).map d ≤ μ univ • (volume : Measure ℝ) := by
    refine le_trans (Measure.map_mono
      (Measure.prod_mono Measure.restrict_le_self (le_refl μ)) hd) ?_
    have hp := measurePreserving_sub_prod (volume : Measure ℝ) μ
    change ((volume : Measure ℝ).prod μ).map (Prod.fst ∘
      (fun p : ℝ × ℝ => (p.1 - p.2, p.2))) ≤ _
    rw [← Measure.map_map measurable_fst hp.measurable, hp.map_eq, Measure.map_fst_prod]
  have hmem : ∀ᵐ s ∂((μ).prod μ).map d, s ∈ Icc (-2 : ℝ) 2 := by
    apply (ae_map_iff hd.aemeasurable measurableSet_Icc).mpr
    exact ae_logKernel_regular.mono fun _ hp => abs_le.mp hp.2.le
  simpa only [Measure.restrict_eq_self_of_ae_mem hmem, Measure.restrict_smul] using
    Measure.restrict_mono_measure hm (Icc (-2 : ℝ) 2)

/-- A common square-integrable majorant on the product of the two fixed intervals. -/
theorem logKernelBound_memLp_square :
    MemLp (fun p : ℝ × ℝ => logKernelBound (p.1 - p.2)) 2 ((μ).prod μ) := by
  have h := logKernelBound_memLp.smul_measure (measure_ne_top μ univ)
  exact (h.mono_measure map_sub_le).comp_of_map (measurable_fst.sub measurable_snd).aemeasurable

theorem logKernel_memLp_square (t : unitInterval) :
    MemLp (fun p : ℝ × ℝ => logKernel t (p.1 - p.2)) 2 ((μ).prod μ) :=
  logKernelBound_memLp_square.mono'
    ((measurable_logKernel t).comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable
    (ae_logKernel_regular.mono fun _ hp => abs_logKernel_le t hp.1 hp.2)

/-- Dominated convergence for the squared difference, including at both ends of the path. -/
theorem continuous_integral_logKernel_sub_sq (s : unitInterval) :
    Continuous fun t : unitInterval => ∫ p : ℝ × ℝ,
      (logKernel t (p.1 - p.2) - logKernel s (p.1 - p.2)) ^ 2 ∂(μ).prod μ := by
  refine continuous_of_dominated (bound := fun p : ℝ × ℝ => (2 * logKernelBound (p.1 - p.2)) ^ 2)
    ?_ ?_ (logKernelBound_memLp_square.const_mul 2).integrable_sq ?_
  · intro t
    exact ((logKernel_memLp_square t).sub (logKernel_memLp_square s)).integrable_sq.aestronglyMeasurable
  · intro t
    filter_upwards [ae_logKernel_regular] with p hp
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    apply sq_le_sq.mpr
    refine (abs_sub _ _).trans ?_
    rw [two_mul]
    exact (add_le_add (abs_logKernel_le t hp.1 hp.2)
      (abs_logKernel_le s hp.1 hp.2)).trans (le_abs_self _)
  · filter_upwards [ae_logKernel_regular] with p hp
    exact ((continuous_logKernel_param hp.1 hp.2).sub continuous_const).pow 2

/-- The actual kernels as elements of L² on the square. -/
noncomputable def logKernelL2 (t : unitInterval) : Lp ℝ 2 ((μ).prod μ) :=
  (logKernel_memLp_square t).toLp _

theorem logKernelL2_coe (t : unitInterval) :
    ⇑(logKernelL2 t) =ᵐ[(μ).prod μ] fun p : ℝ × ℝ => logKernel t (p.1 - p.2) :=
  (logKernel_memLp_square t).coeFn_toLp

theorem logKernelL2_norm_sub_sq (t s : unitInterval) :
    ‖logKernelL2 t - logKernelL2 s‖ ^ 2 = ∫ p : ℝ × ℝ,
      (logKernel t (p.1 - p.2) - logKernel s (p.1 - p.2)) ^ 2 ∂(μ).prod μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (logKernelL2 t) (logKernelL2 s),
    logKernelL2_coe t, logKernelL2_coe s] with p hp hpt hps
  rw [real_inner_self_eq_norm_sq, hp, Pi.sub_apply, hpt, hps, Real.norm_eq_abs, sq_abs]

/-- Norm continuity in L²([-1,1]²) of the family from the line to the period-two circle. -/
theorem continuous_logKernelL2 : Continuous logKernelL2 := by
  refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h : Continuous fun u => ‖logKernelL2 u - logKernelL2 t‖ ^ 2 := by
    simp_rw [logKernelL2_norm_sub_sq]
    exact continuous_integral_logKernel_sub_sq t
  simpa [Real.sqrt_sq (norm_nonneg _)] using (h.sqrt.tendsto t)

/-- An individual row has the same type of L² majorant, even if the row is
based at one of the endpoints. This is stronger than an almost-everywhere row statement. -/
theorem logKernelBound_memLp_section {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    MemLp (fun y => logKernelBound (x - y)) 2 μ := by
  have he : (fun y => logKernelBound (x - y)) = (fun y => logKernelBound (y - x)) := by
    funext y
    simp only [logKernelBound, abs_sub_comm x y]
  rw [he]
  have hp := (measurePreserving_sub_right volume x).restrict_preimage
    (measurableSet_Icc (a := (-2 : ℝ)) (b := 2))
  refine (logKernelBound_memLp.comp_measurePreserving hp).mono_measure
    (Measure.restrict_mono_set _ ?_)
  intro y hy
  change y - x ∈ Icc (-2 : ℝ) 2
  exact ⟨by linarith [hy.1, hx.2], by linarith [hy.2, hx.1]⟩

theorem logKernel_memLp_section (t : unitInterval) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    MemLp (fun y => logKernel t (x - y)) 2 μ :=
  (logKernelBound_memLp_section hx).mono'
    ((measurable_logKernel t).comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    ((ae_regular_separation hx).mono fun _ hy => abs_logKernel_le t hy.1 hy.2)

/-- For every L² input the defining integral exists at every point of the closed interval. -/
theorem integrable_logKernel_mul (t : unitInterval) {w : ℝ → ℝ} (hw : MemLp w 2 μ)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Integrable (fun y => logKernel t (x - y) * w y) μ :=
  (logKernel_memLp_section t hx).integrable_mul hw

/-- The endpoint evaluation used to pin the potential is covered as well. -/
theorem continuous_logPotential_param {w : ℝ → ℝ} (hw : MemLp w 2 μ)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Continuous fun t => logPotential t w x := by
  unfold logPotential
  refine continuous_of_dominated (bound := fun y => logKernelBound (x - y) * ‖w y‖)
    (fun t => (integrable_logKernel_mul t hw hx).aestronglyMeasurable) ?_
    ((logKernelBound_memLp_section hx).integrable_mul hw.norm) ?_
  · intro t
    filter_upwards [ae_regular_separation hx] with y hy
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (abs_logKernel_le t hy.1 hy.2) (norm_nonneg _)
  · filter_upwards [ae_regular_separation hx] with y hy
    exact (continuous_logKernel_param hy.1 hy.2).mul continuous_const

theorem continuous_pinnedLogPotential_param {w : ℝ → ℝ} (hw : MemLp w 2 μ)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Continuous fun t => pinnedLogPotential t w x :=
  (continuous_logPotential_param hw hx).sub <|
    continuous_const.mul (continuous_logPotential_param hw (right_mem_Icc.mpr (by norm_num)))

end Breakwater

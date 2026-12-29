module

public import Breakwater.Dirichlet
public import Breakwater.LogOperator
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The pinned integral operator in derivative coordinates

Orthogonal compression of the logarithmic operator is compact and symmetric.
Fubini on a triangle identifies its primitive with the pinned logarithmic
potential without differentiating a logarithm across a pole.
-/

public section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Breakwater

local notation "μD" => (volume.restrict (Icc (-1 : ℝ) 1))

/-- The operator on derivatives, with the constant part removed by orthogonal projection. -/
@[expose] noncomputable def dirichletOperator (t : unitInterval) : Dirichlet →L[ℝ] Dirichlet :=
  dirichletProjection.comp ((logOperator t).comp dirichletInclusion)

theorem continuous_dirichletOperator : Continuous dirichletOperator :=
  continuous_const.clm_comp (continuous_logOperator.clm_comp continuous_const)

theorem isCompactOperator_dirichletOperator (t : unitInterval) :
    IsCompactOperator (dirichletOperator t) :=
  ((isCompactOperator_logOperator t).comp_clm dirichletInclusion).clm_comp dirichletProjection

theorem isSymmetric_dirichletOperator (t : unitInterval) : (dirichletOperator t).IsSymmetric :=
  isSymmetric_logOperator_compression dirichletProjection dirichletInclusion
    dirichletProjection_inner t

theorem isSelfAdjoint_dirichletOperator (t : unitInterval) : IsSelfAdjoint (dirichletOperator t) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_dirichletOperator t)

theorem dirichletOperator_inner (t : unitInterval) (w v : Dirichlet) :
    ⟪dirichletOperator t w, v⟫_ℝ =
      ⟪logOperator t (dirichletInclusion w), dirichletInclusion v⟫_ℝ :=
  dirichletProjection_inner _ _

/-- Reflection commutes with the even convolution kernel, including for L² representatives. -/
theorem logPotential_even (t : unitInterval) {p : ℝ → ℝ}
    (hp : ∀ᵐ y ∂μD, p (-y) = p y) (x : ℝ) :
    logPotential t p (-x) = logPotential t p x := by
  unfold logPotential
  have he : MeasurableEmbedding (fun y : ℝ => -y) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  rw [← dirichlet_neg_preserving.integral_comp he (fun y => logKernel t (-x - y) * p y)]
  refine integral_congr_ae ?_
  filter_upwards [hp] with y hy
  rw [hy, show -x - -y = -(x - y) by ring, logKernel_neg]

theorem logOperator_even (t : unitInterval) (w : Dirichlet) :
    ∀ᵐ x ∂μD, logOperator t (dirichletInclusion w) (-x) = logOperator t (dirichletInclusion w) x := by
  have h := logOperator_apply_ae t (dirichletInclusion w)
  filter_upwards [h, dirichlet_neg_preserving.quasiMeasurePreserving.ae_eq_comp h] with x hx hn
  exact hn.trans ((logPotential_even t (dirichletInclusion_even w) x).trans hx.symm)

/-- Apply Fubini to the triangle `-1 ≤ z ≤ y ≤ 1`. The primitive is defined
by integrating the derivative on the part of the interval to the left of `y`. -/
private theorem swap_primitive (w : Dirichlet) {f : ℝ → ℝ} (hf : Integrable f μD) :
    (∫ y, f y * dirichletEval y w ∂μD) =
      (∫ z, (∫ y in z..1, f y) * dirichletInclusion w z ∂μD) ∧
    Integrable (fun z => (∫ y in z..1, f y) * dirichletInclusion w z) μD := by
  let p := dirichletInclusion w
  let F := {q : ℝ × ℝ | q.2 ≤ q.1}.indicator (fun q => f q.1 * p q.2)
  have hp : Integrable p μD := dirichletInclusion_integrable w
  have hF : Integrable F ((μD).prod μD) :=
    (hf.mul_prod hp).indicator (isClosed_le continuous_snd continuous_fst).measurableSet
  have hl (y : ℝ) : f y * dirichletEval y w = ∫ z, F (y, z) ∂μD := by
    have he : (fun z => F (y, z)) = (Iic y).indicator (fun z => f y * p z) := by
      funext z
      simp only [F, indicator, mem_ofPred_eq, mem_Iic]
    rw [he, integral_indicator measurableSet_Iic, dirichletEval_eq_setIntegral,
      integral_const_mul]
  have hr : (fun z => ∫ y, F (y, z) ∂μD) =ᵐ[μD]
      (fun z => (∫ y in z..1, f y) * p z) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
    have he : (fun y => F (y, z)) = (Ici z).indicator (fun y => f y * p z) := by
      funext y
      simp only [F, indicator, mem_ofPred_eq, mem_Ici]
    have hs : Ici z ∩ Icc (-1 : ℝ) 1 = Icc z 1 := by
      ext y
      exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hz.1.trans h.1, h.2⟩⟩
    rw [he, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      hs, integral_mul_const, intervalIntegral.integral_of_le hz.2, integral_Icc_eq_integral_Ioc]
  refine ⟨?_, hF.integral_prod_right.congr hr⟩
  simp_rw [hl]
  exact (integral_prod F hF).symm.trans ((integral_prod_symm F hF).trans (integral_congr_ae hr))

private theorem intervalIntegrable_logKernel (t : unitInterval) {a b : ℝ}
    (ha : a ∈ Icc (-2 : ℝ) 2) (hb : b ∈ Icc (-2 : ℝ) 2) :
    IntervalIntegrable (logKernel t) volume a b := by
  have hi : IntegrableOn (logKernel t) (Icc (-2 : ℝ) 2) := by
    refine (logKernelBound_memLp.integrable (by norm_num)).mono'
      (measurable_logKernel t).aestronglyMeasurable ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo, Measure.ae_ne _ 0] with s hs hs0
    exact abs_logKernel_le t (abs_pos.mpr hs0) (abs_lt.mpr hs)
  exact (intervalIntegrable_iff' (by finiteness)).mpr (hi.mono_set (uIcc_subset_Icc ha hb))

/-- Translating each integral to the separation variable leaves a single
boundary term independent of the input variable `z`. -/
private theorem tail_difference (t : unitInterval) {x z : ℝ}
    (hx : x ∈ Icc (-1 : ℝ) 1) (hz : z ∈ Icc (-1 : ℝ) 1) :
    (∫ y in z..1, logKernel t (x - y)) - (∫ y in z..1, logKernel t (0 - y)) =
      (∫ r in (0 : ℝ)..x, logKernel t (r - z)) - ∫ r in (0 : ℝ)..x, logKernel t (r - 1) := by
  have h₁ : x - 1 ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h₂ : x - z ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hx.1, hz.2], by linarith [hx.2, hz.1]⟩
  have h₃ : (0 : ℝ) - 1 ∈ Icc (-2 : ℝ) 2 := by norm_num
  have h₄ : 0 - z ∈ Icc (-2 : ℝ) 2 := ⟨by linarith [hz.2], by linarith [hz.1]⟩
  rw [intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_comp_sub_left,
    intervalIntegral.integral_comp_sub_right, intervalIntegral.integral_comp_sub_right]
  exact intervalIntegral.integral_interval_sub_interval_comm'
    (intervalIntegrable_logKernel t h₁ h₂) (intervalIntegrable_logKernel t h₃ h₄)
    (intervalIntegrable_logKernel t h₁ h₃)

private theorem restrict_from_zero_le {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    volume.restrict (uIoc 0 x) ≤ μD :=
  Measure.restrict_mono_set _ (uIoc_subset_uIcc.trans (uIcc_subset_Icc (by norm_num) hx))

/-- The primitive of the convolution with the derivative is the increment
of the potential. The common boundary term drops out because the derivative
has zero integral. This also handles the two corner poles at period two. -/
private theorem logPotential_increment (t : unitInterval) (w : Dirichlet)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    logPotential t (fun y => dirichletEval y w) x -
      logPotential t (fun y => dirichletEval y w) 0 =
        ∫ r in (0 : ℝ)..x, logPotential t (dirichletInclusion w) r := by
  let p := dirichletInclusion w
  have h₀ : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hp : Integrable p μD := dirichletInclusion_integrable w
  have hi := (logKernel_memLp_square t).integrable_mul ((Lp.memLp p).comp_snd μD)
  have hswap := intervalIntegral_integral_swap
    (f := fun r z => logKernel t (r - z) * p z)
    (hi.mono_measure (Measure.prod_mono (restrict_from_zero_le hx) le_rfl))
  have h₁ := swap_primitive w ((logKernel_memLp_section t hx).integrable (by norm_num))
  have h₂ := swap_primitive w ((logKernel_memLp_section t h₀).integrable (by norm_num))
  let C := ∫ r in (0 : ℝ)..x, logKernel t (r - 1)
  have hC (a : ℝ) : a + (∫ z, C * p z ∂μD) = a := by
    rw [integral_const_mul, dirichletInclusion_integral, mul_zero, add_zero]
  unfold logPotential
  rw [h₁.1, h₂.1, hswap, ← integral_sub' h₁.2 h₂.2, ← hC (∫ _, _ ∂μD),
    ← integral_add (h₁.2.sub h₂.2) (hp.const_mul C)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  rw [Pi.sub_apply, ← sub_mul, tail_difference t hx hz, intervalIntegral.integral_mul_const]
  dsimp only [p, C]
  ring

/-- Moving the derivative onto the pinned input is valid for the whole
Dirichlet space. No pointwise differentiability of the input is needed. -/
theorem logPotential_dirichletEval (t : unitInterval) (w : Dirichlet) (x : ℝ)
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    logPotential t (fun y => dirichletEval y w) x =
      ∫ r in (0 : ℝ)..x, logPotential t (dirichletInclusion w) r := by
  have h₀ : logPotential t (fun y => dirichletEval y w) 0 = 0 := by
    simpa only [pinnedLogPotential, zero_mul, sub_zero] using
      (pinnedLogPotential_pins t (dirichletEval_odd w)).2.1
  simpa only [h₀, sub_zero] using logPotential_increment t w hx

private theorem dirichletOperator_inclusion_mean (t : unitInterval) (w : Dirichlet) :
    ⇑(dirichletInclusion (dirichletOperator t w)) =ᵐ[μD]
      fun x => logPotential t (dirichletInclusion w) x -
        (∫ y, logOperator t (dirichletInclusion w) y ∂μD) / 2 := by
  refine (dirichletProjection_ae_of_even _ (logOperator_even t w)).trans ?_
  filter_upwards [logOperator_apply_ae t (dirichletInclusion w)] with x hx
  exact congrArg (· - _) hx

private theorem dirichletOperator_eval_mean (t : unitInterval) (w : Dirichlet)
    (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    dirichletEval x (dirichletOperator t w) =
      logPotential t (fun y => dirichletEval y w) x -
        x * ((∫ y, logOperator t (dirichletInclusion w) y ∂μD) / 2) := by
  have hs := restrict_from_zero_le hx
  have hi : Integrable (logPotential t (dirichletInclusion w)) μD :=
    ((Lp.memLp _).integrable (by norm_num)).congr (logOperator_apply_ae t _)
  have h := intervalIntegrable_iff.mpr (hi.mono_measure hs)
  rw [dirichletEval_eq x hx, intervalIntegral.integral_congr_ae_restrict
    ((dirichletOperator_inclusion_mean t w).filter_mono (ae_mono hs)),
    intervalIntegral.integral_sub h intervalIntegrable_const, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, logPotential_dirichletEval t w x hx]

/-- The interval mean removed by projection equals the endpoint value of
the potential of the primitive. -/
theorem dirichletOperator_mean (t : unitInterval) (w : Dirichlet) :
    (∫ y, logOperator t (dirichletInclusion w) y ∂μD) / 2 =
      logPotential t (fun y => dirichletEval y w) 1 := by
  have h := dirichletOperator_eval_mean t w 1 (by norm_num)
  rw [dirichletEval_pinned, one_mul] at h
  exact (sub_eq_zero.mp h.symm).symm

/-- The compressed operator in derivative coordinates is the logarithmic
potential of the derivative minus the right endpoint correction. -/
theorem dirichletOperator_inclusion_ae (t : unitInterval) (w : Dirichlet) :
    ⇑(dirichletInclusion (dirichletOperator t w)) =ᵐ[μD]
      fun x => logPotential t (dirichletInclusion w) x -
        logPotential t (fun y => dirichletEval y w) 1 := by
  simpa only [dirichletOperator_mean] using dirichletOperator_inclusion_mean t w

/-- Pointwise identification of the compression with the pinned potential,
including the endpoints and both ends of the parameter path. -/
theorem dirichletOperator_eval (t : unitInterval) (w : Dirichlet) (x : ℝ)
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    dirichletEval x (dirichletOperator t w) =
      pinnedLogPotential t (fun y => dirichletEval y w) x := by
  rw [dirichletOperator_eval_mean t w x hx, dirichletOperator_mean, pinnedLogPotential]

end Breakwater

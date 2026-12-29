module

public import Breakwater.Bridge
public import Breakwater.DirichletOperator
import Breakwater.Positive
import Breakwater.SineBridge
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Continuous derivatives for the pinned logarithmic operator

Cut off the kernel at separation two. It varies continuously in L² with
the period parameter, and translations are jointly continuous in L². After
restriction to the fixed interval the rows therefore vary continuously even
when their logarithmic poles meet the endpoints. Pairing with the input
derivative and subtracting the mean gives a continuous representative of the
output derivative. The fundamental theorem of calculus also gives the two
inward derivatives. The sine anchor and strict positivity then close the
ordered spectral theorem for all parameters.
-/

public section

noncomputable section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ENNReal

namespace Breakwater

local notation "μD" => (volume.restrict (Icc (-1 : ℝ) 1))
local notation "HD" => Lp ℝ 2 μD

private def cutLog (t : unitInterval) : ℝ → ℝ :=
  (Ioo (-2 : ℝ) 2).indicator (logKernel t)

private def cutBound : ℝ → ℝ :=
  (Ioo (-2 : ℝ) 2).indicator logKernelBound

private theorem cutBound_memLp : MemLp cutBound 2 volume := by
  rw [cutBound, memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet,
    restrict_Ioo_eq_restrict_Icc]
  exact logKernelBound_memLp

private theorem ae_cutLog :
    ∀ᵐ s : ℝ, (∀ t, |cutLog t s| ≤ cutBound s) ∧ Continuous fun t => cutLog t s := by
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) 0] with s hs
  by_cases hm : s ∈ Ioo (-2 : ℝ) 2
  · simp only [cutLog, cutBound, indicator_of_mem hm]
    exact ⟨fun t => abs_logKernel_le t (abs_pos.mpr hs) (abs_lt.mpr hm),
      continuous_logKernel_param (abs_pos.mpr hs) (abs_lt.mpr hm)⟩
  · simp only [cutLog, cutBound, indicator_of_notMem hm, abs_zero, le_refl, forall_const,
      true_and]
    exact continuous_const

private theorem cutLog_memLp (t : unitInterval) : MemLp (cutLog t) 2 volume :=
  cutBound_memLp.mono' ((measurable_logKernel t).indicator measurableSet_Ioo).aestronglyMeasurable
    (ae_cutLog.mono fun _ h => h.1 t)

private def cutLogL2 (t : unitInterval) : Lp ℝ 2 (volume : Measure ℝ) := (cutLog_memLp t).toLp _

private theorem cutLogL2_norm_sub_sq (t s : unitInterval) :
    ‖cutLogL2 t - cutLogL2 s‖ ^ 2 = ∫ y, (cutLog t y - cutLog s y) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (cutLogL2 t) (cutLogL2 s),
    (cutLog_memLp t).coeFn_toLp, (cutLog_memLp s).coeFn_toLp] with y hy hyt hys
  rw [real_inner_self_eq_norm_sq, hy, Pi.sub_apply, cutLogL2, cutLogL2, hyt, hys,
    Real.norm_eq_abs, sq_abs]

private theorem continuous_cutLogL2 : Continuous cutLogL2 := by
  refine continuous_iff_continuousAt.mpr fun t => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have h : Continuous fun u => ‖cutLogL2 u - cutLogL2 t‖ ^ 2 := by
    simp_rw [cutLogL2_norm_sub_sq]
    refine continuous_of_dominated (bound := fun y => (2 * cutBound y) ^ 2)
      (fun u => ((cutLog_memLp u).sub (cutLog_memLp t)).integrable_sq.aestronglyMeasurable)
      ?_ (cutBound_memLp.const_mul 2).integrable_sq ?_
    · intro u
      filter_upwards [ae_cutLog] with y hy
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      apply sq_le_sq.mpr
      refine (abs_sub _ _).trans ?_
      rw [two_mul]
      exact (add_le_add (hy.1 u) (hy.1 t)).trans (le_abs_self _)
    · filter_upwards [ae_cutLog] with y hy
      exact (hy.2.sub continuous_const).pow 2
  simpa [Real.sqrt_sq (norm_nonneg _)] using h.sqrt.tendsto t

private def translateBy (x : ℝ) : C(ℝ, ℝ) :=
  ⟨fun y => y - x, continuous_id.sub continuous_const⟩

private theorem continuous_translateBy : Continuous translateBy :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.sub continuous_fst)

private theorem preserving_translateBy (x : ℝ) : MeasurePreserving (translateBy x) volume volume :=
  measurePreserving_sub_right volume x

private theorem restrict_le : μD ≤ (1 : ℝ≥0∞) • (volume : Measure ℝ) := by
  rw [one_smul]
  exact Measure.restrict_le_self

/-- The actual logarithmic rows on the closed interval, extended in the
base point by translating a single cutoff kernel on the line. -/
def logKernelRow (t : unitInterval) (x : ℝ) : HD :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top restrict_le
    (Lp.compMeasurePreserving (translateBy x) (preserving_translateBy x) (cutLogL2 t))

theorem continuous_logKernelRow :
    Continuous fun p : unitInterval × ℝ => logKernelRow p.1 p.2 := by
  refine (Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top restrict_le).continuous.comp ?_
  exact (continuous_cutLogL2.comp continuous_fst).compMeasurePreservingLp
    (continuous_translateBy.comp continuous_snd) (fun p => preserving_translateBy p.2) (by simp)

theorem logKernelRow_ae (t : unitInterval) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    ⇑(logKernelRow t x) =ᵐ[μD] fun y => logKernel t (x - y) := by
  refine (Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top restrict_le _).trans ?_
  have h : ⇑(cutLogL2 t) =ᵐ[volume] cutLog t := (cutLog_memLp t).coeFn_toLp
  have hf := (Lp.coeFn_compMeasurePreserving (cutLogL2 t) (preserving_translateBy x)).trans
    ((preserving_translateBy x).quasiMeasurePreserving.ae_eq_comp h)
  refine hf.restrict.trans ?_
  filter_upwards [ae_regular_separation hx] with y hy
  change cutLog t (y - x) = _
  have hm : y - x ∈ Ioo (-2 : ℝ) 2 := abs_lt.mp ((abs_sub_comm y x).trans_lt hy.2)
  rw [cutLog, indicator_of_mem hm, logKernel_sub_comm]

theorem logKernelRow_inner (t : unitInterval) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (v : HD) :
    ⟪logKernelRow t x, v⟫_ℝ = logPotential t v x := by
  simp only [L2.inner_def, Real.inner_apply, logPotential]
  exact integral_congr_ae ((logKernelRow_ae t hx).mul EventuallyEq.rfl)

/-- Pair each row with the derivative and remove the mean of the output. -/
def dirichletDerivative (t : unitInterval) (x : ℝ) : Dirichlet →L[ℝ] ℝ :=
  (innerSL ℝ (logKernelRow t x)).comp dirichletInclusion -
    (2 : ℝ)⁻¹ • (dirichletMoment MeasurableSet.univ).comp
      ((logOperator t).comp dirichletInclusion)

theorem continuous_dirichletDerivative :
    Continuous fun p : unitInterval × ℝ => dirichletDerivative p.1 p.2 := by
  exact (((innerSL ℝ).continuous.comp continuous_logKernelRow).clm_comp continuous_const).sub
    ((continuous_const (y := (2 : ℝ)⁻¹)).smul
      ((continuous_const (y := dirichletMoment MeasurableSet.univ)).clm_comp
        ((continuous_logOperator.comp continuous_fst).clm_comp
          (continuous_const (y := dirichletInclusion)))))

/-- The primitive of a derivative with a continuous representative is
differentiable from inside the interval at both endpoints as well. -/
theorem dirichletEval_hasDerivWithinAt_of_ae (w : Dirichlet) {f : ℝ → ℝ}
    (hf : Continuous f) (he : ⇑(dirichletInclusion w) =ᵐ[μD] f)
    (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (fun y => dirichletEval y w) (f x) (Icc (-1 : ℝ) 1) x := by
  have hd := intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 x)
    hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  exact hd.hasDerivWithinAt.congr_of_mem (fun y hy => dirichletEval_eq_of_ae y hy w he) hx

/-- On the closed interval the constant subtracted from each derivative
is exactly the endpoint value of the unpinned potential. -/
theorem dirichletDerivative_apply (t : unitInterval) (w : Dirichlet) (x : ℝ)
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    dirichletDerivative t x w = logPotential t (dirichletInclusion w) x -
      logPotential t (fun y => dirichletEval y w) 1 := by
  rw [dirichletDerivative, sub_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    logKernelRow_inner t hx, dirichletMoment_apply, setIntegral_univ, ← div_eq_inv_mul,
    dirichletOperator_mean]

theorem dirichletDerivative_ae (t : unitInterval) (w : Dirichlet) :
    ⇑(dirichletInclusion (dirichletOperator t w)) =ᵐ[μD] fun x => dirichletDerivative t x w := by
  refine (dirichletOperator_inclusion_ae t w).trans ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact (dirichletDerivative_apply t w x hx).symm

theorem dirichletOperator_hasDerivWithinAt (t : unitInterval) (w : Dirichlet) (x : ℝ)
    (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (fun y => dirichletEval y (dirichletOperator t w))
      (dirichletDerivative t x w) (Icc (-1 : ℝ) 1) x := by
  have hc : Continuous (dirichletDerivative t) :=
    continuous_dirichletDerivative.comp (f := fun y : ℝ => (t, y))
      (continuous_const.prodMk continuous_id)
  exact dirichletEval_hasDerivWithinAt_of_ae (dirichletOperator t w)
    (f := fun y => dirichletDerivative t y w) (hc.clm_apply continuous_const)
    (dirichletDerivative_ae t w) x hx

theorem uniformSpatialContinuity_dirichletDerivative :
    UniformSpatialContinuity dirichletDerivative :=
  uniformSpatialContinuity_of_continuousOn continuous_dirichletDerivative.continuousOn

/-- The actual Dirichlet primitives and the continuous derivative evaluations
of the logarithmic compression, for all periods including the line. -/
@[expose] def dirichletSmoothing : PinnedSmoothing dirichletOperator where
  ev := dirichletEval
  continuous_ev := continuousOn_dirichletEval
  odd := dirichletEval_odd
  pinned := dirichletEval_pinned
  separates := dirichletEval_separates
  D := dirichletDerivative
  deriv := dirichletOperator_hasDerivWithinAt
  spatial := uniformSpatialContinuity_dirichletDerivative

@[simp] theorem dirichletSmoothing_ev (x : ℝ) : dirichletSmoothing.ev x = dirichletEval x := rfl

@[simp] theorem dirichletSmoothing_D (t : unitInterval) (x : ℝ) :
    dirichletSmoothing.D t x = dirichletDerivative t x := rfl

theorem dirichletSmoothing_realizesLog : dirichletSmoothing.RealizesLog :=
  dirichletOperator_eval

/-- The ordered spectrum, classification, and simple-zero count for the
full path of pinned logarithmic operators on the Dirichlet space. -/
theorem dirichlet_log_spectrum : dirichletSmoothing.LogSpectrum := by
  obtain ⟨hinf, hsine⟩ := dirichletSmoothing.sine_anchor dirichletSmoothing_realizesLog
    exists_dirichlet_sine (isCompactOperator_dirichletOperator 1)
    (isSymmetric_dirichletOperator 1) (dirichletOperator_strictlyPositive 1)
  exact dirichletSmoothing.log_spectrum continuous_dirichletOperator
    isCompactOperator_dirichletOperator isSymmetric_dirichletOperator
    dirichletOperator_strictlyPositive dirichletSmoothing_realizesLog hinf hsine

end Breakwater

module

public import Breakwater.LogKernel
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# The integral operator of the logarithmic deformation

An L² kernel acts on real L² by a compact operator of norm at most the L² norm
of the kernel. We prove this directly and apply it to the chord family.
-/

public section

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace

namespace Breakwater

section Kernel

variable {α : Type*} [MeasurableSpace α] {ν : Measure α}

local notation "H" => Lp ℝ 2 ν
local notation "G" => Lp ℝ 2 (ν.prod ν)

private theorem inner_L2_real (u v : H) :
    ⟪u, v⟫_ℝ = ∫ x, u x * v x ∂ν := by
  simp only [L2.inner_def, Real.inner_apply]

private theorem norm_L2_sq (u : H) : ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂ν := by
  rw [← real_inner_self_eq_norm_sq, inner_L2_real]
  simp only [sq]

private theorem integral_mul_sq_le {f : α → ℝ} (hf : MemLp f 2 ν) (v : H) :
    (∫ y, f y * v y ∂ν) ^ 2 ≤ (∫ y, f y ^ 2 ∂ν) * ‖v‖ ^ 2 := by
  have hi : (∫ y, f y * v y ∂ν) = ⟪hf.toLp f, v⟫_ℝ := by
    rw [inner_L2_real]
    exact integral_congr_ae (hf.coeFn_toLp.symm.mul (EventuallyEq.rfl))
  have hn : (∫ y, f y ^ 2 ∂ν) = ‖hf.toLp f‖ ^ 2 := by
    rw [norm_L2_sq]
    exact integral_congr_ae (hf.coeFn_toLp.symm.fun_comp (· ^ 2))
  rw [hi, hn, ← mul_pow]
  exact sq_le_sq.mpr ((abs_real_inner_le_norm _ _).trans (le_abs_self _))

/-- A product of two L² functions is a kernel of rank at most one. -/
private theorem product_memLp (u v : H) :
    MemLp (fun p : α × α => u p.1 * v p.2) 2 (ν.prod ν) := by
  have hm : AEStronglyMeasurable (fun p : α × α => u p.1 * v p.2) (ν.prod ν) :=
    (Lp.aestronglyMeasurable u).comp_fst.mul (Lp.aestronglyMeasurable v).comp_snd
  rw [memLp_two_iff_integrable_sq hm]
  simp_rw [mul_pow]
  exact (Lp.memLp u).integrable_sq.mul_prod (Lp.memLp v).integrable_sq

private noncomputable def productKernel (u v : H) : G :=
  (product_memLp u v).toLp _

private theorem productKernel_ae (u v : H) :
    ⇑(productKernel u v) =ᵐ[ν.prod ν] fun p : α × α => u p.1 * v p.2 :=
  (product_memLp u v).coeFn_toLp

private theorem productKernel_add (u v w : H) :
    productKernel u (v + w) = productKernel u v + productKernel u w := by
  apply Lp.ext
  filter_upwards [productKernel_ae u (v + w), Lp.coeFn_add (productKernel u v) (productKernel u w),
    productKernel_ae u v, productKernel_ae u w, Measure.quasiMeasurePreserving_snd.ae_eq_comp
      (Lp.coeFn_add v w)] with p hp hsum hv hw h
  simp only [Function.comp_apply, Pi.add_apply] at h
  rw [hp, hsum, Pi.add_apply, hv, hw, h, mul_add]

private theorem productKernel_smul (c : ℝ) (u v : H) :
    productKernel u (c • v) = c • productKernel u v := by
  apply Lp.ext
  filter_upwards [productKernel_ae u (c • v), Lp.coeFn_smul c (productKernel u v),
    productKernel_ae u v, Measure.quasiMeasurePreserving_snd.ae_eq_comp
      (Lp.coeFn_smul c v)] with p hp hsmul hv h
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h
  rw [hp, hsmul, Pi.smul_apply, hv, h, smul_eq_mul, mul_left_comm]

variable [SFinite ν]

/-- Cauchy-Schwarz in almost every row. -/
private theorem kernel_row_memLp (k : G) :
    ∀ᵐ x ∂ν, MemLp (fun y => k (x, y)) 2 ν := by
  filter_upwards [(Lp.aestronglyMeasurable k).prodMk_left,
    (Lp.memLp k).integrable_sq.prod_right_ae] with x hx hi
  exact (memLp_two_iff_integrable_sq hx).mpr hi

private noncomputable def rowIntegral (k : G) (v : H) (x : α) : ℝ :=
  ∫ y, k (x, y) * v y ∂ν

private theorem rowIntegral_sq_le (k : G) (v : H) :
    ∀ᵐ x ∂ν, rowIntegral k v x ^ 2 ≤ (∫ y, k (x, y) ^ 2 ∂ν) * ‖v‖ ^ 2 :=
  (kernel_row_memLp k).mono fun _ hx => integral_mul_sq_le hx v

private theorem rowIntegral_memLp (k : G) (v : H) : MemLp (rowIntegral k v) 2 ν := by
  have hm : AEStronglyMeasurable (rowIntegral k v) ν :=
    ((Lp.aestronglyMeasurable k).mul (Lp.aestronglyMeasurable v).comp_snd).integral_prod_right'
  rw [memLp_two_iff_integrable_sq hm]
  refine ((Lp.memLp k).integrable_sq.integral_prod_left.mul_const (‖v‖ ^ 2)).mono'
    (hm.pow 2) ?_
  filter_upwards [rowIntegral_sq_le k v] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact hx

private noncomputable def kernelAction (k : G) (v : H) : H :=
  (rowIntegral_memLp k v).toLp _

private theorem kernelAction_ae (k : G) (v : H) :
    ⇑(kernelAction k v) =ᵐ[ν] rowIntegral k v :=
  (rowIntegral_memLp k v).coeFn_toLp

private theorem kernelAction_norm_le (k : G) (v : H) : ‖kernelAction k v‖ ≤ ‖k‖ * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg k) (norm_nonneg v))
  rw [norm_L2_sq, mul_pow, norm_L2_sq k, integral_prod _ (Lp.memLp k).integrable_sq,
    ← integral_mul_const]
  refine integral_mono_ae (Lp.memLp _).integrable_sq
    ((Lp.memLp k).integrable_sq.integral_prod_left.mul_const _) ?_
  filter_upwards [kernelAction_ae k v, rowIntegral_sq_le k v] with x he h
  rw [he]
  exact h

private theorem kernelAction_inner (k : G) (v u : H) :
    ⟪kernelAction k v, u⟫_ℝ = ⟪k, productKernel u v⟫_ℝ := by
  have hprod : Integrable (fun p => k p * productKernel u v p) (ν.prod ν) :=
    (Lp.memLp k).integrable_mul (Lp.memLp (productKernel u v))
  rw [inner_L2_real, inner_L2_real, integral_prod _ hprod]
  refine integral_congr_ae ?_
  filter_upwards [kernelAction_ae k v, Measure.ae_ae_of_ae_prod (productKernel_ae u v)]
    with x hk hp
  rw [hk, rowIntegral, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [hp] with y hy
  rw [hy]
  ring

private noncomputable def kernelActionLinear : G →ₗ[ℝ] H →ₗ[ℝ] H := by
  refine LinearMap.mk₂ ℝ kernelAction ?_ ?_ ?_ ?_
  · intro k l v
    refine ext_inner_right ℝ fun u => ?_
    rw [inner_add_left, kernelAction_inner, kernelAction_inner, kernelAction_inner, inner_add_left]
  · intro c k v
    refine ext_inner_right ℝ fun u => ?_
    rw [real_inner_smul_left, kernelAction_inner, kernelAction_inner, real_inner_smul_left]
  · intro k v w
    refine ext_inner_right ℝ fun u => ?_
    rw [inner_add_left, kernelAction_inner, kernelAction_inner, kernelAction_inner,
      productKernel_add, inner_add_right]
  · intro c k v
    refine ext_inner_right ℝ fun u => ?_
    rw [real_inner_smul_left, kernelAction_inner, kernelAction_inner,
      productKernel_smul, real_inner_smul_right]

/-- The bounded linear map from square-integrable kernels to bounded operators on real L². -/
noncomputable def l2KernelOperator : G →L[ℝ] H →L[ℝ] H :=
  kernelActionLinear.mkContinuous₂ 1 fun k v => by
    rw [one_mul]
    exact kernelAction_norm_le k v

theorem l2KernelOperator_norm_le (k : G) : ‖l2KernelOperator k‖ ≤ ‖k‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg k) (kernelAction_norm_le k)

/-- The action agrees almost everywhere with the ordinary row integral. -/
theorem l2KernelOperator_apply_ae (k : G) (v : H) :
    ⇑(l2KernelOperator k v) =ᵐ[ν] fun x => ∫ y, k (x, y) * v y ∂ν :=
  kernelAction_ae k v

private theorem l2KernelOperator_inner (k : G) (v u : H) :
    ⟪l2KernelOperator k v, u⟫_ℝ = ⟪k, productKernel u v⟫_ℝ :=
  kernelAction_inner k v u

private theorem isCompactOperator_productKernel (u v : H) :
    IsCompactOperator (l2KernelOperator (productKernel u v)) := by
  have he : ⇑(l2KernelOperator (productKernel u v)) = fun w : H => ⟪v, w⟫_ℝ • u := by
    funext w
    apply Lp.ext
    filter_upwards [l2KernelOperator_apply_ae (productKernel u v) w,
      Measure.ae_ae_of_ae_prod (productKernel_ae u v), Lp.coeFn_smul ⟪v, w⟫_ℝ u]
      with x hx hp hsmul
    rw [hx, hsmul, Pi.smul_apply, smul_eq_mul, mul_comm, inner_L2_real, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hp] with y hy
    rw [hy, mul_assoc]
  rw [he]
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℝ v)).continuous_comp
    (g := fun c : ℝ => c • u) (by fun_prop)

/-- Project the kernel onto the closed subspace of kernels giving compact operators.
It contains all product kernels, so the orthogonal remainder has zero matrix
coefficients and induces the zero operator. -/
theorem isCompactOperator_l2KernelOperator (k : G) : IsCompactOperator (l2KernelOperator k) := by
  let S := (compactOperator (RingHom.id ℝ) H H).comap
    (l2KernelOperator (ν := ν)).toLinearMap
  have hc : IsClosed (S : Set G) :=
    isClosed_setOfPred_isCompactOperator.preimage (l2KernelOperator (ν := ν)).continuous
  have : CompleteSpace S := hc.completeSpace_coe
  obtain ⟨l, hl, ho⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := S) k
  have he : l2KernelOperator k = l2KernelOperator l := by
    refine ContinuousLinearMap.ext fun v => ext_inner_right ℝ fun u => ?_
    rw [l2KernelOperator_inner, l2KernelOperator_inner, ← sub_eq_zero, ← inner_sub_left]
    exact Submodule.inner_left_of_mem_orthogonal (K := S) (isCompactOperator_productKernel u v) ho
  rw [he]
  exact hl

end Kernel

section Logarithmic

local notation "μ" => (volume.restrict (Icc (-1 : ℝ) 1))

/-- The logarithmic integral operator on the unweighted real L² interval. -/
@[expose] noncomputable def logOperator (t : unitInterval) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  l2KernelOperator (logKernelL2 t)

theorem logOperator_apply_ae (t : unitInterval) (w : Lp ℝ 2 μ) :
    ⇑(logOperator t w) =ᵐ[μ] logPotential t w := by
  refine (l2KernelOperator_apply_ae (logKernelL2 t) w).trans ?_
  filter_upwards [Measure.ae_ae_of_ae_prod (logKernelL2_coe t)] with x hx
  refine integral_congr_ae ?_
  filter_upwards [hx] with y hy
  rw [hy]

theorem isCompactOperator_logOperator (t : unitInterval) : IsCompactOperator (logOperator t) :=
  isCompactOperator_l2KernelOperator (logKernelL2 t)

/-- The L² distance between kernels controls the operator-norm distance. -/
theorem logOperator_norm_sub_le (s t : unitInterval) :
    ‖logOperator s - logOperator t‖ ≤ ‖logKernelL2 s - logKernelL2 t‖ := by
  rw [logOperator, logOperator, ← map_sub]
  exact l2KernelOperator_norm_le _

/-- Operator-norm continuity on the closed deformation path. -/
theorem continuous_logOperator : Continuous logOperator :=
  l2KernelOperator.continuous.comp continuous_logKernelL2

/-- Matrix coefficients are the ordinary double integrals against products of L² functions. -/
theorem logOperator_inner (t : unitInterval) (u v : Lp ℝ 2 μ) :
    ⟪logOperator t u, v⟫_ℝ = ∫ p : ℝ × ℝ,
      logKernel t (p.1 - p.2) * (v p.1 * u p.2) ∂(μ).prod μ := by
  rw [logOperator, l2KernelOperator_inner, inner_L2_real]
  exact integral_congr_ae ((logKernelL2_coe t).mul (productKernel_ae v u))

/-- The kernel is even, so interchanging the two integration variables gives symmetry. -/
theorem isSymmetric_logOperator (t : unitInterval) : (logOperator t).IsSymmetric := by
  intro u v
  change ⟪logOperator t u, v⟫_ℝ = ⟪u, logOperator t v⟫_ℝ
  rw [real_inner_comm (logOperator t v) u, logOperator_inner, logOperator_inner,
    ← integral_prod_swap (fun p : ℝ × ℝ => logKernel t (p.1 - p.2) * (v p.1 * u p.2))]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change logKernel t (p.2 - p.1) * (v p.2 * u p.1) = _
  rw [logKernel_sub_comm t p.2 p.1, mul_comm (v p.2)]

theorem isSelfAdjoint_logOperator (t : unitInterval) : IsSelfAdjoint (logOperator t) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr (isSymmetric_logOperator t)

/-- A compressed logarithmic family inherits symmetry when the outer maps are adjoints.
This formulation only requires the defining inner-product identity. -/
theorem isSymmetric_logOperator_compression {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (P : Lp ℝ 2 μ →L[ℝ] E) (D : E →L[ℝ] Lp ℝ 2 μ)
    (hadj : ∀ v x, ⟪P v, x⟫_ℝ = ⟪v, D x⟫_ℝ) (t : unitInterval) :
    (P.comp ((logOperator t).comp D)).IsSymmetric := by
  intro x y
  change ⟪P (logOperator t (D x)), y⟫_ℝ = ⟪x, P (logOperator t (D y))⟫_ℝ
  rw [hadj, real_inner_comm (P _) x, hadj, real_inner_comm (D x) (logOperator t (D y))]
  exact isSymmetric_logOperator t _ _

end Logarithmic

end Breakwater

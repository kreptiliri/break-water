module

public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.UnitInterval

/-!
# Norm continuity of a compactly factored deformation

The fixed map `i` models the compact inclusion into odd L². The maps `T t` go
from L² back to the energy space. Only their values on a dense set have to be
continuous in the parameter. No completeness or injectivity is required here.
-/

public section

open Set Filter Topology
open scoped Real

namespace Breakwater

section Operators

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A common operator bound lets us use a finite net with centers in the dense
test set, giving convergence uniform on each compact subset of the domain. -/
theorem deformation_uniform_on_compact (T : unitInterval → F →L[ℝ] E)
    {B : ℝ} (hB : ∀ t, ‖T t‖ ≤ B)
    {D : Set F} (hD : Dense D) (hT : ∀ x ∈ D, Continuous fun t => T t x)
    {K : Set F} (hK : IsCompact K) (t : unitInterval) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in 𝓝 t, ∀ x ∈ K, dist (T s x) (T t x) < ε := by
  let C := max B 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let r := (ε / 3) / C
  have hr : 0 < r := div_pos (by linarith) hC
  have hcov : K ⊆ ⋃ y ∈ D, Metric.ball y r := by
    rw [(Metric.dense_iff_iUnion_ball D).mp hD r hr]
    exact subset_univ _
  obtain ⟨N, hND, hN, hNK⟩ := hK.elim_finite_subcover_image
    (c := fun y => Metric.ball y r) (fun _ _ => Metric.isOpen_ball) hcov
  have hnet : ∀ᶠ s in 𝓝 t, ∀ y ∈ N, dist (T s y) (T t y) < ε / 3 :=
    hN.eventually_all.mpr fun y hy =>
      Metric.continuousAt_iff'.mp (hT y (hND hy)).continuousAt _ (by linarith)
  filter_upwards [hnet] with s hs
  intro x hx
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hNK hx)
  have hsmall (u : unitInterval) : dist (T u x) (T u y) < ε / 3 := by
    calc
      _ ≤ ‖T u‖ * dist x y := (T u).dist_le_opNorm x y
      _ ≤ C * dist x y := mul_le_mul_of_nonneg_right ((hB u).trans (le_max_left _ _))
        dist_nonneg
      _ < ε / 3 := by
        rw [mul_comm]
        exact (lt_div_iff₀ hC).mp (Metric.mem_ball.mp hxy)
  refine lt_of_le_of_lt (dist_triangle4 _ (T s y) (T t y) _) ?_
  rw [dist_comm (T t y) (T t x)]
  linarith only [hsmall s, hs y hy, hsmall t]

/-- Strong continuity extends from the dense test set to all vectors. -/
theorem deformation_strong_continuous (T : unitInterval → F →L[ℝ] E)
    {B : ℝ} (hB : ∀ t, ‖T t‖ ≤ B)
    {D : Set F} (hD : Dense D) (hT : ∀ x ∈ D, Continuous fun t => T t x)
    (x : F) : Continuous fun t => T t x := by
  refine continuous_iff_continuousAt.mpr fun t => Metric.continuousAt_iff'.mpr fun ε hε => ?_
  filter_upwards [deformation_uniform_on_compact T hB hD hT
    (isCompact_singleton (x := x)) t hε] with s hs
  exact hs x (mem_singleton x)

/-- The compact inclusion upgrades dense-set continuity to operator-norm
continuity on the energy space. Each resulting endomorphism is compact. -/
theorem compact_deformation (i : E →L[ℝ] F) (hi : IsCompactOperator i)
    (T : unitInterval → F →L[ℝ] E) {B : ℝ} (hB : ∀ t, ‖T t‖ ≤ B)
    {D : Set F} (hD : Dense D) (hT : ∀ x ∈ D, Continuous fun t => T t x) :
    Continuous (fun t => (T t).comp i) ∧ ∀ t, IsCompactOperator ((T t).comp i) := by
  refine ⟨?_, fun t => hi.clm_comp (T t)⟩
  obtain ⟨K, hK, hiK⟩ :=
    (isCompactOperator_iff_image_closedBall_subset_compact i.toLinearMap zero_lt_one).mp hi
  refine continuous_iff_continuousAt.mpr fun t => Metric.continuousAt_iff'.mpr fun ε hε => ?_
  filter_upwards [deformation_uniform_on_compact T hB hD hT hK t (half_pos hε)] with s hs
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_of_unit_norm
    (half_pos hε).le ?_) (half_lt_self hε)
  intro x hx
  have hix : i x ∈ K := hiK ⟨x, by simp [Metric.mem_closedBall, dist_zero_right, hx], rfl⟩
  change ‖T s (i x) - T t (i x)‖ ≤ ε / 2
  rw [← dist_eq_norm]
  exact (hs _ hix).le

end Operators

/-- Near the origin, cotangent minus its principal part is at most linear.
Both terms have value zero at zero with Lean's convention for division. -/
theorem abs_cot_sub_inv_le {x : ℝ} (hx : |x| < 1) :
    |Real.cot x - 1 / x| ≤ |x| := by
  by_cases hx0 : x = 0
  · simp [hx0, Real.cot_eq_cos_div_sin]
  have hcos : 1 - x ^ 2 / 2 ≤ Real.cos x := Real.one_sub_sq_div_two_le_cos
  have hle := Real.cos_le_sinc (show |x| < π / 2 by linarith [Real.two_le_pi])
  have hsq : x ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (abs_nonneg x) hx.le 2
  have hhalf : 1 / 2 ≤ Real.sinc x := by linarith
  have hs : 0 < Real.sinc x := by linarith
  have hsin : Real.sin x = x * Real.sinc x := by
    rw [Real.sinc_of_ne_zero hx0, mul_div_cancel₀ _ hx0]
  have hform : Real.cot x - 1 / x = (Real.cos x - Real.sinc x) / (x * Real.sinc x) := by
    rw [Real.cot_eq_cos_div_sin, hsin]
    field_simp
  rw [hform, abs_div, abs_mul, abs_of_pos hs, abs_of_nonpos (sub_nonpos.mpr hle),
    div_le_iff₀ (mul_pos (abs_pos.mpr hx0) hs), ← mul_assoc, ← sq, sq_abs]
  linarith only [hcos, Real.sinc_le_one x, mul_le_mul_of_nonneg_left hhalf (sq_nonneg x)]

/-- The regular part of cotangent is continuous even at the central pole. -/
theorem continuousAt_cot_sub_inv {x : ℝ} (hx : |x| < π) :
    ContinuousAt (fun z : ℝ => Real.cot z - 1 / z) x := by
  by_cases hx0 : x = 0
  · subst x
    refine Metric.continuousAt_iff.mpr fun ε hε =>
      ⟨min 1 ε, lt_min zero_lt_one hε, fun {z} hz => ?_⟩
    rw [Real.dist_eq, sub_zero] at hz
    have hzero : Real.cot 0 - 1 / 0 = 0 := by simp [Real.cot_eq_cos_div_sin]
    rw [hzero, Real.dist_eq, sub_zero]
    exact (abs_cot_sub_inv_le (lt_min_iff.mp hz).1).trans_lt (lt_min_iff.mp hz).2
  have hsin : Real.sin x ≠ 0 := by
    have hpos := Real.sinc_pos hx
    intro he
    simp [Real.sinc_of_ne_zero hx0, he] at hpos
  simp only [Real.cot_eq_cos_div_sin]
  exact (Real.continuous_cos.continuousAt.div Real.continuous_sin.continuousAt hsin).sub
    (continuousAt_const.div continuousAt_id hx0)

/-- The Hilbert kernel for inverse half-period `t`, with the line kernel at zero. -/
@[expose] noncomputable def hilbertKernel (t : unitInterval) (x : ℝ) : ℝ :=
  if (t : ℝ) = 0 then 1 / (π * x)
  else (t : ℝ) / 2 * (Real.cos (π * (t : ℝ) * x / 2) / Real.sin (π * (t : ℝ) * x / 2))

/-- Subtracting the line kernel exposes the removable singularity. -/
theorem hilbertKernel_sub_line (t : unitInterval) (x : ℝ) :
    hilbertKernel t x - 1 / (π * x) =
      (t : ℝ) / 2 * (Real.cot (π * (t : ℝ) * x / 2) - 1 / (π * (t : ℝ) * x / 2)) := by
  rw [Real.cot_eq_cos_div_sin]
  unfold hilbertKernel
  split
  · rename_i ht
    simp [ht]
  · rename_i ht
    by_cases hx : x = 0
    · simp [hx]
    rw [mul_sub]
    congr 1
    field_simp [Real.pi_ne_zero]

private theorem hilbert_argument_lt_pi (t : unitInterval) {x : ℝ} (hx : |x| < 2) :
    |π * (t : ℝ) * x / 2| < π := by
  have ht := t.property.1
  have htx := (mul_le_of_le_one_left (abs_nonneg x) t.property.2).trans_lt hx
  rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ π * (t : ℝ)),
    abs_of_pos (by positivity : (0 : ℝ) < 2), mul_assoc]
  linarith only [mul_lt_mul_of_pos_left htx Real.pi_pos]

/-- Joint continuity of the subtracted kernels on the entire open strip,
including `t = 0`, `x = 0`, and the shortest period `t = 1`. -/
theorem continuousAt_hilbertKernel_sub_line (t : unitInterval) {x : ℝ} (hx : |x| < 2) :
    ContinuousAt (fun p : unitInterval × ℝ => hilbertKernel p.1 p.2 - 1 / (π * p.2)) (t, x) := by
  simp_rw [hilbertKernel_sub_line]
  have harg : Continuous (fun p : unitInterval × ℝ => π * (p.1 : ℝ) * p.2 / 2) := by fun_prop
  refine ContinuousAt.mul (by fun_prop) ?_
  exact ContinuousAt.comp' (f := fun p : unitInterval × ℝ => π * (p.1 : ℝ) * p.2 / 2)
    (g := fun z : ℝ => Real.cot z - 1 / z) (x := (t,x))
    (continuousAt_cot_sub_inv (hilbert_argument_lt_pi t hx)) harg.continuousAt

/-- On any compact set of differences inside `(-2,2)`, the same modulus
works at every period and at every separation. -/
theorem uniformContinuousOn_hilbertKernel_sub_line {K : Set ℝ} (hK : IsCompact K)
    (hreg : ∀ x ∈ K, |x| < 2) :
    UniformContinuousOn (fun p : unitInterval × ℝ => hilbertKernel p.1 p.2 - 1 / (π * p.2))
      (univ ×ˢ K) :=
  (isCompact_univ.prod hK).uniformContinuousOn_of_continuous fun p hp =>
    (continuousAt_hilbertKernel_sub_line p.1 (hreg p.2 hp.2)).continuousWithinAt

/-- Quadratic convergence to the line kernel at long periods. The estimate
is uniform even as a separation approaches either end of the strip. -/
theorem abs_hilbertKernel_sub_line_le (t : unitInterval) (ht : π * (t : ℝ) < 1)
    {x : ℝ} (hx : |x| ≤ 2) :
    |hilbertKernel t x - 1 / (π * x)| ≤ π / 4 * (t : ℝ) ^ 2 * |x| := by
  have ht0 := t.property.1
  have ha : |π * (t : ℝ) * x / 2| = π * (t : ℝ) * |x| / 2 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : 0 ≤ π * (t : ℝ)),
      abs_of_pos (by positivity : (0 : ℝ) < 2)]
  have hsmall : |π * (t : ℝ) * x / 2| < 1 := by
    rw [ha]
    linarith only [ht, mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ π * (t : ℝ))]
  rw [hilbertKernel_sub_line, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t : ℝ) / 2)]
  refine (mul_le_mul_of_nonneg_left (abs_cot_sub_inv_le hsmall) (by positivity :
    0 ≤ (t : ℝ) / 2)).trans_eq ?_
  rw [ha]
  ring

/-- The singular terms cancel in parameter differences. Restricting the
integration variable to a compact subset of the open interval excludes the
extra poles at the shortest period, even with the output at an endpoint. -/
theorem hilbertKernel_uniform_difference {S : Set ℝ} (hS : IsCompact S)
    (hsub : S ⊆ Ioo (-1 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s t : unitInterval, dist s t < δ →
      ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ S,
        |hilbertKernel s (x - y) - hilbertKernel t (x - y)| < ε := by
  let K := (fun p : ℝ × ℝ => p.1 - p.2) '' (Icc (-1 : ℝ) 1 ×ˢ S)
  have hK : IsCompact K := (isCompact_Icc.prod hS).image (continuous_fst.sub continuous_snd)
  have hreg : ∀ z ∈ K, |z| < 2 := by
    rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    obtain ⟨hy0, hy1⟩ := hsub hy
    exact abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (uniformContinuousOn_hilbertKernel_sub_line hK hreg) ε hε
  refine ⟨δ, hδ, ?_⟩
  intro s t hst x hx y hy
  have hxy : x - y ∈ K := ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  have hh := hmod (s, x - y) ⟨mem_univ _, hxy⟩ (t, x - y) ⟨mem_univ _, hxy⟩
    (by rwa [dist_prod_same_right])
  simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hh


section Tests

open MeasureTheory
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The analytic input on a test vector. Its representative is supported
inside the interval. After cancellation the change in energy is bounded by
the squared L² norm of the ordinary integral of the kernel difference. For
the pinned primitive this is the contractivity of mean subtraction applied
to the difference of the two transforms. -/
def HilbertTestEstimate (T : unitInterval → F →L[ℝ] E) (w : F) : Prop :=
  ∃ (S : Set ℝ) (φ : ℝ → ℝ), IsCompact S ∧ S ⊆ Ioo (-1 : ℝ) 1 ∧ IntegrableOn φ S ∧
    ∀ s t, ‖T s w - T t w‖ ^ 2 ≤
      ∫ x in Icc (-1 : ℝ) 1, (∫ y in S,
        (hilbertKernel s (x - y) - hilbertKernel t (x - y)) * φ y) ^ 2

/-- Uniform control of the differenced kernels implies strong continuity on
the test vector, without any principal-value integrals in the estimate. -/
theorem HilbertTestEstimate.continuous {T : unitInterval → F →L[ℝ] E} {w : F}
    (h : HilbertTestEstimate T w) : Continuous fun t => T t w := by
  obtain ⟨S, φ, hS, hsub, hφ, hest⟩ := h
  refine Metric.continuous_iff.mpr fun t ε hε => ?_
  let L := ∫ y in S, ‖φ y‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  let r := (ε / 2) / (L + 1)
  have hr : 0 < r := div_pos (half_pos hε) (by positivity)
  obtain ⟨δ, hδ, hmod⟩ := hilbertKernel_uniform_difference hS hsub hr
  refine ⟨δ, hδ, ?_⟩
  intro s hs
  let g := fun x => ∫ y in S, (hilbertKernel s (x - y) - hilbertKernel t (x - y)) * φ y
  have hg (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) : ‖g x‖ ≤ ε / 2 := by
    calc
      _ ≤ ∫ y in S, r * ‖φ y‖ := by
        refine norm_integral_le_of_norm_le (hφ.norm.const_mul r) ?_
        filter_upwards [ae_restrict_mem hS.measurableSet] with y hy
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hmod s t hs x hx y hy).le (norm_nonneg _)
      _ = r * L := integral_const_mul _ _
      _ ≤ r * (L + 1) := mul_le_mul_of_nonneg_left (by linarith) hr.le
      _ = ε / 2 := div_mul_cancel₀ _ (by positivity)
  rw [dist_eq_norm]
  refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ((hest s t).trans_lt ?_)
  calc
    _ ≤ ‖∫ x in Icc (-1 : ℝ) 1, g x ^ 2‖ := le_abs_self _
    _ ≤ (ε / 2) ^ 2 * volume.real (Icc (-1 : ℝ) 1) := by
      refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top ?_
      intro x hx
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hg x hx) 2
    _ < ε ^ 2 := by
      rw [Real.volume_real_Icc_of_le (by linarith)]
      nlinarith [sq_pos_of_pos hε]

/-- Operator-norm continuity on the energy space from the compact inclusion,
a common operator bound and a dense set of compactly supported tests. -/
theorem compact_deformation_of_hilbert_tests (i : E →L[ℝ] F) (hi : IsCompactOperator i)
    (T : unitInterval → F →L[ℝ] E) {B : ℝ} (hB : ∀ t, ‖T t‖ ≤ B)
    (htests : Dense {w | HilbertTestEstimate T w}) :
    Continuous (fun t => (T t).comp i) ∧ ∀ t, IsCompactOperator ((T t).comp i) :=
  compact_deformation i hi T hB htests fun _ hw => HilbertTestEstimate.continuous hw

end Tests

end Breakwater

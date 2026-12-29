module

public import Breakwater.Deformation
public import Breakwater.Slope
public import Breakwater.LogKernel
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.FieldSimp

/-!
# The squared slope identity for the pinned logarithmic potential

At a zero of the pinned function, multiplication by that function cancels the
singularities of the Hilbert kernel. This permits ordinary integration by parts on
each side of the zero, including at the two ends of the shortest period.

To obtain the squared identity we pair two copies of the truncated transform on
the square, interchange the variables and use the cotangent addition law. The
remaining periodic constant is proportional to the square of the mean. This proves
the formula for zero-mean functions directly from the differentiated Hilbert
equation, without needing a Fourier product theorem.

Finally, translation of the zero extension and integration by parts against a
continuous clipped logarithm derive that equation from the original pinned potential.
The main results are `squared_slope_identity_of_pinned_eigen` and
`slope_ne_zero_of_pinned_eigen`.
-/

public section

open MeasureTheory Set Filter Topology
open scoped Real NNReal

namespace Breakwater

theorem measurable_hilbertKernel (t : unitInterval) : Measurable (hilbertKernel t) := by
  unfold hilbertKernel
  by_cases ht : (t : ℝ) = 0
  · simp only [ite_eq_left ht]
    fun_prop
  · simp only [ite_eq_right ht]
    fun_prop

theorem hilbertKernel_neg (t : unitInterval) (s : ℝ) :
    hilbertKernel t (-s) = -hilbertKernel t s := by
  unfold hilbertKernel
  split <;> simp [mul_neg, neg_div, Real.cos_neg, Real.sin_neg, div_neg]

/-- Differentiate with respect to the integration variable, hence the positive sign. -/
theorem hasDerivAt_hilbertKernel_sub (t : unitInterval) {z y : ℝ}
    (h0 : 0 < |z - y|) (h2 : |z - y| < 2) :
    HasDerivAt (fun x => hilbertKernel t (z - x)) (slopeKernel t (z - y)) y := by
  have hsub : HasDerivAt (fun x => z - x) (-1) y := (hasDerivAt_id' y).const_sub z
  unfold hilbertKernel slopeKernel
  by_cases ht : (t : ℝ) = 0
  · simp only [ite_eq_left ht]
    have hs := abs_pos.mp h0
    have hπ : π * (z - y) ≠ 0 := mul_ne_zero Real.pi_ne_zero hs
    convert (hasDerivAt_const y (1 : ℝ)).fun_div (hsub.const_mul π) hπ using 1
    field_simp
    ring
  · simp only [ite_eq_right ht]
    have hs := slope_sin_ne_zero t ht h0 h2
    have ha := (hsub.const_mul (π * (t : ℝ))).div_const 2
    convert (ha.cos.fun_div ha.sin hs).const_mul ((t : ℝ) / 2) using 1
    field_simp
    nlinarith only [Real.sin_sq_add_cos_sq (π * (t : ℝ) * (z - y) / 2)]

private theorem cot_pair {a b : ℝ} (k : ℝ) (ha : Real.sin a ≠ 0)
    (hb : Real.sin b ≠ 0) (hc : Real.sin (b - a) ≠ 0) :
    (k * (Real.cos a / Real.sin a) - k * (Real.cos b / Real.sin b)) *
        (k * (Real.cos (b - a) / Real.sin (b - a))) =
      k * (Real.cos a / Real.sin a) * (k * (Real.cos b / Real.sin b)) + k ^ 2 := by
  field_simp
  rw [Real.cos_sub, Real.sin_sub]
  ring

/-- The pointwise cotangent addition law, with the constant term disappearing
on the line. It is the algebraic input for the symmetrized Hilbert transform. -/
theorem hilbertKernel_pair (t : unitInterval) {a b : ℝ}
    (ha : 0 < |a|) (ha' : |a| < 2) (hb : 0 < |b|) (hb' : |b| < 2)
    (hc : 0 < |b - a|) (hc' : |b - a| < 2) :
    (hilbertKernel t a - hilbertKernel t b) * hilbertKernel t (b - a) =
      hilbertKernel t a * hilbertKernel t b + ((t : ℝ) / 2) ^ 2 := by
  unfold hilbertKernel
  by_cases ht : (t : ℝ) = 0
  · have hna := abs_pos.mp ha
    have hnb := abs_pos.mp hb
    have hnc := abs_pos.mp hc
    simp only [ht, ite_eq_left, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero]
    field_simp
  · simp only [ite_eq_right ht]
    have hna := slope_sin_ne_zero t ht ha ha'
    have hnb := slope_sin_ne_zero t ht hb hb'
    have hnc := slope_sin_ne_zero t ht hc hc'
    rw [show π * (t : ℝ) * (b - a) / 2 =
      π * (t : ℝ) * b / 2 - π * (t : ℝ) * a / 2 by ring] at hnc ⊢
    exact cot_pair _ hna hnb hnc

/-- The linear vanishing bound removes every pole of the cotangent kernel. -/
theorem abs_mul_hilbertKernel_le (t : unitInterval) {K u s : ℝ} (hK : 0 ≤ K)
    (hs : |s| ≤ 2) (hu : |u| ≤ K * min |s| (2 - |s|)) :
    |u * hilbertKernel t s| ≤ K / 2 := by
  unfold hilbertKernel
  split
  · by_cases hs0 : s = 0
    · simp [hs0]
      positivity
    rw [abs_mul, abs_div, abs_one, abs_mul, abs_of_pos Real.pi_pos, mul_one_div,
      div_le_iff₀ (by positivity)]
    have h := hu.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hK)
    linarith only [h, mul_le_mul_of_nonneg_right Real.two_le_pi
      (mul_nonneg hK (abs_nonneg s))]
  · let a := π * (t : ℝ) * s / 2
    by_cases hs0 : Real.sin a = 0
    · simp [← show a = π * (t : ℝ) * s / 2 from rfl, hs0]
      positivity
    have ht : 0 ≤ (t : ℝ) := t.property.1
    change |u * ((t : ℝ) / 2 * (Real.cos a / Real.sin a))| ≤ K / 2
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t : ℝ) / 2), abs_div,
      ← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (abs_pos.mpr hs0)]
    have h : (t : ℝ) * |u| ≤ K * |Real.sin a| := by
      refine (mul_le_mul_of_nonneg_left hu ht).trans ?_
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (slope_sin_chord t hs) hK
    have hcos := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one a)
      (mul_nonneg ht (abs_nonneg u))
    linarith only [h, hcos]

theorem abs_sub_le_two {z y : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |z - y| ≤ 2 :=
  abs_le.mpr ⟨by linarith [hz.1, hy.2], by linarith [hz.2, hy.1]⟩

theorem abs_mul_hilbertKernel_le_of_zero (t : unitInterval) {w : ℝ → ℝ} {K : ℝ≥0}
    (hw : LipschitzOnWith K w (Icc (-1 : ℝ) 1)) (hm : w (-1) = 0) (hp : w 1 = 0)
    {z y : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (hwz : w z = 0) (hy : y ∈ Icc (-1 : ℝ) 1) :
    |w y * hilbertKernel t (z - y)| ≤ (K : ℝ) / 2 :=
  abs_mul_hilbertKernel_le t K.property (abs_sub_le_two hz hy)
    (pinned_lipschitz_bound hw hm hp hz hwz hy)

theorem integrable_mul_hilbertKernel_of_zero (t : unitInterval) {w : ℝ → ℝ} {K : ℝ≥0}
    (hw : LipschitzOnWith K w (Icc (-1 : ℝ) 1)) (hm : w (-1) = 0) (hp : w 1 = 0)
    {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (hwz : w z = 0) :
    IntegrableOn (fun y => w y * hilbertKernel t (z - y)) (Icc (-1 : ℝ) 1) := by
  have hconst : IntegrableOn (fun _ : ℝ => (K : ℝ) / 2) (Icc (-1 : ℝ) 1) :=
    continuous_const.integrableOn_Icc
  refine Integrable.mono' hconst ?_ ?_
  · have hH : Measurable (fun y : ℝ => hilbertKernel t (z - y)) :=
      (measurable_hilbertKernel t).comp (measurable_const.sub measurable_id)
    exact (hw.continuousOn.aestronglyMeasurable measurableSet_Icc).mul hH.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [Real.norm_eq_abs]
    exact abs_mul_hilbertKernel_le_of_zero t hw hm hp hz hwz hy

/-- The product in the boundary term tends to zero at every zero of `w`.
In particular, this controls both ends of a period without having to choose
values for an improper integral. -/
theorem continuousOn_sq_mul_hilbertKernel (t : unitInterval) {w : ℝ → ℝ} {K : ℝ≥0}
    (hw : LipschitzOnWith K w (Icc (-1 : ℝ) 1)) (hm : w (-1) = 0) (hp : w 1 = 0)
    {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (hwz : w z = 0) :
    ContinuousOn (fun y => w y ^ 2 * hilbertKernel t (z - y)) (Icc (-1 : ℝ) 1) := by
  intro y hy
  by_cases hwy : w y = 0
  · have ht : Tendsto (fun x => |w x| * ((K : ℝ) / 2)) (𝓝[Icc (-1 : ℝ) 1] y) (𝓝 0) := by
      simpa [hwy] using ((hw.continuousOn y hy).abs.mul_const ((K : ℝ) / 2)).tendsto
    unfold ContinuousWithinAt
    simp only [hwy, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.norm_eq_abs, sq, mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_mul_hilbertKernel_le_of_zero t hw hm hp hz hwz hx)
      (abs_nonneg _)
  · have h0 : 0 < |z - y| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hwy (h ▸ hwz)))
    have hleft : -1 < y := lt_of_le_of_ne hy.1 (fun h => hwy (h ▸ hm))
    have hright : y < 1 := lt_of_le_of_ne hy.2 (fun h => hwy (h.symm ▸ hp))
    have h2 : |z - y| < 2 :=
      abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    exact ((hw.continuousOn y hy).pow 2).mul
      (hasDerivAt_hilbertKernel_sub t h0 h2).continuousAt.continuousWithinAt

/-- Apply the fundamental theorem on either side of the exceptional point `z`.
Both subintervals may degenerate. -/
private theorem integral_zero_of_split_deriv {F G : ℝ → ℝ} {z : ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 1) (hc : ContinuousOn F (Icc (-1 : ℝ) 1))
    (hd : ∀ y ∈ Ioo (-1 : ℝ) 1, y ≠ z → HasDerivAt F (G y) y)
    (hi : IntegrableOn G (Icc (-1 : ℝ) 1)) (hm : F (-1) = 0) (hp : F 1 = 0) :
    (∫ y in Icc (-1 : ℝ) 1, G y) = 0 := by
  have sl : Icc (-1 : ℝ) z ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc le_rfl hz.2
  have sr : Icc z 1 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc hz.1 le_rfl
  have hl := (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1).mpr (hi.mono_set sl)
  have hr := (intervalIntegrable_iff_integrableOn_Icc_of_le hz.2).mpr (hi.mono_set sr)
  have el := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.1 (hc.mono sl)
    (fun y hy => hd y ⟨hy.1, hy.2.trans_le hz.2⟩ hy.2.ne) hl
  have er := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.2 (hc.mono sr)
    (fun y hy => hd y ⟨hz.1.trans_lt hy.1, hy.2⟩ hy.1.ne') hr
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← intervalIntegral.integral_add_adjacent_intervals hl hr, el, er, hm, hp]
  ring

/-- Integration by parts at a zero, with ordinary Lebesgue integrals on both sides.
The hypotheses include only the pinned boundary data and the continuous interior
derivative extending one-sidedly to the two ends. -/
theorem hilbert_integration_by_parts (t : unitInterval) {w d : ℝ → ℝ}
    (hd : ContinuousOn d (Icc (-1 : ℝ) 1))
    (hder : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt w (d x) (Icc (-1 : ℝ) 1) x)
    (hm : w (-1) = 0) (hp : w 1 = 0) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1)
    (hwz : w z = 0) :
    2 * (∫ y in Icc (-1 : ℝ) 1, w y * hilbertKernel t (z - y) * d y) +
      (∫ y in Icc (-1 : ℝ) 1, w y ^ 2 * slopeKernel t (z - y)) = 0 := by
  obtain ⟨K, hw⟩ := pinned_lipschitz_of_deriv hd hder
  have hH := (integrable_mul_hilbertKernel_of_zero t hw hm hp hz hwz).mul_continuousOn hd
    isCompact_Icc
  have hJ := slope_integrable t hw hm hp hz hwz
  rw [← integral_const_mul, ← integral_add (Integrable.const_mul hH 2) hJ]
  refine integral_zero_of_split_deriv hz (continuousOn_sq_mul_hilbertKernel t hw hm hp hz hwz)
    ?_ ((Integrable.const_mul hH 2).add hJ) (by simp [hm]) (by simp [hp])
  intro y hy hyz
  have h0 := abs_pos.mpr (sub_ne_zero.mpr hyz.symm)
  have h2 : |z - y| < 2 :=
    abs_lt.mpr ⟨by linarith [hz.1, hy.2], by linarith [hz.2, hy.1]⟩
  have hw' := (hder y (mem_Icc_of_Ioo hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
  convert (hw'.fun_pow 2).fun_mul (hasDerivAt_hilbertKernel_sub t h0 h2) using 1
  norm_num
  ring

/-! ## Truncations and the principal-value equation -/

/-- Remove a symmetric neighborhood of the pole and of both potential period joins.
The additional cuts at distance two are harmless when the period is longer. -/
@[expose] noncomputable def hilbertCut (t : unitInterval) (ε s : ℝ) : ℝ :=
  if ε ≤ min |s| (2 - |s|) then hilbertKernel t s else 0

/-- Ordinary truncated transform on the fixed interval. -/
@[expose] noncomputable def hilbertTrunc (t : unitInterval) (ε : ℝ) (w : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x in Icc (-1 : ℝ) 1, w x * hilbertCut t ε (y - x)

theorem measurable_hilbertCut (t : unitInterval) (ε : ℝ) : Measurable (hilbertCut t ε) := by
  have h : MeasurableSet {s : ℝ | ε ≤ min |s| (2 - |s|)} :=
    measurableSet_le measurable_const (by fun_prop)
  exact (measurable_hilbertKernel t).piecewise h measurable_const

theorem hilbertCut_neg (t : unitInterval) (ε s : ℝ) :
    hilbertCut t ε (-s) = -hilbertCut t ε s := by
  simp only [hilbertCut, abs_neg, hilbertKernel_neg]
  split <;> simp

theorem abs_hilbertCut_le (t : unitInterval) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    |hilbertCut t ε s| ≤ (1 / ε) / 2 := by
  unfold hilbertCut
  split
  · rename_i h
    have hs : |s| ≤ 2 := by linarith [(le_min_iff.mp h).2]
    have hc : |(1 : ℝ)| ≤ 1 / ε * min |s| (2 - |s|) := by
      rw [abs_one, one_div, ← div_eq_inv_mul]
      exact (one_le_div hε).mpr h
    simpa only [one_mul] using abs_mul_hilbertKernel_le t (by positivity) hs hc
  · rw [abs_zero]
    positivity

theorem integrable_mul_hilbertCut (t : unitInterval) {ε : ℝ} (hε : 0 < ε)
    {w : ℝ → ℝ} (hw : IntegrableOn w (Icc (-1 : ℝ) 1)) (y : ℝ) :
    IntegrableOn (fun x => w x * hilbertCut t ε (y - x)) (Icc (-1 : ℝ) 1) := by
  have hH : Measurable (fun x : ℝ => hilbertCut t ε (y - x)) :=
    (measurable_hilbertCut t ε).comp (measurable_const.sub measurable_id)
  exact Integrable.mul_bdd (c := 1 / ε / 2) hw hH.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using abs_hilbertCut_le t hε (y - x))

theorem integral_odd_symmetric {f : ℝ → ℝ} (hf : ∀ s, f (-s) = -f s) {r : ℝ} (hr : 0 ≤ r) :
    (∫ s in Icc (-r) r, f s) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (neg_le_self hr)]
  have h := intervalIntegral.integral_comp_neg (a := -r) (b := r) f
  simp only [neg_neg, hf, intervalIntegral.integral_neg] at h
  linarith

private theorem hilbertCut_symmetric (t : unitInterval) (ε y : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (∫ x in Icc (y - r) (y + r), hilbertCut t ε (y - x)) = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : y - r ≤ y + r),
    intervalIntegral.integral_comp_sub_left, show y - (y + r) = -r by ring,
    show y - (y - r) = r by ring, intervalIntegral.integral_of_le (neg_le_self hr),
    ← integral_Icc_eq_integral_Ioc]
  exact integral_odd_symmetric (hilbertCut_neg t ε) hr

private theorem pinned_abs_le {w : ℝ → ℝ} {K : ℝ≥0}
    (hw : LipschitzOnWith K w (Icc (-1 : ℝ) 1)) (hm : w (-1) = 0) (hp : w 1 = 0)
    {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) : |w x| ≤ (K : ℝ) * (1 - |x|) := by
  rcases le_total 0 x with h | h
  · have hb := hw.dist_le_mul 1 (by norm_num) x hx
    rw [Real.dist_eq, hp, zero_sub, abs_neg, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.2)] at hb
    rwa [abs_of_nonneg h]
  · have hb := hw.dist_le_mul (-1) (by norm_num) x hx
    rw [Real.dist_eq, hm, zero_sub, abs_neg, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1)] at hb
    rwa [abs_of_nonpos h, show 1 - -x = -(-1 - x) by ring]

/-- Subtract the central value on the largest symmetric subinterval around `y`.
The resulting integrand is uniformly bounded, including at the two period joins. -/
private theorem centered_mul_bound (t : unitInterval) (ε : ℝ) {w : ℝ → ℝ} {K : ℝ≥0}
    (hw : LipschitzOnWith K w (Icc (-1 : ℝ) 1)) (hm : w (-1) = 0) (hp : w 1 = 0)
    {y x : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) (hx : x ∈ Icc (-1 : ℝ) 1) :
    |w x * hilbertCut t ε (y - x) -
      (Icc (y - (1 - |y|)) (y + (1 - |y|))).indicator
        (fun u => w y * hilbertCut t ε (y - u)) x| ≤ (K : ℝ) := by
  have hK : 0 ≤ (K : ℝ) := K.property
  have hdiff : |w x - w y| ≤ (K : ℝ) * |y - x| := by
    simpa only [Real.dist_eq, abs_sub_comm x y] using hw.dist_le_mul x hx y hy
  by_cases hc : x ∈ Icc (y - (1 - |y|)) (y + (1 - |y|))
  · rw [indicator_of_mem hc, ← sub_mul]
    have h1 : |y - x| ≤ 1 := abs_le.mpr
      ⟨by linarith [hc.2, abs_nonneg y], by linarith [hc.1, abs_nonneg y]⟩
    unfold hilbertCut
    split
    · refine (abs_mul_hilbertKernel_le t hK (abs_sub_le_two hy hx) ?_).trans (half_le_self hK)
      rwa [min_eq_left (by linarith : |y - x| ≤ 2 - |y - x|)]
    · simp
  · rw [indicator_of_notMem hc, sub_zero]
    unfold hilbertCut
    split
    · have hnear : 1 - |y| ≤ |y - x| := by
        by_contra! hr
        exact hc ⟨by linarith [(abs_lt.mp hr).2], by linarith [(abs_lt.mp hr).1]⟩
      have hfar : 1 - |x| ≤ 2 - |y - x| := by
        linarith [abs_sub y x, abs_le.mpr hy]
      have hb : |w x| ≤ (2 * (K : ℝ)) * min |y - x| (2 - |y - x|) := by
        have hK' : 0 ≤ 2 * (K : ℝ) := by positivity
        rw [mul_min_of_nonneg _ _ hK']
        refine le_min ?_ ?_
        · have hwy := (pinned_abs_le hw hm hp hy).trans (mul_le_mul_of_nonneg_left hnear hK)
          have hx' : |w x| ≤ |w x - w y| + |w y| := by
            simpa using abs_add_le (w x - w y) (w y)
          linarith
        · have hwx := (pinned_abs_le hw hm hp hx).trans (mul_le_mul_of_nonneg_left hfar hK)
          linarith [abs_nonneg (w x)]
      exact (abs_mul_hilbertKernel_le t (by positivity) (abs_sub_le_two hy hx) hb).trans_eq
        (by ring)
    · simp

/-- The bound is independent of the truncation radius, the evaluation point and `t`. -/
theorem hilbertTrunc_bound (t : unitInterval) {ε : ℝ} (hε : 0 < ε) {w : ℝ → ℝ} {K : ℝ≥0}
    (hw : LipschitzOnWith K w (Icc (-1 : ℝ) 1)) (hm : w (-1) = 0) (hp : w 1 = 0)
    {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) : |hilbertTrunc t ε w y| ≤ (K : ℝ) * 2 := by
  let r := 1 - |y|
  let J := Icc (y - r) (y + r)
  have hr : 0 ≤ r := sub_nonneg.mpr (abs_le.mpr hy)
  have hsub : J ⊆ Icc (-1 : ℝ) 1 :=
    Icc_subset_Icc (by dsimp [r]; linarith [neg_le_abs y]) (by dsimp [r]; linarith [le_abs_self y])
  let G := fun u => w y * hilbertCut t ε (y - u)
  have hG : IntegrableOn G (Icc (-1 : ℝ) 1) :=
    integrable_mul_hilbertCut t hε continuous_const.integrableOn_Icc y
  have hF := integrable_mul_hilbertCut t hε
    (hw.continuousOn.integrableOn_Icc (μ := volume)) y
  have hzero : (∫ x in Icc (-1 : ℝ) 1, J.indicator G x) = 0 := by
    rw [setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub]
    dsimp [G, J]
    rw [integral_const_mul, hilbertCut_symmetric t ε y hr, mul_zero]
  unfold hilbertTrunc
  rw [← sub_zero (∫ x in Icc (-1 : ℝ) 1, w x * hilbertCut t ε (y - x)), ← hzero,
    ← integral_sub hF (Integrable.indicator hG measurableSet_Icc), ← Real.norm_eq_abs]
  have hv : volume.real (Icc (-1 : ℝ) 1) = 2 := by
    norm_num [Real.volume_real_Icc_of_le]
  rw [← hv]
  refine norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top ?_
  intro x hx
  rw [Real.norm_eq_abs]
  exact centered_mul_bound t ε hw hm hp hy hx

/-! ## Symmetrization on the square -/

local notation "ρ" => (volume.restrict (Icc (-1 : ℝ) 1))

private theorem ae_pair_regular {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    ∀ᵐ p ∂(ρ).prod ρ, (0 < |z - p.1| ∧ |z - p.1| < 2) ∧
      (0 < |z - p.2| ∧ |z - p.2| < 2) ∧ (0 < |p.1 - p.2| ∧ |p.1 - p.2| < 2) := by
  have hm (g : ℝ × ℝ → ℝ) (hg : Measurable g) :
      MeasurableSet {p | 0 < |g p| ∧ |g p| < 2} :=
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hg)).inter
      (measurableSet_lt (continuous_abs.measurable.comp hg) measurable_const)
  refine (Measure.ae_prod_iff_ae_ae ?_).mpr ?_
  · exact (hm (fun p => z - p.1) (by fun_prop)).inter
      ((hm (fun p => z - p.2) (by fun_prop)).inter (hm (fun p => p.1 - p.2) (by fun_prop)))
  · filter_upwards [ae_restrict_mem measurableSet_Icc, ae_regular_separation hz] with y hy hzy
    filter_upwards [ae_regular_separation hz, ae_regular_separation hy] with x hzx hyx
    exact ⟨hzy, hzx, hyx⟩

private noncomputable def pairTerm (t : unitInterval) (U w : ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  U p.1 * w p.2 * hilbertCut t ε (p.1 - p.2)

private theorem integrable_pairTerm (t : unitInterval) {U w : ℝ → ℝ} (hU : Integrable U ρ)
    (hw : Integrable w ρ) {ε : ℝ} (hε : 0 < ε) :
    Integrable (pairTerm t U w ε) ((ρ).prod ρ) := by
  have hH : Measurable (fun p : ℝ × ℝ => hilbertCut t ε (p.1 - p.2)) :=
    (measurable_hilbertCut t ε).comp (measurable_fst.sub measurable_snd)
  exact (hU.mul_prod hw).mul_bdd (c := 1 / ε / 2) hH.aestronglyMeasurable
    (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using abs_hilbertCut_le t hε (p.1 - p.2))

private theorem integral_pairTerm_inner (t : unitInterval) (U w : ℝ → ℝ) (ε y : ℝ) :
    (∫ x, pairTerm t U w ε (y, x) ∂ρ) = U y * hilbertTrunc t ε w y := by
  simp only [pairTerm, hilbertTrunc, mul_assoc, integral_const_mul]

private theorem integral_pairTerm_symm (t : unitInterval) {U w : ℝ → ℝ} (hU : Integrable U ρ)
    (hw : Integrable w ρ) {ε : ℝ} (hε : 0 < ε) :
    (∫ p, pairTerm t U w ε p + pairTerm t U w ε p.swap ∂(ρ).prod ρ) =
      2 * ∫ y, U y * hilbertTrunc t ε w y ∂ρ := by
  have hi := integrable_pairTerm t hU hw hε
  rw [integral_add (g := fun p : ℝ × ℝ => pairTerm t U w ε p.swap) hi hi.swap,
    integral_prod_swap, ← two_mul, integral_prod _ hi]
  simp only [integral_pairTerm_inner]

/-- For a regular pair, symmetrizing cancels the singular denominator exactly.
The extra constant is specific to the periodic cotangent kernel. -/
private theorem pointwise_pair_eq (t : unitInterval) (w : ℝ → ℝ) (ε : ℝ) {z : ℝ} {p : ℝ × ℝ}
    (ha : 0 < |z - p.1| ∧ |z - p.1| < 2) (hb : 0 < |z - p.2| ∧ |z - p.2| < 2)
    (hc : 0 < |p.1 - p.2| ∧ |p.1 - p.2| < 2) :
    let U := fun y => w y * hilbertKernel t (z - y)
    pairTerm t U w ε p + pairTerm t U w ε p.swap =
      if ε ≤ min |p.1 - p.2| (2 - |p.1 - p.2|) then
        U p.1 * U p.2 + ((t : ℝ) / 2) ^ 2 * (w p.1 * w p.2) else 0 := by
  have he : (z - p.2) - (z - p.1) = p.1 - p.2 := by ring
  have hk := hilbertKernel_pair t ha.1 ha.2 hb.1 hb.2 (by rw [he]; exact hc.1)
    (by rw [he]; exact hc.2)
  rw [he] at hk
  dsimp only [pairTerm, Prod.fst_swap, Prod.snd_swap]
  rw [← neg_sub p.1 p.2, hilbertCut_neg]
  unfold hilbertCut
  split
  · linarith only [congrArg (fun q : ℝ => w p.1 * w p.2 * q) hk]
  · ring

/-- The paired integral has a finite limit even when the two individual kernels
are singular. Fubini is applied only to bounded truncations. -/
theorem hilbertTrunc_pair_limit (t : unitInterval) {w : ℝ → ℝ} {z : ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 1) (hw : Integrable w ρ)
    (hU : Integrable (fun y => w y * hilbertKernel t (z - y)) ρ) :
    Tendsto (fun ε => 2 * ∫ y, w y * hilbertKernel t (z - y) * hilbertTrunc t ε w y ∂ρ)
      (𝓝[>] 0) (𝓝 ((∫ y, w y * hilbertKernel t (z - y) ∂ρ) ^ 2 +
        ((t : ℝ) / 2) ^ 2 * (∫ y, w y ∂ρ) ^ 2)) := by
  let U := fun y => w y * hilbertKernel t (z - y)
  let B := fun p : ℝ × ℝ => U p.1 * U p.2 + ((t : ℝ) / 2) ^ 2 * (w p.1 * w p.2)
  let F := fun ε (p : ℝ × ℝ) => pairTerm t U w ε p + pairTerm t U w ε p.swap
  have hi : Integrable B ((ρ).prod ρ) :=
    (hU.mul_prod hU).add ((hw.mul_prod hw).const_mul _)
  have hlim : Tendsto (fun ε => ∫ p, F ε p ∂(ρ).prod ρ) (𝓝[>] 0) (𝓝 (∫ p, B p ∂(ρ).prod ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun p => ‖B p‖) ?_ ?_ hi.norm ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have h := integrable_pairTerm t hU hw hε
      exact (h.add h.swap).aestronglyMeasurable
    · filter_upwards with ε
      filter_upwards [ae_pair_regular hz] with p hp
      dsimp only [F, U, B]
      rw [pointwise_pair_eq t w ε hp.1 hp.2.1 hp.2.2]
      split <;> simp
    · filter_upwards [ae_pair_regular hz] with p hp
      have hpos := lt_min hp.2.2.1 (sub_pos.mpr hp.2.2.2)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hpos)] with ε hε
      dsimp only [F, U, B]
      rw [pointwise_pair_eq t w ε hp.1 hp.2.1 hp.2.2, ite_eq_left (le_of_lt hε)]
  have hb : (∫ p, B p ∂(ρ).prod ρ) = (∫ y, U y ∂ρ) ^ 2 +
      ((t : ℝ) / 2) ^ 2 * (∫ y, w y ∂ρ) ^ 2 := by
    unfold B
    rw [integral_add (hU.mul_prod hU) ((hw.mul_prod hw).const_mul _), integral_const_mul,
      integral_prod_mul U U, integral_prod_mul w w, sq (∫ y, U y ∂ρ), sq (∫ y, w y ∂ρ)]
  rw [hb] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact integral_pairTerm_symm t hU hw hε

/-- At a zero the principal value reduces to the ordinary integral. -/
theorem hilbertTrunc_tendsto_of_integrable (t : unitInterval) {w : ℝ → ℝ} {z : ℝ}
    (hz : z ∈ Icc (-1 : ℝ) 1) (hw : Integrable w ρ)
    (hU : Integrable (fun y => w y * hilbertKernel t (z - y)) ρ) :
    Tendsto (fun ε => hilbertTrunc t ε w z) (𝓝[>] 0)
      (𝓝 (∫ y, w y * hilbertKernel t (z - y) ∂ρ)) := by
  unfold hilbertTrunc
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => ‖w y * hilbertKernel t (z - y)‖) ?_ ?_ hU.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (integrable_mul_hilbertCut t hε hw z).aestronglyMeasurable
  · filter_upwards with ε
    filter_upwards with y
    unfold hilbertCut
    split <;> simp
    positivity
  · filter_upwards [ae_regular_separation hz] with y hy
    have hpos := lt_min hy.1 (sub_pos.mpr hy.2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hpos)] with ε hε
    rw [hilbertCut, ite_eq_left (le_of_lt hε)]

/-- Bounded truncations may be tested against any integrable function on the interval. -/
theorem hilbertTrunc_test_limit (t : unitInterval) {w U H : ℝ → ℝ} {K : ℝ≥0}
    (hw : LipschitzOnWith K w (Icc (-1 : ℝ) 1)) (hm : w (-1) = 0) (hp : w 1 = 0)
    (hU : Integrable U ρ)
    (hH : ∀ᵐ y ∂ρ, Tendsto (fun ε => hilbertTrunc t ε w y) (𝓝[>] 0) (𝓝 (H y))) :
    Tendsto (fun ε => ∫ y, U y * hilbertTrunc t ε w y ∂ρ) (𝓝[>] 0)
      (𝓝 (∫ y, U y * H y ∂ρ)) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => ‖U y‖ * ((K : ℝ) * 2)) ?_ ?_ (hU.norm.mul_const _) ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hi := (integrable_pairTerm t hU hw.continuousOn.integrableOn_Icc hε).integral_prod_left
    simp only [integral_pairTerm_inner] at hi
    exact hi.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    rw [norm_mul, Real.norm_eq_abs (hilbertTrunc t ε w y)]
    exact mul_le_mul_of_nonneg_left (hilbertTrunc_bound t hε hw hm hp hy) (norm_nonneg _)
  · filter_upwards [hH] with y hy
    exact hy.const_mul (U y)

private theorem squared_slope_algebra {μ b d H A J : ℝ}
    (hH : -b - μ * d = H) (hs : H ^ 2 = 2 * (H * -b - μ * A))
    (hb : 2 * A + J = 0) : μ ^ 2 * d ^ 2 = b ^ 2 + μ * J := by
  rw [← hH] at hs
  linarith only [hs, congrArg (fun x : ℝ => μ * x) hb]

/-- Squared slope identity from the differentiated principal-value eigen-equation.
The zero-mean assumption eliminates the constant term of the periodic cotangent pair.
No Fourier support or squared-transform identities are assumed. -/
theorem squared_slope_identity (t : unitInterval) {w d : ℝ → ℝ} {μ b : ℝ}
    (hd : ContinuousOn d (Icc (-1 : ℝ) 1))
    (hder : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt w (d x) (Icc (-1 : ℝ) 1) x)
    (hm : w (-1) = 0) (hp : w 1 = 0) (hmean : (∫ y in Icc (-1 : ℝ) 1, w y) = 0)
    (hH : ∀ y ∈ Icc (-1 : ℝ) 1, Tendsto (fun ε => hilbertTrunc t ε w y)
      (𝓝[>] 0) (𝓝 (-b - μ * d y)))
    {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (hwz : w z = 0) :
    μ ^ 2 * d z ^ 2 = b ^ 2 + μ * ∫ y in Icc (-1 : ℝ) 1, w y ^ 2 * slopeKernel t (z - y) := by
  obtain ⟨K, hw⟩ := pinned_lipschitz_of_deriv hd hder
  let U := fun y => w y * hilbertKernel t (z - y)
  have hU : Integrable U ρ := integrable_mul_hilbertKernel_of_zero t hw hm hp hz hwz
  have hi : Integrable w ρ := hw.continuousOn.integrableOn_Icc
  have hvalue := tendsto_nhds_unique (hH z hz) (hilbertTrunc_tendsto_of_integrable t hz hi hU)
  have ht := hilbertTrunc_test_limit t (H := fun y => -b - μ * d y) hw hm hp hU
    (ae_restrict_of_forall_mem measurableSet_Icc hH)
  have hpair := tendsto_nhds_unique (hilbertTrunc_pair_limit t hz hi hU) (ht.const_mul 2)
  have hUd : Integrable (fun y => U y * d y) ρ :=
    IntegrableOn.mul_continuousOn hU hd isCompact_Icc
  have he : (∫ y, U y * (-b - μ * d y) ∂ρ) =
      (∫ y, U y ∂ρ) * -b - μ * (∫ y, U y * d y ∂ρ) := by
    simp only [mul_sub, mul_left_comm (U _) μ]
    rw [integral_sub (hU.mul_const (-b)) (hUd.const_mul μ), integral_mul_const, integral_const_mul]
  rw [hmean, he] at hpair
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hpair
  exact squared_slope_algebra hvalue hpair (hilbert_integration_by_parts t hd hder hm hp hz hwz)

/-- Oddness is required only on the interval, independently of the extension. -/
theorem integral_zero_of_odd_Icc {w : ℝ → ℝ}
    (hodd : ∀ x ∈ Icc (-1 : ℝ) 1, w (-x) = -w x) :
    (∫ y in Icc (-1 : ℝ) 1, w y) = 0 := by
  have h : (∫ y in Icc (-1 : ℝ) 1, w (-y)) = -(∫ y in Icc (-1 : ℝ) 1, w y) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Icc hodd
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  simp only [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_neg, neg_neg] at h ⊢
  linarith

/-- Nonvanishing of every slope, including the one-sided slopes at the endpoints,
starting with the principal-value equation for a pinned odd function. -/
theorem slope_ne_zero_of_hilbert (t : unitInterval) {w d : ℝ → ℝ} {μ b : ℝ}
    (hd : ContinuousOn d (Icc (-1 : ℝ) 1))
    (hder : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivWithinAt w (d x) (Icc (-1 : ℝ) 1) x)
    (hm : w (-1) = 0) (hp : w 1 = 0) (hodd : ∀ x ∈ Icc (-1 : ℝ) 1, w (-x) = -w x)
    (hH : ∀ y ∈ Icc (-1 : ℝ) 1, Tendsto (fun ε => hilbertTrunc t ε w y)
      (𝓝[>] 0) (𝓝 (-b - μ * d y)))
    (hμ : 0 < μ) (hw : 0 < ∫ y in Icc (-1 : ℝ) 1, w y ^ 2)
    {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) (hwz : w z = 0) : d z ≠ 0 :=
  slope_ne_zero_on_Icc t w hz hμ hw (slope_integrable_of_deriv t hd hder hm hp hz hwz)
    (squared_slope_identity t hd hder hm hp (integral_zero_of_odd_Icc hodd) hH hz hwz)

/-! ## Differentiating the logarithmic potential -/

local notation "ι₁" => (Icc (-1 : ℝ) 1)
local notation "ι₂" => (Icc (-2 : ℝ) 2)

/-- Translation places the moving singularities at fixed locations. The interval
of integration is large enough to contain the translated support for every `x ∈ I`. -/
theorem logPotential_translate (t : unitInterval) (w : ℝ → ℝ) {x : ℝ} (hx : x ∈ ι₁) :
    (∫ s in ι₂, logKernel t s * (ι₁).indicator w (x - s)) = logPotential t w x := by
  let G := fun y => logKernel t (x - y) * (ι₁).indicator w y
  have hG : G = (ι₁).indicator (fun y => logKernel t (x - y) * w y) := by
    funext y
    by_cases hy : y ∈ ι₁ <;> simp [G, hy]
  have he : (fun s => logKernel t s * (ι₁).indicator w (x - s)) = fun s => G (x - s) := by
    ext s
    simp [G]
  have hsub : ι₁ ⊆ Icc (x - 2) (x - -2) :=
    Icc_subset_Icc (by linarith [hx.2]) (by linarith [hx.1])
  rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2),
    intervalIntegral.integral_comp_sub_left, intervalIntegral.integral_of_le (by linarith),
    ← integral_Icc_eq_integral_Ioc, hG, setIntegral_indicator measurableSet_Icc, inter_eq_right.mpr hsub]
  rfl

/-- Pinning both endpoints makes zero extension a Lipschitz map with the same constant. -/
theorem pinned_zeroExtension_lipschitz {w : ℝ → ℝ} {K : ℝ≥0}
    (hw : LipschitzOnWith K w ι₁) (hm : w (-1) = 0) (hp : w 1 = 0) :
    LipschitzWith K ((ι₁).indicator w) := by
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have he : (ι₁).indicator w = (ι₁).domRestrict w ∘ projIcc (-1 : ℝ) 1 hab := by
    funext x
    by_cases hx : x ∈ ι₁
    · rw [indicator_of_mem hx, Function.comp_apply, projIcc_of_mem _ hx]
      rfl
    rw [indicator_of_notMem hx, Function.comp_apply]
    rcases not_and_or.mp hx with h | h
    · rw [projIcc_of_le_left _ (not_le.mp h).le]
      exact hm.symm
    · rw [projIcc_of_right_le _ (not_le.mp h).le]
      exact hp.symm
  rw [he]
  simpa using hw.to_restrict.comp (LipschitzWith.projIcc hab)

private theorem hasDerivAt_zeroExtension {w d : ℝ → ℝ}
    (hder : ∀ x ∈ ι₁, HasDerivWithinAt w (d x) ι₁ x) {y : ℝ}
    (hl : y ≠ -1) (hr : y ≠ 1) :
    HasDerivAt ((ι₁).indicator w) ((ι₁).indicator d y) y := by
  by_cases hy : y ∈ ι₁
  · have hN := Icc_mem_nhds (lt_of_le_of_ne hy.1 hl.symm) (lt_of_le_of_ne hy.2 hr)
    rw [indicator_of_mem hy]
    refine ((hder y hy).hasDerivAt hN).congr_of_eventuallyEq ?_
    filter_upwards [hN] with x hx using indicator_of_mem hx _
  · rw [indicator_of_notMem hy]
    refine (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with x hx
    exact indicator_of_notMem hx _

private theorem logKernel_integrable_separations (t : unitInterval) :
    IntegrableOn (logKernel t) ι₂ := by
  have hb := logKernelBound_memLp.integrable (by norm_num)
  refine hb.mono' (measurable_logKernel t).aestronglyMeasurable ?_
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, Measure.ae_ne _ (0 : ℝ)] with s hs hs0
  rw [Real.norm_eq_abs]
  exact abs_logKernel_le t (abs_pos.mpr hs0) (abs_lt.mpr hs)

/-- Moving the derivative to the zero extension yields the potential of the
derivative. This statement includes the one-sided endpoint derivatives. -/
theorem hasDerivWithinAt_logPotential (t : unitInterval) {w d : ℝ → ℝ}
    (hd : ContinuousOn d ι₁) (hder : ∀ x ∈ ι₁, HasDerivWithinAt w (d x) ι₁ x)
    (hm : w (-1) = 0) (hp : w 1 = 0) {x : ℝ} (hx : x ∈ ι₁) :
    HasDerivWithinAt (logPotential t w) (logPotential t d x) ι₁ x := by
  obtain ⟨K, hw⟩ := pinned_lipschitz_of_deriv hd hder
  have hW := pinned_zeroExtension_lipschitz hw hm hp
  have hL := logKernel_integrable_separations t
  let F := fun y s => logKernel t s * (ι₁).indicator w (y - s)
  let F' := fun s => logKernel t s * (ι₁).indicator d (x - s)
  have h0 : IntegrableOn (F x) ι₂ :=
    hL.mul_continuousOn (hW.continuous.comp (continuous_const.sub continuous_id')).continuousOn
      isCompact_Icc
  have hFm : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (F y) (volume.restrict ι₂) := by
    filter_upwards with y
    exact ((measurable_logKernel t).mul
      (hW.continuous.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hdm : Measurable ((ι₁).indicator d) := by
    have he : (ι₁).indicator d = (ι₁).piecewise d (fun _ => 0) := by
      funext u
      by_cases hu : u ∈ ι₁ <;> simp [hu]
    rw [he]
    exact hd.measurable_piecewise continuous_const.continuousOn measurableSet_Icc
  have hF'm : AEStronglyMeasurable F' (volume.restrict ι₂) :=
    ((measurable_logKernel t).mul
      (hdm.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  have hbound := (Integrable.norm hL).mul_const (K : ℝ)
  have hLip : ∀ᵐ s ∂volume.restrict ι₂,
      LipschitzOnWith (Real.nnabs (‖logKernel t s‖ * (K : ℝ))) (fun y => F y s) univ := by
    filter_upwards with s
    refine LipschitzOnWith.of_dist_le_mul fun y _ z _ => ?_
    have h := hW.dist_le_mul (y - s) (z - s)
    rw [dist_sub_right] at h
    dsimp only [F]
    rw [Real.dist_eq, ← mul_sub, abs_mul, Real.coe_nnabs, abs_of_nonneg (by positivity :
      0 ≤ ‖logKernel t s‖ * (K : ℝ)), Real.norm_eq_abs, mul_assoc]
    rw [Real.dist_eq] at h
    exact mul_le_mul_of_nonneg_left h (abs_nonneg _)
  have hdiff : ∀ᵐ s ∂volume.restrict ι₂, HasDerivAt (fun y => F y s) (F' s) x := by
    filter_upwards [Measure.ae_ne _ (x + 1), Measure.ae_ne _ (x - 1)] with s hs hs'
    have h := hasDerivAt_zeroExtension hder (y := x - s) (fun he => hs (by linarith))
      (fun he => hs' (by linarith))
    simpa only [mul_one, Function.comp_def] using
      (h.comp x ((hasDerivAt_id' x).sub_const s)).const_mul (logKernel t s)
  have h := (hasDerivAt_integral_of_dominated_loc_of_lip (F := F) (F' := F')
    univ_mem hFm h0 hF'm hLip hbound hdiff).2
  rw [← logPotential_translate t d hx]
  exact h.hasDerivWithinAt.congr_of_mem (fun y hy => (logPotential_translate t w hy).symm) hx

theorem hasDerivWithinAt_pinnedLogPotential (t : unitInterval) {w d : ℝ → ℝ}
    (hd : ContinuousOn d ι₁) (hder : ∀ x ∈ ι₁, HasDerivWithinAt w (d x) ι₁ x)
    (hm : w (-1) = 0) (hp : w 1 = 0) {x : ℝ} (hx : x ∈ ι₁) :
    HasDerivWithinAt (pinnedLogPotential t w) (logPotential t d x - logPotential t w 1)
      ι₁ x := by
  have h := hasDerivWithinAt_logPotential t hd hder hm hp hx
  unfold pinnedLogPotential
  simpa only [one_mul] using
    h.fun_sub ((hasDerivAt_id' x).mul_const (logPotential t w 1)).hasDerivWithinAt

/-! ## An antiderivative adapted to the cutoff -/

private theorem logKernel_abs_arg (t : unitInterval) (s : ℝ) :
    logKernel t |s| = logKernel t s := by
  rcases le_total 0 s with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, logKernel_neg]

/-- Hold the log kernel constant in each excised piece. The resulting continuous
function has the truncated Hilbert kernel as derivative except at four corners. -/
private noncomputable def clippedLog (t : unitInterval) (ε s : ℝ) : ℝ :=
  logKernel t (min (2 - ε) (max ε |s|))

private theorem continuous_clippedLog (t : unitInterval) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) : Continuous (clippedLog t ε) := by
  refine continuous_iff_continuousAt.mpr fun s => ?_
  let c := fun s : ℝ => min (2 - ε) (max ε |s|)
  have hlo : 0 < c s := lt_min (by linarith) (lt_max_of_lt_left hε)
  have hhi : c s < 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hc : ContinuousAt (fun y => (t, c y)) s := by unfold c; fun_prop
  exact (continuousAt_logKernel t (by rwa [abs_of_pos hlo] : 0 < |c s|)
    (by rwa [abs_of_pos hlo])).comp (f := fun y => (t, c y)) hc

private theorem hasDerivAt_clippedLog_sub (t : unitInterval) {ε z y : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (hl : |z - y| ≠ ε) (hr : |z - y| ≠ 2 - ε) :
    HasDerivAt (fun u => clippedLog t ε (z - u)) (hilbertCut t ε (z - y)) y := by
  have hc : ContinuousAt (fun u => |z - u|) y := by fun_prop
  rcases lt_or_gt_of_ne hl with h | h
  · have hcut : ¬ ε ≤ min |z - y| (2 - |z - y|) :=
      not_le.mpr (lt_of_le_of_lt (min_le_left _ _) h)
    rw [hilbertCut, ite_eq_right hcut]
    refine (hasDerivAt_const y (logKernel t ε)).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (gt_mem_nhds h)] with u hu
    change |z - u| < ε at hu
    rw [clippedLog, max_eq_left hu.le, min_eq_right (by linarith : ε ≤ 2 - ε)]
  rcases lt_or_gt_of_ne hr with h' | h'
  · have hcut : ε ≤ min |z - y| (2 - |z - y|) := le_min h.le (by linarith)
    rw [hilbertCut, ite_eq_left hcut]
    refine (hasDerivAt_logKernel_sub t (hε.trans h) (by linarith)).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (lt_mem_nhds h), hc.eventually (gt_mem_nhds h')] with u hu hu'
    change ε < |z - u| at hu
    change |z - u| < 2 - ε at hu'
    rw [clippedLog, max_eq_right hu.le, min_eq_right hu'.le, logKernel_abs_arg]
  · have hcut : ¬ ε ≤ min |z - y| (2 - |z - y|) :=
      not_le.mpr (lt_of_le_of_lt (min_le_right _ _) (by linarith))
    rw [hilbertCut, ite_eq_right hcut]
    refine (hasDerivAt_const y (logKernel t (2 - ε))).congr_of_eventuallyEq ?_
    filter_upwards [hc.eventually (lt_mem_nhds h')] with u hu
    change 2 - ε < |z - u| at hu
    rw [clippedLog, min_eq_left (le_max_of_le_right hu.le)]

private theorem log_pair_mono {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    |Real.log b| + |Real.log (2 - b)| ≤ |Real.log a| + |Real.log (2 - a)| := by
  rw [abs_of_nonpos (Real.log_nonpos (ha.le.trans hab) hb),
    abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ 2 - b)),
    abs_of_nonpos (Real.log_nonpos ha.le (hab.trans hb)),
    abs_of_nonneg (Real.log_nonneg (by linarith : 1 ≤ 2 - a))]
  exact add_le_add (neg_le_neg (Real.log_le_log ha hab))
    (Real.log_le_log (by linarith) (by linarith))

/-- Clipping moves both distances toward one, so the same logarithmic envelope works. -/
private theorem abs_clippedLog_le (t : unitInterval) {ε s : ℝ}
    (hε : 0 < ε) (hε' : ε < 1) (h0 : 0 < |s|) (h2 : |s| < 2) :
    |clippedLog t ε s| ≤ logKernelBound s := by
  let c := min (2 - ε) (max ε |s|)
  have hlo : 0 < c := lt_min (by linarith) (lt_max_of_lt_left hε)
  have hhi : c < 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  refine (abs_logKernel_le t (by rwa [abs_of_pos hlo] : 0 < |c|)
    (by rwa [abs_of_pos hlo])).trans ?_
  unfold logKernelBound
  rw [abs_of_pos hlo, add_assoc, add_assoc]
  refine mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (by positivity)
  rcases le_total |s| ε with h | h
  · dsimp [c]
    rw [max_eq_left h, min_eq_right (by linarith : ε ≤ 2 - ε)]
    exact log_pair_mono h0 h hε'.le
  · dsimp [c]
    rw [max_eq_right h]
    rcases le_total |s| (2 - ε) with hh | hh
    · rw [min_eq_right hh]
    · rw [min_eq_left hh, sub_sub_cancel, add_comm, add_comm (|Real.log (|s|)|)]
      have hlog := log_pair_mono (sub_pos.mpr h2) (by linarith : 2 - |s| ≤ ε) hε'.le
      rwa [sub_sub_cancel] at hlog

/-- Split at finitely many corners before applying the fundamental theorem. -/
private theorem integral_eq_sub_off_finite {a b : ℝ} {F G : ℝ → ℝ} {s : Set ℝ}
    (hs : s.Finite) (hab : a ≤ b) (hc : ContinuousOn F (Icc a b))
    (hd : ∀ y ∈ Ioo a b, y ∉ s → HasDerivAt F (G y) y) (hi : IntegrableOn G (Icc a b)) :
    (∫ y in a..b, G y) = F b - F a := by
  induction s, hs using Set.Finite.induction_on generalizing a b with
  | empty =>
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc
      (fun y hy => hd y hy (notMem_empty _)) ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hi)
  | @insert z s _ _ ih =>
    by_cases hz : z ∈ Ioo a b
    · have sl : Icc a z ⊆ Icc a b := Icc_subset_Icc le_rfl hz.2.le
      have sr : Icc z b ⊆ Icc a b := Icc_subset_Icc hz.1.le le_rfl
      have hl := (intervalIntegrable_iff_integrableOn_Icc_of_le hz.1.le).mpr (hi.mono_set sl)
      have hr := (intervalIntegrable_iff_integrableOn_Icc_of_le hz.2.le).mpr (hi.mono_set sr)
      rw [← intervalIntegral.integral_add_adjacent_intervals hl hr,
        ih hz.1.le (hc.mono sl) _ (hi.mono_set sl), ih hz.2.le (hc.mono sr) _ (hi.mono_set sr)]
      · ring
      · intro y hy hys
        exact hd y ⟨hz.1.trans hy.1, hy.2⟩ (by simp [hy.1.ne', hys])
      · intro y hy hys
        exact hd y ⟨hy.1, hy.2.trans hz.2⟩ (by simp [hy.2.ne, hys])
    · refine ih hab hc ?_ hi
      intro y hy hys
      have hyz : y ≠ z := fun e => hz (e ▸ hy)
      exact hd y hy (by simp [hyz, hys])

private theorem hilbertTrunc_eq_neg_clipped (t : unitInterval) {w d : ℝ → ℝ}
    (hd : ContinuousOn d ι₁) (hder : ∀ x ∈ ι₁, HasDerivWithinAt w (d x) ι₁ x)
    (hm : w (-1) = 0) (hp : w 1 = 0) (z : ℝ) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    hilbertTrunc t ε w z = -(∫ y in ι₁, clippedLog t ε (z - y) * d y) := by
  have hw : ContinuousOn w ι₁ := fun y hy => (hder y hy).continuousWithinAt
  have hL : Continuous (fun y => clippedLog t ε (z - y)) :=
    (continuous_clippedLog t hε hε').comp (continuous_const.sub continuous_id')
  let F := fun y => w y * clippedLog t ε (z - y)
  let G := fun y => clippedLog t ε (z - y) * d y + w y * hilbertCut t ε (z - y)
  let s : Set ℝ := {z - ε, z + ε, z - (2 - ε), z + (2 - ε)}
  have hs : s.Finite := by simp [s]
  have hG₁ : IntegrableOn (fun y => clippedLog t ε (z - y) * d y) ι₁ :=
    (hL.continuousOn.mul hd).integrableOn_Icc
  have hG₂ := integrable_mul_hilbertCut t hε hw.integrableOn_Icc z
  have hG : IntegrableOn G ι₁ := hG₁.add hG₂
  have hF : ContinuousOn F ι₁ := hw.mul hL.continuousOn
  have hdiff : ∀ y ∈ Ioo (-1 : ℝ) 1, y ∉ s → HasDerivAt F (G y) y := by
    intro y hy hys
    simp only [s, mem_insert_iff, mem_singleton_iff, not_or] at hys
    have hne (a : ℝ) (hl : y ≠ z - a) (hr : y ≠ z + a) : |z - y| ≠ a := by
      intro he
      rcases le_total 0 (z - y) with h | h
      · rw [abs_of_nonneg h] at he
        exact hl (by linarith)
      · rw [abs_of_nonpos h] at he
        exact hr (by linarith)
    have hw' := (hder y (mem_Icc_of_Ioo hy)).hasDerivAt (Icc_mem_nhds hy.1 hy.2)
    have hL' := hasDerivAt_clippedLog_sub t hε hε' (hne ε hys.1 hys.2.1)
      (hne _ hys.2.2.1 hys.2.2.2)
    unfold F G
    rw [mul_comm (clippedLog t ε (z - y)) (d y)]
    exact hw'.fun_mul hL'
  have hab : (-1 : ℝ) ≤ 1 := by norm_num
  have he := integral_eq_sub_off_finite hs hab hF hdiff hG
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc] at he
  unfold G F at he
  rw [integral_add hG₁ hG₂, hp, hm, zero_mul, zero_mul, sub_zero] at he
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans he)

private theorem clippedLog_integral_tendsto (t : unitInterval) {d : ℝ → ℝ}
    (hd : ContinuousOn d ι₁) {x : ℝ} (hx : x ∈ ι₁) :
    Tendsto (fun ε => ∫ y in ι₁, clippedLog t ε (x - y) * d y)
      (𝓝[>] 0) (𝓝 (logPotential t d x)) := by
  have hb : IntegrableOn (fun y => logKernelBound (x - y)) ι₁ :=
    (logKernelBound_memLp_section hx).integrable (by norm_num)
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε < 1 := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
      with ε hε hε' using ⟨hε, hε'⟩
  unfold logPotential
  refine tendsto_integral_filter_of_dominated_convergence
    (fun y => logKernelBound (x - y) * |d y|) ?_ ?_ (hb.mul_continuousOn hd.abs isCompact_Icc) ?_
  · filter_upwards [hpos] with ε hε
    have hc : Continuous (fun y => clippedLog t ε (x - y)) :=
      (continuous_clippedLog t hε.1 hε.2).comp (continuous_const.sub continuous_id')
    exact (hc.continuousOn.mul hd).aestronglyMeasurable measurableSet_Icc
  · filter_upwards [hpos] with ε hε
    filter_upwards [ae_regular_separation hx] with y hy
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_clippedLog_le t hε.1 hε.2 hy.1 hy.2) (abs_nonneg _)
  · filter_upwards [ae_regular_separation hx] with y hy
    have hmin := lt_min hy.1 (sub_pos.mpr hy.2)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hmin)] with ε hε
    have h := lt_min_iff.mp hε
    rw [clippedLog, max_eq_right h.1.le, min_eq_right (by linarith [h.2] : |x - y| ≤ 2 - ε),
      logKernel_abs_arg]

/-- The principal value exists at every point of the closed interval. The inverse
half-period `t` may be one, in which case the cutoff removes pieces at both ends. -/
theorem hilbertTrunc_tendsto_neg_logPotential (t : unitInterval) {w d : ℝ → ℝ}
    (hd : ContinuousOn d ι₁) (hder : ∀ x ∈ ι₁, HasDerivWithinAt w (d x) ι₁ x)
    (hm : w (-1) = 0) (hp : w 1 = 0) {x : ℝ} (hx : x ∈ ι₁) :
    Tendsto (fun ε => hilbertTrunc t ε w x) (𝓝[>] 0) (𝓝 (-logPotential t d x)) := by
  refine (clippedLog_integral_tendsto t hd hx).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with ε hε hε'
  exact (hilbertTrunc_eq_neg_clipped t hd hder hm hp x hε hε').symm

/-- Identify the principal value with the derivative of the actual pinned potential.
No independent Hilbert-transform relation is needed. -/
theorem hilbertTrunc_tendsto_of_pinnedLogPotential (t : unitInterval) {w d : ℝ → ℝ}
    (hd : ContinuousOn d ι₁) (hder : ∀ x ∈ ι₁, HasDerivWithinAt w (d x) ι₁ x)
    (hm : w (-1) = 0) (hp : w 1 = 0) {x dA : ℝ} (hx : x ∈ ι₁)
    (hA : HasDerivWithinAt (pinnedLogPotential t w) dA ι₁ x) :
    Tendsto (fun ε => hilbertTrunc t ε w x) (𝓝[>] 0) (𝓝 (-logPotential t w 1 - dA)) := by
  have hu := uniqueDiffOn_Icc (by norm_num : (-1 : ℝ) < 1) x hx
  have he := hu.eq_deriv _ hA (hasDerivWithinAt_pinnedLogPotential t hd hder hm hp hx)
  rw [show -logPotential t w 1 - dA = -logPotential t d x by linarith]
  exact hilbertTrunc_tendsto_neg_logPotential t hd hder hm hp hx

/-! ## Consequences for the pinned logarithmic eigen-equation -/

private theorem boundary_values_of_pinned_eigen (t : unitInterval) {w : ℝ → ℝ} {μ : ℝ}
    (hμ : μ ≠ 0) (hodd : ∀ x ∈ ι₁, w (-x) = -w x)
    (heig : ∀ x ∈ ι₁, pinnedLogPotential t w x = μ * w x) : w (-1) = 0 ∧ w 1 = 0 := by
  have hp : w 1 = 0 := (mul_eq_zero.mp ((heig 1 (by norm_num)).symm.trans
    (pinnedLogPotential_one t w))).resolve_left hμ
  exact ⟨by rw [hodd 1 (by norm_num), hp, neg_zero], hp⟩

/-- The displayed squared identity for an actual nonzero-eigenvalue odd eigenfunction
of the pinned logarithmic potential. The equation itself gives both endpoint values.
Only the indicated regularity of the eigenfunction is needed. -/
theorem squared_slope_identity_of_pinned_eigen (t : unitInterval) {w d : ℝ → ℝ} {μ : ℝ}
    (hμ : μ ≠ 0) (hd : ContinuousOn d ι₁)
    (hder : ∀ x ∈ ι₁, HasDerivWithinAt w (d x) ι₁ x)
    (hodd : ∀ x ∈ ι₁, w (-x) = -w x)
    (heig : ∀ x ∈ ι₁, pinnedLogPotential t w x = μ * w x)
    {z : ℝ} (hz : z ∈ ι₁) (hwz : w z = 0) :
    μ ^ 2 * d z ^ 2 = logPotential t w 1 ^ 2 +
      μ * ∫ y in ι₁, w y ^ 2 * slopeKernel t (z - y) := by
  obtain ⟨hm, hp⟩ := boundary_values_of_pinned_eigen t hμ hodd heig
  refine squared_slope_identity t hd hder hm hp (integral_zero_of_odd_Icc hodd) ?_ hz hwz
  intro x hx
  exact hilbertTrunc_tendsto_of_pinnedLogPotential t hd hder hm hp hx
    (((hder x hx).const_mul μ).congr_of_mem heig hx)

/-- Every zero of a nonzero odd eigenfunction with positive eigenvalue is simple,
including the endpoints. The nonzero witness and continuity imply positive mass. -/
theorem slope_ne_zero_of_pinned_eigen (t : unitInterval) {w d : ℝ → ℝ} {μ : ℝ}
    (hμ : 0 < μ) (hd : ContinuousOn d ι₁)
    (hder : ∀ x ∈ ι₁, HasDerivWithinAt w (d x) ι₁ x)
    (hodd : ∀ x ∈ ι₁, w (-x) = -w x) (hne : ∃ x ∈ ι₁, w x ≠ 0)
    (heig : ∀ x ∈ ι₁, pinnedLogPotential t w x = μ * w x)
    {z : ℝ} (hz : z ∈ ι₁) (hwz : w z = 0) : d z ≠ 0 := by
  obtain ⟨hm, hp⟩ := boundary_values_of_pinned_eigen t hμ.ne' hodd heig
  obtain ⟨x, hx, hne⟩ := hne
  have hw : ContinuousOn w ι₁ := fun y hy => (hder y hy).continuousWithinAt
  have hpos : 0 < ∫ y in ι₁, w y ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    exact intervalIntegral.integral_pos (by norm_num) (hw.pow 2) (fun _ _ => sq_nonneg _)
      ⟨x, hx, sq_pos_of_ne_zero hne⟩
  exact slope_ne_zero_on_Icc t w hz hμ hpos (slope_integrable_of_deriv t hd hder hm hp hz hwz)
    (squared_slope_identity_of_pinned_eigen t hμ.ne' hd hder hodd heig hz hwz)

end Breakwater

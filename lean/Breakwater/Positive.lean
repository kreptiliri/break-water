module

public import Breakwater.DirichletOperator
import Breakwater.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strict positivity of the logarithmic deformation

Embed the interval in a circle, using stereographic coordinates at the line
endpoint. Up to two one-variable terms, the kernel is a logarithmic series
in a positive semidefinite kernel. Zero energy would force all the polynomial
moments of the image measure to vanish.
-/

public section

open Set Filter Topology MeasureTheory
open scoped Real RealInnerProductSpace Polynomial BoundedContinuousFunction

namespace Breakwater

local notation "μ" => (volume.restrict (Icc (-1 : ℝ) 1))
local notation "H" => Lp ℝ 2 μ
local notation "ν" => (Measure.prod μ μ)

namespace LogPositivity

private noncomputable def c (t : unitInterval) (x : ℝ) : ℝ :=
  if (t : ℝ) = 0 then (1 - x ^ 2) / (1 + x ^ 2) else Real.cos (π * t * x)

private noncomputable def s (t : unitInterval) (x : ℝ) : ℝ :=
  if (t : ℝ) = 0 then 2 * x / (1 + x ^ 2) else Real.sin (π * t * x)

private noncomputable def scale (t : unitInterval) (x : ℝ) : ℝ :=
  if (t : ℝ) = 0 then 1 + x ^ 2 else 2 / (π * t)

private noncomputable def k (t : unitInterval) (p : ℝ × ℝ) : ℝ :=
  (1 + c t p.1 * c t p.2 + s t p.1 * s t p.2) / 2

private theorem continuous_c (t : unitInterval) : Continuous (c t) := by
  unfold c
  by_cases ht : (t : ℝ) = 0
  · simp only [ht, ↓reduceIte]
    exact (by fun_prop : Continuous (fun x : ℝ => 1 - x ^ 2)).div
      (by fun_prop) (fun x => by positivity)
  · simp only [ite_eq_right ht]
    fun_prop

private theorem continuous_s (t : unitInterval) : Continuous (s t) := by
  unfold s
  by_cases ht : (t : ℝ) = 0
  · simp only [ht, ↓reduceIte]
    exact (by fun_prop : Continuous (fun x : ℝ => 2 * x)).div
      (by fun_prop) (fun x => by positivity)
  · simp only [ite_eq_right ht]
    fun_prop

private theorem continuous_scale (t : unitInterval) : Continuous (scale t) := by
  unfold scale
  split <;> fun_prop

private theorem scale_pos (t : unitInterval) (x : ℝ) : 0 < scale t x := by
  unfold scale
  split
  · positivity
  · rename_i ht
    have := lt_of_le_of_ne t.property.1 (Ne.symm ht)
    positivity

private theorem continuous_k (t : unitInterval) : Continuous (k t) := by
  have hc := continuous_c t
  have hs := continuous_s t
  unfold k
  fun_prop

private theorem circle (t : unitInterval) (x : ℝ) : c t x ^ 2 + s t x ^ 2 = 1 := by
  by_cases ht : (t : ℝ) = 0
  · simp only [c, s, ite_eq_left ht]
    field_simp
    ring
  · simp only [c, s, ite_eq_right ht]
    exact Real.cos_sq_add_sin_sq _

private theorem norm_c_le (t : unitInterval) (x : ℝ) : ‖c t x‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith [circle t x, sq_nonneg (s t x)],
    by nlinarith [circle t x, sq_nonneg (s t x)]⟩

private theorem norm_s_le (t : unitInterval) (x : ℝ) : ‖s t x‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by nlinarith [circle t x, sq_nonneg (c t x)],
    by nlinarith [circle t x, sq_nonneg (c t x)]⟩

private theorem s_neg (t : unitInterval) (x : ℝ) : s t (-x) = -s t x := by
  by_cases ht : (t : ℝ) = 0 <;> simp [s, ht, neg_div]

private theorem s_ne_zero_ae (t : unitInterval) : ∀ᵐ x ∂μ, s t x ≠ 0 := by
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo, Measure.ae_ne _ 0] with x hx hx0
  unfold s
  split
  · exact div_ne_zero (mul_ne_zero two_ne_zero hx0) (by positivity)
  · rename_i ht
    have hsin := slope_sin_ne_zero t ht (s := 2 * x) (abs_pos.mpr (mul_ne_zero two_ne_zero hx0))
      (abs_lt.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    rwa [show π * (t : ℝ) * (2 * x) / 2 = π * t * x by ring] at hsin

private theorem k_nonneg (t : unitInterval) (p : ℝ × ℝ) : 0 ≤ k t p := by
  unfold k
  nlinarith only [circle t p.1, circle t p.2,
    sq_nonneg (c t p.1 + c t p.2), sq_nonneg (s t p.1 + s t p.2)]

private theorem k_le_one (t : unitInterval) (p : ℝ × ℝ) : k t p ≤ 1 := by
  unfold k
  nlinarith only [circle t p.1, circle t p.2,
    sq_nonneg (c t p.1 - c t p.2), sq_nonneg (s t p.1 - s t p.2)]

/-- The periodic chord and the stereographic chord have the same factorization. -/
private theorem chord_identity (t : unitInterval) (x y : ℝ) :
    1 - k t (x, y) = logChord t (x - y) ^ 2 / (scale t x * scale t y) := by
  rcases t.property.1.eq_or_lt with ht | ht
  · have ht0 : t = 0 := Subtype.ext ht.symm
    subst t
    simp only [k, c, s, scale, Set.Icc.coe_zero, ↓reduceIte, logChord_zero, sq_abs]
    field_simp
    ring
  · have hcos := Real.cos_two_mul_eq_one_sub (π * (t : ℝ) * (x - y) / 2)
    rw [show 2 * (π * (t : ℝ) * (x - y) / 2) = π * t * x - π * t * y by ring,
      Real.cos_sub] at hcos
    simp only [k, c, s, scale, ite_eq_right ht.ne', logChord_of_pos ht, sq_abs]
    rw [mul_pow, ← sq (2 / (π * (t : ℝ))), mul_div_cancel_left₀ _ (by positivity)]
    linarith only [hcos]

private noncomputable def radius (t : unitInterval) (y : ℝ) : ℝ :=
  if (t : ℝ) = 0 then √((1 - y) / (1 + max y 0)) else Real.arccos y / (π * t)

private theorem continuous_radius (t : unitInterval) : Continuous (radius t) := by
  unfold radius
  by_cases ht : (t : ℝ) = 0
  · simp only [ite_eq_left ht]
    apply Continuous.sqrt
    exact (by fun_prop : Continuous (fun y : ℝ => 1 - y)).div
      (by fun_prop) (fun y => by positivity)
  · simp only [ite_eq_right ht]
    exact Real.continuous_arccos.div_const _

private theorem radius_c (t : unitInterval) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    radius t (c t x) = |x| := by
  have hx' : |x| ≤ 1 := abs_le.mpr hx
  rcases t.property.1.eq_or_lt with ht | ht
  · have hsq : x ^ 2 ≤ 1 := by simpa using sq_le_sq.mpr (by simpa : |x| ≤ |(1 : ℝ)|)
    have hnn : 0 ≤ (1 - x ^ 2) / (1 + x ^ 2) := div_nonneg (sub_nonneg.mpr hsq) (by positivity)
    simp only [radius, c, ite_eq_left ht.symm, max_eq_left hnn]
    rw [← Real.sqrt_sq_eq_abs x]
    congr 1
    rw [div_eq_iff (by positivity)]
    field_simp
    ring
  · have hπ : 0 < π * (t : ℝ) := mul_pos Real.pi_pos ht
    have hangle : π * (t : ℝ) * |x| ≤ π :=
      (mul_le_of_le_one_right hπ.le hx').trans (mul_le_of_le_one_right Real.pi_pos.le t.property.2)
    have he : Real.cos (π * t * x) = Real.cos (π * t * |x|) := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]
    simp only [radius, c, ite_eq_right ht.ne', he]
    rw [Real.arccos_cos (mul_nonneg hπ.le (abs_nonneg _)) hangle, mul_div_cancel_left₀ _ hπ.ne']

/-- The quadratic form of a pointwise power of the circle kernel. -/
private noncomputable def B (t : unitInterval) (n : ℕ) (g : ℝ → ℝ) : ℝ :=
  ∫ p : ℝ × ℝ, k t p ^ n * (g p.1 * g p.2) ∂ν

private theorem B_zero (t : unitInterval) (g : ℝ → ℝ) :
    B t 0 g = (∫ x, g x ∂μ) ^ 2 := by
  simp only [B, pow_zero, one_mul, integral_prod_mul, sq]

private theorem int_c (t : unitInterval) {g : ℝ → ℝ} (hg : Integrable g μ) :
    Integrable (fun x => c t x * g x) μ :=
  hg.bdd_mul (continuous_c t).aestronglyMeasurable (Eventually.of_forall (norm_c_le t))

private theorem int_s (t : unitInterval) {g : ℝ → ℝ} (hg : Integrable g μ) :
    Integrable (fun x => s t x * g x) μ :=
  hg.bdd_mul (continuous_s t).aestronglyMeasurable (Eventually.of_forall (norm_s_le t))

private theorem B_integrable (t : unitInterval) (n : ℕ) {g : ℝ → ℝ} (hg : Integrable g μ) :
    Integrable (fun p : ℝ × ℝ => k t p ^ n * (g p.1 * g p.2)) ν := by
  refine (hg.mul_prod hg).bdd_mul ((continuous_k t).pow n).aestronglyMeasurable
    (c := 1) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (k_nonneg t p) n)]
  exact pow_le_one₀ (k_nonneg t p) (k_le_one t p)

/-- Each additional factor splits into three squares of the preceding degree. -/
private theorem B_succ (t : unitInterval) (n : ℕ) {g : ℝ → ℝ} (hg : Integrable g μ) :
    2 * B t (n + 1) g = B t n g + B t n (fun x => c t x * g x) +
        B t n (fun x => s t x * g x) := by
  have h₁ := B_integrable t n hg
  have h₂ := B_integrable t n (int_c t hg)
  have h₃ := B_integrable t n (int_s t hg)
  unfold B
  rw [← integral_const_mul, ← integral_add h₁ h₂, ← integral_add (h₁.fun_add h₂) h₃]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only [pow_succ, k]
  ring

private theorem B_nonneg (t : unitInterval) (n : ℕ) {g : ℝ → ℝ} (hg : Integrable g μ) :
    0 ≤ B t n g := by
  induction n generalizing g with
  | zero => rw [B_zero]; exact sq_nonneg _
  | succ n ih =>
    linarith only [B_succ t n hg, ih hg, ih (int_c t hg), ih (int_s t hg)]

private def Null (t : unitInterval) (g : ℝ → ℝ) := ∀ n, B t n g = 0

private theorem null_mul (t : unitInterval) {g : ℝ → ℝ} (hg : Integrable g μ)
    (h : Null t g) : Null t (fun x => c t x * g x) ∧ Null t (fun x => s t x * g x) := by
  have aux (n : ℕ) := B_succ t n hg
  constructor <;> intro n <;>
    linarith only [aux n, h (n + 1), h n, B_nonneg t n (int_c t hg),
      B_nonneg t n (int_s t hg)]

private theorem moment_zero (t : unitInterval) (n : ℕ) {g : ℝ → ℝ} (hg : Integrable g μ)
    (h : Null t g) : (∫ x, c t x ^ n * g x ∂μ) = 0 := by
  induction n generalizing g with
  | zero =>
    have hz := h 0
    rw [B_zero] at hz
    simpa only [pow_zero, one_mul] using sq_eq_zero_iff.mp hz
  | succ n ih =>
    simp_rw [pow_succ, mul_assoc]
    exact ih (int_c t hg) (null_mul t hg h).1

private noncomputable def total (t : unitInterval) (p : ℝ × ℝ) : ℝ :=
  2 * π * logKernel t (p.1 - p.2) + Real.log (scale t p.1) + Real.log (scale t p.2)

private noncomputable def term (t : unitInterval) (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  k t p ^ (n + 1) / (n + 1 : ℝ)

private theorem term_nonneg (t : unitInterval) (n : ℕ) (p : ℝ × ℝ) : 0 ≤ term t n p :=
  div_nonneg (pow_nonneg (k_nonneg t p) _) (by positivity)

/-- Poles, including the two endpoint joins for the full circle, form a null set. -/
private theorem series_ae (t : unitInterval) :
    ∀ᵐ p ∂ν, HasSum (fun n => term t n p) (total t p) := by
  filter_upwards [ae_logKernel_regular] with ⟨x, y⟩ hp
  have hd : 0 < logChord t (x - y) := logChord_pos t hp.1 hp.2
  have hx := scale_pos t x
  have hy := scale_pos t y
  have hk : |k t (x, y)| < 1 := by
    rw [abs_of_nonneg (k_nonneg _ _), ← sub_pos, chord_identity]
    positivity
  have he : -Real.log (1 - k t (x, y)) = total t (x, y) := by
    rw [chord_identity, Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_mul hx.ne' hy.ne']
    simp only [total, logKernel, Nat.cast_ofNat]
    field_simp
    ring
  rw [← he]
  exact Real.hasSum_pow_div_log_of_abs_lt_one hk

private theorem prod_memLp (f : H) : MemLp (fun p : ℝ × ℝ => f p.1 * f p.2) 2 ν := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => f p.1 * f p.2) ν :=
    (Lp.aestronglyMeasurable f).comp_fst.mul (Lp.aestronglyMeasurable f).comp_snd
  rw [memLp_two_iff_integrable_sq hm]
  simp_rw [mul_pow]
  exact (Lp.memLp f).integrable_sq.mul_prod (Lp.memLp f).integrable_sq

private theorem scale_integrable (t : unitInterval) (f : H) :
    Integrable (fun x => Real.log (scale t x) * f x) μ := by
  have hc : Continuous (fun x => Real.log (scale t x)) :=
    (continuous_scale t).log (fun x => (scale_pos t x).ne')
  exact IntegrableOn.continuousOn_mul hc.continuousOn
    ((Lp.memLp f).integrable (by norm_num)) isCompact_Icc

/-- The two one-variable corrections do not contribute on the mean-zero space. -/
private theorem total_integral (t : unitInterval) (f : H) (hmean : (∫ x, f x ∂μ) = 0) :
    Integrable (fun p : ℝ × ℝ => total t p * (f p.1 * f p.2)) ν ∧
    (∫ p : ℝ × ℝ, total t p * (f p.1 * f p.2) ∂ν) = 2 * π * ⟪logOperator t f, f⟫ := by
  have hf : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
  have h₁ : Integrable (fun p : ℝ × ℝ =>
      2 * π * (logKernel t (p.1 - p.2) * (f p.1 * f p.2))) ν :=
    ((logKernel_memLp_square t).integrable_mul (prod_memLp f)).const_mul (2 * π)
  have h₂ := (scale_integrable t f).mul_prod hf
  have h₃ := hf.mul_prod (scale_integrable t f)
  have he : (fun p : ℝ × ℝ => total t p * (f p.1 * f p.2)) =
      (fun p => 2 * π * (logKernel t (p.1 - p.2) * (f p.1 * f p.2)) +
        (Real.log (scale t p.1) * f p.1) * f p.2 +
        f p.1 * (Real.log (scale t p.2) * f p.2)) := by
    funext p
    unfold total
    ring
  rw [he]
  refine ⟨(h₁.fun_add h₂).fun_add h₃, ?_⟩
  rw [integral_add (h₁.fun_add h₂) h₃, integral_add h₁ h₂, integral_const_mul,
    integral_prod_mul (fun x => Real.log (scale t x) * f x) f,
    integral_prod_mul f (fun x => Real.log (scale t x) * f x), hmean,
    mul_zero, zero_mul, add_zero, add_zero, logOperator_inner]

/-- The integral of the sum of the absolute values is finite by Cauchy-Schwarz. -/
private theorem energy_series (t : unitInterval) (f : H) (hmean : (∫ x, f x ∂μ) = 0) :
    HasSum (fun n : ℕ => B t (n + 1) f / (n + 1 : ℝ)) (2 * π * ⟪logOperator t f, f⟫) := by
  obtain ⟨hi, he⟩ := total_integral t f hmean
  let F := fun n (p : ℝ × ℝ) => term t n p * (f p.1 * f p.2)
  have heq (n : ℕ) : F n =
      fun p : ℝ × ℝ => (k t p ^ (n + 1) * (f p.1 * f p.2)) / (n + 1 : ℝ) := by
    funext p
    exact div_mul_eq_mul_div _ _ _
  have hF : (fun n => ∫ p, F n p ∂ν) = (fun n : ℕ => B t (n + 1) f / (n + 1 : ℝ)) := by
    funext n
    rw [heq, integral_div]
    rfl
  rw [← hF, ← he]
  refine hasSum_integral_of_dominated_convergence (F := F)
    (fun n p => term t n p * ‖f p.1 * f p.2‖) ?_ ?_ ?_ ?_ ?_
  · intro n
    rw [heq]
    exact ((B_integrable t (n + 1) ((Lp.memLp f).integrable (by norm_num))).div_const
      (n + 1 : ℝ)).aestronglyMeasurable
  · intro n
    refine Eventually.of_forall fun p => ?_
    unfold F
    rw [norm_mul, Real.norm_eq_abs (term t n p),
      abs_of_nonneg (term_nonneg t n p)]
  · filter_upwards [series_ae t] with p hp
    exact (hp.mul_right ‖f p.1 * f p.2‖).summable
  · refine hi.norm.congr ?_
    filter_upwards [series_ae t] with p hp
    have hnn : 0 ≤ total t p := hp.nonneg (fun n => term_nonneg t n p)
    rw [norm_mul, Real.norm_eq_abs (total t p), abs_of_nonneg hnn]
    exact (hp.mul_right ‖f p.1 * f p.2‖).tsum_eq.symm
  · filter_upwards [series_ae t] with p hp
    exact hp.mul_right (f p.1 * f p.2)

private theorem null_of_nonpos (t : unitInterval) (f : H) (hmean : (∫ x, f x ∂μ) = 0)
    (h : ⟪logOperator t f, f⟫ ≤ 0) : Null t f := by
  have hf : Integrable f μ := (Lp.memLp f).integrable (by norm_num)
  have hsum := energy_series t f hmean
  intro n
  cases n with
  | zero => rw [B_zero, hmean, sq, mul_zero]
  | succ n =>
    have hterm := le_hasSum hsum n
      (fun j _ => div_nonneg (B_nonneg t (j + 1) hf) (by positivity))
    have hn : B t (n + 1) f / (n + 1 : ℝ) ≤ 0 :=
      hterm.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h)
    rw [div_le_iff₀ (by positivity), zero_mul] at hn
    exact le_antisymm hn (B_nonneg t _ hf)

private theorem int_cont {g h : ℝ → ℝ} (hg : Integrable g μ) (hh : Continuous h) :
    Integrable (fun x => h x * g x) μ :=
  IntegrableOn.continuousOn_mul hh.continuousOn hg isCompact_Icc

private theorem polynomial_zero (t : unitInterval) {g : ℝ → ℝ} (hg : Integrable g μ)
    (h : Null t g) (P : ℝ[X]) : (∫ x, P.eval (c t x) * g x ∂μ) = 0 := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp_rw [Polynomial.eval_add, add_mul]
    erw [integral_add (int_cont hg (P.continuous.comp (continuous_c t)))
      (int_cont hg (Q.continuous.comp (continuous_c t))), hP, hQ, add_zero]
  | monomial n a =>
    simp_rw [Polynomial.eval_monomial, mul_assoc]
    rw [integral_const_mul, moment_zero t n hg h, mul_zero]

/-- Uniform polynomial approximation detects every continuous function of the cosine. -/
private theorem continuous_zero (t : unitInterval) {g : ℝ → ℝ} (hg : Integrable g μ)
    (h : Null t g) {u : ℝ → ℝ} (hu : Continuous u) :
    (∫ x, u (c t x) * g x ∂μ) = 0 := by
  have ht : Tendsto (fun ε : ℝ => ε * ∫ x, ‖g x‖ ∂μ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0))).mul_const
      (∫ x, ‖g x‖ ∂μ)
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 u hu.continuousOn ε hε
  have hI : (∫ x, (u (c t x) - P.eval (c t x)) * g x ∂μ) = ∫ x, u (c t x) * g x ∂μ := by
    simp_rw [sub_mul]
    erw [integral_sub (int_cont hg (hu.comp (continuous_c t)))
      (int_cont hg (P.continuous.comp (continuous_c t))), polynomial_zero t hg h, sub_zero]
    rfl
  rw [← hI, ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hg.norm.const_mul ε)
  refine Eventually.of_forall fun x => ?_
  have hx : c t x ∈ Icc (-1 : ℝ) 1 := abs_le.mp (by simpa using norm_c_le t x)
  rw [norm_mul, Real.norm_eq_abs (u _ - _), abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hP _ hx).le (norm_nonneg _)

/-- Inverting the cosine recovers the absolute value, so the moments detect
every symmetrized continuous test function, including at the line endpoint. -/
private theorem symmetric_zero (t : unitInterval) {g : ℝ → ℝ} (hg : Integrable g μ)
    (h : Null t g) {u : ℝ → ℝ} (hu : Continuous u) :
    (∫ x, (u x + u (-x)) * g x ∂μ) = 0 := by
  have hr : Continuous (fun y => u (radius t y) + u (-radius t y)) :=
    (hu.comp (continuous_radius t)).add (hu.comp (continuous_radius t).neg)
  refine (integral_congr_ae ?_).trans (continuous_zero t hg h hr)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [radius_c t hx]
  rcases le_total 0 x with hz | hz
  · rw [abs_of_nonneg hz]
  · rw [abs_of_nonpos hz, neg_neg, add_comm]

/-- Test both `g` and `s g` against symmetric functions. The oddness of `s`
cancels the reflected terms and gives unrestricted continuous tests for `s g`. -/
private theorem test_zero (t : unitInterval) {g : ℝ → ℝ} (hg : Integrable g μ)
    (h : Null t g) {u : ℝ → ℝ} (hu : Continuous u) :
    (∫ x, u x * (s t x * g x) ∂μ) = 0 := by
  have hus : Continuous (fun x => u x * s t x) := hu.mul (continuous_s t)
  have h₁ := symmetric_zero t (int_s t hg) (null_mul t hg h).2 hu
  have h₂ := symmetric_zero t hg h hus
  have hi₁ : Integrable (fun x => (u x + u (-x)) * (s t x * g x)) μ :=
    int_cont (int_s t hg) (hu.add (hu.comp continuous_neg))
  have hi₂ : Integrable (fun x => (u x * s t x + u (-x) * s t (-x)) * g x) μ :=
    int_cont hg (hus.add (hus.comp continuous_neg))
  have he : 2 * (∫ x, u x * (s t x * g x) ∂μ) = 0 := by
    rw [← integral_const_mul, ← show (∫ x, (u x + u (-x)) * (s t x * g x) ∂μ) +
      (∫ x, (u x * s t x + u (-x) * s t (-x)) * g x ∂μ) = 0 by rw [h₁, h₂, add_zero],
      ← integral_add hi₁ hi₂]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [s_neg]
    ring
  exact (mul_eq_zero.mp he).resolve_left two_ne_zero

/-- A square-integrable function orthogonal to all bounded continuous
functions vanishes almost everywhere. -/
private theorem zero_of_test {g : ℝ → ℝ} (hg : MemLp g 2 μ)
    (h : ∀ u : ℝ →ᵇ ℝ, (∫ x, u x * g x ∂μ) = 0) : g =ᵐ[μ] 0 := by
  let v : H := hg.toLp g
  have hv : ⇑v =ᵐ[μ] g := hg.coeFn_toLp
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ
    (p := 2) (by norm_num)
  have hz : ⟪v, v⟫ = 0 := by
    refine hd.induction_on (p := fun y : H => ⟪y, v⟫ = 0) v
      (isClosed_eq (continuous_id.inner continuous_const) continuous_const) ?_
    intro u
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).trans (h u)
    filter_upwards [BoundedContinuousFunction.coeFn_toLp 2 μ ℝ u, hv] with x hx hx'
    simp only [Real.inner_apply, hx, hx']
  rw [inner_self_eq_zero.mp hz] at hv
  exact hv.symm.trans (Lp.coeFn_zero ℝ 2 μ)

private theorem null_eq_zero (t : unitInterval) (f : H) (h : Null t f) : f = 0 := by
  have hs : MemLp (fun x => s t x * f x) 2 μ := by
    refine (Lp.memLp f).of_le ((continuous_s t).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f)) (Eventually.of_forall fun x => ?_)
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_s_le t x)
  have hz := zero_of_test hs (fun u => test_zero t ((Lp.memLp f).integrable (by norm_num))
    h u.continuous)
  apply Lp.ext
  refine EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 μ).symm
  filter_upwards [hz, s_ne_zero_ae t] with x hx hsx
  exact (mul_eq_zero.mp hx).resolve_left hsx

end LogPositivity

/-- Strict positivity on mean-zero L², without a parity restriction. This
holds on the whole path, including the line and the full-period endpoints. -/
theorem logOperator_strictlyPositive (t : unitInterval) (f : H)
    (hmean : (∫ x, f x ∂μ) = 0) (hf : f ≠ 0) : 0 < ⟪logOperator t f, f⟫ := by
  by_contra! he
  exact hf (LogPositivity.null_eq_zero t f (LogPositivity.null_of_nonpos t f hmean he))

/-- The compressed logarithmic operator is strictly positive in the Dirichlet norm. -/
theorem dirichletOperator_strictlyPositive (t : unitInterval) (w : Dirichlet) (hw : w ≠ 0) :
    0 < ⟪dirichletOperator t w, w⟫ := by
  rw [dirichletOperator_inner]
  refine logOperator_strictlyPositive t _ (dirichletInclusion_integral w) ?_
  exact fun h => hw (Subtype.ext h)

end Breakwater

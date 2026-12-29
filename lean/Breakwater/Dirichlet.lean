module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Odd pinned functions in derivative coordinates

The energy norm is the L² norm of the derivative. Reflection invariance and zero
integral cut out a closed subspace of L². Integrating a vector up to a point gives
a continuous linear functional on this space. These functionals vary
continuously in the dual norm, determine the derivative, and realize the
odd sine modes without any spectral assumptions.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter Topology
open scoped Real InnerProductSpace ENNReal

namespace Breakwater

local notation "μD" => (volume.restrict (Icc (-1 : ℝ) 1))
local notation "HD" => Lp ℝ 2 μD

theorem dirichlet_neg_preserving : MeasurePreserving (fun x : ℝ => -x) μD μD := by
  have h : MeasurePreserving (fun x : ℝ => -x) volume volume := by
    refine ⟨measurable_neg, ?_⟩
    simpa using Real.map_volume_mul_left (a := -1) (by norm_num)
  have hpre : (fun x : ℝ => -x) ⁻¹' Icc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := by
    ext x
    simp only [mem_preimage, mem_Icc]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  simpa only [hpre] using h.restrict_preimage (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))

/-- Reflection of the derivative in the origin. -/
def dirichletReflect : HD →L[ℝ] HD :=
  (Lp.compMeasurePreservingₗᵢ ℝ _ dirichlet_neg_preserving).toContinuousLinearMap

theorem dirichletReflect_ae (v : HD) :
    ⇑(dirichletReflect v) =ᵐ[μD] fun x => v (-x) :=
  Lp.coeFn_compMeasurePreserving v dirichlet_neg_preserving

/-- Integral of a derivative over an arbitrary measurable part of the interval. -/
def dirichletMoment {s : Set ℝ} (hs : MeasurableSet s) : HD →L[ℝ] ℝ :=
  innerSL ℝ (indicatorConstLp 2 hs (measure_ne_top μD s) (1 : ℝ))

theorem dirichletMoment_apply {s : Set ℝ} (hs : MeasurableSet s) (v : HD) :
    dirichletMoment hs v = ∫ x in s, v x ∂μD :=
  L2.inner_indicatorConstLp_one hs (measure_ne_top μD s) v

theorem dirichletMoment_norm_sq {s : Set ℝ} (hs : MeasurableSet s) :
    ‖dirichletMoment hs‖ ^ 2 = (μD).real s := by
  rw [dirichletMoment, innerSL_apply_norm, ← real_inner_self_eq_norm_sq,
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_self]

/-- Even derivatives with zero integral over the full interval. -/
def dirichletSpace : Submodule ℝ HD :=
  (dirichletReflect.eqLocus (ContinuousLinearMap.id ℝ HD)) ⊓
    (dirichletMoment MeasurableSet.univ).ker

theorem isClosed_dirichletSpace : IsClosed (dirichletSpace : Set HD) :=
  (dirichletReflect.isClosed_eqLocus (ContinuousLinearMap.id ℝ HD)).inter
    (dirichletMoment MeasurableSet.univ).isClosed_ker

theorem mem_dirichletSpace_iff (v : HD) :
    v ∈ dirichletSpace ↔ (∀ᵐ x ∂μD, v (-x) = v x) ∧ (∫ x, v x ∂μD) = 0 := by
  change dirichletReflect v = v ∧ dirichletMoment MeasurableSet.univ v = 0 ↔ _
  rw [dirichletMoment_apply, setIntegral_univ]
  refine and_congr_left' ⟨fun he => ?_, fun he => Lp.ext ((dirichletReflect_ae v).trans he)⟩
  have h := dirichletReflect_ae v
  rw [he] at h
  exact h.symm

/-- The real Dirichlet Hilbert space, represented by derivatives. -/
abbrev Dirichlet := ↥dirichletSpace

instance : CompleteSpace Dirichlet := isClosed_dirichletSpace.completeSpace_coe

/-- The isometric inclusion sends a Dirichlet vector to its L² derivative. -/
def dirichletInclusion : Dirichlet →L[ℝ] HD := dirichletSpace.subtypeL

theorem dirichletInclusion_even (w : Dirichlet) :
    ∀ᵐ x ∂μD, dirichletInclusion w (-x) = dirichletInclusion w x :=
  ((mem_dirichletSpace_iff w.1).mp w.2).1

theorem dirichletInclusion_integral (w : Dirichlet) :
    (∫ x, dirichletInclusion w x ∂μD) = 0 :=
  ((mem_dirichletSpace_iff w.1).mp w.2).2

@[simp] theorem dirichletInclusion_norm (w : Dirichlet) : ‖dirichletInclusion w‖ = ‖w‖ := rfl

/-- The orthogonal projection onto even, mean-zero derivatives. -/
def dirichletProjection : HD →L[ℝ] Dirichlet := dirichletSpace.orthogonalProjectionOnto

theorem dirichletProjection_inner (v : HD) (w : Dirichlet) :
    ⟪dirichletProjection v, w⟫_ℝ = ⟪v, dirichletInclusion w⟫_ℝ :=
  Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right w v

@[simp] theorem dirichletProjection_inclusion (w : Dirichlet) :
    dirichletProjection (dirichletInclusion w) = w :=
  dirichletSpace.orthogonalProjectionOnto_mem_subspace_eq_self w

/-- On even inputs, compressing to the Dirichlet subspace simply subtracts
the mean on the interval of length two. -/
theorem dirichletProjection_ae_of_even (v : HD) (he : ∀ᵐ x ∂μD, v (-x) = v x) :
    ⇑(dirichletInclusion (dirichletProjection v)) =ᵐ[μD]
      fun x => v x - (∫ y, v y ∂μD) / 2 := by
  let c := (∫ y, v y ∂μD) / 2
  let p := v - Lp.const 2 μD c
  have hp : ⇑p =ᵐ[μD] fun x => v x - c := by
    filter_upwards [Lp.coeFn_sub v (Lp.const 2 μD c), Lp.coeFn_const 2 μD c] with x hx h
    exact hx.trans (congrArg (v x - ·) h)
  have hmem : p ∈ dirichletSpace := by
    rw [mem_dirichletSpace_iff]
    constructor
    · filter_upwards [hp, dirichlet_neg_preserving.quasiMeasurePreserving.ae_eq_comp hp, he]
        with x hx hn heven
      exact hn.trans ((congrArg (· - c) heven).trans hx.symm)
    · rw [integral_congr_ae hp, integral_sub ((Lp.memLp v).integrable (by norm_num))
        (integrable_const c), integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc,
        smul_eq_mul]
      norm_num [c]
      ring
  have hproj : dirichletProjection v = (⟨p, hmem⟩ : Dirichlet) := by
    apply ext_inner_right ℝ
    intro w
    rw [dirichletProjection_inner]
    change _ = ⟪v - Lp.const 2 μD c, dirichletInclusion w⟫_ℝ
    rw [inner_sub_left, ← indicatorConstLp_univ,
      L2.inner_indicatorConstLp_eq_inner_setIntegral, setIntegral_univ,
      dirichletInclusion_integral, inner_zero_right, sub_zero]
  rw [hproj]
  exact hp

/-- Recover the pinned primitive. The fixed left endpoint makes this definition
independent of the representative and constant outside the interval. -/
def dirichletEval (x : ℝ) : Dirichlet →L[ℝ] ℝ :=
  (dirichletMoment (measurableSet_Iic (a := x))).comp dirichletInclusion

theorem dirichletEval_eq_setIntegral (x : ℝ) (w : Dirichlet) :
    dirichletEval x w = ∫ y in Iic x, dirichletInclusion w y ∂μD :=
  dirichletMoment_apply _ _

theorem dirichletInclusion_integrable (w : Dirichlet) : Integrable (dirichletInclusion w) μD :=
  (Lp.memLp _).integrable (by norm_num)

/-- Reflection exchanges the two halves cut at a point. The integral over
the complementary half is the negative of the original one. -/
theorem dirichletEval_odd_all (w : Dirichlet) (x : ℝ) :
    dirichletEval (-x) w = -dirichletEval x w := by
  have he : MeasurableEmbedding (fun y : ℝ => -y) :=
    (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
  have hp : (fun y : ℝ => -y) ⁻¹' Iic (-x) = Ici x := by
    ext y
    simp
  rw [dirichletEval_eq_setIntegral, dirichletEval_eq_setIntegral,
    ← dirichlet_neg_preserving.setIntegral_preimage_emb he, hp,
    integral_congr_ae (ae_restrict_of_ae (dirichletInclusion_even w)),
    integral_Ici_eq_integral_Ioi, ← compl_Iic,
    setIntegral_compl measurableSet_Iic (dirichletInclusion_integrable w),
    dirichletInclusion_integral, zero_sub]

theorem dirichletEval_odd (w : Dirichlet) (x : ℝ) (_hx : x ∈ Icc (-1 : ℝ) 1) :
    dirichletEval (-x) w = -dirichletEval x w :=
  dirichletEval_odd_all w x

@[simp] theorem dirichletEval_zero (w : Dirichlet) : dirichletEval 0 w = 0 := by
  have h := dirichletEval_odd_all w 0
  rw [neg_zero] at h
  linarith

theorem dirichletEval_eq_zero_of_one_le (w : Dirichlet) {x : ℝ} (hx : 1 ≤ x) :
    dirichletEval x w = 0 := by
  have h : Icc (-1 : ℝ) 1 ⊆ Iic x := fun _ hy => hy.2.trans hx
  rw [dirichletEval_eq_setIntegral, Measure.restrict_restrict measurableSet_Iic,
    inter_eq_self_of_subset_right h, dirichletInclusion_integral]

@[simp] theorem dirichletEval_pinned (w : Dirichlet) : dirichletEval 1 w = 0 :=
  dirichletEval_eq_zero_of_one_le w le_rfl

theorem dirichletEval_eq_zero_of_le_neg_one (w : Dirichlet) {x : ℝ} (hx : x ≤ -1) :
    dirichletEval x w = 0 := by
  have h := dirichletEval_odd_all w x
  rw [dirichletEval_eq_zero_of_one_le w (by linarith : 1 ≤ -x)] at h
  exact neg_eq_zero.mp h.symm

/-- The evaluation difference is an integral against restricted volume, even
when one of the endpoints is outside the interval. -/
theorem dirichletEval_sub (x y : ℝ) (w : Dirichlet) :
    dirichletEval y w - dirichletEval x w = ∫ z in x..y, dirichletInclusion w z ∂μD := by
  rw [dirichletEval_eq_setIntegral, dirichletEval_eq_setIntegral]
  exact intervalIntegral.integral_Iic_sub_Iic (dirichletInclusion_integrable w).integrableOn
    (dirichletInclusion_integrable w).integrableOn

theorem dirichletEval_sub_eq (x y : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1)
    (hy : y ∈ Icc (-1 : ℝ) 1) (w : Dirichlet) :
    dirichletEval y w - dirichletEval x w = ∫ z in x..y, dirichletInclusion w z := by
  rw [dirichletEval_sub]
  rcases le_total x y with h | h
  · rw [intervalIntegral.integral_of_le h, intervalIntegral.integral_of_le h,
      Measure.restrict_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc hx.1 hy.2))]
  · rw [intervalIntegral.integral_of_ge h, intervalIntegral.integral_of_ge h,
      Measure.restrict_restrict_of_subset (Ioc_subset_Icc_self.trans (Icc_subset_Icc hy.1 hx.2))]

/-- Recover the primitive by ordinary integration from the zero at the origin. -/
theorem dirichletEval_eq (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) (w : Dirichlet) :
    dirichletEval x w = ∫ y in (0 : ℝ)..x, dirichletInclusion w y := by
  simpa only [dirichletEval_zero, sub_zero] using
    dirichletEval_sub_eq 0 x (by norm_num) hx w

private theorem dirichletEval_norm_sq_of_le {x y : ℝ} (hxy : x ≤ y) :
    ‖dirichletEval y - dirichletEval x‖ ^ 2 ≤ y - x := by
  have h : ‖dirichletEval y - dirichletEval x‖ ≤
      ‖dirichletMoment (measurableSet_Ioc (a := x) (b := y))‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) ?_
    intro w
    rw [sub_apply, dirichletEval_sub, intervalIntegral.integral_of_le hxy,
      ← dirichletMoment_apply measurableSet_Ioc]
    exact (dirichletMoment _).le_opNorm (dirichletInclusion w)
  refine (pow_le_pow_left₀ (norm_nonneg (dirichletEval y - dirichletEval x)) h 2).trans ?_
  rw [dirichletMoment_norm_sq, measureReal_restrict_apply measurableSet_Ioc,
    ← Real.volume_real_Ioc_of_le hxy]
  exact measureReal_mono inter_subset_left (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

/-- Cauchy–Schwarz gives a global one-half Hölder bound in the dual norm. -/
theorem dirichletEval_norm_sub_sq_le (x y : ℝ) :
    ‖dirichletEval x - dirichletEval y‖ ^ 2 ≤ |x - y| := by
  rcases le_total y x with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact dirichletEval_norm_sq_of_le h
  · rw [norm_sub_rev (dirichletEval x) (dirichletEval y), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact dirichletEval_norm_sq_of_le h

theorem continuous_dirichletEval : Continuous dirichletEval := by
  apply (Metric.continuous_iff (f := dirichletEval)).mpr
  intro x ε hε
  refine ⟨ε ^ 2, sq_pos_of_pos hε, fun y hy => ?_⟩
  rw [dist_eq_norm (dirichletEval y) (dirichletEval x),
    ← sq_lt_sq₀ (norm_nonneg (dirichletEval y - dirichletEval x)) hε.le]
  exact (dirichletEval_norm_sub_sq_le y x).trans_lt (by rwa [Real.dist_eq] at hy)

theorem continuousOn_dirichletEval : ContinuousOn dirichletEval (Icc (-1 : ℝ) 1) :=
  continuous_dirichletEval.continuousOn

/-- The primitive determines its derivative. The lower half-lines form a
generating π-system, so vanishing there extends to every Borel set. -/
theorem dirichletEval_separates (w : Dirichlet) (hw : w ≠ 0) :
    ∃ x ∈ Ioo (-1 : ℝ) 1, dirichletEval x w ≠ 0 := by
  by_contra! h
  have hz (x : ℝ) : dirichletEval x w = 0 := by
    rcases le_or_gt x (-1) with hx | hx
    · exact dirichletEval_eq_zero_of_le_neg_one w hx
    rcases le_or_gt 1 x with hy | hy
    · exact dirichletEval_eq_zero_of_one_le w hy
    exact h x ⟨hx, hy⟩
  apply hw
  apply Subtype.ext
  change dirichletInclusion w = 0
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hi := dirichletInclusion_integrable w
  apply hi.ae_eq_zero_of_forall_setIntegral_eq_zero
  intro s hs hfin
  clear hfin
  have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom (range Iic) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)
  induction s, hs using MeasurableSpace.induction_on_inter hgen isPiSystem_Iic with
  | empty => simp
  | basic t ht =>
    obtain ⟨x, rfl⟩ := ht
    exact (dirichletEval_eq_setIntegral x w).symm.trans (hz x)
  | compl t ht ih =>
    rw [setIntegral_compl ht hi, dirichletInclusion_integral, ih, sub_zero]
  | iUnion f hd hm ih =>
    rw [integral_iUnion hm hd hi.integrableOn]
    simp_rw [ih, tsum_zero]

/-- Replace the representative of the derivative under the integral. -/
theorem dirichletEval_eq_of_ae (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) (w : Dirichlet)
    {f : ℝ → ℝ} (hf : ⇑(dirichletInclusion w) =ᵐ[μD] f) :
    dirichletEval x w = ∫ y in (0 : ℝ)..x, f y := by
  rw [dirichletEval_eq x hx]
  exact intervalIntegral.integral_congr_ae_restrict
    (ae_restrict_of_ae_restrict_of_subset
      (uIoc_subset_uIcc.trans (uIcc_subset_Icc (by norm_num) hx)) hf)

/-- Extension of a Dirichlet derivative by zero recovers all increments,
including across one or both ends of the interval. -/
theorem dirichletEval_global_increment (w : Dirichlet) (a b : ℝ) :
    dirichletEval b w - dirichletEval a w =
      ∫ x in a..b, (Icc (-1 : ℝ) 1).indicator (dirichletInclusion w) x := by
  rw [dirichletEval_sub]
  simp only [intervalIntegral, setIntegral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Ioc]

/-- An odd primitive of a square-integrable function, supported on the
closed interval, has a representative in the Dirichlet space. The input
function need not have an even representative or any prescribed mean. -/
theorem exists_dirichlet_of_primitive {f g : ℝ → ℝ}
    (ho : ∀ x, f (-x) = -f x) (hs : ∀ x ∉ Icc (-1 : ℝ) 1, f x = 0)
    (hg : MemLp g 2 volume) (hfg : ∀ a b, f b - f a = ∫ x in a..b, g x) :
    ∃ w : Dirichlet, (fun x => dirichletEval x w) = f := by
  have h0 : f 0 = 0 := by
    have hz := ho 0
    rw [neg_zero] at hz
    linarith
  have hi (a b : ℝ) : IntervalIntegrable g volume a b :=
    ((hg.locallyIntegrable (by norm_num)).integrableOn_isCompact isCompact_uIcc).intervalIntegrable
  have hc : Continuous f := by
    have he : f = fun x => ∫ y in (0 : ℝ)..x, g y := by
      funext x
      simpa only [h0, sub_zero] using hfg 0 x
    rw [he]
    exact intervalIntegral.continuous_primitive hi 0
  have h1 : f 1 = 0 := by
    have hz : Ioi (1 : ℝ) ⊆ {x | f x = 0} := fun x hx => hs x (fun h => hx.not_ge h.2)
    exact closure_minimal hz (isClosed_eq hc continuous_const)
      (by rw [closure_Ioi]; exact self_mem_Ici : (1 : ℝ) ∈ closure (Ioi 1))
  let p := fun x : ℝ => (g x + g (-x)) / 2
  have hp : MemLp p 2 μD := by
    have h := hg.restrict (Icc (-1 : ℝ) 1)
    simpa only [p, div_eq_mul_inv, Pi.add_def, Function.comp_def] using
      (h.add (h.comp_measurePreserving dirichlet_neg_preserving)).mul_const (2 : ℝ)⁻¹
  have hint (a b : ℝ) : (∫ x in a..b, p x) = f b - f a := by
    have hi' : IntervalIntegrable (fun x => g (-x)) volume a b := by
      simpa only [neg_neg] using
        (IntervalIntegrable.iff_comp_neg (by simp)).mp (hi (-a) (-b))
    unfold p
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add (hi a b) hi',
      intervalIntegral.integral_comp_neg, ← hfg, ← hfg, ho, ho]
    ring
  let v := hp.toLp p
  have hv : ⇑v =ᵐ[μD] p := hp.coeFn_toLp
  have hm : v ∈ dirichletSpace := by
    rw [mem_dirichletSpace_iff]
    constructor
    · filter_upwards [hv, dirichlet_neg_preserving.quasiMeasurePreserving.ae_eq_comp hv]
        with x hx hn
      exact hn.trans (by simp only [Function.comp_apply, p, neg_neg, add_comm]; exact hx.symm)
    · rw [integral_congr_ae hv, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hint, ho, h1,
        neg_zero, sub_zero]
  refine ⟨⟨v, hm⟩, funext fun x => ?_⟩
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [dirichletEval_eq_of_ae x hx _ hv, hint, h0, sub_zero]
  rw [hs x hx]
  rcases not_and_or.mp hx with h | h
  · exact dirichletEval_eq_zero_of_le_neg_one _ (le_of_not_ge h)
  · exact dirichletEval_eq_zero_of_one_le _ (le_of_not_ge h)

/-- A description using only oddness, support and ordinary interval integrals.
It makes no reference to the projection, the operator or an eigen-equation. -/
theorem exists_dirichlet_iff (f : ℝ → ℝ) :
    (∃ w : Dirichlet, (fun x => dirichletEval x w) = f) ↔
      (∀ x, f (-x) = -f x) ∧ (∀ x ∉ Icc (-1 : ℝ) 1, f x = 0) ∧
      ∃ g : ℝ → ℝ, MemLp g 2 volume ∧ ∀ a b, f b - f a = ∫ x in a..b, g x := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨dirichletEval_odd_all w, ?_, (Icc (-1 : ℝ) 1).indicator (dirichletInclusion w),
      (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr (Lp.memLp _),
      dirichletEval_global_increment w⟩
    intro x hx
    rcases not_and_or.mp hx with h | h
    · exact dirichletEval_eq_zero_of_le_neg_one w (le_of_not_ge h)
    · exact dirichletEval_eq_zero_of_one_le w (le_of_not_ge h)
  · rintro ⟨ho, hs, g, hg, hfg⟩
    exact exists_dirichlet_of_primitive ho hs hg hfg

/-- Sine modes belong to the Dirichlet space. Their derivatives are the
even cosine modes, with mean zero by the endpoint values of sine. -/
theorem exists_dirichlet_sine (n : ℕ) (_hn : 0 < n) :
    ∃ u : Dirichlet, ∀ x ∈ Icc (-1 : ℝ) 1, dirichletEval x u = Real.sin (n * π * x) := by
  let f := fun x : ℝ => Real.cos (n * π * x) * (n * π)
  have hc : Continuous f := (Real.continuous_cos.comp
    (continuous_const.mul continuous_id')).mul continuous_const
  have hint (a b : ℝ) : (∫ x in a..b, f x) = Real.sin (n * π * b) - Real.sin (n * π * a) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ => (hasDerivAt_const_mul (x := x) ((n : ℝ) * π)).sin)
      (hc.intervalIntegrable _ _)
  have hL : MemLp f 2 μD :=
    (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
      ((hc.pow 2).continuousOn.integrableOn_Icc)
  let v := hL.toLp f
  have hv : ⇑v =ᵐ[μD] f := hL.coeFn_toLp
  have hmem : v ∈ dirichletSpace := by
    rw [mem_dirichletSpace_iff]
    constructor
    · filter_upwards [hv, dirichlet_neg_preserving.quasiMeasurePreserving.ae_eq_comp hv]
        with x hx hn
      exact hn.trans (by simp only [Function.comp_apply, f, mul_neg, Real.cos_neg]; exact hx.symm)
    · rw [integral_congr_ae hv, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), hint]
      simp [Real.sin_nat_mul_pi]
  refine ⟨⟨v, hmem⟩, fun x hx => ?_⟩
  rw [dirichletEval_eq_of_ae x hx _ hv, hint, mul_zero, Real.sin_zero, sub_zero]

end Breakwater

module

public import Breakwater.Continuation
public import Breakwater.Deformation
public import Breakwater.Eigen
public import Breakwater.Slope
public import Breakwater.Ordering
public import Breakwater.Identity
public import Breakwater.LogKernel
public import Breakwater.LogOperator
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# From the logarithmic potential to the ordered zero count

`PinnedSmoothing.log_spectrum` combines the pointwise integral representation,
spectral ordering, derivative regularity, the principal-value calculation and
continuation. Its hypotheses specify the remaining operator and endpoint data.
The final two lemmas give alternative criteria for continuity and compactness.
-/

public section

open Set Filter Topology MeasureTheory
open scoped Real

namespace Breakwater

section Regularity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem short_interval {x δ : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hδ : 0 < δ) :
    ∃ a b : ℝ, a < b ∧ Icc a b ⊆ Icc (-1 : ℝ) 1 ∧ ∀ z ∈ Icc a b, |x - z| < δ := by
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min zero_lt_one hδ)
  obtain ⟨hr1, hrδ⟩ := lt_min_iff.mp hr'
  rcases le_total x 0 with h | h
  · refine ⟨x, x + r, by linarith, Icc_subset_Icc hx.1 (by linarith), ?_⟩
    intro z hz
    exact abs_lt.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
  · refine ⟨x - r, x, by linarith, Icc_subset_Icc (by linarith) hx.2, ?_⟩
    intro z hz
    exact abs_lt.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩

/-- One spatial modulus, common to the output derivatives at all periods. -/
@[expose] def UniformSpatialContinuity (D : unitInterval → ℝ → E →L[ℝ] ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ r > 0, ∀ t x, x ∈ Icc (-1 : ℝ) 1 → ∀ y ∈ Icc (-1 : ℝ) 1,
    |x - y| < r → dist (D t x) (D t y) < η

/-- A uniform L² estimate for the second derivative gives this spatial
square bound by Cauchy–Schwarz. -/
theorem uniformSpatialContinuity_of_square {D : unitInterval → ℝ → E →L[ℝ] ℝ}
    {C : ℝ} (hmod : ∀ t x, x ∈ Icc (-1 : ℝ) 1 → ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖D t x - D t y‖ ^ 2 ≤ C * |x - y|) : UniformSpatialContinuity D := by
  intro η hη
  have hC : 0 < max C 1 := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨η ^ 2 / max C 1, div_pos (sq_pos_of_pos hη) hC, ?_⟩
  intro s x hx y hy hxy
  rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hη.le]
  refine (hmod s x hx y hy).trans_lt ?_
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (le_max_left C 1) (abs_nonneg _)).trans_lt
    ((lt_div_iff₀ hC).mp hxy)

/-- Joint norm continuity of a kernel representation is another way to
obtain the required common spatial modulus. -/
theorem uniformSpatialContinuity_of_continuousOn {D : unitInterval → ℝ → E →L[ℝ] ℝ}
    (h : ContinuousOn (fun p : unitInterval × ℝ => D p.1 p.2) (univ ×ˢ Icc (-1 : ℝ) 1)) :
    UniformSpatialContinuity D := by
  intro η hη
  obtain ⟨r, hr, hm⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_univ.prod isCompact_Icc).uniformContinuousOn_of_continuous h) η hη
  exact ⟨r, hr, fun t x hx y hy hxy => hm (t, x) ⟨mem_univ _, hx⟩ (t, y) ⟨mem_univ _, hy⟩
    (by rwa [dist_prod_same_left, Real.dist_eq])⟩

/-- The derivative of the smoothed output varies continuously in operator
norm, up to both endpoints. No continuity of the derivative in the period
is assumed. -/
theorem continuousOn_output_derivative
    (A : unitInterval → E →L[ℝ] E) (ev : ℝ → E →L[ℝ] ℝ)
    (D : unitInterval → ℝ → E →L[ℝ] ℝ) (hA : Continuous A)
    (hder : ∀ t w x, x ∈ Icc (-1 : ℝ) 1 →
      HasDerivWithinAt (fun y => ev y (A t w)) (D t x w) (Icc (-1 : ℝ) 1) x)
    (hmod : UniformSpatialContinuity D) :
    ContinuousOn (fun p : unitInterval × ℝ => D p.1 p.2) (univ ×ˢ Icc (-1 : ℝ) 1) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t, x⟩ ⟨-, hx⟩ ε hε
  let η := ε / 4
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨r, hr, hm⟩ := hmod η hη
  have hclose (s : unitInterval) := hm s x hx
  obtain ⟨a, b, hab, hsub, hnear⟩ := short_interval hx hr
  -- A fixed secant family approximates derivative evaluation for every period.
  let Q := fun u => (b - a)⁻¹ • ((ev b).comp (A u) - (ev a).comp (A u))
  have hQ : Continuous Q := by
    have hc (z : ℝ) : Continuous fun u => (ev z).comp (A u) :=
      (continuous_const (y := ev z)).clm_comp hA
    exact (continuous_const (y := (b - a)⁻¹)).smul ((hc b).sub (hc a))
  have happrox (u : unitInterval) : dist (D u x) (Q u) ≤ η := by
    rw [dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hη.le ?_
    intro w hw
    have hf : ContinuousOn (fun z => ev z (A u w)) (Icc (-1 : ℝ) 1) :=
      fun z hz => (hder u w z hz).continuousWithinAt
    obtain ⟨z, hz, he⟩ := exists_hasDerivAt_eq_slope (fun y => ev y (A u w))
      (fun y => D u y w) hab (hf.mono hsub) fun y hy =>
        ((hder u w y (hsub (Ioo_subset_Icc_self hy))).mono hsub).hasDerivAt
          (Icc_mem_nhds hy.1 hy.2)
    have hQw : Q u w = D u z w := by
      rw [he]
      simp only [Q, smul_apply, sub_apply,
        ContinuousLinearMap.comp_apply, smul_eq_mul, div_eq_inv_mul]
    rw [sub_apply, hQw, ← sub_apply]
    have hz' := Ioo_subset_Icc_self hz
    have hh := hclose u z (hsub hz') (hnear z hz')
    rw [dist_eq_norm] at hh
    exact ((D u x - D u z).le_opNorm w).trans (by rw [hw, mul_one]; exact hh.le)
  obtain ⟨δ, hδ, hu⟩ := Metric.continuous_iff.mp hQ t η hη
  refine ⟨min δ r, lt_min hδ hr, ?_⟩
  rintro ⟨s, y⟩ ⟨-, hy⟩ hst
  rw [Prod.dist_eq] at hst
  have hst' := (le_max_left _ _).trans_lt ((lt_min_iff.mp hst).1)
  have hyx := (le_max_right _ _).trans_lt ((lt_min_iff.mp hst).2)
  change dist (D s y) (D t x) < ε
  have hs := hclose s y hy (by simpa [Real.dist_eq, abs_sub_comm] using hyx)
  rw [dist_comm] at hs
  have ht := happrox t
  rw [dist_comm] at ht
  refine (dist_triangle _ (D s x) _).trans_lt ?_
  have htri := dist_triangle4 (D s x) (Q s) (Q t) (D t x)
  have he : ε = 4 * η := by unfold η; ring
  linarith only [he, hs, happrox s, hu s hst', ht, htri]

end Regularity

/-- A realization of the energy space by odd pinned functions. The derivative
evaluations `D t x` act on the input to the smoothing operator `A t`, never
on a general unsmoothed energy vector. The common modulus follows from the
uniform second-derivative bound in the manuscript. -/
structure PinnedSmoothing {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : unitInterval → E →L[ℝ] E) where
  ev : ℝ → E →L[ℝ] ℝ
  continuous_ev : ContinuousOn ev (Icc (-1 : ℝ) 1)
  odd : ∀ w x, x ∈ Icc (-1 : ℝ) 1 → ev (-x) w = -ev x w
  pinned : ∀ w, ev 1 w = 0
  separates : ∀ w, w ≠ 0 → ∃ x ∈ Ioo (-1 : ℝ) 1, ev x w ≠ 0
  D : unitInterval → ℝ → E →L[ℝ] ℝ
  deriv : ∀ t w x, x ∈ Icc (-1 : ℝ) 1 →
    HasDerivWithinAt (fun y => ev y (A t w)) (D t x w) (Icc (-1 : ℝ) 1) x
  spatial : UniformSpatialContinuity D

namespace PinnedSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : unitInterval → E →L[ℝ] E} (R : PinnedSmoothing A)

theorem pinned_left (w : E) : R.ev (-1) w = 0 := by
  rw [R.odd w 1 (by norm_num), R.pinned, neg_zero]

theorem pinned_zero (w : E) : R.ev 0 w = 0 := by
  have hh := R.odd w 0 (by norm_num)
  rw [neg_zero] at hh
  linarith

theorem mass_pos {w : E} (hw : w ≠ 0) :
    0 < ∫ x in Icc (-1 : ℝ) 1, (R.ev x w) ^ 2 := by
  obtain ⟨x, hx, hne⟩ := R.separates w hw
  have hI := Icc_mem_nhds hx.1 hx.2
  have hc : ContinuousOn (fun y => (R.ev y w) ^ 2) (Icc (-1 : ℝ) 1) :=
    (R.continuous_ev.clm_apply continuousOn_const).pow 2
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun y => sq_nonneg (R.ev y w)) hc.integrableOn_Icc).mpr ?_
  exact Measure.measure_pos_of_mem_nhds volume (x := x)
    (inter_mem ((hc.continuousAt hI).eventually_ne (pow_ne_zero 2 hne)) hI)

/-- Joint norm continuity of derivative evaluation on the smoothed outputs. -/
theorem continuous_D (hA : Continuous A) :
    ContinuousOn (fun p : unitInterval × ℝ => R.D p.1 p.2) (univ ×ˢ Icc (-1 : ℝ) 1) := by
  exact continuousOn_output_derivative A R.ev R.D hA R.deriv R.spatial

/-- An eigenfunction acquires its own derivative, with its one-sided endpoint values,
by dividing the derivative of its smoothed output by the eigenvalue. -/
theorem eigen_deriv {t : unitInterval} {w : E} {r : ℝ} (hr : 0 < r)
    (he : A t w = r • w) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (fun y => R.ev y w) (R.D t x w / r) (Icc (-1 : ℝ) 1) x := by
  refine ((R.deriv t w x hx).div_const r).congr_of_mem (fun y _ => ?_) hx
  rw [he, map_smul, smul_eq_mul, mul_div_cancel_left₀ _ hr.ne']

theorem continuous_eigen_deriv (hA : Continuous A) (t : unitInterval) (w : E) (r : ℝ) :
    ContinuousOn (fun x => R.D t x w / r) (Icc (-1 : ℝ) 1) := by
  have hdt : ContinuousOn (fun x => R.D t x) (Icc (-1 : ℝ) 1) :=
    (R.continuous_D hA).comp' (f := fun x => (t, x))
      (continuous_const.prodMk continuous_id).continuousOn fun _ hx => ⟨mem_univ _, hx⟩
  exact (hdt.clm_apply continuousOn_const).div_const r

/-- The squared-slope identity is isolated so it can be supplied either by
the complex boundary-function argument or by symmetrizing the real kernels. -/
@[expose] def SquaredSlope (μ : unitInterval → ℝ) : Prop :=
  ∀ t w, w ≠ 0 → A t w = μ t • w → ∃ b : ℝ, ∀ z ∈ Icc (-1 : ℝ) 1, R.ev z w = 0 →
    (R.D t z w) ^ 2 = b ^ 2 + μ t * ∫ y in Icc (-1 : ℝ) 1,
      (R.ev y w) ^ 2 * slopeKernel t (z - y)

/-- Every eigenfunction has simple zeros throughout the closed interval. -/
theorem simple_zeros (hA : Continuous A) {μ : unitInterval → ℝ} (hμ : ∀ t, 0 < μ t)
    (hid : R.SquaredSlope μ) (t : unitInterval) {w : E} (hw : w ≠ 0)
    (he : A t w = μ t • w) (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) (hz0 : R.ev z w = 0) :
    R.D t z w / μ t ≠ 0 := by
  obtain ⟨b, hb⟩ := hid t w hw he
  have hi := slope_integrable_of_deriv t (R.continuous_eigen_deriv hA t w (μ t))
    (R.eigen_deriv (hμ t) he) (R.pinned_left w) (R.pinned w) hz hz0
  refine slope_ne_zero_on_Icc t (fun y => R.ev y w) (b := b) hz (hμ t) (R.mass_pos hw) hi ?_
  rw [← mul_pow, mul_div_cancel₀ _ (hμ t).ne']
  exact hb z hz hz0

end PinnedSmoothing

/-- The endpoints are excluded from the count. Simplicity includes the endpoints,
where derivatives are taken from the interior. -/
@[expose] def PinnedZeroConclusion (n : ℕ) (f : ℝ → ℝ) : Prop :=
  {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ f x = 0}.Finite ∧
  {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ f x = 0}.ncard = n - 1 ∧
  ∀ z ∈ Icc (-1 : ℝ) 1, f z = 0 →
    ∃ d : ℝ, d ≠ 0 ∧ HasDerivWithinAt f d (Icc (-1 : ℝ) 1) z

namespace PinnedSmoothing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : unitInterval → E →L[ℝ] E} (R : PinnedSmoothing A)

/-- One sine eigenvector at the shortest period fixes the index. -/
@[expose] def SineMode (n : ℕ) (r : ℝ) : Prop :=
  ∃ u : E, u ≠ 0 ∧ A 1 u = r • u ∧ ∃ a : ℝ, a ≠ 0 ∧
    ∀ x ∈ Ioo (0 : ℝ) 1, R.ev x u = a * Real.sin (n * π * x)

theorem detects_eigenvectors (hA : Continuous A) {μ : unitInterval → ℝ} (hp : ∀ t, 0 < μ t)
    (hid : R.SquaredSlope μ) (t : unitInterval) (w : E) (hw : w ≠ 0)
    (he : A t w = μ t • w) : R.D t 0 w ≠ 0 := by
  intro h
  exact R.simple_zeros hA hp hid t hw he 0 (by norm_num) (R.pinned_zero w)
    (by rw [h, zero_div])

/-- The orientation functional is the derivative of the smoothed output at zero.
The nonvanishing test follows from the same identity as simplicity of the zeros. -/
theorem eigenbranch (hA : Continuous A) (hc : ∀ t, IsCompactOperator (A t))
    {μ : unitInterval → ℝ} (hμ : Continuous μ) (hp : ∀ t, 0 < μ t)
    (hex : ∀ t, ∃ w ≠ 0, A t w = μ t • w) (hid : R.SquaredSlope μ) :
    ∃! v : unitInterval → E, Continuous v ∧
      ∀ t, ‖v t‖ = 1 ∧ A t (v t) = μ t • v t ∧ 0 < R.D t 0 (v t) := by
  have hℓ : Continuous (fun t => R.D t 0) :=
    (R.continuous_D hA).comp_continuous (f := fun t => (t, (0 : ℝ)))
      (continuous_id.prodMk continuous_const) (fun _ => ⟨mem_univ _, by norm_num⟩)
  exact exists_unique_continuous_oriented_eigenvector A μ (fun t => R.D t 0)
    hA hc hμ hp hex hℓ (R.detects_eigenvectors hA hp hid)

/-- Any two nonzero eigenvectors for the branch have proportional values.
The factor is independent of position, with no choice of sign needed. -/
theorem proportional (hA : Continuous A) {μ : unitInterval → ℝ} (hp : ∀ t, 0 < μ t)
    (hid : R.SquaredSlope μ) {t : unitInterval} {u w : E} (hu : u ≠ 0) (hw : w ≠ 0)
    (heu : A t u = μ t • u) (hew : A t w = μ t • w) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ x, R.ev x w = a * R.ev x u := by
  have hn := R.detects_eigenvectors hA hp hid t
  refine ⟨R.D t 0 w / R.D t 0 u, div_ne_zero (hn w hw hew) (hn u hu heu), ?_⟩
  intro x
  have hh := congrArg (R.ev x) (eigenvector_proportional hn heu hew)
  rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hh
  rw [div_mul_eq_mul_div, eq_div_iff (hn u hu heu), mul_comm]
  exact hh

/-- Continue the oriented eigenbranch from its sine mode and then remove the
orientation and the normalization. The conclusion holds for every eigenvector. -/
theorem count_of_branch_data (hA : Continuous A) (hc : ∀ t, IsCompactOperator (A t))
    {μ : unitInterval → ℝ} (hμ : Continuous μ) (hp : ∀ t, 0 < μ t)
    (hex : ∀ t, ∃ w ≠ 0, A t w = μ t • w) (hid : R.SquaredSlope μ)
    {n : ℕ} (hn : 0 < n) (hsine : R.SineMode n (μ 1)) (t : unitInterval)
    {w : E} (hw : w ≠ 0) (hew : A t w = μ t • w) :
    PinnedZeroConclusion n (fun x => R.ev x w) := by
  obtain ⟨v, ⟨hvc, hv⟩, -⟩ := R.eigenbranch hA hc hμ hp hex hid
  have hv0 (s : unitInterval) : v s ≠ 0 := by
    intro h
    have eq := (hv s).1
    simp [h] at eq
  let f := fun (s : unitInterval) (x : ℝ) => R.ev x (v s)
  let d := fun (s : unitInterval) (x : ℝ) => R.D s x (v s) / μ s
  have sub : Icc (0 : ℝ) 1 ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by norm_num) le_rfl
  have hf : ContinuousOn (fun q : unitInterval × ℝ => f q.1 q.2) (univ ×ˢ Icc 0 1) :=
    (R.continuous_ev.comp' continuous_snd.continuousOn (fun _ hx => sub hx.2)).clm_apply
      (hvc.comp continuous_fst).continuousOn
  have hd : ContinuousOn (fun q : unitInterval × ℝ => d q.1 q.2) (univ ×ˢ Icc 0 1) :=
    (((R.continuous_D hA).mono (prod_mono Subset.rfl sub)).clm_apply
      (hvc.comp continuous_fst).continuousOn).div (hμ.comp continuous_fst).continuousOn
        (fun q _ => (hp q.1).ne')
  have hder (s : unitInterval) (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt (f s) (d s x) x :=
    (R.eigen_deriv (hp s) (hv s).2.1 x (sub (mem_Icc_of_Ioo hx))).hasDerivAt
      (Icc_mem_nhds (by linarith [hx.1]) hx.2)
  have hsimple (s : unitInterval) (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (h : f s x = 0) :
      d s x ≠ 0 :=
    R.simple_zeros hA hp hid s (hv0 s) (hv s).2.1 x (sub hx) h
  obtain ⟨u, hu, heu, a, ha, hmode⟩ := hsine
  obtain ⟨c, hc0, hc'⟩ := R.proportional hA hp hid hu (hv0 1) heu (hv 1).2.1
  have hbase : ∃ a : ℝ, a ≠ 0 ∧ ∀ x ∈ Ioo (0 : ℝ) 1, f 1 x = a * Real.sin (n * π * x) := by
    refine ⟨c * a, mul_ne_zero hc0 ha, ?_⟩
    intro x hx
    unfold f
    rw [hc', hmode x hx, mul_assoc c a]
  obtain ⟨hfin, hcount⟩ := continuation_count f d hf hd hder (fun s => R.pinned_zero (v s))
    (fun s => R.pinned (v s)) hsimple n hn hbase t
  obtain ⟨b, hb, hb'⟩ := R.proportional hA hp hid (hv0 t) hw (hv t).2.1 hew
  have hset : {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ R.ev x w = 0} =
      {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ f t x = 0} := by
    ext x
    simp [hb' x, hb, f]
  refine ⟨hset.symm ▸ hfin, hset ▸ hcount, ?_⟩
  intro z hz hz0
  exact ⟨_, R.simple_zeros hA hp hid t hw hew z hz hz0, R.eigen_deriv (hp t) hew z hz⟩

end PinnedSmoothing

namespace PinnedSmoothing

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : unitInterval → E →L[ℝ] E} (R : PinnedSmoothing A)

/-- The ordered spectral conclusions and the count for all normalizations.
The max–min value and its attaining subspace are part of the conclusion. -/
structure OrderedConclusion (n : ℕ) : Prop where
  norm_continuous : Continuous A
  compact : ∀ t, IsCompactOperator (A t)
  eigenvalue_continuous : Continuous fun t => nthRayleigh n (A t)
  positive : ∀ t, 0 < nthRayleigh n (A t)
  attained : ∀ t, IsGreatest (rayleighBounds n (A t)) (nthRayleigh n (A t))
  strict_gap : ∀ t, nthRayleigh (n + 1) (A t) < nthRayleigh n (A t)
  oriented : ∃! v : unitInterval → E, Continuous v ∧ ∀ t, ‖v t‖ = 1 ∧
    A t (v t) = nthRayleigh n (A t) • v t ∧ 0 < R.D t 0 (v t)
  zeros : ∀ t w, w ≠ 0 → A t w = nthRayleigh n (A t) • w →
    PinnedZeroConclusion n (fun x => R.ev x w)

/-- Orthogonal eigenvectors at adjacent ranks rule out equality, since a
functional cannot be nonzero on every nonzero vector of a plane. -/
theorem strict_gap (hA : Continuous A) (hc : ∀ t, IsCompactOperator (A t))
    (hs : ∀ t, (A t).IsSymmetric) (hp : ∀ t w, w ≠ 0 → 0 < ⟪A t w, w⟫)
    (hinf : ¬FiniteDimensional ℝ E) {n : ℕ} (hn : 0 < n)
    (hid : R.SquaredSlope (fun t => nthRayleigh n (A t))) (t : unitInterval) :
    nthRayleigh (n + 1) (A t) < nthRayleigh n (A t) := by
  have hpos := fun s => (nthRayleigh_spec (A s) (hc s) (hs s) (hp s) hinf hn).1
  have hnz := R.detects_eigenvectors hA hpos hid t
  exact nthRayleigh_succ_lt (A t) (hc t) (hs t) (hp t) hinf hn (R.D t 0) hnz

/-- Spectral ordering, orientation, simple zeros, and continuation. No
eigenvector selection or eigenvalue continuity is supplied as input. -/
theorem ordered_count (hA : Continuous A) (hc : ∀ t, IsCompactOperator (A t))
    (hs : ∀ t, (A t).IsSymmetric) (hp : ∀ t w, w ≠ 0 → 0 < ⟪A t w, w⟫)
    (hinf : ¬FiniteDimensional ℝ E) {n : ℕ} (hn : 0 < n)
    (hid : R.SquaredSlope (fun t => nthRayleigh n (A t)))
    (hsine : R.SineMode n (nthRayleigh n (A 1))) :
    R.OrderedConclusion n := by
  have hspec := fun t => nthRayleigh_spec (A t) (hc t) (hs t) (hp t) hinf hn
  have hpos := fun t => (hspec t).1
  have hex := fun t => (hspec t).2.1
  have hμ := (continuous_nthRayleigh (E := E) hn).comp hA
  exact ⟨hA, hc, hμ, hpos, fun t => (hspec t).2.2, R.strict_gap hA hc hs hp hinf hn hid,
    R.eigenbranch hA hc hμ hpos hex hid, fun t _ hw he =>
      R.count_of_branch_data hA hc hμ hpos hex hid hn hsine t hw he⟩

end PinnedSmoothing

namespace PinnedSmoothing

section Potential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : unitInterval → E →L[ℝ] E} (R : PinnedSmoothing A)

/-- The energy-space operator agrees pointwise with the pinned logarithmic potential. -/
@[expose] def RealizesLog : Prop :=
  ∀ t w x, x ∈ Icc (-1 : ℝ) 1 →
    R.ev x (A t w) = pinnedLogPotential t (fun y => R.ev y w) x

/-- Pointwise and energy-space eigen-equations are interchangeable because
the evaluations separate vectors. -/
theorem log_equation_iff (hrep : R.RealizesLog) (t : unitInterval) (w : E) (r : ℝ) :
    (∀ x ∈ Icc (-1 : ℝ) 1, pinnedLogPotential t (fun y => R.ev y w) x = r * R.ev x w) ↔
      A t w = r • w := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨x, hx, hx0⟩ := R.separates _ (sub_ne_zero.mpr hn)
    exact hx0 (by rw [map_sub, hrep t w x (mem_Icc_of_Ioo hx), h x (mem_Icc_of_Ioo hx),
      map_smul, smul_eq_mul, sub_self])
  · intro h x hx
    rw [← hrep t w x hx, h, map_smul, smul_eq_mul]

/-- The derivative of the realized logarithmic integral, including the
one-sided values at the endpoints. -/
theorem log_deriv (hrep : R.RealizesLog) (t : unitInterval) (w : E)
    (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    HasDerivWithinAt (pinnedLogPotential t (fun y => R.ev y w)) (R.D t x w)
      (Icc (-1 : ℝ) 1) x :=
  (R.deriv t w x hx).congr_of_mem (fun y hy => (hrep t w y hy).symm) hx

/-- The principal-value equation is needed only on eigenvectors at positive
eigenvalues. The constant is the actual endpoint value of the potential. -/
@[expose] def PrincipalValues : Prop :=
  ∀ t (r : ℝ), 0 < r → ∀ w, w ≠ 0 → A t w = r • w →
    ∀ x ∈ Icc (-1 : ℝ) 1,
      Tendsto (fun ε => hilbertTrunc t ε (fun y => R.ev y w) x) (𝓝[>] 0)
        (𝓝 (-logPotential t (fun y => R.ev y w) 1 - R.D t x w))

/-- The symmetrized cotangent calculation and integration by parts supply the
squared identity, including its pinning constant, for the entire branch. -/
theorem squared_of_principalValues (hA : Continuous A) (hPV : R.PrincipalValues)
    {μ : unitInterval → ℝ} (hμ : ∀ t, 0 < μ t) : R.SquaredSlope μ := by
  intro t w hw he
  refine ⟨logPotential t (fun y => R.ev y w) 1, ?_⟩
  intro z hz hz0
  have hd := R.continuous_eigen_deriv hA t w (μ t)
  have h := squared_slope_identity t (μ := μ t) (b := logPotential t (fun y => R.ev y w) 1)
    hd (R.eigen_deriv (hμ t) he) (R.pinned_left w) (R.pinned w)
    (integral_zero_of_odd_Icc (R.odd w))
    (fun x hx => by rw [mul_div_cancel₀ _ (hμ t).ne']; exact hPV t _ (hμ t) w hw he x hx)
    hz hz0
  rwa [← mul_pow, mul_div_cancel₀ _ (hμ t).ne'] at h

end Potential

end PinnedSmoothing

open scoped RealInnerProductSpace

namespace PinnedSmoothing

section Principal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {A : unitInterval → E →L[ℝ] E} (R : PinnedSmoothing A)

/-- The principal-value equation follows from the pointwise logarithmic
realization and the output regularity, even at the two period joins. -/
theorem principalValues_of_realizesLog (hA : Continuous A) (hrep : R.RealizesLog) :
    R.PrincipalValues := by
  intro t r hr w _ he x hx
  exact hilbertTrunc_tendsto_of_pinnedLogPotential t (R.continuous_eigen_deriv hA t w r)
    (R.eigen_deriv hr he) (R.pinned_left w) (R.pinned w) hx (R.log_deriv hrep t w x hx)

/-- There is no squared-slope assumption for the actual pinned potential. -/
theorem squared_of_realizesLog (hA : Continuous A) (hrep : R.RealizesLog)
    {μ : unitInterval → ℝ} (hμ : ∀ t, 0 < μ t) : R.SquaredSlope μ :=
  R.squared_of_principalValues hA (R.principalValues_of_realizesLog hA hrep) hμ

end Principal

section Spectrum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {A : unitInterval → E →L[ℝ] E} (R : PinnedSmoothing A)

/-- Every positive rank has an oriented branch and an exact count. Conversely,
each nonzero solution of the pointwise logarithmic equation has exactly one
positive rank. This statement covers every parameter, including the line. -/
structure LogSpectrum : Prop where
  ordered : ∀ n, 0 < n → R.OrderedConclusion n
  strict : ∀ t, StrictAntiOn (fun n => nthRayleigh n (A t)) (Ioi 0)
  tendsto_zero : ∀ t, Tendsto (fun n => nthRayleigh n (A t)) atTop (𝓝 0)
  classify : ∀ t (w : E) (r : ℝ), w ≠ 0 →
    (∀ x ∈ Icc (-1 : ℝ) 1, pinnedLogPotential t (fun y => R.ev y w) x = r * R.ev x w) →
    ∃! n, 0 < n ∧ nthRayleigh n (A t) = r ∧ PinnedZeroConclusion n (fun x => R.ev x w)

/-- The combined logarithmic theorem. Its inputs contain no eigenvalue
continuity, eigenvector selection, principal values, zero counts or simplicity. -/
theorem log_spectrum (hA : Continuous A) (hc : ∀ t, IsCompactOperator (A t))
    (hs : ∀ t, (A t).IsSymmetric) (hp : ∀ t w, w ≠ 0 → 0 < ⟪A t w, w⟫)
    (hrep : R.RealizesLog) (hinf : ¬FiniteDimensional ℝ E)
    (hsine : ∀ n : ℕ, 0 < n → R.SineMode n (nthRayleigh n (A 1))) :
    R.LogSpectrum := by
  have hord (n : ℕ) (hn : 0 < n) : R.OrderedConclusion n :=
    R.ordered_count hA hc hs hp hinf hn
      (R.squared_of_realizesLog hA hrep fun t =>
        (nthRayleigh_spec (A t) (hc t) (hs t) (hp t) hinf hn).1) (hsine n hn)
  have hstrict (t : unitInterval) : StrictAntiOn (fun n => nthRayleigh n (A t)) (Ioi 0) :=
    strictAntiOn_of_succ_lt ordConnected_Ioi fun n _ hn _ => (hord n hn).strict_gap t
  refine ⟨hord, hstrict, fun t => nthRayleigh_tendsto_zero (A t) (hc t) (hs t) (hp t) hinf, ?_⟩
  intro t w r hw hlog
  have he := (R.log_equation_iff hrep t w r).mp hlog
  obtain ⟨n, hn, hval⟩ := nthRayleigh_exhaustive (A t) (hc t) (hs t) (hp t) hinf hw he
  refine ⟨n, ⟨hn, hval, (hord n hn).zeros t w hw (by rwa [hval])⟩, ?_⟩
  rintro m ⟨hm, hmval, -⟩
  exact (hstrict t).injOn hm hn (hmval.trans hval.symm)

local notation "L²I" => Lp ℝ 2 (volume.restrict (Icc (-1 : ℝ) 1))

/-- Factorization through the concrete L² integral operator supplies norm
continuity and compactness, for example in derivative coordinates. -/
theorem log_spectrum_of_factorization (U : E →L[ℝ] L²I) (P : L²I →L[ℝ] E)
    (hfac : ∀ t, A t = (P.comp (logOperator t)).comp U)
    (hs : ∀ t, (A t).IsSymmetric) (hp : ∀ t w, w ≠ 0 → 0 < ⟪A t w, w⟫)
    (hrep : R.RealizesLog) (hinf : ¬FiniteDimensional ℝ E)
    (hsine : ∀ n : ℕ, 0 < n → R.SineMode n (nthRayleigh n (A 1))) :
    R.LogSpectrum := by
  have hA : Continuous A := by
    rw [show A = _ from funext hfac]
    exact ((continuous_const (y := P)).clm_comp continuous_logOperator).clm_comp
      (continuous_const (y := U))
  have hc (t : unitInterval) : IsCompactOperator (A t) := by
    rw [hfac]
    exact ((isCompactOperator_logOperator t).clm_comp P).comp_clm U
  exact R.log_spectrum hA hc hs hp hrep hinf hsine

/-- The alternate route through dense tests and a compact inclusion. -/
theorem log_spectrum_of_hilbert_tests {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : E →L[ℝ] F) (hi : IsCompactOperator i) (T : unitInterval → F →L[ℝ] E)
    {B : ℝ} (hB : ∀ t, ‖T t‖ ≤ B) (htests : Dense {w | HilbertTestEstimate T w})
    (hfac : ∀ t, A t = (T t).comp i)
    (hs : ∀ t, (A t).IsSymmetric) (hp : ∀ t w, w ≠ 0 → 0 < ⟪A t w, w⟫)
    (hrep : R.RealizesLog) (hinf : ¬FiniteDimensional ℝ E)
    (hsine : ∀ n : ℕ, 0 < n → R.SineMode n (nthRayleigh n (A 1))) :
    R.LogSpectrum := by
  obtain ⟨hA, hc⟩ := compact_deformation_of_hilbert_tests i hi T hB htests
  exact R.log_spectrum (by rwa [show A = _ from funext hfac])
    (fun t => by rw [hfac]; exact hc t) hs hp hrep hinf hsine

end Spectrum

end PinnedSmoothing
end Breakwater

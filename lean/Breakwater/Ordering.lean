module

public import Breakwater.Eigen
public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Tactic.Linarith

/-!
# Ordering the eigenvalues

The one-based max–min value is the supremum of the Rayleigh lower bounds
achievable on an n-dimensional subspace. It is 1-Lipschitz in operator norm.

For a compact, symmetric, strictly positive operator on an infinite-dimensional
real Hilbert space, successive maximization on orthogonal complements realizes
these values as eigenvalues, with no gaps in the enumeration. A nonvanishing
functional rules out multiplicity. A complete, strictly ordered eigenfamily
identifies the indices directly, without a choice of normalization.
-/

public section

open Module Submodule Topology
open Filter hiding map_smul
open scoped RealInnerProductSpace

namespace Breakwater

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- All lower bounds on the Rayleigh quotient achievable on an n-dimensional
subspace. Only nonzero vectors are tested. -/
def rayleighBounds (n : ℕ) (A : E →L[ℝ] E) : Set ℝ :=
  {r | ∃ V : Submodule ℝ E, FiniteDimensional ℝ V ∧ finrank ℝ V = n ∧
    ∀ x ∈ V, x ≠ 0 → r ≤ A.rayleighQuotient x}

/-- The Courant–Fischer max–min value, with indices starting at one. -/
noncomputable def nthRayleigh (n : ℕ) (A : E →L[ℝ] E) : ℝ :=
  sSup (rayleighBounds n A)

/-- This estimate holds for all bounded operators, without symmetry. -/
theorem rayleigh_diff_le_norm (A B : E →L[ℝ] E) (x : E) :
    |A.rayleighQuotient x - B.rayleighQuotient x| ≤ ‖A - B‖ := by
  simpa only [sub_eq_add_neg, ContinuousLinearMap.rayleighQuotient_add,
    ContinuousLinearMap.rayleighQuotient_neg_apply] using (A - B).rayleighQuotient_le_norm x

private theorem transfer_rayleigh_bound {n : ℕ} {A : E →L[ℝ] E} (B : E →L[ℝ] E)
    {r : ℝ} (hr : r ∈ rayleighBounds n A) : r - ‖A - B‖ ∈ rayleighBounds n B := by
  obtain ⟨V, hV, hd, hl⟩ := hr
  refine ⟨V, hV, hd, fun x hx hx0 => ?_⟩
  have h := (abs_le.mp (rayleigh_diff_le_norm A B x)).2
  linarith only [h, hl x hx hx0]

private theorem rayleighBounds_bddAbove {n : ℕ} (hn : 0 < n) (A : E →L[ℝ] E) :
    BddAbove (rayleighBounds n A) := by
  refine ⟨‖A‖, ?_⟩
  rintro r ⟨V, hV, hd, hl⟩
  have hne : V ≠ ⊥ := Submodule.one_le_finrank_iff.mp (hd.symm ▸ hn)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact (hl x hx hx0).trans (abs_le.mp (A.rayleighQuotient_le_norm x)).2

private theorem nthRayleigh_sub_le {n : ℕ} (hn : 0 < n) (A B : E →L[ℝ] E) :
    nthRayleigh n A - nthRayleigh n B ≤ ‖A - B‖ := by
  by_cases h : (rayleighBounds n A).Nonempty
  · apply sub_le_iff_le_add.mpr
    apply csSup_le h
    intro r hr
    have hle : r - ‖A - B‖ ≤ nthRayleigh n B :=
      le_csSup (rayleighBounds_bddAbove hn B) (transfer_rayleigh_bound B hr)
    linarith only [hle]
  · have hB : ¬(rayleighBounds n B).Nonempty := by
      rintro ⟨r, hr⟩
      exact h ⟨_, transfer_rayleigh_bound A hr⟩
    simp [nthRayleigh, Set.not_nonempty_iff_eq_empty.mp h, Set.not_nonempty_iff_eq_empty.mp hB]

/-- The variational values of two operators differ by at most their norm distance. -/
theorem nthRayleigh_abs_sub_le {n : ℕ} (hn : 0 < n) (A B : E →L[ℝ] E) :
    |nthRayleigh n A - nthRayleigh n B| ≤ ‖A - B‖ := by
  exact abs_sub_le_iff.mpr ⟨nthRayleigh_sub_le hn A B,
    by rw [norm_sub_rev]; exact nthRayleigh_sub_le hn B A⟩

/-- Operator-norm continuity of every positive-indexed variational value follows
from a Lipschitz estimate independent of the index. -/
theorem lipschitzWith_nthRayleigh {n : ℕ} (hn : 0 < n) :
    LipschitzWith 1 (nthRayleigh n : (E →L[ℝ] E) → ℝ) := by
  refine LipschitzWith.of_dist_le_mul fun A B => ?_
  simpa only [Real.norm_eq_abs, dist_eq_norm_sub, NNReal.coe_one, one_mul] using
    nthRayleigh_abs_sub_le hn A B

theorem continuous_nthRayleigh {n : ℕ} (hn : 0 < n) :
    Continuous (nthRayleigh n : (E →L[ℝ] E) → ℝ) :=
  (lipschitzWith_nthRayleigh hn).continuous

/-- Orthogonal projection from a larger finite-dimensional space into a smaller
one has a nonzero kernel. -/
private theorem exists_orthogonal_vector (V W : Submodule ℝ E)
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hlt : finrank ℝ V < finrank ℝ W) :
    ∃ x ∈ W, x ≠ 0 ∧ x ∈ Vᗮ := by
  let f : W →ₗ[ℝ] V := V.orthogonalProjectionOnto.toLinearMap.comp W.subtype
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := f) hlt)
  exact ⟨x, x.property, fun h => hx0 (Subtype.ext h),
    Submodule.orthogonalProjectionOnto_eq_zero_iff.mp (LinearMap.mem_ker.mp hx)⟩

/-- An invariant subspace separated from its orthogonal complement by the
Rayleigh level r. The lower estimate is homogeneous to include the zero vector. -/
private structure LeadingSpace (A : E →L[ℝ] E) (n : ℕ) (V : Submodule ℝ E) (r : ℝ) : Prop where
  finite : FiniteDimensional ℝ V
  dim : finrank ℝ V = n
  invariant : ∀ x ∈ V, A x ∈ V
  lower : ∀ x ∈ V, r * ‖x‖ ^ 2 ≤ ⟪A x, x⟫
  upper : ∀ x ∈ Vᗮ, A.rayleighQuotient x ≤ r

private theorem leading_bot (A : E →L[ℝ] E) : LeadingSpace A 0 ⊥ ‖A‖ := by
  refine ⟨inferInstance, finrank_bot _ _, ?_, ?_, fun x _ => (abs_le.mp
    (A.rayleighQuotient_le_norm x)).2⟩
  · simp
  · simp

private theorem rayleigh_eq_of_eigenpair {A : E →L[ℝ] E} {x : E} {r : ℝ}
    (hx : x ≠ 0) (he : A x = r • x) : A.rayleighQuotient x = r := by
  change ⟪A x, x⟫ / ‖x‖ ^ 2 = r
  rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq,
    mul_div_cancel_right₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))]

private theorem inner_eq_zero_of_distinct_eigenvalues {A : E →L[ℝ] E} (hs : A.IsSymmetric)
    {x y : E} {r s : ℝ} (hx : A x = r • x) (hy : A y = s • y) (hne : r ≠ s) :
    ⟪x, y⟫ = 0 := by
  have he := hs.apply_clm x y
  rw [hx, hy, real_inner_smul_left, real_inner_smul_right] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left hne

/-- A maximizing eigenvector on the complement extends the leading subspace.
Projection against the old subspace proves optimality among *all* competitors. -/
private theorem extend_leading {A : E →L[ℝ] E} {V : Submodule ℝ E} {n : ℕ} {r s : ℝ}
    (h : LeadingSpace A n V r) {w : E} (hw : w ∈ Vᗮ) (hw0 : w ≠ 0) (he : A w = s • w)
    (hm : ∀ x ∈ Vᗮ, A.rayleighQuotient x ≤ s) :
    LeadingSpace A (n + 1) (V ⊔ ℝ ∙ w) s ∧ s ≤ r ∧ IsGreatest (rayleighBounds (n + 1) A) s := by
  have := h.finite
  have hq := rayleigh_eq_of_eigenpair hw0 he
  have hsr : s ≤ r := hq.symm.trans_le (h.upper w hw)
  have hspan : ℝ ∙ w ≤ Vᗮ := (span_singleton_le_iff_mem _ _).mpr hw
  have heig (v : E) (hv : v ∈ ℝ ∙ w) : A v = s • v := by
    obtain ⟨a, rfl⟩ := mem_span_singleton.mp hv
    rw [map_smul, he, smul_comm]
  have hW : LeadingSpace A (n + 1) (V ⊔ ℝ ∙ w) s := by
    have hd := V.finrank_sup_add_finrank_inf_eq (ℝ ∙ w)
    rw [(V.orthogonal_disjoint.mono_right hspan).eq_bot, finrank_bot, add_zero,
      finrank_span_singleton hw0, h.dim] at hd
    refine ⟨inferInstance, hd, ?_, ?_, fun x hx => hm x (orthogonal_le le_sup_left hx)⟩
    · intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hx
      rw [map_add, heig v hv]
      exact add_mem_sup (h.invariant u hu) ((ℝ ∙ w).smul_mem s hv)
    · intro x hx
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_sup.mp hx
      have hv' := hspan hv
      have hu' := (mul_le_mul_of_nonneg_right hsr (sq_nonneg ‖u‖)).trans (h.lower u hu)
      have hpy : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        simpa only [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_real (hv' u hu)
      rw [hpy, mul_add, map_add,
        inner_add_left, inner_add_right, inner_add_right, heig v hv, real_inner_smul_left,
        real_inner_smul_left, real_inner_self_eq_norm_sq, hv' _ (h.invariant u hu),
        Submodule.inner_left_of_mem_orthogonal hu hv', mul_zero, add_zero, zero_add]
      exact add_le_add hu' le_rfl
  refine ⟨hW, hsr, ⟨_, hW.finite, hW.dim, ?_⟩, ?_⟩
  · intro x hx hx0
    exact (le_div_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx0))).mpr (hW.lower x hx)
  · rintro a ⟨W, hfin, hd, hl⟩
    obtain ⟨x, hx, hx0, hxo⟩ := exists_orthogonal_vector V W (by rw [h.dim, hd]; exact n.lt_succ_self)
    exact (hl x hx hx0).trans (hm x hxo)

section Compact

variable [CompleteSpace E]

/-- For a strictly positive compact symmetric operator, the norm is an eigenvalue.
The Rayleigh estimate for a point in the resolvent would give a uniform gap
below the norm, contrary to the formula for a symmetric operator's norm. -/
private theorem norm_eigenpair [Nontrivial E] (A : E →L[ℝ] E)
    (hc : IsCompactOperator A) (hs : A.IsSymmetric)
    (hp : ∀ x, x ≠ 0 → 0 < ⟪A x, x⟫) :
    0 < ‖A‖ ∧ ∃ w ≠ 0, A w = ‖A‖ • w := by
  have hnorm : 0 < ‖A‖ := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    refine norm_pos_iff.mpr fun h => ?_
    simpa [h] using hp x hx
  have hnn (x : E) : 0 ≤ A.rayleighQuotient x := by
    by_cases hx : x = 0
    · simp [hx]
    exact div_nonneg (hp x hx).le (sq_nonneg _)
  have hspec : ‖A‖ ∈ spectrum ℝ A := by
    by_contra hr
    have hr' : ‖A‖ ∈ resolventSet ℝ A := by simpa [spectrum] using hr
    obtain ⟨ε, hε, h⟩ := A.rayleighQuotient_le_of_norm_mem_resolventSet (by simpa using hr')
    have hle : ‖A‖ ≤ ‖A‖ - ε := (A.norm_eq_iSup_rayleighQuotient hs).trans_le
      (ciSup_le fun x => by rw [abs_of_nonneg (hnn x)]; exact h x)
    exact (sub_lt_self _ hε).not_ge hle
  obtain ⟨w, hw⟩ := ((hc.hasEigenvalue_iff_mem_spectrum hnorm.ne').mpr hspec).exists_hasEigenvector
  exact ⟨hnorm, w, hw.2, hw.apply_eq_smul⟩

/-- Remove a finite invariant subspace. The largest eigenvalue on the remaining
orthogonal complement controls its entire Rayleigh quotient. -/
private theorem next_eigenpair (A : E →L[ℝ] E) (hc : IsCompactOperator A)
    (hs : A.IsSymmetric) (hp : ∀ x, x ≠ 0 → 0 < ⟪A x, x⟫)
    (V : Submodule ℝ E) [FiniteDimensional ℝ V] (htop : V ≠ ⊤)
    (hi : ∀ x ∈ V, A x ∈ V) :
    ∃ r > 0, ∃ w ∈ Vᗮ, w ≠ 0 ∧ A w = r • w ∧
      ∀ x ∈ Vᗮ, A.rayleighQuotient x ≤ r := by
  have ho : ∀ x ∈ Vᗮ, A x ∈ Vᗮ := by
    intro x hx y hy
    rw [← hs.apply_clm]
    exact hx _ (hi y hy)
  let B : Vᗮ →L[ℝ] Vᗮ := A.restrict ho
  have : Nontrivial Vᗮ := Submodule.nontrivial_iff_ne_bot.mpr
    (fun h => htop (Submodule.orthogonal_eq_bot_iff.mp h))
  have hb : ∀ x, x ≠ 0 → 0 < ⟪B x, x⟫ :=
    fun x hx => hp x (fun h => hx (Subtype.ext h))
  obtain ⟨hpos, w, hw, he⟩ := norm_eigenpair B (hc.restrict' ho) (hs.restrict_invariant ho) hb
  refine ⟨‖B‖, hpos, w, w.property, fun h => hw (Subtype.ext h), congrArg Subtype.val he, ?_⟩
  exact fun x hx => (abs_le.mp (B.rayleighQuotient_le_norm ⟨x, hx⟩)).2

private theorem leading_step (A : E →L[ℝ] E) (hc : IsCompactOperator A)
    (hs : A.IsSymmetric) (hp : ∀ x, x ≠ 0 → 0 < ⟪A x, x⟫)
    (hinf : ¬FiniteDimensional ℝ E) {V : Submodule ℝ E} {n : ℕ} {r : ℝ}
    (h : LeadingSpace A n V r) :
    ∃ w ∈ Vᗮ, w ≠ 0 ∧ A w = nthRayleigh (n + 1) A • w ∧
      LeadingSpace A (n + 1) (V ⊔ ℝ ∙ w) (nthRayleigh (n + 1) A) ∧
      0 < nthRayleigh (n + 1) A ∧ nthRayleigh (n + 1) A ≤ r ∧
      IsGreatest (rayleighBounds (n + 1) A) (nthRayleigh (n + 1) A) := by
  have := h.finite
  have htop : V ≠ ⊤ := by
    intro he
    apply hinf
    exact FiniteDimensional.of_surjective V.subtype (by
      rw [← LinearMap.range_eq_top, range_subtype, he])
  obtain ⟨s, hpos, w, hw, hw0, he, hm⟩ := next_eigenpair A hc hs hp V htop h.invariant
  obtain ⟨hW, hsr, hbest⟩ := extend_leading h hw hw0 he hm
  rw [show nthRayleigh (n + 1) A = s from hbest.csSup_eq]
  exact ⟨w, hw, hw0, he, hW, hpos, hsr, hbest⟩

private theorem leading_exists (A : E →L[ℝ] E) (hc : IsCompactOperator A)
    (hs : A.IsSymmetric) (hp : ∀ x, x ≠ 0 → 0 < ⟪A x, x⟫)
    (hinf : ¬FiniteDimensional ℝ E) (n : ℕ) :
    ∃ V r, LeadingSpace A n V r := by
  induction n with
  | zero => exact ⟨_, _, leading_bot A⟩
  | succ n ih =>
    obtain ⟨V, r, hV⟩ := ih
    obtain ⟨w, -, -, -, hW, -⟩ := leading_step A hc hs hp hinf hV
    exact ⟨_, _, hW⟩

/-- On an infinite-dimensional real Hilbert space, every one-based max–min
value of a compact, symmetric, strictly positive operator is a positive eigenvalue.
The supremum is attained on an n-dimensional subspace. -/
theorem nthRayleigh_spec (A : E →L[ℝ] E) (hc : IsCompactOperator A)
    (hs : A.IsSymmetric) (hp : ∀ x, x ≠ 0 → 0 < ⟪A x, x⟫)
    (hinf : ¬FiniteDimensional ℝ E) {n : ℕ} (hn : 0 < n) :
    0 < nthRayleigh n A ∧ (∃ w ≠ 0, A w = nthRayleigh n A • w) ∧
    IsGreatest (rayleighBounds n A) (nthRayleigh n A) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨V, r, hV⟩ := leading_exists A hc hs hp hinf k
  obtain ⟨w, -, hw0, he, -, hpos, -, hbest⟩ := leading_step A hc hs hp hinf hV
  exact ⟨hpos, ⟨w, hw0, he⟩, hbest⟩

/-- Adjacent eigenvalues are ordered and have orthogonal eigenvectors, even
in the presence of multiplicity. In particular, equality forces two independent
eigenvectors for the same eigenvalue. -/
theorem nthRayleigh_adjacent (A : E →L[ℝ] E) (hc : IsCompactOperator A)
    (hs : A.IsSymmetric) (hp : ∀ x, x ≠ 0 → 0 < ⟪A x, x⟫)
    (hinf : ¬FiniteDimensional ℝ E) {n : ℕ} (hn : 0 < n) :
    nthRayleigh (n + 1) A ≤ nthRayleigh n A ∧
    ∃ x ≠ 0, ∃ y ≠ 0, ⟪x, y⟫ = 0 ∧ A x = nthRayleigh n A • x ∧
      A y = nthRayleigh (n + 1) A • y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨V, r, hV⟩ := leading_exists A hc hs hp hinf k
  obtain ⟨x, -, hx, hex, hW, -⟩ := leading_step A hc hs hp hinf hV
  obtain ⟨y, hyo, hy, hey, -, -, hle, -⟩ := leading_step A hc hs hp hinf hW
  exact ⟨hle, x, hx, y, hy, hyo x (mem_sup_right (mem_span_singleton_self x)), hex, hey⟩

/-- A single functional detecting the nonzero eigenvectors at index n already
rules out a collision with the next eigenvalue. -/
theorem nthRayleigh_succ_lt (A : E →L[ℝ] E) (hc : IsCompactOperator A)
    (hs : A.IsSymmetric) (hp : ∀ x, x ≠ 0 → 0 < ⟪A x, x⟫)
    (hinf : ¬FiniteDimensional ℝ E) {n : ℕ} (hn : 0 < n) (ℓ : E →L[ℝ] ℝ)
    (hnz : ∀ w, w ≠ 0 → A w = nthRayleigh n A • w → ℓ w ≠ 0) :
    nthRayleigh (n + 1) A < nthRayleigh n A := by
  obtain ⟨hle, x, hx, y, hy, hxy, hex, hey⟩ := nthRayleigh_adjacent A hc hs hp hinf hn
  refine lt_of_le_of_ne hle fun heq => ?_
  rw [heq] at hey
  have h := congrArg (fun z : E => ⟪x, z⟫) (eigenvector_proportional hnz hex hey)
  simp only [real_inner_smul_right, hxy, mul_zero, real_inner_self_eq_norm_sq] at h
  exact (mul_ne_zero (hnz y hy hey) (pow_ne_zero _ (norm_ne_zero_iff.mpr hx))) h.symm

/-- Strict ordering on the positive indices follows from nonvanishing on each
positive eigenspace away from the origin. -/
theorem strictAntiOn_nthRayleigh (A : E →L[ℝ] E) (hc : IsCompactOperator A)
    (hs : A.IsSymmetric) (hp : ∀ x, x ≠ 0 → 0 < ⟪A x, x⟫)
    (hinf : ¬FiniteDimensional ℝ E) (ℓ : E →L[ℝ] ℝ)
    (hnz : ∀ r : ℝ, 0 < r → ∀ w, w ≠ 0 → A w = r • w → ℓ w ≠ 0) :
    StrictAntiOn (fun n => nthRayleigh n A) (Set.Ioi 0) := by
  refine strictAntiOn_of_succ_lt Set.ordConnected_Ioi fun n _ hn _ => ?_
  exact nthRayleigh_succ_lt A hc hs hp hinf hn ℓ
    (hnz (nthRayleigh n A) (nthRayleigh_spec A hc hs hp hinf (n := n) hn).1)

/-- Compactness forces the ordered eigenvalues to tend to zero. The span of a
finite ε-net for the image of the unit ball removes all Rayleigh levels above ε. -/
theorem nthRayleigh_tendsto_zero (A : E →L[ℝ] E) (hc : IsCompactOperator A)
    (hs : A.IsSymmetric) (hp : ∀ x, x ≠ 0 → 0 < ⟪A x, x⟫)
    (hinf : ¬FiniteDimensional ℝ E) :
    Tendsto (fun n => nthRayleigh n A) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun ε hε => ?_⟩
  · exact (eventually_gt_atTop 0).mono fun n hn =>
      ha.trans (nthRayleigh_spec A hc hs hp hinf hn).1
  obtain ⟨K, hK, hsub⟩ := hc.image_closedBall_subset_compact 1
  obtain ⟨S, hS, hcov⟩ := Metric.totallyBounded_iff.mp hK.totallyBounded ε hε
  let V := span ℝ S
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hS
  refine (eventually_gt_atTop (finrank ℝ V)).mono fun n hn => ?_
  obtain ⟨W, hW, hd, hl⟩ := (nthRayleigh_spec A hc hs hp hinf
    ((Nat.zero_le _).trans_lt hn)).2.2.1
  obtain ⟨x, hx, hx0, hxo⟩ := exists_orthogonal_vector V W (by rwa [hd])
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by
    have hx' := norm_pos_iff.mpr hx0
    rw [show u = ‖x‖⁻¹ • x from rfl, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hx').le,
      inv_mul_cancel₀ hx'.ne']
  have huo : u ∈ Vᗮ := Vᗮ.smul_mem _ hxo
  have huW : u ∈ W := W.smul_mem _ hx
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hmem : A u ∈ K := hsub ⟨u, by simp [hu], rfl⟩
  obtain ⟨y, hy, hdist⟩ := Set.mem_iUnion₂.mp (hcov hmem)
  have hnorm : ‖A u - y‖ < ε := by simpa only [Metric.mem_ball, dist_eq_norm_sub] using hdist
  refine (hl u huW hu0).trans_lt ?_
  change ⟪A u, u⟫ / ‖u‖ ^ 2 < ε
  have ho : ⟪y, u⟫ = 0 := huo _ (subset_span hy)
  have hb := real_inner_le_norm (A u - y) u
  rw [inner_sub_left, ho, sub_zero, hu, mul_one] at hb
  rw [hu, one_pow, div_one]
  exact hb.trans_lt hnorm

/-- No eigenvalue can be skipped. An omitted eigenvector would remain in every
successive orthogonal complement, contradicting decay of the max–min values.
This part does not require simplicity. -/
theorem nthRayleigh_exhaustive (A : E →L[ℝ] E) (hc : IsCompactOperator A)
    (hs : A.IsSymmetric) (hp : ∀ x, x ≠ 0 → 0 < ⟪A x, x⟫)
    (hinf : ¬FiniteDimensional ℝ E) {r : ℝ} {x : E} (hx : x ≠ 0) (he : A x = r • x) :
    ∃ n > 0, nthRayleigh n A = r := by
  have hr : 0 < r := by
    have h := hp x hx
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq] at h
    exact (mul_pos_iff_of_pos_right (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))).mp h
  by_contra hskip
  have hcut (n : ℕ) : ∃ V s, LeadingSpace A n V s ∧ x ∈ Vᗮ ∧
      (0 < n → s = nthRayleigh n A) := by
    induction n with
    | zero => exact ⟨_, _, leading_bot A, by simp, fun h => (Nat.lt_irrefl _ h).elim⟩
    | succ n ih =>
      obtain ⟨V, s, hV, hxo, -⟩ := ih
      obtain ⟨w, -, -, hew, hW, -⟩ := leading_step A hc hs hp hinf hV
      have hne : nthRayleigh (n + 1) A ≠ r := fun e => hskip ⟨_, Nat.succ_pos _, e⟩
      have hwx := inner_eq_zero_of_distinct_eigenvalues hs hew he hne
      refine ⟨_, _, hW, ?_, fun _ => rfl⟩
      rw [← inf_orthogonal]
      exact ⟨hxo, mem_orthogonal_singleton_iff_inner_right.mpr hwx⟩
  obtain ⟨n, hn, hsmall⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    ((nthRayleigh_tendsto_zero A hc hs hp hinf).eventually_lt_const hr)).exists
  obtain ⟨V, s, hV, hxo, hval⟩ := hcut n
  have hle := hV.upper x hxo
  rw [rayleigh_eq_of_eigenpair hx he, hval hn] at hle
  exact hsmall.not_ge hle

/-- With a nonvanishing orientation functional every eigenvalue has exactly
one positive index. -/
theorem existsUnique_nthRayleigh_eq (A : E →L[ℝ] E) (hc : IsCompactOperator A)
    (hs : A.IsSymmetric) (hp : ∀ x, x ≠ 0 → 0 < ⟪A x, x⟫)
    (hinf : ¬FiniteDimensional ℝ E) (ℓ : E →L[ℝ] ℝ)
    (hnz : ∀ r : ℝ, 0 < r → ∀ w, w ≠ 0 → A w = r • w → ℓ w ≠ 0)
    {r : ℝ} {x : E} (hx : x ≠ 0) (he : A x = r • x) :
    ∃! n, 0 < n ∧ nthRayleigh n A = r := by
  obtain ⟨n, hn, hval⟩ := nthRayleigh_exhaustive A hc hs hp hinf hx he
  refine ⟨n, ⟨hn, hval⟩, ?_⟩
  rintro m ⟨hm, hmval⟩
  exact (strictAntiOn_nthRayleigh A hc hs hp hinf ℓ hnz).injOn hm hn (hmval.trans hval.symm)

/-- Identify the max–min index from a complete, strictly ordered eigenfamily.
The family starts at zero, so its k-th member gives the (k+1)-st eigenvalue.
Completeness here means that the only vector orthogonal to every member is zero. -/
theorem nthRayleigh_eq_of_complete_eigenfamily (A : E →L[ℝ] E)
    (hc : IsCompactOperator A) (hs : A.IsSymmetric) (hp : ∀ x, x ≠ 0 → 0 < ⟪A x, x⟫)
    (u : ℕ → E) (r : ℕ → ℝ) (hr : StrictAnti r)
    (hu : ∀ i, u i ≠ 0) (he : ∀ i, A (u i) = r i • u i)
    (htotal : ∀ x, (∀ i, ⟪u i, x⟫ = 0) → x = 0) (k : ℕ) :
    nthRayleigh (k + 1) A = r k := by
  -- At step m the first m members lie in V and the remaining ones in Vᗮ.
  have hflag (m : ℕ) : ∃ V s, LeadingSpace A m V s ∧
      (∀ i < m, u i ∈ V) ∧ (∀ i ≥ m, u i ∈ Vᗮ) ∧
      (0 < m → nthRayleigh m A = r (m - 1)) := by
    induction m with
    | zero => exact ⟨_, _, leading_bot A, by simp, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨V, s, hV, hpre, hpost, -⟩ := ih
      have := hV.finite
      have htop : V ≠ ⊤ := by
        intro htop
        have hmem : u m ∈ V := by rw [htop]; exact mem_top
        exact hu m (inner_self_eq_zero.mp (hpost m le_rfl _ hmem))
      obtain ⟨a, -, w, hw, hw0, hew, hm⟩ := next_eigenpair A hc hs hp V htop hV.invariant
      -- A larger eigenvalue on Vᗮ would give a vector orthogonal to the whole family.
      have ha : a ≤ r m := by
        by_contra! hlt
        apply hw0
        apply htotal
        intro i
        rcases lt_or_ge i m with hi | hi
        · exact hw _ (hpre i hi)
        · exact inner_eq_zero_of_distinct_eigenvalues hs (he i) hew
            ((hr.antitone hi).trans_lt hlt).ne
      obtain ⟨hW, -, hbest⟩ := extend_leading hV (hpost m le_rfl) (hu m) (he m)
        (fun x hx => (hm x hx).trans ha)
      refine ⟨_, _, hW, ?_, ?_, fun _ => hbest.csSup_eq⟩
      · intro i hi
        rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with h | h
        · rw [h]
          exact mem_sup_right (mem_span_singleton_self _)
        · exact mem_sup_left (hpre _ h)
      · intro i hi
        rw [← inf_orthogonal]
        refine ⟨hpost i (Nat.le_of_succ_le hi), mem_orthogonal_singleton_iff_inner_right.mpr ?_⟩
        exact inner_eq_zero_of_distinct_eigenvalues hs (he m) (he i) (hr hi).ne'
  obtain ⟨_, _, _, _, _, hval⟩ := hflag (k + 1)
  exact hval (Nat.succ_pos _)

end Compact

/-- An infinite sequence of eigenvectors with distinct eigenvalues already
witnesses infinite dimension. Completeness of the family is unnecessary. -/
theorem infiniteDimensional_of_eigenfamily (A : E →L[ℝ] E)
    (u : ℕ → E) (r : ℕ → ℝ) (hr : StrictAnti r)
    (hu : ∀ i, u i ≠ 0) (he : ∀ i, A (u i) = r i • u i) :
    ¬FiniteDimensional ℝ E := by
  intro h
  apply Module.Finite.not_linearIndependent_of_infinite (R := ℝ) u
  exact Module.End.eigenvectors_linearIndependent' A.toLinearMap r hr.injective u
    fun i => ⟨Module.End.mem_eigenspace_iff.mpr (he i), hu i⟩

/-- Any nonzero eigenvector at the indicated max–min level is a nonzero
multiple of the corresponding member of the complete eigenfamily. -/
theorem nthRayleigh_eigenvector_eq_smul [CompleteSpace E] (A : E →L[ℝ] E)
    (hc : IsCompactOperator A) (hs : A.IsSymmetric) (hp : ∀ x, x ≠ 0 → 0 < ⟪A x, x⟫)
    (u : ℕ → E) (r : ℕ → ℝ) (hr : StrictAnti r)
    (hu : ∀ i, u i ≠ 0) (he : ∀ i, A (u i) = r i • u i)
    (htotal : ∀ x, (∀ i, ⟪u i, x⟫ = 0) → x = 0) (k : ℕ)
    {x : E} (hx : x ≠ 0) (hex : A x = nthRayleigh (k + 1) A • x) :
    ∃ a : ℝ, a ≠ 0 ∧ x = a • u k := by
  rw [nthRayleigh_eq_of_complete_eigenfamily A hc hs hp u r hr hu he htotal k] at hex
  let a := ⟪u k, x⟫ / ⟪u k, u k⟫
  have ha : x = a • u k := by
    apply sub_eq_zero.mp
    apply htotal
    intro i
    rw [inner_sub_right, real_inner_smul_right]
    by_cases hi : i = k
    · subst i
      exact sub_eq_zero.mpr (div_mul_cancel₀ _ (inner_self_ne_zero.mpr (hu k))).symm
    · have hne := hr.injective.ne hi
      rw [inner_eq_zero_of_distinct_eigenvalues hs (he i) hex hne,
        inner_eq_zero_of_distinct_eigenvalues hs (he i) (he k) hne, mul_zero, sub_zero]
  exact ⟨a, fun h => hx (by rw [ha, h, zero_smul]), ha⟩

end Breakwater

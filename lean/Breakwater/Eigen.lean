module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Topology.UnitInterval

/-!
# Continuity of oriented eigenvectors

The same real functional which detects every nonzero eigenvector also gives an
orientation. Compactness at the limiting parameter suffices to pass to the limit.
-/

public section

namespace Breakwater

open Topology
open Filter hiding map_smul

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An eigenvector in the kernel of the functional would contradict nonvanishing.
Applying this to a linear combination gives proportionality without a simplicity hypothesis. -/
theorem eigenvector_proportional {A : E →L[ℝ] E} {μ : ℝ} {ℓ : E →L[ℝ] ℝ} {x y : E}
    (hnz : ∀ w, w ≠ 0 → A w = μ • w → ℓ w ≠ 0)
    (hx : A x = μ • x) (hy : A y = μ • y) :
    ℓ x • y = ℓ y • x := by
  apply sub_eq_zero.mp
  by_contra h
  apply hnz _ h
  · rw [map_sub, map_smul, map_smul, hx, hy, smul_sub,
      smul_comm μ (ℓ x), smul_comm μ (ℓ y)]
  · rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm, sub_self]

/-- Weak orientation on the second vector suffices, as needed when taking limits. -/
theorem oriented_unit_eigenvector_unique {A : E →L[ℝ] E} {μ : ℝ} {ℓ : E →L[ℝ] ℝ}
    {x y : E} (hnz : ∀ w, w ≠ 0 → A w = μ • w → ℓ w ≠ 0)
    (hx : A x = μ • x) (hy : A y = μ • y) (nx : ‖x‖ = 1) (ny : ‖y‖ = 1)
    (px : 0 < ℓ x) (py : 0 ≤ ℓ y) : x = y := by
  have he := eigenvector_proportional hnz hx hy
  have hs := congrArg norm he
  rw [norm_smul, norm_smul, Real.norm_of_nonneg px.le, Real.norm_of_nonneg py,
    nx, ny, mul_one, mul_one] at hs
  rw [← hs] at he
  exact (smul_right_inj px.ne').mp he.symm

/-- Along an ultrafilter, unit eigenvectors have a limit if the limiting operator
is compact and the limiting eigenvalue is nonzero. No orientation is needed here. -/
theorem exists_eigenvector_limit {ι : Type*} (U : Ultrafilter ι)
    {A : ι → E →L[ℝ] E} {μ : ι → ℝ} {v : ι → E} {B : E →L[ℝ] E} {r : ℝ}
    (hA : Tendsto A U (𝓝 B)) (hB : IsCompactOperator B)
    (hμ : Tendsto μ U (𝓝 r)) (hr : r ≠ 0)
    (hv : ∀ s, ‖v s‖ = 1) (he : ∀ s, A s (v s) = μ s • v s) :
    ∃ w, Tendsto v U (𝓝 w) ∧ ‖w‖ = 1 ∧ B w = r • w := by
  -- Freeze the operator so that a single compact set contains all images.
  obtain ⟨K, hK, hsub⟩ := hB.image_closedBall_subset_compact 1
  have hmem : K ∈ U.map (fun s => B (v s)) := by
    change ∀ᶠ s in (U : Filter ι), B (v s) ∈ K
    exact Eventually.of_forall fun s => hsub ⟨v s, by simp [hv s], rfl⟩
  obtain ⟨y, -, hy⟩ := hK.ultrafilter_le_nhds' _ hmem
  change Tendsto (fun s => B (v s)) U (𝓝 y) at hy
  -- The error tends to zero in norm even before we know that v converges.
  have hd : Tendsto (fun s => A s (v s) - B (v s)) U (𝓝 0) := by
    refine squeeze_zero_norm ?_ (tendsto_iff_norm_sub_tendsto_zero.mp hA)
    intro s
    simpa only [sub_apply, hv, mul_one] using (A s - B).le_opNorm (v s)
  have him : Tendsto (fun s => A s (v s)) U (𝓝 y) := by
    simpa only [sub_add_cancel, zero_add] using hd.add hy
  have hw : Tendsto v U (𝓝 (r⁻¹ • y)) := by
    refine ((hμ.inv₀ hr).smul him).congr' ?_
    exact (hμ.eventually_ne hr).mono fun s hs => by simp only [he, inv_smul_smul₀ hs]
  refine ⟨_, hw, tendsto_nhds_unique_of_forall hw.norm tendsto_const_nhds hv, ?_⟩
  exact (tendsto_nhds_unique ((B.continuous.tendsto _).comp hw) hy).trans
    (tendsto_nhds_unique_of_forall him (hμ.smul hw) he)

/-- Oriented unit eigenvectors vary continuously. The parameter space can in
particular be the closed unit interval, and the normed space need not be complete. -/
theorem continuous_oriented_eigenvector {T : Type*} [TopologicalSpace T]
    (A : T → E →L[ℝ] E) (μ : T → ℝ) (v : T → E) (ℓ : T → E →L[ℝ] ℝ)
    (hA : Continuous A) (hc : ∀ t, IsCompactOperator (A t))
    (hμ : Continuous μ) (hp : ∀ t, 0 < μ t)
    (hv : ∀ t, ‖v t‖ = 1) (he : ∀ t, A t (v t) = μ t • v t)
    (hℓ : Continuous ℓ) (ho : ∀ t, 0 < ℓ t (v t))
    (hnz : ∀ t w, w ≠ 0 → A t w = μ t • w → ℓ t w ≠ 0) :
    Continuous v := by
  refine continuous_iff_ultrafilter.mpr fun t U hU => ?_
  obtain ⟨w, hw, nw, ew⟩ := exists_eigenvector_limit U ((hA.tendsto t).mono_left hU)
    (hc t) ((hμ.tendsto t).mono_left hU) (hp t).ne' hv he
  have hl : Tendsto (fun s => ℓ s (v s)) U (𝓝 (ℓ t w)) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (ℓ t, w)).comp
      (((hℓ.tendsto t).mono_left hU).prodMk_nhds hw)
  have hw' := oriented_unit_eigenvector_unique (hnz t) (he t) ew (hv t) nw
    (ho t) (ge_of_tendsto' hl fun s => (ho s).le)
  rwa [hw']

/-- For the deformation on the unit interval, pointwise existence suffices.
Normalize and orient each eigenvector independently, then obtain continuity and
uniqueness of the resulting branch. -/
theorem exists_unique_continuous_oriented_eigenvector
    (A : unitInterval → E →L[ℝ] E) (μ : unitInterval → ℝ)
    (ℓ : unitInterval → E →L[ℝ] ℝ)
    (hA : Continuous A) (hc : ∀ t, IsCompactOperator (A t))
    (hμ : Continuous μ) (hp : ∀ t, 0 < μ t)
    (hex : ∀ t, ∃ w ≠ 0, A t w = μ t • w) (hℓ : Continuous ℓ)
    (hnz : ∀ t w, w ≠ 0 → A t w = μ t • w → ℓ t w ≠ 0) :
    ∃! v : unitInterval → E, Continuous v ∧
      ∀ t, ‖v t‖ = 1 ∧ A t (v t) = μ t • v t ∧ 0 < ℓ t (v t) := by
  have hunit (t : unitInterval) :
      ∃ x, ‖x‖ = 1 ∧ A t x = μ t • x ∧ 0 < ℓ t x := by
    obtain ⟨u, hu, he⟩ := hex t
    obtain ⟨w, hw, hpos⟩ : ∃ w, A t w = μ t • w ∧ 0 < ℓ t w := by
      rcases lt_or_gt_of_ne (hnz t u hu he) with h | h
      · exact ⟨-u, by rw [map_neg, he, smul_neg], by rw [map_neg]; exact neg_pos.mpr h⟩
      · exact ⟨u, he, h⟩
    have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr fun h => by simp [h] at hpos
    refine ⟨‖w‖⁻¹ • w, ?_, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hw0).le, inv_mul_cancel₀ hw0.ne']
    · rw [map_smul, hw, smul_comm]
    · rw [map_smul, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hw0) hpos
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice hunit
  refine ⟨v, ⟨continuous_oriented_eigenvector A μ v ℓ hA hc hμ hp (fun t => (hv t).1)
    (fun t => (hv t).2.1) hℓ (fun t => (hv t).2.2) hnz, hv⟩, ?_⟩
  rintro u ⟨-, hu⟩
  funext t
  exact oriented_unit_eigenvector_unique (hnz t) (hu t).2.1 (hv t).2.1
    (hu t).1 (hv t).1 (hu t).2.2 (hv t).2.2.le

end Breakwater

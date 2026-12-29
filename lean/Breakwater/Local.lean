module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval

public section

open Set Filter Topology

namespace Breakwater

/-- A simple zero persists uniquely in arbitrarily small neighborhoods. At either
endpoint the pinned zero persists, and the same interior derivative test gives uniqueness. -/
theorem local_unique_zero (f d : unitInterval → ℝ → ℝ)
    (hf : ContinuousOn (fun q : unitInterval × ℝ => f q.1 q.2) (Set.univ ×ˢ Set.Icc 0 1))
    (hd : ContinuousOn (fun q : unitInterval × ℝ => d q.1 q.2) (Set.univ ×ˢ Set.Icc 0 1))
    (hder : ∀ t x, x ∈ Set.Ioo (0:ℝ) 1 → HasDerivAt (f t) (d t x) x)
    (h0 : ∀ t, f t 0 = 0) (h1 : ∀ t, f t 1 = 0)
    (hs : ∀ t x, x ∈ Set.Icc (0:ℝ) 1 → f t x = 0 → d t x ≠ 0)
    (t : unitInterval) (z : ℝ) (hz : z ∈ Set.Icc (0:ℝ) 1) (he : f t z = 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0:ℝ) ε, ∀ᶠ s in 𝓝 t,
      ∃! y : ℝ, y ∈ Set.Icc (0:ℝ) 1 ∧ |y-z| < δ ∧ f s y = 0 := by
  -- Orient the crossing so the derivative is positive throughout a relative rectangle.
  let c := d t z
  let g := fun s x => c * f s x
  have hc : c ≠ 0 := hs t z hz he
  have hpos : ∀ᶠ q in 𝓝[univ ×ˢ Icc (0 : ℝ) 1] (t, z), 0 < c * d q.1 q.2 :=
    ((hd (t, z) ⟨mem_univ _, hz⟩).const_mul c).tendsto.eventually_const_lt
      (mul_self_pos.mpr hc)
  rw [eventually_nhdsWithin_iff, nhds_prod_eq, Metric.eventually_prod_nhds_iff] at hpos
  obtain ⟨p, hp, r, hr, hbox⟩ := hpos
  obtain ⟨δ, hδ, hsmall⟩ := exists_between (lt_min hε hr)
  obtain ⟨hδε, hδr⟩ := lt_min_iff.mp hsmall
  refine ⟨δ, ⟨hδ, hδε⟩, ?_⟩
  let D := Icc (0 : ℝ) 1 ∩ Metric.ball z δ
  have hzD : z ∈ D := ⟨hz, Metric.mem_ball_self hδ⟩
  have hD : Convex ℝ D := (convex_Icc 0 1).inter (convex_ball z δ)
  have hcont (s : unitInterval) : ContinuousOn (g s) D :=
    (hf.const_mul c).comp (Continuous.prodMk_right s).continuousOn
      (fun _ hx => ⟨mem_univ _, hx.1⟩)
  have hmono : ∀ᶠ s in 𝓝 t, StrictMonoOn (g s) D := by
    filter_upwards [hp] with s hsp
    refine strictMonoOn_of_deriv_pos hD (hcont s) ?_
    intro x hx
    have hxD : x ∈ D := interior_subset hx
    have hxi : x ∈ Ioo (0 : ℝ) 1 := by
      rw [← interior_Icc]
      exact interior_mono (show D ⊆ Icc (0 : ℝ) 1 from inter_subset_left) hx
    rw [show deriv (g s) x = c * d s x from ((hder s x hxi).const_mul c).deriv]
    exact hbox hsp ((Metric.mem_ball.mp hxD.2).trans hδr) ⟨mem_univ _, hxD.1⟩
  have hex : ∀ᶠ s in 𝓝 t, ∃ y ∈ D, g s y = 0 := by
    rcases hz.1.eq_or_lt with h | hz₀
    · exact Eventually.of_forall fun s => ⟨z, hzD, by simp only [g, ← h, h0, mul_zero]⟩
    rcases hz.2.eq_or_lt with h | hz₁
    · exact Eventually.of_forall fun s => ⟨z, hzD, by simp only [g, h, h1, mul_zero]⟩
    -- For an interior zero choose fixed points on opposite sides, then vary the parameter.
    have hnb : D ∈ 𝓝 z := inter_mem (Icc_mem_nhds hz₀ hz₁) (Metric.ball_mem_nhds z hδ)
    obtain ⟨a, ha, haz⟩ := nonempty_nhds_inter_Iio hnb (not_isMin z)
    obtain ⟨b, hb, hzb⟩ := nonempty_nhds_inter_Ioi hnb (not_isMax z)
    have hzero : g t z = 0 := mul_eq_zero_of_right c he
    have hga : g t a < 0 := (hmono.self_of_nhds ha hzD haz).trans_eq hzero
    have hgb : 0 < g t b := hzero.symm.trans_lt (hmono.self_of_nhds hzD hb hzb)
    have hparam (x : ℝ) (hx : x ∈ D) : Continuous (fun s => g s x) :=
      (hf.const_mul c).comp_continuous (Continuous.prodMk_left x) (fun _ => ⟨mem_univ _, hx.1⟩)
    filter_upwards [(hparam a ha).continuousAt.tendsto.eventually_le_const hga,
      (hparam b hb).continuousAt.tendsto.eventually_const_le hgb] with s hsa hsb
    exact hD.isPreconnected.intermediate_value ha hb (hcont s) ⟨hsa, hsb⟩
  filter_upwards [hmono, hex] with s hm hexis
  obtain ⟨y, hy, hgy⟩ := hexis
  refine ⟨y, ⟨hy.1, hy.2, (mul_eq_zero_iff_left hc).mp hgy⟩, ?_⟩
  rintro x ⟨hx, hxδ, hfx⟩
  exact hm.injOn ⟨hx, hxδ⟩ hy ((mul_eq_zero_of_right c hfx).trans hgy.symm)

end Breakwater

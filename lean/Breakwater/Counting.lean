module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.UnitInterval
import Mathlib.Topology.LocallyConstant.Basic

/-! Constancy of the zero count for a continuous family with pinned endpoints. -/

public section

open Set Filter Topology

namespace Breakwater

/-- Any open set covering a fiber of a compact graph covers all sufficiently nearby fibers. -/
private theorem eventually_subset_of_compact_graph {Z : unitInterval → Set ℝ}
    (hg : IsCompact {q : unitInterval × ℝ | q.2 ∈ Z q.1})
    {u : unitInterval} {U : Set ℝ} (ho : IsOpen U) (hu : Z u ⊆ U) :
    ∀ᶠ v in 𝓝 u, Z v ⊆ U := by
  have hc := (hg.diff (ho.preimage continuous_snd)).image continuous_fst
  have hnot : u ∉ Prod.fst '' ({q : unitInterval × ℝ | q.2 ∈ Z q.1} \ Prod.snd ⁻¹' U) := by
    rintro ⟨⟨v, y⟩, ⟨hy, hbad⟩, he⟩
    change v = u at he
    subst v
    exact hbad (hu hy)
  refine (hc.isClosed.isOpen_compl.eventually_mem hnot).mono ?_
  intro v hv y hy
  by_contra h
  exact hv ⟨(v, y), ⟨hy, h⟩, rfl⟩

/-- Local uniqueness and persistence on the closed interval preserve the interior zero count
when both endpoints are pinned. -/
theorem pinned_count (f : unitInterval → ℝ → ℝ)
    (hf : ContinuousOn (fun q : unitInterval × ℝ => f q.1 q.2) (Set.univ ×ˢ Set.Icc 0 1))
    (h0 : ∀ t, f t 0 = 0) (h1 : ∀ t, f t 1 = 0)
    (hl : ∀ t z, z ∈ Set.Icc (0:ℝ) 1 → f t z = 0 → ∀ ε : ℝ, 0 < ε →
      ∃ δ ∈ Set.Ioo (0:ℝ) ε, ∀ᶠ s in 𝓝 t,
        ∃! y : ℝ, y ∈ Set.Icc (0:ℝ) 1 ∧ |y-z| < δ ∧ f s y = 0)
    (t s : unitInterval) :
    {x : ℝ | x ∈ Set.Ioo (0:ℝ) 1 ∧ f t x = 0}.Finite ∧
    {x : ℝ | x ∈ Set.Ioo (0:ℝ) 1 ∧ f t x = 0}.ncard =
    {x : ℝ | x ∈ Set.Ioo (0:ℝ) 1 ∧ f s x = 0}.ncard := by
  let Z (u : unitInterval) := {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ f u x = 0}
  have hg : IsCompact {q : unitInterval × ℝ | q.2 ∈ Z q.1} := by
    have hc : IsCompact ((univ : Set unitInterval) ×ˢ Icc (0 : ℝ) 1) :=
      isCompact_univ.prod isCompact_Icc
    have heq : {q : unitInterval × ℝ | q.2 ∈ Z q.1} =
        (univ ×ˢ Icc (0 : ℝ) 1) ∩ (fun q : unitInterval × ℝ => f q.1 q.2) ⁻¹' {0} := by
      ext q
      simp [Z]
    rw [heq]
    exact hc.of_isClosed_subset (hf.preimage_isClosed_of_isClosed hc.isClosed isClosed_singleton)
      inter_subset_left
  -- Choose the matching balls so that even doubling each radius still isolates its center.
  have hballs (u : unitInterval) (z : ℝ) (hz : z ∈ Z u) :
      ∃ r : ℝ, 0 < r ∧ (∀ w ∈ Z u, dist w z < r + r → w = z) ∧
        ∀ᶠ v in 𝓝 u, ∃! y : ℝ, y ∈ Z v ∧ y ∈ Metric.ball z r := by
    obtain ⟨R, hR, hbig⟩ := hl u z hz.1 hz.2 1 zero_lt_one
    obtain ⟨r, hr, hsmall⟩ := hl u z hz.1 hz.2 (R / 2) (half_pos hR.1)
    refine ⟨r, hr.1, ?_, ?_⟩
    · intro w hw hd
      have hd' : |w - z| < R := by
        rw [← Real.dist_eq]
        exact hd.trans ((add_lt_add hr.2 hr.2).trans_eq (add_halves R))
      exact hbig.self_of_nhds.unique ⟨hw.1, hd', hw.2⟩ ⟨hz.1, by simpa using hR.1, hz.2⟩
    · simpa only [Z, mem_ofPred_eq, Metric.mem_ball, Real.dist_eq, and_assoc, and_left_comm,
        and_comm] using hsmall
  have hfinite (u : unitInterval) : (Z u).Finite := by
    have hclosed : IsClosed (Z u) :=
      hg.isClosed.preimage (show Continuous (fun x : ℝ => (u, x)) from
        continuous_const.prodMk continuous_id)
    have hc : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
    apply (hc.of_isClosed_subset hclosed (fun _ hx => hx.1)).finite
    refine isDiscrete_iff_forall_mem_exists_isOpen.mpr ?_
    intro z hz
    obtain ⟨r, hr, hsep, -⟩ := hballs u z hz
    refine ⟨Metric.ball z r, Metric.isOpen_ball, eq_singleton_iff_unique_mem.mpr
      ⟨⟨Metric.mem_ball_self hr, hz⟩, ?_⟩⟩
    intro y hy
    exact hsep y hy.2 ((Metric.mem_ball.mp hy.1).trans_le (le_add_of_nonneg_right hr.le))
  have hloc : IsLocallyConstant fun u => (Z u).ncard := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr ?_
    intro u
    have : Finite (Z u) := (hfinite u).to_subtype
    let r (z : Z u) := (hballs u z z.2).choose
    have hr (z : Z u) := (hballs u z z.2).choose_spec
    let U := ⋃ z : Z u, Metric.ball (z : ℝ) (r z)
    have hcover : ∀ᶠ v in 𝓝 u, Z v ⊆ U := by
      refine eventually_subset_of_compact_graph hg (isOpen_iUnion fun _ => Metric.isOpen_ball) ?_
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr ⟨z, hz⟩).1⟩
    have hmatch : ∀ᶠ v in 𝓝 u, ∀ z : Z u, ∃! y, y ∈ Z v ∧ y ∈ Metric.ball (z : ℝ) (r z) :=
      eventually_all.mpr fun z => (hr z).2.2
    refine (hcover.and hmatch).mono ?_
    rintro v ⟨hsub, hm⟩
    let g (z : Z u) := (hm z).exists.choose
    have hmem (z : Z u) : g z ∈ Z v ∧ g z ∈ Metric.ball (z : ℝ) (r z) :=
      (hm z).exists.choose_spec
    symm
    refine Set.ncard_congr (fun x hx => g ⟨x, hx⟩) (fun x hx => (hmem ⟨x, hx⟩).1) ?_ ?_
    · intro x y hx hy he
      have hx' := Metric.mem_ball.mp (hmem ⟨x, hx⟩).2
      have hy' := Metric.mem_ball.mp (hmem ⟨y, hy⟩).2
      rw [he] at hx'
      have hd := (dist_triangle_left x y _).trans_lt (add_lt_add hx' hy')
      rcases le_total (r ⟨x, hx⟩) (r ⟨y, hy⟩) with h | h
      · exact (hr ⟨y, hy⟩).2.1 x hx (hd.trans_le (add_le_add h le_rfl))
      · rw [dist_comm] at hd
        exact ((hr ⟨x, hx⟩).2.1 y hy (hd.trans_le (add_le_add le_rfl h))).symm
    · intro y hy
      obtain ⟨z, hz⟩ := mem_iUnion.mp (hsub hy)
      exact ⟨z, z.2, (hm z).unique (hmem z) ⟨hy, hz⟩⟩
  -- Each fiber contains the same two distinct boundary zeros.
  let W (u : unitInterval) := {x : ℝ | x ∈ Ioo (0 : ℝ) 1 ∧ f u x = 0}
  have hsub (u) : W u ⊆ Z u := fun _ hx => ⟨Ioo_subset_Icc_self hx.1, hx.2⟩
  have hwfin (u) := (hfinite u).subset (hsub u)
  have hcount (u) : (Z u).ncard = (W u).ncard + 1 + 1 := by
    have heq : Z u = insert 0 (insert 1 (W u)) := by
      refine Set.Subset.antisymm ?_ (insert_subset ⟨unitInterval.zero_mem, h0 u⟩
        (insert_subset ⟨unitInterval.one_mem, h1 u⟩ (hsub u)))
      intro x hx
      rcases eq_or_lt_of_le hx.1.1 with h | h
      · exact Or.inl h.symm
      rcases eq_or_lt_of_le hx.1.2 with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨⟨h, h'⟩, hx.2⟩)
    rw [heq, ncard_insert_of_notMem (by simp [W]) ((hwfin u).insert 1),
      ncard_insert_of_notMem (by simp [W]) (hwfin u)]
  refine ⟨hwfin t, ?_⟩
  have h := hloc.apply_eq_of_preconnectedSpace t s
  change (Z t).ncard = (Z s).ncard at h
  rw [hcount, hcount] at h
  exact Nat.add_right_cancel (Nat.add_right_cancel h)

end Breakwater

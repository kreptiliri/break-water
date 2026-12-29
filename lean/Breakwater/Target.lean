module

public import Breakwater.Bridge
public import Breakwater.Dirichlet
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The Huang–Tong–Wei equation and its positive eigenvalue ranks

The target uses the whole-line formulas (3.1), (3.2) and (3.4). The space is
represented by zero extensions of primitives of even, mean-zero L² derivatives.
The rank counts distinct larger positive eigenvalues of this equation. It is
independent of the deformation, the Rayleigh quotient and the sine basis.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Real

namespace Breakwater
namespace HTW

/-- The supported representative of a Dirichlet vector in the basic class. -/
def profile (w : Dirichlet) : ℝ → ℝ :=
  (Icc (-1 : ℝ) 1).indicator (fun x => dirichletEval x w)

/-- The endpoint constant in HTW (3.2). -/
def c (f : ℝ → ℝ) : ℝ :=
  -(1 / π) * ∫ y, f y * Real.log |1 - y|

/-- HTW (3.1), with the indicator applied to the entire pinned expression. -/
def M (f : ℝ → ℝ) : ℝ → ℝ :=
  (Icc (-1 : ℝ) 1).indicator fun x =>
    -((1 / π) * (∫ y, f y * Real.log |x - y|) + c f * x)

/-- HTW (3.4), pointwise on the whole line. -/
def Equation (r : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x, r * f x = M f x

/-- Membership in the basic space, nontriviality and the literal equation.
There is no smoothness, orientation or normalization hypothesis. -/
def Eigenfunction (r : ℝ) (f : ℝ → ℝ) : Prop :=
  (∃ w : Dirichlet, profile w = f) ∧ f ≠ 0 ∧ Equation r f

def Eigenvalue (r : ℝ) : Prop := ∃ f, Eigenfunction r f

/-- Distinct positive eigenvalues strictly larger than the candidate. -/
def larger (r : ℝ) : Set ℝ := {s | r < s ∧ 0 < s ∧ Eigenvalue s}

/-- One-based descending rank. Finiteness is explicit since `ncard` alone
does not distinguish an infinite set from the empty set. -/
def PositiveRank (n : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ Eigenvalue r ∧ (larger r).Finite ∧ n = (larger r).ncard + 1

/-- Every positive rank occurs once. Every eigenfunction belongs to one of
these ranks and has the predicted number of simple interior zeros. Simplicity
also holds at all zeros on the closed interval, with inward endpoint slopes. -/
structure Conclusion : Prop where
  ranked : ∀ n : ℕ, 0 < n → ∃! r, PositiveRank n r
  classify : ∀ r f, Eigenfunction r f → ∃! n, PositiveRank n r
  zeros : ∀ n r f, PositiveRank n r → Eigenfunction r f → PinnedZeroConclusion n f

theorem profile_of_mem (w : Dirichlet) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    profile w x = dirichletEval x w :=
  indicator_of_mem hx _

/-- The primitive is already zero outside the interval by the zero mean
of its derivative. Thus the whole-line and supported representatives agree. -/
theorem profile_eq (w : Dirichlet) : profile w = fun x => dirichletEval x w := by
  funext x
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · exact profile_of_mem w hx
  rw [profile, indicator_of_notMem hx]
  rcases not_and_or.mp hx with h | h
  · exact (dirichletEval_eq_zero_of_le_neg_one w (le_of_not_ge h)).symm
  · exact (dirichletEval_eq_zero_of_one_le w (le_of_not_ge h)).symm

/-- The profiles in the HTW equation are exactly the supported odd primitives
of global L² functions, with the increment identity on every real interval. -/
theorem exists_profile_iff (f : ℝ → ℝ) :
    (∃ w : Dirichlet, profile w = f) ↔
      (∀ x, f (-x) = -f x) ∧ (∀ x ∉ Icc (-1 : ℝ) 1, f x = 0) ∧
      ∃ g : ℝ → ℝ, MemLp g 2 volume ∧ ∀ a b, f b - f a = ∫ x in a..b, g x := by
  simp_rw [profile_eq]
  exact exists_dirichlet_iff f

/-- A basic-class profile is the zero extension of the ordinary integral
from zero of its L² derivative. -/
theorem profile_eq_intervalIntegral (w : Dirichlet) :
    profile w = (Icc (-1 : ℝ) 1).indicator (fun x =>
      ∫ y in (0 : ℝ)..x, dirichletInclusion w y) := by
  funext x
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [profile_of_mem w hx, indicator_of_mem hx, dirichletEval_eq x hx w]
  · simp [profile, hx]

theorem profile_injective : Function.Injective profile := by
  intro u v h
  by_contra hne
  obtain ⟨x, -, hx⟩ := dirichletEval_separates _ (sub_ne_zero.mpr hne)
  rw [profile_eq, profile_eq] at h
  exact hx (by rw [map_sub, sub_eq_zero]; exact congrFun h x)

@[simp] theorem profile_zero : profile 0 = 0 := by
  rw [profile_eq]
  exact funext fun x => map_zero (dirichletEval x)

theorem profile_ne_zero_iff (w : Dirichlet) : profile w ≠ 0 ↔ w ≠ 0 := by
  rw [← profile_zero, Ne, profile_injective.eq_iff]

theorem profile_mul_log (w : Dirichlet) (x : ℝ) :
    (fun y => profile w y * Real.log |x - y|) =
      (Icc (-1 : ℝ) 1).indicator (fun y => dirichletEval y w * Real.log |x - y|) := by
  funext y
  exact (Set.indicator_mul_left _ _ (fun y => Real.log |x - y|)).symm

/-- The whole-line integrals defining `M` and `c` converge for every profile,
including when the logarithmic pole is at either endpoint. -/
theorem integrable_profile_mul_log (w : Dirichlet) (x : ℝ) :
    Integrable (fun y => profile w y * Real.log |x - y|) := by
  rw [profile_mul_log, integrable_indicator_iff measurableSet_Icc]
  have hi : IntegrableOn (fun y => Real.log |x - y|) (Icc (-1 : ℝ) 1) := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    simpa only [Real.log_abs, sub_sub_cancel] using
      (intervalIntegral.intervalIntegrable_log' (a := x - -1) (b := x - 1)).comp_sub_left x
  exact IntegrableOn.continuousOn_mul
    (continuousOn_dirichletEval.clm_apply continuousOn_const) hi isCompact_Icc

theorem integral_profile (w : Dirichlet) (x : ℝ) :
    (∫ y, profile w y * Real.log |x - y|) =
      ∫ y in Icc (-1 : ℝ) 1, Real.log |x - y| * dirichletEval y w := by
  rw [profile_mul_log, integral_indicator measurableSet_Icc]
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

theorem c_profile (w : Dirichlet) :
    c (profile w) = logPotential 0 (fun y => dirichletEval y w) 1 := by
  rw [c, integral_profile, logPotential_zero_param]

theorem M_profile (w : Dirichlet) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    M (profile w) x = pinnedLogPotential 0 (fun y => dirichletEval y w) x := by
  rw [M, indicator_of_mem hx, c_profile, integral_profile,
    pinnedLogPotential, logPotential_zero_param _ x]
  ring

/-- The equation also holds off the interval, where both sides vanish. -/
theorem equation_iff (r : ℝ) (w : Dirichlet) :
    Equation r (profile w) ↔ ∀ x ∈ Icc (-1 : ℝ) 1,
      pinnedLogPotential 0 (fun y => dirichletEval y w) x = r * dirichletEval x w := by
  constructor
  · intro h x hx
    rw [← M_profile w hx, ← h x, profile_of_mem w hx]
  · intro h x
    by_cases hx : x ∈ Icc (-1 : ℝ) 1
    · rw [profile_of_mem w hx, M_profile w hx, h x hx]
    · simp [M, profile, hx]

theorem Eigenfunction.odd {r : ℝ} {f : ℝ → ℝ} (h : Eigenfunction r f) (x : ℝ) :
    f (-x) = -f x := by
  obtain ⟨⟨w, rfl⟩, -⟩ := h
  rw [profile_eq]
  exact dirichletEval_odd_all w x

theorem Eigenfunction.pinned {r : ℝ} {f : ℝ → ℝ} (h : Eigenfunction r f) :
    f (-1) = 0 ∧ f 0 = 0 ∧ f 1 = 0 := by
  obtain ⟨⟨w, rfl⟩, -⟩ := h
  rw [profile_eq]
  exact ⟨dirichletEval_eq_zero_of_le_neg_one w le_rfl, dirichletEval_zero w, dirichletEval_pinned w⟩

/-- The classification covers all real candidates, hence rules out zero and
negative eigenvalues even though the rank counts only positive ones. -/
theorem Conclusion.eigenvalue_pos (h : Conclusion) {r : ℝ} (he : Eigenvalue r) : 0 < r := by
  obtain ⟨f, hf⟩ := he
  obtain ⟨_, hn, -⟩ := h.classify r f hf
  exact hn.1

theorem Conclusion.exists_eigenfunction (h : Conclusion) {n : ℕ} (hn : 0 < n) :
    ∃ r f, PositiveRank n r ∧ Eigenfunction r f ∧ PinnedZeroConclusion n f := by
  obtain ⟨r, hr, -⟩ := h.ranked n hn
  obtain ⟨f, hf⟩ := hr.2.1
  exact ⟨r, f, hr, hf, h.zeros n r f hr hf⟩

theorem PositiveRank.unique {n m : ℕ} {r : ℝ}
    (hn : PositiveRank n r) (hm : PositiveRank m r) : n = m :=
  hn.2.2.2.trans hm.2.2.2.symm

section Enumeration

variable {e : ℕ → ℝ} (hstrict : StrictAntiOn e (Ioi 0))
  (hpos : ∀ k, 0 < k → 0 < e k)
  (hexact : ∀ r, Eigenvalue r ↔ ∃ k, 0 < k ∧ e k = r)

include hstrict hpos hexact

/-- The earlier positive indices account for all and only the larger values. -/
theorem larger_eq_image {n : ℕ} (hn : 0 < n) :
    larger (e n) = e '' Ioo 0 n := by
  ext r
  constructor
  · rintro ⟨hr, -, he⟩
    obtain ⟨k, hk, rfl⟩ := (hexact r).mp he
    exact ⟨k, ⟨hk, (hstrict.lt_iff_gt hn hk).mp hr⟩, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨hstrict hk.1 hn hk.2, hpos k hk.1, (hexact _).mpr ⟨k, hk.1, rfl⟩⟩

theorem positiveRank_of_index {n : ℕ} (hn : 0 < n) : PositiveRank n (e n) := by
  refine ⟨hpos n hn, (hexact _).mpr ⟨n, hn, rfl⟩, ?_, ?_⟩
  · rw [larger_eq_image hstrict hpos hexact hn]
    exact (finite_Ioo _ _).image _
  · have hi : InjOn e (Ioo 0 n) := hstrict.injOn.mono Ioo_subset_Ioi_self
    rw [larger_eq_image hstrict hpos hexact hn, hi.ncard_image, ← Finset.coe_Ioo,
      ncard_coe_finset, Nat.card_Ioo, Nat.sub_zero, Nat.sub_add_cancel hn]

/-- Transfer a spectral enumeration to the intrinsic, finite-cardinality rank. -/
theorem positiveRank_iff (n : ℕ) (r : ℝ) :
    PositiveRank n r ↔ 0 < n ∧ e n = r := by
  constructor
  · intro h
    obtain ⟨k, hk, rfl⟩ := (hexact r).mp h.2.1
    rw [h.unique (positiveRank_of_index hstrict hpos hexact hk)]
    exact ⟨hk, rfl⟩
  · rintro ⟨hn, rfl⟩
    exact positiveRank_of_index hstrict hpos hexact hn

end Enumeration
end HTW

namespace PinnedSmoothing

variable {A : unitInterval → Dirichlet →L[ℝ] Dirichlet}
  (R : PinnedSmoothing A) (hev : R.ev = dirichletEval)
  (hrep : R.RealizesLog) (hs : R.LogSpectrum)

include hev hrep

/-- The whole-line operator carries every supported input to the profile of
the energy-space output. This equality holds away from the support as well. -/
theorem htw_M_profile (w : Dirichlet) :
    HTW.M (HTW.profile w) = HTW.profile (A 0 w) := by
  funext x
  by_cases hx : x ∈ Icc (-1 : ℝ) 1
  · rw [HTW.M_profile w hx, HTW.profile_of_mem (A 0 w) hx, ← hev, hrep 0 w x hx]
  · simp [HTW.M, HTW.profile, hx]

/-- At the line parameter a whole-line solution is exactly an eigenvector
in derivative coordinates, with the same scalar. -/
theorem htw_equation_iff (r : ℝ) (w : Dirichlet) :
    HTW.Equation r (HTW.profile w) ↔ A 0 w = r • w := by
  rw [HTW.equation_iff, ← hev]
  exact R.log_equation_iff hrep 0 w r

include hs

/-- Exhaustion uses the classification of arbitrary pointwise solutions.
Existence uses an oriented unit eigenvector only as a witness. -/
theorem htw_eigenvalue_iff (r : ℝ) :
    HTW.Eigenvalue r ↔ ∃ k, 0 < k ∧ nthRayleigh k (A 0) = r := by
  constructor
  · rintro ⟨_, ⟨w, rfl⟩, hw, h⟩
    obtain ⟨k, ⟨hk, hk', -⟩, -⟩ := hs.classify 0 w r ((HTW.profile_ne_zero_iff w).mp hw)
      (by rw [hev]; exact (HTW.equation_iff r w).mp h)
    exact ⟨k, hk, hk'⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨v, ⟨-, hv⟩, -⟩ := (hs.ordered k hk).oriented
    have hw : v 0 ≠ 0 := by
      intro hz
      have h := (hv 0).1
      simp [hz] at h
    exact ⟨HTW.profile (v 0), ⟨v 0, rfl⟩, (HTW.profile_ne_zero_iff _).mpr hw,
      (R.htw_equation_iff hev hrep _ _).mpr (hv 0).2.1⟩

/-- At a fixed eigenvalue any two nonzero whole-line profiles differ by
a single nonzero real factor. -/
theorem htw_proportional {r : ℝ} {f g : ℝ → ℝ}
    (hf : HTW.Eigenfunction r f) (hg : HTW.Eigenfunction r g) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ x, g x = a * f x := by
  obtain ⟨n, hn, rfl⟩ := (R.htw_eigenvalue_iff hev hrep hs r).mp ⟨f, hf⟩
  obtain ⟨⟨u, rfl⟩, hu, heu⟩ := hf
  obtain ⟨⟨w, rfl⟩, hw, hew⟩ := hg
  have ho := hs.ordered n hn
  rw [HTW.profile_eq, HTW.profile_eq, ← hev]
  exact R.proportional ho.norm_continuous ho.positive
    (R.squared_of_realizesLog ho.norm_continuous hrep ho.positive)
    ((HTW.profile_ne_zero_iff _).mp hu) ((HTW.profile_ne_zero_iff _).mp hw)
    ((R.htw_equation_iff hev hrep _ _).mp heu) ((R.htw_equation_iff hev hrep _ _).mp hew)

theorem htw_positiveRank_iff (n : ℕ) (r : ℝ) :
    HTW.PositiveRank n r ↔ 0 < n ∧ nthRayleigh n (A 0) = r :=
  HTW.positiveRank_iff (hs.strict 0) (fun k hk => (hs.ordered k hk).positive 0)
    (R.htw_eigenvalue_iff hev hrep hs) n r

/-- The intrinsic HTW rank and the zeros of every supported representative.
Inward derivatives at the endpoints are taken within the closed interval. -/
theorem htw_conclusion : HTW.Conclusion := by
  have hrank := R.htw_positiveRank_iff hev hrep hs
  constructor
  · intro n hn
    exact ⟨nthRayleigh n (A 0), (hrank n _).mpr ⟨hn, rfl⟩,
      fun r hr => ((hrank n r).mp hr).2.symm⟩
  · intro r f hf
    obtain ⟨n, hn⟩ := (R.htw_eigenvalue_iff hev hrep hs r).mp ⟨f, hf⟩
    have h := (hrank n r).mpr hn
    exact ⟨n, h, fun _ hm => hm.unique h⟩
  · rintro n r _ hr ⟨⟨w, rfl⟩, hw, he⟩
    obtain ⟨hn, rfl⟩ := (hrank n r).mp hr
    rw [HTW.profile_eq, ← hev]
    exact (hs.ordered n hn).zeros 0 w ((HTW.profile_ne_zero_iff w).mp hw)
      ((R.htw_equation_iff hev hrep _ w).mp he)

end PinnedSmoothing
end Breakwater

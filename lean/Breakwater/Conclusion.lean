module

public import Breakwater.Realization
public import Breakwater.Target

/-! # The zero count for the whole-line Huang–Tong–Wei equation -/

public section

namespace Breakwater

/-- In the basic odd Dirichlet class, every positive rank occurs exactly
once, every eigenfunction has a unique rank, and at rank n there are n − 1
zeros in (0, 1). Every zero on the closed interval is simple, including
the two endpoints with inward derivatives. -/
theorem htw_zero_count : HTW.Conclusion :=
  dirichletSmoothing.htw_conclusion rfl dirichletSmoothing_realizesLog dirichlet_log_spectrum

end Breakwater

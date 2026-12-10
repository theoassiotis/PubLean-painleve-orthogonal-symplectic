module

public import SymplecticOrthogonal.PowerSumConvergence
public import SymplecticOrthogonal.PowerSumMoments

/-!
# Convergence of inverse power sums

Proposition 2.1 of arXiv:2508.09910v2 combines the finite-prefix approximation with
the passage from weak convergence to joint moments.
-/

public section

namespace SymplecticOrthogonal

/-- Proposition 2.1 of arXiv:2508.09910v2. -/
theorem proposition2_1 : Proposition2_1 := by
  intro μ ν hμν
  refine ⟨ae_infinitePowerSum_lt_top hμν, tendsto_powerVector hμν, ?_⟩
  intro r hr hmom m exponents hh hwr
  exact powerSum_joint_moments hμν (tendsto_powerVector hμν m) hr hmom hh hwr

end SymplecticOrthogonal

import ISDE.HuaPickrellPseudoJacobiFullRange

/-! Reuse of the pinned full-range norm recurrence for the actual real
pseudo-Jacobi polynomials. -/

open CauchyMoments

namespace ExchangeableArrays

/-- The norm recurrence with the square-integrability proofs carried by both
members of the finite polynomial family. -/
theorem pseudoJacobiNorm_recurrence_full (A : ℝ) (n : ℕ)
    (hL2 : (n : ℝ) < A - 1/2) (hprevL2 : ((n-1 : ℕ) : ℝ) < A - 1/2) (hn1 : 1 ≤ n) :
    pseudoJacobiNorm A n hL2 = pseudoJacobiBeta A n * pseudoJacobiNorm A (n-1) hprevL2 :=
  ISDE.pseudoJacobiNorm_recurrence_of_squareIntegrable A n hL2 hn1

end ExchangeableArrays

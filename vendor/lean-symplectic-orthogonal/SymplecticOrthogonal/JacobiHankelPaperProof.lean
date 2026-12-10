import SymplecticOrthogonal.JacobiHankelPositiveDegree
import SymplecticOrthogonal.JacobiHankelHookDegree
import SymplecticOrthogonal.BesselElementaryLaplace

/-! Theorem 1.9 and its hard-edge limit along the paper's shifted-Hankel
proof. The finite precursor is also available with its stronger
leading-rank coefficient bounds. -/

open ExchangeableArrays.HankelHookInduction

namespace SymplecticOrthogonal

open JacobiHankelDegree

/-- The polynomial witness at every Jacobi hook and higher-time mark. -/
theorem jacobiHookExpanded (d : ℕ) (x : Index d) : HookExpanded jacobiHankelMomentJets x :=
  jacobiHookExpanded_of_nonempty_step (hookExpanded_nonempty jacobiHankelMomentJets_succ) x

/-- The finite Jacobi moment representation by the paper's shifted-Hankel proof. -/
theorem theorem1_9_via_shiftedHankel : Theorem1_9 :=
  theorem1_9_of_hankel_degree jacobiHookExpanded

/-- The paper's leading-rank witness for the hard-edge limit. -/
theorem jacobiFiniteWitnessWithLimitDegree_via_shiftedHankel : JacobiFiniteWitnessWithLimitDegree :=
  jacobiFiniteWitnessWithLimitDegree_of_hankel_degree jacobiHookExpanded

/-- The mixed Bessel representation from the shifted-Hankel proof and
the positive-time limits (75)–(77). -/
theorem theorem1_6_via_shiftedHankel : Theorem1_6 :=
  theorem1_6_of_finite_rank_degree jacobiFiniteWitnessWithLimitDegree_via_shiftedHankel

/-- The positive-time first-order insertion formula from the shifted-Hankel
proof, supplied in the form used by the joint Newton expansion. -/
theorem besselOrdersWithOne_positiveTime_representation_via_shiftedHankel :
    BesselOrdersWithOnePositiveTimeRepresentation := by
  intro k r n hn
  obtain ⟨A, _, hA⟩ := besselOrdersWithOne_polynomials_of_hankel_degree jacobiHookExpanded r n hn
  exact ⟨A, hA⟩

/-- The elementary endpoint formula using the paper's shifted-Hankel
coefficients at positive time. -/
theorem elementaryLaplaceRepresentation_via_shiftedHankel : ElementaryLaplaceRepresentation :=
  elementaryLaplaceRepresentation_of_ordersWithOne
    besselOrdersWithOne_positiveTime_representation_via_shiftedHankel

end SymplecticOrthogonal

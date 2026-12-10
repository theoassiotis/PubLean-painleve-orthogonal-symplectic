import PainleveOrthogonalSymplectic.Statements


 

open Filter MeasureTheory Set SymplecticOrthogonal PainleveOrthogonalSymplectic

namespace OrthosymplecticComparator

theorem bessel_law : BesselLawExists ∧ BesselOrderedLaw := by
  sorry

theorem lemma1_6_usp : USpLemma1_6 := by
  sorry

theorem lemma1_6_so : SOLemma1_6 := by
  sorry

theorem theorem1_3_usp : USpTheorem1_3 := by
  sorry

theorem theorem1_3_so : SOTheorem1_3 := by
  sorry

/-- The same coefficient of the actual, uniquely solved RHP serves all five results. -/
theorem distinguished_sigma :
    ∃ σ : ℝ → ℝ → ℝ, Theorem1_5For σ ∧
      (∀ a b : ℝ, 0 < a → -1 < b →
        ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ N₀ > 0, ∀ N ≥ N₀, ∀ z ∈ Ioc 0 δ,
          |jacobiLaplaceAtHalf N a b z /
            Real.exp (∫ x in (0 : ℝ)..z, (σ a x + x) / x) - 1| ≤ K / (N : ℝ)) ∧
      Proposition1_8 σ ∧ Proposition1_9 σ ∧ Proposition1_10 σ := by
  sorry

theorem proposition1_11 : Proposition1_11 := by
  sorry

theorem lemma5_1 : JacobiDiagonalBounds ∧ BesselDiagonalBounds := by
  sorry

theorem jacobi_hard_edge_kernel : JacobiHardEdgeKernelLimit := by
  sorry

end OrthosymplecticComparator

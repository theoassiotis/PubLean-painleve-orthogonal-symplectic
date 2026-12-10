import PainleveOrthogonalSymplectic.Proposition17

/-! Solutions using the pinned production formalisation. -/

open Filter MeasureTheory Set SymplecticOrthogonal PainleveOrthogonalSymplectic

namespace OrthosymplecticComparator

theorem bessel_law : BesselLawExists ∧ BesselOrderedLaw := by
  exact ⟨bessel_lawExists, bessel_orderedLaw⟩

theorem lemma1_6_usp : USpLemma1_6 := by
  exact usp_lemma1_6

theorem lemma1_6_so : SOLemma1_6 := by
  exact so_lemma1_6

theorem theorem1_3_usp : USpTheorem1_3 := by
  exact group_theorem1_3.1

theorem theorem1_3_so : SOTheorem1_3 := by
  exact group_theorem1_3.2

/-- The same coefficient of the actual, uniquely solved RHP serves all five results. -/
theorem distinguished_sigma :
    ∃ σ : ℝ → ℝ → ℝ, Theorem1_5For σ ∧
      (∀ a b : ℝ, 0 < a → -1 < b →
        ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ N₀ > 0, ∀ N ≥ N₀, ∀ z ∈ Ioc 0 δ,
          |jacobiLaplaceAtHalf N a b z /
            Real.exp (∫ x in (0 : ℝ)..z, (σ a x + x) / x) - 1| ≤ K / (N : ℝ)) ∧
      Proposition1_8 σ ∧ Proposition1_9 σ ∧ Proposition1_10 σ := by
  exact ⟨rhModelSigma, theorem1_5For_rhModelSigma,
    fun _ _ ha hb => jacobiLaplaceAtHalf_relative_error ha hb,
    proposition1_8, proposition1_9, proposition1_10⟩

theorem proposition1_11 : Proposition1_11 := by
  exact PainleveOrthogonalSymplectic.proposition1_11

theorem lemma5_1 : JacobiDiagonalBounds ∧ BesselDiagonalBounds := by
  exact ⟨jacobiDiagonalBounds, besselDiagonalBounds⟩

theorem jacobi_hard_edge_kernel : JacobiHardEdgeKernelLimit := by
  exact jacobiHardEdgeKernelLimit

end OrthosymplecticComparator

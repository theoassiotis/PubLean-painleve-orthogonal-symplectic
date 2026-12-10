import PainleveOrthogonalSymplectic.UniformMomentConvergence
import PainleveOrthogonalSymplectic.JacobiFractionalBounds
import PainleveOrthogonalSymplectic.Proposition11
import PainleveOrthogonalSymplectic.GroupMomentLimits

/-! Theorem 1.3 in the full admissible complex range. This independent
uniform-moment proof uses the Section 5 first-intensity bounds and preserves
the separate Section 6 Laplace/Painlevé proof obligations. -/

set_option autoImplicit false

open Filter MeasureTheory Set SymplecticOrthogonal
open scoped Topology

namespace PainleveOrthogonalSymplectic

noncomputable section

private theorem exists_uniform_bound_of_eventually {f : ℕ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ᶠ N in atTop, f N ≤ C) :
    ∃ D ≥ (0 : ℝ), ∀ N, f N ≤ D := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp h
  let S : ℝ := ∑ N ∈ Finset.range N₀, |f N|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨C + S, add_nonneg hC hS, fun N => ?_⟩
  by_cases hN : N₀ ≤ N
  · exact (hN₀ N hN).trans (le_add_of_nonneg_right hS)
  · have hSum : |f N| ≤ S := by
      dsimp only [S]
      exact Finset.single_le_sum (fun k _ => abs_nonneg (f k))
        (Finset.mem_range.mpr (lt_of_not_ge hN))
    exact (le_abs_self _).trans (hSum.trans (le_add_of_nonneg_left hC))

private theorem integrable_jacobiStatistic_rpow {a b r : ℝ} (N : ℕ)
    (ha : -1 < a) (hb : -1 < b) (hr : r < a + 1) :
    Integrable (fun x => jacobiStatistic x ^ r) (jacobiLaw N a b) := by
  have h := integrable_jacobiStatistic_cpow N (h := (r : ℂ)) ha hb (by simpa using hr)
  apply h.norm.congr
  exact (ae_one_le_jacobiStatistic N a b).mono fun x hx => by
    simp only [norm_positiveCpow (zero_lt_one.trans_le hx), Complex.ofReal_re]

/-- Scalar complex moment convergence in the full Jacobi parameter range. -/
theorem jacobiMomentConvergence : JacobiMomentConvergence := by
  intro a b ν h ha hb hν hh
  have hRange : max 0 h.re < a + 1 := max_lt_iff.mpr ⟨by linarith, hh⟩
  obtain ⟨r, hr, hra⟩ := exists_between hRange
  have hrpos : 0 < r := (le_max_left 0 h.re).trans_lt hr
  obtain ⟨C, hC, hBound⟩ := jacobiStatistic_positive_moment_eventually_bounded a b r ha hb hrpos hra
  have hInt (N : ℕ) : Integrable (fun x => jacobiStatistic x ^ r) (jacobiLaw N a b) :=
    integrable_jacobiStatistic_rpow N ha hb hra
  have hBoundReal : ∀ᶠ N in atTop,
      (∫ x, jacobiStatistic x ^ r ∂jacobiLaw N a b) ≤ C := by
    filter_upwards [hBound] with N hN
    have hNonneg : ∀ᵐ x ∂jacobiLaw N a b, 0 ≤ jacobiStatistic x ^ r :=
      (ae_one_le_jacobiStatistic N a b).mono fun x hx =>
        Real.rpow_nonneg (zero_le_one.trans hx) _
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt N) hNonneg] at hN
    exact (ENNReal.ofReal_le_ofReal_iff hC.le).mp hN
  obtain ⟨D, hD, hAll⟩ := exists_uniform_bound_of_eventually hC.le hBoundReal
  exact jacobiMoment_tendsto_of_uniform_rpow_bound proposition1_11 ha hb hν hr hD
    (fun N => ⟨hInt N, hAll N⟩)

/-- The unitary symplectic part of Theorem 1.3. -/
theorem usp_theorem1_3 : USpTheorem1_3 :=
  usp_theorem1_3_of_jacobiMomentConvergence jacobiMomentConvergence

/-- The even special orthogonal part of Theorem 1.3. -/
theorem so_theorem1_3 : SOTheorem1_3 :=
  so_theorem1_3_of_jacobiMomentConvergence jacobiMomentConvergence

end

end PainleveOrthogonalSymplectic

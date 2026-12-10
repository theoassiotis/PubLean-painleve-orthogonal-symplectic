module

public import SymplecticOrthogonal.BesselQuarterMeasure
public import SymplecticOrthogonal.JacobiCorrelationLimit
public import SymplecticOrthogonal.JacobiProjectionLaw

/-! The Jacobi hard-edge factorial tests against the quarter-scale Bessel law. -/

open Filter MeasureTheory Set InverseWishart
open scoped Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The compact-window factorial expectations converge for every bounded Borel test. -/
theorem tendsto_jacobiFactorialTest_borel (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) (r : ℕ)
    {φ : (Fin (r + 1) → Positive) → ℝ} (hφ : Measurable φ)
    {A : ℝ} (hA : ∀ x, ‖φ x‖ ≤ A) {S : Set (Fin (r + 1) → Positive)} (hS : IsCompact S)
    (hs : Function.support φ ⊆ S) :
    Tendsto (fun N : ℕ => ∫ x, Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x)
      ∂jacobiLaw N a b) atTop
      (𝓝 (∫ ω, quarterBesselFactorialTest φ ω ∂ν.toMeasure)) := by
  have ha' : -1 < a := by linarith
  have hA₀ : 0 ≤ A := (norm_nonneg (φ (fun _ => ⟨1, zero_lt_one⟩))).trans (hA _)
  have hAbs (x : Fin (r + 1) → Positive) : |φ x| ≤ A := by simpa only [← Real.norm_eq_abs] using hA x
  have hl := quarterBesselFactorial_correlation_integral_borel ha' hν r hφ hA₀ hAbs hS hs
  rw [hl.2.2]
  have hzero : ∀ x ∉ S, φ x = 0 := fun x hx => not_not.mp (fun he => hx (hs he))
  refine (jacobiCorrelationIntegral_tendsto a b ha hb hφ hA hS hzero).congr' ?_
  have hfinite := eventually_finiteJacobi_hardEdgeCorrelation_bounded ha' hb φ hφ hA hS hs
  exact hfinite.mono fun _ hN => hN.2.2.symm

/-- Compactly supported factorial observables of the scaled Jacobi points
converge to those of the Bessel process at quarter scale. -/
theorem tendsto_jacobiFactorialTest (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) (r : ℕ)
    {φ : (Fin (r + 1) → Positive) → ℝ} (hφ : Continuous φ) (hS : HasCompactSupport φ) :
    Tendsto (fun N : ℕ => ∫ x, Draft.finiteFactorialTest φ (((N : ℝ) ^ 2) • x)
      ∂jacobiLaw N a b) atTop
      (𝓝 (∫ ω, quarterBesselFactorialTest φ ω ∂ν.toMeasure)) := by
  obtain ⟨A₀, hA₀⟩ := (hS.image hφ).isBounded.exists_norm_le
  have hA (x : Fin (r + 1) → Positive) : ‖φ x‖ ≤ max A₀ 0 := by
    by_cases hx : x ∈ tsupport φ
    · exact (hA₀ _ ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · have hz : φ x = 0 := not_not.mp (fun he => hx (subset_tsupport _ he))
      simp [hz]
  exact tendsto_jacobiFactorialTest_borel a b ha hb hν r hφ.measurable hA hS (subset_tsupport φ)

end SymplecticOrthogonal

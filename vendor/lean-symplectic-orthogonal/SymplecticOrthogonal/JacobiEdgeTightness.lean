module

public import SymplecticOrthogonal.BesselKernelFirstMean
public import SymplecticOrthogonal.BesselSupport
public import SymplecticOrthogonal.JacobiFirstMean

/-! Control of particles approaching zero in the ordered hard-edge limit. -/

open Filter MeasureTheory Set
open scoped ENNReal

@[expose] public noncomputable section

namespace SymplecticOrthogonal

private theorem lintegral_scaledJacobi_first {N : ℕ} (hN : 0 < N) {a b : ℝ}
    (ha : 0 < a) (hb : -1 < b) : (∫⁻ x, ENNReal.ofReal (scaledJacobiPowerSum 1 x)
      ∂jacobiLaw N a b) = ENNReal.ofReal ((1 + (a + b) / (N : ℝ)) / a) := by
  have hI : Integrable (scaledJacobiPowerSum 1) (jacobiLaw N a b) := by
    change Integrable (fun x => scaledJacobiPowerSum 1 x) (jacobiLaw N a b)
    simpa only [scaledJacobiPowerSum_eq] using
      ((jacobi_firstInverseMean N a b ha hb).1.div_const ((N : ℝ) ^ (2 * 1 : ℕ)))
  have hnn : ∀ᵐ x ∂jacobiLaw N a b, 0 ≤ scaledJacobiPowerSum 1 x :=
    (ae_jacobiLaw_strictMono_pos N a b).mono fun x hx => by
      rw [scaledJacobiPowerSum_eq]
      exact div_nonneg (nonneg_finitePowerSum 1 x fun j => (hx.2 j).le) (by positivity)
  rw [← ofReal_integral_eq_lintegral_ofReal hI hnn]
  simp_rw [scaledJacobiPowerSum_eq, integral_div, (jacobi_firstInverseMean N a b ha hb).2]
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  congr 1
  field_simp
  ring

/-- The probability that any scaled Jacobi particle lies in `(0,u]` is
uniformly of order `u`. -/
theorem jacobi_scaledParticle_near_zero_le {N : ℕ} (hN : 0 < N) {a b u : ℝ}
    (ha : 0 < a) (hb : -1 < b) (hu : 0 < u) :
    jacobiLaw N a b {x | ∃ j, (N : ℝ) ^ 2 * x j ≤ u} ≤
      ENNReal.ofReal ((1 + |a + b|) / a) * ENNReal.ofReal u := by
  let ε := ENNReal.ofReal u⁻¹
  have hε : ε ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hu)).ne'
  have hmeas : Measurable (fun x : Fin N → ℝ => ENNReal.ofReal (scaledJacobiPowerSum 1 x)) := by
    simp_rw [scaledJacobiPowerSum_eq]
    exact ((measurable_finitePowerSum N 1).div_const _).ennreal_ofReal
  have hsub : {x : Fin N → ℝ | ∃ j, (N : ℝ) ^ 2 * x j ≤ u} ≤ᵐ[jacobiLaw N a b]
      {x | ε ≤ ENNReal.ofReal (scaledJacobiPowerSum 1 x)} := by
    filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
    rintro ⟨j, hj⟩
    apply ENNReal.ofReal_le_ofReal
    have hp (i : Fin N) : 0 < (N : ℝ) ^ 2 * x i := by
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      exact mul_pos (sq_pos_of_pos hN') (hx.2 i)
    refine (inv_anti₀ (hp j) hj).trans ?_
    simp only [scaledJacobiPowerSum, finitePowerSum, pow_one]
    exact Finset.single_le_sum (fun i _ => inv_nonneg.mpr (hp i).le) (Finset.mem_univ j)
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hC : (1 + (a + b) / (N : ℝ)) / a ≤ (1 + |a + b|) / a := by
    apply div_le_div_of_nonneg_right _ ha.le
    gcongr
    exact (div_le_div_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _)).trans
      (div_le_self (abs_nonneg _) hN')
  calc
    _ ≤ _ := measure_mono_ae hsub
    _ ≤ (∫⁻ x, ENNReal.ofReal (scaledJacobiPowerSum 1 x) ∂jacobiLaw N a b) / ε :=
      meas_ge_le_lintegral_div hmeas.aemeasurable hε ENNReal.ofReal_ne_top
    _ ≤ _ := by
      dsimp only [ε]
      rw [lintegral_scaledJacobi_first hN ha hb, div_eq_mul_inv,
        ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hu), inv_inv]
      gcongr

/-- The limiting Bessel configuration has the same controlled escape to zero. -/
theorem besselParticle_near_zero_le {a u : ℝ} (ha : 0 < a) (hu : 0 < u)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν) :
    ν.toMeasure {ω | ∃ j, besselPoint ω j ≤ u} ≤
      ENNReal.ofReal (1 / a) * ENNReal.ofReal u := by
  let ε := ENNReal.ofReal u⁻¹
  have hε : ε ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hu)).ne'
  have hmeas : Measurable (fun ω => infinitePowerSumENNReal 1 (besselPoint ω)) :=
    (measurable_infinitePowerSumENNReal 1).comp measurable_besselPoint
  have hsub : {ω | ∃ j, besselPoint ω j ≤ u} ≤ᵐ[ν.toMeasure]
      {ω | ε ≤ infinitePowerSumENNReal 1 (besselPoint ω)} := by
    filter_upwards [ae_besselPoint_strictMono_pos hν (ae_alphaPlus_pos_of_isBesselLaw (by linarith) hν)]
      with ω hpos
    rintro ⟨j, hj⟩
    apply (ENNReal.ofReal_le_ofReal (inv_anti₀ (hpos.2 j) hj)).trans
    unfold infinitePowerSumENNReal
    simpa only [pow_one] using
      (ENNReal.le_tsum (f := fun i => ENNReal.ofReal ((besselPoint ω i)⁻¹ ^ (1 : ℕ))) j)
  calc
    _ ≤ _ := measure_mono_ae hsub
    _ ≤ (∫⁻ ω, infinitePowerSumENNReal 1 (besselPoint ω) ∂ν.toMeasure) / ε :=
      meas_ge_le_lintegral_div hmeas.aemeasurable hε ENNReal.ofReal_ne_top
    _ = _ := by
      dsimp only [ε]
      rw [bessel_firstInverseMean a ν ha hν, div_eq_mul_inv,
        ← ENNReal.ofReal_inv_of_pos (inv_pos.mpr hu), inv_inv]

end SymplecticOrthogonal

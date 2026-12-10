module

public import SymplecticOrthogonal.PositiveTimePowerSums
import SymplecticOrthogonal.Proposition2_5
import Mathlib.Probability.Moments.MGFAnalytic

/-! Positive-time differentiation and convergence for the Jacobi and Bessel
Laplace transforms, as used in (75)–(76). -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

theorem measurable_scaledJacobiPowerSum (N k : ℕ) :
    Measurable (@scaledJacobiPowerSum N k) := by
  change Measurable (fun x : Fin N → ℝ => scaledJacobiPowerSum k x)
  simp_rw [scaledJacobiPowerSum_eq]
  exact (measurable_finitePowerSum N k).div_const _

theorem ae_scaledJacobiPowerSum_one_nonneg (N : ℕ) (a b : ℝ) :
    ∀ᵐ x ∂jacobiLaw N a b, 0 ≤ scaledJacobiPowerSum 1 x := by
  filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
  rw [scaledJacobiPowerSum_eq]
  exact div_nonneg (nonneg_finitePowerSum _ _ fun j => (hx.2 j).le) (by positivity)

theorem measurable_besselPowerSum (k : ℕ) : Measurable (besselPowerSum k) :=
  (measurable_infinitePowerSum k).comp measurable_besselPoint

private theorem iteratedDeriv_laplaceIntegral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {p : X → ℝ} (hp : Measurable p)
    (hp₀ : ∀ᵐ x ∂μ, 0 ≤ p x) (m : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv m (fun u => ∫ x, Real.exp (-u * p x) ∂μ) t =
      (-1 : ℝ) ^ m * ∫ x, Real.exp (-t * p x) * p x ^ m ∂μ := by
  have hsub : Ioi (0 : ℝ) ⊆ integrableExpSet (fun x => -p x) μ := by
    intro u hu
    refine (integrable_const (1 : ℝ)).mono'
      (Real.continuous_exp.measurable.comp (hp.neg.const_mul u)).aestronglyMeasurable ?_
    filter_upwards [hp₀] with x hx
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hu.le (neg_nonpos.mpr hx)
  have hmem := interior_maximal hsub isOpen_Ioi (show t ∈ Ioi (0 : ℝ) from ht)
  have heq : (fun u => ∫ x, Real.exp (-u * p x) ∂μ) = mgf (fun x => -p x) μ := by
    funext u
    unfold mgf
    simp only [neg_mul, mul_neg]
  rw [heq, iteratedDeriv_mgf hmem, ← integral_const_mul]
  congr 1
  funext x
  dsimp only
  rw [mul_neg, neg_mul, ← neg_mul, neg_pow]
  ring

/-- Positive-time derivatives of the finite Jacobi Laplace transform are
signed moments of its scaled first inverse power sum. -/
theorem iteratedDeriv_jacobiLaplace (N m : ℕ) {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 < t) :
    iteratedDeriv m (jacobiLaplace N a b) t =
      (-1 : ℝ) ^ m * ∫ x, Real.exp (-t * scaledJacobiPowerSum 1 x) *
        scaledJacobiPowerSum 1 x ^ m ∂jacobiLaw N a b := by
  let _ : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha hb
  apply iteratedDeriv_laplaceIntegral (measurable_scaledJacobiPowerSum N 1)
    (ae_scaledJacobiPowerSum_one_nonneg N a b) m ht

/-- Positive-time derivatives of the Bessel Laplace transform are signed
moments of the first inverse sum at quarter scale. -/
theorem iteratedDeriv_besselLaplace (ν : ProbabilityMeasure InverseWishart.Omega)
    (m : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv m (besselLaplace ν) t =
      (-1 : ℝ) ^ m * ∫ ω, Real.exp (-t * besselPowerSum 1 ω) *
        besselPowerSum 1 ω ^ m ∂ν.toMeasure :=
  iteratedDeriv_laplaceIntegral (measurable_besselPowerSum 1)
    (ae_of_all _ fun _ => ENNReal.toReal_nonneg) m ht

/-- At every positive time all finite Jacobi Laplace derivatives converge to
the corresponding derivatives of the Bessel transform, as in (76). -/
theorem tendsto_iteratedDeriv_jacobiLaplace {a b t : ℝ} (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν)
    (m : ℕ) (ht : 0 < t) :
    Tendsto (fun N : ℕ => iteratedDeriv m (jacobiLaplace N a b) t) atTop
      (𝓝 (iteratedDeriv m (besselLaplace ν) t)) := by
  have h := (tendsto_powerSumLaplaceIntegrand proposition2_5 ha hb hν
    (fun _ : Fin 0 => 0) m ht).2.2
  simp only [powerSumLaplaceIntegrand, Fin.val_zero, zero_add, Finset.univ_eq_empty,
    Finset.prod_empty, mul_one] at h
  simp_rw [iteratedDeriv_jacobiLaplace _ _ (by linarith : -1 < a) hb ht,
    iteratedDeriv_besselLaplace ν m ht]
  exact tendsto_const_nhds.mul h

private theorem insertionWeight_eq {k : ℕ} (n : Fin k → ℕ) :
    insertionWeight n = derivativeBound n + ∑ i, n i := by
  simp only [insertionWeight, derivativeBound, show ∀ i : Fin k, i.val + 2 = i.val + 1 + 1
    from fun _ => rfl, Nat.add_mul, one_mul, Finset.sum_add_distrib]

private theorem prod_scaledJacobiPowerSum_eq {N k : ℕ} (n : Fin k → ℕ)
    (x : Fin N → ℝ) :
    (∏ i, scaledJacobiPowerSum (i.val + 2) x ^ n i) =
      (∏ i, finitePowerSum (i.val + 2) x ^ n i) /
        (N : ℝ) ^ (2 * insertionWeight n) := by
  simp only [scaledJacobiPowerSum_eq, div_pow, ← pow_mul, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, insertionWeight, Finset.mul_sum, Nat.mul_assoc]

/-- The rank factor converting (7) to the fully scaled observable of (75). -/
theorem jacobiMixed_div_rank_eq_integral {k : ℕ} (N : ℕ) (a b : ℝ) (n : Fin k → ℕ)
    (t : ℝ) :
    jacobiMixed N a b n t / (N : ℝ) ^ (2 * derivativeBound n) =
      ∫ x, powerSumLaplaceIntegrand n 0 t (fun j => scaledJacobiPowerSum (j.val + 1) x)
        ∂jacobiLaw N a b := by
  change _ = ∫ x, (Real.exp (-t * scaledJacobiPowerSum 1 x) *
    scaledJacobiPowerSum 1 x ^ (0 : ℕ)) * ∏ i : Fin k, scaledJacobiPowerSum (i.val + 2) x ^ n i
    ∂jacobiLaw N a b
  simp only [pow_zero, mul_one, prod_scaledJacobiPowerSum_eq, ← mul_div_assoc, integral_div,
    jacobiMixed, jacobiMixedIntegrand, div_div, ← pow_add, insertionWeight_eq, Nat.mul_add]
  rw [add_comm (2 * ∑ i, n i)]

/-- The mixed Jacobi observables, after the further rank normalization in
(75), converge at positive time to the mixed Bessel moment. -/
theorem tendsto_jacobiMixed {a b t : ℝ} (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν)
    {k : ℕ} (n : Fin k → ℕ) (ht : 0 < t) :
    Tendsto (fun N : ℕ => jacobiMixed N a b n t / (N : ℝ) ^ (2 * derivativeBound n))
      atTop (𝓝 (besselMixed ν n t)) := by
  have h := (tendsto_powerSumLaplaceIntegrand proposition2_5 ha hb hν n 0 ht).2.2
  simp_rw [jacobiMixed_div_rank_eq_integral]
  simpa only [powerSumLaplaceIntegrand, besselMixed, besselMixedIntegrand, Fin.val_zero, zero_add,
    Fin.val_succ, pow_zero, mul_one] using h

end SymplecticOrthogonal

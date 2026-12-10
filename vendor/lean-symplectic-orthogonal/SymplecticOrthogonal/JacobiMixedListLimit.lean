module

public import SymplecticOrthogonal.JacobiPartitionOrders

import SymplecticOrthogonal.Proposition2_5

/-! Hard-edge convergence for the Jacobi recurrence with first-order insertions. -/

open Filter MeasureTheory
open scoped BigOperators Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

private theorem insertionWeight_eq_excess_add {k : ℕ} (n : Fin k → ℕ) :
    insertionWeight n = derivativeBound n + ∑ i, n i := by
  simp only [insertionWeight, derivativeBound, show ∀ i : Fin k, i.val + 2 = i.val + 1 + 1
    from fun _ => rfl, Nat.add_mul, one_mul, Finset.sum_add_distrib]

private theorem prod_scaledJacobiPowerSum_at_orders {N k : ℕ}
    (n : Fin k → ℕ) (x : Fin N → ℝ) :
    (∏ i, scaledJacobiPowerSum (i.val + 2) x ^ n i) =
      (∏ i, finitePowerSum (i.val + 2) x ^ n i) / (N : ℝ) ^ (2 * insertionWeight n) := by
  simp only [scaledJacobiPowerSum_eq, div_pow, ← pow_mul, Finset.prod_div_distrib,
    Finset.prod_pow_eq_pow_sum, insertionWeight, Finset.mul_sum, Nat.mul_assoc]

theorem jacobiNormalizedListMoment_div_rank_eq_integral {k : ℕ} (N : ℕ) (a b : ℝ)
    (r : ℕ) (n : Fin k → ℕ) (t : ℝ) :
    jacobiNormalizedListMoment N a b (jacobiOrdersWithOne r n) t /
      (N : ℝ) ^ (2 * derivativeBound n) =
    ∫ x, powerSumLaplaceIntegrand n r t (fun j => scaledJacobiPowerSum (j.val + 1) x)
      ∂jacobiLaw N a b := by
  change _ = ∫ x, (Real.exp (-t * scaledJacobiPowerSum 1 x) *
    scaledJacobiPowerSum 1 x ^ r) * ∏ j, scaledJacobiPowerSum (j.val + 2) x ^ n j
    ∂jacobiLaw N a b
  unfold jacobiNormalizedListMoment jacobiUnscaledListMoment jacobiDampedListProduct
  simp only [jacobiOrdersWithOne_length, jacobiListProduct_jacobiOrdersWithOne]
  rw [div_div, ← integral_div]
  have hD : ((N : ℝ) ^ 2) ^ (r + ∑ i, n i) * (N : ℝ) ^ (2 * derivativeBound n) =
      ((N : ℝ) ^ 2) ^ r * (N : ℝ) ^ (2 * insertionWeight n) := by
    rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, insertionWeight_eq_excess_add]
    congr 1
    omega
  rw [hD]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have ht : -(t / (N : ℝ) ^ 2) * finitePowerSum 1 x =
      -t * (finitePowerSum 1 x / (N : ℝ) ^ 2) := by ring
  simp only [ht, prod_scaledJacobiPowerSum_at_orders, scaledJacobiPowerSum_eq (k := 1),
    Nat.mul_one, div_pow]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Equation (75) at positive time, including an arbitrary power of the
first inverse sum. Its usual additional rank normalization is unchanged
by these first-order insertions. -/
theorem tendsto_jacobiNormalizedListMoment_withOne {a b t : ℝ}
    (ha : 0 < a) (hb : -1 < b) {ν : ProbabilityMeasure InverseWishart.Omega}
    (hν : IsBesselLaw a ν) {k : ℕ} (r : ℕ) (n : Fin k → ℕ) (ht : 0 < t) :
    Tendsto (fun N : ℕ => jacobiNormalizedListMoment N a b (jacobiOrdersWithOne r n) t /
      (N : ℝ) ^ (2 * derivativeBound n)) atTop
      (𝓝 (∫ ω, powerSumLaplaceIntegrand n r t (fun j => besselPowerSum (j.val + 1) ω)
        ∂ν.toMeasure)) := by
  simp_rw [jacobiNormalizedListMoment_div_rank_eq_integral]
  exact (tendsto_powerSumLaplaceIntegrand proposition2_5 ha hb hν n r ht).2.2

end SymplecticOrthogonal

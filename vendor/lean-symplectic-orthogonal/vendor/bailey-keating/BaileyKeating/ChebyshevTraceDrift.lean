import BaileyKeating.ChebyshevDerivativeSums
import BaileyKeating.FinitePairSums

/-! # The all-rank finite convolution formula for spectral trace drift -/

noncomputable section
namespace BaileyKeating.TypeC
open Finset Polynomial Polynomial.Chebyshev

theorem chebyshevConvolution_pair_sum (m k : ℕ) (y : Fin m → ℂ) :
    (∑ i, (chebyshevConvolution k (y i) (y i) +
      ∑ r ∈ Finset.range k, chebyshevValue (y i) ((k : ℤ)-2*r))) +
      (∑ i, ∑ j ∈ Finset.Ioi i, (chebyshevConvolution k (y i) (y j) +
        chebyshevConvolution k (y j) (y i))) =
    ∑ r ∈ Finset.range k,
      ((∑ i, chebyshevValue (y i) (r : ℤ)) * (∑ i, chebyshevValue (y i) ((k : ℤ)-r)) +
        ∑ i, chebyshevValue (y i) ((k : ℤ)-2*r)) := by
  have hpair := sum_pairs_diagonal_Ioi m (fun i j => chebyshevConvolution k (y i) (y j))
  have hA : (∑ i, ∑ j, chebyshevConvolution k (y i) (y j)) =
      ∑ r ∈ Finset.range k,
        (∑ i, chebyshevValue (y i) (r : ℤ)) * (∑ i, chebyshevValue (y i) ((k : ℤ)-r)) := by
    unfold chebyshevConvolution
    calc
      _ = ∑ i, ∑ r ∈ Finset.range k, ∑ j,
          chebyshevValue (y i) (r : ℤ) * chebyshevValue (y j) ((k : ℤ)-r) := by
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = ∑ r ∈ Finset.range k, ∑ i, ∑ j,
          chebyshevValue (y i) (r : ℤ) * chebyshevValue (y j) ((k : ℤ)-r) := Finset.sum_comm
      _ = _ := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        exact Finset.sum_comm
  have hS : (∑ i, ∑ r ∈ Finset.range k, chebyshevValue (y i) ((k : ℤ)-2*r)) =
      ∑ r ∈ Finset.range k, ∑ i, chebyshevValue (y i) ((k : ℤ)-2*r) := Finset.sum_comm
  calc
    _ = (∑ i, ∑ j, chebyshevConvolution k (y i) (y j)) +
        ∑ i, ∑ r ∈ Finset.range k, chebyshevValue (y i) ((k : ℤ)-2*r) := by
      rw [Finset.sum_add_distrib, hpair]
      abel
    _ = _ := by rw [hA, hS, Finset.sum_add_distrib]

theorem chebyshev_radial_drift (m k : ℕ) (y : Fin m → ℂ) (hy : Function.Injective y) :
    (∑ i, ((4-(y i)^2)*(C ℂ (k : ℤ)).derivative.derivative.eval (y i) -
      3*y i*(C ℂ (k : ℤ)).derivative.eval (y i))) +
      2 * (∑ i, ∑ j ∈ Finset.Ioi i,
        ((4-(y i)^2)*(C ℂ (k : ℤ)).derivative.eval (y i) -
         (4-(y j)^2)*(C ℂ (k : ℤ)).derivative.eval (y j))/(y i-y j)) =
    -(k : ℂ) * ∑ r ∈ Finset.range k,
      ((∑ i, chebyshevValue (y i) (r : ℤ)) * (∑ i, chebyshevValue (y i) ((k : ℤ)-r)) +
        ∑ i, chebyshevValue (y i) ((k : ℤ)-2*r)) := by
  have hp (i j : Fin m) (hj : j ∈ Finset.Ioi i) :
      2 * (((4-(y i)^2)*(C ℂ (k : ℤ)).derivative.eval (y i) -
        (4-(y j)^2)*(C ℂ (k : ℤ)).derivative.eval (y j))/(y i-y j)) =
      -(k : ℂ)*(chebyshevConvolution k (y i) (y j) + chebyshevConvolution k (y j) (y i)) := by
    have hneq : y i-y j ≠ 0 := sub_ne_zero.mpr (fun h => (ne_of_lt (Finset.mem_Ioi.mp hj)) (hy h))
    rw [← mul_div_assoc]
    apply (div_eq_iff hneq).mpr
    linear_combination weighted_C_derivative_pair k (y i) (y j)
  have hP : 2 * (∑ i, ∑ j ∈ Finset.Ioi i,
        ((4-(y i)^2)*(C ℂ (k : ℤ)).derivative.eval (y i) -
         (4-(y j)^2)*(C ℂ (k : ℤ)).derivative.eval (y j))/(y i-y j)) =
      -(k : ℂ) * ∑ i, ∑ j ∈ Finset.Ioi i,
        (chebyshevConvolution k (y i) (y j) + chebyshevConvolution k (y j) (y i)) := by
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    exact hp i j hj
  rw [hP]
  simp_rw [eval_C_diagonal_drift]
  rw [← Finset.mul_sum, ← mul_add, chebyshevConvolution_pair_sum]

end BaileyKeating.TypeC

import PainleveOrthogonalSymplectic.RHOriginMassNonintegerSeries
import PainleveOrthogonalSymplectic.RHOriginMassIntegerSeries
import PainleveOrthogonalSymplectic.RHOriginMatchingExpansion
import PainleveOrthogonalSymplectic.RHModelSigmaGradedProjection

/-! One interface for the arbitrary-order expansions of the continuous mass
difference in the normalized origin Cauchy entry. -/

open Set
open scoped Classical

noncomputable section
namespace PainleveOrthogonalSymplectic

private theorem exists_rhOriginMass_series (a : ℝ) (ha : -1 < a) :
    ∃ u v : ℕ → ℝ, u 0 = rhOriginMass a 0 ∧
      ∀ n : ℕ, ∃ K > (0:ℝ), ∀ x ∈ Ioc (0:ℝ) (1/2),
        |rhOriginMass a x - ∑ k ∈ Finset.range (n+1),
          (u k*x^k + v k*x^k*sigmaExpansionVariable a x)| ≤
          K*x^(n+1)*(1+|sigmaExpansionVariable a x|) := by
  by_cases hnat : isNonnegativeInteger a
  · obtain ⟨n,rfl⟩ := hnat
    obtain ⟨u,v,hu,_,h⟩ := exists_rhOriginMass_integer_log_series_strong n
    refine ⟨u,v,hu.trans (rhOriginMass_zero ha).symm,fun M => ?_⟩
    obtain ⟨K,hK,hBound⟩ := h M
    refine ⟨K,hK,fun x hx => ?_⟩
    have hvar : sigmaExpansionVariable (n:ℝ) x = Real.log x * x^(n+1) := by
      unfold sigmaExpansionVariable
      rw [ite_eq_left ⟨n,rfl⟩,
        show (n:ℝ)+1 = ((n+1:ℕ):ℝ) by norm_num, Real.rpow_natCast,mul_comm]
    rw [hvar, Finset.sum_add_distrib]
    simp_rw [← Finset.sum_mul]
    have hv : |Real.log x*x^(n+1)| = x^(n+1)*|Real.log x| := by
      rw [abs_mul,abs_of_nonneg (pow_nonneg hx.1.le _),mul_comm]
    rw [hv,mul_assoc]
    convert hBound x hx using 1
    rw [mul_comm (Real.log x*x^(n+1))]
  · obtain ⟨u,v,hu,h⟩ := exists_rhOriginMass_noninteger_factored_series ha hnat
    refine ⟨u,v,hu,fun n => ?_⟩
    obtain ⟨K,hK,hBound⟩ := h n
    refine ⟨K,hK,fun x hx => ?_⟩
    have hvar : sigmaExpansionVariable a x = x^(a+1) := by
      simp [sigmaExpansionVariable,hnat]
    rw [hvar,Finset.sum_add_distrib]
    simp_rw [← Finset.sum_mul]
    rw [mul_comm (∑ k ∈ Finset.range (n+1), v k*x^k)]
    exact (hBound x ⟨hx.1,hx.2.trans (by norm_num)⟩).trans
      (le_mul_of_one_le_right (mul_nonneg hK.le (pow_nonneg hx.1.le _)) (by linarith [abs_nonneg (x^(a+1))]))

theorem exists_rhOriginMassDifference_series (a : ℝ) (ha : -1 < a) :
    ∃ u v : ℕ → ℝ, u 0 = 0 ∧
      ∀ n : ℕ, ∃ K > (0:ℝ), ∀ x ∈ Ioc (0:ℝ) (1/2),
        |rhOriginMassDifference a x - ∑ k ∈ Finset.range (n+1),
          (u k*x^k + v k*x^k*sigmaExpansionVariable a x)| ≤
          K*x^(n+1)*(1+|sigmaExpansionVariable a x|) := by
  obtain ⟨u,v,hu,h⟩ := exists_rhOriginMass_series a ha
  let w (k : ℕ) := if k=0 then 0 else u k
  refine ⟨w,v,by simp [w],fun n => ?_⟩
  obtain ⟨K,hK,hBound⟩ := h n
  refine ⟨K,hK,fun x hx => ?_⟩
  have hw : (∑ k ∈ Finset.range (n+1), u k*x^k) =
      (∑ k ∈ Finset.range (n+1), w k*x^k)+rhOriginMass a 0 := by
    rw [Finset.sum_range_succ' (f := fun k => u k*x^k),
      Finset.sum_range_succ' (f := fun k => w k*x^k)]
    simp [w,hu]
  have hB := hBound x hx
  simp only [rhOriginMassDifference,Finset.sum_add_distrib] at hB ⊢
  rw [hw] at hB
  convert hB using 1
  congr 1
  ring

end PainleveOrthogonalSymplectic

import BaileyKeating.GTSpectralAlternant

/-! # The descending spectral Weyl alternant as an exact Vandermonde polynomial -/

noncomputable section
namespace BaileyKeating.TypeC
open Finset MvPolynomial

def descendingVandermondePolynomial (m : ℕ) : MvPolynomial (Fin m) ℂ :=
  ∏ i, ∏ j ∈ Finset.Ioi i, (MvPolynomial.X i - MvPolynomial.X j)

@[simp] theorem eval_descendingVandermondePolynomial (m : ℕ) (y : Fin m → ℂ) :
    MvPolynomial.aeval y (descendingVandermondePolynomial m) =
      ∏ i, ∏ j ∈ Finset.Ioi i, (y i - y j) := by
  simp only [descendingVandermondePolynomial, map_prod, map_sub, MvPolynomial.aeval_X]

theorem spectralWeylAlternant_det_eq_vandermonde (m : ℕ) :
    (spectralWeylAlternant m).det = descendingVandermondePolynomial m := by
  have hc (p : MvPolynomial (Fin m) ℂ) :
      Continuous (fun x : Fin m → ℂˣ => MvPolynomial.aeval (spectralCoordinate x) p) := by
    change Continuous (fun x : Fin m → ℂˣ => MvPolynomial.eval (spectralCoordinate x) p)
    exact (MvPolynomial.continuous_eval p).comp (continuous_pi (fun i => continuous_spectralCoordinate i))
  have hfun : (fun x : Fin m → ℂˣ => MvPolynomial.aeval (spectralCoordinate x)
      (spectralWeylAlternant m).det) =
      (fun x => MvPolynomial.aeval (spectralCoordinate x) (descendingVandermondePolynomial m)) := by
    apply weyl_regular_ext (hc _) (hc _)
    intro x hx
    have hf : (∏ j, ((x j : ℂ) - (x j : ℂ)⁻¹)) ≠ 0 := by
      intro hz
      apply hx
      rw [weylDenominator_det_spectralAlternant, hz, zero_mul]
    rw [eval_descendingVandermondePolynomial]
    apply mul_left_cancel₀ hf
    exact (weylDenominator_det_spectralAlternant x).symm.trans (weylDenominator_det_spectral x)
  apply MvPolynomial.funext
  intro y
  obtain ⟨x, rfl⟩ := spectralCoordinate_surjective m y
  exact congrFun hfun x

theorem spectralWeylAlternant_det_ne_zero (m : ℕ) :
    (spectralWeylAlternant m).det ≠ 0 := by
  rw [spectralWeylAlternant_det_eq_vandermonde]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (fun h => (ne_of_lt (Finset.mem_Ioi.mp hj)) (MvPolynomial.X_injective h))

theorem injective_of_eval_spectralWeyl_det_ne_zero (m : ℕ) (y : Fin m → ℂ)
    (hD : MvPolynomial.aeval y (spectralWeylAlternant m).det ≠ 0) : Function.Injective y := by
  rw [spectralWeylAlternant_det_eq_vandermonde, eval_descendingVandermondePolynomial] at hD
  have hp (i j : Fin m) (hij : i < j) : y i ≠ y j := by
    exact sub_ne_zero.mp ((Finset.prod_ne_zero_iff.mp
      (Finset.prod_ne_zero_iff.mp hD i (Finset.mem_univ i))) j (Finset.mem_Ioi.mpr hij))
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hp i j h hij
  · exact hp j i h hij.symm

end BaileyKeating.TypeC

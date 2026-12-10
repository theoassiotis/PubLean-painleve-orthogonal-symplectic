import SymplecticOrthogonal.Applications
import SymplecticOrthogonal.BesselOrderedLaw
import SymplecticOrthogonal.JacobiBesselLaplaceEndpoint
import SymplecticOrthogonal.LaguerreMomentPortfolio
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The elementary moments appearing in Corollary 1.12. -/

open Finset MeasureTheory
open scoped Topology

noncomputable section

namespace SymplecticOrthogonal

private theorem integrable_besselElementary_pow (a : ℝ) (ha : 0 < a)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν)
    {p : ℕ} (hp : 0 < p) (hp' : (p : ℝ) < a + 1) (l : ℕ) :
    Integrable (fun ω => besselElementary l ω ^ p) ν.toMeasure := by
  classical
  cases l with
  | zero => simp
  | succ l =>
    let h (j : Fin (l + 1)) : ℕ := if j = Fin.last l then p else 0
    have hlast : h (Fin.last l) ≠ 0 := by simp [h, hp.ne']
    have hsum : (∑ j, (h j : ℝ)) = p := by simp [h, Nat.cast_ite]
    have hI := (proposition1_4 l a h ν ha hν hlast (by rwa [hsum])).1
    convert hI using 1
    funext ω
    unfold besselElementaryMoment
    rw [Finset.prod_eq_single (Fin.last l)]
    · simp [h]
    · intro j _ hj
      simp [h, hj]
    · simp

/-- A product of (s) elementary statistics of the same Bessel configuration is
integrable if (s<a+1), independently of the orders of those statistics. -/
theorem integrable_besselElementary_product (a : ℝ) (ha : 0 < a)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν)
    {s : ℕ} (hs : 0 < s) (hsa : (s : ℝ) < a + 1) (d : Fin s → ℕ) :
    Integrable (fun ω => ∏ i, besselElementary (d i) ω) ν.toMeasure := by
  classical
  have hp := (bessel_orderedLaw a ν (by linarith) hν).1
  have hI : Integrable (fun ω => ∑ i, besselElementary (d i) ω ^ s) ν.toMeasure :=
    integrable_finsetSum _ fun i _ => integrable_besselElementary_pow a ha hν hs hsa (d i)
  apply hI.mono' (Finset.measurable_prod _ fun i _ => measurable_besselElementary (d i)).aestronglyMeasurable
  filter_upwards [hp] with ω hω
  let e (i : Fin s) := besselElementary (d i) ω
  have he (i : Fin s) : 0 ≤ e i := besselElementary_nonneg hω.2.1 _
  obtain ⟨j, hj, hmax⟩ := exists_max_image univ e ⟨⟨0, hs⟩, mem_univ _⟩
  change ‖∏ i, e i‖ ≤ ∑ i, e i ^ s
  rw [Real.norm_of_nonneg (prod_nonneg fun i _ => he i)]
  calc
    (∏ i, e i) ≤ ∏ _ : Fin s, e j :=
      Finset.prod_le_prod₀ (fun i _ => he i) fun i hi => hmax i hi
    _ = e j ^ s := by simp
    _ ≤ ∑ i, e i ^ s := single_le_sum (fun i _ => pow_nonneg (he i) s) hj

/-- The Bessel joint moments in Corollary 1.12 are integrable in both the
symplectic and the even orthogonal parameter ranges. -/
theorem polynomialDerivativeConstant_integrable (s k : ℕ) (hs : 0 < s) :
    (∀ ν : ProbabilityMeasure InverseWishart.Omega, IsBesselLaw ((s : ℝ) + 1 / 2) ν →
      PolynomialDerivativeConstantIntegrable s k ν) ∧
    (∀ ν : ProbabilityMeasure InverseWishart.Omega, IsBesselLaw ((s : ℝ) - 1 / 2) ν →
      PolynomialDerivativeConstantIntegrable s k ν) := by
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs
  constructor <;> intro ν hν j
  · exact integrable_besselElementary_product _ (by linarith) hν hs (by linarith) (fun i => (j i).val)
  · exact integrable_besselElementary_product _ (by linarith) hν hs (by linarith) (fun i => (j i).val)

theorem polynomialDerivativeConstant_eq_integral (s k : ℕ)
    (ν : ProbabilityMeasure InverseWishart.Omega) (hI : PolynomialDerivativeConstantIntegrable s k ν) :
    polynomialDerivativeConstant s k ν = ∫ ω, derivativeLimit k ω ^ s ∂ν.toMeasure := by
  classical
  let c (j : Fin (k / 2 + 1)) : ℝ :=
    (k.factorial : ℝ) / (4 ^ j.val * ((k - 2 * j.val).factorial : ℝ))
  let g (j : Fin s → Fin (k / 2 + 1)) (ω : InverseWishart.Omega) :=
    (∏ i, c (j i)) * ∏ i, besselElementary (j i).val ω
  have hg (j) : Integrable (g j) ν.toMeasure := (hI j).const_mul _
  have heq (ω : InverseWishart.Omega) : (∑ j, g j ω) = derivativeLimit k ω ^ s := by
    have hcoeff : (∑ j, c j * besselElementary j.val ω) = derivativeLimit k ω := by
      unfold derivativeLimit
      exact Fin.sum_univ_eq_sum_range
        (fun j => (k.factorial : ℝ) / (4 ^ j * ((k - 2 * j).factorial : ℝ)) * besselElementary j ω) _
    rw [← hcoeff]
    calc
      _ = ∑ j : Fin s → Fin (k / 2 + 1), ∏ i, c (j i) * besselElementary (j i).val ω := by
        apply Finset.sum_congr rfl
        intro j _
        change ((∏ i, c (j i)) * ∏ i, besselElementary (j i).val ω) = _
        rw [Finset.prod_mul_distrib]
      _ = ∏ _ : Fin s, ∑ j, c j * besselElementary j.val ω := by
        symm
        simpa only [Fintype.piFinset_univ] using
          (Finset.prod_univ_sum (fun _ : Fin s => (univ : Finset (Fin (k / 2 + 1))))
            (fun _ j => c j * besselElementary j.val ω))
      _ = _ := by simp
  rw [← integral_congr_ae (Filter.Eventually.of_forall heq), integral_finsetSum _ (fun j _ => hg j)]
  unfold polynomialDerivativeConstant
  simp only [g, c, integral_const_mul]

/-- The unweighted total exponent controls the integrability of an
elementary-symmetric monomial, including zero exponents. -/
theorem integrable_besselElementaryMoment_of_total {m : ℕ} (h : Fin m → ℕ)
    (a : ℝ) (ha : 0 < a) {ν : ProbabilityMeasure InverseWishart.Omega}
    (hν : IsBesselLaw a ν) (hH : (∑ j, (h j : ℝ)) < a + 1) :
    Integrable (besselElementaryMoment h) ν.toMeasure := by
  classical
  let H : ℕ := ∑ j, h j
  by_cases hp : H = 0
  · have hz (j : Fin m) : h j = 0 := by
      have hj : h j ≤ H := single_le_sum (fun i _ => Nat.zero_le (h i)) (mem_univ j)
      omega
    have hOne : besselElementaryMoment h = fun _ => 1 := by
      funext ω
      simp only [besselElementaryMoment, hz, pow_zero, Finset.prod_const_one]
    rw [hOne]
    exact integrable_const 1
  let I := Σ j : Fin m, Fin (h j)
  have hcard : Fintype.card I = H := by simp [I, H]
  let e : Fin H ≃ I := (finCongr hcard.symm).trans (Fintype.equivFin I).symm
  let d (i : Fin H) := (e i).1.val + 1
  have heq (ω : InverseWishart.Omega) :
      (∏ i, besselElementary (d i) ω) = besselElementaryMoment h ω := by
    calc
      _ = ∏ u : I, besselElementary (u.1.val + 1) ω := Equiv.prod_comp e _
      _ = _ := by
        unfold I besselElementaryMoment
        rw [Fintype.prod_sigma]
        simp
  have hHR : (H : ℝ) < a + 1 := by simpa only [H, Nat.cast_sum] using hH
  exact (integrable_besselElementary_product a ha hν (Nat.pos_of_ne_zero hp) hHR d).congr
    (Filter.Eventually.of_forall heq)

/-- The combined damped elementary moment has a right limit at zero on
the full unweighted moment range for Corollary 1.12. -/
theorem besselElementaryLaplace_endpoint {m : ℕ} (h : Fin m → ℕ)
    (a : ℝ) (ha : 0 < a) {ν : ProbabilityMeasure InverseWishart.Omega}
    (hν : IsBesselLaw a ν) (hH : (∑ j, (h j : ℝ)) < a + 1) :
    (∀ t : ℝ, 0 ≤ t → Integrable (besselElementaryLaplaceIntegrand h t) ν.toMeasure) ∧
      ContinuousWithinAt (fun t => ∫ ω, besselElementaryLaplaceIntegrand h t ω ∂ν.toMeasure)
        (Set.Ici 0) 0 := by
  have hI := integrable_besselElementaryMoment_of_total h a ha hν hH
  have hp := measurable_besselPowerSum 1
  have hp₀ : ∀ᵐ ω ∂ν.toMeasure, 0 ≤ besselPowerSum 1 ω :=
    ae_of_all _ fun _ => ENNReal.toReal_nonneg
  exact ⟨fun _ ht => integrable_exp_neg_mul_weight hp hp₀ hI ht,
    continuousWithinAt_exp_neg_mul_weight_integral hp hp₀ hI⟩

end SymplecticOrthogonal

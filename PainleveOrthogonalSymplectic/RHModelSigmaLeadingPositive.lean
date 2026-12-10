module

public import PainleveOrthogonalSymplectic.RHOriginCauchyPositiveZero
public import PainleveOrthogonalSymplectic.RHModelSigmaLeadingZero
public import PainleveOrthogonalSymplectic.RHModelSigmaLeadingNegative
import Mathlib.Tactic

open Complex Filter MeasureTheory Metric Set
open scoped Topology Real Matrix Matrix.Norms.Operator

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

private theorem positiveShape_fractional_factor {a x : ℝ}
    (ha : -1 < a) (hx : 0 < x) :
    let q : ℝ := Real.sqrt π * (2 : ℝ) ^ (-a) / Real.Gamma (a + 1)
    q^2 / (4 * π) * ((2 * x) ^ (a + 1) * Real.Gamma (-a - 1)) =
        (π / Real.sin (π * a)) * x ^ (a + 1) * (2 : ℝ) ^ (-a - 1) /
          (Real.Gamma (1 + a) ^ 2 * Real.Gamma (2 + a)) := by
  have hΓ : Real.Gamma (-a - 1) * Real.Gamma (2 + a) = π / Real.sin (π * a) := by
    have h := Real.Gamma_mul_Gamma_one_sub (-a - 1)
    rw [show 1 - (-a-1) = 2+a by ring,
      show π * (-a-1) = -(π * a + π) by ring, Real.sin_neg, Real.sin_add_pi, neg_neg] at h
    exact h
  have hΓ₀ : Real.Gamma (a + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ₂ : Real.Gamma (2 + a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hP : ((2 : ℝ) ^ (-a)) ^ 2 * (2 : ℝ) ^ (a + 1) = (2 : ℝ) ^ (-a - 1) * 4 := by
    rw [pow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show -a + -a + (a + 1) = (-a - 1) + 2 by ring,
      Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_two]
    norm_num
  have hΓ' : Real.Gamma (-a - 1) = (π / Real.sin (π * a)) / Real.Gamma (2 + a) :=
    (eq_div_iff hΓ₂).2 hΓ
  dsimp only
  rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.mul_rpow zero_le_two hx.le,
    hΓ', show 1 + a = a + 1 by ring]
  calc
    _ = (((2 : ℝ) ^ (-a)) ^ 2 * (2 : ℝ) ^ (a + 1)) *
      ((π / Real.sin (π * a)) * x ^ (a + 1) / (4 * (Real.Gamma (a+1) ^ 2 * Real.Gamma (2+a)))) := by
      field_simp [hΓ₀, hΓ₂, Real.pi_ne_zero]
    _ = _ := by rw [hP]; ring

private theorem originMass_poly_tail (a : ℝ) (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) :
    |(∑ k ∈ Finset.range (n + 2), rhOriginMassRegularCoefficient a k * x ^ k) -
        Real.Gamma (a+1) + 2*x*Real.Gamma a| ≤
      (∑ k ∈ Finset.range n, |rhOriginMassRegularCoefficient a (2 + k)|) * x^2 := by
  rw [show n + 2 = 2 + n by omega, Finset.sum_range_add]
  have h₂ : (∑ k ∈ Finset.range 2, rhOriginMassRegularCoefficient a k * x ^ k) =
      Real.Gamma (a+1) - 2*x*Real.Gamma a := by
    norm_num [Finset.sum_range_succ, rhOriginMassRegularCoefficient]
    ring
  rw [h₂, show Real.Gamma (a+1) - 2*x*Real.Gamma a +
    (∑ k ∈ Finset.range n, rhOriginMassRegularCoefficient a (2+k)*x^(2+k)) -
      Real.Gamma (a+1) + 2*x*Real.Gamma a =
        (∑ k ∈ Finset.range n, rhOriginMassRegularCoefficient a (2+k)*x^(2+k)) by ring]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul, abs_of_nonneg (pow_nonneg hx _)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx hx₁ (by omega)) (abs_nonneg _)

private theorem positiveNoninteger_mass_control {a : ℝ} (ha : 0 < a) (hna : ¬ isNonnegativeInteger a) :
    let q : ℝ := Real.sqrt π * (2 : ℝ) ^ (-a) / Real.Gamma (a + 1)
    ∃ D > (0 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ),
      |x * (-(1 + 2 * a) / (2 * a)) +
        q^2/(4*π)*(rhOriginMassDifference a x + 2*x*Real.Gamma a) - sigmaLeading a x| ≤ D*x^2 := by
  let q : ℝ := Real.sqrt π * (2 : ℝ) ^ (-a) / Real.Gamma (a + 1)
  let m := ⌊a⌋₊ + 1
  let b := a - (m : ℝ)
  let L := ∑ k ∈ Finset.range m, |rhOriginMassRegularCoefficient a (2+k)|
  have hL : 0 ≤ L := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hba : b + (m : ℝ) = a := sub_add_cancel a _
  obtain ⟨C, hC, hMass⟩ := exists_rhOriginMass_noninteger_expansion ha.le hna
  change ∀ x > 0, |rhOriginMass a x - rhOriginNonintegerMassApprox b m x| ≤ C*x^(a+2) at hMass
  refine ⟨1 + q^2/(4*π)*(C+L), by positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with x hx
  let P := ∑ k ∈ Finset.range (m+2), rhOriginMassRegularCoefficient a k*x^k
  let p := (2*x)^(a+1)*Real.Gamma (-a-1)
  have hApprox : rhOriginNonintegerMassApprox b m x = P + p := by
    dsimp only [rhOriginNonintegerMassApprox, P, p]
    rw [hba, show -b - (m : ℝ) - 1 = -a - 1 by linarith only [hba]]
  have hMass' := hMass x hx.1
  rw [hApprox] at hMass'
  have ha₁ : -1 < a := by linarith
  have hPow : x^(a+2) ≤ x^(2:ℕ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (by linarith)
  have hM : |rhOriginMassDifference a x + 2*x*Real.Gamma a - p| ≤ (C+L)*x^2 := by
    rw [rhOriginMassDifference, rhOriginMass_zero ha₁,
      show rhOriginMass a x - Real.Gamma (a+1) + 2*x*Real.Gamma a - p =
        (rhOriginMass a x - (P+p)) + (P - Real.Gamma (a+1) + 2*x*Real.Gamma a) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (hMass'.trans
      (mul_le_mul_of_nonneg_left hPow hC.le)) (originMass_poly_tail a m hx.1.le hx.2)).trans_eq (by ring))
  have hp : q^2/(4*π)*p = (π / Real.sin (π*a))*x^(a+1)*(2:ℝ)^(-a-1) /
      (Real.Gamma (1+a)^2*Real.Gamma (2+a)) := positiveShape_fractional_factor ha₁ hx.1
  have hLead : sigmaLeading a x = x * (-(1 + 2 * a) / (2 * a)) + q^2/(4*π)*p := by
    simp only [sigmaLeading, ite_eq_right ha.ne', ite_eq_right hna]
    exact congrArg (_ + ·) hp.symm
  rw [hLead]
  rw [show x * (-(1 + 2 * a) / (2 * a)) + q^2/(4*π)*(rhOriginMassDifference a x + 2*x*Real.Gamma a) -
        (x * (-(1 + 2 * a) / (2 * a)) + q^2/(4*π)*p) =
        q^2/(4*π)*(rhOriginMassDifference a x + 2*x*Real.Gamma a - p) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ q^2/(4*π))]
  exact (mul_le_mul_of_nonneg_left hM (by positivity)).trans (by nlinarith only [sq_nonneg x])

/-- The positive noninteger range of Proposition 1.10 for actual model families. -/
theorem modelRH_proposition1_10_positiveNoninteger {a : ℝ} (ha : 0 < a)
    (hna : ¬ isNonnegativeInteger a) {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x)) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ M > (0 : ℝ), ∀ x ∈ Ioc 0 δ,
      |rhModelSigmaValue a x (C x) - sigmaLeading a x| ≤ M * sigmaLeadingError a x :=
  modelRH_proposition1_10_positiveShape_of_mass ha hModel (positiveNoninteger_mass_control ha hna)

private theorem positiveInteger_mass_control {m : ℕ} (hm : 0 < m) :
    let a : ℝ := m
    let q : ℝ := Real.sqrt π * (2 : ℝ) ^ (-a) / Real.Gamma (a + 1)
    ∃ D > (0 : ℝ), ∀ᶠ x in 𝓝[>] (0 : ℝ),
      |x * (-(1 + 2 * a) / (2 * a)) +
        q^2/(4*π)*(rhOriginMassDifference a x + 2*x*Real.Gamma a) - sigmaLeading a x| ≤ D*x^2 := by
  let a : ℝ := m
  have ha : 0 < a := Nat.cast_pos.mpr hm
  have ha₁ : -1 < a := by linarith
  let q : ℝ := Real.sqrt π * (2 : ℝ) ^ (-a) / Real.Gamma (a + 1)
  let n := m-1
  have hmn : m+1 = n+2 := by dsimp only [n]; omega
  let L := ∑ k ∈ Finset.range n, |rhOriginMassRegularCoefficient a (2+k)|
  have hL : 0 ≤ L := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  let H : ℝ := (-1 : ℝ)^m / ((m+1).factorial : ℝ)
  let Z : ℝ := Real.log 2 + (2*Real.eulerMascheroniConstant - (harmonic (m+1) : ℝ))
  let T : ℝ := |H| * 2^(m+1) * |Z|
  obtain ⟨C, hC, hMass⟩ := exists_rhOriginMass_integer_expansion m
  refine ⟨1 + q^2/(4*π)*(2*C+L+T), by dsimp only [T]; positivity, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/2)] with x hx
  have hx₁ : x ≤ 1 := by linarith [hx.2]
  have h2x : 2*x ≤ 1 := by linarith [hx.2]
  let P := ∑ k ∈ Finset.range (n+2), rhOriginMassRegularCoefficient a k*x^k
  let p := H*((2*x)^(m+1)*Real.log x)
  have hp : q^2/(4*π)*p = ((-1 : ℝ)^m * Real.log x) * x^(a+1)*(2:ℝ)^(-a-1) /
      (Real.Gamma (1+a)^2*Real.Gamma (2+a)) := by
    have hΓ : Real.Gamma (2+a) = ((m+1).factorial : ℝ) := by
      rw [show 2+a = ((m+1 : ℕ) : ℝ) + 1 by dsimp only [a]; push_cast; ring, Real.Gamma_nat_eq_factorial]
    have hP : ((2 : ℝ)^(-a))^2 * (2 : ℝ)^(a+1) = (2 : ℝ)^(-a-1)*4 := by
      rw [pow_two, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show -a + -a + (a+1) = (-a-1)+2 by ring,
        Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_two]
      norm_num
    dsimp only [q,p,H]
    rw [div_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le,
      ← Real.rpow_natCast (2*x) (m+1), show ((m+1 : ℕ):ℝ) = a + 1 by simp [a],
      Real.mul_rpow zero_le_two hx.1.le,
      hΓ, show 1+a = a+1 by ring]
    calc
      _ = (((2 : ℝ)^(-a))^2*(2 : ℝ)^(a+1))*
          (((-1 : ℝ)^m * Real.log x)*x^(a+1)/(4*(Real.Gamma (a+1)^2*((m+1).factorial : ℝ)))) := by
        field_simp [Real.pi_ne_zero, (Real.Gamma_pos_of_pos (by linarith : 0 < a+1)).ne',
          show ((m+1).factorial : ℝ) ≠ 0 by positivity]
      _ = _ := by rw [hP]; ring
  have hApprox : rhOriginIntegerMassApprox m x = P + p + H*((2*x)^(m+1)*Z) := by
    simp only [rhOriginIntegerMassApprox, hmn, Real.log_mul two_ne_zero hx.1.ne', P, p, H, Z, a]
    ring
  have hExtra : |H*((2*x)^(m+1)*Z)| ≤ T*x^2 := by
    rw [mul_pow, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^(m+1)),
      abs_of_nonneg (pow_nonneg hx.1.le _)]
    calc
      _ = T*x^(m+1) := by dsimp only [T]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hx.1.le hx₁ (by omega)) (by dsimp only [T]; positivity)
  have hxPos : 0 < 2*x := mul_pos zero_lt_two hx.1
  have hLog : -Real.log (2*x) ≤ (2*x)⁻¹-1 := by
    linarith only [Real.one_sub_inv_le_log_of_pos hxPos]
  have hLogB : x * |Real.log (2*x)| ≤ 1 := by
    rw [abs_of_nonpos (Real.log_nonpos hxPos.le h2x)]
    apply (mul_le_mul_of_nonneg_left hLog hx.1.le).trans
    rw [show x*((2*x)⁻¹-1) = 1/2-x by field_simp [hx.1.ne']]
    linarith [hx.1]
  have hPow : x^(m+2)*(1 + |Real.log (2*x)|) ≤ 2*x^2 := by
    calc
      _ ≤ x^(3:ℕ)*(1 + |Real.log (2*x)|) := mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hx.1.le hx₁ (by omega)) (by positivity)
      _ = x^2*(x+x * |Real.log (2*x)|) := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (show x+x * |Real.log (2*x)| ≤ 2 by linarith) (sq_nonneg x)
        linarith only [h]
  have hMass' := hMass x hx.1 h2x
  rw [hApprox] at hMass'
  have hM : |rhOriginMassDifference a x + 2*x*Real.Gamma a - p| ≤ (2*C+L+T)*x^2 := by
    rw [rhOriginMassDifference, rhOriginMass_zero ha₁,
      show rhOriginMass a x - Real.Gamma (a+1) + 2*x*Real.Gamma a - p =
        (rhOriginMass a x - (P+p+H*((2*x)^(m+1)*Z))) +
          (P - Real.Gamma (a+1) + 2*x*Real.Gamma a) + H*((2*x)^(m+1)*Z) by ring]
    have h₀ := hMass'.trans (mul_le_mul_of_nonneg_left hPow hC.le)
    exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans
      (add_le_add h₀ (originMass_poly_tail a n hx.1.le hx₁))) hExtra).trans_eq (by ring))
  have hLead : sigmaLeading a x = x * (-(1 + 2 * a) / (2 * a)) + q^2/(4*π)*p := by
    simp only [sigmaLeading, ite_eq_right ha.ne', ite_eq_left (show isNonnegativeInteger a from ⟨m,rfl⟩),
      show ⌊a⌋₊ = m by simp [a]]
    exact congrArg (_ + ·) hp.symm
  rw [hLead]
  rw [show x * (-(1 + 2 * a) / (2 * a)) + q^2/(4*π)*(rhOriginMassDifference a x + 2*x*Real.Gamma a) -
        (x * (-(1 + 2 * a) / (2 * a)) + q^2/(4*π)*p) =
        q^2/(4*π)*(rhOriginMassDifference a x + 2*x*Real.Gamma a - p) by ring,
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ q^2/(4*π))]
  exact (mul_le_mul_of_nonneg_left hM (by positivity)).trans (by nlinarith only [sq_nonneg x])

/-- Proposition 1.10 over the entire admissible range, for actual model families. -/
theorem modelRH_proposition1_10 {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x)) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ M > (0 : ℝ), ∀ x ∈ Ioc 0 δ,
      |rhModelSigmaValue a x (C x) - sigmaLeading a x| ≤ M * sigmaLeadingError a x := by
  rcases lt_trichotomy a 0 with h | rfl | h
  · exact modelRH_proposition1_10_negativeShape ha h hModel
  · exact modelRH_proposition1_10_zeroShape hModel
  · by_cases hna : isNonnegativeInteger a
    · obtain ⟨m, rfl⟩ := hna
      exact modelRH_proposition1_10_positiveShape_of_mass h hModel (positiveInteger_mass_control (Nat.cast_pos.mp h))
    · exact modelRH_proposition1_10_positiveNoninteger h hna hModel

/-- Equation (10) identifies the scalar in Proposition 1.10. -/
theorem IsModelSigma.leading_expansion {a : ℝ} (ha : -1 < a) {σ : ℝ → ℝ}
    (hσ : IsModelSigma a σ) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ M > (0 : ℝ), ∀ x ∈ Ioc 0 δ,
      |σ x - sigmaLeading a x| ≤ M * sigmaLeadingError a x := by
  let U (x : ℝ) : (ℂ → RHMatrix) × RHMatrix :=
    if hx : 0 < x then ⟨(hσ x hx).choose, (hσ x hx).choose_spec.choose⟩ else ⟨0, 0⟩
  have hU (x : ℝ) (hx : 0 < x) : ModelRH a x (U x).1 (U x).2 ∧
      (σ x : ℂ) = -(Complex.I / 2) * (U x).2 0 1 + (1 - 4 * (a : ℂ) ^ 2) / 16 - x := by
    simpa only [U, dite_eq_left hx] using (hσ x hx).choose_spec.choose_spec
  obtain ⟨δ, hδ, M, hM, hBound⟩ := modelRH_proposition1_10 ha (fun x hx => (hU x hx).1)
  refine ⟨δ, hδ, M, hM, fun x hx => ?_⟩
  have he : σ x = rhModelSigmaValue a x (U x).2 :=
    Complex.ofReal_injective ((hU x hx.1).2.trans (hU x hx.1).1.sigmaValue_eq.symm)
  rw [he]
  exact hBound x hx


 
theorem proposition1_10_of_modelSigma {σ : ℝ → ℝ → ℝ}
    (hσ : ∀ a > (-1 : ℝ), IsModelSigma a (σ a)) : Proposition1_10 σ :=
  fun a ha => (hσ a ha).leading_expansion ha

end PainleveOrthogonalSymplectic

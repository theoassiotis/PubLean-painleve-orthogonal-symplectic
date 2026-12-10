module

public import PainleveOrthogonalSymplectic.BesselIExpansion
public import PainleveOrthogonalSymplectic.BesselInfinityNormalization
public import PainleveOrthogonalSymplectic.BesselAdjacentExpansion
import Mathlib.Tactic

/-! Exact normalization of the endpoint expansion. -/

open scoped BigOperators

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

private theorem bessel_prefactor_algebra (P G C ZH ZA ZS E F R S : ℂ)
    (hP : P ≠ 0) (hG : G ≠ 0) (hC : C ≠ 0) (hZS : ZS ≠ 0) :
    (P * ZH * E / C) * ((R * ZA / (P * G)) * (F * S)) * (G * ZS⁻¹) =
      (R * S / C) * ((ZH * ZA) / ZS) * (E * F) := by
  field_simp

private theorem bessel_cpow_pos_mul {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ≠ 0) (a : ℂ) :
    ((r : ℂ) * z) ^ a = (r : ℂ) ^ a * z ^ a := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz),
    Complex.log_ofReal_mul hr hz, add_mul, Complex.exp_add,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    Complex.cpow_def_of_ne_zero hz, Complex.ofReal_log hr.le]

/-- Exact cancellation of the Poisson prefactor and its leading Laplace moment. -/
theorem besselI_endpoint_normalization {a : ℝ} (ha : -(1 / 2 : ℝ) < a)
    {z : ℂ} (hz : 0 < z.re) :
    ((Real.sqrt Real.pi : ℂ) * z ^ (1 / 2 : ℂ) * Complex.exp (-z) /
      besselInverseSqrtTwo) *
      (((z / 2) ^ (a : ℂ) / ((Real.sqrt Real.pi : ℂ) *
        Complex.Gamma ((a : ℂ) + 1 / 2))) *
        (Complex.exp z * ((2 : ℝ) ^ (a - 1 / 2) : ℝ))) *
      (Complex.Gamma ((a : ℂ) + 1 / 2) * (1 / z) ^ ((a : ℂ) + 1 / 2)) = 1 := by
  have hz0 : z ≠ 0 := by intro h; simp [h] at hz
  have hΓ : Complex.Gamma ((a : ℂ) + 1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have hπ : (Real.sqrt Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hscale : (z / 2) ^ (a : ℂ) = ((1 / 2 : ℝ) ^ a : ℝ) * z ^ (a : ℂ) := by
    rw [show z / 2 = ((1 / 2 : ℝ) : ℂ) * z by push_cast; ring,
      bessel_cpow_pos_mul (by norm_num) hz0, ← Complex.ofReal_cpow (by norm_num)]
  have hreal : (1 / 2 : ℝ) ^ a * (2 : ℝ) ^ (a - 1 / 2) = (Real.sqrt 2)⁻¹ := by
    rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
      ← Real.rpow_add (by norm_num)]
    rw [show -a + (a - (2 : ℝ)⁻¹) = -(1 / 2 : ℝ) by ring,
      Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
  have hzi : (1 / z) ^ ((a : ℂ) + 1 / 2) = (z ^ ((a : ℂ) + 1 / 2))⁻¹ := by
    rw [one_div, Complex.inv_cpow _ _ (Complex.slitPlane_arg_ne_pi (Or.inl hz))]
  have hzpow : z ^ ((a : ℂ) + 1 / 2) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hz0]
    exact Complex.exp_ne_zero _
  rw [hscale, hzi]
  have hpow : z ^ (1 / 2 : ℂ) * z ^ (a : ℂ) = z ^ ((a : ℂ) + 1 / 2) := by
    rw [← Complex.cpow_add _ _ hz0]
    congr 1
    ring
  have he : Complex.exp (-z) * Complex.exp z = 1 := by rw [← Complex.exp_add]; simp
  have hc : (((1 / 2 : ℝ) ^ a : ℝ) : ℂ) * (((2 : ℝ) ^ (a - 1 / 2) : ℝ) : ℂ) =
      besselInverseSqrtTwo := by rw [← Complex.ofReal_mul, hreal]; rfl
  have hc0 : besselInverseSqrtTwo ≠ 0 := Complex.ofReal_ne_zero.mpr (by
    change (Real.sqrt 2)⁻¹ ≠ 0
    positivity)
  rw [bessel_prefactor_algebra _ _ _ _ _ _ _ _ _ _ hπ hΓ hc0 hzpow, hc, hpow, he]
  simp [hc0, hz0]

/-- The normalized Bessel value times its leading endpoint moment is exactly the endpoint
integral. This identifies the scalar normalization without any asymptotic premise. -/
theorem besselNormalizedIArgument_endpoint {a : ℝ} (ha : -(1 / 2 : ℝ) < a)
    {z : ℂ} (hz : 0 < z.re) :
    besselNormalizedIArgument a z *
      (Complex.Gamma ((a : ℂ) + 1 / 2) * (1 / z) ^ ((a : ℂ) + 1 / 2)) =
      (∫ t in (0 : ℝ)..2, Complex.exp (-z * t) *
        ((t ^ (a - 1 / 2) * besselIEndpointKernel a t : ℝ) : ℂ)) := by
  rw [besselNormalizedIArgument, besselI_poisson_endpoint ha]
  calc
    _ = (((Real.sqrt Real.pi : ℂ) * z ^ (1 / 2 : ℂ) * Complex.exp (-z) /
      besselInverseSqrtTwo) *
      (((z / 2) ^ (a : ℂ) / ((Real.sqrt Real.pi : ℂ) *
        Complex.Gamma ((a : ℂ) + 1 / 2))) *
        (Complex.exp z * ((2 : ℝ) ^ (a - 1 / 2) : ℝ))) *
      (Complex.Gamma ((a : ℂ) + 1 / 2) * (1 / z) ^ ((a : ℂ) + 1 / 2))) *
      (∫ t in (0 : ℝ)..2, Complex.exp (-z * t) *
        ((t ^ (a - 1 / 2) * besselIEndpointKernel a t : ℝ) : ℂ)) := by ring
    _ = _ := by rw [besselI_endpoint_normalization ha hz, one_mul]

/-- A fully explicit normalized degree-four error bound. On any fixed central sector the
Gamma weight on the left and the two exponential terms give the usual order-five remainder. -/
theorem exists_besselNormalizedIArgument_weighted_bound {a : ℝ} (ha : -(1 / 2 : ℝ) < a) :
    ∃ C > 0, ∀ z : ℂ, 1 ≤ z.re →
      ‖besselNormalizedIArgument a z - besselHankelPolynomial a (-z⁻¹)‖ *
        (Real.Gamma (a + 1 / 2) * ‖z⁻¹‖ ^ (a + 1 / 2)) ≤
      C * (1 / z.re) ^ (a + 4 + 3 / 2) * Real.Gamma (a + 4 + 3 / 2) +
        Real.exp (-z.re) *
          (∫ t in (1 : ℝ)..2, t ^ (a - 1 / 2) * besselIEndpointKernel a t) +
        Real.exp (-(z.re / 2)) *
          (∑ k ∈ Finset.range 5, |besselIEndpointCoefficient a k| *
            (2 : ℝ) ^ (a + 1 / 2 + (k : ℝ)) * Real.Gamma (a + 1 / 2 + (k : ℝ))) := by
  obtain ⟨C, hCpos, hC⟩ := exists_besselIEndpoint_expansion_bound ha 4
  refine ⟨C, hCpos, ?_⟩
  intro z hz
  have hzpos : 0 < z.re := lt_of_lt_of_le zero_lt_one hz
  have hp : 0 < a + 1 / 2 := by linarith
  let L : ℂ := Complex.Gamma ((a : ℂ) + 1 / 2) * (1 / z) ^ ((a : ℂ) + 1 / 2)
  have hnorm : ‖L‖ = Real.Gamma (a + 1 / 2) * ‖z⁻¹‖ ^ (a + 1 / 2) := by
    dsimp only [L]
    rw [show (a : ℂ) + 1 / 2 = ((a + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      norm_mul, Complex.Gamma_ofReal, Complex.norm_real,
      Real.norm_of_nonneg (Real.Gamma_pos_of_pos hp).le, Complex.norm_cpow_real, one_div]
    simp only [one_div]
  have hpoly : (∑ k ∈ Finset.range (4 + 1),
      (-1 : ℂ) ^ k * besselHankelCoefficient a k * (1 / z) ^ k) =
      besselHankelPolynomial a (-z⁻¹) := by
    unfold besselHankelPolynomial
    apply Finset.sum_congr rfl
    intro k hk
    rw [neg_pow, one_div]
    ring
  have he : (besselNormalizedIArgument a z - besselHankelPolynomial a (-z⁻¹)) * L =
      (∫ t in (0 : ℝ)..2, Complex.exp (-z * t) *
        ((t ^ (a - 1 / 2) * besselIEndpointKernel a t : ℝ) : ℂ)) -
      L * besselHankelPolynomial a (-z⁻¹) := by
    rw [sub_mul, besselNormalizedIArgument_endpoint ha hzpos]
    ring
  have h := hC z hz
  rw [hpoly] at h
  change ‖_ - L * besselHankelPolynomial a (-z⁻¹)‖ ≤ _ at h
  rw [← he, norm_mul, hnorm] at h
  simpa only [Nat.cast_ofNat] using h

end PainleveOrthogonalSymplectic

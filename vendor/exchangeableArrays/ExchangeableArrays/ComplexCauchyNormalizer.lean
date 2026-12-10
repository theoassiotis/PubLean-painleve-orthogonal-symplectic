module

public import ExchangeableArrays.ComplexCauchyWeight
public import ExchangeableArrays.FourierParameterContinuation
public import ExchangeableArrays.HaarCayleyTransport
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-! The labelled complex normalizer in (9) and (15), at the paper's beta two. -/

@[expose] public section

noncomputable section
open Filter Finset MeasureTheory Set
open scoped BigOperators Topology

namespace ExchangeableArrays

/-- The labelled normalizing mass, with the factor N! of the full real space. -/
def complexCauchyNormalizer (N : ℕ) (s : ℂ) : ℂ :=
  (N.factorial : ℂ) * (Real.pi : ℂ) ^ N * (2 : ℂ) ^ (-(N : ℂ) * ((N : ℂ) + 2 * s - 1)) *
    ∏ j ∈ range N, (j.factorial : ℂ) * Complex.Gamma (2 * s + (N : ℂ) - (j : ℂ)) /
      Complex.Gamma (s + (N : ℂ) - (j : ℂ)) ^ 2

private theorem gammaArguments_pos {N j : ℕ} (hj : j ∈ range N) {s : ℂ}
    (hs : -(1 / 2 : ℝ) < s.re) :
    0 < (2 * s + (N : ℂ) - (j : ℂ)).re ∧ 0 < (s + (N : ℂ) - (j : ℂ)).re := by
  have hj' : (j : ℝ) + 1 ≤ N := by exact_mod_cast (Nat.succ_le_of_lt (mem_range.mp hj))
  simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  constructor <;> linarith

theorem complexCauchyNormalizer_ne_zero (N : ℕ) (s : ℂ) (hs : -(1 / 2 : ℝ) < s.re) :
    complexCauchyNormalizer N s ≠ 0 := by
  unfold complexCauchyNormalizer
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) (prod_ne_zero_iff.mpr ?_)
  · exact_mod_cast Nat.factorial_ne_zero N
  · exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  · rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    exact Complex.exp_ne_zero _
  · intro j hj
    obtain ⟨h₁, h₂⟩ := gammaArguments_pos hj hs
    exact div_ne_zero (mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero j)
      (Complex.Gamma_ne_zero_of_re_pos h₁)) (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos h₂))

private theorem differentiableAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z := by
  apply Complex.differentiableAt_Gamma
  intro k hk
  rw [hk, Complex.neg_re, Complex.natCast_re] at hz
  exact (not_lt_of_ge (neg_nonpos.mpr (by positivity : (0 : ℝ) ≤ k))) hz

theorem differentiableOn_complexCauchyNormalizer (N : ℕ) :
    DifferentiableOn ℂ (complexCauchyNormalizer N) {s | -(1 / 2 : ℝ) < s.re} := by
  intro s hs
  apply DifferentiableAt.differentiableWithinAt
  have hp : DifferentiableAt ℂ
      (fun u : ℂ => (2 : ℂ) ^ (-(N : ℂ) * ((N : ℂ) + 2 * u - 1))) s := by
    simp_rw [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    fun_prop
  unfold complexCauchyNormalizer
  refine (hp.const_mul _).mul (DifferentiableAt.fun_finsetProd fun j hj => ?_)
  obtain ⟨h₁, h₂⟩ := gammaArguments_pos hj hs
  have hA : DifferentiableAt ℂ (fun u : ℂ => 2 * u + (N : ℂ) - (j : ℂ)) s := by fun_prop
  have hB : DifferentiableAt ℂ (fun u : ℂ => u + (N : ℂ) - (j : ℂ)) s := by fun_prop
  exact ((differentiableAt_Gamma_of_re_pos h₁).comp s hA).const_mul _ |>.div
    (((differentiableAt_Gamma_of_re_pos h₂).comp s hB).pow 2)
    (pow_ne_zero _ (Complex.Gamma_ne_zero_of_re_pos h₂))

private theorem complexCauchyNormalizer_ofReal (N : ℕ) (s : ℝ) :
    complexCauchyNormalizer N (s : ℂ) =
      ((N.factorial : ℝ) * CauchyMoments.printedCauchyEigenvalueNormalizer s N : ℝ) := by
  unfold complexCauchyNormalizer CauchyMoments.printedCauchyEigenvalueNormalizer
  push_cast only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod, Complex.ofReal_div,
    Complex.ofReal_natCast, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2),
    ← Complex.Gamma_ofReal, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  rw [mul_assoc (N.factorial : ℂ), mul_assoc (N.factorial : ℂ), mul_assoc ((Real.pi : ℂ) ^ N)]

private theorem integral_complexCauchyDensityWeight_ofReal (N : ℕ) (s : ℝ)
    (hs : -(1 / 2 : ℝ) < s) :
    (∫ x, complexCauchyDensityWeight N (s : ℂ) x) = complexCauchyNormalizer N (s : ℂ) := by
  simp_rw [complexCauchyDensityWeight_ofReal]
  rw [integral_complex_ofReal, complexCauchyNormalizer_ofReal]
  congr 1
  cases N with
  | zero =>
    have h := generalizedCauchyEigenvalueNormalizer_eq_integral s 0 (by linarith)
    rw [← h]
    simp [CauchyMoments.generalizedCauchyEigenvalueNormalizer, CauchyMoments.printedCauchyEigenvalueNormalizer]
  | succ n =>
    simp_rw [cauchyDensityWeight_eq_huaPickrellWeight]
    rw [JointMoments.integral_huaPickrellWeight s (Nat.succ_pos n) hs, JointMoments.huaPickrellNormalizer_eq_printed]

/-- The literal complex weight integrates to the Gamma product. Both sides are
holomorphic in s and agree on the whole real interval inside the half-plane. -/
theorem integral_complexCauchyDensityWeight (N : ℕ) (s : ℂ) (hs : -(1 / 2 : ℝ) < s.re) :
    (∫ x, complexCauchyDensityWeight N s x) = complexCauchyNormalizer N s := by
  let U : Set ℂ := {z | -(1 / 2 : ℝ) < z.re}
  let F (z : ℂ) := ∫ x, complexCauchyDensityWeight N z x
  have hO : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hG := differentiableOn_complexCauchyNormalizer N
  have hF : DifferentiableOn ℂ F U := by
    simpa only [F, U, one_mul, zero_sub, neg_div] using
      differentiableOn_integral_complexCauchyDensityWeight N 0 (fun _ => 1)
      measurable_const 1 (fun _ => by simp)
  let z (n : ℕ) : ℂ := (↑((1 : ℝ) / ((n : ℝ) + 1)) : ℂ)
  have hz : Tendsto z atTop (𝓝 0) := by
    simpa only [z, Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hCl : (0 : ℂ) ∈ closure ({u | F u = complexCauchyNormalizer N u} \ {0}) := by
    apply mem_closure_of_tendsto hz
    apply Eventually.of_forall
    intro n
    have hp : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    exact ⟨integral_complexCauchyDensityWeight_ofReal N _ (by linarith),
      Complex.ofReal_ne_zero.mpr (by positivity)⟩
  exact (hF.analyticOnNhd hO).eqOn_of_preconnected_of_mem_closure (hG.analyticOnNhd hO)
    (convex_halfSpace_re_gt _).isPreconnected (by norm_num [U]) hCl hs

theorem complexCauchyNormalization (N : ℕ) (s : ℂ) (hs : -(1 / 2 : ℝ) < s.re) :
    Integrable (complexCauchyDensityWeight N s) ∧
      (∫ x, complexCauchyDensityWeight N s x) = complexCauchyNormalizer N s ∧
      complexCauchyNormalizer N s ≠ 0 := by
  refine ⟨?_, integral_complexCauchyDensityWeight N s hs, complexCauchyNormalizer_ne_zero N s hs⟩
  simpa using integrable_complexCauchyWeight_mul_of_bracket_bound N
    (p := 0) (s := s) (by linarith) (fun _ => (1 : ℂ)) measurable_const 1 (fun _ => by simp)


/-- The real part of the printed complex normalizer is the exact labelled
real Cauchy normalization throughout its admissible real domain. -/
theorem complexCauchyNormalizer_re_eq_generalizedCauchyEigenvalueNormalizer
    (N : ℕ) (s : ℝ) (hs : (-1 / 2 : ℝ) < s) :
    (complexCauchyNormalizer N (s : ℂ)).re =
      CauchyMoments.generalizedCauchyEigenvalueNormalizer s N hs := by
  have hh : -(1 / 2 : ℝ) < (s : ℂ).re := by rw [Complex.ofReal_re]; linarith
  rw [← integral_complexCauchyDensityWeight N (s : ℂ) hh,
    generalizedCauchyEigenvalueNormalizer_eq_integral]
  simp_rw [complexCauchyDensityWeight_ofReal]
  rw [integral_complex_ofReal, Complex.ofReal_re]

end ExchangeableArrays

import DistinguishedPainleve.Section3
import InverseWishart.LaguerreCorrelation
import JointMoments.FiniteCharacteristicHankel
import Batteries.Tactic.OpenPrivate

/-! The singular Laguerre Hankel determinant behind Proposition 3.2.
The ordered eigenvalue law is first transferred to the symmetric positive
orthant, and Andréief then evaluates the product expectation. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace DistinguishedPainleve

noncomputable section

open private integrable_laguerreKernelDet measurable_laguerreKernelDet
  laguerreKernelDet_nonneg integral_laguerreKernelDet_full
  from InverseWishart.LaguerreCorrelation
open private positive_monomial_moment from InverseWishart.LaguerreMoments

private theorem integral_prod_laguerre_eq_kernel_integral (ν : ℝ) (hν : -1 < ν) (N : ℕ)
    (q : ℝ → ℝ) (hq : Measurable q) (hqb : ∀ x, 0 < x → 0 ≤ q x ∧ q x ≤ 1) :
    (∫ x, ∏ i : Fin N, q (x i) ∂InverseWishart.laguerreEigenvalueLaw ν N) =
      (∫ x : Fin N → InverseWishart.Positive,
        (∏ i, q (x i).val) * InverseWishart.kernelDet (InverseWishart.Draft.laguerreKernel ν N) x
        ∂Measure.pi (fun _ : Fin N => InverseWishart.positiveLebesgue)) / (N.factorial : ℝ) := by
  let μ := Measure.pi fun _ : Fin N => InverseWishart.positiveLebesgue
  let K := InverseWishart.Draft.laguerreKernel ν N
  let G (x : Fin N → InverseWishart.Positive) := ∏ i, q (x i).val
  have hG : Measurable G := Finset.measurable_prod _ fun i _ =>
    hq.comp (measurable_subtype_coe.comp (measurable_pi_apply i))
  have hB (x : Fin N → InverseWishart.Positive) : ‖G x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg (fun i _ => (hqb _ (x i).property).1))]
    calc
      _ ≤ ∏ _ : Fin N, (1 : ℝ) := Finset.prod_le_prod₀
        (fun i _ => (hqb _ (x i).property).1) (fun i _ => (hqb _ (x i).property).2)
      _ = 1 := by simp
  have hF : Integrable (fun x => G x * InverseWishart.kernelDet K x) μ :=
    InverseWishart.integrable_bounded_mul (integrable_laguerreKernelDet ν hν N N) hG hB
  have hsym (σ : Equiv.Perm (Fin N)) (x : Fin N → InverseWishart.Positive) :
      G (x ∘ σ) * InverseWishart.kernelDet K (x ∘ σ) = G x * InverseWishart.kernelDet K x := by
    rw [InverseWishart.kernelDet_permute]
    congr 1
    exact Equiv.prod_comp σ (fun i => q (x i).val)
  have hChamber :
      (∫ x, ∏ i : Fin N, q (x i) ∂InverseWishart.laguerreEigenvalueLaw ν N) =
        ∫ x in {x : Fin N → InverseWishart.Positive | Antitone x},
          G x * InverseWishart.kernelDet K x ∂μ := by
    rw [InverseWishart.laguerreEigenvalueLaw_eq_projectionChamber ν hν N,
      (InverseWishart.measurableEmbedding_positiveCoordinates N).integral_map]
    unfold InverseWishart.laguerreProjectionChamberLaw
    rw [integral_withDensity_eq_integral_toReal_smul
      (measurable_laguerreKernelDet ν hν N N).ennreal_ofReal
      (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change (ENNReal.ofReal (InverseWishart.kernelDet K x)).toReal * G x = G x * _
      rw [ENNReal.toReal_ofReal (laguerreKernelDet_nonneg ν hν N x), mul_comm]
  rw [hChamber]
  have h := InverseWishart.integral_eq_factorial_mul_integral_antitone _ hF hsym
    (fun x hx => by rw [InverseWishart.kernelDet_eq_zero_of_not_injective K x hx, mul_zero])
  rw [h]
  exact (mul_div_cancel_left₀ _ (show (N.factorial : ℝ) ≠ 0 by positivity)).symm

/-- The weighted moment matrix for a bounded nonnegative Laguerre deformation. -/
def weightedLaguerreHankel (N : ℕ) (ν : ℝ) (q : ℝ → ℝ) : ℝ :=
  (Matrix.of (fun i j : Fin N =>
    ∫ y in Ioi (0 : ℝ), y ^ (i.val + j.val) * q y * InverseWishart.laguerreWeight ν y)).det

private theorem integral_weighted_laguerre_density (ν : ℝ) (hν : -1 < ν) (N : ℕ)
    (q : ℝ → ℝ) (hq : Measurable q) (hqb : ∀ x, 0 < x → 0 ≤ q x ∧ q x ≤ 1) :
    (∫ x : Fin N → InverseWishart.Positive,
      InverseWishart.vandermonde (fun i => (x i).val) ^ 2 *
        ∏ i, q (x i).val * InverseWishart.laguerreWeight ν (x i).val
      ∂Measure.pi (fun _ : Fin N => InverseWishart.positiveLebesgue)) =
      (N.factorial : ℝ) * weightedLaguerreHankel N ν q := by
  let μ := InverseWishart.positiveLebesgue
  let w (x : InverseWishart.Positive) := q x.val * InverseWishart.laguerreWeight ν x.val
  let f (i : Fin N) (x : InverseWishart.Positive) : ℂ := (x.val : ℂ) ^ i.val
  let g (i : Fin N) (x : InverseWishart.Positive) : ℂ := f i x * (w x : ℂ)
  have hfg (i j : Fin N) (x : InverseWishart.Positive) :
      f i x * g j x = (x.val ^ (i.val + j.val) * w x : ℝ) := by
    simp only [f, g, Complex.ofReal_mul, Complex.ofReal_pow, pow_add, mul_assoc]
  have hi (i j : Fin N) : Integrable (fun x => f i x * g j x) μ := by
    have h := InverseWishart.integrable_bounded_mul
      (positive_monomial_moment ν hν (i.val + j.val)).1
      (hq.comp measurable_subtype_coe)
      (fun x : InverseWishart.Positive => by
        change |q x.val| ≤ 1
        rw [abs_of_nonneg (hqb _ x.property).1]
        exact (hqb _ x.property).2)
    have hre : Integrable (fun x : InverseWishart.Positive => x.val ^ (i.val + j.val) * w x) μ :=
      h.congr (Eventually.of_forall fun x => by dsimp only [w, Function.comp_apply]; ring)
    exact hre.ofReal.congr (Eventually.of_forall fun x => (hfg i j x).symm)
  have hA := JointMoments.complex_andreief μ f g hi
  let V (x : Fin N → InverseWishart.Positive) : Matrix (Fin N) (Fin N) ℂ :=
    Matrix.vandermonde (fun i => ((x i).val : ℂ))
  have hv (x : Fin N → InverseWishart.Positive) :
      (V x).det ^ 2 = (InverseWishart.vandermonde (fun i => (x i).val) ^ 2 : ℝ) := by
    have hd : ((Matrix.vandermonde (fun i => (x i).val)).det : ℂ) = (V x).det := by
      calc
        _ = ((Matrix.vandermonde (fun i => (x i).val)).map Complex.ofReal).det :=
          Complex.ofRealHom.map_det _
        _ = _ := by
          congr 1
          ext i j
          simp [V, Matrix.vandermonde, Matrix.map_apply, Complex.ofReal_pow]
    rw [← hd, ← Complex.ofReal_pow, InverseWishart.matrix_det_vandermonde_sq]
  have hIntegrand (x : Fin N → InverseWishart.Positive) :
      (Matrix.det (fun i j => f j (x i))) * (Matrix.det (fun i j => g j (x i))) =
        (InverseWishart.vandermonde (fun i => (x i).val) ^ 2 *
          ∏ i, q (x i).val * InverseWishart.laguerreWeight ν (x i).val : ℝ) := by
    have hg : Matrix.det (fun i j => g j (x i)) = (∏ i, (w (x i) : ℂ)) * (V x).det := by
      have he : (fun i j => g j (x i)) = Matrix.of (fun i j => (w (x i) : ℂ) * V x i j) := by
        ext i j
        exact mul_comm _ _
      rw [he, Matrix.det_mul_column]
    rw [show Matrix.det (fun i j => f j (x i)) = (V x).det from rfl, hg]
    rw [show (V x).det * ((∏ i, (w (x i) : ℂ)) * (V x).det) =
      (V x).det ^ 2 * (∏ i, (w (x i) : ℂ)) by ring, hv]
    simp only [Complex.ofReal_mul, Complex.ofReal_prod, w]
  let H : Matrix (Fin N) (Fin N) ℝ := Matrix.of (fun i j =>
    ∫ y in Ioi (0 : ℝ), y ^ (i.val + j.val) * q y * InverseWishart.laguerreWeight ν y)
  have hentry (i j : Fin N) : (∫ x, f i x * g j x ∂μ) = (H i j : ℂ) := by
    rw [show (fun x => f i x * g j x) =
      (fun x => ((x.val ^ (i.val + j.val) * w x : ℝ) : ℂ)) from funext (hfg i j),
      integral_complex_ofReal]
    congr 1
    change (∫ x : InverseWishart.Positive,
      x.val ^ (i.val + j.val) * (q x.val * InverseWishart.laguerreWeight ν x.val) ∂InverseWishart.positiveLebesgue) =
      ∫ y in Ioi (0 : ℝ), y ^ (i.val + j.val) * q y * InverseWishart.laguerreWeight ν y
    rw [← InverseWishart.positiveLebesgue_map_coe,
      (MeasurableEmbedding.subtype_coe (measurableSet_Ioi (a := (0 : ℝ)))).integral_map]
    simp only [mul_assoc]
  have hdet : Matrix.det (fun i j => ∫ x, f i x * g j x ∂μ) = (weightedLaguerreHankel N ν q : ℂ) := by
    simp_rw [hentry]
    exact (Complex.ofRealHom.map_det H).symm
  apply Complex.ofReal_injective
  push_cast
  calc
    _ = ∫ x : Fin N → InverseWishart.Positive,
        ((InverseWishart.vandermonde (fun i => (x i).val) ^ 2 *
          ∏ i, q (x i).val * InverseWishart.laguerreWeight ν (x i).val : ℝ) : ℂ)
          ∂Measure.pi (fun _ : Fin N => μ) := integral_complex_ofReal.symm
    _ = _ := by simpa only [hIntegrand, hdet] using hA


private theorem integral_weighted_density_eq_norm_mul (ν : ℝ) (hν : -1 < ν) (N : ℕ)
    (q : ℝ → ℝ) :
    (∫ x : Fin N → InverseWishart.Positive,
      InverseWishart.vandermonde (fun i => (x i).val) ^ 2 *
        ∏ i, q (x i).val * InverseWishart.laguerreWeight ν (x i).val
      ∂Measure.pi (fun _ : Fin N => InverseWishart.positiveLebesgue)) =
      InverseWishart.laguerreNormProduct ν N *
        ∫ x : Fin N → InverseWishart.Positive,
          (∏ i, q (x i).val) * InverseWishart.kernelDet (InverseWishart.Draft.laguerreKernel ν N) x
          ∂Measure.pi (fun _ : Fin N => InverseWishart.positiveLebesgue) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    dsimp only
    rw [Finset.prod_mul_distrib]
    have h := InverseWishart.laguerre_density_eq_norm_mul_kernelDet ν hν x
    calc
      _ = (∏ i, q (x i).val) * (InverseWishart.vandermonde (fun i => (x i).val) ^ 2 *
            ∏ i, InverseWishart.laguerreWeight ν (x i).val) := by ring
      _ = _ := by rw [h]; ring

@[simp] theorem weightedLaguerreHankel_one (N : ℕ) (ν : ℝ) :
    weightedLaguerreHankel N ν (fun _ => 1) = deformedLaguerreHankel N ν 0 0 := by
  simp only [weightedLaguerreHankel, deformedLaguerreHankel, mul_one, Real.rpow_zero,
    InverseWishart.laguerreWeight, mul_assoc, Real.rpow_eq_pow]

/-- The undeformed moment determinant is the product of the checked monic
Laguerre norms. This includes the empty determinant. -/
theorem deformedLaguerreHankel_zero_tilt_eq_normProduct (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    deformedLaguerreHankel N ν 0 0 = InverseWishart.laguerreNormProduct ν N := by
  have hA := integral_weighted_laguerre_density ν hν N (fun _ => 1) measurable_const (by simp)
  rw [integral_weighted_density_eq_norm_mul ν hν N (fun _ => 1)] at hA
  simp only [Finset.prod_const_one, one_mul, weightedLaguerreHankel_one,
    integral_laguerreKernelDet_full ν hν N] at hA
  apply mul_left_cancel₀ (show (N.factorial : ℝ) ≠ 0 by positivity)
  simpa only [mul_comm] using hA.symm

/-- The exact weighted Hankel ratio for the ordered Laguerre eigenvalue law.
The positivity and boundedness assumptions hold on the positive support. -/
theorem integral_laguerreEigenvalueLaw_prod_eq_hankel (N : ℕ) (ν : ℝ) (hν : -1 < ν)
    (q : ℝ → ℝ) (hq : Measurable q) (hqb : ∀ x, 0 < x → 0 ≤ q x ∧ q x ≤ 1) :
    (∫ x, ∏ i : Fin N, q (x i) ∂InverseWishart.laguerreEigenvalueLaw ν N) =
      weightedLaguerreHankel N ν q / deformedLaguerreHankel N ν 0 0 := by
  rw [integral_prod_laguerre_eq_kernel_integral ν hν N q hq hqb,
    deformedLaguerreHankel_zero_tilt_eq_normProduct ν hν N]
  have hA := integral_weighted_laguerre_density ν hν N q hq hqb
  rw [integral_weighted_density_eq_norm_mul ν hν N q] at hA
  have hn : InverseWishart.laguerreNormProduct ν N ≠ 0 :=
    (InverseWishart.laguerreNormProduct_pos hν N).ne'
  apply (div_eq_div_iff (show (N.factorial : ℝ) ≠ 0 by positivity) hn).mpr
  simpa only [mul_comm] using hA

end

end DistinguishedPainleve

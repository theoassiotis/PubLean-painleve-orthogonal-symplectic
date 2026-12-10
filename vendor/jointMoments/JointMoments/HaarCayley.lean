module

public import JointMoments.Finite
public import CauchyMoments.CayleyHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Cayley-coordinate identities for the finite circular integrand. -/

open Finset MeasureTheory
open scoped BigOperators

namespace JointMoments

@[expose] public noncomputable section

/-- Away from the zero set of the characteristic product, its logarithmic
derivative at the source angle is the negative cotangent sum. -/
theorem deriv_modifiedCharacteristic_zero_eq_cotangent {N : ℕ}
    (θs : Row N) (hθ : ∀ i, Real.sin (θs i / 2) ≠ 0) :
    deriv (modifiedCharacteristic θs) 0 =
      modifiedCharacteristic θs 0 *
        (-(∑ i : Fin N, Real.cos (θs i / 2) / Real.sin (θs i / 2)) / 2) := by
  rw [deriv_modifiedCharacteristic_zero]
  simp only [modifiedCharacteristic, sub_zero]
  have hprod (i : Fin N) :
      (∏ k ∈ Finset.univ.erase i, (2 * Real.sin (θs k / 2))) *
          (2 * Real.sin (θs i / 2)) =
        ∏ k : Fin N, (2 * Real.sin (θs k / 2)) :=
    Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)
  calc
    _ = ∑ i : Fin N, (∏ k : Fin N, (2 * Real.sin (θs k / 2))) *
          (-(Real.cos (θs i / 2) / Real.sin (θs i / 2)) / 2) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hs : 2 * Real.sin (θs i / 2) ≠ 0 := mul_ne_zero (by norm_num) (hθ i)
      rw [← hprod i]
      field_simp [hs, hθ i]
    _ = (∏ j : Fin N, (2 * Real.sin (θs j / 2))) *
          (-(∑ i : Fin N, Real.cos (θs i / 2) / Real.sin (θs i / 2)) / 2) := by
      have hsum :
          -(∑ i : Fin N, Real.cos (θs i / 2) / Real.sin (θs i / 2)) / 2 =
            ∑ i : Fin N, (-(Real.cos (θs i / 2) / Real.sin (θs i / 2)) / 2) := by
        rw [← Finset.sum_neg_distrib, Finset.sum_div]
      rw [hsum, Finset.mul_sum]

/-- The Cayley form of the logarithmic derivative, with the pole condition
stated pointwise so this identity remains valid for arbitrary real angles. -/
theorem deriv_modifiedCharacteristic_zero_eq_cotangent_tan {N : ℕ}
    (θs : Row N) (hθ : ∀ i, Real.sin (θs i / 2) ≠ 0) :
    deriv (modifiedCharacteristic θs) 0 =
      modifiedCharacteristic θs 0 *
        (-(∑ i : Fin N, Real.cos (θs i / 2) / Real.sin (θs i / 2)) / 2) :=
  deriv_modifiedCharacteristic_zero_eq_cotangent θs hθ

/-- The source joint integrand factors into the characteristic weight and the
cotangent trace term. The h-guard is the source range in Proposition 2.5; that
proposition imposes no lower bound on s. -/
theorem modifiedCharacteristic_jointIntegrand_eq_cotangent {N : ℕ}
    (s h : ℝ) (θs : Row N)
    (_hguard : -(1 / 2 : ℝ) < h ∧ h < s + 1 / 2)
    (hθ : ∀ i, Real.sin (θs i / 2) ≠ 0) :
    |modifiedCharacteristic θs 0| ^ (2 * s - 2 * h) *
        |deriv (modifiedCharacteristic θs) 0| ^ (2 * h) =
      |modifiedCharacteristic θs 0| ^ (2 * s) *
        |∑ i : Fin N, Real.cos (θs i / 2) / Real.sin (θs i / 2)| ^ (2 * h) *
          (2 : ℝ) ^ (-2 * h) := by
  have hM : modifiedCharacteristic θs 0 ≠ 0 := by
    simpa [modifiedCharacteristic] using
      (Finset.prod_ne_zero_iff.mpr (fun i hi => mul_ne_zero (by norm_num) (hθ i)))
  have hMp : 0 < |modifiedCharacteristic θs 0| := abs_pos.mpr hM
  let S : ℝ := ∑ i : Fin N, Real.cos (θs i / 2) / Real.sin (θs i / 2)
  have hfac : |(-S) / 2| = |S| / 2 := by
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [deriv_modifiedCharacteristic_zero_eq_cotangent θs hθ, abs_mul, hfac]
  change _ = |modifiedCharacteristic θs 0| ^ (2 * s) * |S| ^ (2 * h) * (2 : ℝ) ^ (-2 * h)
  simp only [S]
  rw [Real.mul_rpow (abs_nonneg _) (div_nonneg (abs_nonneg _) (by norm_num))]
  have hA : |modifiedCharacteristic θs 0| ^ (2 * s - 2 * h) *
      |modifiedCharacteristic θs 0| ^ (2 * h) =
        |modifiedCharacteristic θs 0| ^ (2 * s) := by
    rw [← Real.rpow_add hMp]
    congr 1
    ring
  have hS : (|S| / 2) ^ (2 * h) = |S| ^ (2 * h) * (2 : ℝ) ^ (-2 * h) := by
    rw [Real.div_rpow (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
      show -2 * h = -(2 * h) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (2 * h)]
    ring
  calc
    _ = (|modifiedCharacteristic θs 0| ^ (2 * s - 2 * h) *
        |modifiedCharacteristic θs 0| ^ (2 * h)) * (|S| / 2) ^ (2 * h) := by ring
    _ = |modifiedCharacteristic θs 0| ^ (2 * s) *
        |S| ^ (2 * h) * (2 : ℝ) ^ (-2 * h) := by rw [hA, hS]; ring

/-- The same pointwise cotangent factorization for the actual unitary
integrand, with the nonzero-angle condition made explicit. -/
theorem jointIntegrand_eq_cotangent {N : ℕ} (s h : ℝ) (U : UnitaryMatrix N)
    (hguard : -(1 / 2 : ℝ) < h ∧ h < s + 1 / 2)
    (hθ : ∀ i, Real.sin (principalAngle (unitaryEigenvalues U i) / 2) ≠ 0) :
    jointIntegrand s h U =
      |unitaryModifiedCharacteristic U 0| ^ (2 * s) *
        |∑ i : Fin N,
          Real.cos (principalAngle (unitaryEigenvalues U i) / 2) /
            Real.sin (principalAngle (unitaryEigenvalues U i) / 2)| ^ (2 * h) *
          (2 : ℝ) ^ (-2 * h) := by
  unfold jointIntegrand unitaryModifiedCharacteristic
  exact modifiedCharacteristic_jointIntegrand_eq_cotangent s h _ hguard hθ

/-- Integrability under normalized unitary Haar is exactly integrability of the
actual Cayley pullback against its raw Hermitian entry density. -/
theorem integrable_unitaryHaar_iff_cayleyRaw {N : ℕ}
    (f : UnitaryMatrix N → ℝ) (hfmeas : Measurable f) :
    Integrable f (unitaryHaar N) ↔
      Integrable (fun H : CauchyMoments.HermitianMatrix N =>
        CauchyMoments.hermitianCauchyBaseDensity N H *
          f (CauchyMoments.hermitianCayley H))
        (CauchyMoments.hermitianEntryMeasure N) := by
  let mp := CauchyMoments.measurePreserving_hermitianCayley_haar N (unitaryHaar N)
  have hmeas : Measurable (fun H : CauchyMoments.HermitianMatrix N =>
      ENNReal.ofReal (CauchyMoments.hermitianCauchyBaseDensity N H)) :=
    (CauchyMoments.continuous_hermitianCauchyBaseDensity N).measurable.ennreal_ofReal
  have htop : ∀ᵐ H ∂CauchyMoments.hermitianEntryMeasure N,
      ENNReal.ofReal (CauchyMoments.hermitianCauchyBaseDensity N H) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  rw [← mp.integrable_comp hfmeas.aestronglyMeasurable]
  rw [CauchyMoments.hermitianCauchyBaseMeasure,
    integrable_withDensity_iff_integrable_smul' hmeas htop]
  simp only [ENNReal.toReal_ofReal
    (CauchyMoments.hermitianCauchyBaseDensity_pos N _).le, smul_eq_mul,
    Function.comp_apply]

/-- Signed-integral transport through the actual s=0 Cayley/Haar measure.
The caller supplies integrability; this avoids hiding the moment's real-power
tail condition inside a transport lemma. -/
theorem integral_unitaryHaar_eq_cayleyRaw {N : ℕ}
    (f : UnitaryMatrix N → ℝ) (hfmeas : Measurable f)
    (hf : Integrable f (unitaryHaar N)) :
    (∫ U, f U ∂unitaryHaar N) =
      ∫ H : CauchyMoments.HermitianMatrix N,
        CauchyMoments.hermitianCauchyBaseDensity N H *
          f (CauchyMoments.hermitianCayley H)
        ∂CauchyMoments.hermitianEntryMeasure N := by
  let mp := CauchyMoments.measurePreserving_hermitianCayley_haar N (unitaryHaar N)
  have hpull : Integrable (fun H : CauchyMoments.HermitianMatrix N =>
      f (CauchyMoments.hermitianCayley H))
      (CauchyMoments.hermitianCauchyBaseMeasure N) :=
    mp.integrable_comp_of_integrable hf
  have hmeas : Measurable (fun H : CauchyMoments.HermitianMatrix N =>
      ENNReal.ofReal (CauchyMoments.hermitianCauchyBaseDensity N H)) :=
    (CauchyMoments.continuous_hermitianCauchyBaseDensity N).measurable.ennreal_ofReal
  have htop : ∀ᵐ H ∂CauchyMoments.hermitianEntryMeasure N,
      ENNReal.ofReal (CauchyMoments.hermitianCauchyBaseDensity N H) < ⊤ :=
    Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)
  calc
    _ = ∫ H, f (CauchyMoments.hermitianCayley H)
          ∂CauchyMoments.hermitianCauchyBaseMeasure N := by
      rw [← mp.map_eq]
      exact integral_map mp.measurable.aemeasurable hfmeas.aestronglyMeasurable
    _ = ∫ H, (ENNReal.ofReal
          (CauchyMoments.hermitianCauchyBaseDensity N H)).toReal •
          f (CauchyMoments.hermitianCayley H)
          ∂CauchyMoments.hermitianEntryMeasure N :=
      integral_withDensity_eq_integral_toReal_smul hmeas htop _
    _ = ∫ H, CauchyMoments.hermitianCauchyBaseDensity N H *
          f (CauchyMoments.hermitianCayley H)
          ∂CauchyMoments.hermitianEntryMeasure N := by
      congr 1
      funext H
      simp [ENNReal.toReal_ofReal
        (CauchyMoments.hermitianCauchyBaseDensity_pos N H).le, smul_eq_mul]

/-- Cayley followed by the proved Hermitian Weyl formula transports any
nonnegative measurable unitary class function to labeled real eigenvalues.
This is the spectral stage needed before the reciprocal-free scalar comparison
with the Hua--Pickrell raw weight. -/
theorem lintegral_unitaryHaar_eq_cayleyWeyl {N : ℕ}
    (g : UnitaryMatrix N → ENNReal) (hg : Measurable g)
    (hclass : ∀ (V U : UnitaryMatrix N), g (V * U * star V) = g U) :
    (∫⁻ U, g U ∂unitaryHaar N) =
      ENNReal.ofReal (CauchyMoments.cauchyWeylAngularConstant N) *
        ∫⁻ x : Row N,
          ENNReal.ofReal ((CauchyMoments.eigenvalueVandermonde x) ^ 2) *
            (ENNReal.ofReal (CauchyMoments.hermitianCauchyBaseDensity N
              (CauchyMoments.hermitianDiagonal x)) *
                g (CauchyMoments.hermitianCayley (CauchyMoments.hermitianDiagonal x))) := by
  let F : CauchyMoments.HermitianMatrix N → ENNReal := fun H =>
    ENNReal.ofReal (CauchyMoments.hermitianCauchyBaseDensity N H) *
      g (CauchyMoments.hermitianCayley H)
  have hFmeas : Measurable F := by
    dsimp [F]
    exact (CauchyMoments.continuous_hermitianCauchyBaseDensity N).measurable.ennreal_ofReal.mul
      (hg.comp (CauchyMoments.continuous_hermitianCayley N).measurable)
  have hFclass : CauchyMoments.HermitianClassFunction F := by
    intro V H
    dsimp [F]
    rw [CauchyMoments.hermitianCauchyBaseDensity_conjugate,
      CauchyMoments.hermitianCayley_conjugate, hclass]
  calc
    _ = ∫⁻ H, F H ∂CauchyMoments.hermitianEntryMeasure N := by
      dsimp [F]
      exact CauchyMoments.lintegral_haarProbability_cayley N (unitaryHaar N) g hg
    _ = ENNReal.ofReal (CauchyMoments.cauchyWeylAngularConstant N) *
        ∫⁻ x : Row N,
          ENNReal.ofReal ((CauchyMoments.eigenvalueVandermonde x) ^ 2) * F
            (CauchyMoments.hermitianDiagonal x) :=
      CauchyMoments.lintegral_hermitianEntryMeasure_eq_spectral N F hFmeas hFclass
    _ = _ := by rfl

/-- The scalar unitary `-I`, represented inside the genuine unitary group. -/
def negativeIdentity (N : ℕ) : UnitaryMatrix N :=
  CauchyMoments.diagonalUnitaryHom N
    (fun _ => CauchyMoments.scalarUnitaryOfNormSq (-1) (by norm_num))

/-- Left multiplication by `-I` moves the source integrand away from the
eigenvalue-one singularity while preserving normalized Haar measure. -/
def negativeTranslate {N : ℕ} (U : UnitaryMatrix N) : UnitaryMatrix N :=
  negativeIdentity N * U

theorem map_unitaryHaar_negativeTranslate (N : ℕ) :
    Measure.map (negativeTranslate (N := N)) (unitaryHaar N) = unitaryHaar N := by
  change Measure.map (fun U : UnitaryMatrix N => negativeIdentity N * U)
      (CauchyMoments.cayleyBaseMeasure N) = CauchyMoments.cayleyBaseMeasure N
  exact CauchyMoments.map_cayleyBaseMeasure_mul_left (negativeIdentity N)

theorem negativeTranslate_eq_matrix_neg {N : ℕ} (U : UnitaryMatrix N) :
    (negativeTranslate U : Matrix (Fin N) (Fin N) ℂ) = -(U : Matrix (Fin N) (Fin N) ℂ) := by
  change (CauchyMoments.diagonalUnitaryHom N
      (fun _ => CauchyMoments.scalarUnitaryOfNormSq (-1) (by norm_num)) :
      Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) = _
  rw [CauchyMoments.diagonalUnitaryHom_const_mul]
  simp [CauchyMoments.scalarUnitaryOfNormSq]

/-- The negative rotation of every Cayley-chart matrix avoids eigenvalue one. -/
theorem isUnit_one_sub_negativeTranslate_cayley {N : ℕ}
    (H : CauchyMoments.HermitianMatrix N) :
    IsUnit (1 - (negativeTranslate (CauchyMoments.hermitianCayley H) :
      Matrix (Fin N) (Fin N) ℂ)) := by
  rw [negativeTranslate_eq_matrix_neg, sub_neg_eq_add]
  exact CauchyMoments.isUnit_one_add_hermitianCayley H

/-- The matrix Cayley resolvent statistic used by the cotangent sum. -/
def negativeTranslateResolvent {N : ℕ} (U : UnitaryMatrix N) :
    Matrix (Fin N) (Fin N) ℂ :=
  Complex.I • ((1 + (negativeTranslate U : Matrix (Fin N) (Fin N) ℂ)) *
    (1 - (negativeTranslate U : Matrix (Fin N) (Fin N) ℂ))⁻¹)

/-- Scalar half-angle identity for the resolvent. The `+i` Cayley resolvent is
the negative cotangent of its eigenangle. -/
theorem complex_resolvent_eq_neg_cotangent (θ : ℝ)
    (hs : Real.sin (θ / 2) ≠ 0) :
    Complex.I * ((1 + Complex.exp ((θ : ℂ) * Complex.I)) /
      (1 - Complex.exp ((θ : ℂ) * Complex.I))) =
        -(Complex.ofReal (Real.cos (θ / 2)) /
          Complex.ofReal (Real.sin (θ / 2))) := by
  have hz : Complex.exp ((θ : ℂ) * Complex.I) =
      (Complex.ofReal (Real.cos θ) : ℂ) + Complex.ofReal (Real.sin θ) * Complex.I := by
    rw [Complex.exp_mul_I]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hsC : Complex.ofReal (Real.sin (θ / 2)) ≠ 0 := by
    exact_mod_cast hs
  have hden : 1 - Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := by
    intro hz1
    have hz1' : Complex.exp ((θ : ℂ) * Complex.I) - 1 = 0 := by
      calc
        _ = -(1 - Complex.exp ((θ : ℂ) * Complex.I)) := by ring
        _ = 0 := by rw [hz1]; simp
    have hz_eq : Complex.exp ((θ : ℂ) * Complex.I) = 1 := sub_eq_zero.mp hz1'
    apply hs
    have hcos : Real.cos θ = 1 := by
      have hz_eq' := hz_eq
      rw [hz] at hz_eq'
      have hc := congrArg Complex.re hz_eq'
      simpa only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
        add_zero, Complex.one_re, zero_mul] using hc
    have hhalf := Real.sin_sq_add_cos_sq (θ / 2)
    have hθ : θ = 2 * (θ / 2) := by ring
    rw [hθ, Real.cos_two_mul] at hcos
    have : Real.sin (θ / 2) ^ 2 = 0 := by nlinarith [hhalf]
    exact (sq_eq_zero_iff.mp this)
  rw [hz]
  have hden' : 1 - ((Complex.ofReal (Real.cos θ) : ℂ) +
      Complex.ofReal (Real.sin θ) * Complex.I) ≠ 0 := by simpa [hz] using hden
  have hsin2 := Real.sin_two_mul (θ / 2)
  have hcos2 := Real.cos_two_mul (θ / 2)
  rw [mul_div_assoc']
  apply (div_eq_iff hden').2
  field_simp [hsC]
  have hθ : θ = 2 * (θ / 2) := by ring
  rw [hθ, Real.sin_two_mul, Real.cos_two_mul]
  rw [show 2 * (θ / 2) / 2 = θ / 2 by ring]
  push_cast
  ring_nf
  have htrig := Complex.cos_sq_add_sin_sq ((θ : ℂ) / 2)
  have harg : (θ : ℂ) * (1 / 2) = (θ : ℂ) / 2 := by ring
  rw [harg]
  rw [Complex.I_sq]
  linear_combination -2 * Complex.cos ((θ : ℂ) / 2) * htrig

/-- A unitary scalar has nonzero half-angle sine unless it is the pole 1. -/
theorem sin_principalAngle_half_ne_zero {z : unitary ℂ} (hz : (z : ℂ) ≠ 1) :
    Real.sin (principalAngle z / 2) ≠ 0 := by
  intro hs
  have hhalf := Real.sin_sq_add_cos_sq (principalAngle z / 2)
  have hcSq : Real.cos (principalAngle z / 2) ^ 2 = 1 := by nlinarith [hhalf]
  have hθ : principalAngle z = 2 * (principalAngle z / 2) := by ring
  have hcos : Real.cos (principalAngle z) = 1 := by
    rw [hθ, Real.cos_two_mul, hcSq]
    norm_num
  have hsin : Real.sin (principalAngle z) = 0 := by
    rw [hθ, Real.sin_two_mul, hs]
    ring
  have hexp : Complex.exp ((principalAngle z : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    norm_num
  apply hz
  calc
    (z : ℂ) = Complex.exp ((principalAngle z : ℂ) * Complex.I) :=
      (principalAngle_exp z).symm
    _ = 1 := hexp

/-- The real part of the scalar resolvent is minus the cotangent of the
principal eigenangle. -/
theorem unitary_resolvent_re_eq_neg_cotangent {z : unitary ℂ}
    (hz : (z : ℂ) ≠ 1) :
    (Complex.I * ((1 + (z : ℂ)) / (1 - (z : ℂ)))).re =
      -(Real.cos (principalAngle z / 2) / Real.sin (principalAngle z / 2)) := by
  have h := complex_resolvent_eq_neg_cotangent (principalAngle z)
    (sin_principalAngle_half_ne_zero hz)
  rw [principalAngle_exp] at h
  have hr := congrArg Complex.re h
  have hs : Real.sin (principalAngle z / 2) ≠ 0 :=
    sin_principalAngle_half_ne_zero hz
  rw [Complex.neg_re, Complex.div_re, Complex.normSq_ofReal, Complex.ofReal_re,
    Complex.ofReal_im] at hr
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero] at hr
  rw [hr]
  field_simp [hs]
  <;> ring

/-- Regularity of a unitary resolvent excludes the eigenvalue 1 from its
actual diagonalization. -/
theorem unitaryEigenvalue_ne_one_of_regular {N : ℕ} (W : UnitaryMatrix N)
    (hregular : IsUnit (1 - (W : Matrix (Fin N) (Fin N) ℂ))) (i : Fin N) :
    (unitaryEigenvalues W i : ℂ) ≠ 1 := by
  let D : UnitaryMatrix N :=
    CauchyMoments.diagonalUnitaryHom N (unitaryEigenvalues W)
  obtain ⟨Q, hQ⟩ := unitaryEigenvalues_spec W
  let phi := Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) Q
  have hW : (W : Matrix (Fin N) (Fin N) ℂ) =
      phi (D : Matrix (Fin N) (Fin N) ℂ) := by
    rw [Unitary.conjStarAlgAut_apply]
    exact congrArg (fun V : UnitaryMatrix N =>
      (V : Matrix (Fin N) (Fin N) ℂ)) hQ
  have hD : IsUnit (1 - (D : Matrix (Fin N) (Fin N) ℂ)) := by
    apply (isUnit_map_iff phi _).mp
    change IsUnit (phi (1 - (D : Matrix (Fin N) (Fin N) ℂ)))
    rw [map_sub, map_one, ← hW]
    exact hregular
  let z : Fin N → ℂ := fun j => (unitaryEigenvalues W j : ℂ)
  have hDdiag : (D : Matrix (Fin N) (Fin N) ℂ) = Matrix.diagonal z := rfl
  have hminus : (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal z =
      Matrix.diagonal (fun j => 1 - z j) := by
    ext j k
    by_cases hjk : j = k <;> simp [Matrix.diagonal, Matrix.one_apply, z, hjk] <;> ring
  have hz : IsUnit (fun j => 1 - z j) := by
    apply Matrix.isUnit_diagonal.mp
    simpa [hDdiag, hminus] using hD
  have hzi : IsUnit (1 - z i) := IsUnit.map (Pi.evalMonoidHom (fun _ : Fin N => ℂ) i) hz
  intro heq
  apply hzi.ne_zero
  change 1 - (unitaryEigenvalues W i : ℂ) = 0
  rw [heq]
  ring

/-- On the rotated Cayley chart, the resolvent matrix is exactly the Hermitian
coordinate. This is the matrix form of `cot((θ+π)/2)=-tan(θ/2)`. -/
theorem negativeTranslateResolvent_cayley {N : ℕ}
    (H : CauchyMoments.HermitianMatrix N) :
    negativeTranslateResolvent (CauchyMoments.hermitianCayley H) =
      (H : Matrix (Fin N) (Fin N) ℂ) := by
  unfold negativeTranslateResolvent
  rw [negativeTranslate_eq_matrix_neg, ← sub_eq_add_neg, sub_neg_eq_add]
  change Complex.I •
      ((1 - (CauchyMoments.hermitianCayley H : Matrix (Fin N) (Fin N) ℂ)) *
        (1 + (CauchyMoments.hermitianCayley H : Matrix (Fin N) (Fin N) ℂ))⁻¹) = _
  exact CauchyMoments.unitaryInverseCayleyMatrix_hermitianCayley H

/-- The trace of the rotated matrix resolvent is the sum of its scalar
resolvents, by actual unitary diagonalization. -/
theorem trace_negativeTranslateResolvent_eq_eigenvalue_sum {N : ℕ}
    (U : UnitaryMatrix N)
    (hregular : IsUnit (1 - (negativeTranslate U : Matrix (Fin N) (Fin N) ℂ))) :
    Matrix.trace (negativeTranslateResolvent U) =
      ∑ i : Fin N, Complex.I *
        ((1 + (unitaryEigenvalues (negativeTranslate U) i : ℂ)) /
          (1 - (unitaryEigenvalues (negativeTranslate U) i : ℂ))) := by
  let W : UnitaryMatrix N := negativeTranslate U
  let D : UnitaryMatrix N :=
    CauchyMoments.diagonalUnitaryHom N (unitaryEigenvalues W)
  obtain ⟨Q, hQ⟩ := unitaryEigenvalues_spec W
  let phi := Unitary.conjStarAlgAut ℂ (Matrix (Fin N) (Fin N) ℂ) Q
  have hW : (W : Matrix (Fin N) (Fin N) ℂ) =
      phi (D : Matrix (Fin N) (Fin N) ℂ) := by
    rw [Unitary.conjStarAlgAut_apply]
    exact congrArg (fun V : UnitaryMatrix N =>
      (V : Matrix (Fin N) (Fin N) ℂ)) hQ
  have hphi : phi (1 - (D : Matrix (Fin N) (Fin N) ℂ)) =
      1 - (W : Matrix (Fin N) (Fin N) ℂ) := by
    rw [map_sub, map_one, hW]
  have hD : IsUnit (1 - (D : Matrix (Fin N) (Fin N) ℂ)) := by
    apply (isUnit_map_iff phi _).mp
    simpa [hphi, W] using hregular
  have hres : negativeTranslateResolvent U =
      phi (Complex.I • ((1 + (D : Matrix (Fin N) (Fin N) ℂ)) *
        (1 - (D : Matrix (Fin N) (Fin N) ℂ))⁻¹)) := by
    have hinv : phi ((1 - (D : Matrix (Fin N) (Fin N) ℂ))⁻¹) =
        (1 - phi (D : Matrix (Fin N) (Fin N) ℂ))⁻¹ := by
      rw [Matrix.nonsing_inv_eq_ringInverse,
        Matrix.nonsing_inv_eq_ringInverse, map_ringInverse, map_sub, map_one]
    unfold negativeTranslateResolvent
    rw [hW]
    rw [← hinv]
    simp only [map_smul, map_mul, map_add, map_sub, map_one]
  rw [hres, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul]
  let z : Fin N → ℂ := fun i => (unitaryEigenvalues W i : ℂ)
  have hDdiag : (D : Matrix (Fin N) (Fin N) ℂ) = Matrix.diagonal z := rfl
  have hplus : (1 : Matrix (Fin N) (Fin N) ℂ) + Matrix.diagonal z =
      Matrix.diagonal (fun i => 1 + z i) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, z, hij] <;> ring
  have hminus : (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal z =
      Matrix.diagonal (fun i => 1 - z i) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, z, hij] <;> ring
  have hf : IsUnit (fun i => 1 - z i) := by
    apply Matrix.isUnit_diagonal.mp
    simpa [hDdiag, hminus] using hD
  have hinvCoord (i : Fin N) :
      (Ring.inverse (fun j => 1 - z j)) i = (1 - z i)⁻¹ := by
    have hu := Ring.inverse_of_isUnit hf
    have hui := congrFun hu i
    simpa using hui
  have hprod : (1 + (D : Matrix (Fin N) (Fin N) ℂ)) *
      (1 - (D : Matrix (Fin N) (Fin N) ℂ))⁻¹ =
        Matrix.diagonal (fun i => (1 + z i) / (1 - z i)) := by
    rw [hDdiag, hplus, hminus, Matrix.inv_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    rw [hinvCoord i]
    ring
  rw [hprod, Matrix.trace_smul, Matrix.trace_diagonal]
  simp only [smul_eq_mul, Finset.mul_sum]
  rfl

/-- Pointwise cotangent sum identity for the rotated unitary matrix trace. -/
theorem trace_negativeTranslateResolvent_re_eq_neg_cotangent_sum {N : ℕ}
    (U : UnitaryMatrix N)
    (hregular : IsUnit (1 - (negativeTranslate U : Matrix (Fin N) (Fin N) ℂ))) :
    (Matrix.trace (negativeTranslateResolvent U)).re =
      -(∑ i : Fin N,
        Real.cos (principalAngle (unitaryEigenvalues (negativeTranslate U) i) / 2) /
          Real.sin (principalAngle (unitaryEigenvalues (negativeTranslate U) i) / 2)) := by
  rw [trace_negativeTranslateResolvent_eq_eigenvalue_sum U hregular, Complex.re_sum]
  simp_rw [unitary_resolvent_re_eq_neg_cotangent
    (unitaryEigenvalue_ne_one_of_regular (negativeTranslate U) hregular _)]
  rw [← Finset.sum_neg_distrib]

/-- Determinants are invariant under conjugation by a unitary matrix. -/
theorem det_unitaryConjugate {N : ℕ} (Q : UnitaryMatrix N)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    Matrix.det ((Q : Matrix (Fin N) (Fin N) ℂ) * A *
      star (Q : Matrix (Fin N) (Fin N) ℂ)) = Matrix.det A := by
  have hdetQ : Matrix.det (Q : Matrix (Fin N) (Fin N) ℂ) *
      Matrix.det (star (Q : Matrix (Fin N) (Fin N) ℂ)) = 1 := by
    rw [← Matrix.det_mul, ← Unitary.coe_star, Unitary.coe_mul_star_self, Matrix.det_one]
  calc
    Matrix.det ((Q : Matrix (Fin N) (Fin N) ℂ) * A *
        star (Q : Matrix (Fin N) (Fin N) ℂ)) =
        Matrix.det (Q : Matrix (Fin N) (Fin N) ℂ) * Matrix.det A *
          Matrix.det (star (Q : Matrix (Fin N) (Fin N) ℂ)) := by
      rw [Matrix.det_mul, Matrix.det_mul]
    _ = Matrix.det A := by
      calc
        _ = Matrix.det A * (Matrix.det (Q : Matrix (Fin N) (Fin N) ℂ) *
            Matrix.det (star (Q : Matrix (Fin N) (Fin N) ℂ))) := by ring
        _ = _ := by rw [hdetQ, mul_one]

/-- The characteristic modulus in the source integrand is the determinant
modulus of `1−U`. -/
theorem unitaryModifiedCharacteristic_abs_eq_det_sub {N : ℕ}
    (U : UnitaryMatrix N) :
    |unitaryModifiedCharacteristic U 0| =
      ‖Matrix.det (1 - (U : Matrix (Fin N) (Fin N) ℂ))‖ := by
  let D : UnitaryMatrix N :=
    CauchyMoments.diagonalUnitaryHom N (unitaryEigenvalues U)
  obtain ⟨Q, hQ⟩ := unitaryEigenvalues_spec U
  let z : Fin N → ℂ := fun i => (unitaryEigenvalues U i : ℂ)
  have hDdiag : (D : Matrix (Fin N) (Fin N) ℂ) = Matrix.diagonal z := rfl
  have hminus : (1 : Matrix (Fin N) (Fin N) ℂ) - Matrix.diagonal z =
      Matrix.diagonal (fun i => 1 - z i) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, Matrix.one_apply, z, hij]
  have hmat : (1 : Matrix (Fin N) (Fin N) ℂ) - (U : Matrix (Fin N) (Fin N) ℂ) =
      (Q : Matrix (Fin N) (Fin N) ℂ) *
        (1 - (D : Matrix (Fin N) (Fin N) ℂ)) *
          star (Q : Matrix (Fin N) (Fin N) ℂ) := by
    rw [hQ]
    change (1 : Matrix (Fin N) (Fin N) ℂ) -
        (Q : Matrix (Fin N) (Fin N) ℂ) * (D : Matrix (Fin N) (Fin N) ℂ) *
          star (Q : Matrix (Fin N) (Fin N) ℂ) = _
    have hQQ : (Q : Matrix (Fin N) (Fin N) ℂ) *
        star (Q : Matrix (Fin N) (Fin N) ℂ) = 1 := Unitary.coe_mul_star_self Q
    calc
      _ = (Q : Matrix (Fin N) (Fin N) ℂ) * star
          (Q : Matrix (Fin N) (Fin N) ℂ) -
            (Q : Matrix (Fin N) (Fin N) ℂ) * (D : Matrix (Fin N) (Fin N) ℂ) *
              star (Q : Matrix (Fin N) (Fin N) ℂ) := by rw [hQQ]
      _ = (Q : Matrix (Fin N) (Fin N) ℂ) *
          (1 - (D : Matrix (Fin N) (Fin N) ℂ)) *
            star (Q : Matrix (Fin N) (Fin N) ℂ) := by noncomm_ring
  have hdet : Matrix.det (1 - (U : Matrix (Fin N) (Fin N) ℂ)) =
      ∏ i : Fin N, (1 - z i) := by
    rw [hmat, det_unitaryConjugate, hDdiag, hminus, Matrix.det_diagonal]
  have hscalar (i : Fin N) :
      ‖1 - z i‖ = |2 * Real.sin (principalAngle (unitaryEigenvalues U i) / 2)| := by
    dsimp [z]
    rw [norm_sub_rev, ← principalAngle_exp (unitaryEigenvalues U i),
      mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs]
  calc
    |unitaryModifiedCharacteristic U 0| =
        ∏ i : Fin N, |2 * Real.sin (principalAngle (unitaryEigenvalues U i) / 2)| := by
      unfold unitaryModifiedCharacteristic modifiedCharacteristic
      rw [Finset.abs_prod]
      simp
    _ = ∏ i : Fin N, ‖1 - z i‖ := by
      apply Finset.prod_congr rfl
      intro i hi
      exact (hscalar i).symm
    _ = ‖∏ i : Fin N, (1 - z i)‖ := by rw [Complex.norm_prod]
    _ = ‖Matrix.det (1 - (U : Matrix (Fin N) (Fin N) ℂ))‖ := by rw [hdet]

theorem integral_comp_negativeTranslate {N : ℕ} (f : UnitaryMatrix N → ℝ)
    (hf : Integrable f (unitaryHaar N)) :
    (∫ U, f (negativeTranslate U) ∂unitaryHaar N) =
      ∫ U, f U ∂unitaryHaar N := by
  have hmap := map_unitaryHaar_negativeTranslate N
  have hmeas : Measurable (negativeTranslate (N := N)) := by
    unfold negativeTranslate
    fun_prop
  have hfmap : AEStronglyMeasurable f
      (Measure.map (negativeTranslate (N := N)) (unitaryHaar N)) := by
    simpa [hmap] using hf.aestronglyMeasurable
  calc
    _ = ∫ U, f U ∂Measure.map (negativeTranslate (N := N)) (unitaryHaar N) :=
      (integral_map hmeas.aemeasurable hfmap).symm
    _ = ∫ U, f U ∂unitaryHaar N := by rw [hmap]

theorem jointIntegrand_nonneg {N : ℕ} (s h : ℝ) (U : UnitaryMatrix N) :
    0 ≤ jointIntegrand s h U :=
  mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    (Real.rpow_nonneg (abs_nonneg _) _)

/-- The source moment may be evaluated after left-translation by `-I`; this is
the rotation that places every matrix in the regular Cayley chart almost surely. -/
theorem jointMoment_eq_rotated_integral {N : ℕ} (s h : ℝ)
    (hInt : Integrable (jointIntegrand s h) (unitaryHaar N)) :
    jointMoment N s h =
      ∫ U, jointIntegrand s h (negativeTranslate U) ∂unitaryHaar N := by
  unfold jointMoment
  exact (integral_comp_negativeTranslate (jointIntegrand s h) hInt).symm

end

end JointMoments

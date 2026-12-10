module

public import ExchangeableArrays.CauchyLaw
public import JointMoments.HaarCayley
public import JointMoments.FiniteTransport
import Mathlib.Tactic.Ring

/-! Weighted Haar-to-Cauchy transport for the symmetric observables of §3.1. -/

@[expose] public section

noncomputable section
open CauchyMoments Filter MeasureTheory
open scoped ENNReal

namespace ExchangeableArrays

/-- The scalar before dividing by the labelled Hua–Pickrell mass in §3.1. -/
def haarCauchyFactor (N : ℕ) (s : ℝ) : ℝ :=
  (2 : ℝ) ^ ((N : ℝ) ^ 2 + 2 * s * (N : ℝ)) / (2 * Real.pi) ^ N / (N.factorial : ℝ)

theorem cauchyDensityWeight_eq_huaPickrellWeight {N : ℕ} (s : ℝ) (x : Fin N → ℝ) :
    cauchyDensityWeight N s x = JointMoments.huaPickrellWeight s x := by
  rw [cauchyDensityWeight, squaredVandermonde_eq_eigenvalueVandermonde_sq,
    JointMoments.huaPickrellWeight]
  simp only [neg_add_rev, sub_eq_add_neg, add_comm]

private theorem negativeTranslate_conjugate {N : ℕ} (V U : JointMoments.UnitaryMatrix N) :
    JointMoments.negativeTranslate (V * U * star V) =
      V * JointMoments.negativeTranslate U * star V := by
  apply Subtype.ext
  change (JointMoments.negativeTranslate (V * U * star V) : Matrix (Fin N) (Fin N) ℂ) =
    (V : Matrix (Fin N) (Fin N) ℂ) * (JointMoments.negativeTranslate U : Matrix (Fin N) (Fin N) ℂ) *
      (star V : Matrix (Fin N) (Fin N) ℂ)
  rw [JointMoments.negativeTranslate_eq_matrix_neg, JointMoments.negativeTranslate_eq_matrix_neg]
  change -((V : Matrix (Fin N) (Fin N) ℂ) * (U : Matrix (Fin N) (Fin N) ℂ) *
    (star V : Matrix (Fin N) (Fin N) ℂ)) = _
  simp only [Matrix.mul_neg, Matrix.neg_mul]

/-- The Cayley and Weyl steps transport any nonnegative class test once its
pointwise expression on the rotated diagonal Cayley chart is established. -/
theorem integral_haar_eq_cauchy_of_diagonal {N : ℕ} (s : ℝ)
    (g : JointMoments.UnitaryMatrix N → ℝ) (f : (Fin N → ℝ) → ℝ)
    (hg : Measurable g) (hgn : ∀ U, 0 ≤ g U)
    (hclass : ∀ V U, g (V * U * star V) = g U) (hfn : ∀ x, 0 ≤ f x)
    (hInt : Integrable (fun x => cauchyDensityWeight N s x * f x))
    (hdiag : ∀ x, g (JointMoments.negativeTranslate (hermitianCayley (hermitianDiagonal x))) =
      ‖Matrix.det (1 + (hermitianCayley (hermitianDiagonal x) : Matrix (Fin N) (Fin N) ℂ))‖ ^
        (2 * s) * f x) :
    Integrable g (JointMoments.unitaryHaar N) ∧
      (∫ U, g U ∂JointMoments.unitaryHaar N) = haarCauchyFactor N s *
        ∫ x, cauchyDensityWeight N s x * f x := by
  let K := haarCauchyFactor N s
  have hKn : 0 ≤ K := by unfold K haarCauchyFactor; positivity
  let G := fun U : JointMoments.UnitaryMatrix N => ENNReal.ofReal (g (JointMoments.negativeTranslate U))
  have hneg : Measurable (JointMoments.negativeTranslate (N := N)) := by
    unfold JointMoments.negativeTranslate
    exact measurable_const.mul measurable_id
  have hG : Measurable G := (hg.comp hneg).ennreal_ofReal
  have hGc (V U : JointMoments.UnitaryMatrix N) : G (V * U * star V) = G U := by
    dsimp only [G]
    rw [negativeTranslate_conjugate, hclass]
  have hL : (∫⁻ U, ENNReal.ofReal (g U) ∂JointMoments.unitaryHaar N) =
      ∫⁻ x, ENNReal.ofReal (K * (cauchyDensityWeight N s x * f x)) := by
    calc
      _ = ∫⁻ U, G U ∂JointMoments.unitaryHaar N := by
        conv_lhs => rw [← JointMoments.map_unitaryHaar_negativeTranslate N]
        exact lintegral_map hg.ennreal_ofReal hneg
      _ = _ := by
        rw [JointMoments.lintegral_unitaryHaar_eq_cayleyWeyl G hG hGc,
          ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply lintegral_congr
        intro x
        dsimp only [G]
        rw [hdiag, ← ENNReal.ofReal_mul (hermitianCauchyBaseDensity_pos N _).le,
          ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (cauchyWeylAngularConstant_pos N).le]
        apply congrArg ENNReal.ofReal
        have h := JointMoments.cayleyWeyl_traceWeight_diagonal s 0 x
        simp only [mul_zero, Real.rpow_zero, mul_one, sub_zero,
          JointMoments.traceWeightedDensity] at h
        change _ = haarCauchyFactor N s * (cauchyDensityWeight N s x * f x)
        rw [cauchyDensityWeight_eq_huaPickrellWeight]
        calc
          _ = (cauchyWeylAngularConstant N * (eigenvalueVandermonde x) ^ 2 *
              hermitianCauchyBaseDensity N (hermitianDiagonal x) *
              ‖Matrix.det (1 + (hermitianCayley (hermitianDiagonal x) : Matrix (Fin N) (Fin N) ℂ))‖ ^
                (2 * s)) * f x := by ring
          _ = _ := by rw [h, haarCauchyFactor, mul_assoc]
  have hRawNonneg (x : Fin N → ℝ) : 0 ≤ K * (cauchyDensityWeight N s x * f x) := by
    rw [cauchyDensityWeight_eq_huaPickrellWeight]
    exact mul_nonneg hKn (mul_nonneg (JointMoments.huaPickrellWeight_nonneg s x) (hfn x))
  rw [← ofReal_integral_eq_lintegral_ofReal (hInt.const_mul K) (ae_of_all _ hRawNonneg)] at hL
  have hgInt := (lintegral_ofReal_ne_top_iff_integrable hg.aestronglyMeasurable (ae_of_all _ hgn)).mp
    (hL.trans_ne ENNReal.ofReal_ne_top)
  refine ⟨hgInt, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hgInt (ae_of_all _ hgn)] at hL
  have h := congrArg ENNReal.toReal hL
  rw [ENNReal.toReal_ofReal (integral_nonneg hgn), ENNReal.toReal_ofReal (integral_nonneg hRawNonneg),
    integral_const_mul] at h
  exact h

theorem cauchyDensityWeight_neg (N : ℕ) (s : ℝ) (x : Fin N → ℝ) :
    cauchyDensityWeight N s (-x) = cauchyDensityWeight N s x := by
  have hV : squaredVandermonde (-x) = squaredVandermonde x := by
    simp only [squaredVandermonde_eq_prod, Pi.neg_apply]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    ring
  simp only [cauchyDensityWeight, hV, Pi.neg_apply, neg_sq]

theorem haarCauchyFactor_mul_mass_eq_finiteGammaProduct {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : -(1 / 2 : ℝ) < s) :
    haarCauchyFactor N s * (∫ x, cauchyDensityWeight N s x) = JointMoments.finiteGammaProduct N s := by
  simp_rw [cauchyDensityWeight_eq_huaPickrellWeight]
  rw [JointMoments.integral_huaPickrellWeight s hN hs, haarCauchyFactor,
    JointMoments.huaPickrellNormalizer,
    show -((N : ℝ) ^ 2) - 2 * s * (N : ℝ) = -((N : ℝ) ^ 2 + 2 * s * (N : ℝ)) by ring,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have hf : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero N)
  have hπ : (2 * Real.pi) ^ N ≠ 0 := by positivity
  have h2 : (2 : ℝ) ^ ((N : ℝ) ^ 2 + 2 * s * (N : ℝ)) ≠ 0 := by positivity
  field_simp

/-- The labelled Cauchy probability and the Haar Gamma factor after reflecting
the rotated Cayley coordinate. -/
theorem integral_haar_eq_generalizedCauchy_of_diagonal {N : ℕ} (hN : 0 < N)
    {s : ℝ} (hs : -(1 / 2 : ℝ) < s) (hsc : (-1 : ℝ) / 2 < s)
    (g : JointMoments.UnitaryMatrix N → ℝ) (f : (Fin N → ℝ) → ℝ)
    (hg : Measurable g) (hgn : ∀ U, 0 ≤ g U)
    (hclass : ∀ V U, g (V * U * star V) = g U)
    (hfn : ∀ x, 0 ≤ f x)
    (hInt : Integrable f (generalizedCauchyEigenvalueMeasure s N hsc))
    (hdiag : ∀ x, g (JointMoments.negativeTranslate (hermitianCayley (hermitianDiagonal x))) =
      ‖Matrix.det (1 + (hermitianCayley (hermitianDiagonal x) : Matrix (Fin N) (Fin N) ℂ))‖ ^
        (2 * s) * f (-x)) :
    Integrable g (JointMoments.unitaryHaar N) ∧
      (∫ U, g U ∂JointMoments.unitaryHaar N) = JointMoments.finiteGammaProduct N s *
        ∫ x, f x ∂generalizedCauchyEigenvalueMeasure s N hsc := by
  let W (x : Fin N → ℝ) := f x * cauchyDensityWeight N s x
  have hRaw : Integrable W := (integrable_generalizedCauchyEigenvalueMeasure_iff s N hsc f).mp hInt
  have hp : MeasurePreserving (fun x : Fin N → ℝ => -x) volume volume :=
    Measure.measurePreserving_neg volume
  have hRef (x : Fin N → ℝ) : cauchyDensityWeight N s x * f (-x) = W (-x) := by
    simp only [W, cauchyDensityWeight_neg, mul_comm]
  have hReflInt : Integrable (fun x => cauchyDensityWeight N s x * f (-x)) :=
    (hp.integrable_comp_of_integrable hRaw).congr (ae_of_all _ (fun x => (hRef x).symm))
  obtain ⟨hgInt, hident⟩ := integral_haar_eq_cauchy_of_diagonal s g (fun x => f (-x))
    hg hgn hclass (fun x => hfn (-x)) hReflInt hdiag
  refine ⟨hgInt, ?_⟩
  have hUnreflect : (∫ x, cauchyDensityWeight N s x * f (-x)) = ∫ x, W x := by
    simp_rw [hRef]
    conv_rhs => rw [← hp.map_eq]
    exact (integral_map hp.aemeasurable (hp.map_eq.symm ▸ hRaw.aestronglyMeasurable)).symm
  rw [hident, hUnreflect, integral_generalizedCauchyEigenvalueMeasure_eq_ratio s N hsc f]
  have hMass : (∫ x, cauchyDensityWeight N s x) ≠ 0 := by
    rw [← generalizedCauchyEigenvalueNormalizer_eq_integral s N hsc]
    exact (generalizedCauchyEigenvalueNormalizer_pos s N hsc).ne'
  rw [← haarCauchyFactor_mul_mass_eq_finiteGammaProduct hN hs]
  field_simp
  rfl

end ExchangeableArrays

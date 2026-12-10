module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic

/-!
Same-ray Cauchy operators for the model RH contour. The real coordinate is
oriented from left to right, so the upper side is positive. Outward rays
inherit this convention after rotation and inward rays reverse both signs.
Half-line operators are the zero-extension compressions of the real-line
operators.
-/

open Complex Filter MeasureTheory Set
open scoped Real ENNReal Topology FourierTransform

public section

namespace PainleveOrthogonalSymplectic

noncomputable section

abbrev RealLineL2 := Lp ℂ 2 (volume : Measure ℝ)

abbrev realLineFourier : RealLineL2 ≃ₗᵢ[ℂ] RealLineL2 :=
  Lp.fourierTransformₗᵢ ℝ ℂ

private theorem memLp_realLineMultiplier (m : ℝ → ℂ) (hm : Measurable m)
    {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) (f : RealLineL2) :
    MemLp (fun x => m x * f x) 2 volume :=
  (Lp.memLp f).of_le_mul (hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (ae_of_all _ (fun x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)))

private def realLineMultiplierLinear (m : ℝ → ℂ) (hm : Measurable m) {B : ℝ}
    (hB : ∀ x, ‖m x‖ ≤ B) : RealLineL2 →ₗ[ℂ] RealLineL2 where
  toFun f := (memLp_realLineMultiplier m hm hB f).toLp _
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(memLp_realLineMultiplier m hm hB (f + g)).coeFn_toLp,
      (memLp_realLineMultiplier m hm hB f).coeFn_toLp,
      (memLp_realLineMultiplier m hm hB g).coeFn_toLp, Lp.coeFn_add f g,
      Lp.coeFn_add ((memLp_realLineMultiplier m hm hB f).toLp _)
        ((memLp_realLineMultiplier m hm hB g).toLp _)]
      with x hfg hf hg hadd hsum
    change ((memLp_realLineMultiplier m hm hB (f + g)).toLp _) x =
      (((memLp_realLineMultiplier m hm hB f).toLp _) +
        ((memLp_realLineMultiplier m hm hB g).toLp _)) x
    rw [hfg, hsum, Pi.add_apply, hf, hg, hadd, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(memLp_realLineMultiplier m hm hB (c • f)).coeFn_toLp,
      (memLp_realLineMultiplier m hm hB f).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((memLp_realLineMultiplier m hm hB f).toLp _)]
      with x hcf hf hsmul hmapsmul
    change ((memLp_realLineMultiplier m hm hB (c • f)).toLp _) x =
      (c • ((memLp_realLineMultiplier m hm hB f).toLp _)) x
    rw [hcf, hmapsmul, Pi.smul_apply, hf, hsmul, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

private theorem norm_realLineMultiplierLinear_le (m : ℝ → ℂ) (hm : Measurable m)
    {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) (f : RealLineL2) :
    ‖realLineMultiplierLinear m hm hB f‖ ≤ B * ‖f‖ := by
  change ‖(memLp_realLineMultiplier m hm hB f).toLp _‖ ≤ _
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(memLp_realLineMultiplier m hm hB f).coeFn_toLp] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)

/-- Multiplication by a bounded measurable frequency or spatial symbol. -/
def realLineL2Multiplier (m : ℝ → ℂ) (hm : Measurable m) {B : ℝ}
    (hB : ∀ x, ‖m x‖ ≤ B) : RealLineL2 →L[ℂ] RealLineL2 :=
  (realLineMultiplierLinear m hm hB).mkContinuous B (norm_realLineMultiplierLinear_le m hm hB)

theorem coeFn_realLineL2Multiplier (m : ℝ → ℂ) (hm : Measurable m) {B : ℝ}
    (hB : ∀ x, ‖m x‖ ≤ B) (f : RealLineL2) :
    realLineL2Multiplier m hm hB f =ᵐ[volume] fun x => m x * f x :=
  (memLp_realLineMultiplier m hm hB f).coeFn_toLp

theorem norm_realLineL2Multiplier_le (m : ℝ → ℂ) (hm : Measurable m) {B : ℝ}
    (hB : ∀ x, ‖m x‖ ≤ B) : ‖realLineL2Multiplier m hm hB‖ ≤ B :=
  LinearMap.mkContinuous_norm_le _ ((norm_nonneg (m 0)).trans (hB 0)) _

/-- Spectral multiplier obtained by transporting multiplication through Plancherel. -/
def realLineFourierMultiplier (m : ℝ → ℂ) (hm : Measurable m) {B : ℝ}
    (hB : ∀ x, ‖m x‖ ≤ B) : RealLineL2 →L[ℂ] RealLineL2 :=
  realLineFourier.symm.toLinearIsometry.toContinuousLinearMap.comp
    ((realLineL2Multiplier m hm hB).comp realLineFourier.toLinearIsometry.toContinuousLinearMap)

theorem realLineFourier_realLineFourierMultiplier (m : ℝ → ℂ) (hm : Measurable m) {B : ℝ}
    (hB : ∀ x, ‖m x‖ ≤ B) (f : RealLineL2) :
    realLineFourier (realLineFourierMultiplier m hm hB f) =
      realLineL2Multiplier m hm hB (realLineFourier f) :=
  realLineFourier.apply_symm_apply _

theorem coeFn_realLineFourier_realLineFourierMultiplier (m : ℝ → ℂ)
    (hm : Measurable m) {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) (f : RealLineL2) :
    realLineFourier (realLineFourierMultiplier m hm hB f) =ᵐ[volume]
      fun x => m x * realLineFourier f x := by
  rw [realLineFourier_realLineFourierMultiplier]
  exact coeFn_realLineL2Multiplier m hm hB _

theorem norm_realLineFourierMultiplier_le (m : ℝ → ℂ) (hm : Measurable m)
    {B : ℝ} (hB : ∀ x, ‖m x‖ ≤ B) : ‖realLineFourierMultiplier m hm hB‖ ≤ B := by
  apply ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg (m 0)).trans (hB 0))
  intro f
  change ‖realLineFourier.symm (realLineL2Multiplier m hm hB (realLineFourier f))‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  have h := ContinuousLinearMap.le_opNorm (realLineL2Multiplier m hm hB) (realLineFourier f)
  rw [LinearIsometryEquiv.norm_map] at h
  exact h.trans (mul_le_mul_of_nonneg_right (norm_realLineL2Multiplier_le m hm hB) (norm_nonneg _))

@[expose] def realCauchyPlusSymbol (ξ : ℝ) : ℂ := if 0 ≤ ξ then 1 else 0
@[expose] def realCauchyMinusSymbol (ξ : ℝ) : ℂ := if ξ < 0 then -1 else 0

private theorem measurable_realCauchyPlusSymbol : Measurable realCauchyPlusSymbol :=
  measurable_const.ite measurableSet_Ici measurable_const

private theorem measurable_realCauchyMinusSymbol : Measurable realCauchyMinusSymbol :=
  measurable_const.ite measurableSet_Iio measurable_const

private theorem norm_realCauchyPlusSymbol_le (ξ : ℝ) : ‖realCauchyPlusSymbol ξ‖ ≤ 1 := by
  simp only [realCauchyPlusSymbol]
  split_ifs <;> simp

private theorem norm_realCauchyMinusSymbol_le (ξ : ℝ) : ‖realCauchyMinusSymbol ξ‖ ≤ 1 := by
  simp only [realCauchyMinusSymbol]
  split_ifs <;> simp

/-- Upper trace on the positively oriented real line. -/
def realLineCauchyPlus : RealLineL2 →L[ℂ] RealLineL2 :=
  realLineFourierMultiplier realCauchyPlusSymbol measurable_realCauchyPlusSymbol
    norm_realCauchyPlusSymbol_le

/-- Lower trace on the positively oriented real line. This is the negative
frequency projection with a minus sign. -/
def realLineCauchyMinus : RealLineL2 →L[ℂ] RealLineL2 :=
  realLineFourierMultiplier realCauchyMinusSymbol measurable_realCauchyMinusSymbol
    norm_realCauchyMinusSymbol_le

theorem norm_realLineCauchyPlus_le : ‖realLineCauchyPlus‖ ≤ 1 :=
  norm_realLineFourierMultiplier_le _ _ _

theorem norm_realLineCauchyMinus_le : ‖realLineCauchyMinus‖ ≤ 1 :=
  norm_realLineFourierMultiplier_le _ _ _

theorem coeFn_fourier_realLineCauchyPlus (f : RealLineL2) :
    realLineFourier (realLineCauchyPlus f) =ᵐ[volume]
      fun ξ => realCauchyPlusSymbol ξ * realLineFourier f ξ :=
  coeFn_realLineFourier_realLineFourierMultiplier _ _ _ f

theorem coeFn_fourier_realLineCauchyMinus (f : RealLineL2) :
    realLineFourier (realLineCauchyMinus f) =ᵐ[volume]
      fun ξ => realCauchyMinusSymbol ξ * realLineFourier f ξ :=
  coeFn_realLineFourier_realLineFourierMultiplier _ _ _ f

theorem realLineCauchyPlus_sub_realLineCauchyMinus :
    realLineCauchyPlus - realLineCauchyMinus = ContinuousLinearMap.id ℂ RealLineL2 := by
  apply ContinuousLinearMap.ext
  intro f
  apply realLineFourier.injective
  rw [sub_apply, ContinuousLinearMap.id_apply, map_sub]
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (realLineFourier (realLineCauchyPlus f))
      (realLineFourier (realLineCauchyMinus f)), coeFn_fourier_realLineCauchyPlus f,
    coeFn_fourier_realLineCauchyMinus f] with ξ hS hP hM
  rw [hS, Pi.sub_apply, hP, hM, realCauchyPlusSymbol, realCauchyMinusSymbol]
  by_cases hξ : ξ < 0
  · simp [hξ, not_le.mpr hξ]
  · simp [hξ, le_of_not_gt hξ]

private def realRaySupportSymbol (x : ℝ) : ℂ := if 0 < x then 1 else 0

private theorem measurable_realRaySupportSymbol : Measurable realRaySupportSymbol :=
  measurable_const.ite measurableSet_Ioi measurable_const

private theorem norm_realRaySupportSymbol_le (x : ℝ) : ‖realRaySupportSymbol x‖ ≤ 1 := by
  simp only [realRaySupportSymbol]
  split_ifs <;> simp

/-- Projection onto functions supported in the positive ray coordinate. -/
def realRaySupport : RealLineL2 →L[ℂ] RealLineL2 :=
  realLineL2Multiplier realRaySupportSymbol measurable_realRaySupportSymbol
    norm_realRaySupportSymbol_le

theorem norm_realRaySupport_le : ‖realRaySupport‖ ≤ 1 :=
  norm_realLineL2Multiplier_le _ _ _

theorem coeFn_realRaySupport (f : RealLineL2) :
    realRaySupport f =ᵐ[volume] fun x => if 0 < x then f x else 0 := by
  filter_upwards [coeFn_realLineL2Multiplier realRaySupportSymbol measurable_realRaySupportSymbol
    norm_realRaySupportSymbol_le f] with x hx
  rw [realRaySupport, hx, realRaySupportSymbol]
  split_ifs <;> simp

theorem realRaySupport_comp_self : realRaySupport.comp realRaySupport = realRaySupport := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [coeFn_realRaySupport f, coeFn_realRaySupport (realRaySupport f)] with x hx hxx
  change realRaySupport (realRaySupport f) x = realRaySupport f x
  rw [hxx, hx]
  split_ifs <;> simp

/-- Positive-side same-ray operator in the rotated positive coordinate. The
operator is compressed to densities supported in the positive half-line. -/
def sameRayCauchyPlus (outward : Bool) : RealLineL2 →L[ℂ] RealLineL2 :=
  realRaySupport.comp ((if outward then realLineCauchyPlus else -realLineCauchyMinus).comp
    realRaySupport)

/-- Negative-side same-ray operator in the rotated positive coordinate. -/
def sameRayCauchyMinus (outward : Bool) : RealLineL2 →L[ℂ] RealLineL2 :=
  realRaySupport.comp ((if outward then realLineCauchyMinus else -realLineCauchyPlus).comp
    realRaySupport)

private theorem norm_realRayCompression_le (A : RealLineL2 →L[ℂ] RealLineL2) (hA : ‖A‖ ≤ 1) :
    ‖realRaySupport.comp (A.comp realRaySupport)‖ ≤ 1 := by
  calc
    _ ≤ ‖realRaySupport‖ * ‖A.comp realRaySupport‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * (1 * 1) := mul_le_mul norm_realRaySupport_le
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hA norm_realRaySupport_le (norm_nonneg _) zero_le_one))
      (norm_nonneg _) zero_le_one
    _ = _ := by norm_num

theorem norm_sameRayCauchyPlus_le (outward : Bool) : ‖sameRayCauchyPlus outward‖ ≤ 1 := by
  apply norm_realRayCompression_le
  cases outward
  · simpa using norm_realLineCauchyMinus_le
  · simpa using norm_realLineCauchyPlus_le

theorem norm_sameRayCauchyMinus_le (outward : Bool) : ‖sameRayCauchyMinus outward‖ ≤ 1 := by
  apply norm_realRayCompression_le
  cases outward
  · simpa using norm_realLineCauchyPlus_le
  · simpa using norm_realLineCauchyMinus_le

/-- Same-ray Plemelj jump. On a supported input this is the identity. -/
theorem sameRayCauchyPlus_sub_sameRayCauchyMinus (outward : Bool) :
    sameRayCauchyPlus outward - sameRayCauchyMinus outward = realRaySupport := by
  apply ContinuousLinearMap.ext
  intro f
  have hP (g : RealLineL2) : realLineCauchyPlus g - realLineCauchyMinus g = g :=
    congrArg (fun A : RealLineL2 →L[ℂ] RealLineL2 => A g)
      realLineCauchyPlus_sub_realLineCauchyMinus
  have hS : realRaySupport (realRaySupport f) = realRaySupport f :=
    congrArg (fun A : RealLineL2 →L[ℂ] RealLineL2 => A f) realRaySupport_comp_self
  cases outward
  · change realRaySupport ((-realLineCauchyMinus) (realRaySupport f)) -
      realRaySupport ((-realLineCauchyPlus) (realRaySupport f)) = _
    rw [← map_sub, neg_apply, neg_apply, neg_sub_neg, hP, hS]
  · change realRaySupport (realLineCauchyPlus (realRaySupport f)) -
      realRaySupport (realLineCauchyMinus (realRaySupport f)) = _
    rw [← map_sub, hP, hS]

/-- Fourier symbol of evaluation at height `y` above the positive real line.
Negative heights carry the minus sign on the negative frequencies. -/
@[expose] def realLineCauchyHeightSymbol (y ξ : ℝ) : ℂ :=
  if 0 < y then realCauchyPlusSymbol ξ * ↑(Real.exp (-2 * π * y * ξ))
  else realCauchyMinusSymbol ξ * ↑(Real.exp (-2 * π * y * ξ))

private theorem continuous_realCauchyHeightDecay (y : ℝ) :
    Continuous (fun ξ : ℝ => (Real.exp (-2 * π * y * ξ) : ℂ)) := by fun_prop

private theorem measurable_realLineCauchyHeightSymbol (y : ℝ) :
    Measurable (realLineCauchyHeightSymbol y) := by
  by_cases hy : 0 < y
  · change Measurable (fun ξ => realLineCauchyHeightSymbol y ξ)
    simp only [realLineCauchyHeightSymbol, hy, ite_true]
    exact measurable_realCauchyPlusSymbol.mul (continuous_realCauchyHeightDecay y).measurable
  · change Measurable (fun ξ => realLineCauchyHeightSymbol y ξ)
    simp only [realLineCauchyHeightSymbol, hy, ite_false]
    exact measurable_realCauchyMinusSymbol.mul (continuous_realCauchyHeightDecay y).measurable

private theorem norm_realLineCauchyHeightSymbol_le (y ξ : ℝ) :
    ‖realLineCauchyHeightSymbol y ξ‖ ≤ 1 := by
  by_cases hy : 0 < y
  · rw [realLineCauchyHeightSymbol, ite_eq_left hy, realCauchyPlusSymbol]
    by_cases hξ : 0 ≤ ξ
    · rw [ite_eq_left hξ, one_mul, norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by
        have hp := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hy.le) hξ
        linarith)
    · simp [hξ]
  · rw [realLineCauchyHeightSymbol, ite_eq_right hy, realCauchyMinusSymbol]
    by_cases hξ : ξ < 0
    · rw [ite_eq_left hξ, neg_one_mul, norm_neg, norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by
        have h := mul_nonneg_of_nonpos_of_nonpos (le_of_not_gt hy) hξ.le
        have hp := mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) h
        linarith)
    · simp [hξ]

/-- The real-line Cauchy operator at a fixed height, expressed by Plancherel. -/
def realLineCauchyAtHeight (y : ℝ) : RealLineL2 →L[ℂ] RealLineL2 :=
  realLineFourierMultiplier (realLineCauchyHeightSymbol y)
    (measurable_realLineCauchyHeightSymbol y) (norm_realLineCauchyHeightSymbol_le y)

theorem norm_realLineCauchyAtHeight_le (y : ℝ) : ‖realLineCauchyAtHeight y‖ ≤ 1 :=
  norm_realLineFourierMultiplier_le _ _ _

theorem coeFn_fourier_realLineCauchyAtHeight (y : ℝ) (f : RealLineL2) :
    realLineFourier (realLineCauchyAtHeight y f) =ᵐ[volume]
      fun ξ => realLineCauchyHeightSymbol y ξ * realLineFourier f ξ :=
  coeFn_realLineFourier_realLineFourierMultiplier _ _ _ f

private theorem norm_realLineL2_sq (f : RealLineL2) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  have h := MeasureTheory.L2.inner_def (𝕜 := ℂ) f f
  simp_rw [inner_self_eq_norm_sq_to_K] at h
  change ((‖f‖ : ℝ) : ℂ) ^ 2 = ∫ x, ((‖f x‖ : ℝ) : ℂ) ^ 2 at h
  simp only [← Complex.ofReal_pow, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

private theorem tendsto_realLineL2_of_ae_product {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {q : ι → RealLineL2} {q₀ f : RealLineL2}
    {m : ι → ℝ → ℂ} {m₀ : ℝ → ℂ}
    (hqm : ∀ t, q t =ᵐ[volume] fun ξ => m t ξ * f ξ)
    (hq₀ : q₀ =ᵐ[volume] fun ξ => m₀ ξ * f ξ)
    (hm : ∀ t, Measurable (m t)) (hm₀ : Measurable m₀)
    (hBound : ∀ t ξ, ‖m t ξ‖ ≤ 1) (hBound₀ : ∀ ξ, ‖m₀ ξ‖ ≤ 1)
    (hLim : ∀ ξ, Tendsto (fun t => m t ξ) l (𝓝 (m₀ ξ))) :
    Tendsto q l (𝓝 q₀) := by
  let F := fun t ξ => ‖m t ξ * f ξ - m₀ ξ * f ξ‖ ^ 2
  have hEq (t : ι) : ‖q t - q₀‖ ^ 2 = ∫ ξ, F t ξ := by
    rw [norm_realLineL2_sq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (q t) q₀, hqm t, hq₀] with ξ hS h₁ h₂
    rw [hS, Pi.sub_apply, h₁, h₂]
  have hIntegral : Integrable (fun ξ : ℝ => 4 * ‖f ξ‖ ^ 2) :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)).const_mul 4
  have hDCT : Tendsto (fun t => ∫ ξ, F t ξ) l (𝓝 (0 : ℝ)) := by
    rw [← integral_zero (α := ℝ) (G := ℝ) (μ := volume)]
    apply tendsto_integral_filter_of_dominated_convergence (fun ξ : ℝ => 4 * ‖f ξ‖ ^ 2)
    · exact Eventually.of_forall (fun t =>
        (((hm t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).sub
          (hm₀.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))).norm.pow 2)
    · exact Eventually.of_forall (fun t => ae_of_all _ (fun ξ => by
        have hNorm : ‖m t ξ * f ξ - m₀ ξ * f ξ‖ ≤ 2 * ‖f ξ‖ := by
          calc
            _ ≤ ‖m t ξ * f ξ‖ + ‖m₀ ξ * f ξ‖ := norm_sub_le _ _
            _ ≤ 1 * ‖f ξ‖ + 1 * ‖f ξ‖ := by
              simp only [norm_mul]
              exact add_le_add (mul_le_mul_of_nonneg_right (hBound t ξ) (norm_nonneg _))
                (mul_le_mul_of_nonneg_right (hBound₀ ξ) (norm_nonneg _))
            _ = _ := by ring
        change ‖(‖m t ξ * f ξ - m₀ ξ * f ξ‖ ^ 2 : ℝ)‖ ≤ _
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (m t ξ * f ξ - m₀ ξ * f ξ), norm_nonneg (f ξ)]))
    · exact hIntegral
    · exact ae_of_all _ (fun ξ => by
        simpa only [F, sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
          (((hLim ξ).mul_const (f ξ)).sub_const (m₀ ξ * f ξ)).norm.pow 2)
  have hSq : Tendsto (fun t => ‖q t - q₀‖ ^ 2) l (𝓝 (0 : ℝ)) :=
    hDCT.congr (fun t => (hEq t).symm)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq_eq_abs, abs_norm] using
    (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto.comp hSq

private theorem tendsto_realLineCauchyHeightSymbol_plus (ξ : ℝ) :
    Tendsto (fun y => realLineCauchyHeightSymbol y ξ) (𝓝[>] (0 : ℝ))
      (𝓝 (realCauchyPlusSymbol ξ)) := by
  have hcont : Continuous (fun y : ℝ => realCauchyPlusSymbol ξ * ↑(Real.exp (-2 * π * y * ξ))) := by
    fun_prop
  have h := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  rw [show realCauchyPlusSymbol ξ * ↑(Real.exp (-2 * π * (0 : ℝ) * ξ)) =
    realCauchyPlusSymbol ξ by simp] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
  exact (ite_eq_left hy).symm

private theorem tendsto_realLineCauchyHeightSymbol_minus (ξ : ℝ) :
    Tendsto (fun y => realLineCauchyHeightSymbol y ξ) (𝓝[<] (0 : ℝ))
      (𝓝 (realCauchyMinusSymbol ξ)) := by
  have hcont : Continuous (fun y : ℝ => realCauchyMinusSymbol ξ * ↑(Real.exp (-2 * π * y * ξ))) := by
    fun_prop
  have h := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝 (0 : ℝ))
  rw [show realCauchyMinusSymbol ξ * ↑(Real.exp (-2 * π * (0 : ℝ) * ξ)) =
    realCauchyMinusSymbol ξ by simp] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with y hy
  exact (ite_eq_right (not_lt_of_ge hy.le)).symm

theorem tendsto_realLineCauchyAtHeight_plus (f : RealLineL2) :
    Tendsto (fun y => realLineCauchyAtHeight y f) (𝓝[>] (0 : ℝ)) (𝓝 (realLineCauchyPlus f)) := by
  have h := tendsto_realLineL2_of_ae_product
    (fun y => coeFn_fourier_realLineCauchyAtHeight y f) (coeFn_fourier_realLineCauchyPlus f)
    measurable_realLineCauchyHeightSymbol measurable_realCauchyPlusSymbol
    norm_realLineCauchyHeightSymbol_le norm_realCauchyPlusSymbol_le
    tendsto_realLineCauchyHeightSymbol_plus
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
    realLineFourier.symm.continuous.continuousAt.tendsto.comp h

theorem tendsto_realLineCauchyAtHeight_minus (f : RealLineL2) :
    Tendsto (fun y => realLineCauchyAtHeight y f) (𝓝[<] (0 : ℝ)) (𝓝 (realLineCauchyMinus f)) := by
  have h := tendsto_realLineL2_of_ae_product
    (fun y => coeFn_fourier_realLineCauchyAtHeight y f) (coeFn_fourier_realLineCauchyMinus f)
    measurable_realLineCauchyHeightSymbol measurable_realCauchyMinusSymbol
    norm_realLineCauchyHeightSymbol_le norm_realCauchyMinusSymbol_le
    tendsto_realLineCauchyHeightSymbol_minus
  simpa only [Function.comp_def, LinearIsometryEquiv.symm_apply_apply] using
    realLineFourier.symm.continuous.continuousAt.tendsto.comp h

section FourierCompatibility

open scoped SchwartzMap RealInnerProductSpace

private theorem integral_mul_fourierInv_swap {g h : ℝ → ℂ}
    (hg : Integrable g) (hh : Integrable h) :
    (∫ x, (𝓕⁻ g) x * h x) = ∫ ξ, g ξ * (𝓕⁻ h) ξ := by
  have hCont : Continuous (fun p : ℝ × ℝ => (-(innerₗ ℝ)) p.1 p.2) := by
    simp only [LinearMap.neg_apply, innerₗ_apply_apply]
    fun_prop
  have hSwap := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (e := Real.fourierChar) (L := -(innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ))
    Real.continuous_fourierChar hCont hg hh
  simp only [VectorFourier.fourierIntegral, LinearMap.neg_apply, LinearMap.flip_apply,
    innerₗ_apply_apply, neg_neg, smul_eq_mul, Real.fourierInv_eq] at hSwap ⊢
  simpa only [real_inner_comm] using hSwap

/-- On (L¹cap L²), the inverse Plancherel transform has the classical inverse
Fourier integral as an almost-everywhere representative. -/
theorem ae_realLineFourierInv_eq_integral (f : RealLineL2)
    (hf : Integrable (f : ℝ → ℂ)) :
    realLineFourier.symm f =ᵐ[volume] 𝓕⁻ (f : ℝ → ℂ) := by
  have hInv : Continuous (𝓕⁻ (f : ℝ → ℂ)) := by
    rw [← Real.Lp.fourierTransformInv_toLp (memLp_one_iff_integrable.mpr hf)]
    exact (Real.Lp.fourierTransformInv _).continuous
  apply ae_eq_of_integral_contDiff_smul_eq
    ((Lp.memLp (realLineFourier.symm f)).locallyIntegrable (by norm_num)) hInv.locallyIntegrable
  intro g hg hs
  have hs' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hs.comp_left rfl
  have hg' : ContDiff ℝ (↑(⊤ : ℕ∞)) (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  let G := hs'.toSchwartzMap hg'
  have hEq : ((realLineFourier.symm f : RealLineL2) : 𝓢'(ℝ, ℂ)) =
      𝓕⁻ (f : 𝓢'(ℝ, ℂ)) :=
    (Lp.fourierInv_toTemperedDistribution_eq f).symm
  have hAt := congrArg (fun q : 𝓢'(ℝ, ℂ) => q G) hEq
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at hAt
  have hPair := integral_mul_fourierInv_swap hf G.integrable
  calc
    _ = ∫ x : ℝ, G x • realLineFourier.symm f x := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        change g x • realLineFourier.symm f x = (g x : ℂ) • realLineFourier.symm f x
        rw [Complex.real_smul, smul_eq_mul])
    _ = ∫ ξ : ℝ, (𝓕⁻ G) ξ • f ξ := hAt
    _ = ∫ ξ : ℝ, f ξ * (𝓕⁻ (G : ℝ → ℂ)) ξ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun ξ => by
        change (𝓕⁻ G) ξ • f ξ = f ξ * (𝓕⁻ (G : ℝ → ℂ)) ξ
        rw [smul_eq_mul, SchwartzMap.fourierInv_coe, mul_comm])
    _ = ∫ x : ℝ, (𝓕⁻ (f : ℝ → ℂ)) x * G x := hPair.symm
    _ = _ := by
      apply integral_congr_ae
      exact ae_of_all _ (fun x => by
        change (𝓕⁻ (f : ℝ → ℂ)) x * (g x : ℂ) = g x • (𝓕⁻ (f : ℝ → ℂ)) x
        rw [Complex.real_smul, mul_comm])

end FourierCompatibility

section PhysicalCauchy

open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace

/-- The normalized Cauchy kernel for the real line oriented to the right. -/
@[expose] def realLineCauchyKernel (z : ℂ) (t : ℝ) : ℂ :=
  (2 * (π : ℂ) * I)⁻¹ / ((t : ℂ) - z)

/-- The Cauchy integral of a square-integrable density on the oriented real line.
The integrand is integrable for every nonreal evaluation point. -/
@[expose] def realLineCauchyIntegral (f : RealLineL2) (z : ℂ) : ℂ :=
  ∫ t : ℝ, realLineCauchyKernel z t * f t

private def cauchyFrequencyFiber (z : ℂ) (ξ : ℝ) : ℂ :=
  realLineCauchyHeightSymbol z.im ξ * Complex.exp ((↑(-2 * π * z.re * ξ) : ℂ) * I)

private def cauchyFrequencyExponent (z : ℂ) (t : ℝ) : ℂ :=
  (2 * (π : ℂ) * I) * ((t : ℂ) - conj z)

private theorem re_cauchyFrequencyExponent (z : ℂ) (t : ℝ) :
    (cauchyFrequencyExponent z t).re = -2 * π * z.im := by
  simp only [cauchyFrequencyExponent, mul_re, mul_im, ofReal_re, ofReal_im, I_re,
    I_im, sub_re, sub_im, conj_re, conj_im]
  norm_num

private theorem cauchyFrequencyFiber_mul_phase (z : ℂ) (t ξ : ℝ) :
    Complex.exp ((↑(2 * π * (ξ * t)) : ℂ) * I) * cauchyFrequencyFiber z ξ =
      if 0 < z.im then
        (Ici (0 : ℝ)).indicator (fun ξ : ℝ => Complex.exp (cauchyFrequencyExponent z t * ξ)) ξ
      else
        (Iio (0 : ℝ)).indicator (fun ξ : ℝ => -Complex.exp (cauchyFrequencyExponent z t * ξ)) ξ := by
  have hExp :
      Complex.exp ((↑(2 * π * (ξ * t)) : ℂ) * I) *
        ((Real.exp (-2 * π * z.im * ξ) : ℂ) *
          Complex.exp ((↑(-2 * π * z.re * ξ) : ℂ) * I)) =
        Complex.exp (cauchyFrequencyExponent z t * ξ) := by
    simp only [Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    have hDecomp : conj z = (z.re : ℂ) + ((-z.im : ℝ) : ℂ) * I := by
      have h := (Complex.re_add_im (conj z)).symm
      rwa [conj_re, conj_im] at h
    rw [cauchyFrequencyExponent, hDecomp]
    simp only [ofReal_mul, ofReal_neg, ofReal_ofNat]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [cauchyFrequencyFiber, realLineCauchyHeightSymbol]
  by_cases hy : 0 < z.im
  · by_cases hξ : 0 ≤ ξ
    · simpa only [hy, ite_true, realCauchyPlusSymbol, hξ, one_mul,
        Set.indicator_of_mem (show ξ ∈ Ici 0 from hξ)] using hExp
    · simp [hy, realCauchyPlusSymbol, hξ]
  · by_cases hξ : ξ < 0
    · simpa only [hy, ite_false, realCauchyMinusSymbol, hξ, ite_true, neg_one_mul,
        neg_mul, mul_neg, one_mul, Set.indicator_of_mem (show ξ ∈ Iio 0 from hξ)] using congrArg Neg.neg hExp
    · simp [hy, realCauchyMinusSymbol, hξ]

private theorem cauchyFrequencyFiber_eq (z : ℂ) (ξ : ℝ) :
    cauchyFrequencyFiber z ξ =
      if 0 < z.im then
        (Ici (0 : ℝ)).indicator (fun ξ : ℝ => Complex.exp (cauchyFrequencyExponent z 0 * ξ)) ξ
      else
        (Iio (0 : ℝ)).indicator (fun ξ : ℝ => -Complex.exp (cauchyFrequencyExponent z 0 * ξ)) ξ := by
  simpa only [mul_zero, ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using
    cauchyFrequencyFiber_mul_phase z 0 ξ

private theorem integrable_cauchyFrequencyFiber {z : ℂ} (hz : z.im ≠ 0) :
    Integrable (cauchyFrequencyFiber z) := by
  change Integrable (fun ξ => cauchyFrequencyFiber z ξ)
  simp_rw [cauchyFrequencyFiber_eq]
  by_cases hy : 0 < z.im
  · simp only [hy, ite_true]
    rw [integrable_indicator_iff measurableSet_Ici]
    apply (integrableOn_exp_mul_complex_Ioi (a := cauchyFrequencyExponent z 0) _ 0).congr_set_ae
      Ioi_ae_eq_Ici.symm
    rw [re_cauchyFrequencyExponent]
    exact mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hy
  · simp only [hy, ite_false]
    rw [integrable_indicator_iff measurableSet_Iio]
    apply (integrableOn_exp_mul_complex_Iic (a := cauchyFrequencyExponent z 0) _ 0).neg.congr_set_ae
      Iio_ae_eq_Iic
    rw [re_cauchyFrequencyExponent]
    exact mul_pos_of_neg_of_neg (by linarith [Real.pi_pos]) (lt_of_le_of_ne (le_of_not_gt hy) hz)

private theorem norm_cauchyFrequencyFiber (z : ℂ) (ξ : ℝ) :
    ‖cauchyFrequencyFiber z ξ‖ = ‖realLineCauchyHeightSymbol z.im ξ‖ := by
  rw [cauchyFrequencyFiber, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem memLp_two_of_integrable_norm_le_one {g : ℝ → ℂ}
    (hg : Integrable g) (hb : ∀ ξ, ‖g ξ‖ ≤ 1) :
    MemLp g 2 volume := by
  refine (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mpr ?_
  refine hg.norm.mono' (hg.aestronglyMeasurable.norm.pow 2) (ae_of_all _ fun ξ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  nlinarith [norm_nonneg (g ξ), mul_nonneg (norm_nonneg (g ξ)) (sub_nonneg.mpr (hb ξ))]

private theorem memLp_cauchyFrequencyFiber {z : ℂ} (hz : z.im ≠ 0) :
    MemLp (cauchyFrequencyFiber z) 2 volume :=
  memLp_two_of_integrable_norm_le_one (integrable_cauchyFrequencyFiber hz) (fun ξ =>
    norm_cauchyFrequencyFiber z ξ ▸ norm_realLineCauchyHeightSymbol_le z.im ξ)

private theorem memLp_realLineCauchyHeightSymbol {y : ℝ} (hy : y ≠ 0) :
    MemLp (realLineCauchyHeightSymbol y) 2 volume := by
  have hZ : (((y : ℂ) * I).im) = y := by simp
  have h := (memLp_cauchyFrequencyFiber (z := (y : ℂ) * I) (by rwa [hZ])).norm
  have hEq : (fun ξ => ‖cauchyFrequencyFiber ((y : ℂ) * I) ξ‖) =
      fun ξ => ‖realLineCauchyHeightSymbol y ξ‖ := by
    ext ξ
    rw [norm_cauchyFrequencyFiber, hZ]
  rw [hEq] at h
  exact (memLp_norm_iff (measurable_realLineCauchyHeightSymbol y).aestronglyMeasurable).mp h

private theorem fourierInv_cauchyFrequencyFiber {z : ℂ} (hz : z.im ≠ 0) (t : ℝ) :
    (𝓕⁻ (cauchyFrequencyFiber z)) t = conj (realLineCauchyKernel z t) := by
  rw [Real.fourierInv_eq']
  simp only [Real.inner_apply, smul_eq_mul]
  simp_rw [cauchyFrequencyFiber_mul_phase]
  have hExp : (∫ ξ : ℝ,
      if 0 < z.im then
        (Ici (0 : ℝ)).indicator (fun ξ : ℝ => Complex.exp (cauchyFrequencyExponent z t * ξ)) ξ
      else
        (Iio (0 : ℝ)).indicator (fun ξ : ℝ => -Complex.exp (cauchyFrequencyExponent z t * ξ)) ξ) =
      -(cauchyFrequencyExponent z t)⁻¹ := by
    by_cases hy : 0 < z.im
    · simp only [hy, ite_true, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
      have hA : (cauchyFrequencyExponent z t).re < 0 := by
        rw [re_cauchyFrequencyExponent]
        exact mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hy
      rw [integral_exp_mul_complex_Ioi hA]
      simp [div_eq_mul_inv]
    · simp only [hy, ite_false, integral_indicator measurableSet_Iio, ← integral_Iic_eq_integral_Iio,
        integral_neg]
      have hA : 0 < (cauchyFrequencyExponent z t).re := by
        rw [re_cauchyFrequencyExponent]
        exact mul_pos_of_neg_of_neg (by linarith [Real.pi_pos]) (lt_of_le_of_ne (le_of_not_gt hy) hz)
      rw [integral_exp_mul_complex_Iic hA]
      simp [div_eq_mul_inv]
  rw [hExp]
  have hTwo : conj (2 : ℂ) = 2 := map_ofNat (starRingEnd ℂ) 2
  simp [realLineCauchyKernel, cauchyFrequencyExponent, div_eq_mul_inv, mul_inv_rev, mul_comm, hTwo]


private theorem realLineCauchyKernel_measurable (z : ℂ) :
    Measurable (realLineCauchyKernel z) :=
  measurable_const.div (Complex.continuous_ofReal.measurable.sub measurable_const)

private theorem ae_inverse_cauchyFrequencyFiber {z : ℂ} (hz : z.im ≠ 0) :
    realLineFourier.symm ((memLp_cauchyFrequencyFiber hz).toLp _) =ᵐ[volume]
      fun t => conj (realLineCauchyKernel z t) := by
  let B := (memLp_cauchyFrequencyFiber hz).toLp (cauchyFrequencyFiber z)
  have hB : (B : ℝ → ℂ) =ᵐ[volume] cauchyFrequencyFiber z :=
    (memLp_cauchyFrequencyFiber hz).coeFn_toLp
  have hInt : Integrable (B : ℝ → ℂ) := (integrable_cauchyFrequencyFiber hz).congr hB.symm
  apply (ae_realLineFourierInv_eq_integral B hInt).trans
  exact ae_of_all _ fun t =>
    (Real.fourierInv_congr_ae hB t).trans (fourierInv_cauchyFrequencyFiber hz t)

theorem memLp_realLineCauchyKernel {z : ℂ} (hz : z.im ≠ 0) :
    MemLp (realLineCauchyKernel z) 2 volume := by
  refine (Lp.memLp (realLineFourier.symm ((memLp_cauchyFrequencyFiber hz).toLp _))).congr_norm
    (realLineCauchyKernel_measurable z).aestronglyMeasurable ?_
  filter_upwards [ae_inverse_cauchyFrequencyFiber hz] with t ht
  simp only [ht, norm_conj]

theorem integrable_realLineCauchyKernel_mul {z : ℂ} (hz : z.im ≠ 0) (f : RealLineL2) :
    Integrable (fun t => realLineCauchyKernel z t * f t) :=
  (memLp_realLineCauchyKernel hz).integrable_mul (Lp.memLp f)

private theorem conj_realLineCauchyHeightSymbol (y ξ : ℝ) :
    conj (realLineCauchyHeightSymbol y ξ) = realLineCauchyHeightSymbol y ξ := by
  by_cases hy : 0 < y
  · by_cases hξ : 0 ≤ ξ <;>
      simp only [realLineCauchyHeightSymbol, realCauchyPlusSymbol, hy, hξ, ite_true, ite_false,
        one_mul, zero_mul, map_zero, conj_ofReal]
  · by_cases hξ : ξ < 0 <;>
      simp only [realLineCauchyHeightSymbol, realCauchyMinusSymbol, hy, hξ, ite_true, ite_false,
        neg_one_mul, zero_mul, map_zero, map_neg, conj_ofReal]

private theorem conj_cauchyFrequencyFiber (z : ℂ) (ξ : ℝ) :
    conj (cauchyFrequencyFiber z ξ) =
      Complex.exp ((↑(2 * π * z.re * ξ) : ℂ) * I) * realLineCauchyHeightSymbol z.im ξ := by
  rw [cauchyFrequencyFiber, map_mul, conj_realLineCauchyHeightSymbol, ← Complex.exp_conj,
    map_mul, conj_ofReal, conj_I]
  rw [mul_comm]
  congr 2
  push_cast
  ring

private theorem realLineCauchyIntegral_eq_frequency {z : ℂ} (hz : z.im ≠ 0) (f : RealLineL2) :
    realLineCauchyIntegral f z =
      ∫ ξ : ℝ, Complex.exp ((↑(2 * π * z.re * ξ) : ℂ) * I) *
        (realLineCauchyHeightSymbol z.im ξ * realLineFourier f ξ) := by
  let B := (memLp_cauchyFrequencyFiber hz).toLp (cauchyFrequencyFiber z)
  have hB : (B : ℝ → ℂ) =ᵐ[volume] cauchyFrequencyFiber z :=
    (memLp_cauchyFrequencyFiber hz).coeFn_toLp
  have hInner := (realLineFourier.inner_map_map (realLineFourier.symm B) f).symm
  rw [LinearIsometryEquiv.apply_symm_apply] at hInner
  simp only [MeasureTheory.L2.inner_def, RCLike.inner_apply'] at hInner
  calc
    _ = ∫ t : ℝ, conj (realLineFourier.symm B t) * f t := by
      apply integral_congr_ae
      filter_upwards [ae_inverse_cauchyFrequencyFiber hz] with t ht
      rw [ht, conj_conj]
    _ = ∫ ξ : ℝ, conj (B ξ) * realLineFourier f ξ := hInner
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hB] with ξ hξ
      rw [hξ, conj_cauchyFrequencyFiber, mul_assoc]

private theorem integrable_fourier_realLineCauchyAtHeight {y : ℝ} (hy : y ≠ 0) (f : RealLineL2) :
    Integrable (realLineFourier (realLineCauchyAtHeight y f) : ℝ → ℂ) :=
  ((memLp_realLineCauchyHeightSymbol hy).integrable_mul (Lp.memLp (realLineFourier f))).congr
    (coeFn_fourier_realLineCauchyAtHeight y f).symm

/-- The Plancherel evaluation at nonzero height is almost everywhere the
literal normalized Cauchy integral. -/
theorem coeFn_realLineCauchyAtHeight_eq_integral {y : ℝ} (hy : y ≠ 0) (f : RealLineL2) :
    (realLineCauchyAtHeight y f : ℝ → ℂ) =ᵐ[volume]
      fun x => realLineCauchyIntegral f ((x : ℂ) + (y : ℂ) * I) := by
  let G := realLineFourier (realLineCauchyAtHeight y f)
  have hInv := ae_realLineFourierInv_eq_integral G (integrable_fourier_realLineCauchyAtHeight hy f)
  have hRep : (G : ℝ → ℂ) =ᵐ[volume] (fun ξ =>
      realLineCauchyHeightSymbol y ξ * realLineFourier f ξ) :=
    coeFn_fourier_realLineCauchyAtHeight y f
  rw [show realLineFourier.symm G = realLineCauchyAtHeight y f from
    realLineFourier.symm_apply_apply _] at hInv
  apply hInv.trans
  refine ae_of_all _ fun x => ?_
  let z := (x : ℂ) + (y : ℂ) * I
  have hRe : z.re = x := by simp [z]
  have hIm : z.im = y := by simp [z]
  change (𝓕⁻ (G : ℝ → ℂ)) x = realLineCauchyIntegral f z
  rw [realLineCauchyIntegral_eq_frequency (hIm.symm ▸ hy), hRe, hIm,
    Real.fourierInv_congr_ae hRep, Real.fourierInv_eq']
  simp only [Real.inner_apply, smul_eq_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun ξ => by simp only [mul_comm ξ x, mul_assoc]

private theorem hasDerivAt_cauchyIntegral_of_ae_separation {μ : Measure ℝ}
    {f : ℝ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hSep : ∀ᵐ t : ℝ ∂μ, 2 * r ≤ ‖(t : ℂ) - z‖)
    (hf : AEStronglyMeasurable f μ)
    (hF_int : Integrable (fun t => realLineCauchyKernel z t * f t) μ) :
    HasDerivAt (fun w => ∫ t : ℝ, realLineCauchyKernel w t * f t ∂μ)
      (∫ t : ℝ, ((2 * (π : ℂ) * I)⁻¹ / ((t : ℂ) - z) ^ 2) * f t ∂μ) z := by
  let c : ℂ := (2 * (π : ℂ) * I)⁻¹
  let F : ℂ → ℝ → ℂ := fun w t => realLineCauchyKernel w t * f t
  let F' : ℂ → ℝ → ℂ := fun w t => (c / ((t : ℂ) - w) ^ 2) * f t
  let B : ℝ → ℝ := fun t => (2 / r) * ‖F z t‖
  have hBounds (t : ℝ) (ht : 2 * r ≤ ‖(t : ℂ) - z‖) (w : ℂ) (hw : w ∈ Metric.ball z r) :
      r < ‖(t : ℂ) - w‖ ∧ ‖(t : ℂ) - z‖ ≤ 2 * ‖(t : ℂ) - w‖ := by
    have hwz : ‖w - z‖ < r := by rwa [Metric.mem_ball, dist_eq_norm] at hw
    have hTri : ‖(t : ℂ) - z‖ ≤ ‖(t : ℂ) - w‖ + ‖w - z‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le ((t : ℂ) - w) (w - z)
    constructor <;> linarith
  have hMem : Metric.ball z r ∈ 𝓝 z := Metric.ball_mem_nhds _ hr
  have hF_meas : ∀ᶠ w in 𝓝 z, AEStronglyMeasurable (F w) μ :=
    Eventually.of_forall fun w => (realLineCauchyKernel_measurable w).aestronglyMeasurable.mul hf
  have hF'_meas : AEStronglyMeasurable (F' z) μ :=
    (measurable_const.div ((Complex.continuous_ofReal.measurable.sub measurable_const).pow_const
      2)).aestronglyMeasurable.mul hf
  have h_bound : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball z r, ‖F' w t‖ ≤ B t := by
    filter_upwards [hSep] with t ht
    intro w hw
    obtain ⟨hw₁, hw₂⟩ := hBounds t ht w hw
    have hW : 0 < ‖(t : ℂ) - w‖ := hr.trans hw₁
    have hZ : 0 < ‖(t : ℂ) - z‖ := hr.trans ((hBounds t ht z (Metric.mem_ball_self hr)).1)
    have hRatio : 1 / ‖(t : ℂ) - w‖ ^ 2 ≤ (2 / r) / ‖(t : ℂ) - z‖ := by
      apply (div_le_div_iff₀ (pow_pos hW 2) hZ).2
      rw [one_mul, div_mul_eq_mul_div, le_div_iff₀ hr, pow_two]
      exact (mul_le_mul_of_nonneg_right hw₂ hr.le).trans
        (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hw₁.le (by positivity))
    have hMul := mul_le_mul_of_nonneg_left hRatio (mul_nonneg (norm_nonneg c) (norm_nonneg (f t)))
    simp only [F', B, F, realLineCauchyKernel, norm_mul, norm_div, norm_pow]
    convert hMul using 1 <;> simp only [c, div_eq_mul_inv] <;> ring
  have hB : Integrable B μ := hF_int.norm.const_mul _
  have h_diff : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball z r, HasDerivAt (F · t) (F' w t) w := by
    filter_upwards [hSep] with t ht
    intro w hw
    have hW : (t : ℂ) - w ≠ 0 := norm_pos_iff.mp (hr.trans (hBounds t ht w hw).1)
    have hD := ((hasDerivAt_const w (t : ℂ)).sub (hasDerivAt_id w)).inv hW
    have hD' := (hD.const_mul c).mul_const (f t)
    simpa [F, F', realLineCauchyKernel, c, div_eq_mul_inv] using hD'
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hMem hF_meas hF_int hF'_meas h_bound hB h_diff).2

/-- Differentiation of the literal Cauchy integral away from the supporting line. -/
theorem hasDerivAt_realLineCauchyIntegral {z : ℂ} (hz : z.im ≠ 0) (f : RealLineL2) :
    HasDerivAt (realLineCauchyIntegral f)
      (∫ t : ℝ, ((2 * (π : ℂ) * I)⁻¹ / ((t : ℂ) - z) ^ 2) * f t) z := by
  refine hasDerivAt_cauchyIntegral_of_ae_separation (r := |z.im| / 2) (half_pos (abs_pos.mpr hz))
    (ae_of_all _ fun t => ?_) (Lp.aestronglyMeasurable f) (integrable_realLineCauchyKernel_mul hz f)
  simpa only [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num), sub_im, ofReal_im, zero_sub, abs_neg]
    using Complex.abs_im_le_norm ((t : ℂ) - z)

theorem analyticOnNhd_realLineCauchyIntegral (f : RealLineL2) :
    AnalyticOnNhd ℂ (realLineCauchyIntegral f) {z | z.im ≠ 0} := by
  apply (Complex.analyticOnNhd_iff_differentiableOn
    (Complex.continuous_im.isOpen_preimage _ isClosed_singleton.isOpen_compl)).2
  intro z hz
  exact (hasDerivAt_realLineCauchyIntegral hz f).differentiableAt.differentiableWithinAt

end PhysicalCauchy

section OrientedRay

/-- Signed transverse displacement in the coordinate `z / direction`.
Positive heights always approach from the left of the oriented ray. -/
@[expose] def rayCauchyTransverseHeight (outward : Bool) (y : ℝ) : ℝ :=
  if outward then y else -y

/-- Cauchy integral on a ray directed along `direction` in the outward parametrization.
The sign accounts for the selected orientation. -/
@[expose] def sameRayCauchyIntegral (outward : Bool) (direction : ℂ) (f : RealLineL2)
    (z : ℂ) : ℂ :=
  (if outward then 1 else -1) * realLineCauchyIntegral (realRaySupport f) (z / direction)

theorem sameRayCauchyIntegral_eq_integral (outward : Bool) {direction : ℂ}
    (hd : direction ≠ 0) (f : RealLineL2) (z : ℂ) :
    sameRayCauchyIntegral outward direction f z =
      (if outward then 1 else -1) *
        ∫ t : ℝ in Ioi 0, (((2 * (π : ℂ) * I)⁻¹ * direction) / (direction * (t : ℂ) - z)) * f t := by
  rw [sameRayCauchyIntegral, realLineCauchyIntegral, ← integral_indicator measurableSet_Ioi]
  congr 1
  apply integral_congr_ae
  filter_upwards [coeFn_realRaySupport f] with t ht
  have hDen : (t : ℂ) - z / direction = (direction * (t : ℂ) - z) / direction := by
    field_simp
  simp only [ht, realLineCauchyKernel, hDen, div_div_eq_mul_div, Set.indicator, Set.mem_Ioi]
  split_ifs <;> simp

private theorem analyticAt_complexDiv_const (d z : ℂ) : AnalyticAt ℂ (fun w : ℂ => w / d) z := by
  let A := (ContinuousLinearMap.id ℂ ℂ).smulRight d⁻¹
  have hA : (A : ℂ → ℂ) = fun w : ℂ => w / d := by
    funext w
    simp [A, div_eq_mul_inv, smul_eq_mul]
  exact hA ▸ A.analyticAt z

theorem analyticOnNhd_sameRayCauchyIntegral_off_line
    (outward : Bool) (direction : ℂ) (f : RealLineL2) :
    AnalyticOnNhd ℂ (sameRayCauchyIntegral outward direction f)
      {z | (z / direction).im ≠ 0} := by
  intro z hz
  have h := analyticOnNhd_realLineCauchyIntegral (realRaySupport f) (z / direction) hz
  exact (analyticAt_const (v := (if outward then 1 else -1 : ℂ))).mul
    (h.comp (f := fun w : ℂ => w / direction) (x := z) (analyticAt_complexDiv_const direction z))

/-- The oriented ray Cauchy evaluation at a transverse height, compressed to
the positive radial coordinate and zero outside it. -/
def sameRayCauchyAtHeight (outward : Bool) (y : ℝ) : RealLineL2 →L[ℂ] RealLineL2 :=
  realRaySupport.comp
    ((if outward then realLineCauchyAtHeight y else -realLineCauchyAtHeight (-y)).comp realRaySupport)

theorem norm_sameRayCauchyAtHeight_le (outward : Bool) (y : ℝ) :
    ‖sameRayCauchyAtHeight outward y‖ ≤ 1 := by
  apply norm_realRayCompression_le
  cases outward
  · simpa using norm_realLineCauchyAtHeight_le (-y)
  · simpa using norm_realLineCauchyAtHeight_le y

private theorem tendsto_neg_nhdsWithin_zero_right :
    Tendsto (fun y : ℝ => -y) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun y : ℝ => -y) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℝ))) :=
      continuous_neg.continuousAt
    simpa only [neg_zero] using h.mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with y hy
    exact neg_lt_zero.mpr hy

private theorem tendsto_neg_nhdsWithin_zero_left :
    Tendsto (fun y : ℝ => -y) (𝓝[<] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h : Tendsto (fun y : ℝ => -y) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℝ))) :=
      continuous_neg.continuousAt
    simpa only [neg_zero] using h.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (0 : ℝ) ≤ 𝓝 0)
  · filter_upwards [self_mem_nhdsWithin (s := Iio (0 : ℝ))] with y hy
    exact neg_pos.mpr hy

theorem tendsto_sameRayCauchyAtHeight_plus (outward : Bool) (f : RealLineL2) :
    Tendsto (fun y => sameRayCauchyAtHeight outward y f) (𝓝[>] (0 : ℝ))
      (𝓝 (sameRayCauchyPlus outward f)) := by
  cases outward
  · simpa only [sameRayCauchyAtHeight, sameRayCauchyPlus, Bool.false_eq_true, ite_false,
      ContinuousLinearMap.comp_apply, neg_apply, Function.comp_def] using
      realRaySupport.continuous.continuousAt.tendsto.comp
        (((tendsto_realLineCauchyAtHeight_minus (realRaySupport f)).comp
          tendsto_neg_nhdsWithin_zero_right).neg)
  · simpa only [sameRayCauchyAtHeight, sameRayCauchyPlus, ite_true,
      ContinuousLinearMap.comp_apply, Function.comp_def] using
      realRaySupport.continuous.continuousAt.tendsto.comp
        (tendsto_realLineCauchyAtHeight_plus (realRaySupport f))

theorem tendsto_sameRayCauchyAtHeight_minus (outward : Bool) (f : RealLineL2) :
    Tendsto (fun y => sameRayCauchyAtHeight outward y f) (𝓝[<] (0 : ℝ))
      (𝓝 (sameRayCauchyMinus outward f)) := by
  cases outward
  · simpa only [sameRayCauchyAtHeight, sameRayCauchyMinus, Bool.false_eq_true, ite_false,
      ContinuousLinearMap.comp_apply, neg_apply, Function.comp_def] using
      realRaySupport.continuous.continuousAt.tendsto.comp
        (((tendsto_realLineCauchyAtHeight_plus (realRaySupport f)).comp
          tendsto_neg_nhdsWithin_zero_left).neg)
  · simpa only [sameRayCauchyAtHeight, sameRayCauchyMinus, ite_true,
      ContinuousLinearMap.comp_apply, Function.comp_def] using
      realRaySupport.continuous.continuousAt.tendsto.comp
        (tendsto_realLineCauchyAtHeight_minus (realRaySupport f))

theorem coeFn_sameRayCauchyAtHeight_eq_integral (outward : Bool) {direction : ℂ}
    (hd : direction ≠ 0) {y : ℝ} (hy : y ≠ 0) (f : RealLineL2) :
    (sameRayCauchyAtHeight outward y f : ℝ → ℂ) =ᵐ[volume]
      fun x => if 0 < x then sameRayCauchyIntegral outward direction f
        (direction * ((x : ℂ) + (rayCauchyTransverseHeight outward y : ℂ) * I)) else 0 := by
  have hCancel (w : ℂ) : direction * w / direction = w := by
    rw [mul_comm, mul_div_cancel_right₀ _ hd]
  cases outward
  · let g := realLineCauchyAtHeight (-y) (realRaySupport f)
    filter_upwards [coeFn_realRaySupport (-g), Lp.coeFn_neg g,
      coeFn_realLineCauchyAtHeight_eq_integral (neg_ne_zero.mpr hy) (realRaySupport f)] with x hP hN hG
    change realRaySupport (-g) x = _
    change g x = _ at hG
    rw [hP, hN]
    split_ifs <;> simp [sameRayCauchyIntegral, rayCauchyTransverseHeight, hCancel, hG]
  · let g := realLineCauchyAtHeight y (realRaySupport f)
    filter_upwards [coeFn_realRaySupport g,
      coeFn_realLineCauchyAtHeight_eq_integral hy (realRaySupport f)] with x hP hG
    change realRaySupport g x = _
    change g x = _ at hG
    rw [hP]
    split_ifs <;> simp [sameRayCauchyIntegral, rayCauchyTransverseHeight, hCancel, hG]

end OrientedRay

section RestrictedRay

/-- Scalar L² on the positive radial coordinate, with arc-length for unit ray directions. -/
abbrev PositiveRayL2 := Lp ℂ 2 ((volume : Measure ℝ).restrict (Ioi 0))

private theorem memLp_zeroExtendPositiveRay (f : PositiveRayL2) :
    MemLp ((Ioi (0 : ℝ)).indicator (f : ℝ → ℂ)) 2 volume :=
  (memLp_indicator_iff_restrict measurableSet_Ioi.nullMeasurableSet).2 (Lp.memLp f)

/-- Zero extension from the positive radial coordinate to the whole real line. -/
def zeroExtendPositiveRay : PositiveRayL2 →ₗᵢ[ℂ] RealLineL2 where
  toFun f := (memLp_zeroExtendPositiveRay f).toLp _
  map_add' f g := by
    apply Lp.ext
    have hAdd := (ae_restrict_iff' measurableSet_Ioi).mp (Lp.coeFn_add f g)
    filter_upwards [hAdd, (memLp_zeroExtendPositiveRay (f + g)).coeFn_toLp,
      (memLp_zeroExtendPositiveRay f).coeFn_toLp, (memLp_zeroExtendPositiveRay g).coeFn_toLp,
      Lp.coeFn_add ((memLp_zeroExtendPositiveRay f).toLp _)
        ((memLp_zeroExtendPositiveRay g).toLp _)] with t hA hFG hF hG hS
    rw [hFG, hS, Pi.add_apply, hF, hG]
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simpa only [Set.indicator_of_mem ht, Pi.add_apply] using hA ht
    · simp [ht]
  map_smul' c f := by
    apply Lp.ext
    have hSmul := (ae_restrict_iff' measurableSet_Ioi).mp (Lp.coeFn_smul c f)
    filter_upwards [hSmul, (memLp_zeroExtendPositiveRay (c • f)).coeFn_toLp,
      (memLp_zeroExtendPositiveRay f).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_zeroExtendPositiveRay f).toLp _)] with t hSM hCF hF hS
    rw [hCF]
    simp only [RingHom.id_apply, hS, Pi.smul_apply, hF]
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · simp [ht, hSM ht]
    · simp [ht]
  norm_map' f := by
    change ‖(memLp_zeroExtendPositiveRay f).toLp _‖ = ‖f‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioi.nullMeasurableSet,
      Lp.norm_def]

theorem coeFn_zeroExtendPositiveRay (f : PositiveRayL2) :
    (zeroExtendPositiveRay f : ℝ → ℂ) =ᵐ[volume] (Ioi (0 : ℝ)).indicator (f : ℝ → ℂ) :=
  (memLp_zeroExtendPositiveRay f).coeFn_toLp

/-- Restriction from the full real line to the positive radial coordinate. -/
def restrictPositiveRay : RealLineL2 →L[ℂ] PositiveRayL2 :=
  LpToLpRestrictCLM ℝ ℂ ℂ volume 2 (Ioi 0)

theorem coeFn_restrictPositiveRay (g : RealLineL2) :
    (restrictPositiveRay g : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] (g : ℝ → ℂ) :=
  LpToLpRestrictCLM_coeFn ℂ (Ioi 0) g

theorem norm_restrictPositiveRay_le : ‖restrictPositiveRay‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g => ?_
  rw [one_mul, Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae (coeFn_restrictPositiveRay g)]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) (eLpNorm_mono_measure _ Measure.restrict_le_self)

private theorem restrictPositiveRay_realRaySupport_zeroExtendPositiveRay (f : PositiveRayL2) :
    restrictPositiveRay (realRaySupport (zeroExtendPositiveRay f)) = f := by
  apply Lp.ext
  filter_upwards [coeFn_restrictPositiveRay (realRaySupport (zeroExtendPositiveRay f)),
    ae_restrict_of_ae (coeFn_realRaySupport (zeroExtendPositiveRay f)),
    ae_restrict_of_ae (coeFn_zeroExtendPositiveRay f), ae_restrict_mem measurableSet_Ioi]
    with t hR hP hE ht
  simp only [hR, hP, hE, ite_eq_left (show 0 < t from ht), Set.indicator_of_mem ht]

/-- The positive boundary Cauchy operator on L² of the physical ray. -/
def positiveRayCauchyPlus (outward : Bool) : PositiveRayL2 →L[ℂ] PositiveRayL2 :=
  restrictPositiveRay.comp ((sameRayCauchyPlus outward).comp zeroExtendPositiveRay.toContinuousLinearMap)

/-- The negative boundary Cauchy operator on L² of the physical ray. -/
def positiveRayCauchyMinus (outward : Bool) : PositiveRayL2 →L[ℂ] PositiveRayL2 :=
  restrictPositiveRay.comp ((sameRayCauchyMinus outward).comp zeroExtendPositiveRay.toContinuousLinearMap)

/-- Restrict the normalized physical oriented-ray Cauchy integral at signed height. -/
def positiveRayCauchyAtHeight (outward : Bool) (y : ℝ) : PositiveRayL2 →L[ℂ] PositiveRayL2 :=
  restrictPositiveRay.comp ((sameRayCauchyAtHeight outward y).comp zeroExtendPositiveRay.toContinuousLinearMap)

private theorem norm_comp_restrictPositiveRay_le (A : RealLineL2 →L[ℂ] RealLineL2) (hA : ‖A‖ ≤ 1) :
    ‖restrictPositiveRay.comp (A.comp zeroExtendPositiveRay.toContinuousLinearMap)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, one_mul]
  calc
    _ ≤ ‖restrictPositiveRay‖ * ‖A (zeroExtendPositiveRay f)‖ :=
      restrictPositiveRay.le_opNorm _
    _ ≤ 1 * ‖A (zeroExtendPositiveRay f)‖ :=
      mul_le_mul_of_nonneg_right norm_restrictPositiveRay_le (norm_nonneg _)
    _ = ‖A (zeroExtendPositiveRay f)‖ := one_mul _
    _ ≤ ‖A‖ * ‖zeroExtendPositiveRay f‖ := A.le_opNorm _
    _ ≤ ‖f‖ := by simpa only [zeroExtendPositiveRay.norm_map, one_mul] using
      mul_le_mul_of_nonneg_right hA (norm_nonneg f)

theorem norm_positiveRayCauchyPlus_le (outward : Bool) : ‖positiveRayCauchyPlus outward‖ ≤ 1 :=
  norm_comp_restrictPositiveRay_le _ (norm_sameRayCauchyPlus_le outward)

theorem norm_positiveRayCauchyMinus_le (outward : Bool) : ‖positiveRayCauchyMinus outward‖ ≤ 1 :=
  norm_comp_restrictPositiveRay_le _ (norm_sameRayCauchyMinus_le outward)

theorem norm_positiveRayCauchyAtHeight_le (outward : Bool) (y : ℝ) :
    ‖positiveRayCauchyAtHeight outward y‖ ≤ 1 :=
  norm_comp_restrictPositiveRay_le _ (norm_sameRayCauchyAtHeight_le outward y)

theorem positiveRayCauchyPlus_sub_positiveRayCauchyMinus (outward : Bool) :
    positiveRayCauchyPlus outward - positiveRayCauchyMinus outward =
      ContinuousLinearMap.id ℂ PositiveRayL2 := by
  ext1 f
  have h := DFunLike.congr_fun (sameRayCauchyPlus_sub_sameRayCauchyMinus outward)
    (zeroExtendPositiveRay f)
  simp only [sub_apply] at h
  simp only [sub_apply, positiveRayCauchyPlus, positiveRayCauchyMinus,
    ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    ← map_sub, h, restrictPositiveRay_realRaySupport_zeroExtendPositiveRay,
    ContinuousLinearMap.id_apply]

theorem tendsto_positiveRayCauchyAtHeight_plus (outward : Bool) (f : PositiveRayL2) :
    Tendsto (fun y => positiveRayCauchyAtHeight outward y f) (𝓝[>] (0 : ℝ))
      (𝓝 (positiveRayCauchyPlus outward f)) :=
  restrictPositiveRay.continuous.continuousAt.tendsto.comp
    (tendsto_sameRayCauchyAtHeight_plus outward (zeroExtendPositiveRay f))

theorem tendsto_positiveRayCauchyAtHeight_minus (outward : Bool) (f : PositiveRayL2) :
    Tendsto (fun y => positiveRayCauchyAtHeight outward y f) (𝓝[<] (0 : ℝ))
      (𝓝 (positiveRayCauchyMinus outward f)) :=
  restrictPositiveRay.continuous.continuousAt.tendsto.comp
    (tendsto_sameRayCauchyAtHeight_minus outward (zeroExtendPositiveRay f))

/-- The physical Cauchy integral over the selected oriented ray in the
parametrization `t ↦ direction * t`, with `t > 0`. -/
@[expose] def positiveRayCauchyIntegral (outward : Bool) (direction : ℂ) (f : PositiveRayL2)
    (z : ℂ) : ℂ :=
  (if outward then 1 else -1) *
    ∫ t : ℝ in Ioi 0, (((2 * (π : ℂ) * I)⁻¹ * direction) / (direction * (t : ℂ) - z)) * f t

theorem sameRayCauchyIntegral_zeroExtendPositiveRay (outward : Bool) {direction : ℂ}
    (hd : direction ≠ 0) (f : PositiveRayL2) (z : ℂ) :
    sameRayCauchyIntegral outward direction (zeroExtendPositiveRay f) z =
      positiveRayCauchyIntegral outward direction f z := by
  rw [sameRayCauchyIntegral_eq_integral outward hd, positiveRayCauchyIntegral]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (coeFn_zeroExtendPositiveRay f), ae_restrict_mem measurableSet_Ioi]
    with t ht hP
  rw [ht, Set.indicator_of_mem hP]

theorem coeFn_positiveRayCauchyAtHeight_eq_integral (outward : Bool) {direction : ℂ}
    (hd : direction ≠ 0) {y : ℝ} (hy : y ≠ 0) (f : PositiveRayL2) :
    (positiveRayCauchyAtHeight outward y f : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      fun x => positiveRayCauchyIntegral outward direction f
        (direction * ((x : ℂ) + (rayCauchyTransverseHeight outward y : ℂ) * I)) := by
  filter_upwards [coeFn_restrictPositiveRay (sameRayCauchyAtHeight outward y (zeroExtendPositiveRay f)),
    ae_restrict_of_ae (coeFn_sameRayCauchyAtHeight_eq_integral outward hd hy (zeroExtendPositiveRay f)),
    ae_restrict_mem measurableSet_Ioi] with x hR hC hx
  change restrictPositiveRay (sameRayCauchyAtHeight outward y (zeroExtendPositiveRay f)) x = _
  rw [hR, hC, ite_eq_left (show 0 < x from hx), sameRayCauchyIntegral_zeroExtendPositiveRay outward hd]


private theorem memLp_positiveRayCauchyKernel {z : ℂ} (hz : z.im ≠ 0 ∨ z.re < 0) :
    MemLp (realLineCauchyKernel z) 2 (volume.restrict (Ioi 0)) := by
  rcases hz with hz | hz
  · exact (memLp_realLineCauchyKernel hz).restrict _
  let w := (z.re : ℂ) * I
  have hw : w.im ≠ 0 := by simpa [w] using hz.ne
  refine ((memLp_realLineCauchyKernel hw).restrict (Ioi 0)).mono
    (realLineCauchyKernel_measurable z).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  change 0 < t at ht
  have hCmp : ‖(t : ℂ) - w‖ ≤ ‖(t : ℂ) - z‖ := by
    calc
      _ ≤ ‖(t : ℂ)‖ + ‖w‖ := norm_sub_le _ _
      _ = t - z.re := by
        simp [w, Real.norm_eq_abs, abs_of_pos ht, abs_of_neg hz, sub_eq_add_neg]
      _ = |((t : ℂ) - z).re| := by
        rw [Complex.sub_re, Complex.ofReal_re, abs_of_pos (sub_pos.mpr (hz.trans ht))]
      _ ≤ _ := Complex.abs_re_le_norm _
  have hwPos : 0 < ‖(t : ℂ) - w‖ := by
    apply (abs_pos.mpr hw).trans_le
    simpa only [sub_im, ofReal_im, zero_sub, abs_neg] using Complex.abs_im_le_norm ((t : ℂ) - w)
  simp only [realLineCauchyKernel, norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hwPos hCmp

private theorem hasDerivAt_positiveRayCauchyCoordinate {z : ℂ} (hz : z.im ≠ 0 ∨ z.re < 0)
    (f : PositiveRayL2) :
    HasDerivAt (fun w => ∫ t : ℝ in Ioi 0, realLineCauchyKernel w t * f t)
      (∫ t : ℝ in Ioi 0, ((2 * (π : ℂ) * I)⁻¹ / ((t : ℂ) - z) ^ 2) * f t) z := by
  have hF := (memLp_positiveRayCauchyKernel hz).integrable_mul (Lp.memLp f)
  rcases hz with hz | hz
  · refine hasDerivAt_cauchyIntegral_of_ae_separation (r := |z.im| / 2) (half_pos (abs_pos.mpr hz))
      (ae_of_all _ fun t => ?_) (Lp.aestronglyMeasurable f) hF
    simpa only [mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num), sub_im, ofReal_im, zero_sub, abs_neg]
      using Complex.abs_im_le_norm ((t : ℂ) - z)
  · refine hasDerivAt_cauchyIntegral_of_ae_separation (r := -z.re / 2) (half_pos (neg_pos.mpr hz))
      ?_ (Lp.aestronglyMeasurable f) hF
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    change 0 < t at ht
    have h := Complex.abs_re_le_norm ((t : ℂ) - z)
    rw [sub_re, ofReal_re, abs_of_pos (sub_pos.mpr (hz.trans ht))] at h
    linarith

private theorem analyticOnNhd_positiveRayCauchyCoordinate (f : PositiveRayL2) :
    AnalyticOnNhd ℂ (fun w => ∫ t : ℝ in Ioi 0, realLineCauchyKernel w t * f t)
      {z | z.im ≠ 0 ∨ z.re < 0} := by
  have ho : IsOpen {z : ℂ | z.im ≠ 0 ∨ z.re < 0} :=
    (Complex.continuous_im.isOpen_preimage _ isClosed_singleton.isOpen_compl).union
      (isOpen_lt Complex.continuous_re continuous_const)
  apply (Complex.analyticOnNhd_iff_differentiableOn ho).2
  intro z hz
  exact (hasDerivAt_positiveRayCauchyCoordinate hz f).differentiableAt.differentiableWithinAt

private theorem positiveRayCauchyIntegral_eq_coordinate (outward : Bool) {d : ℂ}
    (hd : d ≠ 0) (f : PositiveRayL2) (z : ℂ) :
    positiveRayCauchyIntegral outward d f z =
      (if outward then 1 else -1) * ∫ t : ℝ in Ioi 0, realLineCauchyKernel (z / d) t * f t := by
  rw [← sameRayCauchyIntegral_zeroExtendPositiveRay outward hd, sameRayCauchyIntegral,
    realLineCauchyIntegral, ← integral_indicator measurableSet_Ioi]
  congr 1
  apply integral_congr_ae
  filter_upwards [coeFn_realRaySupport (zeroExtendPositiveRay f), coeFn_zeroExtendPositiveRay f]
    with t hP hE
  by_cases ht : t ∈ Ioi (0 : ℝ)
  · simp only [hP, hE, ite_eq_left (show 0 < t from ht), Set.indicator_of_mem ht]
  · simp only [hP, ite_eq_right (show ¬ 0 < t from ht), mul_zero, Set.indicator_of_notMem ht]

private theorem off_positiveRay_coordinate {d z : ℂ} (hd : d ≠ 0)
    (hz : z ∉ Set.range (fun t : Ici (0 : ℝ) => d * (t.1 : ℂ))) :
    (z / d).im ≠ 0 ∨ (z / d).re < 0 := by
  by_contra! h
  apply hz
  have he : ((z / d).re : ℂ) = z / d := by
    simpa only [h.1, ofReal_zero, zero_mul, add_zero] using Complex.re_add_im (z / d)
  refine ⟨⟨(z / d).re, h.2⟩, ?_⟩
  change d * ((z / d).re : ℂ) = z
  rw [he, mul_comm, div_mul_cancel₀ _ hd]

/-- The physical Cauchy integral is holomorphic on the complement of the
closed oriented ray, including the opposite half of the supporting line. -/
theorem analyticOnNhd_positiveRayCauchyIntegral (outward : Bool) {d : ℂ} (hd : d ≠ 0)
    (f : PositiveRayL2) :
    AnalyticOnNhd ℂ (positiveRayCauchyIntegral outward d f)
      (Set.range (fun t : Ici (0 : ℝ) => d * (t.1 : ℂ)))ᶜ := by
  intro z hz
  rw [show positiveRayCauchyIntegral outward d f =
    (fun w => (if outward then 1 else -1) * ∫ t : ℝ in Ioi 0, realLineCauchyKernel (w / d) t * f t)
    from funext (positiveRayCauchyIntegral_eq_coordinate outward hd f)]
  have h := analyticOnNhd_positiveRayCauchyCoordinate f (z / d) (off_positiveRay_coordinate hd hz)
  exact (analyticAt_const (v := (if outward then 1 else -1 : ℂ))).mul
    (h.comp (f := fun w : ℂ => w / d) (x := z) (analyticAt_complexDiv_const d z))


theorem integrable_positiveRayCauchyIntegrand {d z : ℂ} (hd : d ≠ 0)
    (hz : z ∉ Set.range (fun t : Ici (0 : ℝ) => d * (t.1 : ℂ))) (f : PositiveRayL2) :
    Integrable (fun t : ℝ => (((2 * (π : ℂ) * I)⁻¹ * d) / (d * (t : ℂ) - z)) * f t)
      (volume.restrict (Ioi 0)) := by
  have h := (memLp_positiveRayCauchyKernel (off_positiveRay_coordinate hd hz)).integrable_mul (Lp.memLp f)
  apply h.congr
  apply ae_of_all
  intro t
  have hDen : (t : ℂ) - z / d = (d * (t : ℂ) - z) / d := by field_simp
  simp only [Pi.mul_apply, realLineCauchyKernel, hDen, div_div_eq_mul_div]

end RestrictedRay

section MatrixRay

/-- Matrix-valued ray data, with the maximum of the entrywise L² norms. -/
abbrev MatrixPositiveRayL2 (ι : Type*) := ι → ι → PositiveRayL2

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private def matrixPositiveRayMap (A : PositiveRayL2 →L[ℂ] PositiveRayL2) :
    MatrixPositiveRayL2 ι →L[ℂ] MatrixPositiveRayL2 ι :=
  ContinuousLinearMap.piMap fun _i => ContinuousLinearMap.piMap fun _j => A

omit [Fintype ι] in
private theorem matrixPositiveRayMap_apply (A : PositiveRayL2 →L[ℂ] PositiveRayL2)
    (f : MatrixPositiveRayL2 ι) (i j : ι) :
    matrixPositiveRayMap A f i j = A (f i j) := rfl

private theorem norm_matrixPositiveRayMap_le (A : PositiveRayL2 →L[ℂ] PositiveRayL2) :
    ‖(matrixPositiveRayMap A : MatrixPositiveRayL2 ι →L[ℂ] MatrixPositiveRayL2 ι)‖ ≤ ‖A‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  change ‖A (f i j)‖ ≤ _
  exact A.le_opNorm_of_le ((norm_le_pi_norm (f i) j).trans (norm_le_pi_norm f i))

/-- The positive boundary operator applied to each matrix entry. -/
def matrixPositiveRayCauchyPlus (ι : Type*) [Fintype ι] (outward : Bool) :
    MatrixPositiveRayL2 ι →L[ℂ] MatrixPositiveRayL2 ι := matrixPositiveRayMap (positiveRayCauchyPlus outward)

/-- The negative boundary operator applied to each matrix entry. -/
def matrixPositiveRayCauchyMinus (ι : Type*) [Fintype ι] (outward : Bool) :
    MatrixPositiveRayL2 ι →L[ℂ] MatrixPositiveRayL2 ι := matrixPositiveRayMap (positiveRayCauchyMinus outward)

/-- The at-height evaluation of the ray Cauchy integral applied to each matrix entry. -/
def matrixPositiveRayCauchyAtHeight (ι : Type*) [Fintype ι] (outward : Bool) (y : ℝ) :
    MatrixPositiveRayL2 ι →L[ℂ] MatrixPositiveRayL2 ι :=
  matrixPositiveRayMap (positiveRayCauchyAtHeight outward y)

theorem matrixPositiveRayCauchyPlus_apply (outward : Bool) (f : MatrixPositiveRayL2 ι) (i j : ι) :
    matrixPositiveRayCauchyPlus ι outward f i j = positiveRayCauchyPlus outward (f i j) := by
  exact matrixPositiveRayMap_apply _ _ _ _

theorem matrixPositiveRayCauchyMinus_apply (outward : Bool) (f : MatrixPositiveRayL2 ι) (i j : ι) :
    matrixPositiveRayCauchyMinus ι outward f i j = positiveRayCauchyMinus outward (f i j) := by
  exact matrixPositiveRayMap_apply _ _ _ _

theorem matrixPositiveRayCauchyAtHeight_apply (outward : Bool) (y : ℝ)
    (f : MatrixPositiveRayL2 ι) (i j : ι) :
    matrixPositiveRayCauchyAtHeight ι outward y f i j = positiveRayCauchyAtHeight outward y (f i j) := by
  exact matrixPositiveRayMap_apply _ _ _ _

theorem norm_matrixPositiveRayCauchyPlus_le (outward : Bool) :
    ‖matrixPositiveRayCauchyPlus ι outward‖ ≤ 1 :=
  (norm_matrixPositiveRayMap_le _).trans (norm_positiveRayCauchyPlus_le outward)

theorem norm_matrixPositiveRayCauchyMinus_le (outward : Bool) :
    ‖matrixPositiveRayCauchyMinus ι outward‖ ≤ 1 :=
  (norm_matrixPositiveRayMap_le _).trans (norm_positiveRayCauchyMinus_le outward)

theorem norm_matrixPositiveRayCauchyAtHeight_le (outward : Bool) (y : ℝ) :
    ‖matrixPositiveRayCauchyAtHeight ι outward y‖ ≤ 1 :=
  (norm_matrixPositiveRayMap_le _).trans (norm_positiveRayCauchyAtHeight_le outward y)

theorem matrixPositiveRayCauchyPlus_sub_matrixPositiveRayCauchyMinus (outward : Bool) :
    matrixPositiveRayCauchyPlus ι outward - matrixPositiveRayCauchyMinus ι outward =
      ContinuousLinearMap.id ℂ (MatrixPositiveRayL2 ι) := by
  ext1 f
  funext i j
  simpa only [sub_apply, Pi.sub_apply, ContinuousLinearMap.id_apply,
    matrixPositiveRayCauchyPlus_apply, matrixPositiveRayCauchyMinus_apply] using
    DFunLike.congr_fun (positiveRayCauchyPlus_sub_positiveRayCauchyMinus outward) (f i j)

theorem tendsto_matrixPositiveRayCauchyAtHeight_plus (outward : Bool) (f : MatrixPositiveRayL2 ι) :
    Tendsto (fun y => matrixPositiveRayCauchyAtHeight ι outward y f) (𝓝[>] (0 : ℝ))
      (𝓝 (matrixPositiveRayCauchyPlus ι outward f)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact tendsto_pi_nhds.mpr fun j => by
    simpa only [matrixPositiveRayCauchyAtHeight_apply, matrixPositiveRayCauchyPlus_apply] using
      tendsto_positiveRayCauchyAtHeight_plus outward (f i j)

theorem tendsto_matrixPositiveRayCauchyAtHeight_minus (outward : Bool) (f : MatrixPositiveRayL2 ι) :
    Tendsto (fun y => matrixPositiveRayCauchyAtHeight ι outward y f) (𝓝[<] (0 : ℝ))
      (𝓝 (matrixPositiveRayCauchyMinus ι outward f)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  exact tendsto_pi_nhds.mpr fun j => by
    simpa only [matrixPositiveRayCauchyAtHeight_apply, matrixPositiveRayCauchyMinus_apply] using
      tendsto_positiveRayCauchyAtHeight_minus outward (f i j)

end MatrixRay

end

end PainleveOrthogonalSymplectic

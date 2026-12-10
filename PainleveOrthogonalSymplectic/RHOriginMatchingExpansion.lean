module

public import PainleveOrthogonalSymplectic.RHOriginMassExpansion
public import PainleveOrthogonalSymplectic.RHLaxOriginTime
public import PainleveOrthogonalSymplectic.RHMatchingCircle
import all PainleveOrthogonalSymplectic.RHOriginParameter
import all PainleveOrthogonalSymplectic.RHMatchingTimeCoefficient
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! An exact integration formula for the upper entry of the matching core.
The scalar mass difference supplies its first terms. Time integration of
that difference yields an error uniform on fixed matching circles. -/

open Filter MeasureTheory Metric Set
open scoped Interval Matrix Matrix.Norms.Operator Topology

open private rhOriginPositiveDensity_antitone rhOriginPositiveDensity_nonneg
  rhOriginTimeDensityDifference exists_integral_rhOriginTimeDensityDifference_le_rate
  from PainleveOrthogonalSymplectic.RHOriginParameter
open private norm_rhMatrix_le_two_entryBound from PainleveOrthogonalSymplectic.RHMatchingTimeCoefficient

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The normalized scalar coefficient multiplying the origin mass difference. -/
def rhOriginMatchingMassScale (z : ℂ) : ℂ :=
  (-(Complex.exp (-z) / (2 * (Real.pi : ℂ) * Complex.I))) / z

def rhOriginMassDifference (a x : ℝ) : ℝ := rhOriginMass a x - rhOriginMass a 0

def rhOriginMatchingUpperEntry (a x : ℝ) (z : ℂ) : ℂ :=
  rhOriginCauchy a x z * Complex.exp (-(x : ℂ) / z) -
    rhOriginCauchy a 0 z * Complex.exp ((x : ℂ) / z)

theorem continuousOn_rhOriginCauchy_time_nonneg {a : ℝ} (ha : -1 < a)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    ContinuousOn (fun x => rhOriginCauchy a x z) (Ici 0) := by
  simp_rw [rhOriginCauchy_eq_positiveIntegral]
  apply continuousOn_const.mul
  unfold rhOriginPositiveIntegral
  apply continuousOn_of_dominated (bound := fun v : ℝ =>
    ‖(rhOriginPositiveDensity a 0 v : ℂ) / ((v : ℂ) + z)‖)
  · intro x hx
    exact (Complex.continuous_ofReal.measurable.comp (measurable_rhOriginPositiveDensity a x)).div
      (Complex.continuous_ofReal.measurable.add_const z) |>.aestronglyMeasurable
  · intro x hx
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    simp only [norm_div, Complex.norm_real]
    rw [Real.norm_of_nonneg (rhOriginPositiveDensity_nonneg a x hv.le),
      Real.norm_of_nonneg (rhOriginPositiveDensity_nonneg a 0 hv.le)]
    exact div_le_div_of_nonneg_right (rhOriginPositiveDensity_antitone a hv hx) (norm_nonneg _)
  · exact (integrableOn_rhOriginPositiveCauchy ha le_rfl hz).norm
  · apply ae_of_all
    intro v
    unfold rhOriginPositiveDensity
    exact ((Complex.continuous_ofReal.comp (show Continuous
      (fun x : ℝ => v ^ a * Real.exp (-v - 2 * x / v)) by fun_prop)).div_const _).continuousOn

/-- At zero spectral coordinate the upper Cauchy factor is the shifted
origin mass with the original normalization of (30). -/
theorem rhOriginCauchy_at_zero_eq_mass (a x : ℝ) :
    rhOriginCauchy a x 0 = -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * (rhOriginMass (a - 1) x : ℂ) := by
  rw [rhOriginCauchy_eq_positiveIntegral, neg_zero, Complex.exp_zero]
  congr 1
  unfold rhOriginPositiveIntegral rhOriginMass
  rw [← integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v hv
  have hv₀ : 0 < v := hv
  simp only [add_zero, rhOriginPositiveDensity, Real.rpow_sub hv₀ a 1, Real.rpow_one,
    Complex.ofReal_mul, Complex.ofReal_div]
  ring

private theorem hasDerivAt_rhOriginMatchingExp (k : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (k * (y : ℂ))) (k * Complex.exp (k * (x : ℂ))) x := by
  have h : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa only [id_eq, Complex.ofReal_one] using (hasDerivAt_id x).ofReal_comp
  simpa only [mul_one, mul_comm] using (h.const_mul k).cexp

/-- Exact time representation of the upper matching entry for each slit
spectral point. The integrand uses the continuous mass difference at zero. -/
theorem rhOriginMatchingUpperEntry_eq_massIntegral {a x : ℝ} (ha : -1 < a) (hx : 0 < x)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    rhOriginMatchingUpperEntry a x z =
      Complex.exp (-(x : ℂ) / z) * (rhOriginMatchingMassScale z * (rhOriginMassDifference a x : ℂ)) +
      Complex.exp ((x : ℂ) / z) * ((2 / z) * rhOriginMatchingMassScale z) *
        (∫ y in (0 : ℝ)..x, Complex.exp (-(2 / z) * (y : ℂ)) * (rhOriginMassDifference a y : ℂ)) := by
  let c := rhOriginMatchingMassScale z
  let k : ℂ := -(2 / z)
  let p (y : ℝ) := Complex.exp (k * (y : ℂ))
  let m (y : ℝ) := (rhOriginMassDifference a y : ℂ)
  let q (y : ℝ) := rhOriginCauchy a y z
  let H (y : ℝ) := q y * p y - c * (p y * m y)
  have hz₀ := Complex.slitPlane_ne_zero hz
  have hp (y : ℝ) : HasDerivAt p (k * p y) y := hasDerivAt_rhOriginMatchingExp k y
  have hm (y : ℝ) (hy : 0 < y) :
      HasDerivAt m ((-2 : ℂ) * (rhOriginMass (a - 1) y : ℂ)) y := by
    simpa only [m, rhOriginMassDifference, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat] using
      (((hasDerivAt_rhOriginMass a hy).sub_const (rhOriginMass a 0)).ofReal_comp)
  have hq (y : ℝ) (hy : 0 < y) : HasDerivAt q
      ((2 / z) * q y + c * ((-2 : ℂ) * (rhOriginMass (a - 1) y : ℂ))) y := by
    have h := hasDerivAt_rhOriginCauchy_shift a hy hz
    convert h using 1
    rw [show rhOriginCauchy (a - 1) y z =
        (Complex.exp (-z) * rhOriginCauchy a y 0 - rhOriginCauchy a y z) / z by
      apply (eq_div_iff hz₀).2
      linear_combination rhOriginCauchy_add_mul_shift a hy hz]
    rw [rhOriginCauchy_at_zero_eq_mass a y]
    dsimp only [q, c, rhOriginMatchingMassScale]
    ring
  have hHd (y : ℝ) (hy : 0 < y) : HasDerivAt H (((2 / z) * c) * (p y * m y)) y := by
    convert ((hq y hy).mul (hp y)).sub (((hp y).mul (hm y hy)).const_mul c) using 1
    dsimp only [k]
    ring
  have hCq : ContinuousOn q (Ici 0) := continuousOn_rhOriginCauchy_time_nonneg ha hz
  have hCp : Continuous p := Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)
  have hCm : ContinuousOn m (Ici 0) := Complex.continuous_ofReal.comp_continuousOn
    ((continuousOn_rhOriginMass_nonneg ha).sub continuousOn_const)
  have hCH : ContinuousOn H (Ici 0) :=
    (hCq.mul hCp.continuousOn).sub (continuousOn_const.mul (hCp.continuousOn.mul hCm))
  have hCI : ContinuousOn (fun y => p y * m y) (Icc 0 x) :=
    (hCp.continuousOn.mul hCm).mono Icc_subset_Ici_self
  have hI : IntervalIntegrable (fun y => ((2 / z) * c) * (p y * m y)) volume 0 x :=
    (hCI.intervalIntegrable_of_Icc hx.le).const_mul ((2 / z) * c)
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.le
    (hCH.mono Icc_subset_Ici_self) (fun y hy => hHd y hy.1) hI
  have hH₀ : H 0 = q 0 := by simp [H, p, m, rhOriginMassDifference]
  have hEq' : q x * p x - q 0 = c * (p x * m x) + ((2 / z) * c) * (∫ y in (0 : ℝ)..x, p y * m y) := by
    rw [intervalIntegral.integral_const_mul, hH₀] at hEq
    dsimp only [H] at hEq
    linear_combination -hEq
  let E := Complex.exp ((x : ℂ) / z)
  have hpE : p x * E = Complex.exp (-(x : ℂ) / z) := by
    dsimp only [p, E, k]
    rw [← Complex.exp_add]
    congr 1
    ring
  have h := congrArg (fun u : ℂ => u * E) hEq'
  simp only [sub_mul, add_mul, mul_assoc] at h
  rw [hpE] at h
  change _ = Complex.exp (-(x : ℂ) / z) * (c * m x) + E * ((2 / z) * c) * (∫ y in (0 : ℝ)..x, p y * m y)
  unfold rhOriginMatchingUpperEntry
  linear_combination h + (c * m x) * hpE

private theorem rhOriginMass_antitoneOn {a : ℝ} (ha : -1 < a) : AntitoneOn (rhOriginMass a) (Ici 0) := by
  intro y hy x hx hyx
  exact setIntegral_mono_on (integrableOn_rhOriginPositiveDensity ha hx)
    (integrableOn_rhOriginPositiveDensity ha hy) measurableSet_Ioi
    (fun v hv => rhOriginPositiveDensity_antitone a hv hyx)

private theorem abs_rhOriginMassDifference_le {a x y : ℝ} (ha : -1 < a) (hy : 0 ≤ y) (hyx : y ≤ x) :
    |rhOriginMassDifference a y| ≤ |rhOriginMassDifference a x| := by
  have hmono := rhOriginMass_antitoneOn ha
  have hxy : 0 ≤ x := hy.trans hyx
  have h₁ := hmono (show (0 : ℝ) ∈ Ici 0 by simp) (show y ∈ Ici 0 from hy) hy
  have h₂ := hmono (show (0 : ℝ) ∈ Ici 0 by simp) (show x ∈ Ici 0 from hxy) hxy
  rw [rhOriginMassDifference, rhOriginMassDifference, abs_of_nonpos (sub_nonpos.mpr h₁),
    abs_of_nonpos (sub_nonpos.mpr h₂)]
  linarith only [hmono (show y ∈ Ici 0 from hy) (show x ∈ Ici 0 from hxy) hyx]

private theorem norm_complex_exp_le_three {w : ℂ} (hw : ‖w‖ ≤ 1) : ‖Complex.exp w‖ ≤ 3 := by
  calc
    _ = ‖Complex.exp w - 1 + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖Complex.exp w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ 3 := by rw [norm_one]; linarith [Complex.norm_exp_sub_one_le hw]

private theorem exists_norm_rhOriginMatchingMassScale_le {R : ℝ} (hR : 0 < R) :
    ∃ C > (0 : ℝ), ∀ z ∈ sphere (0 : ℂ) R, ‖rhOriginMatchingMassScale z‖ ≤ C := by
  have hNum : Continuous fun z : ℂ => -(Complex.exp (-z) / (2 * (Real.pi : ℂ) * Complex.I)) := by
    fun_prop
  have hC : ContinuousOn rhOriginMatchingMassScale (sphere (0 : ℂ) R) := by
    apply hNum.continuousOn.div continuousOn_id
    intro z hz h
    have hnorm := mem_sphere_zero_iff_norm.mp hz
    rw [id_eq] at h
    exact hR.ne' (hnorm.symm.trans (by rw [h, norm_zero]))
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) R).bddAbove_image hC.norm
  refine ⟨max B 1, zero_lt_one.trans_le (le_max_right _ _), fun z hz => ?_⟩
  exact (hB ⟨z, hz, rfl⟩).trans (le_max_left _ _)

private theorem norm_matchingUpperEntry_sub_massTerm {a x R B : ℝ} (ha : -1 < a) (hR : 0 < R)
    (hx : 0 < x) (hxR : 2 * x ≤ R) {z : ℂ} (hz : z ∈ Complex.slitPlane)
    (hzR : ‖z‖ = R) (hB : 0 ≤ B) (hScale : ‖rhOriginMatchingMassScale z‖ ≤ B) :
    ‖rhOriginMatchingUpperEntry a x z - rhOriginMatchingMassScale z * (rhOriginMassDifference a x : ℂ)‖ ≤
      (20 * B / R) * (x * |rhOriginMassDifference a x|) := by
  let c := rhOriginMatchingMassScale z
  let d (y : ℝ) := (rhOriginMassDifference a y : ℂ)
  let w := (x : ℂ) / z
  let p (y : ℝ) := Complex.exp (-(2 / z) * (y : ℂ))
  let I := ∫ y in (0 : ℝ)..x, p y * d y
  have hInv : 0 ≤ 1 / R := one_div_nonneg.mpr hR.le
  have hw : ‖w‖ = x / R := by
    rw [show w = (x : ℂ) / z from rfl, norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, hzR]
  have hxR' : x ≤ R := by linarith
  have hw₁ : ‖w‖ ≤ 1 := hw.trans_le ((div_le_one₀ hR).mpr hxR')
  have hm : 0 ≤ |rhOriginMassDifference a x| := abs_nonneg _
  have hI : ‖I‖ ≤ (3 * |rhOriginMassDifference a x|) * x := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun y => p y * d y)
      (C := 3 * |rhOriginMassDifference a x|) (a := 0) (b := x) ?_
    · simpa only [I, sub_zero, abs_of_nonneg hx.le] using h
    · intro y hy
      rw [uIoc_of_le hx.le] at hy
      have hyR : 2 * y ≤ R := by linarith [hy.2]
      have hp : ‖-(2 / z) * (y : ℂ)‖ ≤ 1 := by
        rw [norm_mul, norm_neg, norm_div, Complex.norm_ofNat, hzR, Complex.norm_real,
          Real.norm_of_nonneg hy.1.le]
        rw [div_mul_eq_mul_div]
        exact (div_le_one₀ hR).mpr hyR
      rw [norm_mul, show ‖d y‖ = |rhOriginMassDifference a y| from Complex.norm_real _]
      exact mul_le_mul (norm_complex_exp_le_three hp) (abs_rhOriginMassDifference_le ha hy.1.le hy.2)
        (abs_nonneg _) (by norm_num)
  have hEn : ‖Complex.exp (-w) - 1‖ ≤ 2 * (x / R) := by
    have h := Complex.norm_exp_sub_one_le (show ‖-w‖ ≤ 1 from by rwa [norm_neg])
    simpa only [norm_neg, hw] using h
  have hH : ‖(2 / z) * c‖ ≤ (2 / R) * B := by
    rw [norm_mul, norm_div, Complex.norm_ofNat, hzR]
    exact mul_le_mul_of_nonneg_left hScale (div_nonneg zero_le_two hR.le)
  have heq : rhOriginMatchingUpperEntry a x z - c * d x =
      (Complex.exp (-w) - 1) * (c * d x) + Complex.exp w * ((2 / z) * c) * I := by
    rw [rhOriginMatchingUpperEntry_eq_massIntegral ha hx hz]
    dsimp only [w, c, d, I, p]
    simp only [neg_div]
    ring
  rw [heq]
  calc
    _ ≤ ‖(Complex.exp (-w) - 1) * (c * d x)‖ + ‖Complex.exp w * ((2 / z) * c) * I‖ := norm_add_le _ _
    _ ≤ (2 * (x / R)) * (B * |rhOriginMassDifference a x|) +
        (3 * ((2 / R) * B)) * ((3 * |rhOriginMassDifference a x|) * x) := by
      simp only [norm_mul, show ‖d x‖ = |rhOriginMassDifference a x| from Complex.norm_real _]
      rw [← norm_mul (2 / z) c]
      apply add_le_add
      · exact mul_le_mul hEn (mul_le_mul_of_nonneg_right hScale hm) (mul_nonneg (norm_nonneg _) hm)
          (mul_nonneg zero_le_two (div_nonneg hx.le hR.le))
      · exact mul_le_mul (mul_le_mul (norm_complex_exp_le_three hw₁) hH (norm_nonneg _) (by norm_num))
          hI (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- First matching approximation for the core, using a real approximation
`d` to the actual difference of origin masses. -/
def rhOriginMatchingCoreApprox (x d : ℝ) (z : ℂ) : RHMatrix :=
  !![1 + (x : ℂ) / z, rhOriginMatchingMassScale z * (d : ℂ); 0, 1 - (x : ℂ) / z]

/-- The remainder on a fixed circle is uniform in angle. In addition to the
quadratic diagonal error, the upper entry gains a factor of `x` on the
actual mass difference. Any scalar expansion can be substituted for `d`. -/
theorem exists_norm_rhOriginMatchingCore_sub_approx_le_on_circle {a R : ℝ}
    (ha : -1 < a) (hR : 0 < R) :
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), 2 * x ≤ R → ∀ z ∈ sphere (0 : ℂ) R,
      z ∈ Complex.slitPlane → ∀ d : ℝ,
        ‖rhMatchingCore (rhOriginCauchy a 0 z) (rhOriginCauchy a x z) ((x : ℂ) / z) -
          rhOriginMatchingCoreApprox x d z‖ ≤
          C * (x ^ 2 + x * |rhOriginMassDifference a x| + |rhOriginMassDifference a x - d|) := by
  obtain ⟨B, hB, hScale⟩ := exists_norm_rhOriginMatchingMassScale_le hR
  let K := 1 / R ^ 2 + 20 * B / R + B
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨2 * K, by positivity, fun x hx hxR z hz hslit d => ?_⟩
  let w := (x : ℂ) / z
  let c := rhOriginMatchingMassScale z
  let E := x ^ 2 + x * |rhOriginMassDifference a x| + |rhOriginMassDifference a x - d|
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hzR := mem_sphere_zero_iff_norm.mp hz
  have hw : ‖w‖ = x / R := by
    rw [show w = (x : ℂ) / z from rfl, norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le, hzR]
  have hw₁ : ‖w‖ ≤ 1 := hw.trans_le ((div_le_one₀ hR).mpr (by linarith))
  have hw2 : ‖w‖ ^ 2 = (1 / R ^ 2) * x ^ 2 := by rw [hw]; ring
  have hDiag : (1 / R ^ 2) * x ^ 2 ≤ K * E := by
    have h₀ : 0 ≤ 1 / R ^ 2 := by positivity
    have hle : 1 / R ^ 2 ≤ K := by
      dsimp only [K]
      linarith [show 0 ≤ 20 * B / R by positivity, hB.le]
    have hxE : x ^ 2 ≤ E := by
      dsimp only [E]
      linarith [mul_nonneg hx.le (abs_nonneg (rhOriginMassDifference a x)),
        abs_nonneg (rhOriginMassDifference a x - d)]
    exact mul_le_mul hle hxE (sq_nonneg _) hK.le
  have hUpper : ‖rhOriginMatchingUpperEntry a x z - c * (d : ℂ)‖ ≤ K * E := by
    have hu := norm_matchingUpperEntry_sub_massTerm ha hR hx hxR hslit hzR hB.le (hScale z hz)
    have hDiff : ‖c * (rhOriginMassDifference a x : ℂ) - c * (d : ℂ)‖ ≤ B * |rhOriginMassDifference a x - d| := by
      rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hScale z hz) (abs_nonneg _)
    calc
      _ ≤ ‖rhOriginMatchingUpperEntry a x z - c * (rhOriginMassDifference a x : ℂ)‖ +
          ‖c * (rhOriginMassDifference a x : ℂ) - c * (d : ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (20 * B / R) * (x * |rhOriginMassDifference a x|) + B * |rhOriginMassDifference a x - d| :=
        add_le_add hu hDiff
      _ ≤ _ := by
        have hc : 0 ≤ 20 * B / R := by positivity
        have hl : x * |rhOriginMassDifference a x| ≤ E := by
          dsimp only [E]
          linarith [sq_nonneg x, abs_nonneg (rhOriginMassDifference a x - d)]
        have hr : |rhOriginMassDifference a x - d| ≤ E := by
          dsimp only [E]
          linarith [sq_nonneg x, mul_nonneg hx.le (abs_nonneg (rhOriginMassDifference a x))]
        have hs := add_le_add (mul_le_mul_of_nonneg_left hl hc) (mul_le_mul_of_nonneg_left hr hB.le)
        exact hs.trans (by
          rw [← add_mul]
          apply mul_le_mul_of_nonneg_right _ hE
          dsimp only [K]
          linarith [show 0 ≤ 1 / R ^ 2 by positivity])
  have hMatrix := norm_rhMatrix_le_two_entryBound (B := K * E) (mul_nonneg hK.le hE)
    (A := rhMatchingCore (rhOriginCauchy a 0 z) (rhOriginCauchy a x z) w - rhOriginMatchingCoreApprox x d z)
  apply (hMatrix ?_).trans_eq (by ring)
  intro i j
  fin_cases i <;> fin_cases j
  · change ‖Complex.exp w - (1 + w)‖ ≤ _
    rw [sub_add_eq_sub_sub]
    exact (Complex.norm_exp_sub_one_sub_id_le hw₁).trans (hw2.trans_le hDiag)
  · change ‖rhOriginCauchy a x z * Complex.exp (-w) - rhOriginCauchy a 0 z * Complex.exp w -
      c * (d : ℂ)‖ ≤ _
    simpa only [rhOriginMatchingUpperEntry, neg_div, w] using hUpper
  · change ‖(0 : ℂ) - 0‖ ≤ _
    simpa only [sub_self, norm_zero] using mul_nonneg hK.le hE
  · change ‖Complex.exp (-w) - (1 - w)‖ ≤ _
    rw [sub_eq_add_neg 1 w, sub_add_eq_sub_sub]
    have h := Complex.norm_exp_sub_one_sub_id_le (x := -w) (by rwa [norm_neg])
    rw [norm_neg] at h
    exact h.trans (hw2.trans_le hDiag)

/-- The fixed-circle estimate for the actual local model quotient. Taking
`d` from a scalar origin-mass expansion inserts its fractional or logarithmic
terms in the correct conjugated upper entry. -/
theorem exists_norm_rhLocalTheta_sub_originMassApprox_le_on_circle {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hA : ContinuousOn A (sphere 0 R)) :
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), 2 * x ≤ R → ∀ z ∈ sphere (0 : ℂ) R,
      z ∈ Complex.slitPlane → ∀ d : ℝ,
        ‖rhQuotient (rhLocalTheta A a x z) (rhLocalTheta A a 0 z) -
          A z * rhOriginMatchingCoreApprox x d z * (A z).adjugate‖ ≤
          C * (x ^ 2 + x * |rhOriginMassDifference a x| + |rhOriginMassDifference a x - d|) := by
  obtain ⟨C, hC, hCore⟩ := exists_norm_rhOriginMatchingCore_sub_approx_le_on_circle ha hR
  have hAdj : ContinuousOn (fun z => (A z).adjugate) (sphere 0 R) :=
    continuous_id.matrix_adjugate.comp_continuousOn hA
  have hCompact := isCompact_sphere (0 : ℂ) R
  obtain ⟨L, hL⟩ := hCompact.bddAbove_image hA.norm
  obtain ⟨U, hU⟩ := hCompact.bddAbove_image hAdj.norm
  let L₀ := max L 1
  let U₀ := max U 1
  have hL₀ : 0 < L₀ := zero_lt_one.trans_le (le_max_right _ _)
  have hU₀ : 0 < U₀ := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨L₀ * C * U₀, by positivity, fun x hx hxR z hz hslit d => ?_⟩
  rw [rhLocalTheta_jump_eq_conj a x (Complex.slitPlane_ne_zero hslit), ← sub_mul, ← mul_sub]
  let M := rhMatchingCore (rhOriginCauchy a 0 z) (rhOriginCauchy a x z) ((x : ℂ) / z) -
    rhOriginMatchingCoreApprox x d z
  let E := x ^ 2 + x * |rhOriginMassDifference a x| + |rhOriginMassDifference a x - d|
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hLA : ‖A z‖ ≤ L₀ := (hL ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  have hUA : ‖(A z).adjugate‖ ≤ U₀ := (hU ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  change ‖A z * M * (A z).adjugate‖ ≤ _
  calc
    _ ≤ (‖A z‖ * ‖M‖) * ‖(A z).adjugate‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (L₀ * (C * E)) * U₀ :=
      mul_le_mul (mul_le_mul hLA (hCore x hx hxR z hz hslit d) (norm_nonneg _) hL₀.le) hUA
        (norm_nonneg _) (mul_nonneg hL₀.le (mul_nonneg hC.le hE))
    _ = _ := by change _ = (L₀ * C * U₀) * E; ring

private theorem abs_rhOriginMassDifference_eq_density_difference {a x : ℝ} (ha : -1 < a)
    (hx : 0 ≤ x) : |rhOriginMassDifference a x| =
      ∫ v : ℝ in Ioi 0, rhOriginTimeDensityDifference a x v := by
  have hMono := rhOriginMass_antitoneOn ha (show (0 : ℝ) ∈ Ici 0 by simp)
    (show x ∈ Ici 0 from hx) hx
  rw [rhOriginMassDifference, abs_of_nonpos (sub_nonpos.mpr hMono), neg_sub, rhOriginMass, rhOriginMass]
  change _ = ∫ v : ℝ in Ioi 0, rhOriginPositiveDensity a 0 v - rhOriginPositiveDensity a x v
  rw [integral_sub (integrableOn_rhOriginPositiveDensity ha le_rfl) (integrableOn_rhOriginPositiveDensity ha hx)]

/-- The two nonconstant mass terms used in the matching matrix for negative
shape. The first term is the fractional power at the hard edge. -/
def rhOriginNegativeShapeMassDifferenceApprox (a x : ℝ) : ℝ :=
  (2 * x) ^ (a + 1) * Real.Gamma (-a - 1) - (2 * x) * (Real.Gamma (a + 1) / a)

/-- The fractional-power and linear terms of the actual local matching
quotient for negative shape. The order of the remainder is uniform up to
both sides of the slit on the fixed circle. -/
theorem exists_norm_rhLocalTheta_negativeShape_expansion_le {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (ha₀ : a < 0) (hR : 0 < R) (hA : ContinuousOn A (sphere 0 R)) :
    ∃ C > (0 : ℝ), ∀ x ∈ Ioc 0 1, 2 * x ≤ R → ∀ z ∈ sphere (0 : ℂ) R,
      z ∈ Complex.slitPlane →
        ‖rhQuotient (rhLocalTheta A a x z) (rhLocalTheta A a 0 z) -
          A z * rhOriginMatchingCoreApprox x (rhOriginNegativeShapeMassDifferenceApprox a x) z *
            (A z).adjugate‖ ≤ C * (x ^ 2 + x ^ (a + 2)) := by
  obtain ⟨C, hC, hCore⟩ := exists_norm_rhLocalTheta_sub_originMassApprox_le_on_circle ha hR hA
  obtain ⟨B, hB, hRate⟩ := exists_integral_rhOriginTimeDensityDifference_le_rate ha
  let K := (1 / (a + 1) + 1 / (-a)) * (2 : ℝ) ^ (a + 2)
  have ha₁ : 0 < a + 1 := by linarith
  have ha₂ : 0 < -a := neg_pos.mpr ha₀
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨C * (1 + B + K), by positivity, fun x hx hxR z hz hslit => ?_⟩
  let d := rhOriginNegativeShapeMassDifferenceApprox a x
  have hD : |rhOriginMassDifference a x| ≤ B * x ^ (a + 1) := by
    rw [abs_rhOriginMassDifference_eq_density_difference ha hx.1.le]
    simpa only [ite_eq_right ha₀.ne, min_eq_right (show a + 1 ≤ 1 by linarith)] using hRate x hx
  have hAbs : |rhOriginMassDifference a x - d| ≤ K * x ^ (a + 2) := by
    have h := abs_rhOriginMass_sub_negativeShapeLeading_le ha ha₀ hx.1
    change |rhOriginMass a x - (Real.Gamma (a + 1) + (2 * x) ^ (a + 1) * Real.Gamma (-a - 1) -
      (2 * x) * (Real.Gamma (a + 1) / a))| ≤ _ at h
    have hKpow : (1 / (a + 1) + 1 / (-a)) * (2 * x) ^ (a + 2) = K * x ^ (a + 2) := by
      rw [Real.mul_rpow zero_le_two hx.1.le, ← mul_assoc]
    rw [hKpow] at h
    rw [rhOriginMassDifference, rhOriginMass_zero ha]
    have he : rhOriginMass a x - Real.Gamma (a + 1) - d =
        rhOriginMass a x - (Real.Gamma (a + 1) + (2 * x) ^ (a + 1) * Real.Gamma (-a - 1) -
          (2 * x) * (Real.Gamma (a + 1) / a)) := by
      dsimp only [d, rhOriginNegativeShapeMassDifferenceApprox]
      ring
    rwa [he]
  have hPow : x * x ^ (a + 1) = x ^ (a + 2) := by
    calc
      _ = x ^ (a + 1) * x := mul_comm _ _
      _ = x ^ ((a + 1) + 1) := (Real.rpow_add_one hx.1.ne' (a + 1)).symm
      _ = _ := by rw [show (a + 1) + 1 = a + 2 by ring]
  have hRpow : 0 ≤ x ^ (a + 2) := Real.rpow_nonneg hx.1.le _
  calc
    _ ≤ C * (x ^ 2 + x * |rhOriginMassDifference a x| + |rhOriginMassDifference a x - d|) :=
      hCore x hx.1 hxR z hz hslit d
    _ ≤ C * (x ^ 2 + B * x ^ (a + 2) + K * x ^ (a + 2)) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      have hD' := mul_le_mul_of_nonneg_left hD hx.1.le
      rw [show x * (B * x ^ (a + 1)) = B * x ^ (a + 2) by rw [← hPow]; ring] at hD'
      exact add_le_add (add_le_add_right hD' _) hAbs
    _ ≤ _ := by
      have h := mul_nonneg (add_nonneg hB.le hK) (sq_nonneg x)
      have hh := mul_nonneg hC.le h
      have hhh := mul_nonneg hC.le hRpow
      linarith only [hh, hhh]

private theorem abs_rhOriginMassDifference_zero_le {x : ℝ} (hx : 0 < x) (hx₁ : 2 * x ≤ 1) :
    |rhOriginMassDifference 0 x| ≤
      (9 + 2 * |2 * Real.eulerMascheroniConstant - 1|) * (x * (1 + |Real.log (2 * x)|)) := by
  have hΓ : rhOriginMass 0 0 = 1 := by simpa only [zero_add, Real.Gamma_one] using rhOriginMass_zero (a := 0) (by norm_num)
  let L := |Real.log (2 * x)|
  let γ := 2 * Real.eulerMascheroniConstant - 1
  have hx₀ : x ≤ 1 := by linarith
  have hLog : 0 ≤ L := abs_nonneg _
  have hApprox : |rhOriginZeroMassApprox x - 1| ≤ (2 + 2 * |γ|) * (x * (1 + L)) := by
    rw [show rhOriginZeroMassApprox x - 1 = 2 * x * (Real.log (2 * x) + γ) by
      dsimp only [rhOriginZeroMassApprox, γ]; ring, abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hx.le)]
    have h := mul_le_mul_of_nonneg_left (abs_add_le (Real.log (2 * x)) γ) (mul_nonneg zero_le_two hx.le)
    have h' : 0 ≤ x * |γ| * L := by positivity
    have h'' : 0 ≤ x := hx.le
    dsimp only [L] at h' ⊢
    linarith only [h, h', h'']
  have hBound : |rhOriginMass 0 x - rhOriginZeroMassApprox x| ≤ 7 * (x * (1 + L)) := by
    apply (abs_rhOriginMass_zeroShape_sub_approx_le hx hx₁).trans
    have hlog := Real.log_nonpos (mul_nonneg zero_le_two hx.le) hx₁
    rw [show L = -Real.log (2 * x) from abs_of_nonpos hlog]
    have hSquare : x ^ 2 ≤ x := by nlinarith [mul_nonneg hx.le (sub_nonneg.mpr hx₀)]
    have h' := mul_le_mul_of_nonneg_right hSquare (by linarith [hlog] : 0 ≤ 7 - 2 * Real.log (2 * x))
    have h'' := mul_nonpos_of_nonneg_of_nonpos hx.le hlog
    linarith only [h', h'']
  rw [rhOriginMassDifference, hΓ]
  exact (norm_sub_le_norm_sub_add_norm_sub (rhOriginMass 0 x) (rhOriginZeroMassApprox x) 1).trans
    (by rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith only [hBound, hApprox])

/-- The exact logarithmic matching term of shape zero and its fixed-circle
error, with the same Euler–Mascheroni constant as the scalar mass. -/
theorem exists_norm_rhLocalTheta_zeroShape_expansion_le {R : ℝ} {A : ℂ → RHMatrix}
    (hR : 0 < R) (hA : ContinuousOn A (sphere 0 R)) :
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), 2 * x ≤ min R 1 → ∀ z ∈ sphere (0 : ℂ) R,
      z ∈ Complex.slitPlane →
        ‖rhQuotient (rhLocalTheta A 0 x z) (rhLocalTheta A 0 0 z) -
          A z * rhOriginMatchingCoreApprox x (rhOriginZeroMassApprox x - 1) z * (A z).adjugate‖ ≤
            C * (x ^ 2 * (1 + |Real.log (2 * x)|)) := by
  obtain ⟨C, hC, hCore⟩ := exists_norm_rhLocalTheta_sub_originMassApprox_le_on_circle
    (a := 0) (by norm_num) hR hA
  let B := 9 + 2 * |2 * Real.eulerMascheroniConstant - 1|
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨C * (1 + B + 7), by positivity, fun x hx hxR z hz hslit => ?_⟩
  have hx₁ : 2 * x ≤ 1 := hxR.trans (min_le_right _ _)
  let L := 1 + |Real.log (2 * x)|
  let d := rhOriginZeroMassApprox x - 1
  have hΓ : rhOriginMass 0 0 = 1 := by simpa only [zero_add, Real.Gamma_one] using rhOriginMass_zero (a := 0) (by norm_num)
  have hD := abs_rhOriginMassDifference_zero_le hx hx₁
  have hMass : |rhOriginMassDifference 0 x - d| ≤ 7 * (x ^ 2 * L) := by
    have he : rhOriginMassDifference 0 x - d = rhOriginMass 0 x - rhOriginZeroMassApprox x := by
      rw [rhOriginMassDifference, hΓ]
      dsimp only [d]
      ring
    rw [he]
    apply (abs_rhOriginMass_zeroShape_sub_approx_le hx hx₁).trans
    have hlog := Real.log_nonpos (mul_nonneg zero_le_two hx.le) hx₁
    dsimp only [L]
    rw [abs_of_nonpos hlog]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) hlog]
  have hXL : x ^ 2 ≤ x ^ 2 * L := le_mul_of_one_le_right (sq_nonneg _) (by dsimp only [L]; linarith [abs_nonneg (Real.log (2 * x))])
  have hXD : x * |rhOriginMassDifference 0 x| ≤ B * (x ^ 2 * L) := by
    have h := mul_le_mul_of_nonneg_left hD hx.le
    change x * |rhOriginMassDifference 0 x| ≤ x * (B * (x * L)) at h
    exact h.trans_eq (by ring)
  refine (hCore x hx (hxR.trans (min_le_left _ _)) z hz hslit d).trans ?_
  calc
    _ ≤ C * (x ^ 2 * L + B * (x ^ 2 * L) + 7 * (x ^ 2 * L)) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hXL hXD) hMass) hC.le
    _ = _ := by ring

private theorem exists_norm_rhLocalTheta_positiveShape_of_massApprox {a R δ : ℝ}
    {A : ℂ → RHMatrix} {d : ℝ → ℝ} (ha : 0 < a) (hR : 0 < R) (hδ₁ : δ ≤ 1)
    (hA : ContinuousOn A (sphere 0 R)) {K : ℝ} (hK : 0 ≤ K)
    (hD : ∀ x ∈ Ioc 0 δ, |rhOriginMass a x - d x| ≤ K * x ^ 2) :
    ∃ C > (0 : ℝ), ∀ x ∈ Ioc 0 δ, 2 * x ≤ R → ∀ z ∈ sphere (0 : ℂ) R,
      z ∈ Complex.slitPlane →
        ‖rhQuotient (rhLocalTheta A a x z) (rhLocalTheta A a 0 z) -
          A z * rhOriginMatchingCoreApprox x (d x - Real.Gamma (a + 1)) z * (A z).adjugate‖ ≤
            C * x ^ 2 := by
  have ha' : -1 < a := by linarith
  obtain ⟨C, hC, hCore⟩ := exists_norm_rhLocalTheta_sub_originMassApprox_le_on_circle ha' hR hA
  obtain ⟨B, hB, hRate⟩ := exists_integral_rhOriginTimeDensityDifference_le_rate ha'
  refine ⟨C * (1 + B + K), by positivity, fun x hx hxR z hz hslit => ?_⟩
  have hMassD : |rhOriginMassDifference a x| ≤ B * x := by
    rw [abs_rhOriginMassDifference_eq_density_difference ha' hx.1.le]
    simpa only [ite_eq_right ha.ne', min_eq_left (show (1 : ℝ) ≤ a + 1 by linarith), Real.rpow_one] using
      hRate x ⟨hx.1, hx.2.trans hδ₁⟩
  have hMassA : |rhOriginMassDifference a x - (d x - Real.Gamma (a + 1))| ≤ K * x ^ 2 := by
    rw [rhOriginMassDifference, rhOriginMass_zero ha']
    rw [show rhOriginMass a x - Real.Gamma (a + 1) - (d x - Real.Gamma (a + 1)) =
      rhOriginMass a x - d x by ring]
    exact hD x hx
  have hMassX : x * |rhOriginMassDifference a x| ≤ B * x ^ 2 :=
    (mul_le_mul_of_nonneg_left hMassD hx.1.le).trans_eq (by ring)
  refine (hCore x hx.1 hxR z hz hslit _).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hMassX _) hMassA) hC.le).trans_eq (by ring)

/-- The first fractional correction of every positive noninteger shape in
the actual matching quotient. All mass polynomial terms are kept in `d`. -/
theorem exists_norm_rhLocalTheta_positiveNonintegerShape_expansion_le {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : 0 < a) (hna : ¬ isNonnegativeInteger a) (hR : 0 < R) (hA : ContinuousOn A (sphere 0 R)) :
    let m := ⌊a⌋₊ + 1
    let b := a - (m : ℝ)
    ∃ C > (0 : ℝ), ∀ x ∈ Ioc 0 1, 2 * x ≤ R → ∀ z ∈ sphere (0 : ℂ) R,
      z ∈ Complex.slitPlane →
        ‖rhQuotient (rhLocalTheta A a x z) (rhLocalTheta A a 0 z) -
          A z * rhOriginMatchingCoreApprox x (rhOriginNonintegerMassApprox b m x - Real.Gamma (a + 1)) z *
            (A z).adjugate‖ ≤ C * x ^ 2 := by
  let m := ⌊a⌋₊ + 1
  let b := a - (m : ℝ)
  obtain ⟨K, hK, hBound⟩ := exists_rhOriginMass_noninteger_expansion ha.le hna
  apply exists_norm_rhLocalTheta_positiveShape_of_massApprox ha hR le_rfl hA hK.le
  intro x hx
  apply (hBound x hx.1).trans
  apply mul_le_mul_of_nonneg_left _ hK.le
  simpa only [Real.rpow_ofNat] using
    (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (show (2 : ℝ) ≤ a + 2 by linarith))

private theorem mul_abs_log_two_mul_le_one_half {x : ℝ} (hx : 0 < x) (hx₁ : 2 * x ≤ 1) :
    x * |Real.log (2 * x)| ≤ 1 / 2 := by
  have ht : 0 < (2 : ℝ) * x := mul_pos zero_lt_two hx
  rw [abs_of_nonpos (Real.log_nonpos ht.le hx₁)]
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h
  apply (mul_le_mul_of_nonneg_left h hx.le).trans
  have he : x * ((2 * x)⁻¹ - 1) = 1 / 2 - x := by field_simp [hx.ne']
  rw [he]
  exact sub_le_self _ hx.le

/-- The exact first logarithmic term of each positive integer shape in the
actual fixed-circle matching quotient. -/
theorem exists_norm_rhLocalTheta_positiveIntegerShape_expansion_le {m : ℕ} {R : ℝ} {A : ℂ → RHMatrix}
    (hm : 0 < m) (hR : 0 < R) (hA : ContinuousOn A (sphere 0 R)) :
    ∃ C > (0 : ℝ), ∀ x ∈ Ioc 0 (1 / 2), 2 * x ≤ R → ∀ z ∈ sphere (0 : ℂ) R,
      z ∈ Complex.slitPlane →
        ‖rhQuotient (rhLocalTheta A (m : ℝ) x z) (rhLocalTheta A (m : ℝ) 0 z) -
          A z * rhOriginMatchingCoreApprox x (rhOriginIntegerMassApprox m x - Real.Gamma ((m : ℝ) + 1)) z *
            (A z).adjugate‖ ≤ C * x ^ 2 := by
  obtain ⟨K, hK, hBound⟩ := exists_rhOriginMass_integer_expansion m
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  apply exists_norm_rhLocalTheta_positiveShape_of_massApprox hm' hR (by norm_num) hA
    (K := 2 * K) (by positivity)
  intro x hx
  have hx₀ : x ≤ 1 := hx.2.trans (by norm_num)
  have hx₁ : 2 * x ≤ 1 := by linarith [hx.2]
  have hPow : x ^ m ≤ x := by
    simpa only [pow_one] using pow_le_pow_of_le_one hx.1.le hx₀ hm
  have hlog := mul_abs_log_two_mul_le_one_half hx.1 hx₁
  have hFac : x ^ m * (1 + |Real.log (2 * x)|) ≤ 2 := by
    apply (mul_le_mul_of_nonneg_right hPow (by positivity)).trans
    linarith only [hx₀, hlog]
  apply (hBound x hx.1 hx₁).trans
  calc
    _ = K * (x ^ 2 * (x ^ m * (1 + |Real.log (2 * x)|))) := by rw [pow_add]; ring
    _ ≤ K * (x ^ 2 * 2) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFac (sq_nonneg x)) hK.le
    _ = _ := by ring

end PainleveOrthogonalSymplectic

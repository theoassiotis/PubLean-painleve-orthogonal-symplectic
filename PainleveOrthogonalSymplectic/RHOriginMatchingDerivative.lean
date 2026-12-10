module

public import PainleveOrthogonalSymplectic.RHOriginMatchingExpansion
import PainleveOrthogonalSymplectic.RHOriginMassRecurrence
import all PainleveOrthogonalSymplectic.RHOriginMatchingExpansion
import all PainleveOrthogonalSymplectic.RHMatchingTimeCoefficient
import all PainleveOrthogonalSymplectic.RHMatchingBounds
import all PainleveOrthogonalSymplectic.RHOriginMassExpansion
import all PainleveOrthogonalSymplectic.RHOriginParameter
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic

/-! The first differentiated fixed-circle origin matching approximation.
The mass derivative is the literal shape-lowering derivative at positive
real time, including the integrable nonpositive shapes. -/

open Complex Filter MeasureTheory Metric Set
open scoped Topology Matrix Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

open private hasDerivAt_rhOriginMatchingExp exists_norm_rhOriginMatchingMassScale_le
  norm_matchingUpperEntry_sub_massTerm abs_rhOriginMassDifference_eq_density_difference
  abs_rhOriginMassDifference_zero_le rhOriginMass_antitoneOn mul_abs_log_two_mul_le_one_half
  from PainleveOrthogonalSymplectic.RHOriginMatchingExpansion
open private norm_rhMatrix_le_two_entryBound from PainleveOrthogonalSymplectic.RHMatchingTimeCoefficient
open private rhConjugator rhConjugator_apply from PainleveOrthogonalSymplectic.RHMatchingBounds
open private hasDerivAt_rhOriginZeroMassApprox hasDerivAt_rhOriginIntegerMassApprox_succ
  hasDerivAt_rhOriginNonintegerMassApprox_succ abs_endpoint_primitive_le_power
  from PainleveOrthogonalSymplectic.RHOriginMassExpansion
open private rhOriginPositiveDensity_nonneg from PainleveOrthogonalSymplectic.RHOriginParameter

/-- The derivative in the exact upper entry lowers the origin mass shape
by one. This is valid at every positive time. -/
theorem hasDerivAt_rhOriginMassDifference (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (rhOriginMassDifference a) (-2 * rhOriginMass (a - 1) x) x :=
  (hasDerivAt_rhOriginMass a hx).sub_const (rhOriginMass a 0)

private theorem hasDerivAt_quotient_exp (s z : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => Complex.exp (s*(y : ℂ)/z))
      ((s/z) * Complex.exp (s*(x : ℂ)/z)) x := by
  have he (y : ℝ) : (s/z) * (y : ℂ) = s*(y : ℂ)/z := by ring
  simpa only [he] using hasDerivAt_rhOriginMatchingExp (s/z) x

/-- The exact time equation for the upper matching entry. The source is the
shifted origin mass derivative with the original Cauchy normalization. -/
theorem hasDerivAt_rhOriginMatchingUpperEntry (a : ℝ) {x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun y => rhOriginMatchingUpperEntry a y z)
      ((1/z) * rhOriginMatchingUpperEntry a x z + rhOriginMatchingMassScale z *
        Complex.exp (-(x : ℂ)/z) * ((deriv (rhOriginMassDifference a) x : ℝ) : ℂ)) x := by
  have hM := hasDerivAt_rhOriginMassDifference a hx
  have hZ := Complex.slitPlane_ne_zero hz
  have hQ : HasDerivAt (fun y => rhOriginCauchy a y z)
      ((2/z) * rhOriginCauchy a x z + rhOriginMatchingMassScale z *
        ((deriv (rhOriginMassDifference a) x : ℝ) : ℂ)) x := by
    have h := hasDerivAt_rhOriginCauchy_shift a hx hz
    convert h using 1
    rw [show rhOriginCauchy (a - 1) x z =
        (Complex.exp (-z) * rhOriginCauchy a x 0 - rhOriginCauchy a x z) / z by
      apply (eq_div_iff hZ).2
      linear_combination rhOriginCauchy_add_mul_shift a hx hz]
    rw [rhOriginCauchy_at_zero_eq_mass a x,hM.deriv]
    simp only [rhOriginMatchingMassScale,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat]
    ring
  have hP := hasDerivAt_quotient_exp 1 z x
  have hN := hasDerivAt_quotient_exp (-1) z x
  simp only [one_mul] at hP
  simp only [neg_one_mul] at hN
  convert (hQ.mul hN).sub (hP.const_mul (rhOriginCauchy a 0 z)) using 1
  · funext y
    rfl
  · unfold rhOriginMatchingUpperEntry
    ring

/-- The derivative of the exact origin matching core, before conjugating by
its analytic Bessel prefactor. -/
def rhOriginMatchingCoreTimeDerivative (a x : ℝ) (z : ℂ) : RHMatrix :=
  !![(1/z)*Complex.exp ((x : ℂ)/z),
    (1/z)*rhOriginMatchingUpperEntry a x z + rhOriginMatchingMassScale z *
      Complex.exp (-(x : ℂ)/z) * ((deriv (rhOriginMassDifference a) x : ℝ) : ℂ);
    0, (-1/z)*Complex.exp (-(x : ℂ)/z)]

/-- The derivative of the first matching approximation uses the proposed
scalar mass derivative `d'`. -/
def rhOriginMatchingCoreApproxTimeDerivative (d' : ℝ) (z : ℂ) : RHMatrix :=
  !![1/z,rhOriginMatchingMassScale z*(d' : ℂ); 0,-1/z]

theorem hasDerivAt_rhOriginMatchingCore (a : ℝ) {x : ℝ} (hx : 0 < x)
    {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun y : ℝ => rhMatchingCore (rhOriginCauchy a 0 z)
      (rhOriginCauchy a y z) ((y : ℂ)/z)) (rhOriginMatchingCoreTimeDerivative a x z) x := by
  have hP := hasDerivAt_quotient_exp 1 z x
  have hN := hasDerivAt_quotient_exp (-1) z x
  simp only [one_mul] at hP
  simp only [neg_one_mul] at hN
  have hU := hasDerivAt_rhOriginMatchingUpperEntry a hx hz
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [rhMatchingCore,rhOriginMatchingCoreTimeDerivative] using hP
  · simpa [rhMatchingCore,rhOriginMatchingCoreTimeDerivative,rhOriginMatchingUpperEntry,neg_div] using hU
  · simpa [rhMatchingCore,rhOriginMatchingCoreTimeDerivative] using hasDerivAt_const x (0 : ℂ)
  · simpa [rhMatchingCore,rhOriginMatchingCoreTimeDerivative,neg_div] using hN

theorem hasDerivAt_rhOriginMatchingCoreApprox {d : ℝ → ℝ} {d' x : ℝ} (hd : HasDerivAt d d' x)
    (z : ℂ) : HasDerivAt (fun y => rhOriginMatchingCoreApprox y (d y) z)
      (rhOriginMatchingCoreApproxTimeDerivative d' z) x := by
  have hID : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x := by
    simpa only [id_eq,Complex.ofReal_one] using (hasDerivAt_id x).ofReal_comp
  have hP := (hID.div_const z).const_add 1
  have hN := (hID.div_const z).const_sub 1
  have hU := (hd.ofReal_comp).const_mul (rhOriginMatchingMassScale z)
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · simpa [rhOriginMatchingCoreApprox,rhOriginMatchingCoreApproxTimeDerivative] using hP
  · simpa [rhOriginMatchingCoreApprox,rhOriginMatchingCoreApproxTimeDerivative] using hU
  · simpa [rhOriginMatchingCoreApprox,rhOriginMatchingCoreApproxTimeDerivative] using hasDerivAt_const x (0 : ℂ)
  · simpa [rhOriginMatchingCoreApprox,rhOriginMatchingCoreApproxTimeDerivative,neg_div] using hN

/-- On the whole fixed slit circle the differentiated upper entry is
approximated by the mass derivative. Any proposed scalar derivative can be
substituted, with its error retained explicitly. -/
theorem exists_norm_deriv_rhOriginMatchingUpperEntry_sub_massTerm_le_on_circle {a R : ℝ}
    (ha : -1 < a) (hR : 0 < R) :
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), 2 * x ≤ R → ∀ z ∈ sphere (0 : ℂ) R,
      z ∈ Complex.slitPlane → ∀ d' : ℝ,
        ‖deriv (fun y => rhOriginMatchingUpperEntry a y z) x -
          rhOriginMatchingMassScale z * (d' : ℂ)‖ ≤
          C * (|rhOriginMassDifference a x| + x * |deriv (rhOriginMassDifference a) x| +
            |deriv (rhOriginMassDifference a) x - d'|) := by
  obtain ⟨B,hB,hScale⟩ := exists_norm_rhOriginMatchingMassScale_le hR
  refine ⟨23*B/R+B,by positivity,?_⟩
  intro x hx hxR z hz hslit d'
  let c := rhOriginMatchingMassScale z
  let f := rhOriginMatchingUpperEntry a x z
  let w := (x : ℂ)/z
  let m := rhOriginMassDifference a x
  let mp := deriv (rhOriginMassDifference a) x
  have hzR := mem_sphere_zero_iff_norm.mp hz
  have hw : ‖w‖ = x/R := by
    rw [show w = (x : ℂ)/z from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le,hzR]
  have hw₁ : ‖w‖ ≤ 1 := hw.trans_le ((div_le_one₀ hR).mpr (by linarith))
  have hExp : ‖Complex.exp (-w) - 1‖ ≤ 2*(x/R) := by
    have h := Complex.norm_exp_sub_one_le (show ‖-w‖ ≤ 1 from by rwa [norm_neg])
    simpa only [norm_neg,hw] using h
  have hc : ‖c‖ ≤ B := hScale z hz
  have hf : ‖f‖ ≤ 21*B*|m| := by
    have hs : ‖f‖ ≤ ‖f - c*(m : ℂ)‖ + ‖c*(m : ℂ)‖ := by
      simpa only [sub_add_cancel] using norm_add_le (f - c*(m : ℂ)) (c*(m : ℂ))
    apply hs.trans
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ (20*B/R)*(x*|m|) + B*|m| := add_le_add
        (norm_matchingUpperEntry_sub_massTerm ha hR hx hxR hslit hzR hB.le hc)
        (mul_le_mul_of_nonneg_right hc (abs_nonneg _))
      _ ≤ (20*B/R)*(R*|m|) + B*|m| := by
        gcongr
        linarith
      _ = _ := by field_simp; ring
  have hFirst : ‖(1/z)*f‖ ≤ (21*B/R)*|m| := by
    rw [norm_mul,norm_div,norm_one,hzR]
    exact (mul_le_mul_of_nonneg_left hf (one_div_nonneg.mpr hR.le)).trans_eq (by ring)
  have hShift : ‖c * ((Complex.exp (-w) - 1) * (mp : ℂ))‖ ≤ (2*B/R)*(x*|mp|) := by
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    rw [← mul_assoc ‖c‖]
    refine (mul_le_mul (mul_le_mul hc hExp (norm_nonneg _) hB.le) le_rfl (abs_nonneg _)
      (by positivity)).trans_eq ?_
    ring
  have hDiff : ‖c * ((mp : ℂ) - (d' : ℂ))‖ ≤ B*|mp-d'| := by
    rw [← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  have he : deriv (fun y => rhOriginMatchingUpperEntry a y z) x - c*(d' : ℂ) =
      (1/z)*f + c*((Complex.exp (-w)-1)*(mp : ℂ)) + c*((mp : ℂ)-(d' : ℂ)) := by
    rw [(hasDerivAt_rhOriginMatchingUpperEntry a hx hslit).deriv]
    simp only [f,c,mp,w,neg_div]
    ring
  rw [he]
  calc
    _ ≤ (‖(1/z)*f‖ + ‖c*((Complex.exp (-w)-1)*(mp : ℂ))‖) + ‖c*((mp : ℂ)-(d' : ℂ))‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ((21*B/R)*|m| + (2*B/R)*(x*|mp|)) + B*|mp-d'| :=
      add_le_add (add_le_add hFirst hShift) hDiff
    _ ≤ _ := by
      change _ ≤ (23*B/R+B) * (|m| + x*|mp| + |mp-d'|)
      have h₁ : 0 ≤ 21*B/R := by positivity
      have h₂ : 0 ≤ 2*B/R := by positivity
      have hC : 23*B/R+B = 21*B/R + 2*B/R + B := by ring
      have hC₁ : 21*B/R ≤ 23*B/R+B := by rw [hC]; linarith
      have hC₂ : 2*B/R ≤ 23*B/R+B := by rw [hC]; linarith
      have hC₃ : B ≤ 23*B/R+B := by rw [hC]; linarith
      rw [mul_add,mul_add]
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hC₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_right hC₂ (mul_nonneg hx.le (abs_nonneg _))))
        (mul_le_mul_of_nonneg_right hC₃ (abs_nonneg _))

/-- The first differentiated core remainder is uniform on the slit circle.
The diagonal derivative error is linear in `x`. The remaining terms record
the mass, the exponential factor on its derivative, and the scalar error. -/
theorem exists_norm_rhOriginMatchingCoreTimeDerivative_sub_approx_le_on_circle {a R : ℝ}
    (ha : -1 < a) (hR : 0 < R) :
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), 2 * x ≤ R → ∀ z ∈ sphere (0 : ℂ) R,
      z ∈ Complex.slitPlane → ∀ d' : ℝ,
        ‖rhOriginMatchingCoreTimeDerivative a x z - rhOriginMatchingCoreApproxTimeDerivative d' z‖ ≤
          C * (x + |rhOriginMassDifference a x| + x * |deriv (rhOriginMassDifference a) x| +
            |deriv (rhOriginMassDifference a) x - d'|) := by
  obtain ⟨B, hB, hUpper⟩ := exists_norm_deriv_rhOriginMatchingUpperEntry_sub_massTerm_le_on_circle ha hR
  let C := B + 2 / R^2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨2 * C, by positivity, fun x hx hxR z hz hslit d' => ?_⟩
  let w := (x : ℂ) / z
  let S := |rhOriginMassDifference a x| + x * |deriv (rhOriginMassDifference a) x| +
    |deriv (rhOriginMassDifference a) x - d'|
  let E := x + |rhOriginMassDifference a x| + x * |deriv (rhOriginMassDifference a) x| +
    |deriv (rhOriginMassDifference a) x - d'|
  have hSE : E = x + S := by dsimp only [E,S]; ring
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hE : 0 ≤ E := by rw [hSE]; positivity
  have hzR := mem_sphere_zero_iff_norm.mp hz
  have hw : ‖w‖ = x/R := by
    rw [show w = (x : ℂ)/z from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le,hzR]
  have hw₁ : ‖w‖ ≤ 1 := hw.trans_le ((div_le_one₀ hR).mpr (by linarith))
  have hD (s u : ℂ) (hs : ‖s‖ = 1) (hu : ‖u‖ = ‖w‖) :
      ‖(s/z)*Complex.exp u - s/z‖ ≤ C * E := by
    rw [show (s/z)*Complex.exp u - s/z = (s/z)*(Complex.exp u - 1) by ring,
      norm_mul, norm_div, hs, hzR]
    have heu := Complex.norm_exp_sub_one_le (hu.trans_le hw₁)
    rw [hu, hw] at heu
    calc
      _ ≤ (1/R) * (2*(x/R)) := mul_le_mul_of_nonneg_left heu (one_div_nonneg.mpr hR.le)
      _ = (2/R^2)*x := by ring
      _ ≤ _ := by
        have hC₁ : 2/R^2 ≤ C := le_add_of_nonneg_left hB.le
        have hxE : x ≤ E := by rw [hSE]; exact le_add_of_nonneg_right hS
        exact mul_le_mul hC₁ hxE hx.le hC.le
  have hU : B * S ≤ C * E := by
    have hC₁ : B ≤ C := le_add_of_nonneg_right (by positivity)
    have hSE' : S ≤ E := by rw [hSE]; exact le_add_of_nonneg_left hx.le
    exact mul_le_mul hC₁ hSE' hS hC.le
  change ‖_‖ ≤ (2*C)*E
  rw [mul_assoc]
  apply norm_rhMatrix_le_two_entryBound (mul_nonneg hC.le hE)
  intro i j
  fin_cases i <;> fin_cases j
  · change ‖(1/z)*Complex.exp w - 1/z‖ ≤ _
    exact hD 1 w norm_one rfl
  · change ‖(1/z) * rhOriginMatchingUpperEntry a x z + rhOriginMatchingMassScale z *
        Complex.exp (-(x : ℂ)/z) * ((deriv (rhOriginMassDifference a) x : ℝ) : ℂ) -
          rhOriginMatchingMassScale z * (d' : ℂ)‖ ≤ _
    rw [← (hasDerivAt_rhOriginMatchingUpperEntry a hx hslit).deriv]
    exact (hUpper x hx hxR z hz hslit d').trans hU
  · change ‖(0 : ℂ) - 0‖ ≤ _
    simpa only [sub_self, norm_zero] using mul_nonneg hC.le hE
  · change ‖(-1/z)*Complex.exp (-(x : ℂ)/z) - -1/z‖ ≤ _
    simpa only [neg_div,w] using hD (-1) (-w) (by simp) (norm_neg _)

theorem hasDerivAt_rhLocalTheta_originMatchingRatio {A : ℂ → RHMatrix} (a : ℝ)
    {x : ℝ} (hx : 0 < x) {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    HasDerivAt (fun y => rhQuotient (rhLocalTheta A a y z) (rhLocalTheta A a 0 z))
      (A z * rhOriginMatchingCoreTimeDerivative a x z * (A z).adjugate) x := by
  have h := (rhConjugator (A z)).hasFDerivAt.comp_hasDerivAt x
    (hasDerivAt_rhOriginMatchingCore a hx hz)
  rw [rhConjugator_apply] at h
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
  exact (rhLocalTheta_jump_eq_conj a y (Complex.slitPlane_ne_zero hz)).trans
    (rhConjugator_apply _ _).symm

/-- The differentiated first approximation of the actual relative local model
has a uniform fixed-circle error. The candidate mass function is differentiated
at the actual time and its derivative discrepancy is retained. -/
theorem exists_norm_deriv_rhLocalTheta_sub_originMassApprox_le_on_circle {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (hR : 0 < R) (hA : ContinuousOn A (sphere 0 R)) :
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), 2 * x ≤ R → ∀ z ∈ sphere (0 : ℂ) R,
      z ∈ Complex.slitPlane → ∀ d : ℝ → ℝ, DifferentiableAt ℝ d x →
        ‖deriv (fun y => rhQuotient (rhLocalTheta A a y z) (rhLocalTheta A a 0 z) -
          A z * rhOriginMatchingCoreApprox y (d y) z * (A z).adjugate) x‖ ≤
          C * (x + |rhOriginMassDifference a x| + x * |deriv (rhOriginMassDifference a) x| +
            |deriv (rhOriginMassDifference a) x - deriv d x|) := by
  obtain ⟨C, hC, hCore⟩ := exists_norm_rhOriginMatchingCoreTimeDerivative_sub_approx_le_on_circle ha hR
  have hAdj : ContinuousOn (fun z => (A z).adjugate) (sphere 0 R) :=
    continuous_id.matrix_adjugate.comp_continuousOn hA
  have hCompact := isCompact_sphere (0 : ℂ) R
  obtain ⟨L, hL⟩ := hCompact.bddAbove_image hA.norm
  obtain ⟨U, hU⟩ := hCompact.bddAbove_image hAdj.norm
  let L₀ := max L 1
  let U₀ := max U 1
  have hL₀ : 0 < L₀ := zero_lt_one.trans_le (le_max_right _ _)
  have hU₀ : 0 < U₀ := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨L₀ * C * U₀, by positivity, fun x hx hxR z hz hslit d hd => ?_⟩
  have hActual := hasDerivAt_rhLocalTheta_originMatchingRatio (A := A) a hx hslit
  have hApprox : HasDerivAt (fun y => A z * rhOriginMatchingCoreApprox y (d y) z * (A z).adjugate)
      (A z * rhOriginMatchingCoreApproxTimeDerivative (deriv d x) z * (A z).adjugate) x := by
    have h := (rhConjugator (A z)).hasFDerivAt.comp_hasDerivAt x
      (hasDerivAt_rhOriginMatchingCoreApprox hd.hasDerivAt z)
    simpa only [Function.comp_def, rhConjugator_apply] using h
  rw [(hActual.fun_sub hApprox).deriv, ← sub_mul, ← mul_sub]
  let M := rhOriginMatchingCoreTimeDerivative a x z - rhOriginMatchingCoreApproxTimeDerivative (deriv d x) z
  let E := x + |rhOriginMassDifference a x| + x * |deriv (rhOriginMassDifference a) x| +
    |deriv (rhOriginMassDifference a) x - deriv d x|
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hLA : ‖A z‖ ≤ L₀ := (hL ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  have hUA : ‖(A z).adjugate‖ ≤ U₀ := (hU ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  change ‖A z * M * (A z).adjugate‖ ≤ _
  calc
    _ ≤ (‖A z‖ * ‖M‖) * ‖(A z).adjugate‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (L₀ * (C * E)) * U₀ :=
      mul_le_mul (mul_le_mul hLA (hCore x hx hxR z hz hslit (deriv d x)) (norm_nonneg _) hL₀.le) hUA
        (norm_nonneg _) (mul_nonneg hL₀.le (mul_nonneg hC.le hE))
    _ = _ := by change _ = (L₀ * C * U₀) * E; ring

/-- The first differentiated logarithmic term for shape zero, including
its exact Euler–Mascheroni constant, holds uniformly on the slit circle. -/
theorem exists_norm_deriv_rhLocalTheta_zeroShape_expansion_le {R : ℝ} {A : ℂ → RHMatrix}
    (hR : 0 < R) (hA : ContinuousOn A (sphere 0 R)) :
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), 2 * x ≤ min R 1 → ∀ z ∈ sphere (0 : ℂ) R,
      z ∈ Complex.slitPlane →
        ‖deriv (fun y => rhQuotient (rhLocalTheta A 0 y z) (rhLocalTheta A 0 0 z) -
          A z * rhOriginMatchingCoreApprox y (rhOriginZeroMassApprox y - 1) z * (A z).adjugate) x‖ ≤
          C * (x * (1 + |Real.log (2 * x)|)) := by
  obtain ⟨C,hC,hEst⟩ := exists_norm_deriv_rhLocalTheta_sub_originMassApprox_le_on_circle
    (a := 0) (by norm_num) hR hA
  let B := 9 + 2 * |2 * Real.eulerMascheroniConstant - 1|
  let G := (2 * Real.eulerMascheroniConstant)
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨C * (1 + B + (8 + 2 * |G|) + 12), by positivity, fun x hx hxR z hz hslit => ?_⟩
  have hx₁ : 2 * x ≤ 1 := hxR.trans (min_le_right _ _)
  let l := Real.log (2 * x)
  let E := x * (1 + |l|)
  let d (y : ℝ) := rhOriginZeroMassApprox y - 1
  have hd := (hasDerivAt_rhOriginZeroMassApprox hx).sub_const 1
  have hm := hasDerivAt_rhOriginMassDifference 0 hx
  have hX : x ≤ E := le_mul_of_one_le_right hx.le (le_add_of_nonneg_right (abs_nonneg l))
  have hM : |rhOriginMassDifference 0 x| ≤ B * E := abs_rhOriginMassDifference_zero_le hx hx₁
  have hDiff : |deriv (rhOriginMassDifference 0) x - deriv d x| ≤ 12 * E := by
    rw [hm.deriv, hd.deriv, zero_sub]
    have he : -2 * rhOriginMass (-1) x - 2 * (Real.log (2 * x) + 2 * Real.eulerMascheroniConstant) =
        -2 * (rhOriginMass (-1) x + l + G) := by dsimp only [l,G]; ring
    rw [he, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
    have h := abs_rhOriginMass_negOne_sub_log_le (show 0 < 2*x by positivity) hx₁
    rw [show (2*x)/2 = x by ring] at h
    change |rhOriginMass (-1) x + l + G| ≤ 2 * x * (3 + |l|) at h
    exact (mul_le_mul_of_nonneg_left h zero_le_two).trans (by dsimp only [E]; nlinarith [mul_nonneg hx.le (abs_nonneg l)])
  have hD : x * |deriv (rhOriginMassDifference 0) x| ≤ (8 + 2 * |G|) * E := by
    have hMass := abs_add_le (rhOriginMass (-1) x + l + G) (-(l + G))
    rw [show rhOriginMass (-1) x + l + G + -(l + G) = rhOriginMass (-1) x by ring, abs_neg] at hMass
    have h0 := abs_rhOriginMass_negOne_sub_log_le (show 0 < 2*x by positivity) hx₁
    rw [show (2*x)/2 = x by ring] at h0
    change |rhOriginMass (-1) x + l + G| ≤ 2 * x * (3 + |l|) at h0
    have h1 : |rhOriginMass (-1) x| ≤ 3 + 2 * |l| + |G| := by
      have h2 := mul_le_mul_of_nonneg_right hx₁ (show 0 ≤ 3 + |l| by positivity)
      linarith [abs_add_le l G]
    rw [hm.deriv, zero_sub, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 zero_le_two) hx.le).trans ?_
    dsimp only [E]
    nlinarith [mul_nonneg hx.le (abs_nonneg l), mul_nonneg (mul_nonneg hx.le (abs_nonneg l)) (abs_nonneg G)]
  refine (hEst x hx (hxR.trans (min_le_left _ _)) z hz hslit d hd.differentiableAt).trans ?_
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hX hM) hD) hDiff) hC.le).trans_eq (by ring)

private theorem exists_norm_deriv_rhLocalTheta_positiveShape_of_massApprox {a R : ℝ}
    {A : ℂ → RHMatrix} {d : ℝ → ℝ} (ha : 0 < a) (hR : 0 < R) (hA : ContinuousOn A (sphere 0 R))
    {K : ℝ} (hK : 0 ≤ K) (hd : ∀ x > 0, DifferentiableAt ℝ d x)
    (hD : ∀ x > 0, 2 * x ≤ 1 → |deriv (rhOriginMassDifference a) x - deriv d x| ≤ K * x) :
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), 2 * x ≤ min R 1 → ∀ z ∈ sphere (0 : ℂ) R,
      z ∈ Complex.slitPlane →
        ‖deriv (fun y => rhQuotient (rhLocalTheta A a y z) (rhLocalTheta A a 0 z) -
          A z * rhOriginMatchingCoreApprox y (d y) z * (A z).adjugate) x‖ ≤ C * x := by
  have ha' : -1 < a := by linarith
  obtain ⟨C,hC,hEst⟩ := exists_norm_deriv_rhLocalTheta_sub_originMassApprox_le_on_circle ha' hR hA
  obtain ⟨B,hB,hRate⟩ := exists_integral_rhOriginTimeDensityDifference_le_rate ha'
  let G := Real.Gamma a
  have hG : 0 < G := Real.Gamma_pos_of_pos ha
  refine ⟨C * (1 + B + 2 * G + K), by positivity, fun x hx hxR z hz hslit => ?_⟩
  have hx₁ : 2 * x ≤ 1 := hxR.trans (min_le_right _ _)
  have hMassD : |rhOriginMassDifference a x| ≤ B * x := by
    rw [abs_rhOriginMassDifference_eq_density_difference ha' hx.le]
    simpa only [ite_eq_right ha.ne', min_eq_left (show (1 : ℝ) ≤ a + 1 by linarith), Real.rpow_one] using
      hRate x ⟨hx, by linarith⟩
  have hMassPos : 0 ≤ rhOriginMass (a - 1) x := by
    unfold rhOriginMass
    exact setIntegral_nonneg measurableSet_Ioi fun v hv => rhOriginPositiveDensity_nonneg _ _ hv.le
  have hMassLe : rhOriginMass (a - 1) x ≤ G := by
    have h := rhOriginMass_antitoneOn (a := a - 1) (by linarith) (show (0 : ℝ) ∈ Ici 0 by simp)
      (show x ∈ Ici 0 from hx.le) hx.le
    rwa [rhOriginMass_zero (show -1 < a - 1 by linarith), sub_add_cancel] at h
  have hMassDeriv : x * |deriv (rhOriginMassDifference a) x| ≤ (2 * G) * x := by
    rw [(hasDerivAt_rhOriginMassDifference a hx).deriv, abs_mul, abs_neg, abs_of_nonneg zero_le_two,
      abs_of_nonneg hMassPos]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMassLe zero_le_two) hx.le).trans_eq
      (mul_comm _ _)
  refine (hEst x hx (hxR.trans (min_le_left _ _)) z hz hslit d (hd x hx)).trans ?_
  have h := add_le_add (add_le_add (add_le_add (le_refl x) hMassD) hMassDeriv) (hD x hx hx₁)
  exact (mul_le_mul_of_nonneg_left h hC.le).trans_eq (by ring)

/-- The first differentiated fixed-circle estimate at any positive
noninteger shape, with its exact polynomial and fractional mass terms. -/
theorem exists_norm_deriv_rhLocalTheta_positiveNonintegerShape_expansion_le {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : 0 < a) (hna : ¬ isNonnegativeInteger a) (hR : 0 < R) (hA : ContinuousOn A (sphere 0 R)) :
    let m := ⌊a⌋₊
    let b := a - ((m + 1 : ℕ) : ℝ)
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), 2 * x ≤ min R 1 → ∀ z ∈ sphere (0 : ℂ) R,
      z ∈ Complex.slitPlane →
        ‖deriv (fun y => rhQuotient (rhLocalTheta A a y z) (rhLocalTheta A a 0 z) -
          A z * rhOriginMatchingCoreApprox y (rhOriginNonintegerMassApprox b (m + 1) y - Real.Gamma (a + 1)) z *
            (A z).adjugate) x‖ ≤ C * x := by
  let m := ⌊a⌋₊
  let b := a - ((m + 1 : ℕ) : ℝ)
  let d (y : ℝ) := rhOriginNonintegerMassApprox b (m + 1) y - Real.Gamma (a + 1)
  have hlt : (m : ℝ) < a := lt_of_le_of_ne (Nat.floor_le ha.le) (fun h => hna ⟨m, h.symm⟩)
  have hUpper : a < ((m + 1 : ℕ) : ℝ) := by simpa only [Nat.cast_add,Nat.cast_one,m] using Nat.lt_floor_add_one a
  have hb : -1 < b := by dsimp only [b]; push_cast; linarith
  have hb₀ : b < 0 := sub_neg.mpr hUpper
  have hShift : a - 1 = b + m := by dsimp only [b]; push_cast; ring
  obtain ⟨K,hK,hB⟩ := exists_abs_rhOriginMass_sub_nonintegerApprox_le hb hb₀ m
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt d (-2 * rhOriginNonintegerMassApprox b m x) x :=
    (hasDerivAt_rhOriginNonintegerMassApprox_succ hb m hx).sub_const _
  apply exists_norm_deriv_rhLocalTheta_positiveShape_of_massApprox ha hR hA
    (K := 2*K) (by positivity) (fun x hx => (hd x hx).differentiableAt)
  intro x hx hx₁
  rw [(hasDerivAt_rhOriginMassDifference a hx).deriv, (hd x hx).deriv, hShift,
    ← mul_sub, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
  have hPow : x ^ (b + m + 2) ≤ x := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hx (show x ≤ 1 by linarith)
        (show (1 : ℝ) ≤ b + m + 2 by rw [← hShift]; linarith))
  exact (mul_le_mul_of_nonneg_left ((hB x hx).trans (mul_le_mul_of_nonneg_left hPow hK.le))
    zero_le_two).trans_eq (by ring)

/-- The first differentiated fixed-circle estimate at positive integer
shape, with its exact polynomial and logarithmic mass terms. -/
theorem exists_norm_deriv_rhLocalTheta_positiveIntegerShape_expansion_le {R : ℝ} {A : ℂ → RHMatrix}
    (m : ℕ) (hR : 0 < R) (hA : ContinuousOn A (sphere 0 R)) :
    let a : ℝ := m + 1
    ∃ C > (0 : ℝ), ∀ x > (0 : ℝ), 2 * x ≤ min R 1 → ∀ z ∈ sphere (0 : ℂ) R,
      z ∈ Complex.slitPlane →
        ‖deriv (fun y => rhQuotient (rhLocalTheta A a y z) (rhLocalTheta A a 0 z) -
          A z * rhOriginMatchingCoreApprox y (rhOriginIntegerMassApprox (m + 1) y - Real.Gamma (a + 1)) z *
            (A z).adjugate) x‖ ≤ C * x := by
  let a : ℝ := m + 1
  let d (y : ℝ) := rhOriginIntegerMassApprox (m + 1) y - Real.Gamma (a + 1)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hShift : a - 1 = m := add_sub_cancel_right _ _
  obtain ⟨K,hK,hB⟩ := exists_rhOriginMass_integer_expansion m
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt d (-2 * rhOriginIntegerMassApprox m x) x :=
    (hasDerivAt_rhOriginIntegerMassApprox_succ m hx).sub_const _
  apply exists_norm_deriv_rhLocalTheta_positiveShape_of_massApprox ha hR hA
    (K := 4*K) (by positivity) (fun x hx => (hd x hx).differentiableAt)
  intro x hx hx₁
  rw [(hasDerivAt_rhOriginMassDifference a hx).deriv, (hd x hx).deriv, hShift,
    ← mul_sub, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
  have hx₀ : x ≤ 1 := by linarith
  have hPow : x ^ (m + 2) ≤ x ^ 2 := pow_le_pow_of_le_one hx.le hx₀ (by omega)
  have hlog := mul_abs_log_two_mul_le_one_half hx hx₁
  have hFac : x * (1 + |Real.log (2 * x)|) ≤ 2 := by linarith [hx₀,hlog]
  have hRate : x ^ (m + 2) * (1 + |Real.log (2 * x)|) ≤ 2 * x := calc
    _ ≤ x^2 * (1 + |Real.log (2*x)|) := mul_le_mul_of_nonneg_right hPow (by positivity)
    _ = x * (x * (1 + |Real.log (2*x)|)) := by ring
    _ ≤ x * 2 := mul_le_mul_of_nonneg_left hFac hx.le
    _ = 2 * x := mul_comm _ _
  exact (mul_le_mul_of_nonneg_left ((hB x hx hx₁).trans (mul_le_mul_of_nonneg_left hRate hK.le))
    zero_le_two).trans_eq (by ring)

private theorem hasDerivAt_rhOriginNegativeShapeMassDifferenceApprox (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (rhOriginNegativeShapeMassDifferenceApprox a)
      (2 * ((a + 1) * (2 * x) ^ a * Real.Gamma (-a - 1) - Real.Gamma (a + 1) / a)) x := by
  have hLin : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
    simpa only [mul_one] using (hasDerivAt_id' x).const_mul 2
  have hPow := (Real.hasDerivAt_rpow_const (p := a + 1) (x := 2*x)
      (Or.inl (by positivity))).comp x hLin
  convert (hPow.mul_const (Real.Gamma (-a - 1))).fun_sub
    (hLin.mul_const (Real.Gamma (a + 1) / a)) using 1
  · rfl
  · rw [add_sub_cancel_right]
    ring

private theorem mul_deriv_rhOriginNegativeShapeMassDifferenceApprox (a : ℝ) {x : ℝ} (hx : 0 < x) :
    x * deriv (rhOriginNegativeShapeMassDifferenceApprox a) x =
      (a + 1) * ((2 * x) ^ (a + 1) * Real.Gamma (-a - 1)) -
        (2 * x) * (Real.Gamma (a + 1) / a) := by
  rw [(hasDerivAt_rhOriginNegativeShapeMassDifferenceApprox a hx).deriv,
    Real.rpow_add_one (show 2*x ≠ 0 by positivity)]
  ring

/-- At the shifted positive shape, subtract its constant and linear terms.
The endpoint primitive of the negative-shape mass difference yields a
remainder of order `x^(a+2)`. -/
private theorem exists_abs_rhOriginMass_shifted_sub_linear_le {a : ℝ} (ha : -1 < a) (ha₀ : a < 0) :
    ∃ K > (0 : ℝ), ∀ x > (0 : ℝ),
      |rhOriginMass (a + 1) x - Real.Gamma (a + 2) + (2 * x) * Real.Gamma (a + 1)| ≤ K * x ^ (a + 2) := by
  obtain ⟨B,hB,hRate⟩ := exists_integral_rhOriginTimeDensityDifference_le_rate ha
  have hMlocal (x : ℝ) (hx : x ∈ Ioc 0 1) : |rhOriginMassDifference a x| ≤ B * x ^ (a + 1) := by
    rw [abs_rhOriginMassDifference_eq_density_difference ha hx.1.le]
    simpa only [ite_eq_right ha₀.ne,min_eq_right (show a + 1 ≤ 1 by linarith)] using hRate x hx
  let G := Real.Gamma (a + 1)
  have hG : 0 < G := Real.Gamma_pos_of_pos (by linarith)
  let F (x : ℝ) := rhOriginMass (a+1) x - Real.Gamma (a+2) + (2*x)*G
  have hF : ContinuousOn F (Ici 0) := by
    apply ((continuousOn_rhOriginMass_nonneg (by linarith : -1 < a + 1)).sub continuousOn_const).add
    exact ((continuous_const.mul continuous_id).mul continuous_const).continuousOn
  have hF₀ : F 0 = 0 := by
    simp only [F,rhOriginMass_zero (by linarith : -1 < a+1),mul_zero,zero_mul,add_zero,show a+1+1=a+2 by ring,sub_self]
  have hFD (x : ℝ) (hx : 0 < x) : HasDerivAt F (-2 * rhOriginMassDifference a x) x := by
    have hLin : HasDerivAt (fun y : ℝ => (2 * y)*G) (2*G) x := by
      simpa only [mul_one] using ((hasDerivAt_id' x).const_mul 2).mul_const G
    convert ((hasDerivAt_rhOriginMass (a+1) hx).sub_const _).fun_add hLin using 1
    rw [add_sub_cancel_right,rhOriginMassDifference,rhOriginMass_zero ha]
    dsimp only [G]
    ring
  have hMglobal (x : ℝ) (hx : 0 < x) : |rhOriginMassDifference a x| ≤ (B+G) * x^(a+1) := by
    by_cases hx₁ : x ≤ 1
    · exact (hMlocal x ⟨hx,hx₁⟩).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hG.le) (by positivity))
    · have hMono := rhOriginMass_antitoneOn ha (show (0 : ℝ) ∈ Ici 0 by simp)
        (show x ∈ Ici 0 from hx.le) hx.le
      have hPos : 0 ≤ rhOriginMass a x := by
        unfold rhOriginMass
        exact setIntegral_nonneg measurableSet_Ioi fun v hv => rhOriginPositiveDensity_nonneg _ _ hv.le
      have hM : |rhOriginMassDifference a x| ≤ G := by
        rw [rhOriginMassDifference,abs_of_nonpos (sub_nonpos.mpr hMono),neg_sub,rhOriginMass_zero ha]
        exact sub_le_self _ hPos
      calc
        _ ≤ G := hM
        _ ≤ B+G := le_add_of_nonneg_left hB.le
        _ ≤ _ := le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow (le_of_not_ge hx₁) (by linarith))
  have hA : 0 < a + 2 := by linarith
  refine ⟨(2*(B+G))/(a+2),by positivity,fun x hx => ?_⟩
  have h := abs_endpoint_primitive_le_power (K := 2*(B+G)) (p := a+1) (by linarith) hF hF₀
    (fun y hy => (hFD y hy).differentiableAt) hx ?_
  · simpa only [F,G,show a+1+1=a+2 by ring] using h
  · intro y hy
    rw [(hFD y hy).deriv,abs_mul,abs_neg,abs_of_nonneg zero_le_two,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hMglobal y hy) zero_le_two

private theorem exists_abs_deriv_rhOriginNegativeShapeMassDifference_sub_approx_le {a : ℝ}
    (ha : -1 < a) (ha₀ : a < 0) :
    ∃ K > (0 : ℝ), ∀ x > (0 : ℝ),
      |deriv (rhOriginMassDifference a) x - deriv (rhOriginNegativeShapeMassDifferenceApprox a) x| ≤
        K * x ^ (a + 1) := by
  obtain ⟨L,hL,hShift⟩ := exists_abs_rhOriginMass_shifted_sub_linear_le ha ha₀
  let B := (1/(a+1) + 1/(-a)) * (2 : ℝ) ^ (a+2)
  have hA : 0 < a + 1 := by linarith
  have hNeg : 0 < -a := neg_pos.mpr ha₀
  have hB : 0 < B := by dsimp only [B]; positivity
  refine ⟨(a+1)*B+L,by positivity,fun x hx => ?_⟩
  let m := rhOriginMassDifference a x
  let d := rhOriginNegativeShapeMassDifferenceApprox a x
  let F := rhOriginMass (a+1) x - Real.Gamma (a+2) + (2*x)*Real.Gamma (a+1)
  have hRem : |m - d| ≤ B * x ^ (a+2) := by
    have h := abs_rhOriginMass_sub_negativeShapeLeading_le ha ha₀ hx
    change |rhOriginMass a x - (Real.Gamma (a+1) + (2*x)^(a+1)*Real.Gamma (-a-1) -
      (2*x)*(Real.Gamma (a+1)/a))| ≤ _ at h
    rw [show (2*x)^(a+2) = (2:ℝ)^(a+2)*x^(a+2) from Real.mul_rpow zero_le_two hx.le, ← mul_assoc] at h
    have he : m - d = rhOriginMass a x - (Real.Gamma (a+1) + (2*x)^(a+1)*Real.Gamma (-a-1) -
        (2*x)*(Real.Gamma (a+1)/a)) := by
      dsimp only [m,d,rhOriginMassDifference,rhOriginNegativeShapeMassDifferenceApprox]
      rw [rhOriginMass_zero ha]
      ring
    rwa [he]
  have hRec : x * deriv (rhOriginMassDifference a) x = (a + 1) * rhOriginMass a x - rhOriginMass (a+1) x := by
    rw [(hasDerivAt_rhOriginMassDifference a hx).deriv,rhOriginMass_recurrence a hx]
    ring
  have hEq : x * (deriv (rhOriginMassDifference a) x - deriv (rhOriginNegativeShapeMassDifferenceApprox a) x) =
      (a+1)*(m-d) - F := by
    rw [mul_sub,hRec,mul_deriv_rhOriginNegativeShapeMassDifferenceApprox a hx]
    dsimp only [m,d,F,rhOriginMassDifference,rhOriginNegativeShapeMassDifferenceApprox]
    rw [rhOriginMass_zero ha,show a+2=a+1+1 by ring,Real.Gamma_add_one hA.ne']
    field_simp [ha₀.ne]
    ring
  have hPow : x ^ (a+2) = x * x ^ (a+1) := by
    rw [show a+2=a+1+1 by ring,Real.rpow_add_one hx.ne',mul_comm]
  apply le_of_mul_le_mul_left _ hx
  calc
    _ = |x * (deriv (rhOriginMassDifference a) x - deriv (rhOriginNegativeShapeMassDifferenceApprox a) x)| := by
      rw [abs_mul,abs_of_pos hx]
    _ = |(a+1)*(m-d)-F| := congrArg abs hEq
    _ ≤ (a+1)*|m-d| + |F| := by
      simpa only [Real.norm_eq_abs, norm_mul, abs_of_pos hA] using norm_sub_le ((a+1)*(m-d)) F
    _ ≤ (a+1)*(B*x^(a+2)) + L*x^(a+2) := add_le_add
      (mul_le_mul_of_nonneg_left hRem hA.le) (hShift x hx)
    _ = _ := by rw [hPow]; ring

/-- The first differentiated fractional term at negative shape is uniform
on the actual fixed slit circle. The slope is verified from the exact mass
recurrence and the shifted positive-shape linear expansion. -/
theorem exists_norm_deriv_rhLocalTheta_negativeShape_expansion_le {a R : ℝ} {A : ℂ → RHMatrix}
    (ha : -1 < a) (ha₀ : a < 0) (hR : 0 < R) (hA : ContinuousOn A (sphere 0 R)) :
    ∃ C > (0 : ℝ), ∀ x ∈ Ioc 0 1, 2 * x ≤ R → ∀ z ∈ sphere (0 : ℂ) R, z ∈ Complex.slitPlane →
      ‖deriv (fun y => rhQuotient (rhLocalTheta A a y z) (rhLocalTheta A a 0 z) -
        A z * rhOriginMatchingCoreApprox y (rhOriginNegativeShapeMassDifferenceApprox a y) z * (A z).adjugate) x‖ ≤
        C * x ^ (a + 1) := by
  obtain ⟨C,hC,hEst⟩ := exists_norm_deriv_rhLocalTheta_sub_originMassApprox_le_on_circle ha hR hA
  obtain ⟨K,hK,hDiff⟩ := exists_abs_deriv_rhOriginNegativeShapeMassDifference_sub_approx_le ha ha₀
  obtain ⟨B,hB,hRate⟩ := exists_integral_rhOriginTimeDensityDifference_le_rate ha
  let D := (a+1) * (2 : ℝ) ^ (a+1) * |Real.Gamma (-a-1)| + 2 * |Real.Gamma (a+1)/a|
  have ha₁ : 0 < a + 1 := by linarith
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨C*(1+B+(K+D)+K),by positivity,fun x hx hxR z hz hslit => ?_⟩
  let d := rhOriginNegativeShapeMassDifferenceApprox a
  have hxPow : x ≤ x^(a+1) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2 (show a+1 ≤ 1 by linarith))
  have hM : |rhOriginMassDifference a x| ≤ B*x^(a+1) := by
    rw [abs_rhOriginMassDifference_eq_density_difference ha hx.1.le]
    simpa only [ite_eq_right ha₀.ne,min_eq_right (show a+1 ≤ 1 by linarith)] using hRate x hx
  have hDerivApprox : x * |deriv d x| ≤ D*x^(a+1) := calc
    _ = |x*deriv d x| := by rw [abs_mul,abs_of_pos hx.1]
    _ ≤ (a+1)*(2*x)^(a+1)*|Real.Gamma (-a-1)| + (2*x)*|Real.Gamma (a+1)/a| := by
      rw [mul_deriv_rhOriginNegativeShapeMassDifferenceApprox a hx.1]
      have h := norm_sub_le ((a+1)*((2*x)^(a+1)*Real.Gamma (-a-1))) ((2*x)*(Real.Gamma (a+1)/a))
      have hT : 0 ≤ 2*x := mul_nonneg zero_le_two hx.1.le
      simp only [norm_mul,Real.norm_eq_abs,abs_of_pos ha₁,abs_of_pos hx.1,abs_of_nonneg (zero_le_two : (0:ℝ) ≤ 2),
        abs_of_nonneg (Real.rpow_nonneg hT (a+1))] at h
      exact h.trans_eq (by ring)
    _ ≤ D*x^(a+1) := by
      rw [Real.mul_rpow zero_le_two hx.1.le]
      have h := mul_le_mul_of_nonneg_left hxPow (show 0 ≤ 2 * |Real.Gamma (a+1)/a| by positivity)
      dsimp only [D]
      linarith only [h]
  have hSlope : x * |deriv (rhOriginMassDifference a) x| ≤ (K+D)*x^(a+1) := by
    let q := deriv (rhOriginMassDifference a) x
    have h := norm_sub_le_norm_sub_add_norm_sub q (deriv d x) 0
    simp only [sub_zero,Real.norm_eq_abs] at h
    have hxK : x*(K*x^(a+1)) ≤ K*x^(a+1) :=
      mul_le_of_le_one_left (mul_nonneg hK.le (Real.rpow_nonneg hx.1.le _)) hx.2
    calc
      _ ≤ x*(|q-deriv d x|+|deriv d x|) := mul_le_mul_of_nonneg_left h hx.1.le
      _ = x*|q-deriv d x| + x*|deriv d x| := mul_add _ _ _
      _ ≤ K*x^(a+1)+D*x^(a+1) := add_le_add
        ((mul_le_mul_of_nonneg_left (hDiff x hx.1) hx.1.le).trans hxK) hDerivApprox
      _ = _ := by ring
  refine (hEst x hx.1 hxR z hz hslit d
    (hasDerivAt_rhOriginNegativeShapeMassDifferenceApprox a hx.1).differentiableAt).trans ?_
  have h := add_le_add (add_le_add (add_le_add hxPow hM) hSlope) (hDiff x hx.1)
  exact (mul_le_mul_of_nonneg_left h hC.le).trans_eq (by ring)

end PainleveOrthogonalSymplectic

module

public import SineBetaBKT.PhaseFiniteWindowExpectation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Regularized Palm primitives and the exact source-generator cancellation.
The primitive is unbounded; only its first two derivatives are bounded. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory SineBetaBKT.Fourier
open scoped NNReal ENNReal Topology BigOperators
open LaguerreGeneral.Internal SineBetaPhaseFinite
open SineBetaBKT.CanonicalPhaseFamily SineBetaBKT.PhaseRestartScalarUniqueness
open MatrixBougerol.ScalarFiniteDriverContinuousIto MatrixBougerol.ContinuousPredictableL2

namespace SineBetaBKT.PhasePalmPrimitive

def base (ε y : ℝ) : ℝ := 1-Real.cos y+ε
def density (a ε y : ℝ) : ℝ := (base ε y)^a
def densityDerivative (a ε y : ℝ) : ℝ := a*Real.sin y*(base ε y)^(a-1)
def primitive (a ε y : ℝ) : ℝ := ∫ u in (0 : ℝ)..y, density a ε u
def error (a ε y : ℝ) : ℝ := -a*ε*Real.sin y*(base ε y)^(a-1)

theorem density_periodic (a ε : ℝ) : Function.Periodic (density a ε) (2*Real.pi) := by
  intro y
  change (1-Real.cos (y+2*Real.pi)+ε)^a = (1-Real.cos y+ε)^a
  rw [Real.cos_add_two_pi]

theorem base_pos {ε : ℝ} (hε : 0 < ε) (y : ℝ) : 0 < base ε y := by
  dsimp [base]
  linarith [Real.cos_le_one y]

theorem base_le {ε : ℝ} (hε : ε ≤ 1) (y : ℝ) : base ε y ≤ 3 := by
  dsimp [base]
  linarith [Real.neg_one_le_cos y]

theorem density_hasDerivAt (a : ℝ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    HasDerivAt (density a ε) (densityDerivative a ε y) y := by
  have hb : HasDerivAt (base ε) (Real.sin y) y := by
    change HasDerivAt (fun z => 1-Real.cos z+ε) (Real.sin y) y
    simpa only [neg_neg] using ((Real.hasDerivAt_cos y).const_sub 1).add_const ε
  change HasDerivAt (fun z => (base ε z)^a) (a*Real.sin y*(base ε y)^(a-1)) y
  simpa only [mul_comm, mul_left_comm, mul_assoc] using
    (hb.rpow_const (p := a) (Or.inl (base_pos hε y).ne'))

theorem density_continuous (a : ℝ) {ε : ℝ} (hε : 0 < ε) : Continuous (density a ε) :=
  continuous_iff_continuousAt.2 fun y => (density_hasDerivAt a hε y).continuousAt

theorem primitive_hasDerivAt (a : ℝ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    HasDerivAt (primitive a ε) (density a ε y) y :=
  ((density_continuous a hε).integral_hasStrictDerivAt 0 y).hasDerivAt

theorem density_contDiff (a : ℝ) {ε : ℝ} (hε : 0 < ε) {n : WithTop ℕ∞} :
    ContDiff ℝ n (density a ε) := by
  change ContDiff ℝ n (fun y => (base ε y)^a)
  have hb : ContDiff ℝ n (base ε) := by
    change ContDiff ℝ n (fun y => 1-Real.cos y+ε)
    exact (contDiff_const.sub Real.contDiff_cos).add contDiff_const
  exact hb.rpow_const_of_ne (fun y => (base_pos hε y).ne')

theorem primitive_contDiff (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (primitive a ε) := by
  have hd : deriv (primitive a ε) = density a ε :=
    funext fun y => (primitive_hasDerivAt a hε y).deriv
  rw [show (2 : WithTop ℕ∞) = 1+1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun y => (primitive_hasDerivAt a hε y).differentiableAt,
    (by norm_num), by rw [hd]; exact density_contDiff a hε⟩

/-- A uniform bound for the first derivative of the regularized primitive. -/
theorem density_bound {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (y : ℝ) :
    ‖density a ε y‖ ≤ (2+ε)^a := by
  change ‖(base ε y)^a‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (base_pos hε y).le _)]
  exact Real.rpow_le_rpow (base_pos hε y).le
    (by dsimp [base]; linarith [Real.neg_one_le_cos y]) ha

/-- A finite uniform bound for the second derivative at every fixed ε>0. -/
theorem densityDerivative_bound {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (y : ℝ) :
    ‖densityDerivative a ε y‖ ≤ a*max (ε^(a-1)) ((2+ε)^(a-1)) := by
  have hp : (base ε y)^(a-1) ≤ max (ε^(a-1)) ((2+ε)^(a-1)) := by
    by_cases h : a ≤ 1
    · exact (Real.rpow_le_rpow_of_nonpos hε
        (by dsimp [base]; linarith [Real.cos_le_one y]) (by linarith)).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (base_pos hε y).le
        (by dsimp [base]; linarith [Real.neg_one_le_cos y]) (by linarith)).trans (le_max_right _ _)
  change ‖a*Real.sin y*(base ε y)^(a-1)‖ ≤ _
  rw [norm_mul, norm_mul, Real.norm_eq_abs a, abs_of_nonneg ha,
    Real.norm_eq_abs ((base ε y)^(a-1)), abs_of_nonneg (Real.rpow_nonneg (base_pos hε y).le _)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one y) ha) hp
    (Real.rpow_nonneg (base_pos hε y).le _) (by simpa using ha)).trans_eq (by ring)

theorem density_bound_three {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hε1 : ε ≤ 1) (y : ℝ) :
    ‖density a ε y‖ ≤ (3:ℝ)^a :=
  (density_bound ha hε y).trans (Real.rpow_le_rpow (by positivity) (by linarith) ha)

theorem primitive_increment_bound {a ε : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) (hε1 : ε ≤ 1) (y z : ℝ) :
    ‖primitive a ε y-primitive a ε z‖ ≤ (3:ℝ)^a*‖y-z‖ := by
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u _ => (primitive_hasDerivAt a hε u).hasDerivWithinAt)
    (fun u _ => density_bound_three ha hε hε1 u) convex_univ (mem_univ z) (mem_univ y)

theorem density_zero_continuous {a : ℝ} (ha : 0 ≤ a) : Continuous (density a 0) := by
  change Continuous (fun y => (1-Real.cos y+0)^a)
  exact (Real.continuous_rpow_const ha).comp ((continuous_const.sub Real.continuous_cos).add continuous_const)

theorem density_tendsto {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    Tendsto (fun ε => density a ε y) (𝓝 (0:ℝ)) (𝓝 (density a 0 y)) := by
  change Tendsto (fun ε : ℝ => (1-Real.cos y+ε)^a) _ _
  exact ((Real.continuous_rpow_const ha).comp (continuous_const.add continuous_id)).continuousAt

theorem primitive_tendsto {a : ℝ} (ha : 0 ≤ a) (y : ℝ) :
    Tendsto (fun ε => primitive a ε y) (𝓝[>] (0:ℝ)) (𝓝 (primitive a 0 y)) := by
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with ε hε hε1
    exact ⟨hε,hε1.le⟩
  apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (3:ℝ)^a)
  · exact he.mono fun ε hε => (density_continuous a hε.1).aestronglyMeasurable
  · exact he.mono fun ε hε => ae_of_all _ fun u _ => density_bound_three ha hε.1 hε.2 u
  · exact intervalIntegrable_const
  · exact ae_of_all _ fun u _ => (density_tendsto ha u).mono_left nhdsWithin_le_nhds

theorem density_zero_bound {a : ℝ} (ha : 0 ≤ a) (y : ℝ) : ‖density a 0 y‖ ≤ (3:ℝ)^a := by
  change ‖(1-Real.cos y+0)^a‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [Real.cos_le_one y]) _)]
  exact Real.rpow_le_rpow (by linarith [Real.cos_le_one y])
    (by linarith [Real.neg_one_le_cos y]) ha

theorem primitive_zero_continuous {a : ℝ} (ha : 0 ≤ a) : Continuous (primitive a 0) :=
  continuous_iff_continuousAt.2 fun y =>
    ((density_zero_continuous ha).integral_hasStrictDerivAt 0 y).hasDerivAt.continuousAt

theorem primitive_zero_increment_bound {a : ℝ} (ha : 0 ≤ a) (y z : ℝ) :
    ‖primitive a 0 y-primitive a 0 z‖ ≤ (3:ℝ)^a*‖y-z‖ := by
  apply le_of_tendsto (((primitive_tendsto ha y).sub (primitive_tendsto ha z)).norm)
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with ε hε hε1
  exact primitive_increment_bound ha hε hε1.le y z

/-- Exact drift for variance `2(1-cos y)`: the surviving error contains ε. -/
theorem generator_cancellation (a force : ℝ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    density a ε y*(force-a*Real.sin y) +
      (1/2:ℝ)*densityDerivative a ε y*(2*(1-Real.cos y)) =
    force*density a ε y+error a ε y := by
  have hp : (base ε y)^a = (base ε y)^(a-1)*base ε y := by
    have he : a = (a-1)+1 := by ring
    conv_lhs => rw [he, Real.rpow_add (base_pos hε y), Real.rpow_one]
  dsimp only [density, densityDerivative, error]
  rw [hp]
  dsimp [base]
  ring

/-- Uniform error bound in the singular exponent range. -/
theorem abs_error_le_small {a ε : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hε : 0 < ε) (y : ℝ) :
    |error a ε y| ≤ a*ε^a := by
  have hb : ε ≤ base ε y := by dsimp [base]; linarith [Real.cos_le_one y]
  have hp : (base ε y)^(a-1) ≤ ε^(a-1) :=
    Real.rpow_le_rpow_of_nonpos hε hb (by linarith)
  have he : ε*ε^(a-1) = ε^a := by
    calc
      ε*ε^(a-1) = ε^(1:ℝ)*ε^(a-1) := by rw [Real.rpow_one]
      _ = ε^((1:ℝ)+(a-1)) := (Real.rpow_add hε _ _).symm
      _ = ε^a := by congr 1; ring
  calc
    |error a ε y| = a*ε*|Real.sin y| *(base ε y)^(a-1) := by
      simp [error, abs_mul, abs_of_nonneg ha, abs_of_pos hε, abs_of_nonneg (Real.rpow_nonneg (base_pos hε y).le _)]
    _ ≤ a*ε*1*ε^(a-1) := mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one y) (mul_nonneg ha hε.le)) hp
      (Real.rpow_nonneg (base_pos hε y).le _) (by positivity)
    _ = a*ε^a := by rw [mul_one, mul_assoc, he]

/-- Uniform error bound in the nonsingular exponent range. -/
theorem abs_error_le_large {a ε : ℝ} (ha : 1 ≤ a) (hε : 0 < ε) (hε1 : ε ≤ 1) (y : ℝ) :
    |error a ε y| ≤ a*ε*3^(a-1) := by
  have hp : (base ε y)^(a-1) ≤ (3:ℝ)^(a-1) :=
    Real.rpow_le_rpow (base_pos hε y).le (base_le hε1 y) (by linarith)
  calc
    |error a ε y| = a*ε*|Real.sin y| *(base ε y)^(a-1) := by
      simp [error, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a), abs_of_pos hε,
        abs_of_nonneg (Real.rpow_nonneg (base_pos hε y).le _)]
    _ ≤ a*ε*1*3^(a-1) := mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one y) (by positivity)) hp
      (Real.rpow_nonneg (base_pos hε y).le _) (by positivity)
    _ = a*ε*3^(a-1) := by rw [mul_one]

/-- A scalar majorant valid uniformly in the phase. -/
def errorBound (a ε : ℝ) : ℝ :=
  if a ≤ 1 then a*ε^a else a*ε*3^(a-1)

theorem abs_error_le {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hε1 : ε ≤ 1) (y : ℝ) :
    |error a ε y| ≤ errorBound a ε := by
  unfold errorBound
  split_ifs with h
  · exact abs_error_le_small ha.le h hε y
  · exact abs_error_le_large (le_of_not_ge h) hε hε1 y

/-- The generator error vanishes uniformly over all real initial phases. -/
theorem errorBound_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (errorBound a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  change Tendsto (fun ε : ℝ => if a ≤ 1 then a*ε^a else a*ε*3^(a-1)) _ _
  by_cases h : a ≤ 1
  · have hp := (Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto
    have hlim : Tendsto (fun ε : ℝ => a*ε^a) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [Real.zero_rpow ha.ne', mul_zero] using (tendsto_const_nhds.mul hp)
    simpa only [ite_eq_left h] using hlim.mono_left nhdsWithin_le_nhds
  · have hlim : Tendsto (fun ε : ℝ => a*ε*3^(a-1)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa only [id_eq, mul_zero, zero_mul] using
        ((tendsto_const_nhds.mul tendsto_id).mul tendsto_const_nhds :
          Tendsto (fun ε : ℝ => a*ε*3^(a-1)) (𝓝 0) (𝓝 (a*0*3^(a-1))))
    simpa only [ite_eq_right h] using hlim.mono_left nhdsWithin_le_nhds

def errorConstant (a : ℝ) : ℝ := a*(1+3^(a-1))

theorem errorConstant_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ errorConstant a := by
  unfold errorConstant
  positivity

theorem abs_error_le_constant {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) (hε1 : ε ≤ 1) (y : ℝ) :
    |error a ε y| ≤ errorConstant a := by
  by_cases h : a ≤ 1
  · apply (abs_error_le_small ha.le h hε y).trans
    have hp : ε^a ≤ 1 := by simpa using Real.rpow_le_rpow hε.le hε1 ha.le
    calc
      a*ε^a ≤ a := by nlinarith
      _ ≤ errorConstant a := by unfold errorConstant; nlinarith [Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 3) (a-1)]
  · apply (abs_error_le_large (le_of_not_ge h) hε hε1 y).trans
    unfold errorConstant
    have hp := Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 3) (a-1)
    have hm := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε1 ha.le) hp
    nlinarith

theorem error_continuous (a : ℝ) {ε : ℝ} (hε : 0 < ε) : Continuous (error a ε) := by
  have hb : Continuous (base ε) := by
    change Continuous (fun y => 1-Real.cos y+ε)
    fun_prop
  have hp : Continuous (fun y => (base ε y)^(a-1)) :=
    continuous_iff_continuousAt.2 fun y =>
      (Real.continuousAt_rpow_const _ _ (Or.inl (base_pos hε y).ne')).comp hb.continuousAt
  change Continuous (fun y => -a*ε*Real.sin y*(base ε y)^(a-1))
  exact ((continuous_const.mul Real.continuous_sin).mul hp)

theorem error_tendsto {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Tendsto (fun ε => error a ε y) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (errorBound_tendsto ha)
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with ε hε hε1
  exact abs_error_le ha hε hε1.le y

/-- Bounded continuous phase tests have continuous expectations along the
almost surely continuous adapted phase. -/
theorem expected_test_continuous
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w))
    (f : ℝ → ℝ) (hf : Continuous f) (C : ℝ≥0) (hC : ∀ y, ‖f y‖ ≤ (C:ℝ)) :
    Continuous (fun t => ∫ w, f (Y t w) ∂P) :=
  bounded_process_expectation_continuous (fun t w => f (Y t w))
    (fun t => ((hf.comp_stronglyMeasurable (hYa t)).mono (ℱ.le t)).aestronglyMeasurable)
    (hYc.mono fun _ hw => hf.comp hw) C (ae_of_all _ fun _ _ => hC _)

/-- Incremental expectation identity for an unbounded C² test with bounded
first and second derivatives. No moments of the initial state are used. -/
theorem expected_increment_of_bounded_derivatives
    {Ω α : Type*} {mΩ : MeasurableSpace Ω} [Fintype α] [DecidableEq α]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (U a : ℝ≥0 → Ω → ℝ)
    (hUa : StronglyAdapted ℱ U) (hUc : ∀ᵐ ω ∂P, Continuous (fun t => U t ω))
    (haA : StronglyAdapted ℱ a) (haC : ∀ᵐ ω ∂P, Continuous (fun t => a t ω))
    (Ca : ℝ≥0) (haB : ∀ᵐ ω ∂P, ∀ t, ‖a t ω‖ ≤ (Ca : ℝ))
    (K : α → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (C : α → ℝ≥0) (hKb : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ (C j : ℝ))
    (hUI : ∀ T, (fun ω => U T ω - U 0 ω -
      ∫ r in Ioc (0 : ℝ) (T : ℝ), a r.toNNReal ω) =ᵐ[P] fun ω => ∑ j,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) T ω)
    (g dg ddg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
    (hg : ∀ x, HasDerivAt g (dg x) x) (hdg : ∀ x, HasDerivAt dg (ddg x) x)
    (D E : ℝ≥0)
    (hd : ∀ x, ‖dg x‖ ≤ (D : ℝ)) (he : ∀ x, ‖ddg x‖ ≤ (E : ℝ))
    (T : ℝ≥0) :
    Integrable (fun ω => g (U T ω)-g (U 0 ω)) P ∧
    (∫ ω, g (U T ω)-g (U 0 ω) ∂P) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), (∫ ω, dg (U r.toNNReal ω) * a r.toNNReal ω ∂P)) +
      (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ),
        (∫ ω, ddg (U r.toNNReal ω) *
          ∑ j, K j r.toNNReal ω * K j r.toNNReal ω ∂P)) ∧
    (∫ ω, g (U T ω)-g (U 0 ω) ∂P) = ∫ r in Ioc (0 : ℝ) (T : ℝ),
      ∫ ω, dg (U r.toNNReal ω)*a r.toNNReal ω +
        (1/2:ℝ)*ddg (U r.toNNReal ω)*∑ j, K j r.toNNReal ω*K j r.toNNReal ω ∂P := by
  have hai : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => a r.toNNReal ω) volume s t :=
    haC.mono (fun _ hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t)
  obtain ⟨hLa, hLc, hI⟩ := continuous_finite_driver_scalar_ito_C2 B hB ℱ hBa hind
    hcross hjoint U a hai hUa hUc K hKa hKc hUI g dg ddg hgc hg hdg D E hd he
  let L : α → ℝ≥0 → Ω → ℝ := fun j t ω => dg (U t ω) * K j t ω
  let J := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (L j) (hLa j) (hLc j)
  have hLb j : ∀ᵐ ω ∂P, ∀ t, ‖L j t ω‖ ≤ ((D * C j : ℝ≥0) : ℝ) := by
    filter_upwards [hKb j] with ω hω
    intro t
    simp only [L, norm_mul, NNReal.coe_mul]
    exact mul_le_mul (hd _) (hω t) (norm_nonneg _) (NNReal.coe_nonneg D)
  have hMart j : Martingale (J j) ℱ P :=
    continuousLocalIto_martingale_of_memLp (hB j) ℱ (hBa j) (hind j)
      (L j) (hLa j) (hLc j) (fun S =>
        horizonIntegrand_memLp_two ℱ (L j) (hLa j) (hLc j) (D * C j) S (hLb j))
  have hJ0 j : J j 0 =ᵐ[P] fun _ => 0 :=
    continuousLocalIto_zero_time (hB j) ℱ (hBa j) (hind j) (L j) (hLa j) (hLc j)
  have hJint j : ∫ ω, J j T ω ∂P = 0 := by
    have heq := integral_congr_ae ((hMart j).2 0 T bot_le)
    rw [integral_condExp (ℱ.le 0)] at heq
    rw [heq, integral_congr_ae (hJ0 j), integral_zero]
  have hdgc : Continuous dg := continuous_iff_continuousAt.mpr fun x => (hdg x).continuousAt
  have hddgc : Continuous ddg := by
    have h₂ : ContDiff ℝ (1 + 1) g := by simpa only [one_add_one_eq_two] using hgc
    have hdiff : ContDiff ℝ 1 (deriv g) := h₂.deriv'
    have hderiv : deriv g = dg := funext fun x => (hg x).deriv
    rw [hderiv] at hdiff
    have hderiv' : deriv dg = ddg := funext fun x => (hdg x).deriv
    rw [← hderiv']
    have h₁ : ContDiff ℝ (0 + 1) dg := by simpa using hdiff
    exact h₁.deriv'.continuous
  let A : ℝ≥0 → Ω → ℝ := fun t ω => dg (U t ω) * a t ω
  let V : ℝ≥0 → Ω → ℝ := fun t ω => ddg (U t ω) * ∑ j, K j t ω * K j t ω
  have hAm t : AEStronglyMeasurable (A t) P :=
    (((hdgc.comp_stronglyMeasurable (hUa t)).mul (haA t)).mono (ℱ.le t)).aestronglyMeasurable
  have hVm t : AEStronglyMeasurable (V t) P := by
    have h : StronglyMeasurable[ℱ t] (V t) := by
      unfold V
      exact (hddgc.comp_stronglyMeasurable (hUa t)).mul
        (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hKa j t).mul (hKa j t))
    exact (h.mono (ℱ.le t)).aestronglyMeasurable
  have hAc : ∀ᵐ ω ∂P, Continuous (fun t => A t ω) := by
    filter_upwards [hUc, haC] with ω hu ha
    exact (hdgc.comp hu).mul ha
  have hVc : ∀ᵐ ω ∂P, Continuous (fun t => V t ω) := by
    filter_upwards [hUc, ae_all_iff.mpr hKc] with ω hu hk
    exact (hddgc.comp hu).mul (continuous_finsetSum _ (fun j _ => (hk j).mul (hk j)))
  have hAb : ∀ᵐ ω ∂P, ∀ t, ‖A t ω‖ ≤ ((D * Ca : ℝ≥0) : ℝ) := by
    filter_upwards [haB] with ω hω
    intro t
    simp only [A, norm_mul, NNReal.coe_mul]
    exact mul_le_mul (hd _) (hω t) (norm_nonneg _) (NNReal.coe_nonneg D)
  have hVb : ∀ᵐ ω ∂P, ∀ t, ‖V t ω‖ ≤ ((E * ∑ j, C j * C j : ℝ≥0) : ℝ) := by
    filter_upwards [ae_all_iff.mpr hKb] with ω hω
    intro t
    simp only [V, norm_mul, NNReal.coe_mul, NNReal.coe_sum]
    apply mul_le_mul (he _) _ (norm_nonneg _) (NNReal.coe_nonneg E)
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => by
      rw [norm_mul]
      exact mul_le_mul (hω j t) (hω j t) (norm_nonneg _) (NNReal.coe_nonneg _)))
  obtain ⟨hAi, hAE⟩ := bounded_process_time_expectation A hAm hAc (D * Ca) hAb T
  obtain ⟨hVi, hVE⟩ := bounded_process_time_expectation V hVm hVc (E * ∑ j, C j * C j) hVb T
  have hEq : ∀ᵐ ω ∂P, g (U T ω) - g (U 0 ω) =
      (∑ j, J j T ω) +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), A r.toNNReal ω) +
        (1 / 2 : ℝ) * (∫ r in Ioc (0 : ℝ) (T : ℝ), V r.toNNReal ω) :=
    hI.mono (fun _ h => h T)
  have hSum : Integrable (fun ω => ∑ j, J j T ω) P :=
    integrable_finsetSum _ (fun j _ => (hMart j).integrable T)
  have hSumA : Integrable (fun ω => (∑ j, J j T ω) +
      (∫ r in Ioc (0 : ℝ) (T : ℝ), A r.toNNReal ω)) P := hSum.add hAi
  refine ⟨(hSumA.add (hVi.const_mul (1/2))).congr (hEq.mono fun w hw => hw.symm), ?_⟩
  have hsplit : (∫ ω, g (U T ω)-g (U 0 ω) ∂P) =
      (∫ r in Ioc (0:ℝ) (T:ℝ), ∫ ω, A r.toNNReal ω ∂P) +
        (1/2:ℝ)*(∫ r in Ioc (0:ℝ) (T:ℝ), ∫ ω, V r.toNNReal ω ∂P) := by
    rw [integral_congr_ae hEq]
    rw [integral_add hSumA (hVi.const_mul (1 / 2)),
      integral_add hSum hAi, integral_const_mul,
      integral_finsetSum _ (fun j _ => (hMart j).integrable T)]
    simp only [hJint, Finset.sum_const_zero, zero_add]
    exact congrArg₂ (· + ·) hAE (congrArg ((1 / 2 : ℝ) * ·) hVE)
  refine ⟨hsplit, ?_⟩
  have hAt : IntegrableOn (fun r : ℝ => ∫ ω, A r.toNNReal ω ∂P) (Ioc 0 T) :=
    ((bounded_process_expectation_continuous A hAm hAc _ hAb).comp continuous_real_toNNReal).intervalIntegrable 0 T |>.1
  have hVt : IntegrableOn (fun r : ℝ => ∫ ω, V r.toNNReal ω ∂P) (Ioc 0 T) :=
    ((bounded_process_expectation_continuous V hVm hVc _ hVb).comp continuous_real_toNNReal).intervalIntegrable 0 T |>.1
  rw [hsplit, ← integral_const_mul, ← integral_add hAt (hVt.const_mul (1/2))]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  have hAw : Integrable (A r.toNNReal) P := (integrable_const ((D*Ca : ℝ≥0):ℝ)).mono'
    (hAm _) (hAb.mono fun ω hω => hω _)
  have hVw : Integrable (V r.toNNReal) P := (integrable_const ((E*∑ j, C j*C j : ℝ≥0):ℝ)).mono'
    (hVm _) (hVb.mono fun ω hω => hω _)
  change (∫ ω, A r.toNNReal ω ∂P)+(1/2:ℝ)*(∫ ω, V r.toNNReal ω ∂P) = _
  rw [← integral_const_mul, ← integral_add hAw (hVw.const_mul (1/2))]
  congr 1
  funext ω
  dsimp only [A,V]
  ring

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- The incremental identity on an actual source window. The initial phase need
not be integrable. -/
theorem expected_increment_of_finite_source
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => B j t w-B j s w) (borel ℝ)) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun w => B i t w-B i s w) (fun w => B j t w-B j s w) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => (B i t w-B i s w, B j t w-B j s w)) inferInstance) (ℱ s) P)
    (a x : ℝ) (Y : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w))
    (heq : ∀ᵐ w ∂P, ∀ t : ℝ≥0, t ≤ 1 → Y t w-Y 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), a*x/2*Real.exp (a*(r-1)/2)-a*Real.sin (Y r.toNNReal w)) =
      ∑ j, scalarSourceIto B hB ℱ hBa hind Y hYa hYc j t w)
    (g dg ddg : ℝ → ℝ) (hgc : ContDiff ℝ 2 g)
    (hg : ∀ y, HasDerivAt g (dg y) y) (hdg : ∀ y, HasDerivAt dg (ddg y) y)
    (Dg Eg : ℝ≥0) (hd : ∀ y, ‖dg y‖ ≤ (Dg : ℝ)) (he : ∀ y, ‖ddg y‖ ≤ (Eg : ℝ))
    (T : ℝ≥0) (hT : T ≤ 1) :
    Integrable (fun w => g (Y T w)-g (Y 0 w)) P ∧
    (∫ w, g (Y T w)-g (Y 0 w) ∂P) =
      (∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ w, dg (Y r.toNNReal w)*
        (a*x/2*Real.exp (a*(r-1)/2)-a*Real.sin (Y r.toNNReal w)) ∂P) +
      (1/2:ℝ)*(∫ r in Ioc (0 : ℝ) (T : ℝ),
        ∫ w, ddg (Y r.toNNReal w)*(2*(1-Real.cos (Y r.toNNReal w))) ∂P) ∧
    (∫ w, g (Y T w)-g (Y 0 w) ∂P) = ∫ r in Ioc (0 : ℝ) (T : ℝ), ∫ w,
      dg (Y r.toNNReal w)*(a*x/2*Real.exp (a*(r-1)/2)-a*Real.sin (Y r.toNNReal w)) +
        (1/2:ℝ)*ddg (Y r.toNNReal w)*(2*(1-Real.cos (Y r.toNNReal w))) ∂P := by
  let V := fun t w => Y (min t 1) w
  have hVa : StronglyAdapted ℱ V := fun t => (hYa (min t 1)).mono (ℱ.mono (min_le_left _ _))
  have hVc : ∀ᵐ w ∂P, Continuous (fun t => V t w) :=
    hYc.mono fun _ hc => hc.comp (continuous_id.min continuous_const)
  let D := fun (t : ℝ≥0) w => SineBetaPhaseFinite.forcing a x ((min t 1 : ℝ≥0) : ℝ)-a*Real.sin (V t w)
  have hDa : StronglyAdapted ℱ D := fun t => stronglyMeasurable_const.sub
    ((Real.continuous_sin.comp_stronglyMeasurable (hVa t)).const_mul a)
  have hDc : ∀ᵐ w ∂P, Continuous (fun t => D t w) := hVc.mono fun w hc => by
    have hf : Continuous (fun t : ℝ≥0 => forcing a x ((min t 1 : ℝ≥0) : ℝ)) :=
      (lipschitz_forcing a x).continuous.comp
        (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
    convert hf.sub ((Real.continuous_sin.comp hc).const_mul a) using 1
    funext t
    rfl
  let K := fun j t w => restartPhaseNoise j (V t w)
  have hKa j : StronglyAdapted ℱ (K j) := fun t => (continuous_restartPhaseNoise j).comp_stronglyMeasurable (hVa t)
  have hKc j : ∀ᵐ w ∂P, Continuous (fun t => K j t w) := hVc.mono fun _ hc => (continuous_restartPhaseNoise j).comp hc
  let I := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)
  have hIa j := (continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)).1
  have hIc j := (continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j)).2.1
  let U := fun t w => Y 0 w+adaptedTimePrimitive D t w+I 0 t w+I 1 t w
  have hUa : StronglyAdapted ℱ U := fun t =>
    ((((hYa 0).mono (ℱ.mono bot_le)).add (adaptedTimePrimitive_stronglyAdapted ℱ D hDa t)).add (hIa 0 t)).add (hIa 1 t)
  have hUc : ∀ᵐ w ∂P, Continuous (fun t => U t w) := by
    filter_upwards [(adaptedTimePrimitive_spec P D hDc).2, hIc 0, hIc 1] with w hd h0 h1
    exact ((continuous_const.add hd).add h0).add h1
  have hU0 : U 0 =ᵐ[P] Y 0 := by
    filter_upwards [continuousLocalIto_zero_time (hB 0) ℱ (hBa 0) (hind 0) _ (hKa 0) (hKc 0),
      continuousLocalIto_zero_time (hB 1) ℱ (hBa 1) (hind 1) _ (hKa 1) (hKc 1)] with w h0 h1
    change I 0 0 w = 0 at h0
    change I 1 0 w = 0 at h1
    change Y 0 w+adaptedTimePrimitive D 0 w+I 0 0 w+I 1 0 w = Y 0 w
    rw [congrFun (adaptedTimePrimitive_zero D) w]
    change Y 0 w+0+I 0 0 w+I 1 0 w = Y 0 w
    rw [h0,h1]; ring
  have hUI (s : ℝ≥0) : (fun w => U s w-U 0 w-
      ∫ r in Ioc (0 : ℝ) (s : ℝ), D r.toNNReal w) =ᵐ[P] (fun w => ∑ j, I j s w) := by
    filter_upwards [(adaptedTimePrimitive_spec P D hDc).1, hU0] with w hd h0
    change U 0 w = Y 0 w at h0
    rw [h0, Fin.sum_univ_two]
    change Y 0 w+adaptedTimePrimitive D s w+I 0 s w+I 1 s w-Y 0 w-_ = _
    rw [hd s]; ring
  have hlocal j := MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_prefix_locality
    (hB j) ℱ (hBa j) (hind j) (K j) (fun t w => restartPhaseNoise j (Y t w))
    (hKa j) (fun t => (continuous_restartPhaseNoise j).comp_stronglyMeasurable (hYa t))
    (hKc j) (hYc.mono fun _ hc => (continuous_restartPhaseNoise j).comp hc)
  have hUY : ∀ᵐ w ∂P, ∀ s : ℝ≥0, s ≤ 1 → U s w = Y s w := by
    filter_upwards [heq, (adaptedTimePrimitive_spec P D hDc).1, ae_all_iff.2 hlocal] with w he hd hl
    intro s hs
    have hDint : (∫ r in Ioc (0 : ℝ) (s : ℝ), D r.toNNReal w) =
        ∫ r in Ioc (0 : ℝ) (s : ℝ), a*x/2*Real.exp (a*(r-1)/2)-a*Real.sin (Y r.toNNReal w) := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hr1 : r.toNNReal ≤ 1 := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hs
      dsimp only [D, V]
      rw [min_eq_left hr1]
      unfold SineBetaPhaseFinite.forcing
      rw [Real.coe_toNNReal _ hr.1.le,
        clampClock_eq ⟨(le_of_lt hr.1), hr.2.trans (show (s : ℝ) ≤ 1 from hs)⟩]
    have hI j : I j s w = scalarSourceIto B hB ℱ hBa hind Y hYa hYc j s w :=
      hl j s (fun r hr => by dsimp [K,V]; rw [min_eq_left (hr.trans hs)]) s le_rfl
    have hh := he s hs
    rw [Fin.sum_univ_two] at hh
    change Y 0 w+adaptedTimePrimitive D s w+I 0 s w+I 1 s w = Y s w
    rw [hd s, hDint, hI 0, hI 1]
    linarith
  let Cb : ℝ≥0 := ⟨forcingBound a x+|a|, by unfold SineBetaPhaseFinite.forcingBound; positivity⟩
  have hDb : ∀ᵐ w ∂P, ∀ t, ‖D t w‖ ≤ (Cb : ℝ) := by
    apply ae_of_all
    intro w t
    change ‖forcing a x (min t 1)-a*Real.sin (V t w)‖ ≤ forcingBound a x+|a|
    apply (norm_sub_le _ _).trans
    apply add_le_add (norm_forcing_le a x ((min t 1 : ℝ≥0) : ℝ))
    rw [norm_mul, Real.norm_eq_abs a]
    exact mul_le_of_le_one_right (abs_nonneg a) (by simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (V t w))
  have hKb j : ∀ᵐ w ∂P, ∀ t, ‖K j t w‖ ≤ ((2 : ℝ≥0) : ℝ) :=
    ae_of_all _ fun w t => restartPhaseNoise_norm_le j (V t w)
  have hE := expected_increment_of_bounded_derivatives B hB ℱ hBa hind hcross hjoint
    U D hUa hUc hDa hDc Cb hDb K hKa hKc (fun _ => 2) hKb hUI
    g dg ddg hgc hg hdg Dg Eg hd he T
  have hi : (fun w => g (U T w)-g (U 0 w)) =ᵐ[P] (fun w => g (Y T w)-g (Y 0 w)) :=
    hUY.mono fun w hw => by
      change g (U T w)-g (U 0 w) = _
      rw [hw T hT, hw 0 bot_le]
  refine ⟨hE.1.congr hi, ?_⟩
  constructor
  · rw [← integral_congr_ae hi, hE.2.1]
    congr 1
    · apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hr1 : r.toNNReal ≤ 1 := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hT
      apply integral_congr_ae
      filter_upwards [hUY] with w hw
      rw [hw r.toNNReal hr1]
      dsimp only [D,V]
      rw [min_eq_left hr1]
      unfold SineBetaPhaseFinite.forcing
      rw [Real.coe_toNNReal _ hr.1.le,
        SineBetaPhaseFinite.clampClock_eq ⟨hr.1.le, hr.2.trans (show (T : ℝ) ≤ 1 from hT)⟩]
    · congr 1
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      have hr1 : r.toNNReal ≤ 1 := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hT
      apply integral_congr_ae
      filter_upwards [hUY] with w hw
      rw [hw r.toNNReal hr1, Fin.sum_univ_two]
      dsimp only [K,V]
      rw [min_eq_left hr1]
      congr 1
      simpa [CanonicalPhaseFamily.restartPhaseNoise, pow_two] using
        phase_diffusion_sq (Y r.toNNReal w)
  · rw [← integral_congr_ae hi, hE.2.2]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r hr
    have hr1 : r.toNNReal ≤ 1 := (Real.toNNReal_le_iff_le_coe.2 hr.2).trans hT
    apply integral_congr_ae
    filter_upwards [hUY] with w hw
    rw [hw r.toNNReal hr1, Fin.sum_univ_two]
    dsimp only [D,K,V]
    rw [min_eq_left hr1]
    unfold SineBetaPhaseFinite.forcing
    rw [Real.coe_toNNReal _ hr.1.le,
      clampClock_eq ⟨hr.1.le, hr.2.trans (show (T : ℝ) ≤ 1 from hT)⟩]
    congr 1
    congr 1
    simpa [restartPhaseNoise, pow_two] using phase_diffusion_sq (Y r.toNNReal w)

/-- The exact regularized Palm-primitive expectation identity for an actual
finite source window, with no moment hypothesis on its initial phase. -/
theorem regularized_expected_increment
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => B j t w-B j s w) (borel ℝ)) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun w => B i t w-B i s w) (fun w => B j t w-B j s w) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => (B i t w-B i s w, B j t w-B j s w)) inferInstance) (ℱ s) P)
    (a x : ℝ) (Y : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w))
    (heq : ∀ᵐ w ∂P, ∀ t : ℝ≥0, t ≤ 1 → Y t w-Y 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), a*x/2*Real.exp (a*(r-1)/2)-a*Real.sin (Y r.toNNReal w)) =
      ∑ j, scalarSourceIto B hB ℱ hBa hind Y hYa hYc j t w)
    (ha : 0 ≤ a) {ε : ℝ} (hε : 0 < ε) (T : ℝ≥0) (hT : T ≤ 1) :
    Integrable (fun w => primitive a ε (Y T w)-primitive a ε (Y 0 w)) P ∧
    (∫ w, primitive a ε (Y T w)-primitive a ε (Y 0 w) ∂P) =
      ∫ r in Ioc (0:ℝ) (T:ℝ), ∫ w,
        (a*x/2*Real.exp (a*(r-1)/2))*density a ε (Y r.toNNReal w)+error a ε (Y r.toNNReal w) ∂P := by
  let Dg : ℝ≥0 := ⟨(2+ε)^a, Real.rpow_nonneg (by positivity) _⟩
  let Eg : ℝ≥0 := ⟨a*max (ε^(a-1)) ((2+ε)^(a-1)),
    mul_nonneg ha ((Real.rpow_nonneg hε.le _).trans (le_max_left _ _))⟩
  have hE := expected_increment_of_finite_source B hB ℱ hBa hind hcross hjoint
    a x Y hYa hYc heq (primitive a ε) (density a ε) (densityDerivative a ε)
    (primitive_contDiff a hε) (primitive_hasDerivAt a hε) (density_hasDerivAt a hε)
    Dg Eg (density_bound ha hε) (densityDerivative_bound ha hε) T hT
  refine ⟨hE.1, hE.2.2.trans ?_⟩
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  apply integral_congr_ae
  exact ae_of_all _ fun w => generator_cancellation a _ hε (Y r.toNNReal w)

/-- Analytic passage from the regularized identities to the unregularized Palm
primitive. Only the increment of the phase is assumed integrable. -/
theorem expected_increment_of_regularization
    (ℱ : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w))
    {a : ℝ} (ha : 0 < a) (force : ℝ → ℝ) (hforce : Continuous force)
    (T : ℝ≥0) (F : ℝ≥0) (hF : ∀ r ∈ Ioc (0:ℝ) (T:ℝ), ‖force r‖ ≤ (F:ℝ))
    (hinc : Integrable (fun w => Y T w-Y 0 w) P)
    (hreg : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∫ w, primitive a ε (Y T w)-primitive a ε (Y 0 w) ∂P) =
        ∫ r in Ioc (0:ℝ) (T:ℝ), ∫ w,
          force r*density a ε (Y r.toNNReal w)+error a ε (Y r.toNNReal w) ∂P) :
    Integrable (fun w => primitive a 0 (Y T w)-primitive a 0 (Y 0 w)) P ∧
    (∫ w, primitive a 0 (Y T w)-primitive a 0 (Y 0 w) ∂P) =
      ∫ r in Ioc (0:ℝ) (T:ℝ), force r*(∫ w, density a 0 (Y r.toNNReal w) ∂P) := by
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds] with ε hε hε1
    exact ⟨hε,hε1.le⟩
  have hYm t : StronglyMeasurable (Y t) := (hYa t).mono (ℱ.le t)
  have hLm ε (hε : 0 < ε) : AEStronglyMeasurable
      (fun w => primitive a ε (Y T w)-primitive a ε (Y 0 w)) P :=
    (((primitive_contDiff a hε).continuous.comp_stronglyMeasurable (hYm T)).sub
      ((primitive_contDiff a hε).continuous.comp_stronglyMeasurable (hYm 0))).aestronglyMeasurable
  have hLmi : AEStronglyMeasurable
      (fun w => primitive a 0 (Y T w)-primitive a 0 (Y 0 w)) P :=
    (((primitive_zero_continuous ha.le).comp_stronglyMeasurable (hYm T)).sub
      ((primitive_zero_continuous ha.le).comp_stronglyMeasurable (hYm 0))).aestronglyMeasurable
  have hbi : Integrable (fun w => (3:ℝ)^a*‖Y T w-Y 0 w‖) P := hinc.norm.const_mul _
  refine ⟨hbi.mono' hLmi (ae_of_all _ fun w => primitive_zero_increment_bound ha.le _ _), ?_⟩
  have hL := tendsto_integral_filter_of_dominated_convergence
    (fun w => (3:ℝ)^a*‖Y T w-Y 0 w‖)
    (he.mono fun ε hε => hLm ε hε.1)
    (he.mono fun ε hε => ae_of_all _ fun w => primitive_increment_bound ha.le hε.1 hε.2 _ _)
    hbi (ae_of_all _ fun w => (primitive_tendsto ha.le _).sub (primitive_tendsto ha.le _))
  let K := fun ε r w => force r*density a ε (Y r.toNNReal w)+error a ε (Y r.toNNReal w)
  let C : ℝ := (F:ℝ)*3^a+errorConstant a
  have hKbound ε (hε : 0 < ε) (hε1 : ε ≤ 1) r (hr : r ∈ Ioc (0:ℝ) (T:ℝ)) w : ‖K ε r w‖ ≤ C := by
    exact (norm_add_le _ _).trans (add_le_add
      (by rw [norm_mul]; exact mul_le_mul (hF r hr) (density_bound_three ha.le hε hε1 _) (norm_nonneg _) F.coe_nonneg)
      (abs_error_le_constant ha hε hε1 _))
  have hKm ε (hε : 0 < ε) (hε1 : ε ≤ 1) r : AEStronglyMeasurable (K ε r) P :=
    (((density_continuous a hε).comp_stronglyMeasurable (hYm _)).const_mul (force r) |>.add
      ((error_continuous a hε).comp_stronglyMeasurable (hYm _))).aestronglyMeasurable
  have hKexp ε (hε : 0 < ε) (hε1 : ε ≤ 1) : Continuous (fun r : ℝ => ∫ w, K ε r w ∂P) := by
    have hden := expected_test_continuous ℱ Y hYa hYc (density a ε) (density_continuous a hε)
      ⟨3^a, Real.rpow_nonneg (by norm_num) _⟩ (density_bound_three ha.le hε hε1)
    have herr := expected_test_continuous ℱ Y hYa hYc (error a ε) (error_continuous a hε)
      ⟨errorConstant a, errorConstant_nonneg ha.le⟩ (abs_error_le_constant ha hε hε1)
    have hdint t : Integrable (fun w => density a ε (Y t w)) P :=
      (integrable_const ((3:ℝ)^a)).mono'
        (((density_continuous a hε).comp_stronglyMeasurable (hYm t)).aestronglyMeasurable)
        (ae_of_all _ fun w => density_bound_three ha.le hε hε1 _)
    have heint t : Integrable (fun w => error a ε (Y t w)) P :=
      (integrable_const (errorConstant a)).mono'
        (((error_continuous a hε).comp_stronglyMeasurable (hYm t)).aestronglyMeasurable)
        (ae_of_all _ fun w => abs_error_le_constant ha hε hε1 _)
    convert (hforce.mul (hden.comp continuous_real_toNNReal)).add (herr.comp continuous_real_toNNReal) using 1
    funext r
    change (∫ w, force r*density a ε (Y r.toNNReal w)+error a ε (Y r.toNNReal w) ∂P) =
      force r*(∫ w, density a ε (Y r.toNNReal w) ∂P)+(∫ w, error a ε (Y r.toNNReal w) ∂P)
    rw [integral_add ((hdint _).const_mul _) (heint _), integral_const_mul]
  have hR := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict (Ioc (0:ℝ) (T:ℝ)))
    (fun _ => C)
    (he.mono fun ε hε => (hKexp ε hε.1 hε.2).aestronglyMeasurable)
    (he.mono fun ε hε => (ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => by
      simpa using
        norm_integral_le_of_norm_le_const (μ := P) (ae_of_all _ fun w => hKbound ε hε.1 hε.2 r hr w)))
    (integrable_const C)
    ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => by
      have hi := tendsto_integral_filter_of_dominated_convergence (fun _ => C)
        (he.mono fun ε hε => hKm ε hε.1 hε.2 r)
        (he.mono fun ε hε => ae_of_all _ fun w => hKbound ε hε.1 hε.2 r hr w)
        (integrable_const C) (ae_of_all _ fun w => by
          simpa only [mul_zero, add_zero] using
            (((density_tendsto ha.le _).mono_left nhdsWithin_le_nhds).const_mul (force r)).add (error_tendsto ha _))
      simpa only [integral_const_mul] using hi))
  have hReq : (fun ε => ∫ r in Ioc (0:ℝ) (T:ℝ), ∫ w, K ε r w ∂P) =ᶠ[𝓝[>] 0]
      (fun ε => ∫ w, primitive a ε (Y T w)-primitive a ε (Y 0 w) ∂P) :=
    he.mono fun ε hε => (hreg ε hε.1 hε.2).symm
  exact tendsto_nhds_unique hL (hR.congr' hReq)

/-- Palm-generator cancellation in expectation for the actual finite source
phase, after removal of ε. Only increments of the primitive are integrated. -/
theorem palm_expected_increment
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => B j t w-B j s w) (borel ℝ)) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun w => B i t w-B i s w) (fun w => B j t w-B j s w) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => (B i t w-B i s w, B j t w-B j s w)) inferInstance) (ℱ s) P)
    (a x : ℝ) (Y : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w))
    (heq : ∀ᵐ w ∂P, ∀ t : ℝ≥0, t ≤ 1 → Y t w-Y 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), a*x/2*Real.exp (a*(r-1)/2)-a*Real.sin (Y r.toNNReal w)) =
      ∑ j, scalarSourceIto B hB ℱ hBa hind Y hYa hYc j t w)
    (ha : 0 < a) (T : ℝ≥0) (hT : T ≤ 1) :
    Integrable (fun w => primitive a 0 (Y T w)-primitive a 0 (Y 0 w)) P ∧
    (∫ w, primitive a 0 (Y T w)-primitive a 0 (Y 0 w) ∂P) =
      ∫ r in Ioc (0:ℝ) (T:ℝ),
        (a*x/2*Real.exp (a*(r-1)/2))*(∫ w, density a 0 (Y r.toNNReal w) ∂P) := by
  have hi := expected_increment_of_finite_source B hB ℱ hBa hind hcross hjoint
    a x Y hYa hYc heq id (fun _ => 1) (fun _ => 0) contDiff_id
    (fun y => hasDerivAt_id y) (fun y => hasDerivAt_const y (1:ℝ))
    1 0 (fun y => by simp) (fun y => by simp) T hT
  have hinc : Integrable (fun w => Y T w-Y 0 w) P := by simpa only [id_eq] using hi.1
  refine expected_increment_of_regularization ℱ Y hYa hYc ha
    (fun r => a*x/2*Real.exp (a*(r-1)/2)) (by fun_prop) T
    ⟨forcingBound a x, by unfold forcingBound; positivity⟩ ?_ hinc ?_
  · intro r hr
    have he : SineBetaPhaseFinite.forcing a x r = a*x/2*Real.exp (a*(r-1)/2) := by
      unfold SineBetaPhaseFinite.forcing
      rw [clampClock_eq ⟨hr.1.le, hr.2.trans (show (T:ℝ) ≤ 1 from hT)⟩]
    rw [← he]
    exact norm_forcing_le a x r
  · intro ε hε hε1
    exact (regularized_expected_increment B hB ℱ hBa hind hcross hjoint
      a x Y hYa hYc heq ha.le hε T hT).2

/-- The Palm expectation identity between arbitrary times of the unit source
window. It does not require moments of the random initial angle. -/
theorem palm_expected_increment_between
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => B j t w-B j s w) (borel ℝ)) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun w => B i t w-B i s w) (fun w => B j t w-B j s w) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun w => (B i t w-B i s w, B j t w-B j s w)) inferInstance) (ℱ s) P)
    (a x : ℝ) (Y : ℝ≥0 → Ω → ℝ) (hYa : StronglyAdapted ℱ Y)
    (hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w))
    (heq : ∀ᵐ w ∂P, ∀ t : ℝ≥0, t ≤ 1 → Y t w-Y 0 w-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), a*x/2*Real.exp (a*(r-1)/2)-a*Real.sin (Y r.toNNReal w)) =
      ∑ j, scalarSourceIto B hB ℱ hBa hind Y hYa hYc j t w)
    (ha : 0 < a) (s t : ℝ≥0) (hst : s ≤ t) (ht : t ≤ 1) :
    Integrable (fun w => primitive a 0 (Y t w)-primitive a 0 (Y s w)) P ∧
    (∫ w, primitive a 0 (Y t w)-primitive a 0 (Y s w) ∂P) =
      ∫ r in Ioc (s:ℝ) (t:ℝ),
        (a*x/2*Real.exp (a*(r-1)/2))*(∫ w, density a 0 (Y r.toNNReal w) ∂P) := by
  have hs := palm_expected_increment B hB ℱ hBa hind hcross hjoint a x Y hYa hYc heq ha s (hst.trans ht)
  have ht' := palm_expected_increment B hB ℱ hBa hind hcross hjoint a x Y hYa hYc heq ha t ht
  have hi : (fun w => (primitive a 0 (Y t w)-primitive a 0 (Y 0 w))-
      (primitive a 0 (Y s w)-primitive a 0 (Y 0 w))) =ᵐ[P]
      (fun w => primitive a 0 (Y t w)-primitive a 0 (Y s w)) := ae_of_all _ fun w => by ring
  refine ⟨(ht'.1.sub hs.1).congr hi, ?_⟩
  rw [← integral_congr_ae hi, integral_sub ht'.1 hs.1, ht'.2, hs.2]
  have hd := expected_test_continuous ℱ Y hYa hYc (density a 0) (density_zero_continuous ha.le)
    ⟨3^a, Real.rpow_nonneg (by norm_num) _⟩ (density_zero_bound ha.le)
  have hc : Continuous (fun r : ℝ =>
      (a*x/2*Real.exp (a*(r-1)/2))*(∫ w, density a 0 (Y r.toNNReal w) ∂P)) :=
    (by fun_prop : Continuous (fun r : ℝ => a*x/2*Real.exp (a*(r-1)/2))).mul
      (hd.comp continuous_real_toNNReal)
  have hAdd := intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (μ := volume) 0 (s:ℝ))
    (hc.intervalIntegrable (μ := volume) (s:ℝ) (t:ℝ))
  rw [intervalIntegral.integral_of_le s.coe_nonneg,
    intervalIntegral.integral_of_le (show (s:ℝ) ≤ (t:ℝ) from hst),
    intervalIntegral.integral_of_le t.coe_nonneg] at hAdd
  linarith

end SineBetaBKT.PhasePalmPrimitive

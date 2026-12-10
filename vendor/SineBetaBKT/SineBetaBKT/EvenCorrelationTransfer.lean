module

public import SineBetaBKT.CorrelationDensity
public import SineBetaBKT.ConditionalBKT
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The dominated-convergence and scaling argument from the even-coupling inputs
to the real-axis coefficient identification in Proposition 4.2. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT

open MeasureTheory Filter Fourier Set
open scoped CompactlySupported Topology Asymptotics

/-- Product Lebesgue measure in the two correlation coordinates. -/
noncomputable def pairVolume : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume

instance : pairVolume.IsAddHaarMeasure := inferInstanceAs
  (((volume : Measure ℝ).prod volume).IsAddHaarMeasure)

/-- Push forward a two-point density by expanding both coordinates by c. -/
noncomputable def rawPairDensity (c : ℝ) (ρ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (c ^ 2)⁻¹ * ρ (c⁻¹ • z)

theorem continuous_rawPairDensity (c : ℝ) {ρ : ℝ × ℝ → ℝ} (hρ : Continuous ρ) :
    Continuous (rawPairDensity c ρ) :=
  continuous_const.mul (hρ.comp (continuous_const_smul _))

/-- Exact two-dimensional Jacobian, including the raw intensity factor. -/
theorem integral_rawPairDensity {c : ℝ} (hc : 0 < c) (f ρ : ℝ × ℝ → ℝ) :
    (∫ z, f z * rawPairDensity c ρ z ∂pairVolume) =
      ∫ z, f (c • z) * ρ z ∂pairVolume := by
  let g : ℝ × ℝ → ℝ := fun z => f (c • z) * ρ z
  have hfg : (fun z => f z * rawPairDensity c ρ z) = fun z => (c ^ 2)⁻¹ * g (c⁻¹ • z) := by
    funext z
    simp only [rawPairDensity, g, smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
    ring
  rw [hfg, integral_const_mul, Measure.integral_comp_inv_smul pairVolume]
  simp only [Module.finrank_prod, Module.finrank_self, one_add_one_eq_two, smul_eq_mul]
  rw [abs_of_nonneg (sq_nonneg c)]
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]

theorem rawPairDensity_at_scaled {c : ℝ} (hc : 0 < c) (ρ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) :
    c ^ 2 * rawPairDensity c ρ (c • z) = ρ z := by
  rw [rawPairDensity, smul_smul, inv_mul_cancel₀ hc.ne', one_smul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]

/-- A continuous pointwise limit of bounded finite kernels is the continuous
density seen by the compactly supported tests. -/
theorem continuous_density_eq_of_pointwise_and_test_limits
    {D : ℕ → ℝ × ℝ → ℝ} {ρ σ : ℝ × ℝ → ℝ}
    (hρ : Continuous ρ) (hσ : Continuous σ) (hm : ∀ n, Measurable (D n))
    (hdom : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ᵐ z ∂pairVolume, ‖D n z‖ ≤ C)
    (hpoint : ∀ᵐ z ∂pairVolume, Tendsto (fun n => D n z) atTop (𝓝 (σ z)))
    (htest : ∀ f : (ℝ × ℝ) →C_c ℝ, (∀ z, 0 ≤ f z) →
      Tendsto (fun n => ∫ z, f z * D n z ∂pairVolume) atTop
        (𝓝 (∫ z, f z * ρ z ∂pairVolume))) :
    ρ = σ := by
  obtain ⟨C, hC, hdom⟩ := hdom
  apply continuous_eq_of_nonneg_compact_integrals hρ hσ
  intro f hf
  have hint : Integrable (fun z => ‖f z‖ * C) pairVolume :=
    (f.continuous.norm.integrable_of_hasCompactSupport f.hasCompactSupport.norm).mul_const C
  have hconv := tendsto_integral_filter_of_dominated_convergence (μ := pairVolume)
    (fun z => ‖f z‖ * C)
    (Eventually.of_forall (fun n => (f.continuous.measurable.mul (hm n)).aestronglyMeasurable))
    (hdom.mono fun _ hn => hn.mono fun z hz => by
      change ‖f z * D _ z‖ ≤ ‖f z‖ * C
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    hint (hpoint.mono fun z hz => hz.const_mul (f z))
  exact tendsto_nhds_unique (htest f hf) hconv

/-- The two published finite-to-bulk inputs at even coupling, before identifying
their limits. The finite kernels use raw microscopic angles. -/
structure HasEvenCorrelationLimits (D : ℕ → ℕ → ℝ × ℝ → ℝ) (S : ℕ → ℝ → ℝ) : Prop where
  measurable : ∀ m N, Measurable (D m N)
  selberg_limit : ∀ m : ℕ, 4 ≤ m → ∀ z : ℝ × ℝ,
    Tendsto (fun N => D m N z) atTop (𝓝 (((2 * Real.pi) ^ 2)⁻¹ * S m (z.2 - z.1)))
  continuous_profile : ∀ m : ℕ, 4 ≤ m → Continuous (S m)
  tests : ∀ m : ℕ, 4 ≤ m → ∃ (P : Measure Configuration) (ρ : ℝ × ℝ → ℝ),
    IsSineBeta (2 * (m : ℝ)) P ∧ IsContinuousFactorialTwoPoint P ρ ∧
    (∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N → ∀ᵐ z ∂pairVolume, ‖D m N z‖ ≤ C) ∧
    ∀ f : (ℝ × ℝ) →C_c ℝ, (∀ z, 0 ≤ f z) →
      Tendsto (fun N => ∫ z, f z * D m N z ∂pairVolume) atTop
        (𝓝 (∫ z, f z * rawPairDensity (2 * Real.pi) ρ z ∂pairVolume))

/-- Forrester's leading term, with the envelope used in Proposition 4.2. -/
def HasForresterEvenLeadingTerm (S : ℕ → ℝ → ℝ) : Prop :=
  ∀ m : ℕ, 4 ≤ m →
    (fun x : ℝ => S m x - 1 -
      2 * Real.Gamma (1 + 1 / (m : ℝ)) ^ 2 * Real.cos x * x ^ (-decay (m : ℝ)))
      =o[atTop] (fun x : ℝ => x ^ (-decay (m : ℝ)))

/-- The real correlation series and the Selberg profile agree everywhere at positive
separation after the two published limits are identified. -/
theorem fourierSeries_eq_even_profile_sub_one
    {q : ℝ → ℝ → Modes} (hq : HasSineBetaFourierData q)
    {D : ℕ → ℕ → ℝ × ℝ → ℝ} {S : ℕ → ℝ → ℝ}
    (hlim : HasEvenCorrelationLimits D S) (m : ℕ) (hm : 4 ≤ m) {x : ℝ} (hx : 0 < x) :
    fourierSeries (m : ℝ) (q (m : ℝ) x) = S m x - 1 := by
  obtain ⟨P, ρ, hP, hρ, ⟨C, hC, hbound⟩, htest⟩ := hlim.tests m hm
  let c := 2 * Real.pi
  have hc : 0 < c := by dsimp [c]; positivity
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsel : Continuous (fun z : ℝ × ℝ => (c ^ 2)⁻¹ * S m (z.2 - z.1)) :=
    continuous_const.mul ((hlim.continuous_profile m hm).comp (continuous_snd.sub continuous_fst))
  have he : rawPairDensity c ρ = fun z => (c ^ 2)⁻¹ * S m (z.2 - z.1) :=
    continuous_density_eq_of_pointwise_and_test_limits (continuous_rawPairDensity c hρ.1)
      hsel (hlim.measurable m)
      ⟨C, hC, (eventually_ge_atTop (3 : ℕ)).mono hbound⟩
      (ae_of_all _ (hlim.selberg_limit m hm)) htest
  have hval : ρ (0, x / c) = S m x := by
    rw [← rawPairDensity_at_scaled hc ρ (0, x / c), he]
    have hcx : c * (x / c) = x := by field_simp [hc.ne']
    change c ^ 2 * ((c ^ 2)⁻¹ * S m (c * (x / c) - c * 0)) = _
    rw [hcx, mul_zero, sub_zero, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), one_mul]
  obtain ⟨_, _, _, hseries⟩ := hq (m : ℝ) hmpos
  have hs := hseries P hP ρ hρ (x / c) (div_pos hx hc)
  have hcx : 2 * Real.pi * (x / c) = x := by change c * (x / c) = x; field_simp [hc.ne']
  rw [hcx, truncated, hval] at hs
  exact hs.symm

/-- The external estimates now supply precisely the integer-asymptotic hypothesis
used by the conditional theorem. -/
theorem hasEvenCouplingAsymptotics_of_published_inputs
    {q : ℝ → ℝ → Modes} (hq : HasSineBetaFourierData q)
    {D : ℕ → ℕ → ℝ × ℝ → ℝ} {S : ℕ → ℝ → ℝ}
    (hlim : HasEvenCorrelationLimits D S) (hF : HasForresterEvenLeadingTerm S) :
    HasEvenCouplingAsymptotics q := by
  intro m hm
  refine (hF m hm).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [fourierSeries_eq_even_profile_sub_one hq hlim m hm hx]

end SineBetaBKT

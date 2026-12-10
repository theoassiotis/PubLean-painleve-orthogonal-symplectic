module

public import SineBetaBKT.CircularPalmBulkTests
public import SineBetaBKT.SelbergEvenInputs

/-! The ordinary compact factorial tests serve both the Palm identification
and the even-coupling comparison after the exact microscopic dilation. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter Set MeasureTheory
open scoped BigOperators CompactlySupported Topology

namespace SineBetaBKT

/-- Dilating the finite pair measure is the same as changing the scale
of each ordered labelled pair. -/
theorem map_circularPairMeasure_dilate (N : ℕ) (β r c : ℝ) :
    (circularPairMeasure N β r).map (fun z => c • z) = circularPairMeasure N β (c*r) := by
  have hc : Measurable (fun z : ℝ × ℝ => c • z) := (continuous_const_smul c).measurable
  unfold circularPairMeasure
  rw [Measure.map_finset_sum' hc.aemeasurable]
  apply Finset.sum_congr rfl
  intro p _
  rw [Measure.map_map hc (continuous_scaledPair r p).measurable]
  congr 1
  funext θ
  exact smul_smul c r (θ p.val.1, θ p.val.2)

private def dilatePairTest (c : ℝ) (hc : c ≠ 0) (f : (ℝ × ℝ) →C_c ℝ) : (ℝ × ℝ) →C_c ℝ where
  toContinuousMap := ⟨fun z => f (c • z), f.continuous.comp (continuous_const_smul c)⟩
  hasCompactSupport' := by
    apply HasCompactSupport.of_support_subset_isCompact
      (f.hasCompactSupport.image (continuous_const_smul c⁻¹))
    intro z hz
    change f (c • z) ≠ 0 at hz
    refine ⟨c • z, subset_tsupport f hz, ?_⟩
    change c⁻¹ • (c • z) = z
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- The unit-intensity compact factorial limit determines the raw
microscopic limit, with the two-coordinate Jacobian. -/
theorem tendsto_circularPairMeasure_raw_of_unit {β : ℝ} (hβ : 0 < β)
    {ρ : ℝ × ℝ → ℝ} (h : CircularPalm.HasCircularFactorialTestLimit β ρ)
    (f : (ℝ × ℝ) →C_c ℝ) (hf : ∀ z, 0 ≤ f z) :
    Tendsto (fun N : ℕ => ∫ z, f z ∂circularPairMeasure N β (N : ℝ)) atTop
      (𝓝 (∫ z, f z * rawPairDensity (2*Real.pi) ρ z ∂pairVolume)) := by
  let c := 2*Real.pi
  have hc : 0 < c := Real.two_pi_pos
  let g := dilatePairTest c hc.ne' f
  rw [integral_rawPairDensity hc (fun z => f z) ρ]
  change Tendsto _ atTop (𝓝 (∫ z, g z * ρ z ∂pairVolume))
  apply (h g (fun z => hf (c • z))).congr
  intro N
  rw [← integral_circularPairMeasure_unit hβ g]
  let r := (N : ℝ)/c
  have hcmap : Measurable (fun z : ℝ × ℝ => c • z) := (continuous_const_smul c).measurable
  have he : c*r = (N : ℝ) := by
    dsimp [r]
    field_simp
  change (∫ z, f (c • z) ∂circularPairMeasure N β r) = _
  calc
    _ = ∫ z, f z ∂((circularPairMeasure N β r).map (fun z => c • z)) :=
      (integral_map hcmap.aemeasurable
        (show AEStronglyMeasurable (fun z => f z) _ from f.continuous.aestronglyMeasurable)).symm
    _ = _ := by rw [map_circularPairMeasure_dilate, he]

/-- The remaining even-coupling inputs are existence of the bulk law
and density and a bound for the very same finite kernels used in the
Forrester pointwise limit. The compact-test limit is shared with the Palm route. -/
def HasEvenBulkLawsAndKernelBounds (D : ℕ → ℕ → ℝ × ℝ → ℝ) : Prop :=
  ∀ m : ℕ, 4 ≤ m → ∃ (P : Measure Configuration) (ρ : ℝ × ℝ → ℝ),
    IsSineBeta (2 * (m : ℝ)) P ∧ IsContinuousFactorialTwoPoint P ρ ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 3 ≤ N → ∀ᵐ z ∂pairVolume, ‖D m N z‖ ≤ C

theorem hasAssiotisNajnudelEvenPairConvergence_of_unit_tests
    {D : ℕ → ℕ → ℝ × ℝ → ℝ} (hBulk : HasEvenBulkLawsAndKernelBounds D)
    (hPair : ∀ a, 0 < a → ∀ (P : Measure Configuration), IsSineBeta (2*a) P →
      ∀ (ρ : ℝ × ℝ → ℝ), IsContinuousFactorialTwoPoint P ρ →
        CircularPalm.HasCircularFactorialTestLimit (2*a) ρ) :
    HasAssiotisNajnudelEvenPairConvergence D := by
  intro m hm
  obtain ⟨P,ρ,hP,hρ,hD⟩ := hBulk m hm
  have hm' : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  exact ⟨P,ρ,hP,hρ,hD,
    tendsto_circularPairMeasure_raw_of_unit (mul_pos two_pos hm') (hPair _ hm' P hP ρ hρ)⟩

end SineBetaBKT

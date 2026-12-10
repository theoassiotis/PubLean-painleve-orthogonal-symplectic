module

public import SineBetaBKT.CircularPairTestTransfer
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! A bound proved for a finite circular correlation kernel transfers to
any locally integrable representative of the exact same raw pair measure. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter MeasureTheory
open scoped CompactlySupported ContDiff

namespace SineBetaBKT

/-- Locally integrable densities with the same compact-test integrals
agree almost everywhere. -/
theorem ae_eq_of_compact_pair_tests
    {D E : ℝ × ℝ → ℝ} (hD : LocallyIntegrable D pairVolume)
    (hE : LocallyIntegrable E pairVolume)
    (h : ∀ f : (ℝ × ℝ) →C_c ℝ,
      (∫ z, f z*D z ∂pairVolume) = ∫ z, f z*E z ∂pairVolume) :
    D =ᵐ[pairVolume] E :=
  ae_eq_of_integral_contDiff_smul_eq hD hE fun f hf hs =>
    h ⟨⟨f,hf.continuous⟩,hs⟩

/-- The uniform bound for the Assiotis–Najnudel kernel can be applied to
the representative used in the Forrester pointwise limit once both
represent the same finite factorial measure. -/
theorem even_kernel_bound_transfer
    {D E : ℕ → ℕ → ℝ × ℝ → ℝ} (hF : HasForresterEvenScaling D)
    (hD : ∀ m N : ℕ, 4 ≤ m → 3 ≤ N → LocallyIntegrable (D m N) pairVolume)
    (hE : ∀ m N : ℕ, 4 ≤ m → 3 ≤ N → LocallyIntegrable (E m N) pairVolume)
    (hRep : ∀ m N : ℕ, 4 ≤ m → 3 ≤ N → ∀ f : (ℝ × ℝ) →C_c ℝ,
      (∫ z, f z ∂circularPairMeasure N (2*(m:ℝ)) (N:ℝ)) =
        ∫ z, f z*E m N z ∂pairVolume)
    {m : ℕ} (hm : 4 ≤ m) {C : ℝ} (hB : ∀ N : ℕ, 3 ≤ N →
      ∀ᵐ z ∂pairVolume, ‖E m N z‖ ≤ C) :
    ∀ N : ℕ, 3 ≤ N → ∀ᵐ z ∂pairVolume, ‖D m N z‖ ≤ C := by
  intro N hN
  have hEq := ae_eq_of_compact_pair_tests (hD m N hm hN) (hE m N hm hN)
    (fun f => (hF.represents m N hm hN f).symm.trans (hRep m N hm hN f))
  filter_upwards [hEq,hB N hN] with z hz hBound
  simpa only [hz] using hBound

end SineBetaBKT

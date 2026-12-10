module

public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The strict two-point inequality at the end of Lemma 2.14 of
arXiv:2005.13961v2. The variance formula and the existence of the conditional
projection are separate inputs to that application. -/

open Filter MeasureTheory

namespace JointMoments

@[expose] public noncomputable section

private theorem ae_off_diagonal : ∀ᵐ z : ℝ × ℝ ∂(volume : Measure ℝ).prod volume, z.1 ≠ z.2 := by
  rw [ae_iff]
  have he : {z : ℝ × ℝ | ¬ z.1 ≠ z.2} = {z : ℝ × ℝ | z.1 = z.2} := by
    ext z
    simp
  rw [he, Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have h (x : ℝ) : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} = {x} := by
    ext y
    simp [eq_comm]
  simp only [h, measure_singleton, lintegral_zero]

/-- For a nonzero symmetric kernel, the two-point term is strictly less
than the diagonal-weighted term. Equality would force the kernel to be
supported on the Lebesgue-null diagonal. -/
theorem twoPointKernel_strict_inequality (K : ℝ × ℝ → ℝ)
    (hsym : ∀ z, K z.swap = K z)
    (hnonzero : ¬ K =ᵐ[(volume : Measure ℝ).prod volume] 0)
    (hsq : Integrable (fun z => z.1 ^ 2 * K z ^ 2) ((volume : Measure ℝ).prod volume))
    (hcross : Integrable (fun z => z.1 * z.2 * K z ^ 2) ((volume : Measure ℝ).prod volume)) :
    (∫ z, z.1 * z.2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume) <
      ∫ z, z.1 ^ 2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let f := fun z : ℝ × ℝ => z.1 ^ 2 * K z ^ 2
  let g := fun z : ℝ × ℝ => z.2 ^ 2 * K z ^ 2
  let q := fun z : ℝ × ℝ => z.1 * z.2 * K z ^ 2
  let v := fun z : ℝ × ℝ => (z.1 - z.2) ^ 2 * K z ^ 2
  have hSwap : MeasurePreserving Prod.swap μ μ := Measure.measurePreserving_swap
  have hg : g = f ∘ Prod.swap := by
    funext z
    simp [f, g, hsym]
  have hgi : Integrable g μ := by
    rw [hg]
    exact (hSwap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).2 hsq
  have hEq : (∫ z, g z ∂μ) = ∫ z, f z ∂μ := by
    rw [hg]
    exact hSwap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding f
  have hv : v = fun z => f z + g z - 2 * q z := by
    funext z
    unfold v f g q
    ring
  have hi : Integrable v μ := by
    rw [hv]
    exact (hsq.add hgi).sub (hcross.const_mul 2)
  have hNonneg : ∀ z, 0 ≤ v z := by intro z; unfold v; positivity
  have hPos : 0 < ∫ z, v z ∂μ := by
    by_contra! hNonpos
    have he := (integral_eq_zero_iff_of_nonneg hNonneg hi).mp
      (le_antisymm hNonpos (integral_nonneg hNonneg))
    apply hnonzero
    filter_upwards [he, ae_off_diagonal] with z hz hoff
    change (z.1 - z.2) ^ 2 * K z ^ 2 = 0 at hz
    change K z = 0
    by_contra! hK
    exact (pow_ne_zero _ hK) ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hoff)))
  have hfi : Integrable f μ := hsq
  have hqi : Integrable q μ := hcross
  have hIntegral : (∫ z, v z ∂μ) = (∫ z, f z ∂μ) + (∫ z, g z ∂μ) -
      2 * ∫ z, q z ∂μ := by
    calc
      _ = (∫ z, f z + g z ∂μ) - (∫ z, 2 * q z ∂μ) := by
        rw [hv]
        exact integral_sub (hfi.add hgi) (hqi.const_mul 2)
      _ = _ := by rw [show (∫ z, f z + g z ∂μ) = _ from integral_add hfi hgi, integral_const_mul]
  change (∫ z, q z ∂μ) < ∫ z, f z ∂μ
  rw [hIntegral, hEq] at hPos
  linarith

end
end JointMoments

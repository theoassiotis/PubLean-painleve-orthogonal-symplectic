import JointMoments.ExteriorL2Operator
import JointMoments.ExteriorVoid
import JointMoments.HuaPickrellProjection

/-! The actual exterior diagonal bound in AKW (20) yields the operator-norm
hypothesis in Bufetov's Proposition 2.5, once the infinite projection is
realized by the Hua–Pickrell integral kernel. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace JointMoments
noncomputable section

/-- The indicator of the open interval used in the conditioning argument. -/
def huaPickrellInsideProjection (R : ℝ) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  indicatorOnL2 {x : ℝ | |x| < R} (isOpen_lt continuous_abs continuous_const).measurableSet

private theorem ae_abs_ne_of_pos {R : ℝ} (hR : 0 < R) : ∀ᵐ x : ℝ ∂volume, |x| ≠ R := by
  have h₁ : ∀ᵐ x : ℝ ∂volume, x ≠ R := by simp [ae_iff]
  have h₂ : ∀ᵐ x : ℝ ∂volume, x ≠ -R := by simp [ae_iff]
  filter_upwards [h₁, h₂] with x hx hnx
  intro he
  rcases (abs_eq hR.le).mp he with he | he
  · exact hx he
  · exact hnx he

private theorem integrableOn_huaPickrell_diagonal_exterior {s R : ℝ} (hR : 0 < R)
    (htrace : (∫⁻ x in {x : ℝ | R < |x|}, ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1)
    (hD : ∀ᵐ x : ℝ ∂volume, 0 ≤ huaPickrellKernel s x x) :
    IntegrableOn (fun x : ℝ => huaPickrellKernel s x x) {x : ℝ | |x| < R}ᶜ ∧
      (∫ x in {x : ℝ | |x| < R}ᶜ, huaPickrellKernel s x x) < 1 := by
  let A := {x : ℝ | |x| < R}
  let D : ℝ → ℝ := fun x => huaPickrellKernel s x x
  have hr : Aᶜ =ᵐ[volume] {x : ℝ | R < |x|} := by
    filter_upwards [ae_abs_ne_of_pos hR] with x hx
    apply propext
    change (¬ |x| < R) ↔ R < |x|
    exact ⟨fun h => lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hx), fun h => not_lt_of_ge h.le⟩
  have hm : Measurable D := by
    simp only [D, huaPickrellKernel_eq_isde]
    apply measurable_of_continuousOn_compl_singleton (0 : ℝ)
    exact (ISDE.continuousOn_huaPickrellBesselKernel s).comp
      (continuous_id.prodMk continuous_id).continuousOn (fun _ hx => ⟨hx, hx⟩)
  have hD₀ : ∀ᵐ x ∂(volume.restrict Aᶜ), 0 ≤ D x :=
    Measure.restrict_le_self.absolutelyContinuous.ae_le hD
  have hb : (∫⁻ x in Aᶜ, ENNReal.ofReal (D x)) < 1 := by
    rw [Measure.restrict_congr_set hr]
    simpa only [D, huaPickrellKernel_eq_isde] using htrace
  have hi : IntegrableOn D Aᶜ := (lintegral_ofReal_ne_top_iff_integrable
    hm.aestronglyMeasurable hD₀).mp (ne_of_lt (hb.trans (by simp)))
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hD₀, ← ENNReal.ofReal_one,
    ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0 : ℝ) < 1)] at hb
  exact hb

/-- For the literal Hua–Pickrell kernel, the exterior norm is strictly
below one at the radius from (20). The conclusion uses only the checked
row-square inequality and the integral action of the supplied operator. -/
theorem norm_huaPickrell_exteriorOperator_lt_one {s R : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (hR : 0 < R)
    (htrace : (∫⁻ x in {x : ℝ | R < |x|}, ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1)
    (P : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (haction : ∀ f : Lp ℝ 2 (volume : Measure ℝ),
      P f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel s x y * f y) :
    ‖(1 - huaPickrellInsideProjection R) * P‖ < 1 := by
  have hrow : ∀ᵐ x : ℝ ∂volume,
      MemLp (huaPickrellKernel s x) 2 volume ∧
      (∫ y, huaPickrellKernel s x y ^ 2) ≤ huaPickrellKernel s x x := by
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff]] with x hx
    have hi := integrable_huaPickrellKernel_row_sq s hs hx
    have hle := lintegral_huaPickrellKernel_row_sq_le s hs hx
    have hD₀ : 0 ≤ huaPickrellKernel s x x := by
      have hn := ISDE.huaPickrellCorrelation_nonneg_of_kernelLimit
        (ISDE.huaPickrellKernelLimit s (by linarith)) (y := fun _ : Fin 1 => x) (fun _ => hx)
      change 0 ≤ Matrix.det (fun _ _ : Fin 1 => ISDE.huaPickrellBesselKernel s x x) at hn
      rwa [huaPickrellKernel_eq_isde,
        ← Matrix.det_fin_one (fun _ _ : Fin 1 => ISDE.huaPickrellBesselKernel s x x)]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)] at hle
    exact ⟨memLp_huaPickrellKernel_row s hs hx, (ENNReal.ofReal_le_ofReal_iff hD₀).mp hle⟩
  have hn : ∀ᵐ x : ℝ ∂volume, 0 ≤ huaPickrellKernel s x x :=
    hrow.mono fun x hx => (integral_nonneg fun _ => sq_nonneg _).trans hx.2
  obtain ⟨hInt, hlt⟩ := integrableOn_huaPickrell_diagonal_exterior hR htrace hn
  have hnb := norm_exterior_kernelOperator_le {x : ℝ | |x| < R}
    (isOpen_lt continuous_abs continuous_const).measurableSet P (huaPickrellKernel s)
    (fun x => huaPickrellKernel s x x) haction hrow hInt
  apply hnb.trans_lt
  exact (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2 (by simpa using hlt)

end
end JointMoments

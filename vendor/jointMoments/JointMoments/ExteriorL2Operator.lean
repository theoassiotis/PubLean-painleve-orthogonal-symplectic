import JointMoments.ConditionalProjection
import Mathlib.MeasureTheory.Function.L2Space

/-! The exterior operator-norm estimate in Lemma 2.14 of AKW. A squared-row
bound on the original kernel and the exterior diagonal integral control the
one-sided exterior operator by Cauchy–Schwarz. -/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace JointMoments
noncomputable section

variable {α : Type*} [MeasurableSpace α] {m : Measure α}

private theorem norm_sq_lp_two (u : Lp ℝ 2 m) : ‖u‖ ^ 2 = ∫ x, u x ^ 2 ∂m := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [RCLike.inner_apply, RCLike.conj_to_real, pow_two]

private def indicatorOnL2Linear (A : Set α) (hA : MeasurableSet A) :
    Lp ℝ 2 m →ₗ[ℝ] Lp ℝ 2 m where
  toFun f := (MemLp.indicator hA.nullMeasurableSet (Lp.memLp f)).toLp (A.indicator f)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (MemLp.indicator hA.nullMeasurableSet (Lp.memLp (f + g))),
      MemLp.coeFn_toLp (MemLp.indicator hA.nullMeasurableSet (Lp.memLp f)),
      MemLp.coeFn_toLp (MemLp.indicator hA.nullMeasurableSet (Lp.memLp g)), Lp.coeFn_add f g,
      Lp.coeFn_add
        ((MemLp.indicator hA.nullMeasurableSet (Lp.memLp f)).toLp (A.indicator f))
        ((MemLp.indicator hA.nullMeasurableSet (Lp.memLp g)).toLp (A.indicator g))] with x h₁ h₂ h₃ h₄ h₅
    by_cases hx : x ∈ A <;> simp_all [Set.indicator, Pi.add_apply]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (MemLp.indicator hA.nullMeasurableSet (Lp.memLp (c • f))),
      MemLp.coeFn_toLp (MemLp.indicator hA.nullMeasurableSet (Lp.memLp f)), Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((MemLp.indicator hA.nullMeasurableSet (Lp.memLp f)).toLp (A.indicator f))]
      with x h₁ h₂ h₃ h₄
    by_cases hx : x ∈ A <;> simp_all [Set.indicator, Pi.smul_apply]

private theorem indicatorOnL2Linear_apply_ae (A : Set α) (hA : MeasurableSet A) (f : Lp ℝ 2 m) :
    indicatorOnL2Linear A hA f =ᵐ[m] A.indicator f :=
  MemLp.coeFn_toLp (MemLp.indicator hA.nullMeasurableSet (Lp.memLp f))

/-- Multiplication by a measurable indicator, as an operator on real `L²`. -/
def indicatorOnL2 (A : Set α) (hA : MeasurableSet A) : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m :=
  (indicatorOnL2Linear A hA).mkContinuous 1 (by
    intro f
    rw [one_mul]
    have hSq : ‖indicatorOnL2Linear A hA f‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      rw [norm_sq_lp_two, norm_sq_lp_two]
      refine integral_mono_ae
        ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _))
        ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)) ?_
      filter_upwards [indicatorOnL2Linear_apply_ae A hA f] with x hx
      by_cases h : x ∈ A <;> simp [hx, h, Set.indicator, sq_nonneg]
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _) hSq)

theorem indicatorOnL2_apply_ae (A : Set α) (hA : MeasurableSet A) (f : Lp ℝ 2 m) :
    indicatorOnL2 A hA f =ᵐ[m] A.indicator f :=
  indicatorOnL2Linear_apply_ae A hA f

theorem indicatorOnL2_mul_self (A : Set α) (hA : MeasurableSet A) :
    (indicatorOnL2 (m := m) A hA) * indicatorOnL2 A hA = indicatorOnL2 A hA := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [indicatorOnL2_apply_ae A hA f, indicatorOnL2_apply_ae A hA (indicatorOnL2 A hA f)]
    with x hx hy
  change indicatorOnL2 A hA (indicatorOnL2 A hA f) x = indicatorOnL2 A hA f x
  by_cases h : x ∈ A <;> simp [hx, hy, h, Set.indicator]

theorem indicatorOnL2_star (A : Set α) (hA : MeasurableSet A) :
    star (indicatorOnL2 (m := m) A hA) = indicatorOnL2 A hA := by
  let Q : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m := indicatorOnL2 A hA
  change Q.adjoint = Q
  apply ContinuousLinearMap.ext
  intro f
  apply ext_inner_right ℝ
  intro g
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [L2.inner_def, RCLike.inner_apply, RCLike.conj_to_real]
  apply integral_congr_ae
  filter_upwards [indicatorOnL2_apply_ae A hA f, indicatorOnL2_apply_ae A hA g] with x hxf hxg
  change Q g x * f x = g x * Q f x
  change Q f x = A.indicator f x at hxf
  change Q g x = A.indicator g x at hxg
  by_cases h : x ∈ A <;> simp [hxf, hxg, h, Set.indicator]

/-- The complement indicator acts as `1-Q` on `L²`. -/
theorem one_sub_indicatorOnL2_apply_ae (A : Set α) (hA : MeasurableSet A) (f : Lp ℝ 2 m) :
    ((1 - indicatorOnL2 A hA) f : Lp ℝ 2 m) =ᵐ[m] Aᶜ.indicator f := by
  change ⇑(f - indicatorOnL2 A hA f) =ᵐ[m] _
  filter_upwards [Lp.coeFn_sub f (indicatorOnL2 A hA f), indicatorOnL2_apply_ae A hA f]
    with x hxf hxg
  rw [hxf, Pi.sub_apply, hxg]
  by_cases h : x ∈ A <;> simp [h, Set.indicator]

/-- The exterior operator norm is bounded by the square root of the exterior
diagonal integral. The operator is supplied with its actual kernel action. -/
theorem norm_exterior_kernelOperator_le (A : Set α) (hA : MeasurableSet A)
    (P : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m) (K : α → α → ℝ) (D : α → ℝ)
    (haction : ∀ f : Lp ℝ 2 m, P f =ᵐ[m] fun x => ∫ y, K x y * f y ∂m)
    (hrow : ∀ᵐ x ∂m, MemLp (K x) 2 m ∧ (∫ y, K x y ^ 2 ∂m) ≤ D x)
    (hD : IntegrableOn D Aᶜ m) :
    ‖(1 - indicatorOnL2 A hA) * P‖ ≤ Real.sqrt (∫ x in Aᶜ, D x ∂m) := by
  let Q : Lp ℝ 2 m →L[ℝ] Lp ℝ 2 m := indicatorOnL2 A hA
  have hD₀ : ∀ᵐ x ∂m, 0 ≤ D x := hrow.mono fun x hx =>
    (integral_nonneg fun _ => sq_nonneg _).trans hx.2
  have hDint₀ : 0 ≤ ∫ x in Aᶜ, D x ∂m := integral_nonneg_of_ae
    (Measure.restrict_le_self.absolutelyContinuous.ae_le hD₀)
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
  have hF : ∀ᵐ x ∂m, (((1 - Q) (P f) : Lp ℝ 2 m) x) ^ 2 ≤
      Aᶜ.indicator (fun x => D x * ‖f‖ ^ 2) x := by
    filter_upwards [one_sub_indicatorOnL2_apply_ae A hA (P f), haction f, hrow]
      with x hx hfx hrowx
    rw [hx]
    by_cases h : x ∈ Aᶜ
    · rw [indicator_of_mem h, indicator_of_mem h, hfx]
      obtain ⟨hr, hb⟩ := hrowx
      let r := hr.toLp (K x)
      have hInner : ⟪r, f⟫_ℝ = ∫ y, K x y * f y ∂m := by
        rw [L2.inner_def]
        apply integral_congr_ae
        filter_upwards [MemLp.coeFn_toLp hr] with y hy
        simp [RCLike.inner_apply, r, hy, mul_comm]
      have hNorm : ‖r‖ ^ 2 = ∫ y, K x y ^ 2 ∂m := by
        rw [norm_sq_lp_two]
        apply integral_congr_ae
        filter_upwards [MemLp.coeFn_toLp hr] with y hy
        exact congrArg (· ^ 2) hy
      rw [← hInner, ← sq_abs ⟪r, f⟫_ℝ]
      calc
        _ ≤ (‖r‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
        _ = ‖r‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ _
        _ ≤ D x * ‖f‖ ^ 2 := by grw [hNorm, hb]
    · simp only [indicator_of_notMem h, zero_pow (by decide : 2 ≠ 0), le_refl]
  have hsq : ‖(1 - Q) (P f)‖ ^ 2 ≤ (∫ x in Aᶜ, D x ∂m) * ‖f‖ ^ 2 := by
    rw [norm_sq_lp_two, ← integral_mul_const, ← integral_indicator hA.compl]
    exact integral_mono_ae
      ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable _)).mp (Lp.memLp _))
      ((integrable_indicator_iff hA.compl).mpr (hD.mul_const _)) hF
  change ‖(1 - Q) (P f)‖ ≤ _
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [mul_pow, Real.sq_sqrt hDint₀]
  exact hsq

end
end JointMoments

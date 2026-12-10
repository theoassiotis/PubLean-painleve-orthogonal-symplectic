import JointMoments.HuaPickrellExteriorOperator
import Mathlib.MeasureTheory.Function.L2Space

/-! The actual infinite Hua--Pickrell kernel operator is nonzero. -/

open MeasureTheory Set
open scoped ENNReal

namespace JointMoments
noncomputable section

/-- Any bounded operator whose action is the literal Hua--Pickrell kernel
integral almost everywhere is nonzero. The diagonal lower bound supplies a
positive square on which a constant interval test vector has positive image. -/
theorem huaPickrellKernelOperator_ne_zero {s : ℝ} (hs : -(1 / 2 : ℝ) < s)
    (P : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (haction : ∀ f : Lp ℝ 2 (volume : Measure ℝ),
      P f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel s x y * f y) :
    P ≠ 0 := by
  obtain ⟨ε, C, hε, hC, hdiag⟩ :=
    ISDE.exists_huaPickrellBesselKernel_diagonal_lower s (by linarith)
  let x₀ : ℝ := ε / 2
  have hx₀ : 0 < x₀ := by dsimp [x₀]; positivity
  have hx₀ne : x₀ ≠ 0 := ne_of_gt hx₀
  have hx₀ε : |x₀| ≤ ε := by rw [abs_of_pos hx₀]; dsimp [x₀]; linarith
  have hK₀ : 0 < huaPickrellKernel s x₀ x₀ := by
    rw [huaPickrellKernel_eq_isde]
    have h := hdiag x₀ (abs_pos.mpr hx₀ne) hx₀ε
    have hpos : 0 < C / x₀ ^ 2 := div_pos hC (by positivity)
    exact hpos.trans_le h
  have hcont : ContinuousAt (fun p : ℝ × ℝ => huaPickrellKernel s p.1 p.2)
      (x₀, x₀) := by
    simpa only [huaPickrellKernel_eq_isde] using
      ISDE.continuousAt_huaPickrellBesselKernel s hx₀ne hx₀ne
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont (huaPickrellKernel s x₀ x₀ / 2)
    (by positivity)
  let r : ℝ := min (x₀ / 2) (δ / 2)
  have hr : 0 < r := by dsimp [r]; positivity
  let a : ℝ := x₀ - r
  let b : ℝ := x₀ + r
  let I : Set ℝ := Icc a b
  have ha : 0 < a := by
    dsimp [a]
    have hrx := min_le_left (x₀ / 2) (δ / 2)
    linarith
  have hab : a < b := by dsimp [a, b]; linarith
  have hI : MeasurableSet I := measurableSet_Icc
  have hImeasure : volume I ≠ ⊤ := by
    exact isCompact_Icc.measure_ne_top
  have hIpositive : 0 < volume I := by
    rw [show I = Icc a b by rfl, Real.volume_Icc]
    positivity
  have hclose_xy {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
      dist (x, y) (x₀, x₀) < δ := by
    have hxlo : a ≤ x := hx.1
    have hxhi : x ≤ b := hx.2
    have hylo : a ≤ y := hy.1
    have hyhi : y ≤ b := hy.2
    have hxd : dist x x₀ ≤ r := by
      rw [Real.dist_eq]
      dsimp [a, b] at hxlo hxhi ⊢
      rw [abs_le]
      constructor <;> linarith
    have hyd : dist y x₀ ≤ r := by
      rw [Real.dist_eq]
      dsimp [a, b] at hylo hyhi ⊢
      rw [abs_le]
      constructor <;> linarith
    have hrδ : r < δ := by
      dsimp [r]
      exact (min_le_right _ _).trans_lt (by linarith)
    rw [Prod.dist_eq]
    exact max_lt_iff.mpr ⟨lt_of_le_of_lt hxd hrδ, lt_of_le_of_lt hyd hrδ⟩
  have hKlower {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
      huaPickrellKernel s x y > huaPickrellKernel s x₀ x₀ / 2 := by
    have hc := hclose (hclose_xy hx hy)
    have hc' : |huaPickrellKernel s x y - huaPickrellKernel s x₀ x₀| <
        huaPickrellKernel s x₀ x₀ / 2 := by
      simpa [Real.dist_eq] using hc
    rw [abs_lt] at hc'
    linarith
  let f : Lp ℝ 2 (volume : Measure ℝ) := indicatorConstLp 2 hI hImeasure 1
  have hf : f =ᵐ[volume] I.indicator (fun _ : ℝ => (1 : ℝ)) :=
    indicatorConstLp_coeFn (p := 2) (μ := volume) (s := I) (hs := hI)
      (hμs := hImeasure) (c := (1 : ℝ))
  have hpos_integral : ∀ x ∈ I,
      0 < ∫ y, huaPickrellKernel s x y * f y := by
    intro x hx
    have hxne : x ≠ 0 := ne_of_gt (lt_of_lt_of_le ha hx.1)
    have hKcont : ContinuousOn (fun y : ℝ => huaPickrellKernel s x y) I := by
      convert (ISDE.continuousOn_huaPickrellBesselKernel s).comp
          (continuous_const.prodMk continuous_id).continuousOn
        (fun y (hy : y ∈ I) => ⟨hxne, ne_of_gt (lt_of_lt_of_le ha hy.1)⟩)
        using 1
      ext y
      simp only [Function.comp_apply, id_eq, huaPickrellKernel_eq_isde]
    have hIntOn : IntegrableOn (fun y : ℝ => huaPickrellKernel s x y) I :=
      hKcont.integrableOn_compact isCompact_Icc
    have hEq : (fun y : ℝ => huaPickrellKernel s x y * f y) =ᵐ[volume]
        I.indicator (fun y => huaPickrellKernel s x y) := by
      filter_upwards [hf] with y hy
      by_cases hyI : y ∈ I <;> simp [hy, hyI, Set.indicator]
    have hKInt : Integrable (I.indicator (fun y => huaPickrellKernel s x y)) volume :=
      (integrable_indicator_iff hI).2 hIntOn
    have hConstInt : Integrable (I.indicator (fun _ : ℝ => huaPickrellKernel s x₀ x₀ / 2)) volume :=
      (integrable_indicator_iff hI).2 (integrableOn_const hImeasure)
    have hbound : ∀ᵐ y ∂volume,
        I.indicator (fun _ : ℝ => huaPickrellKernel s x₀ x₀ / 2) y ≤
          I.indicator (fun y => huaPickrellKernel s x y) y := by
      filter_upwards [] with y
      by_cases hy : y ∈ I
      · simp only [indicator_of_mem hy]
        exact le_of_lt (hKlower hx hy)
      · simp [hy]
    have hIntLower := integral_mono_ae hConstInt hKInt hbound
    rw [integral_congr_ae hEq]
    calc
      0 < volume.real I * (huaPickrellKernel s x₀ x₀ / 2) := by
        exact mul_pos (ENNReal.toReal_pos hIpositive.ne' hImeasure) (by positivity)
      _ = ∫ y, I.indicator (fun _ : ℝ => huaPickrellKernel s x₀ x₀ / 2) y := by
        rw [integral_indicator_const (huaPickrellKernel s x₀ x₀ / 2) hI]
        simp [smul_eq_mul]
      _ ≤ ∫ y, I.indicator (fun y => huaPickrellKernel s x y) y := hIntLower
  intro hP
  have hPf : P f = 0 := by rw [hP]; simp
  have hPae : (P f : ℝ → ℝ) =ᵐ[volume] 0 := by
    rw [hPf]
    filter_upwards [] with x
    simp
  have hzero : (fun x : ℝ => ∫ y, huaPickrellKernel s x y * f y) =ᵐ[volume] 0 := by
    filter_upwards [haction f, hPae] with x hx hp
    rw [← hx, hp]
  have hnot : ∀ᵐ x ∂volume, x ∉ I := by
    filter_upwards [hzero] with x hx
    intro hxI
    exact (ne_of_gt (hpos_integral x hxI)) hx
  have hIzero : volume I = 0 := (measure_eq_zero_iff_ae_notMem).2 hnot
  exact (ne_of_gt hIpositive) hIzero

end
end JointMoments

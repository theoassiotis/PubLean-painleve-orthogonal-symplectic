import PainleveOrthogonalSymplectic.RHOriginMassRecurrence

/-! The exact Volterra equation for the negative-shape origin mass. -/

open Filter MeasureTheory Real Set
open scoped Topology

noncomputable section
namespace PainleveOrthogonalSymplectic

/-- The regular-singular equation in divergence form. For a negative
shape, its right-hand side is locally integrable at the origin. -/
theorem hasDerivAt_rhOriginMass_weightedDeriv (a : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y => y^(-a) * deriv (rhOriginMass a) y)
      (2*x^(-a-1)*rhOriginMass a x) x := by
  have he : (fun y => -2*rhOriginMass (a-1) y) =ᶠ[𝓝 x] deriv (rhOriginMass a) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact (hasDerivAt_rhOriginMass a hy).deriv.symm
  have h₂ := ((hasDerivAt_rhOriginMass (a-1) hx).const_mul (-2)).congr_of_eventuallyEq he.symm
  have hOde := rhOriginMass_ode a hx
  rw [iteratedDeriv_succ,iteratedDeriv_one,h₂.deriv] at hOde
  have hMul := (Real.hasDerivAt_rpow_const (p := -a) (Or.inl hx.ne')).mul h₂
  convert hMul using 1
  have hSecond : -2 * (-2 * rhOriginMass (a-1-1) x) =
      (a * deriv (rhOriginMass a) x + 2 * rhOriginMass a x) / x :=
    (eq_div_iff hx.ne').mpr (by linarith)
  rw [hSecond,Real.rpow_sub hx (-a) 1,Real.rpow_one]
  ring

/-- For negative nonintegral shape the exact origin mass is a constant
plus its fractional homogeneous term and a regular Volterra integral.
The power of the inner weight is integrable precisely on this range. -/
theorem exists_rhOriginMass_negative_volterra {a : ℝ} (ha : -1 < a) (ha₀ : a < 0) :
    ∃ c : ℝ, ∀ x ∈ Ioc (0 : ℝ) 1,
      rhOriginMass a x = Real.Gamma (a+1) + c/(a+1)*x^(a+1) +
        ∫ t in 0..x, t^a * (∫ y in 0..t, 2*y^(-a-1)*rhOriginMass a y) := by
  let F := rhOriginMass a
  let W (x : ℝ) := x^(-a) * deriv F x
  let J (y : ℝ) := 2*y^(-a-1)*F y
  let T (x : ℝ) := ∫ y in 0..x, J y
  have hFcont := continuousOn_rhOriginMass_nonneg ha
  have hJ : IntervalIntegrable J volume 0 1 := by
    apply ((intervalIntegral.intervalIntegrable_rpow' (r := -a-1) (by linarith)
      (a := 0) (b := 1)).const_mul 2).mul_continuousOn
    rw [uIcc_of_le zero_le_one]
    exact hFcont.mono Icc_subset_Ici_self
  have hTcont : ContinuousOn T (uIcc 0 1) := by
    apply intervalIntegral.continuousOn_primitive_interval
    rw [uIcc_of_le zero_le_one]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp hJ
  let c := W 1 - T 1
  have hW (y : ℝ) (hy : y ∈ Ioc (0 : ℝ) 1) : W y = c + T y := by
    have h0y := hJ.mono_set (by rw [uIcc_of_le hy.1.le,uIcc_of_le zero_le_one]
                                exact Icc_subset_Icc_right hy.2)
    have hy1 := hJ.mono_set (by rw [uIcc_of_le hy.2,uIcc_of_le zero_le_one]
                                exact Icc_subset_Icc_left hy.1.le)
    have hFTC : ∫ v in y..1, J v = W 1 - W y := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hy1
      intro v hv
      rw [uIcc_of_le hy.2] at hv
      exact hasDerivAt_rhOriginMass_weightedDeriv a (hy.1.trans_le hv.1)
    have hAdd := intervalIntegral.integral_add_adjacent_intervals h0y hy1
    rw [hFTC] at hAdd
    change T y + (W 1 - W y) = T 1 at hAdd
    dsimp [c]
    linarith
  have hPow : IntervalIntegrable (fun y : ℝ => y^a) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' ha
  have hOuter := hPow.mul_continuousOn (continuousOn_const.add hTcont : ContinuousOn (fun y => c+T y) _)
  refine ⟨c,fun x hx => ?_⟩
  have hsub : uIcc 0 x ⊆ uIcc (0:ℝ) 1 := by
    rw [uIcc_of_le hx.1.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc_right hx.2
  have hZero : Tendsto F (𝓝[>] 0) (𝓝 (F 0)) :=
    (hFcont 0 (mem_Ici.mpr le_rfl)).tendsto.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hEnd : Tendsto F (𝓝[<] x) (𝓝 (F x)) :=
    (hasDerivAt_rhOriginMass a hx.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

  have hDerivative (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) x) :
      HasDerivAt F (y^a*(c+T y)) y := by
    have hId := hW y ⟨hy.1,hy.2.le.trans hx.2⟩
    have hDer := (hasDerivAt_rhOriginMass a hy.1).deriv
    have hC : y^a * (c+T y) = -2 * rhOriginMass (a-1) y := by
      rw [← hId]
      simp only [W,F,← mul_assoc,← Real.rpow_add hy.1,add_neg_cancel,Real.rpow_zero,one_mul,hDer]
    rw [hC]
    exact hasDerivAt_rhOriginMass a hy.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hx.1 hDerivative
    (hOuter.mono_set hsub) hZero hEnd
  have hAdd : (∫ y in 0..x, y^a*(c+T y)) =
      c*(∫ y in 0..x, y^a) + ∫ y in 0..x, y^a*T y := by
    simp_rw [mul_add,show ∀ y : ℝ, y^a*c = c*y^a from fun y => mul_comm _ _]
    rw [intervalIntegral.integral_add ((hPow.mono_set hsub).const_mul c)
      ((hPow.mul_continuousOn hTcont).mono_set hsub),intervalIntegral.integral_const_mul]
  rw [hAdd,integral_rpow (Or.inl ha),Real.zero_rpow (by linarith : a+1 ≠ 0),sub_zero] at hFTC
  change _ = rhOriginMass a x - rhOriginMass a 0 at hFTC
  rw [rhOriginMass_zero ha] at hFTC
  unfold T J F at hFTC
  linear_combination -hFTC

end PainleveOrthogonalSymplectic

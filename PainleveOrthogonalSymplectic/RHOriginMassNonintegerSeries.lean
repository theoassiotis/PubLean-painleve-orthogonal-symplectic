import PainleveOrthogonalSymplectic.RHOriginMassFractionalSeries
import Mathlib.Tactic

/-! Arbitrary-order ordinary/fractional expansions of the actual origin mass
for every noninteger shape above minus one. -/
open Filter MeasureTheory Real Set
open scoped Topology
noncomputable section
namespace PainleveOrthogonalSymplectic
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

/-- Truncated ordinary and fractional series with one fixed pair of coefficient sequences. -/
def rhOriginMassSeriesApprox (a : ℝ) (u v : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ k∈Finset.range (m+1), (u k*x^k+v k*x^(a+1+(k:ℝ)))

def RHOriginMassHasFractionalSeries (a : ℝ) : Prop :=
  ∃ u v : ℕ → ℝ, u 0=rhOriginMass a 0 ∧ ∀ m : ℕ, ∃ K>(0:ℝ),
    ∀ x∈Ioc (0:ℝ) 1, |rhOriginMass a x-rhOriginMassSeriesApprox a u v m x|≤K*x^(m+1)

private theorem endpoint_primitive_bound {F : ℝ → ℝ} {p K x : ℝ}
    (hp : -1<p) (hF : ContinuousOn F (Icc 0 1)) (hF₀ : F 0=0)
    (hD : ∀ y>(0:ℝ), DifferentiableAt ℝ F y) (hx : x∈Ioc (0:ℝ) 1)
    (hB : ∀ y∈Ioc (0:ℝ) 1, |deriv F y|≤K*y^p) :
    |F x|≤(K/(p+1))*x^(p+1) := by
  have hi : IntervalIntegrable (fun y : ℝ => K*y^p) volume 0 x :=
    (intervalIntegral.intervalIntegrable_rpow' hp).const_mul K
  have hdI : IntervalIntegrable (deriv F) volume 0 x := by
    apply hi.mono_fun' (measurable_deriv _).aestronglyMeasurable
    rw [uIoc_of_le hx.1.le]
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with y hy
    exact hB y ⟨hy.1,hy.2.trans hx.2⟩
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1.le
    (hF.mono (Icc_subset_Icc_right hx.2)) (fun y hy => (hD y hy.1).hasDerivAt) hdI
  rw [hF₀,sub_zero] at hEq
  calc
    |F x|=‖∫ y in (0:ℝ)..x, deriv F y‖ := by rw [hEq,Real.norm_eq_abs]
    _ ≤ ∫ y in (0:ℝ)..x, ‖deriv F y‖ := intervalIntegral.norm_integral_le_integral_norm hx.1.le
    _ ≤ ∫ y in (0:ℝ)..x, K*y^p :=
      intervalIntegral.integral_mono_on_of_le_Ioo hx.1.le hdI.norm hi
        (fun y hy => hB y ⟨hy.1,hy.2.le.trans hx.2⟩)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl hp),
        Real.zero_rpow (by linarith : p+1≠0),sub_zero]
      ring

private theorem negative_has_fractionalSeries {a : ℝ} (ha : -1<a) (ha₀ : a<0) :
    RHOriginMassHasFractionalSeries a := by
  let u := rhOriginMassPowerCoeff a 0 (Real.Gamma (a+1))
  let v := rhOriginMassPowerCoeff a (a+1) ((2:ℝ)^(a+1)*Real.Gamma (-a-1))
  refine ⟨u,v,?_,fun m => ?_⟩
  · simp [u,rhOriginMassPowerCoeff,rhOriginMass_zero ha]
  · obtain ⟨C,hC,hBound⟩ := rhOriginMass_negative_fractional_series ha ha₀ m
    refine ⟨C,hC,fun x hx => ?_⟩
    have hEq : rhOriginMassSeriesApprox a u v m x =
        rhOriginMassPowerPolynomial a 0 (Real.Gamma (a+1)) m x+
        rhOriginMassPowerPolynomial a (a+1) ((2:ℝ)^(a+1)*Real.Gamma (-a-1)) m x := by
      simp only [rhOriginMassSeriesApprox,rhOriginMassPowerPolynomial,Finset.sum_add_distrib,
        zero_add,Real.rpow_natCast,u,v]
    have hPow : x^((m:ℝ)+1)=x^(m+1) := by
      rw [show (m:ℝ)+1=((m+1:ℕ):ℝ) by norm_cast,Real.rpow_natCast]
    simpa only [hEq,hPow] using hBound x hx

private def regularPrimitiveCoeff (c : ℝ) (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => c
  | k+1 => -2*u k/((k:ℝ)+1)

private def fractionalPrimitiveCoeff (a : ℝ) (v : ℕ → ℝ) (k : ℕ) : ℝ :=
  -2*v k/(a+2+(k:ℝ))

private def primitiveApprox (a c : ℝ) (u v : ℕ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (∑ k∈Finset.range (m+2), regularPrimitiveCoeff c u k*x^k)+
    ∑ k∈Finset.range (m+1), fractionalPrimitiveCoeff a v k*x^(a+2+(k:ℝ))

private theorem primitiveApprox_zero {a : ℝ} (ha : -1<a) (c : ℝ) (u v : ℕ → ℝ) (m : ℕ) :
    primitiveApprox a c u v m 0=c := by
  unfold primitiveApprox
  rw [show m+2=(m+1)+1 by omega,Finset.sum_range_succ']
  simp only [regularPrimitiveCoeff,pow_zero,mul_one,pow_succ,mul_zero,
    Finset.sum_const_zero,zero_add]
  have hFrac : (∑ k∈Finset.range (m+1), fractionalPrimitiveCoeff a v k*(0:ℝ)^(a+2+(k:ℝ)))=0 := by
    apply Finset.sum_eq_zero
    intro k hk
    rw [Real.zero_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k] : a+2+(k:ℝ)≠0),mul_zero]
  rw [hFrac,add_zero]

private theorem continuousOn_primitiveApprox {a : ℝ} (ha : -1<a) (c : ℝ) (u v : ℕ → ℝ) (m : ℕ) :
    ContinuousOn (primitiveApprox a c u v m) (Icc 0 1) := by
  unfold primitiveApprox
  apply ContinuousOn.add
  · exact (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_id.pow k)).continuousOn
  · apply continuousOn_finsetSum
    intro k hk
    exact ((Real.continuous_rpow_const (by linarith [Nat.cast_nonneg (α := ℝ) k] : 0≤a+2+(k:ℝ))).const_mul _).continuousOn

private theorem hasDerivAt_primitiveApprox {a : ℝ} (ha : -1<a) (c : ℝ) (u v : ℕ → ℝ)
    (m : ℕ) {x : ℝ} (hx : 0<x) :
    HasDerivAt (primitiveApprox a c u v m) (-2*rhOriginMassSeriesApprox a u v m x) x := by
  have hReg : HasDerivAt (fun y => ∑ k∈Finset.range (m+2), regularPrimitiveCoeff c u k*y^k)
      (∑ k∈Finset.range (m+2), regularPrimitiveCoeff c u k*((k:ℝ)*x^(k-1))) x := by
    apply HasDerivAt.fun_sum
    intro k hk
    exact (hasDerivAt_pow k x).const_mul _
  have hFrac : HasDerivAt (fun y => ∑ k∈Finset.range (m+1), fractionalPrimitiveCoeff a v k*y^(a+2+(k:ℝ)))
      (∑ k∈Finset.range (m+1), fractionalPrimitiveCoeff a v k*
        ((a+2+(k:ℝ))*x^(a+2+(k:ℝ)-1))) x := by
    apply HasDerivAt.fun_sum
    intro k hk
    exact (Real.hasDerivAt_rpow_const (Or.inl hx.ne')).const_mul _
  convert hReg.add hFrac using 1
  · rfl
  · symm
    unfold rhOriginMassSeriesApprox
    rw [Finset.sum_add_distrib,mul_add,Finset.mul_sum,Finset.mul_sum]
    congr 1
    · rw [show m+2=(m+1)+1 by omega,Finset.sum_range_succ']
      simp only [Nat.cast_zero,zero_mul,mul_zero,add_zero,Nat.cast_succ,Nat.add_sub_cancel]
      apply Finset.sum_congr rfl
      intro k hk
      dsimp only [regularPrimitiveCoeff]
      have hk0 : (k:ℝ)+1≠0 := by positivity
      field_simp
    · apply Finset.sum_congr rfl
      intro k hk
      rw [show a+2+(k:ℝ)-1=a+1+(k:ℝ) by ring]
      dsimp only [fractionalPrimitiveCoeff]
      have he : a+2+(k:ℝ)≠0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      field_simp

private theorem primitiveApprox_eq {a : ℝ} (c : ℝ) (u v : ℕ → ℝ) (m : ℕ) (x : ℝ) :
    primitiveApprox a c u v m x =
      rhOriginMassSeriesApprox (a+1) (regularPrimitiveCoeff c u) (fractionalPrimitiveCoeff a v) m x+
        regularPrimitiveCoeff c u (m+1)*x^(m+1) := by
  unfold primitiveApprox rhOriginMassSeriesApprox
  rw [Finset.sum_add_distrib,show m+2=(m+1)+1 by omega,Finset.sum_range_succ]
  simp only [show a+1+1=a+2 by ring]
  ring

/-- Integrating the exact shape-lowering derivative preserves the full
ordinary/fractional series with a pure integral-order remainder. -/
theorem RHOriginMassHasFractionalSeries.succ {a : ℝ} (ha : -1<a)
    (hSeries : RHOriginMassHasFractionalSeries a) : RHOriginMassHasFractionalSeries (a+1) := by
  obtain ⟨u,v,hu,hBound⟩ := hSeries
  let c := rhOriginMass (a+1) 0
  let U := regularPrimitiveCoeff c u
  let V := fractionalPrimitiveCoeff a v
  refine ⟨U,V,rfl,fun m => ?_⟩
  obtain ⟨C,hC,hCbound⟩ := hBound m
  let D := 2*C/((m:ℝ)+2)
  have hD : 0<D := by dsimp [D]; positivity
  refine ⟨D+|U (m+1)|,add_pos_of_pos_of_nonneg hD (abs_nonneg _),fun x hx => ?_⟩
  let F (y : ℝ) := rhOriginMass (a+1) y-primitiveApprox a c u v m y
  have hF : ContinuousOn F (Icc 0 1) :=
    ((continuousOn_rhOriginMass_nonneg (by linarith : -1<a+1)).mono Icc_subset_Ici_self).sub
      (continuousOn_primitiveApprox ha c u v m)
  have hF₀ : F 0=0 := by
    dsimp only [F]
    rw [primitiveApprox_zero ha]
    exact sub_self _
  have hDer (y : ℝ) (hy : 0<y) : HasDerivAt F
      (-2*(rhOriginMass a y-rhOriginMassSeriesApprox a u v m y)) y := by
    convert (hasDerivAt_rhOriginMass (a+1) hy).sub (hasDerivAt_primitiveApprox ha c u v m hy) using 1
    rw [add_sub_cancel_right]
    ring
  have hErr := endpoint_primitive_bound (p := (m:ℝ)+1) (K := 2*C)
    (by linarith [Nat.cast_nonneg (α := ℝ) m]) hF hF₀
    (fun y hy => (hDer y hy).differentiableAt) hx (by
      intro y hy
      rw [(hDer y hy.1).deriv,abs_mul]
      rw [abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hPow : y^((m:ℝ)+1)=y^(m+1) := by
        rw [show (m:ℝ)+1=((m+1:ℕ):ℝ) by norm_cast,Real.rpow_natCast]
      rw [hPow]
      exact (mul_le_mul_of_nonneg_left (hCbound y hy) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring))
  have hErr' : |rhOriginMass (a+1) x-primitiveApprox a c u v m x|≤D*x^(m+2) := by
    have hPow₂ : x^((m:ℝ)+2)=x^(m+2) := by
      rw [show (m:ℝ)+2=((m+2:ℕ):ℝ) by push_cast; ring,Real.rpow_natCast]
    simpa only [F,D,show (m:ℝ)+1+1=(m:ℝ)+2 by ring,hPow₂] using hErr
  have hTop : |primitiveApprox a c u v m x-rhOriginMassSeriesApprox (a+1) U V m x|=
      |U (m+1)| *x^(m+1) := by
    rw [primitiveApprox_eq,add_sub_cancel_left,abs_mul,abs_of_nonneg (pow_nonneg hx.1.le _)]
  have hPow : x^(m+2)≤x^(m+1) := by
    rw [show m+2=(m+1)+1 by omega,pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hx.1.le _) hx.2
  calc
    _ ≤ |rhOriginMass (a+1) x-primitiveApprox a c u v m x|+
        |primitiveApprox a c u v m x-rhOriginMassSeriesApprox (a+1) U V m x| := abs_sub_le _ _ _
    _ ≤ D*x^(m+2)+|U (m+1)| *x^(m+1) := add_le_add hErr' hTop.le
    _ ≤ D*x^(m+1)+|U (m+1)| *x^(m+1) :=
      add_le_add (mul_le_mul_of_nonneg_left hPow hD.le) le_rfl
    _ = _ := by ring

private theorem shifted_negative_has_fractionalSeries {b : ℝ} (hb : -1<b) (hb₀ : b<0) (n : ℕ) :
    RHOriginMassHasFractionalSeries (b+n) := by
  induction n with
  | zero => simpa only [Nat.cast_zero,add_zero] using negative_has_fractionalSeries hb hb₀
  | succ n ih =>
    have ha : -1<b+(n:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa only [Nat.cast_succ,add_assoc] using RHOriginMassHasFractionalSeries.succ ha ih

/-- Every noninteger integrable shape has one fixed pair of ordinary and
fractional coefficient sequences to arbitrary order, with pure `x^(m+1)` error. -/
theorem exists_rhOriginMass_noninteger_series {a : ℝ} (ha : -1<a)
    (hna : ¬isNonnegativeInteger a) :
    ∃ u v : ℕ → ℝ, u 0=rhOriginMass a 0 ∧ ∀ m : ℕ, ∃ K>(0:ℝ),
      ∀ x∈Ioc (0:ℝ) 1,
        |rhOriginMass a x-(∑ k∈Finset.range (m+1), (u k*x^k+v k*x^(a+1+(k:ℝ))))|≤K*x^(m+1) := by
  change RHOriginMassHasFractionalSeries a
  by_cases ha₀ : a<0
  · exact negative_has_fractionalSeries ha ha₀
  · have haPos : 0≤a := le_of_not_gt ha₀
    let n := ⌊a⌋₊+1
    let b := a-(n:ℝ)
    have hlt : (⌊a⌋₊:ℝ)<a :=
      lt_of_le_of_ne (Nat.floor_le haPos) (fun he => hna ⟨⌊a⌋₊,he.symm⟩)
    have hUpper : a<(n:ℝ) := by
      simpa only [n,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one a
    have hb : -1<b := by dsimp [b,n]; push_cast; linarith
    have hb₀ : b<0 := sub_neg.mpr hUpper
    have he : b+(n:ℝ)=a := sub_add_cancel a _
    simpa only [he] using shifted_negative_has_fractionalSeries hb hb₀ n

/-- Factored fractional form of the all-order noninteger expansion, with
the same pure `x^(m+1)` remainder and the exact endpoint mass. -/
theorem exists_rhOriginMass_noninteger_factored_series {a : ℝ} (ha : -1<a)
    (hna : ¬isNonnegativeInteger a) :
    ∃ u v : ℕ → ℝ, u 0=rhOriginMass a 0 ∧ ∀ m : ℕ, ∃ K>(0:ℝ),
      ∀ x∈Ioc (0:ℝ) 1,
        |rhOriginMass a x-((∑ k∈Finset.range (m+1), u k*x^k)+
          x^(a+1)*(∑ k∈Finset.range (m+1), v k*x^k))|≤K*x^(m+1) := by
  obtain ⟨u,v,hu,hBound⟩ := exists_rhOriginMass_noninteger_series ha hna
  refine ⟨u,v,hu,fun m => ?_⟩
  obtain ⟨K,hK,hKm⟩ := hBound m
  refine ⟨K,hK,fun x hx => ?_⟩
  have he : (∑ k∈Finset.range (m+1), (u k*x^k+v k*x^(a+1+(k:ℝ)))) =
      (∑ k∈Finset.range (m+1), u k*x^k)+x^(a+1)*(∑ k∈Finset.range (m+1), v k*x^k) := by
    rw [Finset.sum_add_distrib,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    rw [Real.rpow_add hx.1,Real.rpow_natCast]
    ring
  simpa only [he] using hKm x hx

end PainleveOrthogonalSymplectic

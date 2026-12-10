module
public import SineBetaBKT.FangSelbergSingularBounds
public import SineBetaBKT.FangSelbergFlux

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace SineBetaBKT.Fang
open Selberg

lemma abs_collisionPowerDeriv {q c t : ℝ} (hq : 0 ≤ q) :
    |collisionPowerDeriv q c t|=q*|t-c|^(q-1) := by
  by_cases ht : t<c
  · rw [collisionPowerDeriv,ite_eq_left ht,abs_mul,abs_neg,abs_of_nonneg hq,
      abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht.le) _),abs_of_neg (sub_neg.mpr ht),neg_sub]
  · rw [collisionPowerDeriv,ite_eq_right ht,abs_mul,abs_of_nonneg hq,
      abs_of_nonneg (Real.rpow_nonneg (sub_nonneg.mpr (le_of_not_gt ht)) _),
      abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt ht))]

lemma collisionProduct_nonneg {ι : Type*} (s : Finset ι) (m : ℕ) (v : ι → ℝ) (t : ℝ) :
    0 ≤ ∏ j ∈ s, |t-v j|^differenceExponent m := by
  exact Finset.prod_nonneg (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)

lemma collisionProduct_le_one {ι : Type*} (s : Finset ι) (m : ℕ) (v : ι → ℝ)
    (hv : ∀ j ∈ s, v j ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∏ j ∈ s, |t-v j|^differenceExponent m) ≤ 1 := by
  apply Finset.prod_le_one₀ (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
  intro j hj
  apply Real.rpow_le_one (abs_nonneg _) _ (by unfold differenceExponent; positivity)
  apply abs_le.mpr
  constructor <;> linarith [(hv j hj).1,(hv j hj).2,ht.1,ht.2]

lemma endpointPower_le_one (m : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (t*(1-t))^(1/(m : ℝ)) ≤ 1 := by
  apply Real.rpow_le_one (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) _ (by positivity)
  nlinarith [sq_nonneg (t-1/2),ht.1,ht.2]

/-- An explicit pointwise majorant whose integrated bound is uniform in all
other coordinates, including colliding configurations. -/
lemma abs_coordinateFluxCoreDeriv_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m : ℕ) (v : ι → ℝ)
    (hv : ∀ j ∈ s, v j ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |coordinateFluxCoreDeriv s m v t| ≤ (1/(m : ℝ))*betaFactor m t +
      ∑ j ∈ s, differenceExponent m*|t-v j|^(differenceExponent m-1) := by
  have hc : 0 ≤ 1/(m : ℝ) := by positivity
  have hq : 0 ≤ differenceExponent m := by unfold differenceExponent; positivity
  have hb : 0 ≤ betaFactor m t := Real.rpow_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) _
  have he : |1-2*t| ≤ 1 := abs_le.mpr ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hfirst : |((1/(m : ℝ))*(1-2*t)*betaFactor m t)*
      (∏ j ∈ s, |t-v j|^differenceExponent m)| ≤ (1/(m : ℝ))*betaFactor m t := by
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg hc,abs_of_nonneg hb,
      abs_of_nonneg (collisionProduct_nonneg s m v t)]
    have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hc) hb
    simp only [mul_one] at hh
    simpa only [mul_one] using mul_le_mul hh (collisionProduct_le_one s m v hv ht)
      (collisionProduct_nonneg s m v t) (mul_nonneg hc hb)
  have hsum : |∑ j ∈ s, (∏ k ∈ s.erase j, |t-v k|^differenceExponent m)*
      collisionPowerDeriv (differenceExponent m) (v j) t| ≤
      ∑ j ∈ s, differenceExponent m*|t-v j|^(differenceExponent m-1) := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    rw [abs_mul,abs_of_nonneg (collisionProduct_nonneg (s.erase j) m v t),abs_collisionPowerDeriv hq]
    exact (mul_le_mul_of_nonneg_right
      (collisionProduct_le_one (s.erase j) m v (fun k hk => hv k (Finset.mem_of_mem_erase hk)) ht)
        (mul_nonneg hq (Real.rpow_nonneg (abs_nonneg _) _))).trans_eq (one_mul _)
  unfold coordinateFluxCoreDeriv
  apply (abs_add_le _ _).trans
  apply add_le_add hfirst
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) _)]
  exact (mul_le_mul (endpointPower_le_one m ht) hsum (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

lemma integral_abs_coordinateFluxCoreDeriv_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {m : ℕ} (hm : 0 < m) (v : ι → ℝ)
    (hv : ∀ j ∈ s, v j ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, |coordinateFluxCoreDeriv s m v t|) ≤
      (1/(m : ℝ))*(∫ t in (0 : ℝ)..1, betaFactor m t)+2*(s.card : ℝ) := by
  have hq : 0 < differenceExponent m := by unfold differenceExponent; positivity
  have hbeta : IntervalIntegrable (betaFactor m) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (integrableOn_betaFactor hm)
  have hterm (j) (hj : j ∈ s) : IntervalIntegrable
      (fun t : ℝ => differenceExponent m*|t-v j|^(differenceExponent m-1)) volume 0 1 :=
    (intervalIntegrable_abs_sub_rpow hq (hv j hj)).const_mul _
  have hsum : IntervalIntegrable (fun t : ℝ =>
      ∑ j ∈ s, differenceExponent m*|t-v j|^(differenceExponent m-1)) volume 0 1 :=
    by
      have hh := IntervalIntegrable.sum s hterm
      convert hh using 1
      funext t
      simp only [Finset.sum_apply]
  have hh := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_coordinateFluxCoreDeriv s hm v hv).abs ((hbeta.const_mul _).add hsum)
    (fun t ht => abs_coordinateFluxCoreDeriv_le s m v hv ht)
  refine hh.trans ?_
  rw [intervalIntegral.integral_add (hbeta.const_mul _) hsum,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum hterm]
  apply add_le_add le_rfl
  calc
    _ ≤ ∑ _j ∈ s, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [intervalIntegral.integral_const_mul]
      have h := mul_le_mul_of_nonneg_left (integral_abs_sub_rpow_le hq (hv j hj)) hq.le
      simpa only [mul_div_cancel₀ _ hq.ne'] using h
    _ = _ := by simp; ring

lemma norm_coordinatePhase_real {ι : Type*} (s : Finset ι) (m : ℕ) (v : ι → ℝ) (x t : ℝ) :
    ‖coordinatePhase s m v (x : ℂ) t‖=1 := by simp [coordinatePhase,Complex.norm_exp]

lemma coordinateFluxCore_nonneg {ι : Type*} (s : Finset ι) (m : ℕ) (v : ι → ℝ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 ≤ coordinateFluxCore s m v t :=
  mul_nonneg (Real.rpow_nonneg (mul_nonneg ht.1 (sub_nonneg.mpr ht.2)) _) (collisionProduct_nonneg s m v t)

lemma coordinateFluxCore_le_one {ι : Type*} (s : Finset ι) (m : ℕ) (v : ι → ℝ)
    (hv : ∀ j ∈ s, v j ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    coordinateFluxCore s m v t ≤ 1 := by
  exact (mul_le_mul (endpointPower_le_one m ht) (collisionProduct_le_one s m v hv ht)
    (collisionProduct_nonneg s m v t) zero_le_one).trans_eq (one_mul 1)

lemma norm_coordinateFluxDeriv_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m : ℕ) (v : ι → ℝ) (x : ℝ)
    (hv : ∀ j ∈ s, v j ∈ Icc (0 : ℝ) 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖coordinateFluxDeriv s m v (x : ℂ) t‖ ≤ |x|+|coordinateFluxCoreDeriv s m v t| := by
  unfold coordinateFluxDeriv
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    coordinateFlux,norm_mul,norm_coordinatePhase_real,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (coordinateFluxCore_nonneg s m v ht),
    norm_mul,norm_coordinatePhase_real,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact add_le_add ((mul_le_mul_of_nonneg_left (coordinateFluxCore_le_one s m v hv ht) (abs_nonneg x)).trans_eq (mul_one _)) le_rfl

/-- Uniform L1 bound for the actual complex flux derivative on every section
of the cube. This is the product-Fubini majorant used by the IBP assembly. -/
theorem integral_norm_coordinateFluxDeriv_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) {m : ℕ} (hm : 0 < m) (v : ι → ℝ) (x : ℝ)
    (hv : ∀ j ∈ s, v j ∈ Icc (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, ‖coordinateFluxDeriv s m v (x : ℂ) t‖) ≤ |x|+
      (1/(m : ℝ))*(∫ t in (0 : ℝ)..1, betaFactor m t)+2*(s.card : ℝ) := by
  have hc := intervalIntegrable_coordinateFluxCoreDeriv s hm v hv
  have hconst : IntervalIntegrable (fun _t : ℝ => |x|) volume 0 1 := intervalIntegrable_const
  have hh := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_coordinateFluxDeriv s hm v (x : ℂ) hv).norm (hconst.add hc.abs)
    (fun t ht => norm_coordinateFluxDeriv_le s m v x hv ht)
  rw [intervalIntegral.integral_add hconst hc.abs,intervalIntegral.integral_const] at hh
  simp only [sub_zero,one_smul] at hh
  have hb := integral_abs_coordinateFluxCoreDeriv_le s hm v hv
  linarith

end SineBetaBKT.Fang

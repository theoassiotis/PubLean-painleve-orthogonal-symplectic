import PainleveOrthogonalSymplectic.JacobiFIKRightEndpoint
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Batteries.Tactic.OpenPrivate

/-! Uniform boundedness at the positive-shape right endpoint of the actual finite Jacobi FIK matrix. -/
open Filter MeasureTheory Set Polynomial Matrix
open scoped Topology Matrix Matrix.Norms.Operator
open private exists_rhOriginCauchy_zero_noninteger_aux originSlitDisk from PainleveOrthogonalSymplectic.RHOriginZero
open private norm_complex_log_le norm_cauchy_tail_le analyticAt_jacobiOneFactor jacobi_one_slit norm_matrix_fin_two from PainleveOrthogonalSymplectic.JacobiFIKEndpoints
open private cauchyDenom_separated integrable_weight_div_add from PainleveOrthogonalSymplectic.RHOriginCauchy
namespace PainleveOrthogonalSymplectic
noncomputable section
set_option maxHeartbeats 800000

private theorem norm_pow_log_bound (m : ℕ) (hm : m ≠ 0) :
    ∃ C > (0:ℝ), ∀ z : ℂ, ‖z‖ ≤ 1/2 → ‖(-z)^m*Complex.log z‖ ≤ C := by
  obtain ⟨B,hB⟩ := ((isCompact_Icc : IsCompact (Icc (0:ℝ) (1/2))).image Real.continuous_mul_log).isBounded.exists_norm_le
  let D := max B 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨D+Real.pi,by positivity [Real.pi_pos],fun z hn => ?_⟩
  have hr : 0 ≤ ‖z‖ := norm_nonneg _
  have hr1 : ‖z‖ ≤ 1 := hn.trans (by norm_num)
  have hp : ‖z‖^m ≤ ‖z‖ := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    rw [pow_succ']
    exact mul_le_of_le_one_right hr (pow_le_one₀ hr hr1)
  have hlog := norm_complex_log_le z
  have hBz : ‖z‖*|Real.log ‖z‖| ≤ D := by
    have hh := hB _ ⟨‖z‖,⟨hr,hn⟩,rfl⟩
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hr] at hh
    exact hh.trans (le_max_left _ _)
  rw [norm_mul,norm_pow,norm_neg]
  calc
    _ ≤ ‖z‖*(|Real.log ‖z‖|+Real.pi) := mul_le_mul hp hlog (norm_nonneg _) hr
    _ ≤ D+Real.pi := by nlinarith [mul_le_mul_of_nonneg_right hr1 Real.pi_pos.le]

/-- The positive-shape zero-time model is bounded through the full slit at its origin. -/
theorem exists_norm_rhOriginCauchy_zero_le_of_pos {b : ℝ} (hb : 0 < b) :
    ∃ C > (0:ℝ), ∀ z ∈ Complex.slitPlane, ‖z‖ ≤ 1/2 → ‖rhOriginCauchy b 0 z‖ ≤ C := by
  have hb' : -1 < b := by linarith
  by_cases hnat : isNonnegativeInteger b
  · obtain ⟨m,rfl⟩ := hnat
    have hm : m ≠ 0 := by intro he; simp [he] at hb
    obtain ⟨A,hA,he⟩ := exists_rhOriginCauchy_zero_integer m
    have hc : ContinuousOn A (Metric.closedBall (0:ℂ) (1/2)) := fun z hz =>
      (hA z (by simpa [Metric.mem_ball,dist_zero_right] using lt_of_le_of_lt (show ‖z‖ ≤ 1/2 by simpa using hz) (by norm_num : (1/2:ℝ)<1))).continuousAt.continuousWithinAt
    obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:ℂ) (1/2)).image_of_continuousOn hc).isBounded.exists_norm_le
    obtain ⟨D,hD,hpow⟩ := norm_pow_log_bound m hm
    let M := max B 1
    refine ⟨M+‖Complex.I/(2*(Real.pi:ℂ))‖*D+1,by dsimp [M]; positivity,fun z hz hn => ?_⟩
    rw [he z ⟨by simpa [Metric.mem_ball,dist_zero_right] using hn.trans_lt (by norm_num : (1/2:ℝ)<1),hz⟩]
    have hh := norm_sub_le (A z) (Complex.I/(2*(Real.pi:ℂ))*(-z)^m*Complex.log z)
    rw [mul_assoc,norm_mul] at hh
    rw [mul_assoc]
    refine hh.trans ?_
    change ‖A z‖+‖Complex.I/(2*(Real.pi:ℂ))‖*‖(-z)^m*Complex.log z‖ ≤ M+‖Complex.I/(2*(Real.pi:ℂ))‖*D+1
    have hAz := (hB _ ⟨z,by simpa using hn,rfl⟩).trans (le_max_left B 1)
    have hd := mul_le_mul_of_nonneg_left (hpow z hn) (norm_nonneg (Complex.I/(2*(Real.pi:ℂ))))
    exact (add_le_add hAz hd).trans (le_add_of_nonneg_right zero_le_one)
  · obtain ⟨A,c,hA,he⟩ := exists_rhOriginCauchy_zero_noninteger_aux hb' hnat
    have hc : ContinuousOn A (Metric.closedBall (0:ℂ) (1/2)) := fun z hz =>
      (hA z (by simpa [Metric.mem_ball,dist_zero_right] using lt_of_le_of_lt (show ‖z‖ ≤ 1/2 by simpa using hz) (by norm_num : (1/2:ℝ)<1))).continuousAt.continuousWithinAt
    obtain ⟨B,hB⟩ := ((isCompact_closedBall (0:ℂ) (1/2)).image_of_continuousOn hc).isBounded.exists_norm_le
    let M := max B 1
    refine ⟨M+‖c‖+1,by dsimp [M]; positivity,fun z hz hn => ?_⟩
    rw [he z ⟨by simpa [Metric.mem_ball,dist_zero_right] using hn.trans_lt (by norm_num : (1/2:ℝ)<1),hz⟩]
    have hh := norm_add_le (A z) (c*z^(b:ℂ))
    rw [norm_mul,Complex.norm_cpow_real] at hh
    have hp : ‖z‖^b ≤ 1 := Real.rpow_le_one (norm_nonneg _) (hn.trans (by norm_num)) hb.le
    have hAz := (hB _ ⟨z,by simpa using hn,rfl⟩).trans (le_max_left B 1)
    have hc := mul_le_mul_of_nonneg_left hp (norm_nonneg c)
    dsimp only [M]
    linarith
/-- The unnormalized origin model obeys the same bounded estimate. -/
theorem exists_norm_rhOriginPositiveIntegral_zero_le_of_pos {b : ℝ} (_hb : -1 < b) (hb0 : 0 < b) :
    ∃ C > (0:ℝ), ∀ z ∈ Complex.slitPlane, ‖z‖ ≤ 1/2 →
      ‖rhOriginPositiveIntegral b 0 z‖ ≤ C := by
  obtain ⟨B,hB,hbound⟩ := exists_norm_rhOriginCauchy_zero_le_of_pos hb0
  let K := 2*(Real.pi:ℂ)*Complex.I
  have hK : 0 < ‖K‖ := norm_pos_iff.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  refine ⟨‖K‖*Real.exp (1/2)*B,by positivity,fun z hz hn => ?_⟩
  have he : rhOriginPositiveIntegral b 0 z = -K*Complex.exp z*rhOriginCauchy b 0 z := by
    rw [rhOriginCauchy_eq_positiveIntegral,Complex.exp_neg]
    dsimp only [K]
    field_simp [Complex.exp_ne_zero]
  have hE : ‖Complex.exp z‖ ≤ Real.exp (1/2) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((le_abs_self z.re).trans ((Complex.abs_re_le_norm z).trans hn))
  rw [he,norm_mul,norm_mul,norm_neg]
  calc
    _ ≤ (‖K‖*Real.exp (1/2))*(B) := mul_le_mul
      (mul_le_mul_of_nonneg_left hE (norm_nonneg _)) (hbound z hz hn) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem local_factor_cauchy_bounded {b : ℝ} (hb : -1 < b) (hb0 : 0 < b)
    (w : ℝ → ℂ) (H : ℂ → ℂ) (hw : IntegrableOn w (Ioo (0:ℝ) 1))
    (hH : ∀ z ∈ Metric.closedBall (0:ℂ) (3/4), AnalyticAt ℂ H z)
    (he : ∀ v ∈ Ioc (0:ℝ) (1/2), H (v:ℂ)*(rhOriginPositiveDensity b 0 v:ℂ) = w v) :
    ∃ C > (0:ℝ), ∀ ξ ∈ Complex.slitPlane, ‖ξ‖ ≤ 1/4 →
      ‖∫ v : ℝ in Ioo (0:ℝ) 1, w v/((v:ℂ)+ξ)‖ ≤ C := by
  let W := fun v : ℝ => (rhOriginPositiveDensity b 0 v:ℂ)
  let S := Ioc (0:ℝ) (1/2)
  have hW : IntegrableOn W (Ioi 0) := (integrableOn_rhOriginPositiveDensity hb le_rfl).ofReal
  obtain ⟨B₀,hB₀⟩ := ((isCompact_closedBall (0:ℂ) (3/4)).image_of_continuousOn
    (fun z hz => (hH z hz).continuousAt.continuousWithinAt)).isBounded.exists_norm_le
  obtain ⟨L₀,hL₀⟩ := ((isCompact_closedBall (0:ℂ) (3/4)).image_of_continuousOn
    (fun z hz => (hH z hz).deriv.continuousAt.continuousWithinAt)).isBounded.exists_norm_le
  let B := max B₀ 1
  let L := max L₀ 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hL : 0 < L := zero_lt_one.trans_le (le_max_right _ _)
  have hval : ∀ z ∈ Metric.closedBall (0:ℂ) (3/4), ‖H z‖ ≤ B := fun z hz => (hB₀ _ ⟨z,hz,rfl⟩).trans (le_max_left _ _)
  have hderiv : ∀ z ∈ Metric.closedBall (0:ℂ) (3/4), ‖deriv H z‖ ≤ L := fun z hz => (hL₀ _ ⟨z,hz,rfl⟩).trans (le_max_left _ _)
  obtain ⟨K,hK,hflat⟩ := exists_norm_rhOriginPositiveIntegral_zero_le_of_pos hb hb0
  let M := ∫ v : ℝ in Ioi 0, ‖W v‖
  let J := ∫ v : ℝ in Ioo (0:ℝ) 1, ‖w v‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hJ : 0 ≤ J := integral_nonneg fun _ => norm_nonneg _
  let A := L*M+B*(4*M)+4*J
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A+B*K+1,by positivity,fun ξ hξ hn => ?_⟩
  have hξS : -ξ ∈ Metric.closedBall (0:ℂ) (3/4) := by simpa using hn.trans (by norm_num : (1/4:ℝ) ≤ 3/4)
  have hsep (v : ℝ) (hv : 1/2 < v) : 1/4 ≤ ‖(v:ℂ)-(-ξ)‖ := by
    have hh := norm_sub_norm_le (v:ℂ) (-ξ)
    rw [Complex.norm_real,Real.norm_of_nonneg (by linarith : 0 ≤ v),norm_neg] at hh
    linarith
  have hwtail := norm_cauchy_tail_le measurableSet_Ioo hw (Ioo_subset_Ioo (by norm_num) le_rfl) (fun v hv => hsep v hv.1)
  have hWtail := norm_cauchy_tail_le measurableSet_Ioi hW (Ioi_subset_Ioi (by norm_num)) (fun v hv => hsep v hv)
  simp only [sub_neg_eq_add] at hwtail hWtail
  obtain ⟨d,hd,hden⟩ := cauchyDenom_separated hξ
  have hiw : IntegrableOn (fun v : ℝ => w v/((v:ℂ)+ξ)) (Ioo (0:ℝ) 1) := by
    apply integrable_weight_div_add hw hd
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with v hv
    exact hden v hv.1.le
  have hiW : IntegrableOn (fun v : ℝ => W v/((v:ℂ)+ξ)) (Ioi 0) := by
    apply integrable_weight_div_add hW hd
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
    exact hden v hv.le
  have hS0 : S ⊆ Ioi (0:ℝ) := fun v hv => hv.1
  have hS1 : S ⊆ Ioo (0:ℝ) 1 := fun v hv => ⟨hv.1,by linarith [hv.2]⟩
  let D := fun v : ℝ => w v/((v:ℂ)+ξ)-H (-ξ)*(W v/((v:ℂ)+ξ))
  have hiD : IntegrableOn D S := (hiw.mono_set hS1).sub ((hiW.mono_set hS0).const_mul _)
  have hDpoint (v : ℝ) (hv : v ∈ S) : ‖D v‖ ≤ L*‖W v‖ := by
    have hvS : (v:ℂ) ∈ Metric.closedBall (0:ℂ) (3/4) := by
      simp only [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg hv.1.le]
      linarith [hv.2]
    have hLip := (convex_closedBall (0:ℂ) (3/4)).norm_image_sub_le_of_norm_deriv_le
      (fun y hy => (hH y hy).differentiableAt) hderiv hξS hvS
    have hne : (v:ℂ)+ξ ≠ 0 := Complex.slitPlane_ne_zero (by
      rcases hξ with hr|hi
      · exact Or.inl (by simpa using add_pos hv.1 hr)
      · exact Or.inr (by simpa using hi))
    have hEq : D v = ((H (v:ℂ)-H (-ξ))/((v:ℂ)+ξ))*W v := by
      dsimp only [D,W]
      rw [← he v hv]
      ring
    rw [hEq,norm_mul,norm_div]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (div_le_iff₀ (norm_pos_iff.mpr hne)).mpr (by simpa only [sub_neg_eq_add] using hLip)
  have hDnorm : ‖∫ v in S, D v‖ ≤ L*M := by
    calc
      _ ≤ ∫ v in S, L*‖W v‖ := norm_integral_le_of_norm_le ((hW.mono_set hS0).norm.const_mul L)
        ((ae_restrict_mem (μ := volume) measurableSet_Ioc).mono fun v hv => hDpoint v hv)
      _ = L*∫ v in S, ‖W v‖ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_mono_set hW.norm (.of_forall fun _ => norm_nonneg _) (.of_forall hS0)) hL.le
  have heW : (∫ v : ℝ in S, W v/((v:ℂ)+ξ)) = rhOriginPositiveIntegral b 0 ξ-
      ∫ v : ℝ in Ioi (1/2:ℝ), W v/((v:ℂ)+ξ) := by
    have hh := setIntegral_union (show Disjoint S (Ioi (1/2:ℝ)) from
      disjoint_left.mpr fun v hv hv' => not_lt_of_ge hv.2 hv') measurableSet_Ioi
      (hiW.mono_set hS0) (hiW.mono_set (Ioi_subset_Ioi (by norm_num)))
    rw [Ioc_union_Ioi_eq_Ioi (by norm_num : (0:ℝ) ≤ 1/2)] at hh
    change _ = (∫ v : ℝ in Ioi 0, W v / ((v : ℂ) + ξ)) - _
    linear_combination -hh
  have hWnorm : ‖∫ v : ℝ in S, W v/((v:ℂ)+ξ)‖ ≤ K+4*M := by
    rw [heW]
    exact (norm_sub_le _ _).trans (add_le_add (hflat ξ hξ (hn.trans (by norm_num))) hWtail)
  have heD : (∫ v in S, w v/((v:ℂ)+ξ)) = (∫ v in S, D v)+H (-ξ)*(∫ v in S, W v/((v:ℂ)+ξ)) := by
    rw [← integral_const_mul,← integral_add hiD ((hiW.mono_set hS0).const_mul _)]
    exact integral_congr_ae (.of_forall fun v => by dsimp [D]; ring)
  have hew := setIntegral_union (show Disjoint S (Ioo (1/2:ℝ) 1) from
    disjoint_left.mpr fun v hv hv' => not_lt_of_ge hv.2 hv'.1) measurableSet_Ioo
    (hiw.mono_set hS1) (hiw.mono_set (Ioo_subset_Ioo (by norm_num) le_rfl))
  rw [Ioc_union_Ioo_eq_Ioo (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1)] at hew
  rw [hew,heD]
  have hprod := mul_le_mul (hval (-ξ) hξS) hWnorm (norm_nonneg _) hB.le
  rw [← norm_mul] at hprod
  have hh := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hDnorm hprod)) hwtail)
  apply hh.trans
  calc
    _ = A+B*K := by dsimp [A,M,J]; ring
    _ ≤ _ := by linarith

/-- The full-cut bounded right-endpoint estimate, including all positive right shapes. -/
theorem exists_norm_inverseJacobiCauchyTransform_le_of_pos_one (a : ℝ) {b t : ℝ}
    (hb : -1 < b) (hb0 : 0 < b) (ht : 0 < t) (P : ℝ[X]) :
    ∃ C > (0:ℝ), ∀ z : ℂ, jacobiOffCut z → ‖z-1‖ ≤ 1/4 →
      ‖inverseJacobiCauchyTransform a b t P z‖ ≤ C := by
  let w := fun v : ℝ => jacobiMomentDensity a b t P 0 (1-v)
  let F := fun ζ : ℂ => (P.map Complex.ofRealHom).eval ζ * ζ^(a:ℂ) * Complex.exp (-(t:ℂ)/ζ)
  let H := fun ζ : ℂ => F (1-ζ)*Complex.exp ζ
  have hw : IntegrableOn w (Ioo (0:ℝ) 1) := by
    have hh := ((volume.measurePreserving_sub_left (1:ℝ)).integrableOn_comp_preimage
      (Homeomorph.subLeft (1:ℝ)).measurableEmbedding).mpr
        (integrableOn_jacobiMomentDensity_of_pos a hb ht P)
    have heSet : (fun v : ℝ => 1-v) ⁻¹' Ioo (0:ℝ) 1 = Ioo (0:ℝ) 1 := by
      ext v
      simp only [mem_preimage,mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
    rw [heSet] at hh
    exact hh
  have hH : ∀ ζ ∈ Metric.closedBall (0:ℂ) (3/4), AnalyticAt ℂ H ζ := by
    intro ζ hζ
    have hn : ‖(1-ζ)-1‖ ≤ 3/4 := by simpa only [sub_sub_cancel_left,norm_neg] using (show ‖ζ‖ ≤ 3/4 by simpa using hζ)
    exact ((analyticAt_jacobiOneFactor a t P hn).comp (analyticAt_const.sub analyticAt_id)).mul analyticAt_id.cexp
  have hfact : ∀ v ∈ Ioc (0:ℝ) (1/2), H (v:ℂ)*(rhOriginPositiveDensity b 0 v:ℂ) = w v := by
    intro v hv
    have hv1 : 1-v ∈ Ioo (0:ℝ) 1 := ⟨by linarith [hv.2],by linarith [hv.1]⟩
    have heF : F ((1-v:ℝ):ℂ) = jacobiMomentDensity a 0 t P 0 (1-v) := by
      simpa [jacobiComplexMomentDensity,F] using jacobiComplexMomentDensity_ofReal a 0 t P hv1
    have heE : Complex.exp (v:ℂ)*(Real.exp (-v):ℂ) = 1 := by
      rw [Complex.ofReal_exp,Complex.ofReal_neg,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
    dsimp only [H,w]
    rw [show (1:ℂ)-(v:ℂ) = ((1-v:ℝ):ℂ) by push_cast; ring,heF]
    simp only [jacobiMomentDensity,pow_zero,mul_one,inverseJacobiWeight,
      SymplecticOrthogonal.jacobiWeight,Real.rpow_eq_pow,Real.rpow_zero,mul_one,rhOriginPositiveDensity,
      mul_zero,zero_div,sub_zero,show (1:ℝ)-(1-v) = v by ring,Complex.ofReal_mul]
    linear_combination ((P.eval (1-v):ℝ):ℂ) * (((1-v)^a:ℝ):ℂ) * ((Real.exp (-t/(1-v)):ℝ):ℂ) * ((v^b:ℝ):ℂ) * heE
  obtain ⟨B,hB,hbound⟩ := local_factor_cauchy_bounded hb hb0 w H hw hH hfact
  let K := 2*(Real.pi:ℂ)*Complex.I
  have hK : 0 < ‖K‖ := norm_pos_iff.mpr
    (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
  refine ⟨B/‖K‖,by positivity,fun z hz hn => ?_⟩
  have hslit : z-1 ∈ Complex.slitPlane := by
    simpa using jacobi_one_slit hz hn (v := 1) (by constructor <;> norm_num)
  rw [inverseJacobiCauchyTransform_eq_reflected,norm_div,norm_neg]
  calc
    _ ≤ (B)/‖K‖ := div_le_div_of_nonneg_right (hbound (z-1) hslit hn) hK.le
    _ = _ := by ring
/-- The actual finite Jacobi FIK matrix has the full-cut bounded right-endpoint estimate. -/
theorem exists_norm_jacobiFIKMatrix_le_of_pos_one {a b t : ℝ} (ha : -1 < a)
    (hb : -1 < b) (hb0 : 0 < b) (ht : 0 < t) (n : ℕ) :
    ∃ C > (0:ℝ), ∀ z : ℂ, jacobiOffCut z → ‖z-1‖ ≤ 1/4 →
      ‖jacobiFIKMatrix ha hb ht.le n z‖ ≤ C := by
  let P := jacobiOrthogonalPolynomial ha hb ht.le (n+1)
  let Q := jacobiOrthogonalPolynomial ha hb ht.le n
  let γ := jacobiFIKGamma ha hb ht.le n
  let G := fun z : ℂ => (!![P.eval₂ Complex.ofRealHom z,0;γ*Q.eval₂ Complex.ofRealHom z,0] : Matrix (Fin 2) (Fin 2) ℂ)
  have hG : Continuous G := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> simp [G] <;> fun_prop
  obtain ⟨M,hM⟩ := ((isCompact_closedBall (1:ℂ) (1/4)).image hG).isBounded.exists_norm_le
  let B := max M 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  obtain ⟨C₁,hC₁,hP⟩ := exists_norm_inverseJacobiCauchyTransform_le_of_pos_one a hb hb0 ht P
  obtain ⟨C₂,hC₂,hQ⟩ := exists_norm_inverseJacobiCauchyTransform_le_of_pos_one a hb hb0 ht Q
  let D := C₁+‖γ‖*C₂
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨B+D,by positivity,fun z hz hn => ?_⟩
  let F := (!![0,inverseJacobiCauchyTransform a b t P z;0,γ*inverseJacobiCauchyTransform a b t Q z] : Matrix (Fin 2) (Fin 2) ℂ)
  let R : ℝ := 1
  have hR : 0 < R := zero_lt_one
  have hR1 : 1 ≤ R := le_rfl
  have hGnorm : ‖G z‖ ≤ B := (hM _ ⟨z,by simpa [Metric.mem_closedBall,dist_eq_norm] using hn,rfl⟩).trans (le_max_left _ _)
  have hFnorm : ‖F‖ ≤ D*R := by
    rw [norm_matrix_fin_two]
    simp only [norm_zero,zero_add,norm_mul]
    apply max_le
    · simpa only [R,mul_one] using (hP z hz hn).trans (le_add_of_nonneg_right (mul_nonneg (norm_nonneg γ) hC₂.le))
    · have hh := mul_le_mul_of_nonneg_left (hQ z hz hn) (norm_nonneg γ)
      refine hh.trans ?_
      calc
        _ = (‖γ‖*C₂)*R := by dsimp [R]; ring
        _ ≤ D*R := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₁.le) hR.le
  have he : jacobiFIKMatrix ha hb ht.le n z = G z+F := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jacobiFIKMatrix,G,F,P,Q,γ]
  rw [he]
  calc
    _ ≤ ‖G z‖+‖F‖ := norm_add_le _ _
    _ ≤ B+D*R := add_le_add hGnorm hFnorm
    _ ≤ B*R+D*R := add_le_add (le_mul_of_one_le_right hB.le hR1) le_rfl
    _ = _ := by dsimp [R]; ring

end
end PainleveOrthogonalSymplectic

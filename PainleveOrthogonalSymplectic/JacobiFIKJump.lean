import PainleveOrthogonalSymplectic.JacobiFIKDeterminant
import PainleveOrthogonalSymplectic.RHOriginCauchy
import Batteries.Tactic.OpenPrivate
import Mathlib.Analysis.Analytic.Polynomial

/-! Full half-plane boundary traces and the finite Jacobi FIK jump. -/

open Filter MeasureTheory Set Polynomial Matrix
open scoped Topology Matrix Matrix.Norms.Operator

open private integrable_weight_div_add hasDerivAt_integral_weight_div_add setIntegral_inv_add_eq_log_sub
  tendsto_rhOriginLogDifference from PainleveOrthogonalSymplectic.RHOriginCauchy

namespace PainleveOrthogonalSymplectic
noncomputable section
set_option maxHeartbeats 800000

private theorem ae_local_dslope {w : ℝ → ℂ} {H : ℂ → ℂ} {x d : ℝ}
    (hS : Ioc (x-d) (x+d) ⊆ Ioo (0:ℝ) 1)
    (hwH : ∀ v ∈ Ioo (0:ℝ) 1, H (v:ℂ) = w v) (z : ℂ) :
    (fun v : ℝ => dslope H (v:ℂ) z) =ᵐ[volume.restrict (Ioc (x-d) (x+d))]
      (fun v : ℝ => (w v-H z)/((v:ℂ)-z)) := by
  have hs : ∀ᵐ v : ℝ ∂volume, v ≠ z.re := ae_iff.mpr (by simp)
  filter_upwards [ae_restrict_of_ae hs, ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv hvI
  have hne : z ≠ (v:ℂ) := fun h => hv (by rw [h, Complex.ofReal_re])
  rw [dslope_of_ne _ hne, slope, hwH v (hS hvI), vsub_eq_sub, smul_eq_mul]
  rw [show z-(v:ℂ) = -((v:ℂ)-z) by ring, inv_neg]
  ring

private theorem continuousAt_local_dslope {w : ℝ → ℂ} {H : ℂ → ℂ} {x d : ℝ}
    (hd : 0 < d) (hS : Ioc (x-d) (x+d) ⊆ Ioo (0:ℝ) 1)
    (hw : IntegrableOn w (Ioo (0:ℝ) 1))
    (hwH : ∀ v ∈ Ioo (0:ℝ) 1, H (v:ℂ) = w v)
    (hH : ∀ z ∈ Metric.closedBall (x:ℂ) (2*d), AnalyticAt ℂ H z) :
    ContinuousAt (fun z : ℂ => ∫ v : ℝ in Ioc (x-d) (x+d), dslope H (v:ℂ) z) (x:ℂ) := by
  let S := Metric.closedBall (x:ℂ) (2*d)
  obtain ⟨B,hB⟩ := ((isCompact_closedBall (x:ℂ) (2*d)).image_of_continuousOn
    (fun z hz => ((hH z hz).deriv.continuousAt).continuousWithinAt)).isBounded.exists_norm_le
  have hderiv : ∀ z ∈ S, ‖deriv H z‖ ≤ B := fun z hz => hB _ ⟨z,hz,rfl⟩
  have hdiff : ∀ z ∈ S, DifferentiableAt ℂ H z := fun z hz => (hH z hz).differentiableAt
  have hvS : ∀ v ∈ Ioc (x-d) (x+d), (v:ℂ) ∈ S := by
    intro v hv
    rw [Metric.mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hcount : IsFiniteMeasure (volume.restrict (Ioc (x-d) (x+d))) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top
  let _ := hcount
  apply continuousAt_of_dominated (bound := fun _ => B)
  · apply Eventually.of_forall
    intro z
    exact (((hw.mono_set hS).1.aemeasurable.sub aemeasurable_const).div
      ((Complex.continuous_ofReal.sub continuous_const).measurable.aemeasurable)).aestronglyMeasurable.congr
        (ae_local_dslope hS hwH z).symm
  · filter_upwards [Metric.ball_mem_nhds (x:ℂ) (by positivity : 0 < 2*d)] with z hz
    have hzS : z ∈ S := (Metric.mem_ball.mp hz).le
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    by_cases h : z = (v:ℂ)
    · rw [h, dslope_same]
      exact hderiv _ (hvS _ hv)
    · have hb := (convex_closedBall (x:ℂ) (2*d)).norm_image_sub_le_of_norm_deriv_le
        hdiff hderiv (hvS _ hv) hzS
      rw [dslope_of_ne _ h, slope, norm_smul, vsub_eq_sub, norm_inv, ← div_eq_inv_mul]
      exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))).mpr hb
  · exact integrable_const B
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with v hv
    have hxS : (x:ℂ) ∈ S := Metric.mem_closedBall_self (by positivity)
    by_cases h : (x:ℂ) = v
    · rw [h]
      exact continuousAt_dslope_same.mpr (hdiff _ (hvS _ hv))
    · exact (continuousAt_dslope_of_ne h).mpr (hdiff _ hxS).continuousAt

private theorem continuousAt_local_complement {w : ℝ → ℂ} {x d : ℝ} (hd : 0 < d)
    (hw : IntegrableOn w (Ioo (0:ℝ) 1)) :
    ContinuousAt (fun z : ℂ => ∫ v : ℝ in Ioo (0:ℝ) 1 \ Ioc (x-d) (x+d), w v / ((v:ℂ)-z)) (x:ℂ) := by
  have hw' := hw.mono_set (sdiff_subset : Ioo (0:ℝ) 1 \ Ioc (x-d) (x+d) ⊆ _)
  have hc : ContinuousAt (fun ξ : ℂ => ∫ v : ℝ in Ioo (0:ℝ) 1 \ Ioc (x-d) (x+d), w v / ((v:ℂ)+ξ)) (-(x:ℂ)) := by
    refine (hasDerivAt_integral_weight_div_add hw' hd ?_).continuousAt
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioo.diff measurableSet_Ioc)] with v hv
    rw [← sub_eq_add_neg, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    refine le_abs.mpr ?_
    rcases not_and_or.mp hv.2 with hlow | hhigh
    · right
      have := le_of_not_gt hlow
      linarith
    · left
      have := lt_of_not_ge hhigh
      linarith
  exact hc.comp continuous_neg.continuousAt

private theorem local_log_traces {x d : ℝ} (hd : 0 < d) :
    let L := fun z : ℂ => Complex.log ((x+d:ℝ)-z) - Complex.log ((x-d:ℝ)-z)
    Tendsto L (𝓝[{z : ℂ | 0 < z.im}] (x:ℂ)) (𝓝 ((Real.pi:ℂ)*Complex.I)) ∧
    Tendsto L (𝓝[{z : ℂ | z.im < 0}] (x:ℂ)) (𝓝 (-((Real.pi:ℂ)*Complex.I))) := by
  dsimp only
  let f := fun z : ℂ => ((x-2*d:ℝ):ℂ)-z
  have hf : Tendsto f (𝓝 (x:ℂ)) (𝓝 (-((2*d:ℝ):ℂ))) := by
    have he : ((x-2*d:ℝ):ℂ)-(x:ℂ) = -((2*d:ℝ):ℂ) := by push_cast; ring
    have hc : Continuous (fun z : ℂ => ((x-2*d:ℝ):ℂ)-z) := continuous_const.sub continuous_id
    simpa only [f, he] using hc.tendsto (x:ℂ)
  have hu : Tendsto f (𝓝[{z : ℂ | 0 < z.im}] (x:ℂ)) (𝓝[{z : ℂ | z.im < 0}] (-((2*d:ℝ):ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hf.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [f] using neg_neg_of_pos (show 0 < z.im from hz)
  have hl : Tendsto f (𝓝[{z : ℂ | z.im < 0}] (x:ℂ)) (𝓝[{z : ℂ | 0 < z.im}] (-((2*d:ℝ):ℂ))) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hf.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with z hz
    simpa [f] using neg_pos.mpr (show z.im < 0 from hz)
  obtain ⟨hP,hM⟩ := tendsto_rhOriginLogDifference (by positivity : 0 < 2*d)
  constructor
  · convert hM.comp hu using 1
    ext z
    congr 2 <;> dsimp [f] <;> push_cast <;> ring
  · convert hP.comp hl using 1
    ext z
    congr 2 <;> dsimp [f] <;> push_cast <;> ring

private theorem local_cauchy_parts {w : ℝ → ℂ} {H : ℂ → ℂ} {x d : ℝ}
    (hd : 0 < d) (hS : Ioc (x-d) (x+d) ⊆ Ioo (0:ℝ) 1)
    (hw : IntegrableOn w (Ioo (0:ℝ) 1))
    (hwH : ∀ v ∈ Ioo (0:ℝ) 1, H (v:ℂ) = w v) {z : ℂ} (hz : z.im ≠ 0) :
    (∫ v : ℝ in Ioo (0:ℝ) 1, w v / ((v:ℂ)-z)) =
      ((∫ v : ℝ in Ioo (0:ℝ) 1 \ Ioc (x-d) (x+d), w v / ((v:ℂ)-z)) +
        ∫ v : ℝ in Ioc (x-d) (x+d), dslope H (v:ℂ) z) +
      H z * (Complex.log ((x+d:ℝ)-z)-Complex.log ((x-d:ℝ)-z)) := by
  let S := Ioc (x-d) (x+d)
  let W := fun v : ℝ => w v / ((v:ℂ)-z)
  have hW : IntegrableOn W (Ioo (0:ℝ) 1) := by
    change IntegrableOn (fun v : ℝ => w v / ((v:ℂ)+(-z))) (Ioo (0:ℝ) 1)
    apply integrable_weight_div_add (ξ := -z) hw (abs_pos.mpr (neg_ne_zero.mpr hz))
    filter_upwards [] with v
    simpa [sub_eq_add_neg] using Complex.abs_im_le_norm ((v:ℂ)-z)
  have hV : IntegrableOn (fun v : ℝ => ((v:ℂ)-z)⁻¹) S := by
    have hc : Continuous (fun v : ℝ => ((v:ℂ)-z)⁻¹) :=
      (Complex.continuous_ofReal.sub continuous_const).inv₀ fun v => by
        intro h
        have := congrArg Complex.im h
        simp at this
        exact hz this
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hD : IntegrableOn (fun v : ℝ => dslope H (v:ℂ) z) S := by
    apply Integrable.congr ((hW.mono_set hS).sub (hV.const_mul _))
    filter_upwards [ae_local_dslope hS hwH z] with v hv
    change W v - H z * ((v:ℂ)-z)⁻¹ = dslope H (v:ℂ) z
    rw [hv]
    dsimp only [W]
    ring
  have hsplit : (∫ v in Ioo (0:ℝ) 1, W v) = (∫ v in Ioo (0:ℝ) 1 \ S, W v) + ∫ v in S, W v := by
    calc
      _ = ∫ v in (Ioo (0:ℝ) 1 \ S) ∪ S, W v := by rw [sdiff_union_of_subset hS]
      _ = _ := setIntegral_union disjoint_sdiff_left measurableSet_Ioc
        (hW.mono_set sdiff_subset) (hW.mono_set hS)
  have hmiddle : (∫ v in S, W v) = (∫ v in S, dslope H (v:ℂ) z) +
      H z * (∫ v : ℝ in S, ((v:ℂ)-z)⁻¹) := by
    rw [← integral_const_mul, ← integral_add hD (hV.const_mul _)]
    apply integral_congr_ae
    filter_upwards [ae_local_dslope hS hwH z] with v hv
    change W v = dslope H (v:ℂ) z + H z * ((v:ℂ)-z)⁻¹
    rw [hv]
    dsimp only [W]
    ring
  change (∫ v in Ioo (0:ℝ) 1, W v) = _
  rw [hsplit, hmiddle]
  have hlog := setIntegral_inv_add_eq_log_sub (by linarith : x-d ≤ x+d)
    (show (-z).im ≠ 0 by simpa using hz)
  simp only [← sub_eq_add_neg] at hlog
  rw [hlog, add_assoc]

/-- Local analytic subtraction gives full half-plane traces of an integrable density.
The upper-minus-lower jump of the normalized Cauchy integral is the density. -/
theorem cauchy_trace_jump_of_local_analytic {w : ℝ → ℂ} {H : ℂ → ℂ} {x d : ℝ}
    (hd : 0 < d) (hS : Ioc (x-d) (x+d) ⊆ Ioo (0:ℝ) 1)
    (hw : IntegrableOn w (Ioo (0:ℝ) 1))
    (hwH : ∀ v ∈ Ioo (0:ℝ) 1, H (v:ℂ) = w v)
    (hH : ∀ z ∈ Metric.closedBall (x:ℂ) (2*d), AnalyticAt ℂ H z) :
    ∃ U L : ℂ,
      Tendsto (fun z : ℂ => (∫ v : ℝ in Ioo (0:ℝ) 1, w v/((v:ℂ)-z))/(2*(Real.pi:ℂ)*Complex.I))
        (𝓝[{z : ℂ | 0 < z.im}] (x:ℂ)) (𝓝 U) ∧
      Tendsto (fun z : ℂ => (∫ v : ℝ in Ioo (0:ℝ) 1, w v/((v:ℂ)-z))/(2*(Real.pi:ℂ)*Complex.I))
        (𝓝[{z : ℂ | z.im < 0}] (x:ℂ)) (𝓝 L) ∧
      U-L = H (x:ℂ) := by
  let F := fun z : ℂ => (∫ v : ℝ in Ioo (0:ℝ) 1 \ Ioc (x-d) (x+d), w v/((v:ℂ)-z)) +
    ∫ v : ℝ in Ioc (x-d) (x+d), dslope H (v:ℂ) z
  let T := fun z : ℂ => Complex.log ((x+d:ℝ)-z)-Complex.log ((x-d:ℝ)-z)
  have hF : ContinuousAt F (x:ℂ) := (continuousAt_local_complement hd hw).add
    (continuousAt_local_dslope hd hS hw hwH hH)
  have hc : ContinuousAt H (x:ℂ) := (hH _ (Metric.mem_closedBall_self (by positivity))).continuousAt
  obtain ⟨hU,hL⟩ := local_log_traces (x := x) hd
  refine ⟨(F (x:ℂ)+H (x:ℂ)*((Real.pi:ℂ)*Complex.I))/(2*(Real.pi:ℂ)*Complex.I),
    (F (x:ℂ)+H (x:ℂ)*(-((Real.pi:ℂ)*Complex.I)))/(2*(Real.pi:ℂ)*Complex.I), ?_, ?_, ?_⟩
  · apply (((hF.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hc.tendsto.mono_left nhdsWithin_le_nhds).mul hU)).div_const _).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [local_cauchy_parts hd hS hw hwH (ne_of_gt hz)]
  · apply (((hF.tendsto.mono_left nhdsWithin_le_nhds).add
      ((hc.tendsto.mono_left nhdsWithin_le_nhds).mul hL)).div_const _).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    rw [local_cauchy_parts hd hS hw hwH (ne_of_lt hz)]
  · have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp
    ring

/-- Local complex extension of the polynomial-weight density on the open Jacobi interval. -/
def jacobiComplexMomentDensity (a b t : ℝ) (P : ℝ[X]) (z : ℂ) : ℂ :=
  (P.map Complex.ofRealHom).eval z * z ^ (a:ℂ) * (1-z) ^ (b:ℂ) *
    Complex.exp (-(t:ℂ)/z)

theorem jacobiComplexMomentDensity_ofReal (a b t : ℝ) (P : ℝ[X]) {x : ℝ}
    (hx : x ∈ Ioo (0:ℝ) 1) :
    jacobiComplexMomentDensity a b t P (x:ℂ) = jacobiMomentDensity a b t P 0 x := by
  have he := Polynomial.eval_map_apply (p := P) Complex.ofRealHom x
  change (P.map Complex.ofRealHom).eval (x:ℂ) = ((P.eval x : ℝ):ℂ) at he
  rw [jacobiComplexMomentDensity, he, ← Complex.ofReal_cpow hx.1.le,
    show (1:ℂ)-(x:ℂ) = ((1-x:ℝ):ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by linarith [hx.2] : 0 ≤ 1-x)]
  simp [jacobiMomentDensity, inverseJacobiWeight, SymplecticOrthogonal.jacobiWeight,
    Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_mul, mul_assoc]

theorem analyticAt_jacobiComplexMomentDensity (a b t : ℝ) (P : ℝ[X]) {z : ℂ}
    (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    AnalyticAt ℂ (jacobiComplexMomentDensity a b t P) z := by
  have hP : AnalyticAt ℂ (fun z : ℂ => (P.map Complex.ofRealHom).eval z) z :=
    AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) (P.map Complex.ofRealHom) z (mem_univ z)
  have hpow : AnalyticAt ℂ (fun z : ℂ => z ^ (a:ℂ)) z :=
    analyticAt_id.cpow analyticAt_const (Or.inl hz0)
  have hpow' : AnalyticAt ℂ (fun z : ℂ => (1-z) ^ (b:ℂ)) z :=
    (analyticAt_const.sub analyticAt_id).cpow analyticAt_const (Or.inl (by simpa using sub_pos.mpr hz1))
  have hne : z ≠ 0 := Complex.slitPlane_ne_zero (Or.inl hz0)
  exact ((hP.mul hpow).mul hpow').mul ((analyticAt_const.div analyticAt_id hne).cexp)

/-- Both unrestricted half-plane traces of every polynomial Jacobi Cauchy transform exist,
and their upper-minus-lower difference is exactly `P(x) w(x)`. -/
theorem inverseJacobiCauchyTransform_trace_jump {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 ≤ t) (P : ℝ[X]) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ U L : ℂ,
      Tendsto (inverseJacobiCauchyTransform a b t P)
        (𝓝[{z : ℂ | 0 < z.im}] (x:ℂ)) (𝓝 U) ∧
      Tendsto (inverseJacobiCauchyTransform a b t P)
        (𝓝[{z : ℂ | z.im < 0}] (x:ℂ)) (𝓝 L) ∧
      U-L = ((P.eval x * inverseJacobiWeight a b t x : ℝ):ℂ) := by
  let d := min x (1-x)/4
  have hd : 0 < d := div_pos (lt_min hx.1 (sub_pos.mpr hx.2)) (by norm_num)
  have hdx : 4*d ≤ x := by dsimp [d]; linarith [min_le_left x (1-x)]
  have hd1 : 4*d ≤ 1-x := by dsimp [d]; linarith [min_le_right x (1-x)]
  have hS : Ioc (x-d) (x+d) ⊆ Ioo (0:ℝ) 1 := by
    intro v hv
    constructor <;> linarith [hv.1, hv.2]
  have hH : ∀ z ∈ Metric.closedBall (x:ℂ) (2*d),
      AnalyticAt ℂ (jacobiComplexMomentDensity a b t P) z := by
    intro z hz
    have hnorm := Metric.mem_closedBall.mp hz
    rw [dist_eq_norm] at hnorm
    have hre := Complex.abs_re_le_norm (z-(x:ℂ))
    simp only [Complex.sub_re, Complex.ofReal_re] at hre
    apply analyticAt_jacobiComplexMomentDensity
    · linarith [neg_abs_le (z.re-x)]
    · linarith [le_abs_self (z.re-x)]
  obtain ⟨U,L,hU,hL,hUL⟩ := cauchy_trace_jump_of_local_analytic hd hS
    (integrableOn_jacobiMomentDensity ha hb ht P 0)
    (fun v hv => jacobiComplexMomentDensity_ofReal a b t P hv) hH
  have he (z : ℂ) : inverseJacobiCauchyTransform a b t P z =
      (∫ v : ℝ in Ioo (0:ℝ) 1, jacobiMomentDensity a b t P 0 v / ((v:ℂ)-z)) /
        (2*(Real.pi:ℂ)*Complex.I) := by
    rw [inverseJacobiCauchyTransform_eq_integral]
    simp only [jacobiMomentDensity, pow_zero, mul_one]
  refine ⟨U,L, hU.congr (fun z => (he z).symm), hL.congr (fun z => (he z).symm), ?_⟩
  rw [hUL, jacobiComplexMomentDensity_ofReal a b t P hx]
  simp only [jacobiMomentDensity, pow_zero, mul_one]

/-- The finite Jacobi FIK jump, with both traces taken along the full open half-planes. -/
theorem jacobiFIKMatrix_trace_jump {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 ≤ t) (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) :
    ∃ U L : Matrix (Fin 2) (Fin 2) ℂ,
      Tendsto (jacobiFIKMatrix ha hb ht n)
        (𝓝[{z : ℂ | 0 < z.im}] (x:ℂ)) (𝓝 U) ∧
      Tendsto (jacobiFIKMatrix ha hb ht n)
        (𝓝[{z : ℂ | z.im < 0}] (x:ℂ)) (𝓝 L) ∧
      U = L * !![1, (inverseJacobiWeight a b t x : ℂ); 0, 1] := by
  let P := jacobiOrthogonalPolynomial ha hb ht (n+1)
  let Q := jacobiOrthogonalPolynomial ha hb ht n
  let γ := jacobiFIKGamma ha hb ht n
  obtain ⟨UP,LP,hUP,hLP,hP⟩ := inverseJacobiCauchyTransform_trace_jump ha hb ht P hx
  obtain ⟨UQ,LQ,hUQ,hLQ,hQ⟩ := inverseJacobiCauchyTransform_trace_jump ha hb ht Q hx
  let U : Matrix (Fin 2) (Fin 2) ℂ :=
    !![P.eval₂ Complex.ofRealHom (x:ℂ), UP; γ*Q.eval₂ Complex.ofRealHom (x:ℂ), γ*UQ]
  let L : Matrix (Fin 2) (Fin 2) ℂ :=
    !![P.eval₂ Complex.ofRealHom (x:ℂ), LP; γ*Q.eval₂ Complex.ofRealHom (x:ℂ), γ*LQ]
  have hPc := (P.continuous_eval₂ Complex.ofRealHom).tendsto (x:ℂ)
  have hQc := (Q.continuous_eval₂ Complex.ofRealHom).tendsto (x:ℂ)
  refine ⟨U,L,?_,?_,?_⟩
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases i <;> fin_cases j
    · simpa [jacobiFIKMatrix,U,P] using hPc.mono_left (nhdsWithin_le_nhds (s := {z:ℂ | 0 < z.im}))
    · simpa [jacobiFIKMatrix,U,P] using hUP
    · simpa [jacobiFIKMatrix,U,Q,γ] using (hQc.mono_left (nhdsWithin_le_nhds (s := {z:ℂ | 0 < z.im}))).const_mul γ
    · simpa [jacobiFIKMatrix,U,Q,γ] using hUQ.const_mul γ
  · apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    fin_cases i <;> fin_cases j
    · simpa [jacobiFIKMatrix,L,P] using hPc.mono_left (nhdsWithin_le_nhds (s := {z:ℂ | z.im < 0}))
    · simpa [jacobiFIKMatrix,L,P] using hLP
    · simpa [jacobiFIKMatrix,L,Q,γ] using (hQc.mono_left (nhdsWithin_le_nhds (s := {z:ℂ | z.im < 0}))).const_mul γ
    · simpa [jacobiFIKMatrix,L,Q,γ] using hLQ.const_mul γ
  · have hp : P.eval₂ Complex.ofRealHom (x:ℂ) * (inverseJacobiWeight a b t x : ℂ) = UP-LP := by
      have he := Polynomial.eval₂_at_apply (p := P) Complex.ofRealHom x
      change P.eval₂ Complex.ofRealHom (x:ℂ) = ((P.eval x : ℝ):ℂ) at he
      rw [hP, he, Complex.ofReal_mul]
    have hq : Q.eval₂ Complex.ofRealHom (x:ℂ) * (inverseJacobiWeight a b t x : ℂ) = UQ-LQ := by
      have he := Polynomial.eval₂_at_apply (p := Q) Complex.ofRealHom x
      change Q.eval₂ Complex.ofRealHom (x:ℂ) = ((Q.eval x : ℝ):ℂ) at he
      rw [hQ, he, Complex.ofReal_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U,L,Matrix.mul_apply,Fin.sum_univ_two]
    · linear_combination -hp
    · linear_combination -γ*hq

/-- The Jacobi cut complement is open. -/
theorem isOpen_jacobiOffCut : IsOpen {z : ℂ | jacobiOffCut z} := by
  have he : {z : ℂ | jacobiOffCut z} =
      (Complex.ofReal '' Icc (0:ℝ) 1)ᶜ := by
    ext z
    simp only [mem_ofPred_eq, jacobiOffCut, mem_compl_iff, mem_image, not_exists, not_and]
    constructor
    · intro hz v hv he
      exact hz v hv he.symm
    · intro hz v hv he
      exact hz v hv he.symm
  rw [he]
  exact (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl

/-- The polynomial Cauchy transform is holomorphic throughout the complement of `[0,1]`. -/
theorem analyticOnNhd_inverseJacobiCauchyTransform {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (P : ℝ[X]) :
    AnalyticOnNhd ℂ (inverseJacobiCauchyTransform a b t P) {z : ℂ | jacobiOffCut z} := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_jacobiOffCut
  intro z hz
  have hw := integrableOn_jacobiMomentDensity ha hb ht P 0
  have hc : Continuous (fun v : ℝ => ‖(v:ℂ)-z‖) := (Complex.continuous_ofReal.sub continuous_const).norm
  obtain ⟨d,hd,hsep⟩ := isCompact_Icc.exists_forall_le' hc.continuousOn
    (fun v hv => norm_pos_iff.mpr (sub_ne_zero.mpr (hz v hv).symm))
  have hbound : ∀ᵐ v : ℝ ∂volume.restrict (Ioo (0:ℝ) 1), d ≤ ‖(v:ℂ)+(-z)‖ := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with v hv
    exact hsep v (Ioo_subset_Icc_self hv)
  have hD := (hasDerivAt_integral_weight_div_add hw hd hbound).differentiableAt
  have hC : DifferentiableAt ℂ (fun ζ : ℂ =>
      (∫ v : ℝ in Ioo (0:ℝ) 1, jacobiMomentDensity a b t P 0 v / ((v:ℂ)-ζ)) /
        (2*(Real.pi:ℂ)*Complex.I)) z :=
    (hD.comp z differentiableAt_id.neg).div_const _
  have he : (fun ζ : ℂ =>
      (∫ v : ℝ in Ioo (0:ℝ) 1, jacobiMomentDensity a b t P 0 v / ((v:ℂ)-ζ)) /
        (2*(Real.pi:ℂ)*Complex.I)) = inverseJacobiCauchyTransform a b t P := by
    funext ζ
    rw [inverseJacobiCauchyTransform_eq_integral]
    simp only [jacobiMomentDensity, pow_zero, mul_one]
  rw [he] at hC
  exact hC.differentiableWithinAt

/-- The actual finite-rank FIK matrix is holomorphic off its closed real cut. -/
theorem analyticOnNhd_jacobiFIKMatrix {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) :
    AnalyticOnNhd ℂ (jacobiFIKMatrix ha hb ht n) {z : ℂ | jacobiOffCut z} := by
  intro z hz
  have hP (k : ℕ) : AnalyticAt ℂ (fun ζ : ℂ =>
      (jacobiOrthogonalPolynomial ha hb ht k).eval₂ Complex.ofRealHom ζ) z := by
    simpa only [Polynomial.eval_map] using
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ)
        ((jacobiOrthogonalPolynomial ha hb ht k).map Complex.ofRealHom) z (mem_univ z))
  have hC (k : ℕ) := analyticOnNhd_inverseJacobiCauchyTransform ha hb ht
    (jacobiOrthogonalPolynomial ha hb ht k) z hz
  have he : jacobiFIKMatrix ha hb ht n = fun ζ : ℂ =>
      (jacobiOrthogonalPolynomial ha hb ht (n+1)).eval₂ Complex.ofRealHom ζ •
          (Matrix.single 0 0 (1:ℂ) : Matrix (Fin 2) (Fin 2) ℂ) +
      inverseJacobiCauchyTransform a b t (jacobiOrthogonalPolynomial ha hb ht (n+1)) ζ •
          Matrix.single 0 1 (1:ℂ) +
      (jacobiFIKGamma ha hb ht n * (jacobiOrthogonalPolynomial ha hb ht n).eval₂ Complex.ofRealHom ζ) •
          Matrix.single 1 0 (1:ℂ) +
      (jacobiFIKGamma ha hb ht n * inverseJacobiCauchyTransform a b t (jacobiOrthogonalPolynomial ha hb ht n) ζ) •
          Matrix.single 1 1 (1:ℂ) := by
    funext ζ
    ext i j
    fin_cases i <;> fin_cases j <;> simp [jacobiFIKMatrix]
  rw [he]
  exact (((hP (n+1)).smul analyticAt_const).add ((hC (n+1)).smul analyticAt_const)).add
    (((analyticAt_const.mul (hP n)).smul analyticAt_const)) |>.add
      ((analyticAt_const.mul (hC n)).smul analyticAt_const)


end
end PainleveOrthogonalSymplectic

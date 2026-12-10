import DistinguishedPainleve.Section3BesselLaw
import DistinguishedPainleve.Section2Limit
import Mathlib.Probability.Moments.ComplexMGF

/-! The holomorphic Bessel Laplace extensions and derivative convergence in
Proposition 3.3, equations (92)–(93) of arXiv:2009.04760v3. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology

namespace DistinguishedPainleve

noncomputable section

/-- On the positive real ray, the logarithmic derivative depends only on
the germ of the real restriction of the holomorphic function. -/
theorem tendsto_iteratedDeriv_scaledLogDerivative
    {F : ℕ → ℂ → ℂ} {A : ℂ → ℂ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hF : ∀ n, AnalyticOnNhd ℂ (F n) rightHalfPlane)
    (hA : AnalyticOnNhd ℂ A rightHalfPlane)
    (hlim : TendstoLocallyUniformlyOn F A atTop rightHalfPlane)
    (hFReal : ∀ n (t : ℝ), 0 < t → F n (t : ℂ) = (f n t : ℂ))
    (hAReal : ∀ (t : ℝ), 0 < t → A (t : ℂ) = (g t : ℂ))
    (hf : ∀ n t, 0 < t → 0 < f n t) (hg : ∀ t, 0 < t → 0 < g t)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n => iteratedDeriv k (fun x => x * deriv (fun y => Real.log (f n y)) x) t)
      atTop (𝓝 (iteratedDeriv k (fun x => x * deriv (fun y => Real.log (g y)) x) t)) := by
  let clip (L : ℝ → ℝ) (x : ℝ) : ℂ := ((if 0 < x then L x else 1 : ℝ) : ℂ)
  have hpos {L : ℝ → ℝ} (hL : ∀ x, 0 < x → 0 < L x) (x : ℝ) : 0 < (clip L x).re := by
    simp only [clip, Complex.ofReal_re]
    split_ifs with hx
    · exact hL x hx
    · norm_num
  have hEq (L : ℝ → ℝ) :
      iteratedDeriv k (fun x => x * deriv (fun y => Real.log (clip L y).re) x) t =
        iteratedDeriv k (fun x => x * deriv (fun y => Real.log (L y)) x) t := by
    apply Filter.EventuallyEq.iteratedDeriv_eq k
    filter_upwards [Ioi_mem_nhds ht] with x hx
    have hLog : (fun y => Real.log (clip L y).re) =ᶠ[𝓝 x] fun y => Real.log (L y) := by
      filter_upwards [Ioi_mem_nhds (show 0 < x from hx)] with y hy
      simp only [clip, Complex.ofReal_re, ite_eq_left (show 0 < y from hy)]
    rw [hLog.deriv_eq]
  have h := tendsto_iteratedDeriv_realTau_positive (U := fun n => clip (f n)) (u := clip g)
    hF hA hlim (fun n x hx => by simpa only [clip, ite_eq_left hx] using hFReal n x hx)
    (fun x hx => by simpa only [clip, ite_eq_left hx] using hAReal x hx)
    (fun _ _ => Complex.ofReal_im _) (fun _ => Complex.ofReal_im _)
    (fun n => hpos (hf n)) (hpos hg) k ht
  rw [← hEq g]
  exact h.congr' (Eventually.of_forall fun n => hEq (f n))

theorem isProbabilityMeasure_laguerreEigenvalueLaw (ν : ℝ) (hν : -1 < ν) {N : ℕ} (hN : 0 < N) :
    IsProbabilityMeasure (InverseWishart.laguerreEigenvalueLaw ν N) := by
  apply (Measure.isProbabilityMeasure_map_iff
    (InverseWishart.measurable_reciprocalReverse N 2).aemeasurable).mp
  rw [InverseWishart.laguerreEigenvalueLaw_map_reciprocalReverse ν hN,
    ← ISDE.nativeInverseLaguerrePositiveRow_map_val_eq ν hν N]
  exact (Measure.isProbabilityMeasure_map_iff measurable_subtype_coe.aemeasurable).mpr inferInstance

theorem ae_laguerreEigenvalueLaw_pos (ν : ℝ) (N : ℕ) :
    ∀ᵐ x ∂InverseWishart.laguerreEigenvalueLaw ν N, ∀ i, 0 < x i := by
  unfold InverseWishart.laguerreEigenvalueLaw InverseWishart.normalize
  apply Measure.ae_smul_measure
  have h : ∀ᵐ x ∂(volume : Measure (Fin N → ℝ)).restrict (InverseWishart.positiveChamber N),
      ∀ i, 0 < x i := (ae_restrict_mem (InverseWishart.measurableSet_positiveChamber N)).mono fun _ hx => hx.2
  exact (withDensity_absolutelyContinuous _ _).ae_le h

theorem measurable_finiteLaguerreInverseMean (N : ℕ) : Measurable (@finiteLaguerreInverseMean N) := by
  unfold finiteLaguerreInverseMean
  fun_prop

theorem ae_finiteLaguerreInverseMean_nonneg (ν : ℝ) (N : ℕ) :
    ∀ᵐ x ∂InverseWishart.laguerreEigenvalueLaw ν N, 0 ≤ finiteLaguerreInverseMean x :=
  (ae_laguerreEigenvalueLaw_pos ν N).mono fun x hx => Finset.sum_nonneg fun i _ => by
    have h := hx i
    positivity

theorem besselPointSum_nonneg (ω : InverseWishart.Omega) : 0 ≤ besselPointSum ω :=
  div_nonneg (tsum_nonneg ω.property.2.2.1) (by norm_num)

private theorem integrable_exp_neg_mul_of_nonneg {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {X : E → ℝ}
    (hX : Measurable X) (hX₀ : ∀ᵐ x ∂μ, 0 ≤ X x) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => Real.exp (-t * X x)) μ := by
  refine (integrable_const 1).mono' (Real.continuous_exp.measurable.comp
    (hX.const_mul (-t))).aestronglyMeasurable ?_
  filter_upwards [hX₀] with x hx
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hx

private theorem analyticOnNhd_laplace_of_nonneg {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {X : E → ℝ}
    (hX : Measurable X) (hX₀ : ∀ᵐ x ∂μ, 0 ≤ X x) :
    AnalyticOnNhd ℂ (fun z : ℂ => ∫ x, Complex.exp (-z * (X x : ℂ)) ∂μ) rightHalfPlane := by
  have hD : Iio (0 : ℝ) ⊆ integrableExpSet X μ := by
    intro t ht
    have ht' : 0 ≤ -t := neg_nonneg.mpr (show t < 0 from ht).le
    simpa only [integrableExpSet, mem_ofPred_eq, neg_neg] using integrable_exp_neg_mul_of_nonneg hX hX₀ ht'
  have hDi : Iio (0 : ℝ) ⊆ interior (integrableExpSet X μ) := interior_maximal hD isOpen_Iio
  refine (analyticOnNhd_complexMGF (X := X) (μ := μ)).comp (f := fun z : ℂ => -z) (by fun_prop) ?_
  intro z hz
  apply hDi
  simpa only [mem_Iio, Complex.neg_re, neg_lt_zero] using (show 0 < z.re from hz)

theorem analyticOnNhd_finiteBesselLaplaceComplex (ν : ℝ) (hν : -1 < ν) {N : ℕ} (hN : 0 < N) :
    AnalyticOnNhd ℂ (finiteBesselLaplaceComplex N ν) rightHalfPlane := by
  let _ := isProbabilityMeasure_laguerreEigenvalueLaw ν hν hN
  exact analyticOnNhd_laplace_of_nonneg (measurable_finiteLaguerreInverseMean N)
    (ae_finiteLaguerreInverseMean_nonneg ν N)

theorem norm_finiteBesselLaplaceComplex_le_one (ν : ℝ) (hν : -1 < ν) {N : ℕ} (hN : 0 < N)
    {z : ℂ} (hz : 0 ≤ z.re) : ‖finiteBesselLaplaceComplex N ν z‖ ≤ 1 := by
  let _ := isProbabilityMeasure_laguerreEigenvalueLaw ν hν hN
  unfold finiteBesselLaplaceComplex
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq (by simp)
  filter_upwards [ae_finiteLaguerreInverseMean_nonneg ν N] with x hx
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hx

theorem finiteBesselLaplaceComplex_ofReal (N : ℕ) (ν t : ℝ) :
    finiteBesselLaplaceComplex N ν (t : ℂ) = (finiteBesselLaplace N ν t : ℂ) := by
  calc
    _ = ∫ x, (Real.exp (-t * finiteLaguerreInverseMean x) : ℂ) ∂InverseWishart.laguerreEigenvalueLaw ν N := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => by push_cast; rfl
    _ = _ := integral_complex_ofReal

/-- The complex Laplace transform of the actual limit statistic in (90). -/
def besselLaplaceComplex (μ : ProbabilityMeasure InverseWishart.Omega) (z : ℂ) : ℂ :=
  ∫ ω, Complex.exp (-z * ((4 * besselPointSum ω : ℝ) : ℂ)) ∂μ.toMeasure

theorem analyticOnNhd_besselLaplaceComplex (μ : ProbabilityMeasure InverseWishart.Omega) :
    AnalyticOnNhd ℂ (besselLaplaceComplex μ) rightHalfPlane :=
  analyticOnNhd_laplace_of_nonneg (measurable_besselPointSum.const_mul 4)
    (ae_of_all _ fun ω => mul_nonneg (by norm_num) (besselPointSum_nonneg ω))

theorem besselLaplaceComplex_ofReal (μ : ProbabilityMeasure InverseWishart.Omega) (t : ℝ) :
    besselLaplaceComplex μ (t : ℂ) = (besselLaplace μ t : ℂ) := by
  calc
    _ = ∫ ω, (Real.exp (-4 * t * besselPointSum ω) : ℂ) ∂μ.toMeasure := by
      apply integral_congr_ae
      exact ae_of_all _ fun ω => by push_cast; congr 1; ring
    _ = _ := integral_complex_ofReal

theorem finiteBesselLaplace_pos (ν : ℝ) (hν : -1 < ν) {N : ℕ} (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) :
    0 < finiteBesselLaplace N ν t := by
  let _ := isProbabilityMeasure_laguerreEigenvalueLaw ν hν hN
  exact integral_exp_pos (integrable_exp_neg_mul_of_nonneg (measurable_finiteLaguerreInverseMean N)
    (ae_finiteLaguerreInverseMean_nonneg ν N) ht)

theorem besselLaplace_pos (μ : ProbabilityMeasure InverseWishart.Omega) {t : ℝ} (ht : 0 ≤ t) :
    0 < besselLaplace μ t := by
  let X (ω : InverseWishart.Omega) := 4 * besselPointSum ω
  have hExp : Integrable (fun ω => Real.exp (-t * X ω)) μ.toMeasure :=
    integrable_exp_neg_mul_of_nonneg (measurable_besselPointSum.const_mul 4)
      (ae_of_all _ fun ω => mul_nonneg (by norm_num) (besselPointSum_nonneg ω)) ht
  have he : (fun ω => -t * X ω) = fun ω => -4 * t * besselPointSum ω := by
    funext ω
    dsimp only [X]
    ring
  have hIntegral := congrArg (fun (f : InverseWishart.Omega → ℝ) => ∫ ω, Real.exp (f ω) ∂μ.toMeasure) he
  unfold besselLaplace
  rw [← hIntegral]
  exact integral_exp_pos hExp

/-- To use weak convergence we test on all of `ℝ` with the bounded continuous
extension `x ↦ exp(-t max(x, 0))`. The laws are concentrated on `[0, ∞)`. -/
theorem tendsto_finiteBesselLaplace {ν : ℝ} (hν : -1 < ν) {μ : ProbabilityMeasure InverseWishart.Omega}
    (hμ : IsBesselInversePointLaw ν μ) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ => finiteBesselLaplace (n + 1) ν t) atTop (𝓝 (besselLaplace μ t)) := by
  let g (x : ℝ) := Real.exp (-t * max x 0)
  have hg₁ (x : ℝ) : ‖g x‖ ≤ 1 := by
    change ‖Real.exp (-t * max x 0)‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) (le_max_right _ _)
  let G : BoundedContinuousFunction ℝ ℝ := BoundedContinuousFunction.mkOfBound ⟨g, by dsimp [g]; fun_prop⟩ 2 (by
    intro x y
    change dist (g x) (g y) ≤ 2
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hg₁ x, hg₁ y]))
  have h := laguerreInverseMeanLimit ν hν μ hμ G
  have hF (n : ℕ) : (∫ x, G (finiteLaguerreInverseMean x) ∂InverseWishart.laguerreEigenvalueLaw ν (n + 1)) =
      finiteBesselLaplace (n + 1) ν t := by
    apply integral_congr_ae
    filter_upwards [ae_finiteLaguerreInverseMean_nonneg ν (n + 1)] with x hx
    change g (finiteLaguerreInverseMean x) = _
    simp only [g, max_eq_left hx]
  have hLim : (∫ ω, G (4 * besselPointSum ω) ∂μ.toMeasure) = besselLaplace μ t := by
    apply integral_congr_ae
    filter_upwards [] with ω
    have hn := besselPointSum_nonneg ω
    change Real.exp (-t * max (4 * besselPointSum ω) 0) = Real.exp (-4 * t * besselPointSum ω)
    rw [max_eq_left (show 0 ≤ 4 * besselPointSum ω by positivity)]
    congr 1
    ring
  simpa only [hF, hLim] using h

theorem tendstoLocallyUniformlyOn_finiteBesselLaplaceComplex {ν : ℝ} (hν : -1 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ) :
    TendstoLocallyUniformlyOn (fun n : ℕ => finiteBesselLaplaceComplex (n + 1) ν)
      (besselLaplaceComplex μ) atTop rightHalfPlane := by
  let F (n : ℕ) := finiteBesselLaplaceComplex (n + 1) ν
  have hF (n : ℕ) : AnalyticOnNhd ℂ (F n) rightHalfPlane :=
    analyticOnNhd_finiteBesselLaplaceComplex ν hν (Nat.succ_pos n)
  have hBound (K : Set ℂ) (_ : IsCompact K) (hK : K ⊆ rightHalfPlane) :
      ∃ M : ℝ, ∀ n z, z ∈ K → ‖F n z‖ ≤ M :=
    ⟨1, fun n z hz => norm_finiteBesselLaplaceComplex_le_one ν hν (Nat.succ_pos n)
      (show 0 < z.re from hK hz).le⟩
  have hReal (t : ℝ) (ht : 0 < t) :
      Tendsto (fun n => F n (t : ℂ)) atTop (𝓝 (besselLaplace μ t : ℂ)) := by
    simpa only [F, finiteBesselLaplaceComplex_ofReal, Function.comp_def] using
      (Complex.continuous_ofReal.tendsto _).comp (tendsto_finiteBesselLaplace hν hμ ht.le)
  obtain ⟨A, hA, hAReal, hLim⟩ := rightHalfPlane_normalFamily hF hBound hReal
  have hG := analyticOnNhd_besselLaplaceComplex μ
  have hSame : EqOn A (besselLaplaceComplex μ) rightHalfPlane :=
    rightHalfPlane_eqOn_of_eq_positiveReal hA hG (fun t ht =>
      (hAReal t ht).trans (besselLaplaceComplex_ofReal μ t).symm)
  exact hLim.congr_right fun _ hz => hSame hz

/-- Proposition 3.3 for the actual Bessel law at scale four. -/
theorem proposition3_3 : Proposition3_3 := by
  intro ν hν μ hμ
  have hF (n : ℕ) : AnalyticOnNhd ℂ (finiteBesselLaplaceComplex (n + 1) ν) rightHalfPlane :=
    analyticOnNhd_finiteBesselLaplaceComplex ν hν (Nat.succ_pos n)
  refine ⟨besselLaplaceComplex μ, analyticOnNhd_besselLaplaceComplex μ, hF,
    fun t _ => ⟨besselLaplaceComplex_ofReal μ t,
      fun n => finiteBesselLaplaceComplex_ofReal (n + 1) ν t⟩, ?_⟩
  intro z hz p
  exact (tendstoLocallyUniformlyOn_iteratedDeriv_rightHalfPlane hF
    (tendstoLocallyUniformlyOn_finiteBesselLaplaceComplex hν hμ) p).tendsto_at hz

end

end DistinguishedPainleve

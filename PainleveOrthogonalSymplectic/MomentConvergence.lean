module

public import PainleveOrthogonalSymplectic.MomentMajorants
public import SymplecticOrthogonal.LaplaceJets
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Conditional dominated convergence for the complex moment integrals of
Section 6. The only small-time input is a uniform bound for the required
Laplace derivative; finite exceptional ranks do not enter the limit. -/

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

def mellinJet (h : ℂ) (D : ℝ → ℝ) (z : ℝ) : ℂ :=
  positiveCpow z ((momentOrder h : ℂ) - h - 1) * (D z : ℂ)

private theorem norm_mellinJet (h : ℂ) (D : ℝ → ℝ) {z : ℝ} (hz : 0 < z) :
    ‖mellinJet h D z‖ = z ^ mellinMomentExponent h * |D z| := by
  simp only [mellinJet, norm_mul, norm_positiveCpow hz, Complex.norm_real,
    Real.norm_eq_abs]
  congr 2

private theorem measurable_mellinJet (h : ℂ) {D : ℝ → ℝ} (hD : Measurable D) :
    Measurable (mellinJet h D) :=
  (measurable_positiveCpow _).mul (Complex.continuous_ofReal.measurable.comp hD)

private def momentMajorant (a : ℝ) (h : ℂ) (δ C K : ℝ) (z : ℝ) : ℝ :=
  (Ioc 0 δ).indicator (fun x => C * mellinNearWeight a h x) z + K * mellinTailWeight h z

private theorem integrableOn_momentMajorant {a δ C K : ℝ} {h : ℂ}
    (hh : h.re < a + 1) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) :
    IntegrableOn (momentMajorant a h δ C K) (Ioi 0) := by
  have hNear : IntegrableOn (fun x => C * mellinNearWeight a h x) (Ioc 0 δ) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hδ).mp
      (intervalIntegrable_mellinNearWeight hh hδ hδ₁)).const_mul C
  exact (hNear.integrable_indicator measurableSet_Ioc).integrableOn.add
    ((integrableOn_mellinTailWeight h).const_mul K)

private theorem mellinJet_bound {a δ C K : ℝ} {h : ℂ} {D : ℝ → ℝ}
    (_hC : 0 ≤ C) (hK : 0 ≤ K)
    (hNear : ∀ z ∈ Ioc 0 δ, |D z| ≤ C * rho a (momentOrder h) z)
    (hTail : ∀ z > 0, δ < z → |D z| ≤ K * Real.exp (-z / 2))
    {z : ℝ} (hz : 0 < z) :
    ‖mellinJet h D z‖ ≤ momentMajorant a h δ C K z := by
  by_cases hzδ : z ≤ δ
  · rw [momentMajorant, indicator_of_mem (show z ∈ Ioc 0 δ from ⟨hz, hzδ⟩)]
    exact (norm_mellinIntegrand_le hz (hNear z ⟨hz, hzδ⟩)).trans
      (le_add_of_nonneg_right (mul_nonneg hK (mul_nonneg
        (Real.rpow_nonneg hz.le _) (Real.exp_nonneg _))))
  · rw [momentMajorant, indicator_of_notMem (by intro hm; exact hzδ hm.2), zero_add, norm_mellinJet h D hz]
    calc
      _ ≤ z ^ mellinMomentExponent h * (K * Real.exp (-z / 2)) :=
        mul_le_mul_of_nonneg_left (hTail z hz (lt_of_not_ge hzδ))
          (Real.rpow_nonneg hz.le _)
      _ = _ := by unfold mellinTailWeight; ring

/-- The complex Mellin integral converges under the Section 6 local rho
bound and an exponential tail bound. The derivative order is exactly (8). -/
theorem mellinJet_dominated_convergence {a δ C K : ℝ} {h : ℂ}
    {D : ℕ → ℝ → ℝ} {d : ℝ → ℝ}
    (hh : h.re < a + 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hD : ∀ N, Measurable (D N)) (hd : Measurable d)
    (hNear : ∀ᶠ N in atTop, ∀ z ∈ Ioc 0 δ,
      |D N z| ≤ C * rho a (momentOrder h) z)
    (hTail : ∀ᶠ N in atTop, ∀ z > 0, δ < z → |D N z| ≤ K * Real.exp (-z / 2))
    (hLim : ∀ z > 0, Tendsto (fun N => D N z) atTop (𝓝 (d z))) :
    IntegrableOn (fun z : ℝ => z ^ mellinMomentExponent h * |d z|) (Ioi 0) ∧
    (∀ᶠ N in atTop, IntegrableOn
      (fun z : ℝ => z ^ mellinMomentExponent h * |D N z|) (Ioi 0)) ∧
    Tendsto (fun N => ∫ z : ℝ in Ioi 0, mellinJet h (D N) z) atTop
      (𝓝 (∫ z : ℝ in Ioi 0, mellinJet h d z)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let B := momentMajorant a h δ C K
  have hB : Integrable B μ := integrableOn_momentMajorant hh hδ.le hδ₁
  have hpos : ∀ᵐ z ∂μ, 0 < z := ae_restrict_mem measurableSet_Ioi
  have hBound : ∀ᶠ N in atTop, ∀ᵐ z ∂μ, ‖mellinJet h (D N) z‖ ≤ B z := by
    filter_upwards [hNear, hTail] with N hNnear hNtail
    exact hpos.mono fun z hz => mellinJet_bound hC hK hNnear hNtail hz
  have hLimJet (z : ℝ) (hz : 0 < z) :
      Tendsto (fun N => mellinJet h (D N) z) atTop (𝓝 (mellinJet h d z)) :=
    tendsto_const_nhds.mul ((Complex.continuous_ofReal.tendsto _).comp (hLim z hz))
  have hLimitBound : ∀ᵐ z ∂μ, ‖mellinJet h d z‖ ≤ B z := by
    have hAllBound : ∀ᶠ N in atTop, ∀ z > 0, ‖mellinJet h (D N) z‖ ≤ B z := by
      filter_upwards [hNear, hTail] with N hNnear hNtail z hz
      exact mellinJet_bound hC hK hNnear hNtail hz
    filter_upwards [hpos] with z hz
    exact le_of_tendsto ((hLimJet z hz).norm)
      (hAllBound.mono fun N hN => hN z hz)
  have hI : Integrable (mellinJet h d) μ :=
    hB.mono' (measurable_mellinJet h hd).aestronglyMeasurable hLimitBound
  have hIN : ∀ᶠ N in atTop, Integrable (mellinJet h (D N)) μ :=
    hBound.mono fun N hN => hB.mono'
      (measurable_mellinJet h (hD N)).aestronglyMeasurable hN
  refine ⟨hI.norm.congr (hpos.mono fun z hz => norm_mellinJet h d hz),
    hIN.mono (fun N hN => hN.norm.congr (hpos.mono fun z hz => norm_mellinJet h (D N) hz)), ?_⟩
  exact tendsto_integral_filter_of_dominated_convergence B
    (Eventually.of_forall fun N => (measurable_mellinJet h (hD N)).aestronglyMeasurable)
    hBound hB (hpos.mono fun z hz => hLimJet z hz)

private theorem exp_neg_mul_pow_le {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) (n : ℕ) :
    Real.exp (-t * y) * y ^ n ≤ (n.factorial : ℝ) / t ^ n := by
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h := (div_le_iff₀ hfac).mp
    (Real.pow_div_factorial_le_exp (t * y) (mul_nonneg ht.le hy) n)
  have he : Real.exp (-t * y) * Real.exp (t * y) = 1 := by
    rw [← Real.exp_add, show -t * y + t * y = 0 by ring, Real.exp_zero]
  apply (le_div_iff₀ (pow_pos ht n)).mpr
  calc
    _ = Real.exp (-t * y) * (t * y) ^ n := by rw [mul_pow]; ring
    _ ≤ Real.exp (-t * y) * (Real.exp (t * y) * n.factorial) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, he, one_mul]

private theorem tiltedPower_tail_bound (n : ℕ) {δ z y : ℝ}
    (hδ : 0 < δ) (hz : δ ≤ z) (hy : 1 ≤ y) :
    y ^ n * Real.exp (-z * y) ≤
      ((n.factorial : ℝ) / (δ / 2) ^ n) * Real.exp (-z / 2) := by
  have hδ₂ : 0 < δ / 2 := by positivity
  have hK : 0 ≤ (n.factorial : ℝ) / (δ / 2) ^ n := by positivity
  have harg : z / 2 ≤ (z - δ / 2) * y := by
    calc
      _ ≤ z - δ / 2 := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by linarith) hy
  calc
    _ = (Real.exp (-(δ / 2) * y) * y ^ n) *
        Real.exp (-(z - δ / 2) * y) := by
      have he : Real.exp (-z * y) = Real.exp (-(δ / 2) * y) *
          Real.exp (-(z - δ / 2) * y) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [he]
      ring
    _ ≤ ((n.factorial : ℝ) / (δ / 2) ^ n) * Real.exp (-z / 2) :=
      mul_le_mul (exp_neg_mul_pow_le hδ₂ (zero_le_one.trans hy) n)
        (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _) hK

/-- Support in `[1,∞)` gives a uniform exponential tail bound for every
positive-time Laplace derivative, independently of moments at zero. -/
theorem abs_iteratedDeriv_laplace_tail {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : Measurable Y) (hY₁ : ∀ᵐ ω ∂μ, 1 ≤ Y ω)
    (n : ℕ) {δ z : ℝ} (hδ : 0 < δ) (hz : δ ≤ z) :
    |iteratedDeriv n (laplace μ Y) z| ≤
      ((n.factorial : ℝ) / (δ / 2) ^ n) * Real.exp (-z / 2) := by
  have hpos : 0 < z := hδ.trans_le hz
  have hY₀ := hY₁.mono fun _ hω => zero_le_one.trans hω
  rw [iteratedDeriv_laplace hY hY₀ n hpos, abs_mul, abs_pow,
    abs_neg, abs_one, one_pow, one_mul]
  have h := norm_integral_le_of_norm_le_const
    (μ := μ) (C := ((n.factorial : ℝ) / (δ / 2) ^ n) * Real.exp (-z / 2))
    (hY₁.mono fun ω hω => by
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (zero_le_one.trans hω) _)
        (Real.exp_nonneg _))]
      exact tiltedPower_tail_bound n hδ hz hω)
  simpa [Measure.real] using h

private def clippedTiltedPower (n : ℕ) (z x : ℝ) : ℝ :=
  (max 1 x) ^ n * Real.exp (-z * max 1 x)

private def boundedTiltedPower (n : ℕ) {z : ℝ} (hz : 0 < z) :
    BoundedContinuousFunction ℝ ℝ := by
  let K : ℝ := (n.factorial : ℝ) / z ^ n
  have hbound (x : ℝ) : ‖clippedTiltedPower n z x‖ ≤ K := by
    have hp : 0 ≤ max 1 x := zero_le_one.trans (le_max_left _ _)
    rw [clippedTiltedPower, Real.norm_of_nonneg (mul_nonneg (pow_nonneg hp _)
      (Real.exp_nonneg _)), mul_comm]
    exact exp_neg_mul_pow_le hz hp n
  refine BoundedContinuousFunction.mkOfBound
    ⟨clippedTiltedPower n z, by unfold clippedTiltedPower; fun_prop⟩ (K + K) ?_
  intro x y
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (hbound x) (hbound y))

/-- Weak convergence of nonnegative statistics bounded below by one gives
convergence of every positive-time Laplace derivative. -/
theorem tendsto_iteratedDeriv_laplace_of_weak
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (μ N)]
    {Y : ∀ N, Ω N → ℝ}
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {X : Ξ → ℝ} (hY : ∀ N, Measurable (Y N)) (hX : Measurable X)
    (hY₁ : ∀ N, ∀ᵐ ω ∂μ N, 1 ≤ Y N ω) (hX₁ : ∀ᵐ ω ∂ν, 1 ≤ X ω)
    (hWeak : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun N => ∫ ω, f (Y N ω) ∂μ N) atTop (𝓝 (∫ ω, f (X ω) ∂ν)))
    (n : ℕ) {z : ℝ} (hz : 0 < z) :
    Tendsto (fun N => iteratedDeriv n (laplace (μ N) (Y N)) z) atTop
      (𝓝 (iteratedDeriv n (laplace ν X) z)) := by
  have hEqN (N : ℕ) : (∫ ω, boundedTiltedPower n hz (Y N ω) ∂μ N) =
      ∫ ω, Y N ω ^ n * Real.exp (-z * Y N ω) ∂μ N := by
    apply integral_congr_ae
    exact (hY₁ N).mono fun ω hω => by simp [boundedTiltedPower, clippedTiltedPower, max_eq_right hω]
  have hEqX : (∫ ω, boundedTiltedPower n hz (X ω) ∂ν) =
      ∫ ω, X ω ^ n * Real.exp (-z * X ω) ∂ν := by
    apply integral_congr_ae
    exact hX₁.mono fun ω hω => by simp [boundedTiltedPower, clippedTiltedPower, max_eq_right hω]
  have h := hWeak (boundedTiltedPower n hz)
  simp only [hEqN, hEqX] at h
  simpa only [iteratedDeriv_laplace (hY _) ((hY₁ _).mono fun _ hω => zero_le_one.trans hω) n hz,
    iteratedDeriv_laplace hX (hX₁.mono fun _ hω => zero_le_one.trans hω) n hz] using
      h.const_mul ((-1 : ℝ) ^ n)

private theorem measurable_laplace {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [SFinite μ] {Y : Ω → ℝ} (hY : Measurable Y) :
    Measurable (laplace μ Y) := by
  have hm : Measurable (fun p : ℝ × Ω => Real.exp (-p.1 * Y p.2)) :=
    Real.continuous_exp.measurable.comp (measurable_fst.neg.mul (hY.comp measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_iteratedDeriv {f : ℝ → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable (iteratedDeriv n f) := by
  cases n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n => rw [iteratedDeriv_succ]; exact measurable_deriv _

/-- Section 6 for arbitrary probability laws supported in `[1,∞)`. A local
uniform derivative bound and weak convergence suffice for convergence of
all complex moments in the open range, including negative real parts. -/
theorem moment_tendsto_of_small_time_bound
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (μ N)]
    {Y : ∀ N, Ω N → ℝ}
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {X : Ξ → ℝ} {a δ C : ℝ} {h : ℂ}
    (hY : ∀ N, Measurable (Y N)) (hX : Measurable X)
    (hY₁ : ∀ N, ∀ᵐ ω ∂μ N, 1 ≤ Y N ω) (hX₁ : ∀ᵐ ω ∂ν, 1 ≤ X ω)
    (hWeak : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun N => ∫ ω, f (Y N ω) ∂μ N) atTop (𝓝 (∫ ω, f (X ω) ∂ν)))
    (hh : h.re < a + 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hC : 0 ≤ C)
    (hSmall : ∀ᶠ N in atTop, ∀ z ∈ Ioc 0 δ,
      |iteratedDeriv (momentOrder h) (laplace (μ N) (Y N)) z| ≤
        C * rho a (momentOrder h) z) :
    Integrable (fun ω => positiveCpow (X ω) h) ν ∧
    Tendsto (fun N => ∫ ω, positiveCpow (Y N ω) h ∂μ N) atTop
      (𝓝 (∫ ω, positiveCpow (X ω) h ∂ν)) ∧
    IntegrableOn (fun z : ℝ => mellinJet h
      (iteratedDeriv (momentOrder h) (laplace ν X)) z) (Ioi 0) ∧
    (∫ ω, positiveCpow (X ω) h ∂ν) = laplaceMoment (laplace ν X) h (momentOrder h) := by
  let n := momentOrder h
  let K : ℝ := (n.factorial : ℝ) / (δ / 2) ^ n
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hM := mellinJet_dominated_convergence hh hδ hδ₁ hC hK
    (fun N => measurable_iteratedDeriv (measurable_laplace (hY N)) n)
    (measurable_iteratedDeriv (measurable_laplace hX) n) hSmall
    (Eventually.of_forall fun N z hz hzδ =>
      abs_iteratedDeriv_laplace_tail (hY N) (hY₁ N) n hδ hzδ.le)
    (fun z hz => tendsto_iteratedDeriv_laplace_of_weak hY hX hY₁ hX₁ hWeak n hz)
  have hId := laplace_moment_identity hX (hX₁.mono fun _ hω => zero_lt_one.trans_le hω)
    h n (re_lt_momentOrder h) hM.1
  have hIdN : ∀ᶠ N in atTop,
      (∫ ω, positiveCpow (Y N ω) h ∂μ N) = laplaceMoment (laplace (μ N) (Y N)) h n :=
    hM.2.1.mono fun N hN =>
      (laplace_moment_identity (hY N) ((hY₁ N).mono fun _ hω => zero_lt_one.trans_le hω)
        h n (re_lt_momentOrder h) hN).2.2
  have hT : Tendsto (fun N => laplaceMoment (laplace (μ N) (Y N)) h n) atTop
      (𝓝 (laplaceMoment (laplace ν X) h n)) :=
    hM.2.2.const_mul ((-1 : ℂ) ^ n / Complex.Gamma ((n : ℂ) - h))
  rw [← hId.2.2] at hT
  exact ⟨hId.1, hT.congr' (hIdN.mono fun _ hN => hN.symm), hId.2.1, hId.2.2⟩

/-- The finite transform in (14), including the constant shift in (11). -/
def jacobiStatisticLaplace (N : ℕ) (a b : ℝ) : ℝ → ℝ :=
  laplace (SymplecticOrthogonal.jacobiLaw N a b) jacobiStatistic

/-- The transform of the standard-kernel statistic `1 + 2e(a)`. -/
def limitStatisticLaplace (ν : ProbabilityMeasure InverseWishart.Omega) : ℝ → ℝ :=
  laplace ν.toMeasure limitStatistic

theorem measurable_jacobiStatistic (N : ℕ) : Measurable (@jacobiStatistic N) :=
  ((SymplecticOrthogonal.measurable_scaledJacobiPowerSum N 1).div_const 2).const_add 1

theorem measurable_limitStatistic : Measurable limitStatistic :=
  (((SymplecticOrthogonal.measurable_besselPowerSum 1).div_const 4).const_mul 2).const_add 1

theorem ae_one_le_jacobiStatistic (N : ℕ) (a b : ℝ) :
    ∀ᵐ x ∂SymplecticOrthogonal.jacobiLaw N a b, 1 ≤ jacobiStatistic x := by
  filter_upwards [SymplecticOrthogonal.ae_scaledJacobiPowerSum_one_nonneg N a b] with x hx
  change 1 ≤ 1 + SymplecticOrthogonal.scaledJacobiPowerSum 1 x / 2
  linarith

theorem one_le_limitStatistic (ω : InverseWishart.Omega) : 1 ≤ limitStatistic ω := by
  change 1 ≤ 1 + 2 * (SymplecticOrthogonal.besselPowerSum 1 ω / 4)
  have h : 0 ≤ SymplecticOrthogonal.besselPowerSum 1 ω := ENNReal.toReal_nonneg
  linarith


 
theorem jacobiStatistic_weak_of_proposition1_11 (hProp : Proposition1_11)
    {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : SymplecticOrthogonal.IsBesselLaw a ν)
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun N => ∫ x, f (jacobiStatistic x) ∂SymplecticOrthogonal.jacobiLaw N a b)
      atTop (𝓝 (∫ ω, f (limitStatistic ω) ∂ν.toMeasure)) := by
  let affine : ContinuousMap ℝ ℝ := ⟨fun x => 1 + x / 2, by fun_prop⟩
  have h := hProp a b ν ha hb hν (f.compContinuous affine)
  have hstat (ω : InverseWishart.Omega) :
      1 + 4 * standardBesselInverseSum ω / 2 = limitStatistic ω := by
    unfold limitStatistic
    ring
  simpa only [BoundedContinuousFunction.compContinuous_apply, affine,
    ContinuousMap.coe_mk, jacobiStatistic, hstat] using h

/-- The Section 6 conditional convergence statement in the full Jacobi
range. The only analytic estimate assumed here is the eventual small-time
bound for derivative order (8); Proposition 1.11 supplies the jet limits. -/
theorem jacobiMoment_tendsto_of_small_time_bound (hProp : Proposition1_11)
    {a b δ C : ℝ} {h : ℂ} (ha : -1 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : SymplecticOrthogonal.IsBesselLaw a ν)
    (hh : h.re < a + 1) (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hC : 0 ≤ C)
    (hSmall : ∀ᶠ N in atTop, ∀ z ∈ Ioc 0 δ,
      |iteratedDeriv (momentOrder h) (jacobiStatisticLaplace N a b) z| ≤
        C * rho a (momentOrder h) z) :
    Integrable (fun ω => positiveCpow (limitStatistic ω) h) ν.toMeasure ∧
    Tendsto (fun N => jacobiMoment N a b h) atTop (𝓝 (besselMoment ν h)) ∧
    IntegrableOn (fun z : ℝ => mellinJet h
      (iteratedDeriv (momentOrder h) (limitStatisticLaplace ν)) z) (Ioi 0) ∧
    besselMoment ν h = laplaceMoment (limitStatisticLaplace ν) h (momentOrder h) := by
  let _ : ∀ N, IsProbabilityMeasure (SymplecticOrthogonal.jacobiLaw N a b) :=
    fun N => SymplecticOrthogonal.jacobi_isProbability N a b ha hb
  exact moment_tendsto_of_small_time_bound
    (μ := fun N => SymplecticOrthogonal.jacobiLaw N a b)
    (Y := fun N => @jacobiStatistic N) (X := limitStatistic)
    measurable_jacobiStatistic measurable_limitStatistic
    (fun N => ae_one_le_jacobiStatistic N a b) (ae_of_all _ one_le_limitStatistic)
    (jacobiStatistic_weak_of_proposition1_11 hProp ha hb hν) hh hδ hδ₁ hC hSmall

end

end PainleveOrthogonalSymplectic

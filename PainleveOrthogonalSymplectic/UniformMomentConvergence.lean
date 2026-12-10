module

public import PainleveOrthogonalSymplectic.MomentConvergence
public import SymplecticOrthogonal.JacobiFirstMean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.FieldSimp

/-! An independent bounded-truncation check of scalar complex moment
convergence. Uniform higher real moments are an explicit hypothesis; the
Section 6 Laplace-integral proof remains in `MomentConvergence`. -/

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

private def positiveClip (R x : ℝ) : ℝ := min R (max 1 x)

private theorem one_le_positiveClip {R : ℝ} (hR : 1 ≤ R) (x : ℝ) :
    1 ≤ positiveClip R x := le_min hR (le_max_left _ _)

private theorem continuous_positiveClip (R : ℝ) : Continuous (positiveClip R) :=
  continuous_const.min (continuous_const.max continuous_id)

private def boundedClippedRpow (r R : ℝ) (hr : 0 ≤ r) (hR : 1 ≤ R) :
    BoundedContinuousFunction ℝ ℝ := by
  have hcont : Continuous (fun x => positiveClip R x ^ r) :=
    (continuous_positiveClip R).rpow_const (fun x => Or.inl
      (zero_lt_one.trans_le (one_le_positiveClip hR x)).ne')
  have hbound (x : ℝ) : ‖positiveClip R x ^ r‖ ≤ R ^ r := by
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (zero_le_one.trans (one_le_positiveClip hR x)) _)]
    exact Real.rpow_le_rpow (zero_le_one.trans (one_le_positiveClip hR x)) (min_le_left _ _) hr
  refine BoundedContinuousFunction.mkOfBound ⟨_, hcont⟩ (R ^ r + R ^ r) ?_
  intro x y
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (hbound x) (hbound y))

private theorem integrable_boundedTest {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {μ : Measure ℝ} [IsFiniteMeasure μ]
    (f : BoundedContinuousFunction ℝ E) : Integrable f μ :=
  Integrable.of_bound f.continuous.measurable.aestronglyMeasurable ‖f‖
    (ae_of_all _ fun x => f.norm_coe_le_norm x)

/-- A uniform upper real moment passes to a weak limit. The proof uses
bounded continuous clipping followed by Fatou's lemma. -/
theorem integrable_rpow_of_weak_uniform_bound
    {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} {r C : ℝ}
    (hWeak : Tendsto μ atTop (𝓝 ν)) (hr : 0 ≤ r) (hC : 0 ≤ C)
    (hSupp : ∀ N, ∀ᵐ x ∂(μ N).toMeasure, 1 ≤ x)
    (hSuppLim : ∀ᵐ x ∂ν.toMeasure, 1 ≤ x)
    (hMoment : ∀ N, Integrable (fun x : ℝ => x ^ r) (μ N).toMeasure ∧
      (∫ x : ℝ, x ^ r ∂(μ N).toMeasure) ≤ C) :
    Integrable (fun x : ℝ => x ^ r) ν.toMeasure ∧
      (∫ x : ℝ, x ^ r ∂ν.toMeasure) ≤ C := by
  let F (n : ℕ) : ℝ → ℝ := boundedClippedRpow r (n + 1) hr (by norm_num)
  have hI (n : ℕ) : Integrable (F n) ν.toMeasure :=
    integrable_boundedTest (boundedClippedRpow r (n + 1) hr (by norm_num))
  have hBound (n : ℕ) : (∫ x, F n x ∂ν.toMeasure) ≤ C := by
    have hT := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hWeak
      (boundedClippedRpow r (n + 1) hr (by norm_num))
    apply le_of_tendsto hT
    apply Eventually.of_forall
    intro N
    apply le_trans (integral_mono_ae
      (integrable_boundedTest (boundedClippedRpow r (n + 1) hr (by norm_num))) (hMoment N).1 ?_)
      (hMoment N).2
    exact (hSupp N).mono fun x hx => Real.rpow_le_rpow
      (zero_le_one.trans (one_le_positiveClip (by norm_num) x))
      ((min_le_right _ _).trans_eq (max_eq_right hx)) hr
  have hPoint : ∀ᵐ x ∂ν.toMeasure, Tendsto (fun n => F n x) atTop (𝓝 (x ^ r)) := by
    filter_upwards [hSuppLim] with x hx
    have hN : ∀ᶠ n : ℕ in atTop, x ≤ (n : ℝ) + 1 :=
      by
        filter_upwards [(tendsto_natCast_atTop_atTop :
          Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually (eventually_ge_atTop x)] with n hn
        linarith
    apply tendsto_const_nhds.congr'
    exact hN.mono fun n hn => by simp [F, boundedClippedRpow, positiveClip, max_eq_right hx,
      min_eq_right hn]
  have hNN (n : ℕ) : ∀ᵐ x ∂ν.toMeasure, 0 ≤ F n x :=
    ae_of_all _ fun x => Real.rpow_nonneg
      (zero_le_one.trans (one_le_positiveClip (by norm_num) x)) _
  have hFatou : (∫⁻ x, ENNReal.ofReal (x ^ r) ∂ν.toMeasure) ≤ ENNReal.ofReal C := by
    calc
      _ = ∫⁻ x, liminf (fun n => ENNReal.ofReal (F n x)) atTop ∂ν.toMeasure := by
        apply lintegral_congr_ae
        exact hPoint.mono fun x hx => ((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq.symm
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal (F n x) ∂ν.toMeasure) atTop :=
        lintegral_liminf_le fun n =>
          (boundedClippedRpow r (n + 1) hr (by norm_num)).continuous.measurable.ennreal_ofReal
      _ ≤ _ := liminf_le_of_frequently_le' (Eventually.of_forall fun n => by
        rw [← ofReal_integral_eq_lintegral_ofReal (hI n) (hNN n)]
        exact ENNReal.ofReal_le_ofReal (hBound n)).frequently
  have hNonneg : ∀ᵐ x ∂ν.toMeasure, 0 ≤ x ^ r :=
    hSuppLim.mono fun x hx => Real.rpow_nonneg (zero_le_one.trans hx) _
  have hInt : Integrable (fun x : ℝ => x ^ r) ν.toMeasure :=
    ⟨(measurable_id.pow_const r).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hNonneg).mpr (hFatou.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt, ?_⟩
  have hEq := ofReal_integral_eq_lintegral_ofReal hInt hNonneg
  rw [← hEq] at hFatou
  exact (ENNReal.ofReal_le_ofReal_iff hC).mp hFatou

private def boundedClippedCpow (h : ℂ) (R : ℝ) (hR : 1 ≤ R) :
    BoundedContinuousFunction ℝ ℂ := by
  have hpos (x : ℝ) : 0 < positiveClip R x :=
    zero_lt_one.trans_le (one_le_positiveClip hR x)
  have hcont : Continuous (fun x => positiveCpow (positiveClip R x) h) := by
    have heq : (fun x => positiveCpow (positiveClip R x) h) =
        fun x => Complex.exp ((Real.log (positiveClip R x) : ℂ) * h) := by
      funext x
      simp only [positiveCpow, ite_eq_left (hpos x)]
    rw [heq]
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp ((continuous_positiveClip R).log
        (fun x => (hpos x).ne'))).mul continuous_const)
  have hbound (x : ℝ) : ‖positiveCpow (positiveClip R x) h‖ ≤ R ^ max 0 h.re := by
    rw [norm_positiveCpow (hpos x)]
    exact (Real.rpow_le_rpow_of_exponent_le (one_le_positiveClip hR x) (le_max_right _ _)).trans
      (Real.rpow_le_rpow (hpos x).le (min_le_left _ _) (le_max_left _ _))
  refine BoundedContinuousFunction.mkOfBound ⟨_, hcont⟩
    (R ^ max 0 h.re + R ^ max 0 h.re) ?_
  intro x y
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add (hbound x) (hbound y))

private theorem cpow_clip_error {h : ℂ} {r R x : ℝ}
    (hr : max 0 h.re < r) (hR : 1 ≤ R) (hx : 1 ≤ x) :
    ‖positiveCpow x h - boundedClippedCpow h R hR x‖ ≤
      2 * R ^ (max 0 h.re - r) * x ^ r := by
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hRpos : 0 < R := zero_lt_one.trans_le hR
  change ‖positiveCpow x h - positiveCpow (positiveClip R x) h‖ ≤ _
  by_cases hxR : x ≤ R
  · simp only [positiveClip, max_eq_right hx, min_eq_right hxR, sub_self, norm_zero]
    positivity
  · have hRx : R ≤ x := (lt_of_not_ge hxR).le
    rw [positiveClip, max_eq_right hx, min_eq_left hRx]
    have hPower : x ^ max 0 h.re ≤ R ^ (max 0 h.re - r) * x ^ r := by
      calc
        _ = x ^ (max 0 h.re - r) * x ^ r := by
          rw [← Real.rpow_add hxpos]
          congr 1
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hRpos hRx (sub_nonpos.mpr hr.le))
          (Real.rpow_nonneg hxpos.le _)
    calc
      _ ≤ ‖positiveCpow x h‖ + ‖positiveCpow R h‖ := norm_sub_le _ _
      _ = x ^ h.re + R ^ h.re := by rw [norm_positiveCpow hxpos, norm_positiveCpow hRpos]
      _ ≤ x ^ max 0 h.re + x ^ max 0 h.re :=
        add_le_add (Real.rpow_le_rpow_of_exponent_le hx (le_max_right _ _))
          ((Real.rpow_le_rpow_of_exponent_le hR (le_max_right _ _)).trans
            (Real.rpow_le_rpow hRpos.le hRx (le_max_left _ _)))
      _ ≤ _ := by linarith

private theorem integrable_cpow_of_rpow {μ : Measure ℝ} {h : ℂ} {r : ℝ}
    (hSupp : ∀ᵐ x ∂μ, 1 ≤ x) (hI : Integrable (fun x : ℝ => x ^ r) μ)
    (hr : h.re ≤ r) : Integrable (fun x => positiveCpow x h) μ := by
  refine hI.mono' (measurable_positiveCpow h).aestronglyMeasurable ?_
  filter_upwards [hSupp] with x hx
  rw [norm_positiveCpow (zero_lt_one.trans_le hx)]
  exact Real.rpow_le_rpow_of_exponent_le hx hr

private theorem integral_cpow_clip_error {μ : Measure ℝ} [IsFiniteMeasure μ]
    {h : ℂ} {r R C : ℝ} (hr : max 0 h.re < r) (hR : 1 ≤ R)
    (hSupp : ∀ᵐ x ∂μ, 1 ≤ x) (hI : Integrable (fun x : ℝ => x ^ r) μ)
    (hBound : (∫ x : ℝ, x ^ r ∂μ) ≤ C) :
    ‖(∫ x, positiveCpow x h ∂μ) - (∫ x, boundedClippedCpow h R hR x ∂μ)‖ ≤
      2 * R ^ (max 0 h.re - r) * C := by
  have hIc := integrable_cpow_of_rpow hSupp hI ((le_max_right _ _).trans hr.le)
  rw [← integral_sub hIc (integrable_boundedTest (boundedClippedCpow h R hR))]
  have hE : 0 ≤ 2 * R ^ (max 0 h.re - r) := by positivity
  calc
    _ ≤ ∫ x : ℝ, (2 * R ^ (max 0 h.re - r)) * x ^ r ∂μ :=
      norm_integral_le_of_norm_le (hI.const_mul _) (hSupp.mono fun x hx => cpow_clip_error hr hR hx)
    _ = (2 * R ^ (max 0 h.re - r)) * ∫ x : ℝ, x ^ r ∂μ := integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hBound hE

/-- Weak convergence plus a uniform higher real moment implies convergence
of the complex powers. This argument is independent of the Painlevé/Laplace
integral route and retains every complex exponent below the real bound. -/
theorem cpow_moments_tendsto_of_weak_uniform_rpow
    {μ : ℕ → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} {r C : ℝ} {h : ℂ}
    (hWeak : Tendsto μ atTop (𝓝 ν)) (hr : max 0 h.re < r) (hC : 0 ≤ C)
    (hSupp : ∀ N, ∀ᵐ x ∂(μ N).toMeasure, 1 ≤ x)
    (hSuppLim : ∀ᵐ x ∂ν.toMeasure, 1 ≤ x)
    (hMoment : ∀ N, Integrable (fun x : ℝ => x ^ r) (μ N).toMeasure ∧
      (∫ x : ℝ, x ^ r ∂(μ N).toMeasure) ≤ C) :
    Integrable (fun x => positiveCpow x h) ν.toMeasure ∧
    Tendsto (fun N => ∫ x, positiveCpow x h ∂(μ N).toMeasure) atTop
      (𝓝 (∫ x, positiveCpow x h ∂ν.toMeasure)) := by
  have hrpos : 0 < r := (le_max_left 0 h.re).trans_lt hr
  obtain ⟨hIr, hBoundLim⟩ := integrable_rpow_of_weak_uniform_bound hWeak hrpos.le hC
    hSupp hSuppLim hMoment
  refine ⟨integrable_cpow_of_rpow hSuppLim hIr ((le_max_right _ _).trans hr.le), ?_⟩
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  have hPow : Tendsto (fun R : ℝ => R ^ (max 0 h.re - r)) atTop (𝓝 0) := by
    have he : max 0 h.re - r = -(r - max 0 h.re) := by ring
    rw [he]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hr)
  have hErr : Tendsto (fun R : ℝ => 2 * R ^ (max 0 h.re - r) * C) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using (hPow.const_mul 2).mul_const C
  have hSmall : ∀ᶠ R : ℝ in atTop, 2 * R ^ (max 0 h.re - r) * C < ε / 3 :=
    hErr.eventually (gt_mem_nhds (by positivity))
  obtain ⟨R, hR, hSmallR⟩ := ((eventually_ge_atTop (1 : ℝ)).and hSmall).exists
  have hTrunc := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hWeak
    (boundedClippedCpow h R hR)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hTrunc (ε / 3) (by positivity)
  refine ⟨N₀, fun N hN => ?_⟩
  have hEN := integral_cpow_clip_error hr hR (hSupp N) (hMoment N).1 (hMoment N).2
  have hEL := integral_cpow_clip_error hr hR hSuppLim hIr hBoundLim
  have hMid := hN₀ N hN
  calc
    _ ≤ dist (∫ x, positiveCpow x h ∂(μ N).toMeasure)
          (∫ x, boundedClippedCpow h R hR x ∂(μ N).toMeasure) +
        dist (∫ x, boundedClippedCpow h R hR x ∂(μ N).toMeasure)
          (∫ x, positiveCpow x h ∂ν.toMeasure) := dist_triangle _ _ _
    _ ≤ dist (∫ x, positiveCpow x h ∂(μ N).toMeasure)
          (∫ x, boundedClippedCpow h R hR x ∂(μ N).toMeasure) +
        (dist (∫ x, boundedClippedCpow h R hR x ∂(μ N).toMeasure)
          (∫ x, boundedClippedCpow h R hR x ∂ν.toMeasure) +
        dist (∫ x, boundedClippedCpow h R hR x ∂ν.toMeasure)
          (∫ x, positiveCpow x h ∂ν.toMeasure)) :=
      add_le_add le_rfl (dist_triangle _ _ _)
    _ < ε := by
      rw [dist_comm (∫ x, boundedClippedCpow h R hR x ∂ν.toMeasure), dist_eq_norm]
      simp only [dist_eq_norm] at hMid ⊢
      linarith

/-- The same result for random variables on possibly different probability
spaces, expressed directly in terms of bounded continuous test functions. -/
theorem cpow_moments_tendsto_of_weak_uniform_rpow_laws
    {Ω : ℕ → Type*} [∀ N, MeasurableSpace (Ω N)]
    {μ : ∀ N, Measure (Ω N)} [∀ N, IsProbabilityMeasure (μ N)]
    {Y : ∀ N, Ω N → ℝ}
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    {X : Ξ → ℝ} {r C : ℝ} {h : ℂ}
    (hY : ∀ N, Measurable (Y N)) (hX : Measurable X)
    (hSupp : ∀ N, ∀ᵐ ω ∂μ N, 1 ≤ Y N ω) (hSuppLim : ∀ᵐ ω ∂ν, 1 ≤ X ω)
    (hWeak : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun N => ∫ ω, f (Y N ω) ∂μ N) atTop (𝓝 (∫ ω, f (X ω) ∂ν)))
    (hr : max 0 h.re < r) (hC : 0 ≤ C)
    (hMoment : ∀ N, Integrable (fun ω => Y N ω ^ r) (μ N) ∧
      (∫ ω, Y N ω ^ r ∂μ N) ≤ C) :
    Integrable (fun ω => positiveCpow (X ω) h) ν ∧
    Tendsto (fun N => ∫ ω, positiveCpow (Y N ω) h ∂μ N) atTop
      (𝓝 (∫ ω, positiveCpow (X ω) h ∂ν)) := by
  let P (N : ℕ) : ProbabilityMeasure ℝ := (μ N).toProbabilityMeasure.map (Y N)
  let Q : ProbabilityMeasure ℝ := ν.toProbabilityMeasure.map X
  have hWeakP : Tendsto P atTop (𝓝 Q) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have hEqN (N : ℕ) : (∫ x, f x ∂(P N).toMeasure) = ∫ ω, f (Y N ω) ∂μ N :=
      integral_map_of_stronglyMeasurable (hY N) f.continuous.measurable.stronglyMeasurable
    have hEqX : (∫ x, f x ∂Q.toMeasure) = ∫ ω, f (X ω) ∂ν :=
      integral_map_of_stronglyMeasurable hX f.continuous.measurable.stronglyMeasurable
    simpa only [hEqN, hEqX] using hWeak f
  have hSuppP (N : ℕ) : ∀ᵐ x ∂(P N).toMeasure, 1 ≤ x := by
    change ∀ᵐ x ∂(μ N).map (Y N), 1 ≤ x
    exact (ae_map_iff (hY N).aemeasurable measurableSet_Ici).mpr (hSupp N)
  have hSuppQ : ∀ᵐ x ∂Q.toMeasure, 1 ≤ x := by
    change ∀ᵐ x ∂ν.map X, 1 ≤ x
    exact (ae_map_iff hX.aemeasurable measurableSet_Ici).mpr hSuppLim
  have hMomentP (N : ℕ) : Integrable (fun x : ℝ => x ^ r) (P N).toMeasure ∧
      (∫ x : ℝ, x ^ r ∂(P N).toMeasure) ≤ C := by
    constructor
    · exact (integrable_map_measure (measurable_id.pow_const r).aestronglyMeasurable
        (hY N).aemeasurable).mpr (hMoment N).1
    · have heq : (∫ x : ℝ, x ^ r ∂(μ N).map (Y N)) = ∫ ω, Y N ω ^ r ∂μ N := by
        simpa only [id_eq] using integral_map_of_stronglyMeasurable
          (μ := μ N) (hY N) (measurable_id.pow_const r).stronglyMeasurable
      exact heq.trans_le (hMoment N).2
  obtain ⟨hInt, hLim⟩ := cpow_moments_tendsto_of_weak_uniform_rpow hWeakP hr hC
    hSuppP hSuppQ hMomentP
  have hEqN (N : ℕ) : (∫ x, positiveCpow x h ∂(P N).toMeasure) =
      ∫ ω, positiveCpow (Y N ω) h ∂μ N :=
    integral_map_of_stronglyMeasurable (hY N) (measurable_positiveCpow h).stronglyMeasurable
  have hEqX : (∫ x, positiveCpow x h ∂Q.toMeasure) =
      ∫ ω, positiveCpow (X ω) h ∂ν :=
    integral_map_of_stronglyMeasurable hX (measurable_positiveCpow h).stronglyMeasurable
  refine ⟨(integrable_map_measure (measurable_positiveCpow h).aestronglyMeasurable
    hX.aemeasurable).mp hInt, ?_⟩
  simpa only [hEqN, hEqX] using hLim

/-- Independent verification of the scalar convergence used in Theorem
1.3. The upper real moment is explicit, including fractional orders. -/
theorem jacobiMoment_tendsto_of_uniform_rpow_bound (hProp : Proposition1_11)
    {a b r C : ℝ} {h : ℂ} (ha : -1 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : SymplecticOrthogonal.IsBesselLaw a ν)
    (hr : max 0 h.re < r) (hC : 0 ≤ C)
    (hMoment : ∀ N, Integrable (fun x => jacobiStatistic x ^ r)
      (SymplecticOrthogonal.jacobiLaw N a b) ∧
      (∫ x, jacobiStatistic x ^ r ∂SymplecticOrthogonal.jacobiLaw N a b) ≤ C) :
    Integrable (fun ω => positiveCpow (limitStatistic ω) h) ν.toMeasure ∧
    Tendsto (fun N => jacobiMoment N a b h) atTop (𝓝 (besselMoment ν h)) := by
  let _ : ∀ N, IsProbabilityMeasure (SymplecticOrthogonal.jacobiLaw N a b) :=
    fun N => SymplecticOrthogonal.jacobi_isProbability N a b ha hb
  exact cpow_moments_tendsto_of_weak_uniform_rpow_laws
    (μ := fun N => SymplecticOrthogonal.jacobiLaw N a b)
    (Y := fun N => @jacobiStatistic N) (X := limitStatistic)
    measurable_jacobiStatistic measurable_limitStatistic
    (fun N => ae_one_le_jacobiStatistic N a b) (ae_of_all _ one_le_limitStatistic)
    (jacobiStatistic_weak_of_proposition1_11 hProp ha hb hν) hr hC hMoment

/-- A uniform inverse-sum real moment gives the corresponding uniform
moment for (11). The hypothesis allows fractional exponents; its proof in
the nonpositive-shape range remains a separate Section 5 obligation. -/
theorem jacobiStatistic_uniform_rpow_of_inverse_bound {a b r : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hr : 0 ≤ r) (hra : r < a + 1)
    (hUniform : ∃ B : NNReal, ∀ N : ℕ,
      (∫⁻ x, ENNReal.ofReal (jacobiInverseSum x ^ r)
        ∂SymplecticOrthogonal.jacobiLaw N a b) ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ N, Integrable (fun x => jacobiStatistic x ^ r)
      (SymplecticOrthogonal.jacobiLaw N a b) ∧
      (∫ x, jacobiStatistic x ^ r ∂SymplecticOrthogonal.jacobiLaw N a b) ≤ C := by
  obtain ⟨B, hB⟩ := hUniform
  refine ⟨2 ^ r * (1 + (B : ℝ)), by positivity, fun N => ?_⟩
  let _ : IsProbabilityMeasure (SymplecticOrthogonal.jacobiLaw N a b) :=
    SymplecticOrthogonal.jacobi_isProbability N a b ha hb
  have hS₀ : ∀ᵐ x ∂SymplecticOrthogonal.jacobiLaw N a b, 0 ≤ jacobiInverseSum x :=
    SymplecticOrthogonal.ae_scaledJacobiPowerSum_one_nonneg N a b
  have hSr₀ : ∀ᵐ x ∂SymplecticOrthogonal.jacobiLaw N a b, 0 ≤ jacobiInverseSum x ^ r :=
    hS₀.mono fun x hx => Real.rpow_nonneg hx _
  have hSI : Integrable (fun x => jacobiInverseSum x ^ r)
      (SymplecticOrthogonal.jacobiLaw N a b) := by
    refine ⟨((SymplecticOrthogonal.measurable_scaledJacobiPowerSum N 1).pow_const r).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hSr₀).mpr ?_⟩
    exact (hB N).trans_lt ENNReal.coe_lt_top
  have hSB : (∫ x, jacobiInverseSum x ^ r ∂SymplecticOrthogonal.jacobiLaw N a b) ≤ (B : ℝ) := by
    have h := hB N
    rw [← ofReal_integral_eq_lintegral_ofReal hSI hSr₀] at h
    apply (ENNReal.ofReal_le_ofReal_iff B.property).mp
    exact h.trans_eq ENNReal.ofReal_coe_nnreal.symm
  have hStatI : Integrable (fun x => jacobiStatistic x ^ r)
      (SymplecticOrthogonal.jacobiLaw N a b) := by
    have hc := integrable_jacobiStatistic_cpow N (h := (r : ℂ)) ha hb (by simpa using hra)
    apply hc.norm.congr
    exact (ae_one_le_jacobiStatistic N a b).mono fun x hx => by
      simp only [norm_positiveCpow (zero_lt_one.trans_le hx), Complex.ofReal_re]
  refine ⟨hStatI, ?_⟩
  have hPoint : ∀ᵐ x ∂SymplecticOrthogonal.jacobiLaw N a b,
      jacobiStatistic x ^ r ≤ (2 : ℝ) ^ r * (1 + jacobiInverseSum x ^ r) := by
    filter_upwards [hS₀] with x hx
    have hm : 0 ≤ max 1 (jacobiInverseSum x) := zero_le_one.trans (le_max_left _ _)
    have hbase : jacobiStatistic x ≤ 2 * max 1 (jacobiInverseSum x) := by
      change 1 + jacobiInverseSum x / 2 ≤ _
      have h1 := le_max_left 1 (jacobiInverseSum x)
      have h2 := le_max_right 1 (jacobiInverseSum x)
      linarith
    have hspos : 0 ≤ jacobiStatistic x := by change 0 ≤ 1 + jacobiInverseSum x / 2; positivity
    have hmax : max 1 (jacobiInverseSum x) ^ r ≤ 1 + jacobiInverseSum x ^ r := by
      rcases le_total (jacobiInverseSum x) 1 with hs | hs
      · rw [max_eq_left hs, Real.one_rpow]
        exact le_add_of_nonneg_right (Real.rpow_nonneg hx _)
      · rw [max_eq_right hs]
        exact le_add_of_nonneg_left zero_le_one
    exact ((Real.rpow_le_rpow hspos hbase hr).trans_eq (Real.mul_rpow (by norm_num) hm)).trans
      (mul_le_mul_of_nonneg_left hmax (by positivity))
  calc
    _ ≤ ∫ x, (2 : ℝ) ^ r * (1 + jacobiInverseSum x ^ r)
        ∂SymplecticOrthogonal.jacobiLaw N a b :=
      integral_mono_ae hStatI (((integrable_const (1 : ℝ)).add hSI).const_mul _) hPoint
    _ = (2 : ℝ) ^ r * (1 + ∫ x, jacobiInverseSum x ^ r
        ∂SymplecticOrthogonal.jacobiLaw N a b) := by
      rw [integral_const_mul, integral_add (integrable_const _) hSI]
      simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add le_rfl hSB) (by positivity)

/-- The checked positive-shape inverse-moment theorem discharges the
uniform-bound premise for every `1 ≤ r < a+1`. -/
theorem jacobiStatistic_uniform_rpow_positive_shape {a b r : ℝ}
    (ha : 0 < a) (hb : -1 < b) (hr : 1 ≤ r) (hra : r < a + 1) :
    ∃ C ≥ (0 : ℝ), ∀ N, Integrable (fun x => jacobiStatistic x ^ r)
      (SymplecticOrthogonal.jacobiLaw N a b) ∧
      (∫ x, jacobiStatistic x ^ r ∂SymplecticOrthogonal.jacobiLaw N a b) ≤ C :=
  jacobiStatistic_uniform_rpow_of_inverse_bound (by linarith) hb (zero_le_one.trans hr) hra
    (SymplecticOrthogonal.jacobi_uniformInverseMean a b r ha hb hr hra)

/-- An independent proof of full-complex scalar moment convergence in the
positive Jacobi shape range, conditional only on Proposition 1.11. -/
theorem jacobiMoment_tendsto_positive_shape (hProp : Proposition1_11)
    {a b : ℝ} {h : ℂ} (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : SymplecticOrthogonal.IsBesselLaw a ν)
    (hh : h.re < a + 1) :
    Integrable (fun ω => positiveCpow (limitStatistic ω) h) ν.toMeasure ∧
    Tendsto (fun N => jacobiMoment N a b h) atTop (𝓝 (besselMoment ν h)) := by
  have hTop : max 1 h.re < a + 1 := max_lt_iff.mpr ⟨by linarith, hh⟩
  obtain ⟨r, hr, hra⟩ := exists_between hTop
  obtain ⟨C, hC, hMoment⟩ := jacobiStatistic_uniform_rpow_positive_shape ha hb
    ((le_max_left 1 h.re).trans hr.le) hra
  exact jacobiMoment_tendsto_of_uniform_rpow_bound hProp (by linarith) hb hν
    ((max_le_max (by norm_num : (0 : ℝ) ≤ 1) le_rfl).trans_lt hr) hC hMoment

end

end PainleveOrthogonalSymplectic

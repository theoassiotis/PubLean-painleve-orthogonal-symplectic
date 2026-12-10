module

public import PainleveOrthogonalSymplectic.AveragedLogJets
public import PainleveOrthogonalSymplectic.MomentConvergence
import SymplecticOrthogonal.JacobiLaplaceAnalytic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The finite-rank Section 6 bridge. The representation from Proposition
1.8 is differentiated by FTC at positive times. Endpoint reconstruction
uses actual integrable derivative bounds and the stated right limit of
sigma, rather than differentiation of a small-time asymptotic remainder. -/

open Filter MeasureTheory Set
open scoped Topology

@[expose] public section

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The constant shift in (11) introduces exactly the factor `exp(-z)`. -/
theorem jacobiStatisticLaplace_eq_exp_mul_half (N : ℕ) (a b z : ℝ) :
    jacobiStatisticLaplace N a b z = Real.exp (-z) * jacobiLaplaceAtHalf N a b z := by
  unfold jacobiStatisticLaplace jacobiLaplaceAtHalf laplace
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    dsimp only
    rw [← Real.exp_add]
    congr 1
    unfold jacobiStatistic
    ring

/-- FTC applied to the two actual integrals in Proposition 1.8 gives the
logarithmic derivative of the shifted finite transform. -/
theorem hasDerivAt_log_of_finite_representation {L σ f : ℝ → ℝ}
    (hσ : ContinuousOn σ (Ioi 0)) (hf : ContinuousOn f (Ioi 0))
    (hInt : ∀ z > 0,
      IntervalIntegrable f volume 0 z ∧
      IntervalIntegrable (fun x => (∫ t in (0 : ℝ)..x, f t) / x) volume 0 z ∧
      IntervalIntegrable (fun x => (σ x + x) / x) volume 0 z)
    (hRep : ∀ z > 0, L z = Real.exp (-z) *
      Real.exp (∫ x in (0 : ℝ)..z, (σ x + x) / x) *
      Real.exp (∫ x in (0 : ℝ)..z, (∫ t in (0 : ℝ)..x, f t) / x))
    {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun x => Real.log (L x)) ((σ z + ∫ t in (0 : ℝ)..z, f t) / z) z := by
  let H (x : ℝ) := ∫ t in (0 : ℝ)..x, f t
  let A (x : ℝ) := (σ x + x) / x
  let B (x : ℝ) := H x / x
  have hH (x : ℝ) (hx : 0 < x) : HasDerivAt H (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hInt x hx).1
      (hf.stronglyMeasurableAtFilter isOpen_Ioi x hx)
      (hf.continuousAt (Ioi_mem_nhds hx))
  have hHcont : ContinuousOn H (Ioi 0) := fun x hx => (hH x hx).continuousAt.continuousWithinAt
  have hAcont : ContinuousOn A (Ioi 0) :=
    (hσ.add continuousOn_id).div continuousOn_id (fun x hx => ne_of_gt hx)
  have hBcont : ContinuousOn B (Ioi 0) :=
    hHcont.div continuousOn_id (fun x hx => ne_of_gt hx)
  have hA := intervalIntegral.integral_hasDerivAt_right (hInt z hz).2.2
    (hAcont.stronglyMeasurableAtFilter isOpen_Ioi z hz)
    (hAcont.continuousAt (Ioi_mem_nhds hz))
  have hB := intervalIntegral.integral_hasDerivAt_right (hInt z hz).2.1
    (hBcont.stronglyMeasurableAtFilter isOpen_Ioi z hz)
    (hBcont.continuousAt (Ioi_mem_nhds hz))
  have hLog : (fun x => Real.log (L x)) =ᶠ[𝓝 z]
      fun x => -x + (∫ t in (0 : ℝ)..x, A t) + ∫ t in (0 : ℝ)..x, B t := by
    filter_upwards [Ioi_mem_nhds hz] with x hx
    rw [hRep x hx, ← Real.exp_add, ← Real.exp_add, Real.log_exp]
  have hD := ((hasDerivAt_id z).neg.add hA).add hB
  apply HasDerivAt.congr_of_eventuallyEq _ hLog
  convert hD using 1
  · ext x
    rfl
  · field_simp [hz.ne']
    ring

private theorem intervalIntegrable_rho_one' {a δ : ℝ} (ha : -1 < a)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) : IntervalIntegrable (rho a 1) volume 0 δ := by
  obtain ⟨K, hK, hAvg⟩ := rho_average_bound ha (j := 1) (k := 0) le_rfl
  have hOne : IntervalIntegrable (rho a 1) volume 0 1 := by
    simpa only [pow_zero, one_mul] using (hAvg 1 zero_lt_one).1
  apply hOne.mono_set'
  rw [uIoc_of_le hδ, uIoc_of_le zero_le_one]
  exact Ioc_subset_Ioc le_rfl hδ₁

/-- An actual first-derivative rho estimate supplies the endpoint FTC
hypothesis throughout `a > -1`, including divergent first random moments. -/
theorem integral_deriv_sigma_eq {a δ C : ℝ} {σ : ℝ → ℝ}
    (ha : -1 < a) (hδ₁ : δ ≤ 1) (_hC : 0 ≤ C)
    (hσ : DifferentiableOn ℝ σ (Ioi 0))
    (hZero : Tendsto σ (𝓝[>] 0) (𝓝 0))
    (hBound : ∀ x ∈ Ioc 0 δ, |deriv σ x| ≤ C * rho a 1 x)
    {z : ℝ} (hz : z ∈ Ioc 0 δ) :
    IntervalIntegrable (deriv σ) volume 0 z ∧
      (∫ t in (0 : ℝ)..z, deriv σ t) = σ z := by
  have hI : IntervalIntegrable (deriv σ) volume 0 z := by
    refine ((intervalIntegrable_rho_one' ha hz.1.le (hz.2.trans hδ₁)).const_mul C).mono_fun'
      (measurable_deriv σ).aestronglyMeasurable ?_
    rw [uIoc_of_le hz.1.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    simpa only [Real.norm_eq_abs] using hBound x ⟨hx.1, hx.2.trans hz.2⟩
  have hD (x : ℝ) (hx : 0 < x) : HasDerivAt σ (deriv σ x) x :=
    (hσ.differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  have hEq := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hz.1
    (fun x hx => hD x hx.1) hI hZero
    ((hD z hz.1).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
  exact ⟨hI, by simpa only [sub_zero] using hEq⟩

/-- Change of variables in the endpoint average, after reconstructing
sigma from its actual derivative and its zero right limit. -/
theorem averagedJet_sigma_deriv_add_eq {a δ C : ℝ} {σ f : ℝ → ℝ}
    (ha : -1 < a) (hδ₁ : δ ≤ 1) (hC : 0 ≤ C)
    (hσ : DifferentiableOn ℝ σ (Ioi 0))
    (hZero : Tendsto σ (𝓝[>] 0) (𝓝 0))
    (hBound : ∀ x ∈ Ioc 0 δ, |deriv σ x| ≤ C * rho a 1 x)
    {z : ℝ} (hz : z ∈ Ioc 0 δ) (hf : IntervalIntegrable f volume 0 z) :
    averagedJet (fun x => deriv σ x + f x) 0 z =
      (σ z + ∫ t in (0 : ℝ)..z, f t) / z := by
  obtain ⟨hI, hEq⟩ := integral_deriv_sigma_eq ha hδ₁ hC hσ hZero hBound hz
  simp only [averagedJet, iteratedDeriv_zero, pow_zero, one_mul]
  rw [intervalIntegral.integral_comp_mul_left (fun x => deriv σ x + f x) hz.1.ne']
  simp only [mul_zero, mul_one, smul_eq_mul]
  rw [intervalIntegral.integral_add hI hf, hEq]
  ring

/-- The exact first logarithmic derivative in the averaged form (174). -/
theorem hasDerivAt_log_finite_eq_averagedJet {L σ f : ℝ → ℝ} {a δ C : ℝ}
    (ha : -1 < a) (hδ₁ : δ ≤ 1) (hC : 0 ≤ C)
    (hσ : ContDiffOn ℝ ⊤ σ (Ioi 0)) (hf : ContinuousOn f (Ioi 0))
    (hZero : Tendsto σ (𝓝[>] 0) (𝓝 0))
    (hBound : ∀ x ∈ Ioc 0 δ, |deriv σ x| ≤ C * rho a 1 x)
    (hInt : ∀ z > 0,
      IntervalIntegrable f volume 0 z ∧
      IntervalIntegrable (fun x => (∫ t in (0 : ℝ)..x, f t) / x) volume 0 z ∧
      IntervalIntegrable (fun x => (σ x + x) / x) volume 0 z)
    (hRep : ∀ z > 0, L z = Real.exp (-z) *
      Real.exp (∫ x in (0 : ℝ)..z, (σ x + x) / x) *
      Real.exp (∫ x in (0 : ℝ)..z, (∫ t in (0 : ℝ)..x, f t) / x))
    {z : ℝ} (hz : z ∈ Ioc 0 δ) :
    HasDerivAt (fun x => Real.log (L x))
      (averagedJet (fun x => deriv σ x + f x) 0 z) z := by
  rw [averagedJet_sigma_deriv_add_eq ha hδ₁ hC
    (hσ.differentiableOn (by simp)) hZero hBound hz (hInt z hz.1).1]
  exact hasDerivAt_log_of_finite_representation hσ.continuousOn hf hInt hRep hz.1

private theorem smooth_iteratedDeriv' {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g (Ioi 0)) (k : ℕ) :
    ContDiffOn ℝ ⊤ (iteratedDeriv k g) (Ioi 0) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hg
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen isOpen_Ioi (by simp)

private theorem common_prefix_rho_radius {ι : Type*} {a : ℝ} {g : ι → ℝ → ℝ}
    (hBounds : ∀ j, ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (0 : ℝ),
      ∀ i x, x ∈ Ioc 0 δ → |iteratedDeriv j (g i) x| ≤ C * rho a (j + 1) x)
    (m : ℕ) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∀ j ≤ m, ∃ C ≥ (0 : ℝ),
      ∀ i x, x ∈ Ioc 0 δ → |iteratedDeriv j (g i) x| ≤ C * rho a (j + 1) x := by
  induction m with
  | zero =>
    obtain ⟨δ, hδ, C, hC, hBound⟩ := hBounds 0
    exact ⟨δ, hδ, fun j hj => by simpa only [Nat.le_zero.mp hj] using ⟨C, hC, hBound⟩⟩
  | succ m ih =>
    obtain ⟨δ₀, hδ₀, hOld⟩ := ih
    obtain ⟨δ₁, hδ₁, C₁, hC₁, hNew⟩ := hBounds (m + 1)
    refine ⟨min δ₀ δ₁, ⟨lt_min hδ₀.1 hδ₁.1, (min_le_left _ _).trans_lt hδ₀.2⟩,
      fun j hj => ?_⟩
    by_cases hEq : j = m + 1
    · subst j
      exact ⟨C₁, hC₁, fun i x hx => hNew i x ⟨hx.1, hx.2.trans (min_le_right _ _)⟩⟩
    · obtain ⟨C, hC, hB⟩ := hOld j (by omega)
      exact ⟨C, hC, fun i x hx => hB i x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩⟩

/-- The exact first-derivative formula and the actual neighboring rho jets
give all finite logarithmic jet estimates. All radius minima are finite. -/
theorem log_jet_bounds_of_averaged_derivative {ι : Type*} {a δ₀ : ℝ}
    {L g : ι → ℝ → ℝ} (ha : -1 < a) (hδ₀ : δ₀ ∈ Ioo (0 : ℝ) 1)
    (hg : ∀ i, ContDiffOn ℝ ⊤ (g i) (Ioi 0))
    (hBase : ∀ i x, x ∈ Ioo 0 δ₀ →
      HasDerivAt (fun t => Real.log (L i t)) (averagedJet (g i) 0 x) x)
    (hBounds : ∀ j, ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (0 : ℝ),
      ∀ i x, x ∈ Ioc 0 δ → |iteratedDeriv j (g i) x| ≤ C * rho a (j + 1) x) :
    ∀ j, 0 < j → ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ),
      ∀ i x, x ∈ Ioc 0 δ →
        |iteratedDeriv j (fun t => Real.log (L i t)) x| ≤ C * rho a j x := by
  intro j hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  obtain ⟨δ₁, hδ₁, hPrefix⟩ := common_prefix_rho_radius hBounds k
  let δ : ℝ := min δ₀ δ₁ / 2
  have hδpos : 0 < δ := half_pos (lt_min hδ₀.1 hδ₁.1)
  have hδlt₀ : δ < δ₀ := by dsimp only [δ]; linarith [min_le_left δ₀ δ₁, hδ₀.1]
  have hδlt₁ : δ < δ₁ := by dsimp only [δ]; linarith [min_le_right δ₀ δ₁, hδ₁.1]
  have hFormula (i : ι) (x : ℝ) (hx : x ∈ Ioc 0 δ) :
      iteratedDeriv (k + 1) (fun t => Real.log (L i t)) x = averagedJet (g i) k x := by
    have heq : deriv (fun t => Real.log (L i t)) =ᶠ[𝓝 x] averagedJet (g i) 0 :=
      eventually_of_mem (Ioo_mem_nhds hx.1 (hx.2.trans_lt hδlt₀))
        (fun t ht => (hBase i t ht).deriv)
    rw [iteratedDeriv_succ', heq.iteratedDeriv_eq k]
    exact iteratedDeriv_averagedJet_zero ha (hg i) k
      (fun j hj => by
        obtain ⟨C, hC, hB⟩ := hPrefix j hj
        exact ⟨C, hC, hB i⟩) ⟨hx.1, hx.2.trans_lt hδlt₁⟩
  obtain ⟨C₀, hC₀, hB₀⟩ := hPrefix k le_rfl
  obtain ⟨C, hC, hB⟩ := log_jet_bound_of_averaged_formula ha (Nat.succ_pos k) hC₀
    (fun i => (smooth_iteratedDeriv' (hg i) k).continuousOn)
    (fun i x hx => hB₀ i x ⟨hx.1, hx.2.trans hδlt₁.le⟩)
    (fun i x hx => by
      rw [hFormula i x hx]
      simp only [averagedJet, Nat.succ_sub_one])
  exact ⟨δ, ⟨hδpos, hδlt₀.trans hδ₀.2⟩, C, hC, hB⟩

/-- The full local DCT jet estimate from the exact averaged logarithmic
derivative and actual reference/correction jets. -/
theorem laplace_jet_bounds_of_averaged_derivative {ι : Type*} {a δ₀ M : ℝ}
    {L g : ι → ℝ → ℝ} (ha : -1 < a) (hδ₀ : δ₀ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M)
    (hL : ∀ i, ContDiffOn ℝ ⊤ (L i) (Ioi 0))
    (hPos : ∀ i x, 0 < x → 0 < L i x)
    (hUpper : ∀ i x, x ∈ Ioc (0 : ℝ) 1 → L i x ≤ M)
    (hg : ∀ i, ContDiffOn ℝ ⊤ (g i) (Ioi 0))
    (hBase : ∀ i x, x ∈ Ioo 0 δ₀ →
      HasDerivAt (fun t => Real.log (L i t)) (averagedJet (g i) 0 x) x)
    (hBounds : ∀ j, ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (0 : ℝ),
      ∀ i x, x ∈ Ioc 0 δ → |iteratedDeriv j (g i) x| ≤ C * rho a (j + 1) x)
    (n : ℕ) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∀ i x, x ∈ Ioc 0 δ →
      |iteratedDeriv n (L i) x| ≤ C * rho a n x :=
  laplace_jet_bound_of_local_log_jets ha hM hL hPos hUpper
    (log_jet_bounds_of_averaged_derivative ha hδ₀ hg hBase hBounds) n

/-- Proposition 1.8 together with actual reference derivative estimates
supplies precisely the eventual small-time bound needed by the Section 6
DCT. The reference estimates are the differentiated Proposition 4.3 input. -/
theorem finite_jacobi_small_time_jets_of_proposition1_8
    {σ : ℝ → ℝ → ℝ} (hP : Proposition1_8 σ) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b)
    (hσ : ContDiffOn ℝ ⊤ (σ a) (Ioi 0))
    (hZero : Tendsto (σ a) (𝓝[>] 0) (𝓝 0))
    (hRef : ∀ j, ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Ioc 0 δ, |iteratedDeriv j (deriv (σ a)) x| ≤ C * rho a (j + 1) x)
    (n : ℕ) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ C > (0 : ℝ), ∀ᶠ N in atTop,
      ∀ x ∈ Ioc 0 δ, |iteratedDeriv n (jacobiStatisticLaplace N a b) x| ≤ C * rho a n x := by
  obtain ⟨N₀, hN₀, δf, hδf, hRest⟩ := hP a ha
  obtain ⟨f, hRep, hfSmooth, hfBounds⟩ := hRest b hb
  let I := {N : ℕ // N₀ ≤ N}
  let L (i : I) := jacobiStatisticLaplace i.val a b
  let g (i : I) (x : ℝ) := deriv (σ a) x + f i.val x
  have hNpos (i : I) : 0 < i.val := hN₀.trans_le i.property
  have hDσ : ContDiffOn ℝ ⊤ (deriv (σ a)) (Ioi 0) :=
    hσ.deriv_of_isOpen isOpen_Ioi (by simp)
  have hg (i : I) : ContDiffOn ℝ ⊤ (g i) (Ioi 0) :=
    hDσ.add (hfSmooth i.val i.property)
  obtain ⟨δ₀, hδ₀, C₀, hC₀, hRef₀⟩ := hRef 0
  have hBase (i : I) (x : ℝ) (hx : x ∈ Ioo 0 δ₀) :
      HasDerivAt (fun t => Real.log (L i t)) (averagedJet (g i) 0 x) x := by
    apply hasDerivAt_log_finite_eq_averagedJet ha hδ₀.2.le hC₀ hσ
      (hfSmooth i.val i.property).continuousOn hZero
      (by simpa only [iteratedDeriv_zero, Nat.zero_add] using hRef₀)
      (fun z hz => ⟨(hRep i.val (hNpos i) z hz).1,
        (hRep i.val (hNpos i) z hz).2.1, (hRep i.val (hNpos i) z hz).2.2.1⟩)
      (fun z hz => ?_) ⟨hx.1, hx.2.le⟩
    change jacobiStatisticLaplace i.val a b z = _
    rw [jacobiStatisticLaplace_eq_exp_mul_half, (hRep i.val (hNpos i) z hz).2.2.2]
    ring
  have hGbounds (j : ℕ) : ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (0 : ℝ),
      ∀ i x, x ∈ Ioc 0 δ → |iteratedDeriv j (g i) x| ≤ C * rho a (j + 1) x := by
    obtain ⟨δr, hδr, Cr, hCr, hR⟩ := hRef j
    obtain ⟨Cf, hCf, hF⟩ := hfBounds j
    refine ⟨min δr (δf j), ⟨lt_min hδr.1 (hδf j).1,
      (min_le_left _ _).trans_lt hδr.2⟩, Cr + 2 * Cf, by positivity, fun i x hx => ?_⟩
    have hNreal : (1 : ℝ) ≤ i.val := by exact_mod_cast hNpos i
    have hρ : 0 ≤ rho a (j + 1) x := rho_nonneg a _ hx.1.le
    have hCfBound : |iteratedDeriv j (f i.val) x| ≤ (2 * Cf) * rho a (j + 1) x := by
      calc
        _ ≤ Cf * (rho a (j + 1) x / (i.val : ℝ)) * (1 + 1 / (i.val : ℝ)) :=
          hF i.val i.property x ⟨hx.1, hx.2.trans (min_le_right _ _)⟩
        _ ≤ (Cf * rho a (j + 1) x) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (div_le_self hρ hNreal) hCf.le)
            (by linarith [div_le_self zero_le_one hNreal]) (by positivity) (by positivity)
        _ = _ := by ring
    change |iteratedDeriv j (fun t => deriv (σ a) t + f i.val t) x| ≤ _
    rw [iteratedDeriv_fun_add
      ((hDσ.contDiffAt (Ioi_mem_nhds hx.1)).of_le (by simp))
      (((hfSmooth i.val i.property).contDiffAt (Ioi_mem_nhds hx.1)).of_le (by simp))]
    exact (abs_add_le _ _).trans ((add_le_add
      (hR x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩) hCfBound).trans_eq (by ring))
  let _ : ∀ N, IsProbabilityMeasure (SymplecticOrthogonal.jacobiLaw N a b) :=
    fun N => SymplecticOrthogonal.jacobi_isProbability N a b ha hb
  have hAnalytic (i : I) (x : ℝ) (hx : 0 < x) : AnalyticAt ℝ (L i) x ∧ 0 < L i x :=
    SymplecticOrthogonal.analyticAt_positiveLaplace (measurable_jacobiStatistic i.val)
      ((ae_one_le_jacobiStatistic i.val a b).mono fun _ h => zero_le_one.trans h) hx
  have hLsmooth (i : I) : ContDiffOn ℝ ⊤ (L i) (Ioi 0) :=
    fun x hx => (hAnalytic i x hx).1.contDiffAt.contDiffWithinAt
  have hUpper (i : I) (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) : L i x ≤ 1 := by
    have hNorm : ‖L i x‖ ≤ 1 := by
      have h := norm_integral_le_of_norm_le_const
        (μ := SymplecticOrthogonal.jacobiLaw i.val a b) (C := (1 : ℝ))
        (f := fun y : Fin i.val → ℝ => Real.exp (-x * jacobiStatistic y))
        ((ae_one_le_jacobiStatistic i.val a b).mono fun y hy => by
          rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx.1.le) (zero_le_one.trans hy))
      simpa [L, jacobiStatisticLaplace, laplace, Measure.real] using h
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hNorm)
  obtain ⟨δ, hδ, C, hC, hJet⟩ := laplace_jet_bounds_of_averaged_derivative ha hδ₀
    zero_lt_one hLsmooth (fun i x hx => (hAnalytic i x hx).2) hUpper hg hBase hGbounds n
  exact ⟨δ, hδ, C, hC, eventually_atTop.mpr ⟨N₀, fun N hN x hx => hJet ⟨N, hN⟩ x hx⟩⟩

/-- The paper-mapped Section 6 DCT conclusion from Proposition 1.8 and
actual reference derivatives. This composes the preceding FTC/average
bridge with Lemma 6.2 and the full-range weak-convergence statement. -/
theorem jacobiMoment_tendsto_of_proposition1_8 {σ : ℝ → ℝ → ℝ}
    (hP : Proposition1_8 σ) (hWeak : Proposition1_11) {a b : ℝ}
    (ha : -1 < a) (hb : -1 < b)
    (hσ : ContDiffOn ℝ ⊤ (σ a) (Ioi 0))
    (hZero : Tendsto (σ a) (𝓝[>] 0) (𝓝 0))
    (hRef : ∀ j, ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ C ≥ (0 : ℝ),
      ∀ x ∈ Ioc 0 δ, |iteratedDeriv j (deriv (σ a)) x| ≤ C * rho a (j + 1) x)
    {ν : ProbabilityMeasure InverseWishart.Omega}
    (hν : SymplecticOrthogonal.IsBesselLaw a ν) {h : ℂ} (hh : h.re < a + 1) :
    Integrable (fun ω => positiveCpow (limitStatistic ω) h) ν.toMeasure ∧
    Tendsto (fun N => jacobiMoment N a b h) atTop (𝓝 (besselMoment ν h)) ∧
    IntegrableOn (fun z : ℝ => mellinJet h
      (iteratedDeriv (momentOrder h) (limitStatisticLaplace ν)) z) (Ioi 0) ∧
    besselMoment ν h = laplaceMoment (limitStatisticLaplace ν) h (momentOrder h) := by
  obtain ⟨δ, hδ, C, hC, hSmall⟩ := finite_jacobi_small_time_jets_of_proposition1_8
    hP ha hb hσ hZero hRef (momentOrder h)
  exact jacobiMoment_tendsto_of_small_time_bound hWeak ha hb hν hh hδ.1 hδ.2.le hC.le hSmall

end

end PainleveOrthogonalSymplectic

import JointMoments.ConfigurationLimit
import JointMoments.ISDEMatrix
import JointMoments.MomentConvergence

/-! The positive-s moment convergence in Proposition 2.10, following the
finite diagonal Jensen estimate in equation (17) of arXiv:2005.13961v2. -/

open Filter MeasureTheory
open scoped BigOperators Topology
open OrbitalBeta.Foundations

namespace JointMoments

noncomputable section

/-- Equation (17) applied to actual Hua–Pickrell diagonal prefixes. -/
theorem normalizedTrace_rpow_le_pearsonIV (s p : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (hp : 1 ≤ p) (hps : p < 2 * s + 1) (n : ℕ) :
    Integrable (fun x : Row (n + 1) => |normalizedTrace x| ^ p) (huaPickrell (n + 1) s) ∧
      (∫ x : Row (n + 1), |normalizedTrace x| ^ p ∂huaPickrell (n + 1) s) ≤
        ∫ y, |y| ^ p ∂pearsonIV s := by
  obtain ⟨P, hP⟩ := exists_huaPickrell_matrix_law s hs
  let μ := (P.toMeasure.map infiniteRealDiagonal).map (initialCoordinates n)
  let ρ := huaPickrell (n + 1) s
  let g := fun t : ℝ => |t / ((n + 1 : ℕ) : ℝ)| ^ p
  have hg : Measurable g := by unfold g; fun_prop
  have hsum : Measurable (traceSum (N := n + 1)) := by unfold traceSum; fun_prop
  obtain ⟨hI, hb⟩ := absRpow_mean_le_common_marginal (Nat.succ_pos n) p hp μ
    (pearsonIV s) (map_huaPickrellDiagonal_prefix_coordinate hP n)
    (integrable_absRpow_pearsonIV s p hs (by linarith) hps)
  have he : μ.map traceSum = ρ.map traceSum := map_huaPickrellDiagonal_traceSum hP n
  have hi : Integrable g (μ.map traceSum) :=
    (integrable_map_measure hg.aestronglyMeasurable hsum.aemeasurable).mpr hI
  rw [he] at hi
  refine ⟨hi.comp_measurable hsum, ?_⟩
  have heI := congrArg (fun m : Measure ℝ => ∫ t, g t ∂m) he
  rw [integral_map hsum.aemeasurable hg.aestronglyMeasurable,
    integral_map hsum.aemeasurable hg.aestronglyMeasurable] at heI
  exact heI.symm.le.trans hb

/-- On the positive half of the parameter range, the prescribed trace
moments converge via the strictly higher Pearson moment in (17). -/
theorem tendsto_normalizedTrace_absRpow_gamma1_of_pos (s h : ℝ) (hs : 0 < s)
    (hh : 0 ≤ h) (hhs : h < s + 1 / 2) :
    let μLimit := ISDE.huaPickrellBoundaryEquilibrium (s : ℂ)
      (by rw [Complex.ofReal_re]; linarith)
    Integrable (fun ω => |ω.gamma1| ^ (2 * h)) μLimit.toMeasure ∧
      Tendsto (fun n : ℕ =>
        ∫ x, |normalizedTrace x| ^ (2 * h) ∂huaPickrell (n + 1) s) atTop
        (𝓝 (∫ ω, |ω.gamma1| ^ (2 * h) ∂μLimit.toMeasure)) := by
  let r := (max h (1 / 2) + (s + 1 / 2)) / 2
  have hrMax : max h (1 / 2) < s + 1 / 2 := max_lt hhs (by linarith)
  have hr : h < r := by dsimp [r]; linarith only [hrMax, le_max_left h (1 / 2)]
  have hr₁ : 1 ≤ 2 * r := by dsimp [r]; linarith only [hrMax, le_max_right h (1 / 2)]
  have hsr : 2 * r < 2 * s + 1 := by dsimp [r]; linarith
  have hs' : -(1 / 2 : ℝ) < s := by linarith
  let μLimit := ISDE.huaPickrellBoundaryEquilibrium (s : ℂ) (by rw [Complex.ofReal_re]; linarith)
  let ρn (n : ℕ) : ProbabilityMeasure (Row (n + 1)) :=
    ⟨huaPickrell (n + 1) s, huaPickrellFiniteLaw _ s (Nat.succ_pos n) hs'⟩
  let μn (n : ℕ) : ProbabilityMeasure ℝ := (ρn n).map normalizedTrace
  let ν : ProbabilityMeasure ℝ := μLimit.map OrbitalBeta.Draft.Omega.gamma1
  have hT (n : ℕ) : Measurable (normalizedTrace (N := n + 1)) := by
    unfold normalizedTrace traceSum
    fun_prop
  have hμn (n : ℕ) : (μn n : Measure ℝ) = (huaPickrell (n + 1) s).map normalizedTrace := rfl
  have hν : (ν : Measure ℝ) = μLimit.toMeasure.map OrbitalBeta.Draft.Omega.gamma1 := rfl
  have hWeak : Tendsto μn atTop (𝓝 ν) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    simp_rw [hμn, hν, integral_map (hT _).aemeasurable f.continuous.measurable.aestronglyMeasurable,
      integral_map measurable_gamma1.aemeasurable f.continuous.measurable.aestronglyMeasurable]
    exact tendsto_normalizedTrace_gamma1 s hs' f
  have hRpow (a : ℝ) (ha : 0 ≤ a) : Measurable (fun t : ℝ => |t| ^ a) :=
    ((Real.continuous_rpow_const ha).comp continuous_abs).measurable
  have hHi (n : ℕ) := normalizedTrace_rpow_le_pearsonIV s (2 * r) hs' hr₁ hsr n
  have hInt (n : ℕ) : Integrable (fun t : ℝ => |t| ^ (2 * r)) (μn n : Measure ℝ) := by
    rw [hμn, integrable_map_measure (hRpow _ (by linarith)).aestronglyMeasurable (hT n).aemeasurable]
    exact (hHi n).1
  have hbound (n : ℕ) : (∫ t : ℝ, |t| ^ (2 * r) ∂(μn n : Measure ℝ)) ≤
      ∫ y : ℝ, |y| ^ (2 * r) ∂pearsonIV s := by
    rw [hμn, integral_map (hT n).aemeasurable (hRpow _ (by linarith)).aestronglyMeasurable]
    exact (hHi n).2
  obtain ⟨hi, ht⟩ := tendsto_integral_absRpow_of_higher_bound
    (show 0 ≤ 2 * h by positivity) (show 2 * h < 2 * r by linarith) hWeak hInt hbound
  have hFinite (n : ℕ) :
      (∫ t : ℝ, |t| ^ (2 * h) ∂(μn n : Measure ℝ)) =
        ∫ x, |normalizedTrace x| ^ (2 * h) ∂huaPickrell (n + 1) s := by
    rw [hμn, integral_map (hT n).aemeasurable (hRpow _ (by positivity)).aestronglyMeasurable]
  have hLimit : (∫ t : ℝ, |t| ^ (2 * h) ∂(ν : Measure ℝ)) =
      ∫ ω, |ω.gamma1| ^ (2 * h) ∂μLimit.toMeasure := by
    rw [hν, integral_map measurable_gamma1.aemeasurable (hRpow _ (by positivity)).aestronglyMeasurable]
  rw [hν] at hi
  refine ⟨hi.comp_measurable measurable_gamma1, ?_⟩
  rw [← hLimit]
  exact ht.congr hFinite

/-- The positive-s case of the trace moment convergence in Proposition 2.10,
on the exact point configuration carrier of Definition 1.1. -/
theorem tendsto_normalizedTrace_absRpow_configuration_of_pos (s h : ℝ)
    (hs : 0 < s) (hh : 0 ≤ h) (hhs : h < s + 1 / 2) :
    let μ := huaPickrellConfiguration s (by linarith)
    Integrable (fun C => |C.principalValue| ^ (2 * h)) μ.toMeasure ∧
      Tendsto (fun n : ℕ => ∫ x, |normalizedTrace x| ^ (2 * h) ∂huaPickrell (n + 1) s)
        atTop (𝓝 (principalRpowMoment μ h)) := by
  have hs' : -(1 / 2 : ℝ) < s := by linarith
  let f := fun u : ℝ => |u| ^ (2 * h)
  have hf : Measurable f := ((Real.continuous_rpow_const (by positivity)).comp continuous_abs).measurable
  obtain ⟨hi, ht⟩ := tendsto_normalizedTrace_absRpow_gamma1_of_pos s h hs hh hhs
  have hfc := (hf.comp Configuration.measurable_principalValue).aestronglyMeasurable
    (μ := (huaPickrellConfiguration s hs').toMeasure)
  constructor
  · change Integrable (fun C => f C.principalValue)
      ((realBoundaryEquilibrium s hs').toMeasure.map configurationFromISDE)
    apply (integrable_map_measure hfc measurable_configurationFromISDE.aemeasurable).mpr
    apply hi.congr
    filter_upwards [ae_principalValue_boundary_gamma1 s hs'] with ω hω
    exact congrArg f hω.symm
  · change Tendsto _ _ (𝓝 (∫ C, f C.principalValue ∂(huaPickrellConfiguration s hs').toMeasure))
    rw [integral_principalValue_huaPickrellConfiguration s hs' hf]
    exact ht

end

end JointMoments

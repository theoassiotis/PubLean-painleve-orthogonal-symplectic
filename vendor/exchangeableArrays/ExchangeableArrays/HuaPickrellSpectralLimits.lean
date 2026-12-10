import ExchangeableArrays.BoundaryFiniteRows
import ExchangeableArrays.ConfigurationMeasurability
import ExchangeableArrays.HuaPickrellPointPowers
import ExchangeableArrays.NewtonLimits
import JointMoments.ConfigurationLimit
import ISDE.Intertwiners.HuaPickrellEquilibriumLimits

/-! Identification of the joint spectral power sums, equations (38)–(39). -/

open Filter Finset MeasureTheory
open OrbitalBeta.Draft OrbitalBeta.Foundations
open scoped BigOperators Topology

namespace ExchangeableArrays

noncomputable section

/-- The principal value and higher unlabelled series in Definition 1.3. -/
def configurationQ (C : JointMoments.Configuration) (n : ℕ) : ℝ :=
  match n with
  | 0 => 0
  | 1 => C.principalValue
  | n + 2 => configurationPowerSum C (n + 2)

theorem measurable_configurationQ (n : ℕ) :
    Measurable (fun C : JointMoments.Configuration => configurationQ C n) := by
  cases n with
  | zero => exact measurable_const
  | succ n =>
    cases n with
    | zero => exact JointMoments.Configuration.measurable_principalValue
    | succ n => exact measurable_tsum_configuration (fun x => x ^ (n + 1 + 1)) (by fun_prop)

theorem ae_configurationQ_eq_boundaryPowerSum (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ∀ᵐ ω ∂(JointMoments.realBoundaryEquilibrium s hs).toMeasure, ∀ n : ℕ, 0 < n →
      configurationQ (JointMoments.configurationFromISDE ω) n = boundaryPowerSum ω n := by
  have hc : (-1 / 2 : ℝ) < (s : ℂ).re := by rw [Complex.ofReal_re]; linarith
  have hDet := ISDE.huaPickrellBoundaryEquilibrium_isDeterminantal s (by linarith)
  have hG := ISDE.ae_huaPickrellBoundaryEquilibrium_gaussianRemainder_zero (s : ℂ) hc
  filter_upwards [hDet.ae_signedPoint_simple, hG, JointMoments.ae_principalValue_boundary_gamma1 s hs]
    with ω hω hγ hpv n hn
  by_cases h : n = 1
  · subst n
    simpa only [configurationQ, boundaryPowerSum_one] using hpv
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    rw [add_comm 2]
    exact configurationPowerSum_eq_boundaryPowerSum hω hγ (by omega)

theorem ae_huaPickrellConfiguration_powerSums_exist (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ∀ᵐ C ∂(JointMoments.huaPickrellConfiguration s hs).toMeasure,
      Tendsto C.cutoffSum atTop (𝓝 (configurationQ C 1)) ∧
      ∀ n : ℕ, 2 ≤ n → Summable (fun x : C.points => |(x.val : ℝ)^n|) := by
  have hSummable (n : ℕ) (hn : 2 ≤ n) :
      ∀ᵐ C ∂(JointMoments.huaPickrellConfiguration s hs).toMeasure,
        Summable (fun x : C.points => |(x.val : ℝ)^n|) := by
    change ∀ᵐ C ∂(JointMoments.realBoundaryEquilibrium s hs).toMeasure.map
      JointMoments.configurationFromISDE, Summable (fun x : C.points => |(x.val : ℝ)^n|)
    exact (ae_map_iff JointMoments.measurable_configurationFromISDE.aemeasurable
      (measurableSet_summable_configuration (fun x => |x ^ n|) (by fun_prop))).mpr
      (ae_of_all _ fun ω => summable_configurationFromISDE_power ω hn)
  have h : ∀ᵐ C ∂(JointMoments.huaPickrellConfiguration s hs).toMeasure, ∀ n : ℕ,
      2 ≤ n → Summable (fun x : C.points => |(x.val : ℝ)^n|) := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : 2 ≤ n
    · exact (hSummable n hn).mono (fun _ h _ => h)
    · exact ae_of_all _ (fun _ h => (hn h).elim)
  exact (JointMoments.ae_huaPickrellConfiguration_cutoff_tendsto s hs).and h

/-- The actual finite spectral law converges jointly to the literal configuration
power sums when tested against any bounded continuous finite-dimensional test. -/
theorem tendsto_huaPickrell_powerVector (s : ℝ) (hs : -(1 / 2 : ℝ) < s) (d : ℕ)
    (f : BoundedContinuousFunction (Fin d → ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f (fun j : Fin d => normalizedRowPowerSum x (j.val + 1))
      ∂JointMoments.huaPickrell (n + 1) s) atTop
      (𝓝 (∫ C, f (fun j : Fin d => configurationQ C (j.val + 1))
        ∂(JointMoments.huaPickrellConfiguration s hs).toMeasure)) := by
  let hsc : (-1 / 2 : ℝ) < (s : ℂ).re := by rw [Complex.ofReal_re]; linarith
  let g : BoundedContinuousFunction Omega ℝ :=
    f.compContinuous ⟨_, continuous_boundaryPowerVector d⟩
  have hWeak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (ISDE.tendsto_huaPickrellSignedRow_embedOrbitalRow (s : ℂ) hsc) g
  have hFinite (n : ℕ) : (∫ ω, g ω ∂((ISDE.huaPickrellSignedRow (s : ℂ) hsc n).map
      (ISDE.embedOrbitalRow n)).toMeasure) =
      ∫ x, f (fun j : Fin d => normalizedRowPowerSum x (j.val + 1)) ∂JointMoments.huaPickrell (n + 1) s := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map (ISDE.continuous_embedOrbitalRow n).measurable.aemeasurable
      g.continuous.measurable.aestronglyMeasurable,
      ← JointMoments.map_isde_signedRow_eq_huaPickrell s (Nat.succ_pos n) hs]
    have hmeas : Measurable (fun x : JointMoments.Row (n + 1) =>
        f (fun j : Fin d => normalizedRowPowerSum x (j.val + 1))) := by
      unfold normalizedRowPowerSum rowPowerSum
      exact f.continuous.measurable.comp (measurable_pi_iff.mpr (fun j => by fun_prop))
    have hval : Measurable (fun x : OrbitalBeta.Draft.Row (n+1) => x.val) :=
      measurable_subtype_coe
    have hmap := integral_map (μ := ISDE.huaPickrellSignedRowMeasure (s : ℂ) (n+1) hsc)
      hval.aemeasurable hmeas.aestronglyMeasurable
    have hstep :
        (∫ x : OrbitalBeta.Draft.Row (n+1), g (ISDE.embedOrbitalRow n x)
          ∂ISDE.huaPickrellSignedRowMeasure (s : ℂ) (n+1) hsc) =
        ∫ x : OrbitalBeta.Draft.Row (n+1), f (fun j : Fin d => normalizedRowPowerSum x.val (j.val+1))
          ∂ISDE.huaPickrellSignedRowMeasure (s : ℂ) (n+1) hsc := by
      apply integral_congr_ae
      exact ae_of_all _ fun x => congrArg f (funext fun j =>
        boundaryPowerSum_embedOrbitalRow n x _ (Nat.succ_pos _))
    with_unfolding_all
      exact hstep.trans hmap.symm
  have hLimit : (∫ ω, g ω ∂(JointMoments.realBoundaryEquilibrium s hs).toMeasure) =
      ∫ C, f (fun j : Fin d => configurationQ C (j.val + 1))
        ∂(JointMoments.huaPickrellConfiguration s hs).toMeasure := by
    have hM : Measurable (fun C : JointMoments.Configuration =>
        f (fun j : Fin d => configurationQ C (j.val + 1))) :=
      f.continuous.measurable.comp (measurable_pi_iff.mpr (fun j => measurable_configurationQ _))
    change _ = ∫ C, _ ∂(JointMoments.realBoundaryEquilibrium s hs).toMeasure.map
      JointMoments.configurationFromISDE
    rw [integral_map JointMoments.measurable_configurationFromISDE.aemeasurable hM.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards [ae_configurationQ_eq_boundaryPowerSum s hs] with ω hω
    exact congrArg f (funext fun j => (hω _ (Nat.succ_pos _)).symm)
  rw [← hLimit]
  exact hWeak.congr hFinite

end

end ExchangeableArrays

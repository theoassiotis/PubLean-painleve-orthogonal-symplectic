import JointMoments.ConfigurationFromISDE
import JointMoments.ISDETrace

/-! The trace limit (9) on the prescribed configuration space in
Theorem 2.2. -/

open Filter MeasureTheory
open scoped Topology
open OrbitalBeta.Draft

namespace JointMoments

noncomputable section

def realBoundaryEquilibrium (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ProbabilityMeasure Omega :=
  ISDE.huaPickrellBoundaryEquilibrium (s : ℂ) (by rw [Complex.ofReal_re]; linarith)

/-- The pushforward of the pinned Qiu equilibrium to the configuration
space of Definition 1.1. -/
def huaPickrellConfiguration (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ProbabilityMeasure Configuration :=
  configurationLawFromISDE (realBoundaryEquilibrium s hs)

theorem huaPickrellConfiguration_isPointLaw (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    IsHuaPickrellPointLaw s (huaPickrellConfiguration s hs) :=
  configurationLawFromISDE_isPointLaw s _ (ISDE.huaPickrellBoundaryEquilibrium_isDeterminantal s (by linarith))

theorem ae_principalValue_boundary_gamma1 (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ∀ᵐ ω ∂(realBoundaryEquilibrium s hs).toMeasure,
      (configurationFromISDE ω).principalValue = ω.gamma1 :=
  ae_configurationFromISDE_principalValue_eq_gamma1
    (ISDE.huaPickrellBoundaryEquilibrium_isDeterminantal s (by linarith))
    (ae_isde_strict_cutoff_tendsto_gamma1 s hs)

theorem ae_huaPickrellConfiguration_cutoff_tendsto (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ∀ᵐ C ∂(huaPickrellConfiguration s hs).toMeasure,
      Tendsto C.cutoffSum atTop (𝓝 C.principalValue) := by
  change ∀ᵐ C ∂(realBoundaryEquilibrium s hs).toMeasure.map configurationFromISDE,
    Tendsto C.cutoffSum atTop (𝓝 C.principalValue)
  apply (ae_map_iff measurable_configurationFromISDE.aemeasurable
    (measurableSet_tendsto_fun Configuration.measurable_cutoffSum Configuration.measurable_principalValue)).mpr
  filter_upwards [ae_configurationFromISDE_cutoffSum
      (ISDE.huaPickrellBoundaryEquilibrium_isDeterminantal s (by linarith)),
    ae_isde_strict_cutoff_tendsto_gamma1 s hs, ae_principalValue_boundary_gamma1 s hs] with ω hCut hLim hPV
  rw [hPV]
  exact hLim.congr (fun m => (hCut m).symm)

theorem integral_principalValue_huaPickrellConfiguration (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ C, f C.principalValue ∂(huaPickrellConfiguration s hs).toMeasure) =
      ∫ ω, f ω.gamma1 ∂(realBoundaryEquilibrium s hs).toMeasure := by
  change (∫ C, f C.principalValue ∂(realBoundaryEquilibrium s hs).toMeasure.map configurationFromISDE) = _
  calc
    _ = ∫ ω, f (configurationFromISDE ω).principalValue ∂(realBoundaryEquilibrium s hs).toMeasure :=
      integral_map measurable_configurationFromISDE.aemeasurable
        (hf.comp Configuration.measurable_principalValue).aestronglyMeasurable
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_principalValue_boundary_gamma1 s hs] with ω hω
      rw [hω]

/-- Equation (9) for the configuration obtained from the pinned equilibrium. -/
theorem tendsto_normalizedTrace_principalValue_configuration (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f (normalizedTrace x) ∂huaPickrell (n + 1) s)
      atTop (𝓝 (∫ C, f C.principalValue ∂(huaPickrellConfiguration s hs).toMeasure)) := by
  rw [integral_principalValue_huaPickrellConfiguration s hs f.continuous.measurable]
  exact tendsto_normalizedTrace_gamma1 s hs f

theorem huaPickrellPointLawExists : HuaPickrellPointLawExists := by
  intro s hs
  exact ⟨huaPickrellConfiguration s hs, configurationLawFromISDE_spec
    (realBoundaryEquilibrium s hs)
    (ISDE.huaPickrellBoundaryEquilibrium_isDeterminantal s (by linarith))
    (ae_isde_strict_cutoff_tendsto_gamma1 s hs)⟩

/-- Theorem 2.2, with existence and uniqueness on the paper’s configuration
space and convergence to its principal value. -/
theorem theorem2_2 : Theorem2_2 := by
  refine ⟨huaPickrellPointLawExists, ?_⟩
  intro s μ hs hμ f
  have hspec := configurationLawFromISDE_spec (realBoundaryEquilibrium s hs)
    (ISDE.huaPickrellBoundaryEquilibrium_isDeterminantal s (by linarith))
    (ae_isde_strict_cutoff_tendsto_gamma1 s hs)
  have he : μ = huaPickrellConfiguration s hs := hspec.2.1 μ hμ
  rw [he]
  exact tendsto_normalizedTrace_principalValue_configuration s hs f

end

end JointMoments

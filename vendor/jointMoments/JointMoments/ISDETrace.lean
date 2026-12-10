import JointMoments.FiniteNormalizer
import ISDE.Intertwiners.HuaPickrellExplicitEquilibrium

import ISDE.HuaPickrellEquilibriumLift
import ISDE.Intertwiners.SignedOrbitalEmbedding
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two inputs to equation (9) in Theorem 2.2. The finite spectral
law is identified with the density in Definition 2.1, and the normalized
trace projects to the first coordinate in the coherent boundary limit. -/

open Filter MeasureTheory
open scoped BigOperators Topology

namespace JointMoments

noncomputable section

open MatrixBougerol.HuaPickrellOrdered

theorem isde_orderedNormalizer_eq {N : ℕ} (s : ℝ) (hN : 0 < N) (hs : -(1 / 2 : ℝ) < s) :
    orderedNormalizer (s : ℂ) N (by rw [Complex.ofReal_re]; linarith) =
      huaPickrellNormalizer N s := by
  rw [orderedNormalizer_eq_div,
    MatrixBougerol.HuaPickrellIntegrability.integral_eigenvalueWeight_ofReal s N (by linarith),
    generalizedCauchyEigenvalueNormalizer_eq N s hN hs,
    mul_div_cancel_left₀ _ (by positivity : (N.factorial : ℝ) ≠ 0)]

/-- The ordered law used by Borodin–Olshanski in the form received from ISDE. -/
theorem map_isde_signedRow_eq_huaPickrell {N : ℕ} (s : ℝ) (hN : 0 < N) (hs : -(1 / 2 : ℝ) < s) :
    (ISDE.huaPickrellSignedRowMeasure (s : ℂ) N
      (by rw [Complex.ofReal_re]; linarith)).map Subtype.val = huaPickrell N s := by
  rw [ISDE.map_val_huaPickrellSignedRowMeasure_density, isde_orderedNormalizer_eq s hN hs, huaPickrell]
  congr 1
  funext x
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, Real.exp_zero, mul_one,
    huaPickrellWeight]
  rw [show -s - (N : ℝ) = -(N : ℝ) - s by ring]

theorem tendsto_normalizedTrace_gamma1 (s : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (f : BoundedContinuousFunction ℝ ℝ) :
    Tendsto (fun n : ℕ => ∫ x, f (normalizedTrace x) ∂huaPickrell (n + 1) s)
      atTop (𝓝 (∫ ω, f ω.gamma1 ∂(ISDE.huaPickrellBoundaryEquilibrium (s : ℂ)
        (by rw [Complex.ofReal_re]; linarith)).toMeasure)) := by
  let hsc : (-1 / 2 : ℝ) < (s : ℂ).re := by rw [Complex.ofReal_re]; linarith
  let g : BoundedContinuousFunction OrbitalBeta.Draft.Omega ℝ :=
    f.compContinuous ⟨_, OrbitalBeta.Foundations.continuous_gamma1⟩
  have hweak := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (ISDE.tendsto_huaPickrellSignedRow_embedOrbitalRow (s : ℂ) hsc) g
  refine hweak.congr fun n => ?_
  rw [ProbabilityMeasure.toMeasure_map, integral_map (ISDE.continuous_embedOrbitalRow n).measurable.aemeasurable
    g.continuous.measurable.aestronglyMeasurable, ← map_isde_signedRow_eq_huaPickrell s (Nat.succ_pos n) hs]
  have hfn : Continuous (fun x : Row (n + 1) => f (normalizedTrace x)) := by
    unfold normalizedTrace traceSum
    fun_prop
  have hval : Measurable (fun x : OrbitalBeta.Draft.Row (n + 1) => x.val) :=
    measurable_subtype_coe
  have hmap := integral_map (μ := ISDE.huaPickrellSignedRowMeasure (s : ℂ) (n + 1) hsc)
    hval.aemeasurable hfn.measurable.aestronglyMeasurable
  have hstep :
      (∫ x : OrbitalBeta.Draft.Row (n + 1), g (ISDE.embedOrbitalRow n x)
        ∂ISDE.huaPickrellSignedRowMeasure (s : ℂ) (n + 1) hsc) =
      ∫ x : OrbitalBeta.Draft.Row (n + 1), f (normalizedTrace x.val)
        ∂ISDE.huaPickrellSignedRowMeasure (s : ℂ) (n + 1) hsc := by
    apply integral_congr_ae
    exact Eventually.of_forall fun x => by
      change f ((ISDE.embedOrbitalRow n x).gamma1) = f (normalizedTrace x.val)
      rw [ISDE.embedOrbitalRow_gamma1]
      rfl
  with_unfolding_all
    exact hstep.trans hmap.symm

/-- Qiu's strict cutoff, with the same schedule as Definition 1.1,
converges almost surely to the limit coordinate. -/
theorem ae_isde_strict_cutoff_tendsto_gamma1 (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    ∀ᵐ ω ∂(ISDE.huaPickrellBoundaryEquilibrium (s : ℂ)
      (by rw [Complex.ofReal_re]; linarith)).toMeasure,
      Tendsto (fun m : ℕ => ISDE.huaPickrellPrincipalValueCutoff
        (1 / ((m : ℝ) + 1) ^ 2) ω) atTop (𝓝 ω.gamma1) := by
  have hExact := (ISDE.huaPickrellBoundaryEquilibrium_exactLift s (by linarith)).1
  have hDet := ISDE.huaPickrellBoundaryEquilibrium_isDeterminantal s (by linarith)
  have hEq := hDet.ae_closedCutoff_eq_strict
  filter_upwards [hExact, hEq] with ω hω he
  have ht := (ISDE.mem_huaPickrellExactLift_iff.mp hω).2
  unfold ISDE.huaPickrellPrincipalValueRadius at he ht
  simpa only [one_div, he] using ht

end

end JointMoments

module

public import SineBetaBKT.PhaseTiltVariationEquation
public import MatrixBougerol.ContinuousLocalItoLinearity
public import MatrixBougerol.ContinuousMatrixItoProduct

/-! The first variation in an arbitrary initial-angle and tilt direction is
the linear combination of the two concrete candidates in the paper. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SineBetaBKT.PhaseJacobian
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousLocalItoLinearity MatrixBougerol.ContinuousMatrixItoProduct
open MatrixBougerol.FiniteLinearItoAssembly
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) (a ell p q : ℝ)

local notation "J" => candidate B hB ℱ hBa hind α ha hc a ell
local notation "L" => tiltCandidate B hB ℱ hBa hind α ha hc a ell

/-- The candidate variation in direction `(p,q)` of the augmented flow. -/
def directionalCandidate (t : ℝ≥0) (ω : Ω) : ℝ := p * J (t : ℝ) ω + q * L t ω

theorem directionalCandidate_adapted : StronglyAdapted ℱ
    (directionalCandidate B hB ℱ hBa hind α ha hc a ell p q) := by
  intro t
  exact ((candidate_stronglyAdapted B hB ℱ hBa hind α ha hc a ell t).const_mul p).add
    ((tiltCandidate_adapted B hB ℱ hBa hind α ha hc a ell t).const_mul q)

theorem directionalCandidate_continuous : ∀ᵐ ω ∂P, Continuous
    (fun t => directionalCandidate B hB ℱ hBa hind α ha hc a ell p q t ω) := by
  filter_upwards [candidate_continuous B hB ℱ hBa hind α ha hc a ell,
    tiltCandidate_continuous B hB ℱ hBa hind α ha hc a ell] with ω hJ hL
  exact ((hJ.comp NNReal.continuous_coe).const_mul p).add (hL.const_mul q)

local notation "V" => directionalCandidate B hB ℱ hBa hind α ha hc a ell p q

def directionalCandidateDiffusion (j : Fin 2) (t : ℝ≥0) (ω : Ω) : ℝ := noise α j t ω * V t ω

theorem directionalCandidateDiffusion_adapted (j : Fin 2) : StronglyAdapted ℱ
    (directionalCandidateDiffusion B hB ℱ hBa hind α ha hc a ell p q j) :=
  fun t => (noise_adapted ℱ α ha j t).mul (directionalCandidate_adapted B hB ℱ hBa hind α ha hc a ell p q t)

theorem directionalCandidateDiffusion_continuous (j : Fin 2) : ∀ᵐ ω ∂P, Continuous
    (fun t => directionalCandidateDiffusion B hB ℱ hBa hind α ha hc a ell p q j t ω) := by
  filter_upwards [noise_continuous α hc j,
    directionalCandidate_continuous B hB ℱ hBa hind α ha hc a ell p q] with ω hn hv
  exact hn.mul hv

variable (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)

include hcross hjoint in
/-- The concrete directional variation satisfies the same linear equation
as the paper's Jacobian and tilt equations, with the appropriate initial
value and inhomogeneous coefficient. -/
theorem directionalCandidate_equation : ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
    V T ω = p + (∫ r in Ioc (0 : ℝ) (T : ℝ),
      (-a * Real.cos (α r.toNNReal ω) - ell * Real.sin (α r.toNNReal ω)) * V r.toNNReal ω +
        q * (Real.cos (α r.toNNReal ω) - 1)) +
      ∑ j : Fin 2, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
        (directionalCandidateDiffusion B hB ℱ hBa hind α ha hc a ell p q j)
        (directionalCandidateDiffusion_adapted B hB ℱ hBa hind α ha hc a ell p q j)
        (directionalCandidateDiffusion_continuous B hB ℱ hBa hind α ha hc a ell p q j) T ω := by
  let KJ := candidateDiffusion B hB ℱ hBa hind α ha hc a ell
  let KL := tiltDiffusion B hB ℱ hBa hind α ha hc a ell
  let KV := directionalCandidateDiffusion B hB ℱ hBa hind α ha hc a ell p q
  have hnoise j : ∀ᵐ ω ∂P, ∀ T,
      continuousLocalIto (hB j) ℱ (hBa j) (hind j) (KV j)
        (directionalCandidateDiffusion_adapted B hB ℱ hBa hind α ha hc a ell p q j)
        (directionalCandidateDiffusion_continuous B hB ℱ hBa hind α ha hc a ell p q j) T ω =
        p * candidateVariationIto B hB ℱ hBa hind α ha hc a ell j T ω +
          q * tiltVariationIto B hB ℱ hBa hind α ha hc a ell j T ω := by
    let F : Bool → ℝ≥0 → Ω → ℝ := fun b => if b then KJ j else KL j
    let c : Bool → ℝ := fun b => if b then p else q
    have hFa b : StronglyAdapted ℱ (F b) := by
      cases b
      · exact tiltDiffusion_adapted B hB ℱ hBa hind α ha hc a ell j
      · exact candidateDiffusion_adapted B hB ℱ hBa hind α ha hc a ell j
    have hFc b : ∀ᵐ ω ∂P, Continuous (fun t => F b t ω) := by
      cases b
      · exact tiltDiffusion_continuous B hB ℱ hBa hind α ha hc a ell j
      · exact candidateDiffusion_continuous B hB ℱ hBa hind α ha hc a ell j
    have he : finiteLinearProcess c F = KV j := by
      funext t ω
      simp [finiteLinearProcess, F, c, KJ, KL, KV, directionalCandidateDiffusion, directionalCandidate,
        candidateDiffusion, tiltDiffusion]
      ring
    have hEq := continuousLocalIto_eq_of_integrand_eq (hB j) ℱ (hBa j) (hind j) _ _
      (finiteLinearProcess_adapted ℱ c F hFa)
      (directionalCandidateDiffusion_adapted B hB ℱ hBa hind α ha hc a ell p q j)
      (finiteLinearProcess_continuous c F hFc)
      (directionalCandidateDiffusion_continuous B hB ℱ hBa hind α ha hc a ell p q j) he
    rw [← hEq]
    filter_upwards [continuousLocalIto_finite_linear (hB j) ℱ (hBa j) (hind j) c F hFa hFc] with ω hω
    intro T
    rw [hω T, Fintype.sum_bool]
    rfl
  filter_upwards [candidate_variational_equation_all_times B hB ℱ hBa hind α ha hc a ell hcross hjoint,
    tiltCandidate_variational_equation_all_times B hB ℱ hBa hind α ha hc a ell hcross hjoint,
    hc, candidate_continuous B hB ℱ hBa hind α ha hc a ell,
    tiltCandidate_continuous B hB ℱ hBa hind α ha hc a ell, ae_all_iff.mpr hnoise]
    with ω hJ hL hαc hJc hLc hK
  intro T
  let b := fun t : ℝ≥0 => -a * Real.cos (α t ω) - ell * Real.sin (α t ω)
  let f := fun t : ℝ≥0 => Real.cos (α t ω) - 1
  let DJ := fun r : ℝ => b r.toNNReal * J (r.toNNReal : ℝ) ω
  let DL := fun r : ℝ => b r.toNNReal * L r.toNNReal ω + f r.toNNReal
  have hbc : Continuous b :=
    ((Real.continuous_cos.comp hαc).const_mul (-a)).sub ((Real.continuous_sin.comp hαc).const_mul ell)
  have hfc : Continuous f := (Real.continuous_cos.comp hαc).sub continuous_const
  have hiJ : IntegrableOn DJ (Ioc 0 (T : ℝ)) := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    (((hbc.mul (hJc.comp NNReal.continuous_coe)).comp continuous_real_toNNReal).intervalIntegrable _ _)
  have hiL : IntegrableOn DL (Ioc 0 (T : ℝ)) := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    ((((hbc.mul hLc).add hfc).comp continuous_real_toNNReal).intervalIntegrable _ _)
  have hD : (∫ r in Ioc (0 : ℝ) (T : ℝ), b r.toNNReal * V r.toNNReal ω + q * f r.toNNReal) =
      p * (∫ r in Ioc (0 : ℝ) (T : ℝ), DJ r) + q * (∫ r in Ioc (0 : ℝ) (T : ℝ), DL r) := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hiJ.const_mul p) (hiL.const_mul q)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    dsimp [DJ, DL, directionalCandidate]
    ring
  change V T ω = p + (∫ r in Ioc (0 : ℝ) (T : ℝ), b r.toNNReal * V r.toNNReal ω + q * f r.toNNReal) + _
  rw [hD]
  have hs : (∑ j : Fin 2, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (KV j)
      (directionalCandidateDiffusion_adapted B hB ℱ hBa hind α ha hc a ell p q j)
      (directionalCandidateDiffusion_continuous B hB ℱ hBa hind α ha hc a ell p q j) T ω) =
      ∑ j : Fin 2, (p * candidateVariationIto B hB ℱ hBa hind α ha hc a ell j T ω +
        q * tiltVariationIto B hB ℱ hBa hind α ha hc a ell j T ω) :=
    Finset.sum_congr rfl (fun j _ => hK j T)
  dsimp only [KV] at hs
  rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hJ' : J (T : ℝ) ω - 1 - (∫ r in Ioc (0 : ℝ) (T : ℝ), DJ r) =
      ∑ j : Fin 2, candidateVariationIto B hB ℱ hBa hind α ha hc a ell j T ω := by
    have he : (∫ r in Ioc (0 : ℝ) (T : ℝ), DJ r) =
        ∫ r in Ioc (0 : ℝ) (T : ℝ), (-a * Real.cos (α r.toNNReal ω) -
          ell * Real.sin (α r.toNNReal ω)) * J r ω := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro r hr
      simp only [DJ, b, Real.coe_toNNReal r hr.1.le]
    rw [he]
    exact hJ T
  have hL' : L T ω - (∫ r in Ioc (0 : ℝ) (T : ℝ), DL r) =
      ∑ j : Fin 2, tiltVariationIto B hB ℱ hBa hind α ha hc a ell j T ω := hL T
  dsimp only [directionalCandidate]
  linear_combination p * hJ' + q * hL'

end SineBetaBKT.PhaseJacobian

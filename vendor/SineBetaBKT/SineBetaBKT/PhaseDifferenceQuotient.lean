module

public import SineBetaBKT.CanonicalPhaseFamily
public import SineBetaBKT.PhaseSecant
public import SineBetaBKT.ExponentialIto
public import MatrixBougerol.FiniteDriverDifferenceEnergy

/-! The actual common-driver phase differences, on the paper's last unit
interval. Dividing the two canonical Itô equations gives a linear equation
with continuous bounded secant coefficients. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal SineBetaPhaseFinite SineBetaBKT.CappedBrownianShift
open SineBetaBKT.ExponentialIto MatrixBougerol.FiniteDriverDifferenceEnergy
open MatrixBougerol.ContinuousMatrixItoProduct

namespace SineBetaBKT.CanonicalPhaseFamily

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}

/-- Real phase coordinate on the elapsed interval. -/
def phasePath {a x θ : ℝ} (fam : Family P hB hC hBC a x θ) (ell : ℝ)
    (t : ℝ≥0) (w : ContinuousPairPath) : ℝ := fam.trajectory ell t w 0

theorem phasePath_adapted {a x θ : ℝ} (fam : Family P hB hC hBC a x θ) (ell : ℝ) :
    StronglyAdapted continuousPathFiltration (phasePath fam ell) :=
  fun t => (continuous_apply 0).comp_stronglyMeasurable (fam.adapted ell t)

theorem phasePath_continuous {a x θ : ℝ} (fam : Family P hB hC hBC a x θ) (ell : ℝ) :
    ∀ᵐ w ∂P, Continuous (fun t => phasePath fam ell t w) :=
  (fam.continuous ell).mono fun _ hc => (continuous_apply 0).comp hc

/-- The clock coordinate of the global clamped realization equals elapsed time. -/
theorem trajectory_clock {a x θ : ℝ} (fam : Family P hB hC hBC a x θ) (ell : ℝ) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, fam.trajectory ell t w 1 = (t : ℝ) := by
  let b := continuousDrivers_isBrownian P hB hC
  let ind := continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal
    hC.toIsPreBrownianReal hBC
  have hz (j : Fin 2) : ∀ᵐ w ∂P, ∀ t,
      phaseIto continuousDrivers b continuousPathFiltration continuousDrivers_stronglyAdapted
        ind (fam.trajectory ell) (fam.adapted ell) (fam.continuous ell) 1 j t w = 0 := by
    apply continuousLocalIto_eq_zero
    intro t w
    simp [diffusion]
  filter_upwards [fam.equation ell, fam.initial ell, ae_all_iff.mpr hz] with w h h0 hj
  intro t
  have he := h t 1
  have hi : fam.trajectory ell 0 w 1 = 0 := by simpa [initial] using congrFun h0 1
  have hd : (∫ r in Ioc (0 : ℝ) (t : ℝ), drift a x ell (fam.trajectory ell r.toNNReal w) 1) = t := by
    simp [drift, integral_const, Real.volume_real_Ioc_of_le t.coe_nonneg]
  rw [hi, hd, Fin.sum_univ_two, hj 0 t, hj 1 t] at he
  linarith

variable {a x : ℝ} (families : ∀ s, Family P hB hC hBC a x s)
variable (θ ell δ p q : ℝ)

/-- Directional difference quotient with initial-angle direction (p) and
tilt direction (q). The definitions use the same Brownian sample. -/
def directionalQuotient (t : ℝ≥0) (w : ContinuousPairPath) : ℝ :=
  δ⁻¹ * (phasePath (families (θ + δ * p)) (ell + δ * q) t w - phasePath (families θ) ell t w)

/-- Drift of the difference quotient in its linear form. -/
def directionalQuotientDrift (t : ℝ≥0) (w : ContinuousPairPath) : ℝ :=
  phaseDriftSecant a ell (phasePath (families θ) ell t w) (phasePath (families (θ + δ * p)) (ell + δ * q) t w) *
    directionalQuotient families θ ell δ p q t w +
  q * (Real.cos (phasePath (families (θ + δ * p)) (ell + δ * q) t w) - 1)

/-- Directional canonical diffusion in its linear form. -/
def directionalQuotientNoise (j : Fin 2) (t : ℝ≥0) (w : ContinuousPairPath) : ℝ :=
  phaseNoiseSecant j (phasePath (families θ) ell t w) (phasePath (families (θ + δ * p)) (ell + δ * q) t w) *
    directionalQuotient families θ ell δ p q t w

theorem directionalQuotientDrift_eq_scaled_difference (hδ : δ ≠ 0)
    (clk : ℝ) (t : ℝ≥0) (w : ContinuousPairPath) :
    directionalQuotientDrift families θ ell δ p q t w = δ⁻¹ *
      (drift a x (ell + δ*q) ![phasePath (families (θ + δ*p)) (ell + δ*q) t w, clk] 0 -
        drift a x ell ![phasePath (families θ) ell t w, clk] 0) := by
  rw [phase_common_clock_drift_difference]
  simp only [directionalQuotientDrift, directionalQuotient]
  field_simp

theorem directionalQuotientNoise_eq_scaled_difference (j : Fin 2)
    (clk : ℝ) (t : ℝ≥0) (w : ContinuousPairPath) :
    directionalQuotientNoise families θ ell δ p q j t w = δ⁻¹ *
      (diffusion ![phasePath (families (θ + δ*p)) (ell + δ*q) t w, clk] 0 j -
        diffusion ![phasePath (families θ) ell t w, clk] 0 j) := by
  rw [phase_common_clock_noise_difference]
  simp only [directionalQuotientNoise, directionalQuotient, mul_left_comm δ⁻¹]

theorem directionalQuotient_adapted :
    StronglyAdapted continuousPathFiltration (directionalQuotient families θ ell δ p q) :=
  fun t => ((phasePath_adapted (families _) _ t).sub
    (phasePath_adapted (families _) _ t)).const_mul _

theorem directionalQuotient_continuous :
    ∀ᵐ w ∂P, Continuous (fun t => directionalQuotient families θ ell δ p q t w) :=
  ((phasePath_continuous (families (θ + δ * p)) (ell + δ * q)).and
    (phasePath_continuous (families θ) ell)).mono fun _ h => (h.1.sub h.2).const_mul _

theorem directionalQuotientDrift_adapted :
    StronglyAdapted continuousPathFiltration (directionalQuotientDrift families θ ell δ p q) := by
  intro t
  have hu := phasePath_adapted (families θ) ell t
  have hv := phasePath_adapted (families (θ + δ * p)) (ell + δ * q) t
  exact ((phaseDriftSecant_continuous a ell).comp_stronglyMeasurable
    (hu.prodMk hv)).mul (directionalQuotient_adapted families θ ell δ p q t) |>.add
      (((Real.continuous_cos.comp_stronglyMeasurable hv).sub stronglyMeasurable_const).const_mul q)

theorem directionalQuotientDrift_continuous :
    ∀ᵐ w ∂P, Continuous (fun t => directionalQuotientDrift families θ ell δ p q t w) := by
  filter_upwards [phasePath_continuous (families θ) ell,
    phasePath_continuous (families (θ+δ*p)) (ell+δ*q),
    directionalQuotient_continuous families θ ell δ p q] with w hu hv hQ
  exact (((phaseDriftSecant_continuous a ell).comp (hu.prodMk hv)).mul hQ).add
    (((Real.continuous_cos.comp hv).sub continuous_const).const_mul q)

theorem directionalQuotientNoise_adapted (j : Fin 2) :
    StronglyAdapted continuousPathFiltration (directionalQuotientNoise families θ ell δ p q j) := by
  intro t
  have hu := phasePath_adapted (families θ) ell t
  have hv := phasePath_adapted (families (θ + δ * p)) (ell + δ * q) t
  exact ((phaseNoiseSecant_continuous j).comp_stronglyMeasurable
    (hu.prodMk hv)).mul (directionalQuotient_adapted families θ ell δ p q t)

theorem directionalQuotientNoise_continuous (j : Fin 2) :
    ∀ᵐ w ∂P, Continuous (fun t => directionalQuotientNoise families θ ell δ p q j t w) := by
  filter_upwards [phasePath_continuous (families θ) ell,
    phasePath_continuous (families (θ+δ*p)) (ell+δ*q),
    directionalQuotient_continuous families θ ell δ p q] with w hu hv hQ
  exact ((phaseNoiseSecant_continuous j).comp (hu.prodMk hv)).mul hQ

theorem directionalQuotient_initial (hδ : δ ≠ 0) :
    directionalQuotient families θ ell δ p q 0 =ᵐ[P] fun _ => p := by
  filter_upwards [(families θ).initial ell, (families (θ+δ*p)).initial (ell+δ*q)] with w hu hv
  have hu' : phasePath (families θ) ell 0 w = θ := by simpa [phasePath, initial] using congrFun hu 0
  have hv' : phasePath (families (θ + δ*p)) (ell + δ*q) 0 w = θ+δ*p := by
    simpa [phasePath, initial] using congrFun hv 0
  simp only [directionalQuotient, hv', hu']
  field_simp
  ring

set_option backward.isDefEq.respectTransparency false in
/-- The difference of the actual source solutions, divided by a nonzero step,
satisfies the exact canonical linear equation for the clamped trajectories. -/
theorem directionalQuotient_equation (hδ : δ ≠ 0) :
    ∀ᵐ w ∂P, ∀ T : ℝ≥0,
      directionalQuotient families θ ell δ p q T w = p +
        (∫ r in Ioc (0 : ℝ) (T : ℝ), directionalQuotientDrift families θ ell δ p q r.toNNReal w) +
        ∑ j : Fin 2, continuousLocalIto (continuousDrivers_isBrownian P hB hC j)
          continuousPathFiltration (continuousDrivers_stronglyAdapted j)
          (continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal
            hC.toIsPreBrownianReal hBC j)
          (directionalQuotientNoise families θ ell δ p q j)
          (directionalQuotientNoise_adapted families θ ell δ p q j)
          (directionalQuotientNoise_continuous families θ ell δ p q j) T w := by
  let U := (families θ).trajectory ell
  let V := (families (θ + δ * p)).trajectory (ell + δ * q)
  let Uₐ := (families θ).adapted ell
  let Vₐ := (families (θ + δ * p)).adapted (ell + δ * q)
  let Uc := (families θ).continuous ell
  let Vc := (families (θ + δ * p)).continuous (ell + δ * q)
  let B := continuousDrivers
  let b := continuousDrivers_isBrownian P hB hC
  let ℱ := continuousPathFiltration
  let ba := continuousDrivers_stronglyAdapted
  let ind := continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC
  let K := fun j t w => diffusion (U t w) 0 j
  let K' := fun j t w => diffusion (V t w) 0 j
  have hKa j : StronglyAdapted ℱ (K j) :=
    fun t => (lipschitz_diffusion 0 j).continuous.comp_stronglyMeasurable (Uₐ t)
  have hK'a j : StronglyAdapted ℱ (K' j) :=
    fun t => (lipschitz_diffusion 0 j).continuous.comp_stronglyMeasurable (Vₐ t)
  have hKc j : ∀ᵐ w ∂P, Continuous (fun t => K j t w) :=
    Uc.mono fun _ hc => (lipschitz_diffusion 0 j).continuous.comp hc
  have hK'c j : ∀ᵐ w ∂P, Continuous (fun t => K' j t w) :=
    Vc.mono fun _ hc => (lipschitz_diffusion 0 j).continuous.comp hc
  have hNoise j : ∀ᵐ w ∂P, ∀ t : ℝ≥0,
      continuousLocalIto (b j) ℱ (ba j) (ind j)
        (directionalQuotientNoise families θ ell δ p q j)
        (directionalQuotientNoise_adapted families θ ell δ p q j)
        (directionalQuotientNoise_continuous families θ ell δ p q j) t w =
      δ⁻¹ * (phaseIto B b ℱ ba ind V Vₐ Vc 0 j t w -
        phaseIto B b ℱ ba ind U Uₐ Uc 0 j t w) := by
    let D := fun t w => K' j t w - K j t w
    have hDa : StronglyAdapted ℱ D := fun t => (hK'a j t).sub (hKa j t)
    have hDc : ∀ᵐ w ∂P, Continuous (fun t => D t w) :=
      ((hK'c j).and (hKc j)).mono fun _ h => h.1.sub h.2
    have e : (fun t w => δ⁻¹ * D t w) = directionalQuotientNoise families θ ell δ p q j := by
      funext t w
      change δ⁻¹ * (diffusion (V t w) 0 j - diffusion (U t w) 0 j) =
        phaseNoiseSecant j (U t w 0) (V t w 0) * (δ⁻¹ * (V t w 0 - U t w 0))
      have he := phase_common_clock_noise_difference j 0 (U t w 0) (V t w 0)
      rw [show diffusion (V t w) 0 j = diffusion ![V t w 0, 0] 0 j by simp [diffusion],
        show diffusion (U t w) 0 j = diffusion ![U t w 0, 0] 0 j by simp [diffusion], he]
      ring
    have he := continuousLocalIto_eq_of_integrand_eq (b j) ℱ (ba j) (ind j)
      (fun t w => δ⁻¹ * D t w) (directionalQuotientNoise families θ ell δ p q j)
      (fun t => (hDa t).const_mul δ⁻¹)
      (directionalQuotientNoise_adapted families θ ell δ p q j)
      (hDc.mono fun _ hc => hc.const_mul δ⁻¹)
      (directionalQuotientNoise_continuous families θ ell δ p q j) e
    rw [← he]
    filter_upwards [continuousLocalIto_const_mul (b j) ℱ (ba j) (ind j) D hDa hDc δ⁻¹,
      continuousLocalIto_sub (b j) ℱ (ba j) (ind j) (K' j) (K j)
        (hK'a j) (hKa j) (hK'c j) (hKc j)] with w hmul hsub
    intro t
    rw [hmul t]
    congr 1
    exact hsub t
  filter_upwards [(families θ).initial ell, (families (θ + δ * p)).initial (ell + δ * q),
    trajectory_clock (families θ) ell,
    trajectory_clock (families (θ + δ * p)) (ell + δ * q),
    (families θ).equation ell, (families (θ + δ * p)).equation (ell + δ * q),
    Uc, Vc, ae_all_iff.mpr hNoise] with w hU0 hV0 hUclk hVclk hUeq hVeq hu hv hN
  intro T
  have hUI : IntegrableOn (fun r : ℝ => drift a x ell (U r.toNNReal w) 0)
      (Ioc 0 (T : ℝ)) := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    (((lipschitz_drift a x ell 0).continuous.comp hu).comp continuous_real_toNNReal
      |>.intervalIntegrable (μ := volume) 0 T)
  have hVI : IntegrableOn (fun r : ℝ => drift a x (ell + δ*q) (V r.toNNReal w) 0)
      (Ioc 0 (T : ℝ)) := (intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg).mp
    (((lipschitz_drift a x (ell + δ*q) 0).continuous.comp hv).comp continuous_real_toNNReal
      |>.intervalIntegrable (μ := volume) 0 T)
  have hDrift :
      (∫ r in Ioc (0 : ℝ) (T : ℝ), directionalQuotientDrift families θ ell δ p q r.toNNReal w) =
      δ⁻¹ * ((∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x (ell + δ*q) (V r.toNNReal w) 0) -
        (∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x ell (U r.toNNReal w) 0)) := by
    rw [← integral_sub hVI hUI, ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    have huclock : U r.toNNReal w 1 = (r.toNNReal : ℝ) := hUclk _
    have hvclock : V r.toNNReal w 1 = (r.toNNReal : ℝ) := hVclk _
    let u := U r.toNNReal w 0
    let v := V r.toNNReal w 0
    have heu : U r.toNNReal w = ![u, (r.toNNReal : ℝ)] := by
      funext i
      fin_cases i
      · rfl
      · exact huclock
    have hev : V r.toNNReal w = ![v, (r.toNNReal : ℝ)] := by
      funext i
      fin_cases i
      · rfl
      · exact hvclock
    change phaseDriftSecant a ell u v * (δ⁻¹ * (v-u)) + q * (Real.cos v - 1) =
      δ⁻¹ * (drift a x (ell + δ*q) (V r.toNNReal w) 0 - drift a x ell (U r.toNNReal w) 0)
    rw [heu, hev, phase_common_clock_drift_difference]
    field_simp [hδ]
  rw [hDrift]
  have hs : (∑ j : Fin 2, continuousLocalIto (b j) ℱ (ba j) (ind j)
        (directionalQuotientNoise families θ ell δ p q j)
        (directionalQuotientNoise_adapted families θ ell δ p q j)
        (directionalQuotientNoise_continuous families θ ell δ p q j) T w) =
      ∑ j : Fin 2, δ⁻¹ * (phaseIto B b ℱ ba ind V Vₐ Vc 0 j T w -
        phaseIto B b ℱ ba ind U Uₐ Uc 0 j T w) :=
    Finset.sum_congr rfl fun j _ => hN j T
  rw [hs, ← Finset.mul_sum, Finset.sum_sub_distrib]
  have hU := hUeq T 0
  have hV := hVeq T 0
  have hUinit : U 0 w 0 = θ := by simpa [U, initial] using congrFun hU0 0
  have hVinit : V 0 w 0 = θ + δ*p := by simpa [V, initial] using congrFun hV0 0
  change U T w 0 - U 0 w 0 - _ = ∑ j, phaseIto B b ℱ ba ind U Uₐ Uc 0 j T w at hU
  change V T w 0 - V 0 w 0 - _ = ∑ j, phaseIto B b ℱ ba ind V Vₐ Vc 0 j T w at hV
  rw [hUinit] at hU
  rw [hVinit] at hV
  change δ⁻¹ * (V T w 0 - U T w 0) = _
  have hi : δ⁻¹ * (δ*p) = p := by field_simp
  linear_combination (congrArg (δ⁻¹ * ·) hV) - (congrArg (δ⁻¹ * ·) hU) + hi

theorem directionalQuotient_residual (hδ : δ ≠ 0) :
    ∀ᵐ w ∂P, ∀ T : ℝ≥0,
      directionalQuotient families θ ell δ p q T w - directionalQuotient families θ ell δ p q 0 w -
        (∫ r in Ioc (0 : ℝ) (T : ℝ), directionalQuotientDrift families θ ell δ p q r.toNNReal w) =
        ∑ j : Fin 2, continuousLocalIto (continuousDrivers_isBrownian P hB hC j)
          continuousPathFiltration (continuousDrivers_stronglyAdapted j)
          (continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal hC.toIsPreBrownianReal hBC j)
          (directionalQuotientNoise families θ ell δ p q j)
          (directionalQuotientNoise_adapted families θ ell δ p q j)
          (directionalQuotientNoise_continuous families θ ell δ p q j) T w := by
  filter_upwards [directionalQuotient_equation families θ ell δ p q hδ,
    directionalQuotient_initial families θ ell δ p q hδ] with w he h0
  intro T
  change directionalQuotient families θ ell δ p q 0 w = p at h0
  rw [he T, h0]
  ring

end SineBetaBKT.CanonicalPhaseFamily

module

public import SineBetaBKT.VariationalSupremumMoments

/-! Explicit uniform continuous supremum moment caps from common finite-time
state and additive forcing moment caps. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open SineBetaBKT.VariationalMomentEstimate SineBetaBKT.VariationalFourthMoment
open SineBetaBKT.VariationalEvenMomentCutoff SineBetaBKT.VariationalMomentProduction

namespace SineBetaBKT.VariationalSupremumMoments
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]


omit [IsProbabilityMeasure P] in
/-- The finite-time quadratic cap for the common four-term power majorant. -/
lemma powerMajorant_sq_cap (m : ℕ) (Z b : ℝ≥0 → Ω → ℝ) (c : Fin 2 → ℝ≥0 → Ω → ℝ)
    (hZ : HasUniformPowerMoment (P := P) Z (4*m))
    (hb : HasUniformPowerMoment (P := P) b (4*m))
    (hc : ∀ j, HasUniformPowerMoment (P := P) (c j) (4*m))
    (T : ℝ≥0) (Zcap Bcap Ccap : ℝ)
    (hZcap : ∀ t, t ≤ T → (∫ ω, |Z t ω|^(4*m) ∂P) ≤ Zcap)
    (hBcap : ∀ t, t ≤ T → (∫ ω, |b t ω|^(4*m) ∂P) ≤ Bcap)
    (hCcap : ∀ j t, t ≤ T → (∫ ω, |c j t ω|^(4*m) ∂P) ≤ Ccap) :
    ∀ t, t ≤ T → (∫ ω, powerMajorant m Z b c t ω^2 ∂P) ≤ 4*(Zcap+Bcap+2*Ccap) := by
  intro t ht
  have hp (H : ℝ≥0 → Ω → ℝ) : (∫ ω, (|H t ω|^(2*m))^2 ∂P) = ∫ ω, |H t ω|^(4*m) ∂P := by
    congr 1
    funext ω
    rw [← pow_mul]
    congr 1
    ring
  have hh := integral_four_sum_sq_le _ _ _ _ ((power_moment_L2 Z m hZ).1 t)
    ((power_moment_L2 b m hb).1 t) ((power_moment_L2 (c 0) m (hc 0)).1 t)
    ((power_moment_L2 (c 1) m (hc 1)).1 t)
  rw [hp Z,hp b,hp (c 0),hp (c 1)] at hh
  unfold powerMajorant
  nlinarith only [hh,hZcap t ht,hBcap t ht,hCcap 0 t ht,hCcap 1 t ht]

/-- Explicit common cap for the continuous maximum at even order `2m`. -/
def supremumEvenCap (m : ℕ) (M : ℝ) (T : ℝ≥0) (Zcap Bcap Ccap : ℝ) : ℝ :=
  1+4*Zcap+(4*(T : ℝ)+32)*(cutoffEnergyCoeff m M)^2*
    (4*(Zcap+Bcap+2*Ccap))*(T : ℝ)

section Supremum
variable
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (Z D : ℝ≥0 → Ω → ℝ) (hZa : StronglyAdapted ℱ Z) (hDa : StronglyAdapted ℱ D)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (K : Fin 2 → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (heq : ∀ᵐ ω ∂P, ∀ t, Z t ω-Z 0 ω-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal ω) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t ω)
    (b : ℝ≥0 → Ω → ℝ) (c : Fin 2 → ℝ≥0 → Ω → ℝ)
    (m : ℕ) (hm : 1 ≤ m) (M : ℝ) (hM : 0 ≤ M)
    (hZ : HasUniformPowerMoment (P := P) Z (4*m))
    (hb : HasUniformPowerMoment (P := P) b (4*m))
    (hc : ∀ j, HasUniformPowerMoment (P := P) (c j) (4*m))
    (hDgrowth : ∀ᵐ ω ∂P, ∀ t, ‖D t ω‖ ≤ M*‖Z t ω‖+‖b t ω‖)
    (hKgrowth : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ M*‖Z t ω‖+‖c j t ω‖)

include hZa hDa hZc hDc hKa hKc heq hm hM hZ hb hc hDgrowth hKgrowth hcross hjoint in
/-- Quantitative form of the bounded-test maximum estimate. -/
lemma cutoff_maximum_L2_of_powerMajorant_cap (T : ℝ≥0) (A : ℝ) (hA : 0 ≤ A)
    (hAcap : ∀ t, t ≤ T → (∫ ω, powerMajorant m Z b c t ω^2 ∂P) ≤ A) :
    ∀ ε : ℝ, 0 < ε →
      ∃ S : Ω → ℝ, Measurable S ∧ (∀ ω, 0 ≤ S ω) ∧ Integrable (fun ω => S ω^2) P ∧
        (∫ ω, S ω^2 ∂P) ≤ 4*(∫ ω, |Z 0 ω|^(4*m) ∂P)+
          (4*(T : ℝ)+32)*(cutoffEnergyCoeff m M)^2*A*(T : ℝ) ∧
        (∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖cutoffState m ε Z t ω‖ ≤ S ω) := by
  have hV := powerMajorant_moments m Z b c hZ hb hc
  let C := cutoffEnergyCoeff m M
  have hC : 0 ≤ C := cutoffEnergyCoeff_nonneg m M hM
  intro ε hε
  have hYa := cutoffState_adapted ℱ Z hZa m ε hε.le
  have hAa := cutoffDrift_adapted ℱ Z D K hZa hDa hKa m ε hε.le
  have hAc := cutoffDrift_continuous Z D K hZc hDc hKc m ε hε.le
  have hNa := cutoffNoise_adapted ℱ Z K hZa hKa m ε hε.le
  have hNc := cutoffNoise_continuous Z K hZc hKc m ε hε.le
  have hAb : ∀ᵐ ω ∂P, ∀ t, ‖cutoffDrift m ε Z D K t ω‖ ≤ C*powerMajorant m Z b c t ω := by
    filter_upwards [hDgrowth,ae_all_iff.mpr hKgrowth] with ω hd hk
    intro t
    simpa only [cutoffDrift,powerMajorant,Fin.sum_univ_two,C] using
      norm_scalar_cutoff_drift_le m hm ε (Z t ω) (D t ω) (K 0 t ω) (K 1 t ω)
        (b t ω) (c 0 t ω) (c 1 t ω) M hε.le hM (hd t) (hk 0 t) (hk 1 t)
  have hNb j : ∀ᵐ ω ∂P, ∀ t, ‖cutoffNoise m ε Z K j t ω‖ ≤ C*powerMajorant m Z b c t ω := by
    filter_upwards [hKgrowth j] with ω hk
    intro t
    have hceq : (if j=0 then c 0 t ω else c 1 t ω) = c j t ω := by fin_cases j <;> simp
    have hkg : ‖K j t ω‖ ≤ M*‖Z t ω‖+‖if j=0 then c 0 t ω else c 1 t ω‖ := by
      rw [hceq]
      exact hk t
    exact norm_scalar_cutoff_noise_le m hm ε (Z t ω) (K j t ω) (b t ω)
      (c 0 t ω) (c 1 t ω) M hε.le hM j hkg
  have hAdata := horizon_L2_energy_of_growth ℱ _ _ hAa hAc hV.1 hV.2 C hAb
  have hNdata j := horizon_L2_energy_of_growth ℱ _ _ (hNa j) (hNc j) hV.1 hV.2 C (hNb j)
  have hYb (ω) : ‖cutoffState m ε Z 0 ω‖ ≤ ‖|Z 0 ω|^(2*m)‖ := by
    simp only [cutoffState,Real.norm_of_nonneg (powerCutoff_nonneg m ε (Z 0 ω) hε.le),
      Real.norm_of_nonneg (by positivity : 0 ≤ |Z 0 ω|^(2*m))]
    rw [abs_even_power]
    exact powerCutoff_le_power m ε (Z 0 ω) hε.le
  have hY0 : MemLp (cutoffState m ε Z 0) 2 P := ((power_moment_L2 Z m hZ).1 0).of_le
    (((hYa 0).mono (ℱ.le 0)).aestronglyMeasurable) (Eventually.of_forall hYb)
  have hYinit : (∫ ω, cutoffState m ε Z 0 ω^2 ∂P) ≤ ∫ ω, |Z 0 ω|^(4*m) ∂P := by
    have hpow (ω) : cutoffState m ε Z 0 ω^2 ≤ |Z 0 ω|^(4*m) := by
      have hh := pow_le_pow_left₀ (norm_nonneg (cutoffState m ε Z 0 ω)) (hYb ω) 2
      simp only [Real.norm_eq_abs,sq_abs,abs_pow,abs_abs] at hh
      convert hh using 1
      rw [← pow_mul]
      congr 1
      ring
    exact integral_mono hY0.integrable_sq (hZ.1 0) hpow
  have hres := cutoff_canonical_residual B hB ℱ hBa hind hcross hjoint Z D hZa hZc hDc K hKa hKc heq m hm ε hε
  obtain ⟨S,hSm,hS0,hSi,hSE,hmax⟩ := scalar_residual_maximum_L2 B hB ℱ hBa hind
    (cutoffState m ε Z) (cutoffDrift m ε Z D K) hYa hAa hAc
    (cutoffNoise m ε Z K) hNa hNc hAdata.1 (fun j => (hNdata j).1) hY0 hres T
  refine ⟨S,hSm,hS0,hSi,?_,hmax⟩
  have hAE := hAdata.2 T A hA hAcap
  have hN0 := (hNdata 0).2 T A hA hAcap
  have hN1 := (hNdata 1).2 T A hA hAcap
  rw [Fin.sum_univ_two] at hSE
  have hAt := mul_le_mul_of_nonneg_left hAE (show 0 ≤ 4*(T : ℝ) by positivity)
  nlinarith only [hSE,hAt,hN0,hN1,hYinit]



include hZa hDa hZc hDc hKa hKc heq hm hM hZ hb hc hDgrowth hKgrowth hcross hjoint in
/-- A uniform quantitative continuous maximum estimate: all family dependence
enters only through the common rate and fixed-time moment caps. -/
theorem scalar_maximum_even_bound (T : ℝ≥0) (Zcap Bcap Ccap : ℝ)
    (hZcap0 : 0 ≤ Zcap) (hBcap0 : 0 ≤ Bcap) (hCcap0 : 0 ≤ Ccap)
    (hZcap : ∀ t, t ≤ T → (∫ ω, |Z t ω|^(4*m) ∂P) ≤ Zcap)
    (hBcap : ∀ t, t ≤ T → (∫ ω, |b t ω|^(4*m) ∂P) ≤ Bcap)
    (hCcap : ∀ j t, t ≤ T → (∫ ω, |c j t ω|^(4*m) ∂P) ≤ Ccap) :
    ∃ R : Ω → ℝ, Measurable R ∧ (∀ ω, 0 ≤ R ω) ∧
      Integrable (fun ω => R ω^(2*m)) P ∧
      (∫ ω, R ω^(2*m) ∂P) ≤ supremumEvenCap m M T Zcap Bcap Ccap ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖Z t ω‖ ≤ R ω) := by
  let A := 4*(Zcap+Bcap+2*Ccap)
  let C := 4*Zcap+(4*(T : ℝ)+32)*(cutoffEnergyCoeff m M)^2*A*(T : ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hAcap := powerMajorant_sq_cap m Z b c hZ hb hc T Zcap Bcap Ccap hZcap hBcap hCcap
  have hcut : ∀ ε : ℝ, 0 < ε → ∃ S : Ω → ℝ, Measurable S ∧ (∀ ω, 0 ≤ S ω) ∧
      Integrable (fun ω => S ω^2) P ∧ (∫ ω, S ω^2 ∂P) ≤ C ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖cutoffState m ε Z t ω‖ ≤ S ω) := by
    intro ε hε
    obtain ⟨S,hSm,hS0,hSi,hSE,hmax⟩ := cutoff_maximum_L2_of_powerMajorant_cap B hB ℱ hBa hind
      hcross hjoint Z D hZa hDa hZc hDc K hKa hKc heq b c m hm M hM hZ hb hc
      hDgrowth hKgrowth T A hA hAcap ε hε
    refine ⟨S,hSm,hS0,hSi,hSE.trans ?_,hmax⟩
    dsimp only [C]
    linarith [hZcap 0 (bot_le : (0 : ℝ≥0) ≤ T)]
  obtain ⟨R,hRm,hR0,hRi,hRE,hmax⟩ := maximum_power_of_uniform_cutoff_maxima Z
    (fun t => ((hZa t).mono (ℱ.le t)).measurable) hZc T m C hC hcut
  have hp (ω) : R ω^(2*m) ≤ 1+R ω^(4*m) :=
    lower_power_le_one_add (R ω) (hR0 ω) (2*m) (4*m) (by omega)
  have hRi2 : Integrable (fun ω => R ω^(2*m)) P := by
    apply ((integrable_const (1 : ℝ)).add hRi).mono' (hRm.pow_const _).aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (hR0 ω) _)]
      exact hp ω
  refine ⟨R,hRm,hR0,hRi2,?_,hmax⟩
  have he := integral_mono hRi2 ((integrable_const (1 : ℝ)).add hRi) hp
  simp only [Pi.add_apply] at he
  rw [integral_add (integrable_const (1 : ℝ)) hRi] at he
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at he
  exact he.trans (by dsimp only [supremumEvenCap,C,A] at *; linarith only [hRE])

end Supremum

end SineBetaBKT.VariationalSupremumMoments

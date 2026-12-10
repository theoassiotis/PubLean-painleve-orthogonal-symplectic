module

public import SineBetaBKT.VariationalMomentEstimate
public import MatrixBougerol.FiniteDriverDifferenceEnergy

/-! Quadratic lifting of actual scalar two-driver equations and fourth-order
variational moment estimates. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open SineBetaBKT.VariationalMomentEstimate

namespace SineBetaBKT.VariationalFourthMoment

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- Product horizon L² membership yields an integrable time-section energy
profile, without continuity of its expectation. -/
lemma horizon_energy_profile_integrable (H : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hH : MemLp (horizonIntegrand H T) 2 (volume.prod P)) :
    IntegrableOn (fun r : ℝ => ∫ ω, H r.toNNReal ω^2 ∂P) (Ioc 0 (T : ℝ)) := by
  apply hH.integrable_sq.integral_prod_left.integrableOn.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simp [horizonIntegrand, itoTimeWindow, hr]

/-- A time-section energy bound integrates to the actual canonical horizon
energies. This is convenient for bounded coefficient and remainder estimates. -/
lemma horizonEnergy_le_of_section_bound (H V : ℝ≥0 → Ω → ℝ) (T : ℝ≥0)
    (hH : MemLp (horizonIntegrand H T) 2 (volume.prod P))
    (hV : MemLp (horizonIntegrand V T) 2 (volume.prod P))
    (L R : ℝ)
    (hbound : ∀ t, t ≤ T → (∫ ω, H t ω^2 ∂P) ≤ L*(∫ ω, V t ω^2 ∂P)+R) :
    horizonEnergy (P := P) H T ≤ L*horizonEnergy (P := P) V T+R*(T : ℝ) := by
  have hiH := horizon_energy_profile_integrable H T hH
  have hiV := horizon_energy_profile_integrable V T hV
  rw [horizonEnergy, MatrixBougerol.L2PicardMomentProfile.horizon_energy_eq_timeIntegral H T hH]
  calc
    _ ≤ ∫ r in Ioc (0 : ℝ) (T : ℝ), L*(∫ ω, V r.toNNReal ω^2 ∂P)+R := by
      apply integral_mono_ae hiH ((hiV.const_mul L).add (integrable_const R))
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hbound r.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    _ = L*horizonEnergy (P := P) V T+R*(T : ℝ) := by
      have hs := integral_add (hiV.const_mul L) (integrable_const R)
      rw [hs, integral_const_mul]
      rw [horizonEnergy, MatrixBougerol.L2PicardMomentProfile.horizon_energy_eq_timeIntegral V T hV]
      simp [Real.volume_real_Ioc_of_le T.coe_nonneg, mul_comm]


def squareProcess (Z : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := fun t ω => Z t ω^2

def squareDrift (Z D : ℝ≥0 → Ω → ℝ) (K : Fin 2 → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => Z t ω*D t ω+Z t ω*D t ω+∑ j, K j t ω*K j t ω

def squareNoise (Z : ℝ≥0 → Ω → ℝ) (K : Fin 2 → ℝ≥0 → Ω → ℝ)
    (j : Fin 2) : ℝ≥0 → Ω → ℝ := fun t ω => 2*(Z t ω*K j t ω)

lemma squareProcess_adapted (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ℝ)
    (hZa : StronglyAdapted ℱ Z) : StronglyAdapted ℱ (squareProcess Z) := fun t => (hZa t).pow 2

omit [IsProbabilityMeasure P] in
lemma squareProcess_continuous (Z : ℝ≥0 → Ω → ℝ)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => squareProcess Z t ω) := hZc.mono fun _ h => h.pow 2

lemma squareDrift_adapted (ℱ : Filtration ℝ≥0 mΩ)
    (Z D : ℝ≥0 → Ω → ℝ) (K : Fin 2 → ℝ≥0 → Ω → ℝ)
    (hZa : StronglyAdapted ℱ Z) (hDa : StronglyAdapted ℱ D)
    (hKa : ∀ j, StronglyAdapted ℱ (K j)) : StronglyAdapted ℱ (squareDrift Z D K) :=
  fun t => (((hZa t).mul (hDa t)).add ((hZa t).mul (hDa t))).add
    (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hKa j t).mul (hKa j t))

omit [IsProbabilityMeasure P] in
lemma squareDrift_continuous (Z D : ℝ≥0 → Ω → ℝ) (K : Fin 2 → ℝ≥0 → Ω → ℝ)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => squareDrift Z D K t ω) := by
  filter_upwards [hZc, hDc, ae_all_iff.mpr hKc] with ω hz hd hk
  exact ((hz.mul hd).add (hz.mul hd)).add (continuous_finsetSum _ fun j _ => (hk j).mul (hk j))

lemma squareNoise_adapted (ℱ : Filtration ℝ≥0 mΩ)
    (Z : ℝ≥0 → Ω → ℝ) (K : Fin 2 → ℝ≥0 → Ω → ℝ)
    (hZa : StronglyAdapted ℱ Z) (hKa : ∀ j, StronglyAdapted ℱ (K j)) (j : Fin 2) :
    StronglyAdapted ℱ (squareNoise Z K j) := fun t => ((hZa t).mul (hKa j t)).const_mul 2

omit [IsProbabilityMeasure P] in
lemma squareNoise_continuous (Z : ℝ≥0 → Ω → ℝ) (K : Fin 2 → ℝ≥0 → Ω → ℝ)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω)) (j : Fin 2) :
    ∀ᵐ ω ∂P, Continuous (fun t => squareNoise Z K j t ω) :=
  (hZc.and (hKc j)).mono fun _ h => (h.1.mul h.2).const_mul 2

/-- The exact canonical quadratic Itô equation, without moment hypotheses. -/
theorem square_canonical_residual
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (Z D : ℝ≥0 → Ω → ℝ) (hZa : StronglyAdapted ℱ Z)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (K : Fin 2 → ℝ≥0 → Ω → ℝ) (hKa : ∀ j, StronglyAdapted ℱ (K j))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω))
    (heq : ∀ᵐ ω ∂P, ∀ t, Z t ω-Z 0 ω-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), D r.toNNReal ω) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t ω) :
    ∀ᵐ ω ∂P, ∀ t, squareProcess Z t ω-squareProcess Z 0 ω-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), squareDrift Z D K r.toNNReal ω) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (squareNoise Z K j)
        (squareNoise_adapted ℱ Z K hZa hKa j) (squareNoise_continuous Z K hZc hKc j) t ω := by
  let V : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ => Z
  let a : Fin 1 → ℝ≥0 → Ω → ℝ := fun _ => D
  let H : Fin 1 → Fin 2 → ℝ≥0 → Ω → ℝ := fun _ => K
  have hV := MatrixBougerol.FiniteDriverDifferenceEnergy.energy_sde B hB ℱ hBa hind hcross hjoint
    V a H (fun _ => hZa) (fun _ => hZc) (fun _ => hDc) (fun _ j => hKa j) (fun _ j => hKc j)
    (fun _ t => heq.mono fun _ h => h t)
  have hN (j : Fin 2) : MatrixBougerol.FiniteDriverDifferenceEnergy.energyDiffusion V H j =
      squareNoise Z K j := by
    funext t ω
    simp only [MatrixBougerol.FiniteDriverDifferenceEnergy.energyDiffusion,
      MatrixBougerol.FiniteLinearItoAssembly.finiteLinearProcess, Fin.sum_univ_one,
      V, H, squareNoise]
  simp_rw [hN] at hV
  simpa only [MatrixBougerol.FiniteDriverDifferenceEnergy.energy,
    MatrixBougerol.FiniteDriverDifferenceEnergy.energyDrift, Fin.sum_univ_one,
    V, a, H, squareProcess, squareDrift] using hV

/-- Energy coefficient after the genuine quadratic lift. -/
def quadraticEnergyCoeff (M : ℝ) : ℝ := 32*M^2+6*M^4+12

lemma quadraticEnergyCoeff_nonneg (M : ℝ) : 0 ≤ quadraticEnergyCoeff M := by
  unfold quadraticEnergyCoeff
  positivity

omit [IsProbabilityMeasure P] in
lemma norm_linear_growth_sq (z d M R : ℝ) (hd : ‖d‖ ≤ M*‖z‖+R) :
    d^2 ≤ 2*M^2*z^2+2*R^2 := by
  have hh : ‖d‖^2 ≤ 2*(M*‖z‖)^2+2*R^2 := by
    have hs := pow_le_pow_left₀ (norm_nonneg d) hd 2
    nlinarith only [hs, sq_nonneg (M*‖z‖-R)]
  simpa only [Real.norm_eq_abs, sq_abs, mul_pow, mul_assoc] using hh

omit [IsProbabilityMeasure P] in
lemma noise_growth_sq (z k M : ℝ) (hk : ‖k‖ ≤ M*‖z‖) :
    (2*(z*k))^2 ≤ 4*M^2*z^4 := by
  have hs : k^2 ≤ M^2*z^2 := by
    simpa only [Real.norm_eq_abs, mul_pow, sq_abs] using
      pow_le_pow_left₀ (norm_nonneg k) hk 2
  have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4*z^2 by positivity)
  nlinarith only [h]

omit [IsProbabilityMeasure P] in
/-- The lifted drift has linear quadratic-energy growth with an explicit
fourth-power forcing term, independent of the candidate's moment cap. -/
lemma square_drift_growth_sq (z d k₀ k₁ M R : ℝ)
    (hd : ‖d‖ ≤ M*‖z‖+R) (hk₀ : ‖k₀‖ ≤ M*‖z‖) (hk₁ : ‖k₁‖ ≤ M*‖z‖) :
    (z*d+z*d+k₀*k₀+k₁*k₁)^2 ≤ quadraticEnergyCoeff M*z^4+12*R^4 := by
  have hraw : (z*d+z*d+k₀*k₀+k₁*k₁)^2 ≤ 12*z^2*d^2+3*k₀^4+3*k₁^4 := by
    nlinarith only [sq_nonneg (2*z*d-k₀^2), sq_nonneg (2*z*d-k₁^2),
      sq_nonneg (k₀^2-k₁^2)]
  have hd2 := norm_linear_growth_sq z d M R hd
  have hdprod := mul_le_mul_of_nonneg_left hd2 (show 0 ≤ 12*z^2 by positivity)
  have hk02 : k₀^2 ≤ M^2*z^2 := by
    simpa only [Real.norm_eq_abs, mul_pow, sq_abs] using pow_le_pow_left₀ (norm_nonneg k₀) hk₀ 2
  have hk12 : k₁^2 ≤ M^2*z^2 := by
    simpa only [Real.norm_eq_abs, mul_pow, sq_abs] using pow_le_pow_left₀ (norm_nonneg k₁) hk₁ 2
  have hk04 : k₀^4 ≤ M^4*z^4 := by
    convert pow_le_pow_left₀ (sq_nonneg k₀) hk02 2 using 1 <;> ring
  have hk14 : k₁^4 ≤ M^4*z^4 := by
    convert pow_le_pow_left₀ (sq_nonneg k₁) hk12 2 using 1 <;> ring
  have hcross : 24*R^2*z^2 ≤ 12*z^4+12*R^4 := by nlinarith only [sq_nonneg (z^2-R^2)]
  unfold quadraticEnergyCoeff
  nlinarith only [hraw, hdprod, hk04, hk14, hcross,
    mul_nonneg (show 0 ≤ 8*M^2 by positivity) (show 0 ≤ z^4 by positivity)]

omit [IsProbabilityMeasure P] in
lemma square_noise_growth_sum (z k₀ k₁ M : ℝ)
    (hk₀ : ‖k₀‖ ≤ M*‖z‖) (hk₁ : ‖k₁‖ ≤ M*‖z‖) :
    (2*(z*k₀))^2+(2*(z*k₁))^2 ≤ quadraticEnergyCoeff M*z^4 := by
  have h0 := noise_growth_sq z k₀ M hk₀
  have h1 := noise_growth_sq z k₁ M hk₁
  unfold quadraticEnergyCoeff
  nlinarith only [h0, h1, mul_nonneg
    (show 0 ≤ 24*M^2+6*M^4+12 by positivity) (show 0 ≤ z^4 by positivity)]


/-- An a.e. square-growth estimate transfers genuine moment integrability and
uniform finite-horizon caps to the canonical product-space L² condition. -/
lemma linear_square_growth_moments
    (ℱ : Filtration ℝ≥0 mΩ) (H V : ℝ≥0 → Ω → ℝ)
    (hHa : StronglyAdapted ℱ H)
    (hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω))
    (hV2 : ∀ t, MemLp (V t) 2 P)
    (hcap : ∀ T : ℝ≥0, ∃ A : ℝ, 0 ≤ A ∧ ∀ t, t ≤ T → (∫ ω, V t ω^2 ∂P) ≤ A)
    (L R : ℝ) (hL : 0 ≤ L) (hR : 0 ≤ R)
    (hbound : ∀ᵐ ω ∂P, ∀ t, H t ω^2 ≤ L*V t ω^2+R) :
    (∀ t, MemLp (H t) 2 P) ∧
    (∀ t, (∫ ω, H t ω^2 ∂P) ≤ L*(∫ ω, V t ω^2 ∂P)+R) ∧
    (∀ T, MemLp (horizonIntegrand H T) 2 (volume.prod P)) := by
  have hmeas (t) : AEStronglyMeasurable (H t) P :=
    ((hHa t).mono (ℱ.le t)).aestronglyMeasurable
  have hi (t) : Integrable (fun ω => H t ω^2) P := by
    apply ((hV2 t).integrable_sq.const_mul L |>.add (integrable_const R)).mono'
      ((hmeas t).pow 2)
    filter_upwards [hbound] with ω h
    simpa only [Pi.pow_apply, Pi.add_apply, Real.norm_eq_abs, abs_sq] using h t
  have hb (t) : (∫ ω, H t ω^2 ∂P) ≤ L*(∫ ω, V t ω^2 ∂P)+R := by
    calc
      _ ≤ ∫ ω, L*V t ω^2+R ∂P := integral_mono_ae (hi t)
        (((hV2 t).integrable_sq.const_mul L).add (integrable_const R)) (hbound.mono fun _ h => h t)
      _ = _ := by rw [integral_add ((hV2 t).integrable_sq.const_mul L) (integrable_const R),
        integral_const_mul]; simp
  have hH2 (t) : MemLp (H t) 2 P := (memLp_two_iff_integrable_sq (hmeas t)).mpr (hi t)
  refine ⟨hH2, hb, fun T => ?_⟩
  obtain ⟨A, hA, hcapA⟩ := hcap T
  apply (MatrixBougerol.L2FiniteDriverPicardStep.horizon_memLp_and_energy ℱ H hHa hHc hH2 T
    ⟨L*A+R, by positivity⟩ ?_).1
  intro t ht
  exact (hb t).trans (add_le_add (mul_le_mul_of_nonneg_left (hcapA t ht) hL) le_rfl)


@[simp] lemma squareProcess_sq (Z : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    squareProcess Z t ω^2 = Z t ω^4 := by unfold squareProcess; ring

section ScalarFourth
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
    (M R : ℝ)
    (hDgrowth : ∀ᵐ ω ∂P, ∀ t, ‖D t ω‖ ≤ M*‖Z t ω‖+R)
    (hKgrowth : ∀ j, ∀ᵐ ω ∂P, ∀ t, ‖K j t ω‖ ≤ M*‖Z t ω‖)
    (hfourth : ∀ t, Integrable (fun ω => Z t ω^4) P)
    (hcap : ∀ T : ℝ≥0, ∃ A : ℝ, 0 ≤ A ∧ ∀ t, t ≤ T → (∫ ω, Z t ω^4 ∂P) ≤ A)

include hZa hDa hZc hDc hKa hKc hDgrowth hKgrowth hfourth hcap in
/-- All precise canonical L² inputs for applying the checked scalar theorem to
`Z²`, derived from fourth moments and bounded linear coefficients. -/
lemma square_lift_energy_inputs :
    (∀ T, MemLp (horizonIntegrand (squareDrift Z D K) T) 2 (volume.prod P)) ∧
    (∀ j T, MemLp (horizonIntegrand (squareNoise Z K j) T) 2 (volume.prod P)) ∧
    MemLp (squareProcess Z 0) 2 P ∧
    (∀ T, ∃ A : ℝ, 0 ≤ A ∧ ∀ t, t ≤ T → (∫ ω, squareProcess Z t ω^2 ∂P) ≤ A) ∧
    (∀ t, horizonEnergy (P := P) (squareDrift Z D K) t ≤
      quadraticEnergyCoeff M*horizonEnergy (P := P) (squareProcess Z) t+12*R^4*(t : ℝ)) ∧
    (∀ t, (∑ j, horizonEnergy (P := P) (squareNoise Z K j) t) ≤
      quadraticEnergyCoeff M*horizonEnergy (P := P) (squareProcess Z) t) := by
  have hYa := squareProcess_adapted ℱ Z hZa
  have hYc := squareProcess_continuous Z hZc
  have hY2 (t) : MemLp (squareProcess Z t) 2 P :=
    (memLp_two_iff_integrable_sq (((hYa t).mono (ℱ.le t)).aestronglyMeasurable)).mpr
      (by simpa only [squareProcess_sq] using hfourth t)
  have hYcap : ∀ T : ℝ≥0, ∃ A : ℝ, 0 ≤ A ∧ ∀ t, t ≤ T →
      (∫ ω, squareProcess Z t ω^2 ∂P) ≤ A := by simpa only [squareProcess_sq] using hcap
  have hYprod (T) : MemLp (horizonIntegrand (squareProcess Z) T) 2 (volume.prod P) := by
    obtain ⟨A, hA, hc⟩ := hYcap T
    exact (MatrixBougerol.L2FiniteDriverPicardStep.horizon_memLp_and_energy ℱ _ hYa hYc hY2
      T ⟨A,hA⟩ hc).1
  have hdpoint : ∀ᵐ ω ∂P, ∀ t, squareDrift Z D K t ω^2 ≤
      quadraticEnergyCoeff M*squareProcess Z t ω^2+12*R^4 := by
    filter_upwards [hDgrowth, ae_all_iff.mpr hKgrowth] with ω hd hk
    intro t
    simpa only [squareDrift, Fin.sum_univ_two, squareProcess_sq, add_assoc] using
      square_drift_growth_sq (Z t ω) (D t ω) (K 0 t ω) (K 1 t ω) M R (hd t) (hk 0 t) (hk 1 t)
  have hkp (j) : ∀ᵐ ω ∂P, ∀ t, squareNoise Z K j t ω^2 ≤
      (4*M^2)*squareProcess Z t ω^2+0 := by
    filter_upwards [hKgrowth j] with ω hk
    intro t
    simpa only [squareNoise, squareProcess_sq, add_zero] using
      noise_growth_sq (Z t ω) (K j t ω) M (hk t)
  have hddata := linear_square_growth_moments ℱ (squareDrift Z D K) (squareProcess Z)
    (squareDrift_adapted ℱ Z D K hZa hDa hKa) (squareDrift_continuous Z D K hZc hDc hKc)
    hY2 hYcap (quadraticEnergyCoeff M) (12*R^4) (quadraticEnergyCoeff_nonneg M)
    (by positivity) hdpoint
  have hkdata (j) := linear_square_growth_moments ℱ (squareNoise Z K j) (squareProcess Z)
    (squareNoise_adapted ℱ Z K hZa hKa j) (squareNoise_continuous Z K hZc hKc j)
    hY2 hYcap (4*M^2) 0 (by positivity) le_rfl (hkp j)
  refine ⟨hddata.2.2, fun j => (hkdata j).2.2, hY2 0, hYcap, ?_, ?_⟩
  · intro t
    exact horizonEnergy_le_of_section_bound _ _ t (hddata.2.2 t) (hYprod t) _ _
      (fun s _ => hddata.2.1 s)
  · intro t
    have h0 := horizonEnergy_le_of_section_bound _ _ t ((hkdata 0).2.2 t) (hYprod t) _ _
      (fun s _ => (hkdata 0).2.1 s)
    have h1 := horizonEnergy_le_of_section_bound _ _ t ((hkdata 1).2.2 t) (hYprod t) _ _
      (fun s _ => (hkdata 1).2.1 s)
    rw [Fin.sum_univ_two]
    have hp := mul_nonneg (show 0 ≤ 24*M^2+6*M^4+12 by positivity)
      (horizonEnergy_nonneg (P := P) (squareProcess Z) t)
    unfold quadraticEnergyCoeff
    nlinarith only [h0,h1,hp]


include hZa hDa hZc hDc hKa hKc heq hcross hjoint hDgrowth hKgrowth hfourth hcap in
/-- A genuine fourth-moment estimate for a linear scalar two-driver canonical
SDE. The fixed-candidate fourth-moment cap does not enter the bound. -/
theorem scalar_linear_fourth_moment_bound (T : ℝ≥0) :
    ∀ t, t ≤ T → (∫ ω, Z t ω^4 ∂P) ≤
      8*((∫ ω, Z 0 ω^4 ∂P)+12*R^4*(T : ℝ)^2)*
        Real.exp ((8*((T : ℝ)+1)*quadraticEnergyCoeff M+1)*(t : ℝ)) := by
  obtain ⟨hD, hK, hY0, hc, hDE, hKE⟩ := square_lift_energy_inputs ℱ Z D hZa hDa hZc hDc
    K hKa hKc M R hDgrowth hKgrowth hfourth hcap
  obtain ⟨A, hA, hcA⟩ := hc T
  have hres := square_canonical_residual B hB ℱ hBa hind hcross hjoint Z D hZa hZc hDc
    K hKa hKc heq
  have hmean := scalar_linear_energy_second_moment_bound B hB ℱ hBa hind
    (squareProcess Z) (squareDrift Z D K) (squareProcess_adapted ℱ Z hZa)
    (squareDrift_adapted ℱ Z D K hZa hDa hKa) (squareDrift_continuous Z D K hZc hDc hKc)
    (squareNoise Z K) (squareNoise_adapted ℱ Z K hZa hKa) (squareNoise_continuous Z K hZc hKc)
    hD hK hY0 hres (squareProcess_continuous Z hZc) T
    (quadraticEnergyCoeff M) (12*R^4*(T : ℝ)) 0 A (quadraticEnergyCoeff_nonneg M)
    (by positivity) le_rfl hA hcA
    (fun t ht => (hDE t).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ T from ht) (by positivity))))
    (fun t _ => by simpa only [add_zero] using hKE t)
  intro t ht
  have hh := hmean t ht
  simp only [squareProcess_sq, add_zero] at hh
  convert hh using 1; ring

include hZa hDa hZc hDc hKa hKc heq hcross hjoint hDgrowth hKgrowth hfourth hcap in
/-- A measurable maximum controlling the full continuum of times, with a
fourth-moment estimate uniform over fixed-candidate integrability caps. -/
theorem scalar_linear_maximum_L4 (T : ℝ≥0) :
    ∃ S : Ω → ℝ, Measurable S ∧ (∀ ω, 0 ≤ S ω) ∧
      Integrable (fun ω => S ω^4) P ∧
      (∫ ω, S ω^4 ∂P) ≤
        (16+32*((T : ℝ)+4)*quadraticEnergyCoeff M*(T : ℝ))*
          ((∫ ω, Z 0 ω^4 ∂P)+12*R^4*(T : ℝ)^2)*
          Real.exp ((8*((T : ℝ)+1)*quadraticEnergyCoeff M+1)*(T : ℝ)) ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖Z t ω‖ ≤ S ω) := by
  obtain ⟨hD, hK, hY0, hc, hDE, hKE⟩ := square_lift_energy_inputs ℱ Z D hZa hDa hZc hDc
    K hKa hKc M R hDgrowth hKgrowth hfourth hcap
  obtain ⟨A, hA, hcA⟩ := hc T
  have hres := square_canonical_residual B hB ℱ hBa hind hcross hjoint Z D hZa hZc hDc
    K hKa hKc heq
  obtain ⟨S, hSm, hS0, hSi, hSE, hmax⟩ := scalar_linear_energy_maximum_L2 B hB ℱ hBa hind
    (squareProcess Z) (squareDrift Z D K) (squareProcess_adapted ℱ Z hZa)
    (squareDrift_adapted ℱ Z D K hZa hDa hKa) (squareDrift_continuous Z D K hZc hDc hKc)
    (squareNoise Z K) (squareNoise_adapted ℱ Z K hZa hKa) (squareNoise_continuous Z K hZc hKc)
    hD hK hY0 hres (squareProcess_continuous Z hZc) T
    (quadraticEnergyCoeff M) (12*R^4*(T : ℝ)) 0 A (quadraticEnergyCoeff_nonneg M)
    (by positivity) le_rfl hA hcA
    (fun t ht => (hDE t).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ T from ht) (by positivity))))
    (fun t _ => by simpa only [add_zero] using hKE t)
  have hsqrt (ω) : (Real.sqrt (S ω))^4 = S ω^2 := by
    calc
      _ = ((Real.sqrt (S ω))^2)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (hS0 ω)]
  refine ⟨fun ω => Real.sqrt (S ω), hSm.sqrt, fun _ => Real.sqrt_nonneg _,
    hSi.congr (Eventually.of_forall fun ω => (hsqrt ω).symm), ?_, ?_⟩
  · simp_rw [hsqrt]
    simp only [squareProcess_sq, add_zero] at hSE
    convert hSE using 1; ring
  · filter_upwards [hmax] with ω hm
    intro t ht
    have hh := hm t ht
    rw [squareProcess, Real.norm_of_nonneg (sq_nonneg _)] at hh
    have hs := Real.sq_sqrt (hS0 ω)
    have hn := Real.sqrt_nonneg (S ω)
    rw [Real.norm_eq_abs]
    nlinarith only [hh, hs, hn, sq_abs (Z t ω), abs_nonneg (Z t ω)]

end ScalarFourth

end SineBetaBKT.VariationalFourthMoment

module

public import SineBetaBKT.VariationalMomentProduction

/-! Full continuous-path supremum moments from produced finite-time moments,
actual bounded-test Itô equations, Doob L², and Fatou. -/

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
/-- A continuous random path has a measurable compact-time norm maximum.
The maximum is attained on the full-probability continuous-path event. -/
theorem exists_measurable_path_maximum (Z : ℝ≥0 → Ω → ℝ)
    (hZm : ∀ t, Measurable (Z t)) (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) (T : ℝ≥0) :
    ∃ S : Ω → ℝ, Measurable S ∧ (∀ ω, 0 ≤ S ω) ∧
      (∀ᵐ ω ∂P, (∀ t, t ≤ T → ‖Z t ω‖ ≤ S ω) ∧ ∃ t, t ≤ T ∧ S ω = ‖Z t ω‖) := by
  let : Nonempty (Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, bot_le⟩⟩
  let q := TopologicalSpace.denseSeq (Icc (0 : ℝ≥0) T)
  let u : ℕ → ℝ≥0 := fun n => (q n).val
  have hu (n) : u n ≤ T := (q n).property.2
  let S : Ω → ℝ := fun ω => max 0 (countableSampleMaximum Z u ω)
  have hSm : Measurable S := measurable_const.max
    (Measurable.iSup fun n => finiteSampleMaximum_measurable Z hZm u n)
  have hbo (ω) (hz : Continuous (fun t => Z t ω)) :
      BddAbove (range fun n => finiteSampleMaximum Z u n ω) := by
    obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_bound_of_continuousOn hz.continuousOn
    refine ⟨C, ?_⟩
    rintro _ ⟨n,rfl⟩
    exact Finset.sup'_le _ _ fun k _ => hC (u k) ⟨bot_le,hu k⟩
  refine ⟨S,hSm,fun _ => le_max_left _ _,?_⟩
  filter_upwards [hZc] with ω hz
  have hsamp (n : ℕ) : ‖Z (u n) ω‖ ≤ S ω :=
    (Finset.le_sup' (fun k => ‖Z (u k) ω‖) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
      ((le_ciSup (hbo ω hz) n).trans (le_max_right _ _))
  have hbound (t) (ht : t ≤ T) : ‖Z t ω‖ ≤ S ω :=
    (TopologicalSpace.denseRange_denseSeq (Icc (0 : ℝ≥0) T)).induction_on
      (p := fun s : Icc (0 : ℝ≥0) T => ‖Z s.val ω‖ ≤ S ω) ⟨t,bot_le,ht⟩
      (isClosed_le ((hz.comp continuous_subtype_val).norm) continuous_const) hsamp
  refine ⟨hbound,?_⟩
  obtain ⟨t,ht,hmax⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) T)).exists_isMaxOn
    ⟨0,le_rfl,bot_le⟩ hz.norm.continuousOn
  refine ⟨t,ht.2,le_antisymm ?_ (hbound t ht.2)⟩
  apply max_le (norm_nonneg _)
  apply ciSup_le
  intro n
  exact Finset.sup'_le _ _ fun k _ => hmax ⟨bot_le,hu k⟩


def cutoffState (m : ℕ) (ε : ℝ) (Z : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => powerCutoff (2*m) ε (Z t ω)

def cutoffDrift (m : ℕ) (ε : ℝ) (Z D : ℝ≥0 → Ω → ℝ)
    (K : Fin 2 → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ := fun t ω =>
  powerCutoffDeriv (2*m) ε (Z t ω)*D t ω+
    (1/2 : ℝ)*(powerCutoffSecond (2*m) ε (Z t ω)*(∑ j, K j t ω*K j t ω))

def cutoffNoise (m : ℕ) (ε : ℝ) (Z : ℝ≥0 → Ω → ℝ)
    (K : Fin 2 → ℝ≥0 → Ω → ℝ) (j : Fin 2) : ℝ≥0 → Ω → ℝ :=
  fun t ω => powerCutoffDeriv (2*m) ε (Z t ω)*K j t ω

lemma cutoffState_adapted (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ℝ)
    (hZa : StronglyAdapted ℱ Z) (m : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    StronglyAdapted ℱ (cutoffState m ε Z) :=
  fun t => (powerCutoff_contDiff m ε hε).continuous.comp_stronglyMeasurable (hZa t)

omit [IsProbabilityMeasure P] in
lemma cutoffState_continuous (Z : ℝ≥0 → Ω → ℝ)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) (m : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ᵐ ω ∂P, Continuous (fun t => cutoffState m ε Z t ω) :=
  hZc.mono fun _ hz => (powerCutoff_contDiff m ε hε).continuous.comp hz

lemma cutoffDrift_adapted (ℱ : Filtration ℝ≥0 mΩ) (Z D : ℝ≥0 → Ω → ℝ)
    (K : Fin 2 → ℝ≥0 → Ω → ℝ) (hZa : StronglyAdapted ℱ Z) (hDa : StronglyAdapted ℱ D)
    (hKa : ∀ j, StronglyAdapted ℱ (K j)) (m : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    StronglyAdapted ℱ (cutoffDrift m ε Z D K) := fun t =>
  (((powerCutoffDeriv_continuous m ε hε).comp_stronglyMeasurable (hZa t)).mul (hDa t)).add
    ((((powerCutoffSecond_continuous m ε hε).comp_stronglyMeasurable (hZa t)).mul
      (Finset.stronglyMeasurable_fun_sum _ fun j _ => (hKa j t).mul (hKa j t))).const_mul (1/2 : ℝ))

omit [IsProbabilityMeasure P] in
lemma cutoffDrift_continuous (Z D : ℝ≥0 → Ω → ℝ) (K : Fin 2 → ℝ≥0 → Ω → ℝ)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hDc : ∀ᵐ ω ∂P, Continuous (fun t => D t ω))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω)) (m : ℕ) (ε : ℝ) (hε : 0 ≤ ε) :
    ∀ᵐ ω ∂P, Continuous (fun t => cutoffDrift m ε Z D K t ω) := by
  filter_upwards [hZc,hDc,ae_all_iff.mpr hKc] with ω hz hd hk
  exact (((powerCutoffDeriv_continuous m ε hε).comp hz).mul hd).add
    (((powerCutoffSecond_continuous m ε hε).comp hz).mul
      (continuous_finsetSum _ fun j _ => (hk j).mul (hk j)) |>.const_mul (1/2 : ℝ))

lemma cutoffNoise_adapted (ℱ : Filtration ℝ≥0 mΩ) (Z : ℝ≥0 → Ω → ℝ)
    (K : Fin 2 → ℝ≥0 → Ω → ℝ) (hZa : StronglyAdapted ℱ Z)
    (hKa : ∀ j, StronglyAdapted ℱ (K j)) (m : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (j : Fin 2) :
    StronglyAdapted ℱ (cutoffNoise m ε Z K j) :=
  fun t => ((powerCutoffDeriv_continuous m ε hε).comp_stronglyMeasurable (hZa t)).mul (hKa j t)

omit [IsProbabilityMeasure P] in
lemma cutoffNoise_continuous (Z : ℝ≥0 → Ω → ℝ) (K : Fin 2 → ℝ≥0 → Ω → ℝ)
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω))
    (hKc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => K j t ω)) (m : ℕ) (ε : ℝ) (hε : 0 ≤ ε) (j : Fin 2) :
    ∀ᵐ ω ∂P, Continuous (fun t => cutoffNoise m ε Z K j t ω) :=
  (hZc.and (hKc j)).mono fun _ h => ((powerCutoffDeriv_continuous m ε hε).comp h.1).mul h.2


/-- Exact bounded-test equation with its actual canonical transformed noise. -/
theorem cutoff_canonical_residual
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
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (K j) (hKa j) (hKc j) t ω)
    (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ t, cutoffState m ε Z t ω-cutoffState m ε Z 0 ω-
      (∫ r in Ioc (0 : ℝ) (t : ℝ), cutoffDrift m ε Z D K r.toNNReal ω) =
      ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (cutoffNoise m ε Z K j)
        (cutoffNoise_adapted ℱ Z K hZa hKa m ε hε.le j)
        (cutoffNoise_continuous Z K hZc hKc m ε hε.le j) t ω := by
  have hpath : ∀ᵐ ω ∂P, ∀ s t, IntervalIntegrable (fun r : ℝ => D r.toNNReal ω) volume s t :=
    hDc.mono fun _ hc s t => (hc.comp continuous_real_toNNReal).intervalIntegrable s t
  obtain ⟨hLa,hLc,hIto⟩ :=
    MatrixBougerol.ScalarFiniteDriverContinuousIto.continuous_finite_driver_scalar_ito_C2
      B hB ℱ hBa hind hcross hjoint Z D hpath hZa hZc K hKa hKc
      (fun t => heq.mono fun _ h => h t)
      (powerCutoff (2*m) ε) (powerCutoffDeriv (2*m) ε) (powerCutoffSecond (2*m) ε)
      ((powerCutoff_contDiff m ε hε.le).of_le (by simp))
      (fun x => powerCutoff_hasDerivAt m ε x hε.le)
      (fun x => powerCutoffDeriv_hasDerivAt m hm ε x hε.le)
      ⟨(2*m : ℝ)*(1+ε⁻¹),by positivity⟩ ⟨3*(2*m : ℝ)^2*(1+ε⁻¹),by positivity⟩
      (fun x => norm_powerCutoffDeriv_bound m ε x hε)
      (fun x => norm_powerCutoffSecond_bound m hm ε x hε)
  filter_upwards [hIto,hZc,hDc,ae_all_iff.mpr hKc] with ω hi hz hd hk
  intro t
  have hiD : IntegrableOn (fun r : ℝ => powerCutoffDeriv (2*m) ε (Z r.toNNReal ω)*D r.toNNReal ω)
      (Ioc 0 (t : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
    exact (((powerCutoffDeriv_continuous m ε hε.le).comp hz).mul hd |>.comp continuous_real_toNNReal).intervalIntegrable 0 t
  have hiQ : IntegrableOn (fun r : ℝ => powerCutoffSecond (2*m) ε (Z r.toNNReal ω)*
      (∑ j, K j r.toNNReal ω*K j r.toNNReal ω)) (Ioc 0 (t : ℝ)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le t.coe_nonneg).mp
    exact (((powerCutoffSecond_continuous m ε hε.le).comp hz).mul
      (continuous_finsetSum _ fun j _ => (hk j).mul (hk j)) |>.comp continuous_real_toNNReal).intervalIntegrable 0 t
  have hInt : (∫ r in Ioc (0 : ℝ) (t : ℝ), cutoffDrift m ε Z D K r.toNNReal ω) =
      (∫ r in Ioc (0 : ℝ) (t : ℝ), powerCutoffDeriv (2*m) ε (Z r.toNNReal ω)*D r.toNNReal ω)+
      (1/2 : ℝ)*(∫ r in Ioc (0 : ℝ) (t : ℝ), powerCutoffSecond (2*m) ε (Z r.toNNReal ω)*
        (∑ j, K j r.toNNReal ω*K j r.toNNReal ω)) := by
    unfold cutoffDrift
    rw [integral_add hiD (hiQ.const_mul _), integral_const_mul]
  rw [hInt]
  have hh := hi t
  change powerCutoff (2*m) ε (Z t ω)-powerCutoff (2*m) ε (Z 0 ω) =
    (∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (cutoffNoise m ε Z K j)
      (cutoffNoise_adapted ℱ Z K hZa hKa m ε hε.le j)
      (cutoffNoise_continuous Z K hZc hKc m ε hε.le j) t ω)+_+_ at hh
  unfold cutoffState
  linarith only [hh]

omit [IsProbabilityMeasure P] in
/-- Raising to an even power transfers the supplied corresponding moment to
actual L², including its finite-prefix cap. -/
lemma power_moment_L2 (H : ℝ≥0 → Ω → ℝ) (m : ℕ)
    (hH : HasUniformPowerMoment (P := P) H (4*m)) :
    (∀ t, MemLp (fun ω => |H t ω|^(2*m)) 2 P) ∧
    (∀ T : ℝ≥0, ∃ C : ℝ, 0 ≤ C ∧ ∀ t, t ≤ T → (∫ ω, (|H t ω|^(2*m))^2 ∂P) ≤ C) := by
  have hp (t : ℝ≥0) (ω : Ω) : (|H t ω|^(2*m))^2 = |H t ω|^(4*m) := by
    rw [← pow_mul]
    congr 1
    ring
  have hm t : AEStronglyMeasurable (fun ω => |H t ω|^(2*m)) P := by
    apply (Real.continuous_sqrt.comp_aestronglyMeasurable (hH.1 t).aestronglyMeasurable).congr
    exact Eventually.of_forall fun ω => by
      dsimp only
      rw [← hp t ω, Real.sqrt_sq (by positivity)]
  refine ⟨fun t => (memLp_two_iff_integrable_sq (hm t)).mpr ?_, ?_⟩
  · simpa only [hp] using hH.1 t
  · simpa only [hp] using hH.2


/-- One coefficient bounds all polynomial cutoff energies. -/
def cutoffEnergyCoeff (m : ℕ) (M : ℝ) : ℝ := evenMomentRate m M+(2*m : ℝ)+6*(2*m : ℝ)^2

lemma cutoffEnergyCoeff_nonneg (m : ℕ) (M : ℝ) (hM : 0 ≤ M) : 0 ≤ cutoffEnergyCoeff m M := by
  unfold cutoffEnergyCoeff
  have := evenMomentRate_nonneg m M hM
  positivity

omit [IsProbabilityMeasure P] in
lemma weighted_four_le_sum (a b c C v₀ v₁ v₂ v₃ : ℝ)
    (ha : a ≤ C) (hb : b ≤ C) (hc : c ≤ C)
    (h0 : 0 ≤ v₀) (h1 : 0 ≤ v₁) (h2 : 0 ≤ v₂) (h3 : 0 ≤ v₃) :
    a*v₀+b*v₁+c*(v₂+v₃) ≤ C*(v₀+v₁+v₂+v₃) := by
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) h0, mul_nonneg (sub_nonneg.mpr hb) h1,
    mul_nonneg (sub_nonneg.mpr hc) (add_nonneg h2 h3)]

omit [IsProbabilityMeasure P] in
lemma norm_scalar_cutoff_drift_le (m : ℕ) (hm : 1 ≤ m) (ε z d k₀ k₁ b c₀ c₁ M : ℝ)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (hd : ‖d‖ ≤ M*‖z‖+‖b‖)
    (hk₀ : ‖k₀‖ ≤ M*‖z‖+‖c₀‖) (hk₁ : ‖k₁‖ ≤ M*‖z‖+‖c₁‖) :
    ‖powerCutoffDeriv (2*m) ε z*d+(1/2 : ℝ)*(powerCutoffSecond (2*m) ε z*(k₀*k₀+k₁*k₁))‖ ≤
      cutoffEnergyCoeff m M*(|z|^(2*m)+|b|^(2*m)+|c₀|^(2*m)+|c₁|^(2*m)) := by
  have hD := norm_cutoff_drift_growth m hm ε z d b M hε hM hd
  have h0 := norm_cutoff_diffusion_growth m hm ε z k₀ c₀ M hε hk₀
  have h1 := norm_cutoff_diffusion_growth m hm ε z k₁ c₁ M hε hk₁
  have hsum := norm_add_le (powerCutoffSecond (2*m) ε z*k₀^2) (powerCutoffSecond (2*m) ε z*k₁^2)
  have hn := norm_add_le (powerCutoffDeriv (2*m) ε z*d)
    ((1/2 : ℝ)*(powerCutoffSecond (2*m) ε z*(k₀*k₀+k₁*k₁)))
  have hnorm : ‖(1/2 : ℝ)*(powerCutoffSecond (2*m) ε z*(k₀*k₀+k₁*k₁))‖ =
      (1/2 : ℝ)*‖powerCutoffSecond (2*m) ε z*(k₀*k₀+k₁*k₁)‖ := by
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  rw [hnorm, mul_add, ← pow_two, ← pow_two] at hn
  have hbound : ‖powerCutoffDeriv (2*m) ε z*d+(1/2 : ℝ)*(powerCutoffSecond (2*m) ε z*(k₀*k₀+k₁*k₁))‖ ≤
      evenMomentRate m M*powerCutoff (2*m) ε z+(2*m : ℝ)*|b|^(2*m)+
        3*(2*m : ℝ)^2*(|c₀|^(2*m)+|c₁|^(2*m)) := by
    have he : powerCutoffDeriv (2*m) ε z*d+(1/2 : ℝ)*(powerCutoffSecond (2*m) ε z*(k₀*k₀+k₁*k₁)) =
        powerCutoffDeriv (2*m) ε z*d+(1/2 : ℝ)*(powerCutoffSecond (2*m) ε z*k₀^2+powerCutoffSecond (2*m) ε z*k₁^2) := by ring
    rw [he]
    unfold evenMomentRate
    nlinarith only [hD,h0,h1,hsum,hn]
  have hr := evenMomentRate_nonneg m M hM
  have hp := powerCutoff_le_power m ε z hε
  rw [← abs_even_power m z] at hp
  have hfirst := mul_le_mul_of_nonneg_left hp hr
  apply hbound.trans
  apply (add_le_add (add_le_add hfirst le_rfl) le_rfl).trans
  apply weighted_four_le_sum
  · unfold cutoffEnergyCoeff; nlinarith only [hr, sq_nonneg (2*m : ℝ), show (0 : ℝ) ≤ 2*m by positivity]
  · unfold cutoffEnergyCoeff; nlinarith only [hr, sq_nonneg (2*m : ℝ), show (0 : ℝ) ≤ 2*m by positivity]
  · unfold cutoffEnergyCoeff; nlinarith only [hr, sq_nonneg (2*m : ℝ), show (0 : ℝ) ≤ 2*m by positivity]
  all_goals positivity

omit [IsProbabilityMeasure P] in
lemma norm_scalar_cutoff_noise_le (m : ℕ) (hm : 1 ≤ m) (ε z k b c₀ c₁ M : ℝ)
    (hε : 0 ≤ ε) (hM : 0 ≤ M) (j : Fin 2)
    (hk : ‖k‖ ≤ M*‖z‖+‖(if j=0 then c₀ else c₁)‖) :
    ‖powerCutoffDeriv (2*m) ε z*k‖ ≤
      cutoffEnergyCoeff m M*(|z|^(2*m)+|b|^(2*m)+|c₀|^(2*m)+|c₁|^(2*m)) := by
  have hd := norm_cutoff_drift_growth m hm ε z k (if j=0 then c₀ else c₁) M hε hM hk
  have hr := evenMomentRate_nonneg m M hM
  have hp := powerCutoff_le_power m ε z hε
  rw [← abs_even_power m z] at hp
  have hg := mul_le_mul_of_nonneg_left hp (show 0 ≤ (2*m : ℝ)*(M+1) by positivity)
  have hc : |if j=0 then c₀ else c₁|^(2*m) ≤ |c₀|^(2*m)+|c₁|^(2*m) := by
    split_ifs <;> nlinarith [pow_nonneg (abs_nonneg c₀) (2*m), pow_nonneg (abs_nonneg c₁) (2*m)]
  have hcc := mul_le_mul_of_nonneg_left hc (show (0 : ℝ) ≤ 2*m by positivity)
  have hbase : ‖powerCutoffDeriv (2*m) ε z*k‖ ≤
      (2*m : ℝ)*(M+1)*|z|^(2*m)+0*|b|^(2*m)+(2*m : ℝ)*(|c₀|^(2*m)+|c₁|^(2*m)) := by
    nlinarith only [hd,hg,hcc]
  apply hbase.trans
  apply weighted_four_le_sum
  · unfold cutoffEnergyCoeff evenMomentRate
    have hp : 0 ≤ 6*(2*m : ℝ)^2*(M^2+1) := by positivity
    nlinarith only [hp, sq_nonneg (2*m : ℝ), show (0 : ℝ) ≤ 2*m by positivity]
  · exact cutoffEnergyCoeff_nonneg m M hM
  · unfold cutoffEnergyCoeff; nlinarith only [hr, sq_nonneg (2*m : ℝ), show (0 : ℝ) ≤ 2*m by positivity]
  all_goals positivity


def powerMajorant (m : ℕ) (Z b : ℝ≥0 → Ω → ℝ) (c : Fin 2 → ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => |Z t ω|^(2*m)+|b t ω|^(2*m)+|c 0 t ω|^(2*m)+|c 1 t ω|^(2*m)

omit [IsProbabilityMeasure P] in
lemma powerMajorant_moments (m : ℕ) (Z b : ℝ≥0 → Ω → ℝ) (c : Fin 2 → ℝ≥0 → Ω → ℝ)
    (hZ : HasUniformPowerMoment (P := P) Z (4*m))
    (hb : HasUniformPowerMoment (P := P) b (4*m))
    (hc : ∀ j, HasUniformPowerMoment (P := P) (c j) (4*m)) :
    (∀ t, MemLp (powerMajorant m Z b c t) 2 P) ∧
    (∀ T : ℝ≥0, ∃ A : ℝ, 0 ≤ A ∧ ∀ t, t ≤ T → (∫ ω, powerMajorant m Z b c t ω^2 ∂P) ≤ A) := by
  have hz2 := power_moment_L2 Z m hZ
  have hb2 := power_moment_L2 b m hb
  have hc2 j := power_moment_L2 (c j) m (hc j)
  refine ⟨fun t => (((hz2.1 t).add (hb2.1 t)).add ((hc2 0).1 t)).add ((hc2 1).1 t), fun T => ?_⟩
  obtain ⟨Cz,hCz,hcz⟩ := hz2.2 T
  obtain ⟨Cb,hCb,hcb⟩ := hb2.2 T
  obtain ⟨C0,hC0,hc0⟩ := (hc2 0).2 T
  obtain ⟨C1,hC1,hc1⟩ := (hc2 1).2 T
  refine ⟨4*(Cz+Cb+C0+C1),by positivity,fun t ht => ?_⟩
  have hh := integral_four_sum_sq_le _ _ _ _ (hz2.1 t) (hb2.1 t) ((hc2 0).1 t) ((hc2 1).1 t)
  exact hh.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (hcz t ht) (hcb t ht)) (hc0 t ht)) (hc1 t ht)) (by norm_num))

/-- Norm domination by a process with finite-prefix L² caps yields actual
canonical horizon L² and a quantitative energy bound. -/
lemma horizon_L2_energy_of_growth (ℱ : Filtration ℝ≥0 mΩ) (H V : ℝ≥0 → Ω → ℝ)
    (hHa : StronglyAdapted ℱ H) (hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω))
    (hV2 : ∀ t, MemLp (V t) 2 P)
    (hVcap : ∀ T : ℝ≥0, ∃ A : ℝ, 0 ≤ A ∧ ∀ t, t ≤ T → (∫ ω, V t ω^2 ∂P) ≤ A)
    (C : ℝ) (hbound : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ C*V t ω) :
    (∀ T, MemLp (horizonIntegrand H T) 2 (volume.prod P)) ∧
    (∀ (T : ℝ≥0) (A : ℝ), 0 ≤ A → (∀ t, t ≤ T → (∫ ω, V t ω^2 ∂P) ≤ A) →
      horizonEnergy (P := P) H T ≤ C^2*A*(T : ℝ)) := by
  have hs : ∀ᵐ ω ∂P, ∀ t, H t ω^2 ≤ C^2*V t ω^2+0 := by
    filter_upwards [hbound] with ω hb
    intro t
    simpa only [Real.norm_eq_abs,sq_abs,mul_pow,add_zero] using
      pow_le_pow_left₀ (norm_nonneg (H t ω)) (hb t) 2
  have hh := linear_square_growth_moments ℱ H V hHa hHc hV2 hVcap (C^2) 0 (sq_nonneg C) le_rfl hs
  refine ⟨hh.2.2,fun T A hA hcap => ?_⟩
  apply (MatrixBougerol.L2FiniteDriverPicardStep.horizon_memLp_and_energy ℱ H hHa hHc hh.1 T
    ⟨C^2*A,by positivity⟩ ?_).2
  intro t ht
  change (∫ ω, H t ω^2 ∂P) ≤ C^2*A
  have hb : C^2*(∫ ω, V t ω^2 ∂P) ≤ C^2*A := mul_le_mul_of_nonneg_left (hcap t ht) (sq_nonneg C)
  have hs := hh.2.1 t
  simp only [add_zero] at hs
  exact hs.trans hb



omit [IsProbabilityMeasure P] in
/-- Uniform quadratic bounds for the true continuous cutoff maxima pass by
Fatou to the attained maximum of the original path. -/
theorem maximum_power_of_uniform_cutoff_maxima
    (Z : ℝ≥0 → Ω → ℝ) (hZm : ∀ t, Measurable (Z t))
    (hZc : ∀ᵐ ω ∂P, Continuous (fun t => Z t ω)) (T : ℝ≥0) (m : ℕ)
    (C : ℝ) (hC : 0 ≤ C)
    (hcut : ∀ ε : ℝ, 0 < ε → ∃ S : Ω → ℝ, Measurable S ∧ (∀ ω, 0 ≤ S ω) ∧
      Integrable (fun ω => S ω^2) P ∧ (∫ ω, S ω^2 ∂P) ≤ C ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖cutoffState m ε Z t ω‖ ≤ S ω)) :
    ∃ R : Ω → ℝ, Measurable R ∧ (∀ ω, 0 ≤ R ω) ∧ Integrable (fun ω => R ω^(4*m)) P ∧
      (∫ ω, R ω^(4*m) ∂P) ≤ C ∧ (∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖Z t ω‖ ≤ R ω) := by
  obtain ⟨R,hRm,hR0,hRpath⟩ := exists_measurable_path_maximum Z hZm hZc T
  let F := fun (n : ℕ) ω => (powerCutoff (2*m) (1/((n : ℝ)+1)) (R ω))^2
  have hε (n : ℕ) : 0 < 1/((n : ℝ)+1) := by positivity
  have hFdata (n : ℕ) : Integrable (F n) P ∧ (∫ ω, F n ω ∂P) ≤ C := by
    obtain ⟨S,_,hS0,hSi,hSE,hmax⟩ := hcut _ (hε n)
    have hbound : ∀ᵐ ω ∂P, F n ω ≤ S ω^2 := by
      filter_upwards [hRpath,hmax] with ω hr hs
      obtain ⟨t,ht,hRt⟩ := hr.2
      have htest : powerCutoff (2*m) (1/((n : ℝ)+1)) (R ω) = cutoffState m (1/((n : ℝ)+1)) Z t ω := by
        unfold cutoffState powerCutoff
        rw [hRt,Real.norm_eq_abs,abs_even_power]
      have hle : powerCutoff (2*m) (1/((n : ℝ)+1)) (R ω) ≤ S ω := by
        rw [htest]
        exact (Real.le_norm_self _).trans (hs t ht)
      exact pow_le_pow_left₀ (powerCutoff_nonneg m _ _ (hε n).le) hle 2
    have hFm : AEStronglyMeasurable (F n) P :=
      ((((powerCutoff_contDiff m _ (hε n).le).continuous.measurable.comp hRm).pow_const 2).aestronglyMeasurable)
    have hFi : Integrable (F n) P := by
      apply hSi.mono' hFm
      filter_upwards [hbound] with ω h
      simpa only [F,Real.norm_eq_abs,abs_sq] using h
    exact ⟨hFi,(integral_mono_ae hFi hSi hbound).trans hSE⟩
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (R ω^(4*m))) :=
    Eventually.of_forall fun ω => by
      have hh := (powerCutoff_tendsto m (R ω)).pow 2
      convert hh using 1
      rw [← pow_mul]
      congr 1
      ring
  obtain ⟨hRi,hRE⟩ := nonnegative_integral_limit F (fun ω => R ω^(4*m))
    (fun n => (hFdata n).1) (fun n ω => sq_nonneg _)
    (fun ω => pow_nonneg (hR0 ω) _) hlim C hC (fun n => (hFdata n).2)
  exact ⟨R,hRm,hR0,hRi,hRE,hRpath.mono fun _ h => h.1⟩

end SineBetaBKT.VariationalSupremumMoments

module

public import SineBetaBKT.ExponentialIto
public import SineBetaBKT.JacobianMoments
public import LaguerreEvolution.Internal.AdaptedTimePrimitive
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! A concrete positive logarithmic Jacobian candidate along any actual
continuous adapted finite phase. Identification with the phase derivative is
an explicit remaining source theorem. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SineBetaBKT.PhaseJacobian
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The source logarithmic Jacobian noise coefficients. -/
def noise (α : ℝ≥0 → Ω → ℝ) (j : Fin 2) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if j = 0 then -Real.sin (α t ω) else Real.cos (α t ω)

lemma noise_adapted (ℱ : Filtration ℝ≥0 mΩ) (α : ℝ≥0 → Ω → ℝ)
    (ha : StronglyAdapted ℱ α) (j : Fin 2) : StronglyAdapted ℱ (noise α j) := by
  intro t
  by_cases h : j = 0
  · convert (Real.continuous_sin.comp_stronglyMeasurable (ha t)).neg using 1
    funext ω
    simp [noise, h]
  · convert Real.continuous_cos.comp_stronglyMeasurable (ha t) using 1
    funext ω
    simp [noise, h]

lemma noise_continuous (α : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) (j : Fin 2) :
    ∀ᵐ ω ∂P, Continuous (fun t => noise α j t ω) := by
  filter_upwards [hc] with ω hω
  by_cases h : j = 0
  · convert (Real.continuous_sin.comp hω).neg using 1
    funext t
    simp [noise, h]
  · convert Real.continuous_cos.comp hω using 1
    funext t
    simp [noise, h]

lemma noise_bound (α : ℝ≥0 → Ω → ℝ) (j : Fin 2) (t : ℝ≥0) (ω : Ω) :
    ‖noise α j t ω‖ ≤ 1 := by
  by_cases h : j = 0
  · simpa only [noise, ite_eq_left h, norm_neg, Real.norm_eq_abs] using Real.abs_sin_le_one (α t ω)
  · simpa only [noise, ite_eq_right h, Real.norm_eq_abs] using Real.abs_cos_le_one (α t ω)

lemma noise_sum_sq (α : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    (∑ j : Fin 2, noise α j t ω ^ 2) = 1 := by
  simp [Fin.sum_univ_two, noise, Real.sin_sq_add_cos_sq]

/-- Source logarithmic Jacobian drift. -/
def logDrift (a ell : ℝ) (α : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  -a * Real.cos (α t ω) - ell * Real.sin (α t ω) - 1 / 2

lemma logDrift_adapted (ℱ : Filtration ℝ≥0 mΩ) (α : ℝ≥0 → Ω → ℝ)
    (ha : StronglyAdapted ℱ α) (a ell : ℝ) : StronglyAdapted ℱ (logDrift a ell α) := by
  intro t
  convert (((Real.continuous_cos.comp_stronglyMeasurable (ha t)).const_mul (-a)).sub
    ((Real.continuous_sin.comp_stronglyMeasurable (ha t)).const_mul ell)).sub
      (stronglyMeasurable_const : StronglyMeasurable[ℱ t] (fun _ : Ω => (1 / 2 : ℝ))) using 1
  funext ω
  simp only [logDrift, Pi.sub_apply]

lemma logDrift_continuous (α : ℝ≥0 → Ω → ℝ)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) (a ell : ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t => logDrift a ell α t ω) := by
  filter_upwards [hc] with ω hω
  convert (((Real.continuous_cos.comp hω).const_mul (-a)).sub
    ((Real.continuous_sin.comp hω).const_mul ell)).sub
      (show Continuous (fun _ : ℝ≥0 => (1 / 2 : ℝ)) from continuous_const) using 1
  funext t
  simp only [logDrift, Pi.sub_apply, Function.comp_apply]

lemma logDrift_bound (a ell : ℝ) (ha : 0 ≤ a) (hell : |ell| ≤ 1)
    (α : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ‖logDrift a ell α t ω‖ ≤ a + 3 / 2 := by
  have hcos : ‖(-a) * Real.cos (α t ω)‖ ≤ a := by
    rw [norm_mul, norm_neg, Real.norm_of_nonneg ha]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) ha).trans_eq (mul_one _)
  have hsin : ‖ell * Real.sin (α t ω)‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul (show ‖ell‖ ≤ 1 from hell) (Real.abs_sin_le_one _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h1 := norm_sub_le ((-a) * Real.cos (α t ω) - ell * Real.sin (α t ω)) (1 / 2 : ℝ)
  have h2 := norm_sub_le ((-a) * Real.cos (α t ω)) (ell * Real.sin (α t ω))
  simp only [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h1
  change ‖(-a) * Real.cos (α t ω) - ell * Real.sin (α t ω) - 1 / 2‖ ≤ _
  linarith

variable [IsProbabilityMeasure P]

variable (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)

/-- The actual canonical martingale −∫sin α dW₁ + ∫cos α dW₂. -/
def logMartingale (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) : ℝ≥0 → Ω → ℝ :=
  fun t ω => ∑ j : Fin 2, continuousLocalIto (hB j) ℱ (hBa j) (hind j)
    (noise α j) (noise_adapted ℱ α ha j) (noise_continuous α hc j) t ω

lemma logMartingale_adapted (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) :
    StronglyAdapted ℱ (logMartingale B hB ℱ hBa hind α ha hc) := by
  intro t
  exact Finset.stronglyMeasurable_fun_sum _ fun j _ =>
    (continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j)
      (noise α j) (noise_adapted ℱ α ha j) (noise_continuous α hc j)).1 t

lemma logMartingale_continuous (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) :
    ∀ᵐ ω ∂P, Continuous (fun t => logMartingale B hB ℱ hBa hind α ha hc t ω) := by
  have h j := (continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j)
    (noise α j) (noise_adapted ℱ α ha j) (noise_continuous α hc j)).2.1
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact continuous_finsetSum _ fun j _ => hω j

lemma logMartingale_zero (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) :
    logMartingale B hB ℱ hBa hind α ha hc 0 =ᵐ[P] fun _ => 0 := by
  have h j := continuousLocalIto_zero_time (hB j) ℱ (hBa j) (hind j)
    (noise α j) (noise_adapted ℱ α ha j) (noise_continuous α hc j)
  filter_upwards [ae_all_iff.mpr h] with ω hω
  exact Finset.sum_eq_zero fun j _ => hω j

/-- Adapted version of the actual logarithmic drift integral. -/
def logVariation (a ell : ℝ) (α : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  adaptedTimePrimitive (logDrift a ell α)

/-- Concrete positive log-Jacobian candidate, extended constantly before time zero. -/
def candidate (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) (a ell : ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  Real.exp (logVariation a ell α t.toNNReal ω + logMartingale B hB ℱ hBa hind α ha hc t.toNNReal ω)

lemma candidate_pos (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) (a ell t : ℝ) (ω : Ω) :
    0 < candidate B hB ℱ hBa hind α ha hc a ell t ω := Real.exp_pos _

lemma candidate_measurable (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) (a ell t : ℝ) :
    Measurable (candidate B hB ℱ hBa hind α ha hc a ell t) := by
  have hA := adaptedTimePrimitive_stronglyAdapted ℱ (logDrift a ell α)
    (logDrift_adapted ℱ α ha a ell)
  have hM := logMartingale_adapted B hB ℱ hBa hind α ha hc
  exact ((Real.continuous_exp.comp_stronglyMeasurable
    ((hA t.toNNReal).add (hM t.toNNReal))).mono (ℱ.le t.toNNReal)).measurable

lemma candidate_continuous (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) (a ell : ℝ) :
    ∀ᵐ ω ∂P, Continuous (fun t : ℝ => candidate B hB ℱ hBa hind α ha hc a ell t ω) := by
  have hA := (adaptedTimePrimitive_spec P _ (logDrift_continuous α hc a ell)).2
  have hM := logMartingale_continuous B hB ℱ hBa hind α ha hc
  filter_upwards [hA, hM] with ω hAω hMω
  exact Real.continuous_exp.comp ((hAω.comp continuous_real_toNNReal).add
    (hMω.comp continuous_real_toNNReal))

/-- The candidate's actual supremum of J and its reciprocal is at least one. -/
lemma candidate_jacobianBound_one_le (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) (a ell : ℝ) :
    ∀ᵐ ω ∂P, 1 ≤ unitIntervalJacobianBound (candidate B hB ℱ hBa hind α ha hc a ell) ω := by
  filter_upwards [candidate_continuous B hB ℱ hBa hind α ha hc a ell] with ω hω
  exact (unitIntervalJacobianBound_eq_sup_and_one_le hω.continuousOn
    (fun t _ => candidate_pos B hB ℱ hBa hind α ha hc a ell t ω)).2

/-- The candidate starts at one on the canonical full-measure event. -/
theorem candidate_initial_one (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) (a ell : ℝ) :
    candidate B hB ℱ hBa hind α ha hc a ell 0 =ᵐ[P] fun _ => 1 := by
  filter_upwards [logMartingale_zero B hB ℱ hBa hind α ha hc] with ω hω
  simp only [candidate, Real.toNNReal_zero]
  rw [hω]
  simp only [logVariation, adaptedTimePrimitive_zero, Pi.zero_apply, zero_add, Real.exp_zero]

/-- On continuous phase paths, the logarithm is the literal source time
integral plus the actual canonical martingale. -/
theorem candidate_log_integral (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) (a ell : ℝ) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0,
      Real.log (candidate B hB ℱ hBa hind α ha hc a ell (T : ℝ) ω) =
        (∫ r in Ioc (0 : ℝ) (T : ℝ), logDrift a ell α r.toNNReal ω) +
          logMartingale B hB ℱ hBa hind α ha hc T ω := by
  have hp := (adaptedTimePrimitive_spec P _ (logDrift_continuous α hc a ell)).1
  filter_upwards [hp] with ω hω
  intro T
  simp only [candidate, Real.toNNReal_coe, Real.log_exp, logVariation]
  rw [hω T]

/-- Candidate along coordinate zero of the actual augmented finite phase. -/
def augmentedCandidate (X : ℝ≥0 → Ω → Fin 2 → ℝ) (hXa : StronglyAdapted ℱ X)
    (hXc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) (a ell : ℝ) : ℝ → Ω → ℝ :=
  candidate B hB ℱ hBa hind (fun t ω => X t ω 0)
    (fun t => (continuous_apply 0).comp_stronglyMeasurable (hXa t))
    (hXc.mono fun _ hc => (continuous_apply 0).comp hc) a ell

variable (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)

include hcross hjoint

/-- The logarithmic Jacobian has bracket t and its compensated exponential
is a genuine martingale on every finite horizon. -/
theorem logMartingale_compensatedExponential (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) :
    ∀ lam : ℝ, Martingale (fun t : ℝ≥0 => fun ω =>
      Real.exp (lam * logMartingale B hB ℱ hBa hind α ha hc t ω - lam ^ 2 * (t : ℝ) / 2)) ℱ P := by
  have hma := logMartingale_adapted B hB ℱ hBa hind α ha hc
  have hmc := logMartingale_continuous B hB ℱ hBa hind α ha hc
  have hm0 := logMartingale_zero B hB ℱ hBa hind α ha hc
  have hm := ExponentialIto.compensatedExponential_martingale_of_two_canonical_ito B hB ℱ hBa hind hcross hjoint
    (fun t => logMartingale B hB ℱ hBa hind α ha hc t.toNNReal) (fun t _ => t)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ (noise α) (noise_adapted ℱ α ha) (noise_continuous α hc) 1
    (fun j => Eventually.of_forall fun ω t => noise_bound α j t ω) ?_ ?_
  · simpa only [Real.toNNReal_coe] using hm
  · simpa only [Real.toNNReal_coe] using hma
  · exact fun _ => stronglyMeasurable_const
  · simpa only [Real.toNNReal_coe] using hmc
  · exact Eventually.of_forall fun _ => NNReal.continuous_coe
  · simpa using hm0
  · exact Eventually.of_forall fun _ => rfl
  · exact Eventually.of_forall fun _ t => t.coe_nonneg
  · intro T
    filter_upwards [hm0] with ω hω
    simp only [Real.toNNReal_coe, Real.toNNReal_zero]
    rw [hω, sub_zero]
    rfl
  · intro T
    apply Eventually.of_forall
    intro ω
    simp only [noise_sum_sq, sub_zero]
    simp

include hcross hjoint in
/-- The exact dyadic exponential-process input used for the unit-interval
Jacobian estimate in the paper. -/
theorem logMartingale_exponentialInput (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) :
    HasDyadicExponentialInput P
      (fun t => logMartingale B hB ℱ hBa hind α ha hc t.toNNReal)
      (fun t _ => t) := by
  apply ExponentialIto.hasDyadicExponentialInput_of_martingale _ _ ℱ
  · simpa using logMartingale_zero B hB ℱ hBa hind α ha hc
  · exact Eventually.of_forall fun _ => rfl
  · simpa only [Real.toNNReal_coe] using
      logMartingale_compensatedExponential B hB ℱ hBa hind hcross hjoint α ha hc

/-- Uniform positive moments of the actual exponential candidate, along an
indexed family of arbitrary continuous adapted phases. Its identification
with the θ derivative of the finite source phase is intentionally separate. -/
theorem uniform_candidate_jacobian_moments
    {ι : Type*} (a : ℝ) (ha : 0 ≤ a) (ell : ι → ℝ) (hell : ∀ i, |ell i| ≤ 1)
    (α : ι → ℝ≥0 → Ω → ℝ) (hαa : ∀ i, StronglyAdapted ℱ (α i))
    (hαc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => α i t ω)) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun ω => unitIntervalJacobianBound
        (candidate B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i)) ω ^ m) P ∧
      (∫ ω, unitIntervalJacobianBound
        (candidate B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i)) ω ^ m ∂P) ≤ C := by
  let M : ι → ℝ → Ω → ℝ := fun i t => logMartingale B hB ℱ hBa hind (α i) (hαa i) (hαc i) t.toNNReal
  let A : ι → ℝ → Ω → ℝ := fun i t => logVariation a (ell i) (α i) t.toNNReal
  let J : ι → ℝ → Ω → ℝ := fun i => candidate B hB ℱ hBa hind (α i) (hαa i) (hαc i) a (ell i)
  have hAa i := adaptedTimePrimitive_stronglyAdapted ℱ (logDrift a (ell i) (α i))
    (logDrift_adapted ℱ (α i) (hαa i) a (ell i))
  have hAc i := (adaptedTimePrimitive_spec P _ (logDrift_continuous (α i) (hαc i) a (ell i))).2
  have hMa i := logMartingale_adapted B hB ℱ hBa hind (α i) (hαa i) (hαc i)
  have hMc i := logMartingale_continuous B hB ℱ hBa hind (α i) (hαa i) (hαc i)
  apply uniform_jacobian_moments_of_log_formula J M (fun _ t _ => t) A (a + 3 / 2)
  · intro i t
    exact ((Real.continuous_exp.comp_stronglyMeasurable
      ((hAa i t.toNNReal).add (hMa i t.toNNReal))).mono (ℱ.le t.toNNReal)).measurable
  · intro i
    filter_upwards [hAc i, hMc i] with ω haω hmω
    exact (Real.continuous_exp.comp ((haω.comp continuous_real_toNNReal).add
      (hmω.comp continuous_real_toNNReal))).continuousOn
  · exact fun i => Eventually.of_forall fun ω t _ => Real.exp_pos _
  · intro i t
    exact ((hMa i t.toNNReal).mono (ℱ.le t.toNNReal)).measurable
  · intro i
    exact (hMc i).mono fun _ h => (h.comp continuous_real_toNNReal).continuousOn
  · exact fun _ => Eventually.of_forall fun _ => monotone_id.monotoneOn _
  · exact fun _ => Eventually.of_forall fun _ => rfl
  · exact fun i => logMartingale_exponentialInput B hB ℱ hBa hind hcross hjoint (α i) (hαa i) (hαc i)
  · intro i
    have hb := adaptedTimePrimitive_bound P (logDrift a (ell i) (α i))
      (logDrift_continuous (α i) (hαc i) a (ell i))
      ⟨a + 3 / 2, by linarith⟩
      (Eventually.of_forall fun ω t => logDrift_bound a (ell i) ha (hell i) (α i) t ω)
    filter_upwards [hb] with ω hω
    intro t ht
    exact (hω t.toNNReal).trans (by
      change (a + 3 / 2) * (t.toNNReal : ℝ) ≤ a + 3 / 2
      rw [Real.coe_toNNReal t ht.1]
      nlinarith [ht.2])
  · exact fun i => Eventually.of_forall fun ω t _ => Real.log_exp _

/-- Direct specialization to the coordinate encoding returned by
`SineBetaPhaseFinite.exists_augmented_phase`. No identification with the
parameter derivative is asserted by this candidate construction. -/
theorem uniform_augmentedCandidate_jacobian_moments
    {ι : Type*} (a : ℝ) (ha : 0 ≤ a) (ell : ι → ℝ) (hell : ∀ i, |ell i| ≤ 1)
    (X : ι → ℝ≥0 → Ω → Fin 2 → ℝ) (hXa : ∀ i, StronglyAdapted ℱ (X i))
    (hXc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => X i t ω)) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun ω => unitIntervalJacobianBound
        (augmentedCandidate B hB ℱ hBa hind (X i) (hXa i) (hXc i) a (ell i)) ω ^ m) P ∧
      (∫ ω, unitIntervalJacobianBound
        (augmentedCandidate B hB ℱ hBa hind (X i) (hXa i) (hXc i) a (ell i)) ω ^ m ∂P) ≤ C :=
  uniform_candidate_jacobian_moments B hB ℱ hBa hind hcross hjoint a ha ell hell
    (fun i t ω => X i t ω 0)
    (fun i t => (continuous_apply 0).comp_stronglyMeasurable (hXa i t))
    (fun i => (hXc i).mono fun _ hc => (continuous_apply 0).comp hc)

end SineBetaBKT.PhaseJacobian

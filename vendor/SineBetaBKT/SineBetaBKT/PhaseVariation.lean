module

public import SineBetaBKT.PhaseCanonicalOccupation
public import SineBetaBKT.PhaseJacobian
public import SineBetaBKT.FlowReciprocalJets

/-! Terminal reciprocal moments from actual occupation and candidate-Jacobian
estimates, conditional only on the explicit source variation formula and
measurability of the proposed terminal derivative. No flow differentiation
is claimed. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SineBetaBKT
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal SineBetaPhaseFinite PhaseJacobian
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory

lemma jacobian_value_le_bound {J : ℝ → ℝ} (hc : ContinuousOn J (Icc 0 1))
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < J t) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    max (J t) (J t)⁻¹ ≤ unitIntervalJacobianBound (fun t (_ : Unit) => J t) () := by
  have hh := hc.sup (hc.inv₀ fun s hs => ne_of_gt (hp s hs))
  exact (le_csSup (isCompact_Icc.image_of_continuousOn hh).bddAbove ⟨t, ht, rfl⟩).trans
    (le_max_right 0 _)

/-- Compact Jacobian bounds turn the source variation formula into the exact
occupation comparison consumed by the inverse-moment theorem. -/
theorem terminal_bound_of_shifted_variation
    {α J : ℝ → ℝ} {L : ℝ}
    (hα : ContinuousOn α (Icc (-1 : ℝ) 0))
    (hJ : ContinuousOn J (Icc (0 : ℝ) 1))
    (hp : ∀ t ∈ Icc (0 : ℝ) 1, 0 < J t)
    (hL : L = -J 1 * ∫ u in (-1 : ℝ)..0, (1 - Real.cos (α u)) / J (u + 1)) :
    pathOccupation α / (unitIntervalJacobianBound (fun t (_ : Unit) => J t) ()) ^ 2 ≤ |L| := by
  let K := unitIntervalJacobianBound (fun t (_ : Unit) => J t) ()
  have hK1 : 1 ≤ K := (unitIntervalJacobianBound_eq_sup_and_one_le hJ hp).2
  have hshift (u : ℝ) (hu : u ∈ Icc (-1 : ℝ) 0) : u + 1 ∈ Icc (0 : ℝ) 1 := by
    constructor <;> linarith [hu.1, hu.2]
  have hJs : ContinuousOn (fun u => J (u + 1)) (Icc (-1 : ℝ) 0) :=
    hJ.comp (continuous_id.add continuous_const).continuousOn hshift
  have hb := terminal_derivative_bound_of_variation hα hJs (fun u hu => hp _ (hshift u hu))
    (show 0 < K by linarith) (fun u hu => (le_max_left _ _).trans (jacobian_value_le_bound hJ hp (hshift u hu)))
    ((le_max_right _ _).trans (jacobian_value_le_bound hJ hp (show (0 + 1 : ℝ) ∈ Icc 0 1 by norm_num)))
    (by simpa using hL)
  exact hb.trans (neg_le_abs L)

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)

include hcross hjoint in
/-- Actual occupation small-ball and actual positive candidate moments imply
uniform terminal reciprocal moments under the displayed source variation
formula. Measurability of L is precisely an explicit remaining input. -/
theorem uniform_terminal_reciprocal_moments_of_variation
    (a : ℝ) (ha : 0 ≤ a) (ell : ι → ℝ) (hell : ∀ i, |ell i| ≤ 1)
    (X : ι → ℝ≥0 → Ω → State) (hXa : ∀ i, StronglyAdapted ℱ (X i))
    (hXc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => X i t ω))
    {c ε0 : ℝ} (hc : 0 < c) (hε0 : 0 < ε0)
    (hsmall : HasUniformOccupationSmallBall P (fun i => phaseOccupationVariable (X i)) c ε0)
    (L : ι → Ω → ℝ) (hLm : ∀ i, Measurable (L i))
    (hvariation : ∀ i, ∀ᵐ ω ∂P,
      L i ω = -(augmentedCandidate B hB ℱ hBa hind (X i) (hXa i) (hXc i) a (ell i) 1 ω) *
        ∫ u in (-1 : ℝ)..0, (1 - Real.cos (sourcePhasePath (X i) ω u)) /
          augmentedCandidate B hB ℱ hBa hind (X i) (hXa i) (hXc i) a (ell i) (u + 1) ω) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun ω => ((|L i ω|)⁻¹) ^ m) P ∧
      (∫ ω, ((|L i ω|)⁻¹) ^ m ∂P) ≤ C := by
  let J := fun i => augmentedCandidate B hB ℱ hBa hind (X i) (hXa i) (hXc i) a (ell i)
  have hJc i : ∀ᵐ ω ∂P, Continuous (fun t => J i t ω) :=
    candidate_continuous B hB ℱ hBa hind _ _ _ a (ell i)
  have hJp i t ω : 0 < J i t ω := Real.exp_pos _
  have hJ1 i : ∀ᵐ ω ∂P, 1 ≤ unitIntervalJacobianBound (J i) ω :=
    candidate_jacobianBound_one_le B hB ℱ hBa hind _ _ _ a (ell i)
  apply uniform_terminal_inverse_moments_of_smallBall hc hε0
    (fun i => measurable_phaseOccupationVariable ℱ (hXa i))
    (fun _ _ => le_max_left 0 _) hLm hsmall
    (fun i => (hJ1 i).mono fun _ h => zero_lt_one.trans_le h) ?_
    (uniform_augmentedCandidate_jacobian_moments B hB ℱ hBa hind hcross hjoint a ha ell hell X hXa hXc)
  intro i
  filter_upwards [hXc i, hJc i, phaseCompensator_occupation (X i) (hXc i), hvariation i] with ω hx hj hq hv
  have hα : ContinuousOn (sourcePhasePath (X i) ω) (Icc (-1 : ℝ) 0) :=
    ((continuous_apply 0).comp (hx.comp (continuous_real_toNNReal.comp
      (continuous_id.add continuous_const)))).continuousOn
  have hb := terminal_bound_of_shifted_variation hα hj.continuousOn (fun t _ => hJp i t ω) hv
  have he : phaseOccupationVariable (X i) ω = pathOccupation (sourcePhasePath (X i) ω) := by
    unfold phaseOccupationVariable
    rw [hq.1]
    simp only [mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      max_eq_right (pathOccupation_nonneg _)]
  simpa only [he, unitIntervalJacobianBound, unitIntervalSup] using hb

include hcross hjoint in
/-- The source terminal reciprocal-moment estimate for actual canonical
finite phase solutions, with their checked occupation small-ball estimate.
Only the variation formula and measurability of L remain explicit. -/
theorem uniform_terminal_reciprocal_moments_of_canonical_phase
    (a : ℝ) (ha : 0 < a) (x θ ell : ι → ℝ)
    (hx : ∀ i, 1 ≤ x i) (hell : ∀ i, |ell i| ≤ 1)
    (X : ι → ℝ≥0 → Ω → State) (hXa : ∀ i, StronglyAdapted ℱ (X i))
    (hXc : ∀ i, ∀ᵐ ω ∂P, Continuous (fun t => X i t ω))
    (heq : ∀ i, ∀ᵐ ω ∂P, ∀ T : ℝ≥0, T ≤ 1 →
      X i T ω 0 - θ i -
        (∫ r in Ioc (0 : ℝ) (T : ℝ),
          (a * x i / 2 * Real.exp (a * (r - 1) / 2) -
            a * Real.sin (X i r.toNNReal ω 0) +
            ell i * (Real.cos (X i r.toNNReal ω 0) - 1))) =
        phaseIto B hB ℱ hBa hind (X i) (hXa i) (hXc i) 0 0 T ω +
        phaseIto B hB ℱ hBa hind (X i) (hXa i) (hXc i) 0 1 T ω)
    (L : ι → Ω → ℝ) (hLm : ∀ i, Measurable (L i))
    (hvariation : ∀ i, ∀ᵐ ω ∂P,
      L i ω = -(augmentedCandidate B hB ℱ hBa hind (X i) (hXa i) (hXc i) a (ell i) 1 ω) *
        ∫ u in (-1 : ℝ)..0, (1 - Real.cos (sourcePhasePath (X i) ω u)) /
          augmentedCandidate B hB ℱ hBa hind (X i) (hXa i) (hXc i) a (ell i) (u + 1) ω) :
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ i,
      Integrable (fun ω => ((|L i ω|)⁻¹) ^ m) P ∧
      (∫ ω, ((|L i ω|)⁻¹) ^ m ∂P) ≤ C := by
  obtain ⟨d, ε0, hd, hε0, hsmall⟩ := exists_canonical_phaseOccupation_smallBall
    B hB ℱ hBa hind hcross hjoint ha x θ ell hx hell X hXa hXc heq
  exact uniform_terminal_reciprocal_moments_of_variation B hB ℱ hBa hind hcross hjoint
    a ha.le ell hell X hXa hXc (div_pos (sq_pos_of_pos hd) (by norm_num)) hε0 hsmall L hLm hvariation

end SineBetaBKT

import ExchangeableArrays.SectionFourSecondMoments
import JointMoments.PrincipalSecondMoment
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! The second moments at the endpoint of Corollary 1.12. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace ExchangeableArrays
noncomputable section

/-- The principal-value second moment in the conventions of Section 4. -/
theorem proposal_integral_q_one_sq (s : ℝ) (hs : 0 ≤ s) (h : 1/2 < s) :
    Integrable (fun C => Proposal.q 1 C ^ 2) (Proposal.pointLaw s hs).toMeasure ∧
      (∫ C, Proposal.q 1 C ^ 2 ∂(Proposal.pointLaw s hs).toMeasure) =
        1 / (4*s^2-1) := by
  have hp : -(1/2 : ℝ) < s := by linarith
  exact JointMoments.principalSecondMoment_eq s h _
    (JointMoments.huaPickrellConfiguration_isPointLaw s hp)

private theorem proposal_limitPhi_eq_charFun (s : ℝ) (hs : 0 ≤ s) :
    Proposal.limitPhi s hs = fun t =>
      charFun (DistinguishedPainleve.xLaw s (by linarith)).toMeasure (-t) := by
  funext t
  rw [proposal_limitPhi_eq_distinguishedPhi]
  dsimp only
  rw [DistinguishedPainleve.phi_eq_charFun]
  congr 1
  ring

private theorem deriv_proposal_limitPhi_zero (s : ℝ) (hs : 0 ≤ s) :
    deriv (Proposal.limitPhi s hs) 0 = 0 := by
  let f := Proposal.limitPhi s hs
  have he : Function.Even f := by
    intro t
    change Proposal.limitPhi s hs (-t) = Proposal.limitPhi s hs t
    rw [proposal_limitPhi_eq_distinguishedPhi]
    dsimp only
    rw [show -2 * (-t) = -(-2*t) by ring, DistinguishedPainleve.phi_even]
  have hd := iteratedDeriv_comp_neg 1 f (0 : ℝ)
  rw [funext he] at hd
  simp only [iteratedDeriv_one, neg_zero, pow_one, neg_one_smul] at hd
  change deriv f 0 = 0
  exact neg_eq_self.mp hd.symm

private theorem iteratedDeriv_two_proposal_limitPhi_zero
    (s : ℝ) (hs : 0 ≤ s) (h : 1/2 < s) :
    iteratedDeriv 2 (Proposal.limitPhi s hs) 0 =
      -((∫ C, Proposal.q 1 C ^ 2 ∂(Proposal.pointLaw s hs).toMeasure : ℝ) : ℂ) := by
  have hp : -(1/2 : ℝ) < s := by linarith
  let μ := (DistinguishedPainleve.xLaw s hp).toMeasure
  have hi := DistinguishedPainleve.integrable_xLaw_abs_pow s hp 2 (by norm_num; linarith)
  have hLp : MemLp (id : ℝ → ℝ) (2 : ℕ) μ := by
    apply (integrable_norm_rpow_iff measurable_id.aestronglyMeasurable (by norm_num) (by simp)).mp
    simpa only [id_eq, Real.norm_eq_abs, ENNReal.toReal_natCast, Real.rpow_natCast] using hi
  have hInt : (∫ x : ℝ, x^2 ∂μ) =
      ∫ C, Proposal.q 1 C ^ 2 ∂(Proposal.pointLaw s hs).toMeasure := by
    rw [show μ = (JointMoments.huaPickrellConfiguration s hp).toMeasure.map
      JointMoments.Configuration.principalValue from ProbabilityMeasure.toMeasure_map _]
    exact integral_map JointMoments.Configuration.measurable_principalValue.aemeasurable
      (by fun_prop : AEStronglyMeasurable (fun x : ℝ => x ^ 2)
        ((JointMoments.huaPickrellConfiguration s hp).toMeasure.map
          JointMoments.Configuration.principalValue))
  rw [proposal_limitPhi_eq_charFun]
  change iteratedDeriv 2 (fun t : ℝ => charFun μ (-t)) 0 = _
  rw [iteratedDeriv_comp_neg, neg_zero, iteratedDeriv_charFun_zero hLp,
    Complex.I_sq, hInt]
  norm_num

/-- The first Fourier representation has limit twice the parameter times the
principal-value second moment. -/
theorem tendsto_q_two_differential_expression_zero (s : ℝ) (hs : 0 ≤ s) (h : 1/2 < s) :
    Tendsto (fun t : ℝ => -(2*(s : ℂ))/(t : ℂ) * deriv (Proposal.limitPhi s hs) t)
      (𝓝[>] (0 : ℝ))
      (𝓝 ((2*s * (∫ C, Proposal.q 1 C ^ 2 ∂(Proposal.pointLaw s hs).toMeasure) : ℝ) : ℂ)) := by
  have hp : -(1/2 : ℝ) < s := by linarith
  let f := Proposal.limitPhi s hs
  let m := ∫ C, Proposal.q 1 C ^ 2 ∂(Proposal.pointLaw s hs).toMeasure
  have hf : ContDiff ℝ 2 f := by
    change ContDiff ℝ 2 (Proposal.limitPhi s hs)
    rw [proposal_limitPhi_eq_distinguishedPhi]
    exact (DistinguishedPainleve.contDiff_phi_of_moment s hp 2 (by decide)
      (by norm_num; linarith)).comp (by fun_prop)
  have hD : DifferentiableAt ℝ (deriv f) 0 :=
    (hf.deriv' (n := 1)).differentiable (by norm_num) _
  have hu : deriv (deriv f) 0 = -(m : ℂ) := by
    rw [← iteratedDeriv_one (f := f), ← iteratedDeriv_succ]
    exact iteratedDeriv_two_proposal_limitPhi_zero s hs h
  have hd := hD.hasDerivAt
  rw [hu] at hd
  have hSlope := hd.tendsto_slope_zero_right
  change Tendsto (fun t : ℝ => t⁻¹ • (deriv f (0+t) - deriv f 0)) (𝓝[>] (0 : ℝ)) (𝓝 (-(m : ℂ)))
    at hSlope
  simp only [zero_add, show deriv f 0 = 0 from deriv_proposal_limitPhi_zero s hs, sub_zero,
    RCLike.real_smul_eq_coe_mul (K := ℂ)] at hSlope
  have hScaled := hSlope.const_mul (-(2*(s : ℂ)))
  change Tendsto (fun t : ℝ => -(2*(s : ℂ)) / (t : ℂ) * deriv f t)
    (𝓝[>] (0 : ℝ)) (𝓝 ((2*s*m : ℝ) : ℂ))
  have hEq : -(2*(s : ℂ)) * -(m : ℂ) = ((2*s*m : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hEq] at hScaled
  refine hScaled.congr' (Eventually.of_forall fun t => ?_)
  change -(2*(s : ℂ)) * (((t⁻¹ : ℝ) : ℂ) * deriv f t) =
    -(2*(s : ℂ)) / (t : ℂ) * deriv f t
  rw [Complex.ofReal_inv, div_eq_mul_inv, mul_assoc]

/-- The first right endpoint in Corollary 1.12 evaluated as a real moment. -/
theorem proposal_integral_q_two (s : ℝ) (hs : 0 ≤ s) (h : 1/2 < s) :
    Integrable (fun C => Proposal.q 2 C) (Proposal.pointLaw s hs).toMeasure ∧
      (∫ C, Proposal.q 2 C ∂(Proposal.pointLaw s hs).toMeasure) =
        2*s * (∫ C, Proposal.q 1 C ^ 2 ∂(Proposal.pointLaw s hs).toMeasure) ∧
      (∫ C, Proposal.q 2 C ∂(Proposal.pointLaw s hs).toMeasure) =
        2*s / (4*s^2-1) := by
  have hPos : 0 < Proposal.totalMultiplicity (fun _ : Fin 1 => 1) := by
    simp [Proposal.totalMultiplicity]
  have hW : (Proposal.weightedDegree (fun _ : Fin 1 => 1) : ℝ) < 2*s+1 := by
    norm_num [Proposal.weightedDegree, Proposal.order]
    linarith
  have hI := (tendsto_proposal_shiftedFiniteMoment_div_power
    (fun _ : Fin 1 => 1) hPos s hs hW 0).1.re
  have hI' : Integrable (fun C => Proposal.q 2 C) (Proposal.pointLaw s hs).toMeasure := by
    simpa [Proposal.limitObservable, Proposal.order, Proposal.fourierPhase] using hI
  have hEq := tendsto_nhds_unique (limitingSecondPowerFourier_representsFromRight s hs h).2
    (tendsto_q_two_differential_expression_zero s hs h)
  have hZero : limitingSecondPowerFourier s hs 1 0 =
      ((∫ C, Proposal.q 2 C ∂(Proposal.pointLaw s hs).toMeasure : ℝ) : ℂ) := by
    simp only [limitingSecondPowerFourier, Proposal.fourierPhase, Complex.ofReal_zero,
      mul_zero, zero_mul, Complex.exp_zero, pow_one, one_mul]
    exact integral_complex_ofReal
  rw [hZero] at hEq
  have hReal := Complex.ofReal_injective hEq
  refine ⟨hI', hReal, ?_⟩
  rw [hReal, (proposal_integral_q_one_sq s hs h).2, mul_one_div]

end
end ExchangeableArrays

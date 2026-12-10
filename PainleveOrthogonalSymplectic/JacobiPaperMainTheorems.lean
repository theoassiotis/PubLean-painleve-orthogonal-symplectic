import PainleveOrthogonalSymplectic.JacobiPhysicalPointwiseCauchy
import PainleveOrthogonalSymplectic.RHModelSigmaAnalytic
import PainleveOrthogonalSymplectic.RHSigmaIdentification
import PainleveOrthogonalSymplectic.RHModelSigmaLeadingPositive
import PainleveOrthogonalSymplectic.RHMatchingCircleGradedExpansion
import PainleveOrthogonalSymplectic.RHMatchingGradedCircleCoefficient

/-! The checked main statements for the same actual RHP 2.1 coefficient. -/

open Set
open scoped Topology

noncomputable section
namespace PainleveOrthogonalSymplectic

/-- The real scalar specified in (10), extended by zero outside the
admissible shape range. Its positive-time values are unique. -/
def rhModelSigma (a : ℝ) : ℝ → ℝ :=
  if ha : -1 < a then (exists_analyticModelSigma ha).choose else 0

theorem isModelSigma_rhModelSigma {a : ℝ} (ha : -1 < a) : IsModelSigma a (rhModelSigma a) := by
  rw [rhModelSigma,dite_eq_left ha]
  exact (exists_analyticModelSigma ha).choose_spec.1


 
theorem proposition1_8 : Proposition1_8 rhModelSigma :=
  proposition1_8_of_physical_pointwise_cauchy jacobiPhysicalPointwiseCauchyRepresentation
    (fun _ ha => isModelSigma_rhModelSigma ha)

/-- Both group limits through the Section 6 moment integral. This uses
the actual differentiated RH bounds and the Section 5 hard-edge limit. -/
theorem group_theorem1_3 : USpTheorem1_3 ∧ SOTheorem1_3 := by
  apply group_theorem1_3_of_proposition1_8 proposition1_8
  · exact fun _ ha => ((isModelSigma_rhModelSigma ha).analyticOnNhd ha).contDiffOn_of_completeSpace
  · exact fun _ ha => (isModelSigma_rhModelSigma ha).tendsto_zero ha
  · intro a ha j
    obtain ⟨δ,hδ,hδ₁,hBound⟩ := (isModelSigma_rhModelSigma ha).exists_iteratedDeriv_deriv_rho_bound ha
    obtain ⟨K,hK,hJet⟩ := hBound j
    refine ⟨δ/2,⟨half_pos hδ,by linarith⟩,K,hK.le,fun x hx => ?_⟩
    exact hJet x ⟨hx.1,hx.2.trans (half_le_self hδ.le)⟩

/-- The paper's model scalar gives the Painlevé moment formula on the
full admissible range of complex exponents. -/
theorem theorem1_5For_rhModelSigma : Theorem1_5For rhModelSigma :=
  theorem1_5For_of_model_proposition1_8 (fun _ ha => isModelSigma_rhModelSigma ha)
    (fun _ ha => (isModelSigma_rhModelSigma ha).analyticOnNhd ha) proposition1_8

theorem theorem1_5 : Theorem1_5 := ⟨rhModelSigma,theorem1_5For_rhModelSigma⟩

/-- Proposition 1.9 for the actual RHP 2.1 scalar. The symbol expansion,
clockwise Neumann polynomial, and scalar projection implement
(56), (55), and (53) in Section 3.5. -/
theorem proposition1_9_of_modelSigma {σ : ℝ → ℝ → ℝ}
    (hσ : ∀ a : ℝ, -1 < a → IsModelSigma a (σ a)) : Proposition1_9 σ := by
  intro a ha
  let : Fact (0 < (2 * Real.pi : ℝ)) := ⟨Real.two_pi_pos⟩
  obtain ⟨A,hA,hdet,hAMatch⟩ := exists_besselThetaModel_eq_rhLocalTheta ha
  let R : ℝ := 1/2
  have hR : 0 < R := by norm_num [R]
  have hR₁ : R < 1 := by norm_num [R]
  obtain ⟨Δ,hRep⟩ := exists_matrixCircleMatchingDefectFamily (T := 2 * Real.pi) ha hR hR₁ hA
  obtain ⟨c,hc,hΔ⟩ := exists_actualMatchingJump_graded ha hR hR₁ hA hdet Δ hRep
  obtain ⟨b,hb,hPoly⟩ := exists_matrixCircleTruncatedTimeCoefficient_graded R hΔ hc
    (fun x hx => sigmaExpansionVariable_radius_le_one ha hx.1 (hx.2.trans (by norm_num)))
  obtain ⟨ε,hε,c,d,hBound⟩ := exists_sigmaExpansion_of_graded_matching_polynomial
    ha hR hR₁ (by norm_num : (1/2:ℝ) ∈ Ioo 0 1) hA hdet hAMatch Δ hRep (hσ a ha) b hb
    (fun M => by simpa only [matchingGradedPolynomial_eq_sum] using hPoly M)
  exact ⟨ε,c,d,hε,hBound⟩

theorem proposition1_9 : Proposition1_9 rhModelSigma :=
  proposition1_9_of_modelSigma (fun _ ha => isModelSigma_rhModelSigma ha)

/-- The explicit leading small-time expansion in every admissible shape
regime, for the same scalar as Proposition 1.8 and Theorem 1.5. -/
theorem proposition1_10 : Proposition1_10 rhModelSigma :=
  proposition1_10_of_modelSigma (fun _ ha => isModelSigma_rhModelSigma ha)



 
theorem mainStatements_iff_proposition1_9 : MainStatements ↔ Proposition1_9 rhModelSigma := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,σ,hT,_,h9,_⟩ a ha
    have hEq := (hT.2 a ha).1.eqOn (isModelSigma_rhModelSigma ha)
    obtain ⟨δ,c,d,hδ,hBound⟩ := h9 a ha
    refine ⟨δ,c,d,hδ,fun m => ?_⟩
    obtain ⟨K,hK,hKBound⟩ := hBound m
    refine ⟨K,hK,fun x hx => ?_⟩
    rw [← hEq (show x ∈ Ioi 0 from hx.1)]
    exact hKBound x hx
  · intro h9
    exact ⟨SymplecticOrthogonal.bessel_lawExists,SymplecticOrthogonal.bessel_orderedLaw,
      usp_lemma1_6,so_lemma1_6,group_theorem1_3.1,group_theorem1_3.2,proposition1_11,
      rhModelSigma,theorem1_5For_rhModelSigma,proposition1_8,h9,proposition1_10⟩


 
theorem mainStatements : MainStatements :=
  mainStatements_iff_proposition1_9.mpr proposition1_9

end PainleveOrthogonalSymplectic

import SymplecticOrthogonal.JacobiHankelPaperProof
import SymplecticOrthogonal.PolynomialDerivativeMoments
import Batteries.Tactic.OpenPrivate

/-! The combined positive-time differential expression for the constant in
Corollary 1.12, along the paper's shifted-Hankel and Newton proof. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

open private padLaplaceCoefficients laplaceRepresentation_pad laplaceRepresentation_finsetSum
  from SymplecticOrthogonal.BesselElementaryLaplace

namespace SymplecticOrthogonal

noncomputable section

private def assignmentMarks {s m : ℕ} (j : Fin s → Fin (m+1)) (q : Fin m) : ℕ :=
  (Finset.univ.filter fun i => j i = q.succ).card

private theorem assignmentMarks_total_le {s m : ℕ} (j : Fin s → Fin (m+1)) :
    (∑ q, assignmentMarks j q) ≤ s := by
  have h : (∑ q : Fin (m+1), (Finset.univ.filter fun i => j i = q).card) = s := by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp
  rw [Fin.sum_univ_succ] at h
  exact (Nat.le_add_left _ _).trans_eq h

private theorem assignmentMarks_weight_le {s m : ℕ} (j : Fin s → Fin (m+1)) :
    elementaryWeight (assignmentMarks j) ≤ s*m := by
  unfold elementaryWeight
  calc
    _ ≤ ∑ q, m * assignmentMarks j q := by
      exact Finset.sum_le_sum fun q _ => Nat.mul_le_mul_right _ (Nat.succ_le_of_lt q.isLt)
    _ = m * ∑ q, assignmentMarks j q := (Finset.mul_sum _ _ _).symm
    _ ≤ m*s := Nat.mul_le_mul_left _ (assignmentMarks_total_le j)
    _ = _ := Nat.mul_comm _ _

private theorem assignmentMarks_elementary {s m : ℕ} (j : Fin s → Fin (m+1))
    (ω : InverseWishart.Omega) :
    besselElementaryMoment (assignmentMarks j) ω = ∏ i, besselElementary (j i).val ω := by
  have h := Finset.prod_fiberwise' (Finset.univ : Finset (Fin s)) j
    (fun q => besselElementary q.val ω)
  simp only [Finset.prod_const] at h
  rw [Fin.prod_univ_succ] at h
  simpa only [assignmentMarks, Fin.val_zero, besselElementary_zero, one_pow, one_mul,
    Fin.val_succ, besselElementaryMoment] using h

private def raiseTimeDenominator {d W : ℕ} (A : Fin (d+1) → Polynomial (Polynomial ℝ))
    (j : Fin (W+1)) : Polynomial (Polynomial ℝ) :=
  Polynomial.X ^ (W-1-(d-1)) * padLaplaceCoefficients A j

private theorem laplaceRepresentation_raiseTimeDenominator {d W : ℕ} (hd : d ≤ W)
    (A : Fin (d+1) → Polynomial (Polynomial ℝ)) (a : ℝ) (F : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    laplaceRepresentation W W (fun j => (raiseTimeDenominator A j).map (Polynomial.evalRingHom a))
        F t =
      laplaceRepresentation d d (fun j => (A j).map (Polynomial.evalRingHom a)) F t := by
  rw [← laplaceRepresentation_pad hd]
  unfold laplaceRepresentation raiseTimeDenominator
  simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, mul_assoc]
  have hpow : t^(W-1) = t^(W-1-(d-1)) * t^(d-1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [← Finset.mul_sum, hpow]
  field_simp

private def derivativeAssignmentCoefficient (k : ℕ) (q : Fin (k/2+1)) : ℝ :=
  (k.factorial:ℝ) / (4^q.val * ((k-2*q.val).factorial:ℝ))

private theorem derivativeLimit_pow_eq_assignments (s k : ℕ) (ω : InverseWishart.Omega) :
    derivativeLimit k ω ^ s =
      ∑ j : Fin s → Fin (k/2+1), (∏ i, derivativeAssignmentCoefficient k (j i)) *
        besselElementaryMoment (assignmentMarks j) ω := by
  have h : (∑ q : Fin (k/2+1), derivativeAssignmentCoefficient k q * besselElementary q.val ω) =
      derivativeLimit k ω := by
    unfold derivativeLimit derivativeAssignmentCoefficient
    exact Fin.sum_univ_eq_sum_range
      (fun j => (k.factorial:ℝ) / (4^j * ((k-2*j).factorial:ℝ)) * besselElementary j ω) _
  rw [← h]
  calc
    _ = ∏ _ : Fin s, ∑ q : Fin (k/2+1), derivativeAssignmentCoefficient k q *
        besselElementary q.val ω := by simp
    _ = ∑ j : Fin s → Fin (k/2+1), ∏ i, derivativeAssignmentCoefficient k (j i) *
        besselElementary (j i).val ω := Fintype.prod_sum _
    _ = _ := by
      simp only [Finset.prod_mul_distrib, assignmentMarks_elementary]

/-- The combined Laplace differential expression of Corollary 1.12 agrees
with the damped polynomial-derivative moment at positive time. Its right
limit is the undamped joint constant, including both group shape ranges. -/
theorem polynomialDerivativeConstant_laplaceRepresentation (s k : ℕ) :
    let W := s*(k/2)
    ∃ A : Fin (W+1) → Polynomial (Polynomial ℝ),
      ∀ (a : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega),
        0 < a → (s:ℝ) < a+1 → IsBesselLaw a ν →
        let R := laplaceRepresentation W W (fun j => (A j).map (Polynomial.evalRingHom a))
          (besselLaplace ν)
        (∀ t : ℝ, 0 < t → R t =
          ∫ ω, Real.exp (-t * besselPowerSum 1 ω) * derivativeLimit k ω ^ s ∂ν.toMeasure) ∧
        Tendsto R (𝓝[>] 0) (𝓝 (polynomialDerivativeConstant s k ν)) := by
  classical
  let W := s*(k/2)
  let m := k/2
  let c (j : Fin s → Fin (m+1)) := ∏ i, derivativeAssignmentCoefficient k (j i)
  choose A hA using fun j : Fin s → Fin (m+1) =>
    elementaryLaplaceRepresentation_via_shiftedHankel m (assignmentMarks j)
  let C (i : Fin (W+1)) : Polynomial (Polynomial ℝ) :=
    ∑ j : Fin s → Fin (m+1), Polynomial.C (Polynomial.C (c j)) * raiseTimeDenominator (A j) i
  refine ⟨C, ?_⟩
  intro a ν ha hsa hν
  have hCounts (j : Fin s → Fin (m+1)) :
      (∑ q, (assignmentMarks j q : ℝ)) < a+1 := by
    have hle : (∑ q, (assignmentMarks j q : ℝ)) ≤ s := by
      exact_mod_cast assignmentMarks_total_le j
    exact hle.trans_lt hsa
  let R := laplaceRepresentation W W (fun i => (C i).map (Polynomial.evalRingHom a)) (besselLaplace ν)
  let M (j : Fin s → Fin (m+1)) (t : ℝ) :=
    ∫ ω, besselElementaryLaplaceIntegrand (assignmentMarks j) t ω ∂ν.toMeasure
  have hPos (t : ℝ) (ht : 0 < t) : R t = ∑ j, c j * M j t := by
    unfold R C
    rw [laplaceRepresentation_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [laplaceRepresentation_raiseTimeDenominator (assignmentMarks_weight_le j) _ _ _ ht]
    rw [(hA j a ν ha (hCounts j) hν).2.1 t ht]
  constructor
  · intro t ht
    change R t = _
    rw [hPos t ht]
    unfold M
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ (fun j _ =>
      ((hA j a ν ha (hCounts j) hν).1 t ht.le).const_mul (c j))]
    apply integral_congr_ae
    refine ae_of_all _ fun ω => ?_
    dsimp only
    rw [derivativeLimit_pow_eq_assignments, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [besselElementaryLaplaceIntegrand, c]
      ring
  · have hLim (j : Fin s → Fin (m+1)) :
        Tendsto (fun t => c j * laplaceRepresentation (elementaryWeight (assignmentMarks j))
          (elementaryWeight (assignmentMarks j))
          (fun i => (A j i).map (Polynomial.evalRingHom a)) (besselLaplace ν) t)
          (𝓝[>] 0) (𝓝 (c j * M j 0)) :=
      tendsto_const_nhds.mul (hA j a ν ha (hCounts j) hν).2.2
    have hValue : (∑ j, c j * M j 0) = polynomialDerivativeConstant s k ν := by
      simp only [c, M, polynomialDerivativeConstant, derivativeAssignmentCoefficient,
        besselElementaryLaplaceIntegrand, neg_zero, zero_mul, Real.exp_zero, one_mul,
        assignmentMarks_elementary]
      rfl
    rw [← hValue]
    refine (tendsto_finsetSum Finset.univ (fun j _ => hLim j)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht' : 0 < t := ht
    change (∑ j, _) = R t
    rw [hPos t ht']
    apply Finset.sum_congr rfl
    intro j _
    rw [(hA j a ν ha (hCounts j) hν).2.1 t ht']

end
end SymplecticOrthogonal

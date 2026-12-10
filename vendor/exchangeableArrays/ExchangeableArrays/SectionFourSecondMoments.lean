import ExchangeableArrays.FinitePolynomialContinuation
import ExchangeableArrays.HankelMixedRecurrence
import ExchangeableArrays.HankelPolynomialInductionOnes
import ExchangeableArrays.HankelPolynomialOrders
import ExchangeableArrays.LargeRankFourierPassage

/-! The first two explicit second-power Fourier formulas following (72).
The integer calculation uses the order-two and order-three recurrences,
and the strict moment half-plane follows from the same Carlson theorem
as the general mixed formula. -/

open Filter Finset MeasureTheory
open scoped BigOperators Topology

noncomputable section
namespace ExchangeableArrays

def secondPowerOrders (r : ℕ) : Fin 1 → ℕ := fun _ => r

@[simp] private theorem secondPowerOrders_weight (r : ℕ) :
    Proposal.weightedDegree (secondPowerOrders r) = 2*r := by
  simp [Proposal.weightedDegree, Proposal.order, secondPowerOrders]

@[simp] private theorem secondPowerOrders_maxDeriv (r : ℕ) :
    Proposal.maxDeriv (secondPowerOrders r) = r := by
  simp [Proposal.maxDeriv, Proposal.order, secondPowerOrders]

@[simp] private theorem secondPowerOrders_multiplicity (r : ℕ) :
    Proposal.totalMultiplicity (secondPowerOrders r) = r := by
  simp [Proposal.totalMultiplicity, secondPowerOrders]

private theorem vandermonde_integer_secondOrder (N S : ℕ) (hN : 0 < N)
    (t : ℝ) (q : List ℕ) :
    let F (r : List ℕ) := integerLaguerreMixedFunctional N S r t
    2*(t : ℂ)*F (2 :: q) = (N : ℂ)*(S : ℂ)*F q +
      (-2*(N : ℂ)*(S : ℂ)+2*(t : ℂ))*F (1 :: q) +
      ∑ j : Fin q.length, (q[j.val] : ℂ) *
        (F ((q[j.val]+1) :: q.eraseIdx j.val) - F (q[j.val] :: q.eraseIdx j.val)) := by
  simpa only [integerLaguerreMixedFunctional, vandermondeHankelFunctional_apply,
    mul_comm (hankelVandermonde N ^ 2)] using
    vandermondeFunctional_secondOrder (S := S) hN (t : ℂ) q

private theorem vandermonde_integer_thirdOrder (N S : ℕ) (hN : 0 < N) (t : ℝ) :
    let F (r : List ℕ) := integerLaguerreMixedFunctional N S r t
    2*(t : ℂ)*F [3] = (N : ℂ)*((S : ℂ)-(N : ℂ))*F [1] +
      (-2*(N : ℂ)*(S : ℂ)+2*(t : ℂ))*F [2] + (N : ℂ)^2*F [1,1] := by
  have h := vandermondeFunctional_higherOrder (S := S) hN (t : ℂ) 1 (by decide) []
  have hI1 : Icc 1 1 = ({1} : Finset ℕ) := Icc_self _
  have hI0 : Icc 1 0 = (∅ : Finset ℕ) := by decide
  simpa only [hI1, hI0, Nat.reduceAdd, Nat.sub_zero, Nat.reduceSub, sum_singleton, sum_empty,
    sub_zero, add_zero, List.length_nil, Fin.sum_univ_zero,
    integerLaguerreMixedFunctional, vandermondeHankelFunctional_apply,
    mul_comm (hankelVandermonde N ^ 2)] using h

private theorem integerLaguerreMixedFunctional_one (N S : ℕ) (hN : 0 < N)
    (t : ℝ) :
    integerLaguerreMixedFunctional N S [1] t =
      (integerLaguerreMixedFunctional N S [] t - integerLaguerreMixedJet N S 1 t)/2 := by
  have h := integerLaguerreMixedFunctional_allOnes 1 N S hN t
  change _ = ∑ j : Fin 2, ((Nat.choose 1 j.val : ℂ) * (-1)^j.val / (2 : ℂ)^1) *
    integerLaguerreMixedJet N S j.val t at h
  rw [Fin.sum_univ_two] at h
  norm_num [integerLaguerreMixedJet] at h ⊢
  linear_combination h

private theorem integerLaguerreMixedFunctional_one_one (N S : ℕ) (hN : 0 < N)
    (t : ℝ) :
    integerLaguerreMixedFunctional N S [1,1] t =
      (integerLaguerreMixedFunctional N S [] t - 2*integerLaguerreMixedJet N S 1 t +
        integerLaguerreMixedJet N S 2 t)/4 := by
  have h := integerLaguerreMixedFunctional_allOnes 2 N S hN t
  change _ = ∑ j : Fin 3, ((Nat.choose 2 j.val : ℂ) * (-1)^j.val / (2 : ℂ)^2) *
    integerLaguerreMixedJet N S j.val t at h
  rw [Fin.sum_univ_three] at h
  norm_num [integerLaguerreMixedJet] at h ⊢
  linear_combination h

def shiftedSqCoeffZero (N : ℕ) (s z : ℂ) : ℂ :=
  1/4 - (N : ℂ)^2/(8*z^2) - (N : ℂ)*s/(4*z^2)

def shiftedSqCoeffOne (N : ℕ) (s z : ℂ) : ℂ :=
  -1/2 + (N : ℂ)*s/(2*z) + (N : ℂ)*s/(2*z^2) -
    3*(N : ℂ)^2*s^2/(4*z^3)

def shiftedSqCoeffTwo (N : ℕ) (s z : ℂ) : ℂ :=
  1/4 - (N : ℂ)*s/(2*z) + (N : ℂ)^2*(2*s^2+1)/(8*z^2)

private theorem integerLaguerreMixedFunctional_second (N S : ℕ) (hN : 0 < N)
    (t : ℝ) (ht : t ≠ 0) :
    integerLaguerreMixedFunctional N S [2] t =
      integerLaguerreMixedFunctional N S [] t / 2 +
        ((N : ℂ)*(S : ℂ)/(t : ℂ)-1)/2 * integerLaguerreMixedJet N S 1 t := by
  have h := vandermonde_integer_secondOrder N S hN t []
  simp only [List.length_nil, Fin.sum_univ_zero, add_zero] at h
  rw [integerLaguerreMixedFunctional_one N S hN t] at h
  have hz : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  field_simp [hz]
  linear_combination h

private theorem integerLaguerreMixedFunctional_second_sq (N S : ℕ) (hN : 0 < N)
    (t : ℝ) (ht : t ≠ 0) :
    integerLaguerreMixedFunctional N S [2,2] t =
      shiftedSqCoeffZero N (S : ℂ) (t : ℂ) * integerLaguerreMixedFunctional N S [] t +
      shiftedSqCoeffOne N (S : ℂ) (t : ℂ) * integerLaguerreMixedJet N S 1 t +
      shiftedSqCoeffTwo N (S : ℂ) (t : ℂ) * integerLaguerreMixedJet N S 2 t := by
  let z : ℂ := (t : ℂ)
  let F (q : List ℕ) := integerLaguerreMixedFunctional N S q t
  let G (j : ℕ) := integerLaguerreMixedJet N S j t
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have h2z : 2*z ≠ 0 := mul_ne_zero (by norm_num) hz
  have h1 : F [1] = (F [] - G 1)/2 := integerLaguerreMixedFunctional_one N S hN t
  have h11 : F [1,1] = (F [] - 2*G 1 + G 2)/4 := integerLaguerreMixedFunctional_one_one N S hN t
  have h2 : F [2] = F [] / 2 + ((N : ℂ)*(S : ℂ)/z-1)/2*G 1 :=
    integerLaguerreMixedFunctional_second N S hN t ht
  have h3 : F [3] = ((N : ℂ)*((S : ℂ)-(N : ℂ))*F [1] +
      (-2*(N : ℂ)*(S : ℂ)+2*z)*F [2]+(N : ℂ)^2*F [1,1])/(2*z) := by
    apply (eq_div_iff h2z).2
    have h := vandermonde_integer_thirdOrder N S hN t
    change 2*z*F [3] = _ at h
    linear_combination h
  have h21 : F [2,1] = ((N : ℂ)*(S : ℂ)*F [1] +
      (-2*(N : ℂ)*(S : ℂ)+2*z)*F [1,1] + (F [2]-F [1]))/(2*z) := by
    apply (eq_div_iff h2z).2
    have h := vandermonde_integer_secondOrder N S hN t [1]
    simp only [List.length_cons, List.length_nil, Fin.sum_univ_one, Fin.val_zero, List.getElem_cons_zero,
      List.eraseIdx_cons_zero, Nat.reduceAdd, Nat.cast_one, one_mul] at h
    change 2*z*F [2,1] = _ at h
    linear_combination h
  have h12 : F [1,2] = F [2,1] := by
    exact congrFun (integerLaguerreMixedFunctional_perm N S (List.Perm.swap 2 1 [])) t
  have h22 : F [2,2] = ((N : ℂ)*(S : ℂ)*F [2] +
      (-2*(N : ℂ)*(S : ℂ)+2*z)*F [1,2] + 2*(F [3]-F [2]))/(2*z) := by
    apply (eq_div_iff h2z).2
    have h := vandermonde_integer_secondOrder N S hN t [2]
    simp only [List.length_cons, List.length_nil, Fin.sum_univ_one, Fin.val_zero, List.getElem_cons_zero,
      List.eraseIdx_cons_zero, Nat.reduceAdd, Nat.cast_ofNat] at h
    change 2*z*F [2,2] = _ at h
    linear_combination h
  change F [2,2] = shiftedSqCoeffZero N (S : ℂ) z * F [] +
    shiftedSqCoeffOne N (S : ℂ) z * G 1 + shiftedSqCoeffTwo N (S : ℂ) z * G 2
  rw [h22, h12, h21, h3, h2, h11, h1]
  unfold shiftedSqCoeffZero shiftedSqCoeffOne shiftedSqCoeffTwo
  field_simp [hz]
  ring


private theorem shiftedSecondPower_integer (r N S : ℕ) (hN : 0 < N)
    (t : ℝ) (ht : 0 ≤ t) (hs : 2*r < 2*S+1) :
    Proposal.shiftedFiniteMoment (secondPowerOrders r) N (S : ℂ) t =
      integerLaguerreMixedMoment N S (List.replicate r 2) t := by
  have hDegree : shiftedWeightedDegree (secondPowerOrders r) = 2*r := by
    simp [shiftedWeightedDegree, secondPowerOrders]
  have hList : ((List.finRange 1).flatMap (fun j =>
      List.replicate (secondPowerOrders r j) (Proposal.order j))) = List.replicate r 2 := by
    simp [List.finRange_succ, Proposal.order, secondPowerOrders]
  have hW : shiftedWeightedDegree (secondPowerOrders r) < 2*S+1 := hDegree.symm ▸ hs
  rw [proposal_shiftedFiniteMoment_eq_hankelPolynomialFunctional _ N S hN t ht hW,
    integerLaguerreMixedMoment, integerLaguerreMixedFunctional_nil,
    integerLaguerreMixedFunctional, ← hList, hankelMarkedPolynomial_partitionOrders_list,
    mul_comm (hankelVandermonde N ^ 2)]
  rfl

private theorem normalized_integerLaguerreMixedJet (N S j : ℕ) (hN : 0 < N)
    (t : ℝ) (ht : 0 < t) :
    integerLaguerreMixedJet N S j t / integerLaguerreMixedFunctional N S [] 0 =
      iteratedDeriv j (Proposal.finitePhi N (S : ℂ)) t := by
  rw [iteratedDeriv_proposal_finitePhi_eq_hankelPolynomialFunctional N S hN j t ht,
    integerLaguerreMixedJet_eq N S j hN t, integerLaguerreMixedFunctional_nil, Complex.ofReal_zero]

private theorem shiftedSecondPowerMoment_integer_eq (N S : ℕ) (hN : 0 < N)
    (t : ℝ) (ht : 0 < t) (hs : 2 < 2*S+1) :
    Proposal.shiftedFiniteMoment (secondPowerOrders 1) N (S : ℂ) t =
      Proposal.finitePhi N (S : ℂ) t / 2 +
        ((N : ℂ)*(S : ℂ)/(t : ℂ)-1)/2 * deriv (Proposal.finitePhi N (S : ℂ)) t := by
  have h0 := normalized_integerLaguerreMixedJet N S 0 hN t ht
  have h1 := normalized_integerLaguerreMixedJet N S 1 hN t ht
  simp only [integerLaguerreMixedJet, iteratedDeriv_zero] at h0
  rw [iteratedDeriv_one] at h1
  rw [shiftedSecondPower_integer 1 N S hN t ht.le (by simpa using hs),
    integerLaguerreMixedMoment, List.replicate_succ, List.replicate_zero,
    integerLaguerreMixedFunctional_second N S hN t ht.ne', add_div, mul_div_assoc, h1, ← h0]
  rw [div_right_comm]

private theorem shiftedSecondPowerSqMoment_integer_eq (N S : ℕ) (hN : 0 < N)
    (t : ℝ) (ht : 0 < t) (hs : 4 < 2*S+1) :
    Proposal.shiftedFiniteMoment (secondPowerOrders 2) N (S : ℂ) t =
      shiftedSqCoeffZero N (S : ℂ) (t : ℂ) * Proposal.finitePhi N (S : ℂ) t +
      shiftedSqCoeffOne N (S : ℂ) (t : ℂ) * deriv (Proposal.finitePhi N (S : ℂ)) t +
      shiftedSqCoeffTwo N (S : ℂ) (t : ℂ) * iteratedDeriv 2 (Proposal.finitePhi N (S : ℂ)) t := by
  have h0 := normalized_integerLaguerreMixedJet N S 0 hN t ht
  have h1 := normalized_integerLaguerreMixedJet N S 1 hN t ht
  have h2 := normalized_integerLaguerreMixedJet N S 2 hN t ht
  simp only [integerLaguerreMixedJet, iteratedDeriv_zero] at h0
  rw [iteratedDeriv_one] at h1
  rw [shiftedSecondPower_integer 2 N S hN t ht.le (by simpa using hs),
    integerLaguerreMixedMoment, show List.replicate 2 2 = [2,2] by rfl,
    integerLaguerreMixedFunctional_second_sq N S hN t ht.ne']
  simp only [add_div, mul_div_assoc, h0, h1, h2]

open Polynomial in
theorem shiftedSecondPowerMoment_eq (N : ℕ) (hN : 0 < N) (s : ℂ)
    (hs : (1/2 : ℝ) < s.re) (t : ℝ) (ht : 0 < t) :
    Proposal.shiftedFiniteMoment (secondPowerOrders 1) N s t =
      Proposal.finitePhi N s t / 2 + ((N : ℂ)*s/(t : ℂ)-1)/2 * deriv (Proposal.finitePhi N s) t := by
  let z : ℂ := (t : ℂ)
  let P : Fin 2 → Polynomial ℂ := ![C (1/2), C (-1/2) + C ((N : ℂ)/(2*z))*X]
  have hp (b : ℂ) : (∑ j : Fin 2, (P j).eval b * iteratedDeriv j.val (Proposal.finitePhi N b) t) =
      Proposal.finitePhi N b t/2 + ((N : ℂ)*b/z-1)/2 * deriv (Proposal.finitePhi N b) t := by
    rw [Fin.sum_univ_two]
    simp [P, iteratedDeriv_one]
    ring
  rw [← hp s]
  apply proposal_shiftedFiniteMoment_eq_derivativePolynomial_of_integer
    (secondPowerOrders 1) N 1 hN t P (by simp) _ s (by norm_num; linarith)
  intro S hS
  rw [hp (S : ℂ), shiftedSecondPowerMoment_integer_eq N S hN t ht]
  have hS' : (2 : ℝ) < 2*(S : ℝ)+1 := by simp at hS; linarith
  exact_mod_cast hS'

open Polynomial in
theorem shiftedSecondPowerSqMoment_eq (N : ℕ) (hN : 0 < N) (s : ℂ)
    (hs : (3/2 : ℝ) < s.re) (t : ℝ) (ht : 0 < t) :
    Proposal.shiftedFiniteMoment (secondPowerOrders 2) N s t =
      shiftedSqCoeffZero N s (t : ℂ) * Proposal.finitePhi N s t +
      shiftedSqCoeffOne N s (t : ℂ) * deriv (Proposal.finitePhi N s) t +
      shiftedSqCoeffTwo N s (t : ℂ) * iteratedDeriv 2 (Proposal.finitePhi N s) t := by
  let z : ℂ := (t : ℂ)
  let n : ℂ := (N : ℂ)
  let P : Fin 3 → Polynomial ℂ :=
    ![C (1/4 - n^2/(8*z^2)) - C (n/(4*z^2))*X,
      C (-1/2) + C (n/(2*z) + n/(2*z^2))*X - C (3*n^2/(4*z^3))*X^2,
      C (1/4 + n^2/(8*z^2)) - C (n/(2*z))*X + C (n^2/(4*z^2))*X^2]
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hp (b : ℂ) : (∑ j : Fin 3, (P j).eval b * iteratedDeriv j.val (Proposal.finitePhi N b) t) =
      shiftedSqCoeffZero N b z * Proposal.finitePhi N b t +
      shiftedSqCoeffOne N b z * deriv (Proposal.finitePhi N b) t +
      shiftedSqCoeffTwo N b z * iteratedDeriv 2 (Proposal.finitePhi N b) t := by
    rw [Fin.sum_univ_three]
    simp [P, shiftedSqCoeffZero, shiftedSqCoeffOne, shiftedSqCoeffTwo, iteratedDeriv_one, n]
    field_simp
    ring
  rw [← hp s]
  apply proposal_shiftedFiniteMoment_eq_derivativePolynomial_of_integer
    (secondPowerOrders 2) N 2 hN t P (by simp) _ s (by norm_num; linarith)
  intro S hS
  rw [hp (S : ℂ), shiftedSecondPowerSqMoment_integer_eq N S hN t ht]
  have hS' : (4 : ℝ) < 2*(S : ℝ)+1 := by simp at hS; linarith
  exact_mod_cast hS'


/-- The Fourier transform of the boundary second power sum raised to `r`. -/
def limitingSecondPowerFourier (s : ℝ) (hs : 0 ≤ s) (r : ℕ) (t : ℝ) : ℂ :=
  ∫ C, Proposal.fourierPhase t (Proposal.q 1 C) * (Proposal.q 2 C : ℂ)^r
    ∂(Proposal.pointLaw s hs).toMeasure

private theorem proposal_limitingMoment_secondPowerOrders (s : ℝ) (hs : 0 ≤ s)
    (r : ℕ) (t : ℝ) :
    Proposal.limitingMoment (secondPowerOrders r) s hs t =
      (-2*Complex.I)⁻¹ ^ (2*r) * limitingSecondPowerFourier s hs r t := by
  simp [Proposal.limitingMoment, Proposal.limitObservable, Proposal.order, secondPowerOrders,
    limitingSecondPowerFourier]

private theorem continuous_limitingSecondPowerFourier (s : ℝ) (hs : 0 ≤ s)
    (r : ℕ) (hr : 0 < r) (hW : (2*r : ℝ) < 2*s+1) :
    Continuous (limitingSecondPowerFourier s hs r) := by
  have hc : (-2*Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  have he : limitingSecondPowerFourier s hs r = fun t => (-2*Complex.I)^(2*r) *
      Proposal.limitingMoment (secondPowerOrders r) s hs t := by
    funext t
    rw [proposal_limitingMoment_secondPowerOrders, inv_pow, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hc), one_mul]
  rw [he]
  exact (continuous_proposal_limitingMoment _ (by simpa using hr) s hs
    (by simpa using hW)).const_mul _

private theorem inv_neg_two_I_sq : ((-2*Complex.I : ℂ)⁻¹)^2 = -1/4 := by
  rw [inv_pow, mul_pow, Complex.I_sq]
  norm_num

private theorem inv_neg_two_I_fourth : ((-2*Complex.I : ℂ)⁻¹)^4 = 1/16 := by
  rw [show (4 : ℕ) = 2*2 by rfl, pow_mul, inv_neg_two_I_sq]
  norm_num

/-- The first explicit Fourier formula of Corollary 1.12 on the positive axis. -/
theorem limitingSecondPowerFourier_eq (s : ℝ) (hs : 0 ≤ s) (h : (1/2 : ℝ) < s)
    (t : ℝ) (ht : 0 < t) :
    limitingSecondPowerFourier s hs 1 t =
      -(2 * (s : ℂ)) / (t : ℂ) * deriv (Proposal.limitPhi s hs) t := by
  let z : ℂ := (t : ℂ)
  let G (u f d : ℂ) := u*f/2 + ((s : ℂ)/z-u)/2*d
  have hG : Continuous (fun p : ℂ × ℂ × ℂ => G p.1 p.2.1 p.2.2) := by
    dsimp [G, z]
    fun_prop
  have hW : (Proposal.weightedDegree (secondPowerOrders 1) : ℝ) < 2*s+1 := by simp; linarith
  have hA := (tendsto_proposal_shiftedFiniteMoment_div_power
    (secondPowerOrders 1) (by simp) s hs hW t).2
  have h0 := tendsto_proposal_iteratedDeriv_finitePhi s hs 0 (by norm_num; linarith) t
  have h1 := tendsto_proposal_iteratedDeriv_finitePhi s hs 1 (by norm_num; linarith) t
  simp only [iteratedDeriv_zero] at h0
  simp only [iteratedDeriv_one] at h1
  have hLim := hG.continuousAt.tendsto.comp
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).prodMk_nhds (h0.prodMk_nhds h1))
  have hA' : Tendsto (fun N : ℕ => G (N : ℂ)⁻¹ (Proposal.finitePhi N (s : ℂ) t)
      (deriv (Proposal.finitePhi N (s : ℂ)) t)) atTop
      (𝓝 (Proposal.limitingMoment (secondPowerOrders 1) s hs t)) := by
    refine hA.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [secondPowerOrders_maxDeriv, pow_one,
      shiftedSecondPowerMoment_eq N hN (s : ℂ) (by simpa using h) t ht]
    dsimp [G, z]
    field_simp
  have he := tendsto_nhds_unique hA' hLim
  rw [proposal_limitingMoment_secondPowerOrders, Nat.mul_one, inv_neg_two_I_sq] at he
  dsimp [G] at he
  linear_combination -4 * he

/-- The squared second power sum in Corollary 1.12 on the positive axis. -/
theorem limitingSecondPowerSqFourier_eq (s : ℝ) (hs : 0 ≤ s) (h : (3/2 : ℝ) < s)
    (t : ℝ) (ht : 0 < t) :
    limitingSecondPowerFourier s hs 2 t =
      (4*(s : ℂ)^2+2)/(t : ℂ)^2 * iteratedDeriv 2 (Proposal.limitPhi s hs) t -
      12*(s : ℂ)^2/(t : ℂ)^3 * deriv (Proposal.limitPhi s hs) t -
      2/(t : ℂ)^2 * Proposal.limitPhi s hs t := by
  let z : ℂ := (t : ℂ)
  let G (u f d dd : ℂ) :=
    (u^2/4 - 1/(8*z^2) - (s : ℂ)*u/(4*z^2))*f +
    (-u^2/2 + (s : ℂ)*u/(2*z) + (s : ℂ)*u/(2*z^2) - 3*(s : ℂ)^2/(4*z^3))*d +
    (u^2/4 - (s : ℂ)*u/(2*z) + (2*(s : ℂ)^2+1)/(8*z^2))*dd
  have hG : Continuous (fun p : ℂ × ℂ × ℂ × ℂ => G p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    dsimp [G, z]
    fun_prop
  have hW : (Proposal.weightedDegree (secondPowerOrders 2) : ℝ) < 2*s+1 := by simp; linarith
  have hA := (tendsto_proposal_shiftedFiniteMoment_div_power
    (secondPowerOrders 2) (by simp) s hs hW t).2
  have h0 := tendsto_proposal_iteratedDeriv_finitePhi s hs 0 (by norm_num; linarith) t
  have h1 := tendsto_proposal_iteratedDeriv_finitePhi s hs 1 (by norm_num; linarith) t
  have h2 := tendsto_proposal_iteratedDeriv_finitePhi s hs 2 (by norm_num; linarith) t
  simp only [iteratedDeriv_zero] at h0
  simp only [iteratedDeriv_one] at h1
  have hLim := hG.continuousAt.tendsto.comp
    ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).prodMk_nhds (h0.prodMk_nhds (h1.prodMk_nhds h2)))
  have hA' : Tendsto (fun N : ℕ => G (N : ℂ)⁻¹ (Proposal.finitePhi N (s : ℂ) t)
      (deriv (Proposal.finitePhi N (s : ℂ)) t) (iteratedDeriv 2 (Proposal.finitePhi N (s : ℂ)) t))
      atTop (𝓝 (Proposal.limitingMoment (secondPowerOrders 2) s hs t)) := by
    refine hA.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [secondPowerOrders_maxDeriv,
      shiftedSecondPowerSqMoment_eq N hN (s : ℂ) (by simpa using h) t ht]
    dsimp [G, z, shiftedSqCoeffZero, shiftedSqCoeffOne, shiftedSqCoeffTwo]
    field_simp
  have he := tendsto_nhds_unique hA' hLim
  rw [proposal_limitingMoment_secondPowerOrders, show 2*2 = (4 : ℕ) by decide, inv_neg_two_I_fourth] at he
  dsimp [G] at he
  linear_combination 16 * he

/-- The first right endpoint in Corollary 1.12 is the ordinary second power-sum moment. -/
theorem limitingSecondPowerFourier_representsFromRight (s : ℝ) (hs : 0 ≤ s)
    (h : (1/2 : ℝ) < s) :
    Proposal.RepresentsFromRight (limitingSecondPowerFourier s hs 1)
      (fun t => -(2 * (s : ℂ)) / (t : ℂ) * deriv (Proposal.limitPhi s hs) t) := by
  have H := continuous_limitingSecondPowerFourier s hs 1 (by decide) (by norm_num; linarith)
  have hEq t ht := (limitingSecondPowerFourier_eq s hs h t ht).symm
  exact ⟨hEq, tendsto_from_right_of_eqOn H.continuousAt hEq⟩

/-- The second right endpoint in Corollary 1.12 is the squared second power-sum moment. -/
theorem limitingSecondPowerSqFourier_representsFromRight (s : ℝ) (hs : 0 ≤ s)
    (h : (3/2 : ℝ) < s) :
    Proposal.RepresentsFromRight (limitingSecondPowerFourier s hs 2)
      (fun t => (4*(s : ℂ)^2+2)/(t : ℂ)^2 * iteratedDeriv 2 (Proposal.limitPhi s hs) t -
        12*(s : ℂ)^2/(t : ℂ)^3 * deriv (Proposal.limitPhi s hs) t -
        2/(t : ℂ)^2 * Proposal.limitPhi s hs t) := by
  have H := continuous_limitingSecondPowerFourier s hs 2 (by decide) (by norm_num; linarith)
  have hEq t ht := (limitingSecondPowerSqFourier_eq s hs h t ht).symm
  exact ⟨hEq, tendsto_from_right_of_eqOn H.continuousAt hEq⟩

end ExchangeableArrays

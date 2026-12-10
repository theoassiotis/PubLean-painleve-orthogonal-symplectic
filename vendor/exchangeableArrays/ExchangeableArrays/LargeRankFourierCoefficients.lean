import ExchangeableArrays.ApplicationStatements

/-! Extraction of the rank coefficient and convergence of the normalized
finite polynomial evaluations. -/

open Filter Finset Polynomial
open scoped Topology

namespace ExchangeableArrays

noncomputable section

private def rankCoefficientOfParameter (D : ℕ) (P : Polynomial (Polynomial ℂ)) : Polynomial ℂ :=
  Polynomial.ofFinsupp <| AddMonoidAlgebra.ofCoeff <|
    P.toFinsupp.coeff.mapRange (fun Q => Q.coeff D) (Polynomial.coeff_zero D)

@[simp] private theorem coeff_rankCoefficientOfParameter (D b : ℕ)
    (P : Polynomial (Polynomial ℂ)) : (rankCoefficientOfParameter D P).coeff b = (P.coeff b).coeff D := by
  simp only [rankCoefficientOfParameter, coeff_ofFinsupp, Finsupp.mapRange_apply, toFinsupp_apply]

/-- Extract the coefficient of `N^D`, keeping the polynomial variables `s`
and `t` in their original order. -/
def rankCoefficient (D : ℕ) (P : Proposal.FiniteCoefficients) : Polynomial (Polynomial ℂ) :=
  Polynomial.ofFinsupp <| AddMonoidAlgebra.ofCoeff <|
    P.toFinsupp.coeff.mapRange (rankCoefficientOfParameter D) (by ext; simp)

@[simp] private theorem coeff_rankCoefficient (D a : ℕ) (P : Proposal.FiniteCoefficients) :
    (rankCoefficient D P).coeff a = rankCoefficientOfParameter D (P.coeff a) := by
  simp only [rankCoefficient, coeff_ofFinsupp, Finsupp.mapRange_apply, toFinsupp_apply]

@[simp] theorem coeff_coeff_rankCoefficient (D a b : ℕ) (P : Proposal.FiniteCoefficients) :
    ((rankCoefficient D P).coeff a).coeff b = ((P.coeff a).coeff b).coeff D := by
  rw [coeff_rankCoefficient, coeff_rankCoefficientOfParameter]

/-- The coefficient extraction cannot increase either of the surviving degrees. -/
theorem rankCoefficient_natDegree_le (D : ℕ) (P : Proposal.FiniteCoefficients) :
    (rankCoefficient D P).natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro a ha
  ext b
  simp [coeff_eq_zero_of_natDegree_lt ha]

theorem rankCoefficient_coeff_natDegree_le (D a : ℕ) (P : Proposal.FiniteCoefficients) :
    ((rankCoefficient D P).coeff a).natDegree ≤ (P.coeff a).natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro b hb
  simp [coeff_eq_zero_of_natDegree_lt hb]

private theorem tendsto_natCast_pow_div_pow (D d : ℕ) (hd : d ≤ D) :
    Tendsto (fun N : ℕ => (N : ℂ)^d / (N : ℂ)^D) atTop (𝓝 (if d = D then 1 else 0)) := by
  have hNZ : ∀ᶠ N : ℕ in atTop, (N : ℂ) ≠ 0 :=
    (eventually_gt_atTop 0).mono fun N hN => by exact_mod_cast hN.ne'
  by_cases h : d = D
  · simp only [h, ite_true]
    apply tendsto_const_nhds.congr'
    filter_upwards [hNZ] with N hN
    exact (div_self (pow_ne_zero _ hN)).symm
  simp only [ite_eq_right h]
  have hsub : D - d ≠ 0 := by omega
  have hlim := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℂ)).pow (D-d)
  rw [zero_pow hsub] at hlim
  apply hlim.congr'
  filter_upwards [hNZ] with N hN
  rw [show (N : ℂ)^D = (N : ℂ)^d * (N : ℂ)^(D-d) by rw [← pow_add, Nat.add_sub_of_le hd],
    div_mul_eq_div_div, div_self (pow_ne_zero _ hN), one_div, inv_pow]

private theorem tendsto_eval_div_natCast_pow (Q : Polynomial ℂ) (D : ℕ) (hQ : Q.natDegree ≤ D) :
    Tendsto (fun N : ℕ => Q.eval (N : ℂ) / (N : ℂ)^D) atTop (𝓝 (Q.coeff D)) := by
  have ht (d : ℕ) (hd : d ∈ range (D+1)) :
      Tendsto (fun N : ℕ => Q.coeff d * ((N : ℂ)^d / (N : ℂ)^D)) atTop
        (𝓝 (if d = D then Q.coeff D else 0)) := by
    have h := (tendsto_natCast_pow_div_pow D d (Nat.le_of_lt_succ (mem_range.mp hd))).const_mul (Q.coeff d)
    by_cases hD : d = D <;> simpa [hD] using h
  have hSum := tendsto_finsetSum (range (D+1)) ht
  have hL : (∑ d ∈ range (D+1), if d = D then Q.coeff D else 0) = Q.coeff D := by simp
  rw [hL] at hSum
  simpa only [← mul_div_assoc, ← sum_div, ← eval_eq_sum_range' (lt_of_le_of_lt hQ (Nat.lt_succ_self D))]
    using hSum

private theorem evalFiniteCoefficients_div_eq_sum (P : Proposal.FiniteCoefficients)
    (N D : ℕ) (s : ℂ) (t : ℝ) :
    Proposal.evalFiniteCoefficients P N s t / (N : ℂ)^D =
      ∑ a ∈ range (P.natDegree+1),
        (∑ b ∈ range ((P.coeff a).natDegree+1),
          ((P.coeff a).coeff b).eval (N : ℂ) / (N : ℂ)^D * s^b) * (t : ℂ)^a := by
  unfold Proposal.evalFiniteCoefficients
  rw [eval₂_eq_sum_range, sum_div]
  apply sum_congr rfl
  intro a _
  rw [show Polynomial.eval₂RingHom (Polynomial.evalRingHom (N : ℂ)) s (P.coeff a) =
      (P.coeff a).eval₂ (Polynomial.evalRingHom (N : ℂ)) s from rfl, eval₂_eq_sum_range]
  simp only [coe_evalRingHom, ← mul_div_right_comm, ← sum_div]

private theorem eval_rankCoefficient_eq_sum (D : ℕ) (P : Proposal.FiniteCoefficients)
    (s : ℂ) (t : ℝ) :
    (rankCoefficient D P).eval₂ (Polynomial.evalRingHom s) (t : ℂ) =
      ∑ a ∈ range (P.natDegree+1),
        (∑ b ∈ range ((P.coeff a).natDegree+1), (((P.coeff a).coeff b).coeff D) * s^b) *
          (t : ℂ)^a := by
  rw [eval₂_eq_sum_range' _ (lt_of_le_of_lt (rankCoefficient_natDegree_le D P) (Nat.lt_succ_self _))]
  apply sum_congr rfl
  intro a _
  rw [coe_evalRingHom,
    eval_eq_sum_range' (lt_of_le_of_lt (rankCoefficient_coeff_natDegree_le D a P) (Nat.lt_succ_self _))]
  simp only [coeff_coeff_rankCoefficient]

/-- Under the rank-degree bound, dividing the evaluation by `N^D` leaves
exactly the evaluated coefficient at degree `D`. -/
theorem tendsto_evalFiniteCoefficients_div_rankPower (P : Proposal.FiniteCoefficients)
    (D : ℕ) (hD : ∀ a b, ((P.coeff a).coeff b).natDegree ≤ D) (s : ℂ) (t : ℝ) :
    Tendsto (fun N : ℕ => Proposal.evalFiniteCoefficients P N s t / (N : ℂ)^D) atTop
      (𝓝 ((rankCoefficient D P).eval₂ (Polynomial.evalRingHom s) (t : ℂ))) := by
  simp_rw [evalFiniteCoefficients_div_eq_sum, eval_rankCoefficient_eq_sum]
  apply tendsto_finsetSum
  intro a _
  apply Tendsto.mul_const
  apply tendsto_finsetSum
  intro b _
  exact (tendsto_eval_div_natCast_pow ((P.coeff a).coeff b) D (hD a b)).mul_const (s^b)

end

end ExchangeableArrays

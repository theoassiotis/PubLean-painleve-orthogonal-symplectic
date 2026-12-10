import ExchangeableArrays.FinitePseudoJacobiCovariance
import ExchangeableArrays.PseudoJacobiCovarianceWeights
import ExchangeableArrays.PseudoJacobiShiftCoefficients
import ExchangeableArrays.TwistedRowCoefficients
import ExchangeableArrays.TwistedCovarianceLimit
import Mathlib.Algebra.Polynomial.Reverse

/-! A shifted characteristic coefficient is a linear combination of real
characteristic coefficients. Finite orthogonality therefore applies to the
shifted pair before taking its rank limit. -/

open Finset Filter MeasureTheory Polynomial
open scoped BigOperators ComplexConjugate Topology

namespace ExchangeableArrays
noncomputable section

private def rowCharacteristic {N : ℕ} (x : Fin N → ℝ) : ℝ[X] :=
  ∏ i, (X - C (x i))

private theorem rowCharacteristic_natDegree {N : ℕ} (x : Fin N → ℝ) :
    (rowCharacteristic x).natDegree = N := by
  rw [rowCharacteristic, natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
  simp

private def shiftedCharacteristic (P : ℝ[X]) : ℂ[X] :=
  (P.map Complex.ofRealHom).comp (X - C Complex.I)

private def shiftedCharacteristicCoefficient (N n : ℕ) (P : ℝ[X]) : ℂ :=
  (n.factorial : ℂ) / (N : ℂ)^n * (shiftedCharacteristic P).coeff (N-n)

private def shiftedCharacteristicScalar (N n j : ℕ) : ℂ :=
  (n.factorial : ℂ) / (N : ℂ)^n * (((X - C Complex.I : ℂ[X])^j).coeff (N-n))

private theorem shiftedCharacteristicCoefficient_eq_sum {N : ℕ} (n : ℕ) (P : ℝ[X])
    (hP : P.natDegree ≤ N) :
    shiftedCharacteristicCoefficient N n P = ∑ j ∈ range (N+1),
      shiftedCharacteristicScalar N n j * (P.coeff j : ℂ) := by
  unfold shiftedCharacteristicCoefficient shiftedCharacteristic
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hP)]
  simp only [Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp, finsetSum_coeff, coeff_C_mul,
    mul_sum]
  apply sum_congr rfl
  intro j _
  unfold shiftedCharacteristicScalar
  change _ * ((P.coeff j : ℂ) * _) = _
  ring

private theorem shifted_rowCharacteristic {N : ℕ} (x : Fin N → ℝ) :
    shiftedCharacteristic (rowCharacteristic x) = ∏ i, (X - C ((x i : ℂ) + Complex.I)) := by
  unfold shiftedCharacteristic rowCharacteristic
  simp only [Polynomial.map_prod, Polynomial.prod_comp, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, sub_comp, X_comp, C_comp, ← sub_add_eq_sub_sub, ← map_add, add_comm Complex.I]
  rfl

private theorem reverse_X_sub_C_complex (y : ℂ) :
    ((X - C y : ℂ[X]).reverse) = 1 - C y * X := by
  ext m
  rw [coeff_reverse, natDegree_X_sub_C]
  cases m with
  | zero => simp
  | succ m =>
    cases m with
    | zero => simp [Polynomial.coeff_one, revAt_le (by decide : (1 : ℕ) ≤ 1)]
    | succ m =>
      rw [revAt_eq_self_of_lt (by omega : 1 < m + 1 + 1)]
      simp [Polynomial.coeff_X, Polynomial.coeff_one]

private theorem reverse_prod_X_sub_C_complex {ι : Type*} (r : Finset ι) (y : ι → ℂ) :
    (∏ i ∈ r, (X - C (y i) : ℂ[X])).reverse = ∏ i ∈ r, (1 - C (y i) * X) := by
  classical
  induction r using Finset.induction_on with
  | empty =>
    simp only [prod_empty]
    ext m
    cases m with
    | zero => simp
    | succ m => simp [coeff_reverse, Polynomial.coeff_one,
        revAt_eq_self_of_lt (Nat.zero_lt_succ m)]
  | insert i r hir ih =>
    rw [prod_insert hir, prod_insert hir, reverse_mul_of_domain, reverse_X_sub_C_complex, ih]

private theorem shiftedCharacteristic_natDegree (P : ℝ[X]) :
    (shiftedCharacteristic P).natDegree = P.natDegree := by
  rw [shiftedCharacteristic, natDegree_comp, natDegree_X_sub_C, mul_one,
    natDegree_map_eq_of_injective (Complex.ofReal_injective)]

private theorem twistedRowCoefficient_eq_shiftedCharacteristic {N n : ℕ}
    (hn : n ≤ N) (x : Fin N → ℝ) :
    twistedRowCoefficient n x = shiftedCharacteristicCoefficient N n (rowCharacteristic x) := by
  let P := shiftedCharacteristic (rowCharacteristic x)
  have hPoly : twistedRowPolynomial x = P.reverse.comp (C ((N : ℂ)⁻¹) * X) := by
    rw [show P = _ from shifted_rowCharacteristic x, reverse_prod_X_sub_C_complex, Polynomial.prod_comp]
    unfold twistedRowPolynomial
    apply prod_congr rfl
    intro i _
    simp only [sub_comp, one_comp, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul, div_eq_mul_inv]
  have hdeg : P.natDegree = N := (shiftedCharacteristic_natDegree _).trans (rowCharacteristic_natDegree x)
  rw [twistedRowCoefficient, hPoly, comp_C_mul_X_coeff, coeff_reverse, hdeg, revAt_le hn]
  change (n.factorial : ℂ) * (P.coeff (N-n) * ((N : ℂ)⁻¹)^n) =
    (n.factorial : ℂ) / (N : ℂ)^n * P.coeff (N-n)
  rw [inv_pow, div_eq_mul_inv]
  ring

private theorem shiftedCharacteristicCoefficient_pair_eq_sum {N : ℕ}
    (n m : ℕ) (P : ℝ[X]) (hP : P.natDegree ≤ N) :
    shiftedCharacteristicCoefficient N n P * conj (shiftedCharacteristicCoefficient N m P) =
      ∑ a ∈ range (N+1), ∑ b ∈ range (N+1),
        (shiftedCharacteristicScalar N n a * conj (shiftedCharacteristicScalar N m b)) *
          ((P.coeff a * P.coeff b : ℝ) : ℂ) := by
  rw [shiftedCharacteristicCoefficient_eq_sum n _ hP,
    shiftedCharacteristicCoefficient_eq_sum m _ hP, map_sum, sum_mul]
  apply sum_congr rfl
  intro a _
  rw [mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
  ring

private theorem integral_shiftedCharacteristicCoefficient_pair_of_covariance {N : ℕ}
    (n m : ℕ) (μ : Measure (Fin N → ℝ)) (p : Fin (N+1) → ℝ[X]) (w : Fin (N+1) → ℝ)
    (hd : ∀ j, (p j).natDegree ≤ N)
    (hInt : ∀ a b : ℕ, Integrable (fun x =>
      finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x) μ)
    (hCov : ∀ a b : ℕ,
      (∫ x, finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x ∂μ) =
        ∑ j, w j * ((p j).coeff a * (p j).coeff b)) :
    (∫ x, shiftedCharacteristicCoefficient N n (rowCharacteristic x) *
      conj (shiftedCharacteristicCoefficient N m (rowCharacteristic x)) ∂μ) =
      ∑ j, (w j : ℂ) * (shiftedCharacteristicCoefficient N n (p j) *
        conj (shiftedCharacteristicCoefficient N m (p j))) := by
  let S := range (N+1)
  let L (a b : ℕ) := shiftedCharacteristicScalar N n a *
    conj (shiftedCharacteristicScalar N m b)
  let F (a b : ℕ) (x : Fin N → ℝ) : ℂ :=
    ((finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x : ℝ) : ℂ)
  let B (a b : ℕ) (j : Fin (N+1)) : ℂ :=
    ((p j).coeff a * (p j).coeff b : ℝ)
  have hF (a b : ℕ) : Integrable (fun x => L a b * F a b x) μ :=
    (hInt a b).ofReal.const_mul _
  have he (x : Fin N → ℝ) : shiftedCharacteristicCoefficient N n (rowCharacteristic x) *
      conj (shiftedCharacteristicCoefficient N m (rowCharacteristic x)) =
      ∑ a ∈ S, ∑ b ∈ S, L a b * F a b x :=
    shiftedCharacteristicCoefficient_pair_eq_sum n m _ (rowCharacteristic_natDegree x).le
  have hEF (a b : ℕ) : (∫ x, L a b * F a b x ∂μ) =
      ∑ j, L a b * ((w j : ℂ) * B a b j) := by
    rw [integral_const_mul]
    dsimp only [F]
    rw [integral_complex_ofReal, hCov]
    push_cast
    rw [mul_sum]
    simp only [B, Complex.ofReal_mul]
  simp_rw [he]
  rw [integral_finsetSum S (fun a _ => integrable_finsetSum S (fun b _ => hF a b))]
  calc
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ j, L a b * ((w j : ℂ) * B a b j) := by
      apply sum_congr rfl
      intro a _
      rw [integral_finsetSum S (fun b _ => hF a b)]
      simp only [hEF]
    _ = ∑ a ∈ S, ∑ j, ∑ b ∈ S, L a b * ((w j : ℂ) * B a b j) := by
      apply sum_congr rfl
      intro a _
      exact sum_comm
    _ = ∑ j, ∑ a ∈ S, ∑ b ∈ S, L a b * ((w j : ℂ) * B a b j) := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [shiftedCharacteristicCoefficient_pair_eq_sum n m _ (hd j), mul_sum]
      apply sum_congr rfl
      intro a _
      rw [mul_sum]
      apply sum_congr rfl
      intro b _
      dsimp only [L, B]
      ring

private theorem fin_rev_val {N : ℕ} (k : Fin (N+1)) : (Fin.rev k).val = N-k.val := by
  simp [Fin.val_rev]

private theorem shiftedRankCharacteristicCoefficient_eq {N n : ℕ}
    (hn : n ≤ N) (s : ℝ) (hs : 1/2 < s)
    (k : Fin (N+1)) (hk : k.val ≤ n) :
    shiftedCharacteristicCoefficient N n (rankPseudoJacobiPolynomial N s hs (Fin.rev k)) =
      (n.factorial : ℂ) * normalizedPseudoJacobiShiftedCoeff s (by linarith) k.val (n-k.val) N /
        (N : ℂ)^k.val := by
  have hRev := fin_rev_val k
  have hP : shiftedCharacteristic (rankPseudoJacobiPolynomial N s hs (Fin.rev k)) =
      pseudoJacobiShiftedPolynomial ((N : ℝ)+s) (N-k.val) (by
        have hn' : ((N-k.val : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N k.val
        linarith) := by
    unfold shiftedCharacteristic rankPseudoJacobiPolynomial pseudoJacobiShiftedPolynomial
    simp only [hRev]
  rw [shiftedCharacteristicCoefficient, hP, normalizedPseudoJacobiShiftedCoeff,
    pseudoJacobiShiftedCoeff, show N-n = N-k.val-(n-k.val) by omega]
  have hPower : (N : ℂ)^n = (N : ℂ)^(n-k.val) * (N : ℂ)^k.val := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hPower]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem shiftedRankCharacteristicCoefficient_eq_zero {N n : ℕ}
    (hn : n ≤ N) (s : ℝ) (hs : 1/2 < s) (k : Fin (N+1)) (hk : n < k.val) :
    shiftedCharacteristicCoefficient N n (rankPseudoJacobiPolynomial N s hs (Fin.rev k)) = 0 := by
  unfold shiftedCharacteristicCoefficient
  rw [coeff_eq_zero_of_natDegree_lt ?_, mul_zero]
  rw [shiftedCharacteristic_natDegree, rankPseudoJacobiPolynomial_degree, fin_rev_val]
  omega

private theorem rankNormRatio_rev (N : ℕ) (s : ℝ) (hs : 1/2 < s) (k : Fin (N+1)) :
    rankPseudoJacobiNorm N s hs (Fin.last N) / rankPseudoJacobiNorm N s hs (Fin.rev k) =
      pseudoJacobiCovarianceWeight N s k.val := by
  rw [pseudoJacobiCovarianceWeight_eq_norm_ratio N s hs k.val (Nat.le_of_lt_succ k.isLt)]
  unfold rankPseudoJacobiNorm
  simp only [Fin.val_last, fin_rev_val]

/-- The exact truncated shifted characteristic covariance at positive rank. -/
theorem integral_twistedRowCoefficient_pair_pseudoJacobi (N : ℕ)
    (s : ℝ) (hs : 1/2 < s) (n m : ℕ) (hn : n ≤ N) (hm : m ≤ N) :
    (∫ x, twistedRowCoefficient n x * conj (twistedRowCoefficient m x)
      ∂Proposal.finiteLaw N s) =
    ∑ k ∈ range (min n m+1),
      ((pseudoJacobiCovarianceWeight N s k / (N : ℝ)^(2*k) : ℝ) : ℂ) *
        (((n.factorial : ℂ) * normalizedPseudoJacobiShiftedCoeff s (by linarith) k (n-k) N) *
          conj ((m.factorial : ℂ) * normalizedPseudoJacobiShiftedCoeff s (by linarith) k (m-k) N)) := by
  let p := rankPseudoJacobiPolynomial N s hs
  let H := rankPseudoJacobiNorm N s hs
  let w (j : Fin (N+1)) := H (Fin.last N) / H j
  let μ := CauchyMoments.generalizedCauchyEigenvalueMeasure s N (by linarith)
  let G (k : ℕ) : ℂ :=
    ((pseudoJacobiCovarianceWeight N s k / (N : ℝ)^(2*k) : ℝ) : ℂ) *
      (((n.factorial : ℂ) * normalizedPseudoJacobiShiftedCoeff s (by linarith) k (n-k) N) *
        conj ((m.factorial : ℂ) * normalizedPseudoJacobiShiftedCoeff s (by linarith) k (m-k) N))
  let B (j : Fin (N+1)) := (w j : ℂ) *
    (shiftedCharacteristicCoefficient N n (p j) *
      conj (shiftedCharacteristicCoefficient N m (p j)))
  rw [proposal_finiteLaw_eq_generalizedCauchy N s (by linarith)]
  simp_rw [twistedRowCoefficient_eq_shiftedCharacteristic hn,
    twistedRowCoefficient_eq_shiftedCharacteristic hm]
  have hD (j : Fin (N+1)) : (p j).natDegree ≤ N := by
    rw [show (p j).natDegree = j.val from rankPseudoJacobiPolynomial_degree N s hs j]
    exact Nat.le_of_lt_succ j.isLt
  have hA (a b : ℕ) :
      (∫ x, finiteCharacteristicCoefficient a x * finiteCharacteristicCoefficient b x ∂μ) =
        ∑ j, w j * ((p j).coeff a * (p j).coeff b) := by
    rw [(finite_pseudoJacobi_coefficient_covariance N s hs a b).2, mul_sum]
    apply sum_congr rfl
    intro j _
    change H (Fin.last N) * ((p j).coeff a * (p j).coeff b / H j) = _
    unfold w
    ring
  rw [integral_shiftedCharacteristicCoefficient_pair_of_covariance n m μ p w hD
    (fun a b => (finite_pseudoJacobi_coefficient_covariance N s hs a b).1) hA]
  change (∑ j, B j) = ∑ k ∈ range (min n m+1), G k
  have hTerm (k : Fin (N+1)) : B (Fin.revPerm k) = if k.val ≤ min n m then G k.val else 0 := by
    change (w (Fin.rev k) : ℂ) * (shiftedCharacteristicCoefficient N n (p (Fin.rev k)) *
      conj (shiftedCharacteristicCoefficient N m (p (Fin.rev k)))) = _
    by_cases hk : k.val ≤ min n m
    · obtain ⟨hkn, hkm⟩ := le_min_iff.mp hk
      rw [ite_eq_left hk, shiftedRankCharacteristicCoefficient_eq hn s hs k hkn,
        shiftedRankCharacteristicCoefficient_eq hm s hs k hkm]
      have hw : w (Fin.rev k) = pseudoJacobiCovarianceWeight N s k.val := rankNormRatio_rev N s hs k
      rw [hw, map_div₀, map_pow, Complex.conj_natCast]
      dsimp only [G]
      push_cast
      have hPow : (N : ℂ)^(2*k.val) = (N : ℂ)^k.val * (N : ℂ)^k.val := by
        rw [Nat.two_mul, pow_add]
      rw [hPow]
      simp only [div_eq_mul_inv, mul_inv]
      ring
    · rw [ite_eq_right hk]
      by_cases hk' : n < k.val
      · rw [shiftedRankCharacteristicCoefficient_eq_zero hn s hs k hk', zero_mul, mul_zero]
      · have hkm : m < k.val := by omega
        rw [shiftedRankCharacteristicCoefficient_eq_zero hm s hs k hkm, map_zero, mul_zero, mul_zero]
  calc
    _ = ∑ k : Fin (N+1), B (Fin.revPerm k) := (Equiv.sum_comp (Fin.revPerm (n := N+1)) B).symm
    _ = ∑ k ∈ range (N+1), if k ≤ min n m then G k else 0 := by
      calc
        _ = ∑ k : Fin (N+1), if k.val ≤ min n m then G k.val else 0 :=
          sum_congr rfl (fun k _ => hTerm k)
        _ = _ := Fin.sum_univ_eq_sum_range (fun k => if k ≤ min n m then G k else 0) (N+1)
    _ = ∑ k ∈ range (min n m+1), if k ≤ min n m then G k else 0 := by
      apply Eq.symm
      apply Finset.sum_subset (range_mono (by omega))
      intro k _ hk
      rw [mem_range] at hk
      exact ite_eq_right (by omega)
    _ = _ := by
      apply sum_congr rfl
      intro k hk
      exact ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hk))

/-- The mixed second moments of the twisted limiting derivatives. The finite
covariance is expressed in the shifted monic basis and only finitely many
degrees contribute for each pair of orders. -/
theorem huaPickrell_twistedY_mixedSecondMoment (s : ℝ) (hs0 : 0 ≤ s) (hs : 1/2 < s)
    (n m : ℕ) :
    let a := 2*s-1
    Integrable (fun C => Proposal.twistedY n C * conj (Proposal.twistedY m C))
      (Proposal.pointLaw s hs0).toMeasure ∧
    (∫ C, Proposal.twistedY n C * conj (Proposal.twistedY m C)
      ∂(Proposal.pointLaw s hs0).toMeasure) =
      (-2*Complex.I)^n * (2*Complex.I)^m *
        ((a/(a+(n : ℝ)+(m : ℝ)) *
          ((ascPochhammer ℝ n).eval s / (ascPochhammer ℝ n).eval a) *
          ((ascPochhammer ℝ m).eval s / (ascPochhammer ℝ m).eval a) : ℝ) : ℂ) := by
  have hp : 0 < s := by linarith
  obtain ⟨hi, hMoment⟩ := tendsto_huaPickrell_twistedRowCoefficient_pair s hs0 hs n m
  refine ⟨hi, tendsto_nhds_unique hMoment ?_⟩
  refine (tendsto_pseudoJacobiShiftedCovarianceSum s hp hs n m).congr' ?_
  filter_upwards [eventually_ge_atTop (max n m)] with N hN
  have hn : n ≤ N := (le_max_left n m).trans hN
  have hm : m ≤ N := (le_max_right n m).trans hN
  simpa only [pseudoJacobiShiftedCovarianceSum] using
    (integral_twistedRowCoefficient_pair_pseudoJacobi N s hs n m hn hm).symm

end
end ExchangeableArrays

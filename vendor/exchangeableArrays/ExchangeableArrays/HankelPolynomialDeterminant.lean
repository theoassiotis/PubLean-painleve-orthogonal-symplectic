import ExchangeableArrays.HankelPolynomialFunctional
import ExchangeableArrays.IntegerShiftedFourierHankel
import ExchangeableArrays.VandermondeDerivation

/-! Andréief's identity for the product functional on multivariate
polynomials. The same column assignments connect products of marked power
sums with the rank-scaled integer Fourier Hankel jet. -/

open MvPolynomial Matrix Filter
open scoped BigOperators Topology

noncomputable section

namespace ExchangeableArrays

private theorem det_columns_for_polynomial {N : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin N) (Fin N) R) :
    A.det = ∑ σ : Equiv.Perm (Fin N), ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, A i (σ i) := by
  rw [← Matrix.det_transpose A, Matrix.det_apply']
  rfl

private theorem cast_int_eq_C (N : ℕ) (z : ℤ) :
    (z : MvPolynomial (Fin N) ℂ) = C (z : ℂ) := by simp

private theorem hankelPolynomialFunctional_const_mul_prod_X_pow {N : ℕ}
    (ψ : ℕ → ℂ) (a : Fin N → ℕ) (c : ℂ) :
    hankelPolynomialFunctional ψ (C c * ∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ a i) =
      c * ∏ i : Fin N, ψ (a i) := by
  classical
  simp only [MvPolynomial.X_pow_eq_monomial, ← MvPolynomial.monomial_sum_index,
    hankelPolynomialFunctional_monomial]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp [Finsupp.finsetSum_apply, Finsupp.single_apply]

/-- Algebraic Andréief for two monomial determinants and any scalar entry sequence. -/
theorem hankelPolynomialFunctional_det_mul_det {N : ℕ}
    (ψ : ℕ → ℂ) (a b : Fin N → ℕ) :
    hankelPolynomialFunctional ψ
      ((Matrix.of fun i j : Fin N => (X i : MvPolynomial (Fin N) ℂ) ^ a j).det *
        (Matrix.of fun i j : Fin N => (X i : MvPolynomial (Fin N) ℂ) ^ b j).det) =
      (N.factorial : ℂ) * (Matrix.of fun i j : Fin N => ψ (a i + b j)).det := by
  classical
  let G : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun i j => ψ (a i + b j)
  simp only [det_columns_for_polynomial (R := MvPolynomial (Fin N) ℂ), Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum, map_sum]
  have hterm (σ τ : Equiv.Perm (Fin N)) :
      hankelPolynomialFunctional ψ
        (((((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin N) ℂ)) * ∏ i : Fin N, X i ^ a (σ i)) *
          ((((Equiv.Perm.sign τ : ℤ) : MvPolynomial (Fin N) ℂ)) * ∏ i : Fin N, X i ^ b (τ i))) =
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) *
        ∏ i : Fin N, ψ (a (σ i) + b (τ i)) := by
    have hprod : (∏ i : Fin N, (X i : MvPolynomial (Fin N) ℂ) ^ a (σ i)) *
        (∏ i : Fin N, X i ^ b (τ i)) =
        ∏ i : Fin N, X i ^ (a (σ i) + b (τ i)) := by
      simp only [pow_add, Finset.prod_mul_distrib]
    rw [cast_int_eq_C, cast_int_eq_C, mul_mul_mul_comm, ← map_mul, hprod,
      hankelPolynomialFunctional_const_mul_prod_X_pow]
  simp only [hterm]
  conv_lhs => rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum]
  have hinner (σ : Equiv.Perm (Fin N)) :
      (∑ τ : Equiv.Perm (Fin N), ((Equiv.Perm.sign τ : ℤ) : ℂ) *
          ∏ i : Fin N, ψ (a (σ i) + b (τ i))) =
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * G.det := by
    calc
      _ = (Matrix.of fun i j : Fin N => ψ (a (σ i) + b j)).det := by
        simpa only [Matrix.of_apply] using
          (det_columns_for_polynomial (Matrix.of fun i j : Fin N => ψ (a (σ i) + b j))).symm
      _ = _ := Matrix.det_permute σ G
  simp only [hinner, ← mul_assoc]
  have hs (σ : Equiv.Perm (Fin N)) :
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ)) = 1 := by
    rw [← Int.cast_mul]
    simp
  simp [hs, Fintype.card_perm, G]

/-- The power-sum insertion assigns each marked factor to a column of the
second monomial determinant. The same formula allows a partition shift. -/
theorem hankelPolynomialFunctional_det_mul_det_mul_powerSums {A : Type*}
    [Fintype A] [DecidableEq A] {N : ℕ}
    (ψ : ℕ → ℂ) (a b : Fin N → ℕ) (orders : A → ℕ) (c : ℂ) :
    hankelPolynomialFunctional ψ
      (((Matrix.of fun i j : Fin N => (X i : MvPolynomial (Fin N) ℂ) ^ a j).det *
        (Matrix.of fun i j : Fin N => (X i : MvPolynomial (Fin N) ℂ) ^ b j).det) *
        ∏ r : A, C c * mvPowerSum N (orders r)) =
      (N.factorial : ℂ) * c ^ Fintype.card A *
        ∑ ρ : A → Fin N, (Matrix.of fun i j : Fin N =>
          ψ (a i + (b j + assignedHankelColumnDegree orders ρ j))).det := by
  classical
  let D := (Matrix.of fun i j : Fin N => (X i : MvPolynomial (Fin N) ℂ) ^ a j).det
  let E := (Matrix.of fun i j : Fin N => (X i : MvPolynomial (Fin N) ℂ) ^ b j).det
  let Z := fun i : Fin N => (X i : MvPolynomial (Fin N) ℂ)
  have h :=
    sum_det_assignedHankelColumns orders b Z (fun _ => 1)
  simp only [mul_one, Finset.prod_const_one] at h
  change (∑ ρ : A → Fin N, (Matrix.of fun i j : Fin N =>
    X i ^ (b j + assignedHankelColumnDegree orders ρ j)).det) =
      E * ∏ r : A, mvPowerSum N (orders r) at h
  change hankelPolynomialFunctional ψ (D * E * _) = _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← map_pow]
  rw [mul_left_comm (D * E), mul_assoc D, ← h, C_mul', LinearMap.map_smul]
  rw [Finset.mul_sum, map_sum]
  simp only [smul_eq_mul, D, hankelPolynomialFunctional_det_mul_det, ← Finset.mul_sum]
  ring

private theorem det_vandermonde_eq_hankelVandermonde (N : ℕ) :
    (Matrix.vandermonde (fun i : Fin N => (X i : MvPolynomial (Fin N) ℂ))).det =
      hankelVandermonde N := by
  classical
  rw [Matrix.det_vandermonde, hankelVandermonde, Finset.prod_filter, ← Finset.univ_product_univ,
    Finset.prod_product]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

/-- With both exponent tuples equal to the Vandermonde exponents, the
polynomial functional is the rank factorial times the finite Hankel jet. -/
theorem hankelPolynomialFunctional_vandermonde_sq_mul_jetPowers {l : ℕ}
    (n : Fin l → ℕ) (N d : ℕ) (t : ℂ) :
    hankelPolynomialFunctional (fun m => integerLaguerreEntry N d m t)
      (hankelVandermonde N ^ 2 *
        ∏ r : HankelJetLabels n, C ((N : ℂ)⁻¹) * mvPowerSum N (r.1.val + 2)) =
      (N.factorial : ℂ) * integerLaguerreMultitimeJet n N d t := by
  classical
  have h :=
    hankelPolynomialFunctional_det_mul_det_mul_powerSums
      (fun m => integerLaguerreEntry N d m t) (Fin.val : Fin N → ℕ) Fin.val
      (fun r : HankelJetLabels n => r.1.val + 2) ((N : ℂ)⁻¹)
  have hCard : Fintype.card (HankelJetLabels n) = shiftedTotalMultiplicity n := by
    simp [HankelJetLabels, Fintype.card_sigma, shiftedTotalMultiplicity]
  rw [← det_vandermonde_eq_hankelVandermonde, pow_two]
  simpa only [Matrix.vandermonde, hCard, inv_pow, integerLaguerreMultitimeJet, mul_assoc,
    hankelJetColumnDegree, Nat.add_assoc] using h

/-- The Vandermonde square by itself gives the empty-partition determinant. -/
theorem hankelPolynomialFunctional_vandermonde_sq (N d : ℕ) (t : ℂ) :
    hankelPolynomialFunctional (fun m => integerLaguerreEntry N d m t)
      (hankelVandermonde N ^ 2) =
      (N.factorial : ℂ) *
        shiftedHankelDet (fun m => integerLaguerreEntry N d m t) N emptyHankelPartition := by
  rw [← det_vandermonde_eq_hankelVandermonde, pow_two]
  simpa [Matrix.vandermonde, shiftedHankelDet, shiftedHankelMatrix, shiftedHankelIndex,
    HankelPartition.length, HankelPartition.part, emptyHankelPartition] using
    hankelPolynomialFunctional_det_mul_det
      (fun m => integerLaguerreEntry N d m t) (Fin.val : Fin N → ℕ) Fin.val

/-- The actual finite shifted moment is the normalized polynomial-functional
value, with the higher-time scaling on each marked power sum. -/
theorem proposal_shiftedFiniteMoment_eq_hankelPolynomialFunctional {l : ℕ}
    (n : Fin l → ℕ) (N S : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t)
    (hs : shiftedWeightedDegree n < 2*S+1) :
    Proposal.shiftedFiniteMoment n N (S : ℂ) t =
      hankelPolynomialFunctional (fun m => integerLaguerreEntry N (N+S-1) m (t : ℂ))
        (hankelVandermonde N ^ 2 *
          ∏ r : HankelJetLabels n, C ((N : ℂ)⁻¹) * mvPowerSum N (r.1.val + 2)) /
        hankelPolynomialFunctional (fun m => integerLaguerreEntry N (N+S-1) m 0)
          (hankelVandermonde N ^ 2) := by
  rw [proposal_shiftedFiniteMoment_eq_integerLaguerreMultitimeJet_ratio n N S hN t ht hs,
    hankelPolynomialFunctional_vandermonde_sq_mul_jetPowers, hankelPolynomialFunctional_vandermonde_sq,
    mul_div_mul_left _ _ (by exact_mod_cast Nat.factorial_ne_zero N)]


/-- The base finite characteristic function is the normalized polynomial
functional of the Vandermonde square. -/
theorem proposal_finitePhi_eq_hankelPolynomialFunctional (N S : ℕ) (hN : 0 < N)
    (t : ℝ) (ht : 0 ≤ t) :
    Proposal.finitePhi N (S : ℂ) t =
      hankelPolynomialFunctional (fun m => integerLaguerreEntry N (N+S-1) m (t : ℂ))
        (hankelVandermonde N ^ 2) /
      hankelPolynomialFunctional (fun m => integerLaguerreEntry N (N+S-1) m 0)
        (hankelVandermonde N ^ 2) := by
  rw [proposal_finitePhi_eq_normalizedFourierTrace,
    normalizedFourierTrace_eq_integerLaguerreHankel_ratio N S hN t ht,
    hankelPolynomialFunctional_vandermonde_sq, hankelPolynomialFunctional_vandermonde_sq,
    mul_div_mul_left _ _ (by exact_mod_cast Nat.factorial_ne_zero N)]


/-- On the positive first-time axis, derivatives of the normalized finite
characteristic are obtained by inserting powers of its first-time multiplier. -/
theorem iteratedDeriv_proposal_finitePhi_eq_hankelPolynomialFunctional
    (N S : ℕ) (hN : 0 < N) (j : ℕ) (t : ℝ) (ht : 0 < t) :
    iteratedDeriv j (Proposal.finitePhi N (S : ℂ)) t =
      hankelPolynomialFunctional (fun m => integerLaguerreEntry N (N+S-1) m (t : ℂ))
        (hankelFirstTimeMultiplier N ^ j * hankelVandermonde N ^ 2) /
      hankelPolynomialFunctional (fun m => integerLaguerreEntry N (N+S-1) m 0)
        (hankelVandermonde N ^ 2) := by
  let f (u : ℝ) := hankelPolynomialFunctional (fun m => integerLaguerreEntry N (N+S-1) m (u : ℂ))
    (hankelVandermonde N ^ 2)
  let Z := hankelPolynomialFunctional (fun m => integerLaguerreEntry N (N+S-1) m 0)
    (hankelVandermonde N ^ 2)
  have he : Proposal.finitePhi N (S : ℂ) =ᶠ[𝓝 t] fun u => f u / Z := by
    filter_upwards [Ioi_mem_nhds ht] with u hu
    exact proposal_finitePhi_eq_hankelPolynomialFunctional N S hN u (le_of_lt hu)
  rw [he.iteratedDeriv_eq j]
  simp only [div_eq_mul_inv, iteratedDeriv_mul_const_field]
  dsimp only [f]
  rw [iteratedDeriv_hankelPolynomialFunctional_integerLaguerre hN]

end ExchangeableArrays

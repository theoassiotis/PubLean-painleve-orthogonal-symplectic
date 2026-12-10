import ExchangeableArrays.IntegerLaguerreFourier
import ExchangeableArrays.ApplicationConventions
import JointMoments.FiniteCharacteristicHankel
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The finite higher-time Hankel jet for Proposition 4.2. Each labeled
differentiation chooses a column. Its order is added to that column's entry
index, and its time contributes one factor of `N⁻¹`. -/

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace ExchangeableArrays

/-- Labels for the individual higher-time differentiations. -/
abbrev HankelJetLabels {l : ℕ} (n : Fin l → ℕ) := Σ q : Fin l, Fin (n q)

/-- The total order of the labels assigned to a column. -/
def assignedHankelColumnDegree {A J : Type*} [Fintype A] [DecidableEq J]
    (order : A → ℕ) (ρ : A → J) (j : J) : ℕ :=
  ∑ a, if ρ a = j then order a else 0

/-- The total index shift assigned to a column for the higher-time jet. -/
def hankelJetColumnDegree {l N : ℕ} {n : Fin l → ℕ}
    (ρ : HankelJetLabels n → Fin N) (j : Fin N) : ℕ :=
  assignedHankelColumnDegree (fun a => a.1.val + 2) ρ j

theorem sum_hankelJetColumnDegree {l N : ℕ} {n : Fin l → ℕ}
    (ρ : HankelJetLabels n → Fin N) :
    ∑ j, hankelJetColumnDegree ρ j = shiftedWeightedDegree n := by
  classical
  unfold hankelJetColumnDegree assignedHankelColumnDegree shiftedWeightedDegree
  rw [Finset.sum_comm, Fintype.sum_sigma]
  simp [mul_comm]

theorem hankelJetColumnDegree_le {l N : ℕ} {n : Fin l → ℕ}
    (ρ : HankelJetLabels n → Fin N) (j : Fin N) :
    hankelJetColumnDegree ρ j ≤ shiftedWeightedDegree n := by
  rw [← sum_hankelJetColumnDegree ρ]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)

/-- The normalized-time mixed jet of the integer Hankel determinant. -/
def integerLaguerreMultitimeJet {l : ℕ} (n : Fin l → ℕ) (N d : ℕ) (t : ℂ) : ℂ :=
  ((N : ℂ) ^ shiftedTotalMultiplicity n)⁻¹ *
    ∑ ρ : HankelJetLabels n → Fin N,
      (Matrix.of fun i j : Fin N =>
        integerLaguerreEntry N d (i.val + j.val + hankelJetColumnDegree ρ j) t).det

private theorem prod_pow_assignedHankelColumnDegree
    {A J R : Type*} [Fintype A] [Fintype J] [DecidableEq J] [CommMonoid R]
    (order : A → ℕ) (ρ : A → J) (σ : Equiv.Perm J) (z : J → R) :
    (∏ i, z i ^ assignedHankelColumnDegree order ρ (σ i)) =
      ∏ a, z (σ.symm (ρ a)) ^ order a := by
  classical
  simp only [assignedHankelColumnDegree, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro a _
  refine (Finset.prod_eq_single_of_mem (σ.symm (ρ a)) (Finset.mem_univ _) ?_).trans ?_
  · intro i _ hi
    have he : ρ a ≠ σ i := fun h => hi (σ.injective (h.symm.trans (σ.apply_symm_apply _).symm))
    rw [ite_eq_right he, pow_zero]
  · simp

private theorem prod_powerSum_eq_sum_assignedHankelColumns
    {A J R : Type*} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] [CommSemiring R]
    (order : A → ℕ) (σ : Equiv.Perm J) (z : J → R) :
    (∏ a : A, ∑ i : J, z i ^ order a) =
      ∑ ρ : A → J, ∏ i, z i ^ assignedHankelColumnDegree order ρ (σ i) := by
  classical
  calc
    _ = ∏ a : A, ∑ i : J, z (σ.symm i) ^ order a := by
      apply Finset.prod_congr rfl
      intro a _
      exact (Equiv.sum_comp σ.symm (fun i => z i ^ order a)).symm
    _ = _ := by
      rw [Fintype.prod_sum (fun a (i : J) => z (σ.symm i) ^ order a)]
      simp only [prod_pow_assignedHankelColumnDegree]

private theorem det_columns {J R : Type*} [Fintype J] [DecidableEq J] [CommRing R]
    (M : Matrix J J R) :
    M.det = ∑ σ : Equiv.Perm J, ((Equiv.Perm.sign σ : ℤ) : R) * ∏ i, M i (σ i) := by
  rw [← Matrix.det_transpose M, Matrix.det_apply']
  rfl

/-- Expanding a product of power sums by assigning each labeled factor to
a column of the determinant. Row weights pass through the same expansion. -/
theorem sum_det_assignedHankelColumns
    {A J R : Type*} [Fintype A] [DecidableEq A] [Fintype J] [DecidableEq J] [CommRing R]
    (orders : A → ℕ) (base : J → ℕ) (z w : J → R) :
    (∑ ρ : A → J, (Matrix.of fun i j : J =>
      z i ^ (base j + assignedHankelColumnDegree orders ρ j) * w i).det) =
      (Matrix.of fun i j : J => z i ^ base j).det * (∏ i, w i) *
        (∏ a : A, ∑ i : J, z i ^ orders a) := by
  classical
  simp only [det_columns, Matrix.of_apply, pow_add]
  rw [Finset.sum_comm, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Finset.prod_mul_distrib]
  rw [prod_powerSum_eq_sum_assignedHankelColumns orders σ z, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  ring

private def shiftedVandermonde {N : ℕ} (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.vandermonde (fun i => (x i : ℂ) - Complex.I)

private def weightedJetMatrix {l N : ℕ} {n : Fin l → ℕ}
    (ρ : HankelJetLabels n → Fin N) (w : ℝ → ℂ) (x : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => ((x i : ℂ) - Complex.I) ^ (j.val + hankelJetColumnDegree ρ j) * w (x i)

private theorem sum_det_weightedJetMatrix {l N : ℕ} (n : Fin l → ℕ)
    (w : ℝ → ℂ) (x : Fin N → ℝ) :
    (∑ ρ : HankelJetLabels n → Fin N, (weightedJetMatrix ρ w x).det) =
      (shiftedVandermonde x).det * (∏ i, w (x i)) * shiftedPowerProduct n x := by
  classical
  simpa [weightedJetMatrix, shiftedVandermonde, Matrix.vandermonde,
    shiftedPowerProduct, hankelJetColumnDegree, Fintype.prod_sigma] using
    sum_det_assignedHankelColumns
      (fun a : HankelJetLabels n => a.1.val + 2) Fin.val
      (fun i : Fin N => (x i : ℂ) - Complex.I) (fun i => w (x i))

private theorem integrable_det_product_weightedJetMatrix {l N : ℕ} {n : Fin l → ℕ}
    (ρ : HankelJetLabels n → Fin N) (w : ℝ → ℂ)
    (h : ∀ i j : Fin N, Integrable (fun x : ℝ =>
      ((x : ℂ) - Complex.I) ^ (i.val + j.val + hankelJetColumnDegree ρ j) * w x)) :
    Integrable (fun x => (shiftedVandermonde x).det * (weightedJetMatrix ρ w x).det) := by
  classical
  simp only [det_columns, Finset.sum_mul, Finset.mul_sum]
  apply integrable_finsetSum
  intro σ _
  apply integrable_finsetSum
  intro τ _
  simp only [shiftedVandermonde, Matrix.vandermonde, weightedJetMatrix, Matrix.of_apply]
  convert (Integrable.fintype_prod (fun i => h (τ i) (σ i))).const_mul
    (((Equiv.Perm.sign σ : ℤ) : ℂ) * ((Equiv.Perm.sign τ : ℤ) : ℂ)) using 1
  funext x
  simp only [add_assoc, pow_add, Finset.prod_mul_distrib]
  ring

private theorem det_scaled_moments {l N : ℕ} {n : Fin l → ℕ}
    (ρ : HankelJetLabels n → Fin N) (ψ : ℕ → ℂ) (c a : ℂ) :
    (Matrix.of fun i j : Fin N =>
      a * c ^ (i.val + j.val + hankelJetColumnDegree ρ j) *
        ψ (i.val + j.val + hankelJetColumnDegree ρ j)).det =
      a ^ N * c ^ (N * (N-1) + shiftedWeightedDegree n) *
        (Matrix.of fun i j : Fin N => ψ (i.val + j.val + hankelJetColumnDegree ρ j)).det := by
  let M := Matrix.of fun i j : Fin N => ψ (i.val + j.val + hankelJetColumnDegree ρ j)
  let R := fun i : Fin N => a * c ^ i.val
  let C := fun j : Fin N => c ^ (j.val + hankelJetColumnDegree ρ j)
  have hEq : (Matrix.of fun i j : Fin N =>
      a * c ^ (i.val + j.val + hankelJetColumnDegree ρ j) *
        ψ (i.val + j.val + hankelJetColumnDegree ρ j)) =
      Matrix.of (fun i j => R i * (Matrix.of (fun i j => C j * M i j)) i j) := by
    ext i j
    simp only [M, R, C, Matrix.of_apply, pow_add]
    ring
  rw [hEq, Matrix.det_mul_column, Matrix.det_mul_row]
  have hSum : (∑ i : Fin N, i.val) + (∑ j : Fin N, j.val) = N*(N-1) := by
    have hRange : (∑ i : Fin N, i.val) = ∑ i ∈ Finset.range N, i := Fin.sum_univ_eq_sum_range id N
    rw [← Nat.mul_two, hRange, Finset.sum_range_id_mul_two]
  change (∏ i, a * c ^ (i : Fin N).val) *
      ((∏ j, c ^ ((j : Fin N).val + hankelJetColumnDegree ρ j)) * M.det) = _
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib,
    sum_hankelJetColumnDegree, ← mul_assoc, mul_assoc (a ^ N), ← pow_add, ← Nat.add_assoc, hSum]


private theorem det_shiftedVandermonde_sq {N : ℕ} (x : Fin N → ℝ) :
    (shiftedVandermonde x).det ^ 2 = (squaredVandermonde x : ℂ) := by
  rw [squaredVandermonde, Complex.ofReal_pow]
  congr 1
  simp only [shiftedVandermonde, Matrix.det_vandermonde, Complex.ofReal_prod, Complex.ofReal_sub]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  ring

private theorem shiftedFourierIntegrand_eq {l N : ℕ} (n : Fin l → ℕ) (S : ℕ)
    (hN : 0 < N) (t : ℝ) (x : Fin N → ℝ) :
    shiftedFourierObservable n t x * complexCauchyDensityWeight N (S : ℂ) x =
      (shiftedVandermonde x).det *
        ∑ ρ : HankelJetLabels n → Fin N, (weightedJetMatrix ρ (integerLaguerreFourierWeight (N+S-1) (t/(N : ℝ))) x).det := by
  rw [sum_det_weightedJetMatrix]
  have hW : (∏ i, integerLaguerreFourierWeight (N+S-1) (t/(N : ℝ)) (x i)) =
      Complex.exp (-Complex.I * (t : ℂ) * (normalizedRowTrace x : ℂ)) *
        ∏ i, ((1 + x i ^ 2 : ℝ) : ℂ) ^ (-(N : ℂ) - (S : ℂ)) := by
    unfold integerLaguerreFourierWeight
    rw [show N+S-1+1 = N+S by omega]
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, ← Complex.exp_sum,
      show -(N : ℂ) - (S : ℂ) = -((N+S : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_neg, Complex.cpow_natCast, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_pow]
    congr 2
    unfold normalizedRowTrace
    push_cast
    rw [← Finset.mul_sum, div_eq_mul_inv]
    ring
  rw [hW]
  unfold shiftedFourierObservable complexCauchyDensityWeight
  rw [← det_shiftedVandermonde_sq, pow_two]
  ac_rfl

/-- The constant from Andréief and the scalar Fourier transform. -/
def integerLaguerreHankelScale (N S : ℕ) : ℂ :=
  (N.factorial : ℂ) * integerLaguerreFourierScale (N+S-1)^N *
    (-2*Complex.I)^(N*(N-1))

/-- The unnormalized form of Proposition 4.2 in rank-scaled time.
The degree bound ensures integrability of every term in the column expansion. -/
theorem shiftedFourierMoment_eq_integerLaguerreMultitimeJet {l : ℕ}
    (n : Fin l → ℕ) (N S : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t)
    (hs : shiftedWeightedDegree n < 2*S+1) :
    shiftedFourierMoment n N (S : ℂ) t =
      integerLaguerreHankelScale N S * (-2*Complex.I)^shiftedWeightedDegree n *
        (N : ℂ)^shiftedTotalMultiplicity n * integerLaguerreMultitimeJet n N (N+S-1) (t : ℂ) := by
  classical
  let a := integerLaguerreFourierScale (N+S-1)
  let ψ := fun m => integerLaguerreEntry N (N+S-1) m (t : ℂ)
  let w := integerLaguerreFourierWeight (N+S-1) (t/(N : ℝ))
  have hdegree (ρ : HankelJetLabels n → Fin N) (i j : Fin N) :
      i.val + j.val + hankelJetColumnDegree ρ j < 2*(N+S-1)+1 := by
    have hi := i.isLt
    have hj := j.isLt
    have he := hankelJetColumnDegree_le ρ j
    omega
  have hIntegrable (ρ : HankelJetLabels n → Fin N) :
      Integrable (fun x => (shiftedVandermonde x).det * (weightedJetMatrix ρ w x).det) :=
    integrable_det_product_weightedJetMatrix ρ w (fun i j => integrable_integerLaguerreFourierPower _ _ _ (hdegree ρ i j))
  have hAnd (ρ : HankelJetLabels n → Fin N) :
      (∫ x : Fin N → ℝ, (shiftedVandermonde x).det * (weightedJetMatrix ρ w x).det) =
        (N.factorial : ℂ) *
          (a^N * (-2*Complex.I)^(N*(N-1) + shiftedWeightedDegree n) *
            (Matrix.of fun i j : Fin N => ψ (i.val+j.val+hankelJetColumnDegree ρ j)).det) := by
    let f : Fin N → ℝ → ℂ := fun i x => ((x : ℂ) - Complex.I)^i.val
    let g : Fin N → ℝ → ℂ := fun j x =>
      ((x : ℂ) - Complex.I)^(j.val + hankelJetColumnDegree ρ j) * w x
    have hProd (i j : Fin N) (x : ℝ) :
        f i x * g j x = ((x : ℂ) - Complex.I)^(i.val+j.val+hankelJetColumnDegree ρ j) * w x := by
      simp only [f, g, add_assoc, pow_add, mul_assoc]
    have hfg (i j : Fin N) : Integrable (fun x => f i x * g j x) := by
      simp only [hProd]
      exact integrable_integerLaguerreFourierPower _ _ _ (hdegree ρ i j)
    have hAndreief := JointMoments.complex_andreief volume f g hfg
    rw [← volume_pi] at hAndreief
    have hEntry (i j : Fin N) : (∫ x, f i x * g j x) =
        a * (-2*Complex.I)^(i.val+j.val+hankelJetColumnDegree ρ j) *
          ψ (i.val+j.val+hankelJetColumnDegree ρ j) := by
      simp only [hProd]
      exact integral_integerLaguerreFourierPower_eq_entry _ _ _ _ ht (hdegree ρ i j)
    simp only [hEntry] at hAndreief
    change _ = (N.factorial : ℂ) * (Matrix.of fun i j : Fin N =>
      a * (-2*Complex.I)^(i.val+j.val+hankelJetColumnDegree ρ j) *
        ψ (i.val+j.val+hankelJetColumnDegree ρ j)).det at hAndreief
    rw [det_scaled_moments] at hAndreief
    exact hAndreief
  unfold shiftedFourierMoment
  simp only [shiftedFourierIntegrand_eq n S hN, Finset.mul_sum]
  rw [integral_finsetSum _ (fun ρ _ => hIntegrable ρ)]
  simp only [hAnd, ← Finset.mul_sum]
  unfold integerLaguerreMultitimeJet integerLaguerreHankelScale
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [pow_add]
  simp only [mul_assoc]
  rw [← mul_assoc ((N : ℂ)^shiftedTotalMultiplicity n),
    mul_inv_cancel₀ (pow_ne_zero _ hN'), one_mul]


/-- The jet with no higher differentiations is the empty-partition determinant. -/
theorem integerLaguerreMultitimeJet_zero (l N d : ℕ) (t : ℂ) :
    integerLaguerreMultitimeJet (fun _ : Fin l => 0) N d t =
      shiftedHankelDet (fun m => integerLaguerreEntry N d m t) N emptyHankelPartition := by
  classical
  let : IsEmpty (HankelJetLabels (fun _ : Fin l => 0)) := ⟨fun a => Fin.elim0 a.2⟩
  let : Unique (HankelJetLabels (fun _ : Fin l => 0) → Fin N) :=
    ⟨⟨fun a => isEmptyElim a⟩, fun f => funext fun a => isEmptyElim a⟩
  simp [integerLaguerreMultitimeJet, shiftedTotalMultiplicity, hankelJetColumnDegree, assignedHankelColumnDegree,
    shiftedHankelDet, shiftedHankelMatrix, HankelPartition.length,
    shiftedHankelIndex, HankelPartition.part, emptyHankelPartition]

/-- The rank-scaled integer characteristic integral is the unshifted Hankel determinant. -/
theorem fourierTraceIntegral_eq_integerLaguerreHankel (N S : ℕ) (hN : 0 < N)
    (t : ℝ) (ht : 0 ≤ t) :
    fourierTraceIntegral N (S : ℂ) t = integerLaguerreHankelScale N S *
      shiftedHankelDet (fun m => integerLaguerreEntry N (N+S-1) m (t : ℂ)) N
        emptyHankelPartition := by
  have h := shiftedFourierMoment_eq_integerLaguerreMultitimeJet
    (fun _ : Fin 0 => 0) N S hN t ht (by simp [shiftedWeightedDegree])
  simpa [shiftedFourierMoment, shiftedFourierObservable, shiftedPowerProduct,
    fourierTraceIntegral, shiftedWeightedDegree, shiftedTotalMultiplicity,
    integerLaguerreMultitimeJet_zero] using h

/-- The zero-time Hankel determinant supplies the same normalization for every jet. -/
theorem complexCauchyNormalizer_eq_integerLaguerreHankel (N S : ℕ) (hN : 0 < N) :
    complexCauchyNormalizer N (S : ℂ) = integerLaguerreHankelScale N S *
      shiftedHankelDet (fun m => integerLaguerreEntry N (N+S-1) m 0) N emptyHankelPartition := by
  have h := fourierTraceIntegral_eq_integerLaguerreHankel N S hN 0 le_rfl
  have h0 := integral_complexCauchyDensityWeight N (S : ℂ)
    (by
      rw [Complex.natCast_re]
      exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg S))
  simpa [fourierTraceIntegral, h0] using h

/-- The normalized Fourier characteristic is the ratio of the rank-scaled
integer Hankel determinant to its value at zero. -/
theorem normalizedFourierTrace_eq_integerLaguerreHankel_ratio (N S : ℕ) (hN : 0 < N)
    (t : ℝ) (ht : 0 ≤ t) :
    normalizedFourierTrace N (S : ℂ) t =
      shiftedHankelDet (fun m => integerLaguerreEntry N (N+S-1) m (t : ℂ)) N emptyHankelPartition /
        shiftedHankelDet (fun m => integerLaguerreEntry N (N+S-1) m 0) N emptyHankelPartition := by
  have hZ := complexCauchyNormalizer_ne_zero N (S : ℂ) (by
      rw [Complex.natCast_re]
      exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg S))
  rw [complexCauchyNormalizer_eq_integerLaguerreHankel N S hN] at hZ
  rw [normalizedFourierTrace, fourierTraceIntegral_eq_integerLaguerreHankel N S hN t ht,
    complexCauchyNormalizer_eq_integerLaguerreHankel N S hN, mul_div_mul_left _ _ (left_ne_zero_of_mul hZ)]

/-- Proposition 4.2 with all higher times scaled by the rank and with the
normalization of the finite application statement. -/
theorem proposal_shiftedFiniteMoment_eq_integerLaguerreMultitimeJet_ratio {l : ℕ}
    (n : Fin l → ℕ) (N S : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 ≤ t)
    (hs : shiftedWeightedDegree n < 2*S+1) :
    Proposal.shiftedFiniteMoment n N (S : ℂ) t =
      integerLaguerreMultitimeJet n N (N+S-1) (t : ℂ) /
        shiftedHankelDet (fun m => integerLaguerreEntry N (N+S-1) m 0) N emptyHankelPartition := by
  let W := shiftedWeightedDegree n
  let B := shiftedTotalMultiplicity n
  let c := (-2 * Complex.I : ℂ)
  have hc : c ≠ 0 := by simp [c, Complex.I_ne_zero]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hZ := complexCauchyNormalizer_ne_zero N (S : ℂ) (by
      rw [Complex.natCast_re]
      exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg S))
  rw [complexCauchyNormalizer_eq_integerLaguerreHankel N S hN] at hZ
  rw [proposal_shiftedFiniteMoment_eq_normalizedShiftedFourier, normalizedShiftedFourier,
    shiftedFourierMoment_eq_integerLaguerreMultitimeJet n N S hN t ht hs,
    complexCauchyNormalizer_eq_integerLaguerreHankel N S hN]
  let a := integerLaguerreHankelScale N S
  let J := integerLaguerreMultitimeJet n N (N+S-1) (t : ℂ)
  let D := shiftedHankelDet (fun m => integerLaguerreEntry N (N+S-1) m 0) N emptyHankelPartition
  change c⁻¹ ^ W / (N : ℂ)^B * (a * c^W * (N : ℂ)^B * J / (a*D)) = J/D
  rw [inv_pow, mul_assoc a, mul_assoc a, mul_div_mul_left _ _ (left_ne_zero_of_mul hZ)]
  simp only [div_eq_mul_inv, mul_assoc]
  rw [mul_left_comm (((N : ℂ)^B)⁻¹), ← mul_assoc ((c^W)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ hc),
    one_mul, ← mul_assoc (((N : ℂ)^B)⁻¹), inv_mul_cancel₀ (pow_ne_zero _ hN'), one_mul]
end ExchangeableArrays

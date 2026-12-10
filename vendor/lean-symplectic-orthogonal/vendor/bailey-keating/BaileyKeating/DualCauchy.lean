import BaileyKeating.RectanglePartitions

/-!
# The finite dual Cauchy determinant identity

Bump–Gamburd (46) after multiplying by the two Weyl denominators. The sum
is indexed by the literal rectangular partitions and their printed conjugate
complements. This determinant identity holds at coincident variables too.
No totalised determinant quotient is used to define a character.
-/

noncomputable section

namespace BaileyKeating.TypeC

open Matrix Finset RectanglePartition

variable {K : Type*} [Field K] {k n : ℕ}

/-- The numerator determinant matrix in the type-C Weyl character formula (43). -/
def characterAlternant (lam : RectanglePartition k n) (x : Fin k → Kˣ) :
    Matrix (Fin k) (Fin k) K :=
  .of fun i j => (x j : K) ^ ((lam.val i).val + k - i.val) -
    ((x j : K)⁻¹) ^ ((lam.val i).val + k - i.val)

theorem firstMinor_weylDenominator (lam : RectanglePartition k n)
    (x : Fin k → Kˣ) (t : Fin n → Kˣ) :
    lam.selection.firstMinor (weylDenominator (Fin.append x t)) = characterAlternant lam x := by
  ext i j
  simp only [Laplace.Selection.firstMinor, submatrix_apply, weylDenominator,
    Matrix.of_apply, Fin.append_left, selection_orderEmb, characterAlternant]
  have he : k + n - (lam.degree i).val = (lam.val i).val + k - i.val := by
    rw [degree_val]
    have := i.isLt
    have := (lam.val i).isLt
    omega
  rw [he]

theorem secondMinor_weylDenominator (lam : RectanglePartition k n)
    (x : Fin k → Kˣ) (t : Fin n → Kˣ) :
    lam.selection.secondMinor (weylDenominator (Fin.append x t)) =
      characterAlternant lam.complement t := by
  ext i j
  simp only [Laplace.Selection.secondMinor, submatrix_apply, weylDenominator,
    Matrix.of_apply, Fin.append_right, characterAlternant]
  have he : k + n - (lam.selection.valᶜ.orderEmbOfFin lam.selection.card_compl i).val =
      (lam.complement.val i).val + n - i.val := by
    rw [complement_degree]
    have := i.isLt
    have := (lam.complement.val i).isLt
    omega
  rw [he]

/-- The finite dual Cauchy identity in alternants, valid without noncollision assumptions. -/
theorem dualCauchy_alternants (x : Fin k → Kˣ) (t : Fin n → Kˣ) :
    (weylDenominator x).det * (weylDenominator t).det *
        (∏ i, ∏ j, (spectralCoordinate x i - spectralCoordinate t j)) =
      ∑ lam : RectanglePartition k n,
        (-1 : K) ^ lam.complement.size * (characterAlternant lam x).det *
          (characterAlternant lam.complement t).det := by
  rw [← weylDenominator_append, Laplace.det_eq_sum_minors,
    ← Equiv.sum_comp (RectanglePartition.selectionEquiv k n)]
  apply sum_congr rfl
  intro lam _
  change (Equiv.Perm.sign lam.selection.shuffle : ℤ) *
      (lam.selection.firstMinor (weylDenominator (Fin.append x t))).det *
        (lam.selection.secondMinor (weylDenominator (Fin.append x t))).det = _
  rw [firstMinor_weylDenominator, secondMinor_weylDenominator, selection_shuffle_sign]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one]

/-- The determinant-ratio version, on the locus where the actual denominators are nonzero. -/
theorem dualCauchy_alternant_div (x : Fin k → Kˣ) (t : Fin n → Kˣ)
    (hx : (weylDenominator x).det ≠ 0) (ht : (weylDenominator t).det ≠ 0) :
    (∏ i, ∏ j, (spectralCoordinate x i - spectralCoordinate t j)) =
      ∑ lam : RectanglePartition k n,
        (-1 : K) ^ lam.complement.size *
          ((characterAlternant lam x).det / (weylDenominator x).det) *
          ((characterAlternant lam.complement t).det / (weylDenominator t).det) := by
  apply (mul_left_cancel₀ (mul_ne_zero hx ht))
  rw [dualCauchy_alternants, mul_sum]
  apply sum_congr rfl
  intro lam _
  field_simp

theorem weylDenominator_neg_det {m : ℕ} (x : Fin m → Kˣ) :
    (weylDenominator (fun i => -x i)).det =
      (-1 : K) ^ (∑ i : Fin m, (m - i.val)) * (weylDenominator x).det := by
  have hm : weylDenominator (fun i => -x i) =
      Matrix.of (fun i j => (-1 : K) ^ (m - i.val) * weylDenominator x i j) := by
    ext i j
    simp only [weylDenominator, Matrix.of_apply, Units.val_neg, inv_neg]
    rw [neg_pow (x j : K), neg_pow ((x j : K)⁻¹)]
    ring
  rw [hm, Matrix.det_mul_column, prod_pow_eq_pow_sum]

theorem characterAlternant_neg_det (lam : RectanglePartition k n) (x : Fin k → Kˣ) :
    (characterAlternant lam (fun i => -x i)).det =
      (-1 : K) ^ lam.size * (-1 : K) ^ (∑ i : Fin k, (k - i.val)) *
        (characterAlternant lam x).det := by
  have hm : characterAlternant lam (fun i => -x i) =
      Matrix.of (fun i j =>
        ((-1 : K) ^ (lam.val i).val * (-1 : K) ^ (k - i.val)) *
          characterAlternant lam x i j) := by
    ext i j
    have he : (lam.val i).val + k - i.val = (lam.val i).val + (k - i.val) := by
      have := i.isLt
      omega
    simp only [characterAlternant, Matrix.of_apply, Units.val_neg, inv_neg]
    rw [neg_pow (x j : K), neg_pow ((x j : K)⁻¹)]
    simp only [he, pow_add]
    ring
  rw [hm, Matrix.det_mul_column, prod_mul_distrib, prod_pow_eq_pow_sum,
    prod_pow_eq_pow_sum]
  rfl

/-- The unsigned, plus-sign version used in Bump–Gamburd (50), in alternants. -/
theorem dualCauchy_alternants_plus (x : Fin k → Kˣ) (t : Fin n → Kˣ) :
    (weylDenominator x).det * (weylDenominator t).det *
        (∏ i, ∏ j, (spectralCoordinate x i + spectralCoordinate t j)) =
      ∑ lam : RectanglePartition k n,
        (characterAlternant lam x).det * (characterAlternant lam.complement t).det := by
  let c : K := (-1 : K) ^ (∑ i : Fin n, (n - i.val))
  have hc : c ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  apply mul_left_cancel₀ hc
  have hspec (j : Fin n) : spectralCoordinate (fun i => -t i) j = -spectralCoordinate t j := by
    simp only [spectralCoordinate, Units.val_neg, inv_neg, neg_add]
  have hsq (m : ℕ) : (-1 : K) ^ m * (-1 : K) ^ m = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  calc
    c * ((weylDenominator x).det * (weylDenominator t).det *
        (∏ i, ∏ j, (spectralCoordinate x i + spectralCoordinate t j))) =
        (weylDenominator x).det * (weylDenominator (fun i => -t i)).det *
          (∏ i, ∏ j, (spectralCoordinate x i - spectralCoordinate (fun i => -t i) j)) := by
      simp only [weylDenominator_neg_det, hspec, sub_neg_eq_add]
      dsimp [c]
      ring
    _ = ∑ lam : RectanglePartition k n,
        (-1 : K) ^ lam.complement.size * (characterAlternant lam x).det *
          (characterAlternant lam.complement (fun i => -t i)).det :=
      dualCauchy_alternants x (fun i => -t i)
    _ = c * ∑ lam : RectanglePartition k n,
        (characterAlternant lam x).det * (characterAlternant lam.complement t).det := by
      rw [mul_sum]
      apply sum_congr rfl
      intro lam _
      rw [characterAlternant_neg_det]
      calc
        _ = c * (((-1 : K) ^ lam.complement.size * (-1 : K) ^ lam.complement.size) *
            ((characterAlternant lam x).det * (characterAlternant lam.complement t).det)) := by
          dsimp [c]
          ring
        _ = _ := by rw [hsq, one_mul]

/-- Bump–Gamburd (50) as determinant ratios on their nonzero-denominator locus. -/
theorem dualCauchy_alternant_div_plus (x : Fin k → Kˣ) (t : Fin n → Kˣ)
    (hx : (weylDenominator x).det ≠ 0) (ht : (weylDenominator t).det ≠ 0) :
    (∏ i, ∏ j, (spectralCoordinate x i + spectralCoordinate t j)) =
      ∑ lam : RectanglePartition k n,
        ((characterAlternant lam x).det / (weylDenominator x).det) *
          ((characterAlternant lam.complement t).det / (weylDenominator t).det) := by
  apply (mul_left_cancel₀ (mul_ne_zero hx ht))
  rw [dualCauchy_alternants_plus, mul_sum]
  apply sum_congr rfl
  intro lam _
  field_simp

/-- The elementary factorisation preceding the Haar average in §5.1. -/
theorem characteristicFactors_eq_spectral (x : Fin k → Kˣ) (t : Fin n → Kˣ) :
    (∏ i, ∏ j, (1 + (x i : K) * (t j : K)) * (1 + (x i : K) * (t j : K)⁻¹)) =
      (∏ i, (x i : K)) ^ n *
        ∏ i, ∏ j, (spectralCoordinate x i + spectralCoordinate t j) := by
  have hpair (i : Fin k) (j : Fin n) :
      (1 + (x i : K) * (t j : K)) * (1 + (x i : K) * (t j : K)⁻¹) =
        (x i : K) * (spectralCoordinate x i + spectralCoordinate t j) := by
    unfold spectralCoordinate
    field_simp [Units.ne_zero (x i), Units.ne_zero (t j)]
    ring
  simp_rw [hpair, prod_mul_distrib, prod_const, card_fin]
  rw [← prod_pow]

/-- The finite characteristic-factor expansion underlying (52), before integration. -/
theorem dualCauchy_characteristicFactors (x : Fin k → Kˣ) (t : Fin n → Kˣ) :
    (weylDenominator x).det * (weylDenominator t).det *
        (∏ i, ∏ j, (1 + (x i : K) * (t j : K)) * (1 + (x i : K) * (t j : K)⁻¹)) =
      (∏ i, (x i : K)) ^ n *
        ∑ lam : RectanglePartition k n,
          (characterAlternant lam x).det * (characterAlternant lam.complement t).det := by
  rw [characteristicFactors_eq_spectral]
  calc
    _ = (∏ i, (x i : K)) ^ n *
        ((weylDenominator x).det * (weylDenominator t).det *
          ∏ i, ∏ j, (spectralCoordinate x i + spectralCoordinate t j)) := by ring
    _ = _ := by rw [dualCauchy_alternants_plus]

end BaileyKeating.TypeC

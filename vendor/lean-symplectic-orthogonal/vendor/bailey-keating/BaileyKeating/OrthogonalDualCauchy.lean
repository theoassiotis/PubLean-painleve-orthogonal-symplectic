import BaileyKeating.OrthogonalWeylDenominator
import BaileyKeating.RectanglePartitions

/-! # Type-D finite dual Cauchy identity

The constant cosine is normalized to one in every minor. This separates the
zero-last-part normalization from the positive-last-part normalization. The
theorem here is a division-free determinant identity; identifying its minors
with the literal signed GT sums remains separate.
-/

noncomputable section
namespace BaileyKeating.TypeD
open Matrix Finset TypeC TypeC.RectanglePartition

variable {K : Type*} [Field K] {k n : ℕ}

def characterDegree (lam : RectanglePartition k n) (i : Fin k) : ℕ :=
  (lam.val i).val + k - 1 - i.val

def spectralCharacterAlternant (lam : RectanglePartition k n) (y : Fin k → K) :
    Matrix (Fin k) (Fin k) K :=
  .of fun i j => (cosinePolynomial K (characterDegree lam i)).eval (y j)

def characterAlternant (lam : RectanglePartition k n) (x : Fin k → Kˣ) :
    Matrix (Fin k) (Fin k) K :=
  .of fun i j => normalizedLaurentPower (characterDegree lam i) (x j)

theorem characterAlternant_eq_spectral (lam : RectanglePartition k n) (x : Fin k → Kˣ) :
    characterAlternant lam x = spectralCharacterAlternant lam (spectralCoordinate x) := by
  ext i j
  exact (cosinePolynomial_eval _ (x j)).symm

def printedCharacterAlternant (lam : RectanglePartition k n) (x : Fin k → Kˣ) :
    Matrix (Fin k) (Fin k) K :=
  .of fun i j => (x j : K)^(characterDegree lam i) + ((x j : K)⁻¹)^(characterDegree lam i)

theorem characterDegree_last {m : ℕ} (lam : RectanglePartition (m+1) n) :
    characterDegree lam (Fin.last m) = (lam.val (Fin.last m)).val := by
  unfold characterDegree
  simp only [Fin.val_last]
  omega

theorem characterDegree_castSucc_pos {m : ℕ} (lam : RectanglePartition (m+1) n) (i : Fin m) :
    0 < characterDegree lam i.castSucc := by
  unfold characterDegree
  have := i.isLt
  simp only [Fin.coe_castSucc]
  omega

theorem printedCharacterAlternant_det {m : ℕ} (lam : RectanglePartition (m+1) n)
    (x : Fin (m+1) → Kˣ) :
    (printedCharacterAlternant lam x).det =
      (if (lam.val (Fin.last m)).val = 0 then 2 else 1) * (characterAlternant lam x).det := by
  have hm : printedCharacterAlternant lam x = Matrix.of (fun i j =>
      (if characterDegree lam i = 0 then (2 : K) else 1) * characterAlternant lam x i j) := by
    ext i j
    simp only [printedCharacterAlternant, characterAlternant, normalizedLaurentPower, of_apply]
    split <;> simp_all [one_add_one_eq_two]
  rw [hm, Matrix.det_mul_column]
  congr 1
  rw [Fin.prod_univ_castSucc]
  have h (i : Fin m) : characterDegree lam i.castSucc ≠ 0 :=
    Nat.ne_of_gt (characterDegree_castSucc_pos lam i)
  simp only [h, if_false, prod_const_one, characterDegree_last, one_mul]

/-- The two source normalizations, without dividing by a possibly zero determinant. -/
theorem printedCharacterAlternant_normalization {m : ℕ} (lam : RectanglePartition (m+1) n)
    (x : Fin (m+1) → Kˣ) :
    (weylDenominator x).det * (characterAlternant lam x).det =
      (if (lam.val (Fin.last m)).val = 0 then 1 else 2) *
        (printedCharacterAlternant lam x).det * (normalizedDenominator x).det := by
  rw [weylDenominator_det, if_neg (Nat.succ_ne_zero m), printedCharacterAlternant_det]
  split_ifs <;> ring

theorem printedCharacterAlternant_div {m : ℕ} (lam : RectanglePartition (m+1) n)
    (x : Fin (m+1) → Kˣ) (hx : (weylDenominator x).det ≠ 0) :
    (characterAlternant lam x).det / (normalizedDenominator x).det =
      (if (lam.val (Fin.last m)).val = 0 then 1 else 2) *
        ((printedCharacterAlternant lam x).det / (weylDenominator x).det) := by
  have hn : (normalizedDenominator x).det ≠ 0 := by
    rw [weylDenominator_det] at hx
    exact (mul_ne_zero_iff.mp hx).2
  have h := printedCharacterAlternant_normalization lam x
  apply (div_eq_iff hn).mpr
  apply mul_left_cancel₀ hx
  calc
    _ = (if (lam.val (Fin.last m)).val = 0 then 1 else 2) *
        (printedCharacterAlternant lam x).det * (normalizedDenominator x).det := h
    _ = _ := by field_simp

theorem firstMinor_normalizedDenominator (lam : RectanglePartition k n)
    (x : Fin k → Kˣ) (t : Fin n → Kˣ) :
    lam.selection.firstMinor (normalizedDenominator (Fin.append x t)) = characterAlternant lam x := by
  ext i j
  simp only [Laplace.Selection.firstMinor, submatrix_apply, normalizedDenominator,
    of_apply, Fin.append_left, selection_orderEmb, characterAlternant]
  have he : k + n - 1 - (lam.degree i).val = characterDegree lam i := by
    rw [degree_val, characterDegree]
    have := i.isLt
    have := (lam.val i).isLt
    omega
  rw [he]

theorem secondMinor_normalizedDenominator (lam : RectanglePartition k n)
    (x : Fin k → Kˣ) (t : Fin n → Kˣ) :
    lam.selection.secondMinor (normalizedDenominator (Fin.append x t)) =
      characterAlternant lam.complement t := by
  ext i j
  simp only [Laplace.Selection.secondMinor, submatrix_apply, normalizedDenominator,
    of_apply, Fin.append_right, characterAlternant]
  have he : k + n - 1 - (lam.selection.valᶜ.orderEmbOfFin lam.selection.card_compl i).val =
      characterDegree lam.complement i := by
    rw [complement_degree, characterDegree]
    have := i.isLt
    have := (lam.complement.val i).isLt
    omega
  rw [he]

/-- All ranks and all parameters, including collisions; no quotient is taken. -/
theorem dualCauchy_alternants (x : Fin k → Kˣ) (t : Fin n → Kˣ) :
    (normalizedDenominator x).det * (normalizedDenominator t).det *
        (∏ i, ∏ j, (spectralCoordinate x i - spectralCoordinate t j)) =
      ∑ lam : RectanglePartition k n,
        (-1 : K)^lam.complement.size * (characterAlternant lam x).det *
          (characterAlternant lam.complement t).det := by
  rw [← normalizedDenominator_append, Laplace.det_eq_sum_minors,
    ← Equiv.sum_comp (RectanglePartition.selectionEquiv k n)]
  apply sum_congr rfl
  intro lam _
  change (Equiv.Perm.sign lam.selection.shuffle : ℤ) *
      (lam.selection.firstMinor (normalizedDenominator (Fin.append x t))).det *
        (lam.selection.secondMinor (normalizedDenominator (Fin.append x t))).det = _
  rw [firstMinor_normalizedDenominator, secondMinor_normalizedDenominator, selection_shuffle_sign]
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
    Int.cast_neg, Int.cast_one]

theorem normalizedLaurentPower_neg (d : ℕ) (x : Kˣ) :
    normalizedLaurentPower d (-x) = (-1 : K)^d * normalizedLaurentPower d x := by
  by_cases hd : d = 0
  · simp [hd, normalizedLaurentPower]
  · simp only [normalizedLaurentPower, hd, if_false, Units.val_neg, inv_neg]
    rw [neg_pow (x : K), neg_pow ((x : K)⁻¹)]
    ring

theorem normalizedDenominator_neg_det {m : ℕ} (x : Fin m → Kˣ) :
    (normalizedDenominator (fun i => -x i)).det =
      (-1 : K)^(∑ i : Fin m, (m - 1 - i.val)) * (normalizedDenominator x).det := by
  have hm : normalizedDenominator (fun i => -x i) = Matrix.of (fun i j =>
      (-1 : K)^(m - 1 - i.val) * normalizedDenominator x i j) := by
    ext i j
    exact normalizedLaurentPower_neg _ _
  rw [hm, Matrix.det_mul_column, prod_pow_eq_pow_sum]

theorem characterAlternant_neg_det (lam : RectanglePartition k n) (x : Fin k → Kˣ) :
    (characterAlternant lam (fun i => -x i)).det =
      (-1 : K)^lam.size * (-1 : K)^(∑ i : Fin k, (k - 1 - i.val)) *
        (characterAlternant lam x).det := by
  have hm : characterAlternant lam (fun i => -x i) = Matrix.of (fun i j =>
      ((-1 : K)^(lam.val i).val * (-1 : K)^(k - 1 - i.val)) * characterAlternant lam x i j) := by
    ext i j
    change normalizedLaurentPower _ (-x j) = _
    rw [normalizedLaurentPower_neg]
    have he : characterDegree lam i = (lam.val i).val + (k - 1 - i.val) := by
      unfold characterDegree
      have := i.isLt
      omega
    rw [he, pow_add]
    simp only [characterAlternant, of_apply, he]
  rw [hm, Matrix.det_mul_column, prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum]
  rfl

/-- The plus-sign form used before integrating a product of characteristic determinants. -/
theorem dualCauchy_alternants_plus (x : Fin k → Kˣ) (t : Fin n → Kˣ) :
    (normalizedDenominator x).det * (normalizedDenominator t).det *
        (∏ i, ∏ j, (spectralCoordinate x i + spectralCoordinate t j)) =
      ∑ lam : RectanglePartition k n,
        (characterAlternant lam x).det * (characterAlternant lam.complement t).det := by
  let c : K := (-1 : K)^(∑ i : Fin n, (n - 1 - i.val))
  have hc : c ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  apply mul_left_cancel₀ hc
  have hspec (j : Fin n) : spectralCoordinate (fun i => -t i) j = -spectralCoordinate t j := by
    simp only [spectralCoordinate, Units.val_neg, inv_neg, neg_add]
  have hsq (m : ℕ) : (-1 : K)^m * (-1 : K)^m = 1 := by
    rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  calc
    c * ((normalizedDenominator x).det * (normalizedDenominator t).det *
        (∏ i, ∏ j, (spectralCoordinate x i + spectralCoordinate t j))) =
        (normalizedDenominator x).det * (normalizedDenominator (fun i => -t i)).det *
          (∏ i, ∏ j, (spectralCoordinate x i - spectralCoordinate (fun i => -t i) j)) := by
      simp only [normalizedDenominator_neg_det, hspec, sub_neg_eq_add]
      dsimp [c]
      ring
    _ = ∑ lam : RectanglePartition k n,
        (-1 : K)^lam.complement.size * (characterAlternant lam x).det *
          (characterAlternant lam.complement (fun i => -t i)).det := dualCauchy_alternants x _
    _ = c * ∑ lam : RectanglePartition k n,
        (characterAlternant lam x).det * (characterAlternant lam.complement t).det := by
      rw [mul_sum]
      apply sum_congr rfl
      intro lam _
      rw [characterAlternant_neg_det]
      calc
        _ = c * (((-1 : K)^lam.complement.size * (-1 : K)^lam.complement.size) *
            ((characterAlternant lam x).det * (characterAlternant lam.complement t).det)) := by
          dsimp [c]
          ring
        _ = _ := by rw [hsq, one_mul]

theorem dualCauchy_alternant_div_plus (x : Fin k → Kˣ) (t : Fin n → Kˣ)
    (hx : (normalizedDenominator x).det ≠ 0) (ht : (normalizedDenominator t).det ≠ 0) :
    (∏ i, ∏ j, (spectralCoordinate x i + spectralCoordinate t j)) =
      ∑ lam : RectanglePartition k n,
        ((characterAlternant lam x).det / (normalizedDenominator x).det) *
          ((characterAlternant lam.complement t).det / (normalizedDenominator t).det) := by
  apply mul_left_cancel₀ (mul_ne_zero hx ht)
  rw [dualCauchy_alternants_plus, mul_sum]
  apply sum_congr rfl
  intro lam _
  field_simp

/-- The actual characteristic-factor expansion, before passing to group matrices. -/
theorem dualCauchy_characteristicFactors (x : Fin k → Kˣ) (t : Fin n → Kˣ) :
    (normalizedDenominator x).det * (normalizedDenominator t).det *
        (∏ i, ∏ j, (1 + (x i : K)*(t j : K)) * (1 + (x i : K)*(t j : K)⁻¹)) =
      (∏ i, (x i : K))^n *
        ∑ lam : RectanglePartition k n,
          (characterAlternant lam x).det * (characterAlternant lam.complement t).det := by
  have hpair (i : Fin k) (j : Fin n) :
      (1 + (x i : K)*(t j : K)) * (1 + (x i : K)*(t j : K)⁻¹) =
        (x i : K) * (spectralCoordinate x i + spectralCoordinate t j) := by
    unfold spectralCoordinate
    field_simp
    ring
  have hf : (∏ i, ∏ j, (1 + (x i : K)*(t j : K)) * (1 + (x i : K)*(t j : K)⁻¹)) =
      (∏ i, (x i : K))^n * ∏ i, ∏ j, (spectralCoordinate x i + spectralCoordinate t j) := by
    simp_rw [hpair, prod_mul_distrib, prod_const, card_fin]
    rw [← prod_pow]
  rw [hf]
  calc
    _ = (∏ i, (x i : K))^n * ((normalizedDenominator x).det *
        (normalizedDenominator t).det * ∏ i, ∏ j, (spectralCoordinate x i + spectralCoordinate t j)) := by ring
    _ = _ := by rw [dualCauchy_alternants_plus]

end BaileyKeating.TypeD

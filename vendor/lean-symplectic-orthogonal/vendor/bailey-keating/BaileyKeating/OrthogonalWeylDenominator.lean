import BaileyKeating.WeylDenominator

/-! # Type-D Weyl denominators with the constant column normalized

The monic cosine basis has degree-zero polynomial `1`, rather than `C₀ = 2`.
Its alternant is exactly the spectral Vandermonde. The source's unnormalized
cosine denominator is twice this determinant in positive rank. All determinant
identities here include coincident and reciprocal parameters.
-/

noncomputable section
namespace BaileyKeating.TypeD
open Matrix Finset Polynomial Polynomial.Chebyshev

variable {K : Type*} [Field K]

def cosinePolynomial (K : Type*) [CommRing K] (n : ℕ) : K[X] :=
  if n = 0 then 1 else Polynomial.Chebyshev.C K (n : ℤ)

@[simp] theorem cosinePolynomial_zero : cosinePolynomial K 0 = 1 := if_pos rfl

theorem C_monic_nat_succ (n : ℕ) :
    IsMonicOfDegree (Polynomial.Chebyshev.C K ((n + 1 : ℕ) : ℤ)) (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa only [Nat.zero_add, Nat.cast_one, C_one] using isMonicOfDegree_X K
  | one =>
    rw [show ((1 + 1 : ℕ) : ℤ) = 2 by norm_num, C_two]
    exact (isMonicOfDegree_X_pow K 2).sub (by norm_num)
  | more n h₀ h₁ =>
    rw [show ((n + 2 + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) + 2 by omega, C_add_two]
    rw [show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by omega]
    have hp := (isMonicOfDegree_X K).mul h₁
    rw [show 1 + (n + 2) = n + 2 + 1 by omega] at hp
    exact hp.sub (by rw [h₀.natDegree_eq]; omega)

theorem cosinePolynomial_monic (n : ℕ) : IsMonicOfDegree (cosinePolynomial K n) n := by
  cases n with
  | zero => norm_num
  | succ n =>
    rw [cosinePolynomial, if_neg (Nat.succ_ne_zero n)]
    exact C_monic_nat_succ n

theorem C_eval_laurent_nat (n : ℕ) (x : Kˣ) :
    (Polynomial.Chebyshev.C K (n : ℤ)).eval ((x : K) + (x : K)⁻¹) =
      (x : K)^n + ((x : K)⁻¹)^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num
  | one => simp
  | more n h₀ h₁ =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by omega, C_add_two]
    rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by omega]
    simp only [eval_sub, eval_mul, eval_X, h₀, h₁, pow_succ]
    field_simp
    ring

def normalizedLaurentPower (n : ℕ) (x : Kˣ) : K :=
  if n = 0 then 1 else (x : K)^n + ((x : K)⁻¹)^n

theorem cosinePolynomial_eval (n : ℕ) (x : Kˣ) :
    (cosinePolynomial K n).eval (TypeC.spectralCoordinate (fun _ : Fin 1 => x) 0) =
      normalizedLaurentPower n x := by
  by_cases hn : n = 0
  · simp [hn, normalizedLaurentPower]
  · simp only [cosinePolynomial, normalizedLaurentPower, hn, if_false]
    exact C_eval_laurent_nat n x

/-- Descending monic cosine polynomials, in arbitrary spectral coordinates. -/
def spectralDenominator {m : ℕ} (y : Fin m → K) : Matrix (Fin m) (Fin m) K :=
  .of fun i j => (cosinePolynomial K (m - 1 - i.val)).eval (y j)

theorem spectralDenominator_det {m : ℕ} (y : Fin m → K) :
    (spectralDenominator y).det = ∏ i, ∏ j ∈ Ioi i, (y i - y j) := by
  let v : Fin m → K := fun i => y i.rev
  let A : Matrix (Fin m) (Fin m) K :=
    .of fun i j => (cosinePolynomial K j.val).eval (v i)
  have hm : spectralDenominator y = A.transpose.submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp only [spectralDenominator, A, v, submatrix_apply, transpose_apply,
      of_apply, Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
    congr 2
    omega
  rw [hm, det_submatrix_equiv_self, det_transpose]
  have hd := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v
    (fun j => cosinePolynomial K j.val)
    (fun j => (cosinePolynomial_monic j.val).natDegree_eq)
    (fun j => (cosinePolynomial_monic j.val).monic)
  rw [← hd, det_vandermonde]
  exact TypeC.prod_Ioi_rev (fun i j => y j - y i)

def normalizedDenominator {m : ℕ} (x : Fin m → Kˣ) : Matrix (Fin m) (Fin m) K :=
  .of fun i j => normalizedLaurentPower (m - 1 - i.val) (x j)

theorem normalizedDenominator_eq_spectral {m : ℕ} (x : Fin m → Kˣ) :
    normalizedDenominator x = spectralDenominator (TypeC.spectralCoordinate x) := by
  ext i j
  exact (cosinePolynomial_eval _ (x j)).symm

theorem normalizedDenominator_det {m : ℕ} (x : Fin m → Kˣ) :
    (normalizedDenominator x).det =
      ∏ i, ∏ j ∈ Ioi i, (TypeC.spectralCoordinate x i - TypeC.spectralCoordinate x j) := by
  rw [normalizedDenominator_eq_spectral, spectralDenominator_det]

/-- The cosine denominator printed in the type-D determinant formula. -/
def weylDenominator {m : ℕ} (x : Fin m → Kˣ) : Matrix (Fin m) (Fin m) K :=
  .of fun i j => (x j : K)^(m - 1 - i.val) + ((x j : K)⁻¹)^(m - 1 - i.val)

theorem weylDenominator_det {m : ℕ} (x : Fin m → Kˣ) :
    (weylDenominator x).det = (if m = 0 then 1 else 2) * (normalizedDenominator x).det := by
  have hm : weylDenominator x = Matrix.of (fun i j =>
      (if m - 1 - i.val = 0 then (2 : K) else 1) * normalizedDenominator x i j) := by
    ext i j
    simp only [weylDenominator, normalizedDenominator, normalizedLaurentPower, of_apply]
    split <;> simp_all [one_add_one_eq_two]
  rw [hm, Matrix.det_mul_column]
  congr 1
  cases m with
  | zero => simp
  | succ m =>
    rw [Fin.prod_univ_castSucc]
    have h (i : Fin m) : m - i.castSucc.val ≠ 0 := by
      have := i.isLt
      simp only [Fin.coe_castSucc]
      omega
    simp only [Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, if_true, Nat.succ_ne_zero,
      h, if_false, prod_const_one, one_mul]

theorem normalizedDenominator_append {k n : ℕ} (x : Fin k → Kˣ) (t : Fin n → Kˣ) :
    (normalizedDenominator (Fin.append x t)).det =
      (normalizedDenominator x).det * (normalizedDenominator t).det *
        ∏ i, ∏ j, (TypeC.spectralCoordinate x i - TypeC.spectralCoordinate t j) := by
  simp_rw [normalizedDenominator_det]
  rw [TypeC.prod_Ioi_add]
  simp only [TypeC.spectralCoordinate, Fin.append_left, Fin.append_right]

theorem normalizedDenominator_det_ne_zero_iff {m : ℕ} (x : Fin m → Kˣ) :
    (normalizedDenominator x).det ≠ 0 ↔
      ∀ i j, i < j → (x i : K) ≠ (x j : K) ∧ (x i : K) * (x j : K) ≠ 1 := by
  rw [normalizedDenominator_det]
  have hx (i : Fin m) : (x i : K) ≠ 0 := Units.ne_zero (x i)
  simp only [TypeC.spectralCoordinate_sub, prod_ne_zero_iff, mem_univ, true_implies,
    mem_Ioi, div_ne_zero_iff, mul_ne_zero_iff, sub_ne_zero]
  constructor
  · intro h i j hij
    exact (h i j hij).1
  · intro h i j hij
    exact ⟨h i j hij, hx i, hx j⟩

end BaileyKeating.TypeD

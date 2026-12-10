import DistinguishedPainleve.Section2IntegerCharacteristic
import JointMoments.BarnesFinite
import Batteries.Tactic.OpenPrivate

/-! The exact Gamma normalization in equation (61), obtained by evaluating
the finite determinant at zero using parameter differences. -/

open Filter Finset Polynomial
open scoped BigOperators Topology

namespace DistinguishedPainleve

noncomputable section

open private forwardDifference forwardDifference_succ det_forwardDifference_rows
  from DistinguishedPainleve.Section2LaguerreDifferences
open private classicalLaguerreCoeff_factorial coeff_classicalLaguerre
  from DistinguishedPainleve.Section2ClassicalLaguerre

/-- The classical Laguerre polynomial at zero, with integer parameter. -/
theorem classicalLaguerre_eval_zero_factorial (m n : ℕ) :
    (classicalLaguerre m n).eval 0 =
      ((n + m).factorial : ℝ) / ((n.factorial : ℝ) * (m.factorial : ℝ)) := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, coeff_classicalLaguerre,
    classicalLaguerreCoeff_factorial (show 0 ≤ n from Nat.zero_le _)]
  simp

private theorem parameterDifference_classicalLaguerre (r m n k : ℕ) (hr : r ≤ n) (x : ℝ) :
    (forwardDifference ^ r) (fun l => (classicalLaguerre (m + l) n).eval x) k =
      (classicalLaguerre (m + k + r) (n - r)).eval x := by
  induction r generalizing k with
  | zero => simp
  | succ r ih =>
    have hn : r ≤ n := by omega
    rw [forwardDifference_succ, ih _ hn, ih _ hn]
    have he : n - r = (n - (r + 1)) + 1 := by omega
    rw [show m + (k + 1) + r = m + k + r + 1 by omega, he,
      classicalLaguerre_succ, Polynomial.eval_add]
    simp only [add_sub_cancel_left]
    congr 2

private theorem det_parameterDifference_laguerre {N s : ℕ} (hN : s - 1 ≤ N) (u : ℝ) :
    (laguerreDifferenceMatrix N s u).det =
      (Matrix.of (fun i j : Fin s =>
        (classicalLaguerre (i.val + j.val + 1) (N + s - 1 - j.val)).eval (-u))).det := by
  let d := N + s - 1
  let f (k : ℕ) (i : Fin s) := (classicalLaguerre (i.val + 1 + k) d).eval (-u)
  have h₁ : Matrix.of (fun j i : Fin s => f j.val i) = (laguerreDifferenceMatrix N s u).transpose := by
    ext i j
    simp only [f, laguerreDifferenceMatrix, Matrix.of_apply, Matrix.transpose_apply]
    congr 2
    omega
  have h₂ : Matrix.of (fun j i : Fin s => (forwardDifference ^ j.val) (fun k => f k i) 0) =
      Matrix.of (fun j i : Fin s => (classicalLaguerre (i.val + j.val + 1) (d - j.val)).eval (-u)) := by
    ext j i
    change (forwardDifference ^ j.val)
      (fun k => (classicalLaguerre (i.val + 1 + k) d).eval (-u)) 0 = _
    rw [parameterDifference_classicalLaguerre _ _ _ _ (by dsimp [d]; omega)]
    simp only [add_zero]
    congr 2
    omega
  calc
    _ = (laguerreDifferenceMatrix N s u).transpose.det := (Matrix.det_transpose _).symm
    _ = _ := by
      rw [← h₁, ← det_forwardDifference_rows, h₂]
      exact Matrix.det_transpose _

private theorem factorialBand_eq_barnes (a s : ℕ) :
    (∏ i : Fin s, ((a + i.val).factorial : ℝ)) =
      JointMoments.barnesG ((a : ℝ) + (s : ℝ) + 1) /
        JointMoments.barnesG ((a : ℝ) + 1) := by
  have ha : -(1 : ℝ) < (a : ℝ) := (by norm_num : -(1 : ℝ) < 0).trans_le (Nat.cast_nonneg a)
  have h := JointMoments.gamma_prod_eq_barnesG ha s
  have he : (∏ i ∈ Finset.range s, Real.Gamma ((a : ℝ) + ((i + 1 : ℕ) : ℝ))) =
      ∏ i : Fin s, ((a + i.val).factorial : ℝ) := by
    have hf (i : ℕ) : Real.Gamma ((a : ℝ) + ((i + 1 : ℕ) : ℝ)) = ((a + i).factorial : ℝ) := by
      rw [show (a : ℝ) + ((i + 1 : ℕ) : ℝ) = ((a + i : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial]
    simp_rw [hf]
    exact Finset.prod_range _
  rwa [he] at h

private theorem factorialBand_ratio_mul_barnesConstant (N s : ℕ) :
    ((∏ i : Fin s, ((N + s + i.val).factorial : ℝ)) /
      (∏ j : Fin s, ((N + j.val).factorial : ℝ))) * JointMoments.barnesConstant (s : ℝ) =
        JointMoments.finiteGammaProduct N (s : ℝ) := by
  rw [factorialBand_eq_barnes, factorialBand_eq_barnes, JointMoments.barnesConstant,
    JointMoments.finiteGammaProduct_eq_barnesG N (naturalParameter_admissible s)]
  push_cast
  rw [show (N : ℝ) + (s : ℝ) + (s : ℝ) + 1 = (N : ℝ) + 2 * (s : ℝ) + 1 by ring]
  field_simp

/-- The zero-deformation determinant is the exact signed finite Gamma product. -/
theorem det_laguerrePaperMatrix_zero {N s : ℕ} (_hs : 0 < s) (hN : s - 1 ≤ N) :
    (laguerrePaperMatrix N s 0).det =
      (-1 : ℝ) ^ (s * (s - 1) / 2) * JointMoments.finiteGammaProduct N (s : ℝ) := by
  rw [det_laguerrePaperMatrix_eq_difference hN, det_parameterDifference_laguerre hN]
  simp only [neg_zero, classicalLaguerre_eval_zero_factorial]
  let R (i : Fin s) : ℝ := ((N + s + i.val).factorial : ℝ)
  let C (j : Fin s) : ℝ := (((N + s - 1 - j.val).factorial : ℝ))⁻¹
  let A : Matrix (Fin s) (Fin s) ℝ := Matrix.of (fun i j =>
    (((i.val + j.val + 1).factorial : ℝ))⁻¹)
  let B : Matrix (Fin s) (Fin s) ℝ := Matrix.of (fun i j => C j * A i j)
  have he : Matrix.of (fun i j : Fin s =>
      (((N + s - 1 - j.val + (i.val + j.val + 1)).factorial : ℝ) /
        (((N + s - 1 - j.val).factorial : ℝ) * ((i.val + j.val + 1).factorial : ℝ)))) =
      Matrix.of (fun i j => R i * B i j) := by
    ext i j
    have harg : N + s - 1 - j.val + (i.val + j.val + 1) = N + s + i.val := by omega
    simp only [Matrix.of_apply, harg, R, B, C, A, div_eq_mul_inv, mul_inv]
  rw [he, Matrix.det_mul_column, Matrix.det_mul_row, det_inverse_factorial]
  have hC : ∏ j : Fin s, C j = (∏ j : Fin s, ((N + j.val).factorial : ℝ))⁻¹ := by
    have he (j : Fin s) : N + s - 1 - j.val = N + j.rev.val := by
      simp only [Fin.val_rev]
      omega
    change (∏ j : Fin s, (((N + s - 1 - j.val).factorial : ℝ))⁻¹) = _
    simp_rw [he]
    exact (Fintype.prod_equiv Fin.revPerm _
      (fun j : Fin s => (((N + j.val).factorial : ℝ))⁻¹) (fun j => rfl)).trans
        (Finset.prod_inv_distrib _)
  rw [hC]
  change (∏ i : Fin s, ((N + s + i.val).factorial : ℝ)) *
    ((∏ j : Fin s, ((N + j.val).factorial : ℝ))⁻¹ *
      ((-1 : ℝ) ^ (s * (s - 1) / 2) * JointMoments.barnesConstant (s : ℝ))) = _
  rw [show (∏ i : Fin s, ((N + s + i.val).factorial : ℝ)) *
    ((∏ j : Fin s, ((N + j.val).factorial : ℝ))⁻¹ *
      ((-1 : ℝ) ^ (s * (s - 1) / 2) * JointMoments.barnesConstant (s : ℝ))) =
      (-1 : ℝ) ^ (s * (s - 1) / 2) *
        (((∏ i : Fin s, ((N + s + i.val).factorial : ℝ)) /
          (∏ j : Fin s, ((N + j.val).factorial : ℝ))) * JointMoments.barnesConstant (s : ℝ)) by ring,
    factorialBand_ratio_mul_barnesConstant]


/-- The product of Gamma factors printed in the finite formula (61). -/
def laguerreFiniteGammaPrefactor (N : ℕ) (s : ℝ) : ℝ :=
  ∏ j : Fin N, Real.Gamma (s + (N : ℝ) - (j.val : ℝ)) ^ 2 /
    ((j.val.factorial : ℝ) * Real.Gamma (2 * s + (N : ℝ) - (j.val : ℝ)))

theorem laguerreFiniteGammaPrefactor_eq_inv_finiteGammaProduct (N : ℕ) (s : ℝ) :
    laguerreFiniteGammaPrefactor N s = (JointMoments.finiteGammaProduct N s)⁻¹ := by
  have harg (a : ℝ) (j : Fin N) : a + (N : ℝ) - (j.val : ℝ) =
      a + ((j.rev.val + 1 : ℕ) : ℝ) := by
    have he : N = j.val + (j.rev.val + 1) := by simp only [Fin.val_rev]; omega
    have hc := congrArg (fun n : ℕ => (n : ℝ)) he
    push_cast at hc ⊢
    linarith
  unfold laguerreFiniteGammaPrefactor
  simp_rw [harg]
  rw [Finset.prod_div_distrib, Finset.prod_pow, Finset.prod_mul_distrib]
  have hrev (a : ℝ) : (∏ j : Fin N, Real.Gamma (a + ((j.rev.val + 1 : ℕ) : ℝ))) =
      ∏ j : Fin N, Real.Gamma (a + ((j.val + 1 : ℕ) : ℝ)) :=
    Fintype.prod_equiv Fin.revPerm _ _ (fun j => rfl)
  rw [hrev s, hrev (2 * s), JointMoments.finiteGammaProduct_eq, ← Fin.prod_univ_eq_prod_range,
    Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_pow, inv_div]
  simp [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial, mul_comm]

/-- The finite Laguerre characteristic formula (61), with the exact
Gamma product from the paper, for all ranks with nonnegative displayed degrees. -/
theorem finitePhi_eq_laguerrePaperMatrix_gamma (n s : ℕ) (hs : 0 < s)
    (hn : s - 1 ≤ n + 1) (t : ℝ) :
    JointMoments.normalizedTraceCharacteristic (n + 1) (s : ℝ) t =
      ((-1 : ℝ) ^ (s * (s - 1) / 2) * laguerreFiniteGammaPrefactor (n + 1) (s : ℝ) *
        Real.exp (-|t| / 2) *
          (laguerrePaperMatrix (n + 1) s (|t| / ((n + 1 : ℕ) : ℝ))).det : ℝ) := by
  rw [finitePhi_eq_laguerrePaperMatrix_ratio n s hn t, det_laguerrePaperMatrix_zero hs hn,
    laguerreFiniteGammaPrefactor_eq_inv_finiteGammaProduct]
  congr 1
  have hsign : ((-1 : ℝ) ^ (s * (s - 1) / 2))⁻¹ = (-1 : ℝ) ^ (s * (s - 1) / 2) := by
    rw [← inv_pow]
    norm_num
  simp only [div_eq_mul_inv, mul_inv_rev, hsign]
  ring

end

end DistinguishedPainleve

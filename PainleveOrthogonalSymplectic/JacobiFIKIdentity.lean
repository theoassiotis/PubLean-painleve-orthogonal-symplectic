import PainleveOrthogonalSymplectic.JacobiOrthogonalWard

/-! The positive-time differential identity (161) for the actual Jacobi FIK matrix. -/

open Set MeasureTheory SymplecticOrthogonal

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The orthogonal-basis trace and the Ward identity express finite sigma through
the subleading coefficient of the monic degree-`N` polynomial. -/
theorem jacobiSigma_eq_subleadingCoeff (N : ℕ) (hN : 0 < N) {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    jacobiSigma N a b t =
      (N : ℝ) * (N + a - t) + (a + b + 2 * N) * jacobiSubleadingCoeff ha hb ht.le N := by
  rw [jacobiSigma_eq_neg_mul_sum_inverse_pairing N hN ha hb ht]
  exact jacobiOrthogonalPolynomial_ward_sum ha hb ht N

/-- The real derivative underlying (161), expressed as an actual Jacobi integral. -/
theorem hasDerivAt_jacobiSigma_inverse_pairing {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (n : ℕ) :
    HasDerivAt (jacobiSigma (n + 1) a b)
      ((a + b + 2 * ((n + 1 : ℕ) : ℝ)) *
        ((∫ v in Ioo (0 : ℝ) 1,
          (jacobiOrthogonalPolynomial ha hb ht.le (n + 1)).eval v *
            (jacobiOrthogonalPolynomial ha hb ht.le n).eval v * inverseJacobiWeight a b t v / v) /
          jacobiOrthogonalNorm ha hb ht.le n) - ((n + 1 : ℕ) : ℝ)) t := by
  let N : ℝ := (n + 1 : ℕ)
  have hAff : HasDerivAt (fun s : ℝ => N * (N + a - s)) (-N) t := by
    simpa only [Pi.sub_apply, id_eq, zero_sub, mul_neg, mul_one] using
      (((hasDerivAt_const t (N + a)).sub (hasDerivAt_id t)).const_mul N)
  have hCoeff := (hasDerivAt_jacobiOrthogonalPolynomial_subleading ha hb ht n).const_mul
    (a + b + 2 * N)
  refine ((hAff.add hCoeff).congr_of_eventuallyEq ?_).congr_deriv (by dsimp [N]; ring)
  filter_upwards [Ioi_mem_nhds ht] with s hs
  change 0 < s at hs
  simp only [Pi.add_apply, jacobiSigma_eq_subleadingCoeff (n + 1) (Nat.succ_pos n) ha hb hs,
    dif_pos hs.le, jacobiSubleadingCoeff_succ, N]

/-- Equation (161) of the paper at unscaled time `t > 0`, with `N = n + 1`. -/
theorem jacobiSigma_deriv_eq_fik {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (n : ℕ) :
    ((deriv (jacobiSigma (n + 1) a b) t : ℝ) : ℂ) =
      -(2 * ((n + 1 : ℕ) : ℂ) + (a : ℂ) + (b : ℂ)) *
        (jacobiFIKMatrix ha hb ht.le n 0 0 1 * jacobiFIKMatrix ha hb ht.le n 0 1 0) -
      ((n + 1 : ℕ) : ℂ) := by
  rw [(hasDerivAt_jacobiSigma_inverse_pairing ha hb ht n).deriv,
    jacobiFIK_endpoint_entryProduct_eq_inverse_pairing ha hb ht n]
  push_cast
  ring

/-- Equation (161) after the paper's substitution `x = 2 N² t`. -/
theorem jacobiSigma_standardTime_deriv_eq_fik {a b x : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hx : 0 < x) (n : ℕ) :
    let c : ℝ := 2 * ((n + 1 : ℕ) : ℝ) ^ 2
    let t := x / c
    let ht : 0 ≤ t := by dsimp [t, c]; positivity
    ((deriv (fun u => jacobiSigma (n + 1) a b (u / c)) x : ℝ) : ℂ) =
      (-(2 * ((n + 1 : ℕ) : ℂ) + (a : ℂ) + (b : ℂ)) *
        (jacobiFIKMatrix ha hb ht n 0 0 1 * jacobiFIKMatrix ha hb ht n 0 1 0) -
        ((n + 1 : ℕ) : ℂ)) / (c : ℂ) := by
  dsimp only
  let c : ℝ := 2 * ((n + 1 : ℕ) : ℝ) ^ 2
  have hc : 0 < c := by dsimp [c]; positivity
  have ht : 0 < x / c := div_pos hx hc
  have h : HasDerivAt (fun u => jacobiSigma (n + 1) a b (u / c))
      (deriv (jacobiSigma (n + 1) a b) (x / c) / c) x := by
    have hSigma := hasDerivAt_jacobiSigma_inverse_pairing ha hb ht n
    have hTime : HasDerivAt (fun u : ℝ => u / c) (1 / c) x :=
      (hasDerivAt_id x).div_const c
    convert hSigma.comp x hTime using 1 <;> first | rfl | rw [hSigma.deriv, mul_one_div]
  change ((deriv (fun u => jacobiSigma (n + 1) a b (u / c)) x : ℝ) : ℂ) = _
  rw [h.deriv, Complex.ofReal_div, jacobiSigma_deriv_eq_fik ha hb ht n]

end
end PainleveOrthogonalSymplectic

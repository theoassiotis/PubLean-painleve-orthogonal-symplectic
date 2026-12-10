import JointMoments.HuaPickrellOPUCOrthogonality

/-! The finite OPUC Christoffel–Darboux numerator identity used in Qiu's
Lemma 3.9, for the actual Hua–Pickrell orthonormal circle system. -/
open Filter MeasureTheory Set Polynomial Matrix
open scoped BigOperators
namespace JointMoments
noncomputable section

private theorem weighted_kernel_eq_of_expansion {N : ℕ}
    (F G : Fin N → ℝ → ℂ) (A : Matrix (Fin N) (Fin N) ℂ)
    (ρ : ℝ → ℂ) (μ : Measure ℝ)
    (hFInt : ∀ i j, Integrable (fun x => F i x * star (F j x) * ρ x) μ)
    (hF : ∀ i j, (∫ x, F i x * star (F j x) * ρ x ∂μ) = if i = j then 1 else 0)
    (hG : ∀ i j, (∫ x, G i x * star (G j x) * ρ x ∂μ) = if i = j then 1 else 0)
    (hRepr : ∀ i x, G i x = ∑ j : Fin N, A i j * F j x) (x y : ℝ) :
    (∑ i : Fin N, G i x * star (G i y)) = ∑ i : Fin N, F i x * star (F i y) := by
  classical
  have hGram : A * Aᴴ = 1 := by
    ext i j
    let g (a b : Fin N) (z : ℝ) := (A i a * star (A j b)) * (F a z * star (F b z) * ρ z)
    have hg (a b : Fin N) : Integrable (g a b) μ := (hFInt a b).const_mul _
    have he (z : ℝ) : G i z * star (G j z) * ρ z = ∑ a : Fin N, ∑ b : Fin N, g a b z := by
      rw [hRepr i z, hRepr j z, star_sum, Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro b _
      simp only [g, star_mul]
      ring
    calc
      (A * Aᴴ) i j = ∑ a : Fin N, A i a * star (A j a) := by
        simp only [Matrix.mul_apply, conjTranspose_apply]
      _ = ∫ z, G i z * star (G j z) * ρ z ∂μ := by
        simp_rw [he]
        rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hg a b)]
        apply Finset.sum_congr rfl
        intro a _
        rw [integral_finsetSum _ (fun b _ => hg a b)]
        simp only [g, integral_const_mul, hF, mul_ite, mul_one, mul_zero]
        simp
      _ = (1 : Matrix (Fin N) (Fin N) ℂ) i j := by rw [hG i j, Matrix.one_apply]
  have hInv : Aᴴ * A = 1 := mul_eq_one_comm.mp hGram
  let U (z : ℝ) : Matrix (Fin N) (Fin 1) ℂ := Matrix.of (fun i _ => F i z)
  let V (z : ℝ) : Matrix (Fin N) (Fin 1) ℂ := Matrix.of (fun i _ => G i z)
  have hV (z : ℝ) : V z = A * U z := by ext i j; exact hRepr i z
  have hProd : (V y)ᴴ * V x = (U y)ᴴ * U x := by
    rw [hV, hV, conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc Aᴴ A (U x), hInv, Matrix.one_mul]
  have hSum := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => M 0 0) hProd
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, U, V, mul_comm] using hSum

/-- The actual OPUC Christoffel–Darboux numerator identity, including
coincident angles, for every nonnegative Hua–Pickrell parameter. -/
theorem huaPickrell_circle_christoffel_darboux (s : ℝ) (hs : 0 ≤ s)
    (P : ℕ → ℂ[X]) (hP : ISDE.HuaPickrellAngularOrthonormalSequence s P)
    (n : ℕ) (θ τ : ℝ) :
    (1 - Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((τ : ℂ) * Complex.I))) *
      (∑ j : Fin n, (P j.val).eval (Complex.exp ((θ : ℂ) * Complex.I)) *
        star ((P j.val).eval (Complex.exp ((τ : ℂ) * Complex.I)))) =
      (opucReverse (P n)).eval (Complex.exp ((θ : ℂ) * Complex.I)) *
        star ((opucReverse (P n)).eval (Complex.exp ((τ : ℂ) * Complex.I))) -
      (P n).eval (Complex.exp ((θ : ℂ) * Complex.I)) *
        star ((P n).eval (Complex.exp ((τ : ℂ) * Complex.I))) := by
  classical
  let z (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)
  let ρ (t : ℝ) : ℂ := ((ISDE.huaPickrellAngularPolynomialWeight s t / (2 * Real.pi) : ℝ) : ℂ)
  let μ : Measure ℝ := volume.restrict (Ioo (-Real.pi) Real.pi)
  let Q : Fin (n + 1) → ℂ[X] := Fin.cases (opucReverse (P n)) (fun i => X * P i.val)
  let F (i : Fin (n + 1)) (t : ℝ) := (P i.val).eval (z t)
  let G (i : Fin (n + 1)) (t : ℝ) := (Q i).eval (z t)
  have hz (t : ℝ) : ‖z t‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hzz (t : ℝ) : z t * star (z t) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hQdeg (i : Fin (n + 1)) : (Q i).natDegree < n + 1 := by
    refine Fin.cases ?_ (fun i => ?_) i
    · change (opucReverse (P n)).natDegree < n + 1
      unfold opucReverse
      exact (natDegree_map_le.trans (P n).reverse_natDegree_le).trans_lt (by
        rw [natDegree_eq_of_degree_eq_some (hP.1 n)]; omega)
    · change (X * P i.val).natDegree < n + 1
      apply natDegree_mul_le.trans_lt
      rw [natDegree_X, natDegree_eq_of_degree_eq_some (hP.1 i.val)]
      omega
  choose c hc using fun i => exists_angularPolynomial_expansion P hP.1 (n + 1) (Q i) (hQdeg i)
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j => c i j
  have hRepr (i : Fin (n + 1)) (t : ℝ) : G i t = ∑ j : Fin (n + 1), A i j * F j t := by
    have h := congrArg (fun p : ℂ[X] => p.eval (z t)) (hc i)
    simpa only [eval_finsetSum, eval_smul, smul_eq_mul] using h.symm
  have hFInt (i j : Fin (n + 1)) : Integrable (fun t => F i t * star (F j t) * ρ t) μ :=
    integrableOn_angularPair_nonneg s hs (P i.val) (P j.val)
  have hF (i j : Fin (n + 1)) : (∫ t, F i t * star (F j t) * ρ t ∂μ) = if i = j then 1 else 0 := by
    simpa only [Fin.val_inj, z, ρ, μ] using hP.2 i.val j.val
  have hconj (U V : ℂ[X]) :
      (∫ t, U.eval (z t) * star (V.eval (z t)) * ρ t ∂μ) =
      star (∫ t, V.eval (z t) * star (U.eval (z t)) * ρ t ∂μ) := by
    simp only [Complex.star_def]
    rw [← integral_conj]
    apply integral_congr_ae
    filter_upwards with t
    simp only [map_mul, Complex.conj_conj, ρ, Complex.conj_ofReal]
    ring
  have hrev (t : ℝ) : (opucReverse (P n)).eval (z t) * star ((opucReverse (P n)).eval (z t)) =
      (P n).eval (z t) * star ((P n).eval (z t)) := by
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_opucReverse_eval_unitCircle (P n) (hz t)]
  have hshift (i j : ℕ) (t : ℝ) : (X * P i).eval (z t) * star ((X * P j).eval (z t)) * ρ t =
      (P i).eval (z t) * star ((P j).eval (z t)) * ρ t := by
    simp only [eval_mul, eval_X, star_mul]
    calc
      _ = (z t * star (z t)) * ((P i).eval (z t) * star ((P j).eval (z t))) * ρ t := by ring
      _ = _ := by rw [hzz, one_mul]
  have hG (i j : Fin (n + 1)) : (∫ t, G i t * star (G j t) * ρ t ∂μ) = if i = j then 1 else 0 := by
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · change (∫ t, (opucReverse (P n)).eval (z t) * star ((opucReverse (P n)).eval (z t)) * ρ t ∂μ) = 1
        simp_rw [hrev]
        simpa only [z, ρ, μ, ite_true] using hP.2 n n
      · simp only [Ne.symm (Fin.succ_ne_zero j), ite_false]
        change (∫ t, (opucReverse (P n)).eval (z t) * star ((X * P j.val).eval (z t)) * ρ t ∂μ) = 0
        simpa only [eval_mul, eval_X, z, ρ, μ] using
          integral_opucReverse_mul_shift_lower_eq_zero s hs P hP n j.val j.isLt
    · refine Fin.cases ?_ (fun j => ?_) j
      · simp only [Fin.succ_ne_zero i, ite_false]
        change (∫ t, (X * P i.val).eval (z t) * star ((opucReverse (P n)).eval (z t)) * ρ t ∂μ) = 0
        rw [hconj]
        have h := integral_opucReverse_mul_shift_lower_eq_zero s hs P hP n i.val i.isLt
        simpa only [eval_mul, eval_X, star_zero, z, ρ, μ] using congrArg star h
      · simp only [Fin.succ_inj]
        change (∫ t, (X * P i.val).eval (z t) * star ((X * P j.val).eval (z t)) * ρ t ∂μ) = if i = j then 1 else 0
        simp_rw [hshift]
        simpa only [Fin.val_inj, z, ρ, μ] using hP.2 i.val j.val
  have hK := weighted_kernel_eq_of_expansion F G A ρ μ hFInt hF hG hRepr θ τ
  have hKG : (∑ i : Fin (n + 1), G i θ * star (G i τ)) =
      (opucReverse (P n)).eval (z θ) * star ((opucReverse (P n)).eval (z τ)) +
      (z θ * star (z τ)) * ∑ i : Fin n, (P i.val).eval (z θ) * star ((P i.val).eval (z τ)) := by
    rw [Fin.sum_univ_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [G, Q, Fin.cases_succ, eval_mul, eval_X, star_mul]
    ring
  have hKF : (∑ i : Fin (n + 1), F i θ * star (F i τ)) =
      (∑ i : Fin n, (P i.val).eval (z θ) * star ((P i.val).eval (z τ))) +
      (P n).eval (z θ) * star ((P n).eval (z τ)) := by
    rw [Fin.sum_univ_castSucc]
    rfl
  rw [hKG, hKF] at hK
  change (1 - z θ * star (z τ)) * _ = _
  linear_combination -hK


/-- The actual weighted finite angular kernel, relative to `dθ/(2π)`. -/
def huaPickrellWeightedAngularKernel (s : ℝ) (P : ℕ → ℂ[X]) (n : ℕ) (θ τ : ℝ) : ℂ :=
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  let w := Complex.exp ((τ : ℂ) * Complex.I)
  let a := ‖1 + z‖ ^ s
  let b := ‖1 + w‖ ^ s
  ∑ j : Fin n, ((a : ℂ) * (P j.val).eval z) * star ((b : ℂ) * (P j.val).eval w)

/-- The actual weighted finite kernel is the OPUC CD quotient off the
unit-circle diagonal. No quotient/kernel identity is an outer premise. -/
theorem huaPickrellWeightedAngularKernel_eq_quotient (s : ℝ) (hs : 0 ≤ s)
    (P : ℕ → ℂ[X]) (hP : ISDE.HuaPickrellAngularOrthonormalSequence s P)
    (n : ℕ) (θ τ : ℝ)
    (hD : 1 - Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((τ : ℂ) * Complex.I)) ≠ 0) :
    huaPickrellWeightedAngularKernel s P n θ τ = weightedOPUCQuotient s (P n) θ τ := by
  classical
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  let w := Complex.exp ((τ : ℂ) * Complex.I)
  let a := ‖1 + z‖ ^ s
  let b := ‖1 + w‖ ^ s
  let S := ∑ j : Fin n, (P j.val).eval z * star ((P j.val).eval w)
  have hsum : huaPickrellWeightedAngularKernel s P n θ τ = (a : ℂ) * (b : ℂ) * S := by
    unfold huaPickrellWeightedAngularKernel S
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have hCD := huaPickrell_circle_christoffel_darboux s hs P hP n θ τ
  change (1 - z * star w) * S =
    (opucReverse (P n)).eval z * star ((opucReverse (P n)).eval w) -
      (P n).eval z * star ((P n).eval w) at hCD
  unfold weightedOPUCQuotient
  change _ = _ / (1 - z * star w)
  apply (eq_div_iff hD).mpr
  rw [hsum]
  have hnum : ((a : ℂ) * (opucReverse (P n)).eval z) * star ((b : ℂ) * (opucReverse (P n)).eval w) -
      ((a : ℂ) * (P n).eval z) * star ((b : ℂ) * (P n).eval w) =
      (a : ℂ) * (b : ℂ) *
        ((opucReverse (P n)).eval z * star ((opucReverse (P n)).eval w) -
          (P n).eval z * star ((P n).eval w)) := by
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hnum, ← hCD]
  ring

/-- The actual finite angular kernel satisfies Qiu's inverse-sine bound,
using the weighted values of the next orthonormal polynomial. -/
theorem norm_huaPickrellWeightedAngularKernel_le (s C : ℝ) (hs : 0 ≤ s)
    (P : ℕ → ℂ[X]) (hP : ISDE.HuaPickrellAngularOrthonormalSequence s P)
    (n : ℕ) (θ τ : ℝ) (hC : 0 ≤ C)
    (hD : 1 - Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((τ : ℂ) * Complex.I)) ≠ 0)
    (hθ : ‖(P n).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ *
      ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ s ≤ C)
    (hτ : ‖(P n).eval (Complex.exp ((τ : ℂ) * Complex.I))‖ *
      ‖1 + Complex.exp ((τ : ℂ) * Complex.I)‖ ^ s ≤ C) :
    ‖huaPickrellWeightedAngularKernel s P n θ τ‖ ≤ C ^ 2 / |Real.sin ((θ - τ) / 2)| := by
  rw [huaPickrellWeightedAngularKernel_eq_quotient s hs P hP n θ τ hD]
  exact norm_weightedOPUCQuotient_le s C (P n) θ τ hC hθ hτ


/-- Distinct angles in the principal interval have a nonzero CD denominator. -/
theorem opuc_denominator_ne_zero_of_principal {θ τ : ℝ}
    (hθ : θ ∈ Ioo (-Real.pi) Real.pi) (hτ : τ ∈ Ioo (-Real.pi) Real.pi) (hne : θ ≠ τ) :
    1 - Complex.exp ((θ : ℂ) * Complex.I) * star (Complex.exp ((τ : ℂ) * Complex.I)) ≠ 0 := by
  intro hzero
  have hn := congrArg norm hzero
  rw [norm_opuc_denominator, norm_zero] at hn
  have hsine : Real.sin ((θ - τ) / 2) = 0 := abs_eq_zero.mp (by linarith)
  have ht := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hθ.1, hτ.2])
    (by linarith [hθ.2, hτ.1])).mp hsine
  exact hne (by linarith)

/-- The inverse-sine estimate is supplied for an actual orthonormal
Hua–Pickrell circle sequence throughout the nonnegative parameter range. -/
theorem exists_huaPickrellWeightedAngularKernel_bound (s : ℝ) (hs : 0 ≤ s) :
    ∃ P : ℕ → ℂ[X], ISDE.HuaPickrellAngularOrthonormalSequence s P ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (θ τ : ℝ),
        θ ∈ Ioo (-Real.pi) Real.pi → τ ∈ Ioo (-Real.pi) Real.pi →
        θ ≠ τ → ‖huaPickrellWeightedAngularKernel s P n θ τ‖ ≤ C ^ 2 / |Real.sin ((θ - τ) / 2)| := by
  obtain ⟨P, hP, C, hC, hbound⟩ := exists_huaPickrellAngularSequence_weighted_bound s hs
  exact ⟨P, hP, C, hC, fun n θ τ hθ hτ hD =>
    norm_huaPickrellWeightedAngularKernel_le s C hs P hP n θ τ hC
      (opuc_denominator_ne_zero_of_principal hθ hτ hD)
      (hbound n θ hθ) (hbound n τ hτ)⟩

end
end JointMoments

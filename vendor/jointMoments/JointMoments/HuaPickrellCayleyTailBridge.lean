import JointMoments.HuaPickrellCircleCD

/-! Exact Cayley trigonometric factor in Qiu's angular tail estimate. -/
open Set MeasureTheory Polynomial
open CauchyMoments
namespace JointMoments
noncomputable section

theorem abs_sin_cayleyAngle_sub (x y : ℝ) :
    |Real.sin ((ISDE.huaPickrellCayleyAngle x - ISDE.huaPickrellCayleyAngle y) / 2)| =
      |x - y| / (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) := by
  rw [show (ISDE.huaPickrellCayleyAngle x - ISDE.huaPickrellCayleyAngle y) / 2 =
      Real.arctan x - Real.arctan y by unfold ISDE.huaPickrellCayleyAngle; ring,
    Real.sin_sub, Real.sin_arctan, Real.cos_arctan, Real.sin_arctan, Real.cos_arctan]
  rw [show x / Real.sqrt (1 + x ^ 2) * (1 / Real.sqrt (1 + y ^ 2)) -
      1 / Real.sqrt (1 + x ^ 2) * (y / Real.sqrt (1 + y ^ 2)) =
      (x - y) / (Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2)) by ring]
  rw [abs_div, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
    abs_of_pos (Real.sqrt_pos.mpr (by positivity))]

private theorem angle_chord_rpow (x s : ℝ) :
    ‖1 + scalarCayley x‖ ^ (2 * s) =
      (2 : ℝ) ^ (2 * s) * (1 + x ^ 2) ^ (-s) := by
  have h : 0 < 1 + x ^ 2 := by positivity
  rw [show (2 * s) = (↑(2 : ℕ) * s) by norm_num,
    Real.rpow_natCast_mul (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    normSq_one_add_scalarCayley, Real.div_rpow (by norm_num) h.le]
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg h.le,
    ← div_eq_mul_inv]

private theorem cayley_feature_factor_norm (s : ℝ) (n : ℕ) (x : ℝ) :
    ‖(ISDE.angularCayleyFeatureScale s n x : ℂ) * (Complex.I + (x : ℂ)) ^ n‖ *
      Real.sqrt Real.pi * Real.sqrt (1 + x ^ 2) = ‖1 + scalarCayley x‖ ^ s := by
  let q := ‖ISDE.angularCayleyFeature s n (1 : ℂ[X]) x‖
  have hq : q ^ 2 = (2 : ℝ) ^ (2 * s) / Real.pi * (1 + x ^ 2) ^ (-s - 1) := by
    have h := congrArg Complex.re (ISDE.angularCayleyFeature_mul_star s n (1 : ℂ[X]) 1 x)
    simpa only [eval_one, one_mul, star_one, Complex.mul_conj, Complex.star_def,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re] using h
  have hsq : (q * Real.sqrt Real.pi * Real.sqrt (1 + x ^ 2)) ^ 2 =
      (‖1 + scalarCayley x‖ ^ s) ^ 2 := by
    rw [mul_pow, mul_pow, hq, Real.sq_sqrt Real.pi_pos.le,
      Real.sq_sqrt (by positivity : 0 ≤ 1 + x ^ 2),
      show (‖1 + scalarCayley x‖ ^ s) ^ (2 : ℕ) = ‖1 + scalarCayley x‖ ^ (2 * s) by
        rw [← Real.rpow_natCast (‖1 + scalarCayley x‖ ^ s) 2,
          ← Real.rpow_mul (norm_nonneg _)]; congr 1; ring,
      angle_chord_rpow,
      Real.rpow_sub (by positivity : 0 < 1 + x ^ 2) (-s) 1, Real.rpow_one]
    field_simp
  have hnonneg : 0 ≤ q * Real.sqrt Real.pi * Real.sqrt (1 + x ^ 2) := by positivity
  have hd : 0 ≤ ‖1 + scalarCayley x‖ ^ s := Real.rpow_nonneg (norm_nonneg _) _
  have he : q * Real.sqrt Real.pi * Real.sqrt (1 + x ^ 2) = ‖1 + scalarCayley x‖ ^ s :=
    by nlinarith
  simpa only [q, ISDE.angularCayleyFeature, eval_one, mul_one] using he

/-- Exact two-point Cayley Jacobian in norm, relating the actual finite
real projection kernel to the actual weighted OPUC kernel. -/
theorem norm_huaPickrellFiniteKernel_cayley (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (P : ℕ → ℂ[X]) (hP : ISDE.HuaPickrellAngularOrthonormalSequence s P)
    (n : ℕ) (x y : ℝ) :
    |ISDE.huaPickrellFiniteKernel s (n + 1) hs x y| * Real.pi *
        Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) =
      ‖huaPickrellWeightedAngularKernel s P (n + 1)
        (ISDE.huaPickrellCayleyAngle x) (ISDE.huaPickrellCayleyAngle y)‖ := by
  classical
  have hx := cayley_feature_factor_norm s n x
  have hy := cayley_feature_factor_norm s n y
  have he := huaPickrellAngularCayleyKernel_eq_finiteKernel s hs P hP n x y
  have hn := congrArg norm he
  rw [huaPickrellAngularCayleyKernel_factor, norm_mul, norm_mul, norm_star,
    Complex.norm_real, Real.norm_eq_abs] at hn
  unfold huaPickrellWeightedAngularKernel
  simp only [show Complex.exp ((ISDE.huaPickrellCayleyAngle x : ℂ) * Complex.I) = scalarCayley x
      from (scalarCayley_eq_exp_arctan x).symm,
    show Complex.exp ((ISDE.huaPickrellCayleyAngle y : ℂ) * Complex.I) = scalarCayley y
      from (scalarCayley_eq_exp_arctan y).symm]
  have hsumm : (∑ j : Fin (n + 1),
      ((‖1 + scalarCayley x‖ ^ s : ℝ) : ℂ) * (P j.val).eval (scalarCayley x) *
        star (((‖1 + scalarCayley y‖ ^ s : ℝ) : ℂ) * (P j.val).eval (scalarCayley y))) =
      ((‖1 + scalarCayley x‖ ^ s : ℝ) : ℂ) * ((‖1 + scalarCayley y‖ ^ s : ℝ) : ℂ) *
        ∑ j : Fin (n + 1), (P j.val).eval (scalarCayley x) * star ((P j.val).eval (scalarCayley y)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  rw [hsumm, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
    abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), ← hn, ← hx, ← hy]
  conv_lhs => rw [← Real.sq_sqrt Real.pi_pos.le]
  ring

/-- Qiu's inverse-sine estimate after exact Cayley cancellation: the
actual finite real kernel has an order `|x-y|⁻¹` bound uniform in its rank. -/
theorem exists_huaPickrellFiniteKernel_offDiagonal_bound (s : ℝ) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x y : ℝ), x ≠ y →
      |ISDE.huaPickrellFiniteKernel s (n + 1) (by linarith) x y| ≤
        C ^ 2 / (Real.pi * |x - y|) := by
  obtain ⟨P, hP, C, hC, hbound⟩ := exists_huaPickrellWeightedAngularKernel_bound s hs
  refine ⟨C, hC, fun n x y hxy => ?_⟩
  have hangle : ISDE.huaPickrellCayleyAngle x ≠ ISDE.huaPickrellCayleyAngle y := by
    intro he
    have h := congrArg (fun t : ℝ => Real.tan (t / 2)) he
    rw [ISDE.tan_half_huaPickrellCayleyAngle, ISDE.tan_half_huaPickrellCayleyAngle] at h
    exact hxy h
  have hB := hbound (n + 1) (ISDE.huaPickrellCayleyAngle x) (ISDE.huaPickrellCayleyAngle y)
    (cayleyAngle_mem_Ioo x) (cayleyAngle_mem_Ioo y) hangle
  have hE := norm_huaPickrellFiniteKernel_cayley s (by linarith) P hP n x y
  have hJ : 0 < Real.pi * Real.sqrt (1 + x ^ 2) * Real.sqrt (1 + y ^ 2) := by positivity
  apply (mul_le_mul_iff_left₀ hJ).mp
  calc
    _ = ‖huaPickrellWeightedAngularKernel s P (n + 1)
        (ISDE.huaPickrellCayleyAngle x) (ISDE.huaPickrellCayleyAngle y)‖ := by
      simpa only [mul_assoc] using hE
    _ ≤ C ^ 2 / |Real.sin ((ISDE.huaPickrellCayleyAngle x - ISDE.huaPickrellCayleyAngle y) / 2)| := hB
    _ = _ := by
      rw [abs_sin_cayleyAngle_sub]
      field_simp

/-- The same off-diagonal estimate is unchanged under the actual `N`-scaling
of the finite projection kernels used to obtain the Bessel limit. -/
theorem exists_huaPickrellRescaledKernel_offDiagonal_bound (s : ℝ) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (x y : ℝ), x ≠ y →
      |ISDE.huaPickrellRescaledKernel s (by linarith) n (x, y)| ≤
        C ^ 2 / (Real.pi * |x - y|) := by
  obtain ⟨C, hC, hbound⟩ := exists_huaPickrellFiniteKernel_offDiagonal_bound s hs
  refine ⟨C, hC, fun n x y hxy => ?_⟩
  have hN : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hne : ((n + 1 : ℕ) : ℝ) * x ≠ ((n + 1 : ℕ) : ℝ) * y := by
    exact fun he => hxy (mul_left_cancel₀ hN.ne' he)
  have h := mul_le_mul_of_nonneg_left (hbound n _ _ hne) hN.le
  calc
    _ = ((n + 1 : ℕ) : ℝ) *
        |ISDE.huaPickrellFiniteKernel s (n + 1) (by linarith)
          (((n + 1 : ℕ) : ℝ) * x) (((n + 1 : ℕ) : ℝ) * y)| := by
      simp only [ISDE.huaPickrellRescaledKernel, abs_mul, abs_of_pos hN]
    _ ≤ ((n + 1 : ℕ) : ℝ) *
        (C ^ 2 / (Real.pi * |((n + 1 : ℕ) : ℝ) * x - ((n + 1 : ℕ) : ℝ) * y|)) := h
    _ = _ := by
      rw [← mul_sub, abs_mul, abs_of_pos hN]
      field_simp


/-- A concrete positive constant bounds every scaled row square by the
integrable exterior majorant `B / |x-y|²`. -/
theorem exists_huaPickrellRescaledKernel_sq_offDiagonal_bound (s : ℝ) (hs : 0 ≤ s) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (x y : ℝ), x ≠ y →
      ISDE.huaPickrellRescaledKernel s (by linarith) n (x, y) ^ 2 ≤ B / |x - y| ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_huaPickrellRescaledKernel_offDiagonal_bound s hs
  refine ⟨C ^ 4 / Real.pi ^ 2, by positivity, fun n x y hxy => ?_⟩
  have h := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hbound n x y hxy)
  simpa only [sq_abs, div_pow, mul_pow, show (C ^ 2) ^ 2 = C ^ 4 by ring,
    div_div] using h

end
end JointMoments

import DistinguishedPainleve.Section2BesselDeterminantZero
import DistinguishedPainleve.Section2FiniteRepresentation
import DistinguishedPainleve.Section2LaguerreConfluent
import DistinguishedPainleve.Section2LaguerreMehler
import DistinguishedPainleve.Section2Theorem

/-! Proposition 2.6. The finite deformation is evaluated by the confluent
Laguerre determinant (61). Its value at zero fixes the normalization. The
fixed-degree matrix then converges by Mehler–Heine, and the analytic
characteristic-function convergence gives the logarithmic derivative (62). -/

open Filter Finset MeasureTheory Polynomial
open scoped BigOperators Topology

namespace DistinguishedPainleve

noncomputable section

private theorem det_laguerreConfluentMatrix_eq_classical {N s : ℕ} (hN : s - 1 ≤ N) (u : ℝ) :
    (laguerreConfluentMatrix N s u).det =
      ((∏ i : Fin s, (-1 : ℝ) ^ i.val / (i.val.factorial : ℝ)) *
        (∏ j : Fin s, (-1 : ℝ) ^ (N + j.val) * ((N + j.val).factorial : ℝ))) *
        (laguerreClassicalConfluentMatrix N s u).det := by
  let r (i : Fin s) : ℝ := (-1 : ℝ) ^ i.val / (i.val.factorial : ℝ)
  let c (j : Fin s) : ℝ := (-1 : ℝ) ^ (N + j.val) * ((N + j.val).factorial : ℝ)
  let A := laguerreClassicalConfluentMatrix N s u
  let B : Matrix (Fin s) (Fin s) ℝ := Matrix.of (fun i j => c j * A i j)
  have he : laguerreConfluentMatrix N s u = Matrix.of (fun i j => r i * B i j) := by
    ext i j
    change (Polynomial.taylor (-u) (InverseWishart.monicLaguerrePolynomial s (N + j.val))).coeff i.val =
      r i * (c j * (classicalLaguerre (s + i.val) (N + j.val - i.val)).eval (-u))
    have hp : InverseWishart.monicLaguerrePolynomial s (N + j.val) =
        c j • classicalLaguerre s (N + j.val) := by
      apply Polynomial.funext
      intro x
      simpa only [Polynomial.eval_smul, smul_eq_mul, c] using
        eval_monicLaguerrePolynomial_eq_classical s (N + j.val) x
    rw [hp, map_smul, Polynomial.coeff_smul, taylor_classicalLaguerre (by omega), smul_eq_mul]
    unfold r
    ring
  rw [he, Matrix.det_mul_column, Matrix.det_mul_row, mul_assoc]

/-- The Hankel comparison with the finite determinant (61). The factor is
independent of the deformation and is removed by normalization at zero. -/
theorem deformedLaguerreHankel_eq_laguerrePaperMatrix {N s : ℕ} (hN : s - 1 ≤ N) :
    ∃ c : ℝ, ∀ u : ℝ,
      deformedLaguerreHankel N s s u = c * (laguerrePaperMatrix N s u).det := by
  obtain ⟨c, hc⟩ := deformedLaguerreHankel_eq_confluent N s
  refine ⟨c * ((∏ i : Fin s, (-1 : ℝ) ^ i.val / (i.val.factorial : ℝ)) *
    (∏ j : Fin s, (-1 : ℝ) ^ (N + j.val) * ((N + j.val).factorial : ℝ))) *
    (Equiv.Perm.sign (Fin.revPerm (n := s)) : ℝ), fun u => ?_⟩
  rw [hc, det_laguerreConfluentMatrix_eq_classical hN, det_laguerreClassicalConfluentMatrix hN]
  ring

/-- The finite characteristic function in (61), with its normalizing
constant written as the reciprocal of the determinant at zero. -/
theorem finitePhi_eq_laguerrePaperMatrix_ratio (n s : ℕ) (hn : s - 1 ≤ n + 1) (t : ℝ) :
    JointMoments.normalizedTraceCharacteristic (n + 1) (s : ℝ) t =
      (Real.exp (-|t| / 2) *
        ((laguerrePaperMatrix (n + 1) s (|t| / ((n + 1 : ℕ) : ℝ))).det /
          (laguerrePaperMatrix (n + 1) s 0).det) : ℝ) := by
  let N := n + 1
  let D := laguerrePaperMatrix N s
  let hs := naturalParameter_admissible s
  obtain ⟨c, hc⟩ := deformedLaguerreHankel_eq_laguerrePaperMatrix hn
  let k : ℝ := ((N.factorial : ℝ) / laguerreMassConstant N s) * c
  have hF (v : ℝ) (hv : 0 ≤ v) :
      JointMoments.normalizedTraceCharacteristic N (s : ℝ) v =
        (Real.exp (-v / 2) * (k * (D (v / (N : ℝ))).det) : ℝ) := by
    rw [finiteIntegralRepresentation _ _ _ (Nat.succ_pos n) hs hv,
      laguerrePhi_ofReal_eq _ _ hv,
      integral_laguerreRealIntegrand_eq_hankel _ hs (div_nonneg hv (Nat.cast_nonneg _)), hc]
    congr 1
    dsimp [k, D]
    ring
  have hz : k * (D 0).det = 1 := by
    haveI := JointMoments.huaPickrellFiniteLaw N (s : ℝ) (Nat.succ_pos n) hs
    have hz := hF 0 le_rfl
    rw [JointMoments.normalizedTraceCharacteristic_zero, zero_div, neg_zero, zero_div,
      Real.exp_zero, one_mul] at hz
    exact (Complex.ofReal_injective (by simpa only [Complex.ofReal_one] using hz)).symm
  have hD : (D 0).det ≠ 0 := by
    intro hd
    rw [hd, mul_zero] at hz
    exact zero_ne_one hz
  have hk : k = (D 0).det⁻¹ := by
    simpa only [one_div] using (((eq_div_iff hD).2 hz) : k = 1 / (D 0).det)
  have hp (v : ℝ) (hv : 0 ≤ v) :
      JointMoments.normalizedTraceCharacteristic N (s : ℝ) v =
        (Real.exp (-v / 2) * ((D (v / (N : ℝ))).det / (D 0).det) : ℝ) := by
    rw [hF v hv, hk, mul_comm ((D 0).det⁻¹), ← div_eq_mul_inv]
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hp t ht
  · rw [abs_of_nonpos ht, ← finitePhi_even s hs n t]
    exact hp (-t) (neg_nonneg.mpr ht)

private theorem finitePhi_eq_scaledLaguerreDifference_ratio (n s : ℕ) (hs : 0 < s)
    (hn : s - 1 ≤ n + 1) (t : ℝ) :
    JointMoments.normalizedTraceCharacteristic (n + 1) (s : ℝ) t =
      (Real.exp (-|t| / 2) *
        ((scaledLaguerreDifferenceMatrix (n + 1) s (|t| / ((n + 1 : ℕ) : ℝ))).det /
          (scaledLaguerreDifferenceMatrix (n + 1) s 0).det) : ℝ) := by
  rw [finitePhi_eq_laguerrePaperMatrix_ratio _ _ hn _]
  simp only [det_laguerrePaperMatrix_eq_difference hn, det_scaledLaguerreDifferenceMatrix]
  have hd : 0 < ((n + 1 + s - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < n + 1 + s - 1 by omega)
  have hp : ((∏ i : Fin s, (((n + 1 + s - 1 : ℕ) : ℝ) ^ i.val)⁻¹) *
      (∏ j : Fin s, (((n + 1 + s - 1 : ℕ) : ℝ) ^ (j.val + 1))⁻¹)) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ hp]

/-- The modified Bessel determinant formula (60), with continuous normalization at zero. -/
theorem proposition2_6 : Proposition2_6 := by
  intro s hs t
  let D (u : ℝ) := (Matrix.of (fun i j : Fin s => modifiedBesselSeries (i.val + j.val + 1) u)).det
  have hDz : D 0 = (-1 : ℝ) ^ (s * (s - 1) / 2) * JointMoments.barnesConstant (s : ℝ) :=
    det_modifiedBesselSeries_zero s
  have hD0 : D 0 ≠ 0 := by
    rw [hDz]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (JointMoments.barnesConstant_pos _).ne'
  have hq := (tendsto_scaledLaguerreDifference_det s hs |t|).div
    (by simpa only [zero_div] using tendsto_scaledLaguerreDifference_det s hs 0) hD0
  have hq' := Complex.continuous_ofReal.continuousAt.tendsto.comp (hq.const_mul (Real.exp (-|t| / 2)))
  have hQ : Tendsto (fun n : ℕ => JointMoments.normalizedTraceCharacteristic (n + 1) (s : ℝ) t)
      atTop (𝓝 ((Real.exp (-|t| / 2) * (D |t| / D 0) : ℝ) : ℂ)) := by
    apply hq'.congr'
    filter_upwards [eventually_ge_atTop s] with n hn
    exact (finitePhi_eq_scaledLaguerreDifference_ratio n s hs (by omega) t).symm
  rw [tendsto_nhds_unique (tendsto_finitePhi _ (naturalParameter_admissible s) _) hQ]
  congr 1
  rw [hDz]
  set e := s * (s - 1) / 2
  have hsign : (-1 : ℝ) ^ e * (-1 : ℝ) ^ e = 1 := by rw [← mul_pow]; norm_num
  change Real.exp (-|t| / 2) * (D |t| / ((-1 : ℝ) ^ e * JointMoments.barnesConstant (s : ℝ))) =
    (-1 : ℝ) ^ e * Real.exp (-|t| / 2) / JointMoments.barnesConstant (s : ℝ) * D |t|
  simp only [div_eq_mul_inv, mul_inv_rev, inv_eq_of_mul_eq_one_right hsign]
  ring

/-- Equation (62), with the powers of `|t|` already canceled in the Bessel
determinant. The determinant has a constant nonzero real normalization. -/
theorem tendsto_deriv_log_finitePhi_integer (s : ℕ) (hs : 0 < s) {t : ℝ} (ht : t ≠ 0) :
    Tendsto (fun n : ℕ => deriv (fun x => Real.log
      (JointMoments.normalizedTraceCharacteristic (n + 1) (s : ℝ) x).re) t) atTop
      (𝓝 (deriv (fun x => Real.log (Real.exp (-|x| / 2) *
        (Matrix.of (fun i j : Fin s => modifiedBesselSeries (i.val + j.val + 1) |x|)).det)) t)) := by
  let hs' := naturalParameter_admissible s
  let c : ℝ := (-1 : ℝ) ^ (s * (s - 1) / 2) / JointMoments.barnesConstant (s : ℝ)
  let B (x : ℝ) : ℝ := Real.exp (-|x| / 2) *
    (Matrix.of (fun i j : Fin s => modifiedBesselSeries (i.val + j.val + 1) |x|)).det
  have hc : c ≠ 0 := div_ne_zero (pow_ne_zero _ (by norm_num))
    (JointMoments.barnesConstant_pos _).ne'
  have hφ (x : ℝ) : (phi s hs' x).re = c * B x := by
    rw [proposition2_6 s hs, Complex.ofReal_re]
    dsimp [c, B]
    ring
  have hB (x : ℝ) : B x ≠ 0 := by
    have hpos := (phi_real_pos s hs' x).2
    rw [hφ x] at hpos
    exact right_ne_zero_of_mul hpos.ne'
  have hlog : (fun x => Real.log (phi s hs' x).re) =
      (fun x => Real.log c + Real.log (B x)) := by
    funext x
    rw [hφ, Real.log_mul hc (hB x)]
  have h := tendsto_iteratedDeriv_finiteTau_of_ne_zero finiteIntegralRepresentation s hs' 0 ht
  simp only [iteratedDeriv_zero, finiteTau, tau, hlog, deriv_const_add] at h
  have := h.const_mul t⁻¹
  simpa only [← mul_assoc, inv_mul_cancel₀ ht, one_mul, B] using this

end

end DistinguishedPainleve

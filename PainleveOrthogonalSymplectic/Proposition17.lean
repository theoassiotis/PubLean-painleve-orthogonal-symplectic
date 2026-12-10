import PainleveOrthogonalSymplectic.JacobiPaperMainTheorems

/-! The uniform relative estimate (22) follows from the stronger finite-rank
representation and its zeroth-order correction estimate. -/

open Set MeasureTheory

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- Proposition 1.7 and the full positive-left-shape extension discussed
after (22). The leading term uses (24) for the actual model scalar. -/
theorem jacobiLaplaceAtHalf_relative_error {a b : ℝ} (ha : 0 < a) (hb : -1 < b) :
    ∃ δ ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ N₀ > 0, ∀ N ≥ N₀, ∀ z ∈ Ioc 0 δ,
      |jacobiLaplaceAtHalf N a b z /
        Real.exp (∫ x in (0 : ℝ)..z, (rhModelSigma a x + x) / x) - 1| ≤ K / (N : ℝ) := by
  obtain ⟨N₀, hN₀, δ, hδ, h⟩ := proposition1_8 a (by linarith)
  obtain ⟨f, hRep, _, hJets⟩ := h b hb
  obtain ⟨C, hC, hF⟩ := hJets 0
  let B := 2 + 1 / a
  let K := 2 * C * B
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 0 < K := by dsimp [K]; positivity
  let ε := min (δ 0) K⁻¹
  have hε : ε ∈ Ioo (0 : ℝ) 1 := ⟨lt_min (hδ 0).1 (inv_pos.mpr hK),
    (min_le_left _ _).trans_lt (hδ 0).2⟩
  refine ⟨ε, hε, 2*K, by positivity, N₀, hN₀, ?_⟩
  intro N hN z hz
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN₀.trans_le hN
  have hnpos : 0 < (N : ℝ) := zero_lt_one.trans_le hn
  have hRho {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (δ 0)) : rho a 1 t ≤ B := by
    have ht₁ : t ≤ 1 := ht.2.trans (hδ 0).2.le
    unfold rho
    norm_num only [Nat.cast_one, add_sub_cancel_right]
    split_ifs
    · have hlog := (Real.abs_log_mul_self_rpow_lt t a ht.1 ht₁ ha).le
      rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg ht.1.le _), mul_comm] at hlog
      dsimp [B]
      linarith
    · rw [mul_one]
      have hp := Real.rpow_le_one ht.1.le ht₁ ha.le
      dsimp [B]
      linarith [one_div_nonneg.mpr ha.le]
  have hPoint {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (δ 0)) : |f N t| ≤ K / (N : ℝ) := by
    have h₁ : 1 / (N : ℝ) ≤ 1 := (div_le_iff₀ hnpos).mpr (by simpa using hn)
    have hf := hF N hN t ht
    simp only [iteratedDeriv_zero, zero_add] at hf
    calc
      _ ≤ C * (rho a 1 t / (N : ℝ)) * (1 + 1 / (N : ℝ)) := hf
      _ ≤ C * (B / (N : ℝ)) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hRho ht) hnpos.le)
          hC.le) (by linarith) (by positivity : 0 ≤ 1 + 1 / (N : ℝ))
          (by positivity)
      _ = _ := by dsimp [K]; ring
  have hAverage {x : ℝ} (hx : x ∈ Ioc 0 z) :
      |(∫ t in (0 : ℝ)..x, f N t) / x| ≤ K / (N : ℝ) := by
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := x) (f := f N) (C := K / (N : ℝ)) (by
        rw [uIoc_of_le hx.1.le]
        intro t ht
        rw [Real.norm_eq_abs]
        exact hPoint ⟨ht.1, ht.2.trans (hx.2.trans (hz.2.trans (min_le_left _ _)))⟩)
    rw [abs_div, abs_of_pos hx.1, div_le_iff₀ hx.1]
    simpa only [Real.norm_eq_abs, sub_zero, abs_of_pos hx.1] using hI
  let u := ∫ x in (0 : ℝ)..z, (∫ t in (0 : ℝ)..x, f N t) / x
  have hU : |u| ≤ (K / (N : ℝ)) * z := by
    have hI := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := z) (f := fun x => (∫ t in (0 : ℝ)..x, f N t) / x)
      (C := K / (N : ℝ)) (by
        rw [uIoc_of_le hz.1.le]
        intro x hx
        rw [Real.norm_eq_abs]
        exact hAverage hx)
    simpa only [u, Real.norm_eq_abs, sub_zero, abs_of_pos hz.1] using hI
  have hSmall : |u| ≤ 1 := by
    apply hU.trans
    calc
      _ ≤ K * z := mul_le_mul_of_nonneg_right (div_le_self hK.le hn) hz.1.le
      _ ≤ K * K⁻¹ := mul_le_mul_of_nonneg_left (hz.2.trans (min_le_right _ _)) hK.le
      _ = 1 := mul_inv_cancel₀ hK.ne'
  rw [(hRep N (hN₀.trans_le hN) z hz.1).2.2.2, mul_comm, mul_div_cancel_right₀ _
    (Real.exp_ne_zero _)]
  change |Real.exp u - 1| ≤ _
  calc
    _ ≤ 2 * |u| := Real.abs_exp_sub_one_le hSmall
    _ ≤ 2 * (K / (N : ℝ)) * 1 := by
      calc
        _ ≤ 2 * ((K / (N : ℝ)) * z) := mul_le_mul_of_nonneg_left hU (by norm_num)
        _ = 2 * (K / (N : ℝ)) * z := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hz.2.trans hε.2.le) (by positivity)
    _ = _ := by ring

end
end PainleveOrthogonalSymplectic

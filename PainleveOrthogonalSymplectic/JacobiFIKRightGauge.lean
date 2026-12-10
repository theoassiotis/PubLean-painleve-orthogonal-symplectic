import PainleveOrthogonalSymplectic.JacobiFIKJump
import PainleveOrthogonalSymplectic.RHLocalMatching

/-! Exact diagonal gauges for the Jacobi jump and its right Bessel endpoint. -/

open Filter Set SymplecticOrthogonal
open scoped Topology Matrix Matrix.Norms.Operator

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The square root of the analytic part of the Jacobi weight near `1`. -/
def jacobiRightWeightRoot (α t : ℝ) (z : ℂ) : ℂ :=
  z ^ ((α : ℂ) / 2) * Complex.exp (-(t : ℂ) / (2 * z))

theorem analyticAt_jacobiRightWeightRoot (α t : ℝ) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (jacobiRightWeightRoot α t) z := by
  have hz₀ := Complex.slitPlane_ne_zero (Or.inl hz)
  have hpow : AnalyticAt ℂ (fun u : ℂ => u ^ ((α : ℂ) / 2)) z :=
    analyticAt_id.cpow analyticAt_const (Or.inl hz)
  have harg : AnalyticAt ℂ (fun u : ℂ => -(t : ℂ) / (2 * u)) z :=
    analyticAt_const.div (analyticAt_const.fun_mul analyticAt_id) (mul_ne_zero (by norm_num) hz₀)
  exact hpow.mul harg.cexp

theorem jacobiRightWeightRoot_ne_zero (α t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    jacobiRightWeightRoot α t z ≠ 0 :=
  mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hz)) (Complex.exp_ne_zero _)

theorem jacobiRightWeightRoot_real_sq (α t : ℝ) {v : ℝ} (hv : 0 < v) :
    jacobiRightWeightRoot α t (v : ℂ) ^ 2 = ((v ^ α * Real.exp (-t / v) : ℝ) : ℂ) := by
  have hv₀ : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  unfold jacobiRightWeightRoot
  rw [mul_pow, pow_two ((v : ℂ) ^ ((α : ℂ) / 2)), ← Complex.cpow_add _ _ hv₀,
    show (α : ℂ) / 2 + (α : ℂ) / 2 = (α : ℂ) by ring, pow_two, ← Complex.exp_add,
    show -(t : ℂ) / (2 * (v : ℂ)) + -(t : ℂ) / (2 * (v : ℂ)) = -(t : ℂ) / (v : ℂ) by ring]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_cpow hv.le]

/-- The right diagonal gauge built from a scalar square root. -/
def jacobiRightWeightGauge (α t : ℝ) (z : ℂ) : RHMatrix :=
  rhDiagonal (jacobiRightWeightRoot α t z) (jacobiRightWeightRoot α t z)⁻¹

theorem analyticAt_jacobiRightWeightGauge (α t : ℝ) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (jacobiRightWeightGauge α t) z := by
  have h := analyticAt_jacobiRightWeightRoot α t hz
  exact analyticAt_rhDiagonal_comp h
    (h.inv (jacobiRightWeightRoot_ne_zero α t (Complex.slitPlane_ne_zero (Or.inl hz))))

theorem det_jacobiRightWeightGauge (α t : ℝ) {z : ℂ} (hz : z ≠ 0) :
    (jacobiRightWeightGauge α t z).det = 1 := by
  rw [jacobiRightWeightGauge, det_rhDiagonal, mul_inv_cancel₀ (jacobiRightWeightRoot_ne_zero α t hz)]

private theorem rhUpper_mul_diagonal_of_weight {d J j : ℂ} (hd : d ≠ 0) (h : J = d ^ 2 * j) :
    rhUpper J * rhDiagonal d d⁻¹ = rhDiagonal d d⁻¹ * rhUpper j := by
  subst J
  ext i k
  fin_cases i <;> fin_cases k <;> simp [rhUpper, rhDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
  field_simp

/-- A diagonal right gauge removes any analytic square factor from the actual FIK jump. -/
theorem jacobiFIK_rightGauge_trace_jump {a b t α : ℝ} {v : ℝ} {j : ℂ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) (hv : v ∈ Ioo 0 1)
    (hj : (inverseJacobiWeight a b t v : ℂ) = jacobiRightWeightRoot α t (v : ℂ) ^ 2 * j) :
    ∃ U L : RHMatrix,
      Tendsto (fun z => jacobiFIKMatrix ha hb ht n z * jacobiRightWeightGauge α t z)
        (𝓝[{z : ℂ | 0 < z.im}] (v : ℂ)) (𝓝 U) ∧
      Tendsto (fun z => jacobiFIKMatrix ha hb ht n z * jacobiRightWeightGauge α t z)
        (𝓝[{z : ℂ | z.im < 0}] (v : ℂ)) (𝓝 L) ∧ U = L * rhUpper j := by
  obtain ⟨U, L, hU, hL, hJump⟩ := jacobiFIKMatrix_trace_jump ha hb ht n hv
  have hv₀ : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.1.ne'
  have hc := (analyticAt_jacobiRightWeightGauge α t (z := (v : ℂ)) (by simpa using hv.1)).continuousAt
  refine ⟨_, _, hU.mul (hc.tendsto.mono_left nhdsWithin_le_nhds),
    hL.mul (hc.tendsto.mono_left nhdsWithin_le_nhds), ?_⟩
  change U * jacobiRightWeightGauge α t (v : ℂ) = _
  change U = L * rhUpper (inverseJacobiWeight a b t v : ℂ) at hJump
  rw [hJump, mul_assoc, jacobiRightWeightGauge,
    rhUpper_mul_diagonal_of_weight (jacobiRightWeightRoot_ne_zero α t hv₀) hj, ← mul_assoc]

/-- The deformation exponential disappears from the jump on the entire open interval. -/
theorem jacobiFIK_timeGauge_trace_jump {a b t : ℝ} {v : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) (hv : v ∈ Ioo 0 1) :
    ∃ U L : RHMatrix,
      Tendsto (fun z => jacobiFIKMatrix ha hb ht n z * jacobiRightWeightGauge 0 t z)
        (𝓝[{z : ℂ | 0 < z.im}] (v : ℂ)) (𝓝 U) ∧
      Tendsto (fun z => jacobiFIKMatrix ha hb ht n z * jacobiRightWeightGauge 0 t z)
        (𝓝[{z : ℂ | z.im < 0}] (v : ℂ)) (𝓝 L) ∧ U = L * rhUpper (jacobiWeight a b v : ℂ) := by
  apply jacobiFIK_rightGauge_trace_jump ha hb ht n hv
  rw [jacobiRightWeightRoot_real_sq 0 t hv.1, inverseJacobiWeight, Complex.ofReal_mul]
  simp [mul_comm]

/-- The local right gauge isolates the single right-endpoint exponent `b`.
It applies to the entire paper range, including `-1 < b ≤ 0`. -/
theorem jacobiFIK_rightBesselGauge_trace_jump {a b t : ℝ} {v : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t) (n : ℕ) (hv : v ∈ Ioo 0 1) :
    ∃ U L : RHMatrix,
      Tendsto (fun z => jacobiFIKMatrix ha hb ht n z * jacobiRightWeightGauge a t z)
        (𝓝[{z : ℂ | 0 < z.im}] (v : ℂ)) (𝓝 U) ∧
      Tendsto (fun z => jacobiFIKMatrix ha hb ht n z * jacobiRightWeightGauge a t z)
        (𝓝[{z : ℂ | z.im < 0}] (v : ℂ)) (𝓝 L) ∧ U = L * rhUpper (((1 - v) ^ b : ℝ) : ℂ) := by
  apply jacobiFIK_rightGauge_trace_jump ha hb ht n hv
  rw [jacobiRightWeightRoot_real_sq a t hv.1, inverseJacobiWeight, jacobiWeight]
  push_cast only [Real.rpow_eq_pow, Complex.ofReal_mul]
  ring

/-- Uniform control of the right analytic gauge and its inverse on a fixed
right-endpoint disk, at the paper's scaled time `t=x/(2N²)`. -/
theorem exists_jacobiRightWeightGauge_uniform_bound (a T : ℝ) {r : ℝ} (hr : r < 1) :
    ∃ C > 0, ∀ x ∈ Icc (0 : ℝ) T, ∀ N : ℕ, 0 < N → ∀ z ∈ Metric.closedBall (1 : ℂ) r,
      ‖jacobiRightWeightGauge a (x / (2 * (N : ℝ) ^ 2)) z‖ ≤ C := by
  let S := Icc (0 : ℝ) T ×ˢ Metric.closedBall (1 : ℂ) r
  let F : ℝ × ℂ → RHMatrix := fun p => jacobiRightWeightGauge a p.1 p.2
  have hS := (isCompact_Icc (a := (0 : ℝ)) (b := T)).prod
    (isCompact_closedBall (1 : ℂ) r)
  have hdiag : Continuous (fun p : ℂ × ℂ => rhDiagonal p.1 p.2) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    fin_cases i <;> fin_cases j <;> simp [rhDiagonal] <;> fun_prop
  have hF : ContinuousOn F S := by
    intro p hp
    have hpz : ‖p.2 - (1 : ℂ)‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hp.2
    have hre : 0 < p.2.re := by
      have h := (abs_le.mp ((Complex.abs_re_le_norm (p.2 - 1)).trans hpz)).1
      simp only [Complex.sub_re, Complex.one_re] at h
      linarith
    have hn : p.2 ≠ 0 := Complex.slitPlane_ne_zero (Or.inl hre)
    have hpow : ContinuousAt (fun q : ℝ × ℂ => q.2 ^ ((a : ℂ) / 2)) p :=
      (analyticAt_id.cpow (analyticAt_const (v := ((a : ℂ) / 2))) (Or.inl hre)).continuousAt.comp
        continuous_snd.continuousAt
    have hNum : ContinuousAt (fun q : ℝ × ℂ => -(q.1 : ℂ)) p := by fun_prop
    have hDen : ContinuousAt (fun q : ℝ × ℂ => (2 : ℂ) * q.2) p := by fun_prop
    have he : ContinuousAt (fun q : ℝ × ℂ => Complex.exp (-(q.1 : ℂ) / (2 * q.2))) p :=
      Complex.continuous_exp.continuousAt.comp (hNum.div hDen (mul_ne_zero (by norm_num) hn))
    have hG : ContinuousAt (fun q : ℝ × ℂ => jacobiRightWeightRoot a q.1 q.2) p := hpow.mul he
    have hInv := hG.inv₀ (jacobiRightWeightRoot_ne_zero a p.1 hn)
    exact (hdiag.continuousAt.comp (hG.prodMk hInv)).continuousWithinAt
  obtain ⟨B, hB⟩ := hS.bddAbove_image hF.norm
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx N hN z hz
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (Nat.succ_le_of_lt hN)
  have hc : (1 : ℝ) ≤ 2 * (N : ℝ) ^ 2 := by nlinarith [sq_nonneg ((N : ℝ) - 1)]
  have hp : (x / (2 * (N : ℝ) ^ 2), z) ∈ S :=
    ⟨⟨div_nonneg hx.1 (zero_le_one.trans hc), (div_le_self hx.1 hc).trans hx.2⟩, hz⟩
  exact (hB (mem_image_of_mem _ hp)).trans (le_max_right _ _)

end
end PainleveOrthogonalSymplectic

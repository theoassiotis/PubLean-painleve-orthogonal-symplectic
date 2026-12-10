import PainleveOrthogonalSymplectic.JacobiFIKUpperTrace
import PainleveOrthogonalSymplectic.JacobiHardEdgeGauge

/-! The passage from the finite Jacobi transformation (162) to (167). -/

open Filter Set SymplecticOrthogonal
open scoped Topology Matrix Matrix.Norms.Operator

namespace PainleveOrthogonalSymplectic

noncomputable section

/-- The scalar Jacobi factor in (162) is the inverse square root of the actual weight. -/
theorem jacobiHardEdgeWeightInverseHalf_eq_weight {a b t w : ℝ} (hw : w ∈ Ioo 0 1) :
    jacobiHardEdgeWeightInverseHalf a b t w = ((inverseJacobiWeight a b t w ^ (-1 / 2 : ℝ) : ℝ) : ℂ) := by
  have h₀ : 0 < 1 - w := sub_pos.mpr hw.2
  have h₁ : 0 < w ^ a := Real.rpow_pos_of_pos hw.1 a
  have h₂ : 0 < (1 - w) ^ b := Real.rpow_pos_of_pos h₀ b
  unfold jacobiHardEdgeWeightInverseHalf inverseJacobiWeight jacobiWeight
  push_cast only [Real.rpow_eq_pow]
  rw [Real.mul_rpow (mul_nonneg h₁.le h₂.le) (Real.exp_pos _).le, Real.mul_rpow h₁.le h₂.le,
    ← Real.rpow_mul hw.1.le, ← Real.rpow_mul h₀.le, Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp]
  congr 2 <;> ring

/-- Equation (167) follows from a verified upper trace transformation (162).
The actual model-origin condition and its full lower trace supply the intermediate
factor (165), including the lower-triangular phase and the limit `exp (t/6)`. -/
theorem jacobiFIK_zero_factorization_of_upperTrace {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (n : ℕ)
    {Ψ : ℂ → RHMatrix} {C₁ : RHMatrix} {R E : ℝ → RHMatrix}
    (hΨ : ModelRH a (2 * ((n + 1 : ℕ) : ℝ) ^ 2 * t) Ψ C₁)
    (hR : ContinuousAt R 0) (hE : ContinuousAt E 0)
    (h162 : ∀ᶠ w : ℝ in 𝓝[>] 0, ∃ M : RHMatrix,
      rhTrace Ψ 1 (-(jacobiHardEdgeRadius (n + 1) w : ℂ)) false M ∧
      let p := rhPhase ((a - 1) / 2)
      let W := ((inverseJacobiWeight a b t w ^ (-1 / 2 : ℝ) : ℝ) : ℂ)
      jacobiFIKUpperTrace ha hb ht.le n w =
        rhDiagonal ((4 : ℂ) ^ (n + 1))⁻¹ (4 ^ (n + 1)) * R w * E w * M *
          rhDiagonal p p⁻¹ * rhLower 1 * rhDiagonal W W⁻¹) :
    ∃ Q : RHMatrix, Q.det = 1 ∧
      let d := -Complex.I * (((2 * ((n + 1 : ℕ) : ℝ)) ^ a * Real.exp (t / 6) : ℝ) : ℂ)
      jacobiFIKMatrix ha hb ht.le n 0 =
        rhDiagonal ((4 : ℂ) ^ (n + 1))⁻¹ (4 ^ (n + 1)) * R 0 * E 0 * Q * rhDiagonal d d⁻¹ := by
  let N := n + 1
  have hN : 0 < N := Nat.succ_pos n
  let x : ℝ := 2 * (N : ℝ) ^ 2 * t
  have hx : 0 < x := by dsimp [x]; positivity
  let p := rhPhase ((a - 1) / 2)
  let L := rhDiagonal ((4 : ℂ) ^ N)⁻¹ (4 ^ N)
  let r := jacobiHardEdgeRadius N
  let d := -Complex.I * (((2 * (N : ℝ)) ^ a * Real.exp (t / 6) : ℝ) : ℂ)
  obtain ⟨δ, A, hδ, hA, hdet, hΨ0⟩ := hΨ.origin
  have hA0 : 0 ∈ Metric.ball (0 : ℂ) δ := Metric.mem_ball_self hδ
  let Q := A 0 * rhUpper (rhOriginCauchy a x 0)
  refine ⟨Q, ?_, ?_⟩
  · simp [Q, Matrix.det_mul, hdet _ hA0, det_rhUpper]
  have hr := tendsto_jacobiHardEdgeRadius_zero_right N hN
  have hξ : Tendsto (fun w => -(r w : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Complex.ofReal_zero, neg_zero, Function.comp_apply] using
      (((Complex.continuous_ofReal.tendsto (0 : ℝ)).comp (hr.mono_right nhdsWithin_le_nhds)).neg)
  have hAcont := (hA _ hA0).continuousAt.tendsto.comp hξ
  have hLRE := ((tendsto_const_nhds (x := L)).mul
    (hR.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))).mul
      (hE.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  have hQ := tendsto_jacobiHardEdge_modelBoundary_matching (b := b) hN ha ht
  have hprod := (hLRE.mul hAcont).mul hQ
  have hsmall : ∀ᶠ w : ℝ in 𝓝[>] 0, w ∈ Ioo (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with w hw hw₁
    exact ⟨hw, hw₁⟩
  have hrad : ∀ᶠ w : ℝ in 𝓝[>] 0, r w < δ :=
    (hr.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hδ)
  have hEq : Tendsto (jacobiFIKUpperTrace ha hb ht.le n) (𝓝[>] 0)
      (𝓝 (L * R 0 * E 0 * A 0 * (rhUpper (rhOriginCauchy a x 0) * rhDiagonal d d⁻¹))) := by
    refine hprod.congr' ?_
    filter_upwards [hsmall, hrad, h162] with w hw hrd hw162
    obtain ⟨M, hM, hY⟩ := hw162
    dsimp only at hY
    have hM_eq := eq_rhOriginLowerBoundary_of_trace ha hx.le (jacobiHardEdgeRadius_pos hN hw.1)
      hrd hA hΨ0 hM
    rw [hM_eq, ← jacobiHardEdgeWeightInverseHalf_eq_weight hw] at hY
    simpa only [L, r, Function.comp_apply, mul_assoc] using hY.symm
  have hfinal := tendsto_nhds_unique (tendsto_jacobiFIKUpperTrace_zero ha hb ht n) hEq
  simpa only [Q, L, d, mul_assoc] using hfinal

end
end PainleveOrthogonalSymplectic

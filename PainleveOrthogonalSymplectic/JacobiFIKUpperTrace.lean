import PainleveOrthogonalSymplectic.JacobiFIKIdentity
import PainleveOrthogonalSymplectic.JacobiFIKJump
import PainleveOrthogonalSymplectic.RHLaxAlgebra

/-! The upper boundary value of the finite Jacobi FIK matrix at the hard edge. -/

open Filter Set SymplecticOrthogonal
open scoped Topology Matrix Matrix.Norms.Operator

namespace PainleveOrthogonalSymplectic
noncomputable section

/-- The upper trace on the orthogonality interval. Away from its interior, use the
actual matrix evaluated at the real coordinate, in particular at zero. -/
def jacobiFIKUpperTrace {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) (v : ℝ) : RHMatrix := by
  classical
  exact if hv : v ∈ Ioo 0 1 then (jacobiFIKMatrix_trace_jump ha hb ht n hv).choose
    else jacobiFIKMatrix ha hb ht n (v : ℂ)

theorem tendsto_jacobiFIKMatrix_upperTrace {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 ≤ t) (n : ℕ) {v : ℝ} (hv : v ∈ Ioo 0 1) :
    Tendsto (jacobiFIKMatrix ha hb ht n) (𝓝[{z : ℂ | 0 < z.im}] (v : ℂ))
      (𝓝 (jacobiFIKUpperTrace ha hb ht n v)) := by
  classical
  simp only [jacobiFIKUpperTrace, dite_eq_left hv]
  exact (jacobiFIKMatrix_trace_jump ha hb ht n hv).choose_spec.choose_spec.1

@[simp] theorem jacobiFIKUpperTrace_zero {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 ≤ t) (n : ℕ) :
    jacobiFIKUpperTrace ha hb ht n 0 = jacobiFIKMatrix ha hb ht n 0 := by
  simp [jacobiFIKUpperTrace]

private theorem upperHalfPlane_nhdsWithin_neBot (v : ℝ) :
    NeBot (𝓝[{z : ℂ | 0 < z.im}] (v : ℂ)) := by
  let f (r : ℝ) : ℂ := (v : ℂ) + (r : ℂ) * Complex.I
  have hfc : Continuous f :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (v : ℂ)) := by
    simpa [f] using (hfc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hmem : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ∈ {z : ℂ | 0 < z.im} := by
    refine eventually_nhdsWithin_of_forall fun r hr => ?_
    change 0 < (f r).im
    simpa [f, Complex.add_im, Complex.mul_im] using hr
  exact (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within f hlim hmem).neBot

/-- Any expression for the full upper boundary value agrees with the actual trace. -/
theorem eq_jacobiFIKUpperTrace_of_tendsto {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 ≤ t) (n : ℕ) {v : ℝ} (hv : v ∈ Ioo 0 1) {U : RHMatrix}
    (hU : Tendsto (jacobiFIKMatrix ha hb ht n) (𝓝[{z : ℂ | 0 < z.im}] (v : ℂ)) (𝓝 U)) :
    U = jacobiFIKUpperTrace ha hb ht n v := by
  have _ := upperHalfPlane_nhdsWithin_neBot v
  exact tendsto_nhds_unique hU (tendsto_jacobiFIKMatrix_upperTrace ha hb ht n hv)

/-- The upper Jacobi boundary trace tends to the actual endpoint matrix as the real
coordinate decreases to zero. This is (163) at every positive deformation time. -/
theorem tendsto_jacobiFIKUpperTrace_zero {a b t : ℝ} (ha : -1 < a) (hb : -1 < b)
    (ht : 0 < t) (n : ℕ) :
    Tendsto (jacobiFIKUpperTrace ha hb ht.le n) (𝓝[>] (0 : ℝ))
      (𝓝 (jacobiFIKMatrix ha hb ht.le n 0)) := by
  let Y := jacobiFIKMatrix ha hb ht.le n
  have hY := continuousWithinAt_jacobiFIKMatrix_zero ha hb ht n
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hδ, hδY⟩ := Metric.continuousWithinAt_iff.mp hY (ε / 2) (half_pos hε)
  have hsmall : ∀ᶠ v : ℝ in 𝓝[>] (0 : ℝ), v < min 1 δ :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (lt_min zero_lt_one hδ))
  filter_upwards [self_mem_nhdsWithin, hsmall] with v hv hsmallv
  have hv₀ : 0 < v := hv
  have hvi : v ∈ Ioo (0 : ℝ) 1 := ⟨hv₀, hsmallv.trans_le (min_le_left _ _)⟩
  have hvδ : (v : ℂ) ∈ Metric.ball 0 δ := by
    simpa [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hv₀.le]
      using hsmallv.trans_le (min_le_right _ _)
  have hball : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (v : ℂ), z ∈ Metric.ball 0 δ :=
    mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hvδ)
  have hlocal : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (v : ℂ), dist (Y z) (Y 0) ≤ ε / 2 := by
    filter_upwards [self_mem_nhdsWithin, hball] with z hz hzδ
    have hzCut : jacobiOffCut z := by
      intro r _ he
      change 0 < z.im at hz
      simp [he] at hz
    exact (hδY hzCut hzδ).le
  have _ := upperHalfPlane_nhdsWithin_neBot v
  have hdist := (tendsto_jacobiFIKMatrix_upperTrace ha hb ht.le n hvi).dist
    (tendsto_const_nhds (x := Y 0))
  exact (le_of_tendsto hdist hlocal).trans_lt (half_lt_self hε)

/-- The product in (161) is recovered from a single entry of the determinant-one
conjugation by the actual finite endpoint. -/
theorem jacobiFIK_endpoint_entryProduct_eq_sigma3 {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (n : ℕ) :
    let Y := jacobiFIKMatrix ha hb ht.le n 0
    Y 0 1 * Y 1 0 = (rhSigma3Conjugate Y 0 0 - 1) / 2 := by
  dsimp only
  rw [rhSigma3Conjugate_apply_zero_zero _ (det_jacobiFIKMatrix_zero ha hb ht n)]
  ring

/-- Equation (161) in the determinant-one conjugation form used to transport
the endpoint product through the transformations in Section 6. -/
theorem jacobiSigma_deriv_eq_fikSigma3 {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (n : ℕ) :
    let N : ℂ := ((n + 1 : ℕ) : ℂ)
    let Y := jacobiFIKMatrix ha hb ht.le n 0
    ((deriv (jacobiSigma (n + 1) a b) t : ℝ) : ℂ) =
      -(2 * N + (a : ℂ) + (b : ℂ)) * ((rhSigma3Conjugate Y 0 0 - 1) / 2) - N := by
  dsimp only
  rw [jacobiSigma_deriv_eq_fik ha hb ht n, jacobiFIK_endpoint_entryProduct_eq_sigma3 ha hb ht n]

/-- The algebraic step from the factorization in (167) to the endpoint product.
Both diagonal factors cancel, leaving the transported model conjugation. -/
theorem jacobiFIK_endpoint_entryProduct_of_factorization {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (n : ℕ) (R E Q D : RHMatrix)
    {d : ℂ} (hd : d ≠ 0)
    (hY : jacobiFIKMatrix ha hb ht.le n 0 =
      rhDiagonal ((4 : ℂ) ^ (n + 1))⁻¹ ((4 : ℂ) ^ (n + 1)) *
        R * E * Q * rhDiagonal d d⁻¹)
    (hQ : rhSigma3Conjugate Q = D) :
    let Y := jacobiFIKMatrix ha hb ht.le n 0
    Y 0 1 * Y 1 0 = ((R * (E * D * E.adjugate) * R.adjugate) 0 0 - 1) / 2 := by
  exact rh_entryProduct_transport _ R E Q D (det_jacobiFIKMatrix_zero ha hb ht n)
    (inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))) (mul_inv_cancel₀ hd) hY hQ

end
end PainleveOrthogonalSymplectic

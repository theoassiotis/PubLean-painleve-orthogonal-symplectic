module

public import SymplecticOrthogonal.EigenangleTilt
public import SymplecticOrthogonal.JacobiAngularMoments

/-! Match the finite torus expectation to the scaled Jacobi convergence. -/

open Filter MeasureTheory InverseWishart
open scoped BigOperators Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

theorem jacobiAngularDerivativeMoment_eq_rankPower_mul {N m : ℕ} (hN : 0 < N)
    (h : Fin m → ℝ) {x : Fin N → ℝ} (hx : ∀ j, 0 < x j) :
    jacobiAngularDerivativeMoment h x = (N : ℝ) ^ momentWeight h *
      powerMoment h (fun i => scaledJacobiAngularDerivative (i.val + 1) x) := by
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hxs (u : ℝ) (hu : u ∈ List.ofFn x) : 0 < u := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    exact hx j
  have he (i : Fin m) : jacobiAngularProductAmplitude (List.ofFn x) (i.val + 1) =
      (N : ℝ) ^ (i.val + 1) * scaledJacobiAngularDerivative (i.val + 1) x := by
    rw [scaledJacobiAngularDerivative, norm_iteratedDeriv_jacobiAngularProduct hxs, mul_comm,
      div_mul_cancel₀ _ (pow_ne_zero _ hN₀.ne')]
  unfold jacobiAngularDerivativeMoment powerMoment momentWeight
  change (∏ i, jacobiAngularProductAmplitude (List.ofFn x) (i.val + 1) ^ h i) =
    (N : ℝ) ^ (∑ i, (i.val + 1 : ℝ) * h i) * ∏ i, scaledJacobiAngularDerivative (i.val + 1) x ^ h i
  rw [Real.rpow_sum_of_pos hN₀, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hscaled : 0 ≤ scaledJacobiAngularDerivative (i.val + 1) x :=
    div_nonneg (norm_nonneg _) (pow_nonneg hN₀.le _)
  rw [he, Real.mul_rpow (pow_nonneg hN₀.le _) hscaled]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN₀.le]
  simp only [Nat.cast_add, Nat.cast_one]

theorem integral_jacobiAngularDerivativeMoment_div_rankPower {N m : ℕ} (hN : 0 < N)
    (a b : ℝ) (h : Fin m → ℝ) :
    (∫ x, jacobiAngularDerivativeMoment h x ∂jacobiLaw N a b) / (N : ℝ) ^ momentWeight h =
      ∫ x, powerMoment h (fun i => scaledJacobiAngularDerivative (i.val + 1) x) ∂jacobiLaw N a b := by
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  apply (div_eq_iff (Real.rpow_pos_of_pos hN₀ _).ne').mpr
  rw [mul_comm, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
  exact jacobiAngularDerivativeMoment_eq_rankPower_mul hN h hx.2

/-- The exact finite Jacobi derivative factor in the torus law converges at
the rank power prescribed in Theorem 1.3. -/
theorem tendsto_jacobiAngularDerivativeMoment (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) {m : ℕ} (h : Fin m → ℝ)
    (hh : ∀ i, 0 ≤ h i)
    (hp : ∃ p : ℕ, 1 ≤ p ∧ (∑ i, h i) < (p : ℝ) ∧ (p : ℝ) < a + 1) :
    Integrable (derivativeLimitMoment h) ν.toMeasure ∧
      Tendsto (fun N : ℕ => (∫ x, jacobiAngularDerivativeMoment h x ∂jacobiLaw N a b) /
        (N : ℝ) ^ momentWeight h) atTop (𝓝 (∫ ω, derivativeLimitMoment h ω ∂ν.toMeasure)) := by
  obtain ⟨hI, hlim⟩ := tendsto_jacobiAngularMoment a b ha hb hν h hh hp
  refine ⟨hI, hlim.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (integral_jacobiAngularDerivativeMoment_div_rankPower hN a b h).symm

/-- The exact finite Jacobi derivative factor in the torus law converges at
the rank power prescribed in Theorem 1.3. -/
theorem tendsto_jacobiAngularDerivativeMoment_of_real_order (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) {m : ℕ} (h : Fin m → ℝ)
    (hh : ∀ i, 0 ≤ h i)
    (hp : ∃ p : ℝ, 1 ≤ p ∧ (∑ i, h i) < p ∧ p < a + 1) :
    Integrable (derivativeLimitMoment h) ν.toMeasure ∧
      Tendsto (fun N : ℕ => (∫ x, jacobiAngularDerivativeMoment h x ∂jacobiLaw N a b) /
        (N : ℝ) ^ momentWeight h) atTop (𝓝 (∫ ω, derivativeLimitMoment h ω ∂ν.toMeasure)) := by
  obtain ⟨hI, hlim⟩ := tendsto_jacobiAngularMoment_of_real_order a b ha hb hν h hh hp
  refine ⟨hI, hlim.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  exact (integral_jacobiAngularDerivativeMoment_div_rankPower hN a b h).symm

theorem tendsto_rankNormalized_product (F P D : ℕ → ℝ) (u v c d : ℝ)
    (hF : ∀ N, F N = P N * D N)
    (hP : Tendsto (fun N : ℕ => P N / (N : ℝ) ^ u) atTop (𝓝 c))
    (hD : Tendsto (fun N : ℕ => D N / (N : ℝ) ^ v) atTop (𝓝 d)) :
    Tendsto (fun N : ℕ => F N / (N : ℝ) ^ (u + v)) atTop (𝓝 (c * d)) := by
  refine (hP.mul hD).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with N hN
  rw [hF, Real.rpow_add (Nat.cast_pos.mpr hN), div_mul_div_comm]

/-- The finite symplectic torus factorization and Jacobi hard edge give the
joint asymptotic from the pure torus asymptotic. -/
theorem tendsto_usp_torusAngularJointMoment_of_pure {m : ℕ} (h₀ : ℝ) (h : Fin m → ℝ)
    (h₀n : 0 ≤ h₀) (hh : ∀ i, 0 ≤ h i) {ν : ProbabilityMeasure Omega}
    (hν : IsBesselLaw (h₀ + (∑ i, h i) + 1 / 2) ν)
    (hpure : let s := h₀ + ∑ i, h i
      Tendsto (fun N : ℕ => (∫ φ, jacobiCharacteristicPower s (eigenangleCoordinates φ)
        ∂eigenangleLaw N (fun θ => Real.sin θ ^ (2 : ℕ))) /
          (N : ℝ) ^ (s * (s + 1) / 2)) atTop (𝓝 (uspBarnesConstant s))) :
    let s := h₀ + ∑ i, h i
    Integrable (derivativeLimitMoment h) ν.toMeasure ∧
      Tendsto (fun N : ℕ => (∫ φ, torusAngularJointIntegrand h₀ h φ
        ∂eigenangleLaw N (fun θ => Real.sin θ ^ (2 : ℕ))) /
          (N : ℝ) ^ (s * (s + 1) / 2 + momentWeight h)) atTop
        (𝓝 (uspBarnesConstant s * ∫ ω, derivativeLimitMoment h ω ∂ν.toMeasure)) := by
  let s := h₀ + ∑ i, h i
  have hh₀ : 0 ≤ ∑ i, h i := Finset.sum_nonneg fun i _ => hh i
  have ha : 0 < s + 1 / 2 := by dsimp [s]; linarith
  have hp := exists_angularMoment_order hh₀ (show (∑ i, h i) < s + 1 / 2 by dsimp [s]; linarith)
  obtain ⟨hI, hD⟩ := tendsto_jacobiAngularDerivativeMoment (s + 1 / 2) (1 / 2) ha (by norm_num) hν h hh hp
  exact ⟨hI, tendsto_rankNormalized_product _ _ _ _ _ _ _
    (fun N => integral_usp_torusAngularJointIntegrand (N := N) h₀ h (by dsimp [s] at ha; linarith)) hpure hD⟩

/-- The finite even orthogonal torus factorization and Jacobi hard edge give
the joint asymptotic from the pure torus asymptotic. -/
theorem tendsto_so_torusAngularJointMoment_of_pure {m : ℕ} (h₀ : ℝ) (h : Fin m → ℝ)
    (h₀n : 1 / 2 < h₀) (hh : ∀ i, 0 ≤ h i) {ν : ProbabilityMeasure Omega}
    (hν : IsBesselLaw (h₀ + (∑ i, h i) - 1 / 2) ν)
    (hpure : let s := h₀ + ∑ i, h i
      Tendsto (fun N : ℕ => (∫ φ, jacobiCharacteristicPower s (eigenangleCoordinates φ)
        ∂eigenangleLaw N (fun _ => 1)) /
          (N : ℝ) ^ (s * (s - 1) / 2)) atTop (𝓝 (soBarnesConstant s))) :
    let s := h₀ + ∑ i, h i
    Integrable (derivativeLimitMoment h) ν.toMeasure ∧
      Tendsto (fun N : ℕ => (∫ φ, torusAngularJointIntegrand h₀ h φ ∂eigenangleLaw N (fun _ => 1)) /
        (N : ℝ) ^ (s * (s - 1) / 2 + momentWeight h)) atTop
        (𝓝 (soBarnesConstant s * ∫ ω, derivativeLimitMoment h ω ∂ν.toMeasure)) := by
  let s := h₀ + ∑ i, h i
  have hh₀ : 0 ≤ ∑ i, h i := Finset.sum_nonneg fun i _ => hh i
  have ha : 0 < s - 1 / 2 := by dsimp [s]; linarith
  have hp := exists_angularMoment_order hh₀ (show (∑ i, h i) < s - 1 / 2 by dsimp [s]; linarith)
  obtain ⟨hI, hD⟩ := tendsto_jacobiAngularDerivativeMoment (s - 1 / 2) (-1 / 2) ha (by norm_num) hν h hh hp
  exact ⟨hI, tendsto_rankNormalized_product _ _ _ _ _ _ _
    (fun N => integral_so_torusAngularJointIntegrand (N := N) h₀ h (by dsimp [s] at ha; linarith)) hpure hD⟩

end SymplecticOrthogonal

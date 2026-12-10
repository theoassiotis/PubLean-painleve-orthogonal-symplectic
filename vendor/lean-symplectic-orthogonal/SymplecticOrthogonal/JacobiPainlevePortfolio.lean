import SymplecticOrthogonal.JacobiHankelExpansion
import SymplecticOrthogonal.JacobiLaguerreDeterminant
import SymplecticOrthogonal.JacobiLaguerreSigma
import DistinguishedPainleve.Section2LaguerreCompatibility

/-! Proposition 2.3 of Distinguished Painlevé supplies the finite
deformed-Laguerre equation. Here the base weight exponent is `b` and the
tilt is `-a-b-2N`, as dictated by the reciprocal Jacobi substitution. -/

open Filter Matrix MeasureTheory Set

namespace SymplecticOrthogonal

noncomputable section

private theorem jacobiHankel_eq_deformedLaguerreHankel {N : ℕ} (hN : 0 < N) (a : ℝ)
    {b t : ℝ} (hb : -1 < b) (ht : 0 < t) :
    jacobiShiftedHankel N a b t (fun _ => 0) =
      (t ^ ((N : ℝ) * (a + (N : ℝ))) * Real.exp (-(N : ℝ) * t)) *
        DistinguishedPainleve.deformedLaguerreHankel N b (-a - b - 2 * (N : ℝ)) t := by
  let tilt := -a - b - 2 * (N : ℝ)
  have hI (k : ℕ) : IntegrableOn (fun y => y ^ k * jacobiLaguerreWeight N a b t y)
      (Ioi (0 : ℝ)) :=
    DistinguishedPainleve.integrableOn_deformedLaguerreWeight_monomial k (tilt := tilt) hb ht
  rw [jacobiHankel_eq_laguerreGram hN a b ht hI]
  congr 1
  unfold positiveMonomialGram DistinguishedPainleve.deformedLaguerreHankel
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y _
  unfold jacobiLaguerreWeight
  ring

/-- Equation (8) from the pinned finite deformed-Laguerre equation, in the
unscaled Jacobi time and on the full stated parameter range. -/
theorem jacobi_painleveV : JacobiPainleveV := by
  intro N a b t hN ha hb ht
  dsimp only
  let n : ℝ := N
  let tilt := -a - b - 2 * n
  let F (u : ℝ) := ∫ x, Real.exp (-u * finitePowerSum 1 x) ∂jacobiLaw N a b
  let D := DistinguishedPainleve.deformedLaguerreHankel N b tilt
  let H := DistinguishedPainleve.deformedLaguerreSigma N b tilt
  let Z := jacobiShiftedHankel N a b 0 (fun _ => 0)
  let m : Fin 0 → ℕ := fun _ => 0
  have hWeight : (insertionWeight m : ℝ) - 1 < a := by
    simpa only [insertionWeight, Fin.sum_univ_zero, Nat.cast_zero, zero_sub] using
      ((by norm_num : (-1 : ℝ) < 0).trans ha)
  have h4 := proposition4_1 N 0 a b m hN hb hWeight
  have hZ : 0 < Z := h4.1
  have hTransform (u : ℝ) (hu : 0 < u) :
      F u = u ^ (n * (a + n)) * Real.exp (-n * u) * D u / Z := by
    have h := (h4.2 u hu.le).2
    simp only [Fin.prod_univ_zero, mul_one, jacobiMixedHankel_empty] at h
    change F u = jacobiShiftedHankel N a b u (fun _ => 0) / Z at h
    rw [h, jacobiHankel_eq_deformedLaguerreHankel hN a hb hu]
  have hD (u : ℝ) (hu : 0 < u) : 0 < D u :=
    DistinguishedPainleve.deformedLaguerreHankel_pos N hb hu
  have hd : ContDiffOn ℝ 2 D (Ioi 0) :=
    (DistinguishedPainleve.contDiffOn_deformedLaguerreHankel_shift N b tilt hb).of_le (by simp)
  have hDiffD (u : ℝ) (hu : 0 < u) : DifferentiableAt ℝ D u :=
    (hd.contDiffAt (Ioi_mem_nhds hu)).differentiableAt (by norm_num)
  have hLog : ContDiffOn ℝ 2 (fun u => Real.log (D u)) (Ioi 0) :=
    hd.log (fun u hu => (hD u hu).ne')
  have hH : ContDiffOn ℝ 1 H (Ioi 0) :=
    contDiff_id.contDiffOn.mul (hLog.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num))
  have hHDiff (u : ℝ) (hu : 0 < u) : DifferentiableAt ℝ H u :=
    (hH.contDiffAt (Ioi_mem_nhds hu)).differentiableAt (by norm_num)
  have hShift (u : ℝ) (hu : 0 < u) :
      jacobiSigma N a b u = H u + n * (a + n) - n * u :=
    sigma_eq_shift_of_laplace_transform hZ hD hDiffD hTransform hu
  have hEq := DistinguishedPainleve.proposition2_3 N b tilt t hN hb ht
  exact jacobiSigma_eq_of_laguerreSigmaShift ht hShift hHDiff hEq

end
end SymplecticOrthogonal

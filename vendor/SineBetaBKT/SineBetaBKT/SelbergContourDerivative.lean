module

public import SineBetaBKT.SelbergContourKernel
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The contour integrand satisfies the conservation identity obtained
by differentiating the complex path and its Jacobian. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace SineBetaBKT.Selberg.Contour

private theorem hasDerivAt_logPower {f : ℝ → ℂ} {y : ℝ} {d : ℂ}
    (hf : HasDerivAt f d y) (hz : f y ∈ Complex.slitPlane) (a : ℂ) :
    HasDerivAt (fun u => f u ^ a) (f y ^ a * (a * d * (f y)⁻¹)) y := by
  have h := (Complex.hasStrictDerivAt_cpow_const (c := a) hz).hasDerivAt.scomp y hf
  rw [smul_eq_mul, Complex.cpow_sub _ _ (Complex.slitPlane_ne_zero hz), Complex.cpow_one] at h
  convert h using 1 <;> first | rfl | ring

private theorem hasDerivAt_logProduct {ι : Type*} [DecidableEq ι]
    (U : Finset ι) {f : ι → ℝ → ℂ} {y : ℝ} {d : ι → ℂ}
    (hf : ∀ j ∈ U, HasDerivAt (f j) (f j y * d j) y) :
    HasDerivAt (fun u => ∏ j ∈ U, f j u) ((∏ j ∈ U, f j y) * ∑ j ∈ U, d j) y := by
  convert HasDerivAt.fun_finsetProd hf using 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [smul_eq_mul, ← mul_assoc, Finset.prod_erase_mul _ _ hj]

private theorem sum_orderedPairs {n : ℕ} (f : Fin n → Fin n → ℂ) :
    ∑ p ∈ orderedPairs n, f p.1 p.2 = ∑ i, ∑ j, if i < j then f i j else 0 := by
  rw [orderedPairs, Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]

private theorem sum_invGap {n : ℕ} (z d : Fin n → ℂ) :
    ∑ p ∈ orderedPairs n, (d p.1-d p.2)*(z p.1-z p.2)⁻¹ =
      ∑ i, d i * ∑ j ∈ (Finset.univ : Finset (Fin n)).erase i, (z i-z j)⁻¹ := by
  classical
  simp only [Finset.mul_sum]
  rw [sum_orderedPairs (fun i j => (d i-d j)*(z i-z j)⁻¹)]
  have hf : ∀ i j : Fin n, (if i < j then (d i-d j)*(z i-z j)⁻¹ else 0) =
      (if i < j then d i*(z i-z j)⁻¹ else 0) +
      (if i < j then d j*(z j-z i)⁻¹ else 0) := by
    intro i j
    split_ifs with hij
    · rw [← neg_sub (z i) (z j), inv_neg]
      ring
    · ring
  simp_rw [hf, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if i < j then d j*(z j-z i)⁻¹ else 0)]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_add_distrib, ← Finset.filter_ne', Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.ne', not_lt_of_ge h.le]
  · simp
  · simp [h, h.ne, not_lt_of_ge h.le]

private def orientedGap {n : ℕ} (t : Fin n → ℝ) (z : Fin n → ℂ) (p : Fin n × Fin n) : ℂ :=
  if t p.1 ≤ t p.2 then z p.2-z p.1 else z p.1-z p.2

private theorem orientedGap_eq {n : ℕ} (t : Fin n → ℝ) (s : ℝ) (p : Fin n × Fin n) :
    orientedGap t (fun j => contourPoint s (t j)) p = gap s (t p.1) (t p.2) := by
  by_cases h : t p.1 ≤ t p.2
  · simp [orientedGap, gap, h]
  · simp [orientedGap, gap, h, max_eq_left (le_of_not_ge h), min_eq_right (le_of_not_ge h)]

private theorem gap_slit_of_ne {s t u : ℝ} (hs : s ∈ Set.Ioo 0 1) (hne : t ≠ u) :
    gap s t u ∈ Complex.slitPlane := by
  apply Or.inl
  simp only [gap, Complex.sub_re, contourPoint_re]
  have h := rectangleReal_monotone ((min_le_left t u).trans (le_max_left t u))
  have hp : min t u < max t u := by
    rcases lt_or_gt_of_ne hne with hl | hl
    · simpa [min_eq_left hl.le, max_eq_right hl.le] using hl
    · simpa [min_eq_right hl.le, max_eq_left hl.le] using hl
  have hh := mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hp)
  have hq := mul_nonneg hs.1.le (sub_nonneg.mpr h)
  nlinarith

private theorem hasDerivAt_orientedGap {n : ℕ} (t : Fin n → ℝ)
    {z : Fin n → ℝ → ℂ} {d : Fin n → ℂ} {y : ℝ}
    (hz : ∀ j, HasDerivAt (z j) (d j) y) (p : Fin n × Fin n) (a : ℂ)
    (hs : orientedGap t (fun j => z j y) p ∈ Complex.slitPlane) :
    HasDerivAt (fun u => orientedGap t (fun j => z j u) p ^ a)
      (orientedGap t (fun j => z j y) p ^ a *
        (a * ((d p.1-d p.2)*(z p.1 y-z p.2 y)⁻¹))) y := by
  by_cases hp : t p.1 ≤ t p.2
  · simp only [orientedGap, ite_eq_left hp] at hs ⊢
    convert hasDerivAt_logPower ((hz p.2).sub (hz p.1)) hs a using 1
    simp only [Pi.sub_apply]
    rw [← neg_sub (z p.1 y) (z p.2 y), inv_neg]
    ring
  · simp only [orientedGap, ite_eq_right hp] at hs ⊢
    convert hasDerivAt_logPower ((hz p.1).sub (hz p.2)) hs a using 1
    simp only [Pi.sub_apply]
    ring

private def weightedPoints (m : ℕ) (x : ℝ) (t : EvenCoordinates m) (z : Fin (2*m) → ℂ) : ℂ :=
  Complex.exp (Complex.I*(x:ℂ)*((∑ j, z j)-(m:ℂ))) *
    (∏ j, z j^(betaExponent m:ℂ)*(1-z j)^(betaExponent m:ℂ)) *
    (∏ p ∈ orderedPairs (2*m), orientedGap t z p ^ (differenceExponent m:ℂ))

private theorem weightedPoints_eq (m : ℕ) (s x : ℝ) (t : EvenCoordinates m) :
    weightedPoints m x t (fun j => contourPoint s (t j)) = contourWeight m s x t := by
  simp [weightedPoints, contourWeight, contourEndpointFactor, contourGapFactor, orientedGap_eq]

private theorem hasDerivAt_weightedPoints (m : ℕ) (s x : ℝ) (t : EvenCoordinates m)
    (hs : s ∈ Set.Ioo 0 1) (ht : t ∈ openUnitCube m) (hi : Function.Injective t)
    {z : Fin (2*m) → ℝ → ℂ} {d : Fin (2*m) → ℂ} {y : ℝ}
    (hz : ∀ j, HasDerivAt (z j) (d j) y)
    (hv : ∀ j, z j y = contourPoint s (t j)) :
    HasDerivAt (fun u => weightedPoints m x t (fun j => z j u))
      (contourWeight m s x t * ∑ j, d j*contourCoordinateRate m s x t j) y := by
  let a : ℂ := betaExponent m
  let b : ℂ := differenceExponent m
  let c : ℂ := Complex.I*(x:ℂ)
  have hphase := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hz j)).sub_const (m:ℂ)
  have hphase := hphase.const_mul c
  have hExp := Complex.hasDerivAt_exp (c*((∑ j, z j y)-(m:ℂ)))
  have he := hExp.scomp y hphase
  simp only [smul_eq_mul] at he
  have het : ∀ j, z j y ∈ Complex.slitPlane ∧ 1-z j y ∈ Complex.slitPlane := by
    intro j
    rw [hv j]
    exact contourEndpoints_slit ⟨hs.1.le,hs.2.le⟩ (ht j (Set.mem_univ j))
  have hf : ∀ j, HasDerivAt (fun u => z j u^a*(1-z j u)^a)
      (z j y^a*(1-z j y)^a * (d j*(a*((z j y)⁻¹-(1-z j y)⁻¹)))) y := by
    intro j
    convert (hasDerivAt_logPower (hz j) (het j).1 a).mul
      (hasDerivAt_logPower ((hz j).const_sub 1) (het j).2 a) using 1
    ring
  have hp := hasDerivAt_logProduct Finset.univ (fun j _ => hf j)
  have hg : ∀ p ∈ orderedPairs (2*m),
      orientedGap t (fun j => z j y) p ∈ Complex.slitPlane := by
    intro p hp
    simp_rw [hv]
    rw [orientedGap_eq]
    exact gap_slit_of_ne hs (fun h => (mem_orderedPairs.mp hp).ne (hi h))
  have hq := hasDerivAt_logProduct (orderedPairs (2*m))
    (fun p hp => hasDerivAt_orientedGap t hz p b (hg p hp))
  convert (he.mul hp).mul hq using 1
  · rfl
  · rw [← weightedPoints_eq m s x t]
    simp only [weightedPoints, contourCoordinateRate, ← hv]
    have hgap : (∑ p ∈ orderedPairs (2*m), b*((d p.1-d p.2)*(z p.1 y-z p.2 y)⁻¹)) =
        b*∑ j, d j * ∑ k ∈ Finset.univ.erase j, (z j y-z k y)⁻¹ := by
      rw [← Finset.mul_sum, sum_invGap (fun j => z j y) d]
    rw [hgap]
    have hrate : (∑ j, d j*(c+a*((z j y)⁻¹-(1-z j y)⁻¹)+
            b*∑ k ∈ Finset.univ.erase j, (z j y-z k y)⁻¹)) =
        c*(∑ j, d j) + (∑ j, d j*(a*((z j y)⁻¹-(1-z j y)⁻¹))) +
        b*(∑ j, d j*∑ k ∈ Finset.univ.erase j, (z j y-z k y)⁻¹) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    change _ * (∑ j, d j*(c+a*((z j y)⁻¹-(1-z j y)⁻¹)+
            b*∑ k ∈ Finset.univ.erase j, (z j y-z k y)⁻¹)) = _
    rw [hrate]
    simp only [Function.comp_apply, Pi.mul_apply]
    dsimp only [c, a, b]
    ring


theorem hasDerivAt_contourIntegrand_shape (m : ℕ) (s x : ℝ) (t : EvenCoordinates m)
    (hs : s ∈ Set.Ioo 0 1) (ht : t ∈ openUnitCube m) (hi : Function.Injective t) :
    HasDerivAt (fun a => contourIntegrand m a x t) (contourShapeDerivative m s x t) s := by
  have hw := hasDerivAt_weightedPoints m s x t hs ht hi
    (fun j => hasDerivAt_contourPoint_shape s (t j)) (fun _ => rfl)
  simp only [weightedPoints_eq] at hw
  have hh := HasDerivAt.fun_finsetProd (u := Finset.univ)
    (fun j _ => hasDerivAt_contourTangent_shape s (t j))
  convert hw.mul hh using 1
  · rfl
  · simp only [contourShapeDerivative, contourFluxDerivative, smul_eq_mul, mul_add, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    rw [add_comm]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.prod_erase_mul _ _ hi]
      ring
    · apply Finset.sum_congr rfl
      intro i _
      ring

/-- A fixed collision contributes zero along the entire shape path. -/
theorem contourWeight_eq_zero_of_not_injective {m : ℕ} (hm : 0 < m) (s x : ℝ)
    {t : EvenCoordinates m} (h : ¬ Function.Injective t) : contourWeight m s x t = 0 := by
  obtain ⟨i,j,hij,hne⟩ := Function.not_injective_iff.mp h
  have he : (differenceExponent m:ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold differenceExponent
    positivity
  have hz (p : Fin (2*m) × Fin (2*m)) (hp : t p.1 = t p.2) :
      contourGapFactor m s (t p.1) (t p.2) = 0 := by
    simp [contourGapFactor, gap, hp, Complex.zero_cpow he]
  have hG : (∏ p ∈ orderedPairs (2*m), contourGapFactor m s (t p.1) (t p.2)) = 0 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Finset.prod_eq_zero (mem_orderedPairs.mpr hlt) (hz (i,j) hij)
    · exact Finset.prod_eq_zero (mem_orderedPairs.mpr hgt) (hz (j,i) hij.symm)
  simp [contourWeight,hG]

theorem hasDerivAt_contourIntegrand_shape_on_cube {m : ℕ} (hm : 0 < m) (s x : ℝ)
    (t : EvenCoordinates m) (hs : s ∈ Set.Ioo 0 1) (ht : t ∈ openUnitCube m) :
    HasDerivAt (fun a => contourIntegrand m a x t) (contourShapeDerivative m s x t) s := by
  by_cases hi : Function.Injective t
  · exact hasDerivAt_contourIntegrand_shape m s x t hs ht hi
  · have hW (a : ℝ) := contourWeight_eq_zero_of_not_injective hm a x hi
    simpa only [contourIntegrand, contourShapeDerivative, contourFluxDerivative, hW,
      zero_mul, Finset.sum_const_zero] using (hasDerivAt_const s (0:ℂ))

private theorem locally_orientedGap_update (m : ℕ) (s : ℝ) (t : EvenCoordinates m)
    (i : Fin (2*m)) (hi : Function.Injective t) :
    ∀ᶠ u in 𝓝 (t i), ∀ p ∈ orderedPairs (2*m),
      orientedGap t (fun j => contourPoint s (Function.update t i u j)) p =
        gap s (Function.update t i u p.1) (Function.update t i u p.2) := by
  apply (orderedPairs (2*m)).eventually_all.mpr
  intro p hp
  let t' : ℝ → EvenCoordinates m := fun u => Function.update t i u
  have hcont (j) : Continuous (fun u => t' u j) := by
    by_cases hj : j=i
    · subst j
      simp only [t', Function.update_self]
      exact continuous_id
    · simpa [t', Function.update_of_ne hj] using (@continuous_const ℝ ℝ _ _ (t j))
  have hval (j) : t' (t i) j = t j := by simp [t']
  have hne := fun h => (mem_orderedPairs.mp hp).ne (hi h)
  rcases lt_or_gt_of_ne hne with hl | hr
  · have hh : ∀ᶠ u in 𝓝 (t i), t' u p.1 < t' u p.2 :=
      (hcont p.1).continuousAt.eventually_lt (hcont p.2).continuousAt (by simpa only [hval] using hl)
    filter_upwards [hh] with u hu
    rw [← orientedGap_eq (t' u)]
    simp [orientedGap, hl.le, hu.le, t']
  · have hh : ∀ᶠ u in 𝓝 (t i), t' u p.2 < t' u p.1 :=
      (hcont p.2).continuousAt.eventually_lt (hcont p.1).continuousAt (by simpa only [hval] using hr)
    filter_upwards [hh] with u hu
    rw [← orientedGap_eq (t' u)]
    simp [orientedGap, not_le_of_gt hr, not_le_of_gt hu, t']

theorem hasDerivAt_contourFlux_update (m : ℕ) (s x : ℝ) (t : EvenCoordinates m)
    (i : Fin (2*m)) (hs : s ∈ Set.Ioo (0:ℝ) 1) (ht : t ∈ openUnitCube m)
    (hi : Function.Injective t) (hL : t i ≠ 1/3) (hR : t i ≠ 2/3) :
    HasDerivAt (fun u => contourFlux m s x (Function.update t i u) i)
      (contourFluxDerivative m s x t i) (t i) := by
  let z : Fin (2*m) → ℝ → ℂ := fun j u => contourPoint s (Function.update t i u j)
  let d : Fin (2*m) → ℂ := fun j => if j=i then contourTangent s (t i) else 0
  have hz (j) : HasDerivAt (z j) (d j) (t i) := by
    by_cases hj : j=i
    · subst j
      simpa [z,d] using hasDerivAt_contourPoint_parameter s hL hR
    · simpa [z,d,Function.update_of_ne hj,hj] using
        (hasDerivAt_const (t i) (contourPoint s (t j)))
  have hv (j) : z j (t i) = contourPoint s (t j) := by simp [z]
  have hw := hasDerivAt_weightedPoints m s x t hs ht hi hz hv
  have hsum : (∑ j, d j*contourCoordinateRate m s x t j) =
      contourTangent s (t i)*contourCoordinateRate m s x t i := by simp [d, ite_mul]
  rw [hsum] at hw
  have hw' : HasDerivAt (fun u => contourWeight m s x (Function.update t i u))
      (contourWeight m s x t*(contourTangent s (t i)*contourCoordinateRate m s x t i)) (t i) := by
    apply hw.congr_of_eventuallyEq
    filter_upwards [locally_orientedGap_update m s t i hi] with u hu
    simp only [contourWeight, contourEndpointFactor, contourGapFactor, weightedPoints, z]
    congr 1
    exact Finset.prod_congr rfl fun p hp => by rw [hu p hp]
  have hreal : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 (t i) := by
    simpa using! (hasDerivAt_id' (t i)).ofReal_comp
  have hv' : HasDerivAt contourVelocity (rectangleSlope (t i)-1) (t i) := by
    convert (hasDerivAt_contourPoint_parameter 1 hL hR).sub hreal using 1
    · ext u
      simp [contourVelocity, contourPoint_one]
    · rw [contourTangent_one]
  convert (hw'.mul hv').mul_const (∏ j ∈ Finset.univ.erase i, contourTangent s (t j)) using 1
  · ext u
    simp only [contourFlux, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  · rw [contourFluxDerivative]
    simp only [Function.update_eq_self]
    ring

end SineBetaBKT.Selberg.Contour

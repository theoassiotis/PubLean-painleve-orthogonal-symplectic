module

public import SineBetaBKT.SelbergContourKernel
public import SineBetaBKT.SelbergContourBoundsIntegrand
public import SineBetaBKT.SelbergContourBoundsPair

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace SineBetaBKT.Selberg.Contour

lemma norm_gap_eq_norm_sub (s t u : ℝ) :
    ‖gap s t u‖ = ‖contourPoint s t-contourPoint s u‖ := by
  unfold gap
  rcases le_total t u with h | h
  · rw [max_eq_right h, min_eq_left h, norm_sub_rev]
  · rw [max_eq_left h, min_eq_right h]

lemma gap_swap (s t u : ℝ) : gap s t u = gap s u t := by
  simp only [gap, max_comm, min_comm]

lemma gap_ne_zero_of_ne {s t u : ℝ} (hs : s ∈ Icc 0 1) (hs1 : s < 1)
    (htu : t ≠ u) : gap s t u ≠ 0 := by
  have hl := gap_lower (t := t) (u := u) hs
  have hp : 0 < (1-s)*|u-t| := mul_pos (sub_pos.mpr hs1)
    (abs_pos.mpr (sub_ne_zero.mpr htu.symm))
  exact norm_pos_iff.mp (hp.trans_le hl)

lemma norm_gap_rpow_sub_one_le {m : ℕ} (hm : 2 ≤ m) {s S t u : ℝ}
    (hs : 0 ≤ s) (hsS : s ≤ S) (hS : S < 1) (htu : t ≠ u) :
    ‖gap s t u‖ ^ (differenceExponent m-1) ≤
      (1-S)^(differenceExponent m-1) * |t-u|^(differenceExponent m-1) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have he : differenceExponent m-1 ≤ 0 := by
    unfold differenceExponent
    have hmpos : 0 < (m : ℝ) := by positivity
    exact sub_nonpos.mpr ((div_le_one hmpos).mpr hmR)
  have hdiff : 0 < |t-u| := abs_pos.mpr (sub_ne_zero.mpr htu)
  have hl : (1-S)*|t-u| ≤ ‖gap s t u‖ := by
    apply le_trans _ (gap_lower ⟨hs, hsS.trans hS.le⟩)
    rw [abs_sub_comm u t]
    exact mul_le_mul_of_nonneg_right (by linarith) hdiff.le
  have hh := Real.rpow_le_rpow_of_nonpos (mul_pos (sub_pos.mpr hS) hdiff) hl he
  rwa [Real.mul_rpow (sub_pos.mpr hS).le hdiff.le] at hh

/-- Extracting the selected factor before estimating a product preserves
its collision power after multiplication by one inverse gap. -/
lemma prod_mul_inv_le_selected_rpow {ι : Type*} [DecidableEq ι]
    (a : Finset ι) (f : ι → ℝ) (p : ι) (hp : p ∈ a) (q R : ℝ)
    (hR : 0 < R) (hf : ∀ j ∈ a, 0 ≤ f j ∧ f j ≤ 16) (hfp : f p = R^q) :
    (∏ j ∈ a, f j)*R⁻¹ ≤ (16 : ℝ)^a.card * R^(q-1) := by
  have hprod : (∏ j ∈ a.erase p, f j) ≤ (16 : ℝ)^a.card := by
    calc
      _ ≤ ∏ _j ∈ a.erase p, (16 : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro j hj
          exact (hf j (Finset.mem_of_mem_erase hj)).1
        · intro j hj
          exact (hf j (Finset.mem_of_mem_erase hj)).2
      _ = (16 : ℝ)^(a.erase p).card := by simp
      _ ≤ _ := by exact pow_le_pow_right₀ (by norm_num) (Finset.card_erase_le)
  rw [← Finset.prod_erase_mul a f hp, hfp]
  have hh := mul_le_mul_of_nonneg_right hprod
    (mul_nonneg (Real.rpow_nonneg hR.le q) (inv_nonneg.mpr hR.le))
  rw [Real.rpow_sub_one hR.ne' q]
  convert hh using 1 <;> ring

lemma endpointPower_betaFactor_le_one {m : ℕ} (hm : 0 < m) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : (t*(1-t))*betaFactor m t ≤ 1 := by
  have hB : 0 < t*(1-t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hp : (t*(1-t))*betaFactor m t = (t*(1-t))^(1/(m : ℝ)) := by
    unfold betaFactor betaExponent
    calc
      _ = (t*(1-t))^(1+(1/(m : ℝ)-1)) := by rw [Real.rpow_add hB, Real.rpow_one]
      _ = _ := by congr 1; ring
  rw [hp]
  apply Real.rpow_le_one hB.le _ (by positivity)
  nlinarith [sq_nonneg (t-1/2)]

lemma norm_velocity_mul_betaFactor_le {m : ℕ} (hm : 0 < m) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖contourVelocity t‖ * betaFactor m t ≤ 14 := by
  have hb : 0 ≤ betaFactor m t :=
    Real.rpow_nonneg (mul_pos ht.1 (sub_pos.mpr ht.2)).le _
  have hh := mul_le_mul_of_nonneg_right (contourVelocity_endpoint_bound (Ioo_subset_Icc_self ht)) hb
  calc
    _ ≤ 14*((t*(1-t))*betaFactor m t) := by nlinarith
    _ ≤ 14*1 := mul_le_mul_of_nonneg_left (endpointPower_betaFactor_le_one hm ht) (by norm_num)
    _ = _ := by norm_num

lemma norm_velocity_mul_inversePoint_le {s t : ℝ} (hs : s ∈ Icc 0 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖contourVelocity t‖ * ‖(contourPoint s t)⁻¹‖ ≤ 28*(1-t) := by
  have hl := (contourEndpoint_lower hs (Ioo_subset_Icc_self ht)).1
  have hp : 0 < ‖contourPoint s t‖ := (half_pos ht.1).trans_le hl
  rw [norm_inv, ← div_eq_mul_inv]
  apply (div_le_iff₀ hp).mpr
  have hv := contourVelocity_endpoint_bound (Ioo_subset_Icc_self ht)
  have hh := mul_le_mul_of_nonneg_left hl
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 28) (sub_pos.mpr ht.2).le)
  nlinarith

lemma norm_velocity_mul_inverseOnePoint_le {s t : ℝ} (hs : s ∈ Icc 0 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖contourVelocity t‖ * ‖(1-contourPoint s t)⁻¹‖ ≤ 28*t := by
  have hl := (contourEndpoint_lower hs (Ioo_subset_Icc_self ht)).2
  have hp : 0 < ‖1-contourPoint s t‖ := (half_pos (sub_pos.mpr ht.2)).trans_le hl
  rw [norm_inv, ← div_eq_mul_inv]
  apply (div_le_iff₀ hp).mpr
  have hv := contourVelocity_endpoint_bound (Ioo_subset_Icc_self ht)
  have hh := mul_le_mul_of_nonneg_left hl
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 28) ht.1.le)
  nlinarith

lemma norm_velocity_mul_endpointRate_le {s t : ℝ} (hs : s ∈ Icc 0 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    ‖contourVelocity t‖ * ‖(contourPoint s t)⁻¹-(1-contourPoint s t)⁻¹‖ ≤ 28 := by
  calc
    _ ≤ ‖contourVelocity t‖ * (‖(contourPoint s t)⁻¹‖+‖(1-contourPoint s t)⁻¹‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
    _ ≤ 28*(1-t)+28*t := by
      rw [mul_add]
      exact add_le_add (norm_velocity_mul_inversePoint_le hs ht) (norm_velocity_mul_inverseOnePoint_le hs ht)
    _ = _ := by ring

lemma norm_velocity_le_fourteen {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖contourVelocity t‖ ≤ 14 := by
  have hv := contourVelocity_endpoint_bound ht
  nlinarith [sq_nonneg (t-1/2)]

def fluxBoundBase (m : ℕ) (x : ℝ) : ℝ :=
  Real.exp (|x| *(2*m)) * (4 : ℝ)^(2*m) * (16 : ℝ)^(orderedPairs (2*m)).card

lemma fluxBoundBase_nonneg (m : ℕ) (x : ℝ) : 0 ≤ fluxBoundBase m x := by
  unfold fluxBoundBase
  positivity

lemma flux_endpointProduct_le {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : s ∈ Icc 0 1)
    {u : EvenCoordinates m} (hu : u ∈ openUnitCube m) :
    (∏ j, ‖contourEndpointFactor m s (u j)‖) ≤ (4 : ℝ)^(2*m)*betaProduct m u := by
  calc
    _ ≤ ∏ j, (4*betaFactor m (u j)) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j hj
      exact norm_contourEndpointFactor_le hm hs (mem_openUnitCube.mp hu j)
    _ = _ := by simp [Finset.prod_mul_distrib, betaProduct]

lemma flux_gapProduct_le {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : s ∈ Icc 0 1)
    {u : EvenCoordinates m} (hu : u ∈ openUnitCube m) :
    (∏ p ∈ orderedPairs (2*m), ‖contourGapFactor m s (u p.1) (u p.2)‖) ≤
      (16 : ℝ)^(orderedPairs (2*m)).card := by
  calc
    _ ≤ ∏ _p ∈ orderedPairs (2*m), (16 : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro p hp
      exact norm_contourGapFactor_le hm hs (Ioo_subset_Icc_self (mem_openUnitCube.mp hu p.1))
        (Ioo_subset_Icc_self (mem_openUnitCube.mp hu p.2))
    _ = _ := by simp

lemma flux_tangentProduct_le {m : ℕ} {s : ℝ} (hs : s ∈ Icc 0 1)
    (u : EvenCoordinates m) (a : Finset (Fin (2*m))) :
    ‖∏ j ∈ a, contourTangent s (u j)‖ ≤ (3 : ℝ)^(2*m) := by
  rw [norm_prod]
  calc
    _ ≤ ∏ _j ∈ a, (3 : ℝ) := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro j hj
      exact contourTangent_bound hs _
    _ = (3 : ℝ)^a.card := by simp
    _ ≤ _ := by
      apply pow_le_pow_right₀ (by norm_num)
      simpa using Finset.card_le_univ a

lemma flux_norm_weight_le {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : s ∈ Icc 0 1)
    (x : ℝ) {u : EvenCoordinates m} (hu : u ∈ openUnitCube m) :
    ‖contourWeight m s x u‖ ≤ fluxBoundBase m x * betaProduct m u := by
  rw [contourWeight, norm_mul, norm_mul, norm_prod, norm_prod]
  have hh := mul_le_mul
    (mul_le_mul (norm_contourPhase_le hs x hu) (flux_endpointProduct_le hm hs hu)
      (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (Real.exp_pos _).le)
    (flux_gapProduct_le hm hs hu)
    (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    (mul_nonneg (Real.exp_pos _).le (mul_nonneg (by positivity) (betaProduct_nonneg_of_mem hu)))
  convert hh using 1
  unfold fluxBoundBase
  ring

lemma flux_gapProduct_mul_inverse_le {m : ℕ} (hm : 2 ≤ m) {s S : ℝ}
    (hs : 0 ≤ s) (hsS : s ≤ S) (hS : S < 1) {u : EvenCoordinates m}
    (hu : u ∈ openUnitCube m) (i j : Fin (2*m)) (hij : i ≠ j) (huij : u i ≠ u j) :
    (∏ p ∈ orderedPairs (2*m), ‖contourGapFactor m s (u p.1) (u p.2)‖) *
      ‖(contourPoint s (u i)-contourPoint s (u j))⁻¹‖ ≤
      (16 : ℝ)^(orderedPairs (2*m)).card *
        ((1-S)^(differenceExponent m-1) * |u i-u j|^(differenceExponent m-1)) := by
  have hs' : s ∈ Icc 0 1 := ⟨hs, hsS.trans hS.le⟩
  have hm' : 0 < m := by omega
  let p : Fin (2*m) × Fin (2*m) := if i < j then (i,j) else (j,i)
  have hp : p ∈ orderedPairs (2*m) := by
    dsimp [p]
    split_ifs with h
    · exact mem_orderedPairs.mpr h
    · exact mem_orderedPairs.mpr (lt_of_le_of_ne (le_of_not_gt h) hij.symm)
  have hgap : gap s (u p.1) (u p.2) = gap s (u i) (u j) := by
    dsimp [p]
    split_ifs <;> simp only [gap_swap]
  have hpos : 0 < ‖gap s (u i) (u j)‖ := norm_pos_iff.mpr
    (gap_ne_zero_of_ne hs' (hsS.trans_lt hS) huij)
  have hprod := prod_mul_inv_le_selected_rpow (orderedPairs (2*m))
    (fun p => ‖contourGapFactor m s (u p.1) (u p.2)‖) p hp (differenceExponent m)
    ‖gap s (u i) (u j)‖ hpos
    (fun p hp => ⟨norm_nonneg _, norm_contourGapFactor_le hm' hs'
      (Ioo_subset_Icc_self (mem_openUnitCube.mp hu p.1))
      (Ioo_subset_Icc_self (mem_openUnitCube.mp hu p.2))⟩)
    (by rw [contourGapFactor, Complex.norm_cpow_real, hgap])
  rw [norm_inv, ← norm_gap_eq_norm_sub]
  exact hprod.trans (mul_le_mul_of_nonneg_left
    (norm_gap_rpow_sub_one_le hm hs hsS hS huij) (by positivity))

lemma contourFluxDerivative_decompose (m : ℕ) (s x : ℝ) (u : EvenCoordinates m)
    (i : Fin (2*m)) :
    contourFluxDerivative m s x u i =
      contourWeight m s x u*(rectangleSlope (u i)-1)*
        (∏ j ∈ Finset.univ.erase i, contourTangent s (u j)) +
      contourWeight m s x u*contourVelocity (u i)*
        (Complex.I*(x : ℂ)+(betaExponent m : ℂ)*
          ((contourPoint s (u i))⁻¹-(1-contourPoint s (u i))⁻¹))*
        (∏ j, contourTangent s (u j)) +
      ∑ j ∈ Finset.univ.erase i, contourWeight m s x u*contourVelocity (u i)*
        (differenceExponent m : ℂ)*(contourPoint s (u i)-contourPoint s (u j))⁻¹*
        (∏ k, contourTangent s (u k)) := by
  have hp := Finset.mul_prod_erase Finset.univ (fun j => contourTangent s (u j))
    (Finset.mem_univ i)
  rw [← hp]
  unfold contourFluxDerivative contourCoordinateRate
  simp only [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
  ring_nf

lemma flux_betaProduct_split {m : ℕ} (u : EvenCoordinates m) (i : Fin (2*m)) :
    betaProduct m u = betaFactor m (u i) * ∏ j ∈ Finset.univ.erase i, betaFactor m (u j) :=
  (Finset.mul_prod_erase Finset.univ (fun j => betaFactor m (u j)) (Finset.mem_univ i)).symm

lemma flux_betaRemainder_nonneg {m : ℕ} {u : EvenCoordinates m}
    (hu : u ∈ openUnitCube m) (i : Fin (2*m)) :
    0 ≤ ∏ j ∈ Finset.univ.erase i, betaFactor m (u j) := by
  apply Finset.prod_nonneg
  intro j hj
  exact Real.rpow_nonneg (mul_pos (mem_openUnitCube.mp hu j).1
    (sub_pos.mpr (mem_openUnitCube.mp hu j).2)).le _

lemma flux_endpointProduct_mul_velocity_le {m : ℕ} (hm : 0 < m) {s : ℝ}
    (hs : s ∈ Icc 0 1) {u : EvenCoordinates m} (hu : u ∈ openUnitCube m)
    (i : Fin (2*m)) :
    (∏ j, ‖contourEndpointFactor m s (u j)‖)*‖contourVelocity (u i)‖ ≤
      14*(4 : ℝ)^(2*m)*((u i*(1-u i))^(1/(m : ℝ)))*
        ∏ j ∈ Finset.univ.erase i, betaFactor m (u j) := by
  have hi := mem_openUnitCube.mp hu i
  have hβ : 0 ≤ betaFactor m (u i) :=
    Real.rpow_nonneg (mul_pos hi.1 (sub_pos.mpr hi.2)).le _
  have hB : (u i*(1-u i))*betaFactor m (u i) = (u i*(1-u i))^(1/(m : ℝ)) := by
    unfold betaFactor betaExponent
    calc
      _ = (u i*(1-u i))^(1+(1/(m : ℝ)-1)) := by
        rw [Real.rpow_add (mul_pos hi.1 (sub_pos.mpr hi.2)), Real.rpow_one]
      _ = _ := by congr 1; ring
  calc
    _ ≤ ((4 : ℝ)^(2*m)*betaProduct m u)*‖contourVelocity (u i)‖ :=
      mul_le_mul_of_nonneg_right (flux_endpointProduct_le hm hs hu) (norm_nonneg _)
    _ = (4 : ℝ)^(2*m)*(∏ j ∈ Finset.univ.erase i, betaFactor m (u j))*
        (‖contourVelocity (u i)‖*betaFactor m (u i)) := by rw [flux_betaProduct_split u i]; ring
    _ ≤ (4 : ℝ)^(2*m)*(∏ j ∈ Finset.univ.erase i, betaFactor m (u j))*
        (14*(u i*(1-u i))*betaFactor m (u i)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (contourVelocity_endpoint_bound (Ioo_subset_Icc_self hi)) hβ)
        (mul_nonneg (by positivity) (flux_betaRemainder_nonneg hu i))
    _ = _ := by rw [mul_assoc 14, hB]; ring

lemma flux_endpointProduct_mul_velocity_le_betaRemainder {m : ℕ} (hm : 0 < m)
    {s : ℝ} (hs : s ∈ Icc 0 1) {u : EvenCoordinates m} (hu : u ∈ openUnitCube m)
    (i : Fin (2*m)) :
    (∏ j, ‖contourEndpointFactor m s (u j)‖)*‖contourVelocity (u i)‖ ≤
      14*(4 : ℝ)^(2*m)* ∏ j ∈ Finset.univ.erase i, betaFactor m (u j) := by
  apply (flux_endpointProduct_mul_velocity_le hm hs hu i).trans
  have hi := mem_openUnitCube.mp hu i
  have hpow : (u i*(1-u i))^(1/(m : ℝ)) ≤ 1 := by
    apply Real.rpow_le_one (mul_pos hi.1 (sub_pos.mpr hi.2)).le _ (by positivity)
    nlinarith [sq_nonneg (u i-1/2)]
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow (show 0 ≤ 14*(4 : ℝ)^(2*m) by positivity))
    (flux_betaRemainder_nonneg hu i)
  simpa only [mul_one] using hh

/-- The velocity removes the singular endpoint power of its own coordinate.
This estimate is uniform through the terminal rectangular contour. -/
theorem norm_contourFlux_endpoint_bound {m : ℕ} (hm : 0 < m) {s : ℝ}
    (hs : s ∈ Icc 0 1) (x : ℝ) {u : EvenCoordinates m} (hu : u ∈ openUnitCube m)
    (i : Fin (2*m)) :
    ‖contourFlux m s x u i‖ ≤
      (14*fluxBoundBase m x*(3 : ℝ)^(2*m)) * ((u i*(1-u i))^(1/(m : ℝ))) *
        ∏ j ∈ Finset.univ.erase i, betaFactor m (u j) := by
  rw [contourFlux, norm_mul, norm_mul, contourWeight, norm_mul, norm_mul, norm_prod, norm_prod]
  have hE := flux_endpointProduct_mul_velocity_le hm hs hu i
  have hP := norm_contourPhase_le hs x hu
  have hG := flux_gapProduct_le hm hs hu
  have hT := flux_tangentProduct_le hs u (Finset.univ.erase i)
  have hR := flux_betaRemainder_nonneg hu i
  have hPow : 0 ≤ (u i*(1-u i))^(1/(m : ℝ)) :=
    Real.rpow_nonneg (mul_pos (mem_openUnitCube.mp hu i).1
      (sub_pos.mpr (mem_openUnitCube.mp hu i).2)).le _
  have hbase := mul_le_mul
    (mul_le_mul (mul_le_mul hP hE
      (mul_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg _))
      (Real.exp_pos _).le) hG (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
      (mul_nonneg (Real.exp_pos _).le (by positivity))) hT (norm_nonneg _)
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (by positivity))
  convert hbase using 1
  · ring
  · unfold fluxBoundBase
    ring

lemma norm_weight_velocity_inverse_le {m : ℕ} (hm : 2 ≤ m) {s S : ℝ}
    (hs : 0 ≤ s) (hsS : s ≤ S) (hS : S < 1) (x : ℝ) {u : EvenCoordinates m}
    (hu : u ∈ openUnitCube m) (i j : Fin (2*m)) (hij : i ≠ j) (huij : u i ≠ u j) :
    ‖contourWeight m s x u‖*‖contourVelocity (u i)‖*
      ‖(contourPoint s (u i)-contourPoint s (u j))⁻¹‖ ≤
      (14*fluxBoundBase m x*(1-S)^(differenceExponent m-1))*pairMajorant m i j u := by
  have hs' : s ∈ Icc 0 1 := ⟨hs, hsS.trans hS.le⟩
  have hm' : 0 < m := by omega
  have hE := flux_endpointProduct_mul_velocity_le_betaRemainder hm' hs' hu i
  have hP := norm_contourPhase_le hs' x hu
  have hG := flux_gapProduct_mul_inverse_le hm hs hsS hS hu i j hij huij
  have hh := mul_le_mul
    (mul_le_mul hP hE
      (mul_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg _))
      (Real.exp_pos _).le) hG
    (mul_nonneg (Finset.prod_nonneg (fun _ _ => norm_nonneg _)) (norm_nonneg _))
    (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (by positivity) (flux_betaRemainder_nonneg hu i)))
  rw [contourWeight, norm_mul, norm_mul, norm_prod, norm_prod]
  convert hh using 1
  · ring
  · unfold fluxBoundBase pairMajorant
    ring

lemma norm_weight_velocity_inverse_le_all {m : ℕ} (hm : 2 ≤ m) {s S : ℝ}
    (hs : 0 ≤ s) (hsS : s ≤ S) (hS : S < 1) (x : ℝ) {u : EvenCoordinates m}
    (hu : u ∈ openUnitCube m) (i j : Fin (2*m)) (hij : i ≠ j) :
    ‖contourWeight m s x u‖*‖contourVelocity (u i)‖*
      ‖(contourPoint s (u i)-contourPoint s (u j))⁻¹‖ ≤
      (14*fluxBoundBase m x*(1-S)^(differenceExponent m-1))*pairMajorant m i j u := by
  by_cases he : u i = u j
  · simp only [he, sub_self, inv_zero, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (fluxBoundBase_nonneg m x))
      (Real.rpow_nonneg (sub_pos.mpr hS).le _)) (pairMajorant_nonneg i j u hu)
  · exact norm_weight_velocity_inverse_le hm hs hsS hS x hu i j hij he

lemma norm_velocity_regularRate_le {m : ℕ} (hm : 0 < m) {s t : ℝ}
    (hs : s ∈ Icc 0 1) (ht : t ∈ Ioo (0 : ℝ) 1) (x : ℝ) :
    ‖contourVelocity t‖ * ‖Complex.I*(x : ℂ)+(betaExponent m : ℂ)*
      ((contourPoint s t)⁻¹-(1-contourPoint s t)⁻¹)‖ ≤ 14*|x|+28 := by
  have ha : |betaExponent m| ≤ 1 := by
    obtain ⟨hl, hr⟩ := betaExponent_bounds hm
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    _ ≤ ‖contourVelocity t‖ * (|x|+|betaExponent m| *
        ‖(contourPoint s t)⁻¹-(1-contourPoint s t)⁻¹‖) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      simpa only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs] using
        norm_add_le (Complex.I*(x : ℂ)) ((betaExponent m : ℂ)*
          ((contourPoint s t)⁻¹-(1-contourPoint s t)⁻¹))
    _ = ‖contourVelocity t‖*|x|+|betaExponent m| *(‖contourVelocity t‖*
        ‖(contourPoint s t)⁻¹-(1-contourPoint s t)⁻¹‖) := by ring
    _ ≤ 14*|x|+1*28 := add_le_add
      (mul_le_mul_of_nonneg_right (norm_velocity_le_fourteen (Ioo_subset_Icc_self ht)) (abs_nonneg _))
      (mul_le_mul ha (norm_velocity_mul_endpointRate_le hs ht)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one)
    _ = _ := by norm_num

lemma flux_slopeTerm_bound {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : s ∈ Icc 0 1)
    (x : ℝ) {u : EvenCoordinates m} (hu : u ∈ openUnitCube m) (i : Fin (2*m)) :
    ‖contourWeight m s x u*(rectangleSlope (u i)-1)*
      (∏ j ∈ Finset.univ.erase i, contourTangent s (u j))‖ ≤
      fluxBoundBase m x*(3 : ℝ)^(2*m)*(4*betaProduct m u) := by
  rw [norm_mul, norm_mul]
  have hh := mul_le_mul
    (mul_le_mul (flux_norm_weight_le hm hs x hu) (norm_rectangleSlope_sub_one_le (u i))
      (norm_nonneg _) (mul_nonneg (fluxBoundBase_nonneg m x) (betaProduct_nonneg_of_mem hu)))
    (flux_tangentProduct_le hs u (Finset.univ.erase i)) (norm_nonneg _)
    (mul_nonneg (mul_nonneg (fluxBoundBase_nonneg m x) (betaProduct_nonneg_of_mem hu)) (by norm_num))
  convert hh using 1
  ring

lemma flux_regularTerm_bound {m : ℕ} (hm : 0 < m) {s : ℝ} (hs : s ∈ Icc 0 1)
    (x : ℝ) {u : EvenCoordinates m} (hu : u ∈ openUnitCube m) (i : Fin (2*m)) :
    ‖contourWeight m s x u*contourVelocity (u i)*
      (Complex.I*(x : ℂ)+(betaExponent m : ℂ)*
        ((contourPoint s (u i))⁻¹-(1-contourPoint s (u i))⁻¹))*
      (∏ j, contourTangent s (u j))‖ ≤
      fluxBoundBase m x*(3 : ℝ)^(2*m)*((14*|x|+28)*betaProduct m u) := by
  rw [norm_mul, norm_mul, norm_mul]
  have hr := norm_velocity_regularRate_le hm hs (mem_openUnitCube.mp hu i) x
  have hW := flux_norm_weight_le hm hs x hu
  have hβ := betaProduct_nonneg_of_mem hu
  have hbase := fluxBoundBase_nonneg m x
  have hh := mul_le_mul
    (mul_le_mul hW hr (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (fluxBoundBase_nonneg m x) (betaProduct_nonneg_of_mem hu)))
    (flux_tangentProduct_le hs u Finset.univ) (norm_nonneg _) (by positivity)
  convert hh using 1
  · ring
  · ring

lemma flux_pairTerm_bound {m : ℕ} (hm : 2 ≤ m) {s S : ℝ}
    (hs : 0 ≤ s) (hsS : s ≤ S) (hS : S < 1) (x : ℝ) {u : EvenCoordinates m}
    (hu : u ∈ openUnitCube m) (i j : Fin (2*m)) (hij : i ≠ j) :
    ‖contourWeight m s x u*contourVelocity (u i)*(differenceExponent m : ℂ)*
      (contourPoint s (u i)-contourPoint s (u j))⁻¹*(∏ k, contourTangent s (u k))‖ ≤
      fluxBoundBase m x*(3 : ℝ)^(2*m)*
        ((14*differenceExponent m*(1-S)^(differenceExponent m-1))*pairMajorant m i j u) := by
  have hq : 0 ≤ differenceExponent m := by unfold differenceExponent; positivity
  have hp := norm_weight_velocity_inverse_le_all hm hs hsS hS x hu i j hij
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hq]
  have hh := mul_le_mul
    (mul_le_mul_of_nonneg_right hp hq)
    (flux_tangentProduct_le ⟨hs, hsS.trans hS.le⟩ u Finset.univ) (norm_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (fluxBoundBase_nonneg m x))
      (Real.rpow_nonneg (sub_pos.mpr hS).le _)) (pairMajorant_nonneg i j u hu) |>
      fun h => mul_nonneg h hq)
  convert hh using 1
  · ring
  · ring

def fluxDerivativeMajorant (m : ℕ) (S x : ℝ) (i : Fin (2*m)) (u : EvenCoordinates m) : ℝ :=
  fluxBoundBase m x*(3 : ℝ)^(2*m) *
    ((32+14*|x|)*betaProduct m u + 14*differenceExponent m*(1-S)^(differenceExponent m-1)*
      ∑ j ∈ Finset.univ.erase i, pairMajorant m i j u)

/-- Uniform control on every compact shape interval before the terminal
rectangle. The selected collision power is retained in each pair term. -/
theorem norm_contourFluxDerivative_le {m : ℕ} (hm : 2 ≤ m) {s S : ℝ}
    (hs : 0 ≤ s) (hsS : s ≤ S) (hS : S < 1) (x : ℝ) {u : EvenCoordinates m}
    (hu : u ∈ openUnitCube m) (i : Fin (2*m)) :
    ‖contourFluxDerivative m s x u i‖ ≤ fluxDerivativeMajorant m S x i u := by
  have hs' : s ∈ Icc 0 1 := ⟨hs, hsS.trans hS.le⟩
  have hm' : 0 < m := by omega
  rw [contourFluxDerivative_decompose]
  apply (norm_add_le _ _).trans
  apply (add_le_add (norm_add_le _ _) (norm_sum_le _ _)).trans
  apply (add_le_add (add_le_add (flux_slopeTerm_bound hm' hs' x hu i)
    (flux_regularTerm_bound hm' hs' x hu i))
    (Finset.sum_le_sum (fun j hj => flux_pairTerm_bound hm hs hsS hS x hu i j
      (Finset.mem_erase.mp hj).1.symm))).trans_eq
  unfold fluxDerivativeMajorant
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

lemma fluxDerivativeMajorant_nonneg {m : ℕ} {S : ℝ} (hS : S < 1) (x : ℝ)
    {u : EvenCoordinates m} (hu : u ∈ openUnitCube m) (i : Fin (2*m)) :
    0 ≤ fluxDerivativeMajorant m S x i u := by
  have hb := betaProduct_nonneg_of_mem hu
  have hp : 0 ≤ ∑ j ∈ Finset.univ.erase i, pairMajorant m i j u :=
    Finset.sum_nonneg (fun j hj => pairMajorant_nonneg i j u hu)
  have hq : 0 ≤ differenceExponent m := by unfold differenceExponent; positivity
  have hpow := Real.rpow_nonneg (sub_pos.mpr hS).le (differenceExponent m-1)
  unfold fluxDerivativeMajorant
  exact mul_nonneg (mul_nonneg (fluxBoundBase_nonneg m x) (by positivity))
    (add_nonneg (mul_nonneg (by positivity) hb)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hq) hpow) hp))

lemma integrableOn_fluxDerivativeMajorant {m : ℕ} (hm : 0 < m) (S x : ℝ)
    (i : Fin (2*m)) :
    IntegrableOn (fluxDerivativeMajorant m S x i) (openUnitCube m) (productVolume m) := by
  have hp : IntegrableOn (fun u => ∑ j ∈ Finset.univ.erase i, pairMajorant m i j u)
      (openUnitCube m) (productVolume m) := by
    exact integrable_finsetSum (Finset.univ.erase i) (fun j hj =>
      integrableOn_pairMajorant hm i j (Finset.mem_erase.mp hj).1.symm)
  exact (((integrableOn_betaProduct hm).const_mul (32+14*|x|)).add
    (hp.const_mul (14*differenceExponent m*(1-S)^(differenceExponent m-1)))).const_mul _

lemma measurable_contourFluxDerivative (m : ℕ) (s x : ℝ) (i : Fin (2*m)) :
    Measurable (fun u => contourFluxDerivative m s x u i) := by
  have hrect : Measurable rectangle := continuous_rectangle.measurable
  have hslope : Measurable rectangleSlope := by
    unfold rectangleSlope
    exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const measurable_const)
  unfold contourFluxDerivative contourCoordinateRate contourWeight contourEndpointFactor contourGapFactor gap
    contourPoint contourTangent contourVelocity
  fun_prop

lemma integrableOn_contourFluxDerivative {m : ℕ} (hm : 2 ≤ m) {s S : ℝ}
    (hs : 0 ≤ s) (hsS : s ≤ S) (hS : S < 1) (x : ℝ) (i : Fin (2*m)) :
    IntegrableOn (fun u => contourFluxDerivative m s x u i) (openUnitCube m) (productVolume m) := by
  apply (integrableOn_fluxDerivativeMajorant (by omega) S x i).mono'
    (measurable_contourFluxDerivative m s x i).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (isOpen_openUnitCube m).measurableSet] with u hu
  exact norm_contourFluxDerivative_le hm hs hsS hS x hu i

def shapeDerivativeMajorant (m : ℕ) (S x : ℝ) (u : EvenCoordinates m) : ℝ :=
  ∑ i, fluxDerivativeMajorant m S x i u

lemma shapeDerivativeMajorant_nonneg {m : ℕ} {S : ℝ} (hS : S < 1) (x : ℝ)
    {u : EvenCoordinates m} (hu : u ∈ openUnitCube m) :
    0 ≤ shapeDerivativeMajorant m S x u :=
  Finset.sum_nonneg (fun i _hi => fluxDerivativeMajorant_nonneg hS x hu i)

lemma integrableOn_shapeDerivativeMajorant {m : ℕ} (hm : 0 < m) (S x : ℝ) :
    IntegrableOn (shapeDerivativeMajorant m S x) (openUnitCube m) (productVolume m) :=
  integrable_finsetSum Finset.univ (fun i _hi => integrableOn_fluxDerivativeMajorant hm S x i)

theorem norm_contourShapeDerivative_le {m : ℕ} (hm : 2 ≤ m) {s S : ℝ}
    (hs : 0 ≤ s) (hsS : s ≤ S) (hS : S < 1) (x : ℝ) {u : EvenCoordinates m}
    (hu : u ∈ openUnitCube m) :
    ‖contourShapeDerivative m s x u‖ ≤ shapeDerivativeMajorant m S x u := by
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum (fun i hi => norm_contourFluxDerivative_le hm hs hsS hS x hu i)

lemma measurable_contourShapeDerivative (m : ℕ) (s x : ℝ) :
    Measurable (contourShapeDerivative m s x) := by
  unfold contourShapeDerivative
  exact Finset.measurable_fun_sum Finset.univ (fun i hi => measurable_contourFluxDerivative m s x i)

lemma integrableOn_contourShapeDerivative {m : ℕ} (hm : 2 ≤ m) {s S : ℝ}
    (hs : 0 ≤ s) (hsS : s ≤ S) (hS : S < 1) (x : ℝ) :
    IntegrableOn (contourShapeDerivative m s x) (openUnitCube m) (productVolume m) := by
  apply (integrableOn_shapeDerivativeMajorant (by omega) S x).mono'
    (measurable_contourShapeDerivative m s x).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (isOpen_openUnitCube m).measurableSet] with u hu
  exact norm_contourShapeDerivative_le hm hs hsS hS x hu

/-- A single integrable function dominates every actual shape derivative
on a compact subinterval of the contour homotopy. -/
theorem exists_uniform_integrable_contourShapeDerivative_bound {m : ℕ} (hm : 2 ≤ m)
    {S : ℝ} (hS : S < 1) (x : ℝ) :
    ∃ g : EvenCoordinates m → ℝ,
      IntegrableOn g (openUnitCube m) (productVolume m) ∧
      (∀ u ∈ openUnitCube m, 0 ≤ g u) ∧
      ∀ s ∈ Icc (0 : ℝ) S, ∀ u ∈ openUnitCube m,
        ‖contourShapeDerivative m s x u‖ ≤ g u := by
  refine ⟨shapeDerivativeMajorant m S x, integrableOn_shapeDerivativeMajorant (by omega) S x,
    (fun u hu => shapeDerivativeMajorant_nonneg hS x hu), ?_⟩
  intro s hs u hu
  exact norm_contourShapeDerivative_le hm hs.1 hs.2 hS x hu

end SineBetaBKT.Selberg.Contour

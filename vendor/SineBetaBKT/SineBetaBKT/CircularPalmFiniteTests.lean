module

public import SineBetaBKT.CircularPalmTagged
public import SineBetaBKT.CircularPairMeasure
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The finite Campbell identity for compactly supported anchor and lag
tests. In the interior microscopic window the principal-angle wrap
does not alter either side of the test. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set MeasureTheory
open scoped BigOperators CompactlySupported ENNReal

namespace SineBetaBKT.CircularPalm

local notation "L" => (2*Real.pi)
local instance : Fact (0 < L) := ⟨Real.two_pi_pos⟩

private theorem add_relativeAngle_eq_of_mem (t x : ℝ)
    (hx : x ∈ Ico (-Real.pi) Real.pi)
    (h : t+relativeAngle t x ∈ Ico (-Real.pi) Real.pi) : t+relativeAngle t x = x := by
  have he : -Real.pi+L = Real.pi := by ring
  apply (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := L) (a := -Real.pi)
    (by rwa [he]) (by rwa [he])).mp
  have hrel : ((relativeAngle t x:ℝ):Real.Angle) = (x:Real.Angle)-(t:Real.Angle) := AddCircle.coe_equivIco
  change ((t+relativeAngle t x:ℝ):Real.Angle) = (x:Real.Angle)
  rw [Real.Angle.coe_add, hrel, add_comm, sub_add_cancel]

private theorem abs_lt_half_of_scaled {c t : ℝ} (hc : 0 < c)
    (h : |c*t| < c*Real.pi/2) : |t| < Real.pi/2 := by
  rw [abs_mul, abs_of_pos hc] at h
  exact (mul_lt_mul_iff_of_pos_left hc).mp (by linarith)

private theorem mem_principal_of_abs_lt {t : ℝ} (ht : |t| < Real.pi) :
    t ∈ Ico (-Real.pi) Real.pi :=
  ⟨(abs_lt.mp ht).1.le,(abs_lt.mp ht).2⟩

private theorem lag_test_relativeAngle {c t x : ℝ} (hc : 0 < c)
    (ht : |t| < Real.pi/2) (hx : x ∈ Ico (-Real.pi) Real.pi)
    (f : ℝ → ℝ) (hf : ∀ u, f u ≠ 0 → |u| < c*Real.pi/2) :
    f (c*(x-t)) = f (c*relativeAngle t x) := by
  by_cases h : f (c*(x-t)) = 0
  · by_cases h' : f (c*relativeAngle t x) = 0
    · rw [h,h']
    · have hr := abs_lt_half_of_scaled hc (hf _ h')
      have hmem : t+relativeAngle t x ∈ Ico (-Real.pi) Real.pi :=
        mem_principal_of_abs_lt ((abs_add_le _ _).trans_lt (by linarith))
      have he := add_relativeAngle_eq_of_mem t x hx hmem
      have hd : x-t = relativeAngle t x := by linarith
      rw [hd]
  · have hd := abs_lt_half_of_scaled hc (hf _ h)
    rw [relativeAngle_eq_sub_of_mem (mem_principal_of_abs_lt (hd.trans (by linarith [Real.pi_pos])))]

/-- Full labelled anchor/lag test at the unnormalized microscopic scale. -/
def anchorLagSum {N : ℕ} (c : ℝ) (g h : ℝ →C_c ℝ) (θ : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, g (c*θ j) * ∑ k : Fin N, if k=j then 0 else h (c*(θ k-θ j))

/-- A power of the local lag sum, summed against the anchor test. -/
def anchorLagPowerSum {N : ℕ} (power : ℕ) (c : ℝ) (g h : ℝ →C_c ℝ)
    (θ : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, g (c*θ j) * (∑ k : Fin N, if k=j then 0 else h (c*(θ k-θ j)))^power

private def anchorTerm {N : ℕ} (power : ℕ) (c : ℝ) (g h : ℝ →C_c ℝ)
    (j : Fin N) (θ : Fin N → ℝ) : ℝ :=
  g (c*θ j) * (∑ k : Fin N, if k=j then 0 else h (c*(θ k-θ j)))^power

private theorem anchorTerm_integrable {N : ℕ} {β : ℝ} (hβ : 0 < β)
    (power : ℕ) (c : ℝ) (g h : ℝ →C_c ℝ) (j : Fin N) :
    Integrable (anchorTerm power c g h j) (circularAngleMeasure N β) := by
  let _ : IsProbabilityMeasure (circularAngleMeasure N β) := isProbabilityMeasure_circularAngleMeasure N hβ
  let G := ‖g.toBoundedContinuousFunction‖
  let H := ‖h.toBoundedContinuousFunction‖
  have ha : Continuous (anchorTerm power c g h j) := by
    unfold anchorTerm
    apply (g.continuous.comp (continuous_const.mul (continuous_apply j))).mul
    apply Continuous.pow _ power
    apply continuous_finsetSum
    intro k _
    split_ifs
    · exact continuous_const
    · exact h.continuous.comp (continuous_const.mul ((continuous_apply k).sub (continuous_apply j)))
  refine (integrable_const (G*((N:ℝ)*H)^power)).mono' ha.aestronglyMeasurable (ae_of_all _ fun θ => ?_)
  have hh (k : Fin N) : ‖(if k=j then 0 else h (c*(θ k-θ j)))‖ ≤ H := by
    split_ifs
    · simpa only [norm_zero] using norm_nonneg _
    · exact h.toBoundedContinuousFunction.norm_coe_le_norm _
  rw [anchorTerm,norm_mul,norm_pow]
  apply mul_le_mul (g.toBoundedContinuousFunction.norm_coe_le_norm _)
    (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => hh k)).trans_eq (by simp))) power)
    (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)

theorem integrable_anchorLagPowerSum {N : ℕ} {β : ℝ} (hβ : 0 < β)
    (power : ℕ) (c : ℝ) (g h : ℝ →C_c ℝ) :
    Integrable (anchorLagPowerSum (N := N) power c g h) (circularAngleMeasure N β) :=
  integrable_finsetSum _ fun j _ => anchorTerm_integrable hβ power c g h j

private theorem anchorTerm_reindex {N : ℕ} (e : Equiv.Perm (Fin N))
    (power : ℕ) (c : ℝ) (g h : ℝ →C_c ℝ) (j : Fin N) (θ : Fin N → ℝ) :
    anchorTerm power c g h j (θ ∘ e) = anchorTerm power c g h (e j) θ := by
  unfold anchorTerm
  simp only [Function.comp_apply]
  congr 1
  congr 1
  refine Fintype.sum_equiv e _ _ (fun k => ?_)
  simp only [e.injective.eq_iff]

private theorem ae_principalBox (N : ℕ) (β : ℝ) :
    ∀ᵐ θ ∂circularAngleMeasure N β, θ ∈ circularAngleBox N := by
  have hm : MeasurableSet (circularAngleBox N) := by
    have he : circularAngleBox N = ⋂ j : Fin N, (fun θ : Fin N → ℝ => θ j) ⁻¹' Ico (-Real.pi) Real.pi := by
      ext θ
      simp [circularAngleBox]
    rw [he]
    exact MeasurableSet.iInter fun j => (measurable_pi_apply j) measurableSet_Ico
  let A := unnormalizedCircularMeasure N β
  change ∀ᵐ θ ∂(A univ)⁻¹ • A, θ ∈ circularAngleBox N
  apply Measure.ae_smul_measure
  have h := (withDensity_absolutelyContinuous
    ((volume : Measure (Fin N → ℝ)).restrict (circularAngleBox N))
    (fun θ => ENNReal.ofReal (circularWeight β θ))).ae_le
  exact h (ae_restrict_mem hm)

theorem principalMeasure_univ : principalMeasure univ = ENNReal.ofReal L := by
  rw [principalMeasure, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ico]
  congr 1
  ring

instance : IsProbabilityMeasure uniformPrincipalMeasure := by
  refine ⟨?_⟩
  rw [uniformPrincipalMeasure, Measure.smul_apply, smul_eq_mul, principalMeasure_univ]
  exact ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top

theorem integral_uniform_scaled (c : ℝ) (hc : 0 < c) (g : ℝ →C_c ℝ)
    (hg : ∀ u, g u ≠ 0 → |u| < c*Real.pi/2) :
    (∫ t, g (c*t) ∂uniformPrincipalMeasure) =
      (L⁻¹*c⁻¹)*(∫ u, g u) := by
  have hbase : (∫ t, g (c*t) ∂principalMeasure) = ∫ t, g (c*t) := by
    rw [principalMeasure, ← integral_indicator measurableSet_Ico]
    congr 1
    funext t
    by_cases ht : t ∈ Ico (-Real.pi) Real.pi
    · exact indicator_of_mem ht _
    · rw [indicator_of_notMem ht]
      symm
      by_contra hn
      have hh := abs_lt_half_of_scaled hc (hg _ hn)
      exact ht (mem_principal_of_abs_lt (hh.trans (by linarith [Real.pi_pos])))
  rw [uniformPrincipalMeasure, integral_smul_measure, principalMeasure_univ, hbase,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal Real.two_pi_pos.le,
    Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hc)]
  ring

/-- At any rank where the tests fit inside the microscopic principal window,
tag rotation computes the moments of the lag sum under the anchored law. -/
theorem integral_anchorLagPowerSum_eq (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (power : ℕ) (g h : ℝ →C_c ℝ)
    (hg : ∀ u, g u ≠ 0 → |u| < ((n+1:ℕ):ℝ)*Real.pi/2)
    (hh : ∀ u, h u ≠ 0 → |u| < ((n+1:ℕ):ℝ)*Real.pi/2) :
    (∫ θ, anchorLagPowerSum power ((n+1:ℕ):ℝ) g h θ ∂circularAngleMeasure (n+1) β) =
      L⁻¹*(∫ u, g u)*(∫ ψ, (∑ k : Fin n, h (((n+1:ℕ):ℝ)*ψ k))^power ∂anchoredMeasure n β) := by
  let c : ℝ := (n+1:ℕ)
  have hc : 0 < c := by dsimp [c]; positivity
  let Q := circularAngleMeasure (n+1) β
  let A := anchorTerm (N := n+1) power c g h
  have hSame (j : Fin (n+1)) : (∫ θ, A j θ ∂Q) = ∫ θ, A 0 θ ∂Q := by
    let e := Equiv.swap (0 : Fin (n+1)) j
    have he : e 0 = j := Equiv.swap_apply_left _ _
    rw [← he, ← show (fun θ => A 0 (θ ∘ e)) = (fun θ => A (e 0) θ) from
      funext (anchorTerm_reindex e power c g h 0)]
    have hm := measurePreserving_circularPerm (n+1) hβ e
    calc
      _ = ∫ θ, A 0 θ ∂Q.map (fun θ => θ ∘ e) :=
        (integral_map hm.measurable.aemeasurable (by
          rw [hm.map_eq]
          exact (anchorTerm_integrable hβ power c g h 0).aestronglyMeasurable)).symm
      _ = _ := by rw [hm.map_eq]
  have hsum : (∫ θ, anchorLagPowerSum power c g h θ ∂Q) = c*(∫ θ, A 0 θ ∂Q) := by
    unfold anchorLagPowerSum
    change (∫ θ, ∑ j : Fin (n+1), A j θ ∂Q) = _
    rw [integral_finsetSum _ (fun j _ => anchorTerm_integrable hβ power c g h j)]
    change (∑ j : Fin (n+1), ∫ θ, A j θ ∂Q) = _
    simp only [hSame, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, c]
  let f : ℝ × (Fin n → ℝ) → ℝ := fun p => g (c*p.1)*(∑ k : Fin n, h (c*p.2 k))^power
  have hf : Measurable f := by
    unfold f
    exact (g.continuous.measurable.comp (measurable_const.mul measurable_fst)).mul
      ((Finset.measurable_sum _ fun k _ => h.continuous.measurable.comp
        (measurable_const.mul ((measurable_pi_apply k).comp measurable_snd))).pow_const power)
  have hAE : A 0 =ᵐ[Q] f ∘ taggedCircularAngles n := by
    filter_upwards [ae_principalBox (n+1) β] with θ hθ
    change g (c*θ 0)*(∑ k : Fin (n+1), if k=0 then 0 else h (c*(θ k-θ 0)))^power =
      g (c*θ 0)*(∑ k : Fin n, h (c*relativeAngle (θ 0) (θ k.succ)))^power
    by_cases hg₀ : g (c*θ 0) = 0
    · simp only [hg₀,zero_mul]
    · congr 1
      congr 1
      rw [Fin.sum_univ_succ]
      simp only [ite_true, Fin.succ_ne_zero, ite_false, zero_add]
      exact Finset.sum_congr rfl fun k _ =>
        lag_test_relativeAngle hc (abs_lt_half_of_scaled hc (hg _ hg₀)) (hθ k.succ) h hh
  have hprod : (∫ θ, A 0 θ ∂Q) =
      (∫ t, g (c*t) ∂uniformPrincipalMeasure) *
        (∫ ψ, (∑ k : Fin n, h (c*ψ k))^power ∂anchoredMeasure n β) := by
    let _ : IsFiniteMeasure (anchoredMeasure n β) := anchoredMeasure_isFinite n hβ
    have hm := measurePreserving_taggedCircular n hβ
    rw [integral_congr_ae hAE]
    change (∫ θ, f (taggedCircularAngles n θ) ∂Q) = _
    rw [← integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable, hm.map_eq]
    exact integral_prod_mul (fun t => g (c*t)) (fun ψ : Fin n → ℝ => (∑ k : Fin n, h (c*ψ k))^power)
  rw [hsum,hprod,integral_uniform_scaled c hc g hg]
  field_simp [hc.ne']
  rfl

/-- The first-power finite Campbell identity has coefficient `1/(2π)`. -/
theorem integral_anchorLagSum_eq (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (g h : ℝ →C_c ℝ)
    (hg : ∀ u, g u ≠ 0 → |u| < ((n+1:ℕ):ℝ)*Real.pi/2)
    (hh : ∀ u, h u ≠ 0 → |u| < ((n+1:ℕ):ℝ)*Real.pi/2) :
    (∫ θ, anchorLagSum ((n+1:ℕ):ℝ) g h θ ∂circularAngleMeasure (n+1) β) =
      L⁻¹*(∫ u, g u)*(∫ ψ, ∑ k : Fin n, h (((n+1:ℕ):ℝ)*ψ k) ∂anchoredMeasure n β) := by
  simpa only [anchorLagPowerSum,anchorLagSum,pow_one] using integral_anchorLagPowerSum_eq n hβ 1 g h hg hh

/-- The factorial test with the anchor and the separation in the same
dilated coordinates. A nonzero dilation preserves compact support. -/
def lagPairTest (c : ℝ) (hc : c ≠ 0) (g h : ℝ →C_c ℝ) : (ℝ × ℝ) →C_c ℝ := by
  let f := fun p : ℝ × ℝ => g (c*p.1)*h (c*(p.2-p.1))
  have hf : Continuous f := by
    unfold f
    exact (g.continuous.comp (continuous_const.mul continuous_fst)).mul
      (h.continuous.comp (continuous_const.mul (continuous_snd.sub continuous_fst)))
  let inv := fun p : ℝ × ℝ => (c⁻¹*p.1, c⁻¹*(p.1+p.2))
  have hInv : Continuous inv := by unfold inv; fun_prop
  have hK := (g.hasCompactSupport.prod h.hasCompactSupport).image hInv
  refine ⟨⟨f,hf⟩, HasCompactSupport.of_support_subset_isCompact hK ?_⟩
  intro p hp
  refine ⟨(c*p.1,c*(p.2-p.1)), ⟨subset_tsupport _ ?_,subset_tsupport _ ?_⟩, ?_⟩
  · exact fun hg => hp (by simp [f,hg])
  · exact fun hh => hp (by simp [f,hh])
  · unfold inv
    apply Prod.ext
    · rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    · change c⁻¹*(c*p.1+c*(p.2-p.1)) = p.2
      rw [← mul_add, show p.1+(p.2-p.1)=p.2 by ring,
        ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

@[simp] theorem lagPairTest_apply (c : ℝ) (hc : c ≠ 0) (g h : ℝ →C_c ℝ) (p : ℝ × ℝ) :
    lagPairTest c hc g h p = g (c*p.1)*h (c*(p.2-p.1)) := rfl

theorem pairSum_lagPairTest_of_injective {N : ℕ} {θ : Fin N → ℝ} (hθ : Function.Injective θ)
    (g h : ℝ →C_c ℝ) :
    pairSum (lagPairTest L Real.two_pi_pos.ne' g h) (circularConfiguration N θ) =
      anchorLagSum (N:ℝ) g h θ := by
  rw [pairSum_circularConfiguration_of_injective hθ]
  have hp (p : DistinctPair N) :
      lagPairTest L Real.two_pi_pos.ne' g h (scaledPair ((N:ℝ)/L) p θ) =
        g ((N:ℝ)*θ p.val.1)*h ((N:ℝ)*(θ p.val.2-θ p.val.1)) := by
    rw [lagPairTest_apply]
    change g (L*(((N:ℝ)/L)*θ p.val.1))*h (L*(((N:ℝ)/L)*θ p.val.2-((N:ℝ)/L)*θ p.val.1)) = _
    have he : L*((N:ℝ)/L) = (N:ℝ) := by field_simp [Real.two_pi_pos.ne']
    rw [mul_sub, ← mul_assoc, he, ← mul_assoc, he, ← mul_sub]
  simp only [hp]
  let e : DistinctPair N ≃ Sigma (fun j : Fin N => {k : Fin N // k ≠ j}) :=
    ⟨fun p => ⟨p.val.1,⟨p.val.2,p.property.symm⟩⟩,
      fun p => ⟨(p.1,p.2.val),p.2.property.symm⟩,
      fun _ => rfl, fun _ => rfl⟩
  let F := fun q : Sigma (fun j : Fin N => {k : Fin N // k ≠ j}) =>
    g ((N:ℝ)*θ q.1)*h ((N:ℝ)*(θ q.2.val-θ q.1))
  have hF : (∑ p : DistinctPair N, g ((N:ℝ)*θ p.val.1)*h ((N:ℝ)*(θ p.val.2-θ p.val.1))) =
      ∑ q, F q := Fintype.sum_equiv e _ _ (fun _ => rfl)
  rw [hF, Fintype.sum_sigma]
  unfold anchorLagSum
  apply Finset.sum_congr rfl
  intro j _
  simp only [F]
  rw [← Finset.mul_sum]
  congr 1
  have he : (∑ k : {k : Fin N // k ≠ j}, h ((N:ℝ)*(θ k.val-θ j))) =
      ∑ k ∈ Finset.univ.filter (fun k => k ≠ j), h ((N:ℝ)*(θ k-θ j)) := by
    symm
    apply Finset.sum_subtype
    intro k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [he,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : k = j <;> simp [hk]


 
theorem integral_pairSum_lagPairTest_eq (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (g h : ℝ →C_c ℝ)
    (hg : ∀ u, g u ≠ 0 → |u| < ((n+1:ℕ):ℝ)*Real.pi/2)
    (hh : ∀ u, h u ≠ 0 → |u| < ((n+1:ℕ):ℝ)*Real.pi/2) :
    (∫ θ, pairSum (lagPairTest L Real.two_pi_pos.ne' g h) (circularConfiguration (n+1) θ)
      ∂circularAngleMeasure (n+1) β) =
      L⁻¹*(∫ u, g u)*(∫ ψ, ∑ k : Fin n, h (((n+1:ℕ):ℝ)*ψ k) ∂anchoredMeasure n β) := by
  rw [integral_congr_ae ((circularAngleMeasure_ae_injective _ hβ).mono fun _ hθ =>
    pairSum_lagPairTest_of_injective hθ g h)]
  exact integral_anchorLagSum_eq n hβ g h hg hh

end SineBetaBKT.CircularPalm

module

public import SineBetaBKT.CircularPalmFiniteTests
public import SineBetaBKT.EvenCorrelationTransfer
public import SineBetaBKT.CorrelationDensity

/-! The two compact-test limits needed to pass the exact finite Campbell
identity to the bulk. Positivity and continuity of compact spectral tests
allow the anchor to be localized at zero. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Filter Set MeasureTheory
open scoped BigOperators CompactlySupported Topology

namespace SineBetaBKT.CircularPalm

local notation "L" => (2*Real.pi)


 
def HasCircularFactorialTestLimit (β : ℝ) (ρ : ℝ × ℝ → ℝ) : Prop :=
  ∀ f : (ℝ × ℝ) →C_c ℝ, (∀ z, 0 ≤ f z) →
    Tendsto (fun N : ℕ => ∫ θ, pairSum f (circularConfiguration N θ) ∂circularAngleMeasure N β)
      atTop (𝓝 (∫ z, f z*ρ z ∂pairVolume))

/-- Convergence of anchored first factorial tests to the raw phase point
process, at dilation `n+1` for the `n` retained labels. -/
def HasAnchoredPointTestLimit {Ω : Type*} [MeasurableSpace Ω] (β : ℝ)
    (μ : Measure Ω) (C : Ω → Configuration) : Prop :=
  ∀ f : ℝ →C_c ℝ, (∀ x, 0 ≤ f x) →
    Integrable (fun w => pointSum f (C w)) μ ∧
    Tendsto (fun n : ℕ => ∫ θ, ∑ j : Fin n, f (((n+1:ℕ):ℝ)*θ j) ∂anchoredMeasure n β)
      atTop (𝓝 (∫ w, pointSum f (C w) ∂μ))

theorem eventually_test_inside (f : ℝ →C_c ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ u, f u ≠ 0 → |u| < ((n+1:ℕ):ℝ)*Real.pi/2 := by
  obtain ⟨R,hR⟩ := f.hasCompactSupport.bddAbove_image continuous_abs.continuousOn
  have hN : Tendsto (fun n : ℕ => ((n+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hc := hN.atTop_mul_const (show 0 < Real.pi/2 by positivity)
  filter_upwards [hc.eventually (eventually_gt_atTop R)] with n hn u hu
  have hU : |u| ≤ R := hR (mem_image_of_mem _ (subset_tsupport _ hu))
  exact hU.trans_lt (by simpa only [mul_div_assoc] using hn)

theorem integral_lagPairTest_raw
    (g h : ℝ →C_c ℝ) (ρ : ℝ × ℝ → ℝ) (hρ : Continuous ρ) :
    (∫ p, lagPairTest L Real.two_pi_pos.ne' g h p * ρ p ∂pairVolume) =
      ∫ x, g x * (∫ r, h r*rawPairDensity L ρ (x,x+r)) := by
  let R := rawPairDensity L ρ
  have hR : Continuous R := continuous_rawPairDensity L hρ
  let F := lagPairTest 1 one_ne_zero g h
  have he (z : ℝ × ℝ) : F (L • z) = lagPairTest L Real.two_pi_pos.ne' g h z := by
    simp only [F, lagPairTest_apply, one_mul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_sub]
  have hI : Integrable (fun p => F p * R p) pairVolume :=
    (F.continuous.mul hR).integrable_of_hasCompactSupport F.hasCompactSupport.mul_right
  let T := fun p : ℝ × ℝ => (p.1,p.2+p.1)
  have hT : MeasurePreserving T pairVolume pairVolume := by
    exact (MeasurePreserving.id (volume : Measure ℝ)).skew_product (g := fun x r : ℝ => r+x)
      (by fun_prop : Measurable (fun p : ℝ × ℝ => p.2+p.1))
      (ae_of_all _ fun x => (measurePreserving_add_right (volume : Measure ℝ) x).map_eq)
  have hF : (fun p => F (T p)*R (T p)) =
      (fun p : ℝ × ℝ => g p.1*(h p.2*R (p.1,p.1+p.2))) := by
    funext p
    simp only [T,F,lagPairTest_apply, one_mul, add_sub_cancel_right]
    rw [mul_assoc, add_comm p.2 p.1]
  have hJ : Integrable (fun p : ℝ × ℝ => g p.1*(h p.2*R (p.1,p.1+p.2))) pairVolume := by
    rw [← hF]
    have hI' : Integrable (fun p => F p * R p) (pairVolume.map T) := by
      rwa [hT.map_eq]
    exact hI'.comp_measurable hT.measurable
  calc
    _ = ∫ p, F p*R p ∂pairVolume := by
      simpa only [he] using (integral_rawPairDensity Real.two_pi_pos F ρ).symm
    _ = ∫ p, F (T p)*R (T p) ∂pairVolume := by
      have hh := integral_map hT.measurable.aemeasurable (by
        rw [hT.map_eq]; exact hI.aestronglyMeasurable)
      rw [hT.map_eq] at hh
      exact hh
    _ = _ := by
      rw [hF]
      change (∫ p : ℝ × ℝ, g p.1*(h p.2*R (p.1,p.1+p.2)) ∂(volume.prod volume)) = _
      rw [integral_prod _ hJ]
      simp only [integral_const_mul,R]

theorem continuous_lag_marginal (h : ℝ →C_c ℝ) {R : ℝ × ℝ → ℝ}
    (hR : Continuous R) : Continuous (fun x => ∫ r, h r*R (x,x+r)) := by
  let K := tsupport h
  have hk : IsCompact K := h.hasCompactSupport
  let f := fun x r => h r*R (x,x+r)
  have hf : Continuous (Function.uncurry f) := by
    unfold Function.uncurry f
    exact (h.continuous.comp continuous_snd).mul
      (hR.comp (continuous_fst.prodMk (continuous_fst.add continuous_snd)))
  have he (x : ℝ) : (∫ r in K, f x r) = ∫ r, f x r := by
    rw [← integral_indicator hk.isClosed.measurableSet]
    congr 1
    funext r
    by_cases hr : r ∈ K
    · exact indicator_of_mem hr _
    · have ht : h r = 0 := by
        by_contra hn
        exact hr (subset_tsupport _ hn)
      simp only [indicator_of_notMem hr,f,ht,zero_mul]
  simpa only [he] using (continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ)) hf hk)

/-- The actual compact tests of the anchored bulk phase process are
identified with (2π) times the continuous raw pair density at anchor zero.
The two finite-to-bulk compact-test limits remain explicit. -/
theorem anchored_compact_test_of_limits {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (C : Ω → Configuration) {β : ℝ} (hβ : 0 < β) {ρ : ℝ × ℝ → ℝ}
    (hρ : Continuous ρ) (hpair : HasCircularFactorialTestLimit β ρ)
    (hCJ : HasAnchoredPointTestLimit β μ C)
    (h : ℝ →C_c ℝ) (hh : ∀ r, 0 ≤ h r) :
    (∫ w, pointSum h (C w) ∂μ) = L*(∫ r, h r*rawPairDensity L ρ (0,r)) := by
  let U := fun x => ∫ r, h r*rawPairDensity L ρ (x,x+r)
  let A := ∫ w, pointSum h (C w) ∂μ
  have hU : Continuous U := continuous_lag_marginal h (continuous_rawPairDensity L hρ)
  have hEq (g : ℝ →C_c ℝ) (hg : ∀ x, 0 ≤ g x) :
      (∫ x, g x*U x) = ∫ x, g x*(L⁻¹*A) := by
    let F := lagPairTest L Real.two_pi_pos.ne' g h
    have hp := (hpair F (fun z => mul_nonneg (hg _) (hh _))).comp (tendsto_add_atTop_nat 1)
    have hq := (hCJ h hh).2.const_mul (L⁻¹*(∫ x, g x))
    have he : (fun n : ℕ => ∫ θ, pairSum F (circularConfiguration (n+1) θ) ∂circularAngleMeasure (n+1) β)
        =ᶠ[atTop] (fun n : ℕ => L⁻¹*(∫ x, g x)*
          (∫ θ, ∑ j : Fin n, h (((n+1:ℕ):ℝ)*θ j) ∂anchoredMeasure n β)) := by
      filter_upwards [eventually_test_inside g, eventually_test_inside h] with n hgn hhn
      exact integral_pairSum_lagPairTest_eq n hβ g h hgn hhn
    have hc := tendsto_nhds_unique hp (hq.congr' he.symm)
    rw [integral_mul_const, ← integral_lagPairTest_raw g h ρ hρ]
    change (∫ p, F p * ρ p ∂pairVolume) = (∫ x, g x)*(L⁻¹*A)
    rw [hc]
    ring
  have he : U 0 = L⁻¹*A :=
    le_antisymm
      (continuous_le_of_nonneg_compact_integrals_measure volume hU continuous_const
        (fun g hg => (hEq g hg).le) 0)
      (continuous_le_of_nonneg_compact_integrals_measure volume continuous_const hU
        (fun g hg => (hEq g hg).ge) 0)
  simp only [U, zero_add] at he
  change A = _
  rw [he]
  rw [← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]


/-- Ordinary factorial-test convergence already determines every anchored compact
first moment; no anchored limiting configuration is required. -/
theorem anchored_compact_test_tendsto_of_factorial
    {β : ℝ} (hβ : 0 < β) {ρ : ℝ × ℝ → ℝ}
    (hρ : Continuous ρ) (hpair : HasCircularFactorialTestLimit β ρ)
    (h : ℝ →C_c ℝ) (hh : ∀ r, 0 ≤ h r) :
    Tendsto (fun n : ℕ => ∫ θ, ∑ j : Fin n,
      h (((n+1:ℕ):ℝ)*θ j) ∂anchoredMeasure n β)
      atTop (𝓝 (L*(∫ r, h r*rawPairDensity L ρ (0,r)))) := by
  obtain ⟨g₀,hOne,_,hSupport,hRange⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton : IsCompact ({0} : Set ℝ))
    (isClosed_empty : IsClosed (∅ : Set ℝ)) (disjoint_empty _)
  let g : ℝ →C_c ℝ := ⟨g₀,hSupport⟩
  have hg : ∀ x, 0 ≤ g x := fun x => (hRange x).1
  have hg0 : g 0 ≠ 0 := by
    change g₀ 0 ≠ 0
    rw [hOne (mem_singleton 0)]
    exact one_ne_zero
  have hgI : 0 < ∫ x, g x :=
    g.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero g.hasCompactSupport hg hg0
  let U := fun x => ∫ r, h r*rawPairDensity L ρ (x,x+r)
  let c := L⁻¹*(∫ x, g x)
  have hc : c ≠ 0 := mul_ne_zero (inv_ne_zero Real.two_pi_pos.ne') hgI.ne'
  let A := (∫ x, g x*U x)/c
  have hA : Tendsto (fun n : ℕ => ∫ θ, ∑ j : Fin n,
      h (((n+1:ℕ):ℝ)*θ j) ∂anchoredMeasure n β) atTop (𝓝 A) := by
    have hp := (hpair (lagPairTest L Real.two_pi_pos.ne' g h)
      (fun z => mul_nonneg (hg _) (hh _))).comp (tendsto_add_atTop_nat 1)
    have hd := hp.div_const c
    rw [integral_lagPairTest_raw g h ρ hρ] at hd
    apply hd.congr'
    filter_upwards [eventually_test_inside g, eventually_test_inside h] with n hgn hhn
    simp only [Function.comp_apply] at *
    rw [integral_pairSum_lagPairTest_eq n hβ g h hgn hhn]
    change c * _ / c = _
    exact mul_div_cancel_left₀ _ hc
  have hU : Continuous U := continuous_lag_marginal h (continuous_rawPairDensity L hρ)
  have hEq (g' : ℝ →C_c ℝ) (hg' : ∀ x, 0 ≤ g' x) :
      (∫ x, g' x*U x) = ∫ x, g' x*(L⁻¹*A) := by
    have hp := (hpair (lagPairTest L Real.two_pi_pos.ne' g' h)
      (fun z => mul_nonneg (hg' _) (hh _))).comp (tendsto_add_atTop_nat 1)
    have hq := hA.const_mul (L⁻¹*(∫ x, g' x))
    have he : (fun n : ℕ => ∫ θ,
        pairSum (lagPairTest L Real.two_pi_pos.ne' g' h) (circularConfiguration (n+1) θ)
        ∂circularAngleMeasure (n+1) β) =ᶠ[atTop]
        (fun n : ℕ => L⁻¹*(∫ x, g' x)*(∫ θ, ∑ j : Fin n,
          h (((n+1:ℕ):ℝ)*θ j) ∂anchoredMeasure n β)) := by
      filter_upwards [eventually_test_inside g', eventually_test_inside h] with n hgn hhn
      exact integral_pairSum_lagPairTest_eq n hβ g' h hgn hhn
    have hu := tendsto_nhds_unique hp (hq.congr' he.symm)
    rw [integral_lagPairTest_raw g' h ρ hρ] at hu
    rw [integral_mul_const]
    exact hu.trans (by ring)
  have he : U 0 = L⁻¹*A := le_antisymm
    (continuous_le_of_nonneg_compact_integrals_measure volume hU continuous_const
      (fun g hg => (hEq g hg).le) 0)
    (continuous_le_of_nonneg_compact_integrals_measure volume continuous_const hU
      (fun g hg => (hEq g hg).ge) 0)
  have hvalue : A = L*(∫ r, h r*rawPairDensity L ρ (0,r)) := by
    have he' : (∫ r, h r*rawPairDensity L ρ (0,r)) = L⁻¹*A := by
      simpa only [U,zero_add] using he
    rw [he', ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]
  rwa [hvalue] at hA

end SineBetaBKT.CircularPalm

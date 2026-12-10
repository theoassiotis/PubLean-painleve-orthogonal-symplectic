module

public import SineBetaBKT.CircularConfiguration
public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd



 

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators BoundedContinuousFunction CompactlySupported ENNReal NNReal Topology

namespace SineBetaBKT

 
theorem continuous_pointSum (f : ℝ →C_c ℝ) : Continuous (pointSum f) := by
  apply continuous_iff_le_induced.2
  exact iInf_le _ f

def cutoffPoints (χ : ℝ →C_c ℝ) (c : Configuration) : Finset c.val :=
  ((c.property (tsupport χ) χ.hasCompactSupport).preimage
    (f := ((↑) : c.val → ℝ)) Subtype.val_injective.injOn).toFinset

private theorem mem_cutoffPoints {χ : ℝ →C_c ℝ} {c : Configuration} {p : c.val} :
    p ∈ cutoffPoints χ c ↔ (p:ℝ) ∈ tsupport χ := by
  simp [cutoffPoints]

def cutoffMeasure (χ : ℝ →C_c ℝ) (c : Configuration) : FiniteMeasure ℝ := by
  refine ⟨∑ p ∈ cutoffPoints χ c, ENNReal.ofReal (χ p) • Measure.dirac (p:ℝ), ⟨?_⟩⟩
  rw [Measure.finsetSum_apply _ _]
  simp only [Measure.smul_apply,smul_eq_mul,Measure.dirac_apply_of_mem (mem_univ _),mul_one]
  exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top

private theorem integral_cutoffMeasure (χ : ℝ →C_c ℝ) (hχ : ∀ r, 0 ≤ χ r)
    (c : Configuration) (f : ℝ → ℝ) (hf : StronglyMeasurable f) :
    (∫ r, f r ∂cutoffMeasure χ c) = ∑ p ∈ cutoffPoints χ c, χ p*f p := by
  change (∫ r, f r ∂(∑ p ∈ cutoffPoints χ c, ENNReal.ofReal (χ p) • Measure.dirac (p:ℝ))) = _
  rw [integral_finsetSum_measure (fun p _ => (integrable_dirac' hf (by simp)).smul_measure
    ENNReal.ofReal_ne_top)]
  simp_rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hχ _), smul_eq_mul]

theorem continuous_cutoffMeasure (χ : ℝ →C_c ℝ) (hχ : ∀ r, 0 ≤ χ r) :
    Continuous (cutoffMeasure χ) := by
  apply FiniteMeasure.continuous_iff_forall_continuous_integral.2
  intro g
  let f : ℝ →C_c ℝ := ⟨⟨fun x => χ x*g x,χ.continuous.mul g.continuous⟩,χ.hasCompactSupport.mul_right⟩
  have he (c : Configuration) : (∫ r, g r ∂cutoffMeasure χ c) = pointSum f c := by
    rw [integral_cutoffMeasure χ hχ c g g.continuous.stronglyMeasurable,pointSum]
    symm
    apply tsum_eq_sum
    intro p hp
    have hzero : χ p = 0 := by
      by_contra hn
      exact hp (mem_cutoffPoints.2 (subset_tsupport _ hn))
    change χ p*g p = 0
    rw [hzero,zero_mul]
  simpa only [he] using continuous_pointSum f

/-- A cutoff equal to one on the support leaves the compact test unchanged. -/
theorem integral_cutoffMeasure_eq_pointSum {χ : ℝ →C_c ℝ}
    (hχ : ∀ r, 0 ≤ χ r) (c : Configuration) (f : ℝ →C_c ℝ)
    (hOne : ∀ r ∈ tsupport f, χ r = 1) :
    (∫ r, f r ∂cutoffMeasure χ c) = pointSum f c := by
  rw [integral_cutoffMeasure χ hχ c f f.continuous.stronglyMeasurable, pointSum]
  rw [tsum_eq_sum (s := cutoffPoints χ c)]
  · apply Finset.sum_congr rfl
    intro p _
    by_cases hp : f p = 0
    · rw [hp, mul_zero]
    · rw [hOne p (subset_tsupport _ hp), one_mul]
  · intro p hp
    by_contra hn
    exact hp (mem_cutoffPoints.2 (subset_tsupport _ (by
      change χ (p:ℝ) ≠ 0
      rw [hOne p (subset_tsupport _ hn)]
      exact one_ne_zero)))

/-- Weak continuity of the square of a finite measure, tested against a
bounded continuous function. This includes a zero-mass limit. -/
private theorem continuous_finite_square_integral (f : (ℝ × ℝ) →ᵇ ℝ) :
    Continuous (fun μ : FiniteMeasure ℝ => ∫ z, f z ∂μ.prod μ) := by
  apply continuous_iff_continuousAt.2
  intro μ
  by_cases hμ : μ = 0
  · subst μ
    have ht : Tendsto (fun ν : FiniteMeasure ℝ => ν.mass * ν.mass) (𝓝 0) (𝓝 0) := by
      simpa only [FiniteMeasure.zero_mass,zero_mul] using
        (FiniteMeasure.continuous_mass.continuousAt (x := (0 : FiniteMeasure ℝ))).tendsto.mul
          (FiniteMeasure.continuous_mass.continuousAt (x := (0 : FiniteMeasure ℝ))).tendsto
    have hProd : Tendsto (fun ν : FiniteMeasure ℝ => ν.prod ν) (𝓝 0) (𝓝 0) :=
      FiniteMeasure.tendsto_zero_of_tendsto_zero_mass (by simpa only [FiniteMeasure.mass_prod] using ht)
    exact (FiniteMeasure.continuous_integral_boundedContinuousFunction f).continuousAt.tendsto.comp
      (by simpa only [FiniteMeasure.zero_prod] using hProd)
  · have hN : Tendsto (fun ν : FiniteMeasure ℝ => ν.normalize) (𝓝 μ) (𝓝 μ.normalize) :=
      FiniteMeasure.tendsto_normalize_of_tendsto tendsto_id hμ
    have hp : Tendsto (fun ν : FiniteMeasure ℝ => (ν.normalize.prod ν.normalize).toFiniteMeasure)
        (𝓝 μ) (𝓝 (μ.normalize.prod μ.normalize).toFiniteMeasure) :=
      ProbabilityMeasure.toFiniteMeasure_continuous.continuousAt.tendsto.comp
        (ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp (hN.prodMk_nhds hN))
    have hInt := (FiniteMeasure.continuous_integral_boundedContinuousFunction f).continuousAt.tendsto.comp hp
    have hmass : Continuous (fun ν : FiniteMeasure ℝ => (ν.mass:ℝ)^2) :=
      (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).pow 2
    have he (ν : FiniteMeasure ℝ) : (∫ z, f z ∂ν.prod ν) =
        (ν.mass:ℝ)^2*(∫ z, f z ∂(ν.normalize.prod ν.normalize).toFiniteMeasure) := by
      have hM : (ν : Measure ℝ) = ν.mass • (ν.normalize : Measure ℝ) :=
        congrArg (fun ρ : FiniteMeasure ℝ => (ρ : Measure ℝ)) ν.self_eq_mass_smul_normalize
      have hh : (ν.prod ν : Measure (ℝ × ℝ)) =
          (ν.mass^2) • ((ν.normalize.prod ν.normalize).toFiniteMeasure : Measure (ℝ × ℝ)) := by
        rw [FiniteMeasure.toMeasure_prod, hM, Measure.prod_smul_right, Measure.prod_smul_left, smul_smul, pow_two]
        rfl
      rw [hh]
      change ∫ z, f z ∂((↑(ν.mass^2) : ℝ≥0∞) •
        ((ν.normalize.prod ν.normalize).toFiniteMeasure : Measure (ℝ × ℝ))) = _
      simp only [integral_smul_measure,ENNReal.coe_toReal,NNReal.coe_pow,smul_eq_mul]
    simpa only [ContinuousAt,he,Function.comp_apply] using hmass.continuousAt.tendsto.mul hInt

private def diagonalTest (f : (ℝ × ℝ) →C_c ℝ) : ℝ →C_c ℝ := by
  refine ⟨⟨fun x => f (x,x), f.continuous.comp (continuous_id.prodMk continuous_id)⟩,?_⟩
  apply HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.image continuous_fst)
  intro r hr
  exact ⟨(r,r),subset_tsupport _ hr,rfl⟩

private theorem integral_cutoffMeasure_square
    (χ : ℝ →C_c ℝ) (hχ : ∀ r, 0 ≤ χ r) (c : Configuration) (f : (ℝ × ℝ) →C_c ℝ)
    (hOne : ∀ p : ℝ × ℝ, f p ≠ 0 → χ p.1 = 1 ∧ χ p.2 = 1) :
    (∫ z, f z ∂(cutoffMeasure χ c).prod (cutoffMeasure χ c)) =
      pairSum f c + pointSum (diagonalTest f) c := by
  let μ := cutoffMeasure χ c
  let s := cutoffPoints χ c
  let g (p : c.val × c.val) := f (p.1,p.2)
  have hF (p : c.val × c.val) : g p ≠ 0 → p ∈ s.product s := by
    intro hp
    obtain ⟨h₁,h₂⟩ := hOne (p.1,p.2) hp
    change χ (p.1:ℝ) = 1 at h₁
    change χ (p.2:ℝ) = 1 at h₂
    apply Finset.mem_product.2
    exact ⟨mem_cutoffPoints.2 (subset_tsupport _ (show χ (p.1:ℝ) ≠ 0 from h₁ ▸ one_ne_zero)),
      mem_cutoffPoints.2 (subset_tsupport _ (show χ (p.2:ℝ) ≠ 0 from h₂ ▸ one_ne_zero))⟩
  have hfs : Function.HasFiniteSupport g := (s.product s).finite_toSet.subset (fun p hp => hF p hp)
  have hsum : Summable g := summable_of_hasFiniteSupport hfs
  have he : (∫ z, f z ∂μ.prod μ) = ∑' p, g p := by
    have hi : Integrable (fun z => f z) ((μ : Measure ℝ).prod μ) :=
      f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
    change (∫ z, f z ∂((μ : Measure ℝ).prod μ)) = _
    rw [integral_prod _ hi]
    have hf : StronglyMeasurable (fun r : ℝ => ∫ y, f (r,y) ∂μ) :=
      f.continuous.stronglyMeasurable.integral_prod_right'
    change (∫ r, (∫ y, f (r,y) ∂μ) ∂cutoffMeasure χ c) = _
    rw [integral_cutoffMeasure χ hχ c _ hf]
    have hInner (p : ℝ) : (∫ y, f (p,y) ∂μ) = ∑ q ∈ s, χ q*f (p,q) :=
      integral_cutoffMeasure χ hχ c _ (f.continuous.comp (continuous_const.prodMk continuous_id)).stronglyMeasurable
    simp_rw [hInner,Finset.mul_sum]
    have hz (p) (hp : p ∉ s.product s) : g p = 0 := by
      by_contra h
      exact hp (hF p h)
    rw [tsum_eq_sum hz]
    change (∑ p ∈ s, ∑ q ∈ s, χ p*(χ q*f (p,q))) = ∑ p ∈ s ×ˢ s, g p
    rw [Finset.sum_product]
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    by_cases hpq : f ((p:ℝ),(q:ℝ)) = 0
    · simp [g,hpq]
    · obtain ⟨h₁,h₂⟩ := hOne (p,q) hpq
      simp [g,h₁,h₂]
  rw [he]
  have hsplit := (hsum.subtype (fun p => p.1 ≠ p.2)).tsum_add_tsum_compl
    (hsum.subtype (fun p => ¬(p.1 ≠ p.2)))
  rw [← hsplit]
  congr 1
  let e : {p : c.val × c.val // ¬(p.1 ≠ p.2)} ≃ c.val :=
    ⟨fun p => p.val.1, fun p => ⟨(p,p),by simp⟩,
      fun p => Subtype.ext (Prod.ext rfl (not_ne_iff.mp p.property)), fun _ => rfl⟩
  calc
    _ = ∑' p : {p : c.val × c.val // ¬(p.1 ≠ p.2)}, diagonalTest f (e p) := by
      apply tsum_congr
      intro p
      change f (p.val.1,p.val.2) = f (p.val.1,p.val.1)
      rw [(not_ne_iff.mp p.property).symm]
    _ = _ := e.tsum_eq (fun p : c.val => diagonalTest f p)

/-- Vague convergence controls every compact second factorial test on
simple locally finite configurations. -/
theorem continuous_pairSum (f : (ℝ × ℝ) →C_c ℝ) : Continuous (pairSum f) := by
  let K := Prod.fst '' tsupport f ∪ Prod.snd '' tsupport f
  have hk : IsCompact K := (f.hasCompactSupport.image continuous_fst).union
    (f.hasCompactSupport.image continuous_snd)
  obtain ⟨g,hg,_,hgc,hRange⟩ := exists_continuous_one_zero_of_isCompact hk
    (isClosed_empty : IsClosed (∅ : Set ℝ)) (disjoint_empty _)
  let χ : ℝ →C_c ℝ := ⟨g,hgc⟩
  have hχ (r : ℝ) : 0 ≤ χ r := (hRange r).1
  have hOne (p : ℝ × ℝ) (hp : f p ≠ 0) : χ p.1 = 1 ∧ χ p.2 = 1 :=
    ⟨hg (Or.inl (mem_image_of_mem _ (subset_tsupport _ hp))),
      hg (Or.inr (mem_image_of_mem _ (subset_tsupport _ hp)))⟩
  have hC := (continuous_finite_square_integral f.toBoundedContinuousFunction).comp
    (continuous_cutoffMeasure χ hχ)
  have he : pairSum f = fun c => (∫ z, f z ∂(cutoffMeasure χ c).prod (cutoffMeasure χ c)) -
      pointSum (diagonalTest f) c := by
    funext c
    rw [integral_cutoffMeasure_square χ hχ c f hOne,add_sub_cancel_right]
  rw [he]
  exact hC.sub (continuous_pointSum (diagonalTest f))

/-- Product of two compact one-point tests, on the two pair coordinates. -/
def productPointTest (f g : ℝ →C_c ℝ) : (ℝ × ℝ) →C_c ℝ :=
  ⟨⟨fun z => f z.1*g z.2,(f.continuous.comp continuous_fst).mul
      (g.continuous.comp continuous_snd)⟩,
    HasCompactSupport.of_support_subset_isCompact (f.hasCompactSupport.prod g.hasCompactSupport)
      (fun _ hz => ⟨subset_tsupport _ fun he => hz (by simp [he]),
        subset_tsupport _ fun he => hz (by simp [he])⟩)⟩

/-- The square of a point test has the directed second factorial term
and one copy of its diagonal term. -/
theorem pointSum_sq_eq_factorials (f : ℝ →C_c ℝ) (C : Configuration) :
    (pointSum f C)^2 = pairSum (productPointTest f f) C + pointSum (f*f) C := by
  obtain ⟨g,hg,_,hgc,hRange⟩ := exists_continuous_one_zero_of_isCompact f.hasCompactSupport
    (isClosed_empty : IsClosed (∅ : Set ℝ)) (disjoint_empty _)
  let χ : ℝ →C_c ℝ := ⟨g,hgc⟩
  have hχ (r : ℝ) : 0 ≤ χ r := (hRange r).1
  let μ := cutoffMeasure χ C
  have hfμ : (∫ r, f r ∂μ) = pointSum f C :=
    integral_cutoffMeasure_eq_pointSum hχ C f hg
  let F := productPointTest f f
  have hOne (p : ℝ × ℝ) (hp : F p ≠ 0) : χ p.1 = 1 ∧ χ p.2 = 1 :=
    ⟨hg (subset_tsupport _ (fun he => hp (by simp [F,productPointTest,he]))),
      hg (subset_tsupport _ (fun he => hp (by simp [F,productPointTest,he])))⟩
  have hDiag : diagonalTest F = f*f := by ext r; rfl
  calc
    _ = (∫ r, f r ∂μ)*(∫ r, f r ∂μ) := by rw [hfμ,pow_two]
    _ = ∫ z, F z ∂μ.prod μ := (integral_prod_mul (fun r => f r) (fun r => f r)).symm
    _ = _ := by rw [integral_cutoffMeasure_square χ hχ C F hOne,hDiag]

end SineBetaBKT

import DistinguishedPainleve.Section3
import ISDE.InverseWishartBoundaryIdentification
import ISDE.InverseBesselParticleLawUniqueness
import Batteries.Tactic.OpenPrivate

/-! The Bessel point law and its finite Laguerre approximation in (81)–(90)
of arXiv:2009.04760v3. The native inverse-Wishart points are `8/x`.
The enhanced trace is divided by two to obtain the scale `4Y` in (90). -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace DistinguishedPainleve

noncomputable section

/-- The pinned coherent inverse-Wishart boundary in its native spectral coordinates. -/
def besselInversePointLaw (ν : ℝ) (hν : -1 < ν) : ProbabilityMeasure InverseWishart.Omega :=
  ISDE.nativeInverseWishartBoundaryCoordinates ⟨ν, hν⟩

theorem besselInversePointLaw_isLaw (ν : ℝ) (hν : -1 < ν) :
    IsBesselInversePointLaw ν (besselInversePointLaw ν hν) :=
  ISDE.nativeInverseWishartBoundary_hasDeterminantalPositiveSpectrum ⟨ν, hν⟩

theorem exists_besselInversePointLaw (ν : ℝ) (hν : -1 < ν) :
    ∃ μ : ProbabilityMeasure InverseWishart.Omega, IsBesselInversePointLaw ν μ :=
  ⟨besselInversePointLaw ν hν, besselInversePointLaw_isLaw ν hν⟩

open private measurableSet_strict_zeroRows from ISDE.InverseWishartFactorialTransport

private theorem tendsto_alphaPlus_atTop_zero (ω : InverseWishart.Omega) :
    Tendsto (InverseWishart.alphaPlus ω) atTop (𝓝 0) := by
  have hSq : Summable (fun i : ℕ => (InverseWishart.alphaPlus ω i) ^ 2) := ω.property.2.2.2.2.1
  have hRoot : Tendsto (fun i : ℕ => Real.sqrt ((InverseWishart.alphaPlus ω i) ^ 2)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hSq.tendsto_atTop_zero
  exact hRoot.congr (fun i => Real.sqrt_sq (ω.property.2.2.1 i))

/-- A determinantal representative also gives the ordered particle law at
scale eight. Only its positive coordinates enter this specification. -/
theorem isInverseBesselAt_eight_of_isBesselInversePointLaw {ν : ℝ} (hν : -1 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ) :
    ISDE.IsInverseBesselAt 8 ν (ISDE.inverseWishartParticleLaw μ) := by
  have hp := ISDE.ae_nativeInverseBessel_alphaPlus_pos hν hμ
  have hCanonical := ISDE.nativeInverseWishartBoundary_isInverseBesselAt_eight ⟨ν, hν⟩
  refine ⟨?_, ?_⟩
  · change ∀ᵐ x ∂μ.toMeasure.map ISDE.inverseWishartOrderedRow,
      x ∈ {x : ISDE.WPlus | ISDE.IsStrict x ∧ Tendsto x.val atTop (𝓝 0)}
    apply (ae_map_iff ISDE.measurable_inverseWishartOrderedRow.aemeasurable measurableSet_strict_zeroRows).mpr
    filter_upwards [hp, hμ.1] with ω hpos hsimple
    refine ⟨⟨?_, hpos⟩, tendsto_alphaPlus_atTop_zero ω⟩
    intro i j hij
    apply lt_of_le_of_ne (ω.property.1 hij.le)
    intro heq
    exact hij.ne ((hsimple (hpos j) (hpos i) heq).symm)
  · intro n
    refine ⟨(hCanonical.2 n).1, ?_⟩
    intro f hf
    have hMeasure := ISDE.inverseWishartFactorialMeasure_eq_inverseBessel_of_compactTests
      ν hν μ (n + 1) (hμ.2 n)
    have hTest := ISDE.lintegral_inverseWishartFactorialMeasure_of_ae_positive μ.toMeasure hp (n + 1) f hf
    rw [hMeasure, ISDE.lintegral_inverseWishartCorrelationMeasure ν hν (n + 1) f hf] at hTest
    have : Countable (Fin (n + 1) ↪ ℕ) := Function.Embedding.coe_injective.countable
    have hMeas : Measurable (fun x : ISDE.WPlus =>
        ∑' e : Fin (n + 1) ↪ ℕ, f (fun i => x.val (e i))) := by
      apply Measurable.tsum
      intro e
      exact hf.comp (measurable_pi_iff.mpr fun i =>
        (measurable_pi_apply (e i)).comp measurable_subtype_coe)
    rw [ISDE.inverseWishartParticleLaw, ProbabilityMeasure.toMeasure_map,
      lintegral_map hMeas ISDE.measurable_inverseWishartOrderedRow]
    exact hTest.symm


 
theorem isBesselInversePointLaw_orderedLaw_eq {ν : ℝ} (hν : -1 < ν)
    {μ μ' : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ)
    (hμ' : IsBesselInversePointLaw ν μ') :
    ISDE.inverseWishartParticleLaw μ = ISDE.inverseWishartParticleLaw μ' :=
  ISDE.eq_of_isInverseBesselAt (by norm_num : (0 : ℝ) < 8) hν
    (isInverseBesselAt_eight_of_isBesselInversePointLaw hν hμ)
    (isInverseBesselAt_eight_of_isBesselInversePointLaw hν hμ')

private theorem orderedLaw_eq_besselBoundary {ν : ℝ} (hν : -1 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ) :
    ISDE.inverseWishartParticleLaw μ = ISDE.particleLaw (ISDE.nativeInverseLaguerrePositiveBoundary ⟨ν, hν⟩) :=
  (isBesselInversePointLaw_orderedLaw_eq hν hμ (besselInversePointLaw_isLaw ν hν)).trans
    (ISDE.inverseWishartParticleLaw_nativeInverseWishartBoundaryCoordinates ⟨ν, hν⟩)

private theorem measurableSet_summable_orderedRow :
    MeasurableSet {x : ISDE.WPlus | Summable x.val} := by
  have he : {x : ISDE.WPlus | Summable x.val} =
      ⋃ k : ℕ, ⋂ n : ℕ, {x : ISDE.WPlus | ∑ i ∈ Finset.range n, x.val i ≤ (k : ℝ)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_iInter]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := exists_nat_ge (∑' i, x.val i)
      exact ⟨k, fun n => (h.sum_le_tsum _ (fun i _ => x.property.2 i)).trans hk⟩
    · rintro ⟨k, hk⟩
      exact summable_of_sum_range_le x.property.2 hk
  rw [he]
  exact MeasurableSet.iUnion fun k => MeasurableSet.iInter fun n =>
    measurableSet_le (Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).comp
      measurable_subtype_coe) measurable_const

/-- The inverse point sum in (82) converges for every representative of (81). -/
theorem ae_summable_alphaPlus_of_isBesselInversePointLaw {ν : ℝ} (hν : -1 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ) :
    ∀ᵐ ω ∂μ.toMeasure, Summable (InverseWishart.alphaPlus ω) := by
  have hSet := measurableSet_summable_orderedRow
  apply (ae_map_iff ISDE.measurable_inverseWishartOrderedRow.aemeasurable hSet).mp
  change ∀ᵐ x ∂(ISDE.inverseWishartParticleLaw μ).toMeasure, x ∈ {x : ISDE.WPlus | Summable x.val}
  rw [orderedLaw_eq_besselBoundary hν hμ]
  exact (ae_map_iff ISDE.continuous_particles.measurable.aemeasurable hSet).mpr
    (ae_of_all _ ISDE.summable_particles)

theorem measurable_besselPointSum : Measurable besselPointSum :=
  (ISDE.measurable_mass.comp ISDE.measurable_inverseWishartOrderedRow).div_const _

/-- The `4Y` coordinate of any representative is the half trace of the
canonical enhanced law. -/
theorem integral_four_besselPointSum_eq_besselBoundary {ν : ℝ} (hν : -1 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ)
    {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ ω, f (4 * besselPointSum ω) ∂μ.toMeasure) =
      ∫ a, f ((ISDE.gamma a : ℝ) / 2) ∂(ISDE.nativeInverseLaguerrePositiveBoundary ⟨ν, hν⟩).toMeasure := by
  let g (x : ISDE.WPlus) := f (ISDE.mass x / 2)
  have hg : Measurable g := hf.comp (ISDE.measurable_mass.div_const _)
  calc
    _ = ∫ x, g x ∂(ISDE.inverseWishartParticleLaw μ).toMeasure := by
      rw [ISDE.inverseWishartParticleLaw, ProbabilityMeasure.toMeasure_map,
        integral_map ISDE.measurable_inverseWishartOrderedRow.aemeasurable hg.aestronglyMeasurable]
      apply integral_congr_ae
      filter_upwards [] with ω
      congr 1
      unfold besselPointSum ISDE.mass ISDE.inverseWishartOrderedRow
      ring
    _ = ∫ a, g (ISDE.particles a) ∂(ISDE.nativeInverseLaguerrePositiveBoundary ⟨ν, hν⟩).toMeasure := by
      rw [orderedLaw_eq_besselBoundary hν hμ, ISDE.particleLaw, ProbabilityMeasure.toMeasure_map,
        integral_map ISDE.continuous_particles.measurable.aemeasurable hg.aestronglyMeasurable]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ISDE.ae_exactMass_nativeInverseLaguerrePositiveBoundary ⟨ν, hν⟩] with a ha
      simp only [g, show ISDE.mass (ISDE.particles a) = (ISDE.gamma a : ℝ) from ha]

private theorem finiteLaguerreInverseMean_eq_half_sum_reciprocal {N : ℕ} (x : Fin N → ℝ) :
    finiteLaguerreInverseMean x = (∑ i, InverseWishart.reciprocalReverse 2 x i) / (N : ℝ) / 2 := by
  have hPerm : (∑ i : Fin N, 2 / x i.rev) = ∑ i : Fin N, 2 / x i :=
    Equiv.sum_comp Fin.revPerm (fun i => 2 / x i)
  rw [show (∑ i, InverseWishart.reciprocalReverse 2 x i) = ∑ i : Fin N, 2 / x i from hPerm]
  simp only [Finset.sum_div]
  unfold finiteLaguerreInverseMean
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem integral_finiteLaguerreInverseMean_eq_halfGamma {ν : ℝ} (hν : -1 < ν) {N : ℕ}
    (hN : 0 < N) (f : BoundedContinuousFunction ℝ ℝ) :
    (∫ x, f (finiteLaguerreInverseMean x) ∂InverseWishart.laguerreEigenvalueLaw ν N) =
      ∫ a, f ((ISDE.gamma a : ℝ) / 2) ∂((ISDE.nativeInverseLaguerrePositiveRow ⟨ν, hν⟩ N).map
        ISDE.embedUnscaled).toMeasure := by
  let g (x : Fin N → ℝ) := f ((∑ i, x i) / (N : ℝ) / 2)
  have hg : Measurable g := by
    apply f.continuous.measurable.comp
    fun_prop
  calc
    _ = ∫ x, g x ∂(InverseWishart.laguerreEigenvalueLaw ν N).map (InverseWishart.reciprocalReverse 2) := by
      rw [integral_map (InverseWishart.measurable_reciprocalReverse N 2).aemeasurable hg.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun x => congrArg f (finiteLaguerreInverseMean_eq_half_sum_reciprocal x))
    _ = ∫ x, g x ∂(ISDE.nativeInverseLaguerrePositiveRow ⟨ν, hν⟩ N).toMeasure.map Subtype.val := by
      rw [InverseWishart.laguerreEigenvalueLaw_map_reciprocalReverse ν hN,
        ISDE.nativeInverseLaguerrePositiveRow_map_val_eq ν hν N]
    _ = _ := by
      have hMeas : Measurable (fun a : ISDE.OmegaPlus => f ((ISDE.gamma a : ℝ) / 2)) := by fun_prop
      rw [integral_map measurable_subtype_coe.aemeasurable hg.aestronglyMeasurable,
        ProbabilityMeasure.toMeasure_map,
        integral_map ISDE.continuous_embedUnscaled.measurable.aemeasurable hMeas.aestronglyMeasurable]
      exact integral_congr_ae (ae_of_all _ fun x => by simp only [g, ISDE.gamma_embedUnscaled])


 
theorem laguerreInverseMeanLimit : LaguerreInverseMeanLimit := by
  intro ν hν μ hμ f
  let g : BoundedContinuousFunction ISDE.OmegaPlus ℝ :=
    f.compContinuous ⟨fun a => (ISDE.gamma a : ℝ) / 2, by fun_prop⟩
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (ISDE.tendsto_nativeInverseLaguerrePositiveRow_embedUnscaled ⟨ν, hν⟩) g
  change Tendsto (fun n : ℕ => ∫ a, f ((ISDE.gamma a : ℝ) / 2)
      ∂((ISDE.nativeInverseLaguerrePositiveRow ⟨ν, hν⟩ (n + 1)).map ISDE.embedUnscaled).toMeasure)
    atTop (𝓝 (∫ a, f ((ISDE.gamma a : ℝ) / 2) ∂(ISDE.nativeInverseLaguerrePositiveBoundary ⟨ν, hν⟩).toMeasure)) at h
  simp_rw [← integral_finiteLaguerreInverseMean_eq_halfGamma hν (Nat.succ_pos _) f,
    ← integral_four_besselPointSum_eq_besselBoundary hν hμ f.continuous.measurable] at h
  exact h

end

end DistinguishedPainleve

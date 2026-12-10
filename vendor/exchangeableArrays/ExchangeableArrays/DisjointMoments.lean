module

public import ExchangeableArrays.MixedMomentLimits
public import ExchangeableArrays.ArrayIndependence
public import Mathlib.Probability.Independence.Integration

/-! Conditional factorisation of disjoint coordinate moments. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology ENNReal

namespace ExchangeableArrays

noncomputable section

/-- Kernel independence factorises the conditional integral of a finite product. -/
theorem integral_condExpKernel_prod {Ω ι : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : m ≤ mΩ)
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hInd : iCondIndepFun m hm X μ) (s : Finset ι) :
    ∀ᵐ ω ∂μ, (∫ a, ∏ i ∈ s, X i a ∂condExpKernel μ m ω) =
      ∏ i ∈ s, ∫ a, X i a ∂condExpKernel μ m ω := by
  classical
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsm : Measurable (fun a => ∏ j ∈ s, X j a) := s.measurable_prod (fun j _ => hX j)
    have hCond : CondIndepFun m hm (fun a => ∏ j ∈ s, X j a) (X i) μ := by
      have heq : (∏ j ∈ s, X j) = (fun a => ∏ j ∈ s, X j a) := by
        funext a
        exact Finset.prod_apply a s X
      rw [← heq]
      exact hInd.condIndepFun_finsetProd_of_notMem hX hi
    have hpair := (condIndepFun_iff_map_prod_eq_prod_map_map hsm (hX i)).mp hCond
    filter_upwards [ih, ae_of_ae_trim hm hpair] with ω hω hpairω
    have hmap : Measure.map (fun a => ((∏ j ∈ s, X j a), X i a)) (condExpKernel μ m ω) =
        (Measure.map (fun a => ∏ j ∈ s, X j a) (condExpKernel μ m ω)).prod
          (Measure.map (X i) (condExpKernel μ m ω)) := by
      simpa only [Kernel.map_apply _ (hsm.prodMk (hX i)), Kernel.prod_apply,
        Kernel.map_apply _ hsm, Kernel.map_apply _ (hX i)] using hpairω
    have hind : IndepFun (fun a => ∏ j ∈ s, X j a) (X i) (condExpKernel μ m ω) :=
      (indepFun_iff_map_prod_eq_prod_map_map hsm.aemeasurable (hX i).aemeasurable).mpr hmap
    have heq := hind.integral_fun_mul_eq_mul_integral hsm.aestronglyMeasurable
      (hX i).aestronglyMeasurable
    simp only [Finset.prod_insert hi] at heq ⊢
    rw [mul_comm]
    rw [← hω]
    simpa only [mul_comm] using heq

/-- Conditional independence factorises integrable finite products. -/
theorem condExp_prod_ae_eq_prod {Ω ι : Type*} (m : MeasurableSpace Ω)
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    (X : ι → Ω → ℝ) (hX : ∀ i, Measurable (X i))
    (hXi : ∀ i, Integrable (X i) μ) (hprod : Integrable (fun a => ∏ i, X i a) μ)
    (hInd : iCondIndepFun m hm X μ) :
    μ[fun a => ∏ i, X i a | m] =ᵐ[μ] (fun a => ∏ i, μ[X i | m] a) := by
  filter_upwards [condExp_ae_eq_integral_condExpKernel hm hprod,
    integral_condExpKernel_prod m μ hm X hX hInd Finset.univ,
    ae_all_iff.mpr (fun i => condExp_ae_eq_integral_condExpKernel hm (hXi i))]
    with a hprod hkernel hcoord
  rw [hprod, hkernel]
  exact Finset.prod_congr rfl (fun i _ => (hcoord i).symm)

/-- Equal-sized coordinates have the same invariant conditional expectation. -/
theorem condLimit_ae_eq_of_card_eq {k : ℕ} {μ : Measure (Array k ℝ)}
    [IsProbabilityMeasure μ] (hμ : IsExchangeable μ) (I J : Index k)
    (hc : I.val.card = J.val.card) (hI : Integrable (fun a => a I) μ)
    (hJ : Integrable (fun a => a J) μ) : condLimit μ I =ᵐ[μ] condLimit μ J := by
  obtain ⟨N, hN⟩ := Finset.exists_nat_subset_range (I.val ∪ J.val)
  have hIN := Finset.subset_union_left.trans hN
  have hJN := Finset.subset_union_right.trans hN
  have heq : μ[fun a => a I | exchangeableAt N] =ᵐ[μ]
      μ[fun a => a J | exchangeableAt N] := by
    exact (uStatistic_ae_eq_condExp k μ hμ N I hIN hI).symm.trans
      (hc ▸ uStatistic_ae_eq_condExp k μ hμ N J hJN hJ)
  exact (condExp_condExp_of_le (iInf_le _ N) (exchangeableAt_le N)).symm.trans
    ((condExp_congr_ae heq).trans
      (condExp_condExp_of_le (iInf_le _ N) (exchangeableAt_le N)))

/-- Hölder's inequality for a finite product at the common cardinal exponent. -/
theorem integrable_prod_of_memLp_card {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} (hc : 0 < Fintype.card ι) (X : ι → Ω → ℝ)
    (hX : ∀ i, MemLp (X i) (Fintype.card ι : ℝ≥0∞) μ) :
    Integrable (fun a => ∏ i, X i a) μ := by
  have hz : (Fintype.card ι : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have hexp : (∑ _ : ι, (Fintype.card ι : ℝ≥0∞)⁻¹)⁻¹ = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ENNReal.mul_inv_cancel hz (ENNReal.natCast_ne_top _), inv_one]
  have h := MemLp.fun_prod (s := Finset.univ) (fun i _ => hX i)
  rw [hexp] at h
  exact memLp_one_iff_integrable.mp h

/-- Proposition 2.9: disjoint coordinate products factor through the invariant
conditional means, including multiplicities represented by a sigma family. -/
theorem proposition2_9 : Proposition2_9 := by
  intro k l μ _ hμ I h hpos hI J hdisj hcard
  classical
  let ι := Σ j : Fin l, Fin (h j)
  have hcount : Fintype.card ι = ∑ j, h j := by simp [ι, Fintype.card_sigma]
  have hcountpos : 0 < Fintype.card ι := hcount.symm ▸ hpos
  have hq : (1 : ℝ≥0∞) ≤ ∑ j, (h j : ℝ≥0∞) := by
    rw [← Nat.cast_sum]
    exact_mod_cast hpos
  have hmem (i : ι) : MemLp (fun a => a (J i)) (Fintype.card ι : ℝ≥0∞) μ := by
    have htransfer := memLp_coordinate_of_card_eq hμ (I i.1) (hI i.1)
      (J i).val (hcard i)
    have he : (∑ j, (h j : ℝ≥0∞)) = (Fintype.card ι : ℝ≥0∞) := by
      rw [← Nat.cast_sum, hcount]
    rw [he] at htransfer
    have hfun : (fun a : Array k ℝ => coordinate a (J i).val) = (fun a => a (J i)) := by
      funext a
      unfold coordinate
      rw [dite_eq_left (J i).property]
      congr 1
    rw [hfun] at htransfer
    exact htransfer
  have hInt (i : ι) : Integrable (fun a => a (J i)) μ :=
    (hmem i).integrable (by exact_mod_cast hcountpos)
  have hProd := integrable_prod_of_memLp_card hcountpos (fun (i : ι) (a : Array k ℝ) => a (J i)) hmem
  have hInd := iCondIndepFun_exchangeableSigma μ hμ J hdisj
  have hCond := condExp_prod_ae_eq_prod exchangeableSigma μ exchangeableSigma_le
    (fun i a => a (J i)) (fun i => measurable_pi_apply (J i)) hInt hProd hInd
  have heq (i : ι) : condLimit μ (J i) =ᵐ[μ] condLimit μ (I i.1) :=
    condLimit_ae_eq_of_card_eq hμ (J i) (I i.1) (hcard i)
      (hInt i) ((hI i.1).integrable hq)
  have hFinal : μ[fun a => ∏ i : ι, a (J i) | exchangeableSigma] =ᵐ[μ]
      (fun a => ∏ j, (condLimit μ (I j) a) ^ h j) := by
    filter_upwards [hCond, ae_all_iff.mpr heq] with a ha he
    rw [ha]
    calc
      _ = ∏ i : ι, condLimit μ (I i.1) a := Finset.prod_congr rfl (fun i _ => he i)
      _ = _ := by simp only [ι, Fintype.prod_sigma, Fin.prod_const]
  have hFinalInt : Integrable (fun a => ∏ j, (condLimit μ (I j) a) ^ h j) μ :=
    integrable_condExp.congr hFinal
  refine ⟨hFinalInt, hProd, ?_⟩
  rw [← integral_congr_ae hFinal]
  exact integral_condExp exchangeableSigma_le

end
end ExchangeableArrays

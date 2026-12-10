module

public import ExchangeableArrays.UStatisticFinite
public import ExchangeableArrays.ReverseMartingale

/-! Almost everywhere and Lᵖ convergence of subset averages. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped BigOperators Topology ENNReal

namespace ExchangeableArrays

noncomputable section

theorem eventually_subset_range (s : Finset ℕ) :
    ∀ᶠ N : ℕ in atTop, s ⊆ Finset.range N := by
  obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range s
  filter_upwards [eventually_ge_atTop M] with N hN
  exact hM.trans (Finset.range_mono hN)

/-- Any coordinate having the reference cardinality inherits its Lᵖ moment. -/
theorem memLp_coordinate_of_card_eq {k : ℕ} {μ : Measure (Array k ℝ)}
    (hμ : IsExchangeable μ) (J : Index k) {q : ℝ≥0∞}
    (hJ : MemLp (fun a => a J) q μ) (s : Finset ℕ) (hc : s.card = J.val.card) :
    MemLp (fun a => coordinate a s) q μ := by
  classical
  obtain ⟨M, hM⟩ := Finset.exists_nat_subset_range (J.val ∪ s)
  obtain ⟨σ, hσ, he⟩ := exists_prefixPermutation J.val s
    (Finset.subset_union_left.trans hM) (Finset.subset_union_right.trans hM) hc.symm
  have hp : MeasurePreserving (relabel σ.toEmbedding) μ μ :=
    ⟨measurable_relabel _, hμ M σ hσ⟩
  have hvalid : 0 < s.card ∧ s.card ≤ k := hc ▸ J.property
  have hfun : (fun a => coordinate a s) = (fun a => a J) ∘ relabel σ.toEmbedding := by
    funext a
    simp only [coordinate, dite_eq_left hvalid, Function.comp_def, relabel]
    congr 1
    exact Subtype.ext he.symm
  rw [hfun]
  exact hJ.comp_measurePreserving hp

/-- The subset average has the same finite moments as a reference coordinate. -/
theorem memLp_uStatistic {k : ℕ} {μ : Measure (Array k ℝ)} (hμ : IsExchangeable μ)
    (J : Index k) {q : ℝ≥0∞} (hJ : MemLp (fun a => a J) q μ) (N : ℕ) :
    MemLp (uStatistic J.val.card N) q μ := by
  classical
  have h := memLp_finsetSum ((Finset.range N).powersetCard J.val.card)
    (fun s hs => memLp_coordinate_of_card_eq hμ J hJ s (Finset.mem_powersetCard.mp hs).2)
  change MemLp (fun a => subsetSum J.val.card N a / (N.choose J.val.card : ℝ)) q μ
  simpa only [subsetSum, div_eq_mul_inv] using h.mul_const (N.choose J.val.card : ℝ)⁻¹

/-- Subset averages converge almost everywhere to the invariant conditional mean. -/
theorem ae_tendsto_uStatistic {k : ℕ} {μ : Measure (Array k ℝ)} [IsProbabilityMeasure μ]
    (hμ : IsExchangeable μ) (J : Index k) (hJ : Integrable (fun a => a J) μ) :
    ∀ᵐ a ∂μ, Tendsto (fun N => uStatistic J.val.card N a) atTop (𝓝 (condLimit μ J a)) := by
  have hconv := ae_tendsto_condExp_iInf μ (fun N => exchangeableAt N)
    exchangeableAt_le exchangeableAt_antitone hJ
  have heq (N : ℕ) : ∀ᵐ a ∂μ, J.val ⊆ Finset.range N →
      uStatistic J.val.card N a = μ[fun a => a J | exchangeableAt N] a := by
    by_cases hN : J.val ⊆ Finset.range N
    · exact (uStatistic_ae_eq_condExp k μ hμ N J hN hJ).mono (fun _ h _ => h)
    · exact ae_of_all _ (fun _ h => False.elim (hN h))
  filter_upwards [hconv, ae_all_iff.mpr heq] with a ha hae
  exact ha.congr' ((eventually_subset_range J.val).mono (fun N hN => (hae N hN).symm))

/-- Subset averages converge in every finite Lᵖ space, including L¹. -/
theorem tendstoLp_uStatistic {k : ℕ} {μ : Measure (Array k ℝ)} [IsProbabilityMeasure μ]
    (hμ : IsExchangeable μ) (J : Index k) {p : ℝ} (hp : 1 ≤ p)
    (hJ : MemLp (fun a => a J) (ENNReal.ofReal p) μ) :
    TendstoLp μ p (uStatistic J.val.card) (condLimit μ J) := by
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  refine ⟨fun N => memLp_uStatistic hμ J hJ N, hJ.condExp hp', ?_⟩
  have hconv := tendsto_eLpNorm_condExp_iInf μ (fun N => exchangeableAt N)
    exchangeableAt_le exchangeableAt_antitone hp' ENNReal.ofReal_ne_top hJ
  apply hconv.congr'
  filter_upwards [eventually_subset_range J.val] with N hN
  exact eLpNorm_congr_ae ((uStatistic_ae_eq_condExp k μ hμ N J hN (hJ.integrable hp')).symm.sub
    (Filter.EventuallyEq.rfl))

/-- Scalar multiplication preserves Lᵖ convergence when the scalars converge. -/
theorem tendstoLp_mul_scalar {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {p : ℝ} (hp : 1 ≤ p) {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : TendstoLp μ p f g) {c : ℕ → ℝ} {b : ℝ}
    (hc : Tendsto c atTop (𝓝 b)) :
    TendstoLp μ p (fun N ω => c N * f N ω) (fun ω => b * g ω) := by
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  let : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨hp'⟩
  obtain ⟨hf, hg, hconv⟩ := hf
  refine ⟨fun N => (hf N).const_mul _, hg.const_mul _, ?_⟩
  have hLp := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).mpr hconv
  apply (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun N => (hf N).const_mul (c N))
    _ (hg.const_mul b)).mp
  have hseq (N : ℕ) : MemLp.toLp (fun ω => c N * f N ω) ((hf N).const_mul (c N)) =
      c N • MemLp.toLp (f N) (hf N) := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact ae_of_all _ (fun _ => rfl)
  have hlim : MemLp.toLp (fun ω => b * g ω) (hg.const_mul b) =
      b • MemLp.toLp g hg := by
    rw [← MemLp.toLp_const_smul]
    apply MemLp.toLp_congr
    exact ae_of_all _ (fun _ => rfl)
  simpa only [hseq, hlim] using hc.smul hLp

/-- Proposition 2.7 with its printed scaling and moment hypothesis. -/
theorem proposition2_7 : Proposition2_7 := by
  intro k μ _ hμ J p hp hJ
  have hp' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp
  have hAe := ae_tendsto_uStatistic hμ J (hJ.integrable hp')
  have hLp := tendstoLp_uStatistic hμ J hp hJ
  have hRatio := tendsto_factorial_mul_choose_div_pow J.val.card
  constructor
  · filter_upwards [hAe] with a ha
    have h := hRatio.mul ha
    simp only [one_mul] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop J.val.card] with N hN
    exact (scaledUStatistic_eq_mul_uStatistic hN a).symm
  · have h := tendstoLp_mul_scalar μ hp hLp hRatio
    simp only [one_mul] at h
    refine ⟨?_, h.2.1, ?_⟩
    · intro N
      have hm := memLp_uStatistic hμ J hJ N
      by_cases hN : J.val.card ≤ N
      · exact ((hm.const_mul _).ae_eq (ae_of_all _ (fun a =>
          (scaledUStatistic_eq_mul_uStatistic hN a).symm)))
      · have hz : scaledUStatistic J.val.card N = (0 : Array k ℝ → ℝ) := by
          funext a
          simp only [scaledUStatistic, subsetSum,
            Finset.powersetCard_eq_empty.mpr (show (Finset.range N).card < J.val.card by
              simpa only [Finset.card_range] using Nat.lt_of_not_ge hN),
            Finset.sum_empty, mul_zero, Pi.zero_apply]
        rw [hz]
        exact memLp_const 0
    · apply h.2.2.congr'
      filter_upwards [eventually_ge_atTop J.val.card] with N hN
      apply congrArg (fun f : Array k ℝ → ℝ => eLpNorm (f - condLimit μ J)
        (ENNReal.ofReal p) μ)
      funext a
      exact (scaledUStatistic_eq_mul_uStatistic hN a).symm

end
end ExchangeableArrays

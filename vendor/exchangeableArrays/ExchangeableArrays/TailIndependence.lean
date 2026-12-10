module

public import ExchangeableArrays.ReverseMartingale
public import ExchangeableArrays.TailSigma
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic.Ring

/-! The conditional independence computation at the heart of Lemma 2.5. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

namespace ExchangeableArrays

private theorem ae_eq_of_condExp_of_integral_sq {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hgm : StronglyMeasurable[m] g) (hproj : μ[f | m] =ᵐ[μ] g)
    (hsq : (∫ a, f a ^ 2 ∂μ) = ∫ a, g a ^ 2 ∂μ) : f =ᵐ[μ] g := by
  have hgf : Integrable (g * f) μ := hg.integrable_mul hf
  have hf₂ : Integrable (fun a => f a ^ 2) μ := by
    simp only [pow_two]
    change Integrable (f * f) μ
    exact hf.integrable_mul hf
  have hg₂ : Integrable (fun a => g a ^ 2) μ := by
    simp only [pow_two]
    change Integrable (g * g) μ
    exact hg.integrable_mul hg
  have hcross : (∫ a, g a * f a ∂μ) = ∫ a, g a ^ 2 ∂μ := by
    change (∫ a, (g * f) a ∂μ) = _
    rw [← integral_condExp hm (f := g * f)]
    apply integral_congr_ae
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hgm hgf (hf.integrable (by norm_num)),
      hproj] with a h₁ h₂
    simpa only [Pi.mul_apply, pow_two, h₂] using h₁
  let d := (fun a => (f a - g a) ^ 2)
  have hd : Integrable d μ := by
    simp only [d, pow_two]
    change Integrable ((f - g) * (f - g)) μ
    exact (hf.sub hg).integrable_mul (hf.sub hg)
  have hzero : ∫ a, d a ∂μ = 0 := by
    have hd' : d = fun a => f a ^ 2 - (g a * f a + g a * f a) + g a ^ 2 := by
      funext a
      dsimp only [d]
      ring
    have hi : Integrable (fun a => g a * f a) μ := hgf
    have hab := integral_add (hf₂.sub (hi.add hi)) hg₂
    have hsub := integral_sub hf₂ (hi.add hi)
    have hadd := integral_add hi hi
    simp only [Pi.add_apply, Pi.sub_apply] at hab hsub hadd
    rw [hd', hab, hsub, hadd, hsq, hcross]
    ring
  have hae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun a => sq_nonneg (f a - g a))
    hd).mp hzero
  filter_upwards [hae] with a ha
  have hz : (f a - g a) * (f a - g a) = 0 := by simpa only [d, pow_two, Pi.zero_apply] using ha
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).elim id id)

/-- The conditional probability of a prefix event given the future is the same
at the end of the prefix and at any later cutoff. -/
theorem condExp_prefix_ae_eq_laterTail {k : ℕ} {V : Type*} [MeasurableSpace V]
    (μ : Measure (Array k V)) [IsProbabilityMeasure μ] (hμ : IsExchangeable μ)
    {b N : ℕ} (hbN : b ≤ N) (E : Set (PrefixIndex k b → V)) (hE : MeasurableSet E) :
    μ⟦prefixProjection b ⁻¹' E | tailAt b⟧ =ᵐ[μ]
      μ⟦prefixProjection b ⁻¹' E | tailAt N⟧ := by
  let A := prefixProjection b ⁻¹' E
  let X := A.indicator (fun _ => (1 : ℝ))
  let S (n : ℕ) := relabel (k := k) (V := V) (shiftEmbedding n)
  have hA : MeasurableSet A := measurable_prefixProjection _ hE
  have hX : MemLp X 2 μ := memLp_indicator_const _ hA.nullMeasurableSet _ (Or.inr (measure_ne_top _ _))
  have hXi := hX.integrable (by norm_num)
  let f := μ[X | tailAt b]
  have hf : MemLp f 2 μ := hX.condExp (by norm_num)
  obtain ⟨g, hgm, hfg⟩ := Measurable.exists_eq_measurable_comp (f := S b)
    (stronglyMeasurable_condExp.measurable : Measurable[tailAt b] f)
  change f = g ∘ S b at hfg
  have hpres n : MeasurePreserving (S n) μ μ := measurePreserving_shift μ hμ n
  have hgLp : MemLp g 2 μ := by
    rw [← (hpres b).map_eq]
    exact (memLp_map_measure_iff hgm.aestronglyMeasurable (hpres b).aemeasurable).2 (hfg ▸ hf)
  let G := g ∘ S N
  have hGLp : MemLp G 2 μ := hgLp.comp_measurePreserving (hpres N)
  have hSmeas : Measurable[tailAt N] (S N) := fun B hB => ⟨B, hB, rfl⟩
  have hGmeas : StronglyMeasurable[tailAt N] G :=
    (hgm.comp hSmeas).stronglyMeasurable
  have hGN : G =ᵐ[μ] μ[X | tailAt N] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (tailAt_le N) hXi
      (fun _ _ _ => (hGLp.integrable (by norm_num)).integrableOn) ?_ hGmeas.aestronglyMeasurable
    rintro _ ⟨B, hB, rfl⟩ _
    have hXeq : (∫ a in S b ⁻¹' B, X a ∂μ) = ∫ a in S N ⁻¹' B, X a ∂μ := by
      have h := congrArg (fun P : Measure (Array k V) => P B)
        (map_shift_restrict_prefix_eq μ hμ hbN E hE)
      rw [Measure.map_apply (measurable_relabel (shiftEmbedding b)) hB,
        Measure.map_apply (measurable_relabel (shiftEmbedding N)) hB,
        Measure.restrict_apply (measurable_relabel (shiftEmbedding b) hB),
        Measure.restrict_apply (measurable_relabel (shiftEmbedding N) hB)] at h
      change μ ((S b ⁻¹' B) ∩ A) = μ ((S N ⁻¹' B) ∩ A) at h
      simp only [X, integral_indicator hA, Measure.restrict_restrict hA, integral_const,
        smul_eq_mul, mul_one, measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter,
        inter_comm A, h]
    calc
      (∫ a in S N ⁻¹' B, G a ∂μ) = ∫ a in B, g a ∂μ := by
        conv_rhs => rw [← (hpres N).map_eq]
        exact (setIntegral_map hB hgm.aestronglyMeasurable (hpres N).aemeasurable).symm
      _ = ∫ a in S b ⁻¹' B, f a ∂μ := by
        conv_lhs => rw [← (hpres b).map_eq]
        exact (setIntegral_map hB hgm.aestronglyMeasurable (hpres b).aemeasurable).trans
          (by simp only [hfg, Function.comp_apply])
      _ = ∫ a in S b ⁻¹' B, X a ∂μ := setIntegral_condExp (tailAt_le b) hXi ⟨B, hB, rfl⟩
      _ = _ := hXeq
  have hproj : μ[f | tailAt N] =ᵐ[μ] G :=
    (condExp_condExp_of_le (tailAt_antitone hbN) (tailAt_le b)).trans hGN.symm
  have hsq : (∫ a, f a ^ 2 ∂μ) = ∫ a, G a ^ 2 ∂μ := by
    have h (n : ℕ) : (∫ a, (g (S n a)) ^ 2 ∂μ) = ∫ a, g a ^ 2 ∂μ :=
      ((integral_map (hpres n).aemeasurable (hgm.pow_const 2).aestronglyMeasurable).symm.trans
        (by rw [(hpres n).map_eq]))
    rw [hfg]
    exact (h b).trans (h N).symm
  exact (ae_eq_of_condExp_of_integral_sq μ (tailAt_le N) hf hGLp hGmeas hproj hsq).trans hGN

theorem condExp_prefix_ae_eq_tailSigma {k : ℕ} {V : Type*} [MeasurableSpace V]
    (μ : Measure (Array k V)) [IsProbabilityMeasure μ] (hμ : IsExchangeable μ)
    (b : ℕ) (E : Set (PrefixIndex k b → V)) (hE : MeasurableSet E) :
    μ⟦prefixProjection b ⁻¹' E | tailAt b⟧ =ᵐ[μ]
      μ⟦prefixProjection b ⁻¹' E | tailSigma⟧ := by
  let A := prefixProjection b ⁻¹' E
  have hA : MeasurableSet A := measurable_prefixProjection _ hE
  have hlim := ae_tendsto_condExp_iInf μ (tailAt (k := k) (V := V)) tailAt_le
    tailAt_antitone (integrable_const (1 : ℝ) |>.indicator hA)
  have hall : ∀ᵐ a ∂μ, ∀ N : ℕ, b ≤ N → (μ⟦A | tailAt b⟧) a = (μ⟦A | tailAt N⟧) a := by
    refine ae_all_iff.mpr fun N => ?_
    by_cases hN : b ≤ N
    · exact (condExp_prefix_ae_eq_laterTail μ hμ hN E hE).mono fun _ ha _ => ha
    · exact Eventually.of_forall fun _ hb => (hN hb).elim
  filter_upwards [hlim, hall] with a h₁ h₂
  exact tendsto_nhds_unique
    (tendsto_const_nhds.congr' ((eventually_ge_atTop b).mono fun N hN => h₂ N hN)) h₁

end ExchangeableArrays

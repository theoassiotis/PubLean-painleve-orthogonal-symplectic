import JointMoments.ConditionalPrincipalVariance
import JointMoments.HuaPickrellExteriorOperator
import JointMoments.HuaPickrellOperatorNonzero

/-! The assembly of AKW Lemma 2.14 after the conditioning theorem. The
infinite Hua–Pickrell projection and the determinantal representation of
its exterior-void restriction enter here with their exact hypotheses. -/

open Filter MeasureTheory Set
open scoped ENNReal

namespace JointMoments
noncomputable section

private theorem kernel_ne_ae_zero_of_operator_ne_zero
    (K : ℝ × ℝ → ℝ) (T : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ))
    (hT : T ≠ 0)
    (haction : ∀ f : Lp ℝ 2 (volume : Measure ℝ), T f =ᵐ[volume] fun x => ∫ y, K (x, y) * f y) :
    ¬ K =ᵐ[(volume : Measure ℝ).prod volume] 0 := by
  intro hK
  apply hT
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [haction f, Measure.ae_ae_of_ae_prod hK,
    Lp.coeFn_zero (E := ℝ) (p := 2) (μ := (volume : Measure ℝ))] with x hfx hx h0x
  change T f x = (0 : Lp ℝ 2 (volume : Measure ℝ)) x
  rw [hfx, h0x]
  change (∫ y, K (x, y) * f y) = 0
  calc
    _ = ∫ y : ℝ, (0 : ℝ) := integral_congr_ae (hx.mono fun y hy => by
      change K (x, y) = 0 at hy
      rw [hy, zero_mul])
    _ = 0 := integral_zero _ _

/-- Equations (21)–(23) for the actual normalized restriction, given the
conditioned projection kernel and its factorial identities. -/
theorem exteriorConditionalLaw_principalValue_secondMoment {s R : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (hR : 0 < R) (μ : ProbabilityMeasure Configuration)
    (hμ : IsHuaPickrellPointLaw s μ) (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R))
    (K : ℝ × ℝ → ℝ) (hK : Measurable K) (hsym : ∀ z, K z.swap = K z)
    (hprojection : ∀ᵐ x : ℝ ∂volume, Integrable (fun y => K (x, y) ^ 2) ∧
      (∫ y : ℝ, K (x, y) ^ 2) = K (x, x))
    (hsupport : ∀ z, ¬ (|z.1| < R ∧ |z.2| < R) → K z = 0)
    (hnonzero : ¬ K =ᵐ[(volume : Measure ℝ).prod volume] 0)
    (hcond : IsAnnularDeterminantalLaw K (exteriorConditionalLaw μ R hpos).toMeasure) :
    let ν := (exteriorConditionalLaw μ R hpos).toMeasure
    MemLp Configuration.principalValue 2 ν ∧
      (∫ C, C.principalValue ^ 2 ∂ν) = (∫ x : ℝ, x ^ 2 * K (x, x)) -
        ∫ z, z.1 * z.2 * K z ^ 2 ∂(volume : Measure ℝ).prod volume ∧
      0 < ∫ C, C.principalValue ^ 2 ∂ν ∧ ¬ Configuration.principalValue =ᵐ[ν] 0 := by
  have hK₀ : ∀ᵐ x : ℝ ∂volume, 0 ≤ K (x, x) := hprojection.mono fun x hx =>
    hx.2 ▸ integral_nonneg (fun _ => sq_nonneg _)
  have hd := integrable_exteriorConditionalLaw_weighted_diagonal hs hR μ hμ hpos K hK hK₀
    (fun x hx => hsupport (x, x) (fun h => hx h.1)) hcond
  exact hcond.principalValue_secondMoment_positive_of_reflection hK hsym hprojection hnonzero hd R hsupport
    (ae_exteriorConditionalLaw_inside hs hR μ hμ hpos)
    (exteriorConditionalLaw_measurePreserving_reflect hs hR μ hμ hpos)
    (ae_exteriorConditionalLaw_cutoff_tendsto hs μ hμ hpos)

/-- The nonzero conditioned operator gives the exact nontriviality
needed for strictness in the proof of Lemma 2.14. -/
theorem principalValue_not_ae_zero_of_exterior_projection {s R : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (hR : 0 < R) (μ : ProbabilityMeasure Configuration)
    (hμ : IsHuaPickrellPointLaw s μ) (hpos : 0 < μ.toMeasure (Configuration.exteriorVoid R))
    (htrace : (∫⁻ x in {x : ℝ | R < |x|}, ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1)
    (P : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ)) (hP : P * P = P)
    (hPaction : ∀ f : Lp ℝ 2 (volume : Measure ℝ),
      P f =ᵐ[volume] fun x => ∫ y, huaPickrellKernel s x y * f y)
    (K : ℝ × ℝ → ℝ) (hK : Measurable K) (hsym : ∀ z, K z.swap = K z)
    (hprojection : ∀ᵐ x : ℝ ∂volume, Integrable (fun y => K (x, y) ^ 2) ∧
      (∫ y : ℝ, K (x, y) ^ 2) = K (x, x))
    (hsupport : ∀ z, ¬ (|z.1| < R ∧ |z.2| < R) → K z = 0)
    (hKaction : ∀ f : Lp ℝ 2 (volume : Measure ℝ),
      cutProjection P (huaPickrellInsideProjection R) f =ᵐ[volume] fun x => ∫ y, K (x, y) * f y)
    (hcond : IsAnnularDeterminantalLaw K (exteriorConditionalLaw μ R hpos).toMeasure) :
    ¬ Configuration.principalValue =ᵐ[μ.toMeasure] 0 := by
  have hQ : huaPickrellInsideProjection R * huaPickrellInsideProjection R =
      huaPickrellInsideProjection R := indicatorOnL2_mul_self _ _
  have hn := norm_huaPickrell_exteriorOperator_lt_one hs hR htrace P hPaction
  have hP₀ := huaPickrellKernelOperator_ne_zero hs P hPaction
  have hT := cutProjection_ne_zero P (huaPickrellInsideProjection R) hP hQ hn hP₀
  have hne := kernel_ne_ae_zero_of_operator_ne_zero K _ hT hKaction
  exact principalValue_ne_ae_zero_of_exteriorConditionalLaw
    (exteriorConditionalLaw_principalValue_secondMoment hs hR μ hμ hpos K hK hsym
      hprojection hsupport hne hcond).2.2.2

end
end JointMoments

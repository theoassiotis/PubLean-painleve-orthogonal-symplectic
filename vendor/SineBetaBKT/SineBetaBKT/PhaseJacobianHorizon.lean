module

public import SineBetaBKT.PhaseDirectionalVariation
public import SineBetaBKT.VariationalMomentEstimate

/-! Initial finite-horizon integrability for the concrete first variation.
The source's sharper uniform moments on the unit interval remain in
`PhaseJacobian` and `PhaseTiltVariationMoments`. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace SineBetaBKT.PhaseJacobian
open Set Filter MeasureTheory ProbabilityTheory
open LaguerreGeneral.Internal ExponentialIto SineBetaBKT.VariationalMomentEstimate
open scoped NNReal ENNReal Topology BigOperators ProbabilityTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B j t ω - B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω - B i s ω) (fun ω => B j t ω - B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap
        (fun ω => (B i t ω - B i s ω, B j t ω - B j s ω)) inferInstance) (ℱ s) P)
    (α : ℝ≥0 → Ω → ℝ) (ha : StronglyAdapted ℱ α)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => α t ω)) (a ell : ℝ)

local notation "J" => candidate B hB ℱ hBa hind α ha hc a ell
local notation "L" => tiltCandidate B hB ℱ hBa hind α ha hc a ell
local notation "M" => logMartingale B hB ℱ hBa hind α ha hc

private theorem logDrift_general_bound (t : ℝ≥0) (ω : Ω) :
    ‖logDrift a ell α t ω‖ ≤ |a| + |ell| + 1/2 := by
  have h₀ := norm_sub_le ((-a) * Real.cos (α t ω) - ell * Real.sin (α t ω)) (1 / 2 : ℝ)
  have h₁ := norm_sub_le ((-a) * Real.cos (α t ω)) (ell * Real.sin (α t ω))
  have h₂ : ‖-a * Real.cos (α t ω)‖ ≤ |a| := by
    rw [norm_mul, norm_neg, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h₃ : ‖ell * Real.sin (α t ω)‖ ≤ |ell| := by
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  dsimp only [logDrift]
  rw [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)] at h₀
  linarith only [h₀, h₁, h₂, h₃]

include hcross hjoint in
/-- Both squares of the Jacobian and its reciprocal admit one `L²` envelope
on any finite horizon. The compensating exponent at twice the rate gives
the required square integrability for Doob's inequality. -/
theorem exists_candidate_square_envelope (T : ℝ≥0) :
    ∃ S : Ω → ℝ, MemLp S 2 P ∧ (∀ ω, 1 ≤ S ω) ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → J (t : ℝ) ω ^ 2 ≤ S ω ∧ ((J (t : ℝ) ω)⁻¹) ^ 2 ≤ S ω := by
  let D : ℝ≥0 := ⟨|a| + |ell| + 1/2, by positivity⟩
  let E := fun c : ℝ => fun t : ℝ≥0 => fun ω => Real.exp (c * M t ω - c^2 * (t : ℝ) / 2)
  have hE c : Martingale (E c) ℱ P :=
    logMartingale_compensatedExponential B hB ℱ hBa hind hcross hjoint α ha hc c
  have hEc c : ∀ᵐ ω ∂P, Continuous (fun t => E c t ω) :=
    (logMartingale_continuous B hB ℱ hBa hind α ha hc).mono fun _ h =>
      Real.continuous_exp.comp ((h.const_mul c).sub ((NNReal.continuous_coe.const_mul (c^2)).div_const 2))
  have hE2 c t : MemLp (E c t) 2 P := by
    apply (memLp_two_iff_integrable_sq ((hE c).stronglyAdapted.stronglyMeasurable (i := t)).aestronglyMeasurable).2
    have he : (fun ω => E c t ω ^ 2) = fun ω => Real.exp (c^2 * (t : ℝ)) * E (2*c) t ω := by
      funext ω
      dsimp only [E]
      rw [pow_two, ← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    rw [he]
    exact ((hE (2*c)).integrable t).const_mul _
  obtain ⟨Spos, hSposm, hSpos0, hSposi, _, hSpos⟩ :=
    exists_continuous_martingale_maximum_L2 ℱ (E 2) (hE 2) (hE2 2) (hEc 2) T
  obtain ⟨Sneg, hSnegm, hSneg0, hSnegi, _, hSneg⟩ :=
    exists_continuous_martingale_maximum_L2 ℱ (E (-2)) (hE (-2)) (hE2 (-2)) (hEc (-2)) T
  let k := Real.exp ((2 * (D : ℝ) + 2) * (T : ℝ))
  let S : Ω → ℝ := fun ω => 1 + k * (Spos ω + Sneg ω)
  have hSp := (memLp_two_iff_integrable_sq hSposm.aestronglyMeasurable).2 hSposi
  have hSn := (memLp_two_iff_integrable_sq hSnegm.aestronglyMeasurable).2 hSnegi
  have hS : MemLp S 2 P := (memLp_const (1 : ℝ)).add ((hSp.add hSn).const_mul k)
  have hs (ω : Ω) : 1 ≤ S ω := le_add_of_nonneg_right
    (mul_nonneg (Real.exp_nonneg _) (add_nonneg (hSpos0 ω) (hSneg0 ω)))
  refine ⟨S, hS, hs, ?_⟩
  have hA := adaptedTimePrimitive_bound P (logDrift a ell α) (logDrift_continuous α hc a ell) D
    (Eventually.of_forall fun ω t => logDrift_general_bound α a ell t ω)
  filter_upwards [hA, hSpos, hSneg] with ω haω hplus hminus
  intro t ht
  let A := logVariation a ell α t ω
  have hAd : |A| ≤ (D : ℝ) * (t : ℝ) := haω t
  have htu : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast ht
  have hD : 0 ≤ (D : ℝ) := D.coe_nonneg
  have hpos : 0 ≤ k := Real.exp_nonneg _
  have hp : E 2 t ω ≤ Spos ω := (le_abs_self _).trans (hplus t ht)
  have hm : E (-2) t ω ≤ Sneg ω := (le_abs_self _).trans (hminus t ht)
  have hJE : J (t : ℝ) ω = Real.exp (A + M t ω) := by simp only [candidate, Real.toNNReal_coe, A]
  constructor
  · calc
      J (t : ℝ) ω ^ 2 = Real.exp (2*A + 2*(t : ℝ)) * E 2 t ω := by
        rw [hJE, pow_two, ← Real.exp_add]
        dsimp only [E]
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ k * Spos ω := mul_le_mul (Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_left htu (show 0 ≤ 2*(D : ℝ)+2 by positivity)
        nlinarith only [(le_abs_self A).trans hAd, h])) hp (Real.exp_nonneg _) hpos
      _ ≤ S ω := by
        dsimp only [S]
        rw [mul_add]
        linarith only [mul_nonneg hpos (hSneg0 ω)]
  · calc
      ((J (t : ℝ) ω)⁻¹) ^ 2 = Real.exp (-2*A + 2*(t : ℝ)) * E (-2) t ω := by
        rw [hJE, ← Real.exp_neg, pow_two, ← Real.exp_add]
        dsimp only [E]
        rw [← Real.exp_add]
        congr 1
        ring
      _ ≤ k * Sneg ω := mul_le_mul (Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_left htu (show 0 ≤ 2*(D : ℝ)+2 by positivity)
        nlinarith only [(neg_le_abs A).trans hAd, h])) hm (Real.exp_nonneg _) hpos
      _ ≤ S ω := by
        dsimp only [S]
        rw [mul_add]
        linarith only [mul_nonneg hpos (hSpos0 ω)]

include hcross hjoint in
/-- On each finite horizon the actual concrete directional variation has an
`L²` envelope. This supplies the preliminary integrability of the quotient
error before the uniform stability estimate is applied. -/
theorem exists_directionalCandidate_L2_envelope (p q : ℝ) (T : ℝ≥0) :
    ∃ S : Ω → ℝ, MemLp S 2 P ∧ ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T →
      ‖directionalCandidate B hB ℱ hBa hind α ha hc a ell p q t ω‖ ≤ S ω := by
  obtain ⟨S, hS, h1S, hbound⟩ := exists_candidate_square_envelope B hB ℱ hBa hind hcross hjoint α ha hc a ell T
  refine ⟨fun ω => (|p| + 2 * (T : ℝ) * |q|) * S ω, hS.const_mul _, ?_⟩
  filter_upwards [hbound, tiltCandidate_eq_integral B hB ℱ hBa hind α ha hc a ell] with ω hJ hL
  intro t ht
  let R := Real.sqrt (S ω)
  have hS0 : 0 ≤ S ω := (by norm_num : (0 : ℝ) ≤ 1).trans (h1S ω)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R^2 = S ω := Real.sq_sqrt hS0
  have hJ0 s : 0 < J (s : ℝ) ω := candidate_pos B hB ℱ hBa hind α ha hc a ell s ω
  have hJR s (hs : s ≤ T) : J (s : ℝ) ω ≤ R := by
    nlinarith only [(hJ s hs).1, hR2, hJ0 s, hR]
  have hJI s (hs : s ≤ T) : (J (s : ℝ) ω)⁻¹ ≤ R := by
    nlinarith only [(hJ s hs).2, hR2, inv_pos.mpr (hJ0 s), hR]
  have hRS : R ≤ S ω := by nlinarith only [hR, hR2, h1S ω]
  have hnorm : ‖L t ω‖ ≤ 2 * (T : ℝ) * S ω := by
    rw [hL t, norm_mul, Real.norm_of_nonneg (hJ0 t).le]
    have hi := norm_setIntegral_le_of_norm_le_const
      (f := fun r : ℝ => (Real.cos (α r.toNNReal ω) - 1) / J r ω)
      (s := Ioc 0 (t : ℝ)) (μ := volume) (C := 2*R)
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top) (fun r hr => by
        have hrt : r.toNNReal ≤ T := (Real.toNNReal_le_iff_le_coe.mpr hr.2).trans ht
        rw [show J r ω = J (r.toNNReal : ℝ) ω from
          congrArg (fun s => J s ω) (Real.coe_toNNReal r hr.1.le).symm, div_eq_mul_inv, norm_mul,
          Real.norm_of_nonneg (inv_nonneg.mpr (hJ0 r.toNNReal).le)]
        have hcos : ‖Real.cos (α r.toNNReal ω) - 1‖ ≤ 2 := by
          calc
            _ ≤ ‖Real.cos (α r.toNNReal ω)‖ + ‖(1 : ℝ)‖ := norm_sub_le _ _
            _ ≤ 2 := by rw [Real.norm_eq_abs, norm_one]; linarith [Real.abs_cos_le_one (α r.toNNReal ω)]
        exact mul_le_mul hcos (hJI r.toNNReal hrt) (inv_nonneg.mpr (hJ0 r.toNNReal).le) (by norm_num))
    rw [Real.volume_real_Ioc_of_le t.coe_nonneg, sub_zero] at hi
    calc
      _ ≤ R * ((2*R) * (t : ℝ)) := mul_le_mul (hJR t ht) hi (norm_nonneg _) hR
      _ = 2 * (t : ℝ) * S ω := by rw [← hR2]; ring
      _ ≤ 2 * (T : ℝ) * S ω := by gcongr
  rw [directionalCandidate]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Real.norm_eq_abs p, Real.norm_eq_abs q, Real.norm_of_nonneg (hJ0 t).le]
  nlinarith only [mul_le_mul_of_nonneg_left ((hJR t ht).trans hRS) (abs_nonneg p),
    mul_le_mul_of_nonneg_left hnorm (abs_nonneg q)]

end SineBetaBKT.PhaseJacobian

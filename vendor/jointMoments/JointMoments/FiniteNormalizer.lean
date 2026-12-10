module

public import JointMoments.FiniteIdentity
public import CauchyMoments.CauchyEnsembleNormalization

import CauchyMoments.GeneralizedCauchyRational
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Scalar Gamma evaluation of the chamber normalizer in Definition 2.1.

The Cauchy repository evaluates the actual normalizer on the positive range
and proves rationality of all scaled norms on the full range. The analytic
identity theorem then extends the evaluation to s > -1/2. -/

open CauchyMoments Filter Finset MeasureTheory
open scoped BigOperators ENNReal Topology

namespace JointMoments

@[expose] public noncomputable section

/-- Finite Gamma product reindexed to the Cauchy repository's printed one. -/
theorem huaPickrellNormalizer_eq_printed (N : ℕ) (s : ℝ) :
    huaPickrellNormalizer N s = printedCauchyEigenvalueNormalizer s N := by
  have hprod := Finset.prod_range_reflect (fun j : ℕ =>
    Real.Gamma (2 * s + ((j + 1 : ℕ) : ℝ)) * Real.Gamma ((j + 1 : ℕ) : ℝ) /
      Real.Gamma (s + ((j + 1 : ℕ) : ℝ)) ^ 2) N
  have heq (j : ℕ) (hj : j ∈ Finset.range N) :
      (((N - 1 - j + 1 : ℕ) : ℝ)) = (N : ℝ) - j := by
    have hjN := Finset.mem_range.mp hj
    have hnat : N - 1 - j + 1 + j = N := by omega
    exact eq_sub_of_add_eq (by exact_mod_cast hnat)
  unfold huaPickrellNormalizer printedCauchyEigenvalueNormalizer
  rw [finiteGammaProduct_eq, ← hprod]
  calc
    _ = (2 * Real.pi) ^ N * (2 : ℝ) ^ (-((N : ℝ) ^ 2) - 2 * s * (N : ℝ)) *
        ∏ j ∈ Finset.range N, (j.factorial : ℝ) * Real.Gamma (2 * s + (N : ℝ) - j) /
          Real.Gamma (s + (N : ℝ) - j) ^ 2 := by
      congr 1
      calc
        _ = ∏ j ∈ Finset.range N, ((N - 1 - j).factorial : ℝ) *
            Real.Gamma (2 * s + (N : ℝ) - j) / Real.Gamma (s + (N : ℝ) - j) ^ 2 := by
          apply Finset.prod_congr rfl
          intro j hj
          have hG : Real.Gamma (↑(N - 1 - j + 1) : ℝ) = ↑(N - 1 - j).factorial := by
            simpa only [Nat.cast_add, Nat.cast_one] using Real.Gamma_nat_eq_factorial (N - 1 - j)
          rw [hG, heq j hj,
            show 2 * s + ((N : ℝ) - j) = 2 * s + (N : ℝ) - j by ring,
            show s + ((N : ℝ) - j) = s + (N : ℝ) - j by ring]
          ring
        _ = _ := by
          simp_rw [div_eq_mul_inv, mul_assoc, Finset.prod_mul_distrib]
          rw [Finset.prod_range_reflect (fun j : ℕ => (j.factorial : ℝ))]
    _ = _ := by
      have hp : (2 : ℝ) ^ N * (2 : ℝ) ^ (-((N : ℝ) ^ 2) - 2 * s * (N : ℝ)) =
          (2 : ℝ) ^ (-(N : ℝ) * ((N : ℝ) + 2 * s - 1)) := by
        rw [← Real.rpow_natCast 2 N, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1
        ring
      rw [mul_pow, mul_comm ((2 : ℝ) ^ N), mul_assoc
        (Real.pi ^ N) ((2 : ℝ) ^ N), hp]

private theorem realGamma_analyticAt {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.Gamma x := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ Complex.Gamma {z : ℂ | 0 < z.re} := by
    intro z hz
    apply (Complex.differentiableAt_Gamma z _).differentiableWithinAt
    intro n h
    have hz' : 0 < z.re := hz
    rw [h, Complex.neg_re, Complex.natCast_re] at hz'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have han := hdiff.analyticOnNhd hopen (x : ℂ) (by simpa only [Set.mem_ofPred_eq, Complex.ofReal_re])
  have ha := (Complex.reCLM.analyticAt (Complex.Gamma (x : ℂ))).comp han.restrictScalars
  exact ha.comp (Complex.ofRealCLM.analyticAt x)

private theorem referenceNorm_eq_gamma (N : ℕ) (hN : 0 < N) (t : PositiveParameter) :
    generalizedCauchyReferenceNorm (t.val - 1 / 2) N (by linarith [t.property]) hN =
      Real.sqrt Real.pi * Real.Gamma (t.val - 1 / 2 + N - 1 / 2) /
        Real.Gamma (t.val - 1 / 2 + N) := by
  unfold generalizedCauchyReferenceNorm generalizedCauchyFiniteNorm
  exact pseudoJacobiNorm_zero _ _

/-- The full s > -1/2 evaluation from the positive-tilt evaluation and the
proved rational dependence of the finite norms. -/
theorem generalizedCauchyEigenvalueNormalizer_eq (N : ℕ) (s : ℝ)
    (hN : 0 < N) (hs : -(1 / 2 : ℝ) < s) :
    generalizedCauchyEigenvalueNormalizer s N (by linarith) =
      (N.factorial : ℝ) * huaPickrellNormalizer N s := by
  have hrat := RationalOnPositive.finset_prod (Finset.univ : Finset (Fin N))
    (fun j t => generalizedCauchyFiniteNorm (t.val - 1 / 2) N (by linarith [t.property]) j /
      generalizedCauchyReferenceNorm (t.val - 1 / 2) N (by linarith [t.property]) hN)
    (fun j _ => rationalOnPositive_generalizedCauchyNormRatio_inv N hN j)
  obtain ⟨p, q, hq, hrat⟩ := hrat
  let A := fun t : ℝ => t - 1 / 2 + (N : ℝ)
  let B := fun t : ℝ => Real.sqrt Real.pi * Real.Gamma (A t - 1 / 2) / Real.Gamma (A t)
  let F := fun t : ℝ => (p.eval t / q.eval t) * B t ^ N
  let G := fun t : ℝ => huaPickrellNormalizer N (t - 1 / 2)
  have hF (t : PositiveParameter) : F t.val =
      ∏ j : Fin N, generalizedCauchyFiniteNorm (t.val - 1 / 2) N (by linarith [t.property]) j := by
    change p.eval t.val / q.eval t.val * B t.val ^ N = _
    have hB : B t.val = generalizedCauchyReferenceNorm (t.val - 1 / 2) N
        (by linarith [t.property]) hN := (referenceNorm_eq_gamma N hN t).symm
    rw [← hrat t]
    dsimp only
    rw [Finset.prod_div_distrib, Finset.prod_const, hB,
      Finset.card_univ, Fintype.card_fin, div_mul_cancel₀ _]
    exact pow_ne_zero _ (generalizedCauchyReferenceNorm_pos _ _ _ _).ne'
  have hanF : AnalyticOnNhd ℝ F (Set.Ioi 0) := by
    intro t ht
    let u : PositiveParameter := ⟨t, ht⟩
    have hA₀ : 0 < A t - 1 / 2 := by
      have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
      dsimp [A]
      linarith [show 0 < t from ht]
    have hA₁ : 0 < A t := by linarith
    have hB : AnalyticAt ℝ B t := by
      apply AnalyticAt.div
      · have h : AnalyticAt ℝ (fun z => A z - 1 / 2) t := by unfold A; fun_prop
        exact analyticAt_const.mul (AnalyticAt.comp (f := fun z => A z - 1 / 2)
          (realGamma_analyticAt hA₀) h)
      · have h : AnalyticAt ℝ A t := by unfold A; fun_prop
        exact AnalyticAt.comp (f := A) (realGamma_analyticAt hA₁) h
      · exact (Real.Gamma_pos_of_pos hA₁).ne'
    unfold F
    have hp := AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) p t (Set.mem_univ t)
    have hq' := AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) q t (Set.mem_univ t)
    exact (hp.div hq' (hq u)).mul (hB.pow N)
  have hanG : AnalyticOnNhd ℝ G (Set.Ioi 0) := by
    intro t ht
    have ht' : 0 < t := ht
    simp only [G, huaPickrellNormalizer, finiteGammaProduct_eq]
    apply AnalyticAt.mul
    · apply analyticAt_const.mul
      simp only [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact analyticAt_rexp.comp (by fun_prop)
    · apply Finset.analyticAt_fun_prod
      intro j _
      have hj : (1 : ℝ) ≤ (↑(j + 1) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
      have hn : 0 < 2 * (t - 1 / 2) + (↑(j + 1) : ℝ) := by linarith
      have hd : 0 < t - 1 / 2 + (↑(j + 1) : ℝ) := by linarith
      have hnf : AnalyticAt ℝ (fun z : ℝ => 2 * (z - 1 / 2) + (↑(j + 1) : ℝ)) t := by fun_prop
      have hdf : AnalyticAt ℝ (fun z : ℝ => z - 1 / 2 + (↑(j + 1) : ℝ)) t := by fun_prop
      apply AnalyticAt.div
      · exact (AnalyticAt.comp (f := fun z : ℝ => 2 * (z - 1 / 2) + (↑(j + 1) : ℝ))
          (realGamma_analyticAt hn) hnf).mul analyticAt_const
      · exact (AnalyticAt.comp (f := fun z : ℝ => z - 1 / 2 + (↑(j + 1) : ℝ))
          (realGamma_analyticAt hd) hdf).pow 2
      · exact pow_ne_zero _ (Real.Gamma_pos_of_pos hd).ne'
  have hlarge : F =ᶠ[𝓝 (1 : ℝ)] G := by
    filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)] with t ht
    have hs' : 0 < t - 1 / 2 := sub_pos.mpr ht
    let u : PositiveParameter := ⟨t, by linarith [show (1 / 2 : ℝ) < t from ht]⟩
    rw [show F t = F u.val from rfl, hF u]
    change (∏ j : Fin N, generalizedCauchyFiniteNorm (t - 1 / 2) N _ j) =
      huaPickrellNormalizer N (t - 1 / 2)
    rw [huaPickrellNormalizer_eq_printed, ← prod_pseudoJacobiFiniteNorm_eq_printed _ _ hs']
    rfl
  let t : PositiveParameter := ⟨s + 1 / 2, by linarith⟩
  have ht : t.val - 1 / 2 = s := by dsimp [t]; ring
  have he := hanF.eqOn_of_preconnected_of_eventuallyEq hanG
    (convex_Ioi (0 : ℝ)).isPreconnected (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num) hlarge
    (show t.val ∈ Set.Ioi 0 from t.property)
  have hh := (hF t).symm.trans he
  simp only [G, ht] at hh
  rw [generalizedCauchyEigenvalueNormalizer, hh]

theorem generalizedCauchyEigenvalueDensity_eq {N : ℕ} (s : ℝ)
    (hs : -(1 / 2 : ℝ) < s) (x : Row N) :
    generalizedCauchyEigenvalueDensity s N (by linarith) x =
      huaPickrellWeight s x / generalizedCauchyEigenvalueNormalizer s N (by linarith) := by
  unfold generalizedCauchyEigenvalueDensity huaPickrellWeight
  congr 2
  apply Finset.prod_congr rfl
  intro j _
  unfold cauchyWeight
  rw [show -(s + (N : ℝ)) = -(N : ℝ) - s by ring]

/-- The raw joint density in the ordered and labelled measures underlying (11). -/
theorem integrable_huaPickrellWeight {N : ℕ} (s : ℝ) (hs : -(1 / 2 : ℝ) < s) :
    Integrable (huaPickrellWeight (N := N) s) := by
  have h : -1 / 2 < s := by linarith
  let Z := generalizedCauchyEigenvalueNormalizer s N h
  have hZ : 0 < Z := generalizedCauchyEigenvalueNormalizer_pos s N h
  have hi := (integrable_generalizedCauchyEigenvalueDensity s N h).mul_const Z
  convert hi using 1
  funext x
  rw [generalizedCauchyEigenvalueDensity_eq s hs]
  exact (div_mul_cancel₀ (huaPickrellWeight s x) hZ.ne').symm

theorem integral_huaPickrellWeight {N : ℕ} (s : ℝ) (hN : 0 < N) (hs : -(1 / 2 : ℝ) < s) :
    (∫ x : Row N, huaPickrellWeight s x) = (N.factorial : ℝ) * huaPickrellNormalizer N s := by
  have h : -1 / 2 < s := by linarith
  have he := integral_generalizedCauchyEigenvalueDensity s N h
  simp_rw [generalizedCauchyEigenvalueDensity_eq s hs, integral_div,
    generalizedCauchyEigenvalueNormalizer_eq N s hN hs] at he
  have hZ := huaPickrellNormalizer_pos N s hs
  exact (div_eq_one_iff_eq (mul_ne_zero (by positivity) hZ.ne')).mp he

theorem integral_huaPickrellWeight_descending {N : ℕ} (s : ℝ)
    (hN : 0 < N) (hs : -(1 / 2 : ℝ) < s) :
    (∫ x in descendingChamber N, huaPickrellWeight s x) = huaPickrellNormalizer N s := by
  have hzero (x : Row N) : traceWeightedDensity s 0 x = huaPickrellWeight s x := by
    simp [traceWeightedDensity]
  have hi : Integrable (traceWeightedDensity (N := N) s 0) := by
    rw [funext hzero]
    exact integrable_huaPickrellWeight (N := N) s hs
  have he := integral_traceWeightedDensity_eq_factorial_mul_descending s 0 hi
  simp only [hzero, integral_huaPickrellWeight s hN hs] at he
  exact (mul_left_cancel₀ (by positivity : (N.factorial : ℝ) ≠ 0) he).symm

/-- Definition 2.1 yields a probability measure on its full real domain. -/
theorem huaPickrellFiniteLaw : HuaPickrellFiniteLaw := by
  intro N s hN hs
  constructor
  rw [huaPickrell, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_div, integral_huaPickrellWeight_descending s hN hs,
      div_self (huaPickrellNormalizer_pos N s hs).ne', ENNReal.ofReal_one]
  · exact (integrable_huaPickrellWeight s hs).restrict.div_const _
  · exact Eventually.of_forall fun x =>
      div_nonneg (huaPickrellWeight_nonneg s x) (huaPickrellNormalizer_pos N s hs).le

/-- Set h = 0 in (11) and use the mass of the ordered density, as in
Lemma 2.6. The premise is just this specialization of the Haar transport. -/
theorem lemma2_6_at {N : ℕ} (s : ℝ) (hN : 0 < N) (hs : -(1 / 2 : ℝ) < s)
    (h₀ : jointMoment N s 0 =
      (2 : ℝ) ^ ((N : ℝ) ^ 2 + 2 * s * (N : ℝ) - 2 * 0) / (2 * Real.pi) ^ N *
        (∫ x in descendingChamber N, traceWeightedDensity s 0 x)) :
    huaPickrellNormalizer N s =
      (2 * Real.pi) ^ N * (2 : ℝ) ^ (-((N : ℝ) ^ 2) - 2 * s * (N : ℝ)) * jointMoment N s 0 := by
  let E : ℝ := (N : ℝ) ^ 2 + 2 * s * (N : ℝ)
  have he : -((N : ℝ) ^ 2) - 2 * s * (N : ℝ) = -E := by unfold E; ring
  have hzero : traceWeightedDensity (N := N) s 0 = huaPickrellWeight s := by
    funext x
    simp [traceWeightedDensity]
  rw [h₀, hzero, integral_huaPickrellWeight_descending s hN hs, he]
  simp only [mul_zero, sub_zero]
  change huaPickrellNormalizer N s =
    (2 * Real.pi) ^ N * (2 : ℝ) ^ (-E) * ((2 : ℝ) ^ E / (2 * Real.pi) ^ N * huaPickrellNormalizer N s)
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  field_simp

/-- The finite trace calculation in Proposition 2.7, using (11), (12)
and the ordered density. -/
theorem trace_identity_of_ordered_transport {N : ℕ} (s h : ℝ) (hs : -(1 / 2 : ℝ) < s)
    (h₁₁ : jointMoment N s h =
      (2 : ℝ) ^ ((N : ℝ) ^ 2 + 2 * s * (N : ℝ) - 2 * h) / (2 * Real.pi) ^ N *
        (∫ x in descendingChamber N, traceWeightedDensity s h x))
    (h₁₂ : huaPickrellNormalizer N s =
      (2 * Real.pi) ^ N * (2 : ℝ) ^ (-((N : ℝ) ^ 2) - 2 * s * (N : ℝ)) * jointMoment N s 0) :
    jointMoment N s h = jointMoment N s 0 * (2 : ℝ) ^ (-2 * h) * traceRpowMoment N s h := by
  let E : ℝ := (N : ℝ) ^ 2 + 2 * s * (N : ℝ)
  have he : -((N : ℝ) ^ 2) - 2 * s * (N : ℝ) = -E := by unfold E; ring
  have hZ := huaPickrellNormalizer_pos N s hs
  have hI := (div_eq_iff hZ.ne').mp (traceRpowMoment_eq_ordered_integral (N := N) s h hs).symm
  rw [h₁₁, hI, h₁₂, he]
  change (2 : ℝ) ^ (E - 2 * h) / (2 * Real.pi) ^ N *
      (traceRpowMoment N s h * ((2 * Real.pi) ^ N * (2 : ℝ) ^ (-E) * jointMoment N s 0)) = _
  calc
    _ = (2 : ℝ) ^ (E - 2 * h) * (2 : ℝ) ^ (-E) *
        (jointMoment N s 0 * traceRpowMoment N s h) := by
      field_simp
    _ = _ := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show E - 2 * h + -E = -2 * h by ring]
      ring

end

end JointMoments

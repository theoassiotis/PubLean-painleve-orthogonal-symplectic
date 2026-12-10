import DistinguishedPainleve.Section3BesselAnalytic
import Batteries.Tactic.OpenPrivate

/-! The real derivative limits and positive lower bounds in (98)–(99)
of arXiv:2009.04760v3. -/

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace DistinguishedPainleve

noncomputable section

open private iteratedDeriv_re_ofReal from DistinguishedPainleve.Section2Limit
open private integrable_exp_neg_mul_of_nonneg from DistinguishedPainleve.Section3BesselAnalytic
open private measurable_laguerreDensity from InverseWishart.ReciprocalDensity

/-- Equation (98). The holomorphic jets in Proposition 3.3 restrict to
the actual real Laplace transforms at every positive time. -/
theorem tendsto_iteratedDeriv_finiteBesselLaplace {ν : ℝ} (hν : -1 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ)
    (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ => iteratedDeriv k (finiteBesselLaplace (n + 1) ν) t) atTop
      (𝓝 (iteratedDeriv k (besselLaplace μ) t)) := by
  obtain ⟨G, hG, hF, hreal, hJets⟩ := proposition3_3 ν hν μ hμ
  have htC : (t : ℂ) ∈ rightHalfPlane := by simpa [rightHalfPlane] using ht
  have hre {A : ℂ → ℂ} {f : ℝ → ℝ} (hA : AnalyticOnNhd ℂ A rightHalfPlane)
      (hEq : ∀ u : ℝ, 0 < u → A (u : ℂ) = (f u : ℂ)) :
      (iteratedDeriv k A (t : ℂ)).re = iteratedDeriv k f t := by
    rw [← iteratedDeriv_re_ofReal isOpen_rightHalfPlane hA k htC]
    apply Filter.EventuallyEq.iteratedDeriv_eq k
    filter_upwards [Ioi_mem_nhds ht] with u hu
    rw [hEq u hu, Complex.ofReal_re]
  have h := (Complex.continuous_re.tendsto (iteratedDeriv k G (t : ℂ))).comp (hJets t htC k)
  have hG' := hre hG (fun u hu => (hreal u hu.le).1)
  have hF' (n : ℕ) := hre (hF n) (fun u hu => (hreal u hu.le).2 n)
  simpa only [Function.comp_def, hG', hF'] using h

private theorem real_measure_mul_exp_le_integral {E : Type*} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {X : E → ℝ}
    (hX : Measurable X) (hX₀ : ∀ᵐ x ∂μ, 0 ≤ X x) (M : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | X x < M} * Real.exp (-M * t) ≤ ∫ x, Real.exp (-t * X x) ∂μ := by
  let S := {x | X x < M}
  have hS : MeasurableSet S := measurableSet_lt hX measurable_const
  have hI := integrable_exp_neg_mul_of_nonneg hX hX₀ ht
  calc
    _ = ∫ _ in S, Real.exp (-M * t) ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in S, Real.exp (-t * X x) ∂μ := by
      apply integral_mono_ae (integrable_const _) hI.integrableOn
      filter_upwards [ae_restrict_mem hS] with x hx
      apply Real.exp_le_exp.mpr
      have hx' : X x < M := hx
      rw [mul_comm (-M) t]
      linarith [mul_le_mul_of_nonneg_left hx'.le ht]
    _ ≤ _ := setIntegral_le_integral hI (ae_of_all _ fun _ => Real.exp_nonneg _)

/-- The limiting lower bound in (99). Choosing an integer cutoff with
positive probability uses no moment hypothesis on the inverse point sum. -/
theorem besselLaplace_lower_exp (μ : ProbabilityMeasure InverseWishart.Omega) :
    ∃ m M : ℝ, 0 < m ∧ 0 < M ∧
      ∀ t : ℝ, 0 ≤ t → m * Real.exp (-M * t) ≤ besselLaplace μ t := by
  let X (ω : InverseWishart.Omega) := 4 * besselPointSum ω
  let S (n : ℕ) := {ω | X ω < (n : ℝ) + 1}
  have hX : Measurable X := measurable_besselPointSum.const_mul _
  have hX₀ : ∀ᵐ ω ∂μ.toMeasure, 0 ≤ X ω :=
    ae_of_all _ fun ω => mul_nonneg (by norm_num) (besselPointSum_nonneg ω)
  have hCover : (⋃ n, S n) = univ := by
    ext ω
    simp only [mem_iUnion, S, mem_ofPred_eq, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_gt (X ω)
    exact ⟨n, hn.trans (lt_add_one _)⟩
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (μ := μ.toMeasure) (s := S) (by rw [hCover, measure_univ]; exact one_ne_zero)
  refine ⟨μ.toMeasure.real (S n), (n : ℝ) + 1,
    ENNReal.toReal_pos hn.ne' (measure_ne_top _ _), by positivity, fun t ht => ?_⟩
  have h := real_measure_mul_exp_le_integral hX hX₀ ((n : ℝ) + 1) ht
  refine h.trans_eq ?_
  apply integral_congr_ae
  exact ae_of_all _ fun ω => by
    change Real.exp (-t * X ω) = Real.exp (-4 * t * besselPointSum ω)
    unfold X
    congr 1
    ring

private def strictLaguerreAboveOne (N : ℕ) : Set (Fin N → ℝ) :=
  {x | (∀ i, 1 < x i) ∧ ∀ i j, i < j → x j < x i}

private theorem isOpen_strictLaguerreAboveOne (N : ℕ) :
    IsOpen (strictLaguerreAboveOne N) := by
  have he : strictLaguerreAboveOne N =
      (⋂ i : Fin N, {x : Fin N → ℝ | 1 < x i}) ∩
        (⋂ i : Fin N, ⋂ j : Fin N, {x : Fin N → ℝ | i < j → x j < x i}) := by
    ext x
    simp [strictLaguerreAboveOne]
  rw [he]
  apply IsOpen.inter
  · exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  · refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    by_cases hij : i < j
    · simpa only [hij, true_implies] using isOpen_lt (continuous_apply j) (continuous_apply i)
    · simp [hij]

private theorem nonempty_strictLaguerreAboveOne (N : ℕ) :
    (strictLaguerreAboveOne N).Nonempty := by
  let x (i : Fin N) : ℝ := (N : ℝ) + 2 - (i.val : ℝ)
  refine ⟨x, ?_⟩
  change (∀ i, 1 < x i) ∧ ∀ i j, i < j → x j < x i
  constructor
  · intro i
    have hi : (i.val : ℝ) < N := by exact_mod_cast i.isLt
    dsimp [x]
    linarith
  · intro i j hij
    have hij' : (i.val : ℝ) < j.val := by exact_mod_cast hij
    dsimp [x]
    linarith

private theorem strictLaguerreAboveOne_subset_chamber (N : ℕ) :
    strictLaguerreAboveOne N ⊆ InverseWishart.positiveChamber N := by
  intro x hx
  refine ⟨?_, fun i => zero_lt_one.trans (hx.1 i)⟩
  intro i j hij
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  · exact (hx.2 i j hij).le

private theorem laguerreDensity_pos_on_strictAboveOne (ν : ℝ) (N : ℕ)
    {x : Fin N → ℝ} (hx : x ∈ strictLaguerreAboveOne N) :
    0 < InverseWishart.vandermonde x ^ 2 * ∏ i, InverseWishart.laguerreWeight ν (x i) := by
  have hv : InverseWishart.vandermonde x ≠ 0 := by
    unfold InverseWishart.vandermonde
    apply Finset.prod_ne_zero_iff.mpr
    intro ⟨i, j⟩ hij
    have h : i < j := by simpa [InverseWishart.indexPairs] using hij
    exact sub_ne_zero.mpr (hx.2 i j h).ne'
  refine mul_pos (sq_pos_of_ne_zero hv) (Finset.prod_pos fun i _ => ?_)
  exact InverseWishart.laguerreWeight_pos ν ⟨x i, zero_lt_one.trans (hx.1 i)⟩

private theorem measure_strictLaguerreAboveOne_pos (ν : ℝ) (hν : -1 < ν) {N : ℕ} (hN : 0 < N) :
    0 < InverseWishart.laguerreEigenvalueLaw ν N (strictLaguerreAboveOne N) := by
  let C := InverseWishart.positiveChamber N
  let U := strictLaguerreAboveOne N
  let w (x : Fin N → ℝ) := ENNReal.ofReal
    (InverseWishart.vandermonde x ^ 2 * ∏ i, InverseWishart.laguerreWeight ν (x i))
  let raw := ((volume : Measure (Fin N → ℝ)).restrict C).withDensity w
  have hw : Measurable w := measurable_laguerreDensity ν N
  have hU : IsOpen U := isOpen_strictLaguerreAboveOne N
  have hUC : U ⊆ C := strictLaguerreAboveOne_subset_chamber N
  have hUV : 0 < volume U := hU.measure_pos volume (nonempty_strictLaguerreAboveOne N)
  have hUw : {x | w x ≠ 0} ∩ U = U := by
    apply inter_eq_right.mpr
    intro x hx
    exact (ENNReal.ofReal_pos.mpr (laguerreDensity_pos_on_strictAboveOne ν N hx)).ne'
  have hRaw : 0 < raw U := by
    apply pos_iff_ne_zero.mpr
    intro h
    have h' := (withDensity_apply_eq_zero hw).mp h
    rw [hUw, Measure.restrict_apply hU.measurableSet, inter_eq_left.mpr hUC] at h'
    exact hUV.ne' h'
  let _ : IsProbabilityMeasure (InverseWishart.normalize raw) :=
    isProbabilityMeasure_laguerreEigenvalueLaw ν hν hN
  have hm : raw univ ≠ ∞ := by
    intro he
    have huniv : InverseWishart.normalize raw univ = 1 := measure_univ
    simp [InverseWishart.normalize, he] at huniv
  change 0 < InverseWishart.normalize raw U
  rw [InverseWishart.normalize, Measure.smul_apply]
  exact ENNReal.mul_pos (ENNReal.inv_pos.mpr hm).ne' hRaw.ne'

private theorem strictLaguerreAboveOne_subset_inverseMean_lt_one {N : ℕ} (hN : 0 < N) :
    strictLaguerreAboveOne N ⊆ {x | finiteLaguerreInverseMean x < 1} := by
  intro x hx
  have hn : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hterm (i : Fin N) : 1 / ((N : ℝ) * x i) < 1 / (N : ℝ) := by
    apply div_lt_div_of_pos_left zero_lt_one hn
    exact lt_mul_of_one_lt_right hn (hx.1 i)
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have h := Finset.sum_lt_sum_of_nonempty hne (fun i _ => hterm i)
  change (∑ i : Fin N, 1 / ((N : ℝ) * x i)) < 1
  simpa [nsmul_eq_mul, hn.ne'] using h

/-- The finite inverse mean is below one with positive probability.
The Laguerre density is strictly positive on the indicated nonempty
open subset of the descending chamber. -/
theorem finiteLaguerreInverseMean_measure_lt_one_pos (ν : ℝ) (hν : -1 < ν) {N : ℕ}
    (hN : 0 < N) :
    0 < InverseWishart.laguerreEigenvalueLaw ν N {x | finiteLaguerreInverseMean x < 1} :=
  (measure_strictLaguerreAboveOne_pos ν hν hN).trans_le
    (measure_mono (strictLaguerreAboveOne_subset_inverseMean_lt_one hN))

/-- The finite lower bound in (99), with an explicitly positive
probability below the cutoff one. -/
theorem finiteBesselLaplace_lower_exp (ν : ℝ) (hν : -1 < ν) {N : ℕ} (hN : 0 < N) :
    ∃ m : ℝ, 0 < m ∧ ∀ t : ℝ, 0 ≤ t → m * Real.exp (-t) ≤ finiteBesselLaplace N ν t := by
  let μ := InverseWishart.laguerreEigenvalueLaw ν N
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_laguerreEigenvalueLaw ν hν hN
  have hp := finiteLaguerreInverseMean_measure_lt_one_pos ν hν hN
  refine ⟨μ.real {x | finiteLaguerreInverseMean x < 1},
    ENNReal.toReal_pos hp.ne' (measure_ne_top μ _), fun t ht => ?_⟩
  simpa only [neg_one_mul, finiteBesselLaplace] using
    real_measure_mul_exp_le_integral (measurable_finiteLaguerreInverseMean N)
      (ae_finiteLaguerreInverseMean_nonneg ν N) 1 ht

end

end DistinguishedPainleve

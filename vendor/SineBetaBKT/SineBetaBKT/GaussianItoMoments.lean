module

public import MatrixBougerol.CanonicalItoLeftSum
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration

/-! Exponential moments of the canonical Itô integral, by adapted finite
Gaussian sums followed by Fatou along left-sum convergence. -/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace SineBetaBKT.ExponentialIto

open Set Filter MeasureTheory ProbabilityTheory LaguerreGeneral.Internal
open scoped NNReal ENNReal ProbabilityTheory BigOperators Topology

/-- The centered Gaussian one-step exponential factor has expectation one. -/
lemma gaussian_exponential_integral (v : ℝ≥0) (r : ℝ) :
    Integrable (fun z : ℝ => Real.exp (r * z - r ^ 2 * (v : ℝ) / 2)) (gaussianReal 0 v) ∧
      (∫ z : ℝ, Real.exp (r * z - r ^ 2 * (v : ℝ) / 2) ∂gaussianReal 0 v) = 1 := by
  have he : (fun z : ℝ => Real.exp (r * z - r ^ 2 * (v : ℝ) / 2)) =
      fun z => Real.exp (-(r ^ 2 * (v : ℝ) / 2)) * Real.exp (r * z) := by
    funext z
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he]
  refine ⟨(integrable_exp_mul_gaussianReal r).const_mul _, ?_⟩
  rw [integral_const_mul]
  change Real.exp (-(r ^ 2 * (v : ℝ) / 2)) * mgf id (gaussianReal 0 v) r = 1
  rw [mgf_id_gaussianReal]
  simp only [zero_mul, zero_add]
  rw [← Real.exp_add]
  rw [show -(r ^ 2 * (v : ℝ) / 2) + (v : ℝ) * r ^ 2 / 2 = 0 by ring, Real.exp_zero]

/-- A random past coefficient needs no Gaussian MGF hypothesis: independence
of the Gaussian increment from the pair (past weight, coefficient) gives the
exact weighted exponential-factor expectation. This is the finite-step
constructor used before passage to canonical stochastic integrals. -/
theorem independent_gaussian_exponential_step
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (Y : Ω → ℝ × ℝ) (Z : Ω → ℝ) (hY : Measurable Y)
    (v : ℝ≥0) (hZ : HasLaw Z (gaussianReal 0 v) P)
    (hIndep : IndepFun Y Z P)
    (hW : Integrable (fun ω => (Y ω).1) P) (c : ℝ) :
    Integrable (fun ω => (Y ω).1 * Real.exp
      ((c * (Y ω).2) * Z ω - (c * (Y ω).2) ^ 2 * (v : ℝ) / 2)) P ∧
      (∫ ω, (Y ω).1 * Real.exp
        ((c * (Y ω).2) * Z ω - (c * (Y ω).2) ^ 2 * (v : ℝ) / 2) ∂P) =
      ∫ ω, (Y ω).1 ∂P := by
  let F : (ℝ × ℝ) × ℝ → ℝ := fun z => z.1.1 * Real.exp
    ((c * z.1.2) * z.2 - (c * z.1.2) ^ 2 * (v : ℝ) / 2)
  have hFm : StronglyMeasurable F := (by fun_prop : Continuous F).stronglyMeasurable
  have hmap : P.map (fun ω => (Y ω, Z ω)) = (P.map Y).prod (gaussianReal 0 v) := by
    rw [hIndep.map_prod_eq_prod_map_map hY.aemeasurable hZ.aemeasurable, hZ.map_eq]
  have hsection (y : ℝ × ℝ) : Integrable (fun z => F (y, z)) (gaussianReal 0 v) :=
    (gaussian_exponential_integral v (c * y.2)).1.const_mul y.1
  have hnorm (y : ℝ × ℝ) : (∫ z, ‖F (y, z)‖ ∂gaussianReal 0 v) = ‖y.1‖ := by
    have he : (fun z => ‖F (y, z)‖) = fun z => ‖y.1‖ *
        Real.exp ((c * y.2) * z - (c * y.2) ^ 2 * (v : ℝ) / 2) := by
      funext z
      simp only [F, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    rw [he, integral_const_mul, (gaussian_exponential_integral v (c * y.2)).2, mul_one]
  have hWmap : Integrable (fun y : ℝ × ℝ => y.1) (P.map Y) :=
    (integrable_map_measure (by fun_prop) hY.aemeasurable).mpr hW
  have hFp : Integrable F ((P.map Y).prod (gaussianReal 0 v)) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    exact ⟨Eventually.of_forall hsection, by simpa only [hnorm] using hWmap.norm⟩
  have hFmap : Integrable F (P.map (fun ω => (Y ω, Z ω))) := by rw [hmap]; exact hFp
  have hFi : Integrable (fun ω => F (Y ω, Z ω)) P :=
    (integrable_map_measure hFm.aestronglyMeasurable (hY.aemeasurable.prodMk hZ.aemeasurable)).mp hFmap
  refine ⟨hFi, ?_⟩
  change (∫ ω, F (Y ω, Z ω) ∂P) = _
  rw [← integral_map (hY.aemeasurable.prodMk hZ.aemeasurable) hFm.aestronglyMeasurable,
    hmap, integral_prod _ hFp]
  have he : (fun y : ℝ × ℝ => ∫ z, F (y, z) ∂gaussianReal 0 v) = fun y => y.1 := by
    funext y
    change (∫ z, y.1 * Real.exp ((c * y.2) * z - (c * y.2) ^ 2 * (v : ℝ) / 2)
      ∂gaussianReal 0 v) = y.1
    rw [integral_const_mul, (gaussian_exponential_integral v (c * y.2)).2, mul_one]
  rw [he, integral_map hY.aemeasurable (by fun_prop)]

/-- Literal finite compensated Gaussian sum. -/
noncomputable def gaussianSumExponent {Ω : Type*}
    (K Z : ℕ → Ω → ℝ) (v : ℕ → ℝ≥0) (c : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.range n, (c * K j ω * Z j ω - (c * K j ω) ^ 2 * (v j : ℝ) / 2)

lemma gaussianSumExponent_adapted
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℕ mΩ) (K Z : ℕ → Ω → ℝ) (v : ℕ → ℝ≥0) (c : ℝ)
    (hK : StronglyAdapted ℱ K)
    (hZ : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Z j)) :
    StronglyAdapted ℱ (gaussianSumExponent K Z v c) := by
  intro n
  unfold gaussianSumExponent
  apply Finset.stronglyMeasurable_fun_sum
  intro j hj
  have hjn : j < n := Finset.mem_range.mp hj
  have hk := (hK j).mono (ℱ.mono hjn.le)
  have hz := (hZ j).mono (ℱ.mono (Nat.succ_le_iff.mpr hjn))
  convert ((hk.const_mul c).mul hz).sub (((hk.const_mul c).pow 2).mul_const ((v j : ℝ) / 2)) using 1
  funext ω
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
  ring

/-- Actual Gaussian increments independent of the stated past filtration
produce expectation-one finite exponential sums, without coefficient bounds. -/
theorem gaussianSumExponent_integral
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (K Z : ℕ → Ω → ℝ) (v : ℕ → ℝ≥0)
    (hK : StronglyAdapted ℱ K)
    (hZa : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Z j))
    (hZ : ∀ j, HasLaw (Z j) (gaussianReal 0 (v j)) P)
    (hind : ∀ j, Indep (MeasurableSpace.comap (Z j) inferInstance) (ℱ j) P)
    (c : ℝ) (n : ℕ) :
    Integrable (fun ω => Real.exp (gaussianSumExponent K Z v c n ω)) P ∧
      (∫ ω, Real.exp (gaussianSumExponent K Z v c n ω) ∂P) = 1 := by
  have hEa := gaussianSumExponent_adapted ℱ K Z v c hK hZa
  induction n with
  | zero => simp [gaussianSumExponent]
  | succ n ih =>
    let Y : Ω → ℝ × ℝ := fun ω => (Real.exp (gaussianSumExponent K Z v c n ω), K n ω)
    have hYf : StronglyMeasurable[ℱ n] Y :=
      (Real.continuous_exp.comp_stronglyMeasurable (hEa n)).prodMk (hK n)
    have hi : IndepFun Y (Z n) P :=
      (indep_of_indep_of_le_right (hind n) hYf.measurable.comap_le).symm
    have hs := independent_gaussian_exponential_step Y (Z n)
      ((hYf.mono (ℱ.le n)).measurable) (v n) (hZ n) hi ih.1 c
    have he : (fun ω => (Y ω).1 * Real.exp
        ((c * (Y ω).2) * Z n ω - (c * (Y ω).2) ^ 2 * (v n : ℝ) / 2)) =
        fun ω => Real.exp (gaussianSumExponent K Z v c (n + 1) ω) := by
      funext ω
      rw [← Real.exp_add]
      simp only [gaussianSumExponent, Finset.sum_range_succ, Y]
    exact ⟨he ▸ hs.1, (he ▸ hs.2).trans ih.2⟩

/-- Gaussian finite adapted sums have the usual exponential moment bound
under a deterministic bound on their predictable quadratic energy. -/
theorem gaussianSum_exponential_moment
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ mΩ) (K Z : ℕ → Ω → ℝ) (v : ℕ → ℝ≥0)
    (hK : StronglyAdapted ℱ K)
    (hZa : ∀ j, StronglyMeasurable[ℱ (j + 1)] (Z j))
    (hZ : ∀ j, HasLaw (Z j) (gaussianReal 0 (v j)) P)
    (hind : ∀ j, Indep (MeasurableSpace.comap (Z j) inferInstance) (ℱ j) P)
    (c : ℝ) (n : ℕ) (V : ℝ)
    (hV : ∀ᵐ ω ∂P, (∑ j ∈ Finset.range n, K j ω ^ 2 * (v j : ℝ)) ≤ V) :
    Integrable (fun ω => Real.exp (c * ∑ j ∈ Finset.range n, K j ω * Z j ω)) P ∧
      (∫ ω, Real.exp (c * ∑ j ∈ Finset.range n, K j ω * Z j ω) ∂P) ≤
        Real.exp (c ^ 2 * V / 2) := by
  have hcomp := gaussianSumExponent_integral ℱ K Z v hK hZa hZ hind c n
  have hid ω : c * (∑ j ∈ Finset.range n, K j ω * Z j ω) =
      gaussianSumExponent K Z v c n ω + c ^ 2 / 2 *
        (∑ j ∈ Finset.range n, K j ω ^ 2 * (v j : ℝ)) := by
    simp only [gaussianSumExponent, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hdom : ∀ᵐ ω ∂P, Real.exp (c * ∑ j ∈ Finset.range n, K j ω * Z j ω) ≤
      Real.exp (c ^ 2 * V / 2) * Real.exp (gaussianSumExponent K Z v c n ω) := by
    filter_upwards [hV] with ω hv
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    rw [hid]
    nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg c)]
  have hm : AEStronglyMeasurable
      (fun ω => Real.exp (c * ∑ j ∈ Finset.range n, K j ω * Z j ω)) P := by
    apply StronglyMeasurable.aestronglyMeasurable
    apply Real.continuous_exp.comp_stronglyMeasurable
    apply StronglyMeasurable.const_mul
    apply Finset.stronglyMeasurable_fun_sum
    intro j _
    exact ((hK j).mono (ℱ.le j)).mul ((hZa j).mono (ℱ.le (j + 1)))
  have hi := (hcomp.1.const_mul (Real.exp (c ^ 2 * V / 2))).mono' hm
    (hdom.mono fun ω h => by simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using h)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ ω, Real.exp (c ^ 2 * V / 2) * Real.exp (gaussianSumExponent K Z v c n ω) ∂P :=
      integral_mono_ae hi (hcomp.1.const_mul _) hdom
    _ = Real.exp (c ^ 2 * V / 2) := by rw [integral_const_mul, hcomp.2, mul_one]

/-- Fatou passage of a uniform exponential moment bound along convergence
in measure. In particular this applies to actual canonical Itô left sums. -/
theorem exponential_moment_of_tendstoInMeasure
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (F : ℕ → Ω → ℝ) (f : Ω → ℝ)
    (hconv : TendstoInMeasure P F atTop f)
    (c B : ℝ) (hB : 0 ≤ B)
    (hInt : ∀ n, Integrable (fun ω => Real.exp (c * F n ω)) P)
    (hBound : ∀ n, (∫ ω, Real.exp (c * F n ω) ∂P) ≤ B) :
    Integrable (fun ω => Real.exp (c * f ω)) P ∧
      (∫ ω, Real.exp (c * f ω) ∂P) ≤ B := by
  obtain ⟨ns, hns, hlim⟩ := hconv.exists_seq_tendsto_ae
  have he : ∀ᵐ ω ∂P, Tendsto (fun n => Real.exp (c * F (ns n) ω)) atTop
      (nhds (Real.exp (c * f ω))) := hlim.mono fun _ h => Real.continuous_exp.continuousAt.tendsto.comp (h.const_mul c)
  have hm : AEStronglyMeasurable (fun ω => Real.exp (c * f ω)) P :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hInt (ns n)).aestronglyMeasurable) he
  have hnorm n : eLpNorm (fun ω => Real.exp (c * F n ω)) 1 P =
      ENNReal.ofReal (∫ ω, Real.exp (c * F n ω) ∂P) := by
    rw [eLpNorm_one_eq_lintegral_enorm (hInt n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_enorm (hInt n)]
    simp only [Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hLp : eLpNorm (fun ω => Real.exp (c * f ω)) 1 P ≤ ENNReal.ofReal B :=
    Lp.eLpNorm_le_of_ae_tendsto
      (Eventually.of_forall fun n => (hnorm (ns n)).trans_le (ENNReal.ofReal_le_ofReal (hBound (ns n))))
      (fun n => (hInt (ns n)).aestronglyMeasurable) hm he
  have hi : Integrable (fun ω => Real.exp (c * f ω)) P :=
    memLp_one_iff_integrable.mp (lt_of_le_of_lt hLp ENNReal.ofReal_lt_top)
  refine ⟨hi, ?_⟩
  rw [eLpNorm_one_eq_lintegral_enorm hm,
    ← ofReal_integral_norm_eq_lintegral_enorm hi] at hLp
  simp only [Real.norm_of_nonneg (Real.exp_nonneg _)] at hLp
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLp
  simpa only [ENNReal.toReal_ofReal hB,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => Real.exp_nonneg _)] using h

/-- Exponential moments of actual canonical bounded continuous Itô integrals,
proved from finite Gaussian left sums and Fatou; no stopping is required. -/
theorem continuousLocalIto_exponential_moment
    {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (C : ℝ≥0) (hK : ∀ᵐ ω ∂P, ∀ t, ‖K t ω‖ ≤ (C : ℝ))
    (c : ℝ) (T : ℝ≥0) :
    Integrable (fun ω => Real.exp
      (c * continuousLocalIto hB ℱ hBa hind K hKa hKc T ω)) P ∧
      (∫ ω, Real.exp (c * continuousLocalIto hB ℱ hBa hind K hKa hKc T ω) ∂P) ≤
        Real.exp (c ^ 2 * (C : ℝ) ^ 2 * (T : ℝ) / 2) := by
  classical
  have hfinite (m : ℕ) : Integrable
      (fun ω => Real.exp (c * MatrixBougerol.InitiallyKnownItoReversal.randomLeftSum B K T m ω)) P ∧
      (∫ ω, Real.exp (c * MatrixBougerol.InitiallyKnownItoReversal.randomLeftSum B K T m ω) ∂P) ≤
        Real.exp (c ^ 2 * (C : ℝ) ^ 2 * (T : ℝ) / 2) := by
    let t := uniformItoTime T m
    let Z : ℕ → Ω → ℝ := fun j ω => B (t (j + 1)) ω - B (t j) ω
    let H : ℕ → Ω → ℝ := fun j => K (t j)
    let v : ℕ → ℝ≥0 := fun _ => T / (m + 1)
    have ht : Monotone t := uniformItoTime_mono T m
    let 𝒢 := sampledFiltration ℱ t ht
    have hHa : StronglyAdapted 𝒢 H := fun j => hKa (t j)
    have hZa j : StronglyMeasurable[𝒢 (j + 1)] (Z j) :=
      (hBa (t (j + 1))).sub ((hBa (t j)).mono (ℱ.mono (ht (Nat.le_succ j))))
    have hv j : nndist ((t (j + 1) : ℝ≥0) : ℝ) ((t j : ℝ≥0) : ℝ) = v j := by
      apply NNReal.coe_injective
      simp only [coe_nndist, Real.dist_eq, v, NNReal.coe_div, NNReal.coe_add,
        NNReal.coe_natCast, NNReal.coe_one]
      have he : (t (j + 1) : ℝ) - (t j : ℝ) = (T : ℝ) / ((m : ℝ) + 1) := by
        rw [uniformItoTime_next]
        ring
      rw [he, abs_of_nonneg (by positivity)]
    have hZlaw j : HasLaw (Z j) (gaussianReal 0 (v j)) P := by
      have h := hB.toIsPreBrownianReal.hasLaw_sub (t (j + 1)) (t j)
      change HasLaw (fun ω => B (t (j + 1)) ω - B (t j) ω)
        (gaussianReal 0 (nndist (t (j + 1) : ℝ) (t j : ℝ))) P at h
      rw [hv j] at h
      exact h
    have hZi j : Indep (MeasurableSpace.comap (Z j) inferInstance) (𝒢 j) P :=
      hind (t j) (t (j + 1)) (ht (Nat.le_succ j))
    have hV : ∀ᵐ ω ∂P, (∑ j ∈ Finset.range (m + 1), H j ω ^ 2 * (v j : ℝ)) ≤
        (C : ℝ) ^ 2 * (T : ℝ) := by
      filter_upwards [hK] with ω hk
      calc
        _ ≤ ∑ _j ∈ Finset.range (m + 1), (C : ℝ) ^ 2 * ((T / (m + 1) : ℝ≥0) : ℝ) := by
          apply Finset.sum_le_sum
          intro j _
          apply mul_le_mul_of_nonneg_right _ (NNReal.coe_nonneg _)
          have hab : |K (t j) ω| ≤ (C : ℝ) := hk (t j)
          change K (t j) ω ^ 2 ≤ (C : ℝ) ^ 2
          nlinarith [sq_abs (K (t j) ω), abs_nonneg (K (t j) ω), C.coe_nonneg]
        _ = (C : ℝ) ^ 2 * (T : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
            NNReal.coe_div, NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one]
          field_simp
    have h := gaussianSum_exponential_moment 𝒢 H Z v hHa hZa hZlaw hZi c (m + 1)
      ((C : ℝ) ^ 2 * (T : ℝ)) hV
    simpa only [MatrixBougerol.InitiallyKnownItoReversal.randomLeftSum, simpleItoSum, H, Z,
      mul_assoc] using h
  apply exponential_moment_of_tendstoInMeasure _ _
    (MatrixBougerol.CanonicalItoLeftSum.continuousLocalIto_leftSum_tendstoInMeasure
      hB ℱ hBa hind K hKa hKc T) c _ (Real.exp_nonneg _)
    (fun n => (hfinite n).1) (fun n => (hfinite n).2)

lemma exp_add_le_average (c u v : ℝ) :
    Real.exp (c * (u + v)) ≤ (Real.exp (2 * c * u) + Real.exp (2 * c * v)) / 2 := by
  have h := sq_nonneg (Real.exp (c * u) - Real.exp (c * v))
  have hu : Real.exp (c * u) ^ 2 = Real.exp (2 * c * u) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hv : Real.exp (c * v) ^ 2 = Real.exp (2 * c * v) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have huv : Real.exp (c * u) * Real.exp (c * v) = Real.exp (c * (u + v)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  nlinarith [hu, hv, huv]

/-- No independence is needed to control the exponential moment of two
stochastic integrals by their separate doubled moments. -/
theorem exponential_moment_add
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (f g : Ω → ℝ) (hf : AEStronglyMeasurable f P) (hg : AEStronglyMeasurable g P)
    (c A B : ℝ)
    (hfi : Integrable (fun ω => Real.exp (2 * c * f ω)) P)
    (hgi : Integrable (fun ω => Real.exp (2 * c * g ω)) P)
    (hfB : (∫ ω, Real.exp (2 * c * f ω) ∂P) ≤ A)
    (hgB : (∫ ω, Real.exp (2 * c * g ω) ∂P) ≤ B) :
    Integrable (fun ω => Real.exp (c * (f ω + g ω))) P ∧
      (∫ ω, Real.exp (c * (f ω + g ω)) ∂P) ≤ (A + B) / 2 := by
  have hm : AEStronglyMeasurable (fun ω => Real.exp (c * (f ω + g ω))) P :=
    Real.continuous_exp.comp_aestronglyMeasurable ((hf.add hg).const_mul c)
  have hi : Integrable (fun ω => (Real.exp (2 * c * f ω) + Real.exp (2 * c * g ω)) / 2) P := by
    convert (hfi.add hgi).const_mul (1 / 2 : ℝ) using 1
    funext ω
    simp only [Pi.add_apply]
    ring
  have hdom : ∀ᵐ ω ∂P, Real.exp (c * (f ω + g ω)) ≤
      (Real.exp (2 * c * f ω) + Real.exp (2 * c * g ω)) / 2 :=
    Eventually.of_forall fun ω => exp_add_le_average c (f ω) (g ω)
  have hj := hi.mono' hm (hdom.mono fun ω h => by
    simpa only [Real.norm_of_nonneg (Real.exp_nonneg _)] using h)
  refine ⟨hj, ?_⟩
  calc
    _ ≤ ∫ ω, (Real.exp (2 * c * f ω) + Real.exp (2 * c * g ω)) / 2 ∂P :=
      integral_mono_ae hj hi hdom
    _ = ((∫ ω, Real.exp (2 * c * f ω) ∂P) + ∫ ω, Real.exp (2 * c * g ω) ∂P) / 2 := by
      rw [integral_div, integral_add hfi hgi]
    _ ≤ _ := by linarith

end SineBetaBKT.ExponentialIto

module

public import SymplecticOrthogonal.JacobiElementaryLimit
public import SymplecticOrthogonal.JacobiElementaryPatterns
import SymplecticOrthogonal.JacobiRealElementaryBound
import SymplecticOrthogonal.PowerSumMoments
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-! Uniform elementary moment bounds with the unweighted exponent threshold of Proposition 3.2. -/

open Filter MeasureTheory InverseWishart
open scoped Topology ENNReal

public noncomputable section

namespace SymplecticOrthogonal

private theorem scaledJacobiElementary_nonneg {N l : ℕ} {x : Fin N → ℝ}
    (hx : ∀ j, 0 ≤ x j) : 0 ≤ scaledJacobiElementary l x := by
  unfold scaledJacobiElementary finiteElementary
  exact Finset.sum_nonneg fun s _ =>
    Finset.prod_nonneg fun j _ => inv_nonneg.mpr (mul_nonneg (sq_nonneg _) (hx j))

private theorem scaledJacobiElementary_of_rank_zero (l : ℕ) (x : Fin 0 → ℝ) :
    scaledJacobiElementary l x = if l = 0 then 1 else 0 := by
  cases l with
  | zero => simp [scaledJacobiElementary, finiteElementary]
  | succ l =>
    have h : (Finset.univ : Finset (Fin 0)).powersetCard (l + 1) = ∅ :=
      Finset.powersetCard_eq_empty.mpr (by simp)
    rw [scaledJacobiElementary, finiteElementary, h, Finset.sum_empty, ite_eq_right (Nat.succ_ne_zero l)]

/-- Proposition 3.2 for every natural exponent `p < a + 1`.
The Jacobi elementary statistic uses `N⁻²` times each reciprocal coordinate. -/
theorem jacobi_uniform_scaledElementaryMoment (a b : ℝ)
    (ha : 0 < a) (hb : -1 < b) (l p : ℕ) (hp : (p : ℝ) < a + 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      Integrable (fun x => scaledJacobiElementary l x ^ p) (jacobiLaw N a b) ∧
      (∫ x, scaledJacobiElementary l x ^ p ∂jacobiLaw N a b) ≤ C := by
  classical
  have ha' : -1 < a := by linarith
  have (N : ℕ) : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b ha' hb
  by_cases hp0 : p = 0
  · subst p
    refine ⟨1, zero_le_one, fun N => ?_⟩
    simp
  have hp1 : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr hp0
  obtain ⟨C, hC, hCmom⟩ := integral_scaledJacobi_inversePower_factorial_le a b ha hb p hp1 hp
  let B := ∑ r : ElementaryPattern l p, C ^ elementaryPatternRank r
  refine ⟨max 1 B, zero_le_one.trans (le_max_left _ _), fun N => ?_⟩
  rcases N with _ | N
  · simp_rw [scaledJacobiElementary_of_rank_zero]
    refine ⟨integrable_const _, ?_⟩
    by_cases hl : l = 0
    · simp [hl]
    · simp [hl, hp0, zero_le_one.trans (le_max_left (1 : ℝ) B)]
  · let F (r : ElementaryPattern l p) (x : Fin (N + 1) → ℝ) :=
      Draft.finiteFactorialTest
        (fun z : Fin (elementaryPatternRank r) → Positive =>
          ∏ i, (z i).val⁻¹ ^ elementaryPatternMultiplicity r i) ((((N + 1 : ℕ) : ℝ) ^ 2) • x)
    have hF (r : ElementaryPattern l p) : Integrable (F r) (jacobiLaw (N + 1) a b) ∧
        (∫ x, F r x ∂jacobiLaw (N + 1) a b) ≤ C ^ elementaryPatternRank r :=
      hCmom _ (Nat.succ_pos N) _ (elementaryPatternMultiplicity r) fun i =>
        ⟨elementaryPatternMultiplicity_pos r i, elementaryPatternMultiplicity_le r i⟩
    have hsum : Integrable (fun x => ∑ r, F r x) (jacobiLaw (N + 1) a b) :=
      integrable_finsetSum _ (fun r _ => (hF r).1)
    have hbound : ∀ᵐ x ∂jacobiLaw (N + 1) a b, scaledJacobiElementary l x ^ p ≤ ∑ r, F r x := by
      filter_upwards [ae_jacobiLaw_strictMono_pos (N + 1) a b] with x hx
      let z (i : Fin (N + 1)) := (((N + 1 : ℕ) : ℝ) ^ 2 * x i)⁻¹
      have hN : 0 < ((N + 1 : ℕ) : ℝ) := by positivity
      have hx' (i : Fin (N + 1)) : 0 < ((N + 1 : ℕ) : ℝ) ^ 2 * x i :=
        mul_pos (sq_pos_of_pos hN) (hx.2 i)
      refine (finiteElementary_pow_le_sum_patterns l p z (fun i => inv_nonneg.mpr (hx' i).le)).trans ?_
      apply Finset.sum_le_sum
      intro r _
      unfold F Draft.finiteFactorialTest
      apply Finset.sum_le_sum
      intro e _
      split
      · exact le_rfl
      · rename_i hn
        exact (hn (fun i => hx' (e i))).elim
    have hI : Integrable (fun x => scaledJacobiElementary l x ^ p) (jacobiLaw (N + 1) a b) := by
      refine hsum.mono' ((measurable_scaledJacobiElementary _ _).pow_const p).aestronglyMeasurable ?_
      filter_upwards [hbound, ae_jacobiLaw_strictMono_pos (N + 1) a b] with x hx hp
      simpa only [Real.norm_of_nonneg (pow_nonneg (scaledJacobiElementary_nonneg
        (fun j => (hp.2 j).le)) p)] using hx
    refine ⟨hI, (integral_mono_ae hI hsum hbound).trans ?_⟩
    rw [integral_finsetSum _ (fun r _ => (hF r).1)]
    exact (Finset.sum_le_sum fun r _ => (hF r).2).trans (le_max_right 1 B)

/-- Test the elementary-vector limit by a continuous nonnegative function whose
higher moment is controlled by one admissible power of the elementary coordinates.
A deterministic parameter may converge along the Jacobi ranks. -/
private theorem tendsto_integral_jacobiElementary_with_parameter_of_moment_bound (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) {m : ℕ} {p : ℝ}
    (hMoment : ∀ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ,
      Integrable (fun x => scaledJacobiElementary l x ^ p) (jacobiLaw N a b) ∧
      (∫ x, scaledJacobiElementary l x ^ p ∂jacobiLaw N a b) ≤ C)
    {D : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
    {d : ℕ → D} {dlim : D} (hd : Tendsto d atTop (𝓝 dlim))
    {f : (Fin m → ℝ) × D → ℝ} (hf : Continuous f) (hf₀ : ∀ z, 0 ≤ f z) {q K : ℝ}
    (hq : 1 < q) (hK : 0 ≤ K)
    (hgrowth : ∀ z, f z ^ q ≤ K * (1 + ∑ i, |z.1 i| ^ p)) :
    (∀ N : ℕ, Integrable (fun x => f ((fun i => scaledJacobiElementary (i.val + 1) x), d N))
      (jacobiLaw N a b)) ∧
    Integrable (fun ω => f ((fun i => besselElementary (i.val + 1) ω), dlim)) ν.toMeasure ∧
    Tendsto (fun N : ℕ => ∫ x, f ((fun i => scaledJacobiElementary (i.val + 1) x), d N) ∂jacobiLaw N a b)
      atTop (𝓝 (∫ ω, f ((fun i => besselElementary (i.val + 1) ω), dlim) ∂ν.toMeasure)) := by
  let X (N : ℕ) (x : Fin N → ℝ) (i : Fin m) := scaledJacobiElementary (i.val + 1) x
  let Y (ω : Omega) (i : Fin m) := besselElementary (i.val + 1) ω
  have hX N : Measurable (X N) := Measurable.of_eval fun i => measurable_scaledJacobiElementary N _
  have hY : Measurable Y := Measurable.of_eval fun i => measurable_besselElementary _
  have (N : ℕ) : IsProbabilityMeasure (jacobiLaw N a b) :=
    jacobi_isProbability N a b (by linarith) hb
  let μ (N : ℕ) : ProbabilityMeasure (Fin N → ℝ) := ⟨jacobiLaw N a b, inferInstance⟩
  let ρ₀ (N : ℕ) := (μ N).map (X N)
  let σ₀ := ν.map Y
  have hweak₀ : Tendsto ρ₀ atTop (𝓝 σ₀) := by
    apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro g
    simp only [ρ₀, σ₀, ProbabilityMeasure.toMeasure_map]
    simp_rw [integral_map (hX _).aemeasurable g.continuous.aestronglyMeasurable,
      integral_map hY.aemeasurable g.continuous.aestronglyMeasurable]
    exact tendsto_jacobi_elementaryVector a b ha hb hν m g
  let ρ (N : ℕ) := (ρ₀ N).prod (diracProba (d N))
  let σ := σ₀.prod (diracProba dlim)
  have hweak : Tendsto ρ atTop (𝓝 σ) := by
    have hpair : Tendsto (fun N => (ρ₀ N, diracProba (d N))) atTop
        (𝓝 (σ₀, diracProba dlim)) := by
      rw [nhds_prod_eq]
      exact hweak₀.prodMk ((continuous_diracProba.tendsto _).comp hd)
    have ht := (ProbabilityMeasure.continuous_prod.tendsto (σ₀, diracProba dlim)).comp hpair
    exact ht
  have hXm (N : ℕ) : Measurable (fun x => (X N x, d N)) :=
    (hX N).prodMk measurable_const
  have hYm : Measurable (fun ω => (Y ω, dlim)) := hY.prodMk measurable_const
  have hρ (N : ℕ) : (ρ N).toMeasure = (jacobiLaw N a b).map (fun x => (X N x, d N)) := by
    change ((jacobiLaw N a b).map (X N)).prod (Measure.dirac (d N)) = _
    rw [Measure.prod_dirac, Measure.map_map measurable_prodMk_right (hX N)]
    rfl
  have hσ : σ.toMeasure = ν.toMeasure.map (fun ω => (Y ω, dlim)) := by
    change (ν.toMeasure.map Y).prod (Measure.dirac dlim) = _
    rw [Measure.prod_dirac, Measure.map_map measurable_prodMk_right hY]
    rfl
  choose C hC hMom using fun i : Fin m => hMoment (i.val + 1)
  have hfp : Continuous (fun z => f z ^ q) :=
    (Real.continuous_rpow_const (zero_le_one.trans hq.le)).comp hf
  have hbound (N : ℕ) : (∫⁻ z, ENNReal.ofReal (f z ^ q) ∂(ρ N).toMeasure) ≤
      ENNReal.ofReal (K * (1 + ∑ i, C i)) := by
    rw [hρ, lintegral_map hfp.measurable.ennreal_ofReal (hXm N)]
    let G (x : Fin N → ℝ) := K * (1 + ∑ i, X N x i ^ p)
    have hsum : Integrable (fun x => ∑ i, X N x i ^ p) (jacobiLaw N a b) :=
      integrable_finsetSum _ fun i _ => (hMom i N).1
    have hG : Integrable G (jacobiLaw N a b) := ((integrable_const _).add hsum).const_mul K
    have hnonneg : ∀ᵐ x ∂jacobiLaw N a b, 0 ≤ G x := by
      filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
      exact mul_nonneg hK (add_nonneg zero_le_one (Finset.sum_nonneg fun i _ =>
        Real.rpow_nonneg (scaledJacobiElementary_nonneg fun j => (hx.2 j).le) _))
    have hle : ∀ᵐ x ∂jacobiLaw N a b, f (X N x, d N) ^ q ≤ G x := by
      filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
      have hnn (i : Fin m) : 0 ≤ X N x i :=
        scaledJacobiElementary_nonneg fun j => (hx.2 j).le
      simpa only [G, abs_of_nonneg (hnn _)] using hgrowth (X N x, d N)
    calc
      _ ≤ ∫⁻ x, ENNReal.ofReal (G x) ∂jacobiLaw N a b :=
        lintegral_mono_ae (hle.mono fun _ hx => ENNReal.ofReal_le_ofReal hx)
      _ = ENNReal.ofReal (∫ x, G x ∂jacobiLaw N a b) :=
        (ofReal_integral_eq_lintegral_ofReal hG hnonneg).symm
      _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        unfold G
        rw [integral_const_mul, integral_add (integrable_const _) hsum,
          integral_finsetSum _ (fun i _ => (hMom i N).1)]
        simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
        exact mul_le_mul_of_nonneg_left (add_le_add_right
          (Finset.sum_le_sum fun i _ => (hMom i N).2) _) hK
  obtain ⟨hI, hJ, hlim⟩ :=
    integrable_and_tendsto_integral_of_weak_rpow_bound hweak hf hf₀ hq hbound
  refine ⟨fun N => ?_, ?_, ?_⟩
  · have hIn := hI N
    rw [hρ N] at hIn
    exact hIn.comp_measurable (hXm N)
  · rw [hσ] at hJ
    exact hJ.comp_measurable hYm
  · simp only [hρ, hσ] at hlim
    simp_rw [integral_map (hXm _).aemeasurable hf.aestronglyMeasurable,
      integral_map hYm.aemeasurable hf.aestronglyMeasurable] at hlim
    exact hlim

/-- Test the elementary-vector limit by a continuous nonnegative function whose
higher moment is controlled by one admissible power of the elementary coordinates.
A deterministic parameter may converge along the Jacobi ranks. -/
theorem tendsto_integral_jacobiElementary_with_parameter_of_growth (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) {m p : ℕ} (hp : (p : ℝ) < a + 1)
    {D : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
    {d : ℕ → D} {dlim : D} (hd : Tendsto d atTop (𝓝 dlim))
    {f : (Fin m → ℝ) × D → ℝ} (hf : Continuous f) (hf₀ : ∀ z, 0 ≤ f z) {q K : ℝ}
    (hq : 1 < q) (hK : 0 ≤ K)
    (hgrowth : ∀ z, f z ^ q ≤ K * (1 + ∑ i, |z.1 i| ^ p)) :
    (∀ N : ℕ, Integrable (fun x => f ((fun i => scaledJacobiElementary (i.val + 1) x), d N))
      (jacobiLaw N a b)) ∧
    Integrable (fun ω => f ((fun i => besselElementary (i.val + 1) ω), dlim)) ν.toMeasure ∧
    Tendsto (fun N : ℕ => ∫ x, f ((fun i => scaledJacobiElementary (i.val + 1) x), d N) ∂jacobiLaw N a b)
      atTop (𝓝 (∫ ω, f ((fun i => besselElementary (i.val + 1) ω), dlim) ∂ν.toMeasure)) := by
  have hMoment (l : ℕ) := jacobi_uniform_scaledElementaryMoment a b ha hb l p hp
  have hgrowth' (z : (Fin m → ℝ) × D) : f z ^ q ≤ K * (1 + ∑ i, |z.1 i| ^ (p : ℝ)) := by
    simpa only [Real.rpow_natCast] using hgrowth z
  apply tendsto_integral_jacobiElementary_with_parameter_of_moment_bound a b ha hb hν
    (p := (p : ℝ)) (fun l => ?_) hd hf hf₀ hq hK hgrowth'
  simpa only [Real.rpow_natCast] using hMoment l

/-- Test the elementary-vector limit by a continuous nonnegative function whose
higher moment is controlled by one admissible power of the elementary coordinates.
A deterministic parameter may converge along the Jacobi ranks. -/
theorem tendsto_integral_jacobiElementary_with_parameter_of_real_growth (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) {m : ℕ} {p : ℝ} (hp₁ : 1 ≤ p) (hp : p < a + 1)
    {D : Type*} [MetricSpace D] [MeasurableSpace D] [BorelSpace D] [SecondCountableTopology D]
    {d : ℕ → D} {dlim : D} (hd : Tendsto d atTop (𝓝 dlim))
    {f : (Fin m → ℝ) × D → ℝ} (hf : Continuous f) (hf₀ : ∀ z, 0 ≤ f z) {q K : ℝ}
    (hq : 1 < q) (hK : 0 ≤ K)
    (hgrowth : ∀ z, f z ^ q ≤ K * (1 + ∑ i, |z.1 i| ^ p)) :
    (∀ N : ℕ, Integrable (fun x => f ((fun i => scaledJacobiElementary (i.val + 1) x), d N))
      (jacobiLaw N a b)) ∧
    Integrable (fun ω => f ((fun i => besselElementary (i.val + 1) ω), dlim)) ν.toMeasure ∧
    Tendsto (fun N : ℕ => ∫ x, f ((fun i => scaledJacobiElementary (i.val + 1) x), d N) ∂jacobiLaw N a b)
      atTop (𝓝 (∫ ω, f ((fun i => besselElementary (i.val + 1) ω), dlim) ∂ν.toMeasure)) :=
  tendsto_integral_jacobiElementary_with_parameter_of_moment_bound a b ha hb hν
    (fun l => jacobi_uniform_scaledElementaryMoment_real a b ha hb l p hp₁ hp)
    hd hf hf₀ hq hK hgrowth

/-- A continuous nonnegative test of the Jacobi elementary vector may grow
at any rate with a higher moment bounded by an admissible elementary power. -/
theorem tendsto_integral_jacobiElementary_of_growth (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure Omega} (hν : IsBesselLaw a ν) {m p : ℕ} (hp : (p : ℝ) < a + 1)
    {f : (Fin m → ℝ) → ℝ} (hf : Continuous f) (hf₀ : ∀ z, 0 ≤ f z) {q K : ℝ}
    (hq : 1 < q) (hK : 0 ≤ K)
    (hgrowth : ∀ z, f z ^ q ≤ K * (1 + ∑ i, |z i| ^ p)) :
    (∀ N : ℕ, Integrable (fun x => f (fun i => scaledJacobiElementary (i.val + 1) x))
      (jacobiLaw N a b)) ∧
    Integrable (fun ω => f (fun i => besselElementary (i.val + 1) ω)) ν.toMeasure ∧
    Tendsto (fun N : ℕ => ∫ x, f (fun i => scaledJacobiElementary (i.val + 1) x) ∂jacobiLaw N a b)
      atTop (𝓝 (∫ ω, f (fun i => besselElementary (i.val + 1) ω) ∂ν.toMeasure)) :=
  tendsto_integral_jacobiElementary_with_parameter_of_growth a b ha hb hν hp
    (d := fun _ => ()) (dlim := ()) tendsto_const_nhds (f := f ∘ Prod.fst)
    (hf.comp continuous_fst) (fun z => hf₀ z.1) hq hK (fun z => hgrowth z.1)

end SymplecticOrthogonal

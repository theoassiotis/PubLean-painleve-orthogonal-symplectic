import DistinguishedPainleve.Section3BesselEndpoint
import DistinguishedPainleve.Section3BesselExchangeable
import DistinguishedPainleve.Section3WeakMoments
import JointMoments.PearsonMoments

/-! The finite inverse-Laguerre moment estimate in (96)–(97).
The exchangeable diagonal law supplies the common rank-one marginal.
The finite Jensen bound is the same one used for the Hua–Pickrell trace. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace DistinguishedPainleve

noncomputable section

/-- The common marginal of the exchangeable sequence is exactly (94). -/
theorem inverseLaguerreDiagonalLaw_map_eval_eq_inverseGammaDensity
    (ν : ℝ) (hν : -1 < ν) (i : ℕ) :
    (inverseLaguerreDiagonalLaw ν hν).toMeasure.map (fun e => e i) =
      (volume.restrict (Ioi 0)).withDensity
        (fun x => ENNReal.ofReal ((2 : ℝ) ^ (ν + 1) / Real.Gamma (ν + 1) *
          x ^ (-ν - 2) * Real.exp (-2 / x))) := by
  rw [inverseLaguerreDiagonalLaw_map_eval_eq_inverseLaguerre,
    inverseLaguerre_one_map_eq_inverseGammaDensity ν hν]

private def inverseLaguerreHalfRowLaw (ν : ℝ) (hν : -1 < ν) (N : ℕ) :
    Measure (Fin N → ℝ) :=
  (inverseLaguerreDiagonalLaw ν hν).toMeasure.map (fun e i => e i.val / 2)

private def inverseLaguerreHalfRankOneLaw (ν : ℝ) : Measure ℝ :=
  (InverseWishart.inverseLaguerreEigenvalueLaw ν 1).map (fun x => x 0 / 2)

private theorem inverseLaguerreHalfRowLaw_map_eval (ν : ℝ) (hν : -1 < ν) {N : ℕ}
    (i : Fin N) : (inverseLaguerreHalfRowLaw ν hν N).map (fun x => x i) =
      inverseLaguerreHalfRankOneLaw ν := by
  unfold inverseLaguerreHalfRowLaw inverseLaguerreHalfRankOneLaw
  rw [Measure.map_map (measurable_pi_apply i) (by fun_prop)]
  change (inverseLaguerreDiagonalLaw ν hν).toMeasure.map
    ((fun x : ℝ => x / 2) ∘ (fun e => e i.val)) = _
  have hdiv : Measurable (fun x : ℝ => x / 2) := by fun_prop
  rw [← Measure.map_map hdiv (measurable_pi_apply i.val),
    inverseLaguerreDiagonalLaw_map_eval_eq_inverseLaguerre,
    Measure.map_map hdiv (measurable_pi_apply 0)]
  rfl

private theorem inverseLaguerreHalfRowLaw_map_normalizedTrace (ν : ℝ) (hν : -1 < ν) (n : ℕ) :
    (inverseLaguerreHalfRowLaw ν hν (n + 1)).map JointMoments.normalizedTrace =
      (InverseWishart.laguerreEigenvalueLaw ν (n + 1)).map finiteLaguerreInverseMean := by
  let N := n + 1
  let k (x : ℝ) : ℝ := x / 2 / (N : ℝ)
  have hk : Measurable k := by fun_prop
  have ht : Measurable (JointMoments.normalizedTrace (N := N)) := by
    unfold JointMoments.normalizedTrace JointMoments.traceSum
    fun_prop
  have hm := congrArg (Measure.map k) (inverseLaguerreDiagonalLaw_map_sum_eq_laguerre ν hν n)
  rw [Measure.map_map hk (by fun_prop), Measure.map_map hk (by fun_prop)] at hm
  unfold inverseLaguerreHalfRowLaw
  rw [Measure.map_map ht (by fun_prop)]
  have hLeft : JointMoments.normalizedTrace ∘ (fun e : ℕ → ℝ => fun i : Fin N => e i.val / 2) =
      k ∘ (fun e => ∑ i ∈ Finset.range (n + 1), e i) := by
    funext e
    change (∑ i : Fin N, e i.val / 2) / (N : ℝ) = (∑ i ∈ Finset.range (n + 1), e i) / 2 / (N : ℝ)
    rw [← Finset.sum_div, ← Fin.sum_univ_eq_sum_range]
  have hRight : k ∘ (fun x : Fin N → ℝ => ∑ i : Fin N, 2 / x i) = finiteLaguerreInverseMean := by
    funext x
    change (∑ i : Fin N, 2 / x i) / 2 / (N : ℝ) = ∑ i : Fin N, 1 / ((N : ℝ) * x i)
    simp only [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [hLeft, ← hRight]
  exact hm

private theorem inverseLaguerreHalfRankOne_absRpow (ν p : ℝ) (hν : -1 < ν) (hp₀ : 0 ≤ p)
    (hp : p < ν + 1) :
    Integrable (fun x : ℝ => |x| ^ p) (inverseLaguerreHalfRankOneLaw ν) ∧
      (∫ x, |x| ^ p ∂inverseLaguerreHalfRankOneLaw ν) = Real.Gamma (ν + 1 - p) / Real.Gamma (ν + 1) := by
  have ⟨hi, hE⟩ := inverseLaguerre_one_absRpow_moment ν p hν hp₀ hp
  let g (x : Fin 1 → ℝ) : ℝ := x 0 / 2
  have hg : Measurable g := by fun_prop
  have hand (x : Fin 1 → ℝ) : |g x| ^ p = |x 0| ^ p / (2 : ℝ) ^ p := by
    rw [show g x = x 0 / 2 from rfl, abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num),
      Real.div_rpow (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2) p]
  unfold inverseLaguerreHalfRankOneLaw
  change Integrable (fun x : ℝ => |x| ^ p) ((InverseWishart.inverseLaguerreEigenvalueLaw ν 1).map g) ∧ _
  constructor
  · rw [integrable_map_measure (by fun_prop) hg.aemeasurable]
    exact (hi.div_const _).congr (Eventually.of_forall fun x => (hand x).symm)
  · rw [integral_map hg.aemeasurable (by fun_prop)]
    simp only [hand, integral_div, hE]
    field_simp [(Real.rpow_pos_of_pos two_pos p).ne']

/-- The finite Jensen bound with the corrected Gamma ratio (97), valid
at every exponent in the paper's convexity range. -/
theorem finiteLaguerreInverseMean_rpow_bound {ν p : ℝ} (hν : -1 < ν) (hp₁ : 1 ≤ p) (hp₂ : p < ν + 1)
    (n : ℕ) :
    Integrable (fun x => (finiteLaguerreInverseMean x) ^ p)
      (InverseWishart.laguerreEigenvalueLaw ν (n + 1)) ∧
      (∫ x, (finiteLaguerreInverseMean x) ^ p ∂InverseWishart.laguerreEigenvalueLaw ν (n + 1)) ≤
        Real.Gamma (ν + 1 - p) / Real.Gamma (ν + 1) := by
  let N := n + 1
  let δ := inverseLaguerreHalfRowLaw ν hν N
  let M := InverseWishart.laguerreEigenvalueLaw ν N
  let f := @finiteLaguerreInverseMean N
  let g (x : ℝ) : ℝ := |x| ^ p
  have hf : Measurable f := measurable_finiteLaguerreInverseMean N
  have hg : Measurable g := by fun_prop
  have ht : Measurable (JointMoments.normalizedTrace (N := N)) := by
    unfold JointMoments.normalizedTrace JointMoments.traceSum
    fun_prop
  have hμ := inverseLaguerreHalfRankOne_absRpow ν p hν (by linarith) hp₂
  have ⟨hi, hE⟩ := JointMoments.absRpow_mean_le_common_marginal (Nat.succ_pos n) p hp₁ δ
    (inverseLaguerreHalfRankOneLaw ν) (inverseLaguerreHalfRowLaw_map_eval ν hν) hμ.1
  have hmap : δ.map JointMoments.normalizedTrace = M.map f :=
    inverseLaguerreHalfRowLaw_map_normalizedTrace ν hν n
  have hi' : Integrable g (M.map f) := by
    rw [← hmap, integrable_map_measure hg.aestronglyMeasurable ht.aemeasurable]
    exact hi
  have hE' : (∫ x, g (f x) ∂M) ≤ Real.Gamma (ν + 1 - p) / Real.Gamma (ν + 1) := by
    rw [← integral_map hf.aemeasurable hg.aestronglyMeasurable, ← hmap,
      integral_map ht.aemeasurable hg.aestronglyMeasurable, ← hμ.2]
    exact hE
  have he : (fun x => g (f x)) =ᵐ[M] fun x => (f x) ^ p := by
    filter_upwards [ae_finiteLaguerreInverseMean_nonneg ν N] with x hx
    exact congrArg (fun y : ℝ => y ^ p) (abs_of_nonneg hx)
  exact ⟨(hi'.comp_measurable hf).congr he, (integral_congr_ae he).symm.trans_le hE'⟩

/-- The expected finite inverse mean in (101) follows from the common
rank-one marginal. -/
theorem integral_finiteLaguerreInverseMean {ν : ℝ} (hν : 0 < ν) (n : ℕ) :
    (∫ x, finiteLaguerreInverseMean x ∂InverseWishart.laguerreEigenvalueLaw ν (n + 1)) = 1 / ν := by
  let N := n + 1
  have hν' : -1 < ν := by linarith
  let δ := inverseLaguerreHalfRowLaw ν hν' N
  have hId : Measurable (fun x : ℝ => x) := measurable_id
  have hRank : Integrable (fun x : ℝ => x) (inverseLaguerreHalfRankOneLaw ν) ∧
      (∫ x, x ∂inverseLaguerreHalfRankOneLaw ν) = 1 / ν := by
    have ⟨hI, hE⟩ := integrable_inverseLaguerre_one ν hν
    have hmap : Measurable (fun x : Fin 1 → ℝ => x 0 / 2) := by fun_prop
    unfold inverseLaguerreHalfRankOneLaw
    constructor
    · rw [integrable_map_measure hId.aestronglyMeasurable hmap.aemeasurable]
      exact hI.div_const 2
    · rw [integral_map hmap.aemeasurable hId.aestronglyMeasurable, integral_div, hE]
      ring
  have hCoord (i : Fin N) : Integrable (fun x => x i) δ ∧ (∫ x, x i ∂δ) = 1 / ν := by
    have h := inverseLaguerreHalfRowLaw_map_eval ν hν' i
    have hi : Measurable (fun x : Fin N → ℝ => x i) := measurable_pi_apply i
    rw [← h] at hRank
    refine ⟨hRank.1.comp_measurable hi, ?_⟩
    rw [← integral_map hi.aemeasurable hId.aestronglyMeasurable]
    exact hRank.2
  have ht : Measurable (JointMoments.normalizedTrace (N := N)) := by
    unfold JointMoments.normalizedTrace JointMoments.traceSum
    fun_prop
  rw [← integral_map (measurable_finiteLaguerreInverseMean N).aemeasurable
      hId.aestronglyMeasurable,
    ← inverseLaguerreHalfRowLaw_map_normalizedTrace ν hν' n,
    integral_map ht.aemeasurable hId.aestronglyMeasurable]
  change (∫ x, (∑ i : Fin N, x i) / (N : ℝ) ∂δ) = _
  rw [integral_div, integral_finsetSum _ (fun i _ => (hCoord i).1)]
  simp only [(hCoord _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ (1 / ν) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))

/-- The uniform tail form of Proposition 3.5 under the actual finite laws. -/
theorem finiteLaguerreInverseMean_rpow_uniform_tails {ν p : ℝ} (hν : -1 < ν)
    (hp₁ : 1 ≤ p) (hp₂ : p < ν + 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ n : ℕ,
      (∫ x in {x | R < finiteLaguerreInverseMean x},
        (finiteLaguerreInverseMean x) ^ p ∂InverseWishart.laguerreEigenvalueLaw ν (n + 1)) < ε := by
  let q := (p + ν + 1) / 2
  let M := Real.Gamma (ν + 1 - q) / Real.Gamma (ν + 1)
  have hpq : p < q := by dsimp [q]; linarith
  have hq₁ : 1 ≤ q := hp₁.trans hpq.le
  have hq₂ : q < ν + 1 := by dsimp [q]; linarith
  have hzero : Tendsto (fun R : ℝ => M / R ^ (q - p)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (sub_pos.mpr hpq))
  obtain ⟨R, hR, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and (hzero.eventually_lt_const hε)).exists
  refine ⟨R, hR, fun n => ?_⟩
  let f := @finiteLaguerreInverseMean (n + 1)
  let μ := InverseWishart.laguerreEigenvalueLaw ν (n + 1)
  let S := {x | R < f x}
  have hS : MeasurableSet S :=
    measurableSet_lt measurable_const (measurable_finiteLaguerreInverseMean _)
  have hd : 0 < R ^ (q - p) := Real.rpow_pos_of_pos hR _
  have hi := (finiteLaguerreInverseMean_rpow_bound hν hp₁ hp₂ n).1
  have hq := finiteLaguerreInverseMean_rpow_bound hν hq₁ hq₂ n
  change (∫ x in S, (f x) ^ p ∂μ) < ε
  calc
    _ ≤ ∫ x in S, (f x) ^ q / R ^ (q - p) ∂μ := by
      apply integral_mono_ae hi.integrableOn (hq.1.div_const _).integrableOn
      filter_upwards [ae_restrict_mem hS] with x hx
      have hx' : R < f x := hx
      have hpos := hR.trans hx'
      apply (le_div_iff₀ hd).2
      rw [← show (f x) ^ p * (f x) ^ (q - p) = (f x) ^ q by
        rw [← Real.rpow_add hpos, add_sub_cancel]]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hx'.le (sub_nonneg.mpr hpq.le))
        (Real.rpow_nonneg hpos.le _)
    _ ≤ ∫ x, (f x) ^ q / R ^ (q - p) ∂μ := by
      apply setIntegral_le_integral (hq.1.div_const _)
      filter_upwards [ae_finiteLaguerreInverseMean_nonneg ν (n + 1)] with x hx
      exact div_nonneg (Real.rpow_nonneg hx _) hd.le
    _ = (∫ x, (f x) ^ q ∂μ) / R ^ (q - p) := integral_div ..
    _ ≤ M / R ^ (q - p) := div_le_div_of_nonneg_right hq.2 hd.le
    _ < ε := hsmall

/-- The $p$th moments in (96) converge to the moment of the Bessel sum
on exactly the positive-rank convexity range of Proposition 3.5. -/
theorem tendsto_finiteLaguerreInverseMean_rpow {ν p : ℝ} (hν : -1 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ)
    (hp₁ : 1 ≤ p) (hp₂ : p < ν + 1) :
    Integrable (fun ω => (4 * besselPointSum ω) ^ p) μ.toMeasure ∧
      Tendsto (fun n : ℕ =>
        ∫ x, (finiteLaguerreInverseMean x) ^ p ∂InverseWishart.laguerreEigenvalueLaw ν (n + 1))
        atTop (𝓝 (∫ ω, (4 * besselPointSum ω) ^ p ∂μ.toMeasure)) := by
  let q := (p + ν + 1) / 2
  have hpq : p < q := by dsimp [q]; linarith
  have hq₁ : 1 ≤ q := hp₁.trans hpq.le
  have hq₂ : q < ν + 1 := by dsimp [q]; linarith
  have hM : 0 ≤ Real.Gamma (ν + 1 - q) / Real.Gamma (ν + 1) :=
    (div_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith))).le
  exact tendsto_laguerreInverseMean_moment hν hμ (by linarith) hpq hM
    (fun n => (finiteLaguerreInverseMean_rpow_bound hν hq₁ hq₂ n).1)
    (fun n => (finiteLaguerreInverseMean_rpow_bound hν hq₁ hq₂ n).2)

/-- The expectation of the limiting statistic also follows from (96) and
the finite expectation (101). -/
theorem integral_four_besselPointSum_eq_one_div_of_limit {ν : ℝ} (hν : 0 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ) :
    (∫ ω, 4 * besselPointSum ω ∂μ.toMeasure) = 1 / ν := by
  have h := (tendsto_finiteLaguerreInverseMean_rpow (p := 1)
    (by linarith : -1 < ν) hμ le_rfl (by linarith)).2
  simp only [Real.rpow_one, integral_finiteLaguerreInverseMean hν] at h
  exact tendsto_nhds_unique h tendsto_const_nhds

/-- The finite second moment in (102). -/
theorem integrable_finiteLaguerreInverseMean_sq {ν : ℝ} (hν : 1 < ν) (n : ℕ) :
    Integrable (fun x => (finiteLaguerreInverseMean x) ^ 2)
      (InverseWishart.laguerreEigenvalueLaw ν (n + 1)) := by
  simpa only [Real.rpow_two] using (finiteLaguerreInverseMean_rpow_bound (p := 2)
    (by linarith : -1 < ν) (by norm_num) (by linarith) n).1

end

end DistinguishedPainleve

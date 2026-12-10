import DistinguishedPainleve.Section3BesselAnalytic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! The bounded-test truncation argument for the moment convergence in
Proposition 3.5, equations (96)–(97). -/

open Filter MeasureTheory Set
open scoped Topology

namespace DistinguishedPainleve

noncomputable section

private def clippedPower (p R : ℝ) (hp : 0 ≤ p) (hR : 0 ≤ R) : BoundedContinuousFunction ℝ ℝ :=
  let f (x : ℝ) := min (max x 0 ^ p) R
  BoundedContinuousFunction.mkOfBound ⟨f, by dsimp [f]; fun_prop⟩ (R + R) (by
    intro x y
    change dist (f x) (f y) ≤ R + R
    have h (z : ℝ) : ‖f z‖ ≤ R := by
      rw [Real.norm_of_nonneg (show 0 ≤ f z from
        le_min (Real.rpow_nonneg (le_max_right _ _) _) hR)]
      exact min_le_right _ _
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (h x) (h y)))

private theorem clippedPower_nonneg (p R : ℝ) (hp : 0 ≤ p) (hR : 0 ≤ R) (x : ℝ) :
    0 ≤ clippedPower p R hp hR x :=
  le_min (Real.rpow_nonneg (le_max_right _ _) _) hR

private theorem clippedPower_of_nonneg (p R : ℝ) (hp : 0 ≤ p) (hR : 0 ≤ R) {x : ℝ} (hx : 0 ≤ x) :
    clippedPower p R hp hR x = min (x ^ p) R := by
  change min (max x 0 ^ p) R = _
  rw [max_eq_left hx]

private theorem integrable_boundedContinuous_comp {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsFiniteMeasure μ] (F : BoundedContinuousFunction ℝ ℝ) {X : S → ℝ} (hX : Measurable X) :
    Integrable (fun x => F (X x)) μ := by
  let _ := Measure.isFiniteMeasure_map μ X
  exact (BoundedContinuousFunction.integrable (μ.map X) F).comp_measurable hX

private theorem integrable_rpow_of_integrable_rpow {S : Type*} [MeasurableSpace S] {μ : Measure S}
    [IsFiniteMeasure μ] {X : S → ℝ} (hX : Measurable X) (hX₀ : ∀ᵐ x ∂μ, 0 ≤ X x)
    {p q : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hi : Integrable (fun x => X x ^ q) μ) : Integrable (fun x => X x ^ p) μ := by
  refine ((integrable_const (1 : ℝ)).add hi).mono'
    ((Real.continuous_rpow_const hp).measurable.comp hX).aestronglyMeasurable ?_
  filter_upwards [hX₀] with x hx
  change ‖X x ^ p‖ ≤ 1 + X x ^ q
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx _)]
  by_cases hx₁ : X x ≤ 1
  · have h := Real.rpow_le_rpow hx hx₁ hp
    rw [Real.one_rpow] at h
    exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg hx _))
  · have h := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hx₁) hpq
    exact h.trans (le_add_of_nonneg_left zero_le_one)

/-- A common bound on a positive moment passes to a nonnegative weak limit
by monotone convergence of bounded continuous truncations. -/
theorem nonneg_weak_moment_bound {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
    {T : Type*} [MeasurableSpace T]
    (μ : (n : ℕ) → ProbabilityMeasure (S n)) (μLimit : ProbabilityMeasure T)
    (X : (n : ℕ) → S n → ℝ) (Y : T → ℝ)
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hX₀ : ∀ n, ∀ᵐ x ∂(μ n).toMeasure, 0 ≤ X n x)
    (hY₀ : ∀ᵐ y ∂μLimit.toMeasure, 0 ≤ Y y)
    {q M : ℝ} (hq : 0 ≤ q) (hM : 0 ≤ M)
    (hI : ∀ n, Integrable (fun x => X n x ^ q) (μ n).toMeasure)
    (hB : ∀ n, (∫ x, X n x ^ q ∂(μ n).toMeasure) ≤ M)
    (hweak : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n => ∫ x, f (X n x) ∂(μ n).toMeasure) atTop
        (𝓝 (∫ y, f (Y y) ∂μLimit.toMeasure))) :
    Integrable (fun y => Y y ^ q) μLimit.toMeasure ∧ (∫ y, Y y ^ q ∂μLimit.toMeasure) ≤ M := by
  let F (R : ℕ) := clippedPower q (R : ℝ) hq (Nat.cast_nonneg R)
  have hT (R : ℕ) : (∫ y, F R (Y y) ∂μLimit.toMeasure) ≤ M := by
    apply le_of_tendsto' (hweak (F R))
    intro n
    refine (integral_mono_ae (integrable_boundedContinuous_comp (F R) (hX n)) (hI n) ?_).trans (hB n)
    filter_upwards [hX₀ n] with x hx
    change F R (X n x) ≤ X n x ^ q
    rw [clippedPower_of_nonneg q (R : ℝ) hq (Nat.cast_nonneg R) hx]
    exact min_le_left _ _
  let G (R : ℕ) (y : T) := ENNReal.ofReal (F R (Y y))
  have hG (R : ℕ) : Measurable (G R) := ((F R).continuous.measurable.comp hY).ennreal_ofReal
  have hMono : Monotone G := by
    intro a b hab y
    apply ENNReal.ofReal_le_ofReal
    exact min_le_min_left _ (Nat.cast_le.mpr hab)
  have hGlim : (fun y => ⨆ R, G R y) =ᵐ[μLimit.toMeasure] fun y => ENNReal.ofReal (Y y ^ q) := by
    filter_upwards [hY₀] with y hy
    apply le_antisymm
    · refine iSup_le fun R => ENNReal.ofReal_le_ofReal ?_
      exact (clippedPower_of_nonneg q (R : ℝ) hq (Nat.cast_nonneg R) hy).le.trans (min_le_left _ _)
    · obtain ⟨R, hR⟩ := exists_nat_ge (Y y ^ q)
      refine le_iSup_of_le R ?_
      change ENNReal.ofReal (Y y ^ q) ≤ ENNReal.ofReal (F R (Y y))
      rw [clippedPower_of_nonneg q (R : ℝ) hq (Nat.cast_nonneg R) hy, min_eq_left hR]
  have hLin : (∫⁻ y, ENNReal.ofReal (Y y ^ q) ∂μLimit.toMeasure) ≤ ENNReal.ofReal M := by
    rw [lintegral_congr_ae hGlim.symm, lintegral_iSup hG hMono]
    apply iSup_le
    intro R
    change (∫⁻ y, ENNReal.ofReal (F R (Y y)) ∂μLimit.toMeasure) ≤ _
    rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_boundedContinuous_comp (F R) hY) (Eventually.of_forall fun y =>
        clippedPower_nonneg q (R : ℝ) hq (Nat.cast_nonneg R) (Y y))]
    exact ENNReal.ofReal_le_ofReal (hT R)
  have hF : Integrable (fun y => Y y ^ q) μLimit.toMeasure := by
    refine ⟨((Real.continuous_rpow_const hq).measurable.comp hY).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := M))
    rw [lintegral_congr_ae (hY₀.mono fun y hy => by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hy _)])]
    exact hLin
  have hNN : 0 ≤ᵐ[μLimit.toMeasure] fun y => Y y ^ q := hY₀.mono fun y hy => Real.rpow_nonneg hy _
  refine ⟨hF, (ENNReal.ofReal_le_ofReal_iff hM).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hF hNN]
  exact hLin

private theorem clippedPower_error {p q R x : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hR : 0 < R) (hx : 0 ≤ x) :
    ‖x ^ p - clippedPower p (R ^ p) hp (Real.rpow_nonneg hR.le _) x‖ ≤ R ^ (p - q) * x ^ q := by
  rw [clippedPower_of_nonneg p (R ^ p) hp (Real.rpow_nonneg hR.le _) hx,
    Real.norm_of_nonneg (sub_nonneg.mpr (min_le_left _ _))]
  by_cases hxr : x ≤ R
  · rw [min_eq_left (Real.rpow_le_rpow hx hxr hp), sub_self]
    positivity
  · have hxR := (lt_of_not_ge hxr).le
    calc
      _ ≤ x ^ p := sub_le_self _ (le_min (Real.rpow_nonneg hx _) (Real.rpow_nonneg hR.le _))
      _ = x ^ (p - q) * x ^ q := by rw [← Real.rpow_add (hR.trans_le hxR), sub_add_cancel]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hR hxR (sub_nonpos.mpr hpq))
        (Real.rpow_nonneg hx _)

private theorem dist_integral_clippedPower_le {U : Type*} [MeasurableSpace U]
    (ρ : ProbabilityMeasure U) (Z : U → ℝ) (hZ : Measurable Z) (hZ₀ : ∀ᵐ z ∂ρ.toMeasure, 0 ≤ Z z)
    {p q R M : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q) (hR : 0 < R)
    (hZq : Integrable (fun z => Z z ^ q) ρ.toMeasure)
    (hZB : (∫ z, Z z ^ q ∂ρ.toMeasure) ≤ M) :
    dist (∫ z, Z z ^ p ∂ρ.toMeasure)
      (∫ z, clippedPower p (R ^ p) hp (Real.rpow_nonneg hR.le _) (Z z) ∂ρ.toMeasure) ≤
        R ^ (p - q) * M := by
  let F := clippedPower p (R ^ p) hp (Real.rpow_nonneg hR.le _)
  change dist (∫ z, Z z ^ p ∂ρ.toMeasure) (∫ z, F (Z z) ∂ρ.toMeasure) ≤ _
  rw [dist_eq_norm, ← integral_sub (integrable_rpow_of_integrable_rpow hZ hZ₀ hp hpq hZq)
    (integrable_boundedContinuous_comp F hZ)]
  calc
    _ ≤ ∫ z, R ^ (p - q) * Z z ^ q ∂ρ.toMeasure :=
      norm_integral_le_of_norm_le (hZq.const_mul _) (hZ₀.mono fun z hz => clippedPower_error hp hpq hR hz)
    _ ≤ R ^ (p - q) * M := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hZB (Real.rpow_nonneg hR.le _)

/-- With a uniform larger moment bound, weak convergence upgrades to
convergence of each strictly smaller positive moment. -/
theorem tendsto_nonneg_weak_moment {S : ℕ → Type*} [∀ n, MeasurableSpace (S n)]
    {T : Type*} [MeasurableSpace T]
    (μ : (n : ℕ) → ProbabilityMeasure (S n)) (μLimit : ProbabilityMeasure T)
    (X : (n : ℕ) → S n → ℝ) (Y : T → ℝ)
    (hX : ∀ n, Measurable (X n)) (hY : Measurable Y)
    (hX₀ : ∀ n, ∀ᵐ x ∂(μ n).toMeasure, 0 ≤ X n x) (hY₀ : ∀ᵐ y ∂μLimit.toMeasure, 0 ≤ Y y)
    {p q M : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hM : 0 ≤ M)
    (hI : ∀ n, Integrable (fun x => X n x ^ q) (μ n).toMeasure)
    (hB : ∀ n, (∫ x, X n x ^ q ∂(μ n).toMeasure) ≤ M)
    (hweak : ∀ f : BoundedContinuousFunction ℝ ℝ,
      Tendsto (fun n => ∫ x, f (X n x) ∂(μ n).toMeasure) atTop
        (𝓝 (∫ y, f (Y y) ∂μLimit.toMeasure))) :
    Integrable (fun y => Y y ^ p) μLimit.toMeasure ∧
      Tendsto (fun n => ∫ x, X n x ^ p ∂(μ n).toMeasure) atTop
        (𝓝 (∫ y, Y y ^ p ∂μLimit.toMeasure)) := by
  obtain ⟨hIq, hBq⟩ := nonneg_weak_moment_bound μ μLimit X Y hX hY hX₀ hY₀
    (hp.trans hpq.le) hM hI hB hweak
  refine ⟨integrable_rpow_of_integrable_rpow hY hY₀ hp hpq.le hIq, ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hlim : Tendsto (fun R : ℝ => R ^ (p - q) * M) atTop (𝓝 0) := by
    simpa only [neg_sub, zero_mul] using
      (tendsto_rpow_neg_atTop (sub_pos.mpr hpq)).mul_const M
  obtain ⟨R, hR₀, hR⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (Iio_mem_nhds (show 0 < ε / 3 by positivity)))).exists
  let F := clippedPower p (R ^ p) hp (Real.rpow_nonneg hR₀.le _)
  filter_upwards [Metric.tendsto_nhds.mp (hweak F) (ε / 3) (by positivity)] with n hn
  have htri := dist_triangle4 (∫ x, X n x ^ p ∂(μ n).toMeasure) (∫ x, F (X n x) ∂(μ n).toMeasure)
    (∫ y, F (Y y) ∂μLimit.toMeasure) (∫ y, Y y ^ p ∂μLimit.toMeasure)
  rw [dist_comm (∫ y, F (Y y) ∂μLimit.toMeasure) (∫ y, Y y ^ p ∂μLimit.toMeasure)] at htri
  have hLeft : dist (∫ x, X n x ^ p ∂(μ n).toMeasure) (∫ x, F (X n x) ∂(μ n).toMeasure) < ε / 3 :=
    (dist_integral_clippedPower_le (μ n) (X n) (hX n) (hX₀ n) hp hpq.le hR₀ (hI n) (hB n)).trans_lt hR
  have hRight : dist (∫ y, Y y ^ p ∂μLimit.toMeasure) (∫ y, F (Y y) ∂μLimit.toMeasure) < ε / 3 :=
    (dist_integral_clippedPower_le μLimit Y hY hY₀ hp hpq.le hR₀ hIq hBq).trans_lt hR
  linarith

/-- The weak convergence at scale four in (90) gives the moment
convergence in (96) once the finite moment bound in (97) is available. -/
theorem tendsto_laguerreInverseMean_moment {ν : ℝ} (hν : -1 < ν)
    {μ : ProbabilityMeasure InverseWishart.Omega} (hμ : IsBesselInversePointLaw ν μ)
    {p q M : ℝ} (hp : 0 ≤ p) (hpq : p < q) (hM : 0 ≤ M)
    (hI : ∀ n : ℕ, Integrable (fun x => finiteLaguerreInverseMean x ^ q)
      (InverseWishart.laguerreEigenvalueLaw ν (n + 1)))
    (hB : ∀ n : ℕ, (∫ x, finiteLaguerreInverseMean x ^ q ∂
      InverseWishart.laguerreEigenvalueLaw ν (n + 1)) ≤ M) :
    Integrable (fun ω => (4 * besselPointSum ω) ^ p) μ.toMeasure ∧
      Tendsto (fun n : ℕ => ∫ x, finiteLaguerreInverseMean x ^ p ∂
        InverseWishart.laguerreEigenvalueLaw ν (n + 1)) atTop
        (𝓝 (∫ ω, (4 * besselPointSum ω) ^ p ∂μ.toMeasure)) := by
  let laws (n : ℕ) : ProbabilityMeasure (Fin (n + 1) → ℝ) :=
    ⟨InverseWishart.laguerreEigenvalueLaw ν (n + 1),
      isProbabilityMeasure_laguerreEigenvalueLaw ν hν (Nat.succ_pos n)⟩
  exact tendsto_nonneg_weak_moment laws μ (fun _ => finiteLaguerreInverseMean)
    (fun ω => 4 * besselPointSum ω) (fun n => measurable_finiteLaguerreInverseMean (n + 1))
    (measurable_besselPointSum.const_mul 4) (fun n => ae_finiteLaguerreInverseMean_nonneg ν (n + 1))
    (Eventually.of_forall fun ω => mul_nonneg (by norm_num) (besselPointSum_nonneg ω))
    hp hpq hM hI hB (laguerreInverseMeanLimit ν hν μ hμ)

end

end DistinguishedPainleve

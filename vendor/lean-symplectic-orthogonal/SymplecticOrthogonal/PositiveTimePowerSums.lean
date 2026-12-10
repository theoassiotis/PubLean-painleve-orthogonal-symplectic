module

public import SymplecticOrthogonal.Painleve
import SymplecticOrthogonal.BesselKernelFirstMean
import SymplecticOrthogonal.BesselSupport

/-! Positive-time passage to the limit for the mixed power-sum Laplace integrals. -/

open Filter MeasureTheory
open scoped BigOperators ENNReal Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- The mixed Laplace integrand with an additional power of the first inverse sum.
The additional power gives the positive-time Laplace derivatives up to sign. -/
def powerSumLaplaceIntegrand {k : ℕ} (n : Fin k → ℕ) (r : ℕ) (t : ℝ)
    (z : Fin (k + 1) → ℝ) : ℝ :=
  Real.exp (-t * z 0) * z 0 ^ r * ∏ i : Fin k, z i.succ ^ n i

private def clippedLaplaceIntegrand {k : ℕ} (n : Fin k → ℕ) (r : ℕ) (t : ℝ)
    (z : Fin (k + 1) → ℝ) : ℝ :=
  let p := max 0 (z 0)
  Real.exp (-t * p) * p ^ r * ∏ i : Fin k, (min (max 0 (z i.succ)) (p ^ (i.val + 2))) ^ n i

private theorem clippedLaplaceIntegrand_eq {k : ℕ} {n : Fin k → ℕ} {r : ℕ} {t : ℝ}
    {z : Fin (k + 1) → ℝ} (h₀ : 0 ≤ z 0)
    (hl : ∀ i : Fin k, 0 ≤ z i.succ) (hu : ∀ i : Fin k, z i.succ ≤ z 0 ^ (i.val + 2)) :
    clippedLaplaceIntegrand n r t z = powerSumLaplaceIntegrand n r t z := by
  simp only [clippedLaplaceIntegrand, powerSumLaplaceIntegrand, max_eq_right h₀,
    fun i => max_eq_right (hl i), fun i => min_eq_left (hu i)]

private theorem exp_neg_mul_pow_le {t p : ℝ} (ht : 0 < t) (hp : 0 ≤ p) (m : ℕ) :
    Real.exp (-t * p) * p ^ m ≤ (m.factorial : ℝ) / t ^ m := by
  have hfac : (0 : ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h := (div_le_iff₀ hfac).mp (Real.pow_div_factorial_le_exp (t * p) (mul_nonneg ht.le hp) m)
  have he : Real.exp (-t * p) * Real.exp (t * p) = 1 := by
    rw [← Real.exp_add, show -t * p + t * p = 0 by ring, Real.exp_zero]
  apply (le_div_iff₀ (pow_pos ht m)).mpr
  calc
    _ = Real.exp (-t * p) * (t * p) ^ m := by rw [mul_pow]; ring
    _ ≤ Real.exp (-t * p) * (Real.exp (t * p) * m.factorial) :=
      mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by rw [← mul_assoc, he, one_mul]

private theorem clippedLaplaceIntegrand_bound {k : ℕ} (n : Fin k → ℕ) (r : ℕ) {t : ℝ}
    (ht : 0 < t) (z : Fin (k + 1) → ℝ) :
    ‖clippedLaplaceIntegrand n r t z‖ ≤
      ((r + insertionWeight n).factorial : ℝ) / t ^ (r + insertionWeight n) := by
  let p := max 0 (z 0)
  have hp : 0 ≤ p := le_max_left ..
  let v (i : Fin k) := min (max 0 (z i.succ)) (p ^ (i.val + 2))
  have hv (i : Fin k) : 0 ≤ v i := le_min (le_max_left ..) (pow_nonneg hp _)
  have hprod : (∏ i : Fin k, v i ^ n i) ≤ p ^ insertionWeight n := by
    calc
      _ ≤ ∏ i : Fin k, (p ^ (i.val + 2)) ^ n i := by
        exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (hv i) _) fun i _ =>
          pow_le_pow_left₀ (hv i) (min_le_right ..) _
      _ = _ := by
        simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, insertionWeight]
  change ‖Real.exp (-t * p) * p ^ r * ∏ i, v i ^ n i‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (pow_nonneg hp _))
    (Finset.prod_nonneg fun i _ => pow_nonneg (hv i) _))]
  calc
    _ ≤ Real.exp (-t * p) * p ^ r * p ^ insertionWeight n :=
      mul_le_mul_of_nonneg_left hprod (mul_nonneg (Real.exp_pos _).le (pow_nonneg hp _))
    _ = Real.exp (-t * p) * p ^ (r + insertionWeight n) := by rw [pow_add, mul_assoc]
    _ ≤ _ := exp_neg_mul_pow_le ht hp _

private def boundedLaplaceIntegrand {k : ℕ} (n : Fin k → ℕ) (r : ℕ) {t : ℝ}
    (ht : 0 < t) : BoundedContinuousFunction (Fin (k + 1) → ℝ) ℝ := by
  let C := ((r + insertionWeight n).factorial : ℝ) / t ^ (r + insertionWeight n)
  have hc : Continuous (clippedLaplaceIntegrand n r t) := by
    unfold clippedLaplaceIntegrand
    fun_prop
  refine BoundedContinuousFunction.mkOfBound ⟨clippedLaplaceIntegrand n r t, hc⟩ (C + C) ?_
  intro x y
  change dist (clippedLaplaceIntegrand n r t x) (clippedLaplaceIntegrand n r t y) ≤ C + C
  rw [dist_eq_norm]
  exact (norm_sub_le _ _).trans (add_le_add
    (clippedLaplaceIntegrand_bound n r ht x) (clippedLaplaceIntegrand_bound n r ht y))

private theorem integrable_boundedContinuous_comp {X Y : Type*} [MeasurableSpace X]
    [PseudoMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure X} [IsFiniteMeasure μ] {u : X → Y} (hu : Measurable u)
    (f : BoundedContinuousFunction Y ℝ) : Integrable (fun x => f (u x)) μ :=
  Integrable.of_bound (f.continuous.measurable.comp hu).aestronglyMeasurable
    ‖f‖ (ae_of_all _ fun x => f.norm_coe_le_norm (u x))

private theorem scaledJacobiLaplaceIntegrand_ae {k : ℕ} (n : Fin k → ℕ) (r N : ℕ)
    (a b : ℝ) {t : ℝ} (ht : 0 < t) :
    (fun x => boundedLaplaceIntegrand n r ht (fun j => scaledJacobiPowerSum (j.val + 1) x))
      =ᵐ[jacobiLaw N a b]
    (fun x => powerSumLaplaceIntegrand n r t (fun j => scaledJacobiPowerSum (j.val + 1) x)) := by
  filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
  let s : Fin N → ℝ := fun j => (N : ℝ) ^ 2 * x j
  have hs (j : Fin N) : 0 < s j := by
    have hN : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
    exact mul_pos (pow_pos hN _) (hx.2 j)
  change clippedLaplaceIntegrand n r t (finitePowerVector (k + 1) s) =
    powerSumLaplaceIntegrand n r t (finitePowerVector (k + 1) s)
  apply clippedLaplaceIntegrand_eq
  · exact nonneg_finitePowerSum _ s fun j => (hs j).le
  · intro i
    exact nonneg_finitePowerSum _ s fun j => (hs j).le
  · intro i
    exact finitePowerSum_le_first_pow s hs (i.val + 1)

private theorem besselLaplaceIntegrand_ae {k : ℕ} (n : Fin k → ℕ) (r : ℕ)
    {a : ℝ} (ha : 0 < a) {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν)
    {t : ℝ} (ht : 0 < t) :
    (fun ω => boundedLaplaceIntegrand n r ht (fun j => besselPowerSum (j.val + 1) ω))
      =ᵐ[ν.toMeasure]
    (fun ω => powerSumLaplaceIntegrand n r t (fun j => besselPowerSum (j.val + 1) ω)) := by
  have hp := ae_besselPoint_strictMono_pos hν (ae_alphaPlus_pos_of_isBesselLaw (by linarith) hν)
  have hsum : ∀ᵐ ω ∂ν.toMeasure, infinitePowerSumENNReal 1 (besselPoint ω) < ∞ :=
    ae_lt_top ((measurable_infinitePowerSumENNReal 1).comp measurable_besselPoint)
      (((bessel_firstInverseMean a ν ha hν).trans_lt ENNReal.ofReal_lt_top).ne)
  filter_upwards [hp, hsum] with ω hω hfin
  change clippedLaplaceIntegrand n r t (infinitePowerVector (k + 1) (besselPoint ω)) =
    powerSumLaplaceIntegrand n r t (infinitePowerVector (k + 1) (besselPoint ω))
  apply clippedLaplaceIntegrand_eq
  · exact ENNReal.toReal_nonneg
  · exact fun i => ENNReal.toReal_nonneg
  · intro i
    change (infinitePowerSumENNReal (i.val + 2) (besselPoint ω)).toReal ≤
      (infinitePowerSumENNReal 1 (besselPoint ω)).toReal ^ (i.val + 2)
    rw [← ENNReal.toReal_pow]
    exact ENNReal.toReal_mono (ENNReal.pow_lt_top hfin).ne
      (infinitePowerSumENNReal_le_first_pow (besselPoint ω) hω.2 (i.val + 1))

/-- For `t > 0`, the mixed Laplace observables, with any additional first-sum
power, pass to the limit under the joint-law convergence in Proposition 2.5. -/
theorem tendsto_powerSumLaplaceIntegrand (hprop : Proposition2_5) {a b : ℝ}
    (ha : 0 < a) (hb : -1 < b) {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν)
    {k : ℕ} (n : Fin k → ℕ) (r : ℕ) {t : ℝ} (ht : 0 < t) :
    (∀ N : ℕ, Integrable (fun x => powerSumLaplaceIntegrand n r t
      (fun j => scaledJacobiPowerSum (j.val + 1) x)) (jacobiLaw N a b)) ∧
    Integrable (fun ω => powerSumLaplaceIntegrand n r t
      (fun j => besselPowerSum (j.val + 1) ω)) ν.toMeasure ∧
    Tendsto (fun N : ℕ => ∫ x, powerSumLaplaceIntegrand n r t
      (fun j => scaledJacobiPowerSum (j.val + 1) x) ∂jacobiLaw N a b) atTop
      (𝓝 (∫ ω, powerSumLaplaceIntegrand n r t
        (fun j => besselPowerSum (j.val + 1) ω) ∂ν.toMeasure)) := by
  let f := boundedLaplaceIntegrand n r ht
  have hN N := scaledJacobiLaplaceIntegrand_ae n r N a b ht
  have hB := besselLaplaceIntegrand_ae n r ha hν ht
  refine ⟨fun N => ?_, ?_, ?_⟩
  · let _ : IsProbabilityMeasure (jacobiLaw N a b) := jacobi_isProbability N a b (by linarith) hb
    have hs : Measurable (fun x : Fin N → ℝ => fun j : Fin (k + 1) =>
        scaledJacobiPowerSum (j.val + 1) x) :=
      (measurable_finitePowerVector N (k + 1)).comp
        (Measurable.of_eval fun j => (measurable_pi_apply j).const_mul _)
    exact (integrable_boundedContinuous_comp hs f).congr (hN N)
  · have hbessel : Measurable (fun ω => fun j : Fin (k + 1) => besselPowerSum (j.val + 1) ω) :=
      (measurable_infinitePowerVector (k + 1)).comp measurable_besselPoint
    exact (integrable_boundedContinuous_comp hbessel f).congr hB
  · have h := (hprop a b ν ha hb hν (k + 1)).1 f
    have hE N := integral_congr_ae (hN N)
    have hE' := integral_congr_ae hB
    simpa only [f, hE, hE'] using h

end SymplecticOrthogonal

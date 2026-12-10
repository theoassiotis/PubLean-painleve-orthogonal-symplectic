module

public import SymplecticOrthogonal.JacobiPartitionOrders

import SymplecticOrthogonal.JacobiPowerSumAssembly
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Moments.MGFAnalytic

/-! Derivatives with additional first-power marks in the positive-time Jacobi recurrence. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

private theorem iteratedDeriv_laplaceIntegral_weighted {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {p w : X → ℝ} (hw : Measurable w) (hw₀ : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hExp : ∀ u : ℝ, 0 < u → Integrable (fun x => Real.exp (-u * p x) * w x) μ)
    (r : ℕ) {t : ℝ} (ht : 0 < t) :
    iteratedDeriv r (fun u => ∫ x, Real.exp (-u * p x) * w x ∂μ) t =
      (-1 : ℝ) ^ r * ∫ x, Real.exp (-t * p x) * p x ^ r * w x ∂μ := by
  let d (x : X) := ENNReal.ofReal (w x)
  let ρ := μ.withDensity d
  have hd : Measurable d := hw.ennreal_ofReal
  have hfin : ∀ᵐ x ∂μ, d x < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hval : ∀ᵐ x ∂μ, (d x).toReal = w x :=
    hw₀.mono fun _ h => ENNReal.toReal_ofReal h
  have hExpSet : Ioi (0 : ℝ) ⊆ integrableExpSet (fun x => -p x) ρ := by
    intro u hu
    change Integrable (fun x => Real.exp (u * -p x)) ρ
    apply (integrable_withDensity_iff_integrable_smul' hd hfin).mpr
    refine (hExp u hu).congr ?_
    filter_upwards [hval] with x hx
    change Real.exp (-u * p x) * w x = (d x).toReal * Real.exp (u * -p x)
    rw [hx, show u * (-p x) = -u * p x by ring, mul_comm]
  have hF : (fun u => ∫ x, Real.exp (-u * p x) * w x ∂μ) = mgf (fun x => -p x) ρ := by
    funext u
    unfold mgf ρ
    rw [integral_withDensity_eq_integral_toReal_smul hd hfin]
    apply integral_congr_ae
    filter_upwards [hval] with x hx
    change Real.exp (-u * p x) * w x = (d x).toReal * Real.exp (u * -p x)
    rw [hx, show u * (-p x) = -u * p x by ring, mul_comm]
  have hmem := interior_maximal hExpSet isOpen_Ioi (show t ∈ Ioi (0 : ℝ) from ht)
  rw [hF, iteratedDeriv_mgf hmem, integral_withDensity_eq_integral_toReal_smul hd hfin,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hval] with x hx
  change (d x).toReal * ((-p x) ^ r * Real.exp (t * -p x)) =
    (-1 : ℝ) ^ r * (Real.exp (-t * p x) * p x ^ r * w x)
  rw [hx, show t * (-p x) = -t * p x by ring, neg_pow]
  ring

/-- The ordinary time derivatives of a finite positive-time mixed moment
insert powers of the scaled first inverse sum. -/
theorem iteratedDeriv_jacobiMixed_eq_listMoment {N k : ℕ} (hN : 0 < N)
    {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (n : Fin k → ℕ) (r : ℕ) :
    iteratedDeriv r (jacobiMixed N a b n) t =
      (-1 : ℝ) ^ r * jacobiNormalizedListMoment N a b (jacobiOrdersWithOne r n) t := by
  let c := (N : ℝ) ^ 2
  let p (x : Fin N → ℝ) := finitePowerSum 1 x / c
  let w := jacobiListProduct (jacobiPartitionOrders n) (N := N)
  let F (u : ℝ) := ∫ x, Real.exp (-u * p x) * w x ∂jacobiLaw N a b
  have hc : 0 < c := sq_pos_of_pos (Nat.cast_pos.mpr hN)
  have hF : jacobiMixed N a b n = fun u => F u / c ^ (∑ i, n i) := by
    funext u
    simp only [jacobiMixed, jacobiMixedIntegrand, scaledJacobiPowerSum_eq (k := 1),
      Nat.mul_one, F, w, p, c, jacobiListProduct_jacobiPartitionOrders, pow_mul]
  have hw : Measurable w := measurable_jacobiListProduct _
  have hw₀ : ∀ᵐ x ∂jacobiLaw N a b, 0 ≤ w x := by
    filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
    simp only [w, jacobiListProduct_jacobiPartitionOrders]
    exact Finset.prod_nonneg fun i _ =>
      pow_nonneg (nonneg_finitePowerSum _ x (fun j => (hx.2 j).le)) _
  have hExp (u : ℝ) (hu : 0 < u) : Integrable (fun x => Real.exp (-u * p x) * w x)
      (jacobiLaw N a b) := by
    have h := integrable_jacobiDampedListProduct (N := N) ha hb (div_pos hu hc)
      (jacobiPartitionOrders n) (jacobiPartitionOrders_positive n)
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    change Real.exp (-(u / c) * finitePowerSum 1 x) * w x = Real.exp (-u * p x) * w x
    congr 2
    unfold p
    ring
  rw [hF, iteratedDeriv_div_const, iteratedDeriv_laplaceIntegral_weighted hw hw₀ hExp r ht,
    mul_div_assoc]
  congr 1
  unfold jacobiNormalizedListMoment jacobiUnscaledListMoment jacobiDampedListProduct
  simp only [jacobiOrdersWithOne_length, jacobiListProduct_jacobiOrdersWithOne]
  change _ = (∫ x, _ ∂jacobiLaw N a b) / c ^ (r + ∑ i, n i)
  rw [pow_add, ← integral_div, ← integral_div]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have htime : -(t / c) * finitePowerSum 1 x = -t * p x := by
    unfold p
    ring
  change Real.exp (-t * p x) * p x ^ r * w x / c ^ (∑ i, n i) =
    Real.exp (-(t / c) * finitePowerSum 1 x) *
      (finitePowerSum 1 x ^ r * ∏ i, finitePowerSum (i.val + 2) x ^ n i) /
      (c ^ r * c ^ (∑ i, n i))
  rw [htime]
  simp only [p, w, jacobiListProduct_jacobiPartitionOrders, div_eq_mul_inv, mul_inv]
  ring

end SymplecticOrthogonal

import ISDE.StateTopology
import InverseWishart.ReciprocalChamber
import SymplecticOrthogonal.BesselScale
import SymplecticOrthogonal.JacobiElementaryLimit
import ExchangeableArrays.NewtonLimits
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! Continuous elementary statistics of the enhanced native Laguerre state.
The first statistic uses the mass coordinate. The ordinary particle sum
recovers that coordinate on exact-mass states. -/

open Finset Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace SymplecticOrthogonal

noncomputable section

theorem laguerreParticle_le_gamma_div (x : ISDE.OmegaPlus) (i : ℕ) :
    (ISDE.particles x).val i ≤ (ISDE.gamma x : ℝ) / (i + 1 : ℕ) := by
  apply (le_div_iff₀ (by positivity : 0 < ((i + 1 : ℕ) : ℝ))).2
  calc
    _ = ∑ _j ∈ range (i + 1), (ISDE.particles x).val i := by
      rw [sum_const, card_range, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ j ∈ range (i + 1), (ISDE.particles x).val j :=
      sum_le_sum fun j hj =>
        (ISDE.particles x).property.1 (Nat.lt_succ_iff.mp (mem_range.mp hj))
    _ ≤ _ := x.property _

private theorem continuous_laguerreParticle (i : ℕ) :
    Continuous (fun x : ISDE.OmegaPlus => (ISDE.particles x).val i) :=
  (continuous_apply i).comp (continuous_subtype_val.comp ISDE.continuous_particles)

theorem continuous_laguerreHigherPowerSum (p : ℕ) (hp : 1 < p) :
    Continuous (fun x : ISDE.OmegaPlus => ∑' i : ℕ, ((ISDE.particles x).val i / 2) ^ p) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let C : ℝ := (ISDE.gamma x : ℝ) + 1
  let U : Set ISDE.OmegaPlus := {y | (ISDE.gamma y : ℝ) < C}
  have hγ : Continuous (fun y : ISDE.OmegaPlus => (ISDE.gamma y : ℝ)) :=
    continuous_subtype_val.comp ISDE.continuous_gamma
  have hU : IsOpen U := isOpen_lt hγ continuous_const
  have hx : x ∈ U := by
    change (ISDE.gamma x : ℝ) < (ISDE.gamma x : ℝ) + 1
    linarith
  have hs : Summable (fun i : ℕ => (C / 2) ^ p * (1 / ((i + 1 : ℕ) : ℝ) ^ p)) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr hp))).mul_left _
  have hc : ContinuousOn (fun y : ISDE.OmegaPlus =>
      ∑' i : ℕ, ((ISDE.particles y).val i / 2) ^ p) U := by
    apply continuousOn_tsum (u := fun i : ℕ => (C / 2) ^ p * (1 / ((i + 1 : ℕ) : ℝ) ^ p))
    · exact fun i => ((continuous_laguerreParticle i).div_const 2 |>.pow p).continuousOn
    · exact hs
    · intro i y hy
      have hnonneg : 0 ≤ (ISDE.particles y).val i / 2 :=
        div_nonneg ((ISDE.particles y).property.2 i) (by norm_num)
      have hbound : (ISDE.particles y).val i / 2 ≤ (C / 2) / (i + 1 : ℕ) := by
        calc
          _ ≤ ((ISDE.gamma y : ℝ) / (i + 1 : ℕ)) / 2 :=
            div_le_div_of_nonneg_right (laguerreParticle_le_gamma_div y i) (by norm_num)
          _ = ((ISDE.gamma y : ℝ) / 2) / (i + 1 : ℕ) := div_right_comm _ _ _
          _ ≤ _ := by gcongr; exact (show (ISDE.gamma y : ℝ) < C from hy).le
      rw [Real.norm_of_nonneg (pow_nonneg hnonneg _), ← div_eq_mul_one_div, ← div_pow]
      exact pow_le_pow_left₀ hnonneg hbound _
  exact hc.continuousAt (hU.mem_nhds hx)

/-- The first power uses the enhanced trace divided by two. Higher powers
use the individual native particles divided by two. -/
def laguerreBoundaryPowerVector (m : ℕ) (x : ISDE.OmegaPlus) (k : Fin m) : ℝ :=
  if k.val = 0 then (ISDE.gamma x : ℝ) / 2
  else ∑' i : ℕ, ((ISDE.particles x).val i / 2) ^ (k.val + 1)

theorem continuous_laguerreBoundaryPowerVector (m : ℕ) :
    Continuous (laguerreBoundaryPowerVector m) := by
  apply continuous_pi
  intro i
  by_cases hi : i.val = 0
  · have hγ : Continuous (fun y : ISDE.OmegaPlus => (ISDE.gamma y : ℝ)) :=
      continuous_subtype_val.comp ISDE.continuous_gamma
    simpa only [laguerreBoundaryPowerVector, ite_eq_left hi] using hγ.div_const 2
  · simpa only [laguerreBoundaryPowerVector, ite_eq_right hi] using
      continuous_laguerreHigherPowerSum (i.val + 1) (by omega)

def laguerreBoundaryElementaryVector (m : ℕ) (x : ISDE.OmegaPlus) : Fin m → ℝ :=
  elementaryFromPowerVector (laguerreBoundaryPowerVector m x)

theorem continuous_laguerreBoundaryElementaryVector (m : ℕ) :
    Continuous (laguerreBoundaryElementaryVector m) :=
  (continuous_elementaryFromPowerVector m).comp (continuous_laguerreBoundaryPowerVector m)

/-- The continuous extended power vector agrees with the actual finite
power vector of inverse-Laguerre eigenvalues after the factor (1/(2N)). -/
theorem laguerreBoundaryPowerVector_embedUnscaled (m : ℕ) {N : ℕ} (x : ISDE.WFin N) :
    laguerreBoundaryPowerVector m (ISDE.embedUnscaled x) =
      fun k => ExchangeableArrays.rowPowerSum (fun i => x.val i / (N : ℝ) / 2) (k.val + 1) := by
  funext k
  unfold laguerreBoundaryPowerVector ExchangeableArrays.rowPowerSum
  by_cases hk : k.val = 0
  · rw [ite_eq_left hk, hk, zero_add, ISDE.gamma_embedUnscaled]
    simp only [pow_one, sum_div]
  · rw [ite_eq_right hk, tsum_eq_sum (s := range N)]
    · rw [← Fin.sum_univ_eq_sum_range]
      exact sum_congr rfl fun j _ => by rw [ISDE.particle_embedUnscaled x j]
    · intro i hi
      have hi' : ¬ i < N := fun h => hi (mem_range.mpr h)
      simp [ISDE.embedUnscaled, ISDE.embedScaled, ISDE.particles, ISDE.pad, hi']

private theorem elementaryFromPowerVector_row {N m : ℕ} (x : Fin N → ℝ) :
    elementaryFromPowerVector (fun k : Fin m => ExchangeableArrays.rowPowerSum x (k.val + 1)) =
      fun k => finiteElementary (k.val + 1) x := by
  funext k
  rw [elementaryFromPowerVector, ExchangeableArrays.newtonYVector_eq_newtonY,
    ExchangeableArrays.newtonY_rowPowerSum]
  change (-1 : ℝ) ^ (k.val + 1) *
      ((-1 : ℝ) ^ (k.val + 1) * ((k.val + 1).factorial : ℝ) * finiteElementary (k.val + 1) x) /
        ((k.val + 1).factorial : ℝ) = _
  have hf : ((k.val + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num,
    one_pow, one_mul, mul_comm ((k.val + 1).factorial : ℝ), mul_div_cancel_right₀ _ hf]

theorem laguerreBoundaryElementaryVector_embedUnscaled (m : ℕ) {N : ℕ} (x : ISDE.WFin N) :
    laguerreBoundaryElementaryVector m (ISDE.embedUnscaled x) =
      fun k => finiteElementary (k.val + 1) (fun i => x.val i / (N : ℝ) / 2) := by
  rw [laguerreBoundaryElementaryVector, laguerreBoundaryPowerVector_embedUnscaled]
  exact elementaryFromPowerVector_row _

private theorem besselPowerSum_eq_native_tsum (p : ℕ) (ω : InverseWishart.Omega) :
    besselPowerSum p ω = ∑' j, (InverseWishart.alphaPlus ω j / 2) ^ p := by
  simp only [besselPowerSum, infinitePowerSum, infinitePowerSumENNReal, besselPoint, inv_div]
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
  refine tsum_congr fun i => ENNReal.toReal_ofReal (pow_nonneg ?_ _)
  exact div_nonneg (ω.property.2.2.1 i) (by norm_num)

/-- Exact mass and agreement of the native rows identify the continuous
extended statistic with the paper's Bessel elementary statistic. -/
theorem laguerreBoundaryElementaryVector_eq_bessel (m : ℕ) (x : ISDE.OmegaPlus)
    (ω : InverseWishart.Omega) (hγ : ISDE.MassIsExact x)
    (hrow : InverseWishart.alphaPlus ω = (ISDE.particles x).val)
    (hpos : ∀ j, 0 < besselPoint ω j) :
    laguerreBoundaryElementaryVector m x = fun k => besselElementary (k.val + 1) ω := by
  have hs : Summable (InverseWishart.alphaPlus ω) := hrow ▸ ISDE.summable_particles x
  have hb : infinitePowerSumENNReal 1 (besselPoint ω) < ∞ := by
    rw [bessel_firstPowerSumENNReal_eq hs]
    exact ENNReal.ofReal_lt_top
  have hvec : laguerreBoundaryPowerVector m x = fun k => besselPowerSum (k.val + 1) ω := by
    funext k
    rw [laguerreBoundaryPowerVector, besselPowerSum_eq_native_tsum, hrow]
    split
    · rename_i hk
      simp only [hk, zero_add, pow_one, tsum_div_const]
      rw [← ISDE.mass, hγ]
    · rfl
  rw [laguerreBoundaryElementaryVector, hvec]
  exact elementaryFromPowerVector_bessel hpos hb

/-- Weak convergence of the enhanced rows tests the joint finite
elementary statistics in their exact normalization. -/
theorem tendsto_laguerreBoundaryElementaryVector_of_weak (r : ∀ n : ℕ,
    ProbabilityMeasure (ISDE.WFin (n + 1))) (μ : ProbabilityMeasure ISDE.OmegaPlus)
    (hweak : Tendsto (fun n => (r n).map ISDE.embedUnscaled) atTop (𝓝 μ))
    (m : ℕ) (f : BoundedContinuousFunction (Fin m → ℝ) ℝ) :
    Tendsto (fun n => ∫ x, f (fun k => finiteElementary (k.val + 1)
      (fun i => x.val i / ((n + 1 : ℕ) : ℝ) / 2)) ∂(r n).toMeasure) atTop
      (𝓝 (∫ x, f (laguerreBoundaryElementaryVector m x) ∂μ.toMeasure)) := by
  let E : C(ISDE.OmegaPlus, Fin m → ℝ) :=
    ⟨laguerreBoundaryElementaryVector m, continuous_laguerreBoundaryElementaryVector m⟩
  have hF := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak (f.compContinuous E)
  have hEq (n : ℕ) :
      (∫ x, f.compContinuous E x ∂((r n).map ISDE.embedUnscaled).toMeasure) =
        ∫ x, f (fun k => finiteElementary (k.val + 1)
          (fun i => x.val i / ((n + 1 : ℕ) : ℝ) / 2)) ∂(r n).toMeasure := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map ISDE.continuous_embedUnscaled.measurable.aemeasurable
      (f.compContinuous E).continuous.aestronglyMeasurable]
    simp only [BoundedContinuousFunction.compContinuous_apply, E, ContinuousMap.coe_mk,
      laguerreBoundaryElementaryVector_embedUnscaled]
  simp_rw [hEq] at hF
  simpa only [E, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk] using hF

theorem finiteElementary_comp_equiv {N : ℕ} (k : ℕ)
    (x : Fin N → ℝ) (e : Equiv.Perm (Fin N)) :
    finiteElementary k (x ∘ e) = finiteElementary k x := by
  unfold finiteElementary
  have he : (Finset.univ : Finset (Fin N)).map e.toEmbedding = Finset.univ := by simp
  conv_rhs => rw [← he, powersetCard_map, sum_map]
  refine sum_congr rfl fun S _ => ?_
  change (∏ j ∈ S, x (e j)) = ∏ j ∈ S.map e.toEmbedding, x j
  rw [prod_map]
  rfl

/-- Elementary vector of a native inverse-Laguerre eigenvalue row at
the normalized scale (1/(2N)). -/
def scaledInverseLaguerreElementaryVector (m : ℕ) {N : ℕ} (x : Fin N → ℝ) (k : Fin m) : ℝ :=
  finiteElementary (k.val + 1) (fun i => x i / (N : ℝ) / 2)

/-- Elementary vector of an ordinary Laguerre row, using
reciprocals of its coordinates multiplied by (N). -/
def scaledLaguerreElementaryVector (m : ℕ) {N : ℕ} (x : Fin N → ℝ) (k : Fin m) : ℝ :=
  finiteElementary (k.val + 1) (fun i => ((N : ℝ) * x i)⁻¹)

theorem finiteElementary_div_const {N : ℕ} (k : ℕ) (x : Fin N → ℝ) (c : ℝ) :
    finiteElementary k (fun i => x i / c) = finiteElementary k x / c ^ k := by
  unfold finiteElementary
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro S hS
  rw [prod_div_distrib, prod_const, (mem_powersetCard.mp hS).2]

theorem scaledInverseLaguerreElementaryVector_eq_div {m N : ℕ} (x : Fin N → ℝ) (k : Fin m) :
    scaledInverseLaguerreElementaryVector m x k =
      finiteElementary (k.val + 1) (fun i => x i / 2) / (N : ℝ) ^ (k.val + 1) := by
  unfold scaledInverseLaguerreElementaryVector
  have heq (i : Fin N) : x i / (N : ℝ) / 2 = x i / 2 / (N : ℝ) :=
    div_right_comm _ _ _
  simp_rw [heq]
  exact finiteElementary_div_const _ _ _

theorem scaledInverseLaguerreElementaryVector_reciprocalReverse (m : ℕ) {N : ℕ}
    (x : Fin N → ℝ) :
    scaledInverseLaguerreElementaryVector m (InverseWishart.reciprocalReverse 2 x) =
      scaledLaguerreElementaryVector m x := by
  funext i
  unfold scaledInverseLaguerreElementaryVector scaledLaguerreElementaryVector
  have hscale (j : Fin N) :
      InverseWishart.reciprocalReverse 2 x j / (N : ℝ) / 2 =
        ((N : ℝ) * x j.rev)⁻¹ := by
    simp only [InverseWishart.reciprocalReverse, div_eq_mul_inv, mul_inv]
    ring
  simp_rw [hscale]
  exact finiteElementary_comp_equiv (i.val + 1) (fun j : Fin N => ((N : ℝ) * x j)⁻¹) Fin.revPerm

theorem elementaryMoment_half_reciprocalReverse {m N : ℕ} (h : Fin m → ℕ) (x : Fin N → ℝ) :
    (∏ k, finiteElementary (k.val + 1) (fun j => InverseWishart.reciprocalReverse 2 x j / 2) ^ h k) =
      elementaryMoment h x := by
  unfold elementaryMoment
  have hscale (j : Fin N) : InverseWishart.reciprocalReverse 2 x j / 2 = (x j.rev)⁻¹ := by
    simp only [InverseWishart.reciprocalReverse, div_eq_mul_inv]
    ring
  simp_rw [hscale]
  apply prod_congr rfl
  intro k _
  exact congrArg (fun z : ℝ => z ^ h k)
    (finiteElementary_comp_equiv (k.val + 1) (fun j : Fin N => (x j)⁻¹) Fin.revPerm)

theorem continuous_scaledInverseLaguerreElementaryVector (m N : ℕ) :
    Continuous (@scaledInverseLaguerreElementaryVector m N) := by
  apply continuous_pi
  intro i
  unfold scaledInverseLaguerreElementaryVector finiteElementary
  exact continuous_finsetSum _ fun S _ =>
    continuous_finsetProd _ fun j _ => ((continuous_apply j).div_const _).div_const _

theorem integral_besselElementaryVector_eq_of_map {μ ν : ProbabilityMeasure InverseWishart.Omega}
    (h : μ.map besselPoint = ν.map besselPoint)
    (m : ℕ) (f : BoundedContinuousFunction (Fin m → ℝ) ℝ) :
    (∫ x, f (fun i => besselElementary (i.val + 1) x) ∂μ.toMeasure) =
      ∫ x, f (fun i => besselElementary (i.val + 1) x) ∂ν.toMeasure := by
  let E (x : ℕ → ℝ) (i : Fin m) : ℝ :=
    ∑' S : {S : Finset ℕ // S.card = i.val + 1}, ∏ j ∈ S.val, (x j)⁻¹
  have hE : Measurable E :=
    Measurable.of_eval fun i => Measurable.tsum fun S =>
      Finset.measurable_prod _ fun j _ => (measurable_pi_apply j).inv
  have hmap : μ.toMeasure.map besselPoint = ν.toMeasure.map besselPoint := by
    simpa only [ProbabilityMeasure.toMeasure_map] using congrArg ProbabilityMeasure.toMeasure h
  have hmeas : Measurable (fun x => f (E x)) := f.continuous.measurable.comp hE
  change (∫ x, f (E (besselPoint x)) ∂μ.toMeasure) =
    ∫ x, f (E (besselPoint x)) ∂ν.toMeasure
  rw [← integral_map measurable_besselPoint.aemeasurable hmeas.aestronglyMeasurable,
    hmap, integral_map measurable_besselPoint.aemeasurable hmeas.aestronglyMeasurable]

end

end SymplecticOrthogonal

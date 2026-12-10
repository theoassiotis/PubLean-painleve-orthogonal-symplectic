module

public import SymplecticOrthogonal.Ensembles
import SymplecticOrthogonal.Proposition2_5
import ExchangeableArrays.NewtonLimits
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Order.Filter.AtTopBot.Finset

/-! Newton's identities and the elementary symmetric limit in Lemma 3.3. -/

open Filter MeasureTheory Set Finset
open scoped Topology ENNReal

public noncomputable section

namespace SymplecticOrthogonal

/-- The elementary coefficients of the scaled Jacobi reciprocal row. -/
@[expose] def scaledJacobiElementary {N : ℕ} (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  finiteElementary k (fun j => ((N : ℝ) ^ 2 * x j)⁻¹)

theorem scaledJacobiElementary_eq {N : ℕ} (l : ℕ) (x : Fin N → ℝ) :
    scaledJacobiElementary l x = finiteElementary l (fun j => (x j)⁻¹) / (N : ℝ) ^ (2 * l) := by
  unfold scaledJacobiElementary finiteElementary
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hc := (Finset.mem_powersetCard.mp hS).2
  rw [pow_mul]
  simp_rw [mul_inv, div_eq_mul_inv]
  rw [Finset.prod_mul_distrib, Finset.prod_const, hc, inv_pow, mul_comm]

@[simp] theorem scaledJacobiElementary_zero {N : ℕ} (x : Fin N → ℝ) :
    scaledJacobiElementary 0 x = 1 := by simp [scaledJacobiElementary, finiteElementary]

@[simp] theorem besselElementary_zero (ω : InverseWishart.Omega) : besselElementary 0 ω = 1 := by
  classical
  unfold besselElementary
  rw [tsum_eq_single ⟨∅, Finset.card_empty⟩]
  · simp
  · intro S hS
    exact (hS (Subtype.ext (Finset.card_eq_zero.mp S.property))).elim

theorem besselElementary_nonneg {ω : InverseWishart.Omega}
    (hω : ∀ j, 0 < besselPoint ω j) (l : ℕ) : 0 ≤ besselElementary l ω :=
  tsum_nonneg fun _ => Finset.prod_nonneg fun j _ => inv_nonneg.mpr (hω j).le

theorem measurable_scaledJacobiElementary (N l : ℕ) :
    Measurable (@scaledJacobiElementary N l) := by
  unfold scaledJacobiElementary finiteElementary
  exact Finset.measurable_sum _ fun s _ =>
    Finset.measurable_prod _ fun j _ => ((measurable_pi_apply j).const_mul _).inv

theorem measurable_besselElementary (l : ℕ) : Measurable (besselElementary l) := by
  unfold besselElementary
  exact Measurable.tsum fun s =>
    Finset.measurable_prod _ fun j _ => ((measurable_pi_apply j).comp measurable_besselPoint).inv

private def elementaryFromPower (q : ℕ → ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * ExchangeableArrays.newtonY q k / (k.factorial : ℝ)

/-- The order-one through order-`m` elementary statistics as continuous functions of
the corresponding power sums. -/
def elementaryFromPowerVector {m : ℕ} (p : Fin m → ℝ) (k : Fin m) : ℝ :=
  (-1 : ℝ) ^ (k.val + 1) * ExchangeableArrays.newtonYVector m p k.succ /
    ((k.val + 1).factorial : ℝ)

theorem continuous_elementaryFromPowerVector (m : ℕ) :
    Continuous (@elementaryFromPowerVector m) := by
  apply continuous_pi
  intro i
  exact (continuous_const.mul ((continuous_apply i.succ).comp
    (ExchangeableArrays.continuous_newtonYVector m))).div_const _

private theorem elementaryFromPowerVector_eq {m : ℕ} (q : ℕ → ℝ) (k : Fin m) :
    elementaryFromPowerVector (fun i => q (i.val + 1)) k = elementaryFromPower q (k.val + 1) := by
  rw [elementaryFromPowerVector, ExchangeableArrays.newtonYVector_eq_newtonY]
  rfl

private theorem elementaryFromPower_row {N : ℕ} (x : Fin N → ℝ) (k : ℕ) :
    elementaryFromPower (ExchangeableArrays.rowPowerSum x) k = finiteElementary k x := by
  unfold elementaryFromPower
  rw [ExchangeableArrays.newtonY_rowPowerSum]
  have hn : (k.factorial : ℝ) ≠ 0 := by positivity
  rw [← mul_assoc, ← mul_assoc, ← mul_pow, show (-1 : ℝ) * -1 = 1 by norm_num,
    one_pow, one_mul, mul_comm (k.factorial : ℝ), mul_div_cancel_right₀ _ hn]
  rfl

theorem elementaryFromPowerVector_scaledJacobi {N m : ℕ} (x : Fin N → ℝ) :
    elementaryFromPowerVector (fun k : Fin m => scaledJacobiPowerSum (k.val + 1) x) =
        fun k : Fin m => scaledJacobiElementary (k.val + 1) x := by
  funext k
  let z : Fin N → ℝ := fun j => ((N : ℝ) ^ 2 * x j)⁻¹
  change elementaryFromPowerVector (fun i => ExchangeableArrays.rowPowerSum z (i.val + 1)) k =
    finiteElementary (k.val + 1) z
  rw [elementaryFromPowerVector_eq, elementaryFromPower_row]

private theorem finiteElementary_prefix_eq_sum (z : ℕ → ℝ) (n k : ℕ) :
    finiteElementary k (fun j : Fin n => z j.val) =
      ∑ S ∈ (range n).powersetCard k, ∏ j ∈ S, z j := by
  have h : (Finset.univ : Finset (Fin n)).map Fin.valEmbedding = range n := by
    rw [Fin.map_valEmbedding_univ, Nat.Iio_eq_range]
  rw [← h, Finset.powersetCard_map, Finset.sum_map]
  unfold finiteElementary
  exact Finset.sum_congr rfl fun S _ => by
    change (∏ j ∈ S, z j.val) = ∏ j ∈ S.map Fin.valEmbedding, z j
    rw [Finset.prod_map]
    rfl

private theorem tendsto_finiteElementary_prefix (z : ℕ → ℝ) (hz : ∀ j, 0 ≤ z j)
    (hsz : Summable z) (k : ℕ) :
    Tendsto (fun n : ℕ => finiteElementary k (fun j : Fin n => z j.val)) atTop
      (𝓝 (∑' S : {S : Finset ℕ // S.card = k}, ∏ j ∈ S.val, z j)) := by
  let A := {S : Finset ℕ // S.card = k}
  let D (n : ℕ) : Finset A :=
    ((range n).powerset).preimage Subtype.val Subtype.val_injective.injOn
  have hD : Tendsto D atTop atTop :=
    (tendsto_finset_preimage_atTop_atTop Subtype.val_injective).comp
      (tendsto_finset_powerset_atTop_atTop.comp tendsto_finset_range)
  have hs : Summable (fun S : A => ∏ j ∈ S.val, z j) :=
    (summable_finsetProd_of_summable_nonneg hz hsz).subtype _
  have ht := hs.hasSum.comp hD
  have hmap (n : ℕ) : (D n).map ⟨Subtype.val, Subtype.val_injective⟩ = (range n).powersetCard k := by
    ext S
    simp only [D, Finset.mem_map, Function.Embedding.coeFn_mk, Finset.mem_preimage,
      Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact ⟨hs, s.property⟩
    · rintro ⟨hS, hcard⟩
      exact ⟨⟨S, hcard⟩, hS, rfl⟩
  refine ht.congr fun n => ?_
  rw [finiteElementary_prefix_eq_sum, ← hmap, Finset.sum_map]
  rfl

private theorem summable_nonneg_of_tsum_ofReal_lt_top {z : ℕ → ℝ} (hz : ∀ j, 0 ≤ z j)
    (h : (∑' j, ENNReal.ofReal (z j)) < ∞) : Summable z := by
  have hs := ENNReal.summable_toNNReal_of_tsum_ne_top h.ne
  have ht := NNReal.summable_coe.mpr hs
  exact ht.congr fun j => by
    change (ENNReal.ofReal (z j)).toReal = z j
    exact ENNReal.toReal_ofReal (hz j)

private theorem infinitePowerSum_eq_tsum {k : ℕ} {x : ℕ → ℝ} (hx : ∀ j, 0 < x j)
    (hfin : infinitePowerSumENNReal k x < ∞) :
    Summable (fun j => (x j)⁻¹ ^ k) ∧ infinitePowerSum k x = ∑' j, (x j)⁻¹ ^ k := by
  have hnn (j : ℕ) : 0 ≤ (x j)⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr (hx j).le) _
  have hs := summable_nonneg_of_tsum_ofReal_lt_top hnn hfin
  refine ⟨hs, ?_⟩
  rw [infinitePowerSum, infinitePowerSumENNReal, ← ENNReal.ofReal_tsum_of_nonneg hnn hs,
    ENNReal.toReal_ofReal (tsum_nonneg hnn)]

theorem elementaryFromPowerVector_bessel {m : ℕ} {ω : InverseWishart.Omega}
    (hp : ∀ j, 0 < besselPoint ω j)
    (hf : infinitePowerSumENNReal 1 (besselPoint ω) < ∞) :
    elementaryFromPowerVector (fun k : Fin m => besselPowerSum (k.val + 1) ω) =
      fun k : Fin m => besselElementary (k.val + 1) ω := by
  let x := besselPoint ω
  let z (j : ℕ) := (x j)⁻¹
  have hnn (j : ℕ) : 0 ≤ z j := inv_nonneg.mpr (hp j).le
  have hs : Summable z := by simpa only [z, pow_one] using (infinitePowerSum_eq_tsum hp hf).1
  funext k
  have hE := tendsto_finiteElementary_prefix z hnn hs (k.val + 1)
  have hP (j : ℕ) (hj : 1 ≤ j) :
      Tendsto (fun n : ℕ => ExchangeableArrays.rowPowerSum (fun l : Fin n => z l.val) j)
        atTop (𝓝 (besselPowerSum j ω)) := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    have hfin : infinitePowerSumENNReal (i+1) x < ∞ :=
      (infinitePowerSumENNReal_le_first_pow x hp i).trans_lt (ENNReal.pow_lt_top hf)
    obtain ⟨hS, hEq⟩ := infinitePowerSum_eq_tsum hp hfin
    change Tendsto _ atTop (𝓝 (infinitePowerSum (i+1) x))
    rw [hEq]
    simpa only [ExchangeableArrays.rowPowerSum, ← Fin.sum_univ_eq_sum_range, z]
      using hS.hasSum.tendsto_sum_nat
  have hN := ExchangeableArrays.tendsto_newtonY (d := k.val + 1)
    (q := fun n : ℕ => ExchangeableArrays.rowPowerSum (fun l : Fin n => z l.val))
    (Q := fun j => besselPowerSum j ω) (fun j hj _ => hP j hj)
  have hEN := (hN.const_mul ((-1 : ℝ) ^ (k.val + 1))).div_const ((k.val + 1).factorial : ℝ)
  change Tendsto (fun n : ℕ => elementaryFromPower
      (ExchangeableArrays.rowPowerSum (fun l : Fin n => z l.val)) (k.val + 1))
    atTop (𝓝 (elementaryFromPower (fun j => besselPowerSum j ω) (k.val + 1))) at hEN
  simp only [elementaryFromPower_row] at hEN
  rw [elementaryFromPowerVector_eq (fun j => besselPowerSum j ω)]
  exact tendsto_nhds_unique hEN hE

/-- Lemma 3.3 jointly for the elementary symmetric functions through any fixed order. -/
theorem tendsto_jacobi_elementaryVector (a b : ℝ) (ha : 0 < a) (hb : -1 < b)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν) (m : ℕ)
    (f : BoundedContinuousFunction (Fin m → ℝ) ℝ) :
    Tendsto (fun N : ℕ => ∫ x, f (fun k : Fin m => scaledJacobiElementary (k.val + 1) x)
      ∂jacobiLaw N a b) atTop
      (𝓝 (∫ ω, f (fun k : Fin m => besselElementary (k.val + 1) ω) ∂ν.toMeasure)) := by
  have hp : ∀ᵐ ω ∂ν.toMeasure, ∀ j, 0 < besselPoint ω j :=
    (ae_besselPoint_strictMono_pos hν (ae_alphaPlus_pos_of_isBesselLaw (by linarith) hν)).mono
      fun _ h => h.2
  have hf : ∀ᵐ ω ∂ν.toMeasure, infinitePowerSumENNReal 1 (besselPoint ω) < ∞ := by
    apply ae_lt_top ((measurable_infinitePowerSumENNReal 1).comp measurable_besselPoint)
    change (∫⁻ ω, infinitePowerSumENNReal 1 (besselPoint ω) ∂ν.toMeasure) ≠ ∞
    rw [bessel_firstInverseMean a ν ha hν]
    exact ENNReal.ofReal_ne_top
  have hB : ∀ᵐ ω ∂ν.toMeasure,
      elementaryFromPowerVector (fun k : Fin m => besselPowerSum (k.val + 1) ω) =
        fun k : Fin m => besselElementary (k.val + 1) ω := by
    filter_upwards [hp,hf] with ω hp hf
    exact elementaryFromPowerVector_bessel hp hf
  let E : C(Fin m → ℝ, Fin m → ℝ) :=
    ⟨elementaryFromPowerVector, continuous_elementaryFromPowerVector m⟩
  have h := (proposition2_5 a b ν ha hb hν m).1 (f.compContinuous E)
  have hE : (∫ ω, f.compContinuous E (fun k : Fin m => besselPowerSum (k.val + 1) ω) ∂ν.toMeasure) =
      ∫ ω, f (fun k : Fin m => besselElementary (k.val + 1) ω) ∂ν.toMeasure :=
    integral_congr_ae (hB.mono fun _ hw => congrArg f hw)
  rw [hE] at h
  simpa only [E, BoundedContinuousFunction.compContinuous_apply, ContinuousMap.coe_mk,
    elementaryFromPowerVector_scaledJacobi] using h

end SymplecticOrthogonal

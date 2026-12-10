module

public import SymplecticOrthogonal.Corollary1_7

import SymplecticOrthogonal.JacobiHankelEntry
import SymplecticOrthogonal.JacobiFirstMean
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The four finite identities used to take the low-order limits in Corollary 1.7. -/

open Filter Function MeasureTheory Set
open scoped Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

private def reciprocalProductWeight {N : ℕ} (a b s : ℝ)
    (e : Fin N → ℕ) (x : Fin N → ℝ) : ℝ :=
  ∏ j, jacobiReciprocalWeight (a - e j) b s (x j)

private def shiftedReciprocalFluxDeriv {N : ℕ} (a b s : ℝ)
    (e : Fin N → ℕ) (i : Fin N) (k : ℕ) (x : Fin N → ℝ) : ℝ :=
  let W (q : ℕ) := reciprocalProductWeight a b s (e + Pi.single i q) x
  let c : ℝ := a - (e i + k : ℕ)
  (1 - x i) * jacobiVandermondePartial i x * W k +
    InverseWishart.vandermonde x ^ 2 *
      (c * (W (k + 1) - W k) - (b + 1) * W k + s * (W (k + 2) - W (k + 1)))

private theorem mul_continuous_integrableOn {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {U K : Set X}
    (hU : MeasurableSet U) (hK : IsCompact K) (hUK : U ⊆ K)
    {f g : X → ℝ} (hf : IntegrableOn f U μ) (hg : Continuous g) :
    IntegrableOn (fun x => g x * f x) U μ := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hg.norm.continuousOn
  exact hf.bdd_mul hg.measurable.aestronglyMeasurable <|
    (ae_restrict_mem hU).mono fun x hx => hC ⟨x, hUK hx, rfl⟩

private theorem integrableOn_reciprocalProductWeight {N : ℕ} (a : ℝ) {b s : ℝ}
    (hb : -1 < b) (hs : 0 < s) (e : Fin N → ℕ) :
    IntegrableOn (reciprocalProductWeight a b s e) (jacobiChamber N) := by
  let U : Set (Fin N → ℝ) := Set.univ.pi fun _ => Ioo (0 : ℝ) 1
  have hC : jacobiChamber N ⊆ U := fun _ hx i _ => hx.2 i
  refine IntegrableOn.mono_set ?_ hC
  change Integrable _ (volume.restrict (Set.univ.pi fun _ : Fin N => Ioo (0 : ℝ) 1))
  rw [volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod fun i => integrableOn_jacobiReciprocalWeight (a - e i) hb hs

private theorem integrableOn_shiftedReciprocalFluxDeriv {N : ℕ} (a : ℝ)
    {b s : ℝ} (hb : -1 < b) (hs : 0 < s) (e : Fin N → ℕ) (i : Fin N) (k : ℕ) :
    IntegrableOn (shiftedReciprocalFluxDeriv a b s e i k) (jacobiChamber N) := by
  let W (q : ℕ) := reciprocalProductWeight a b s (e + Pi.single i q)
  let c : ℝ := a - (e i + k : ℕ)
  have hw (q : ℕ) : IntegrableOn (W q) (jacobiChamber N) :=
    integrableOn_reciprocalProductWeight a hb hs _
  have hd : IntegrableOn (fun x => c * (W (k + 1) x - W k x) -
      (b + 1) * W k x + s * (W (k + 2) x - W (k + 1) x)) (jacobiChamber N) :=
    ((((hw (k + 1)).sub (hw k)).const_mul c).sub ((hw k).const_mul (b + 1))).add
      (((hw (k + 2)).sub (hw (k + 1))).const_mul s)
  have hmul {f g : (Fin N → ℝ) → ℝ} (hf : IntegrableOn f (jacobiChamber N))
      (hg : Continuous g) : IntegrableOn (fun x => g x * f x) (jacobiChamber N) :=
    mul_continuous_integrableOn (measurableSet_jacobiChamber N)
      (isCompact_univ_pi fun _ => isCompact_Icc)
      (fun _ hx j _ => Ioo_subset_Icc_self (hx.2 j)) hf hg
  have hV : Continuous (fun x : Fin N → ℝ => InverseWishart.vandermonde x ^ 2) := by
    unfold InverseWishart.vandermonde
    fun_prop
  have hp : Continuous (fun x : Fin N → ℝ => (1 - x i) * jacobiVandermondePartial i x) := by
    unfold jacobiVandermondePartial jacobiGap
    fun_prop
  exact (hmul (hw k) hp).add (hmul hd hV)

private theorem reciprocalProductWeight_update {N : ℕ} (a b s : ℝ)
    (e : Fin N → ℕ) (i : Fin N) (x : Fin N → ℝ) (k : ℕ) (y : ℝ) :
    reciprocalProductWeight a b s (e + Pi.single i k) (Function.update x i y) =
      (∏ j ∈ Finset.univ.erase i, jacobiReciprocalWeight (a - e j) b s (x j)) *
      jacobiReciprocalWeight (a - (e i + k : ℕ)) b s y := by
  unfold reciprocalProductWeight
  rw [← Finset.prod_erase_mul Finset.univ _ (Finset.mem_univ i)]
  simp only [Pi.add_apply, Pi.single_eq_same, Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    have hji := Finset.ne_of_mem_erase hj
    simp [Pi.single_eq_of_ne hji, Function.update_of_ne hji]

private theorem vandermondeSq_update_eq_zero {N : ℕ} {x : Fin N → ℝ}
    {i j : Fin N} {y : ℝ} (hji : j ≠ i) (hj : x j = y) :
    InverseWishart.vandermonde (Function.update x i y) ^ 2 = 0 := by
  have heq : Function.update x i y j = Function.update x i y i := by
    simp [Function.update_of_ne hji, hj]
  unfold InverseWishart.vandermonde
  rcases lt_or_gt_of_ne hji with hj₁ | hj₁
  · rw [Finset.prod_eq_zero (i := (j, i)) (by simp [InverseWishart.indexPairs, hj₁])
      (sub_eq_zero.mpr heq)]
    norm_num
  · rw [Finset.prod_eq_zero (i := (i, j)) (by simp [InverseWishart.indexPairs, hj₁])
      (sub_eq_zero.mpr heq.symm)]
    norm_num

private theorem jacobiReciprocalWeight_continuousAt (c d s : ℝ) {y : ℝ}
    (hy : y ∈ Ioo 0 1) : ContinuousAt (jacobiReciprocalWeight c d s) y := by
  have h1 : ContinuousAt (fun v : ℝ => v ^ c) y :=
    continuousAt_id.rpow_const (Or.inl hy.1.ne')
  have h2 : ContinuousAt (fun v : ℝ => (1 - v) ^ d) y :=
    (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (sub_pos.mpr hy.2).ne')
  have h3 : ContinuousAt (fun v : ℝ => Real.exp (-s / v)) y :=
    (continuousAt_const.div continuousAt_id hy.1.ne').rexp
  exact (h1.mul h2).mul h3

private theorem jacobiReciprocalWeight_right_succ (c d s : ℝ) {y : ℝ} (hy : y < 1) :
    jacobiReciprocalWeight c (d + 1) s y = (1 - y) * jacobiReciprocalWeight c d s y := by
  unfold jacobiReciprocalWeight
  rw [Real.rpow_add_one (sub_pos.mpr hy).ne']
  ring

/-- Each monomial-weighted tilted Jacobi coordinate flux integrates to zero. -/
private theorem integral_shiftedReciprocalFluxDeriv_eq_zero {N : ℕ}
    (a : ℝ) {b s : ℝ} (hb : -1 < b) (hs : 0 < s) (e : Fin N → ℕ) (i : Fin N) (k : ℕ) :
    (∫ x in jacobiChamber N, shiftedReciprocalFluxDeriv a b s e i k x) = 0 := by
  refine integral_jacobiChamber_eq_zero_of_fibers i (integrableOn_shiftedReciprocalFluxDeriv a hb hs e i k)
    fun x => ?_
  by_cases h : ∃ y, Function.update x i y ∈ jacobiChamber N
  · obtain ⟨l, u, hl, hlu, hu, hL, hU, hFiber⟩ := jacobiFiber_interval i x h
    rw [setIntegral_congr_set hFiber]
    rcases hlu.eq_or_lt with hEq | hlu
    · simp [hEq]
    let c : ℝ := a - (e i + k : ℕ)
    let w (q : ℝ) := jacobiReciprocalWeight q b s
    let W := ∏ j ∈ Finset.univ.erase i, jacobiReciprocalWeight (a - e j) b s (x j)
    let V (y : ℝ) := InverseWishart.vandermonde (Function.update x i y) ^ 2
    let D (y : ℝ) := jacobiVandermondePartial i (Function.update x i y)
    let g (y : ℝ) := c * (w (c - 1) y - w c y) - (b + 1) * w c y +
      s * (w (c - 2) y - w (c - 1) y)
    let f (y : ℝ) := (1 - y) * D y * w c y + V y * g y
    have hSub : Ioo l u ⊆ Ioo (0 : ℝ) 1 :=
      fun _ hy => ⟨hl.trans_lt hy.1, hy.2.trans_le hu⟩
    have hC (r : ℕ) : a - ((e i + (k + r) : ℕ) : ℝ) = c - r := by
      simp only [c, Nat.cast_add]
      ring
    have hF (y : ℝ) : shiftedReciprocalFluxDeriv a b s e i k (Function.update x i y) =
        W * f y := by
      simp only [shiftedReciprocalFluxDeriv, reciprocalProductWeight_update, W, f, V, D, g,
        Function.update_self, hC 1, hC 2, c, w, Nat.cast_one, Nat.cast_ofNat]
      ring
    simp_rw [hF, integral_const_mul]
    suffices hz : ∫ y in Ioo l u, f y = 0 by rw [hz, mul_zero]
    have hV : Continuous V := by
      unfold V InverseWishart.vandermonde
      fun_prop
    have hD : Continuous D := by
      unfold D jacobiVandermondePartial jacobiGap
      fun_prop
    have hVderiv (y : ℝ) : HasDerivAt V (D y) y := by
      simpa only [V, D, Function.update_self, Function.update_idem] using
        hasDerivAt_jacobiVandermonde i (Function.update x i y)
    have hderiv (y : ℝ) (hy : y ∈ Ioo l u) :
        HasDerivAt (fun z => jacobiReciprocalWeight c (b + 1) s z * V z) (f y) y := by
      convert (hasDerivAt_jacobiReciprocalFlux (c := c) (b := b) (t := s) (hSub hy)).mul
        (hVderiv y) using 1
      rw [jacobiReciprocalWeight_right_succ c b s (hSub hy).2]
      unfold f g w
      ring
    have hI (q : ℝ) : IntegrableOn (w q) (Ioo l u) :=
      (integrableOn_jacobiReciprocalWeight q hb hs).mono_set hSub
    have hg : IntegrableOn g (Ioo l u) :=
      ((((hI (c - 1)).sub (hI c)).const_mul c).sub ((hI c).const_mul (b + 1))).add
        (((hI (c - 2)).sub (hI (c - 1))).const_mul s)
    have hm {f g : ℝ → ℝ} (hf : IntegrableOn f (Ioo l u)) (hg : Continuous g) :
        IntegrableOn (fun y => g y * f y) (Ioo l u) :=
      mul_continuous_integrableOn measurableSet_Ioo isCompact_Icc
        (hSub.trans Ioo_subset_Icc_self) hf hg
    have hfI : IntegrableOn f (Ioo l u) :=
      (hm (hI c) ((continuous_const.sub continuous_id).mul hD)).add (hm hg hV)
    have h_l : Tendsto (fun y => jacobiReciprocalWeight c (b + 1) s y * V y) (𝓝[>] l) (𝓝 0) := by
      by_cases hl0 : l = 0
      · subst l
        simpa only [zero_mul] using
          (tendsto_jacobiReciprocalFlux_zero c b s hs).mul (hV.continuousWithinAt (x := 0))
      · obtain ⟨j, hj, hjl⟩ := hL.resolve_left hl0
        have h0 : V l = 0 := vandermondeSq_update_eq_zero hj.ne hjl
        have hW := jacobiReciprocalWeight_continuousAt c (b + 1) s
          (show l ∈ Ioo 0 1 from ⟨lt_of_le_of_ne hl (Ne.symm hl0), hlu.trans_le hu⟩)
        have hWL : Tendsto (jacobiReciprocalWeight c (b + 1) s) (𝓝[>] l)
            (𝓝 (jacobiReciprocalWeight c (b + 1) s l)) := hW.continuousWithinAt
        simpa only [h0, mul_zero] using hWL.mul (hV.continuousWithinAt (x := l))
    have h_u : Tendsto (fun y => jacobiReciprocalWeight c (b + 1) s y * V y) (𝓝[<] u) (𝓝 0) := by
      by_cases hu1 : u = 1
      · subst u
        simpa only [zero_mul] using
          (tendsto_jacobiReciprocalFlux_one c (t := s) hb).mul (hV.continuousWithinAt (x := 1))
      · obtain ⟨j, hj, hju⟩ := hU.resolve_left hu1
        have h0 : V u = 0 := vandermondeSq_update_eq_zero hj.ne' hju
        have hW := jacobiReciprocalWeight_continuousAt c (b + 1) s
          (show u ∈ Ioo 0 1 from ⟨hl.trans_lt hlu, lt_of_le_of_ne hu hu1⟩)
        have hWU : Tendsto (jacobiReciprocalWeight c (b + 1) s) (𝓝[<] u)
            (𝓝 (jacobiReciprocalWeight c (b + 1) s u)) := hW.continuousWithinAt
        simpa only [h0, mul_zero] using hWU.mul (hV.continuousWithinAt (x := u))
    have hzero := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlu hderiv
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlu.le).mpr hfI) h_l h_u
    simpa only [intervalIntegral.integral_of_le hlu.le, integral_Ioc_eq_integral_Ioo, sub_self] using hzero
  · have hEmpty : {y | Function.update x i y ∈ jacobiChamber N} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun y hy => h ⟨y, hy⟩
    rw [hEmpty, setIntegral_empty]

private def reciprocalMonomial {N : ℕ} (e : Fin N → ℕ) (x : Fin N → ℝ) : ℝ :=
  ∏ i, (x i)⁻¹ ^ e i

private theorem reciprocalMonomial_single {N : ℕ} (j : Fin N) (r : ℕ) (x : Fin N → ℝ) :
    reciprocalMonomial (Pi.single j r) x = (x j)⁻¹ ^ r := by
  unfold reciprocalMonomial
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem reciprocalMonomial_add_single {N : ℕ} (e : Fin N → ℕ)
    (i : Fin N) (k : ℕ) (x : Fin N → ℝ) :
    reciprocalMonomial (e + Pi.single i k) x =
      reciprocalMonomial e x * (x i)⁻¹ ^ k := by
  rw [← reciprocalMonomial_single i k x]
  simp only [reciprocalMonomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

private def reciprocalJacobiBaseWeight {N : ℕ} (a b s : ℝ) (x : Fin N → ℝ) : ℝ :=
  (∏ j, jacobiWeight a b (x j)) * Real.exp (-s * finitePowerSum 1 x)

private theorem reciprocalProductWeight_eq {N : ℕ} (a b s : ℝ)
    (e : Fin N → ℕ) {x : Fin N → ℝ} (hx : ∀ i, 0 < x i) :
    reciprocalProductWeight a b s e x = reciprocalJacobiBaseWeight a b s x * reciprocalMonomial e x := by
  unfold reciprocalProductWeight reciprocalJacobiBaseWeight reciprocalMonomial
  have hexp : (∏ j, Real.exp (-s * (x j)⁻¹)) =
      Real.exp (-s * finitePowerSum 1 x) := by
    rw [← Real.exp_sum, finitePowerSum]
    simp only [pow_one, Finset.mul_sum]
  rw [← hexp, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  simp only [jacobiReciprocalWeight, jacobiWeight, div_eq_mul_inv]
  rw [Real.rpow_sub (hx j) a (e j), Real.rpow_natCast, inv_pow]
  simp only [Real.rpow_eq_pow]
  ring

private theorem shiftedReciprocalFluxDeriv_eq {N : ℕ} (a b s : ℝ)
    (e : Fin N → ℕ) (i : Fin N) (k : ℕ) {x : Fin N → ℝ} (hx : ∀ j, 0 < x j) :
    let v := (x i)⁻¹
    let c : ℝ := a - (e i + k : ℕ)
    shiftedReciprocalFluxDeriv a b s e i k x =
      (reciprocalJacobiBaseWeight a b s x * reciprocalMonomial e x) *
        ((1 - x i) * v ^ k * jacobiVandermondePartial i x +
          InverseWishart.vandermonde x ^ 2 *
            (c * (v ^ (k + 1) - v ^ k) - (b + 1) * v ^ k + s * (v ^ (k + 2) - v ^ (k + 1)))) := by
  dsimp only [shiftedReciprocalFluxDeriv]
  simp only [reciprocalProductWeight_eq a b s _ hx, reciprocalMonomial_add_single]
  ring

private def jacobiWardBase {N : ℕ} (a b s : ℝ) (x : Fin N → ℝ) : ℝ :=
  a * finitePowerSum 1 x - (N : ℝ) * (N + a + b) +
    s * (finitePowerSum 2 x - finitePowerSum 1 x)

private theorem sum_shiftedReciprocalFluxDeriv_zeroShift {N : ℕ} (a b s : ℝ)
    (e : Fin N → ℕ) {x : Fin N → ℝ} (hx : ∀ j, 0 < x j) :
    (∑ i, shiftedReciprocalFluxDeriv a b s e i 0 x) =
      realJacobiDensity N a b x * (Real.exp (-s * finitePowerSum 1 x) *
        reciprocalMonomial e x *
        (jacobiWardBase a b s x - ∑ i, (e i : ℝ) * ((x i)⁻¹ - 1))) := by
  have hcoef :
      (∑ i, ((a - (e i : ℝ)) * ((x i)⁻¹ - 1) - (b + 1) +
        s * ((x i)⁻¹ ^ 2 - (x i)⁻¹))) =
      a * finitePowerSum 1 x - (N : ℝ) * (a + b + 1) +
        s * (finitePowerSum 2 x - finitePowerSum 1 x) - ∑ i, (e i : ℝ) * ((x i)⁻¹ - 1) := by
    calc
      _ = ∑ i, ((a * (x i)⁻¹ - (a + b + 1)) +
          s * ((x i)⁻¹ ^ 2 - (x i)⁻¹) - (e i : ℝ) * ((x i)⁻¹ - 1)) := by
        exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, finitePowerSum, pow_one]
        ring
  simp only [shiftedReciprocalFluxDeriv_eq a b s e _ _ hx, pow_zero, zero_add, pow_one, mul_one,
    Nat.add_zero]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, sum_jacobiVandermondePartial, hcoef]
  unfold reciprocalJacobiBaseWeight realJacobiDensity jacobiWardBase
  ring

private theorem twice_sum_indexPairs_mul {N : ℕ} (v : Fin N → ℝ) :
    (2 : ℝ) * (∑ p ∈ InverseWishart.indexPairs N, v p.1 * v p.2) =
      (∑ i, v i) ^ 2 - ∑ i, v i ^ 2 := by
  classical
  let h (p : Fin N × Fin N) := v p.1 * v p.2
  let lt (p : Fin N × Fin N) := if p.1 < p.2 then h p else 0
  let gt (p : Fin N × Fin N) := if p.2 < p.1 then h p else 0
  let eq (p : Fin N × Fin N) := if p.1 = p.2 then h p else 0
  have hlt : (∑ p, lt p) = ∑ p ∈ InverseWishart.indexPairs N, h p := by
    simp [InverseWishart.indexPairs, Finset.sum_filter, lt]
  have hgt : (∑ p, gt p) = ∑ p, lt p := by
    calc
      _ = ∑ p, gt (Equiv.prodComm (Fin N) (Fin N) p) :=
        (Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N)) gt).symm
      _ = _ := Finset.sum_congr rfl fun p _ => by simp [gt, lt, h, mul_comm]
  have heq : (∑ p, eq p) = ∑ i, v i ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp [eq, h, pow_two]
  have hall : (∑ p, h p) = (∑ i, v i) ^ 2 := by
    rw [Fintype.sum_prod_type, pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    change (∑ j, v i * v j) = v i * ∑ j, v j
    rw [Finset.mul_sum]
  have hsplit : (∑ p, h p) = (∑ p, lt p) + (∑ p, gt p) + ∑ p, eq p := by
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    rcases lt_trichotomy p.1 p.2 with hp | hp | hp
    · simp [lt, gt, eq, hp, hp.ne, not_lt_of_ge hp.le]
    · simp [lt, gt, eq, hp]
    · simp [lt, gt, eq, hp, hp.ne', not_lt_of_ge hp.le]
  rw [hgt, hlt, heq, hall] at hsplit
  linear_combination -hsplit

private theorem sum_inv_mul_jacobiVandermondePartial {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) :
    (∑ i, (1 - x i) * (x i)⁻¹ * jacobiVandermondePartial i x) =
      -(finitePowerSum 1 x ^ 2 - finitePowerSum 2 x) * InverseWishart.vandermonde x ^ 2 := by
  classical
  let v (i : Fin N) := (x i)⁻¹
  have hpairs :
      (2 : ℝ) * (∑ p ∈ InverseWishart.indexPairs N, v p.1 * v p.2) =
        finitePowerSum 1 x ^ 2 - finitePowerSum 2 x := by
    simpa only [finitePowerSum, v, pow_one] using twice_sum_indexPairs_mul v
  have hpair (p : Fin N × Fin N) :
      (∑ i, ((1 - x i) * v i) * jacobiGapSlope i p) =
        -jacobiGap x p * (v p.1 * v p.2) := by
    simp only [jacobiGapSlope, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, jacobiGap, v]
    field_simp [(hx p.1).ne', (hx p.2).ne']
    ring
  unfold jacobiVandermondePartial
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ p ∈ InverseWishart.indexPairs N,
        (∏ q ∈ (InverseWishart.indexPairs N).erase p, jacobiGap x q ^ 2) *
          (2 * jacobiGap x p * ∑ i, ((1 - x i) * v i) * jacobiGapSlope i p) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl ?_
      intro i _
      dsimp only [v]
      ring
    _ = ∑ p ∈ InverseWishart.indexPairs N,
        (-2 * InverseWishart.vandermonde x ^ 2) * (v p.1 * v p.2) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hpair]
      have hE := Finset.prod_erase_mul _ (fun q => jacobiGap x q ^ 2) hp
      rw [show InverseWishart.vandermonde x ^ 2 =
        ∏ q ∈ InverseWishart.indexPairs N, jacobiGap x q ^ 2 by
          simp [InverseWishart.vandermonde, jacobiGap, ← Finset.prod_pow], ← hE]
      ring
    _ = _ := by rw [← Finset.mul_sum, ← hpairs]; ring

private theorem sum_shiftedReciprocalFluxDeriv_firstShift {N : ℕ} (a b s : ℝ)
    {x : Fin N → ℝ} (hx : ∀ j, 0 < x j) :
    (∑ i, shiftedReciprocalFluxDeriv a b s 0 i 1 x) =
      realJacobiDensity N a b x * (Real.exp (-s * finitePowerSum 1 x) *
        ((a - s) * finitePowerSum 2 x - (a + b) * finitePowerSum 1 x -
          finitePowerSum 1 x ^ 2 + s * finitePowerSum 3 x)) := by
  have hcoef :
      (∑ i, ((a - 1) * ((x i)⁻¹ ^ 2 - (x i)⁻¹) - (b + 1) * (x i)⁻¹ +
        s * ((x i)⁻¹ ^ 3 - (x i)⁻¹ ^ 2))) =
      (a - 1 - s) * finitePowerSum 2 x - (a + b) * finitePowerSum 1 x +
        s * finitePowerSum 3 x := by
    calc
      _ = ∑ i, ((a - 1 - s) * (x i)⁻¹ ^ 2 - (a + b) * (x i)⁻¹ +
          s * (x i)⁻¹ ^ 3) := Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          finitePowerSum, pow_one]
  simp only [shiftedReciprocalFluxDeriv_eq a b s 0 _ _ hx, pow_one, Pi.zero_apply, zero_add,
    Nat.cast_one, reciprocalMonomial, pow_zero, Finset.prod_const_one, mul_one]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_inv_mul_jacobiVandermondePartial hx, hcoef]
  unfold reciprocalJacobiBaseWeight realJacobiDensity
  ring

private theorem integral_jacobiLaw_eq_zero_of_finite_flux {N : ℕ} {ι : Type*}
    [Fintype ι] (a : ℝ) {b s : ℝ} (hb : -1 < b) (hs : 0 < s) (k : ℕ)
    (e : ι → Fin N → ℕ) (f : (Fin N → ℝ) → ℝ)
    (hF : ∀ x ∈ jacobiChamber N, realJacobiDensity N a b x * f x =
      ∑ j, ∑ i, shiftedReciprocalFluxDeriv a b s (e j) i k x) :
    (∫ x, f x ∂jacobiLaw N a b) = 0 := by
  rw [integral_jacobiLaw_eq_raw,
    setIntegral_congr_fun (measurableSet_jacobiChamber N) hF]
  rw [integral_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun i _ => integrableOn_shiftedReciprocalFluxDeriv a hb hs (e j) i k]
  simp only [integral_finsetSum _ (fun i _ => integrableOn_shiftedReciprocalFluxDeriv a hb hs _ i k),
    integral_shiftedReciprocalFluxDeriv_eq_zero a hb hs, Finset.sum_const_zero, mul_zero]

private theorem integral_jacobiWard_base {N : ℕ} (a : ℝ) {b s : ℝ}
    (hb : -1 < b) (hs : 0 < s) :
    (∫ x, Real.exp (-s * finitePowerSum 1 x) * jacobiWardBase a b s x ∂jacobiLaw N a b) = 0 := by
  apply integral_jacobiLaw_eq_zero_of_finite_flux a hb hs 0 (fun _ : Fin 1 => 0)
  intro x hx
  simp [sum_shiftedReciprocalFluxDeriv_zeroShift a b s 0 (fun j => (hx.2 j).1), reciprocalMonomial]

private theorem integral_jacobiWard_insertion {N : ℕ} (a : ℝ) {b s : ℝ}
    (hb : -1 < b) (hs : 0 < s) (r : ℕ) :
    (∫ x, Real.exp (-s * finitePowerSum 1 x) *
      (finitePowerSum r x * jacobiWardBase a b s x -
        (r : ℝ) * (finitePowerSum (r + 1) x - finitePowerSum r x))
      ∂jacobiLaw N a b) = 0 := by
  apply integral_jacobiLaw_eq_zero_of_finite_flux a hb hs 0 (fun j : Fin N => Pi.single j r)
  intro x hx
  simp_rw [sum_shiftedReciprocalFluxDeriv_zeroShift a b s _ (fun i => (hx.2 i).1),
    reciprocalMonomial_single]
  have hsingle (j : Fin N) :
      (∑ i, (((Pi.single j r : Fin N → ℕ) i : ℕ) : ℝ) * ((x i)⁻¹ - 1)) = (r : ℝ) * ((x j)⁻¹ - 1) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne hij]
    · simp
  simp_rw [hsingle, ← Finset.mul_sum]
  congr 1
  calc
    _ = ∑ j, (Real.exp (-s * finitePowerSum 1 x) *
        ((x j)⁻¹ ^ r * jacobiWardBase a b s x -
          (r : ℝ) * ((x j)⁻¹ ^ (r + 1) - (x j)⁻¹ ^ r))) := by
      simp only [finitePowerSum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ]
      ring

private theorem integral_jacobiWard_firstShift {N : ℕ} (a : ℝ) {b s : ℝ}
    (hb : -1 < b) (hs : 0 < s) :
    (∫ x, Real.exp (-s * finitePowerSum 1 x) *
      ((a - s) * finitePowerSum 2 x - (a + b) * finitePowerSum 1 x -
        finitePowerSum 1 x ^ 2 + s * finitePowerSum 3 x) ∂jacobiLaw N a b) = 0 := by
  apply integral_jacobiLaw_eq_zero_of_finite_flux a hb hs 1 (fun _ : Fin 1 => 0)
  intro x hx
  simp [sum_shiftedReciprocalFluxDeriv_firstShift a b s (fun i => (hx.2 i).1)]

private def dampedInverseMonomial {N : ℕ} (t : ℝ) (r s u : ℕ) (x : Fin N → ℝ) : ℝ :=
  Real.exp (-t * finitePowerSum 1 x) *
    finitePowerSum 1 x ^ r * (finitePowerSum 2 x ^ s * finitePowerSum 3 x ^ u)

private def unscaledLowOrderLaplaceMoment (N : ℕ) (a b t : ℝ) (r s u : ℕ) : ℝ :=
  ∫ x, dampedInverseMonomial t r s u x ∂jacobiLaw N a b

private theorem exp_neg_mul_pow_bound (m : ℕ) {p t : ℝ} (hp : 0 ≤ p) (ht : 0 < t) :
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

private theorem integrable_dampedInverseMonomial {N : ℕ} {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) (r s u : ℕ) :
    Integrable (dampedInverseMonomial t r s u) (jacobiLaw N a b) := by
  let _ := jacobi_isProbability N a b ha hb
  let m := r + 2 * s + 3 * u
  have hm : Measurable (dampedInverseMonomial (N := N) t r s u) := by
    unfold dampedInverseMonomial
    exact (((measurable_finitePowerSum N 1).const_mul (-t)).exp.mul
      ((measurable_finitePowerSum N 1).pow_const r)).mul
        (((measurable_finitePowerSum N 2).pow_const s).mul
          ((measurable_finitePowerSum N 3).pow_const u))
  apply (integrable_const ((m.factorial : ℝ) / t ^ m)).mono' hm.aestronglyMeasurable
  filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
  have hp (k : ℕ) : 0 ≤ finitePowerSum k x := nonneg_finitePowerSum k x fun i => (hx.2 i).le
  have h₂ := finitePowerSum_le_first_pow x hx.2 1
  have h₃ := finitePowerSum_le_first_pow x hx.2 2
  unfold dampedInverseMonomial
  have he : 0 ≤ Real.exp (-t * finitePowerSum 1 x) * finitePowerSum 1 x ^ r :=
    mul_nonneg (Real.exp_nonneg _) (pow_nonneg (hp 1) _)
  rw [Real.norm_of_nonneg (mul_nonneg he (mul_nonneg (pow_nonneg (hp 2) _) (pow_nonneg (hp 3) _)))]
  calc
    _ ≤ Real.exp (-t * finitePowerSum 1 x) * finitePowerSum 1 x ^ r *
        ((finitePowerSum 1 x ^ 2) ^ s * (finitePowerSum 1 x ^ 3) ^ u) := by
      gcongr
      all_goals first
      | exact hp _
      | exact pow_nonneg (hp _) _
    _ = Real.exp (-t * finitePowerSum 1 x) * finitePowerSum 1 x ^ m := by
      rw [← pow_mul, ← pow_mul, ← pow_add, mul_assoc, ← pow_add]
      congr 2
      omega
    _ ≤ _ := exp_neg_mul_pow_bound m (hp 1) ht

private theorem integral_dampedInverseMonomial_sum {N : ℕ} {a b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t)
    {m : ℕ} (c : Fin m → ℝ) (e : Fin m → ℕ × ℕ × ℕ) :
    (∫ x, ∑ i : Fin m, c i * dampedInverseMonomial t (e i).1 (e i).2.1 (e i).2.2 x
        ∂jacobiLaw N a b) =
      ∑ i : Fin m, c i * unscaledLowOrderLaplaceMoment N a b t (e i).1 (e i).2.1 (e i).2.2 := by
  rw [integral_finsetSum _ fun i _ => (integrable_dampedInverseMonomial ha hb ht _ _ _).const_mul _]
  simp_rw [integral_const_mul, unscaledLowOrderLaplaceMoment]

private theorem unscaled_lowOrderLaplaceRecurrences (N : ℕ) (a : ℝ) {b t : ℝ}
    (ha : -1 < a) (hb : -1 < b) (ht : 0 < t) :
    let J := unscaledLowOrderLaplaceMoment N a b t
    let A := (N : ℝ) * (N + a + b)
    t * J 0 1 0 = A * J 0 0 0 + (t - a) * J 1 0 0 ∧
    t * J 0 0 1 = (t - a) * J 0 1 0 + (a + b) * J 1 0 0 + J 2 0 0 ∧
    t * J 1 1 0 = (A - 1) * J 1 0 0 + (t - a) * J 2 0 0 + J 0 1 0 ∧
    t * J 0 2 0 = (A - 2) * J 0 1 0 + (t - a) * J 1 1 0 + 2 * J 0 0 1 := by
  let A := (N : ℝ) * (N + a + b)
  refine ⟨?_, ?_, ?_, ?_⟩
  · have he (x : Fin N → ℝ) :
        Real.exp (-t * finitePowerSum 1 x) * jacobiWardBase a b t x =
          ∑ i : Fin 3, ![a - t, -A, t] i *
            dampedInverseMonomial t (![1, 0, 0] i) (![0, 0, 1] i) 0 x := by
      norm_num [A, jacobiWardBase, dampedInverseMonomial, Fin.sum_univ_three]
      ring
    have h := integral_jacobiWard_base (N := N) a hb ht
    simp_rw [he] at h
    have hI := integral_dampedInverseMonomial_sum (N := N) ha hb ht
      ![a - t, -A, t] ![(1, 0, 0), (0, 0, 0), (0, 1, 0)]
    have h' := hI.symm.trans h
    norm_num [Fin.sum_univ_three] at h'
    linarith only [h']
  · have he (x : Fin N → ℝ) :
        Real.exp (-t * finitePowerSum 1 x) *
          ((a - t) * finitePowerSum 2 x - (a + b) * finitePowerSum 1 x -
            finitePowerSum 1 x ^ 2 + t * finitePowerSum 3 x) =
          ∑ i : Fin 4, ![a - t, -(a + b), -1, t] i *
            dampedInverseMonomial t (![0, 1, 2, 0] i) (![1, 0, 0, 0] i) (![0, 0, 0, 1] i) x := by
      norm_num [dampedInverseMonomial, Fin.sum_univ_four]
      ring
    have h := integral_jacobiWard_firstShift (N := N) a hb ht
    simp_rw [he] at h
    have hI := integral_dampedInverseMonomial_sum (N := N) ha hb ht
      ![a - t, -(a + b), -1, t] ![(0, 1, 0), (1, 0, 0), (2, 0, 0), (0, 0, 1)]
    have h' := hI.symm.trans h
    norm_num [Fin.sum_univ_four] at h'
    linarith only [h']
  · have he (x : Fin N → ℝ) :
        Real.exp (-t * finitePowerSum 1 x) *
          (finitePowerSum 1 x * jacobiWardBase a b t x -
            (1 : ℝ) * (finitePowerSum 2 x - finitePowerSum 1 x)) =
          ∑ i : Fin 4, ![a - t, 1 - A, t, -1] i *
            dampedInverseMonomial t (![2, 1, 1, 0] i) (![0, 0, 1, 1] i) 0 x := by
      norm_num [A, jacobiWardBase, dampedInverseMonomial, Fin.sum_univ_four]
      ring
    have h := integral_jacobiWard_insertion (N := N) a hb ht 1
    simp_rw [Nat.cast_one, he] at h
    have hI := integral_dampedInverseMonomial_sum (N := N) ha hb ht
      ![a - t, 1 - A, t, -1] ![(2, 0, 0), (1, 0, 0), (1, 1, 0), (0, 1, 0)]
    have h' := hI.symm.trans h
    norm_num [Fin.sum_univ_four] at h'
    linarith only [h']
  · have he (x : Fin N → ℝ) :
        Real.exp (-t * finitePowerSum 1 x) *
          (finitePowerSum 2 x * jacobiWardBase a b t x -
            (2 : ℝ) * (finitePowerSum 3 x - finitePowerSum 2 x)) =
          ∑ i : Fin 4, ![a - t, 2 - A, t, -2] i *
            dampedInverseMonomial t (![1, 0, 0, 0] i) (![1, 1, 2, 0] i) (![0, 0, 0, 1] i) x := by
      norm_num [A, jacobiWardBase, dampedInverseMonomial, Fin.sum_univ_four]
      ring
    have h := integral_jacobiWard_insertion (N := N) a hb ht 2
    simp_rw [Nat.cast_ofNat, he] at h
    have hI := integral_dampedInverseMonomial_sum (N := N) ha hb ht
      ![a - t, 2 - A, t, -2] ![(1, 1, 0), (0, 1, 0), (0, 2, 0), (0, 0, 1)]
    have h' := hI.symm.trans h
    norm_num [Fin.sum_univ_four] at h'
    linarith only [h']

private theorem jacobiLowOrderLaplaceMoment_eq_unscaled (N : ℕ) (a b t : ℝ) (r s u : ℕ) :
    jacobiLowOrderLaplaceMoment N a b t r s u =
      unscaledLowOrderLaplaceMoment N a b (t / (N : ℝ) ^ 2) r s u /
        (N : ℝ) ^ (2 * r + 4 * s + 6 * u) := by
  unfold jacobiLowOrderLaplaceMoment unscaledLowOrderLaplaceMoment
  rw [← integral_div]
  congr 1
  funext x
  simp only [scaledJacobiPowerSum_eq, dampedInverseMonomial, div_pow, ← pow_mul,
    Nat.reduceMul]
  have he : -t * (finitePowerSum 1 x / (N : ℝ) ^ 2) =
      -(t / (N : ℝ) ^ 2) * finitePowerSum 1 x := by ring
  rw [he]
  simp only [div_eq_mul_inv, pow_add, mul_inv_rev]
  ring

/-- Positive-time Jacobi integration by parts yields all four finite recurrences. -/
theorem jacobiLowOrderLaplaceRecurrences : JacobiLowOrderLaplaceRecurrences := by
  intro N a b t hN ha hb ht
  let s : ℝ := t / (N : ℝ) ^ 2
  have hs : 0 < s := div_pos ht (by positivity)
  have hN₀ : (N : ℝ) ≠ 0 := by positivity
  obtain ⟨h2, h3, h12, h22⟩ := unscaled_lowOrderLaplaceRecurrences N a
    (by linarith : -1 < a) hb hs
  dsimp only
  simp_rw [jacobiLowOrderLaplaceMoment_eq_unscaled]
  norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold s at h2
    field_simp [hN₀] at h2 ⊢
    linear_combination h2
  · unfold s at h3
    field_simp [hN₀] at h3 ⊢
    linear_combination h3
  · unfold s at h12
    field_simp [hN₀] at h12 ⊢
    linear_combination h12
  · unfold s at h22
    field_simp [hN₀] at h22 ⊢
    linear_combination h22

 
theorem corollary1_7 : Corollary1_7 :=
  corollary1_7_of_jacobiLowOrderLaplaceRecurrences jacobiLowOrderLaplaceRecurrences

end SymplecticOrthogonal

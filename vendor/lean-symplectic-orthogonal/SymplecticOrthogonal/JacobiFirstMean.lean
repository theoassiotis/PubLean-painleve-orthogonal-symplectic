module

public import SymplecticOrthogonal.JacobiUniformMoments

import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integration by parts for the Jacobi inverse moment in Proposition 2.5. -/

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal

def jacobiGap {N : ℕ} (x : Fin N → ℝ) (p : Fin N × Fin N) : ℝ :=
  x p.1 - x p.2

def jacobiGapSlope {N : ℕ} (i : Fin N) (p : Fin N × Fin N) : ℝ :=
  (if p.1 = i then 1 else 0) - (if p.2 = i then 1 else 0)

/-- The derivative of the squared Vandermonde in one coordinate, expanded without poles. -/
def jacobiVandermondePartial {N : ℕ} (i : Fin N) (x : Fin N → ℝ) : ℝ :=
  ∑ p ∈ InverseWishart.indexPairs N,
    (∏ q ∈ (InverseWishart.indexPairs N).erase p, jacobiGap x q ^ 2) *
      (2 * jacobiGap x p * jacobiGapSlope i p)

private theorem hasDerivAt_update_eval {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) (t : ℝ) :
    HasDerivAt (fun s : ℝ => update x i s j) (if j = i then 1 else 0) t := by
  by_cases h : j = i
  · subst j
    simpa using hasDerivAt_id' t
  · simpa only [update_of_ne h, ite_eq_right h] using hasDerivAt_const t (x j)

/-- The polynomial formula remains valid when particles collide. -/
theorem hasDerivAt_jacobiVandermonde {N : ℕ} (i : Fin N) (x : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => InverseWishart.vandermonde (update x i t) ^ 2)
      (jacobiVandermondePartial i x) (x i) := by
  have hfactor (p : Fin N × Fin N) :
      HasDerivAt (fun t : ℝ => jacobiGap (update x i t) p ^ 2)
        (2 * jacobiGap x p * jacobiGapSlope i p) (x i) := by
    have h := (hasDerivAt_update_eval x i p.1 (x i)).sub (hasDerivAt_update_eval x i p.2 (x i))
    simpa [jacobiGap, jacobiGapSlope] using h.fun_pow 2
  have h := HasDerivAt.fun_finsetProd (u := InverseWishart.indexPairs N) (fun p _ => hfactor p)
  simpa only [InverseWishart.vandermonde, ← Finset.prod_pow, jacobiGap, jacobiVandermondePartial,
    update_eq_self, smul_eq_mul] using h

private theorem twice_card_jacobi_indexPairs (N : ℕ) :
    (2 : ℝ) * (InverseWishart.indexPairs N).card = N * ((N : ℝ) - 1) := by
  have hcard : (InverseWishart.indexPairs N).card = N.choose 2 := by
    simpa [InverseWishart.indexPairs] using Fintype.card_product_filter_lt (α := Fin N)
  rw [hcard, Nat.cast_choose_two]
  ring

/-- Pairing the two ends of every Vandermonde factor gives the interaction term in
Jacobi integration by parts. -/
theorem sum_jacobiVandermondePartial {N : ℕ} (x : Fin N → ℝ) :
    (∑ i, (1 - x i) * jacobiVandermondePartial i x) =
      -(N : ℝ) * ((N : ℝ) - 1) * InverseWishart.vandermonde x ^ 2 := by
  unfold jacobiVandermondePartial
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hpair (p : Fin N × Fin N) :
      (∑ i, (1 - x i) * jacobiGapSlope i p) = -jacobiGap x p := by
    simp only [jacobiGapSlope, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, jacobiGap]
    ring
  calc
    _ = ∑ p ∈ InverseWishart.indexPairs N,
        (∏ q ∈ (InverseWishart.indexPairs N).erase p, jacobiGap x q ^ 2) *
          (2 * jacobiGap x p * ∑ i, (1 - x i) * jacobiGapSlope i p) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl ?_
      intro i _
      ring
    _ = ∑ _p ∈ InverseWishart.indexPairs N, -2 * InverseWishart.vandermonde x ^ 2 := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [hpair]
      have he := Finset.prod_erase_mul _ (fun q => jacobiGap x q ^ 2) hp
      rw [show InverseWishart.vandermonde x ^ 2 =
        ∏ q ∈ InverseWishart.indexPairs N, jacobiGap x q ^ 2 by
          simp [InverseWishart.vandermonde, jacobiGap, ← Finset.prod_pow], ← he]
      ring
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
      rw [show (↑(InverseWishart.indexPairs N).card : ℝ) * -2 =
          -(2 * ↑(InverseWishart.indexPairs N).card) by ring, twice_card_jacobi_indexPairs]
      ring

private theorem integrableOn_mul_continuous_of_subset_compact
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {s K : Set X} {f g : X → ℝ} (hf : IntegrableOn f s μ)
    (hg : Continuous g) (hs : MeasurableSet s) (hK : IsCompact K) (hsK : s ⊆ K) :
    IntegrableOn (fun x => f x * g x) s μ := by
  obtain ⟨C, hC⟩ := hK.bddAbove_image hg.norm.continuousOn
  apply hf.mul_bdd hg.measurable.aestronglyMeasurable
  exact (ae_restrict_mem hs).mono fun x hx => hC ⟨x, hsK hx, rfl⟩

private theorem jacobiWeight_mul_inv {a b t : ℝ} (ht : 0 < t) :
    jacobiWeight a b t * t⁻¹ = jacobiWeight (a - 1) b t := by
  simp only [jacobiWeight, Real.rpow_eq_pow, Real.rpow_sub_one ht.ne', div_eq_mul_inv]
  ring

private theorem hasDerivAt_jacobiWeight_succ {a b t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (jacobiWeight a (b + 1))
      (jacobiWeight a b t * (a * t⁻¹ - (a + b + 1))) t := by
  have hleft := (hasDerivAt_id' t).rpow_const (p := a) (Or.inl ht.1.ne')
  have hbase : HasDerivAt (fun s : ℝ => 1 - s) (-1) t :=
    (hasDerivAt_id' t).const_sub 1
  have hright := hbase.rpow_const (p := b + 1) (Or.inl (sub_pos.mpr ht.2).ne')
  convert hleft.mul hright using 1
  · rfl
  · simp only [jacobiWeight, Real.rpow_eq_pow, one_mul, add_sub_cancel_right,
      Real.rpow_sub_one ht.1.ne', Real.rpow_add_one (sub_pos.mpr ht.2).ne', div_eq_mul_inv]
    field_simp [ht.1.ne']
    ring

private theorem hasDerivAt_jacobiFlux {a b t : ℝ} {p : ℝ → ℝ} {d : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hp : HasDerivAt p d t) :
    HasDerivAt (fun s => jacobiWeight a (b + 1) s * p s)
      (jacobiWeight a b t * ((1 - t) * d + (a * t⁻¹ - (a + b + 1)) * p t)) t := by
  have h := (hasDerivAt_jacobiWeight_succ (a := a) (b := b) ht).mul hp
  convert h using 1
  simp only [jacobiWeight, Real.rpow_eq_pow]
  rw [Real.rpow_add_one (sub_pos.mpr ht.2).ne']
  ring

/-- The Jacobi coordinate flux integrates to zero on an interval where its boundary
values vanish, including the singular Jacobi endpoints. -/
theorem integral_jacobiFluxDeriv_eq_zero {a b : ℝ} (ha : 0 < a) (hb : -1 < b)
    {p p' : ℝ → ℝ} (hp : Continuous p) (hp' : Continuous p')
    {l u : ℝ} (hderiv : ∀ t ∈ Ioo l u, HasDerivAt p (p' t) t)
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) (hpl : l = 0 ∨ p l = 0)
    (hpu : u = 1 ∨ p u = 0) :
    (∫ t in Ioo l u, jacobiWeight a b t *
      ((1 - t) * p' t + (a * t⁻¹ - (a + b + 1)) * p t)) = 0 := by
  have hsub : Ioo l u ⊆ Ioo (0 : ℝ) 1 := fun _ ht => ⟨hl.trans_lt ht.1, ht.2.trans_le hu⟩
  have hbound : Ioo l u ⊆ Icc (0 : ℝ) 1 := hsub.trans Ioo_subset_Icc_self
  have hint {c d : ℝ} (hc : -1 < c) (hd : -1 < d) {g : ℝ → ℝ} (hg : Continuous g) :
      IntegrableOn (fun t => jacobiWeight c d t * g t) (Ioo l u) :=
    integrableOn_mul_continuous_of_subset_compact
      ((integrableOn_jacobiWeight hc hd).mono_set hsub) hg measurableSet_Ioo isCompact_Icc hbound
  have hI : IntegrableOn (fun t => jacobiWeight a b t *
      ((1 - t) * p' t + (a * t⁻¹ - (a + b + 1)) * p t)) (Ioo l u) := by
    have hc : Continuous (fun t : ℝ => 1 - t) := continuous_const.sub continuous_id
    have h1 := hint (by linarith : -1 < a) hb (hc.mul hp')
    have h2 := hint (by linarith : -1 < a - 1) hb (hp.const_mul a)
    have h3 := hint (by linarith : -1 < a) hb (hp.const_mul (a + b + 1))
    refine ((h1.add h2).sub h3).congr_fun (fun t ht => ?_) measurableSet_Ioo
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    rw [← jacobiWeight_mul_inv (hsub ht).1]
    ring
  let F : ℝ → ℝ := fun t => jacobiWeight a (b + 1) t * p t
  have hbp : 0 < b + 1 := by linarith
  have hF : Continuous F := by
    unfold F jacobiWeight
    exact ((Real.continuous_rpow_const ha.le).mul ((Real.continuous_rpow_const hbp.le).comp
      (continuous_const.sub continuous_id))).mul hp
  have hdF (t : ℝ) (ht : t ∈ Ioo l u) :
      HasDerivAt F (jacobiWeight a b t *
        ((1 - t) * p' t + (a * t⁻¹ - (a + b + 1)) * p t)) t :=
    hasDerivAt_jacobiFlux (hsub ht) (hderiv t ht)
  have hFl : F l = 0 := by
    rcases hpl with rfl | he
    · simp [F, jacobiWeight, Real.zero_rpow ha.ne']
    · simp [F, he]
  have hFu : F u = 0 := by
    rcases hpu with rfl | he
    · simp [F, jacobiWeight, Real.zero_rpow hbp.ne']
    · simp [F, he]
  have hcalc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlu hF.continuousOn hdF
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlu).mpr hI)
  rwa [intervalIntegral.integral_of_le hlu, integral_Ioc_eq_integral_Ioo, hFl, hFu, sub_zero] at hcalc


private theorem measurableSet_jacobiFiber {N : ℕ} (i : Fin N) (x : Fin N → ℝ) :
    MeasurableSet {t : ℝ | update x i t ∈ jacobiChamber N} :=
  (measurableSet_jacobiChamber N).preimage (continuous_const.update i continuous_id).measurable

/-- Fubini reduces a chamber integral to the one-coordinate sections of the chamber. -/
theorem integral_jacobiChamber_eq_zero_of_fibers {N : ℕ} (i : Fin N) {f : (Fin N → ℝ) → ℝ}
    (hint : IntegrableOn f (jacobiChamber N))
    (hfiber : ∀ x, (∫ t in {t | update x i t ∈ jacobiChamber N}, f (update x i t)) = 0) :
    (∫ x in jacobiChamber N, f x) = 0 := by
  cases N with
  | zero => exact Fin.elim0 i
  | succ N =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i
    have he : MeasurePreserving e volume ((volume : Measure ℝ).prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ => ℝ) i
    let g : (Fin (N + 1) → ℝ) → ℝ := (jacobiChamber (N + 1)).indicator f
    have hg : Integrable g := hint.integrable_indicator (measurableSet_jacobiChamber (N + 1))
    rw [← integral_indicator (measurableSet_jacobiChamber (N + 1))]
    change (∫ x, g x) = 0
    rw [← he.symm.integral_comp']
    change (∫ z, (g ∘ e.symm) z ∂((volume : Measure ℝ).prod volume)) = 0
    rw [integral_prod_symm _
      ((he.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hg)]
    have hin (y : Fin N → ℝ) : (∫ t : ℝ, (g ∘ e.symm) (t, y)) = 0 := by
      let x : Fin (N + 1) → ℝ := i.insertNth 0 y
      have hs := measurableSet_jacobiFiber i x
      have hinner := hfiber x
      rw [← integral_indicator hs] at hinner
      convert hinner using 1
      apply integral_congr_ae
      apply Eventually.of_forall
      intro t
      have heq : e.symm (t, y) = update x i t := by
        change i.insertNth (α := fun _ => ℝ) t y = update x i t
        unfold x
        simp
      simp only [g, Function.comp_apply, heq]
      by_cases ht : update x i t ∈ jacobiChamber (N + 1)
      · simp [ht]
      · simp [ht]
    simp_rw [hin, integral_zero]

/-- A nonempty coordinate fiber lies between neighboring coordinates, or the Jacobi
endpoints when a neighbor is absent. Its endpoints can be removed for integration. -/
theorem jacobiFiber_interval {N : ℕ} (i : Fin N) (x : Fin N → ℝ)
    (h : ∃ t, update x i t ∈ jacobiChamber N) :
    ∃ l u : ℝ, 0 ≤ l ∧ l ≤ u ∧ u ≤ 1 ∧
      (l = 0 ∨ ∃ j : Fin N, j < i ∧ x j = l) ∧
      (u = 1 ∨ ∃ j : Fin N, i < j ∧ x j = u) ∧
      ({t | update x i t ∈ jacobiChamber N} : Set ℝ) =ᵐ[volume] Ioo l u := by
  classical
  obtain ⟨t₀, ht₀⟩ := h
  let L := insert (0 : ℝ) ((Finset.univ.filter fun j : Fin N => j < i).image x)
  let U := insert (1 : ℝ) ((Finset.univ.filter fun j : Fin N => i < j).image x)
  have hzero : (0 : ℝ) ∈ L := Finset.mem_insert_self _ _
  have hone : (1 : ℝ) ∈ U := Finset.mem_insert_self _ _
  let l := L.max' ⟨0, hzero⟩
  let u := U.min' ⟨1, hone⟩
  have hl : 0 ≤ l := L.le_max' 0 hzero
  have hu : u ≤ 1 := U.min'_le 1 hone
  have hL {z : ℝ} : z ∈ L ↔ z = 0 ∨ ∃ j : Fin N, j < i ∧ x j = z := by
    simp [L]
  have hU {z : ℝ} : z ∈ U ↔ z = 1 ∨ ∃ j : Fin N, i < j ∧ x j = z := by
    simp [U]
  have hclose (t : ℝ) (ht : update x i t ∈ jacobiChamber N) : t ∈ Icc l u := by
    refine ⟨L.max'_le _ _ ?_, U.le_min' _ _ ?_⟩
    · intro z hz
      rcases hL.mp hz with rfl | ⟨j, hj, rfl⟩
      · simpa using (ht.2 i).1.le
      · simpa only [update_self, update_of_ne hj.ne] using ht.1 hj.le
    · intro z hz
      rcases hU.mp hz with rfl | ⟨j, hj, rfl⟩
      · simpa using (ht.2 i).2.le
      · simpa only [update_self, update_of_ne hj.ne'] using ht.1 hj.le
  have hopen (t : ℝ) (ht : t ∈ Ioo l u) : update x i t ∈ jacobiChamber N := by
    constructor
    · intro j k hjk
      by_cases hj : j = i
      · subst j
        by_cases hk : k = i
        · simp [hk]
        · have hik : i < k := lt_of_le_of_ne hjk (Ne.symm hk)
          have hkU := hU.mpr (Or.inr ⟨k, hik, rfl⟩)
          simpa only [update_self, update_of_ne hk] using ht.2.le.trans (U.min'_le _ hkU)
      · by_cases hk : k = i
        · subst k
          have hji : j < i := lt_of_le_of_ne hjk hj
          have hjL := hL.mpr (Or.inr ⟨j, hji, rfl⟩)
          simpa only [update_self, update_of_ne hj] using (L.le_max' _ hjL).trans ht.1.le
        · simpa only [update_of_ne hj, update_of_ne hk] using ht₀.1 hjk
    · intro j
      by_cases hj : j = i
      · subst j
        simpa only [update_self] using (show t ∈ Ioo 0 1 from ⟨hl.trans_lt ht.1, ht.2.trans_le hu⟩)
      · simpa only [update_of_ne hj] using ht₀.2 j
  refine ⟨l, u, hl, (hclose t₀ ht₀).1.trans (hclose t₀ ht₀).2, hu,
    hL.mp (L.max'_mem _), hU.mp (U.min'_mem _), ?_⟩
  filter_upwards [Measure.ae_ne (volume : Measure ℝ) l, Measure.ae_ne (volume : Measure ℝ) u] with t htl htu
  exact propext ⟨fun ht => ⟨lt_of_le_of_ne (hclose t ht).1 htl.symm,
    lt_of_le_of_ne (hclose t ht).2 htu⟩, hopen t⟩

private theorem continuous_vandermonde_sq (N : ℕ) :
    Continuous (fun x : Fin N → ℝ => InverseWishart.vandermonde x ^ 2) := by
  unfold InverseWishart.vandermonde
  fun_prop

private theorem continuous_jacobiVandermondePartial {N : ℕ} (i : Fin N) :
    Continuous (jacobiVandermondePartial i) := by
  unfold jacobiVandermondePartial jacobiGap
  fun_prop

private theorem vandermonde_eq_zero_of_collision {N : ℕ} {x : Fin N → ℝ} {i j : Fin N}
    (hij : i < j) (h : x i = x j) : InverseWishart.vandermonde x = 0 := by
  exact Finset.prod_eq_zero (s := InverseWishart.indexPairs N) (i := (i, j))
    (by simp [InverseWishart.indexPairs, hij]) (sub_eq_zero.mpr h)

private theorem vandermonde_sq_update_eq_zero {N : ℕ} {x : Fin N → ℝ} {i j : Fin N}
    {t : ℝ} (hji : j ≠ i) (hv : x j = t) : InverseWishart.vandermonde (update x i t) ^ 2 = 0 := by
  have hEq : update x i t j = update x i t i := by simp [update_of_ne hji, hv]
  rcases lt_or_gt_of_ne hji with h | h
  · simp [vandermonde_eq_zero_of_collision h hEq]
  · simp [vandermonde_eq_zero_of_collision h hEq.symm]

private theorem hasDerivAt_vandermondeSq_update {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    HasDerivAt (fun s => InverseWishart.vandermonde (update x i s) ^ 2)
      (jacobiVandermondePartial i (update x i t)) t := by
  simpa only [update_self, update_idem] using hasDerivAt_jacobiVandermonde i (update x i t)

private def weightProduct {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) : ℝ :=
  ∏ j, jacobiWeight a b (x j)

private theorem weightProduct_update {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    weightProduct a b (update x i t) =
      (∏ j ∈ Finset.univ.erase i, jacobiWeight a b (x j)) * jacobiWeight a b t := by
  unfold weightProduct
  rw [← Finset.prod_erase_mul _ (fun j => jacobiWeight a b (update x i t j)) (Finset.mem_univ i),
    update_self]
  refine congrArg (fun d => d * jacobiWeight a b t) ?_
  exact Finset.prod_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

private def firstFluxDeriv {N : ℕ} (a b : ℝ) (i : Fin N) (x : Fin N → ℝ) : ℝ :=
  weightProduct a b x * ((1 - x i) * jacobiVandermondePartial i x +
    (a * (x i)⁻¹ - (a + b + 1)) * InverseWishart.vandermonde x ^ 2)

private theorem sum_firstFluxDeriv {N : ℕ} (a b : ℝ) (x : Fin N → ℝ) :
    (∑ i, firstFluxDeriv a b i x) = realJacobiDensity N a b x *
      (a * finitePowerSum 1 x - (N : ℝ) * (N + a + b)) := by
  have hsum : (∑ i, (a * (x i)⁻¹ - (a + b + 1))) =
      a * finitePowerSum 1 x - (N : ℝ) * (a + b + 1) := by
    simp [finitePowerSum, Finset.sum_sub_distrib, Finset.mul_sum]
    ring
  simp only [firstFluxDeriv, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [sum_jacobiVandermondePartial, hsum]
  unfold realJacobiDensity weightProduct
  ring

/-- The weighted measure on the ordered chamber before normalization. -/
def jacobiRawMeasure (N : ℕ) (a b : ℝ) : Measure (Fin N → ℝ) :=
  (volume.restrict (jacobiChamber N)).withDensity fun x =>
    ENNReal.ofReal (realJacobiDensity N a b x)

private theorem jacobiLaw_eq_normalize_raw (N : ℕ) (a b : ℝ) :
    jacobiLaw N a b = InverseWishart.normalize (jacobiRawMeasure N a b) := rfl

private theorem jacobiDensity_toReal_ae (N : ℕ) (a b : ℝ) :
    (fun x => (ENNReal.ofReal (realJacobiDensity N a b x)).toReal)
      =ᵐ[volume.restrict (jacobiChamber N)] realJacobiDensity N a b := by
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_jacobiChamber N)] with x hx
  exact ENNReal.toReal_ofReal (realJacobiDensity_nonneg_of_mem hx)

theorem integral_jacobiLaw_eq_raw {N : ℕ} (a b : ℝ) (f : (Fin N → ℝ) → ℝ) :
    (∫ x, f x ∂jacobiLaw N a b) = (jacobiRawMeasure N a b univ).toReal⁻¹ *
      (∫ x in jacobiChamber N, realJacobiDensity N a b x * f x) := by
  rw [jacobiLaw_eq_normalize_raw, InverseWishart.normalize, integral_smul_measure,
    smul_eq_mul, ENNReal.toReal_inv]
  congr 1
  unfold jacobiRawMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_realJacobiDensity N a b).ennreal_ofReal
    (by simp)]
  exact integral_congr_ae ((jacobiDensity_toReal_ae N a b).mono fun _ hx => by
    dsimp only at hx ⊢
    rw [smul_eq_mul, hx])

/-- The same boundary calculation with the inverse first sum raised to a real power.
On a coordinate fiber that sum is `t⁻¹ + c`. Its singular factor shifts the
left-endpoint exponent from `a` to `a - (r - 1)`. -/
theorem integral_jacobiWeightedFluxDeriv_eq_zero {a b r c : ℝ} (hra : r < a + 1)
    (hb : -1 < b) (hc : 0 ≤ c) {p p' : ℝ → ℝ} (hp : Continuous p) (hp' : Continuous p')
    {l u : ℝ} (hd : ∀ t ∈ Ioo l u, HasDerivAt p (p' t) t)
    (hl : 0 ≤ l) (hlu : l ≤ u) (hu : u ≤ 1) (hpl : l = 0 ∨ p l = 0)
    (hpu : u = 1 ∨ p u = 0) :
    (∫ t in Ioo l u, jacobiWeight a b t *
      ((t⁻¹ + c) ^ (r - 1) * ((1 - t) * p' t + (a * t⁻¹ - (a + b + 1)) * p t) -
        (r - 1) * (1 - t) * (t⁻¹ ^ 2) * (t⁻¹ + c) ^ (r - 2) * p t)) = 0 := by
  let A := a - (r - 1)
  have hA : 0 < A := by dsimp [A]; linarith
  have hsub : Ioo l u ⊆ Ioo (0 : ℝ) 1 := fun _ ht => ⟨hl.trans_lt ht.1, ht.2.trans_le hu⟩
  let M (t : ℝ) := max (1 + c * t) (1 / 2)
  have hmPos (t : ℝ) : 0 < M t := (by norm_num : 0 < (1 : ℝ) / 2).trans_le (le_max_right _ _)
  have hbase : Continuous (fun t : ℝ => 1 + c * t) := continuous_const.add (continuous_id.const_mul c)
  have hmC : Continuous M := hbase.max continuous_const
  have hmEq (t : ℝ) (ht : 0 < t) : M t = 1 + c * t :=
    max_eq_left (by linarith only [mul_nonneg hc ht.le])
  let P (t : ℝ) := M t ^ (r - 1) * p t
  let P' (t : ℝ) := c * (r - 1) * M t ^ (r - 2) * p t + M t ^ (r - 1) * p' t
  have hM (s : ℝ) : Continuous (fun t => M t ^ s) :=
    hmC.rpow_const (fun t => Or.inl (hmPos t).ne')
  have hPC : Continuous P := (hM _).mul hp
  have hP'C : Continuous P' := (((hM _).const_mul _).mul hp).add ((hM _).mul hp')
  have hPd (t : ℝ) (ht : t ∈ Ioo l u) : HasDerivAt P (P' t) t := by
    have hbaseD : HasDerivAt (fun t : ℝ => 1 + c * t) c t := by
      simpa using ((hasDerivAt_id' t).const_mul c).const_add 1
    have hloc : M =ᶠ[𝓝 t] fun s => 1 + c * s := by
      filter_upwards [Ioi_mem_nhds (hsub ht).1] with s hs
      exact hmEq s hs
    have hMd := hbaseD.congr_of_eventuallyEq hloc
    have h := (hMd.rpow_const (p := r - 1) (Or.inl (hmPos t).ne')).mul (hd t ht)
    convert h using 1
    simp only [P', show r - 1 - 1 = r - 2 by ring]
  have hPl : l = 0 ∨ P l = 0 := hpl.imp_right fun h => by simp [P, h]
  have hPu : u = 1 ∨ P u = 0 := hpu.imp_right fun h => by simp [P, h]
  have hzero := integral_jacobiFluxDeriv_eq_zero hA hb hPC hP'C hPd hl hlu hu hPl hPu
  refine (setIntegral_congr_fun measurableSet_Ioo (fun t ht => ?_)).trans hzero
  have ht' := hsub ht
  have hinv : HasDerivAt (fun s : ℝ => s⁻¹ + c) (-(t⁻¹ ^ 2)) t := by
    simpa only [inv_pow] using (hasDerivAt_inv ht'.1.ne').add_const c
  have hinvPos : 0 < t⁻¹ + c := add_pos_of_pos_of_nonneg (inv_pos.mpr ht'.1) hc
  let d := jacobiWeight a b t *
    ((t⁻¹ + c) ^ (r - 1) * ((1 - t) * p' t + (a * t⁻¹ - (a + b + 1)) * p t) -
      (r - 1) * (1 - t) * (t⁻¹ ^ 2) * (t⁻¹ + c) ^ (r - 2) * p t)
  have hOriginal : HasDerivAt (fun s => (jacobiWeight a (b + 1) s * p s) *
      (s⁻¹ + c) ^ (r - 1)) d t := by
    have h := (hasDerivAt_jacobiFlux (a := a) (b := b) ht' (hd t ht)).mul
      (hinv.rpow_const (p := r - 1) (Or.inl hinvPos.ne'))
    convert h using 1
    simp only [d, jacobiWeight, Real.rpow_eq_pow, show r - 1 - 1 = r - 2 by ring]
    rw [Real.rpow_add_one (sub_pos.mpr ht'.2).ne']
    ring
  have hEq : (fun s => jacobiWeight A (b + 1) s * P s) =ᶠ[𝓝 t]
      (fun s => (jacobiWeight a (b + 1) s * p s) * (s⁻¹ + c) ^ (r - 1)) := by
    filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with s hs
    have hbasePos : 0 < 1 + c * s := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc hs.1.le)
    have hsplit : s⁻¹ + c = (1 + c * s) / s := by
      field_simp [hs.1.ne']
    simp only [P, hmEq s hs.1, hsplit, jacobiWeight, Real.rpow_eq_pow, A]
    rw [Real.div_rpow hbasePos.le hs.1.le, Real.rpow_sub hs.1]
    ring
  exact (hOriginal.congr_of_eventuallyEq hEq).deriv.symm.trans
    (hasDerivAt_jacobiFlux (a := A) (b := b) ht' (hPd t ht)).deriv

private def weightedFluxDeriv {N : ℕ} (a b r : ℝ) (i : Fin N) (x : Fin N → ℝ) : ℝ :=
  (finitePowerSum 1 x) ^ (r - 1) * firstFluxDeriv a b i x -
    (r - 1) * (1 - x i) * ((x i)⁻¹ ^ 2) * (finitePowerSum 1 x) ^ (r - 2) *
      realJacobiDensity N a b x

private theorem inv_le_finitePowerSum_one {N : ℕ} {x : Fin N → ℝ} (i : Fin N)
    (hx : ∀ j, 0 < x j) : (x i)⁻¹ ≤ finitePowerSum 1 x := by
  simp only [finitePowerSum, pow_one]
  exact Finset.single_le_sum (fun j _ => inv_nonneg.mpr (hx j).le) (Finset.mem_univ i)

private theorem integrableOn_mul_firstPower_inv_ratio {N : ℕ} (i : Fin N) (k : ℕ)
    {f : (Fin N → ℝ) → ℝ} (hf : IntegrableOn f (jacobiChamber N)) :
    IntegrableOn (fun x => f x * ((x i)⁻¹ / finitePowerSum 1 x) ^ k) (jacobiChamber N) := by
  have hmeas : Measurable (fun x : Fin N → ℝ => ((x i)⁻¹ / finitePowerSum 1 x) ^ k) :=
    ((measurable_pi_apply i).inv.div (measurable_finitePowerSum N 1)).pow_const k
  apply hf.mul_bdd hmeas.aestronglyMeasurable (c := 1)
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_jacobiChamber N)] with x hx
  have hxpos := fun j => (hx.2 j).1
  have hinv := inv_pos.mpr (hxpos i)
  have hle := inv_le_finitePowerSum_one i hxpos
  have hpos := hinv.trans_le hle
  have hnonneg := div_nonneg hinv.le hpos.le
  rw [Real.norm_of_nonneg (pow_nonneg hnonneg k)]
  exact pow_le_one₀ hnonneg ((div_le_one₀ hpos).mpr hle)

private theorem integrableOn_chamber_mul_continuous {N : ℕ} {f g : (Fin N → ℝ) → ℝ}
    (hf : IntegrableOn f (jacobiChamber N)) (hg : Continuous g) :
    IntegrableOn (fun x => f x * g x) (jacobiChamber N) :=
  integrableOn_mul_continuous_of_subset_compact hf hg (measurableSet_jacobiChamber N)
    (isCompact_univ_pi fun _ => isCompact_Icc)
    (fun _ hx j _ => Ioo_subset_Icc_self (hx.2 j))

private theorem integrableOn_weightedFluxDeriv {N : ℕ} {a b r : ℝ} (hb : -1 < b)
    (hr : 1 ≤ r) (hra : r < a + 1) (i : Fin N) :
    IntegrableOn (weightedFluxDeriv a b r i) (jacobiChamber N) := by
  have hN : 0 < N := Nat.zero_lt_of_lt i.isLt
  have hprev : IntegrableOn (fun x => weightProduct a b x * (finitePowerSum 1 x) ^ (r - 1))
      (jacobiChamber N) :=
    integrableOn_jacobiWeight_prod_firstPower_rpow hN (sub_nonneg.mpr hr) (by linarith) hb
  have hcurr : IntegrableOn (fun x => weightProduct a b x * (finitePowerSum 1 x) ^ r)
      (jacobiChamber N) := integrableOn_jacobiWeight_prod_firstPower_rpow hN (by linarith) hra hb
  have hV := continuous_vandermonde_sq N
  have hx : Continuous (fun x : Fin N → ℝ => 1 - x i) := continuous_const.sub (continuous_apply i)
  have h1 := integrableOn_chamber_mul_continuous hprev (hx.mul (continuous_jacobiVandermondePartial i))
  have h2 := integrableOn_chamber_mul_continuous (integrableOn_mul_firstPower_inv_ratio i 1 hcurr)
    (hV.const_mul a)
  have h3 := integrableOn_chamber_mul_continuous hprev (hV.const_mul (a + b + 1))
  have h4 := integrableOn_chamber_mul_continuous (integrableOn_mul_firstPower_inv_ratio i 2 hcurr)
    ((hx.mul hV).const_mul (r - 1))
  refine (((h1.add h2).sub h3).sub h4).congr_fun (fun x hmem => ?_) (measurableSet_jacobiChamber N)
  have hpos := (inv_pos.mpr (hmem.2 i).1).trans_le
    (inv_le_finitePowerSum_one i fun j => (hmem.2 j).1)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, pow_one, weightedFluxDeriv,
    firstFluxDeriv, realJacobiDensity, weightProduct, div_eq_mul_inv]
  rw [show r - 2 = r - (2 : ℕ) by norm_num, Real.rpow_sub hpos r ((2 : ℕ) : ℝ),
    Real.rpow_sub_one hpos.ne' r, Real.rpow_natCast]
  simp only [div_eq_mul_inv]
  ring

private theorem finitePowerSum_one_update {N : ℕ} (x : Fin N → ℝ) (i : Fin N) (t : ℝ) :
    finitePowerSum 1 (update x i t) = t⁻¹ + ∑ j ∈ Finset.univ.erase i, (x j)⁻¹ := by
  simp only [finitePowerSum, pow_one]
  rw [← Finset.add_sum_erase _ (fun j => (update x i t j)⁻¹) (Finset.mem_univ i), update_self]
  refine congrArg (fun d => t⁻¹ + d) ?_
  exact Finset.sum_congr rfl fun j hj => by rw [update_of_ne (Finset.ne_of_mem_erase hj)]

private theorem integral_weightedFluxDeriv_eq_zero {N : ℕ} {a b r : ℝ} (hb : -1 < b)
    (hr : 1 ≤ r) (hra : r < a + 1) (i : Fin N) :
    (∫ x in jacobiChamber N, weightedFluxDeriv a b r i x) = 0 := by
  refine integral_jacobiChamber_eq_zero_of_fibers i (integrableOn_weightedFluxDeriv hb hr hra i) fun x => ?_
  by_cases h : ∃ t, update x i t ∈ jacobiChamber N
  · obtain ⟨l, u, hl, hlu, hu, hL, hU, hfiber⟩ := jacobiFiber_interval i x h
    rw [setIntegral_congr_set hfiber]
    obtain ⟨t₀, ht₀⟩ := h
    let p : ℝ → ℝ := fun t => InverseWishart.vandermonde (update x i t) ^ 2
    let p' : ℝ → ℝ := fun t => jacobiVandermondePartial i (update x i t)
    have hcont : Continuous (fun t : ℝ => update x i t) := continuous_const.update i continuous_id
    have hp : Continuous p := (continuous_vandermonde_sq N).comp hcont
    have hp' : Continuous p' := (continuous_jacobiVandermondePartial i).comp hcont
    have hpl : l = 0 ∨ p l = 0 := hL.imp_right fun ⟨_, hj, hv⟩ => vandermonde_sq_update_eq_zero hj.ne hv
    have hpu : u = 1 ∨ p u = 0 := hU.imp_right fun ⟨_, hj, hv⟩ => vandermonde_sq_update_eq_zero hj.ne' hv
    let c := ∑ j ∈ Finset.univ.erase i, (x j)⁻¹
    have hc : 0 ≤ c := by
      apply Finset.sum_nonneg
      intro j hj
      have hjne := Finset.ne_of_mem_erase hj
      exact inv_nonneg.mpr (by simpa only [update_of_ne hjne] using (ht₀.2 j).1.le)
    let W := ∏ j ∈ Finset.univ.erase i, jacobiWeight a b (x j)
    have hF (t : ℝ) : weightedFluxDeriv a b r i (update x i t) = W * (jacobiWeight a b t *
        ((t⁻¹ + c) ^ (r - 1) * ((1 - t) * p' t + (a * t⁻¹ - (a + b + 1)) * p t) -
          (r - 1) * (1 - t) * (t⁻¹ ^ 2) * (t⁻¹ + c) ^ (r - 2) * p t)) := by
      simp only [weightedFluxDeriv, firstFluxDeriv, realJacobiDensity, ← weightProduct.eq_1,
        weightProduct_update, finitePowerSum_one_update, update_self, p, p', c, W]
      ring
    simp_rw [hF]
    rw [integral_const_mul, integral_jacobiWeightedFluxDeriv_eq_zero hra hb hc hp hp'
      (fun t _ => hasDerivAt_vandermondeSq_update x i t) hl hlu hu hpl hpu, mul_zero]
  · have hs : {t : ℝ | update x i t ∈ jacobiChamber N} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun t ht => h ⟨t, ht⟩
    rw [hs, setIntegral_empty]

private theorem sum_one_sub_mul_inv_sq {N : ℕ} {x : Fin N → ℝ} (hx : ∀ j, 0 < x j) :
    (∑ i, (1 - x i) * ((x i)⁻¹ ^ 2)) = finitePowerSum 2 x - finitePowerSum 1 x := by
  calc
    _ = ∑ i, ((x i)⁻¹ ^ 2 - (x i)⁻¹) := by
      apply Finset.sum_congr rfl
      intro i _
      field_simp [(hx i).ne']
    _ = _ := by simp [finitePowerSum, Finset.sum_sub_distrib]

private theorem sum_weightedFluxDeriv {N : ℕ} {a b r : ℝ} (hN : 0 < N) {x : Fin N → ℝ}
    (hx : ∀ j, 0 < x j) :
    (∑ i, weightedFluxDeriv a b r i x) = realJacobiDensity N a b x *
      (a * (finitePowerSum 1 x) ^ r - (N : ℝ) * (N + a + b) * (finitePowerSum 1 x) ^ (r - 1) -
        (r - 1) * jacobiInverseMomentCorrection r x) := by
  let P := finitePowerSum 1 x
  let D := realJacobiDensity N a b x
  have hpos : 0 < P :=
    (inv_pos.mpr (hx ⟨0, hN⟩)).trans_le (inv_le_finitePowerSum_one ⟨0, hN⟩ hx)
  have hp : P ^ (r - 1) * P = P ^ r := by
    rw [← Real.rpow_add_one hpos.ne', sub_add_cancel]
  have hsum : (∑ i, (r - 1) * (1 - x i) * ((x i)⁻¹ ^ 2) * P ^ (r - 2) * D) =
      ((r - 1) * P ^ (r - 2) * D) * ∑ i, (1 - x i) * ((x i)⁻¹ ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  unfold weightedFluxDeriv
  change (∑ i, (P ^ (r - 1) * firstFluxDeriv a b i x -
      (r - 1) * (1 - x i) * ((x i)⁻¹ ^ 2) * P ^ (r - 2) * D)) = _
  rw [Finset.sum_sub_distrib, hsum, ← Finset.mul_sum, sum_firstFluxDeriv, sum_one_sub_mul_inv_sq hx]
  calc
    _ = D * (a * (P ^ (r - 1) * P) - (N : ℝ) * (N + a + b) * P ^ (r - 1) -
        (r - 1) * jacobiInverseMomentCorrection r x) := by
      unfold P D jacobiInverseMomentCorrection
      ring
    _ = _ := by rw [hp]

/-- Integration by parts gives the positive-rank Jacobi inverse-moment recurrence
throughout the range `1 ≤ r < a + 1`. -/
theorem jacobi_inverseMeanRecurrence : JacobiInverseMeanRecurrence := by
  intro N a b r hN _ha hb hr hra
  have hcurr := integrable_jacobi_firstPower_rpow N (by linarith : 0 ≤ r) hra hb
  have hprev := integrable_jacobi_firstPower_rpow N (sub_nonneg.mpr hr)
    (by linarith : r - 1 < a + 1) hb
  have hcorr := integrable_jacobiInverseMomentCorrection hN (by linarith : 0 ≤ r) hra hb
  refine ⟨hcurr, hprev, hcorr, ?_⟩
  let Q (x : Fin N → ℝ) := a * (finitePowerSum 1 x) ^ r -
    (N : ℝ) * (N + a + b) * (finitePowerSum 1 x) ^ (r - 1) -
    (r - 1) * jacobiInverseMomentCorrection r x
  have hzero : (∫ x in jacobiChamber N, realJacobiDensity N a b x * Q x) = 0 := by
    calc
      _ = ∫ x in jacobiChamber N, ∑ i, weightedFluxDeriv a b r i x := by
        apply setIntegral_congr_fun (measurableSet_jacobiChamber N)
        intro x hx
        exact (sum_weightedFluxDeriv hN fun j => (hx.2 j).1).symm
      _ = _ := by
        rw [integral_finsetSum _ fun i _ => integrableOn_weightedFluxDeriv hb hr hra i]
        simp [integral_weightedFluxDeriv_eq_zero hb hr hra]
  have hQ : (∫ x, Q x ∂jacobiLaw N a b) = 0 := by
    rw [integral_jacobiLaw_eq_raw, hzero, mul_zero]
  change (∫ x, (a * (finitePowerSum 1 x) ^ r -
      ((N : ℝ) * (N + a + b)) * (finitePowerSum 1 x) ^ (r - 1)) -
      (r - 1) * jacobiInverseMomentCorrection r x ∂jacobiLaw N a b) = 0 at hQ
  have h1 := hcurr.const_mul a
  have h2 := hprev.const_mul ((N : ℝ) * (N + a + b))
  have h3 := hcorr.const_mul (r - 1)
  have hsplit1 := integral_sub (h1.sub h2) h3
  have hsplit2 := integral_sub h1 h2
  simp only [Pi.sub_apply] at hsplit1 hsplit2
  rw [hsplit1, hsplit2] at hQ
  simp only [integral_const_mul] at hQ
  linarith only [hQ]

/-- The finite Jacobi first inverse mean in Proposition 2.5. -/
theorem jacobi_firstInverseMean : JacobiFirstInverseMean := by
  intro N a b ha hb
  have hint := integrable_jacobi_firstPower_rpow N (by norm_num : 0 ≤ (1 : ℝ))
    (by linarith : (1 : ℝ) < a + 1) hb
  refine ⟨by simpa only [Real.rpow_one] using hint, ?_⟩
  by_cases hN : 0 < N
  · have := jacobi_isProbability N a b (by linarith) hb
    obtain ⟨_, _, _, hrec⟩ := jacobi_inverseMeanRecurrence N a b 1 hN ha hb le_rfl (by linarith)
    simp only [Real.rpow_one, sub_self, Real.rpow_zero, integral_const, probReal_univ,
      one_smul, mul_one, zero_mul, add_zero] at hrec
    apply (eq_div_iff ha.ne').mpr
    rw [mul_comm]
    exact hrec
  · have hzero := Nat.eq_zero_of_not_pos hN
    subst N
    simp [finitePowerSum]

/-- The Jacobi inverse moments have a uniform hard-edge-scaled bound. -/
theorem jacobi_uniformInverseMean : JacobiUniformInverseMean :=
  jacobi_uniformInverseMean_of_recurrence jacobi_inverseMeanRecurrence

end SymplecticOrthogonal

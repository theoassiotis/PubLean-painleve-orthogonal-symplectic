module

public import SineBetaBKT.FangSelbergFlux
public import SineBetaBKT.FangSelbergAlgebra

/-! Exact identification of the one-dimensional analytic flux with a
coordinate section of the actual singular Selberg weight. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace SineBetaBKT.Fang
open Selberg

def selbergPairs (m : ℕ) : Finset (Fin (2*m) × Fin (2*m)) :=
  Finset.univ.filter (fun p => p.1 < p.2)

def incidentPairs (m : ℕ) (i : Fin (2*m)) : Finset (Fin (2*m) × Fin (2*m)) :=
  (selbergPairs m).filter (fun p => p.1 = i ∨ p.2 = i)

def otherPairCoordinate {m : ℕ} (i : Fin (2*m)) (u : EvenCoordinates m)
    (p : Fin (2*m) × Fin (2*m)) : ℝ :=
  if p.1 = i then u p.2 else u p.1

def otherPairIndex {m : ℕ} (i : Fin (2*m))
    (p : Fin (2*m) × Fin (2*m)) : Fin (2*m) :=
  if p.1 = i then p.2 else p.1

lemma prod_incidentPairs {m : ℕ} (i : Fin (2*m)) (f : Fin (2*m) → ℝ) :
    (∏ p ∈ incidentPairs m i, f (otherPairIndex i p)) =
      ∏ j ∈ Finset.univ.erase i, f j := by
  apply Finset.prod_bij (fun p _ => otherPairIndex i p)
  · intro p hp
    have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hinc := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    dsimp [otherPairIndex]
    split_ifs with hpi
    · rw [hpi] at hlt
      exact ne_of_gt hlt
    · exact hpi
  · intro p hp q hq heq
    have hp₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
    have hp₂ := (Finset.mem_filter.mp hp).2
    have hq₁ := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2
    have hq₂ := (Finset.mem_filter.mp hq).2
    dsimp [otherPairIndex] at heq
    split_ifs at heq with hpi hqi hqi
    · exact Prod.ext (hpi.trans hqi.symm) heq
    · rcases hq₂ with hqi' | hqi'
      · contradiction
      · omega
    · rcases hp₂ with hpi' | hpi'
      · contradiction
      · omega
    · have hpi' := hp₂.resolve_left hpi
      have hqi' := hq₂.resolve_left hqi
      exact Prod.ext heq (hpi'.trans hqi'.symm)
  · intro j hj
    have hji := (Finset.mem_erase.mp hj).1
    by_cases hij : i < j
    · refine ⟨(i,j), ?_, ?_⟩
      · simp [incidentPairs, selbergPairs, hij]
      · simp [otherPairIndex]
    · have hji' : j < i := lt_of_le_of_ne (le_of_not_gt hij) hji
      refine ⟨(j,i), ?_, ?_⟩
      · simp [incidentPairs, selbergPairs, hji']
      · simp [otherPairIndex, hji]
  · intro p hp
    rfl

lemma incident_collisionProduct_eq {m : ℕ} (i : Fin (2*m))
    (u : EvenCoordinates m) (t : ℝ) :
    (∏ p ∈ incidentPairs m i, |t-otherPairCoordinate i u p| ^ differenceExponent m) =
      ∏ j ∈ Finset.univ.erase i, |t-u j| ^ differenceExponent m := by
  convert prod_incidentPairs i (fun j => |t-u j| ^ differenceExponent m) using 1
  apply Finset.prod_congr rfl
  intro p hp
  simp only [otherPairCoordinate, otherPairIndex]
  split_ifs <;> rfl

def sectionBetaCoefficient (m : ℕ) (i : Fin (2*m)) (u : EvenCoordinates m) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, betaFactor m (u j)

def sectionDifferenceCoefficient (m : ℕ) (i : Fin (2*m)) (u : EvenCoordinates m) : ℝ :=
  ∏ p ∈ (selbergPairs m).filter (fun p => ¬ (p.1 = i ∨ p.2 = i)),
    |u p.1-u p.2| ^ differenceExponent m

def sectionCoefficient (m : ℕ) (i : Fin (2*m)) (u : EvenCoordinates m) : ℝ :=
  sectionBetaCoefficient m i u * sectionDifferenceCoefficient m i u

lemma differenceProduct_eq_pairs (m : ℕ) (u : EvenCoordinates m) :
    differenceProduct m u = ∏ p ∈ selbergPairs m,
      |u p.1-u p.2| ^ differenceExponent m := by
  simp only [differenceProduct, selbergPairs, Finset.prod_filter]
  rw [← Finset.univ_product_univ, Finset.prod_product]

lemma betaProduct_update (m : ℕ) (i : Fin (2*m)) (u : EvenCoordinates m) (t : ℝ) :
    betaProduct m (Function.update u i t) = betaFactor m t * sectionBetaCoefficient m i u := by
  unfold betaProduct sectionBetaCoefficient
  rw [← Finset.mul_prod_erase Finset.univ (fun j => betaFactor m (Function.update u i t j))
    (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

lemma differenceProduct_update (m : ℕ) (i : Fin (2*m)) (u : EvenCoordinates m) (t : ℝ) :
    differenceProduct m (Function.update u i t) =
      (∏ p ∈ incidentPairs m i,
        |t-otherPairCoordinate i u p| ^ differenceExponent m) *
      sectionDifferenceCoefficient m i u := by
  rw [differenceProduct_eq_pairs]
  rw [← Finset.prod_filter_mul_prod_filter_not (selbergPairs m)
    (fun p => p.1 = i ∨ p.2 = i)]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    rcases hp' with hpi | hpi
    · have hne : p.2 ≠ i := by
        have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        rw [hpi] at hlt
        exact ne_of_gt hlt
      simp [otherPairCoordinate, hpi, Function.update_of_ne hne]
    · by_cases hne : p.1 = i
      · have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        omega
      · simp only [otherPairCoordinate, ite_eq_right hne, Function.update_of_ne hne, hpi,
          Function.update_self]
        rw [abs_sub_comm]
  · apply Finset.prod_congr rfl
    intro p hp
    have hp' := not_or.mp (Finset.mem_filter.mp hp).2
    rw [Function.update_of_ne hp'.1, Function.update_of_ne hp'.2]

lemma mul_betaFactor_eq_endpointPower {m : ℕ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (t*(1-t))*betaFactor m t = (t*(1-t))^(1/(m : ℝ)) := by
  have hB : 0 < t*(1-t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  unfold betaFactor betaExponent
  calc
    _ = (t*(1-t))^(1+(1/(m : ℝ)-1)) := by rw [Real.rpow_add hB, Real.rpow_one]
    _ = _ := by congr 1; ring

/-- Multiplying the actual singular weight by its coordinate beta factor
gives precisely the continuous, endpoint-vanishing scalar flux core. -/
theorem beta_mul_evenWeight_update {m : ℕ} (i : Fin (2*m)) (u : EvenCoordinates m)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    (t*(1-t))*evenWeight m (Function.update u i t) =
      sectionCoefficient m i u * coordinateFluxCore (incidentPairs m i) m
        (otherPairCoordinate i u) t := by
  have hcube : Function.update u i t ∈ openUnitCube m := by
    apply mem_openUnitCube.mpr
    intro j
    by_cases hji : j = i
    · simpa [hji] using ht
    · rw [Function.update_of_ne hji]
      exact ⟨(hu j hji).1, (hu j hji).2⟩
  rw [evenWeight, indicator_of_mem hcube, betaProduct_update, differenceProduct_update]
  unfold sectionCoefficient coordinateFluxCore
  rw [← mul_betaFactor_eq_endpointPower ht]
  ring

theorem beta_mul_evenWeight_update_eq_coordinateCore {m : ℕ} (i : Fin (2*m))
    (u : EvenCoordinates m) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    (t*(1-t))*evenWeight m (Function.update u i t) =
      sectionCoefficient m i u * coordinateFluxCore (Finset.univ.erase i) m u t := by
  rw [beta_mul_evenWeight_update i u ht hu]
  unfold coordinateFluxCore
  rw [incident_collisionProduct_eq]

lemma otherPairCoordinate_mem {m : ℕ} (i : Fin (2*m)) (u : EvenCoordinates m)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1)
    {p : Fin (2*m) × Fin (2*m)} (hp : p ∈ incidentPairs m i) :
    otherPairCoordinate i u p ∈ Icc (0 : ℝ) 1 := by
  have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
  by_cases hpi : p.1 = i
  · have hne : p.2 ≠ i := by rw [hpi] at hlt; exact ne_of_gt hlt
    simpa only [otherPairCoordinate, ite_eq_left hpi] using
      ⟨(hu p.2 hne).1.le, (hu p.2 hne).2.le⟩
  · simpa only [otherPairCoordinate, ite_eq_right hpi] using
      ⟨(hu p.1 hpi).1.le, (hu p.1 hpi).2.le⟩

lemma centeredStatistic_update (m : ℕ) (i : Fin (2*m)) (u : EvenCoordinates m) (t : ℝ) :
    centeredStatistic m (Function.update u i t) =
      t + ∑ j ∈ Finset.univ.erase i, u j - (m : ℝ) := by
  unfold centeredStatistic
  rw [← Finset.add_sum_erase Finset.univ (fun j => Function.update u i t j)
    (Finset.mem_univ i)]
  simp only [Function.update_self]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  exact Function.update_of_ne (Finset.mem_erase.mp hj).1 t u

lemma centered_omittedElementary_update (r : ℕ) {m : ℕ} (i : Fin (2*m))
    (u : EvenCoordinates m) (t : ℝ) :
    omittedElementary r (fun j => Function.update u i t j - 1/2) i =
      omittedElementary r (fun j => u j - 1/2) i := by
  have he : (fun j => Function.update u i t j - 1/2) =
      Function.update (fun j => u j - 1/2) i (t-1/2) := by
    funext j
    by_cases hji : j = i <;> simp [hji, Function.update_of_ne]
  rw [he, omittedElementary_update_self]

/-- The exact coordinate flux of the source weight, with its centered
oscillatory phase. -/
def sourceCoordinateFlux (m : ℕ) (i : Fin (2*m)) (u : EvenCoordinates m)
    (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I*z*(centeredStatistic m (Function.update u i t) : ℂ)) *
    ((t*(1-t)*evenWeight m (Function.update u i t) : ℝ) : ℂ)

/-- The section derivative is given explicitly by the integrable scalar
flux derivative, multiplied by factors independent of that coordinate. -/
def sourceCoordinateFluxDeriv (m : ℕ) (i : Fin (2*m)) (u : EvenCoordinates m)
    (z : ℂ) (t : ℝ) : ℂ :=
  (sectionCoefficient m i u : ℂ) * coordinateFluxDeriv (Finset.univ.erase i) m u z t

lemma sourceCoordinateFlux_eq {m : ℕ} (i : Fin (2*m)) (u : EvenCoordinates m)
    (z : ℂ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    sourceCoordinateFlux m i u z t = (sectionCoefficient m i u : ℂ) *
      coordinateFlux (Finset.univ.erase i) m u z t := by
  rw [sourceCoordinateFlux, beta_mul_evenWeight_update_eq_coordinateCore i u ht hu,
    centeredStatistic_update]
  simp only [Complex.ofReal_mul, coordinateFlux, coordinatePhase]
  ring

lemma hasDerivAt_sourceCoordinateFlux {m : ℕ} (i : Fin (2*m)) (u : EvenCoordinates m)
    (z : ℂ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1)
    (hcol : ∀ j, j ≠ i → t ≠ u j) :
    HasDerivAt (sourceCoordinateFlux m i u z) (sourceCoordinateFluxDeriv m i u z t) t := by
  have he : sourceCoordinateFlux m i u z =ᶠ[𝓝 t]
      (fun y => (sectionCoefficient m i u : ℂ) * coordinateFlux (Finset.univ.erase i) m u z y) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
    exact sourceCoordinateFlux_eq i u z hy hu
  exact ((hasDerivAt_coordinateFlux (Finset.univ.erase i) m u z ht
    (fun j hj => hcol j (Finset.mem_erase.mp hj).1)).const_mul _).congr_of_eventuallyEq he

lemma intervalIntegrable_sourceCoordinateFluxDeriv {m : ℕ} (hm : 0 < m)
    (i : Fin (2*m)) (u : EvenCoordinates m) (z : ℂ)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    IntervalIntegrable (sourceCoordinateFluxDeriv m i u z) volume 0 1 :=
  (intervalIntegrable_coordinateFluxDeriv (Finset.univ.erase i) hm u z
    (fun j hj => ⟨(hu j (Finset.mem_erase.mp hj).1).1.le,
      (hu j (Finset.mem_erase.mp hj).1).2.le⟩)).const_mul _

theorem integral_sourceCoordinateFluxDeriv_eq_zero {m : ℕ} (hm : 0 < m)
    (i : Fin (2*m)) (u : EvenCoordinates m) (z : ℂ)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    (∫ t in (0 : ℝ)..1, sourceCoordinateFluxDeriv m i u z t) = 0 :=
  integral_const_mul_coordinateFluxDeriv_eq_zero (Finset.univ.erase i) hm u z _
    (fun j hj => ⟨(hu j (Finset.mem_erase.mp hj).1).1.le,
      (hu j (Finset.mem_erase.mp hj).1).2.le⟩)

lemma collisionPowerDeriv_eq_div {q c t : ℝ} (ht : t ≠ c) :
    collisionPowerDeriv q c t = q * |t-c|^q / (t-c) := by
  rcases lt_or_gt_of_ne ht with hlt | hgt
  · rw [collisionPowerDeriv, ite_eq_left hlt, abs_of_neg (sub_neg.mpr hlt), neg_sub,
      Real.rpow_sub_one (sub_pos.mpr hlt).ne']
    field_simp
    ring
  · rw [collisionPowerDeriv, ite_eq_right (not_lt.mpr hgt.le),
      abs_of_pos (sub_pos.mpr hgt), Real.rpow_sub_one (sub_pos.mpr hgt).ne']
    ring

lemma sum_collisionProductDeriv_eq {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (q : ℝ) (v : ι → ℝ) {t : ℝ}
    (hcol : ∀ j ∈ s, t ≠ v j) :
    (∑ j ∈ s, (∏ k ∈ s.erase j, |t-v k|^q) * collisionPowerDeriv q (v j) t) =
      q * (∏ j ∈ s, |t-v j|^q) * (∑ j ∈ s, 1/(t-v j)) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [collisionPowerDeriv_eq_div (hcol j hj),
    ← Finset.prod_erase_mul s (fun k => |t-v k|^q) hj]
  ring

/-- The analytic derivative agrees with the familiar rational logarithmic
derivative away from the collision hyperplanes. -/
lemma coordinateFluxCoreDeriv_eq {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (m : ℕ) (v : ι → ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (hcol : ∀ j ∈ s, t ≠ v j) :
    coordinateFluxCoreDeriv s m v t =
      (betaFactor m t * ∏ j ∈ s, |t-v j| ^ differenceExponent m) *
        ((1/(m : ℝ))*(1-2*t) + differenceExponent m*(t*(1-t))*
          ∑ j ∈ s, 1/(t-v j)) := by
  rw [coordinateFluxCoreDeriv, sum_collisionProductDeriv_eq s _ v hcol,
    ← mul_betaFactor_eq_endpointPower ht]
  ring

/-- The unnormalized one-coordinate divergence integrand. -/
def coordinateDivergenceKernel (m r : ℕ) (x : ℝ) (i : Fin (2*m))
    (u : EvenCoordinates m) : ℂ :=
  Complex.exp (Complex.I*(x : ℂ)*(centeredStatistic m u : ℂ)) * (evenWeight m u : ℂ) *
    (omittedElementary (r-1) (fun j => u j-1/2) i : ℂ) *
      ((((1/(m : ℝ))*(1-2*u i) : ℝ) : ℂ) +
        ((differenceExponent m*(u i*(1-u i))*
          ∑ j ∈ Finset.univ.erase i, 1/(u i-u j) : ℝ) : ℂ) +
        Complex.I*(x : ℂ)*((u i*(1-u i) : ℝ) : ℂ))

lemma sourceCoordinateFluxDeriv_eq_kernel {m : ℕ} (i : Fin (2*m))
    (u : EvenCoordinates m) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1)
    (hcol : ∀ j, j ≠ i → t ≠ u j) :
    sourceCoordinateFluxDeriv m i u (x : ℂ) t =
      Complex.exp (Complex.I*(x : ℂ)*
        (centeredStatistic m (Function.update u i t) : ℂ)) *
      (evenWeight m (Function.update u i t) : ℂ) *
      ((((1/(m : ℝ))*(1-2*t) : ℝ) : ℂ) +
        ((differenceExponent m*(t*(1-t))*
          ∑ j ∈ Finset.univ.erase i, 1/(t-u j) : ℝ) : ℂ) +
        Complex.I*(x : ℂ)*((t*(1-t) : ℝ) : ℂ)) := by
  have hcube : Function.update u i t ∈ openUnitCube m := by
    apply mem_openUnitCube.mpr
    intro j
    by_cases hji : j = i
    · simpa [hji] using ht
    · rw [Function.update_of_ne hji]
      exact hu j hji
  have hW : evenWeight m (Function.update u i t) =
      sectionCoefficient m i u *
        (betaFactor m t * ∏ j ∈ Finset.univ.erase i, |t-u j| ^ differenceExponent m) := by
    rw [evenWeight, indicator_of_mem hcube, betaProduct_update, differenceProduct_update,
      incident_collisionProduct_eq]
    unfold sectionCoefficient
    ring
  rw [sourceCoordinateFluxDeriv, coordinateFluxDeriv,
    coordinateFluxCoreDeriv_eq _ _ _ ht (fun j hj => hcol j (Finset.mem_erase.mp hj).1),
    coordinateFlux, coordinateFluxCore, ← mul_betaFactor_eq_endpointPower ht,
    hW, centeredStatistic_update]
  unfold coordinatePhase
  push_cast
  ring

lemma coordinateDivergenceKernel_update_eq {m : ℕ} (r : ℕ) (i : Fin (2*m))
    (u : EvenCoordinates m) (x : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1)
    (hcol : ∀ j, j ≠ i → t ≠ u j) :
    coordinateDivergenceKernel m r x i (Function.update u i t) =
      (omittedElementary (r-1) (fun j => u j-1/2) i : ℂ) *
        sourceCoordinateFluxDeriv m i u (x : ℂ) t := by
  rw [sourceCoordinateFluxDeriv_eq_kernel i u x ht hu hcol]
  unfold coordinateDivergenceKernel
  rw [centered_omittedElementary_update]
  simp only [Function.update_self]
  have hs : (∑ j ∈ Finset.univ.erase i, 1/(t-Function.update u i t j)) =
      ∑ j ∈ Finset.univ.erase i, 1/(t-u j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [hs]
  ring

lemma coordinateDivergenceKernel_update_ae_eq {m : ℕ} (r : ℕ) (i : Fin (2*m))
    (u : EvenCoordinates m) (x : ℝ)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    (fun t => coordinateDivergenceKernel m r x i (Function.update u i t)) =ᵐ[
      volume.restrict (Ioo (0 : ℝ) 1)]
    (fun t => (omittedElementary (r-1) (fun j => u j-1/2) i : ℂ) *
      sourceCoordinateFluxDeriv m i u (x : ℂ) t) := by
  have hnc := (Finset.univ.image u).finite_toSet.countable.ae_notMem
    (volume.restrict (Ioo (0 : ℝ) 1))
  filter_upwards [ae_restrict_mem measurableSet_Ioo, hnc] with t ht hn
  apply coordinateDivergenceKernel_update_eq r i u x ht hu
  intro j hj heq
  exact hn (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, heq.symm⟩)

lemma coordinateDivergenceKernel_update_eq_zero_of_notMem {m : ℕ} (r : ℕ)
    (i : Fin (2*m)) (u : EvenCoordinates m) (x t : ℝ)
    (ht : t ∉ Ioo (0 : ℝ) 1) :
    coordinateDivergenceKernel m r x i (Function.update u i t) = 0 := by
  have hc : Function.update u i t ∉ openUnitCube m := by
    intro h
    have hti := mem_openUnitCube.mp h i
    simp only [Function.update_self] at hti
    exact ht hti
  simp only [coordinateDivergenceKernel, evenWeight_eq_zero_of_notMem hc,
    Complex.ofReal_zero, mul_zero, zero_mul]

lemma integrableOn_coordinateDivergenceKernel_update {m : ℕ} (hm : 0 < m)
    (r : ℕ) (i : Fin (2*m)) (u : EvenCoordinates m) (x : ℝ)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun t => coordinateDivergenceKernel m r x i (Function.update u i t))
      (Ioo (0 : ℝ) 1) := by
  have hs : IntegrableOn (sourceCoordinateFluxDeriv m i u (x : ℂ)) (Ioo (0 : ℝ) 1) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (intervalIntegrable_sourceCoordinateFluxDeriv hm i u (x : ℂ) hu)
  exact (hs.const_mul _).congr (coordinateDivergenceKernel_update_ae_eq r i u x hu).symm

lemma integrable_coordinateDivergenceKernel_update {m : ℕ} (hm : 0 < m)
    (r : ℕ) (i : Fin (2*m)) (u : EvenCoordinates m) (x : ℝ)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    Integrable (fun t => coordinateDivergenceKernel m r x i (Function.update u i t)) :=
  (integrableOn_coordinateDivergenceKernel_update hm r i u x hu).integrable_of_forall_notMem_eq_zero
      (fun t ht => coordinateDivergenceKernel_update_eq_zero_of_notMem r i u x t ht)

/-- Actual coordinate integration by parts for the singular Selberg weight
and the omitted elementary polynomial. This is the section identity needed
by Fubini before summing the coordinate divergences. -/
theorem integral_coordinateDivergenceKernel_update_eq_zero {m : ℕ} (hm : 0 < m)
    (r : ℕ) (i : Fin (2*m)) (u : EvenCoordinates m) (x : ℝ)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    (∫ t : ℝ, coordinateDivergenceKernel m r x i (Function.update u i t)) = 0 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Ioo (0 : ℝ) 1)
    (fun t ht => coordinateDivergenceKernel_update_eq_zero_of_notMem r i u x t ht)]
  rw [integral_congr_ae (coordinateDivergenceKernel_update_ae_eq r i u x hu),
    integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_sourceCoordinateFluxDeriv_eq_zero hm i u (x : ℂ) hu, mul_zero]

lemma sectionBetaCoefficient_nonneg {m : ℕ} (i : Fin (2*m)) (u : EvenCoordinates m)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    0 ≤ sectionBetaCoefficient m i u := by
  apply Finset.prod_nonneg
  intro j hj
  apply Real.rpow_nonneg
  exact (mul_pos (hu j (Finset.mem_erase.mp hj).1).1
    (sub_pos.mpr (hu j (Finset.mem_erase.mp hj).1).2)).le

lemma sectionDifferenceCoefficient_nonneg_le_one {m : ℕ} (i : Fin (2*m))
    (u : EvenCoordinates m) (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    0 ≤ sectionDifferenceCoefficient m i u ∧ sectionDifferenceCoefficient m i u ≤ 1 := by
  have hq : 0 ≤ differenceExponent m := by unfold differenceExponent; positivity
  constructor
  · apply Finset.prod_nonneg
    intro p hp
    exact Real.rpow_nonneg (abs_nonneg _) _
  · apply Finset.prod_le_one₀
    · intro p hp
      exact Real.rpow_nonneg (abs_nonneg _) _
    · intro p hp
      have hp' := not_or.mp (Finset.mem_filter.mp hp).2
      apply Real.rpow_le_one (abs_nonneg _) _ hq
      apply abs_le.mpr
      constructor <;> linarith [(hu p.1 hp'.1).1, (hu p.1 hp'.1).2,
        (hu p.2 hp'.2).1, (hu p.2 hp'.2).2]

lemma abs_sectionCoefficient_le {m : ℕ} (i : Fin (2*m)) (u : EvenCoordinates m)
    (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    |sectionCoefficient m i u| ≤ sectionBetaCoefficient m i u := by
  have hb := sectionBetaCoefficient_nonneg i u hu
  have hd := sectionDifferenceCoefficient_nonneg_le_one i u hu
  rw [sectionCoefficient, abs_of_nonneg (mul_nonneg hb hd.1)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hd.2 hb

lemma abs_omittedElementary_centered_le_card {m : ℕ} (r : ℕ) (i : Fin (2*m))
    (u : EvenCoordinates m) (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    |omittedElementary r (fun j => u j-1/2) i| ≤
      (((Finset.univ.erase i).powersetCard r).card : ℝ) := by
  unfold omittedElementary elementaryOn
  calc
    _ ≤ ∑ s ∈ (Finset.univ.erase i).powersetCard r, |∏ j ∈ s, (u j-1/2)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ (Finset.univ.erase i).powersetCard r, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro s hs
      rw [Finset.abs_prod]
      apply Finset.prod_le_one₀
      · intro j hj
        exact abs_nonneg _
      · intro j hj
        have hji := (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hs).1 hj)).1
        apply abs_le.mpr
        constructor <;> linarith [(hu j hji).1, (hu j hji).2]
    _ = _ := by simp

/-- The complete coordinate-constant multiplier has an integrable beta
product majorant on the remaining coordinates. -/
lemma norm_omitted_mul_sectionCoefficient_le {m : ℕ} (r : ℕ) (i : Fin (2*m))
    (u : EvenCoordinates m) (hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) :
    ‖(omittedElementary r (fun j => u j-1/2) i : ℂ) * (sectionCoefficient m i u : ℂ)‖ ≤
      (((Finset.univ.erase i).powersetCard r).card : ℝ) * sectionBetaCoefficient m i u := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul (abs_omittedElementary_centered_le_card r i u hu)
    (abs_sectionCoefficient_le i u hu) (abs_nonneg _) (Nat.cast_nonneg _)

lemma coordinateDivergenceKernel_update_eq_zero_of_bad_other {m : ℕ} (r : ℕ)
    (i : Fin (2*m)) (u : EvenCoordinates m) (x : ℝ)
    (hu : ¬ ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1) (t : ℝ) :
    coordinateDivergenceKernel m r x i (Function.update u i t) = 0 := by
  have hc : Function.update u i t ∉ openUnitCube m := by
    intro h
    apply hu
    intro j hji
    have hj := mem_openUnitCube.mp h j
    rw [Function.update_of_ne hji] at hj
    exact hj
  simp only [coordinateDivergenceKernel, evenWeight_eq_zero_of_notMem hc,
    Complex.ofReal_zero, mul_zero, zero_mul]

theorem integral_coordinateDivergenceKernel_update_eq_zero_all {m : ℕ} (hm : 0 < m)
    (r : ℕ) (i : Fin (2*m)) (u : EvenCoordinates m) (x : ℝ) :
    (∫ t : ℝ, coordinateDivergenceKernel m r x i (Function.update u i t)) = 0 := by
  by_cases hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1
  · exact integral_coordinateDivergenceKernel_update_eq_zero hm r i u x hu
  · simp_rw [coordinateDivergenceKernel_update_eq_zero_of_bad_other r i u x hu]
    exact integral_zero _ _

lemma integrable_coordinateDivergenceKernel_update_all {m : ℕ} (hm : 0 < m)
    (r : ℕ) (i : Fin (2*m)) (u : EvenCoordinates m) (x : ℝ) :
    Integrable (fun t => coordinateDivergenceKernel m r x i (Function.update u i t)) := by
  by_cases hu : ∀ j, j ≠ i → u j ∈ Ioo (0 : ℝ) 1
  · exact integrable_coordinateDivergenceKernel_update hm r i u x hu
  · simp_rw [coordinateDivergenceKernel_update_eq_zero_of_bad_other r i u x hu]
    exact integrable_zero _ _ _

end SineBetaBKT.Fang

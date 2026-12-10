module

public import SineBetaBKT.CircularMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Vandermonde

/-! Tag the first label in the finite circular ensemble and rotate it to
the origin. The transformation is carried out on principal angles, using
the Haar measure of the additive circle to treat the wrap at the cut. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set MeasureTheory Complex
open scoped BigOperators ENNReal

namespace SineBetaBKT.CircularPalm

local notation "L" => (2*Real.pi)
local notation "Torus" => AddCircle L
local instance : Fact (0 < L) := ⟨Real.two_pi_pos⟩

/-- Unnormalised Lebesgue measure on the principal angles. -/
def principalMeasure : Measure ℝ := volume.restrict (Ico (-Real.pi) Real.pi)

instance : IsFiniteMeasure principalMeasure := ⟨by simp [principalMeasure, Real.volume_Ico]⟩

/-- Principal angle of the difference from the tagged point. -/
def relativeAngle (t x : ℝ) : ℝ :=
  (AddCircle.equivIco L (-Real.pi) ((x:Real.Angle)-(t:Real.Angle))).val

private theorem principal_endpoint : -Real.pi+L = Real.pi := by ring

theorem relativeAngle_mem (t x : ℝ) : relativeAngle t x ∈ Ico (-Real.pi) Real.pi := by
  simpa only [principal_endpoint, relativeAngle] using
    (AddCircle.equivIco L (-Real.pi) ((x:Real.Angle)-(t:Real.Angle))).property

theorem measurable_relativeAngle : Measurable (fun p : ℝ × ℝ => relativeAngle p.1 p.2) :=
  measurable_subtype_coe.comp ((AddCircle.measurableEquivIco L (-Real.pi)).measurable.comp
    ((AddCircle.measurable_mk'.comp measurable_snd).sub (AddCircle.measurable_mk'.comp measurable_fst)))

private theorem measurePreserving_circleProjection :
    MeasurePreserving ((↑) : ℝ → Torus) principalMeasure volume := by
  simpa only [principalMeasure, restrict_Ico_eq_restrict_Ioc, principal_endpoint] using
    AddCircle.measurePreserving_mk L (-Real.pi)

private theorem measurePreserving_circleRepresentative :
    MeasurePreserving (fun z : Torus => (AddCircle.equivIco L (-Real.pi) z).val)
      volume principalMeasure := by
  let rep : Torus → ℝ := fun z => (AddCircle.equivIco L (-Real.pi) z).val
  have hm : Measurable rep := measurable_subtype_coe.comp (AddCircle.measurableEquivIco L (-Real.pi)).measurable
  refine ⟨hm, ?_⟩
  rw [← measurePreserving_circleProjection.map_eq, Measure.map_map hm measurePreserving_circleProjection.measurable]
  have he : rep ∘ ((↑) : ℝ → Torus) =ᵐ[principalMeasure] id := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ico : MeasurableSet
      (Ico (-Real.pi) Real.pi))] with x hx
    exact AddCircle.equivIco_coe_of_mem (p := L) (a := -Real.pi) (by rwa [principal_endpoint])
  rw [Measure.map_congr he, Measure.map_id]

/-- Rotation by the tagged angle preserves the unnormalized angle measure. -/
theorem measurePreserving_relativeAngle (t : ℝ) :
    MeasurePreserving (relativeAngle t) principalMeasure principalMeasure := by
  have he : relativeAngle t = fun x : ℝ => (AddCircle.equivIco L (-Real.pi) ((x:Torus)+(-(t:Torus)))).val := by
    funext x
    exact congrArg (fun z => (AddCircle.equivIco L (-Real.pi) z).val) (sub_eq_add_neg (x:Torus) (t:Torus))
  rw [he]
  exact measurePreserving_circleRepresentative.comp
    ((measurePreserving_add_right (volume : Measure Torus) (-(t:Torus))).comp measurePreserving_circleProjection)

theorem circleExp_relativeAngle (t x : ℝ) :
    Complex.exp ((relativeAngle t x:ℂ)*I) = Complex.exp (((x-t:ℝ):ℂ)*I) := by
  have he : ((relativeAngle t x:ℝ):Real.Angle) = ((x-t:ℝ):Real.Angle) := by
    rw [Real.Angle.coe_sub]
    exact AddCircle.coe_equivIco
  have h := congrArg (fun z : Real.Angle => (Real.Angle.toCircle z : ℂ)) he
  simpa only [Real.Angle.toCircle_coe, Circle.coe_exp] using h

theorem relativeAngle_eq_sub_of_mem {t x : ℝ} (hx : x-t ∈ Ico (-Real.pi) Real.pi) :
    relativeAngle t x = x-t := by
  unfold relativeAngle
  rw [← Real.Angle.coe_sub]
  exact AddCircle.equivIco_coe_of_mem (p := L) (a := -Real.pi) (by rwa [principal_endpoint])

/-- Product Lebesgue measure on the principal angle box. -/
def principalBoxMeasure (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => principalMeasure)

instance (n : ℕ) : IsFiniteMeasure (principalBoxMeasure n) := by
  unfold principalBoxMeasure
  infer_instance

theorem principalBoxMeasure_eq (n : ℕ) :
    principalBoxMeasure n = (volume : Measure (Fin n → ℝ)).restrict (circularAngleBox n) := by
  unfold principalBoxMeasure principalMeasure
  have he : circularAngleBox n = Set.pi univ (fun _ => Ico (-Real.pi) Real.pi) := by
    ext θ
    simp [circularAngleBox]
  rw [he, volume_pi, Measure.restrict_pi_pi]

/-- Rotate the tail of the labelled angle vector around a fixed anchor. -/
def relativeAngles {n : ℕ} (t : ℝ) (θ : Fin n → ℝ) : Fin n → ℝ :=
  fun j => relativeAngle t (θ j)

theorem measurePreserving_relativeAngles (n : ℕ) (t : ℝ) :
    MeasurePreserving (relativeAngles (n := n) t) (principalBoxMeasure n) (principalBoxMeasure n) :=
  measurePreserving_pi _ _ (fun _ => measurePreserving_relativeAngle t)

/-- The unnormalized tilted circular Jacobi weight with the specified
tagged CβE point at angle zero. -/
def anchoredWeight {n : ℕ} (β : ℝ) (θ : Fin n → ℝ) : ℝ :=
  circularWeight β (Fin.cons 0 θ)

theorem circularWeight_translate {n : ℕ} (β t : ℝ) (θ : Fin n → ℝ) :
    circularWeight β (fun j => θ j-t) = circularWeight β θ := by
  have hExp (x : ℝ) : Complex.exp (((x-t:ℝ):ℂ)*I) =
      Complex.exp ((x:ℂ)*I)*Complex.exp (-(t:ℂ)*I) := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, neg_mul, Complex.exp_neg, div_eq_mul_inv]
  have hN : ‖Complex.exp (-(t:ℂ)*I)‖ = 1 := by
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  unfold circularWeight
  apply Finset.prod_congr rfl
  intro j _
  apply Finset.prod_congr rfl
  intro k _
  rw [hExp, hExp, ← sub_mul, norm_mul, hN, mul_one]

/-- The rotation fixes every chord weight and sends the tagged coordinate
to zero. This is the exact finite density identity before normalisation. -/
theorem circularWeight_cons_eq_anchoredWeight {n : ℕ} (β t : ℝ) (θ : Fin n → ℝ) :
    circularWeight β (Fin.cons t θ) = anchoredWeight β (relativeAngles t θ) := by
  let ξ : Fin (n+1) → ℝ := Fin.cons t θ
  let η : Fin (n+1) → ℝ := Fin.cons 0 (relativeAngles t θ)
  change circularWeight β ξ = circularWeight β η
  rw [← circularWeight_translate β t]
  have hD (j : Fin (n+1)) :
      Complex.exp ((((ξ j)-t:ℝ):ℂ)*I) =
        Complex.exp ((η j:ℂ)*I) := by
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [ξ,η]
    · exact (circleExp_relativeAngle t (θ i)).symm
  unfold circularWeight
  simp only [hD]

/-- The finite circular Jacobi law at the real tilt `δ=β/2`, with the
anchor removed. Its density is the anchored circular weight. -/
def unnormalizedAnchoredMeasure (n : ℕ) (β : ℝ) : Measure (Fin n → ℝ) :=
  (principalBoxMeasure n).withDensity (fun θ => ENNReal.ofReal (anchoredWeight β θ))

def anchoredMeasure (n : ℕ) (β : ℝ) : Measure (Fin n → ℝ) :=
  let ν := unnormalizedAnchoredMeasure n β
  (ν univ)⁻¹ • ν

def uniformPrincipalMeasure : Measure ℝ := (principalMeasure univ)⁻¹ • principalMeasure

theorem continuous_anchoredWeight (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    Continuous (anchoredWeight (n := n) β) := by
  apply (continuous_circularWeight hβ).comp
  apply continuous_pi
  intro j
  refine Fin.cases ?_ (fun k => ?_) j
  · exact continuous_const
  · exact continuous_apply k

private theorem unnormalizedAnchoredMeasure_univ_lt_top (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    unnormalizedAnchoredMeasure n β univ < ∞ := by
  have hcompact : IsCompact (circularClosedBox n) := by
    unfold circularClosedBox
    exact isCompact_univ_pi (fun _ => isCompact_Icc)
  have hsubset : circularAngleBox n ⊆ circularClosedBox n := by
    intro θ hθ
    exact fun j _ => Ico_subset_Icc_self (hθ j)
  have hi : Integrable (anchoredWeight (n := n) β) (principalBoxMeasure n) := by
    rw [principalBoxMeasure_eq]
    exact ((continuous_anchoredWeight n hβ).continuousOn.integrableOn_compact hcompact).mono_set hsubset
  rw [unnormalizedAnchoredMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact hi.lintegral_lt_top

theorem anchoredMeasure_isFinite (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    IsFiniteMeasure (anchoredMeasure n β) := by
  let B := unnormalizedAnchoredMeasure n β
  refine ⟨?_⟩
  change ((B univ)⁻¹ • B) univ < ∞
  rw [Measure.smul_apply, smul_eq_mul]
  by_cases h : B univ = 0
  · simp [h]
  · rw [ENNReal.inv_mul_cancel h (unnormalizedAnchoredMeasure_univ_lt_top n hβ).ne]
    exact ENNReal.one_lt_top

/-- Keep the tagged angle and rotate the other labels into its frame. -/
def taggedCircularAngles (n : ℕ) (θ : Fin (n+1) → ℝ) : ℝ × (Fin n → ℝ) :=
  (θ 0, relativeAngles (θ 0) (Fin.tail θ))

private theorem measurePreserving_tagged_base (n : ℕ) :
    MeasurePreserving (taggedCircularAngles n) (principalBoxMeasure (n+1))
      (principalMeasure.prod (principalBoxMeasure n)) := by
  have hm : Measurable (fun p : ℝ × (Fin n → ℝ) => relativeAngles p.1 p.2) := by
    apply measurable_pi_iff.2
    intro j
    exact measurable_relativeAngle.comp (measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd))
  have hG := (MeasurePreserving.id principalMeasure).skew_product (g := fun t θ => relativeAngles t θ)
    hm (ae_of_all _ fun t => (measurePreserving_relativeAngles n t).map_eq)
  have hE := measurePreserving_piFinSuccAbove
    (fun _ : Fin (n+1) => principalMeasure) (0 : Fin (n+1))
  exact hG.comp hE

private theorem circularWeight_tagged (n : ℕ) (β : ℝ) (θ : Fin (n+1) → ℝ) :
    circularWeight β θ = anchoredWeight β (taggedCircularAngles n θ).2 := by
  have h := circularWeight_cons_eq_anchoredWeight β (θ 0) (Fin.tail θ)
  simpa only [Fin.cons_self_tail, taggedCircularAngles] using h

theorem map_unnormalizedCircular_tagged (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    (unnormalizedCircularMeasure (n+1) β).map (taggedCircularAngles n) =
      principalMeasure.prod (unnormalizedAnchoredMeasure n β) := by
  let F := taggedCircularAngles n
  have hF := measurePreserving_tagged_base n
  have hm : Measurable (fun p : ℝ × (Fin n → ℝ) =>
      ENNReal.ofReal (anchoredWeight β p.2)) :=
    ((continuous_anchoredWeight n hβ).measurable.comp measurable_snd).ennreal_ofReal
  let _ : IsFiniteMeasure (unnormalizedAnchoredMeasure n β) :=
    ⟨unnormalizedAnchoredMeasure_univ_lt_top n hβ⟩
  rw [unnormalizedAnchoredMeasure, prod_withDensity_right
    (continuous_anchoredWeight n hβ).measurable.ennreal_ofReal]
  ext s hs
  rw [Measure.map_apply hF.measurable hs, unnormalizedCircularMeasure,
    ← principalBoxMeasure_eq, withDensity_apply _ (hF.measurable hs), withDensity_apply _ hs]
  simp only [circularWeight_tagged n β]
  exact hF.setLIntegral_comp_preimage hs hm


 
theorem measurePreserving_taggedCircular (n : ℕ) {β : ℝ} (hβ : 0 < β) :
    MeasurePreserving (taggedCircularAngles n) (circularAngleMeasure (n+1) β)
      (uniformPrincipalMeasure.prod (anchoredMeasure n β)) := by
  let A := unnormalizedCircularMeasure (n+1) β
  let B := unnormalizedAnchoredMeasure n β
  let _ : IsFiniteMeasure B := ⟨unnormalizedAnchoredMeasure_univ_lt_top n hβ⟩
  have hF := (measurePreserving_tagged_base n).measurable
  have hMap : A.map (taggedCircularAngles n) = principalMeasure.prod B :=
    map_unnormalizedCircular_tagged n hβ
  have hmass : A univ = principalMeasure univ * B univ := by
    have h := congrArg (fun μ : Measure (ℝ × (Fin n → ℝ)) => μ univ) hMap
    rw [Measure.map_apply hF MeasurableSet.univ, preimage_univ,
      ← Set.univ_prod_univ, Measure.prod_prod] at h
    exact h
  refine ⟨hF,?_⟩
  change ((A univ)⁻¹ • A).map (taggedCircularAngles n) =
    ((principalMeasure univ)⁻¹ • principalMeasure).prod ((B univ)⁻¹ • B)
  rw [Measure.map_smul _ hF.aemeasurable, hMap, hmass,
    Measure.prod_smul_right, Measure.prod_smul_left, smul_smul,
    ENNReal.mul_inv (Or.inr (measure_lt_top B univ).ne) (Or.inl (measure_lt_top principalMeasure univ).ne),
    mul_comm]

/-- The anchored weight is exactly the ordinary circular Jacobi density
with exponent `2δ=β` on each chord to the origin. -/
theorem anchoredWeight_eq {n : ℕ} (β : ℝ) (θ : Fin n → ℝ) :
    anchoredWeight β θ =
      (∏ j, ‖Complex.exp ((θ j:ℂ)*I)-1‖^β) * circularWeight β θ := by
  unfold anchoredWeight circularWeight
  rw [Fin.prod_univ_succ]
  congr 1
  · rw [Finset.prod_filter, Fin.prod_univ_succ]
    simp only [lt_irrefl, ite_false, one_mul, Fin.cons_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, Fin.succ_pos, ite_true, Fin.cons_succ, norm_sub_rev]
  · apply Finset.prod_congr rfl
    intro j _
    rw [Finset.prod_filter, Fin.prod_univ_succ, Finset.prod_filter]
    simp only [not_lt_zero, ite_false, one_mul, Fin.succ_lt_succ_iff, Fin.cons_succ]

private theorem circularWeight_eq_norm_det {n : ℕ} (β : ℝ) (θ : Fin n → ℝ) :
    circularWeight β θ =
      ‖(Matrix.vandermonde (fun j : Fin n => Complex.exp ((θ j:ℂ)*I))).det‖^β := by
  rw [Matrix.det_vandermonde, norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _) β]
  unfold circularWeight
  apply Finset.prod_congr rfl
  intro j _
  rw [norm_prod, ← Real.finsetProd_rpow _ _ (fun _ _ => norm_nonneg _) β]
  have he : Finset.univ.filter (j < ·) = Finset.Ioi j := by
    ext k
    simp
  rw [he]
  exact Finset.prod_congr rfl (fun k _ => by rw [norm_sub_rev])


 
theorem circularWeight_perm {n : ℕ} (β : ℝ) (e : Equiv.Perm (Fin n)) (θ : Fin n → ℝ) :
    circularWeight β (θ ∘ e) = circularWeight β θ := by
  rw [circularWeight_eq_norm_det, circularWeight_eq_norm_det]
  have he : Matrix.vandermonde (fun j : Fin n => Complex.exp (((θ ∘ e) j:ℂ)*I)) =
      (Matrix.vandermonde (fun j : Fin n => Complex.exp ((θ j:ℂ)*I))).submatrix e id := by
    ext i j
    simp [Matrix.vandermonde, Matrix.submatrix]
  rw [he, Matrix.det_permute, norm_mul]
  have hs : ‖(((Equiv.Perm.sign e : ℤˣ) : ℤ) : ℂ)‖ = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign e) with hp | hm
    · simp [hp]
    · simp [hm]
  rw [hs, one_mul]

/-- Reindexing the labelled angle vector preserves the normalized finite
circular measure. -/
theorem measurePreserving_circularPerm (n : ℕ) {β : ℝ} (hβ : 0 < β)
    (e : Equiv.Perm (Fin n)) :
    MeasurePreserving (fun θ : Fin n → ℝ => θ ∘ e) (circularAngleMeasure n β)
      (circularAngleMeasure n β) := by
  have hb : MeasurePreserving (fun θ : Fin n → ℝ => θ ∘ e) (principalBoxMeasure n)
      (principalBoxMeasure n) := by
    have h := measurePreserving_piCongrLeft (fun _ : Fin n => principalMeasure) e.symm
    change MeasurePreserving _ (principalBoxMeasure n) (principalBoxMeasure n) at h
    convert h using 1
    funext θ j
    simpa only [Equiv.symm_apply_apply, Function.comp_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply e.symm (β := fun _ => ℝ) θ (e j)).symm
  let A := unnormalizedCircularMeasure n β
  have hmap : A.map (fun θ : Fin n → ℝ => θ ∘ e) = A := by
    ext s hs
    rw [Measure.map_apply hb.measurable hs]
    change unnormalizedCircularMeasure n β ((fun θ : Fin n → ℝ => θ ∘ e) ⁻¹' s) =
      unnormalizedCircularMeasure n β s
    rw [unnormalizedCircularMeasure, ← principalBoxMeasure_eq,
      withDensity_apply _ (hb.measurable hs), withDensity_apply _ hs]
    have he : (fun θ : Fin n → ℝ => ENNReal.ofReal (circularWeight β θ)) =
        fun θ => ENNReal.ofReal (circularWeight β (θ ∘ e)) := by
      funext θ
      rw [circularWeight_perm]
    conv_lhs => rw [he]
    exact hb.setLIntegral_comp_preimage hs (continuous_circularWeight hβ).measurable.ennreal_ofReal
  refine ⟨hb.measurable, ?_⟩
  change ((A univ)⁻¹ • A).map (fun θ : Fin n → ℝ => θ ∘ e) = (A univ)⁻¹ • A
  rw [Measure.map_smul _ hb.measurable.aemeasurable, hmap]

end SineBetaBKT.CircularPalm

module

public import SineBetaBKT.PhaseSourceAssembly
public import SineBetaBKT.CircularPalmAnchoredCountLimit

/-! The phase and count handoffs feed the same represented entrance used
in the exact conditional BKT theorem. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open SineBetaBKT.CappedBrownianShift SineBetaBKT.PhaseEntranceInputs
open SineBetaBKT.CanonicalPhaseFamily SineBetaBKT.CircularPalm SineBetaBKT.PhasePalmCount

namespace SineBetaBKT

/-- A terminal angle independent of the two phase endpoints gives the
same half-open angle count law as an independent product coordinate. -/
theorem map_angleCount_eq_product_of_independent_terminal
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) (u v θ : Ω → ℝ)
    (hu : Measurable u) (hv : Measurable v) (hθ : Measurable θ)
    (hind : IndepFun (fun w => (u w,v w)) θ μ)
    (hlaw : μ.map θ = terminalAngleMeasure a) :
    μ.map (fun w => angleCount (2*Real.pi) (u w) (v w) (θ w)) =
      (μ.prod (terminalAngleMeasure a)).map
        (fun p => angleCount (2*Real.pi) (u p.1) (v p.1) p.2) := by
  let ν := terminalAngleMeasure a
  let _ : IsProbabilityMeasure ν := terminalAngleMeasure_isProbability ha
  let E := fun w => (u w,v w)
  let G := fun p : (ℝ × ℝ) × ℝ => angleCount (2*Real.pi) p.1.1 p.1.2 p.2
  have hE : Measurable E := hu.prodMk hv
  have hG : Measurable G := measurable_angleCount_of_endpoints
    (measurable_fst.comp measurable_fst) (measurable_snd.comp measurable_fst) measurable_snd _
  have hProd : (μ.map E).prod ν = (μ.prod ν).map (Prod.map E id) := by
    simpa only [Measure.map_id] using Measure.map_prod_map μ ν hE measurable_id
  calc
    _ = (μ.map (fun w => (E w,θ w))).map G :=
      (Measure.map_map hG (hE.prodMk hθ)).symm
    _ = ((μ.map E).prod ν).map G := by
      rw [(productLaw_of_indep E θ hE hθ hind hlaw).map_eq]
    _ = _ := by
      rw [hProd, Measure.map_map hG (hE.prodMap measurable_id)]
      rfl

/-- The independent terminal angle avoids every fixed phase level almost
surely. Consequently a deterministic spectral endpoint is absent from
the represented configuration. -/
theorem ae_not_mem_of_terminal_angle_representation
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a r : ℝ} (ha : 0 < a) (phase : ℝ → Ω → ℝ) (hr : Measurable (phase r))
    (C : Ω × ℝ → Configuration)
    (hLevel : ∀ᵐ p ∂μ.prod (terminalAngleMeasure a),
      (C p).val = {s | ∃ k : ℤ, p.2+(k:ℝ)*(2*Real.pi) = phase s p.1}) :
    ∀ᵐ p ∂μ.prod (terminalAngleMeasure a), r ∉ (C p).val := by
  let ν := terminalAngleMeasure a
  let _ : IsProbabilityMeasure ν := terminalAngleMeasure_isProbability ha
  have habs : ν ≪ (volume : Measure ℝ) :=
    (withDensity_absolutelyContinuous _ _).trans Measure.restrict_le_self.absolutelyContinuous
  have hAvoid (k : ℤ) :
      ∀ᵐ p ∂μ.prod ν, p.2+(k:ℝ)*(2*Real.pi) ≠ phase r p.1 := by
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (measurable_snd.add_const ((k:ℝ)*(2*Real.pi))) (hr.comp measurable_fst)).compl).2
    apply ae_of_all
    intro w
    rw [ae_iff]
    have he : {θ : ℝ | ¬ θ+(k:ℝ)*(2*Real.pi) ≠ phase r w} =
        {phase r w-(k:ℝ)*(2*Real.pi)} := by
      ext θ
      simp only [mem_ofPred_eq, not_ne_iff, mem_singleton_iff, eq_sub_iff_add_eq]
    change ν {θ : ℝ | ¬ θ+(k:ℝ)*(2*Real.pi) ≠ phase r w} = 0
    rw [he]
    exact habs (measure_singleton _)
  filter_upwards [hLevel, ae_all_iff.2 hAvoid] with p hp hθ
  rw [hp]
  exact fun ⟨k,hk⟩ => hθ k hk

universe u

variable {P : Measure ContinuousPairPath}
variable {hB : IsBrownianReal continuousFirstDriver P} {hC : IsBrownianReal continuousSecondDriver P}

/-- The MoM count-law handoff can be supplied directly at retained rank.
The ordinary compact pair bound controls the anchored first moments. -/
def RepresentedPhaseEntrance.ofAnchoredCountLaws
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {a : ℝ} (ha : 0 < a) {ν : ℝ → Measure ℝ}
    (E : ActualPhaseEntrance (P := P) (hB := hB) (hC := hC) (μ := μ) a ν)
    (C : Ω × ℝ → Configuration)
    (hReg : ∀ x y, 0 < x → x ≤ y → ∀ᵐ w ∂μ,
      ContinuousOn (fun r => E.phase r 0 w) (Icc x y) ∧
      StrictMonoOn (fun r => E.phase r 0 w) (Icc x y))
    (hLevel : ∀ᵐ p ∂μ.prod (terminalAngleMeasure a),
      (C p).val = {r | ∃ k : ℤ, p.2+(k:ℝ)*(2*Real.pi) = E.phase r 0 p.1})
    (hCmeas : AEMeasurable C (μ.prod (terminalAngleMeasure a)))
    (hCount : HasAnchoredRationalCountLawLimit (2*a) (μ.prod (terminalAngleMeasure a)) C)
    (hSq : HasCircularCompactPairSquareBound (2*a)) :
    RepresentedPhaseEntrance.{u} (P := P) (hB := hB) (hC := hC) a ν := by
  let _ := terminalAngleMeasure_isProbability ha
  exact {
    Sample := Ω
    law := μ
    entrance := E
    configurations := C
    spectral_regular := hReg
    levels := hLevel
    anchored_tests := anchoredPointTestLimit_of_rational_count_laws (mul_pos two_pos ha)
      hCmeas hCount hSq }

end SineBetaBKT

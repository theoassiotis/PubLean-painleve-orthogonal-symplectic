import JointMoments.IntensityVarianceMoment
import JointMoments.ConfigurationFromISDE
import ISDE.Intertwiners.HuaPickrellExplicitEquilibrium
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! The initial exterior-void event in Lemma 2.14. The finite diagonal
intensity has vanishing tails; the first correlation identity and Markov's
inequality then give positive probability of no exterior points. -/

open Filter MeasureTheory Set
open scoped ENNReal Topology
open OrbitalBeta.Draft

namespace JointMoments
noncomputable section

/-- The diagonal trace outside growing intervals tends to zero. -/
theorem tendsto_lintegral_huaPickrellBesselKernel_exterior {s : ℝ}
    (hs : -(1 / 2 : ℝ) < s) :
    Tendsto (fun n : ℕ => ∫⁻ x in {x : ℝ | (n : ℝ) + 1 < |x|},
      ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) atTop (𝓝 0) := by
  let B (n : ℕ) : Set ℝ := {x | (n : ℝ) + 1 < |x|}
  have hm (n : ℕ) : MeasurableSet (B n) :=
    (isOpen_lt continuous_const continuous_abs).measurableSet
  let ν : Measure ℝ := (volume.restrict (B 0)).withDensity
    (fun x => ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x))
  have hν : ν univ < ∞ := by
    rw [show ν univ = ∫⁻ x in B 0,
      ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x) by
        dsimp only [ν]
        rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]]
    simpa only [B, Nat.cast_zero, zero_add, Real.rpow_zero, one_mul] using
      lintegral_absRpow_huaPickrellBesselKernel_tail_lt_top s 0 hs (by linarith)
  have hanti : Antitone B := by
    intro n m hnm x hx
    change (n : ℝ) + 1 < |x|
    change (m : ℝ) + 1 < |x| at hx
    linarith [Nat.cast_le (α := ℝ).mpr hnm]
  have hinter : (⋂ n, B n) = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hx
    obtain ⟨n, hn⟩ := exists_nat_gt |x|
    have h := hx n
    change (n : ℝ) + 1 < |x| at h
    linarith
  have ht := tendsto_measure_iInter_atTop (μ := ν) (fun n => (hm n).nullMeasurableSet)
    hanti ⟨0, (measure_mono (subset_univ _) |>.trans_lt hν).ne⟩
  rw [hinter, measure_empty] at ht
  convert ht using 1
  funext n
  change _ = ν (B n)
  dsimp only [ν]
  rw [withDensity_apply _ (hm n), Measure.restrict_restrict (hm n),
    inter_eq_left.mpr (hanti (Nat.zero_le n))]

/-- The exterior diagonal trace can be made less than one. -/
theorem exists_pos_lintegral_huaPickrellBesselKernel_exterior_lt_one {s : ℝ}
    (hs : -(1 / 2 : ℝ) < s) :
    ∃ R : ℝ, 0 < R ∧ (∫⁻ x in {x : ℝ | R < |x|},
      ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1 := by
  have h := (tendsto_lintegral_huaPickrellBesselKernel_exterior hs).eventually
    (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))
  obtain ⟨n, hn⟩ := h.exists
  exact ⟨(n : ℝ) + 1, by positivity, hn⟩

/-- There are no signed labels outside the closed interval of radius `R`. -/
def signedExteriorVoid (R : ℝ) : Set Omega :=
  {ω | ∀ i : ℕ ⊕ ℕ, |ISDE.huaPickrellSignedPoint ω i| ≤ R}

theorem measurableSet_signedExteriorVoid (R : ℝ) : MeasurableSet (signedExteriorVoid R) := by
  unfold signedExteriorVoid
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hm : Measurable (fun ω => |ISDE.huaPickrellSignedPoint ω i|) :=
    continuous_abs.measurable.comp (ISDE.measurable_huaPickrellSignedPoint i)
  exact measurableSet_le hm measurable_const

/-- Markov's inequality turns an exterior trace below one into a positive
void probability for the actual signed boundary process. -/
theorem signedExteriorVoid_pos_of_intensity_lt_one {s R : ℝ} {μ : Measure Omega}
    [IsProbabilityMeasure μ] (hμ : ISDE.IsHuaPickrellDeterminantal s μ) (hR : 0 < R)
    (htrace : (∫⁻ x in {x : ℝ | R < |x|},
      ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1) :
    0 < μ (signedExteriorVoid R) := by
  have hbad : μ (signedExteriorVoid R)ᶜ ≤ ∫⁻ ω, signedLargePower 0 R ω ∂μ := by
    apply meas_le_lintegral₀ (measurable_signedLargePower 0 R).aemeasurable
    intro ω hω
    change ¬ ∀ i : ℕ ⊕ ℕ, |ISDE.huaPickrellSignedPoint ω i| ≤ R at hω
    obtain ⟨i, hi⟩ := not_forall.mp hω
    have hi' : R < |ISDE.huaPickrellSignedPoint ω i| := lt_of_not_ge hi
    have hterm := ENNReal.le_tsum
      (f := fun i : ℕ ⊕ ℕ => {x : ℝ | R < |x|}.indicator
        (fun x => ENNReal.ofReal (|x| ^ (0 : ℝ))) (ISDE.huaPickrellSignedPoint ω i)) i
    simpa only [Set.indicator_of_mem (s := {x : ℝ | R < |x|}) hi',
      Real.rpow_zero, ENNReal.ofReal_one, signedLargePower] using hterm
  have hbad₁ : μ (signedExteriorVoid R)ᶜ < 1 := by
    apply lt_of_le_of_lt hbad
    unfold signedLargePower
    rw [lintegral_large_signedPoint_rpow_eq_diagonal hμ 0 R hR]
    simpa only [Real.rpow_zero, one_mul] using htrace
  have he := measure_compl (measurableSet_signedExteriorVoid R).compl
    (ne_of_lt (lt_of_lt_of_le hbad₁ (by simp)))
  rw [compl_compl, measure_univ] at he
  rw [he]
  exact tsub_pos_of_lt hbad₁

/-- The first step in Lemma 2.14 for the signed boundary realization. -/
theorem exists_pos_signedExteriorVoid {s : ℝ} {μ : Measure Omega}
    [IsProbabilityMeasure μ] (hs : -(1 / 2 : ℝ) < s)
    (hμ : ISDE.IsHuaPickrellDeterminantal s μ) :
    ∃ R : ℝ, 0 < R ∧ 0 < μ (signedExteriorVoid R) := by
  obtain ⟨R, hR, htrace⟩ := exists_pos_lintegral_huaPickrellBesselKernel_exterior_lt_one hs
  exact ⟨R, hR, signedExteriorVoid_pos_of_intensity_lt_one hμ hR htrace⟩


/-- A configuration has no points outside the closed interval of radius `R`. -/
def Configuration.exteriorVoid (R : ℝ) : Set Configuration :=
  {C | ∀ x ∈ C.points, |x| ≤ R}

theorem Configuration.measurableSet_exteriorVoid {R : ℝ} (hR : 0 < R) :
    MeasurableSet (Configuration.exteriorVoid R) := by
  let B (n : ℕ) : Set ℝ := {x | R < |x| ∧ |x| < (n : ℝ) + R + 1}
  have hm (n : ℕ) : MeasurableSet (B n) :=
    (isOpen_lt continuous_const continuous_abs).measurableSet.inter
      (isOpen_lt continuous_abs continuous_const).measurableSet
  have hf (C : Configuration) (n : ℕ) : (C.points ∩ B n).Finite :=
    (C.finite_tail R hR).subset (fun _ hx => ⟨hx.1, hx.2.1⟩)
  have he : Configuration.exteriorVoid R =
      ⋂ n : ℕ, {C : Configuration | (C.points ∩ B n).ncard = 0} := by
    ext C
    simp only [mem_iInter, mem_ofPred_eq, Configuration.exteriorVoid]
    constructor
    · intro hC n
      apply (Set.ncard_eq_zero (hf C n)).mpr
      ext x
      constructor
      · rintro ⟨hx, hB⟩
        have h := hC x hx
        have h' : R < |x| := hB.1
        exact False.elim (not_lt_of_ge h h')
      · intro hx
        exact False.elim hx
    · intro hC x hx
      by_contra hbound
      have hRx : R < |x| := lt_of_not_ge hbound
      obtain ⟨n, hn⟩ := exists_nat_gt (|x| - R)
      have hmem : x ∈ C.points ∩ B n := ⟨hx, hRx, by linarith⟩
      rw [(Set.ncard_eq_zero (hf C n)).mp (hC n)] at hmem
      exact hmem
  rw [he]
  apply MeasurableSet.iInter
  intro n
  exact measurableSet_eq_fun
    (Configuration.measurable_annularCount (hm n) hR (fun _ hx => hx)) measurable_const

private theorem configurationFromISDE_mem_exteriorVoid_iff {R : ℝ} (hR : 0 < R)
    {ω : Omega} (hω : SignedPointsSimple ω) :
    configurationFromISDE ω ∈ Configuration.exteriorVoid R ↔ ω ∈ signedExteriorVoid R := by
  rw [configurationFromISDE_eq_raw hω]
  change (∀ x ∈ (rawISDEConfiguration ω).points, |x| ≤ R) ↔
    ∀ i : ℕ ⊕ ℕ, |ISDE.huaPickrellSignedPoint ω i| ≤ R
  constructor
  · intro h i
    by_cases hz : ISDE.huaPickrellSignedPoint ω i = 0
    · simpa only [hz, abs_zero] using hR.le
    · exact h _ ⟨⟨i, rfl⟩, hz⟩
  · rintro h x ⟨⟨i, rfl⟩, _⟩
    exact h i

/-- The exterior-void probability of the receiving configuration is the
same as that of its signed boundary realization. -/
theorem configurationLawFromISDE_exteriorVoid_eq {s R : ℝ}
    (μ : ProbabilityMeasure Omega) (hμ : ISDE.IsHuaPickrellDeterminantal s μ.toMeasure)
    (hR : 0 < R) :
    (configurationLawFromISDE μ).toMeasure (Configuration.exteriorVoid R) =
      μ.toMeasure (signedExteriorVoid R) := by
  rw [configurationLawFromISDE, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply measurable_configurationFromISDE (Configuration.measurableSet_exteriorVoid hR)]
  apply measure_congr
  filter_upwards [hμ.ae_signedPoint_simple] with ω hω
  exact propext (configurationFromISDE_mem_exteriorVoid_iff hR hω)

/-- The first step of Lemma 2.14 for the receiving configuration law. -/
theorem configurationLawFromISDE_exists_pos_exteriorVoid {s : ℝ}
    (μ : ProbabilityMeasure Omega) (hs : -(1 / 2 : ℝ) < s)
    (hμ : ISDE.IsHuaPickrellDeterminantal s μ.toMeasure) :
    ∃ R : ℝ, 0 < R ∧
      0 < (configurationLawFromISDE μ).toMeasure (Configuration.exteriorVoid R) := by
  obtain ⟨R, hR, hvoid⟩ := exists_pos_signedExteriorVoid hs hμ
  exact ⟨R, hR, by rwa [configurationLawFromISDE_exteriorVoid_eq μ hμ hR]⟩


 
theorem exists_pos_exteriorVoid_of_pointLaw {s : ℝ}
    (μ : ProbabilityMeasure Omega) (hs : -(1 / 2 : ℝ) < s)
    (hμ : ISDE.IsHuaPickrellDeterminantal s μ.toMeasure)
    (ν : ProbabilityMeasure Configuration) (hν : IsHuaPickrellPointLaw s ν) :
    ∃ R : ℝ, 0 < R ∧ 0 < ν.toMeasure (Configuration.exteriorVoid R) := by
  rw [configurationLawFromISDE_unique μ hμ ν hν]
  exact configurationLawFromISDE_exists_pos_exteriorVoid μ hs hμ



 
theorem exists_pos_exteriorVoid_and_trace_lt_one {s : ℝ}
    (hs : -(1 / 2 : ℝ) < s) (ν : ProbabilityMeasure Configuration)
    (hν : IsHuaPickrellPointLaw s ν) :
    ∃ R : ℝ, 0 < R ∧
      (∫⁻ x in {x : ℝ | R < |x|},
        ENNReal.ofReal (ISDE.huaPickrellBesselKernel s x x)) < 1 ∧
      0 < ν.toMeasure (Configuration.exteriorVoid R) := by
  obtain ⟨R, hR, htrace⟩ := exists_pos_lintegral_huaPickrellBesselKernel_exterior_lt_one hs
  have hsc : (-1 / 2 : ℝ) < (s : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith
  let μ := ISDE.huaPickrellBoundaryEquilibrium (s : ℂ) hsc
  have hdet : ISDE.IsHuaPickrellDeterminantal s μ.toMeasure :=
    ISDE.huaPickrellBoundaryEquilibrium_isDeterminantal s (by linarith)
  refine ⟨R, hR, htrace, ?_⟩
  rw [configurationLawFromISDE_unique μ hdet ν hν,
    configurationLawFromISDE_exteriorVoid_eq μ hdet hR]
  exact signedExteriorVoid_pos_of_intensity_lt_one hdet hR htrace

/-- Lemma 2.14 begins with a positive-probability event having no exterior
points. This conclusion uses the actual Hua–Pickrell law. -/
theorem exists_pos_exteriorVoid {s : ℝ} (hs : -(1 / 2 : ℝ) < s)
    (ν : ProbabilityMeasure Configuration) (hν : IsHuaPickrellPointLaw s ν) :
    ∃ R : ℝ, 0 < R ∧ 0 < ν.toMeasure (Configuration.exteriorVoid R) := by
  obtain ⟨R, hR, _, hvoid⟩ := exists_pos_exteriorVoid_and_trace_lt_one hs ν hν
  exact ⟨R, hR, hvoid⟩

end
end JointMoments

module

public import SineBetaBKT.GaussianTilt
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Moments.Covariance
import Mathlib.Tactic.Ring

/-! Brownian bridge independence on the unit interval and the directional
change of measure in (12). Time t in [0,1] corresponds to u+1 in the source. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

/-- Times on the source's last unit interval, shifted to start at zero. -/
abbrev UnitTime := Iic (1 : ℝ≥0)

abbrev UnitPath := UnitTime → ℝ

def unitEndpoint : UnitTime := ⟨1, le_rfl⟩

def endpointBridge (w : UnitPath) (t : UnitTime) : ℝ :=
  w t - (t.val : ℝ) * w unitEndpoint

def reconstructPath (w : UnitPath × ℝ) (t : UnitTime) : ℝ :=
  w.1 t + (t.val : ℝ) * w.2

def translatePath (η : ℝ) (w : UnitPath) (t : UnitTime) : ℝ :=
  w t + (t.val : ℝ) * η

theorem measurable_endpointBridge : Measurable endpointBridge := by
  apply Measurable.of_eval
  intro t
  unfold endpointBridge
  fun_prop

theorem measurable_reconstructPath : Measurable reconstructPath := by
  apply Measurable.of_eval
  intro t
  unfold reconstructPath
  fun_prop

theorem measurable_translatePath (η : ℝ) : Measurable (translatePath η) := by
  apply Measurable.of_eval
  intro t
  unfold translatePath
  fun_prop

private theorem bridge_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    IsGaussianProcess (Sum.elim
      (fun (t : UnitTime) ω => B t.val ω - (t.val : ℝ) * B 1 ω)
      (fun (_ : Unit) => B 1)) P := by
  apply hB.isGaussianProcess.of_isGaussianProcess
  rintro (t | _)
  · let I : Finset ℝ≥0 := {t.val, 1}
    let i : I := ⟨t.val, by simp [I]⟩
    let j : I := ⟨1, by simp [I]⟩
    let L : (I → ℝ) →L[ℝ] ℝ := {
      toFun x := x i - (t.val : ℝ) * x j
      map_add' x y := by
        simp only [Pi.add_apply]
        ring
      map_smul' r x := by
        simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
        ring
    }
    exact ⟨I, L, fun _ => rfl⟩
  · exact ⟨{1},
      { toFun := fun x => x ⟨1, by simp⟩
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }, by intros; rfl⟩

/-- The Brownian bridge of the first driver is independent of its endpoint. -/
theorem indepFun_endpointBridge {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    IndepFun (fun ω => endpointBridge (fun t => B t.val ω)) (B 1) P := by
  let X : UnitTime → Ω → ℝ := fun t ω => B t.val ω - (t.val : ℝ) * B 1 ω
  let Y : Unit → Ω → ℝ := fun _ => B 1
  have hG : IsGaussianProcess (Sum.elim X Y) P := bridge_gaussian hB
  have hXm (t : UnitTime) : AEMeasurable (X t) P :=
    (hB.aemeasurable t.val).sub ((hB.aemeasurable 1).const_mul (t.val : ℝ))
  have hYm (u : Unit) : AEMeasurable (Y u) P := hB.aemeasurable 1
  have hcov (t : UnitTime) (u : Unit) : cov[X t, Y u; P] = 0 := by
    let _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
    have h1 := (hB.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two
    have ht := (hB.isGaussianProcess.hasGaussianLaw_eval t.val).memLp_two
    change cov[fun ω => B t.val ω - (t.val : ℝ) * B 1 ω, B 1; P] = 0
    rw [covariance_fun_sub_left ht (h1.const_mul (t.val : ℝ)) h1,
      covariance_const_mul_left, hB.covariance_eval, hB.covariance_eval]
    have hle : (t.val : ℝ) ≤ 1 := by exact_mod_cast t.property
    simp [min_eq_left hle]
  have h := hG.indepFun_of_covariance_eq_zero hXm hYm hcov
  exact h.comp measurable_id (measurable_pi_apply ())

/-- In cylindrical sigma algebras the independent coordinates are the bridge
path and the standard Gaussian endpoint. -/
theorem map_endpointBridge_endpoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t)) :
    P.map (fun ω => (endpointBridge (fun t => B t.val ω), B 1 ω)) =
      (P.map (fun ω => endpointBridge (fun t => B t.val ω))).prod (gaussianReal 0 1) := by
  let _ : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hZ : P.map (B 1) = gaussianReal 0 1 := (hB.hasLaw_eval 1).map_eq
  rw [← hZ]
  exact (indepFun_endpointBridge hB).map_prod_eq_prod_map_map
    (measurable_endpointBridge.comp (Measurable.of_eval fun t => hmeas t.val)).aemeasurable
    (hB.aemeasurable 1)

/-- The translated marginal path law has precisely the endpoint tilt. -/
theorem map_brownian_directional_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t)) (η : ℝ) :
    (P.map (fun ω (t : UnitTime) => B t.val ω)).map (translatePath η) =
      (P.map (fun ω (t : UnitTime) => B t.val ω)).withDensity
        (fun w : UnitPath => ENNReal.ofReal (gaussianTilt η (w unitEndpoint))) := by
  let _ : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let b : Ω → UnitPath := fun ω t => B t.val ω
  let R : Ω → UnitPath × ℝ := fun ω => (endpointBridge (b ω), B 1 ω)
  let μ := P.map (fun ω => endpointBridge (b ω))
  let g : UnitPath → ℝ≥0∞ := fun w => ENNReal.ofReal (gaussianTilt η (w unitEndpoint))
  let shift : UnitPath × ℝ → UnitPath × ℝ := fun w => (w.1, w.2 + η)
  have hb : Measurable b := .of_eval fun t => hmeas t.val
  have hRm : Measurable R := (measurable_endpointBridge.comp hb).prodMk (hmeas 1)
  have hμ : P.map R = μ.prod (gaussianReal 0 1) := map_endpointBridge_endpoint hB hmeas
  have hg : Measurable g :=
    ((measurable_gaussianTilt η).comp (measurable_pi_apply unitEndpoint)).ennreal_ofReal
  have hshiftm : Measurable shift := by unfold shift; fun_prop
  have hrec : reconstructPath ∘ R = b := by
    funext ω t
    unfold reconstructPath R endpointBridge unitEndpoint b
    simp only [Function.comp_apply]
    ring
  have hpath : (P.map R).map reconstructPath = P.map b := by
    rw [Measure.map_map measurable_reconstructPath hRm, hrec]
  have htranslate : translatePath η ∘ reconstructPath = reconstructPath ∘ shift := by
    funext w t
    unfold translatePath reconstructPath shift
    simp only [Function.comp_apply]
    ring
  have hdensity : (fun w : UnitPath × ℝ => ENNReal.ofReal (gaussianTilt η w.2)) =ᵐ[P.map R]
      (g ∘ reconstructPath) := by
    have hm₁ : Measurable (fun w : UnitPath × ℝ => ENNReal.ofReal (gaussianTilt η w.2)) :=
      ((measurable_gaussianTilt η).comp measurable_snd).ennreal_ofReal
    exact (ae_map_iff hRm.aemeasurable (measurableSet_eq_fun hm₁
      (hg.comp measurable_reconstructPath))).2 (Eventually.of_forall fun ω => by
      change ENNReal.ofReal (gaussianTilt η (B 1 ω)) =
        ENNReal.ofReal (gaussianTilt η (reconstructPath (R ω) unitEndpoint))
      rw [show reconstructPath (R ω) = b ω from congrFun hrec ω]
      rfl)
  change (P.map b).map (translatePath η) = (P.map b).withDensity g
  calc
    _ = ((P.map R).map shift).map reconstructPath := by
      rw [← hpath, Measure.map_map (measurable_translatePath η) measurable_reconstructPath,
        htranslate, ← Measure.map_map measurable_reconstructPath hshiftm]
    _ = ((P.map R).withDensity (fun w => ENNReal.ofReal (gaussianTilt η w.2))).map
        reconstructPath := by
      rw [hμ]
      exact congrArg (fun ν => Measure.map reconstructPath ν) (gaussianProduct_map_add_eq_tilt μ η)
    _ = _ := by
      rw [withDensity_congr_ae hdensity, map_withDensity_comp _ measurable_reconstructPath hg, hpath]

/-- Source formula (12) for one Brownian path and a measurable functional of its
cylindrical coordinates. The second-driver extension follows by independence. -/
theorem integral_brownian_directional_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t)) (η : ℝ)
    {G : UnitPath → ℂ} (hG : Measurable G) :
    (∫ ω, G (translatePath η (fun t => B t.val ω)) ∂P) =
      ∫ ω, (gaussianTilt η (B 1 ω) : ℂ) * G (fun t => B t.val ω) ∂P := by
  let b : Ω → UnitPath := fun ω t => B t.val ω
  have hb : Measurable b := .of_eval fun t => hmeas t.val
  have htrans := measurable_translatePath η
  have htilt : Measurable (fun w : UnitPath => ENNReal.ofReal (gaussianTilt η (w unitEndpoint))) :=
    ((measurable_gaussianTilt η).comp (measurable_pi_apply unitEndpoint)).ennreal_ofReal
  calc
    _ = ∫ w, G w ∂(P.map b).map (translatePath η) := by
      rw [integral_map htrans.aemeasurable hG.aestronglyMeasurable]
      change _ = ∫ w, (G ∘ translatePath η) w ∂P.map b
      exact (integral_map hb.aemeasurable (hG.comp htrans).aestronglyMeasurable).symm
    _ = _ := by
      rw [map_brownian_directional_shift hB hmeas η, integral_withDensity_eq_integral_toReal_smul
        htilt (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) G]
      have hm : Measurable (fun w : UnitPath => (gaussianTilt η (w unitEndpoint) : ℂ) * G w) := by
        have hh : Measurable (fun w : UnitPath => gaussianTilt η (w unitEndpoint)) :=
          (measurable_gaussianTilt η).comp (measurable_pi_apply unitEndpoint)
        exact (Complex.continuous_ofReal.measurable.comp hh).mul hG
      simp only [gaussianTilt, Real.exp_nonneg, ENNReal.toReal_ofReal, Complex.real_smul]
      exact integral_map hb.aemeasurable hm.aestronglyMeasurable

/-- The two-driver form of (12). The shift changes the first driver and leaves any
independent second path coordinate fixed. -/
theorem integral_brownian_directional_shift_with_independent
    {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t))
    {V : Ω → E} (hV : Measurable V)
    (hind : IndepFun (fun ω (t : UnitTime) => B t.val ω) V P) (η : ℝ)
    {G : UnitPath × E → ℂ} (hG : Measurable G) :
    (∫ ω, G (translatePath η (fun t => B t.val ω), V ω) ∂P) =
      ∫ ω, (gaussianTilt η (B 1 ω) : ℂ) * G (fun t => B t.val ω, V ω) ∂P := by
  let _ : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let b : Ω → UnitPath := fun ω t => B t.val ω
  let joint : Ω → UnitPath × E := fun ω => (b ω, V ω)
  let g : UnitPath → ℝ≥0∞ := fun w => ENNReal.ofReal (gaussianTilt η (w unitEndpoint))
  let shift : UnitPath × E → UnitPath × E := Prod.map (translatePath η) id
  have hb : Measurable b := .of_eval fun t => hmeas t.val
  have hm : Measurable joint := hb.prodMk hV
  have hs : Measurable shift := (measurable_translatePath η).prodMap measurable_id
  have hjoint : P.map joint = (P.map b).prod (P.map V) :=
    hind.map_prod_eq_prod_map_map hb.aemeasurable hV.aemeasurable
  have hg : Measurable g :=
    ((measurable_gaussianTilt η).comp (measurable_pi_apply unitEndpoint)).ennreal_ofReal
  have hshift : (P.map joint).map shift = (P.map joint).withDensity (fun w => g w.1) := by
    rw [hjoint]
    change Measure.map (Prod.map (translatePath η) id) ((P.map b).prod (P.map V)) =
      ((P.map b).prod (P.map V)).withDensity (fun w => g w.1)
    rw [← Measure.map_prod_map _ _ (measurable_translatePath η) measurable_id,
      Measure.map_id, map_brownian_directional_shift hB hmeas η]
    exact prod_withDensity_left hg
  have hg' : Measurable (fun w : UnitPath × E => g w.1) := hg.comp measurable_fst
  calc
    _ = ∫ w, G w ∂(P.map joint).map shift := by
      rw [integral_map hs.aemeasurable hG.aestronglyMeasurable]
      change _ = ∫ w, (G ∘ shift) w ∂P.map joint
      exact (integral_map hm.aemeasurable (hG.comp hs).aestronglyMeasurable).symm
    _ = _ := by
      rw [hshift, integral_withDensity_eq_integral_toReal_smul hg'
        (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) G]
      have htilt : Measurable (fun w : UnitPath × E => gaussianTilt η (w.1 unitEndpoint)) :=
        (measurable_gaussianTilt η).comp ((measurable_pi_apply unitEndpoint).comp measurable_fst)
      simp only [g, gaussianTilt, Real.exp_nonneg, ENNReal.toReal_ofReal, Complex.real_smul]
      exact integral_map hm.aemeasurable ((Complex.continuous_ofReal.measurable.comp htilt).mul
        hG).aestronglyMeasurable

end SineBetaBKT

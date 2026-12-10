module

public import SineBetaBKT.BrownianBridgeTilt
public import MatrixBougerol.JointBrownianFiltration
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving

/-! A capped constant-direction translation on the entire cylindrical Brownian
path space. The endpoint at time one controls the full path law, while the
translation remains measurable with respect to every natural prefix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace SineBetaBKT.CappedBrownianShift
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory

abbrev FullPath := ℝ≥0 → ℝ

def cap (t : ℝ≥0) : ℝ := min (t : ℝ) 1

def endpointBridge (w : FullPath) (t : ℝ≥0) : ℝ :=
  w t - cap t * w (1 : ℝ≥0)

def reconstructPath (w : FullPath × ℝ) (t : ℝ≥0) : ℝ :=
  w.1 t + cap t * w.2

def translatePath (η : ℝ) (w : FullPath) (t : ℝ≥0) : ℝ :=
  w t + cap t * η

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

theorem bridge_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) :
    IsGaussianProcess (Sum.elim
      (fun (t : ℝ≥0) ω => B t ω - cap t * B 1 ω)
      (fun (_ : Unit) => B 1)) P := by
  apply hB.isGaussianProcess.of_isGaussianProcess
  rintro (t | _)
  · let I : Finset ℝ≥0 := {t, 1}
    let i : I := ⟨t, by simp [I]⟩
    let j : I := ⟨1, by simp [I]⟩
    let L : (I → ℝ) →L[ℝ] ℝ := {
      toFun x := x i - cap t * x j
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
    IndepFun (fun ω => endpointBridge (fun t => B t ω)) (B 1) P := by
  let X : ℝ≥0 → Ω → ℝ := fun t ω => B t ω - cap t * B 1 ω
  let Y : Unit → Ω → ℝ := fun _ => B 1
  have hG : IsGaussianProcess (Sum.elim X Y) P := bridge_gaussian hB
  have hXm (t : ℝ≥0) : AEMeasurable (X t) P :=
    (hB.aemeasurable t).sub ((hB.aemeasurable 1).const_mul (cap t))
  have hYm (u : Unit) : AEMeasurable (Y u) P := hB.aemeasurable 1
  have hcov (t : ℝ≥0) (u : Unit) : cov[X t, Y u; P] = 0 := by
    let _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
    have h1 := (hB.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two
    have ht := (hB.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
    change cov[fun ω => B t ω - cap t * B 1 ω, B 1; P] = 0
    rw [covariance_fun_sub_left ht (h1.const_mul (cap t)) h1,
      covariance_const_mul_left, hB.covariance_eval, hB.covariance_eval]
    simp [cap, NNReal.coe_min]
  have h := hG.indepFun_of_covariance_eq_zero hXm hYm hcov
  exact h.comp measurable_id (measurable_pi_apply ())

/-- In cylindrical sigma algebras the independent coordinates are the bridge
path and the standard Gaussian endpoint. -/
theorem map_endpointBridge_endpoint {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t)) :
    P.map (fun ω => (endpointBridge (fun t => B t ω), B 1 ω)) =
      (P.map (fun ω => endpointBridge (fun t => B t ω))).prod (gaussianReal 0 1) := by
  let _ : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hZ : P.map (B 1) = gaussianReal 0 1 := (hB.hasLaw_eval 1).map_eq
  rw [← hZ]
  exact (indepFun_endpointBridge hB).map_prod_eq_prod_map_map
    (measurable_endpointBridge.comp (Measurable.of_eval fun t => hmeas t)).aemeasurable
    (hB.aemeasurable 1)

/-- The translated marginal path law has precisely the endpoint tilt. -/
theorem map_brownian_directional_shift {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hmeas : ∀ t, Measurable (B t)) (η : ℝ) :
    (P.map (fun ω (t : ℝ≥0) => B t ω)).map (translatePath η) =
      (P.map (fun ω (t : ℝ≥0) => B t ω)).withDensity
        (fun w : FullPath => ENNReal.ofReal (gaussianTilt η (w (1 : ℝ≥0)))) := by
  let _ : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let b : Ω → FullPath := fun ω t => B t ω
  let R : Ω → FullPath × ℝ := fun ω => (endpointBridge (b ω), B 1 ω)
  let μ := P.map (fun ω => endpointBridge (b ω))
  let g : FullPath → ℝ≥0∞ := fun w => ENNReal.ofReal (gaussianTilt η (w (1 : ℝ≥0)))
  let shift : FullPath × ℝ → FullPath × ℝ := fun w => (w.1, w.2 + η)
  have hb : Measurable b := .of_eval fun t => hmeas t
  have hRm : Measurable R := (measurable_endpointBridge.comp hb).prodMk (hmeas 1)
  have hμ : P.map R = μ.prod (gaussianReal 0 1) := map_endpointBridge_endpoint hB hmeas
  have hg : Measurable g :=
    ((measurable_gaussianTilt η).comp (measurable_pi_apply (1 : ℝ≥0))).ennreal_ofReal
  have hshiftm : Measurable shift := by unfold shift; fun_prop
  have hrec : reconstructPath ∘ R = b := by
    funext ω t
    unfold reconstructPath R endpointBridge b
    simp only [Function.comp_apply]
    ring
  have hpath : (P.map R).map reconstructPath = P.map b := by
    rw [Measure.map_map measurable_reconstructPath hRm, hrec]
  have htranslate : translatePath η ∘ reconstructPath = reconstructPath ∘ shift := by
    funext w t
    unfold translatePath reconstructPath shift
    simp only [Function.comp_apply]
    ring
  have hdensity : (fun w : FullPath × ℝ => ENNReal.ofReal (gaussianTilt η w.2)) =ᵐ[P.map R]
      (g ∘ reconstructPath) := by
    have hm₁ : Measurable (fun w : FullPath × ℝ => ENNReal.ofReal (gaussianTilt η w.2)) :=
      ((measurable_gaussianTilt η).comp measurable_snd).ennreal_ofReal
    exact (ae_map_iff hRm.aemeasurable (measurableSet_eq_fun hm₁
      (hg.comp measurable_reconstructPath))).2 (Eventually.of_forall fun ω => by
      change ENNReal.ofReal (gaussianTilt η (B 1 ω)) =
        ENNReal.ofReal (gaussianTilt η (reconstructPath (R ω) (1 : ℝ≥0)))
      rw [show reconstructPath (R ω) = b ω from congrFun hrec ω])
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


abbrev PairPath := FullPath × FullPath

def tau (η : ℝ) : PairPath → PairPath := Prod.map (translatePath η) id

lemma measurable_tau (η : ℝ) : Measurable (tau η) :=
  (measurable_translatePath η).prodMap measurable_id

def pairCoordinate (t : ℝ≥0) (w : PairPath) : ℝ × ℝ := (w.1 t, w.2 t)

lemma measurable_pairCoordinate (t : ℝ≥0) : Measurable (pairCoordinate t) := by
  unfold pairCoordinate
  fun_prop

def prefixTranslate (η : ℝ) (t : ℝ≥0) (v : Iic t → ℝ × ℝ) (s : Iic t) : ℝ × ℝ :=
  ((v s).1 + cap s.val * η, (v s).2)

lemma measurable_prefixTranslate (η : ℝ) (t : ℝ≥0) : Measurable (prefixTranslate η t) := by
  apply Measurable.of_eval
  intro s
  unfold prefixTranslate
  fun_prop

/-- The canonical pair law, using the full continuum of times. -/
def pathLaw {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B C : ℝ≥0 → Ω → ℝ) : Measure PairPath :=
  P.map (fun ω => ((fun t => B t ω), (fun t => C t ω)))

/-- Exact endpoint-tilt law for the full two-driver path space. -/
theorem map_tau_eq_tilt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B C : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (mB : ∀ t, Measurable (B t)) (mC : ∀ t, Measurable (C t))
    (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P) (η : ℝ) :
    (pathLaw P B C).map (tau η) = (pathLaw P B C).withDensity
      (fun w => ENNReal.ofReal (gaussianTilt η (w.1 1))) := by
  let _ : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  have hb : Measurable (fun ω t => B t ω) := .of_eval mB
  have hc : Measurable (fun ω t => C t ω) := .of_eval mC
  have hprod : pathLaw P B C =
      (P.map (fun ω t => B t ω)).prod (P.map (fun ω t => C t ω)) :=
    hBC.map_prod_eq_prod_map_map hb.aemeasurable hc.aemeasurable
  rw [hprod]
  change Measure.map (Prod.map (translatePath η) id) _ = _
  rw [← Measure.map_prod_map _ _ (measurable_translatePath η) measurable_id,
    Measure.map_id, map_brownian_directional_shift hB mB η]
  exact prod_withDensity_left
    (((measurable_gaussianTilt η).comp (measurable_pi_apply (1 : ℝ≥0))).ennreal_ofReal)

/-- Canonical first driver. -/
def firstDriver (t : ℝ≥0) (w : PairPath) : ℝ := w.1 t

/-- Canonical second driver. -/
def secondDriver (t : ℝ≥0) (w : PairPath) : ℝ := w.2 t

lemma firstDriver_tau (η : ℝ) (w : PairPath) (t : ℝ≥0) (ht : t ≤ 1) :
    firstDriver t (tau η w) = firstDriver t w + η * (t : ℝ) := by
  have ht' : (t : ℝ) ≤ 1 := ht
  simp [firstDriver, tau, translatePath, cap, min_eq_left ht', mul_comm]

/-- Continuous paths on the same whole continuum. The measurable structure is
the cylindrical structure induced by coordinate evaluations. -/
abbrev ContinuousPairPath := {w : PairPath // Continuous w.1 ∧ Continuous w.2}

def continuousTau (η : ℝ) (w : ContinuousPairPath) : ContinuousPairPath :=
  ⟨tau η w.val, (w.property.1.add
    (((NNReal.continuous_coe.min continuous_const)).mul_const η)), w.property.2⟩

lemma measurable_continuousTau (η : ℝ) : Measurable (continuousTau η) :=
  ((measurable_tau η).comp measurable_subtype_coe).subtype_mk

def continuousPairCoordinate (t : ℝ≥0) (w : ContinuousPairPath) : ℝ × ℝ :=
  pairCoordinate t w.val

lemma measurable_continuousPairCoordinate (t : ℝ≥0) : Measurable (continuousPairCoordinate t) :=
  (measurable_pairCoordinate t).comp measurable_subtype_coe

def continuousPathFiltration : Filtration ℝ≥0
    (inferInstance : MeasurableSpace ContinuousPairPath) :=
  Filtration.natural continuousPairCoordinate
    (fun t => (measurable_continuousPairCoordinate t).stronglyMeasurable)

def continuousPrefixEval (t : ℝ≥0) (w : ContinuousPairPath) (s : Iic t) : ℝ × ℝ :=
  continuousPairCoordinate s.val w

lemma measurable_continuousTau_prefix (η : ℝ) (t : ℝ≥0) :
    @Measurable ContinuousPairPath ContinuousPairPath
      (continuousPathFiltration t) (continuousPathFiltration t) (continuousTau η) := by
  have hF : continuousPathFiltration t =
      MeasurableSpace.comap (continuousPrefixEval t) inferInstance :=
    Filtration.natural_eq_comap continuousPairCoordinate
      (fun s => (measurable_continuousPairCoordinate s).stronglyMeasurable) t
  rw [hF]
  apply measurable_comap_iff.mpr
  change @Measurable ContinuousPairPath (Iic t → ℝ × ℝ)
    (MeasurableSpace.comap (continuousPrefixEval t) inferInstance) inferInstance
    (prefixTranslate η t ∘ continuousPrefixEval t)
  exact (measurable_prefixTranslate η t).comp (comap_measurable (continuousPrefixEval t))

lemma stronglyAdapted_comp_continuousTau {E : Type*} [TopologicalSpace E]
    (X : ℝ≥0 → ContinuousPairPath → E)
    (hX : StronglyAdapted continuousPathFiltration X) (η : ℝ) :
    StronglyAdapted continuousPathFiltration (fun t w => X t (continuousTau η w)) :=
  fun t => (hX t).comp_measurable (measurable_continuousTau_prefix η t)

def continuousFirstDriver (t : ℝ≥0) (w : ContinuousPairPath) : ℝ := w.val.1 t

def continuousSecondDriver (t : ℝ≥0) (w : ContinuousPairPath) : ℝ := w.val.2 t

lemma measurable_continuousFirstDriver (t : ℝ≥0) : Measurable (continuousFirstDriver t) := by
  exact measurable_fst.comp (measurable_continuousPairCoordinate t)

lemma measurable_continuousSecondDriver (t : ℝ≥0) : Measurable (continuousSecondDriver t) := by
  exact measurable_snd.comp (measurable_continuousPairCoordinate t)

/-- The inclusion of a subtype reflects equality of measures for its induced
sigma algebra; its image need not be measurable in the ambient space. -/
lemma map_subtype_val_injective {A : Type*} [MeasurableSpace A] (p : A → Prop) :
    Function.Injective (Measure.map (Subtype.val : {a // p a} → A)) := by
  intro μ ν h
  ext S hS
  obtain ⟨T, hT, rfl⟩ := hS
  have he := congrArg (fun ρ : Measure A => ρ T) h
  simpa only [Measure.map_apply measurable_subtype_coe hT] using he

/-- Exact Cameron–Martin endpoint density on the continuous full-horizon
canonical space, with the capped direction `min(t,1)`. -/
theorem map_continuousTau_eq_tilt (ν : Measure ContinuousPairPath)
    (hB : IsPreBrownianReal continuousFirstDriver ν)
    (hBC : IndepFun (fun w t => continuousFirstDriver t w)
      (fun w t => continuousSecondDriver t w) ν) (η : ℝ) :
    ν.map (continuousTau η) = ν.withDensity
      (fun w => ENNReal.ofReal (gaussianTilt η (continuousFirstDriver 1 w))) := by
  let g : PairPath → ℝ≥0∞ := fun w => ENNReal.ofReal (gaussianTilt η (w.1 1))
  have hg : Measurable g :=
    ((measurable_gaussianTilt η).comp
      ((measurable_pi_apply (1 : ℝ≥0)).comp measurable_fst)).ennreal_ofReal
  apply map_subtype_val_injective (fun w : PairPath => Continuous w.1 ∧ Continuous w.2)
  have he : pathLaw ν continuousFirstDriver continuousSecondDriver = ν.map Subtype.val := rfl
  change Measure.map Subtype.val (ν.map (continuousTau η)) =
    Measure.map Subtype.val (ν.withDensity (g ∘ Subtype.val))
  rw [Measure.map_map measurable_subtype_coe (measurable_continuousTau η),
    map_withDensity_comp ν measurable_subtype_coe hg]
  change Measure.map (tau η ∘ Subtype.val) ν = _
  rw [← Measure.map_map (measurable_tau η) measurable_subtype_coe, ← he]
  exact map_tau_eq_tilt hB measurable_continuousFirstDriver
    measurable_continuousSecondDriver hBC η

/-- Nonsingularity on the continuous canonical space. Only the actual Brownian
law of the first coordinate and independence of the full second coordinate
are needed for the endpoint-tilt argument. -/
theorem quasiMeasurePreserving_continuousTau (ν : Measure ContinuousPairPath)
    (hB : IsPreBrownianReal continuousFirstDriver ν)
    (hBC : IndepFun (fun w t => continuousFirstDriver t w)
      (fun w t => continuousSecondDriver t w) ν) (η : ℝ) :
    QuasiMeasurePreserving (continuousTau η) ν ν := by
  refine ⟨measurable_continuousTau η, ?_⟩
  rw [map_continuousTau_eq_tilt ν hB hBC η]
  exact withDensity_absolutelyContinuous _ _

lemma continuousFirstDriver_tau (η : ℝ) (w : ContinuousPairPath) (t : ℝ≥0) (ht : t ≤ 1) :
    continuousFirstDriver t (continuousTau η w) = continuousFirstDriver t w + η * (t : ℝ) :=
  firstDriver_tau η w.val t ht

lemma continuousSecondDriver_tau (η : ℝ) (w : ContinuousPairPath) (t : ℝ≥0) :
    continuousSecondDriver t (continuousTau η w) = continuousSecondDriver t w := rfl

/-- An actual Brownian pair admits a measurable continuous-path realization
which agrees simultaneously at every time, outside one null set. -/
theorem exists_continuous_pair_version {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B C : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hC : IsBrownianReal C P)
    (mB : ∀ t, Measurable (B t)) (mC : ∀ t, Measurable (C t)) :
    ∃ F : Ω → ContinuousPairPath, Measurable F ∧
      ∀ᵐ ω ∂P, (F ω).val = ((fun t => B t ω), (fun t => C t ω)) := by
  classical
  obtain ⟨S, hSa, hSm, hS⟩ := (hB.cont.and hC.cont).exists_measurable_mem
  let G : Ω → PairPath := fun ω => if ω ∈ S then
    ((fun t => B t ω), (fun t => C t ω)) else ((fun _ => 0), (fun _ => 0))
  have hG : Measurable G := by
    apply Measurable.ite hSm
    · exact (Measurable.of_eval mB).prodMk (Measurable.of_eval mC)
    · exact measurable_const
  have hGc (ω : Ω) : Continuous (G ω).1 ∧ Continuous (G ω).2 := by
    by_cases hω : ω ∈ S
    · simpa only [G, ite_eq_left hω] using hS ω hω
    · simp only [G, ite_eq_right hω]
      exact ⟨continuous_const, continuous_const⟩
  refine ⟨fun ω => ⟨G ω, hGc ω⟩, hG.subtype_mk, ?_⟩
  filter_upwards [hSa] with ω hω
  simp only [G, ite_eq_left hω]

/-- A supported version of an independent standard Brownian pair has the
same Brownian laws and path independence on its image measure. -/
theorem continuous_pair_law_of_version {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B C : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P) (hC : IsPreBrownianReal C P)
    (mB : ∀ t, Measurable (B t)) (mC : ∀ t, Measurable (C t))
    (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P)
    (F : Ω → ContinuousPairPath) (hF : Measurable F)
    (hFeq : (fun ω => (F ω).val) =ᵐ[P] (fun ω => ((fun t => B t ω), (fun t => C t ω)))) :
    IsProbabilityMeasure (P.map F) ∧
      IsBrownianReal continuousFirstDriver (P.map F) ∧ IsBrownianReal continuousSecondDriver (P.map F) ∧
      IndepFun (fun w t => continuousFirstDriver t w)
        (fun w t => continuousSecondDriver t w) (P.map F) := by
  let _ : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  let ν := P.map F
  have hpre (D : ℝ≥0 → Ω → ℝ) (hD : IsPreBrownianReal D P)
      (E : ℝ≥0 → ContinuousPairPath → ℝ) (mE : ∀ t, Measurable (E t))
      (hED : ∀ᵐ ω ∂P, ∀ t, E t (F ω) = D t ω) : IsPreBrownianReal E ν := by
    constructor
    intro I
    have hm : Measurable (fun w => I.restrict (fun t => E t w)) :=
      .of_eval fun i => mE i.val
    refine ⟨hm.aemeasurable, ?_⟩
    change Measure.map (fun w => I.restrict (fun t => E t w)) (P.map F) = _
    rw [Measure.map_map hm hF]
    have he : (fun ω => I.restrict (fun t => E t (F ω))) =ᵐ[P]
        (fun ω => I.restrict (fun t => D t ω)) :=
      hED.mono fun _ h => funext fun i => h i.val
    change Measure.map (fun ω => I.restrict (fun t => E t (F ω))) P = _
    rw [Measure.map_congr he]
    exact (hD.hasLaw I).map_eq
  have hfirst : ∀ᵐ ω ∂P, ∀ t, continuousFirstDriver t (F ω) = B t ω :=
    hFeq.mono fun _ h t => congrFun (congrArg Prod.fst h) t
  have hsecond : ∀ᵐ ω ∂P, ∀ t, continuousSecondDriver t (F ω) = C t ω :=
    hFeq.mono fun _ h t => congrFun (congrArg Prod.snd h) t
  have hBν : IsBrownianReal continuousFirstDriver ν :=
    ⟨hpre B hB _ measurable_continuousFirstDriver hfirst,
      Eventually.of_forall fun w => w.property.1⟩
  have hCν : IsBrownianReal continuousSecondDriver ν :=
    ⟨hpre C hC _ measurable_continuousSecondDriver hsecond,
      Eventually.of_forall fun w => w.property.2⟩
  refine ⟨inferInstance, hBν, hCν, ?_⟩
  have hm1 : Measurable (fun w t => continuousFirstDriver t w) :=
    .of_eval measurable_continuousFirstDriver
  have hm2 : Measurable (fun w t => continuousSecondDriver t w) :=
    .of_eval measurable_continuousSecondDriver
  apply (indepFun_iff_map_prod_eq_prod_map_map hm1.aemeasurable hm2.aemeasurable).mpr
  change Measure.map (fun w => ((fun t => continuousFirstDriver t w),
      (fun t => continuousSecondDriver t w))) (P.map F) = _
  rw [Measure.map_map (hm1.prodMk hm2) hF, Measure.map_map hm1 hF,
    Measure.map_map hm2 hF]
  have he1 : ((fun w t => continuousFirstDriver t w) ∘ F) =ᵐ[P] (fun ω t => B t ω) :=
    hfirst.mono fun _ h => funext h
  have he2 : ((fun w t => continuousSecondDriver t w) ∘ F) =ᵐ[P] (fun ω t => C t ω) :=
    hsecond.mono fun _ h => funext h
  have he12 : ((fun w => ((fun t => continuousFirstDriver t w),
      (fun t => continuousSecondDriver t w))) ∘ F) =ᵐ[P]
        (fun ω => ((fun t => B t ω), (fun t => C t ω))) := hFeq
  rw [Measure.map_congr he12, Measure.map_congr he1, Measure.map_congr he2]
  exact hBC.map_prod_eq_prod_map_map (Measurable.of_eval mB).aemeasurable
    (Measurable.of_eval mC).aemeasurable

/-- A canonical continuous-path probability law is obtained from any given
independent Brownian pair, with the same continuum of time coordinates. -/
theorem exists_continuous_pair_law {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B C : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (hC : IsBrownianReal C P)
    (mB : ∀ t, Measurable (B t)) (mC : ∀ t, Measurable (C t))
    (hBC : IndepFun (fun ω t => B t ω) (fun ω t => C t ω) P) :
    ∃ ν : Measure ContinuousPairPath, IsProbabilityMeasure ν ∧
      IsBrownianReal continuousFirstDriver ν ∧ IsBrownianReal continuousSecondDriver ν ∧
      IndepFun (fun w t => continuousFirstDriver t w)
        (fun w t => continuousSecondDriver t w) ν := by
  obtain ⟨F, hF, hFeq⟩ := exists_continuous_pair_version hB hC mB mC
  exact ⟨P.map F, continuous_pair_law_of_version hB.toIsPreBrownianReal
    hC.toIsPreBrownianReal mB mC hBC F hF hFeq⟩

lemma stronglyAdapted_continuousFirstDriver :
    StronglyAdapted continuousPathFiltration continuousFirstDriver :=
  MatrixBougerol.JointBrownianFiltration.stronglyAdapted_left
    measurable_continuousFirstDriver measurable_continuousSecondDriver

lemma stronglyAdapted_continuousSecondDriver :
    StronglyAdapted continuousPathFiltration continuousSecondDriver :=
  MatrixBougerol.JointBrownianFiltration.stronglyAdapted_right
    measurable_continuousFirstDriver measurable_continuousSecondDriver

lemma continuousFirst_increment_indep_past (ν : Measure ContinuousPairPath)
    [IsProbabilityMeasure ν] (hB : IsPreBrownianReal continuousFirstDriver ν)
    (hC : IsPreBrownianReal continuousSecondDriver ν)
    (hBC : IndepFun (fun w t => continuousFirstDriver t w)
      (fun w t => continuousSecondDriver t w) ν)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun w => continuousFirstDriver t w - continuousFirstDriver s w) inferInstance)
      (continuousPathFiltration s) ν :=
  MatrixBougerol.JointBrownianFiltration.left_increment_indep_past hB hC
    measurable_continuousFirstDriver measurable_continuousSecondDriver hBC hst

lemma continuousSecond_increment_indep_past (ν : Measure ContinuousPairPath)
    [IsProbabilityMeasure ν] (hB : IsPreBrownianReal continuousFirstDriver ν)
    (hC : IsPreBrownianReal continuousSecondDriver ν)
    (hBC : IndepFun (fun w t => continuousFirstDriver t w)
      (fun w t => continuousSecondDriver t w) ν)
    (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun w => continuousSecondDriver t w - continuousSecondDriver s w) inferInstance)
      (continuousPathFiltration s) ν :=
  MatrixBougerol.JointBrownianFiltration.right_increment_indep_past hB hC
    measurable_continuousFirstDriver measurable_continuousSecondDriver hBC hst

/-- The two canonical drivers in the exact `Fin 2` interface of the phase SDE. -/
def continuousDrivers (u : Fin 2) : ℝ≥0 → ContinuousPairPath → ℝ :=
  if u = 0 then continuousFirstDriver else continuousSecondDriver

lemma continuousDrivers_isBrownian (ν : Measure ContinuousPairPath)
    (hB : IsBrownianReal continuousFirstDriver ν)
    (hC : IsBrownianReal continuousSecondDriver ν) (u : Fin 2) :
    IsBrownianReal (continuousDrivers u) ν := by
  by_cases hu : u = 0
  · simpa [continuousDrivers, hu] using hB
  · simpa [continuousDrivers, hu] using hC

lemma continuousDrivers_stronglyAdapted (u : Fin 2) :
    StronglyAdapted continuousPathFiltration (continuousDrivers u) := by
  by_cases hu : u = 0
  · simpa [continuousDrivers, hu] using stronglyAdapted_continuousFirstDriver
  · simpa [continuousDrivers, hu] using stronglyAdapted_continuousSecondDriver

lemma continuousDrivers_increment_indep_past (ν : Measure ContinuousPairPath)
    [IsProbabilityMeasure ν] (hB : IsPreBrownianReal continuousFirstDriver ν)
    (hC : IsPreBrownianReal continuousSecondDriver ν)
    (hBC : IndepFun (fun w t => continuousFirstDriver t w)
      (fun w t => continuousSecondDriver t w) ν)
    (u : Fin 2) (s t : ℝ≥0) (hst : s ≤ t) :
    Indep (MeasurableSpace.comap
      (fun w => continuousDrivers u t w - continuousDrivers u s w) inferInstance)
      (continuousPathFiltration s) ν := by
  by_cases hu : u = 0
  · simpa [continuousDrivers, hu] using continuousFirst_increment_indep_past ν hB hC hBC s t hst
  · simpa [continuousDrivers, hu] using continuousSecond_increment_indep_past ν hB hC hBC s t hst

lemma continuousDrivers_tau (η : ℝ) (u : Fin 2) (w : ContinuousPairPath)
    (t : ℝ≥0) (ht : t ≤ 1) :
    continuousDrivers u t (continuousTau η w) = continuousDrivers u t w +
      (if u = 0 then η else 0) * (t : ℝ) := by
  by_cases hu : u = 0
  · simpa [continuousDrivers, hu] using continuousFirstDriver_tau η w t ht
  · simpa [continuousDrivers, hu] using continuousSecondDriver_tau η w t

end SineBetaBKT.CappedBrownianShift

module

public import SineBetaBKT.PhaseSmoothPatching
public import SineBetaBKT.PhaseDifferenceQuotient
public import MatrixBougerol.ContinuousLocalItoLocality

/-! Receiving adapter from local smooth scalar phase versions to an actual
canonical augmented phase family. The old clock coordinate is retained. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators
open LaguerreGeneral.Internal SineBetaPhaseFinite SineBetaBKT.CappedBrownianShift
open SineBetaBKT.CanonicalPhaseFamily SineBetaBKT.PhaseSampleJets SineBetaBKT.PhaseSmoothPatching

namespace SineBetaBKT.PhaseSmoothPatching.FiniteHorizon
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- A deterministic radius containing a parameter and an elapsed time strictly. -/
def jointRadius (ell : ℝ) (t : ℝ≥0) : ℕ := patchRadius (|ell|+(t : ℝ))

lemma jointRadius_bounds (ell : ℝ) (t : ℝ≥0) :
    |ell| < (jointRadius ell t : ℝ) ∧ (t : ℝ) < (jointRadius ell t : ℝ) := by
  have hh := lt_patchRadius (|ell|+(t : ℝ))
  rw [abs_of_nonneg (by positivity : 0 ≤ |ell|+(t : ℝ))] at hh
  constructor <;> dsimp only [jointRadius] <;> linarith [t.coe_nonneg,abs_nonneg ell]

/-- Countable raw parameter limits agree locally even when the smooth cutoff
versions are identified only on the finite parameter/time boxes. -/
theorem local_agreement
    (α : ℝ → ℝ≥0 → Ω → ℝ) (β : ℕ → ℝ → ℝ≥0 → Ω → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters μ (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂μ, ∀ t : ℝ≥0, (t : ℝ) ≤ N → β N ell t w = α ell t w) :
    ∀ᵐ w ∂μ, ∀ (N : ℕ) (ell : ℝ), |ell| < (N : ℝ) →
      ∀ t : ℝ≥0, (t : ℝ) ≤ N → adaptedRepresentative α ell t w = β N ell t w := by
  have hdense : ∀ (N k : ℕ), ∀ᵐ w ∂μ,
      |TopologicalSpace.denseSeq ℝ k| ≤ (N : ℝ) →
        ∀ t : ℝ≥0, (t : ℝ) ≤ N → β N (TopologicalSpace.denseSeq ℝ k) t w = α (TopologicalSpace.denseSeq ℝ k) t w := by
    intro N k
    by_cases hk : |TopologicalSpace.denseSeq ℝ k| ≤ (N : ℝ)
    · exact (hmatch N _ hk).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [ae_all_iff.mpr hβ,ae_all_iff.mpr fun N => ae_all_iff.mpr (hdense N)] with w hs hd
  intro N ell hell t ht
  have hevent : ∀ᶠ n in atTop, |parameterApproximation ell n| < (N : ℝ) :=
    ((continuous_abs.tendsto ell).comp (parameterApproximation_tendsto ell)).eventually (Iio_mem_nhds hell)
  have heq : (fun n => α (parameterApproximation ell n) t w) =ᶠ[atTop]
      (fun n => β N (parameterApproximation ell n) t w) := by
    filter_upwards [hevent] with n hn
    exact (hd N (approximationIndex ell n) hn.le t ht).symm
  have hlim := (((hs N).1 t).continuous.tendsto ell).comp (parameterApproximation_tendsto ell)
  exact (hlim.congr' heq.symm).limUnder_eq

/-- Local classical jets agree on each finite box, on one event. -/
theorem local_jets
    (α : ℝ → ℝ≥0 → Ω → ℝ) (β : ℕ → ℝ → ℝ≥0 → Ω → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters μ (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂μ, ∀ t : ℝ≥0, (t : ℝ) ≤ N → β N ell t w = α ell t w) :
    ∀ᵐ w ∂μ, ∀ (N : ℕ) (ell : ℝ), |ell| < (N : ℝ) → ∀ n (t : ℝ≥0), (t : ℝ) ≤ N →
      iteratedDeriv n (fun s => adaptedRepresentative α s t w) ell =
        iteratedDeriv n (fun s => β N s t w) ell := by
  apply (local_agreement α β hβ hmatch).mono
  intro w hw N ell hell n t ht
  apply Filter.EventuallyEq.iteratedDeriv_eq n
  filter_upwards [(continuous_abs.tendsto ell).eventually (Iio_mem_nhds hell)] with s hs
  exact hw N s hs t ht

/-- Finite-box identifications suffice for global smooth sample parameters
and joint continuity of all time/parameter jets. -/
theorem smooth
    (α : ℝ → ℝ≥0 → Ω → ℝ) (β : ℕ → ℝ → ℝ≥0 → Ω → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters μ (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂μ, ∀ t : ℝ≥0, (t : ℝ) ≤ N → β N ell t w = α ell t w) :
    HasSmoothSampleParameters μ (adaptedRepresentative α) := by
  filter_upwards [ae_all_iff.mpr hβ,local_agreement α β hβ hmatch,local_jets α β hβ hmatch] with w hs hl hj
  constructor
  · intro t
    apply contDiff_iff_contDiffAt.mpr
    intro ell
    obtain ⟨he,ht⟩ := jointRadius_bounds ell t
    apply (((hs (jointRadius ell t)).1 t).contDiffAt).congr_of_eventuallyEq
    filter_upwards [(continuous_abs.tendsto ell).eventually (Iio_mem_nhds he)] with s hs
    exact hl (jointRadius ell t) s hs t ht.le
  · intro n
    apply continuous_iff_continuousAt.mpr
    intro p
    obtain ⟨he,ht⟩ := jointRadius_bounds p.1 p.2
    apply (((hs (jointRadius p.1 p.2)).2 n).continuousAt).congr_of_eventuallyEq
    filter_upwards [((continuous_abs.comp continuous_fst).tendsto p).eventually (Iio_mem_nhds he),
      ((NNReal.continuous_coe.comp continuous_snd).tendsto p).eventually (Iio_mem_nhds ht)] with q hq hqt
    exact hj (jointRadius p.1 p.2) q.1 hq n q.2 hqt.le

/-- All-time equality at a fixed parameter follows by countably many finite
horizon equalities, with no uncountable intersection over times. -/
theorem raw_agreement
    (α : ℝ → ℝ≥0 → Ω → ℝ) (β : ℕ → ℝ → ℝ≥0 → Ω → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters μ (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂μ, ∀ t : ℝ≥0, (t : ℝ) ≤ N → β N ell t w = α ell t w) (ell : ℝ) :
    ∀ᵐ w ∂μ, ∀ t, adaptedRepresentative α ell t w = α ell t w := by
  have hm (N : ℕ) : ∀ᵐ w ∂μ, |ell| ≤ (N : ℝ) →
      ∀ t : ℝ≥0, (t : ℝ) ≤ N → β N ell t w = α ell t w := by
    by_cases he : |ell| ≤ (N : ℝ)
    · exact (hmatch N ell he).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (he h).elim
  filter_upwards [local_agreement α β hβ hmatch,ae_all_iff.mpr hm] with w hl hm
  intro t
  obtain ⟨he,ht⟩ := jointRadius_bounds ell t
  exact (hl (jointRadius ell t) ell he t ht.le).trans (hm _ he.le t ht.le)

end SineBetaBKT.PhaseSmoothPatching.FiniteHorizon

namespace SineBetaBKT.PhaseSmoothCanonicalVersion

variable {P : Measure ContinuousPairPath} [IsProbabilityMeasure P]
variable {hB : IsBrownianReal continuousFirstDriver P}
variable {hC : IsBrownianReal continuousSecondDriver P}
variable {hBC : IndepFun (fun w t => continuousFirstDriver t w)
  (fun w t => continuousSecondDriver t w) P}
variable {a x θ : ℝ} (fam : Family P hB hC hBC a x θ)

local notation "ℱ" => continuousPathFiltration
local notation "b" => continuousDrivers_isBrownian P hB hC
local notation "ba" => continuousDrivers_stronglyAdapted
local notation "bind" => continuousDrivers_increment_indep_past P hB.toIsPreBrownianReal
  hC.toIsPreBrownianReal hBC

/-- Actual canonical phase integrals are invariant under indistinguishable
continuous adapted state versions, without a moment premise. -/
lemma phaseIto_indistinguishable (X Y : ℝ≥0 → ContinuousPairPath → State)
    (hXa : StronglyAdapted ℱ X) (hYa : StronglyAdapted ℱ Y)
    (hXc : ∀ᵐ w ∂P, Continuous (fun t => X t w))
    (hYc : ∀ᵐ w ∂P, Continuous (fun t => Y t w))
    (hXY : ∀ᵐ w ∂P, ∀ t, X t w = Y t w) (i u : Fin 2) :
    ∀ᵐ w ∂P, ∀ t, phaseIto continuousDrivers b ℱ ba bind X hXa hXc i u t w =
      phaseIto continuousDrivers b ℱ ba bind Y hYa hYc i u t w := by
  apply MatrixBougerol.ContinuousLocalItoLocality.continuousLocalIto_indistinguishable
  exact hXY.mono fun _ h t => congrArg (fun z => diffusion z i u) (h t)

lemma trajectory_continuous_of_indistinguishable
    (X : ℝ → ℝ≥0 → ContinuousPairPath → State)
    (hX : ∀ ell, ∀ᵐ w ∂P, ∀ t, X ell t w = fam.trajectory ell t w) (ell : ℝ) :
    ∀ᵐ w ∂P, Continuous (fun t => X ell t w) := by
  filter_upwards [hX ell,fam.continuous ell] with w he hc
  have hfun : (fun t => X ell t w) = fun t => fam.trajectory ell t w := funext he
  rw [hfun]
  exact hc

/-- Any raw-adapted indistinguishable trajectory version is an actual Family.
Initial states, L², and canonical equations are all transferred internally. -/
def replaceTrajectory
    (X : ℝ → ℝ≥0 → ContinuousPairPath → State)
    (hXa : ∀ ell, StronglyAdapted ℱ (X ell))
    (hX : ∀ ell, ∀ᵐ w ∂P, ∀ t, X ell t w = fam.trajectory ell t w) :
    Family P hB hC hBC a x θ := by
  let hXc := trajectory_continuous_of_indistinguishable fam X hX
  have hX0 (ell : ℝ) : X ell 0 =ᵐ[P] fam.trajectory ell 0 := (hX ell).mono fun _ h => h 0
  refine ⟨X,hXa,hXc,
    (fun ell t => (fam.memLp ell t).ae_eq ((hX ell).mono fun _ h => (h t).symm)),
    (fun ell => (hX0 ell).trans (fam.initial ell)),?_⟩
  intro ell
  have hIto i u := phaseIto_indistinguishable (hB := hB) (hC := hC) (hBC := hBC) (X ell) (fam.trajectory ell) (hXa ell)
    (fam.adapted ell) (hXc ell) (fam.continuous ell) (hX ell) i u
  filter_upwards [fam.equation ell,hX ell,ae_all_iff.mpr fun i => ae_all_iff.mpr (hIto i)]
    with w he hx hi
  intro T i
  have hD : (∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x ell (X ell r.toNNReal w) i) =
      ∫ r in Ioc (0 : ℝ) (T : ℝ), drift a x ell (fam.trajectory ell r.toNNReal w) i := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro r _
    dsimp only
    rw [hx r.toNNReal]
  rw [hx T,hx 0,hD,Finset.sum_congr rfl (fun u _ => hi i u T)]
  exact he T i

/-- Replace only the phase coordinate by the countably patched adapted
representative; the clock coordinate remains literally unchanged. -/
def patchedTrajectory : ℝ → ℝ≥0 → ContinuousPairPath → State :=
  fun ell t w i => if i=0 then adaptedRepresentative (phasePath fam) ell t w else fam.trajectory ell t w i

lemma patchedTrajectory_clock (ell : ℝ) (t : ℝ≥0) (w : ContinuousPairPath) :
    patchedTrajectory fam ell t w 1 = fam.trajectory ell t w 1 := by simp [patchedTrajectory]

lemma patchedTrajectory_adapted (ell : ℝ) : StronglyAdapted ℱ (patchedTrajectory fam ell) := by
  intro t
  let : MeasurableSpace ContinuousPairPath := ℱ t
  apply Measurable.stronglyMeasurable
  apply measurable_pi_iff.mpr
  intro i
  by_cases hi : i=0
  · simpa [patchedTrajectory,hi] using
      (adaptedRepresentative_adapted (phasePath fam) ℱ (phasePath_adapted fam) ell t).measurable
  · simpa [patchedTrajectory,hi] using
      ((continuous_apply i).comp_stronglyMeasurable (fam.adapted ell t)).measurable

lemma patchedTrajectory_ae_eq
    (β : ℕ → ℝ → ℝ≥0 → ContinuousPairPath → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂P, ∀ t, β N ell t w = phasePath fam ell t w) (ell : ℝ) :
    ∀ᵐ w ∂P, ∀ t, patchedTrajectory fam ell t w = fam.trajectory ell t w := by
  apply (adaptedRepresentative_ae_eq_raw (phasePath fam) β hβ hmatch ell).mono
  intro w hw t
  funext i
  by_cases hi : i=0
  · simpa [patchedTrajectory,hi,phasePath] using hw t
  · simp [patchedTrajectory,hi]

/-- A genuine canonical Family with globally smooth phase parameters, from
smooth cutoff versions and their fixed-parameter all-time agreement. -/
def smoothFamily
    (β : ℕ → ℝ → ℝ≥0 → ContinuousPairPath → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂P, ∀ t, β N ell t w = phasePath fam ell t w) :
    Family P hB hC hBC a x θ :=
  replaceTrajectory fam (patchedTrajectory fam) (patchedTrajectory_adapted fam)
    (patchedTrajectory_ae_eq fam β hβ hmatch)

lemma phasePath_smoothFamily
    (β : ℕ → ℝ → ℝ≥0 → ContinuousPairPath → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂P, ∀ t, β N ell t w = phasePath fam ell t w) :
    phasePath (smoothFamily fam β hβ hmatch) = adaptedRepresentative (phasePath fam) := by
  funext ell t w
  rfl

lemma smoothFamily_hasSmoothSampleParameters
    (β : ℕ → ℝ → ℝ≥0 → ContinuousPairPath → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂P, ∀ t, β N ell t w = phasePath fam ell t w) :
    HasSmoothSampleParameters P (phasePath (smoothFamily fam β hβ hmatch)) := by
  rw [phasePath_smoothFamily]
  exact adaptedRepresentative_hasSmoothSampleParameters (phasePath fam) β hβ hmatch

lemma smoothFamily_trajectory_ae_eq
    (β : ℕ → ℝ → ℝ≥0 → ContinuousPairPath → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂P, ∀ t, β N ell t w = phasePath fam ell t w) (ell : ℝ) :
    ∀ᵐ w ∂P, ∀ t, (smoothFamily fam β hβ hmatch).trajectory ell t w = fam.trajectory ell t w :=
  patchedTrajectory_ae_eq fam β hβ hmatch ell

lemma smoothFamily_clock
    (β : ℕ → ℝ → ℝ≥0 → ContinuousPairPath → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂P, ∀ t, β N ell t w = phasePath fam ell t w)
    (ell : ℝ) (t : ℝ≥0) (w : ContinuousPairPath) :
    (smoothFamily fam β hβ hmatch).trajectory ell t w 1 = fam.trajectory ell t w 1 :=
  patchedTrajectory_clock fam ell t w


lemma patchedTrajectory_ae_eq_finite_horizons
    (β : ℕ → ℝ → ℝ≥0 → ContinuousPairPath → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : ℝ) ≤ N → β N ell t w = phasePath fam ell t w) (ell : ℝ) :
    ∀ᵐ w ∂P, ∀ t, patchedTrajectory fam ell t w = fam.trajectory ell t w := by
  apply (PhaseSmoothPatching.FiniteHorizon.raw_agreement (phasePath fam) β hβ hmatch ell).mono
  intro w hw t
  funext i
  by_cases hi : i=0
  · simpa [patchedTrajectory,hi,phasePath] using hw t
  · simp [patchedTrajectory,hi]

/-- The actual smooth Family reconstruction needs identifications only on
finite parameter/time boxes; the old clock is still literally retained. -/
def smoothFamilyFinite
    (β : ℕ → ℝ → ℝ≥0 → ContinuousPairPath → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : ℝ) ≤ N → β N ell t w = phasePath fam ell t w) :
    Family P hB hC hBC a x θ :=
  replaceTrajectory fam (patchedTrajectory fam) (patchedTrajectory_adapted fam)
    (patchedTrajectory_ae_eq_finite_horizons fam β hβ hmatch)

lemma smoothFamilyFinite_hasSmoothSampleParameters
    (β : ℕ → ℝ → ℝ≥0 → ContinuousPairPath → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : ℝ) ≤ N → β N ell t w = phasePath fam ell t w) :
    HasSmoothSampleParameters P (phasePath (smoothFamilyFinite fam β hβ hmatch)) := by
  have he : phasePath (smoothFamilyFinite fam β hβ hmatch) = adaptedRepresentative (phasePath fam) := by
    funext ell t w
    rfl
  rw [he]
  exact PhaseSmoothPatching.FiniteHorizon.smooth (phasePath fam) β hβ hmatch

lemma smoothFamilyFinite_trajectory_ae_eq
    (β : ℕ → ℝ → ℝ≥0 → ContinuousPairPath → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : ℝ) ≤ N → β N ell t w = phasePath fam ell t w) (ell : ℝ) :
    ∀ᵐ w ∂P, ∀ t, (smoothFamilyFinite fam β hβ hmatch).trajectory ell t w = fam.trajectory ell t w :=
  patchedTrajectory_ae_eq_finite_horizons fam β hβ hmatch ell

lemma smoothFamilyFinite_clock
    (β : ℕ → ℝ → ℝ≥0 → ContinuousPairPath → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : ℝ) ≤ N → β N ell t w = phasePath fam ell t w)
    (ell : ℝ) (t : ℝ≥0) (w : ContinuousPairPath) :
    (smoothFamilyFinite fam β hβ hmatch).trajectory ell t w 1 = fam.trajectory ell t w 1 :=
  patchedTrajectory_clock fam ell t w


lemma smoothFamily_terminal_ae_eq
    (β : ℕ → ℝ → ℝ≥0 → ContinuousPairPath → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂P, ∀ t, β N ell t w = phasePath fam ell t w) (ell : ℝ) :
    terminal (smoothFamily fam β hβ hmatch) ell =ᵐ[P] terminal fam ell :=
  (smoothFamily_trajectory_ae_eq fam β hβ hmatch ell).mono fun _ h => congrFun (h 1) 0

lemma smoothFamilyFinite_terminal_ae_eq
    (β : ℕ → ℝ → ℝ≥0 → ContinuousPairPath → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂P, ∀ t : ℝ≥0, (t : ℝ) ≤ N → β N ell t w = phasePath fam ell t w) (ell : ℝ) :
    terminal (smoothFamilyFinite fam β hβ hmatch) ell =ᵐ[P] terminal fam ell :=
  (smoothFamilyFinite_trajectory_ae_eq fam β hβ hmatch ell).mono fun _ h => congrFun (h 1) 0

end SineBetaBKT.PhaseSmoothCanonicalVersion

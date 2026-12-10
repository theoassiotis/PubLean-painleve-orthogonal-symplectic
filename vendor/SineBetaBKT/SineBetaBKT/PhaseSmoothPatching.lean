module

public import SineBetaBKT.PhaseSampleJets
public import Mathlib.MeasureTheory.Function.Floor

/-! Patching local smooth sample versions while retaining exact adaptation in
the original filtration. Countable parameter approximation uses only the raw
adapted sections; no completed-filtration assumption is needed. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Topology ProbabilityTheory BigOperators ContDiff
open SineBetaBKT.PhaseSampleJets

namespace SineBetaBKT.PhaseSmoothPatching
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A deterministic index in a fixed countable dense set approaching `ell`. -/
def approximationIndex (ell : ℝ) (n : ℕ) : ℕ :=
  Classical.choose ((TopologicalSpace.denseRange_denseSeq ℝ).exists_dist_lt ell
    (by positivity : 0 < 1/((n : ℝ)+1)))

def parameterApproximation (ell : ℝ) (n : ℕ) : ℝ :=
  TopologicalSpace.denseSeq ℝ (approximationIndex ell n)

lemma parameterApproximation_dist (ell : ℝ) (n : ℕ) :
    dist (parameterApproximation ell n) ell < 1/((n : ℝ)+1) := by
  simpa only [parameterApproximation,approximationIndex,dist_comm] using
    Classical.choose_spec ((TopologicalSpace.denseRange_denseSeq ℝ).exists_dist_lt ell
      (by positivity : 0 < 1/((n : ℝ)+1)))

lemma parameterApproximation_tendsto (ell : ℝ) :
    Tendsto (parameterApproximation ell) atTop (𝓝 ell) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (parameterApproximation_dist ell n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat

/-- The globally defined representative is a countable limit of raw adapted
sections. Its definition contains no sample-dependent radius selection. -/
def adaptedRepresentative (α : ℝ → ℝ≥0 → Ω → ℝ) : ℝ → ℝ≥0 → Ω → ℝ :=
  fun ell t w => limUnder atTop (fun n => α (parameterApproximation ell n) t w)

lemma adaptedRepresentative_adapted (α : ℝ → ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (hα : ∀ ell, StronglyAdapted ℱ (α ell)) :
    ∀ ell, StronglyAdapted ℱ (adaptedRepresentative α ell) := by
  intro ell t
  let : MeasurableSpace Ω := ℱ t
  exact StronglyMeasurable.limUnder (fun n => hα (parameterApproximation ell n) t)

/-- One event gives local agreement with every smooth cutoff version, for
all parameters in the corresponding open box and all elapsed times. -/
theorem adaptedRepresentative_ae_eq_local
    (α : ℝ → ℝ≥0 → Ω → ℝ) (β : ℕ → ℝ → ℝ≥0 → Ω → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) → ∀ᵐ w ∂P, ∀ t, β N ell t w = α ell t w) :
    ∀ᵐ w ∂P, ∀ (N : ℕ) (ell : ℝ), |ell| < (N : ℝ) → ∀ t,
      adaptedRepresentative α ell t w = β N ell t w := by
  have hdense : ∀ (N k : ℕ), ∀ᵐ w ∂P,
      |TopologicalSpace.denseSeq ℝ k| ≤ (N : ℝ) →
        ∀ t, β N (TopologicalSpace.denseSeq ℝ k) t w = α (TopologicalSpace.denseSeq ℝ k) t w := by
    intro N k
    by_cases hk : |TopologicalSpace.denseSeq ℝ k| ≤ (N : ℝ)
    · exact (hmatch N _ hk).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [ae_all_iff.mpr hβ,ae_all_iff.mpr fun N => ae_all_iff.mpr (hdense N)] with w hs hd
  intro N ell hell t
  have hevent : ∀ᶠ n in atTop, |parameterApproximation ell n| < (N : ℝ) :=
    ((continuous_abs.tendsto ell).comp (parameterApproximation_tendsto ell)).eventually (Iio_mem_nhds hell)
  have heq : (fun n => α (parameterApproximation ell n) t w) =ᶠ[atTop]
      (fun n => β N (parameterApproximation ell n) t w) := by
    filter_upwards [hevent] with n hn
    exact (hd N (approximationIndex ell n) hn.le t).symm
  have hlim := (((hs N).1 t).continuous.tendsto ell).comp (parameterApproximation_tendsto ell)
  exact (hlim.congr' heq.symm).limUnder_eq

/-- Any radius strictly beyond the parameter is sufficient; the choice is
deterministic and used only for local identification. -/
def patchRadius (ell : ℝ) : ℕ := ⌈|ell|⌉₊+1

lemma lt_patchRadius (ell : ℝ) : |ell| < (patchRadius ell : ℝ) := by
  have hh := Nat.le_ceil |ell|
  unfold patchRadius
  push_cast
  linarith

/-- The selected adapted representative agrees with the original raw process
on one event for every time, at each fixed parameter. -/
theorem adaptedRepresentative_ae_eq_raw
    (α : ℝ → ℝ≥0 → Ω → ℝ) (β : ℕ → ℝ → ℝ≥0 → Ω → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) → ∀ᵐ w ∂P, ∀ t, β N ell t w = α ell t w)
    (ell : ℝ) : ∀ᵐ w ∂P, ∀ t, adaptedRepresentative α ell t w = α ell t w := by
  filter_upwards [adaptedRepresentative_ae_eq_local α β hβ hmatch,
    hmatch (patchRadius ell) ell (lt_patchRadius ell).le] with w hl hr
  intro t
  exact (hl (patchRadius ell) ell (lt_patchRadius ell) t).trans (hr t)


lemma patchRadius_measurable : Measurable patchRadius :=
  (Nat.measurable_ceil.comp continuous_abs.measurable).add_const 1

/-- Local equality propagates to every classical parameter jet, on the same
single event and simultaneously for every elapsed time. -/
theorem adaptedRepresentative_jets_ae_eq_local
    (α : ℝ → ℝ≥0 → Ω → ℝ) (β : ℕ → ℝ → ℝ≥0 → Ω → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) → ∀ᵐ w ∂P, ∀ t, β N ell t w = α ell t w) :
    ∀ᵐ w ∂P, ∀ (N : ℕ) (ell : ℝ), |ell| < (N : ℝ) → ∀ n t,
      iteratedDeriv n (fun s => adaptedRepresentative α s t w) ell =
        iteratedDeriv n (fun s => β N s t w) ell := by
  apply (adaptedRepresentative_ae_eq_local α β hβ hmatch).mono
  intro w hw N ell hell n t
  apply Filter.EventuallyEq.iteratedDeriv_eq n
  filter_upwards [(continuous_abs.tendsto ell).eventually (Iio_mem_nhds hell)] with s hs
  exact hw N s hs t

/-- Countable local smooth versions produce a single global smooth adapted
representative. The joint continuity of all iterated jets is proved locally. -/
theorem adaptedRepresentative_hasSmoothSampleParameters
    (α : ℝ → ℝ≥0 → Ω → ℝ) (β : ℕ → ℝ → ℝ≥0 → Ω → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) → ∀ᵐ w ∂P, ∀ t, β N ell t w = α ell t w) :
    HasSmoothSampleParameters P (adaptedRepresentative α) := by
  filter_upwards [ae_all_iff.mpr hβ,adaptedRepresentative_ae_eq_local α β hβ hmatch,
    adaptedRepresentative_jets_ae_eq_local α β hβ hmatch] with w hs hl hj
  constructor
  · intro t
    apply contDiff_iff_contDiffAt.mpr
    intro ell
    apply (((hs (patchRadius ell)).1 t).contDiffAt).congr_of_eventuallyEq
    filter_upwards [(continuous_abs.tendsto ell).eventually (Iio_mem_nhds (lt_patchRadius ell))] with s hs
    exact hl (patchRadius ell) s hs t
  · intro n
    apply continuous_iff_continuousAt.mpr
    intro p
    apply (((hs (patchRadius p.1)).2 n).continuousAt).congr_of_eventuallyEq
    filter_upwards [((continuous_abs.comp continuous_fst).tendsto p).eventually
      (Iio_mem_nhds (lt_patchRadius p.1))] with q hq
    exact hj (patchRadius p.1) q.1 hq n q.2


/-- Countably many sectionwise equalities and parameter continuity imply
compatibility on every closed overlap, simultaneously at all times. -/
theorem smooth_versions_compatible
    (α : ℝ → ℝ≥0 → Ω → ℝ) (β : ℕ → ℝ → ℝ≥0 → Ω → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) →
      ∀ᵐ w ∂P, ∀ t, β N ell t w = α ell t w) :
    ∀ᵐ w ∂P, ∀ (N M : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) → |ell| ≤ (M : ℝ) →
      ∀ t, β N ell t w = β M ell t w := by
  have hpair (N M : ℕ) : ∀ᵐ w ∂P, ∀ ell : ℝ,
      |ell| ≤ (N : ℝ) → |ell| ≤ (M : ℝ) → ∀ t, β N ell t w = β M ell t w := by
    let r : ℝ := (min N M : ℕ)
    have hr : 0 ≤ r := by dsimp only [r]; positivity
    let : Nonempty (Icc (-r) r) := ⟨⟨0,by linarith,hr⟩⟩
    let q := TopologicalSpace.denseSeq (Icc (-r) r)
    have hq (k) : |(q k).val| ≤ r := abs_le.mpr (q k).property
    have hN (k) : |(q k).val| ≤ (N : ℝ) := (hq k).trans (by dsimp only [r]; exact_mod_cast min_le_left N M)
    have hM (k) : |(q k).val| ≤ (M : ℝ) := (hq k).trans (by dsimp only [r]; exact_mod_cast min_le_right N M)
    have heq (k) : ∀ᵐ w ∂P, ∀ t, β N (q k).val t w = β M (q k).val t w := by
      filter_upwards [hmatch N _ (hN k),hmatch M _ (hM k)] with w hn hm
      intro t
      exact (hn t).trans (hm t).symm
    filter_upwards [hβ N,hβ M,ae_all_iff.mpr heq] with w hn hm hqeq
    intro ell hellN hellM t
    have hellr : |ell| ≤ r := by
      dsimp only [r]
      rw [Nat.cast_min]
      exact le_min hellN hellM
    exact (TopologicalSpace.denseRange_denseSeq (Icc (-r) r)).induction_on
      (p := fun s : Icc (-r) r => β N s.val t w = β M s.val t w)
      ⟨ell,abs_le.mp hellr⟩
      (isClosed_eq (((hn.1 t).continuous).comp continuous_subtype_val)
        (((hm.1 t).continuous).comp continuous_subtype_val))
      (fun k => hqeq k t)
  exact ae_all_iff.mpr fun N => ae_all_iff.mpr (hpair N)

/-- The complete patching API: adaptation remains in the raw filtration,
all sample parameter jets are jointly continuous, and raw process equality
holds simultaneously for every time at each fixed parameter. -/
theorem exists_global_smooth_adapted_version
    (α : ℝ → ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (hα : ∀ ell, StronglyAdapted ℱ (α ell))
    (β : ℕ → ℝ → ℝ≥0 → Ω → ℝ)
    (hβ : ∀ N, HasSmoothSampleParameters P (β N))
    (hmatch : ∀ (N : ℕ) (ell : ℝ), |ell| ≤ (N : ℝ) → ∀ᵐ w ∂P, ∀ t, β N ell t w = α ell t w) :
    ∃ α' : ℝ → ℝ≥0 → Ω → ℝ,
      (∀ ell, StronglyAdapted ℱ (α' ell)) ∧ HasSmoothSampleParameters P α' ∧
      (∀ ell, ∀ᵐ w ∂P, ∀ t, α' ell t w = α ell t w) ∧
      (∀ᵐ w ∂P, ∀ n, Continuous (fun p : ℝ × ℝ≥0 => parameterJets α' n p.1 p.2 w)) := by
  have h := adaptedRepresentative_hasSmoothSampleParameters α β hβ hmatch
  exact ⟨adaptedRepresentative α,adaptedRepresentative_adapted α ℱ hα,h,
    adaptedRepresentative_ae_eq_raw α β hβ hmatch,parameterJets_jointContinuous h⟩

end SineBetaBKT.PhaseSmoothPatching

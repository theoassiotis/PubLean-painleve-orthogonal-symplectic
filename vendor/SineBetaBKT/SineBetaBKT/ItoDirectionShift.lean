module

public import LaguerreEvolution.Internal.UniformTimeWeightSum
public import LaguerreEvolution.Internal.ContinuousLocalItoObject
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
public import MatrixBougerol.CanonicalItoLeftSum
public import LaguerreEvolution.Internal.AdaptedTimePrimitive

/-! Exact linear-direction shifts of left Itô sums, and passage to their
canonical limits. No physical solution transport or Wiener-space shift law is
assumed proved by these adapters. -/

@[expose] public section

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal

namespace SineBetaBKT.ItoDirectionShift

/-- Addition of a deterministic Cameron–Martin direction with constant slope. -/
def addLinearDrift {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ell : ℝ) : ℝ≥0 → Ω → ℝ :=
  fun t ω => B t ω + ell * (t : ℝ)

lemma simpleItoSum_addLinearDrift {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (ell : ℝ)
    (t : ℕ → ℝ≥0) (ξ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    simpleItoSum (addLinearDrift B ell) t ξ n ω = simpleItoSum B t ξ n ω +
      ell * ∑ i ∈ Finset.range n, ξ i ω * ((t (i + 1) : ℝ) - t i) := by
  simp only [simpleItoSum, addLinearDrift, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The literal left-endpoint sums used by the pinned canonical integral. -/
def uniformLeftSum {Ω : Type*} (B K : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) : Ω → ℝ :=
  simpleItoSum B (uniformItoTime T n) (fun i => K (uniformItoTime T n i)) (n + 1)

lemma uniformLeftSum_addLinearDrift {Ω : Type*} (B K : ℝ≥0 → Ω → ℝ)
    (ell : ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    uniformLeftSum (addLinearDrift B ell) K T n ω = uniformLeftSum B K T n ω +
      ell * uniformTimeWeightSum K T n ω :=
  simpleItoSum_addLinearDrift B ell _ _ _ ω

section Convergence
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {P : Measure Ω} {Q : Measure Ω'}

/-- Pullback of convergence in probability by a measurable nonsingular map.
This is the absolute-continuity transfer needed for a Cameron–Martin shift. -/
lemma tendstoInMeasure_comp_quasiMeasurePreserving [IsFiniteMeasure Q]
    (tau : Ω' → Ω) (htau : QuasiMeasurePreserving tau Q P)
    (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) P)
    (hfg : TendstoInMeasure P f atTop g) :
    TendstoInMeasure Q (fun n ω => f n (tau ω)) atTop (fun ω => g (tau ω)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff
    (fun n => (hf n).comp_quasiMeasurePreserving htau)).mpr
  intro ns hns
  obtain ⟨ms, hms, hlim⟩ := (hfg.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  exact ⟨ms, hms, htau.ae hlim⟩


 
lemma ae_eq_of_linear_sum_limits
    (S R D : ℕ → Ω → ℝ) (I J A : Ω → ℝ) (ell : ℝ)
    (hS : TendstoInMeasure P S atTop I)
    (hR : TendstoInMeasure P R atTop J)
    (hD : ∀ᵐ ω ∂P, Tendsto (fun n => D n ω) atTop (𝓝 (A ω)))
    (heq : ∀ n, S n =ᵐ[P] fun ω => R n ω + ell * D n ω) :
    I =ᵐ[P] fun ω => J ω + ell * A ω := by
  obtain ⟨ns, hns, hI⟩ := hS.exists_seq_tendsto_ae
  obtain ⟨ms, hms, hJ⟩ := (hR.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  filter_upwards [hI, hJ, hD, ae_all_iff.mpr heq] with ω hi hj hd he
  have hi' := hi.comp hms.tendsto_atTop
  have hd' := hd.comp (hns.comp hms).tendsto_atTop
  have hsum := hj.add ((tendsto_const_nhds (x := ell)).mul hd')
  apply tendsto_nhds_unique hi'
  exact hsum.congr' (Filter.Eventually.of_forall fun n => (he (ns (ms n))).symm)

end Convergence

section Canonical
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
variable {B : ℝ≥0 → Ω → ℝ}

lemma uniformLeftSum_stronglyMeasurable (ℱ : Filtration ℝ≥0 mΩ)
    (hBa : StronglyAdapted ℱ B) (K : ℝ≥0 → Ω → ℝ)
    (hKa : StronglyAdapted ℱ K) (T : ℝ≥0) (n : ℕ) :
    StronglyMeasurable (uniformLeftSum B K T n) := by
  unfold uniformLeftSum simpleItoSum
  apply Finset.stronglyMeasurable_fun_sum
  intro i _
  exact ((hKa _).mono (ℱ.le _)).mul
    (((hBa _).mono (ℱ.le _)).sub ((hBa _).mono (ℱ.le _)))

/-- The actual continuous local Itô integral commutes with a finite-horizon
linear-direction path shift, with the expected ordinary-integral correction.
No amplitude or moment hypothesis is imposed on the integrand. -/
theorem continuousLocalIto_comp_directionShift_fixed (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (T : ℝ≥0) (tau : Ω → Ω) (htau : QuasiMeasurePreserving tau P P) (ell : ℝ)
    (hshift : ∀ᵐ ω ∂P, ∀ t, t ≤ T → B t (tau ω) = B t ω + ell * (t : ℝ))
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hKta : StronglyAdapted ℱ (fun t ω => K t (tau ω))) :
    (fun ω => continuousLocalIto hB ℱ hBa hind K hKa hKc T (tau ω)) =ᵐ[P]
      fun ω => continuousLocalIto hB ℱ hBa hind (fun t ω => K t (tau ω))
        hKta (htau.ae hKc) T ω +
        ell * ∫ s in Ioc (0 : ℝ) (T : ℝ), K s.toNNReal (tau ω) := by
  let L := fun t ω => K t (tau ω)
  apply ae_eq_of_linear_sum_limits
    (fun n ω => uniformLeftSum B K T n (tau ω)) (uniformLeftSum B L T)
    (uniformTimeWeightSum L T) _ _ _ ell
  · apply tendstoInMeasure_comp_quasiMeasurePreserving tau htau _ _
      (fun n => (uniformLeftSum_stronglyMeasurable ℱ hBa K hKa T n).aestronglyMeasurable)
    exact MatrixBougerol.CanonicalItoLeftSum.continuousLocalIto_leftSum_tendstoInMeasure
      hB ℱ hBa hind K hKa hKc T
  · exact MatrixBougerol.CanonicalItoLeftSum.continuousLocalIto_leftSum_tendstoInMeasure
      hB ℱ hBa hind L hKta (htau.ae hKc) T
  · exact uniformTimeWeightSum_tendsto_ae L T (htau.ae hKc)
  · intro n
    filter_upwards [hshift] with ω hs
    have he : uniformLeftSum B K T n (tau ω) =
        uniformLeftSum (addLinearDrift B ell) L T n ω := by
      unfold uniformLeftSum simpleItoSum
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < n + 1 := Finset.mem_range.mp hi
      dsimp [addLinearDrift, L]
      rw [hs _ (uniformItoTime_le T n (i + 1) (by omega)),
        hs _ (uniformItoTime_le T n i (by omega))]
    rw [he, uniformLeftSum_addLinearDrift]

/-- One full-measure event gives the canonical-integral direction-shift
identity simultaneously at all times in the prescribed finite horizon. -/
theorem continuousLocalIto_comp_directionShift (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : StronglyAdapted ℱ B)
    (hind : ∀ s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P)
    (T : ℝ≥0) (tau : Ω → Ω) (htau : QuasiMeasurePreserving tau P P) (ell : ℝ)
    (hshift : ∀ᵐ ω ∂P, ∀ t, t ≤ T → B t (tau ω) = B t ω + ell * (t : ℝ))
    (K : ℝ≥0 → Ω → ℝ) (hKa : StronglyAdapted ℱ K)
    (hKc : ∀ᵐ ω ∂P, Continuous (fun t => K t ω))
    (hKta : StronglyAdapted ℱ (fun t ω => K t (tau ω))) :
    ∀ᵐ ω ∂P, ∀ t, t ≤ T →
      continuousLocalIto hB ℱ hBa hind K hKa hKc t (tau ω) =
        continuousLocalIto hB ℱ hBa hind (fun s ω => K s (tau ω))
          hKta (htau.ae hKc) t ω +
          ell * ∫ s in Ioc (0 : ℝ) (t : ℝ), K s.toNNReal (tau ω) := by
  let L := fun t ω => K t (tau ω)
  let I := continuousLocalIto hB ℱ hBa hind K hKa hKc
  let J := continuousLocalIto hB ℱ hBa hind L hKta (htau.ae hKc)
  let A := adaptedTimePrimitive L
  have hAc := (adaptedTimePrimitive_spec P L (htau.ae hKc)).2
  have hAI := (adaptedTimePrimitive_spec P L (htau.ae hKc)).1
  let M := fun t ω => I (min t T) (tau ω)
  let N := fun t ω => J (min t T) ω + ell * A (min t T) ω
  have hMc : ∀ᵐ ω ∂P, Continuous (fun t => M t ω) := by
    filter_upwards [htau.ae (continuousLocalIto_spec hB ℱ hBa hind K hKa hKc).2.1]
      with ω hω
    exact hω.comp (continuous_id.min continuous_const)
  have hNc : ∀ᵐ ω ∂P, Continuous (fun t => N t ω) := by
    filter_upwards [(continuousLocalIto_spec hB ℱ hBa hind L hKta (htau.ae hKc)).2.1,
      hAc] with ω hj ha
    exact (hj.comp (continuous_id.min continuous_const)).add
      ((ha.comp (continuous_id.min continuous_const)).const_mul ell)
  have hMN (t : ℝ≥0) : M t =ᵐ[P] N t := by
    have hs : ∀ᵐ ω ∂P, ∀ s, s ≤ min t T →
        B s (tau ω) = B s ω + ell * (s : ℝ) :=
      hshift.mono fun _ h s hs => h s (hs.trans (min_le_right _ _))
    filter_upwards [continuousLocalIto_comp_directionShift_fixed hB ℱ hBa hind
      (min t T) tau htau ell hs K hKa hKc hKta, hAI] with ω hω ha
    simpa only [M, N, I, J, A, ha (min t T)] using hω
  have hindist := continuous_process_indistinguishable M N hMc hNc hMN
  filter_upwards [hindist, hAI] with ω hω ha
  intro t ht
  simpa only [M, N, I, J, A, min_eq_left ht, ha t] using hω t

end Canonical

end SineBetaBKT.ItoDirectionShift

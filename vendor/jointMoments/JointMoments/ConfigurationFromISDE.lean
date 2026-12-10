import JointMoments.Limit
import JointMoments.ISDEKernel
import ISDE.HuaPickrellBesselAnalysis
import ISDE.HuaPickrellEquilibriumLift
import ISDE.HuaPickrellLaplaceFunctional
import ISDE.Probability.MomentGeneratingFunctionUniqueness
import ISDE.Probability.PositiveCountEncoding
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable

/-! A measurable simple-configuration realization of the signed ISDE boundary law.

The source results are supplied by the bundled ISDE modules. The configuration sigma algebra,
strict cutoffs, ordered factorial sums, and totalized principal value below
are the literal receiving definitions in `JointMoments.Limit`. Kernel
normalization is transported by `JointMoments.ISDEKernel`.

The final specification theorem assumes only the source determinantal law
and its actual strict-cutoff convergence. In particular, uniqueness imposes
no supplementary regularity condition on a competing configuration law.

-/
open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal Topology Classical
namespace JointMoments
open OrbitalBeta.Draft OrbitalBeta.Foundations
noncomputable section

/-- Labels of nonzero points do not collide. Zero padding is immaterial. -/
def SignedPointsSimple (ω : Omega) : Prop :=
  ∀ i j, ISDE.huaPickrellSignedPoint ω i ≠ 0 →
    ISDE.huaPickrellSignedPoint ω i = ISDE.huaPickrellSignedPoint ω j → i = j

theorem measurableSet_signedPointsSimple : MeasurableSet {ω | SignedPointsSimple ω} := by
  unfold SignedPointsSimple
  simp only [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  have hi := ISDE.measurable_huaPickrellSignedPoint i
  have hj := ISDE.measurable_huaPickrellSignedPoint j
  exact ((measurableSet_eq_fun hi measurable_const).compl.imp
    ((measurableSet_eq_fun hi hj).imp (MeasurableSet.const _)))

/-- Square summability makes every absolute label cutoff finite. -/
theorem finite_signedLabels_cutoff (ω : Omega) (ε : ℝ) (hε : 0 < ε) :
    {i : ℕ ⊕ ℕ | ε < |ISDE.huaPickrellSignedPoint ω i|}.Finite := by
  classical
  let f : ℝ → ℕ := fun x => if ε < |x| then 1 else 0
  have hf : ∃ δ > 0, ∀ x, |x| < δ → f x = 0 :=
    ⟨ε, hε, fun x hx => ite_eq_right (not_lt.mpr hx.le)⟩
  obtain ⟨K, hK⟩ := boundary_point_test_tail_zero ω f hf
  let H : Finset (ℕ ⊕ ℕ) := (Finset.range K).disjSum (Finset.range K)
  apply H.finite_toSet.subset
  intro i hi
  cases i with
  | inl i =>
    have hlt : i < K := by
      by_contra hn
      have hz := (hK i (Nat.le_of_not_gt hn)).1
      have hp : ε < |ω.alphaPlus i| := hi
      simp [f, hp] at hz
    simpa [H] using hlt
  | inr i =>
    have hlt : i < K := by
      by_contra hn
      have hz := (hK i (Nat.le_of_not_gt hn)).2
      change ε < |-ω.alphaMinus i| at hi
      have hp : ε < |ω.alphaMinus i| := by simpa only [abs_neg] using hi
      simp [f, abs_neg, hp] at hz
    simpa [H] using hlt

/-- The raw image omits zero padding. Its finite-tail property holds for every state. -/
def rawISDEConfiguration (ω : Omega) : Configuration where
  points := Set.range (ISDE.huaPickrellSignedPoint ω) \ {0}
  zero_not_mem := by simp
  finite_tail := by
    intro ε hε
    have he : {x ∈ Set.range (ISDE.huaPickrellSignedPoint ω) \ {0} | ε < |x|} =
        ISDE.huaPickrellSignedPoint ω '' {i | ε < |ISDE.huaPickrellSignedPoint ω i|} := by
      ext x
      constructor
      · rintro ⟨⟨⟨i, rfl⟩, _⟩, hi⟩
        exact ⟨i, hi, rfl⟩
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨⟨i, rfl⟩, ?_⟩, hi⟩
        simp only [Set.mem_singleton_iff]
        intro hz
        simp [hz] at hi
        linarith
    rw [he]
    exact (finite_signedLabels_cutoff ω ε hε).image _

def emptyConfiguration : Configuration where
  points := ∅
  zero_not_mem := by simp
  finite_tail := by intro ε hε; simp

/-- Retain the signed point image on the simple subset and use the empty
configuration elsewhere. Under a determinantal law the exceptional branch is null. -/
def configurationFromISDE (ω : Omega) : Configuration := by
  classical
  exact if SignedPointsSimple ω then rawISDEConfiguration ω else emptyConfiguration

theorem configurationFromISDE_eq_raw {ω : Omega} (hω : SignedPointsSimple ω) :
    configurationFromISDE ω = rawISDEConfiguration ω := by
  classical
  simp only [configurationFromISDE, ite_eq_left hω]

theorem rawISDEConfiguration_window_image (ω : Omega) {B : Set ℝ} (hB : 0 ∉ B) :
    (rawISDEConfiguration ω).points ∩ B =
      ISDE.huaPickrellSignedPoint ω '' {i | ISDE.huaPickrellSignedPoint ω i ∈ B} := by
  ext x
  constructor
  · rintro ⟨⟨⟨i, rfl⟩, _⟩, hi⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    change ISDE.huaPickrellSignedPoint ω i ∈ B at hi
    exact ⟨⟨⟨i, rfl⟩, by
      simp only [Set.mem_singleton_iff]
      intro hz
      exact hB (hz ▸ hi)⟩, hi⟩

theorem rawISDEConfiguration_window_ncard {ω : Omega} (hω : SignedPointsSimple ω)
    {B : Set ℝ} (hB : 0 ∉ B) :
    ((rawISDEConfiguration ω).points ∩ B).ncard =
      {i | ISDE.huaPickrellSignedPoint ω i ∈ B}.ncard := by
  rw [rawISDEConfiguration_window_image ω hB]
  apply Set.InjOn.ncard_image
  intro i hi j hj hij
  exact hω i j (ne_of_mem_of_not_mem hi hB) hij

private theorem finite_set_ncard_eq_tsum_indicator {α : Type*} (S : Set α) (hS : S.Finite) :
    (S.ncard : ℝ≥0∞) = ∑' i : α, S.indicator (fun _ => (1 : ℝ≥0∞)) i := by
  classical
  rw [tsum_eq_sum (s := hS.toFinset) (fun i hi =>
    Set.indicator_of_notMem (by simpa only [Set.Finite.mem_toFinset] using hi) _)]
  rw [Set.ncard_eq_toFinset_card S hS]
  symm
  calc
    _ = ∑ _i ∈ hS.toFinset, (1 : ℝ≥0∞) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Set.indicator_of_mem (hS.mem_toFinset.mp hi) _
    _ = _ := by simp

/-- Label counting is measurable for every Borel window. -/
def signedLabelWindowCount (B : Set ℝ) (ω : Omega) : ℝ≥0∞ :=
  ∑' i : ℕ ⊕ ℕ, B.indicator (fun _ => (1 : ℝ≥0∞)) (ISDE.huaPickrellSignedPoint ω i)

theorem measurable_signedLabelWindowCount {B : Set ℝ} (hB : MeasurableSet B) :
    Measurable (signedLabelWindowCount B) :=
  Measurable.tsum fun i =>
    (measurable_const.indicator hB).comp (ISDE.measurable_huaPickrellSignedPoint i)

theorem rawISDEConfiguration_window_ncard_eq_count {ω : Omega} (hω : SignedPointsSimple ω)
    {B : Set ℝ} {ε : ℝ} (hε : 0 < ε) (hB : B ⊆ {x | ε < |x|}) :
    (((rawISDEConfiguration ω).points ∩ B).ncard : ℝ≥0∞) = signedLabelWindowCount B ω := by
  classical
  have hB0 : 0 ∉ B := by intro hz; have := hB hz; simp only [Set.mem_ofPred_eq, abs_zero] at this; linarith
  have hFin : {i | ISDE.huaPickrellSignedPoint ω i ∈ B}.Finite :=
    (finite_signedLabels_cutoff ω ε hε).subset (fun i hi => hB hi)
  rw [rawISDEConfiguration_window_ncard hω hB0,
    finite_set_ncard_eq_tsum_indicator _ hFin]
  apply tsum_congr
  intro i
  simp only [Set.indicator, Set.mem_ofPred_eq]

/-- The signed configuration map is measurable for the paper's count sigma algebra. -/
theorem measurable_configurationFromISDE : Measurable configurationFromISDE := by
  classical
  apply measurable_generateFrom
  intro S hS
  obtain ⟨B, hB, ⟨ε, R, hε, hBR⟩, n, rfl⟩ := hS
  have hBε : B ⊆ {x | ε < |x|} := fun x hx => (hBR hx).1
  have hEq : configurationFromISDE ⁻¹' {C | (C.points ∩ B).ncard = n} =
      ({ω | SignedPointsSimple ω} ∩ {ω | signedLabelWindowCount B ω = (n : ℝ≥0∞)}) ∪
        ({ω | ¬SignedPointsSimple ω} ∩ {ω | (0 : ℕ) = n}) := by
    ext ω
    by_cases hω : SignedPointsSimple ω
    · have hcount := rawISDEConfiguration_window_ncard_eq_count hω hε hBε
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, configurationFromISDE,
        Set.mem_union, Set.mem_inter_iff, hω, true_and,
        not_true_eq_false, false_and, or_false]
      rw [← hcount]
      exact (Nat.cast_inj (R := ℝ≥0∞)).symm
    · simp [configurationFromISDE, hω, emptyConfiguration]
  rw [hEq]
  exact (measurableSet_signedPointsSimple.inter
    (measurableSet_eq_fun (measurable_signedLabelWindowCount hB) measurable_const)).union
    (measurableSet_signedPointsSimple.compl.inter (MeasurableSet.const _))


/-- Each real point above a cutoff is the image of an active signed label. -/
theorem rawISDEConfiguration_tail_eq_image (ω : Omega) (ε : ℝ) (hε : 0 < ε) :
    (rawISDEConfiguration ω).tail ε hε =
      (finite_signedLabels_cutoff ω ε hε).toFinset.image (ISDE.huaPickrellSignedPoint ω) := by
  classical
  ext x
  simp only [Configuration.tail, Set.Finite.mem_toFinset, Finset.mem_image,
    Set.mem_ofPred_eq, rawISDEConfiguration]
  constructor
  · rintro ⟨⟨⟨i, rfl⟩, _⟩, hi⟩
    exact ⟨i, hi, rfl⟩
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨⟨i, rfl⟩, ?_⟩, hi⟩
    simp only [Set.mem_singleton_iff]
    intro hz
    simp [hz] at hi
    linarith

/-- For a simple state, the point cutoff sum equals Qiu's strict signed cutoff. -/
theorem rawISDEConfiguration_sum_tail {ω : Omega} (hω : SignedPointsSimple ω)
    (ε : ℝ) (hε : 0 < ε) :
    (∑ x ∈ (rawISDEConfiguration ω).tail ε hε, x) =
      ISDE.huaPickrellPrincipalValueCutoff ε ω := by
  classical
  let H := (finite_signedLabels_cutoff ω ε hε).toFinset
  let f : (ℕ ⊕ ℕ) → ℝ := fun i =>
    if ε < |ISDE.huaPickrellSignedPoint ω i| then ISDE.huaPickrellSignedPoint ω i else 0
  have hH (i : ℕ ⊕ ℕ) : i ∈ H ↔ ε < |ISDE.huaPickrellSignedPoint ω i| :=
    Set.Finite.mem_toFinset _
  have hz : ∀ i, i ∉ H → f i = 0 := fun i hi => ite_eq_right (mt (hH i).mpr hi)
  have hf : Summable f := summable_of_ne_finset_zero hz
  have hsum : (∑' i, f i) = ∑ i ∈ H, ISDE.huaPickrellSignedPoint ω i := by
    rw [tsum_eq_sum hz]
    apply Finset.sum_congr rfl
    intro i hi
    exact ite_eq_left ((hH i).mp hi)
  have hinj : Set.InjOn (ISDE.huaPickrellSignedPoint ω) (H : Set (ℕ ⊕ ℕ)) := by
    intro i hi j hj hij
    apply hω i j _ hij
    intro hz
    have hi' := (hH i).mp hi
    simp [hz] at hi'
    linarith
  rw [rawISDEConfiguration_tail_eq_image, Finset.sum_image hinj]
  change (∑ i ∈ H, ISDE.huaPickrellSignedPoint ω i) = _
  rw [← hsum, Summable.tsum_sum (hf.comp_injective Sum.inl_injective)
    (hf.comp_injective Sum.inr_injective)]
  unfold ISDE.huaPickrellPrincipalValueCutoff
  have hp (i : ℕ) : f (Sum.inl i) = if ε < ω.alphaPlus i then ω.alphaPlus i else 0 := by
    simp only [f, ISDE.huaPickrellSignedPoint, Sum.elim_inl, abs_of_nonneg (ω.plus_nonneg i)]
  have hm (i : ℕ) : f (Sum.inr i) = -(if ε < ω.alphaMinus i then ω.alphaMinus i else 0) := by
    simp only [f, ISDE.huaPickrellSignedPoint, Sum.elim_inr, abs_neg,
      abs_of_nonneg (ω.minus_nonneg i)]
    split_ifs <;> simp
  simp_rw [hp, hm, tsum_neg]
  ring

theorem configurationFromISDE_cutoffSum {ω : Omega} (hω : SignedPointsSimple ω) (m : ℕ) :
    (configurationFromISDE ω).cutoffSum m = ISDE.huaPickrellPrincipalValueCutoff
      (1 / ((m : ℝ) + 1) ^ 2) ω := by
  rw [configurationFromISDE_eq_raw hω]
  exact rawISDEConfiguration_sum_tail hω _ (by positivity)

/-- The independent source simplicity theorem makes the raw and simple images agree a.s. -/
theorem ae_configurationFromISDE_eq_raw {s : ℝ} {μ : Measure Omega}
    (hμ : ISDE.IsHuaPickrellDeterminantal s μ) :
    ∀ᵐ ω ∂μ, configurationFromISDE ω = rawISDEConfiguration ω := by
  filter_upwards [hμ.ae_signedPoint_simple] with ω hω
  exact configurationFromISDE_eq_raw hω

theorem ae_configurationFromISDE_cutoffSum {s : ℝ} {μ : Measure Omega}
    (hμ : ISDE.IsHuaPickrellDeterminantal s μ) :
    ∀ᵐ ω ∂μ, ∀ m : ℕ, (configurationFromISDE ω).cutoffSum m =
      ISDE.huaPickrellPrincipalValueCutoff (1 / ((m : ℝ) + 1) ^ 2) ω := by
  filter_upwards [hμ.ae_signedPoint_simple] with ω hω
  exact configurationFromISDE_cutoffSum hω


/-- The totalized principal value agrees with any actual cutoff limit. -/
theorem Configuration.principalValue_eq_of_tendsto {C : Configuration} {L : ℝ}
    (h : Tendsto C.cutoffSum atTop (𝓝 L)) : C.principalValue = L := by
  classical
  have hex : ∃ L : ℝ, Tendsto C.cutoffSum atTop (𝓝 L) := ⟨L, h⟩
  unfold Configuration.principalValue
  rw [dite_eq_left hex]
  exact tendsto_nhds_unique (Classical.choose_spec hex) h

/-- A source law with Qiu's strict-cutoff convergence has the intended
principal value after the configuration pushforward. -/
theorem ae_configurationFromISDE_principalValue_eq_gamma1 {s : ℝ} {μ : Measure Omega}
    (hμ : ISDE.IsHuaPickrellDeterminantal s μ)
    (hPV : ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ => ISDE.huaPickrellPrincipalValueCutoff
      (1 / ((m : ℝ) + 1) ^ 2) ω) atTop (𝓝 ω.gamma1)) :
    ∀ᵐ ω ∂μ, (configurationFromISDE ω).principalValue = ω.gamma1 := by
  filter_upwards [hμ.ae_signedPoint_simple, hPV] with ω hω hpv
  apply Configuration.principalValue_eq_of_tendsto
  have he : (configurationFromISDE ω).cutoffSum =
      (fun m : ℕ => ISDE.huaPickrellPrincipalValueCutoff (1 / ((m : ℝ) + 1) ^ 2) ω) :=
    funext (configurationFromISDE_cutoffSum hω)
  rw [he]
  exact hpv


private def embeddingsInFinsetEquiv (k : ℕ) (S : Finset ℝ) :
    (Fin k ↪ S) ≃ {z : Fin k → ℝ // z ∈ (Fintype.piFinset (fun _ : Fin k => S)).filter Function.Injective} where
  toFun e := ⟨fun i => (e i).val, by
    classical
    exact Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => (e i).property,
      Subtype.val_injective.comp e.injective⟩⟩
  invFun z := ⟨fun i => ⟨z.val i,
    (Fintype.mem_piFinset.mp (Finset.mem_filter.mp z.property).1) i⟩,
      fun _ _ h => (Finset.mem_filter.mp z.property).2 (congrArg Subtype.val h)⟩
  left_inv _ := Function.Embedding.ext fun _ => Subtype.ext rfl
  right_inv _ := Subtype.ext (funext fun _ => rfl)

/-- The paper's finite ordered distinct-tuple sum is exactly the sum over
embeddings into the finite point window. -/
theorem Configuration.factorialStatistic_eq_sum_embeddings (C : Configuration) (k : ℕ)
    (ε : ℝ) (hε : 0 < ε) (f : Row k → ℝ) :
    C.factorialStatistic k ε hε f =
      ∑ e : Fin k ↪ C.tail ε hε, f (fun i => (e i).val) := by
  classical
  unfold Configuration.factorialStatistic
  let S := C.tail ε hε
  let T := (Fintype.piFinset (fun _ : Fin k => S)).filter Function.Injective
  change (∑ z ∈ T, f z) = _
  rw [← Finset.sum_coe_sort T f]
  exact ((embeddingsInFinsetEquiv k S).sum_comp (fun z : T => f z.val)).symm

private def signedTailEquivPoints {ω : Omega} (hω : SignedPointsSimple ω)
    (ε : ℝ) (hε : 0 < ε) :
    (finite_signedLabels_cutoff ω ε hε).toFinset ≃ (rawISDEConfiguration ω).tail ε hε := by
  classical
  let H := (finite_signedLabels_cutoff ω ε hε).toFinset
  let S := (rawISDEConfiguration ω).tail ε hε
  let g : H → S := fun i => ⟨ISDE.huaPickrellSignedPoint ω i.val, by
    change ISDE.huaPickrellSignedPoint ω i.val ∈ (rawISDEConfiguration ω).tail ε hε
    rw [rawISDEConfiguration_tail_eq_image]
    exact Finset.mem_image.mpr ⟨i.val, i.property, rfl⟩⟩
  apply Equiv.ofBijective g
  constructor
  · intro i j hij
    apply Subtype.ext
    apply hω i.val j.val _ (congrArg Subtype.val hij)
    have hi : ε < |ISDE.huaPickrellSignedPoint ω i.val| :=
      (finite_signedLabels_cutoff ω ε hε).mem_toFinset.mp i.property
    intro hz
    simp [hz] at hi
    linarith
  · intro x
    have hx := x.property
    change x.val ∈ (rawISDEConfiguration ω).tail ε hε at hx
    rw [rawISDEConfiguration_tail_eq_image] at hx
    obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hx
    exact ⟨⟨i, hi⟩, Subtype.ext he⟩

theorem rawISDEConfiguration_factorial_eq_label_embeddings {ω : Omega}
    (hω : SignedPointsSimple ω) (k : ℕ) (ε : ℝ) (hε : 0 < ε) (f : Row k → ℝ) :
    (rawISDEConfiguration ω).factorialStatistic k ε hε f =
      ∑ e : Fin k ↪ (finite_signedLabels_cutoff ω ε hε).toFinset,
        f (fun i => ISDE.huaPickrellSignedPoint ω (e i).val) := by
  classical
  rw [Configuration.factorialStatistic_eq_sum_embeddings]
  let E := Equiv.embeddingCongr (Equiv.refl (Fin k)) (signedTailEquivPoints hω ε hε)
  exact (E.sum_comp (fun e => f (fun i => (e i).val))).symm


private def embeddingsIntoFinsetEquiv {A L : Type*} (S : Finset L) :
    (A ↪ S) ≃ {e : A ↪ L // ∀ j, e j ∈ S} where
  toFun e := ⟨e.trans (Function.Embedding.subtype (· ∈ S)), fun j => (e j).property⟩
  invFun e := ⟨fun j => ⟨e.val j, e.property j⟩,
    fun _ _ h => e.val.injective (congrArg Subtype.val h)⟩
  left_inv _ := Function.Embedding.ext fun _ => Subtype.ext rfl
  right_inv _ := Subtype.ext (Function.Embedding.ext fun _ => rfl)

/-- Any test vanishing when one coordinate misses the absolute cutoff
localizes the ISDE factorial sum to finitely many signed labels. -/
theorem isde_factorialStatistic_eq_label_embeddings (ω : Omega) (k : ℕ)
    (ε : ℝ) (hε : 0 < ε) (f : Row k → ℝ≥0∞)
    (hf : ∀ y, (¬ ∀ i, ε < |y i|) → f y = 0) :
    ISDE.huaPickrellFactorialStatistic f ω =
      ∑ e : Fin k ↪ (finite_signedLabels_cutoff ω ε hε).toFinset,
        f (fun i => ISDE.huaPickrellSignedPoint ω (e i).val) := by
  classical
  let H := (finite_signedLabels_cutoff ω ε hε).toFinset
  let T : Set (Fin k ↪ (ℕ ⊕ ℕ)) := {e | ∀ i, e i ∈ H}
  let F : (Fin k ↪ (ℕ ⊕ ℕ)) → ℝ≥0∞ :=
    fun e => f (fun i => ISDE.huaPickrellSignedPoint ω (e i))
  have hH (i : ℕ ⊕ ℕ) : i ∈ H ↔ ε < |ISDE.huaPickrellSignedPoint ω i| :=
    Set.Finite.mem_toFinset _
  have hpun (y : Row k) :
      {y : Row k | ∀ i, y i ∈ ISDE.huaPickrellPointSpace}.indicator f y = f y := by
    change {z : Row k | ∀ i, z i ≠ 0}.indicator f y = f y
    by_cases hy : y ∈ {z : Row k | ∀ i, z i ≠ 0}
    · exact Set.indicator_of_mem hy _
    · rw [Set.indicator_of_notMem hy]
      symm
      apply hf
      intro h
      apply hy
      intro i hz
      have hi := h i
      simp [hz] at hi
      linarith
  have hzero (e : Fin k ↪ (ℕ ⊕ ℕ)) : T.indicator F e = F e := by
    by_cases he : e ∈ T
    · exact Set.indicator_of_mem he _
    · rw [Set.indicator_of_notMem he]
      symm
      apply hf
      intro h
      exact he (fun i => (hH (e i)).mpr (h i))
  calc
    _ = ∑' e : Fin k ↪ (ℕ ⊕ ℕ), F e := by
      unfold ISDE.huaPickrellFactorialStatistic
      simp_rw [hpun]
      rfl
    _ = ∑' e : Fin k ↪ (ℕ ⊕ ℕ), T.indicator F e := tsum_congr fun e => (hzero e).symm
    _ = ∑' e : T, F e.val := (tsum_subtype T F).symm
    _ = ∑' e : Fin k ↪ H, f (fun i => ISDE.huaPickrellSignedPoint ω (e i).val) :=
      ((embeddingsIntoFinsetEquiv H).tsum_eq (fun e : T => F e.val)).symm
    _ = _ := tsum_fintype _

/-- For simple states the paper's ordered real statistic agrees exactly
with ISDE's distinct-label statistic; no factorial factor is introduced. -/
theorem configurationFromISDE_factorialStatistic {ω : Omega} (hω : SignedPointsSimple ω)
    (k : ℕ) (ε : ℝ) (hε : 0 < ε) (f : Row k → ℝ) (hf : ∀ y, 0 ≤ f y)
    (hsupport : ∀ y, (¬ ∀ i, ε < |y i|) → f y = 0) :
    ENNReal.ofReal ((configurationFromISDE ω).factorialStatistic k ε hε f) =
      ISDE.huaPickrellFactorialStatistic (fun y => ENNReal.ofReal (f y)) ω := by
  rw [configurationFromISDE_eq_raw hω, rawISDEConfiguration_factorial_eq_label_embeddings hω,
    ENNReal.ofReal_sum_of_nonneg (fun e he => hf _),
    isde_factorialStatistic_eq_label_embeddings ω k ε hε]
  intro y hy
  simp only [hsupport y hy, ENNReal.ofReal_zero]


/-- Each bounded annular count is one of the generators of the configuration sigma algebra. -/
theorem Configuration.measurable_annularCount {B : Set ℝ} (hB : MeasurableSet B)
    {ε R : ℝ} (hε : 0 < ε) (hBR : B ⊆ {x | ε < |x| ∧ |x| < R}) :
    Measurable (fun C : Configuration => (C.points ∩ B).ncard) := by
  apply measurable_to_countable
  intro C
  change MeasurableSet {D : Configuration | (D.points ∩ B).ncard = (C.points ∩ B).ncard}
  apply MeasurableSpace.measurableSet_generateFrom
  exact ⟨B, hB, ⟨ε, R, hε, hBR⟩, (C.points ∩ B).ncard, rfl⟩

private def absAnnulus (ε R : ℝ) : Set ℝ := {x | ε < |x| ∧ |x| < R}

private theorem measurableSet_absAnnulus (ε R : ℝ) : MeasurableSet (absAnnulus ε R) := by
  have hm : Measurable (fun x : ℝ => |x|) := by fun_prop
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_lt hm measurable_const)

private theorem finite_configuration_window (C : Configuration) {ε : ℝ} (hε : 0 < ε) (R : ℝ) :
    (C.points ∩ absAnnulus ε R).Finite :=
  (C.finite_tail ε hε).subset (fun _x hx => ⟨hx.1, hx.2.1⟩)

/-- The finite point-counting measure in a bounded annulus. -/
private def configurationWindowMeasure (ε R : ℝ) (C : Configuration) : Measure ℝ :=
  Measure.count.restrict (C.points ∩ absAnnulus ε R)

private theorem configurationWindowMeasure_apply (ε R : ℝ) (hε : 0 < ε)
    (C : Configuration) {B : Set ℝ} (hB : MeasurableSet B) :
    configurationWindowMeasure ε R C B = ((C.points ∩ (B ∩ absAnnulus ε R)).ncard : ℝ≥0∞) := by
  have hfin : (C.points ∩ (B ∩ absAnnulus ε R)).Finite :=
    (finite_configuration_window C hε R).subset (fun x hx => ⟨hx.1, hx.2.2⟩)
  unfold configurationWindowMeasure
  rw [Measure.restrict_apply hB]
  have he : B ∩ (C.points ∩ absAnnulus ε R) = C.points ∩ (B ∩ absAnnulus ε R) := by
    ext x
    simp only [Set.mem_inter_iff]
    tauto
  rw [he, Measure.count_apply_finite _ hfin, Set.ncard_eq_toFinset_card _ hfin]

private theorem measurable_configurationWindowMeasure (ε R : ℝ) (hε : 0 < ε) :
    Measurable (configurationWindowMeasure ε R) := by
  apply Measure.measurable_of_measurable_coe
  intro B hB
  have hm := Configuration.measurable_annularCount (hB.inter (measurableSet_absAnnulus ε R))
    hε (Set.inter_subset_right)
  have he : (fun C : Configuration => configurationWindowMeasure ε R C B) =
      (fun C => ((C.points ∩ (B ∩ absAnnulus ε R)).ncard : ℝ≥0∞)) := by
    funext C
    exact configurationWindowMeasure_apply ε R hε C hB
  rw [he]
  exact (measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp hm


private theorem lintegral_configurationWindowMeasure (ε R : ℝ) (hε : 0 < ε)
    (C : Configuration) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x, f x ∂configurationWindowMeasure ε R C) =
      ∑ x ∈ (finite_configuration_window C hε R).toFinset, f x := by
  unfold configurationWindowMeasure
  conv_lhs => rw [← Set.Finite.coe_toFinset (finite_configuration_window C hε R)]
  rw [lintegral_finset]
  simp only [Measure.count_singleton, mul_one]

private def configurationWindowSum (ε R : ℝ) (hε : 0 < ε) (C : Configuration) : ℝ :=
  ∑ x ∈ (finite_configuration_window C hε R).toFinset, x

private theorem configurationWindowSum_eq (ε R : ℝ) (hε : 0 < ε) (C : Configuration) :
    configurationWindowSum ε R hε C =
      (∫⁻ x, ENNReal.ofReal x ∂configurationWindowMeasure ε R C).toReal -
        (∫⁻ x, ENNReal.ofReal (-x) ∂configurationWindowMeasure ε R C).toReal := by
  rw [lintegral_configurationWindowMeasure ε R hε C _,
    lintegral_configurationWindowMeasure ε R hε C _, ENNReal.toReal_sum (fun x hx => ENNReal.ofReal_ne_top),
    ENNReal.toReal_sum (fun x hx => ENNReal.ofReal_ne_top), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases hx0 : 0 ≤ x
  · rw [ENNReal.toReal_ofReal hx0,
      ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr hx0)]
    simp
  · have hx0' : x ≤ 0 := le_of_not_ge hx0
    rw [ENNReal.ofReal_eq_zero.mpr hx0', ENNReal.toReal_ofReal (neg_nonneg.mpr hx0')]
    simp

private theorem measurable_configurationWindowSum (ε R : ℝ) (hε : 0 < ε) :
    Measurable (configurationWindowSum ε R hε) := by
  have hp : Measurable (fun C =>
      (∫⁻ x, ENNReal.ofReal x ∂configurationWindowMeasure ε R C).toReal) :=
    ((Measure.measurable_lintegral (by fun_prop)).comp
      (measurable_configurationWindowMeasure ε R hε)).ennreal_toReal
  have hm : Measurable (fun C =>
      (∫⁻ x, ENNReal.ofReal (-x) ∂configurationWindowMeasure ε R C).toReal) :=
    ((Measure.measurable_lintegral (by fun_prop)).comp
      (measurable_configurationWindowMeasure ε R hε)).ennreal_toReal
  convert hp.sub hm using 1
  funext C
  exact configurationWindowSum_eq ε R hε C


private theorem configurationWindowFinset_eq (C : Configuration) (ε R : ℝ) (hε : 0 < ε) :
    (finite_configuration_window C hε R).toFinset =
      (C.tail ε hε).filter (fun x => |x| < R) := by
  ext x
  simp only [Set.Finite.mem_toFinset, Finset.mem_filter, Configuration.tail,
    absAnnulus, Set.mem_inter_iff, Set.mem_ofPred_eq]
  tauto

private theorem tendsto_configurationWindowSum (C : Configuration) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => configurationWindowSum ε ((N : ℝ) + 1) hε C) atTop
      (𝓝 (∑ x ∈ C.tail ε hε, x)) := by
  obtain ⟨M, hM⟩ := (((C.tail ε hε).finite_toSet).image abs).bddAbove
  obtain ⟨K, hK⟩ := exists_nat_gt M
  have he : ∀ᶠ N : ℕ in atTop,
      configurationWindowSum ε ((N : ℝ) + 1) hε C = ∑ x ∈ C.tail ε hε, x := by
    filter_upwards [eventually_ge_atTop K] with N hN
    unfold configurationWindowSum
    rw [configurationWindowFinset_eq C ε ((N : ℝ) + 1) hε]
    have hfilter : (C.tail ε hε).filter (fun x => |x| < (N : ℝ) + 1) = C.tail ε hε := by
      apply Finset.filter_eq_self.mpr
      intro x hx
      have hxM : |x| ≤ M := hM ⟨x, hx, rfl⟩
      have hKN : (K : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    rw [hfilter]
  exact tendsto_const_nhds.congr' (he.mono fun _ h => h.symm)

/-- Strict absolute point cutoffs are measurable on the full configuration space. -/
theorem Configuration.measurable_sum_tail (ε : ℝ) (hε : 0 < ε) :
    Measurable (fun C : Configuration => ∑ x ∈ C.tail ε hε, x) := by
  apply measurable_of_tendsto_metrizable (fun N : ℕ =>
    measurable_configurationWindowSum ε ((N : ℝ) + 1) hε)
  exact tendsto_pi_nhds.mpr fun C => tendsto_configurationWindowSum C ε hε

theorem Configuration.measurable_cutoffSum (m : ℕ) :
    Measurable (fun C : Configuration => C.cutoffSum m) :=
  Configuration.measurable_sum_tail _ (by positivity)

/-- The literal chosen limit, with zero on divergent configurations, is measurable. -/
theorem Configuration.measurable_principalValue : Measurable Configuration.principalValue := by
  let F : ℕ → Configuration → ℝ := fun m C => C.cutoffSum m
  let S : Set Configuration := {C | ∃ L : ℝ, Tendsto C.cutoffSum atTop (𝓝 L)}
  have hF (m : ℕ) : StronglyMeasurable (F m) := (Configuration.measurable_cutoffSum m).stronglyMeasurable
  have hS : MeasurableSet S := StronglyMeasurable.measurableSet_exists_tendsto hF
  have hL : Measurable (fun C : Configuration => limUnder atTop (fun m => F m C)) :=
    (StronglyMeasurable.limUnder hF).measurable
  have he : Configuration.principalValue = S.indicator
      (fun C : Configuration => limUnder atTop (fun m => F m C)) := by
    funext C
    by_cases hC : C ∈ S
    · obtain ⟨L, hL⟩ := hC
      rw [Set.indicator_of_mem (show C ∈ S from ⟨L, hL⟩),
        Configuration.principalValue_eq_of_tendsto hL, hL.limUnder_eq]
    · rw [Set.indicator_of_notMem hC]
      unfold Configuration.principalValue
      exact dite_eq_right hC
  rw [he]
  exact hL.indicator hS


private theorem count_restrict_finset_apply {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) {B : Set α} (hB : MeasurableSet B) :
    (Measure.count.restrict (S : Set α)) B = ((S.filter (fun x => x ∈ B)).card : ℝ≥0∞) := by
  rw [Measure.restrict_apply hB]
  have he : B ∩ (S : Set α) = ((S.filter (fun x => x ∈ B) : Finset α) : Set α) := by
    ext x
    simp [and_comm]
  rw [he, Measure.count_apply_finset]

private def configurationTupleWindowMeasure (k : ℕ) (ε R : ℝ) (hε : 0 < ε)
    (C : Configuration) : Measure (Row k) :=
  Measure.count.restrict (Fintype.piFinset
    (fun _ : Fin k => (finite_configuration_window C hε R).toFinset) : Set (Row k))

private instance configurationTupleWindowMeasure_finite (k : ℕ) (ε R : ℝ) (hε : 0 < ε)
    (C : Configuration) : IsFiniteMeasure (configurationTupleWindowMeasure k ε R hε C) := by
  constructor
  change (Measure.count.restrict (Fintype.piFinset
    (fun _ : Fin k => (finite_configuration_window C hε R).toFinset) : Set (Row k))) Set.univ < ⊤
  rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Measure.count_apply_finset]
  exact ENNReal.natCast_lt_top _

private theorem configurationTupleWindowMeasure_box (k : ℕ) (ε R : ℝ) (hε : 0 < ε)
    (C : Configuration) (B : Fin k → Set ℝ) (hB : ∀ i, MeasurableSet (B i)) :
    configurationTupleWindowMeasure k ε R hε C (Set.univ.pi B) =
      ∏ i, configurationWindowMeasure ε R C (B i) := by
  let S := (finite_configuration_window C hε R).toFinset
  unfold configurationTupleWindowMeasure
  rw [count_restrict_finset_apply _ (MeasurableSet.univ_pi hB)]
  have he : (Fintype.piFinset (fun _ : Fin k => S)).filter (fun z => z ∈ Set.univ.pi B) =
      Fintype.piFinset (fun i : Fin k => S.filter (fun x => x ∈ B i)) := by
    ext z
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Set.mem_univ_pi]
    exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩
  change (((Fintype.piFinset (fun _ : Fin k => S)).filter (fun z => z ∈ Set.univ.pi B)).card : ℝ≥0∞) = _
  rw [he, Fintype.card_piFinset, Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro i hi
  unfold configurationWindowMeasure
  conv_rhs => rw [← Set.Finite.coe_toFinset (finite_configuration_window C hε R)]
  rw [count_restrict_finset_apply _ (hB i)]

private theorem measurable_configurationTupleWindowMeasure (k : ℕ) (ε R : ℝ) (hε : 0 < ε) :
    Measurable (configurationTupleWindowMeasure k ε R hε) := by
  apply Measurable.measure_of_isPiSystem (generateFrom_pi (α := fun _ : Fin k => ℝ)).symm isPiSystem_pi
  · rintro _ ⟨B, hB, rfl⟩
    have hB' : ∀ i, MeasurableSet (B i) := by simpa only [Set.mem_univ_pi, Set.mem_ofPred_eq] using hB
    simp_rw [configurationTupleWindowMeasure_box k ε R hε _ B hB']
    exact Finset.measurable_fun_prod _ fun i hi =>
      (Measure.measurable_coe (hB' i)).comp (measurable_configurationWindowMeasure ε R hε)
  · have he : (Set.univ : Set (Row k)) = Set.univ.pi (fun _ : Fin k => Set.univ) := by simp
    simp_rw [he, configurationTupleWindowMeasure_box k ε R hε _ _ (fun _ => MeasurableSet.univ)]
    exact Finset.measurable_fun_prod _ fun i hi =>
      (Measure.measurable_coe MeasurableSet.univ).comp (measurable_configurationWindowMeasure ε R hε)


private theorem integral_count_restrict_finset {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (S : Finset α) (f : α → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂(Measure.count.restrict (S : Set α))) = ∑ x ∈ S, f x := by
  obtain ⟨M, hM⟩ := (S.image (fun x => ‖f x‖)).exists_le
  have hi : IntegrableOn f (S : Set α) Measure.count := by
    apply Measure.integrableOn_of_bounded (by simp) hf.aestronglyMeasurable
    apply ae_restrict_of_forall_mem S.measurableSet
    intro x hx
    exact hM _ (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  rw [setIntegral_finset S hi]
  simp [measureReal_def]

private theorem measurableSet_tupleInjective (k : ℕ) :
    MeasurableSet {z : Row k | Function.Injective z} := by
  simp only [Function.Injective, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.iInter
  intro j
  exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).imp
    (MeasurableSet.const _)

private def configurationTupleWindowKernel (k : ℕ) (ε R : ℝ) (hε : 0 < ε) :
    ProbabilityTheory.Kernel Configuration (Row k) :=
  ⟨configurationTupleWindowMeasure k ε R hε, measurable_configurationTupleWindowMeasure k ε R hε⟩

private theorem integral_configurationTupleWindowMeasure (k : ℕ) (ε R : ℝ) (hε : 0 < ε)
    (C : Configuration) (f : Row k → ℝ) (hf : Measurable f) :
    (∫ z, {z : Row k | Function.Injective z}.indicator f z
      ∂configurationTupleWindowMeasure k ε R hε C) =
      ∑ z ∈ (Fintype.piFinset (fun _ : Fin k =>
        (finite_configuration_window C hε R).toFinset)).filter Function.Injective, f z := by
  rw [configurationTupleWindowMeasure, integral_count_restrict_finset _ _
    (hf.indicator (measurableSet_tupleInjective k))]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z hz
  by_cases hi : Function.Injective z <;> simp [Set.indicator, hi]


private theorem Configuration.factorialStatistic_eq_window_integral (C : Configuration)
    (k : ℕ) (ε R : ℝ) (hε : 0 < ε) (f : Row k → ℝ) (hf : Measurable f)
    (hsupport : ∀ z, (¬ ∀ i, ε < |z i| ∧ |z i| < R) → f z = 0) :
    C.factorialStatistic k ε hε f =
      ∫ z, {z : Row k | Function.Injective z}.indicator f z
        ∂configurationTupleWindowMeasure k ε R hε C := by
  rw [integral_configurationTupleWindowMeasure k ε R hε C f hf]
  unfold Configuration.factorialStatistic
  let A := (Fintype.piFinset (fun _ : Fin k => C.tail ε hε)).filter Function.Injective
  let B := (Fintype.piFinset (fun _ : Fin k =>
    (finite_configuration_window C hε R).toFinset)).filter Function.Injective
  change (∑ z ∈ A, f z) = ∑ z ∈ B, f z
  have hAB : B ⊆ A := by
    intro z hz
    obtain ⟨hz, hinj⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, hinj⟩
    have hzi := Fintype.mem_piFinset.mp hz i
    rw [configurationWindowFinset_eq C ε R hε] at hzi
    exact (Finset.mem_filter.mp hzi).1
  symm
  apply Finset.sum_subset hAB
  intro z hzA hzB
  apply hsupport
  intro h
  apply hzB
  refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => ?_, (Finset.mem_filter.mp hzA).2⟩
  rw [configurationWindowFinset_eq C ε R hε]
  exact Finset.mem_filter.mpr
    ⟨Fintype.mem_piFinset.mp (Finset.mem_filter.mp hzA).1 i, (h i).2⟩

/-- Every bounded annular factorial test is globally measurable for the
configuration sigma algebra specified in Definition 1.1. -/
theorem Configuration.measurable_factorialStatistic (k : ℕ) (ε R : ℝ) (hε : 0 < ε)
    (f : Row k → ℝ) (hf : Measurable f)
    (hsupport : ∀ z, (¬ ∀ i, ε < |z i| ∧ |z i| < R) → f z = 0) :
    Measurable (fun C : Configuration => C.factorialStatistic k ε hε f) := by
  let κ := configurationTupleWindowKernel k ε R hε
  have h := ((hf.indicator (measurableSet_tupleInjective k)).stronglyMeasurable.integral_kernel
    (κ := κ)).measurable
  convert h using 1
  funext C
  exact C.factorialStatistic_eq_window_integral k ε R hε f hf hsupport


private def closedTupleAnnulus (k : ℕ) (ε R : ℝ) : Set (Row k) :=
  Set.univ.pi (fun _ : Fin k => {x : ℝ | ε ≤ |x| ∧ |x| ≤ |R|})

private theorem isCompact_closedTupleAnnulus (k : ℕ) (ε R : ℝ) :
    IsCompact (closedTupleAnnulus k ε R) := by
  apply isCompact_univ_pi
  intro i
  have hUpper : IsCompact {x : ℝ | |x| ≤ |R|} := by
    simpa only [Metric.closedBall, Real.dist_eq, sub_zero] using isCompact_closedBall (0 : ℝ) |R|
  have hLower : IsClosed {x : ℝ | ε ≤ |x|} := isClosed_le continuous_const continuous_abs
  exact hUpper.inter_left hLower

private theorem continuousOn_isdeCorrelation_annulus (s : ℝ) (k : ℕ) (ε R : ℝ) (hε : 0 < ε) :
    ContinuousOn (fun z : Row k => ISDE.huaPickrellCorrelation s z) (closedTupleAnnulus k ε R) := by
  intro z hz
  have hz0 (i : Fin k) : z i ≠ 0 := by
    have hi := (Set.mem_univ_pi.mp hz) i
    intro hzi
    simp [hzi] at hi
    linarith
  have hmat : ContinuousAt (fun z : Row k => Matrix.of
      (fun i j : Fin k => ISDE.huaPickrellBesselKernel s (z i) (z j))) z := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    exact (ISDE.continuousAt_huaPickrellBesselKernel s (hz0 i) (hz0 j)).comp
      (f := fun a : Row k => (a i, a j))
      (((continuous_apply i).continuousAt).prodMk ((continuous_apply j).continuousAt))
  exact ((continuous_id.matrix_det).continuousAt.comp hmat).continuousWithinAt

/-- Compact annular support makes every bounded factorial-density test integrable.
This uses continuity of the punctured correlation determinant, not an integer-parameter bound. -/
theorem integrable_isdeCorrelation_test (s : ℝ) (k : ℕ) (ε R : ℝ) (hε : 0 < ε)
    (f : Row k → ℝ) (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (hbound : ∃ M : ℝ, ∀ z, f z ≤ M)
    (hsupport : ∀ z, (¬ ∀ i, ε < |z i| ∧ |z i| < R) → f z = 0) :
    Integrable (fun z => f z * ISDE.huaPickrellCorrelation s z) := by
  obtain ⟨M, hM⟩ := hbound
  let K := closedTupleAnnulus k ε R
  have hK : IsCompact K := isCompact_closedTupleAnnulus k ε R
  have hCorr : IntegrableOn (fun z : Row k => ISDE.huaPickrellCorrelation s z) K volume :=
    ContinuousOn.integrableOn_compact hK (continuousOn_isdeCorrelation_annulus s k ε R hε)
  have hprod : IntegrableOn (fun z => f z * ISDE.huaPickrellCorrelation s z) K volume :=
    hCorr.bdd_mul hf.aestronglyMeasurable.restrict
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hf0 z)]
        exact (hM z).trans (le_abs_self M))
  have he : (fun z => f z * ISDE.huaPickrellCorrelation s z) =
      K.indicator (fun z => f z * ISDE.huaPickrellCorrelation s z) := by
    funext z
    by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz]
    · rw [Set.indicator_of_notMem hz]
      rw [hsupport z, zero_mul]
      intro h
      exact hz (Set.mem_univ_pi.mpr fun i =>
        ⟨(h i).1.le, (h i).2.le.trans (le_abs_self R)⟩)
  rw [he]
  exact (integrable_indicator_iff hK.measurableSet).mpr hprod


/-- The configuration-valued realization of a signed augmented probability law. -/
def configurationLawFromISDE (μ : ProbabilityMeasure Omega) : ProbabilityMeasure Configuration :=
  μ.map configurationFromISDE

/-- A signed ISDE determinantal probability law induces exactly the
bounded annular factorial identities required in Definition 1.1. -/
theorem configurationLawFromISDE_isPointLaw (s : ℝ) (μ : ProbabilityMeasure Omega)
    (hμ : ISDE.IsHuaPickrellDeterminantal s μ.toMeasure) :
    IsHuaPickrellPointLaw s (configurationLawFromISDE μ) := by
  intro k ε R hε f hk hf hf0 hbound hsupport
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  let stat : Configuration → ℝ := fun C => C.factorialStatistic (n + 1) ε hε f
  let g : Row (n + 1) → ℝ := fun z => f z * ISDE.huaPickrellCorrelation s z
  let U : Set (Row (n + 1)) := {z | ∀ i, z i ∈ ISDE.huaPickrellPointSpace}
  have hU : MeasurableSet U := by
    change MeasurableSet {z : Row (n + 1) | ∀ i, z i ≠ 0}
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i =>
      (measurableSet_eq_fun (measurable_pi_apply i) measurable_const).compl
  have hsupportε : ∀ z, (¬ ∀ i, ε < |z i|) → f z = 0 :=
    fun z hz => hsupport z (fun h => hz (fun i => (h i).1))
  have hfU : ∀ z, z ∉ U → f z = 0 := by
    intro z hz
    apply hsupportε z
    intro h
    apply hz
    intro i hi
    have hzi := h i
    simp [hi] at hzi
    linarith
  have hstat : Measurable stat :=
    Configuration.measurable_factorialStatistic (n + 1) ε R hε f hf hsupport
  have hstat0 (C : Configuration) : 0 ≤ stat C :=
    Finset.sum_nonneg (fun z hz => hf0 z)
  have hg : Integrable g := integrable_isdeCorrelation_test s (n + 1) ε R hε f hf hf0 hbound hsupport
  have hLin : (∫⁻ C, ENNReal.ofReal (stat C) ∂(configurationLawFromISDE μ : Measure Configuration)) =
      ∫⁻ z, ENNReal.ofReal (g z) := by
    rw [configurationLawFromISDE, ProbabilityMeasure.toMeasure_map,
      lintegral_map hstat.ennreal_ofReal measurable_configurationFromISDE]
    calc
      _ = ∫⁻ ω, ISDE.huaPickrellFactorialStatistic (fun z => ENNReal.ofReal (f z)) ω ∂μ.toMeasure := by
        apply lintegral_congr_ae
        filter_upwards [hμ.ae_signedPoint_simple] with ω hω
        exact configurationFromISDE_factorialStatistic hω (n + 1) ε hε f hf0 hsupportε
      _ = ∫⁻ z, ENNReal.ofReal (f z) * ENNReal.ofReal (ISDE.huaPickrellCorrelation s z)
          ∂(volume.restrict U) := (hμ n).2 _ hf.ennreal_ofReal
      _ = ∫⁻ z, ENNReal.ofReal (g z) := by
        rw [← lintegral_indicator hU]
        apply lintegral_congr_ae
        exact Eventually.of_forall fun z => by
          by_cases hz : z ∈ U
          · rw [Set.indicator_of_mem hz]
            exact (ENNReal.ofReal_mul (hf0 z)).symm
          · rw [Set.indicator_of_notMem hz]
            simp [g, hfU z hz]
  have hstatInt : Integrable stat (configurationLawFromISDE μ : Measure Configuration) := by
    refine ⟨hstat.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hstat0)).mpr ?_⟩
    rw [hLin]
    exact hg.lintegral_lt_top
  have hg0 : 0 ≤ᵐ[volume] g := by
    have hc := (ae_restrict_iff' hU).mp (hμ n).1
    filter_upwards [hc] with z hz
    by_cases hzU : z ∈ U
    · exact mul_nonneg (hf0 z) (hz hzU)
    · simp [g, hfU z hzU]
  have hCorrEq : (fun z : Row (n + 1) => f z *
      (Matrix.of (fun i j => huaPickrellKernel s (z i) (z j))).det) = g := by
    funext z
    simp only [g, ISDE.huaPickrellCorrelation, huaPickrellKernel_eq_isde]
    rfl
  refine ⟨hstatInt, ?_, ?_⟩
  · rw [hCorrEq]
    exact hg
  · rw [hCorrEq]
    change (∫ C, stat C ∂(configurationLawFromISDE μ : Measure Configuration)) = ∫ z, g z
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hstat0) hstatInt.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae hg0 hg.aestronglyMeasurable, hLin]



/- The following three finite combinatorial lemmas are ported verbatim from the
bundled `ISDE.HuaPickrellLaplaceFunctional`. They apply to a finite point set
rather than signed labels; no analytical assertion is imported by this port. 
-/
private theorem finset_map_univ_eq_iff {α : Type*} {k : ℕ}
    (e : Fin k ↪ α) (t : Finset α) :
    Finset.univ.map e = t ↔ ∀ x, (∃ i, e i = x) ↔ x ∈ t := by
  rw [Finset.ext_iff]
  simp only [Finset.mem_map, Finset.mem_univ, true_and]

private def embeddingsWithImageEquiv {α : Type*} {k : ℕ} (t : Finset α) :
    {e : Fin k ↪ α // Finset.univ.map e = t} ≃ (Fin k ≃ t) where
  toFun e := Equiv.ofBijective
    (fun i => ⟨e.val i, (finset_map_univ_eq_iff e.val t).mp e.property _ |>.mp ⟨i, rfl⟩⟩)
    ⟨fun _ _ h => e.val.injective (congrArg Subtype.val h), fun x => by
      obtain ⟨i, hi⟩ := (finset_map_univ_eq_iff e.val t).mp e.property x.val |>.mpr x.property
      exact ⟨i, Subtype.ext hi⟩⟩
  invFun E := ⟨⟨fun i => (E i).val, fun _ _ h => E.injective (Subtype.ext h)⟩, by
    apply (finset_map_univ_eq_iff _ t).mpr
    intro x
    constructor
    · rintro ⟨i, rfl⟩
      exact (E i).property
    · intro hx
      exact ⟨E.symm ⟨x, hx⟩, congrArg Subtype.val (E.apply_symm_apply ⟨x, hx⟩)⟩⟩
  left_inv e := Subtype.ext (Embedding.ext fun _ => rfl)
  right_inv E := Equiv.ext fun _ => rfl

private theorem card_embeddingsWithImage {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}
    (t : Finset α) (ht : t.card = k) :
    ((Finset.univ : Finset (Fin k ↪ α)).filter
      (fun e => Finset.univ.map e = t)).card = k.factorial := by
  classical
  let A := (Finset.univ : Finset (Fin k ↪ α)).filter (fun e => Finset.univ.map e = t)
  let E : A ≃ {e : Fin k ↪ α // Finset.univ.map e = t} :=
    Equiv.subtypeEquivRight (fun e => by simp [A])
  let e₀ : t ≃ Fin k := Fintype.equivFinOfCardEq ((Fintype.card_coe t).trans ht)
  calc
    _ = Fintype.card A := (Fintype.card_coe A).symm
    _ = Fintype.card (Equiv.Perm (Fin k)) := Fintype.card_congr
      ((E.trans (embeddingsWithImageEquiv t)).trans (Equiv.equivCongr (Equiv.refl _) e₀))
    _ = _ := by simp [Fintype.card_perm]

theorem sum_embedding_product {α S : Type*} [Fintype α] [CommSemiring S] {k : ℕ} (g : α → S) :
    (∑ e : Fin k ↪ α, ∏ i, g (e i)) =
      (k.factorial : S) *
        ∑ t ∈ (Finset.univ : Finset α).powersetCard k, ∏ i ∈ t, g i := by
  classical
  let image (e : Fin k ↪ α) := (Finset.univ : Finset (Fin k)).map e
  have hMaps : ∀ e ∈ (Finset.univ : Finset (Fin k ↪ α)),
      image e ∈ (Finset.univ : Finset α).powersetCard k := by
    intro e _
    simp [image, Finset.mem_powersetCard]
  rw [← Finset.sum_fiberwise_of_maps_to hMaps, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  have hprod (e : Fin k ↪ α) (he : e ∈ Finset.univ.filter (fun e => image e = t)) :
      (∏ i, g (e i)) = ∏ i ∈ t, g i := by
    rw [← Finset.prod_map]
    change (∏ i ∈ image e, g i) = _
    rw [(Finset.mem_filter.mp he).2]
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, nsmul_eq_mul,
    card_embeddingsWithImage t (Finset.mem_powersetCard.mp ht).2]


/-- A finite marked product on the paper's strict point cutoff. -/
def Configuration.markedProduct (C : Configuration) (ε : ℝ) (hε : 0 < ε)
    (q : ℝ → ℝ) : ℝ≥0∞ :=
  ∏ x ∈ C.tail ε hε, (1 + ENNReal.ofReal (q x))

private theorem ofReal_factorial_product (C : Configuration) (k : ℕ) (ε : ℝ) (hε : 0 < ε)
    (q : ℝ → ℝ) (hq : ∀ x, 0 ≤ q x) :
    ENNReal.ofReal (C.factorialStatistic k ε hε (fun z => ∏ i, q (z i))) =
      ∑ e : Fin k ↪ C.tail ε hε, ∏ i, ENNReal.ofReal (q (e i).val) := by
  rw [C.factorialStatistic_eq_sum_embeddings]
  rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => Finset.prod_nonneg (fun i _ => hq _))]
  apply Finset.sum_congr rfl
  intro e _
  exact ENNReal.ofReal_prod_of_nonneg (fun i _ => hq _)

/-- Ordered distinct tuples give the marked-product expansion with exactly 1/k!. -/
theorem Configuration.markedProduct_eq_tsum_factorial (C : Configuration)
    (ε : ℝ) (hε : 0 < ε) (q : ℝ → ℝ) (hq : ∀ x, 0 ≤ q x) :
    C.markedProduct ε hε q = ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal (C.factorialStatistic k ε hε (fun z => ∏ i, q (z i))) := by
  let A := C.tail ε hε
  let g : A → ℝ≥0∞ := fun i => ENNReal.ofReal (q i.val)
  let T : Finset A := Finset.univ
  have ht (k : ℕ) :
      (k.factorial : ℝ≥0∞)⁻¹ *
        ENNReal.ofReal (C.factorialStatistic k ε hε (fun z => ∏ i, q (z i))) =
        ∑ S ∈ T.powersetCard k, ∏ i ∈ S, g i := by
    rw [ofReal_factorial_product C k ε hε q hq]
    change (k.factorial : ℝ≥0∞)⁻¹ * (∑ e : Fin k ↪ A, ∏ i, g (e i)) = _
    rw [sum_embedding_product, ← mul_assoc,
      ENNReal.inv_mul_cancel (by exact_mod_cast Nat.factorial_ne_zero k) (by simp), one_mul]
  have hp : C.markedProduct ε hε q = ∏ i ∈ T, (1 + g i) := by
    exact (Finset.prod_attach A (fun i => 1 + ENNReal.ofReal (q i))).symm
  rw [hp, Finset.prod_one_add, Finset.powerset_card_biUnion,
    Finset.sum_biUnion (T.pairwise_disjoint_powersetCard.set_pairwise _)]
  simp_rw [ht]
  symm
  apply tsum_eq_sum
  intro k hk
  have hk' : T.card < k := by simpa using Nat.le_of_not_lt (mt Finset.mem_range.mpr hk)
  rw [Finset.powersetCard_eq_empty.mpr hk', Finset.sum_empty]

theorem measurable_productTest {q : ℝ → ℝ} (hq : Measurable q) (k : ℕ) :
    Measurable (fun z : Row k => ∏ i, q (z i)) :=
  Finset.measurable_fun_prod _ fun i _ => hq.comp (measurable_pi_apply i)

theorem support_productTest {q : ℝ → ℝ} {ε R : ℝ}
    (hqs : ∀ x, (¬ (ε < |x| ∧ |x| < R)) → q x = 0) (k : ℕ) :
    ∀ z : Row k, (¬ ∀ i, ε < |z i| ∧ |z i| < R) → (∏ i, q (z i)) = 0 := by
  intro z hz
  obtain ⟨i, hi⟩ := not_forall.mp hz
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hqs _ hi)

private theorem measurable_markedProduct (ε R : ℝ) (hε : 0 < ε) (q : ℝ → ℝ)
    (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (hqs : ∀ x, (¬ (ε < |x| ∧ |x| < R)) → q x = 0) :
    Measurable (fun C : Configuration => C.markedProduct ε hε q) := by
  simp_rw [Configuration.markedProduct_eq_tsum_factorial _ ε hε q hq0]
  exact Measurable.tsum fun k => measurable_const.mul
    (Configuration.measurable_factorialStatistic k ε R hε _ (measurable_productTest hq k)
      (support_productTest hqs k)).ennreal_ofReal

/-- Exact bounded annular factorial identities determine every finite marked-product expectation. -/
theorem IsHuaPickrellPointLaw.lintegral_markedProduct_eq {s : ℝ}
    {μ ν : ProbabilityMeasure Configuration} (hμ : IsHuaPickrellPointLaw s μ)
    (hν : IsHuaPickrellPointLaw s ν) (ε R : ℝ) (hε : 0 < ε)
    (q : ℝ → ℝ) (hq : Measurable q) (hq0 : ∀ x, 0 ≤ q x)
    (hbound : ∃ M : ℝ, ∀ x, q x ≤ M)
    (hqs : ∀ x, (¬ (ε < |x| ∧ |x| < R)) → q x = 0) :
    (∫⁻ C, C.markedProduct ε hε q ∂μ.toMeasure) =
      ∫⁻ C, C.markedProduct ε hε q ∂ν.toMeasure := by
  obtain ⟨M, hM⟩ := hbound
  have hm (k : ℕ) : Measurable (fun C : Configuration =>
      ENNReal.ofReal (C.factorialStatistic k ε hε (fun z => ∏ i, q (z i)))) :=
    (Configuration.measurable_factorialStatistic k ε R hε _ (measurable_productTest hq k)
      (support_productTest hqs k)).ennreal_ofReal
  have he (k : ℕ) :
      (∫⁻ C, ENNReal.ofReal (C.factorialStatistic k ε hε (fun z => ∏ i, q (z i))) ∂μ.toMeasure) =
        ∫⁻ C, ENNReal.ofReal (C.factorialStatistic k ε hε (fun z => ∏ i, q (z i))) ∂ν.toMeasure := by
    cases k with
    | zero => simp [Configuration.factorialStatistic]
    | succ k =>
      have hf0 (z : Row (k + 1)) : 0 ≤ ∏ i, q (z i) := Finset.prod_nonneg fun i _ => hq0 _
      have hfM : ∃ B : ℝ, ∀ z : Row (k + 1), (∏ i, q (z i)) ≤ B := by
        refine ⟨(max M 0) ^ (k + 1), fun z => ?_⟩
        calc
          _ ≤ ∏ _ : Fin (k + 1), max M 0 := Finset.prod_le_prod₀
            (fun i _ => hq0 _) (fun i _ => (hM _).trans (le_max_left _ _))
          _ = _ := by simp
      obtain ⟨hμInt, _, hμEq⟩ := hμ (k + 1) ε R hε _ (by omega)
        (measurable_productTest hq _) hf0 hfM (support_productTest hqs _)
      obtain ⟨hνInt, _, hνEq⟩ := hν (k + 1) ε R hε _ (by omega)
        (measurable_productTest hq _) hf0 hfM (support_productTest hqs _)
      have hn (C : Configuration) : 0 ≤ C.factorialStatistic (k + 1) ε hε (fun z => ∏ i, q (z i)) :=
        Finset.sum_nonneg fun z _ => hf0 z
      rw [← ofReal_integral_eq_lintegral_ofReal hμInt (Eventually.of_forall hn),
        ← ofReal_integral_eq_lintegral_ofReal hνInt (Eventually.of_forall hn), hμEq, hνEq]
  have hm' (k : ℕ) : Measurable (fun C : Configuration =>
      (k.factorial : ℝ≥0∞)⁻¹ * ENNReal.ofReal
        (C.factorialStatistic k ε hε (fun z => ∏ i, q (z i)))) := measurable_const.mul (hm k)
  simp_rw [Configuration.markedProduct_eq_tsum_factorial _ ε hε q hq0]
  rw [lintegral_tsum (fun k => (hm' k).aemeasurable),
    lintegral_tsum (fun k => (hm' k).aemeasurable)]
  apply tsum_congr
  intro k
  rw [lintegral_const_mul _ (hm k), lintegral_const_mul _ (hm k), he]

/-- The real local statistic used to encode finite vectors of counts. -/
def Configuration.pointTestSum (C : Configuration) (ε : ℝ) (hε : 0 < ε) (f : ℝ → ℝ) : ℝ :=
  ∑ x ∈ C.tail ε hε, f x

private theorem markedProduct_exp (C : Configuration) (ε : ℝ) (hε : 0 < ε)
    (f : ℝ → ℝ) (hf0 : ∀ x, 0 ≤ f x) {t : ℝ} (ht : 0 ≤ t) :
    C.markedProduct ε hε (fun x => Real.exp (t * f x) - 1) =
      ENNReal.ofReal (Real.exp (t * C.pointTestSum ε hε f)) := by
  have hpoint (x : ℝ) : (1 : ℝ≥0∞) + ENNReal.ofReal (Real.exp (t * f x) - 1) =
      ENNReal.ofReal (Real.exp (t * f x)) := by
    have hx : 0 ≤ Real.exp (t * f x) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht (hf0 x)))
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hx, add_sub_cancel]
  simp_rw [Configuration.markedProduct, hpoint, Configuration.pointTestSum, Finset.mul_sum, Real.exp_sum]
  exact (ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)).symm

/-- Equal point laws have equal positive exponential moments for every
bounded nonnegative annular point statistic, initially in ENNReal. -/
theorem IsHuaPickrellPointLaw.lintegral_pointTestSum_exp_eq {s : ℝ}
    {μ ν : ProbabilityMeasure Configuration} (hμ : IsHuaPickrellPointLaw s μ)
    (hν : IsHuaPickrellPointLaw s ν) (ε R : ℝ) (hε : 0 < ε)
    (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hbound : ∃ M : ℝ, ∀ x, f x ≤ M)
    (hfs : ∀ x, (¬ (ε < |x| ∧ |x| < R)) → f x = 0)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ C, ENNReal.ofReal (Real.exp (t * C.pointTestSum ε hε f)) ∂μ.toMeasure) =
      ∫⁻ C, ENNReal.ofReal (Real.exp (t * C.pointTestSum ε hε f)) ∂ν.toMeasure := by
  simp_rw [← markedProduct_exp _ ε hε f hf0 ht]
  apply hμ.lintegral_markedProduct_eq hν ε R hε
    (fun x => Real.exp (t * f x) - 1)
    ((Real.continuous_exp.measurable.comp (hf.const_mul t)).sub measurable_const)
    (fun x => sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ht (hf0 x))))
  · obtain ⟨M, hM⟩ := hbound
    exact ⟨Real.exp (t * M) - 1, fun x => sub_le_sub_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hM x) ht)) _⟩
  · intro x hx
    simp [hfs x hx]

private def embeddingFinOneEquiv (S : Finset ℝ) : (Fin 1 ↪ S) ≃ S where
  toFun e := e 0
  invFun x := ⟨fun _ => x, fun i j _ => Subsingleton.elim i j⟩
  left_inv e := Function.Embedding.ext fun i => congrArg e (Subsingleton.elim 0 i)
  right_inv _ := rfl

theorem pointTestSum_eq_factorial (C : Configuration) (ε : ℝ) (hε : 0 < ε) (f : ℝ → ℝ) :
    C.pointTestSum ε hε f = C.factorialStatistic 1 ε hε (fun z => f (z 0)) := by
  rw [C.factorialStatistic_eq_sum_embeddings]
  exact (Finset.sum_attach (C.tail ε hε) f).symm.trans
    ((embeddingFinOneEquiv (C.tail ε hε)).sum_comp (fun x => f x.val)).symm

theorem measurable_pointTestSum (ε R : ℝ) (hε : 0 < ε) (f : ℝ → ℝ)
    (hf : Measurable f)
    (hfs : ∀ x, (¬ (ε < |x| ∧ |x| < R)) → f x = 0) :
    Measurable (fun C : Configuration => C.pointTestSum ε hε f) := by
  simp_rw [pointTestSum_eq_factorial]
  apply Configuration.measurable_factorialStatistic 1 ε R hε _ (hf.comp (measurable_pi_apply 0))
  intro z hz
  apply hfs
  simpa only [Fin.forall_fin_one] using hz

private theorem configurationFromISDE_pointTestSum {ω : Omega} (hω : SignedPointsSimple ω)
    (ε R : ℝ) (hε : 0 < ε) (f : ℝ → ℝ)
    (hfs : ∀ x, (¬ (ε < |x| ∧ |x| < R)) → f x = 0)
    {K : Set ℝ} (hK : IsCompact K) (hpunct : K ⊆ ISDE.huaPickrellPointSpace)
    (hsub : {x | ε < |x| ∧ |x| < R} ⊆ K) :
    (configurationFromISDE ω).pointTestSum ε hε f =
      ISDE.huaPickrellPointTestSum hK hpunct f ω := by
  rw [configurationFromISDE_eq_raw hω]
  unfold Configuration.pointTestSum
  rw [rawISDEConfiguration_tail_eq_image]
  let H := (finite_signedLabels_cutoff ω ε hε).toFinset
  have hinj : Set.InjOn (ISDE.huaPickrellSignedPoint ω) H := by
    intro i hi j hj he
    apply hω i j _ he
    have hi' := (finite_signedLabels_cutoff ω ε hε).mem_toFinset.mp hi
    intro hz
    simp [hz] at hi'
    linarith
  rw [Finset.sum_image hinj]
  have hleft : (∑ i ∈ H, f (ISDE.huaPickrellSignedPoint ω i)) =
      ∑' i : ℕ ⊕ ℕ, f (ISDE.huaPickrellSignedPoint ω i) := by
    symm
    apply tsum_eq_sum
    intro i hi
    apply hfs
    intro hx
    exact hi ((finite_signedLabels_cutoff ω ε hε).mem_toFinset.mpr hx.1)
  rw [hleft]
  unfold ISDE.huaPickrellPointTestSum
  apply tsum_eq_sum
  intro i hi
  apply hfs
  intro hx
  exact hi ((ISDE.mem_huaPickrellActiveLabels hK hpunct ω i).mpr (hsub hx))

/-- The source local exponential-moment estimate transfers to the exact
configuration point statistic. -/
theorem configurationLawFromISDE_exists_pos_lintegral_exp_lt_top {s : ℝ}
    (μ : ProbabilityMeasure Omega) (hμ : ISDE.IsHuaPickrellDeterminantal s μ.toMeasure)
    (ε R : ℝ) (hε : 0 < ε) (f : ℝ → ℝ) (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hbound : ∃ M : ℝ, ∀ x, f x ≤ M)
    (hfs : ∀ x, (¬ (ε < |x| ∧ |x| < R)) → f x = 0) :
    ∃ δ > 0, ∀ t : ℝ, 0 ≤ t → t < δ →
      (∫⁻ C, ENNReal.ofReal (Real.exp (t * C.pointTestSum ε hε f))
        ∂(configurationLawFromISDE μ).toMeasure) < ∞ := by
  let K : Set ℝ := {x | ε ≤ |x| ∧ |x| ≤ |R|}
  have hK : IsCompact K := by
    have hu : IsCompact {x : ℝ | |x| ≤ |R|} := by
      simpa only [Metric.closedBall, Real.dist_eq, sub_zero] using isCompact_closedBall (0 : ℝ) |R|
    exact hu.inter_left (isClosed_le continuous_const continuous_abs)
  have hpunct : K ⊆ ISDE.huaPickrellPointSpace := by
    intro x hx he
    change ε ≤ |x| ∧ |x| ≤ |R| at hx
    rw [he, abs_zero] at hx
    linarith
  have hsub : {x | ε < |x| ∧ |x| < R} ⊆ K := fun x hx =>
    ⟨hx.1.le, hx.2.le.trans (le_abs_self R)⟩
  have hfK : ∀ x ∉ K, f x = 0 := fun x hx => hfs x (fun h => hx (hsub h))
  obtain ⟨M, hM⟩ := hbound
  obtain ⟨δ, hδ, hfin⟩ := hμ.exists_pos_lintegral_pointTestSum_exp_lt_top hK hpunct hf hf0 hfK M hM
  refine ⟨δ, hδ, fun t ht htδ => ?_⟩
  have hExp : Measurable (fun C : Configuration =>
      ENNReal.ofReal (Real.exp (t * C.pointTestSum ε hε f))) :=
    (Real.continuous_exp.measurable.comp
      ((measurable_pointTestSum ε R hε f hf hfs).const_mul t)).ennreal_ofReal
  rw [configurationLawFromISDE, ProbabilityMeasure.toMeasure_map,
    lintegral_map hExp measurable_configurationFromISDE]
  have he : (fun ω => ENNReal.ofReal (Real.exp (t *
      (configurationFromISDE ω).pointTestSum ε hε f))) =ᵐ[μ.toMeasure]
      (fun ω => ENNReal.ofReal (Real.exp (t * ISDE.huaPickrellPointTestSum hK hpunct f ω))) := by
    filter_upwards [hμ.ae_signedPoint_simple] with ω hω
    rw [configurationFromISDE_pointTestSum hω ε R hε f hfs hK hpunct hsub]
  rw [lintegral_congr_ae he]
  exact hfin t ht htδ

/-- The exact law of every bounded nonnegative annular linear statistic is
fixed by the factorial specification, using the source exponential bound. -/
theorem configurationLawFromISDE_pointTestSum_map_eq {s : ℝ}
    (μ : ProbabilityMeasure Omega) (hμ : ISDE.IsHuaPickrellDeterminantal s μ.toMeasure)
    (ν : ProbabilityMeasure Configuration) (hν : IsHuaPickrellPointLaw s ν)
    (ε R : ℝ) (hε : 0 < ε) (f : ℝ → ℝ) (hf : Measurable f)
    (hf0 : ∀ x, 0 ≤ f x) (hbound : ∃ M : ℝ, ∀ x, f x ≤ M)
    (hfs : ∀ x, (¬ (ε < |x| ∧ |x| < R)) → f x = 0) :
    (configurationLawFromISDE μ).toMeasure.map (fun C => C.pointTestSum ε hε f) =
      ν.toMeasure.map (fun C => C.pointTestSum ε hε f) := by
  let Y : Configuration → ℝ := fun C => C.pointTestSum ε hε f
  have hY : Measurable Y := measurable_pointTestSum ε R hε f hf hfs
  have hY0 (C : Configuration) : 0 ≤ Y C := Finset.sum_nonneg fun x _ => hf0 x
  have hpoint := configurationLawFromISDE_isPointLaw s μ hμ
  obtain ⟨δ, hδ, hfin⟩ := configurationLawFromISDE_exists_pos_lintegral_exp_lt_top
    μ hμ ε R hε f hf hf0 hbound hfs
  have hEq (t : ℝ) (ht : 0 ≤ t) :
      (∫⁻ C, ENNReal.ofReal (Real.exp (t * Y C)) ∂(configurationLawFromISDE μ).toMeasure) =
        ∫⁻ C, ENNReal.ofReal (Real.exp (t * Y C)) ∂ν.toMeasure :=
    hpoint.lintegral_pointTestSum_exp_eq hν ε R hε f hf hf0 hbound hfs ht
  have hneg (m : ProbabilityMeasure Configuration) {t : ℝ} (ht : t ≤ 0) :
      Integrable (fun C => Real.exp (t * Y C)) m.toMeasure :=
    (integrable_const (1 : ℝ)).mono_nonneg
      (Real.continuous_exp.measurable.comp (hY.const_mul t)).aestronglyMeasurable
      (Eventually.of_forall fun C => (Real.exp_pos _).le)
      (Eventually.of_forall fun C => Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg ht (hY0 C)))
  have hpos (t : ℝ) (ht : 0 ≤ t) (htδ : t < δ) :
      Integrable (fun C => Real.exp (t * Y C)) (configurationLawFromISDE μ).toMeasure ∧
        Integrable (fun C => Real.exp (t * Y C)) ν.toMeasure := by
    have hm : AEStronglyMeasurable (fun C => Real.exp (t * Y C))
        (configurationLawFromISDE μ).toMeasure :=
      (Real.continuous_exp.measurable.comp (hY.const_mul t)).aestronglyMeasurable
    have hn : AEStronglyMeasurable (fun C => Real.exp (t * Y C)) ν.toMeasure :=
      (Real.continuous_exp.measurable.comp (hY.const_mul t)).aestronglyMeasurable
    exact ⟨⟨hm, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun C => (Real.exp_pos _).le)).mpr (hfin t ht htδ)⟩,
      ⟨hn, (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun C => (Real.exp_pos _).le)).mpr ((hEq t ht) ▸ hfin t ht htδ)⟩⟩
  apply ISDE.map_eq_of_mgf_eq_on_positive_interval hY.aemeasurable hY.aemeasurable hδ
  · intro t ht
    rcases le_or_gt t 0 with h | h
    · exact hneg _ h
    · exact (hpos t h.le ht.2).1
  · intro t ht
    rcases le_or_gt t 0 with h | h
    · exact hneg _ h
    · exact (hpos t h.le ht.2).2
  · intro t ht
    have hp := hpos t ht.1.le ht.2
    have he := hEq t ht.1.le
    rw [← ofReal_integral_eq_lintegral_ofReal hp.1
      (Eventually.of_forall fun C => (Real.exp_pos _).le),
      ← ofReal_integral_eq_lintegral_ofReal hp.2
      (Eventually.of_forall fun C => (Real.exp_pos _).le)] at he
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun C => (Real.exp_pos _).le)
      (integral_nonneg fun C => (Real.exp_pos _).le)).mp he

private theorem finite_configuration_annular_inter (C : Configuration) {B : Set ℝ}
    {ε R : ℝ} (hε : 0 < ε) (hB : B ⊆ {x | ε < |x| ∧ |x| < R}) :
    (C.points ∩ B).Finite :=
  (C.finite_tail ε hε).subset fun _x hx => ⟨hx.1, (hB hx.2).1⟩

private theorem sum_tail_indicator (C : Configuration) {B : Set ℝ} {ε R : ℝ}
    (hε : 0 < ε) (hB : B ⊆ {x | ε < |x| ∧ |x| < R}) (w : ℝ) :
    (∑ x ∈ C.tail ε hε, B.indicator (fun _ => w) x) = w * (C.points ∩ B).ncard := by
  have he : (C.tail ε hε).filter (· ∈ B) = (finite_configuration_annular_inter C hε hB).toFinset := by
    ext x
    simp only [Finset.mem_filter, Configuration.tail, Set.Finite.mem_toFinset,
      Set.mem_ofPred_eq, Set.mem_inter_iff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, (hB h.2).1⟩, h.2⟩⟩
  simp only [Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [he, ← Set.ncard_eq_toFinset_card (C.points ∩ B)
    (finite_configuration_annular_inter C hε hB)]
  exact mul_comm _ _

/-- Every joint distribution of counts in finitely many bounded annular
Borel windows is fixed by the exact point-law specification. -/
theorem configurationLawFromISDE_countVec_map_eq {s : ℝ}
    (μ : ProbabilityMeasure Omega) (hμ : ISDE.IsHuaPickrellDeterminantal s μ.toMeasure)
    (ν : ProbabilityMeasure Configuration) (hν : IsHuaPickrellPointLaw s ν)
    {ι : Type*} [Fintype ι] (B : ι → Set ℝ) (hB : ∀ i, MeasurableSet (B i))
    (ε R : ℝ) (hε : 0 < ε) (hsub : ∀ i, B i ⊆ {x | ε < |x| ∧ |x| < R}) :
    (configurationLawFromISDE μ).toMeasure.map (fun C i => (C.points ∩ B i).ncard) =
      ν.toMeasure.map (fun C i => (C.points ∩ B i).ncard) := by
  obtain ⟨w, hw, henc⟩ := ISDE.exists_pos_natWeightedSum_map_injective_fintype ι
  let count : Configuration → ι → ℕ := fun C i => (C.points ∩ B i).ncard
  have hcount : Measurable count := Measurable.of_eval fun i =>
    Configuration.measurable_annularCount (hB i) hε (hsub i)
  let f : ℝ → ℝ := fun x => ∑ i, (B i).indicator (fun _ => w i) x
  have hf : Measurable f := Finset.measurable_fun_sum _ fun i _ =>
    measurable_const.indicator (hB i)
  have hf0 (x : ℝ) : 0 ≤ f x := Finset.sum_nonneg fun i _ =>
    Set.indicator_nonneg (fun _ _ => (hw i).le) x
  have hfbound : ∃ M : ℝ, ∀ x, f x ≤ M :=
    ⟨∑ i, w i, fun x => Finset.sum_le_sum fun i _ =>
      Set.indicator_le_self' (fun _ _ => (hw i).le) x⟩
  have hfs (x : ℝ) (hx : ¬ (ε < |x| ∧ |x| < R)) : f x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact Set.indicator_of_notMem (fun h => hx (hsub i h)) _
  let enc : (ι → ℕ) → ℝ := fun m => ∑ i, w i * (m i : ℝ)
  have hy : (fun C => C.pointTestSum ε hε f) = enc ∘ count := by
    funext C
    unfold Configuration.pointTestSum f
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => sum_tail_indicator C hε (hsub i) (w i)
  have he := configurationLawFromISDE_pointTestSum_map_eq μ hμ ν hν ε R hε f hf hf0 hfbound hfs
  rw [hy, ← Measure.map_map henc.measurable hcount,
    ← Measure.map_map henc.measurable hcount] at he
  exact henc.map_injective he

private structure AnnularWindow where
  carrier : Set ℝ
  measurable : MeasurableSet carrier
  lower : ℝ
  upper : ℝ
  lower_pos : 0 < lower
  subset_annulus : carrier ⊆ {x | lower < |x| ∧ |x| < upper}

private def annularCountEvent (p : AnnularWindow × ℕ) : Set Configuration :=
  {C | (C.points ∩ p.1.carrier).ncard = p.2}

private theorem common_annulus_bounds (I : Finset (AnnularWindow × ℕ)) :
    ∃ ε R : ℝ, 0 < ε ∧ ∀ p ∈ I,
      p.1.carrier ⊆ {x | ε < |x| ∧ |x| < R} := by
  induction I using Finset.induction_on with
  | empty => exact ⟨1, 1, by norm_num, by simp⟩
  | @insert a I ha ih =>
    obtain ⟨ε, R, hε, hI⟩ := ih
    refine ⟨min ε a.1.lower, max R a.1.upper, lt_min hε a.1.lower_pos, ?_⟩
    intro p hp x hx
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨(min_le_right _ _).trans_lt (p.1.subset_annulus hx).1,
        (p.1.subset_annulus hx).2.trans_le (le_max_right _ _)⟩
    · exact ⟨(min_le_left _ _).trans_lt (hI p hp hx).1,
        (hI p hp hx).2.trans_le (le_max_left _ _)⟩

/-- The exact annular factorial specification determines the probability law
on the paper's configuration sigma algebra. -/
theorem configurationLawFromISDE_unique {s : ℝ}
    (μ : ProbabilityMeasure Omega) (hμ : ISDE.IsHuaPickrellDeterminantal s μ.toMeasure)
    (ν : ProbabilityMeasure Configuration) (hν : IsHuaPickrellPointLaw s ν) :
    ν = configurationLawFromISDE μ := by
  let π : Set (Set Configuration) :=
    piiUnionInter (fun p : AnnularWindow × ℕ => {annularCountEvent p}) Set.univ
  have hgen : (inferInstance : MeasurableSpace Configuration) = MeasurableSpace.generateFrom π := by
    dsimp [π]
    rw [generateFrom_piiUnionInter_singleton_left]
    change MeasurableSpace.generateFrom _ = MeasurableSpace.generateFrom _
    congr 1
    ext S
    constructor
    · rintro ⟨B, hB, ⟨ε, R, hε, hsub⟩, n, rfl⟩
      exact ⟨(⟨B, hB, ε, R, hε, hsub⟩, n), Set.mem_univ _, rfl⟩
    · rintro ⟨⟨W, n⟩, _, rfl⟩
      exact ⟨W.carrier, W.measurable, ⟨W.lower, W.upper, W.lower_pos, W.subset_annulus⟩, n, rfl⟩
  have hπ : IsPiSystem π := by
    apply isPiSystem_piiUnionInter
    intro p a ha b hb _
    simp only [Set.mem_singleton_iff] at ha hb ⊢
    rw [ha, hb, Set.inter_self]
  apply ProbabilityMeasure.toMeasure_injective
  symm
  apply ext_of_generate_finite π hgen hπ
  · intro S hS
    dsimp [π] at hS
    rw [piiUnionInter_singleton_left] at hS
    obtain ⟨I, _, rfl⟩ := hS
    obtain ⟨ε, R, hε, hsub⟩ := common_annulus_bounds I
    let B : I → Set ℝ := fun p => p.val.1.carrier
    let count : Configuration → I → ℕ := fun C p => (C.points ∩ B p).ncard
    have hm : Measurable count := Measurable.of_eval fun p =>
      Configuration.measurable_annularCount p.val.1.measurable hε (hsub p.val p.property)
    have he := configurationLawFromISDE_countVec_map_eq μ hμ ν hν B
      (fun p => p.val.1.measurable) ε R hε (fun p => hsub p.val p.property)
    let v : I → ℕ := fun p => p.val.2
    have hset : (⋂ p ∈ I, annularCountEvent p) = count ⁻¹' {v} := by
      ext C
      simp only [Set.mem_iInter, annularCountEvent, Set.mem_ofPred_eq,
        Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro h
        funext p
        exact h p.val p.property
      · intro h p hp
        exact congrFun h ⟨p, hp⟩
    rw [hset, ← Measure.map_apply hm (measurableSet_singleton v),
      ← Measure.map_apply hm (measurableSet_singleton v), he]
  · simp

/-- Actual source strict-cutoff convergence transfers to almost sure
convergence to the receiving principal value. -/
theorem configurationLawFromISDE_ae_cutoff_tendsto {s : ℝ}
    (μ : ProbabilityMeasure Omega) (hμ : ISDE.IsHuaPickrellDeterminantal s μ.toMeasure)
    (hPV : ∀ᵐ ω ∂μ.toMeasure, Tendsto (fun m : ℕ => ISDE.huaPickrellPrincipalValueCutoff
      (1 / ((m : ℝ) + 1) ^ 2) ω) atTop (𝓝 ω.gamma1)) :
    ∀ᵐ C ∂(configurationLawFromISDE μ).toMeasure,
      Tendsto C.cutoffSum atTop (𝓝 C.principalValue) := by
  let S : Set Configuration := {C | ∃ L : ℝ, Tendsto C.cutoffSum atTop (𝓝 L)}
  have hS : MeasurableSet S := StronglyMeasurable.measurableSet_exists_tendsto
    (fun m => (Configuration.measurable_cutoffSum m).stronglyMeasurable)
  have hsource : ∀ᵐ ω ∂μ.toMeasure, configurationFromISDE ω ∈ S := by
    filter_upwards [hμ.ae_signedPoint_simple, hPV] with ω hω hpv
    refine ⟨ω.gamma1, ?_⟩
    convert hpv using 1
    funext m
    exact configurationFromISDE_cutoffSum hω m
  have hconfig : ∀ᵐ C ∂(configurationLawFromISDE μ).toMeasure, C ∈ S := by
    rw [configurationLawFromISDE, ProbabilityMeasure.toMeasure_map]
    exact (ae_map_iff measurable_configurationFromISDE.aemeasurable hS).mpr hsource
  filter_upwards [hconfig] with C hC
  obtain ⟨L, hL⟩ := hC
  rw [Configuration.principalValue_eq_of_tendsto hL]
  exact hL

/-- A source determinantal law with the source cutoff limit supplies all
four exact clauses of the configuration-law existence statement. -/
theorem configurationLawFromISDE_spec {s : ℝ}
    (μ : ProbabilityMeasure Omega) (hμ : ISDE.IsHuaPickrellDeterminantal s μ.toMeasure)
    (hPV : ∀ᵐ ω ∂μ.toMeasure, Tendsto (fun m : ℕ => ISDE.huaPickrellPrincipalValueCutoff
      (1 / ((m : ℝ) + 1) ^ 2) ω) atTop (𝓝 ω.gamma1)) :
    IsHuaPickrellPointLaw s (configurationLawFromISDE μ) ∧
      (∀ ν : ProbabilityMeasure Configuration, IsHuaPickrellPointLaw s ν →
        ν = configurationLawFromISDE μ) ∧
      Measurable Configuration.principalValue ∧
      ∀ᵐ C ∂(configurationLawFromISDE μ).toMeasure,
        Tendsto C.cutoffSum atTop (𝓝 C.principalValue) :=
  ⟨configurationLawFromISDE_isPointLaw s μ hμ,
    fun ν hν => configurationLawFromISDE_unique μ hμ ν hν,
    Configuration.measurable_principalValue,
    configurationLawFromISDE_ae_cutoff_tendsto μ hμ hPV⟩

end
end JointMoments

module

public import SineBetaBKT.VariationalSupremumBounds
public import SineBetaBKT.VariationalRealSupremum
public import SineBetaBKT.FlowWeightMoments
public import SineBetaBKT.ItoParameterDifferentiation

/-! Indexed uniform finite-time and continuous-path moments for actual scalar
variational equations, for the triangular source induction. -/

@[expose] public section
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal ProbabilityTheory Topology BigOperators
open LaguerreGeneral.Internal
open SineBetaBKT.GaussianIBP SineBetaBKT.VariationalMomentProduction
open SineBetaBKT.VariationalSupremumMoments SineBetaBKT.VariationalEvenMomentCutoff

namespace SineBetaBKT.VariationalUniformFamily
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- All natural moments, uniformly over the parameter index and each compact
time prefix. No joint parameter/time measurability is asserted or required. -/
def UniformTimeSectionMoments (P : Measure Ω) (Y : ι → ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ T : ℝ≥0, GaussianIBP.UniformAbsMoments P
    (fun (it : ι × Set.Iic T) ω => Y it.1 it.2.val ω)

namespace UniformTimeSectionMoments

omit [IsProbabilityMeasure P] in
lemma reindex {κ : Type*} {Y : ι → ℝ≥0 → Ω → ℝ}
    (hY : UniformTimeSectionMoments P Y) (f : κ → ι) :
    UniformTimeSectionMoments P (fun k => Y (f k)) := by
  intro T
  exact (hY T).reindex (fun kt : κ × Set.Iic T => (f kt.1,kt.2))

omit [IsProbabilityMeasure P] in
lemma aemeasurable {Y : ι → ℝ≥0 → Ω → ℝ} (hY : UniformTimeSectionMoments P Y) (i : ι) (t : ℝ≥0) :
    AEMeasurable (Y i t) P := (hY t).aemeasurable (i,⟨t,le_rfl⟩)

omit [IsProbabilityMeasure P] in
lemma powerMoment {Y : ι → ℝ≥0 → Ω → ℝ} (hY : UniformTimeSectionMoments P Y) (i : ι) (n : ℕ) :
    HasUniformPowerMoment (P := P) (Y i) n := by
  refine ⟨fun t => ?_,fun T => ?_⟩
  · obtain ⟨_,_,hbound⟩ := (hY t).bound n
    exact (hbound (i,⟨t,le_rfl⟩)).1
  · obtain ⟨C,hC,hbound⟩ := (hY T).bound n
    exact ⟨C,hC,fun t ht => (hbound (i,⟨t,ht⟩)).2⟩


lemma const (r : ℝ) : UniformTimeSectionMoments P (fun (_ : ι) (_ : ℝ≥0) (_ : Ω) => r) :=
  fun _ => UniformAbsMoments.const r

omit [IsProbabilityMeasure P] in
lemma add {Y V : ι → ℝ≥0 → Ω → ℝ}
    (hY : UniformTimeSectionMoments P Y) (hV : UniformTimeSectionMoments P V) :
    UniformTimeSectionMoments P (fun i t ω => Y i t ω+V i t ω) := fun T => (hY T).add (hV T)

omit [IsProbabilityMeasure P] in
lemma mul {Y V : ι → ℝ≥0 → Ω → ℝ}
    (hY : UniformTimeSectionMoments P Y) (hV : UniformTimeSectionMoments P V) :
    UniformTimeSectionMoments P (fun i t ω => Y i t ω*V i t ω) := fun T => (hY T).mul (hV T)

omit [IsProbabilityMeasure P] in
lemma pair_fin_two (Y : ι → Fin 2 → ℝ≥0 → Ω → ℝ)
    (hY : ∀ j, UniformTimeSectionMoments P (fun i => Y i j)) :
    UniformTimeSectionMoments P (fun ij : ι × Fin 2 => Y ij.1 ij.2) := by
  intro T
  refine ⟨fun it => (hY it.1.2 T).aemeasurable (it.1.1,it.2),fun n => ?_⟩
  obtain ⟨C0,hC0,h0⟩ := (hY 0 T).bound n
  obtain ⟨C1,hC1,h1⟩ := (hY 1 T).bound n
  refine ⟨C0+C1,by positivity,?_⟩
  rintro ⟨⟨i,j⟩,t⟩
  fin_cases j
  · change Integrable (fun ω => |Y i 0 t.val ω|^n) P ∧ (∫ ω, |Y i 0 t.val ω|^n ∂P) ≤ C0+C1
    exact ⟨(h0 (i,t)).1,(h0 (i,t)).2.trans (by linarith)⟩
  · change Integrable (fun ω => |Y i 1 t.val ω|^n) P ∧ (∫ ω, |Y i 1 t.val ω|^n ∂P) ≤ C0+C1
    exact ⟨(h1 (i,t)).1,(h1 (i,t)).2.trans (by linarith)⟩

end UniformTimeSectionMoments

section Family
variable
    (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P)
    (hcross : ∀ i j, i ≠ j → ∀ s t, s ≤ t →
      IndepFun (fun ω => B i t ω-B i s ω) (fun ω => B j t ω-B j s ω) P)
    (hjoint : ∀ i j, i ≠ j → ∀ s t, s ≤ t → Indep (MeasurableSpace.comap
      (fun ω => (B i t ω-B i s ω,B j t ω-B j s ω)) inferInstance) (ℱ s) P)
    (S : ι → ItoParameterDifferentiation.ScalarData P ℱ)
    (hEq : ∀ i, ItoParameterDifferentiation.ScalarData.SatisfiesEquation B hB hBa hind (S i))
    (hzero : ∀ i, (S i).state 0 =ᵐ[P] 0)
    (b : ι → ℝ≥0 → Ω → ℝ) (c : ι → Fin 2 → ℝ≥0 → Ω → ℝ)
    (hca : ∀ i j, StronglyAdapted ℱ (c i j))
    (hb : UniformTimeSectionMoments P b)
    (hc : UniformTimeSectionMoments P (fun ij : ι × Fin 2 => c ij.1 ij.2))
    (M : ℝ) (hM : 0 ≤ M)
    (hDgrowth : ∀ i, ∀ᵐ ω ∂P, ∀ t, ‖(S i).drift t ω‖ ≤ M*‖(S i).state t ω‖+‖b i t ω‖)
    (hKgrowth : ∀ i j, ∀ᵐ ω ∂P, ∀ t, ‖(S i).noise j t ω‖ ≤ M*‖(S i).state t ω‖+‖c i j t ω‖)

include hEq hzero hca hb hc hM hDgrowth hKgrowth hcross hjoint in
/-- The actual indexed linear equation produces uniform time-section moments
of every natural order from the forcing moments and a common linear rate. -/
theorem scalar_uniform_time_section_moments :
    UniformTimeSectionMoments P (fun i => (S i).state) := by
  intro T
  refine ⟨fun it => (((S it.1).state_adapted it.2.val).mono (ℱ.le _)).measurable.aemeasurable,fun n => ?_⟩
  let m := n+1
  have hm : 1 ≤ m := by dsimp only [m]; omega
  obtain ⟨Bb,hBb,hbB⟩ := (hb T).bound (2*m)
  obtain ⟨Cc,hCc,hcC⟩ := (hc T).bound (2*m)
  let F := (2*m : ℝ)*Bb+6*(2*m : ℝ)^2*Cc
  let rate := 2*evenMomentRate m M+1
  let C := 2*(T : ℝ)*F*Real.exp (rate*(T : ℝ))
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hr : 0 ≤ rate := by dsimp only [rate]; have := evenMomentRate_nonneg m M hM; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨1+C,by positivity,fun it => ?_⟩
  let i := it.1
  let t := it.2.val
  have ht : t ≤ T := it.2.property
  have h0 : (fun ω => (S i).state 0 ω^(2*m)) =ᵐ[P] 0 := by
    filter_upwards [hzero i] with ω hz
    simp only [hz,Pi.zero_apply,zero_pow (by omega : 2*m ≠ 0)]
  have hi0 : Integrable (fun ω => (S i).state 0 ω^(2*m)) P := (integrable_const (0 : ℝ)).congr h0.symm
  have hI0 : (∫ ω, (S i).state 0 ω^(2*m) ∂P) = 0 := by rw [integral_congr_ae h0]; simp
  have hstate := scalar_even_moment_bound ℱ (S i).state (S i).drift (S i).state_adapted (S i).drift_adapted
    (S i).state_continuous (S i).drift_continuous (S i).noise (S i).noise_adapted (S i).noise_continuous
    (b i) (c i) (hca i) m hm M hM (hb.powerMoment i (2*m))
    (fun j => hc.powerMoment (i,j) (2*m)) (hDgrowth i) (hKgrowth i)
    B hB hBa hind hcross hjoint (hEq i) hi0 T Bb Cc hBb hCc
    (fun s hs => (hbB (i,⟨s,hs⟩)).2) (fun j s hs => (hcC ((i,j),⟨s,hs⟩)).2) t ht
  have hlarge : Integrable (fun ω => |(S i).state t ω|^(2*m)) P ∧
      (∫ ω, |(S i).state t ω|^(2*m) ∂P) ≤ C := by
    simp only [abs_even_power]
    refine ⟨hstate.1,hstate.2.trans ?_⟩
    rw [hI0]
    simp only [zero_add]
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (show (t : ℝ) ≤ T from ht) hr)
    dsimp only [C,F,rate] at *
    nlinarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 2*(T : ℝ)*((2*m : ℝ)*Bb+6*(2*m : ℝ)^2*Cc) by positivity)]
  have hsmall (ω) : |(S i).state t ω|^n ≤ 1+|(S i).state t ω|^(2*m) :=
    lower_power_le_one_add _ (abs_nonneg _) n (2*m) (by dsimp only [m]; omega)
  have hismall : Integrable (fun ω => |(S i).state t ω|^n) P := by
    apply ((integrable_const (1 : ℝ)).add hlarge.1).mono'
      (((show Continuous (fun x : ℝ => |x|^n) by fun_prop).comp_stronglyMeasurable
        (((S i).state_adapted t).mono (ℱ.le t))).aestronglyMeasurable)
    exact Eventually.of_forall fun ω => by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; exact hsmall ω
  refine ⟨hismall,?_⟩
  have hh := integral_mono hismall ((integrable_const (1 : ℝ)).add hlarge.1) hsmall
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const (1 : ℝ)) hlarge.1] at hh
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at hh
  exact hh.trans (by linarith only [hlarge.2])


include hEq hzero hca hb hc hM hDgrowth hKgrowth hcross hjoint in
/-- One expectation cap works over the entire indexed family for a measurable
continuous-time envelope of every natural order. -/
theorem scalar_uniform_path_envelopes (T : ℝ≥0) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∃ R : Ω → ℝ, Measurable R ∧ (∀ ω, 0 ≤ R ω) ∧
      Integrable (fun ω => R ω^n) P ∧ (∫ ω, R ω^n ∂P) ≤ C ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖(S i).state t ω‖ ≤ R ω) := by
  have hstate := scalar_uniform_time_section_moments B hB ℱ hBa hind hcross hjoint S hEq hzero
    b c hca hb hc M hM hDgrowth hKgrowth
  let m := n+1
  have hm : 1 ≤ m := by dsimp only [m]; omega
  obtain ⟨Zcap,hZcap,hzB⟩ := (hstate T).bound (4*m)
  obtain ⟨Bcap,hBcap,hbB⟩ := (hb T).bound (4*m)
  obtain ⟨Ccap,hCcap,hcB⟩ := (hc T).bound (4*m)
  let C := supremumEvenCap m M T Zcap Bcap Ccap
  have hC : 0 ≤ C := by dsimp only [C,supremumEvenCap]; positivity
  refine ⟨1+C,by positivity,fun i => ?_⟩
  obtain ⟨R,hRm,hR0,hRi,hRE,hmax⟩ := scalar_maximum_even_bound B hB ℱ hBa hind hcross hjoint
    (S i).state (S i).drift (S i).state_adapted (S i).drift_adapted (S i).state_continuous (S i).drift_continuous
    (S i).noise (S i).noise_adapted (S i).noise_continuous (hEq i) (b i) (c i) m hm M hM
    (hstate.powerMoment i (4*m)) (hb.powerMoment i (4*m)) (fun j => hc.powerMoment (i,j) (4*m))
    (hDgrowth i) (hKgrowth i) T Zcap Bcap Ccap hZcap hBcap hCcap
    (fun t ht => (hzB (i,⟨t,ht⟩)).2) (fun t ht => (hbB (i,⟨t,ht⟩)).2)
    (fun j t ht => (hcB ((i,j),⟨t,ht⟩)).2)
  have hp (ω) : R ω^n ≤ 1+R ω^(2*m) :=
    lower_power_le_one_add _ (hR0 ω) n (2*m) (by dsimp only [m]; omega)
  have hismall : Integrable (fun ω => R ω^n) P := by
    apply ((integrable_const (1 : ℝ)).add hRi).mono' (hRm.pow_const n).aestronglyMeasurable
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (pow_nonneg (hR0 ω) _)]
      exact hp ω
  refine ⟨R,hRm,hR0,hismall,?_,hmax⟩
  have hh := integral_mono hismall ((integrable_const (1 : ℝ)).add hRi) hp
  simp only [Pi.add_apply] at hh
  rw [integral_add (integrable_const (1 : ℝ)) hRi] at hh
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul] at hh
  exact hh.trans (by dsimp only [C] at *; linarith only [hRE])


include hEq hzero hca hb hc hM hDgrowth hKgrowth hcross hjoint in
/-- Uniform continuous-time envelopes for every finite nonnegative real order. -/
theorem scalar_uniform_real_path_envelopes (T : ℝ≥0) (r : ℝ) (hr : 0 ≤ r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∃ R : Ω → ℝ, Measurable R ∧ (∀ ω, 0 ≤ R ω) ∧
      Integrable (fun ω => R ω^r) P ∧ (∫ ω, R ω^r ∂P) ≤ C ∧
      (∀ᵐ ω ∂P, ∀ t, t ≤ T → ‖(S i).state t ω‖ ≤ R ω) := by
  obtain ⟨C,hC,hbound⟩ := scalar_uniform_path_envelopes B hB ℱ hBa hind hcross hjoint S hEq hzero
    b c hca hb hc M hM hDgrowth hKgrowth T ⌈r⌉₊
  refine ⟨1+C,by positivity,fun i => ?_⟩
  obtain ⟨R,hRm,hR0,hRi,hRE,hmax⟩ := hbound i
  have hh := VariationalRealSupremum.integrable_rpow_of_natpower R hRm hR0 ⌈r⌉₊ hRi r hr (Nat.le_ceil r)
  exact ⟨R,hRm,hR0,hh.1,hh.2.trans (by linarith only [hRE]),hmax⟩

end Family

end SineBetaBKT.VariationalUniformFamily

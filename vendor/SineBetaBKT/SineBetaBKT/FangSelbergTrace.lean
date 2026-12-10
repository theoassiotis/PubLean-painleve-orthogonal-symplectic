module

public import SineBetaBKT.SelbergEvenProfile
public import SineBetaBKT.FangSystem
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Data.Finset.Powerset

/-! The actual centered elementary-symmetric Selberg trace in Fang,
arXiv:2609.17596v1, equations (42), (49)–(51). -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped BigOperators Topology

namespace SineBetaBKT.Fang
open Selberg

/-- The centered trace statistic, equation (68). -/
def centeredStatistic (m : ℕ) (u : EvenCoordinates m) : ℝ := ∑ i, u i-(m : ℝ)

/-- The elementary symmetric polynomial before division by its binomial
multiplicity. -/
def elementary {n : ℕ} (r : ℕ) (v : Fin n → ℝ) : ℝ :=
  ∑ s ∈ Finset.univ.powersetCard r, ∏ i ∈ s, v i

/-- The explicit normalized centered elementary symmetric observable (49). -/
def centeredElementary (m r : ℕ) (u : EvenCoordinates m) : ℝ :=
  elementary r (fun i => u i-1/2) / ((2*m).choose r : ℝ)

/-- Complex-parameter trace integral. Its zeroth coordinate is exactly the
centered Fourier transform in the source. -/
def complexSelbergTrace (m : ℕ) (z : ℂ) (r : ℕ) : ℂ :=
  (∫ u, Complex.exp (Complex.I*z*(centeredStatistic m u : ℂ)) *
    (centeredElementary m r u : ℂ) * (evenWeight m u : ℂ) ∂productVolume m) /
      (normalization m : ℂ)

/-- The actual real-axis trace vector in the shared finite ODE interface. -/
def selbergTrace (m : ℕ) (x : ℝ) (r : ℕ) : ℂ := complexSelbergTrace m (x : ℂ) r

lemma elementary_zero {n : ℕ} (v : Fin n → ℝ) : elementary 0 v=1 := by
  simp [elementary]

lemma centeredElementary_zero (m : ℕ) (u : EvenCoordinates m) : centeredElementary m 0 u=1 := by
  simp [centeredElementary,elementary_zero]

@[fun_prop] lemma continuous_centeredStatistic (m : ℕ) : Continuous (centeredStatistic m) := by
  unfold centeredStatistic
  fun_prop

@[fun_prop] lemma continuous_elementary {n : ℕ} (r : ℕ) : Continuous (elementary (n := n) r) := by
  unfold elementary
  fun_prop

@[fun_prop] lemma continuous_centeredElementary (m r : ℕ) : Continuous (centeredElementary m r) := by
  unfold centeredElementary
  apply Continuous.div_const
  exact (continuous_elementary r).comp (by fun_prop)

/-- A fixed observable and the trace have a common deterministic bound on
the cube. The bound is used only to justify complex dominated differentiation. -/
lemma cube_observable_bound (m r : ℕ) : ∃ B : ℝ, 0 ≤ B ∧
    ∀ u ∈ openUnitCube m, |centeredStatistic m u| ≤ B ∧ |centeredElementary m r u| ≤ B := by
  let C : Set (EvenCoordinates m) := Set.univ.pi (fun _ => Icc (0 : ℝ) 1)
  have hC : IsCompact C := isCompact_univ_pi (fun _ => isCompact_Icc)
  obtain ⟨B₀,hB₀⟩ := hC.exists_bound_of_continuousOn (continuous_centeredStatistic m).continuousOn
  obtain ⟨B₁,hB₁⟩ := hC.exists_bound_of_continuousOn (continuous_centeredElementary m r).continuousOn
  refine ⟨max 0 (max B₀ B₁),le_max_left _ _,?_⟩
  intro u hu
  have huC : u ∈ C := by
    intro i _
    exact ⟨(mem_openUnitCube.mp hu i).1.le,(mem_openUnitCube.mp hu i).2.le⟩
  constructor
  · exact (hB₀ u huC).trans (le_trans (le_max_left _ _) (le_max_right _ _))
  · exact (hB₁ u huC).trans (le_trans (le_max_right _ _) (le_max_right _ _))

lemma evenWeight_eq_zero_of_notMem {m : ℕ} {u : EvenCoordinates m} (hu : u ∉ openUnitCube m) :
    evenWeight m u=0 := by simp only [evenWeight,Set.indicator_of_notMem hu]

/-- The normalized phase kernel and its actual complex parameter derivative. -/
def traceKernel (m r : ℕ) (z : ℂ) (u : EvenCoordinates m) : ℂ :=
  Complex.exp (Complex.I*z*(centeredStatistic m u : ℂ)) *
    (centeredElementary m r u : ℂ) * (evenWeight m u : ℂ)

def traceKernelDeriv (m r : ℕ) (z : ℂ) (u : EvenCoordinates m) : ℂ :=
  (Complex.I*(centeredStatistic m u : ℂ)) * traceKernel m r z u

lemma measurable_traceKernel (m r : ℕ) (z : ℂ) : Measurable (traceKernel m r z) := by
  unfold traceKernel
  exact ((by fun_prop : Continuous (fun u : EvenCoordinates m =>
    Complex.exp (Complex.I*z*(centeredStatistic m u : ℂ)))).measurable.mul
      (Complex.continuous_ofReal.comp (continuous_centeredElementary m r)).measurable).mul
        (Complex.measurable_ofReal.comp (measurable_evenWeight m))

lemma measurable_traceKernelDeriv (m r : ℕ) (z : ℂ) : Measurable (traceKernelDeriv m r z) := by
  exact ((by fun_prop : Continuous (fun u : EvenCoordinates m =>
    Complex.I*(centeredStatistic m u : ℂ))).measurable).mul (measurable_traceKernel m r z)

lemma hasDerivAt_traceKernel (m r : ℕ) (z : ℂ) (u : EvenCoordinates m) :
    HasDerivAt (fun w => traceKernel m r w u) (traceKernelDeriv m r z u) z := by
  have hh := (((hasDerivAt_id z).const_mul Complex.I).mul_const
    (centeredStatistic m u : ℂ)).cexp
  convert (hh.mul_const (centeredElementary m r u : ℂ)).mul_const (evenWeight m u : ℂ) using 1
  · rfl
  · unfold traceKernelDeriv traceKernel
    dsimp only [id]
    ring

lemma norm_traceKernel_le (m r : ℕ) (B R : ℝ) (_hB : 0 ≤ B) (hR : 0 ≤ R)
    (hb : ∀ u ∈ openUnitCube m, |centeredStatistic m u| ≤ B ∧ |centeredElementary m r u| ≤ B)
    (z : ℂ) (hz : ‖z‖ ≤ R) (u : EvenCoordinates m) :
    ‖traceKernel m r z u‖ ≤ (Real.exp (R*B)*B)*evenWeight m u := by
  by_cases hu : u ∈ openUnitCube m
  · have he : ‖Complex.exp (Complex.I*z*(centeredStatistic m u : ℂ))‖ ≤ Real.exp (R*B) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ ‖Complex.I*z*(centeredStatistic m u : ℂ)‖ := Complex.re_le_norm _
        _ = ‖z‖*|centeredStatistic m u| := by simp [Real.norm_eq_abs]
        _ ≤ R*B := mul_le_mul hz (hb u hu).1 (abs_nonneg _) hR
    rw [traceKernel,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (evenWeight_nonneg m u)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul he (hb u hu).2 (abs_nonneg _) (Real.exp_pos _).le)
      (evenWeight_nonneg m u)
  · simp only [traceKernel,evenWeight_eq_zero_of_notMem hu,Complex.ofReal_zero,mul_zero,norm_zero,le_refl]

lemma norm_traceKernelDeriv_le (m r : ℕ) (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hb : ∀ u ∈ openUnitCube m, |centeredStatistic m u| ≤ B ∧ |centeredElementary m r u| ≤ B)
    (z : ℂ) (hz : ‖z‖ ≤ R) (u : EvenCoordinates m) :
    ‖traceKernelDeriv m r z u‖ ≤ (B*(Real.exp (R*B)*B))*evenWeight m u := by
  by_cases hu : u ∈ openUnitCube m
  · rw [traceKernelDeriv,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    calc
      _ ≤ B*((Real.exp (R*B)*B)*evenWeight m u) :=
        mul_le_mul (hb u hu).1 (norm_traceKernel_le m r B R hB hR hb z hz u) (norm_nonneg _) hB
      _ = _ := by ring
  · simp only [traceKernelDeriv,traceKernel,evenWeight_eq_zero_of_notMem hu,Complex.ofReal_zero,mul_zero,norm_zero,le_refl]

lemma integrable_traceKernel {m : ℕ} (hm : 0 < m) (r : ℕ) (z : ℂ) :
    Integrable (traceKernel m r z) (productVolume m) := by
  obtain ⟨B,hB,hb⟩ := cube_observable_bound m r
  apply ((integrable_evenWeight hm).const_mul (Real.exp (‖z‖*B)*B)).mono'
    (measurable_traceKernel m r z).aestronglyMeasurable
  exact Filter.Eventually.of_forall (norm_traceKernel_le m r B ‖z‖ hB (norm_nonneg z) hb z le_rfl)

/-- Dominated complex differentiation of the actual centered Selberg trace.
The compact cube supplies an exponential envelope even at complex parameters. -/
theorem hasDerivAt_complexSelbergTrace {m : ℕ} (hm : 0 < m) (r : ℕ) (z : ℂ) :
    HasDerivAt (fun w => complexSelbergTrace m w r)
      ((∫ u, traceKernelDeriv m r z u ∂productVolume m)/(normalization m : ℂ)) z := by
  obtain ⟨B,hB,hb⟩ := cube_observable_bound m r
  let R : ℝ := ‖z‖+1
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hzR (w : ℂ) (hw : w ∈ Metric.ball z 1) : ‖w‖ ≤ R := by
    have hd : ‖w-z‖ < 1 := by simpa only [Metric.mem_ball,dist_eq_norm] using hw
    calc
      ‖w‖ = ‖(w-z)+z‖ := by congr 1; ring
      _ ≤ ‖w-z‖+‖z‖ := norm_add_le _ _
      _ ≤ R := by dsimp [R]; linarith
  have hh := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (𝕜 := ℂ) (μ := productVolume m) (F := traceKernel m r) (F' := traceKernelDeriv m r)
    (bound := fun u => (B*(Real.exp (R*B)*B))*evenWeight m u)
    (Metric.ball_mem_nhds z (by norm_num : (0 : ℝ)<1))
    (Filter.Eventually.of_forall (fun w => (measurable_traceKernel m r w).aestronglyMeasurable))
    (integrable_traceKernel hm r z) (measurable_traceKernelDeriv m r z).aestronglyMeasurable
    (Filter.Eventually.of_forall (fun u w hw => norm_traceKernelDeriv_le m r B R hB hR hb w (hzR w hw) u))
    ((integrable_evenWeight hm).const_mul _)
    (Filter.Eventually.of_forall (fun u w _ => hasDerivAt_traceKernel m r w u))
  exact hh.2.div_const _

/-- Every component of the actual source vector is entire. -/
theorem analyticOnNhd_complexSelbergTrace {m : ℕ} (hm : 0 < m) (r : ℕ) :
    AnalyticOnNhd ℂ (fun z => complexSelbergTrace m z r) Set.univ := by
  apply DifferentiableOn.analyticOnNhd _ isOpen_univ
  intro z _
  exact (hasDerivAt_complexSelbergTrace hm r z).differentiableAt.differentiableWithinAt

lemma continuous_selbergTrace {m : ℕ} (hm : 0 < m) (r : ℕ) :
    Continuous (fun x => selbergTrace m x r) := by
  have hc : Continuous (fun z => complexSelbergTrace m z r) :=
    continuous_iff_continuousAt.mpr (fun z => (hasDerivAt_complexSelbergTrace hm r z).continuousAt)
  exact hc.comp Complex.continuous_ofReal

lemma selbergTrace_right_entrance {m : ℕ} (hm : 0 < m) :
    HasTraceEntrance m (selbergTrace m) (selbergTrace m 0) := by
  intro r _
  exact (continuous_selbergTrace hm r).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- The first coordinate is the exact Fourier integral already used in BKT,
including the centering gauge and normalization. -/
theorem selbergTrace_zero_eq_centeredFourier (m : ℕ) (x : ℝ) :
    selbergTrace m x 0=centeredFourier m x := by
  have he (u : EvenCoordinates m) :
      Complex.exp (Complex.I*(x : ℂ)*(centeredStatistic m u : ℂ)) =
      Complex.exp (-Complex.I*(m : ℂ)*(x : ℂ))*
        Complex.exp (Complex.I*(x : ℂ)*((∑ i, u i : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    unfold centeredStatistic
    push_cast
    ring
  unfold selbergTrace complexSelbergTrace centeredFourier fourierNumerator
  simp_rw [centeredElementary_zero,Complex.ofReal_one,mul_one,he,mul_assoc]
  rw [integral_const_mul]
  ring

/-- The normalization gives K₀(0)=1, independently of the Selberg product
evaluation or the trace integration-by-parts relation. -/
theorem complexSelbergTrace_zero_zero {m : ℕ} (hm : 0 < m) :
    complexSelbergTrace m 0 0=1 := by
  unfold complexSelbergTrace
  simp only [centeredElementary_zero,Complex.ofReal_one,mul_zero,zero_mul,
    Complex.exp_zero,one_mul]
  rw [integral_complex_ofReal]
  change (normalization m : ℂ)/(normalization m : ℂ)=1
  exact div_self (Complex.ofReal_ne_zero.mpr (normalization_pos hm).ne')

lemma selbergTrace_zero_zero {m : ℕ} (hm : 0 < m) : selbergTrace m 0 0=1 := by
  simpa only [selbergTrace,Complex.ofReal_zero] using complexSelbergTrace_zero_zero hm

lemma elementary_one {n : ℕ} (v : Fin n → ℝ) : elementary 1 v=∑ i, v i := by
  simp [elementary,Finset.powersetCard_one]

lemma sum_centeredCoordinates (m : ℕ) (u : EvenCoordinates m) :
    (∑ i, (u i-1/2))=centeredStatistic m u := by
  unfold centeredStatistic
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

lemma centeredElementary_one {m : ℕ} (hm : 0 < m) (u : EvenCoordinates m) :
    ((2*m : ℕ) : ℝ)*centeredElementary m 1 u=centeredStatistic m u := by
  unfold centeredElementary
  rw [elementary_one,sum_centeredCoordinates,Nat.choose_one_right]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega))

lemma elementary_eq_zero_of_lt {n : ℕ} {r : ℕ} (hr : n < r) (v : Fin n → ℝ) : elementary r v=0 := by
  unfold elementary
  rw [Finset.powersetCard_eq_empty.mpr (by simpa only [Finset.card_univ,Fintype.card_fin] using hr),Finset.sum_empty]

lemma centeredElementary_eq_zero_of_lt {m r : ℕ} (hr : 2*m < r) (u : EvenCoordinates m) :
    centeredElementary m r u=0 := by simp only [centeredElementary,elementary_eq_zero_of_lt hr,zero_div]

lemma complexSelbergTrace_eq_zero_of_lt {m r : ℕ} (hr : 2*m < r) (z : ℂ) :
    complexSelbergTrace m z r=0 := by
  simp only [complexSelbergTrace,centeredElementary_eq_zero_of_lt hr,Complex.ofReal_zero,mul_zero,zero_mul,integral_zero,zero_div]

/-- Real restriction of the genuine complex derivative, for every trace
coordinate. -/
theorem hasDerivAt_selbergTrace {m : ℕ} (hm : 0 < m) (r : ℕ) (x : ℝ) :
    HasDerivAt (fun t => selbergTrace m t r)
      ((∫ u, traceKernelDeriv m r (x : ℂ) u ∂productVolume m)/(normalization m : ℂ)) x :=
  (hasDerivAt_complexSelbergTrace hm r (x : ℂ)).comp_ofReal

/-- Row zero of the centered trace system follows directly from
E₁=Σzᵢ and requires no integration by parts. -/
theorem hasDerivAt_selbergTrace_zero {m : ℕ} (hm : 0 < m) (x : ℝ) :
    HasDerivAt (fun t => selbergTrace m t 0)
      (Complex.I*((2*m : ℕ) : ℂ)*selbergTrace m x 1) x := by
  have hkernel (u : EvenCoordinates m) : traceKernelDeriv m 0 (x : ℂ) u =
      (Complex.I*((2*m : ℕ) : ℂ))*traceKernel m 1 (x : ℂ) u := by
    unfold traceKernelDeriv traceKernel
    rw [centeredElementary_zero,Complex.ofReal_one,mul_one]
    have he := congrArg (fun a : ℝ => (a : ℂ)) (centeredElementary_one hm u)
    push_cast at he
    rw [← he]
    push_cast
    ring
  have hh := hasDerivAt_selbergTrace hm 0 x
  simp_rw [hkernel] at hh
  rw [integral_const_mul] at hh
  convert hh using 1
  unfold selbergTrace complexSelbergTrace traceKernel
  ring

lemma integrable_traceKernelDeriv {m : ℕ} (hm : 0 < m) (r : ℕ) (z : ℂ) :
    Integrable (traceKernelDeriv m r z) (productVolume m) := by
  obtain ⟨B,hB,hb⟩ := cube_observable_bound m r
  apply ((integrable_evenWeight hm).const_mul (B*(Real.exp (‖z‖*B)*B))).mono'
    (measurable_traceKernelDeriv m r z).aestronglyMeasurable
  exact Filter.Eventually.of_forall (norm_traceKernelDeriv_le m r B ‖z‖ hB (norm_nonneg z) hb z le_rfl)

end SineBetaBKT.Fang

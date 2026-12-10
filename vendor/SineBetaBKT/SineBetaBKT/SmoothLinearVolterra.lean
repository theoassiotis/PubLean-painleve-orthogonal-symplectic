module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-! Smooth affine-parameter dependence for continuous linear Volterra
systems on a compact time prefix. -/

@[expose] public section
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter MeasureTheory
open scoped NNReal ENNReal Topology BigOperators

namespace SineBetaBKT.SmoothLinearVolterra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

abbrev Time (T : ℝ≥0) := Icc (0 : ℝ) (T : ℝ)
abbrev Path (T : ℝ≥0) (E : Type*) [TopologicalSpace E] := C(Time T,E)
abbrev Coefficient (T : ℝ≥0) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  C(Time T,E →L[ℝ] E)

instance time_nonempty (T : ℝ≥0) : Nonempty (Time T) := ⟨⟨0,le_rfl,T.coe_nonneg⟩⟩

def extend (T : ℝ≥0) {F : Type*} [TopologicalSpace F] (f : C(Time T,F)) : ℝ → F :=
  fun s => f (projIcc 0 (T : ℝ) T.coe_nonneg s)

lemma extend_continuous (T : ℝ≥0) {F : Type*} [TopologicalSpace F] (f : C(Time T,F)) :
    Continuous (extend T f) := f.continuous.comp continuous_projIcc

local instance operator_topologicalRing (T : ℝ≥0) : IsTopologicalRing (Path T E →L[ℝ] Path T E) :=
  NonUnitalSeminormedRing.toIsTopologicalRing (α := Path T E →L[ℝ] Path T E)

local instance operator_boundedSMul (T : ℝ≥0) : IsBoundedSMul ℝ (Path T E →L[ℝ] Path T E) :=
  NormedSpace.toIsBoundedSMul (𝕜 := ℝ) (E := Path T E →L[ℝ] Path T E)

/-- The literal compact-prefix Volterra integral. -/
def volterraPath (T : ℝ≥0) (A : Coefficient T E) (f : Path T E) : Path T E where
  toFun t := ∫ s in (0 : ℝ)..(t : ℝ), (extend T A s) (extend T f s)
  continuous_toFun := by
    have hc : Continuous (fun s : ℝ => (extend T A s) (extend T f s)) :=
      (extend_continuous T A).clm_apply (extend_continuous T f)
    exact (intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0).comp continuous_subtype_val

omit [CompleteSpace E] in
lemma volterraPath_apply (T : ℝ≥0) (A : Coefficient T E) (f : Path T E) (t : Time T) :
    volterraPath T A f t = ∫ s in (0 : ℝ)..(t : ℝ), (extend T A s) (extend T f s) := rfl

omit [CompleteSpace E] in
lemma integrable_integrand (T : ℝ≥0) (A : Coefficient T E) (f : Path T E) (a b : ℝ) :
    IntervalIntegrable (fun s => (extend T A s) (extend T f s)) volume a b :=
  ((extend_continuous T A).clm_apply (extend_continuous T f)).intervalIntegrable a b

omit [CompleteSpace E] in
lemma volterraPath_add (T : ℝ≥0) (A : Coefficient T E) (f g : Path T E) :
    volterraPath T A (f+g) = volterraPath T A f+volterraPath T A g := by
  ext t
  simp only [volterraPath_apply,ContinuousMap.add_apply,extend,map_add]
  exact intervalIntegral.integral_add (integrable_integrand T A f 0 t) (integrable_integrand T A g 0 t)

omit [CompleteSpace E] in
lemma volterraPath_smul (T : ℝ≥0) (A : Coefficient T E) (r : ℝ) (f : Path T E) :
    volterraPath T A (r • f) = r • volterraPath T A f := by
  ext t
  simp only [volterraPath_apply,ContinuousMap.smul_apply,extend,map_smul]
  exact intervalIntegral.integral_smul r _

omit [CompleteSpace E] in
lemma norm_volterraPath_le (T : ℝ≥0) (A : Coefficient T E) (f : Path T E) :
    ‖volterraPath T A f‖ ≤ (T : ℝ)*‖A‖*‖f‖ := by
  apply (ContinuousMap.norm_le (volterraPath T A f) (by positivity)).mpr
  intro t
  have hb (s : ℝ) : ‖(extend T A s) (extend T f s)‖ ≤ ‖A‖*‖f‖ :=
    ((extend T A s).le_opNorm (extend T f s)).trans
      (mul_le_mul (ContinuousMap.norm_coe_le_norm A _) (ContinuousMap.norm_coe_le_norm f _)
        (norm_nonneg (extend T f s)) (norm_nonneg A))
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const (fun s _ => hb s) (a := (0 : ℝ)) (b := (t : ℝ))
  rw [sub_zero,abs_of_nonneg t.property.1] at hh
  exact hh.trans (by nlinarith only [mul_le_mul_of_nonneg_left t.property.2 (show 0 ≤ ‖A‖*‖f‖ by positivity)])

/-- Volterra integration is a bounded linear operator on compact paths. -/
def volterra (T : ℝ≥0) (A : Coefficient T E) : Path T E →L[ℝ] Path T E :=
  LinearMap.mkContinuous
    { toFun := volterraPath T A
      map_add' := volterraPath_add T A
      map_smul' := volterraPath_smul T A }
    ((T : ℝ)*‖A‖) (norm_volterraPath_le T A)

omit [CompleteSpace E] in
lemma volterra_apply (T : ℝ≥0) (A : Coefficient T E) (f : Path T E) (t : Time T) :
    volterra T A f t = ∫ s in (0 : ℝ)..(t : ℝ), (extend T A s) (extend T f s) := rfl


omit [CompleteSpace E] in
/-- The Volterra powers carry the simplex factorial, uniformly up to the
actual evaluation time. -/
lemma norm_volterra_pow_apply_le (T : ℝ≥0) (A : Coefficient T E) (n : ℕ)
    (f : Path T E) (t : Time T) :
    ‖(((volterra T A)^n) f) t‖ ≤ ‖A‖^n*(t : ℝ)^n/(n.factorial : ℝ)*‖f‖ := by
  induction n generalizing t with
  | zero => simpa using ContinuousMap.norm_coe_le_norm f t
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,volterra_apply]
    calc
      _ ≤ ∫ s in (0 : ℝ)..(t : ℝ), ‖A‖^(n+1)*s^n/(n.factorial : ℝ)*‖f‖ := by
        apply intervalIntegral.norm_integral_le_of_norm_le t.property.1
        · exact Eventually.of_forall fun s hs => by
            have hsT : s ∈ Icc (0 : ℝ) (T : ℝ) := ⟨hs.1.le,hs.2.trans t.property.2⟩
            have he : (projIcc 0 (T : ℝ) T.coe_nonneg s : ℝ) = s := by simp [projIcc_of_mem _ hsT]
            have hi := ih (projIcc 0 (T : ℝ) T.coe_nonneg s)
            rw [he] at hi
            have ha : ‖extend T A s‖ ≤ ‖A‖ := ContinuousMap.norm_coe_le_norm A _
            have hm := mul_le_mul ha hi
              (norm_nonneg (((volterra T A)^n) f (projIcc 0 (T : ℝ) T.coe_nonneg s))) (norm_nonneg A)
            exact ((extend T A s).le_opNorm _).trans (hm.trans_eq (by ring))
        · exact (show Continuous (fun s : ℝ => ‖A‖^(n+1)*s^n/(n.factorial : ℝ)*‖f‖) by fun_prop).intervalIntegrable 0 t
      _ = ‖A‖^(n+1)*(t : ℝ)^(n+1)/((n+1).factorial : ℝ)*‖f‖ := by
        rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_pow]
        simp only [zero_pow (Nat.succ_ne_zero n),sub_zero,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
        field_simp


omit [CompleteSpace E] in
/-- Uniform factorial bound for the actual bounded-operator powers. -/
lemma norm_volterra_pow_le (T : ℝ≥0) (A : Coefficient T E) (n : ℕ) :
    ‖(volterra T A)^n‖ ≤ ((T : ℝ)*‖A‖)^n/(n.factorial : ℝ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro f
  apply (ContinuousMap.norm_le (((volterra T A)^n) f) (by positivity)).mpr
  intro t
  apply (norm_volterra_pow_apply_le T A n f t).trans
  have ht := pow_le_pow_left₀ t.property.1 t.property.2 n
  have hh := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (pow_nonneg (norm_nonneg A) n)) (by positivity : 0 ≤ (n.factorial : ℝ))) (norm_nonneg f)
  convert hh using 1; ring

/-- The Neumann series of a Volterra operator always converges, with no
restriction on the horizon or coefficient amplitude. -/
lemma summable_volterra_pow (T : ℝ≥0) (A : Coefficient T E) :
    Summable (fun n : ℕ => (volterra T A)^n) := by
  exact Summable.of_norm_bounded (E := Path T E →L[ℝ] Path T E)
    (f := fun n : ℕ => (volterra T A)^n)
    (Real.summable_pow_div_factorial ((T : ℝ)*‖A‖)) (norm_volterra_pow_le T A)

/-- The exact operator `1-K_A` is a unit on the complete compact path space. -/
lemma isUnit_one_sub_volterra (T : ℝ≥0) (A : Coefficient T E) : IsUnit (1-volterra T A) := by
  let h := summable_volterra_pow T A
  exact ⟨⟨1-volterra T A,∑' n : ℕ, (volterra T A)^n,h.one_sub_mul_tsum_pow,h.tsum_pow_mul_one_sub⟩,rfl⟩


omit [CompleteSpace E] in
lemma volterra_add_coefficient (T : ℝ≥0) (A B : Coefficient T E) :
    volterra T (A+B) = volterra T A+volterra T B := by
  ext f t
  simp only [volterra_apply,add_apply,ContinuousMap.add_apply,extend]
  exact intervalIntegral.integral_add (integrable_integrand T A f 0 t) (integrable_integrand T B f 0 t)

omit [CompleteSpace E] in
lemma volterra_smul_coefficient (T : ℝ≥0) (r : ℝ) (A : Coefficient T E) :
    volterra T (r • A) = r • volterra T A := by
  ext f t
  simp only [volterra_apply,smul_apply,ContinuousMap.smul_apply,extend]
  exact intervalIntegral.integral_smul r _

omit [CompleteSpace E] in
lemma volterra_affine (T : ℝ≥0) (A₀ A₁ : Coefficient T E) (ell : ℝ) :
    volterra T (A₀+ell • A₁) = volterra T A₀+ell • volterra T A₁ := by
  rw [volterra_add_coefficient,volterra_smul_coefficient]

omit [CompleteSpace E] in
lemma contDiff_volterra_affine (T : ℝ≥0) (A₀ A₁ : Coefficient T E) :
    ContDiff ℝ ⊤ (fun ell : ℝ => volterra T (A₀+ell • A₁)) := by
  simp_rw [volterra_affine]
  exact contDiff_const.add (contDiff_id.smul contDiff_const)

/-- Inversion of the affine Volterra operator is globally smooth in the
real parameter, because invertibility holds at every parameter. -/
lemma contDiff_inverse_volterra_affine (T : ℝ≥0) (A₀ A₁ : Coefficient T E) :
    ContDiff ℝ ⊤ (fun ell : ℝ => Ring.inverse (1-volterra T (A₀+ell • A₁))) := by
  apply contDiff_iff_contDiffAt.mpr
  intro ell
  have hunit := isUnit_one_sub_volterra T (A₀+ell • A₁)
  have hi : ContDiffAt ℝ ⊤ Ring.inverse (1-volterra T (A₀+ell • A₁)) := by
    convert contDiffAt_ringInverse (R := Path T E →L[ℝ] Path T E) ℝ hunit.unit using 1
    exact hunit.unit_spec.symm
  exact hi.comp ell (contDiff_const.sub (contDiff_volterra_affine T A₀ A₁)).contDiffAt


/-- The literal solution of the affine-parameter compact-prefix equation. -/
def solution (T : ℝ≥0) (A₀ A₁ : Coefficient T E) (v : E) (ell : ℝ) : Path T E :=
  (Ring.inverse (1-volterra T (A₀+ell • A₁))) (ContinuousMap.const (Time T) v)

lemma solution_contDiff (T : ℝ≥0) (A₀ A₁ : Coefficient T E) (v : E) :
    ContDiff ℝ ⊤ (solution T A₀ A₁ v) :=
  (contDiff_inverse_volterra_affine T A₀ A₁).clm_apply contDiff_const

/-- Exact integral equation on the compact prefix. The clamp extension is
only evaluated inside `[0,t]`, where it is the original coefficient/path. -/
lemma solution_equation (T : ℝ≥0) (A₀ A₁ : Coefficient T E) (v : E) (ell : ℝ) (t : Time T) :
    solution T A₀ A₁ v ell t = v+
      ∫ s in (0 : ℝ)..(t : ℝ), (extend T (A₀+ell • A₁) s) (extend T (solution T A₀ A₁ v ell) s) := by
  have hu := isUnit_one_sub_volterra T (A₀+ell • A₁)
  have hh := congrArg (fun L : Path T E →L[ℝ] Path T E => L (ContinuousMap.const (Time T) v))
    (Ring.mul_inverse_cancel (1-volterra T (A₀+ell • A₁)) hu)
  have hEq : solution T A₀ A₁ v ell-volterra T (A₀+ell • A₁) (solution T A₀ A₁ v ell) =
      ContinuousMap.const (Time T) v := by
    simpa only [mul_apply_eq_comp,sub_apply,one_apply_eq_self,solution] using hh
  have hf := congrArg (fun f : Path T E => f t) (sub_eq_iff_eq_add.mp hEq)
  simpa only [ContinuousMap.add_apply,ContinuousMap.const_apply,volterra_apply] using hf

lemma solution_unique (T : ℝ≥0) (A₀ A₁ : Coefficient T E) (v : E) (ell : ℝ) (g : Path T E)
    (hg : ∀ t : Time T, g t = v+
      ∫ s in (0 : ℝ)..(t : ℝ), (extend T (A₀+ell • A₁) s) (extend T g s)) :
    g = solution T A₀ A₁ v ell := by
  have hEq : (1-volterra T (A₀+ell • A₁)) g = ContinuousMap.const (Time T) v := by
    ext t
    simp only [sub_apply,one_apply_eq_self,ContinuousMap.sub_apply,ContinuousMap.const_apply,volterra_apply]
    exact sub_eq_iff_eq_add.mpr (hg t)
  have hi := congrArg (fun L : Path T E →L[ℝ] Path T E => L g)
    (Ring.inverse_mul_cancel (1-volterra T (A₀+ell • A₁)) (isUnit_one_sub_volterra T (A₀+ell • A₁)))
  rw [mul_apply_eq_comp,one_apply_eq_self,hEq] at hi
  exact hi.symm

/-- A continuous linear ODE with continuous time coefficients and an affine
real parameter has a unique compact-prefix solution, smooth as a path-valued
function of that parameter. -/
theorem exists_unique_smooth_solution (T : ℝ≥0) (A₀ A₁ : Coefficient T E) (v : E) :
    ∃ f : ℝ → Path T E, ContDiff ℝ ⊤ f ∧
      (∀ ell (t : Time T), f ell t = v+
        ∫ s in (0 : ℝ)..(t : ℝ), (extend T (A₀+ell • A₁) s) (extend T (f ell) s)) ∧
      (∀ ell (g : Path T E),
        (∀ t : Time T, g t = v+
          ∫ s in (0 : ℝ)..(t : ℝ), (extend T (A₀+ell • A₁) s) (extend T g s)) → g = f ell) :=
  ⟨solution T A₀ A₁ v,solution_contDiff T A₀ A₁ v,solution_equation T A₀ A₁ v,
    solution_unique T A₀ A₁ v⟩


lemma solution_zero (T : ℝ≥0) (A₀ A₁ : Coefficient T E) (v : E) (ell : ℝ) :
    solution T A₀ A₁ v ell ⟨0,le_rfl,T.coe_nonneg⟩ = v := by
  rw [solution_equation]
  simp

def solutionPrimitive (T : ℝ≥0) (A₀ A₁ : Coefficient T E) (v : E) (ell : ℝ) : ℝ → E :=
  fun t => v+∫ s in (0 : ℝ)..t, (extend T (A₀+ell • A₁) s) (extend T (solution T A₀ A₁ v ell) s)

lemma solutionPrimitive_hasDerivAt (T : ℝ≥0) (A₀ A₁ : Coefficient T E) (v : E) (ell t : ℝ) :
    HasDerivAt (solutionPrimitive T A₀ A₁ v ell)
      ((extend T (A₀+ell • A₁) t) (extend T (solution T A₀ A₁ v ell) t)) t := by
  have hc := (extend_continuous T (A₀+ell • A₁)).clm_apply
    (extend_continuous T (solution T A₀ A₁ v ell))
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).const_add v

lemma solutionPrimitive_eq (T : ℝ≥0) (A₀ A₁ : Coefficient T E) (v : E) (ell : ℝ) (t : Time T) :
    solutionPrimitive T A₀ A₁ v ell t = solution T A₀ A₁ v ell t :=
  (solution_equation T A₀ A₁ v ell t).symm

/-- A nonzero initial vector never vanishes under the compact-prefix linear
flow. This follows by backward uniqueness against the zero solution. -/
theorem solution_ne_zero (T : ℝ≥0) (A₀ A₁ : Coefficient T E) (v : E) (hv : v ≠ 0)
    (ell : ℝ) (t : Time T) : solution T A₀ A₁ v ell t ≠ 0 := by
  intro hz
  let A := A₀+ell • A₁
  let g := solutionPrimitive T A₀ A₁ v ell
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun s =>
    (solutionPrimitive_hasDerivAt T A₀ A₁ v ell s).continuousAt
  have hge (s : ℝ) (hs : s ∈ Icc (0 : ℝ) (T : ℝ)) :
      g s = extend T (solution T A₀ A₁ v ell) s := by
    have hh := solutionPrimitive_eq T A₀ A₁ v ell ⟨s,hs⟩
    simpa only [extend,projIcc_of_mem T.coe_nonneg hs] using hh
  have hLip (s : ℝ) : LipschitzWith ‖A‖₊ (fun u : E => (extend T A s) u) := by
    apply LipschitzWith.of_dist_le_mul
    intro u w
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact ((extend T A s).le_opNorm (u-w)).trans
      (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm A _) (norm_nonneg _))
  have hleft : EqOn g (fun _ : ℝ => (0 : E)) (Icc (0 : ℝ) (t : ℝ)) := by
    apply ODE_solution_unique_of_mem_Icc_left (K := ‖A‖₊) (v := fun s u => (extend T A s) u)
      (s := fun _ => Set.univ)
    · intro s _
      exact (hLip s).lipschitzOnWith
    · exact hg.continuousOn
    · intro s hs
      have hd := (solutionPrimitive_hasDerivAt T A₀ A₁ v ell s).hasDerivWithinAt (s := Iic s)
      rw [← hge s ⟨hs.1.le,hs.2.trans t.property.2⟩] at hd
      exact hd
    · exact fun _ _ => Set.mem_univ _
    · exact continuousOn_const
    · intro s _
      simpa only [map_zero] using (hasDerivAt_const s (0 : E)).hasDerivWithinAt (s := Iic s)
    · exact fun _ _ => Set.mem_univ _
    · exact (solutionPrimitive_eq T A₀ A₁ v ell t).trans hz
  have he := hleft (show (0 : ℝ) ∈ Icc (0 : ℝ) (t : ℝ) from ⟨le_rfl,t.property.1⟩)
  apply hv
  simpa only [g,solutionPrimitive,intervalIntegral.integral_same,add_zero] using he


omit [CompleteSpace E] in
/-- Evaluation commutes with every parameter derivative of a smooth
path-valued curve. -/
lemma iteratedDeriv_evaluation (T : ℝ≥0) (f : ℝ → Path T E) (hf : ContDiff ℝ ⊤ f)
    (n : ℕ) (t : Time T) (ell : ℝ) :
    iteratedDeriv n (fun l => f l t) ell = (iteratedDeriv n f ell) t := by
  induction n generalizing ell with
  | zero => rfl
  | succ n ih =>
    have he : iteratedDeriv n (fun l => f l t) = fun l => (iteratedDeriv n f l) t := funext ih
    rw [iteratedDeriv_succ,he]
    have hd : HasDerivAt (iteratedDeriv n f) (iteratedDeriv (n+1) f ell) ell := by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv n (by simp) ell).hasDerivAt
    exact ((ContinuousMap.evalCLM ℝ t).hasFDerivAt.comp_hasDerivAt ell hd).deriv

omit [CompleteSpace E] in
/-- All classical parameter jets are jointly continuous in parameter and
time, not merely pointwise smooth at each fixed time. -/
lemma joint_continuous_parameter_jets (T : ℝ≥0) (f : ℝ → Path T E) (hf : ContDiff ℝ ⊤ f) (n : ℕ) :
    Continuous (fun p : ℝ × Time T => iteratedDeriv n (fun l => f l p.2) p.1) := by
  have hi : Continuous (iteratedDeriv n f) := hf.continuous_iteratedDeriv n (by simp)
  have heval : Continuous (fun p : ℝ × Time T => (iteratedDeriv n f p.1) p.2) :=
    continuous_eval.comp ((hi.comp continuous_fst).prodMk continuous_snd)
  simpa only [iteratedDeriv_evaluation T f hf n] using heval

end SineBetaBKT.SmoothLinearVolterra

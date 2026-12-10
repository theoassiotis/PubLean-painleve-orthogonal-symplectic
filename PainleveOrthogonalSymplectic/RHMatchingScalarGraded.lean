module

public import PainleveOrthogonalSymplectic.RHMatchingGradedTruncation
public import PainleveOrthogonalSymplectic.RHModelSigmaGradedProjection
import Mathlib.Tactic

/-! Continuous-map expansions for the scalar factors of the actual matching
matrix. The compact parameter is the angular circle in the application. -/

open Complex Set
open scoped Classical Matrix Matrix.Norms.Operator Topology

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- Exponential of a continuous spectral multiplier times the real time. -/
def matchingContinuousExp (w : C(X, ℂ)) (x : ℝ) : C(X, ℂ) :=
  ⟨fun t => Complex.exp ((x : ℂ) * w t),
    Complex.continuous_exp.comp (continuous_const.mul w.continuous)⟩

def matchingContinuousExpCoeff (w : C(X, ℂ)) (k l : ℕ) : C(X, ℂ) :=
  if l = 0 then ⟨fun t => w t ^ k / (k.factorial : ℂ),
    (w.continuous.pow k).div_const _⟩ else 0

omit [CompactSpace X] in
@[simp]
theorem matchingContinuousExpCoeff_zero (w : C(X, ℂ)) :
    matchingContinuousExpCoeff w 0 0 = 1 := by
  ext t
  simp [matchingContinuousExpCoeff]

theorem hasMatchingGradedExpansion_continuousExp (w : C(X, ℂ)) (q : ℝ → ℝ)
    {δ : ℝ} (hδ : δ ≤ 1) :
    HasMatchingGradedExpansion (Ioc 0 δ) id q (matchingContinuousExp w)
      (matchingContinuousExpCoeff w) := by
  intro n
  let B := ‖w‖
  refine ⟨B^(n+1)*Real.exp B,by dsimp only [B]; positivity,fun x hx => ?_⟩
  rw [matchingGradedPolynomial_eq_sum]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro t
  have hpoly : (∑ d ∈ Finset.range (n+1), ∑ l ∈ Finset.range (d+1),
      (x^(d-l)*q x^l) • matchingContinuousExpCoeff w d l) t =
      ∑ d ∈ Finset.range (n+1), ((x:ℂ)*w t)^d/(d.factorial:ℂ) := by
    simp only [ContinuousMap.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro d _
    rw [Finset.sum_eq_single 0]
    · simp only [matchingContinuousExpCoeff, ite_true, Nat.sub_zero, pow_zero, mul_one,
        Complex.real_smul, Complex.ofReal_pow, mul_pow, mul_div_assoc]
      rfl
    · intro l hl hne
      simp [matchingContinuousExpCoeff, hne]
    · intro h
      exact (h (Finset.mem_range.mpr (Nat.zero_lt_succ d))).elim
  change ‖Complex.exp ((x:ℂ)*w t) -
     (∑ d ∈ Finset.range (n+1), ∑ l ∈ Finset.range (d+1),
      (x^(d-l)*q x^l) • matchingContinuousExpCoeff w d l) t‖ ≤ _
  rw [hpoly]
  have hnorm : ‖w t‖ ≤ B := ContinuousMap.norm_coe_le_norm _ _
  have hx₁ : x ≤ 1 := hx.2.trans hδ
  have harg : ‖(x:ℂ)*w t‖ ≤ B := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hx.1.le]
    exact (mul_le_mul_of_nonneg_right hx₁ (norm_nonneg (w t))).trans (by simpa using hnorm)
  have hbase : ‖(x:ℂ)*w t‖ ≤ B * max |x| |q x| := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    exact mul_le_mul hnorm (le_max_left |x| |q x|) (abs_nonneg x) (norm_nonneg w)
  refine (Complex.norm_exp_sub_sum_le_norm_mul_exp _ _).trans ?_
  calc
    _ ≤ (B * max |x| |q x|)^(n+1) * Real.exp B := by
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbase _) (Real.exp_le_exp.mpr harg)
        (Real.exp_pos _).le (by positivity)
    _ = _ := by simp only [id_eq]; rw [mul_pow]; ring

/-- The constant function with a supplied complex value, as a real
continuous linear map. -/
def matchingContinuousConstCLM : ℂ →L[ℝ] C(X, ℂ) :=
  (ContinuousLinearMap.id ℝ ℂ).smulRight (1 : C(X, ℂ))

omit [CompactSpace X] in
@[simp]
theorem matchingContinuousConstCLM_apply (z : ℂ) (t : X) :
    matchingContinuousConstCLM z t = z := by
  change z • (1 : ℂ) = z
  exact smul_eq_mul z 1 |>.trans (mul_one z)

/-- Removing the constant coefficient and the last mixed term converts the
scalar mass truncation into the graded convention. -/
theorem hasMatchingGradedExpansion_realMass (m q : ℝ → ℝ) (u v : ℕ → ℝ)
    {δ : ℝ} (hu : u 0 = 0)
    (hρ : ∀ x ∈ Ioc 0 δ, max |x| |q x| ≤ 1)
    (h : ∀ n : ℕ, ∃ K ≥ (0:ℝ), ∀ x ∈ Ioc 0 δ,
      |m x - ∑ k ∈ Finset.range (n+1), (u k*x^k + v k*x^k*q x)| ≤
        K*x^(n+1)*(1+|q x|)) :
    HasMatchingGradedExpansion (Ioc 0 δ) id q m
      (matchingGradedLinearCoefficients (fun k => u (k+1)) v) := by
  apply hasMatchingGradedExpansion_of_first_order (fun k => u (k+1)) v hρ
  intro M
  obtain ⟨K,hK,hBound⟩ := h (M+1)
  refine ⟨2*K+|v (M+1)|, by positivity,fun x hx => ?_⟩
  let ρ := max |x| |q x|
  have hxρ : x ≤ ρ := (le_abs_self x).trans (le_max_left _ _)
  have hqρ : |q x| ≤ ρ := le_max_right _ _
  have hq1 : |q x| ≤ 1 := hqρ.trans (hρ x hx)
  let P : ℝ := ∑ k ∈ Finset.range (M+1), (x^(k+1)*u (k+1) + x^k*q x*v k)
  let Q : ℝ := ∑ k ∈ Finset.range (M+1+1), (u k*x^k + v k*x^k*q x)
  let E : ℝ := v (M+1)*x^(M+1)*q x
  have hQ : Q = P+E := by
    unfold Q P E
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_range_succ' (f := fun k => u k*x^k),
      Finset.sum_range_succ (f := fun k => v k*x^k*q x)]
    rw [hu, zero_mul, add_zero, ← add_assoc]
    have hU : (∑ k ∈ Finset.range (M+1), u (k+1)*x^(k+1)) =
        ∑ k ∈ Finset.range (M+1), x^(k+1)*u (k+1) :=
      Finset.sum_congr rfl (fun k _ => by ring)
    have hV : (∑ k ∈ Finset.range (M+1), v k*x^k*q x) =
        ∑ k ∈ Finset.range (M+1), x^k*q x*v k :=
      Finset.sum_congr rfl (fun k _ => by ring)
    rw [hU,hV]
  change ‖m x-P‖ ≤ _
  rw [Real.norm_eq_abs, ← show m x-Q+E = m x-P by rw [hQ]; ring]
  have hE : |E| ≤ |v (M+1)| * ρ^(M+2) := by
    dsimp only [E]
    rw [abs_mul, abs_mul, abs_pow, abs_of_pos hx.1, mul_assoc, pow_succ ρ]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ hx.1.le hxρ _) hqρ (abs_nonneg _) (by positivity))
      (abs_nonneg _)
  have hQ' : |m x-Q| ≤ (2*K)*ρ^(M+2) := by
    refine (hBound x hx).trans ?_
    calc
      _ ≤ K*ρ^(M+2)*2 := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxρ _) hK) (by linarith)
        (by positivity) (by positivity)
      _ = _ := by ring
  refine (abs_add_le _ _).trans ((add_le_add hQ' hE).trans_eq ?_)
  change _ = (2*K+|v (M+1)|)*ρ^(M+2)
  ring

/-- An integral raises the ordinary degree of both scalar families. In
total degree, the last mixed term is therefore part of the remainder. -/
theorem hasMatchingGradedExpansion_shifted_mixed
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (u v : ℕ → E) (q : ℝ → ℝ) {δ : ℝ}
    (hρ : ∀ x ∈ Ioc 0 δ, max |x| |q x| ≤ 1)
    (h : ∀ M : ℕ, ∃ K ≥ (0:ℝ), ∀ x ∈ Ioc 0 δ,
      ‖f x - ∑ k ∈ Finset.range (M+1), (x^(k+1):ℝ) • (u k+q x • v k)‖ ≤
        K*x^(M+2)*(1+|q x|)) :
    HasMatchingGradedExpansion (Ioc 0 δ) id q f
      (matchingGradedLinearCoefficients u (fun k => if k=0 then 0 else v (k-1))) := by
  apply hasMatchingGradedExpansion_of_first_order u (fun k => if k=0 then 0 else v (k-1)) hρ
  intro M
  obtain ⟨K,hK,hBound⟩ := h M
  refine ⟨2*K+‖v M‖, by positivity,fun x hx => ?_⟩
  let ρ := max |x| |q x|
  have hxρ : x ≤ ρ := (le_abs_self x).trans (le_max_left _ _)
  have hqρ : |q x| ≤ ρ := le_max_right _ _
  have hq1 : |q x| ≤ 1 := hqρ.trans (hρ x hx)
  let P : E := ∑ k ∈ Finset.range (M+1), ((x^(k+1):ℝ) • u k +
    (x^k*q x) • (if k=0 then 0 else v (k-1)))
  let Q : E := ∑ k ∈ Finset.range (M+1), (x^(k+1):ℝ) • (u k+q x • v k)
  let E₀ : E := (x^(M+1)*q x) • v M
  have hQ : Q = P+E₀ := by
    unfold Q P E₀
    simp_rw [smul_add,smul_smul,Finset.sum_add_distrib]
    rw [Finset.sum_range_succ (f := fun k => (x^(k+1)*q x) • v k),
      Finset.sum_range_succ' (f := fun k : ℕ => (x^k*q x) • (if k=0 then (0:E) else v (k-1)))]
    simp [add_assoc]
  change ‖f x-P‖ ≤ _
  rw [← show f x-Q+E₀ = f x-P by rw [hQ]; abel]
  have hE : ‖E₀‖ ≤ ‖v M‖*ρ^(M+2) := by
    dsimp only [E₀]
    rw [norm_smul,norm_mul,norm_pow,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hx.1,pow_succ ρ]
    rw [mul_comm ‖v M‖]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ hx.1.le hxρ _) hqρ (abs_nonneg _) (by positivity)) (norm_nonneg _)
  have hQ' : ‖f x-Q‖ ≤ (2*K)*ρ^(M+2) := by
    refine (hBound x hx).trans ?_
    calc
      _ ≤ K*ρ^(M+2)*2 := mul_le_mul
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.1.le hxρ _) hK) (by linarith)
        (by positivity) (by positivity)
      _ = _ := by ring
  refine (norm_add_le _ _).trans ((add_le_add hQ' hE).trans_eq ?_)
  change _ = (2*K+‖v M‖)*ρ^(M+2)
  ring

end PainleveOrthogonalSymplectic

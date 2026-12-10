module

public import PainleveOrthogonalSymplectic.RHMatchingGradedNeumann
import all PainleveOrthogonalSymplectic.RHMatchingGradedNeumann
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic

/-! The input matching symbol is linear in its second small quantity.
Its Neumann coefficient is a graded sum of iterated bilinear operations.
The lowest nonzero degree grows with the number of operations. -/

open Finset
open scoped BigOperators

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

open private matchingGradedProduct_zero_below from PainleveOrthogonalSymplectic.RHMatchingGradedNeumann

variable {ι E S V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Coefficients of the matching symbol before taking products. A positive
first-variable term contributes at `(k+1,0)` and a term linear in the second
variable contributes at `(k+1,1)`. -/
def matchingGradedLinearCoefficients (A B : ℕ → E) : ℕ → ℕ → E
  | 0, _ => 0
  | k + 1, 0 => A k
  | k + 1, 1 => B k
  | _ + 1, _ + 2 => 0

omit [NormedSpace ℝ E] in
@[simp]
theorem matchingGradedLinearCoefficients_zero (A B : ℕ → E) (l : ℕ) :
    matchingGradedLinearCoefficients A B 0 l = 0 := rfl

/-- The common coefficients encode the input expansion in its usual form. -/
theorem matchingGradedPolynomial_linearCoefficients (A B : ℕ → E) (M : ℕ) (p q : ℝ) :
    matchingGradedPolynomial (matchingGradedLinearCoefficients A B) (M+1) p q =
      ∑ k ∈ range (M+1), (p^(k+1) • A k + (p^k*q) • B k) := by
  rw [matchingGradedPolynomial_eq_sum, sum_range_succ']
  simp only [matchingGradedLinearCoefficients_zero,smul_zero,sum_const_zero,add_zero]
  apply sum_congr rfl
  intro k _
  rw [show k+1+1=k+2 by omega, sum_range_succ',sum_range_succ']
  simp [matchingGradedLinearCoefficients,mul_one,add_comm]

variable {W : Set ι} {p q : ι → ℝ}

/-- A uniform first-order-in-`q` matching expansion on `W` splits into the
graded coefficient family, including the constant-order estimate. -/
theorem hasMatchingGradedExpansion_of_first_order {f : ι → E} (A B : ℕ → E)
    (hρ : ∀ t ∈ W, max |p t| |q t| ≤ 1)
    (h : ∀ M : ℕ, ∃ C ≥ (0 : ℝ), ∀ t ∈ W,
      ‖f t - ∑ k ∈ range (M+1), ((p t)^(k+1) • A k + ((p t)^k * q t) • B k)‖ ≤
        C * (max |p t| |q t|)^(M+2)) :
    HasMatchingGradedExpansion W p q f (matchingGradedLinearCoefficients A B) := by
  intro n
  cases n with
  | zero =>
    obtain ⟨C,hC,hB⟩ := h 0
    refine ⟨C + ‖A 0‖ + ‖B 0‖,by positivity,fun t ht => ?_⟩
    simp only [matchingGradedPolynomial_zero,matchingGradedLinearCoefficients_zero,sub_zero,zero_add,pow_one]
    let ρ := max |p t| |q t|
    have hρ₀ : 0 ≤ ρ := (abs_nonneg _).trans (le_max_left _ _)
    have hρ₁ : ρ ≤ 1 := hρ t ht
    have hErr : ‖f t - (p t • A 0 + q t • B 0)‖ ≤ C * ρ^2 := by
      simpa only [zero_add,range_one,sum_singleton,pow_one,pow_zero,one_mul] using hB t ht
    calc
      _ ≤ ‖f t - (p t • A 0 + q t • B 0)‖ + ‖p t • A 0 + q t • B 0‖ := by
        simpa only [sub_add_cancel] using norm_add_le (f t - (p t • A 0 + q t • B 0)) (p t • A 0 + q t • B 0)
      _ ≤ C * ρ^2 + (ρ * ‖A 0‖ + ρ * ‖B 0‖) := by
        apply add_le_add hErr
        refine (norm_add_le _ _).trans ?_
        simp only [norm_smul,Real.norm_eq_abs]
        exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      _ ≤ C * ρ + (ρ * ‖A 0‖ + ρ * ‖B 0‖) := add_le_add
          (mul_le_mul_of_nonneg_left ((pow_le_pow_of_le_one hρ₀ hρ₁ (by omega : 1 ≤ 2)).trans_eq (pow_one _)) hC)
          le_rfl
      _ = _ := by change _ = _ * ρ; ring
  | succ M =>
    obtain ⟨C,hC,hB⟩ := h M
    refine ⟨C,hC,fun t ht => ?_⟩
    rw [matchingGradedPolynomial_linearCoefficients]
    exact hB t ht

/-- Omit the constant degree for a family with zero constant coefficient. -/
theorem matchingGradedPolynomial_eq_sum_positive {f : ℕ → ℕ → E} (hf : f 0 0 = 0)
    (n : ℕ) (p q : ℝ) :
    matchingGradedPolynomial f n p q =
      ∑ d ∈ Icc 1 n, ∑ l ∈ range (d + 1), (p^(d-l)*q^l) • f d l := by
  classical
  rw [matchingGradedPolynomial_eq_sum, ← show ((range (n+1)).filter (fun d => 0 < d)) = Icc 1 n by
    ext d; simp only [mem_Icc, mem_filter, mem_range]; omega, sum_filter]
  apply sum_congr rfl
  intro d _
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [hf]
  · simp only [hd, ite_true]

/-- The iterate of the bounded circle operator on the constant vector. -/
def matchingNeumannPower (B : E →L[ℝ] S →L[ℝ] S) (Δ : E) (v : S) : ℕ → S
  | 0 => v
  | k + 1 => B Δ (matchingNeumannPower B Δ v k)

theorem matchingNeumannPower_eq_pow (B : E →L[ℝ] S →L[ℝ] S) (Δ : E) (v : S) (k : ℕ) :
    matchingNeumannPower B Δ v k = (B Δ ^ k) v := by
  induction k with
  | zero => simp [matchingNeumannPower]
  | succ k ih => simp [matchingNeumannPower, ih, pow_succ']

/-- The coefficient family of the `k`-th Neumann-power term. -/
def matchingNeumannPowerCoefficients (B : E →L[ℝ] S →L[ℝ] S) (v : S)
    (c : ℕ → ℕ → E) : ℕ → ℕ → ℕ → S
  | 0 => matchingGradedConstant v
  | k + 1 => matchingGradedProduct B c (matchingNeumannPowerCoefficients B v c k)

private theorem matchingNeumannPowerCoefficients_zero_below (B : E →L[ℝ] S →L[ℝ] S)
    (v : S) {c : ℕ → ℕ → E} (hc : c 0 0 = 0) (k : ℕ) :
    ∀ d < k, ∀ l ≤ d, matchingNeumannPowerCoefficients B v c k d l = 0 := by
  induction k with
  | zero => exact fun d hd => (Nat.not_lt_zero d hd).elim
  | succ k ih =>
    intro d hd l _
    apply matchingGradedProduct_zero_below B (r := 1) (s := k) _ ih (by omega) l
    intro j hj m hm
    have hj0 : j = 0 := by omega
    have hm0 : m = 0 := by omega
    rwa [hj0,hm0]

private theorem hasMatchingGradedExpansion_neumannPower {f : ι → E} {c : ℕ → ℕ → E}
    (hf : HasMatchingGradedExpansion W p q f c) (hρ : ∀ t ∈ W, max |p t| |q t| ≤ 1)
    (B : E →L[ℝ] S →L[ℝ] S) (v : S) (k : ℕ) :
    HasMatchingGradedExpansion W p q (fun t => matchingNeumannPower B (f t) v k)
      (matchingNeumannPowerCoefficients B v c k) := by
  induction k with
  | zero => exact hasMatchingGradedExpansion_const W p q v
  | succ k ih => exact hf.bilinear ih B hρ

private theorem hasMatchingGradedExpansion_finset_sum {β : Type*} {v : β → ι → V}
    {c : β → ℕ → ℕ → V} (h : ∀ j, HasMatchingGradedExpansion W p q (v j) (c j)) (s : Finset β) :
    HasMatchingGradedExpansion W p q (fun t => ∑ j ∈ s, v j t) (fun d l => ∑ j ∈ s, c j d l) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨0,le_rfl,fun _ _ => by simp [matchingGradedPolynomial]⟩
  | insert j s hj ih => simpa only [sum_insert hj] using (h j).add ih

/-- Every finite Neumann coefficient is approximated to total degree `M+1`
by one common family. The symbol and the bounded bilinear operations are
actual Banach-space inputs. No algebraic relation between `p` and `q` is needed. -/
theorem exists_norm_finiteNeumann_sub_graded_le {f : ι → E} {c : ℕ → ℕ → E}
    (hf : HasMatchingGradedExpansion W p q f c) (hc : c 0 0 = 0)
    (hρ : ∀ t ∈ W, max |p t| |q t| ≤ 1)
    (B : E →L[ℝ] S →L[ℝ] S) (J : E →L[ℝ] S →L[ℝ] V) (v : S) :
    ∃ T : ℕ → ℕ → V, T 0 0 = 0 ∧ ∀ M : ℕ, ∃ C ≥ (0 : ℝ), ∀ t ∈ W,
      ‖(∑ k ∈ range (M+1), J (f t) (matchingNeumannPower B (f t) v k)) -
        matchingGradedPolynomial T (M+1) (p t) (q t)‖ ≤ C * (max |p t| |q t|)^(M+2) := by
  let D (k : ℕ) := matchingGradedProduct J c (matchingNeumannPowerCoefficients B v c k)
  let T (d l : ℕ) := ∑ k ∈ range d, D k d l
  refine ⟨T,by simp [T],fun M => ?_⟩
  have hTerms (k : ℕ) : HasMatchingGradedExpansion W p q
      (fun t => J (f t) (matchingNeumannPower B (f t) v k)) (D k) :=
    hf.bilinear (hasMatchingGradedExpansion_neumannPower hf hρ B v k) J hρ
  obtain ⟨C,hC,hB⟩ := hasMatchingGradedExpansion_finset_sum hTerms (range (M+1)) (M+1)
  refine ⟨C,hC,fun t ht => ?_⟩
  have he : matchingGradedPolynomial (fun d l => ∑ k ∈ range (M+1), D k d l) (M+1) (p t) (q t) =
      matchingGradedPolynomial T (M+1) (p t) (q t) := by
    unfold matchingGradedPolynomial
    apply sum_congr rfl
    intro i hi
    congr 1
    symm
    apply sum_subset (range_mono (mem_matchingGradedIndices.mp hi).1)
    intro k _ hk
    apply matchingGradedProduct_zero_below J (r := 1) (s := k) _
      (matchingNeumannPowerCoefficients_zero_below B v hc k) (by rw [mem_range] at hk; omega) i.2
    intro d hd l hl
    have hd0 : d = 0 := by omega
    have hl0 : l = 0 := by omega
    rwa [hd0,hl0]
  rw [← he]
  exact hB t ht

end PainleveOrthogonalSymplectic

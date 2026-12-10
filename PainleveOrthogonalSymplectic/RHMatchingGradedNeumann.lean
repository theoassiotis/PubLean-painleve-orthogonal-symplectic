module

public import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

/-! An expansion in the two small real quantities of the fixed-circle
matching problem. Total degree controls the norm of each monomial, so the
same coefficient families apply to every truncation order. -/

open Finset
open scoped BigOperators

@[expose] public noncomputable section
namespace PainleveOrthogonalSymplectic

variable {ι E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Indices are the total degree and the degree in the second variable. -/
def matchingGradedIndices (n : ℕ) : Finset (ℕ × ℕ) :=
  ((range (n + 1)) ×ˢ (range (n + 1))).filter fun i => i.2 ≤ i.1

@[simp]
theorem mem_matchingGradedIndices {n : ℕ} {i : ℕ × ℕ} :
    i ∈ matchingGradedIndices n ↔ i.1 ≤ n ∧ i.2 ≤ i.1 := by
  simp only [matchingGradedIndices, mem_filter, mem_product, mem_range]
  omega

def matchingMonomial (p q : ℝ) (i : ℕ × ℕ) : ℝ := p ^ (i.1 - i.2) * q ^ i.2

/-- Evaluate the polynomial with total degree at most `n`. -/
def matchingGradedPolynomial (c : ℕ → ℕ → E) (n : ℕ) (p q : ℝ) : E :=
  ∑ i ∈ matchingGradedIndices n, matchingMonomial p q i • c i.1 i.2

/-- A full expansion on a fixed window. The error may depend on the
truncation order, but the window and coefficient family are common. -/
def HasMatchingGradedExpansion (W : Set ι) (p q : ι → ℝ) (f : ι → E) (c : ℕ → ℕ → E) : Prop :=
  ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ t ∈ W,
    ‖f t - matchingGradedPolynomial c n (p t) (q t)‖ ≤ C * (max |p t| |q t|) ^ (n + 1)

private theorem matchingGradedIndices_zero : matchingGradedIndices 0 = {(0, 0)} := by
  ext i
  rcases i with ⟨d,l⟩
  simp only [mem_matchingGradedIndices, mem_singleton, Prod.mk.injEq]
  omega

@[simp]
theorem matchingGradedPolynomial_zero (c : ℕ → ℕ → E) (p q : ℝ) :
    matchingGradedPolynomial c 0 p q = c 0 0 := by
  simp [matchingGradedPolynomial, matchingGradedIndices_zero, matchingMonomial]

/-- The double sum over total degree and second-variable degree. -/
theorem matchingGradedPolynomial_eq_sum (c : ℕ → ℕ → E) (n : ℕ) (p q : ℝ) :
    matchingGradedPolynomial c n p q =
      ∑ d ∈ range (n + 1), ∑ l ∈ range (d + 1), (p^(d-l)*q^l) • c d l := by
  classical
  rw [matchingGradedPolynomial, matchingGradedIndices, sum_filter, sum_product]
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter]
  congr 1
  ext l
  simp only [mem_filter, mem_range]
  have hn := mem_range.mp hd
  omega

private theorem norm_matchingMonomial_le (p q : ℝ) {i : ℕ × ℕ} (hi : i.2 ≤ i.1) :
    ‖matchingMonomial p q i‖ ≤ (max |p| |q|) ^ i.1 := by
  rw [matchingMonomial, norm_mul, norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    _ ≤ (max |p| |q|) ^ (i.1 - i.2) * (max |p| |q|) ^ i.2 :=
      mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _)
        (pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _) (by positivity) (by positivity)
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hi]

private theorem norm_matchingGradedPolynomial_le (c : ℕ → ℕ → E) (n : ℕ) (p q : ℝ)
    (h : max |p| |q| ≤ 1) :
    ‖matchingGradedPolynomial c n p q‖ ≤ ∑ i ∈ matchingGradedIndices n, ‖c i.1 i.2‖ := by
  unfold matchingGradedPolynomial
  apply norm_sum_le_of_le _
  intro i hi
  rw [norm_smul]
  apply mul_le_of_le_one_left (norm_nonneg _)
  exact (norm_matchingMonomial_le p q (mem_matchingGradedIndices.mp hi).2).trans
    (pow_le_one₀ (le_trans (abs_nonneg _) (le_max_left _ _)) h)

def matchingIndexAdd (ij : (ℕ × ℕ) × (ℕ × ℕ)) : ℕ × ℕ :=
  (ij.1.1 + ij.2.1, ij.1.2 + ij.2.2)

private theorem matchingMonomial_add (p q : ℝ) {ij : (ℕ × ℕ) × (ℕ × ℕ)}
    (h₁ : ij.1.2 ≤ ij.1.1) (h₂ : ij.2.2 ≤ ij.2.1) :
    matchingMonomial p q (matchingIndexAdd ij) = matchingMonomial p q ij.1 * matchingMonomial p q ij.2 := by
  dsimp only [matchingIndexAdd, matchingMonomial]
  rw [show ij.1.1 + ij.2.1 - (ij.1.2 + ij.2.2) = (ij.1.1 - ij.1.2) + (ij.2.1 - ij.2.2) by omega,
    pow_add, pow_add]
  ring

/-- The coefficient at `(d,l)` of the graded product under a bounded
bilinear map. This convolution has no truncation parameter. -/
def matchingGradedProduct (B : E →L[ℝ] F →L[ℝ] G) (c : ℕ → ℕ → E) (e : ℕ → ℕ → F) (d l : ℕ) : G :=
  ∑ ij ∈ ((matchingGradedIndices d) ×ˢ (matchingGradedIndices d)).filter
      (fun ij => matchingIndexAdd ij = (d,l)),
    B (c ij.1.1 ij.1.2) (e ij.2.1 ij.2.2)

private theorem matchingGradedProduct_zero_below (B : E →L[ℝ] F →L[ℝ] G)
    {c : ℕ → ℕ → E} {e : ℕ → ℕ → F} {r s : ℕ}
    (hc : ∀ d < r, ∀ l ≤ d, c d l = 0) (he : ∀ d < s, ∀ l ≤ d, e d l = 0)
    {d : ℕ} (hd : d < r+s) (l : ℕ) : matchingGradedProduct B c e d l = 0 := by
  unfold matchingGradedProduct
  apply sum_eq_zero
  intro ij hij
  obtain ⟨hij,hSum⟩ := mem_filter.mp hij
  have h₁ := (mem_matchingGradedIndices.mp (mem_product.mp hij).1).2
  have h₂ := (mem_matchingGradedIndices.mp (mem_product.mp hij).2).2
  have hD := congrArg Prod.fst hSum
  change ij.1.1 + ij.2.1 = d at hD
  by_cases h : ij.1.1 < r
  · simp [hc _ h _ h₁]
  · simp [he _ (by omega) _ h₂]

private theorem matchingGradedProduct_fiber {n : ℕ} {i : ℕ × ℕ} (hi : i ∈ matchingGradedIndices n) :
    (((matchingGradedIndices n) ×ˢ (matchingGradedIndices n)).filter
        (fun ij => (matchingIndexAdd ij).1 ≤ n)).filter (fun ij => matchingIndexAdd ij = i) =
      ((matchingGradedIndices i.1) ×ˢ (matchingGradedIndices i.1)).filter (fun ij => matchingIndexAdd ij = i) := by
  have hn := (mem_matchingGradedIndices.mp hi).1
  ext ij
  simp only [mem_filter, mem_product, mem_matchingGradedIndices]
  by_cases h : matchingIndexAdd ij = i
  · simp only [h, and_true]
    have hD := congrArg Prod.fst h
    change ij.1.1 + ij.2.1 = i.1 at hD
    omega
  · simp [h]

private theorem bilinear_matchingGradedPolynomial_sub_product_le
    (B : E →L[ℝ] F →L[ℝ] G) (c : ℕ → ℕ → E) (e : ℕ → ℕ → F) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ p q : ℝ, max |p| |q| ≤ 1 →
      ‖B (matchingGradedPolynomial c n p q) (matchingGradedPolynomial e n p q) -
        matchingGradedPolynomial (matchingGradedProduct B c e) n p q‖ ≤ C * (max |p| |q|) ^ (n+1) := by
  classical
  let S := (matchingGradedIndices n) ×ˢ (matchingGradedIndices n)
  let L := S.filter fun ij => (matchingIndexAdd ij).1 ≤ n
  let H := S.filter fun ij => ¬ (matchingIndexAdd ij).1 ≤ n
  let U (ij : (ℕ × ℕ) × (ℕ × ℕ)) := B (c ij.1.1 ij.1.2) (e ij.2.1 ij.2.2)
  refine ⟨∑ ij ∈ H, ‖U ij‖, sum_nonneg (fun _ _ => norm_nonneg _), fun p q hpq => ?_⟩
  let V (ij : (ℕ × ℕ) × (ℕ × ℕ)) := matchingMonomial p q (matchingIndexAdd ij) • U ij
  have hFull : B (matchingGradedPolynomial c n p q) (matchingGradedPolynomial e n p q) = ∑ ij ∈ S, V ij := by
    simp only [matchingGradedPolynomial, map_sum, _root_.sum_apply, map_smul, smul_apply, S, sum_product]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro j hj
    rw [smul_sum]
    apply sum_congr rfl
    intro i hi
    rw [show V (i,j) = (matchingMonomial p q i * matchingMonomial p q j) • U (i,j) from
      congrArg (· • U (i,j)) (matchingMonomial_add p q (mem_matchingGradedIndices.mp hi).2
        (mem_matchingGradedIndices.mp hj).2)]
    simp only [U, mul_smul, smul_comm (matchingMonomial p q j) (matchingMonomial p q i)]
  have hLow : ∑ ij ∈ L, V ij = matchingGradedPolynomial (matchingGradedProduct B c e) n p q := by
    have hMaps (ij : (ℕ × ℕ) × (ℕ × ℕ)) (hij : ij ∈ L) : matchingIndexAdd ij ∈ matchingGradedIndices n := by
      obtain ⟨hS,hD⟩ := mem_filter.mp hij
      obtain ⟨h₁,h₂⟩ := mem_product.mp hS
      exact mem_matchingGradedIndices.mpr ⟨hD, Nat.add_le_add (mem_matchingGradedIndices.mp h₁).2
        (mem_matchingGradedIndices.mp h₂).2⟩
    rw [← sum_fiberwise_of_maps_to hMaps V, matchingGradedPolynomial]
    apply sum_congr rfl
    intro i hi
    rw [matchingGradedProduct, smul_sum, show L.filter (fun ij => matchingIndexAdd ij = i) = _ from
      matchingGradedProduct_fiber hi]
    apply sum_congr rfl
    intro ij hij
    simp only [V, (mem_filter.mp hij).2, U]
  rw [hFull, ← sum_filter_add_sum_filter_not S (fun ij => (matchingIndexAdd ij).1 ≤ n) V]
  change ‖(∑ ij ∈ L, V ij) + (∑ ij ∈ H, V ij) - _‖ ≤ _
  rw [hLow, add_sub_cancel_left, sum_mul]
  apply norm_sum_le_of_le _
  intro ij hij
  obtain ⟨hS,hD⟩ := mem_filter.mp hij
  obtain ⟨h₁,h₂⟩ := mem_product.mp hS
  have hp : 0 ≤ max |p| |q| := (abs_nonneg _).trans (le_max_left _ _)
  have hdeg : n+1 ≤ (matchingIndexAdd ij).1 := by omega
  change ‖matchingMonomial p q (matchingIndexAdd ij) • U ij‖ ≤ _
  rw [norm_smul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  exact (norm_matchingMonomial_le p q (Nat.add_le_add (mem_matchingGradedIndices.mp h₁).2
    (mem_matchingGradedIndices.mp h₂).2)).trans (pow_le_pow_of_le_one hp hpq hdeg)

/-- Coefficient family of a constant function. -/
def matchingGradedConstant (v : E) (d l : ℕ) : E := if d = 0 ∧ l = 0 then v else 0

@[simp]
theorem matchingGradedPolynomial_constant (v : E) (n : ℕ) (p q : ℝ) :
    matchingGradedPolynomial (matchingGradedConstant v) n p q = v := by
  classical
  unfold matchingGradedPolynomial
  have hn : (0,0) ∈ matchingGradedIndices n := by simp
  rw [sum_eq_single_of_mem (0,0) hn]
  · simp [matchingGradedConstant, matchingMonomial]
  · intro i _ hi
    rcases i with ⟨d,l⟩
    have he : ¬ (d = 0 ∧ l = 0) := fun ⟨hd,hl⟩ => hi (Prod.ext hd hl)
    simp [matchingGradedConstant, he]

theorem hasMatchingGradedExpansion_const (W : Set ι) (p q : ι → ℝ) (v : E) :
    HasMatchingGradedExpansion W p q (fun _ => v) (matchingGradedConstant v) := by
  exact fun n => ⟨0,le_rfl,fun t _ => by simp⟩

variable {W : Set ι} {p q : ι → ℝ} {f : ι → E} {g : ι → F}
  {c : ℕ → ℕ → E} {e : ℕ → ℕ → F}

/-- A bounded linear map acts on each coefficient of an expansion. -/
theorem HasMatchingGradedExpansion.map (hf : HasMatchingGradedExpansion W p q f c)
    (L : E →L[ℝ] F) :
    HasMatchingGradedExpansion W p q (fun t => L (f t)) (fun d l => L (c d l)) := by
  intro n
  obtain ⟨C,hC,hB⟩ := hf n
  refine ⟨‖L‖*C,by positivity,fun t ht => ?_⟩
  have hP : matchingGradedPolynomial (fun d l => L (c d l)) n (p t) (q t) =
      L (matchingGradedPolynomial c n (p t) (q t)) := by simp [matchingGradedPolynomial, map_sum]
  rw [hP,← map_sub,mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hB t ht) (norm_nonneg _))

/-- Addition on the same fixed window preserves both coefficient families. -/
theorem HasMatchingGradedExpansion.add (hf : HasMatchingGradedExpansion W p q f c)
    {g : ι → E} {e : ℕ → ℕ → E} (hg : HasMatchingGradedExpansion W p q g e) :
    HasMatchingGradedExpansion W p q (fun t => f t + g t) (fun d l => c d l + e d l) := by
  intro n
  obtain ⟨C,hC,hB⟩ := hf n
  obtain ⟨D,hD,hE⟩ := hg n
  refine ⟨C+D,by positivity,fun t ht => ?_⟩
  have hP : matchingGradedPolynomial (fun d l => c d l + e d l) n (p t) (q t) =
      matchingGradedPolynomial c n (p t) (q t) + matchingGradedPolynomial e n (p t) (q t) := by
    simp [matchingGradedPolynomial,smul_add,sum_add_distrib]
  rw [hP,add_sub_add_comm,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hB t ht) (hE t ht))

/-- A function with a graded expansion is uniformly bounded when the
monomials are evaluated at points of norm at most one. -/
theorem HasMatchingGradedExpansion.exists_norm_le (hf : HasMatchingGradedExpansion W p q f c)
    (hρ : ∀ t ∈ W, max |p t| |q t| ≤ 1) : ∃ C ≥ (0 : ℝ), ∀ t ∈ W, ‖f t‖ ≤ C := by
  obtain ⟨C,hC,hB⟩ := hf 0
  refine ⟨C + ‖c 0 0‖,by positivity,fun t ht => ?_⟩
  have h := hB t ht
  simp only [matchingGradedPolynomial_zero,zero_add,pow_one] at h
  calc
    _ ≤ ‖f t - c 0 0‖ + ‖c 0 0‖ := by simpa only [sub_add_cancel] using norm_add_le (f t - c 0 0) (c 0 0)
    _ ≤ C + ‖c 0 0‖ := add_le_add (h.trans (mul_le_of_le_one_right hC (hρ t ht))) le_rfl

/-- A graded expansion with zero constant coefficient is of first order. -/
theorem HasMatchingGradedExpansion.exists_norm_le_mul (hf : HasMatchingGradedExpansion W p q f c)
    (hc : c 0 0 = 0) : ∃ C ≥ (0 : ℝ), ∀ t ∈ W, ‖f t‖ ≤ C * max |p t| |q t| := by
  obtain ⟨C,hC,hB⟩ := hf 0
  exact ⟨C,hC,fun t ht => by simpa only [matchingGradedPolynomial_zero,hc,sub_zero,zero_add,pow_one] using hB t ht⟩

/-- Multilinear evaluation preserves full expansions. The product coefficients
are determined by their degree and are independent of the error order. -/
theorem HasMatchingGradedExpansion.bilinear (hf : HasMatchingGradedExpansion W p q f c)
    (hg : HasMatchingGradedExpansion W p q g e) (B : E →L[ℝ] F →L[ℝ] G)
    (hρ : ∀ t ∈ W, max |p t| |q t| ≤ 1) :
    HasMatchingGradedExpansion W p q (fun t => B (f t) (g t)) (matchingGradedProduct B c e) := by
  intro n
  obtain ⟨C,hC,hfB⟩ := hf n
  obtain ⟨D,hD,hgB⟩ := hg n
  obtain ⟨Lb,hLb,hgNorm⟩ := hg.exists_norm_le hρ
  obtain ⟨P,hP,hPBound⟩ := bilinear_matchingGradedPolynomial_sub_product_le B c e n
  let U := ∑ i ∈ matchingGradedIndices n, ‖c i.1 i.2‖
  have hU : 0 ≤ U := sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨‖B‖ * (C*Lb+U*D)+P,by positivity,fun t ht => ?_⟩
  let A := matchingGradedPolynomial c n (p t) (q t)
  let Q := matchingGradedPolynomial e n (p t) (q t)
  let ρ := (max |p t| |q t|)^(n+1)
  have hAn : ‖A‖ ≤ U := norm_matchingGradedPolynomial_le c n (p t) (q t) (hρ t ht)
  have hρ₀ : 0 ≤ ρ := by dsimp only [ρ]; positivity
  have hBody : ‖B (f t) (g t) - B A Q‖ ≤ ‖B‖ * (C*Lb+U*D) * ρ := by
    have heq : B (f t) (g t) - B A Q = B (f t - A) (g t) + B A (g t - Q) := by
      simp only [map_sub,sub_apply]
      abel
    rw [heq]
    calc
      _ ≤ ‖B‖*‖f t-A‖*‖g t‖ + ‖B‖*‖A‖*‖g t-Q‖ :=
        (norm_add_le _ _).trans (add_le_add (B.le_opNorm₂ _ _) (B.le_opNorm₂ _ _))
      _ ≤ ‖B‖*(C*ρ)*Lb + ‖B‖*U*(D*ρ) := add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left (hfB t ht) B.opNorm_nonneg) (hgNorm t ht)
          (norm_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hAn B.opNorm_nonneg) (hgB t ht)
          (norm_nonneg _) (by positivity))
      _ = _ := by ring
  exact ((norm_sub_le_norm_sub_add_norm_sub _ (B A Q) _).trans
    (add_le_add hBody (hPBound (p t) (q t) (hρ t ht)))).trans_eq (by rw [add_mul])

end PainleveOrthogonalSymplectic

import ExchangeableArrays.ApplicationStatements

/-! Coefficient bounds and operations for the shifted Hankel polynomial induction. -/

open Finset Polynomial
open scoped BigOperators

namespace ExchangeableArrays.HankelPolynomialInduction

noncomputable section

abbrev Coefficients := Proposal.FiniteCoefficients

/-- The coefficient of `t^a s^b N^c`, in the order used by the polynomial tower. -/
def coeff (P : Coefficients) (a b c : ℕ) : ℂ :=
  ((P.coeff a).coeff b).coeff c

/-- A monomial in time, parameter, and rank. -/
def monomial (a b c : ℕ) (z : ℂ) : Coefficients :=
  Polynomial.monomial a (Polynomial.monomial b (Polynomial.monomial c z))

/-- Bounds on time, parameter, and rank, with a separate time bound at the top rank. -/
def Bounds (T D L : ℕ) (P : Coefficients) : Prop :=
  ∀ a b c, coeff P a b c ≠ 0 → a ≤ T ∧ b ≤ D ∧ c ≤ D ∧ (c = D → a ≤ L)

private theorem coeff_add (P Q : Coefficients) (a b c : ℕ) :
    coeff (P + Q) a b c = coeff P a b c + coeff Q a b c := by
  simp [coeff]

private theorem coeff_monomial (a b c a' b' c' : ℕ) (z : ℂ) :
    coeff (monomial a b c z) a' b' c' =
      if a' = a ∧ b' = b ∧ c' = c then z else 0 := by
  by_cases ha : a' = a <;> by_cases hb : b' = b <;> by_cases hc : c' = c <;>
    simp [coeff, monomial, Polynomial.coeff_monomial, ha, hb, hc, Ne.symm]

theorem Bounds.zero (T D L : ℕ) : Bounds T D L 0 := by simp [Bounds, coeff]

theorem Bounds.add {T D L : ℕ} {P Q : Coefficients}
    (hP : Bounds T D L P) (hQ : Bounds T D L Q) : Bounds T D L (P + Q) := by
  intro a b c h
  rw [coeff_add] at h
  by_cases hp : coeff P a b c = 0
  · exact hQ a b c (by simpa [hp] using h)
  · exact hP a b c hp

theorem Bounds.monomial {T D L a b c : ℕ} {z : ℂ}
    (ha : a ≤ T) (hb : b ≤ D) (hc : c ≤ D) (hL : c = D → a ≤ L) :
    Bounds T D L (monomial a b c z) := by
  intro a' b' c' h
  rw [coeff_monomial] at h
  split at h
  next he =>
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨ha, hb, hc, hL⟩
  next => exact (h rfl).elim

private theorem coeff_monomial_mul_ite {R : Type*} [Semiring R] (P : Polynomial R)
    (k i : ℕ) (z : R) :
    (Polynomial.monomial k z * P).coeff i = if k ≤ i then z * P.coeff (i - k) else 0 := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul']
  split_ifs <;> simp

private theorem coeff_monomial_mul {P : Coefficients} {x y z a b c : ℕ} {v : ℂ}
    (ha : x ≤ a) (hb : y ≤ b) (hc : z ≤ c) :
    coeff (monomial x y z v * P) a b c = v * coeff P (a-x) (b-y) (c-z) := by
  unfold coeff monomial
  rw [coeff_monomial_mul_ite, ite_eq_left ha, coeff_monomial_mul_ite, ite_eq_left hb,
    coeff_monomial_mul_ite, ite_eq_left hc]

theorem Bounds.monomial_mul {T D L T' D' L' x y z : ℕ} {v : ℂ} {P : Coefficients}
    (hP : Bounds T' D' L' P) (hT : x + T' ≤ T)
    (hS : y + D' ≤ D) (hN : z + D' ≤ D) (hL : z + D' = D → x + L' ≤ L) :
    Bounds T D L (HankelPolynomialInduction.monomial x y z v * P) := by
  intro a b c hn
  have ha : x ≤ a := by
    by_contra h
    exact hn (by simp [coeff, HankelPolynomialInduction.monomial, coeff_monomial_mul_ite, h])
  have hb : y ≤ b := by
    by_contra h
    exact hn (by simp [coeff, HankelPolynomialInduction.monomial, coeff_monomial_mul_ite, ha, h])
  have hc : z ≤ c := by
    by_contra h
    exact hn (by simp [coeff, HankelPolynomialInduction.monomial, coeff_monomial_mul_ite, ha, hb, h])
  rw [coeff_monomial_mul ha hb hc] at hn
  obtain ⟨hTa, hSb, hNc, hLc⟩ := hP (a-x) (b-y) (c-z) (fun h => hn (by simp [h]))
  refine ⟨by omega, by omega, by omega, fun he => ?_⟩
  have h₁ := hL (by omega)
  have h₂ := hLc (by omega)
  omega

theorem Bounds.natDegree_time {T D L : ℕ} {P : Coefficients} (h : Bounds T D L P) :
    P.natDegree ≤ T := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro a ha
  ext b c
  change coeff P a b c = ((0 : Polynomial (Polynomial ℂ)).coeff b).coeff c
  simp only [Polynomial.coeff_zero]
  exact not_not.mp fun hne => (not_le_of_gt ha) (h a b c hne).1

theorem Bounds.natDegree_parameter {T D L : ℕ} {P : Coefficients} (h : Bounds T D L P)
    (a : ℕ) : (P.coeff a).natDegree ≤ D := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro b hb
  ext c
  change coeff P a b c = (0 : Polynomial ℂ).coeff c
  rw [Polynomial.coeff_zero]
  exact not_not.mp fun hne => (not_le_of_gt hb) (h a b c hne).2.1

theorem Bounds.natDegree_rank {T D L : ℕ} {P : Coefficients} (h : Bounds T D L P)
    (a b : ℕ) : ((P.coeff a).coeff b).natDegree ≤ D := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro c hc
  exact not_not.mp fun hne => (not_le_of_gt hc) (h a b c hne).2.2.1

theorem Bounds.coeff_top_rank_eq_zero {T D L : ℕ} {P : Coefficients}
    (h : Bounds T D L P) {a : ℕ} (ha : L < a) (b : ℕ) :
    coeff P a b D = 0 :=
  not_not.mp fun hne => (not_le_of_gt ha) ((h a b D hne).2.2.2 rfl)

/-- Evaluation of all variables at the rank, shape parameter, and time. -/
def evaluation (N S : ℕ) (t : ℝ) : Coefficients →+* ℂ :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom (Polynomial.evalRingHom (N : ℂ)) (S : ℂ)) (t : ℂ)

theorem evaluation_apply (N S : ℕ) (t : ℝ) (P : Coefficients) :
    evaluation N S t P = Proposal.evalFiniteCoefficients P N (S : ℂ) t := rfl

@[simp] theorem evaluation_monomial (N S a b c : ℕ) (t : ℝ) (z : ℂ) :
    evaluation N S t (monomial a b c z) = z * (N : ℂ)^c * (S : ℂ)^b * (t : ℂ)^a := by
  simp [evaluation, monomial, Polynomial.eval₂_monomial]

/-- A finite differential expansion with fixed grades and prescribed powers
of the time variable dividing each coefficient. The default imposes no
divisibility condition. -/
def HasExpansion (A : ℕ → ℕ → Prop) (G : ℕ → ℕ → ℕ → ℝ → ℂ)
    (W D M : ℕ) (f : ℕ → ℕ → ℝ → ℂ) (minTime : ℕ → ℕ := fun _ => 0) : Prop :=
  ∃ P : Fin (M + 1) → Coefficients,
    (∀ j, Bounds (W - 1) D (M - 1) (P j) ∧ (X : Coefficients)^minTime j.val ∣ P j) ∧
    ∀ N S : ℕ, 0 < N → A W S → ∀ t : ℝ, 0 < t →
      f N S t = ∑ j, evaluation N S t (P j) * G N S j.val t

/-- The coefficient of the derivative of order `j` contains the factor
`X^(j-1)`. At `j = 0`, the coefficient is the whole regular polynomial. -/
abbrev HasFactoredExpansion (A : ℕ → ℕ → Prop) (G : ℕ → ℕ → ℕ → ℝ → ℂ)
    (W D M : ℕ) (f : ℕ → ℕ → ℝ → ℂ) : Prop :=
  HasExpansion A G W D M f (fun j => j-1)

variable {A : ℕ → ℕ → Prop} {G : ℕ → ℕ → ℕ → ℝ → ℂ} {W D M : ℕ}
  {f g : ℕ → ℕ → ℝ → ℂ} {minTime : ℕ → ℕ}

theorem HasExpansion.congr (hf : HasExpansion A G W D M f minTime)
    (h : ∀ N S, 0 < N → A W S → ∀ t : ℝ, 0 < t → g N S t = f N S t) :
    HasExpansion A G W D M g minTime := by
  obtain ⟨P, hP, hF⟩ := hf
  exact ⟨P, hP, fun N S hN hS t ht => (h N S hN hS t ht).trans (hF N S hN hS t ht)⟩

theorem HasExpansion.zero : HasExpansion A G W D M (fun _ _ _ => 0) minTime := by
  refine ⟨fun _ => 0, fun _ => ⟨Bounds.zero _ _ _, dvd_zero _⟩, ?_⟩
  simp

theorem HasExpansion.add (hf : HasExpansion A G W D M f minTime)
    (hg : HasExpansion A G W D M g minTime) :
    HasExpansion A G W D M (fun N S t => f N S t + g N S t) minTime := by
  obtain ⟨P, hP, hF⟩ := hf
  obtain ⟨Q, hQ, hG⟩ := hg
  refine ⟨fun j => P j + Q j, fun j => ⟨(hP j).1.add (hQ j).1, dvd_add (hP j).2 (hQ j).2⟩, ?_⟩
  intro N S hN hS t ht
  change f N S t + g N S t = _
  rw [hF N S hN hS t ht, hG N S hN hS t ht]
  simp only [map_add, add_mul, Finset.sum_add_distrib]

theorem HasExpansion.sum {ι : Type*} {s : Finset ι} {f : ι → ℕ → ℕ → ℝ → ℂ}
    (h : ∀ i ∈ s, HasExpansion A G W D M (f i) minTime) :
    HasExpansion A G W D M (fun N S t => ∑ i ∈ s, f i N S t) minTime := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HasExpansion.zero (A := A) (G := G) (W := W) (D := D) (M := M)
      (minTime := minTime))
  | @insert i s hi ih =>
    have h₁ := h i (Finset.mem_insert_self i s)
    have h₂ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using h₁.add h₂

private theorem sum_extend_Fin {k l : ℕ} (h : k ≤ l) (f : Fin k → ℂ) :
    (∑ i : Fin l, if hi : i.val < k then f ⟨i.val, hi⟩ else 0) = ∑ i, f i := by
  let e : Fin k ↪ Fin l := Fin.castLEEmb h
  let g (i : Fin l) := if hi : i.val < k then f ⟨i.val, hi⟩ else 0
  change ∑ i, g i = _
  calc
    _ = ∑ i ∈ Finset.univ.map e, g i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      apply dite_eq_right
      intro hik
      exact hi (Finset.mem_map.mpr ⟨⟨i.val, hik⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    _ = ∑ i, g (e i) := Finset.sum_map _ _ _
    _ = ∑ i, f i := Finset.sum_congr rfl fun i _ => dite_eq_left i.isLt

/-- Multiply an expansion by a monomial, allowing its domain and grades to change. -/
theorem HasExpansion.monomial_mul {W' D' M' x y z : ℕ} {v : ℂ}
    (hf : HasExpansion A G W' D' M' f minTime) (hA : ∀ S, A W S → A W' S)
    (hM : M' ≤ M) (hT : x + (W' - 1) ≤ W - 1)
    (hS : y + D' ≤ D) (hN : z + D' ≤ D)
    (hL : z + D' = D → x + (M' - 1) ≤ M - 1) :
    HasExpansion A G W D M
      (fun N S t => (v * (N : ℂ)^z * (S : ℂ)^y * (t : ℂ)^x) * f N S t) minTime := by
  obtain ⟨P, hP, hF⟩ := hf
  let Q (j : Fin (M+1)) := if h : j.val < M'+1 then monomial x y z v * P ⟨j.val, h⟩ else 0
  refine ⟨Q, ?_, ?_⟩
  · intro j
    unfold Q
    split_ifs with hj
    · refine ⟨Bounds.monomial_mul (hP _).1 hT hS hN hL, ?_⟩
      rw [mul_comm (monomial x y z v)]
      exact (hP ⟨j.val, hj⟩).2.mul_right _
    · exact ⟨Bounds.zero _ _ _, dvd_zero _⟩
  · intro N S hNp hSp t ht
    change _ * f N S t = _
    rw [hF N S hNp (hA S hSp) t ht, Finset.mul_sum]
    rw [← sum_extend_Fin (Nat.succ_le_succ hM)]
    apply Finset.sum_congr rfl
    intro j _
    unfold Q
    split_ifs with hj
    · simp only [map_mul, evaluation_monomial, mul_assoc]
    · simp

end
end ExchangeableArrays.HankelPolynomialInduction

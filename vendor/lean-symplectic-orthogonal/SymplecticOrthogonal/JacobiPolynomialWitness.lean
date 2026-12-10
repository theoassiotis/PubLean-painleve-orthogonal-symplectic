module

public import SymplecticOrthogonal.Theorem1_6Assembly
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.BigOperators.Ring.List

/-! Monomial bounds for the Jacobi recurrence. The induction uses a common
denominator `t^W`; removing its common factor of `t` produces the
numerator in (7). The top-rank time bound is passed to (77). -/

open Filter Polynomial
open scoped BigOperators

@[expose] public noncomputable section

namespace SymplecticOrthogonal

structure JacobiRecurrenceMonomial where
  scalar : ℝ
  timePower : ℕ
  rankPower : ℕ
  firstShapePower : ℕ
  secondShapePower : ℕ
  derivativeOrder : ℕ

namespace JacobiRecurrenceMonomial

def eval (u : JacobiRecurrenceMonomial) (N : ℕ) (a b t : ℝ) (jet : ℕ → ℝ) : ℝ :=
  u.scalar * t ^ u.timePower * (N : ℝ) ^ u.rankPower *
    a ^ u.firstShapePower * b ^ u.secondShapePower * jet u.derivativeOrder

def multiply (c : ℝ) (i j r s : ℕ) (u : JacobiRecurrenceMonomial) : JacobiRecurrenceMonomial where
  scalar := c * u.scalar
  timePower := i + u.timePower
  rankPower := j + u.rankPower
  firstShapePower := r + u.firstShapePower
  secondShapePower := s + u.secondShapePower
  derivativeOrder := u.derivativeOrder

theorem eval_multiply (c : ℝ) (i j r s : ℕ) (u : JacobiRecurrenceMonomial)
    (N : ℕ) (a b t : ℝ) (jet : ℕ → ℝ) :
    (multiply c i j r s u).eval N a b t jet =
      (c * t ^ i * (N : ℝ) ^ j * a ^ r * b ^ s) * u.eval N a b t jet := by
  simp only [multiply, eval, pow_add]
  ring

/-- These are the degrees before cancelling the common time factor. The
top-rank time bound uses the derivative budget, which includes order-one insertions. -/
structure HasBounds (W D B : ℕ) (u : JacobiRecurrenceMonomial) : Prop where
  time_le : u.timePower ≤ W
  time_pos : 0 < W → 0 < u.timePower
  rank_le : u.rankPower ≤ 2 * D
  shape_le : u.firstShapePower + u.secondShapePower ≤ D
  derivative_le : u.derivativeOrder ≤ B
  derivative_le_time : u.derivativeOrder ≤ u.timePower
  top_time_le : u.rankPower = 2 * D → u.timePower ≤ B
  top_second_shape_zero : u.rankPower = 2 * D → u.secondShapePower = 0

theorem HasBounds.multiply {W D B W' D' B' : ℕ} {u : JacobiRecurrenceMonomial}
    (hu : HasBounds W' D' B' u) (c : ℝ) {i j r s : ℕ}
    (hTime : i + W' ≤ W) (hPos : 0 < W → 0 < W' ∨ 0 < i)
    (hRank : j + 2 * D' ≤ 2 * D) (hShape : r + s + D' ≤ D)
    (hDerivative : B' ≤ B) (hTop : j + 2 * D' = 2 * D → i + B' ≤ B)
    (hSecondShape : j + 2 * D' = 2 * D → s = 0) :
    HasBounds W D B (multiply c i j r s u) := by
  have hTopRank : j + u.rankPower = 2 * D → u.rankPower = 2 * D' ∧ j + 2 * D' = 2 * D := by
    intro hr
    have := hu.rank_le
    omega
  constructor
  · exact (Nat.add_le_add_left hu.time_le _).trans hTime
  · intro hw
    change 0 < i + u.timePower
    obtain h | h := hPos hw
    · have := hu.time_pos h
      omega
    · omega
  · exact (Nat.add_le_add_left hu.rank_le _).trans hRank
  · have := hu.shape_le
    change (r + u.firstShapePower) + (s + u.secondShapePower) ≤ D
    omega
  · exact hu.derivative_le.trans hDerivative
  · exact hu.derivative_le_time.trans (Nat.le_add_left _ _)
  · intro h
    obtain ⟨huRank, hTopRank⟩ := hTopRank h
    exact (Nat.add_le_add_left (hu.top_time_le huRank) _).trans (hTop hTopRank)
  · intro h
    obtain ⟨huRank, hTopRank⟩ := hTopRank h
    change s + u.secondShapePower = 0
    rw [hSecondShape hTopRank, hu.top_second_shape_zero huRank]

private def shapeCoefficient (u : JacobiRecurrenceMonomial) : MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.C u.scalar * MvPolynomial.X 0 ^ u.firstShapePower *
    MvPolynomial.X 1 ^ u.secondShapePower

private theorem totalDegree_shapeCoefficient (u : JacobiRecurrenceMonomial) :
    (shapeCoefficient u).totalDegree ≤ u.firstShapePower + u.secondShapePower := by
  unfold shapeCoefficient
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have h₁ : (MvPolynomial.C u.scalar * MvPolynomial.X (0 : Fin 2) ^ u.firstShapePower).totalDegree ≤
      u.firstShapePower := by
    simpa using MvPolynomial.totalDegree_mul (MvPolynomial.C u.scalar)
      (MvPolynomial.X (0 : Fin 2) ^ u.firstShapePower)
  simpa using Nat.add_le_add_right h₁ u.secondShapePower

def toJacobiCoefficient (u : JacobiRecurrenceMonomial) : JacobiCoefficient :=
  Polynomial.monomial (u.timePower - 1)
    (Polynomial.monomial u.rankPower
      (MvPolynomial.C u.scalar * MvPolynomial.X 0 ^ u.firstShapePower *
        MvPolynomial.X 1 ^ u.secondShapePower))

theorem eval_toJacobiCoefficient_mul_time (u : JacobiRecurrenceMonomial)
    (hu : 0 < u.timePower) (N : ℕ) (a b t : ℝ) (jet : ℕ → ℝ) :
    t * (evalJacobiCoefficient N a b u.toJacobiCoefficient).eval t * jet u.derivativeOrder =
      u.eval N a b t jet := by
  have htime : t * t ^ (u.timePower - 1) = t ^ u.timePower := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ u.timePower)]
  unfold toJacobiCoefficient evalJacobiCoefficient eval
  simp only [Polynomial.map_monomial, Polynomial.eval_monomial, RingHom.comp_apply,
    Polynomial.coe_evalRingHom, map_mul, map_pow, map_natCast, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Fin.val_zero, Fin.val_one, ite_true, Nat.one_ne_zero, ite_false]
  calc
    _ = u.scalar * (t * t ^ (u.timePower - 1)) * (N : ℝ) ^ u.rankPower *
        a ^ u.firstShapePower * b ^ u.secondShapePower * jet u.derivativeOrder := by ring
    _ = _ := by rw [htime]

theorem toJacobiCoefficient_time_degree {W D B : ℕ} {u : JacobiRecurrenceMonomial}
    (h : HasBounds W D B u) :
    u.toJacobiCoefficient.natDegree ≤ W - 1 := by
  exact (natDegree_monomial_le _).trans (Nat.sub_le_sub_right h.time_le _)

theorem toJacobiCoefficient_rank_degree {W D B : ℕ} {u : JacobiRecurrenceMonomial}
    (h : HasBounds W D B u) (j : ℕ) :
    (u.toJacobiCoefficient.coeff j).natDegree ≤ 2 * D := by
  unfold toJacobiCoefficient
  rw [coeff_monomial]
  split_ifs
  · exact (natDegree_monomial_le _).trans h.rank_le
  · simp

theorem toJacobiCoefficient_shape_degree {W D B : ℕ} {u : JacobiRecurrenceMonomial}
    (h : HasBounds W D B u) (j l : ℕ) :
    ((u.toJacobiCoefficient.coeff j).coeff l).totalDegree ≤ D := by
  change (((monomial (u.timePower - 1) (monomial u.rankPower (shapeCoefficient u))).coeff j).coeff l).totalDegree ≤ D
  rw [coeff_monomial]
  split_ifs with hj
  · rw [coeff_monomial]
    split_ifs
    · exact (totalDegree_shapeCoefficient u).trans h.shape_le
    · simp
  · simp

theorem toJacobiCoefficient_time_dvd {W D B : ℕ} {u : JacobiRecurrenceMonomial}
    (h : HasBounds W D B u) :
    X ^ (u.derivativeOrder - 1) ∣ u.toJacobiCoefficient := by
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  rw [toJacobiCoefficient, coeff_monomial_of_ne]
  have := h.derivative_le_time
  omega

theorem toJacobiCoefficient_top_coeff_zero {W D B : ℕ} {u : JacobiRecurrenceMonomial}
    (h : HasBounds W D B u) {j : ℕ} (hj : B - 1 < j) :
    ((u.toJacobiCoefficient.coeff j).coeff (2 * D)) = 0 := by
  rw [toJacobiCoefficient, coeff_monomial]
  by_cases ht : u.timePower - 1 = j
  · rw [ite_eq_left ht, coeff_monomial]
    have hne : u.rankPower ≠ 2 * D := by
      intro he
      have := h.top_time_le he
      omega
    simp [hne]
  · simp [ht]

theorem toJacobiCoefficient_rank_independent {W D B : ℕ} {u : JacobiRecurrenceMonomial}
    (h : HasBounds W D B u) : JacobiRankCoefficientIndependent (2*D) u.toJacobiCoefficient := by
  intro j a b
  unfold toJacobiCoefficient
  rw [coeff_monomial]
  split_ifs
  · rw [coeff_monomial]
    split_ifs with hRank
    · simp [h.top_second_shape_zero hRank]
    · simp
  · simp

end JacobiRecurrenceMonomial

abbrev JacobiMomentJets := ℕ → ℝ → ℝ → ℕ → ℝ → ℝ

/-- A finite linear combination of Laplace derivatives with graded monomial
coefficients. It is asserted at positive time on the Jacobi probability domain. -/
def JacobiMonomialExpansion (W D B : ℕ) (J : JacobiMomentJets)
    (F : ℕ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∃ terms : List JacobiRecurrenceMonomial,
    (∀ u ∈ terms, u.HasBounds W D B) ∧
    ∀ (N : ℕ) (a b t : ℝ), 0 < N → -1 < b → -1 < a → 0 < t →
      F N a b t = (terms.map (fun u => u.eval N a b t (fun m => J N a b m t))).sum

namespace JacobiMonomialExpansion

theorem congr {W D B : ℕ} {J : JacobiMomentJets} {F G : ℕ → ℝ → ℝ → ℝ → ℝ}
    (h : JacobiMonomialExpansion W D B J F)
    (hFG : ∀ (N : ℕ) (a b t : ℝ), 0 < N → -1 < b → -1 < a → 0 < t →
      G N a b t = F N a b t) :
    JacobiMonomialExpansion W D B J G := by
  obtain ⟨terms, hBounds, hEq⟩ := h
  exact ⟨terms, hBounds, fun N a b t hN hb ha ht => (hFG N a b t hN hb ha ht).trans
    (hEq N a b t hN hb ha ht)⟩

theorem add {W D B : ℕ} {J : JacobiMomentJets} {F G : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hF : JacobiMonomialExpansion W D B J F) (hG : JacobiMonomialExpansion W D B J G) :
    JacobiMonomialExpansion W D B J (fun N a b t => F N a b t + G N a b t) := by
  obtain ⟨xs, hx, hFx⟩ := hF
  obtain ⟨ys, hy, hGy⟩ := hG
  refine ⟨xs ++ ys, fun u hu => (List.mem_append.mp hu).elim (hx u) (hy u), ?_⟩
  intro N a b t hN hb ha ht
  dsimp only
  rw [List.map_append, List.sum_append, hFx N a b t hN hb ha ht, hGy N a b t hN hb ha ht]

theorem sum {W D B : ℕ} {J : JacobiMomentJets} {ι : Type*} {s : Finset ι}
    {F : ι → ℕ → ℝ → ℝ → ℝ → ℝ}
    (hF : ∀ i ∈ s, JacobiMonomialExpansion W D B J (F i)) :
    JacobiMonomialExpansion W D B J (fun N a b t => ∑ i ∈ s, F i N a b t) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨[], by simp, ?_⟩
      simp
  | insert i s hi ih =>
      refine (add (hF i (Finset.mem_insert_self _ _))
        (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))).congr ?_
      intro N a b t _ _ _ _
      exact Finset.sum_insert hi

theorem multiply {W D B W' D' B' : ℕ} {J : JacobiMomentJets} {F : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hF : JacobiMonomialExpansion W' D' B' J F) (c : ℝ) {i j r s : ℕ}
    (hTime : i + W' ≤ W) (hPos : 0 < W → 0 < W' ∨ 0 < i)
    (hRank : j + 2 * D' ≤ 2 * D) (hShape : r + s + D' ≤ D)
    (hDerivative : B' ≤ B) (hTop : j + 2 * D' = 2 * D → i + B' ≤ B)
    (hSecondShape : j + 2 * D' = 2 * D → s = 0) :
    JacobiMonomialExpansion W D B J
      (fun N a b t => (c * t ^ i * (N : ℝ) ^ j * a ^ r * b ^ s) * F N a b t) := by
  obtain ⟨terms, hBounds, hEq⟩ := hF
  refine ⟨terms.map (JacobiRecurrenceMonomial.multiply c i j r s), ?_, ?_⟩
  · intro u hu
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    exact (hBounds v hv).multiply _ hTime hPos hRank hShape hDerivative hTop hSecondShape
  · intro N a b t hN hb ha ht
    dsimp only
    rw [hEq N a b t hN hb ha ht, List.map_map]
    change _ = (terms.map (fun u =>
      (JacobiRecurrenceMonomial.multiply c i j r s u).eval N a b t
        (fun m => J N a b m t))).sum
    simp only [JacobiRecurrenceMonomial.eval_multiply, List.sum_map_mul_left]

private def coefficientsForJet (terms : List JacobiRecurrenceMonomial) (m : ℕ) :
    JacobiCoefficient :=
  ∑ i : Fin terms.length, if (terms.get i).derivativeOrder = m then
    (terms.get i).toJacobiCoefficient else 0

private theorem coefficientsForJet_eval_sum {W D B : ℕ}
    (terms : List JacobiRecurrenceMonomial)
    (hBounds : ∀ u ∈ terms, u.HasBounds W D B) (hW : 0 < W)
    (N : ℕ) (a b t : ℝ) (jet : ℕ → ℝ) :
    t * (∑ m : Fin (B + 1),
      (evalJacobiCoefficient N a b (coefficientsForJet terms m.val)).eval t * jet m.val) =
      (terms.map (fun u => u.eval N a b t jet)).sum := by
  have hEval (m : Fin (B + 1)) :
      (evalJacobiCoefficient N a b (coefficientsForJet terms m.val)).eval t =
        ∑ i : Fin terms.length, if (terms.get i).derivativeOrder = m.val then
          (evalJacobiCoefficient N a b (terms.get i).toJacobiCoefficient).eval t else 0 := by
    unfold coefficientsForJet evalJacobiCoefficient
    rw [Polynomial.map_sum, Polynomial.eval_finsetSum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [← List.ofFn_getElem_eq_map terms (fun u => u.eval N a b t jet), List.sum_ofFn]
  simp_rw [hEval, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  let u := terms.get i
  have hu := hBounds u (List.get_mem _ _)
  let m : Fin (B + 1) := ⟨u.derivativeOrder, Nat.lt_succ_iff.mpr hu.derivative_le⟩
  rw [Finset.sum_eq_single m]
  · change t * ((if u.derivativeOrder = m.val then
      (evalJacobiCoefficient N a b u.toJacobiCoefficient).eval t else 0) * jet m.val) =
      u.eval N a b t jet
    simpa only [m, ite_true, mul_assoc] using
      u.eval_toJacobiCoefficient_mul_time (hu.time_pos hW) N a b t jet
  · intro j _ hj
    have hne : u.derivativeOrder ≠ j.val := by
      intro he
      exact hj (Fin.ext he.symm)
    change t * ((if u.derivativeOrder = j.val then
      (evalJacobiCoefficient N a b u.toJacobiCoefficient).eval t else 0) * jet j.val) = 0
    simp [hne]
  · simp

/-- Convert a graded monomial expansion to the uniform polynomial
coefficients of (7), preserving both the time factors and the top-rank bound. -/
theorem to_polynomials_with_rank_independence {W D B : ℕ} {J : JacobiMomentJets} {F : ℕ → ℝ → ℝ → ℝ → ℝ}
    (h : JacobiMonomialExpansion W D B J (fun N a b t => t ^ W * F N a b t)) (hW : 0 < W) :
    ∃ A : Fin (B + 1) → JacobiCoefficient,
      (∀ m, (A m).natDegree ≤ W - 1 ∧
        (∀ j, ((A m).coeff j).natDegree ≤ 2 * D) ∧
        (∀ j l, (((A m).coeff j).coeff l).totalDegree ≤ D) ∧
        (Polynomial.X ^ (m.val - 1) ∣ A m) ∧
        (jacobiTopRankCoefficient (2 * D) (A m)).natDegree ≤ B - 1 ∧
        JacobiRankCoefficientIndependent (2 * D) (A m)) ∧
      ∀ (N : ℕ) (a b t : ℝ), 0 < N → -1 < b → -1 < a → 0 < t →
        (∑ m, (evalJacobiCoefficient N a b (A m)).eval t * J N a b m.val t) /
          t ^ (W - 1) = F N a b t := by
  obtain ⟨terms, hBounds, hEq⟩ := h
  refine ⟨fun m => coefficientsForJet terms m.val, ?_, ?_⟩
  · intro m
    unfold coefficientsForJet
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · apply natDegree_sum_le_of_forall_le
      intro i _
      split_ifs
      · exact JacobiRecurrenceMonomial.toJacobiCoefficient_time_degree
          (hBounds _ (List.get_mem _ _))
      · simp
    · intro j
      rw [finsetSum_coeff]
      apply natDegree_sum_le_of_forall_le
      intro i _
      split_ifs
      · exact JacobiRecurrenceMonomial.toJacobiCoefficient_rank_degree
          (hBounds _ (List.get_mem _ _)) j
      · simp
    · intro j l
      simp only [finsetSum_coeff]
      apply MvPolynomial.totalDegree_finsetSum_le
      intro i _
      split_ifs
      · exact JacobiRecurrenceMonomial.toJacobiCoefficient_shape_degree
          (hBounds _ (List.get_mem _ _)) j l
      · simp
    · rw [Polynomial.X_pow_dvd_iff]
      intro j hj
      rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro i _
      split_ifs with hi
      · have hp := JacobiRecurrenceMonomial.toJacobiCoefficient_time_dvd
          (hBounds _ (List.get_mem terms i))
        rw [hi, Polynomial.X_pow_dvd_iff] at hp
        exact hp _ hj
      · simp
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro j hj
      simp only [coeff_jacobiTopRankCoefficient, finsetSum_coeff]
      have hzero : (∑ i : Fin terms.length,
          ((if (terms.get i).derivativeOrder = m.val then
            (terms.get i).toJacobiCoefficient else 0).coeff j).coeff (2 * D)) = 0 := by
        apply Finset.sum_eq_zero
        intro i _
        split_ifs
        · exact JacobiRecurrenceMonomial.toJacobiCoefficient_top_coeff_zero
            (hBounds _ (List.get_mem _ _)) hj
        · simp
      rw [hzero, jacobiShapeAtZero_zero]
    · intro j a b
      simp only [finsetSum_coeff, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs
      · exact JacobiRecurrenceMonomial.toJacobiCoefficient_rank_independent
          (hBounds _ (List.get_mem terms i)) j a b
      · simp
  · intro N a b t hN hb ha ht
    have hSum := coefficientsForJet_eval_sum terms hBounds hW N a b t (fun m => J N a b m t)
    have hEq' := (hEq N a b t hN hb ha ht).trans hSum.symm
    dsimp only at hEq'
    have hpow : t * t ^ (W - 1) = t ^ W := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ W)]
    rw [← hpow, mul_assoc] at hEq'
    have hCleared := mul_left_cancel₀ ht.ne' hEq'
    exact (div_eq_iff (pow_ne_zero _ ht.ne')).mpr (by simpa only [mul_comm] using hCleared.symm)

theorem to_polynomials {W D B : ℕ} {J : JacobiMomentJets} {F : ℕ → ℝ → ℝ → ℝ → ℝ}
    (h : JacobiMonomialExpansion W D B J (fun N a b t => t ^ W * F N a b t)) (hW : 0 < W) :
    ∃ A : Fin (B + 1) → JacobiCoefficient,
      (∀ m, (A m).natDegree ≤ W - 1 ∧
        (∀ j, ((A m).coeff j).natDegree ≤ 2 * D) ∧
        (∀ j l, (((A m).coeff j).coeff l).totalDegree ≤ D) ∧
        (Polynomial.X ^ (m.val - 1) ∣ A m) ∧
        (jacobiTopRankCoefficient (2 * D) (A m)).natDegree ≤ B - 1) ∧
      ∀ (N : ℕ) (a b t : ℝ), 0 < N → -1 < b → -1 < a → 0 < t →
        (∑ m, (evalJacobiCoefficient N a b (A m)).eval t * J N a b m.val t) /
          t ^ (W - 1) = F N a b t := by
  obtain ⟨A, hA, hF⟩ := h.to_polynomials_with_rank_independence hW
  exact ⟨A, fun m => ⟨(hA m).1, (hA m).2.1, (hA m).2.2.1,
    (hA m).2.2.2.1, (hA m).2.2.2.2.1⟩, hF⟩

end JacobiMonomialExpansion

end SymplecticOrthogonal

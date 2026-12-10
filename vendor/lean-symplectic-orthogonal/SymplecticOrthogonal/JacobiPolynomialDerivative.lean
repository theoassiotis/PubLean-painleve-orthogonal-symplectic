module

public import SymplecticOrthogonal.JacobiPolynomialWitness
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Differentiation of a time-cleared graded expansion, as used by the
first-time differentiation in (66). The zeroth weight case is included. -/

open Filter
open scoped BigOperators Topology

@[expose] public noncomputable section

namespace SymplecticOrthogonal.JacobiMonomialExpansion

private def adjustDerivative (W : ℕ) (u : JacobiRecurrenceMonomial) : JacobiRecurrenceMonomial :=
  { u with scalar := ((u.timePower : ℝ) - W) * u.scalar
           timePower := max u.timePower 1 }

private def advanceJet (u : JacobiRecurrenceMonomial) : JacobiRecurrenceMonomial :=
  { u with timePower := u.timePower + 1
           derivativeOrder := u.derivativeOrder + 1 }

private theorem adjustDerivative_bounds {W D B : ℕ} {u : JacobiRecurrenceMonomial}
    (h : u.HasBounds W D B) : (adjustDerivative W u).HasBounds (W+1) D (B+1) := by
  refine ⟨?_, ?_, h.rank_le, h.shape_le, h.derivative_le.trans (Nat.le_succ _), ?_, ?_,
    h.top_second_shape_zero⟩
  · exact max_le (h.time_le.trans (Nat.le_succ _)) (by omega)
  · intro _
    exact (by decide : 0 < 1).trans_le (le_max_right _ _)
  · exact h.derivative_le_time.trans (le_max_left _ _)
  · intro hr
    exact max_le ((h.top_time_le hr).trans (Nat.le_succ _)) (by omega)

private theorem advanceJet_bounds {W D B : ℕ} {u : JacobiRecurrenceMonomial}
    (h : u.HasBounds W D B) : (advanceJet u).HasBounds (W+1) D (B+1) := by
  exact ⟨Nat.succ_le_succ h.time_le, fun _ => Nat.succ_pos _, h.rank_le, h.shape_le,
    Nat.succ_le_succ h.derivative_le, Nat.succ_le_succ h.derivative_le_time,
    fun hr => Nat.succ_le_succ (h.top_time_le hr), h.top_second_shape_zero⟩

private def fixedFactor (u : JacobiRecurrenceMonomial) (N : ℕ) (a b : ℝ) : ℝ :=
  u.scalar * (N : ℝ)^u.rankPower * a^u.firstShapePower * b^u.secondShapePower

private theorem eval_eq_fixedFactor (u : JacobiRecurrenceMonomial) (N : ℕ) (a b t : ℝ)
    (J : ℕ → ℝ) :
    u.eval N a b t J = fixedFactor u N a b * (t^u.timePower * J u.derivativeOrder) := by
  unfold JacobiRecurrenceMonomial.eval fixedFactor
  ring

private def slope (u : JacobiRecurrenceMonomial) (N : ℕ) (a b t : ℝ) (J : ℕ → ℝ) : ℝ :=
  fixedFactor u N a b *
    (((u.timePower : ℝ) * t^(u.timePower-1)) * J u.derivativeOrder +
      t^u.timePower * J (u.derivativeOrder+1))

private theorem hasDerivAt_eval (u : JacobiRecurrenceMonomial) (N : ℕ) (a b t : ℝ)
    (J : ℕ → ℝ → ℝ)
    (hJ : HasDerivAt (J u.derivativeOrder) (J (u.derivativeOrder+1) t) t) :
    HasDerivAt (fun v => u.eval N a b v (fun m => J m v)) (slope u N a b t (fun m => J m t)) t := by
  simp only [eval_eq_fixedFactor, slope]
  exact ((hasDerivAt_pow u.timePower t).fun_mul hJ).const_mul _

private theorem mul_natCast_pow_pred (t : ℝ) (m : ℕ) :
    t * ((m : ℝ) * t^(m-1)) = (m : ℝ) * t^m := by
  cases m with
  | zero => simp
  | succ m => rw [Nat.succ_sub_one, pow_succ']; ring

private theorem adjustDerivative_eval {W D B : ℕ} {u : JacobiRecurrenceMonomial}
    (h : u.HasBounds W D B) (N : ℕ) (a b t : ℝ) (J : ℕ → ℝ) :
    (adjustDerivative W u).eval N a b t J =
      ((u.timePower : ℝ) - W) * u.eval N a b t J := by
  by_cases ht : 1 ≤ u.timePower
  · simp only [adjustDerivative, JacobiRecurrenceMonomial.eval, max_eq_left ht]
    ring
  · have hu : u.timePower = 0 := by omega
    have hW : W = 0 := by
      by_contra hn
      exact ht (h.time_pos (Nat.pos_of_ne_zero hn))
    simp [hu, hW, adjustDerivative, JacobiRecurrenceMonomial.eval]

private theorem time_mul_slope_sub {W D B : ℕ} {u : JacobiRecurrenceMonomial}
    (h : u.HasBounds W D B) (N : ℕ) (a b t : ℝ) (J : ℕ → ℝ) :
    t * slope u N a b t J - (W : ℝ) * u.eval N a b t J =
      (adjustDerivative W u).eval N a b t J + (advanceJet u).eval N a b t J := by
  rw [adjustDerivative_eval h]
  have ha : (advanceJet u).eval N a b t J =
      fixedFactor u N a b * (t^(u.timePower+1) * J (u.derivativeOrder+1)) := by
    simp only [eval_eq_fixedFactor, advanceJet, fixedFactor]
  rw [ha, eval_eq_fixedFactor, slope]
  have he := mul_natCast_pow_pred t u.timePower
  rw [show t * (fixedFactor u N a b *
      (((u.timePower : ℝ) * t^(u.timePower-1)) * J u.derivativeOrder +
        t^u.timePower * J (u.derivativeOrder+1))) =
      fixedFactor u N a b *
       ((t * ((u.timePower : ℝ) * t^(u.timePower-1))) * J u.derivativeOrder +
          t*t^u.timePower * J (u.derivativeOrder+1)) by ring, he, pow_succ']
  ring

private theorem hasDerivAt_monomialList (terms : List JacobiRecurrenceMonomial)
    (N : ℕ) (a b t : ℝ) (J : ℕ → ℝ → ℝ)
    (hJ : ∀ u ∈ terms, HasDerivAt (J u.derivativeOrder) (J (u.derivativeOrder+1) t) t) :
    HasDerivAt (fun v => (terms.map (fun u => u.eval N a b v (fun m => J m v))).sum)
      (terms.map (fun u => slope u N a b t (fun m => J m t))).sum t := by
  induction terms with
  | nil => exact hasDerivAt_const t (0 : ℝ)
  | cons u terms ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hasDerivAt_eval u N a b t J (hJ u List.mem_cons_self)).add
      (ih fun v hv => hJ v (List.mem_cons_of_mem _ hv))

private theorem sum_derivativeTerms {W D B : ℕ} (terms : List JacobiRecurrenceMonomial)
    (h : ∀ u ∈ terms, u.HasBounds W D B) (N : ℕ) (a b t : ℝ) (J : ℕ → ℝ) :
    t * (terms.map (fun u => slope u N a b t J)).sum -
        (W : ℝ) * (terms.map (fun u => u.eval N a b t J)).sum =
      ((terms.flatMap (fun u => [adjustDerivative W u, advanceJet u])).map
        (fun u => u.eval N a b t J)).sum := by
  induction terms with
  | nil => simp
  | cons u terms ih =>
    have hu := h u List.mem_cons_self
    have hrest := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [mul_add, mul_add, add_sub_add_comm, time_mul_slope_sub hu, hrest]

/-- Differentiating increases the weight and derivative budget by one.
The rank and shape bounds persist, including independence of the second
shape at the top rank. -/
theorem deriv {W D B : ℕ} {J : JacobiMomentJets} {F : ℕ → ℝ → ℝ → ℝ → ℝ}
    (h : JacobiMonomialExpansion W D B J (fun N a b t => t^W * F N a b t))
    (hJ : ∀ (N : ℕ) (a b t : ℝ), 0 < N → -1 < b → -1 < a → 0 < t →
      ∀ m ≤ B, HasDerivAt (J N a b m) (J N a b (m+1) t) t) :
    JacobiMonomialExpansion (W+1) D (B+1) J
      (fun N a b t => t^(W+1) * _root_.deriv (F N a b) t) := by
  obtain ⟨terms, hBounds, hEq⟩ := h
  refine ⟨terms.flatMap (fun u => [adjustDerivative W u, advanceJet u]), ?_, ?_⟩
  · intro u hu
    obtain ⟨v, hv, huv⟩ := List.mem_flatMap.mp hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at huv
    rcases huv with rfl | rfl
    · exact adjustDerivative_bounds (hBounds v hv)
    · exact advanceJet_bounds (hBounds v hv)
  · intro N a b t hN hb ha ht
    let S (v : ℝ) := (terms.map (fun u => u.eval N a b v (fun m => J N a b m v))).sum
    let S' := (terms.map (fun u => slope u N a b t (fun m => J N a b m t))).sum
    have hS : HasDerivAt S S' t := hasDerivAt_monomialList terms N a b t (J N a b)
      (fun u hu => hJ N a b t hN hb ha ht _ (hBounds u hu).derivative_le)
    have hLocal : (fun v => v^W * F N a b v) =ᶠ[𝓝 t] S := by
      filter_upwards [eventually_gt_nhds ht] with v hv
      exact hEq N a b v hN hb ha hv
    have hFr : F N a b =ᶠ[𝓝 t] fun v => S v / v^W := by
      filter_upwards [eventually_gt_nhds ht, hLocal] with v hv hveq
      exact (eq_div_iff (pow_ne_zero _ hv.ne')).mpr (by simpa only [mul_comm] using hveq)
    have hDiff : DifferentiableAt ℝ (F N a b) t :=
      ((hS.fun_div (hasDerivAt_pow W t) (pow_ne_zero _ ht.ne')).congr_of_eventuallyEq hFr).differentiableAt
    have hProd := ((hasDerivAt_pow W t).fun_mul hDiff.hasDerivAt).unique
      (hS.congr_of_eventuallyEq hLocal)
    change t^(W+1) * _root_.deriv (F N a b) t = _
    calc
      _ = t * (((W : ℝ) * t^(W-1)) * F N a b t + t^W * _root_.deriv (F N a b) t) -
          (W : ℝ) * (t^W * F N a b t) := by
        rw [pow_succ', mul_add, ← mul_assoc t ((W : ℝ) * t^(W-1)), mul_natCast_pow_pred]
        ring
      _ = t * S' - (W : ℝ) * S t := by
        have hAt : t^W * F N a b t = S t := hEq N a b t hN hb ha ht
        rw [hProd, hAt]
      _ = _ := sum_derivativeTerms terms hBounds N a b t (fun m => J N a b m t)

/-- An arbitrary number of time derivatives by repeated application of
the one-step bounds. -/
theorem iteratedDeriv {W D B : ℕ} {J : JacobiMomentJets} {F : ℕ → ℝ → ℝ → ℝ → ℝ}
    (h : JacobiMonomialExpansion W D B J (fun N a b t => t^W * F N a b t))
    (hJ : ∀ (N : ℕ) (a b t : ℝ), 0 < N → -1 < b → -1 < a → 0 < t →
      ∀ m, HasDerivAt (J N a b m) (J N a b (m+1) t) t)
    (q : ℕ) :
    JacobiMonomialExpansion (W+q) D (B+q) J
      (fun N a b t => t^(W+q) * _root_.iteratedDeriv q (F N a b) t) := by
  induction q with
  | zero => simpa only [Nat.add_zero, iteratedDeriv_zero] using h
  | succ q ih =>
    simpa only [Nat.add_succ, iteratedDeriv_succ] using
      ih.deriv (fun N a b t hN hb ha ht m _ => hJ N a b t hN hb ha ht m)

end SymplecticOrthogonal.JacobiMonomialExpansion

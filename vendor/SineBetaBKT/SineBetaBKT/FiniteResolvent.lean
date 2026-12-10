module

public import SineBetaBKT.FiniteCoordinates
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The positive-index resolvent used to construct the finite entrance trajectories. -/

@[expose] public section

set_option autoImplicit false

namespace SineBetaBKT.FiniteEnergy

open Complex
open scoped BigOperators Matrix

private theorem extend_add {N : ℕ} (u v : Coordinates N) (k : ℕ) :
    extend (u + v) k = extend u k + extend v k := by
  by_cases hk : k < N + 1 <;> simp [extend, hk]

private theorem extend_smul {N : ℕ} (r : ℂ) (u : Coordinates N) (k : ℕ) :
    extend (r • u) k = r * extend u k := by
  by_cases hk : k < N + 1 <;> simp [extend, hk]

noncomputable def hierarchyLinear (a : ℂ) (N : ℕ) :
    Coordinates N →ₗ[ℂ] Coordinates N where
  toFun u i := hierarchy a N (extend u) i.val
  map_add' u v := by
    funext i
    simp only [hierarchy, extend_add, Pi.add_apply]
    have hu (j : ℕ) :
        (if i.val = j then upper a j * (extend u (j + 1) + extend v (j + 1)) else 0) =
          (if i.val = j then upper a j * extend u (j + 1) else 0) +
            (if i.val = j then upper a j * extend v (j + 1) else 0) := by
      by_cases h : i.val = j <;> simp [h, mul_add]
    have hl (j : ℕ) :
        (if i.val = j + 1 then lower a j * (extend u j + extend v j) else 0) =
          (if i.val = j + 1 then lower a j * extend u j else 0) +
            (if i.val = j + 1 then lower a j * extend v j else 0) := by
      by_cases h : i.val = j + 1 <;> simp [h, mul_add]
    simp_rw [hu, hl, Finset.sum_add_distrib]
    ring
  map_smul' r u := by
    funext i
    simp only [hierarchy, extend_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    have h₁ (j : ℕ) :
        (if i.val = j then upper a j * (r * extend u (j + 1)) else 0) =
          r * (if i.val = j then upper a j * extend u (j + 1) else 0) := by
      by_cases h : i.val = j <;> simp [h, mul_left_comm]
    have h₂ (j : ℕ) :
        (if i.val = j + 1 then lower a j * (r * extend u j) else 0) =
          r * (if i.val = j + 1 then lower a j * extend u j else 0) := by
      by_cases h : i.val = j + 1 <;> simp [h, mul_left_comm]
    simp_rw [h₁, h₂, ← Finset.mul_sum]
    ring

/-- The matrix (m I-H), holomorphic wherever (a\ne0). -/
noncomputable def resolventMatrix (a : ℂ) (N m : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  LinearMap.toMatrix' ((m : ℂ) • LinearMap.id - hierarchyLinear a N)

theorem resolventMatrix_mulVec (a : ℂ) (N m : ℕ) (u : Coordinates N) (i : Fin (N + 1)) :
    (resolventMatrix a N m *ᵥ u) i =
      (m : ℂ) * u i - hierarchy a N (extend u) i.val := by
  rw [resolventMatrix, LinearMap.toMatrix'_mulVec]
  rfl

private theorem resolvent_energy (a : ℂ) (N m : ℕ) (u : Coordinates N) :
    (∑ k ∈ Finset.range (N + 1),
      star (extend u k) * extend (resolventMatrix a N m *ᵥ u) k).re =
        (m : ℝ) * normSq N (extend u) - energy a N (extend u) := by
  rw [energy, normSq, Complex.re_sum, Complex.re_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k hk
  have hlt := Finset.mem_range.mp hk
  let i : Fin (N + 1) := ⟨k, hlt⟩
  rw [show k = i.val from rfl]
  simp only [extend_apply, resolventMatrix_mulVec]
  simp only [mul_sub, Complex.sub_re, Complex.mul_re,
    Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
  ring

private theorem kappa_lt_one {a : ℂ} (ha : 1 < a.re) : kappa a < 1 := by
  have h := (inv_re_bounds ha).1
  unfold kappa
  linarith

/-- The energy gap gives the coercive bound for (m I-H). -/
theorem resolvent_matrix_coercive {a : ℂ} (ha : 1 < a.re) (N m : ℕ)
    (u : Coordinates N) :
    ((m : ℝ) - kappa a) * finiteNorm N (extend u) ≤
      finiteNorm N (extend (resolventMatrix a N m *ᵥ u)) := by
  have hinner := real_inner_le_finiteNorm N (extend u)
    (extend (resolventMatrix a N m *ᵥ u))
  rw [resolvent_energy, ← sq_finiteNorm] at hinner
  have hσ := inv_re_bounds ha
  have henergy := energy_le_kappa a N (extend u) hσ.1.le hσ.2.le
  change energy a N (extend u) ≤ kappa a * normSq N (extend u) at henergy
  rw [← sq_finiteNorm] at henergy
  rcases (finiteNorm_nonneg N (extend u)).eq_or_lt with heq | hpos
  · rw [← heq, mul_zero]
    exact finiteNorm_nonneg _ _
  · apply le_of_mul_le_mul_right _ hpos
    have hsub := sub_le_sub_left henergy ((m : ℝ) * finiteNorm N (extend u) ^ 2)
    have hres := hsub.trans hinner
    convert hres using 1 <;> ring

theorem det_resolventMatrix_ne_zero {a : ℂ} (ha : 1 < a.re) (N m : ℕ) (hm : 1 ≤ m) :
    (resolventMatrix a N m).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v h
  have hzero : resolventMatrix a N m *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  have hc := resolvent_matrix_coercive ha N m (u - v)
  rw [hzero, extend_zero] at hc
  have hnorm : finiteNorm N (0 : ℕ → ℂ) = 0 := by simp [finiteNorm, normSq]
  rw [hnorm] at hc
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) - kappa a := by linarith [kappa_lt_one ha]
  have hfin : finiteNorm N (extend (u - v)) ≤ 0 := nonpos_of_mul_nonpos_right hc hpos
  funext i
  have hi := norm_le_finiteNorm
    (show (i : ℕ) ≤ N from Nat.le_of_lt_succ i.isLt) (extend (u - v))
  rw [extend_apply] at hi
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (hi.trans hfin))

/-- Solve the nonsingular resolvent by Cramer's rule. -/
noncomputable def applyResolvent (a : ℂ) (N m : ℕ) (u : Coordinates N) : Coordinates N :=
  (resolventMatrix a N m).det⁻¹ • ((resolventMatrix a N m).adjugate *ᵥ u)

theorem resolventMatrix_mulVec_applyResolvent {a : ℂ} (ha : 1 < a.re)
    (N m : ℕ) (hm : 1 ≤ m) (u : Coordinates N) :
    resolventMatrix a N m *ᵥ applyResolvent a N m u = u := by
  rw [applyResolvent, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
    Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, inv_mul_cancel₀
      (det_resolventMatrix_ne_zero ha N m hm), one_smul]

theorem finiteNorm_applyResolvent_le {a : ℂ} (ha : 1 < a.re)
    (N m : ℕ) (hm : 1 ≤ m) (u : Coordinates N) :
    finiteNorm N (extend (applyResolvent a N m u)) ≤
      finiteNorm N (extend u) / ((m : ℝ) - kappa a) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hpos : 0 < (m : ℝ) - kappa a := by linarith [kappa_lt_one ha]
  apply (le_div_iff₀ hpos).2
  rw [mul_comm]
  simpa only [resolventMatrix_mulVec_applyResolvent ha N m hm] using
    resolvent_matrix_coercive ha N m (applyResolvent a N m u)


/-- The complex continuation domain. -/
def continuationDomain : Set ℂ := {a | 1 < a.re}

theorem isOpen_continuationDomain : IsOpen continuationDomain :=
  isOpen_lt continuous_const Complex.continuous_re

theorem kappa_lt_one_of_mem {a : ℂ} (ha : a ∈ continuationDomain) : kappa a < 1 :=
  kappa_lt_one ha

private theorem differentiableOn_hierarchy (N : ℕ) (u : ℕ → ℂ) (i : ℕ) :
    DifferentiableOn ℂ (fun a => hierarchy a N u i) continuationDomain := by
  have hinv : DifferentiableOn ℂ (fun a : ℂ => a⁻¹) continuationDomain :=
    differentiableOn_id.inv (fun a ha => by change 1 < a.re at ha; intro h; norm_num [h] at ha)
  unfold hierarchy
  apply DifferentiableOn.add _ _
  · apply DifferentiableOn.add _ _
    · unfold diagonal
      split <;> fun_prop
    · exact DifferentiableOn.fun_sum fun j _ => by unfold upper; split <;> fun_prop
  · exact DifferentiableOn.fun_sum fun j _ => by unfold lower; split <;> fun_prop

private theorem differentiableOn_resolventMatrix (N m : ℕ) (i j : Fin (N + 1)) :
    DifferentiableOn ℂ (fun a => resolventMatrix a N m i j) continuationDomain := by
  simp only [resolventMatrix, LinearMap.toMatrix'_apply]
  change DifferentiableOn ℂ (fun a => (m : ℂ) * (Pi.single j (1 : ℂ) : Coordinates N) i -
    hierarchy a N (extend (Pi.single j (1 : ℂ) : Coordinates N)) i.val) continuationDomain
  exact DifferentiableOn.fun_sub (differentiableOn_const _)
    (differentiableOn_hierarchy _ _ _)

private theorem differentiableOn_det {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : ℂ → Matrix ι ι ℂ} (hA : ∀ i j, DifferentiableOn ℂ (fun a => A a i j) continuationDomain) :
    DifferentiableOn ℂ (fun a => (A a).det) continuationDomain := by
  simp only [Matrix.det_apply']
  apply DifferentiableOn.fun_sum
  intro σ _
  apply DifferentiableOn.const_mul
  have hp (s : Finset ι) :
      DifferentiableOn ℂ (fun a => ∏ j ∈ s, A a (σ j) j) continuationDomain := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.prod_empty] using differentiableOn_const (c := (1 : ℂ))
    | insert j s hj ih => simpa only [Finset.prod_insert hj] using (hA (σ j) j).fun_mul ih
  exact hp Finset.univ

/-- Nonsingularity also gives the required holomorphic parameter dependence. -/
theorem differentiableOn_applyResolvent (N m : ℕ) (hm : 1 ≤ m)
    {u : ℂ → Coordinates N}
    (hu : ∀ i, DifferentiableOn ℂ (fun a => u a i) continuationDomain) (i : Fin (N + 1)) :
    DifferentiableOn ℂ (fun a => applyResolvent a N m (u a) i) continuationDomain := by
  simp only [applyResolvent, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  refine ((differentiableOn_det (differentiableOn_resolventMatrix N m)).inv
    (fun _ ha => det_resolventMatrix_ne_zero ha N m hm)).fun_mul ?_
  apply DifferentiableOn.fun_sum
  intro j _
  simp_rw [Matrix.adjugate_apply]
  refine (differentiableOn_det (A := fun a =>
    (resolventMatrix a N m).updateRow j (Pi.single i 1)) ?_).fun_mul (hu j)
  intro l k
  simp only [Matrix.updateRow_apply]
  split
  · exact differentiableOn_const (c := (Pi.single i (1 : ℂ) : Coordinates N) k)
  · exact differentiableOn_resolventMatrix N m l k

end SineBetaBKT.FiniteEnergy

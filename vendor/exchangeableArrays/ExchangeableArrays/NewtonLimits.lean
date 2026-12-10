module

public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.BigOperators.Field

/-! The signed factorial Newton recursion used for spectral limits. The algebraic
input is Mathlib's polynomial Newton identity, evaluated at the finite row. -/

@[expose] public section

open Filter
open scoped BigOperators Topology

namespace ExchangeableArrays

noncomputable section

/-- The signed, factorial-scaled Newton recursion of Definition 1.3. -/
def newtonY (q : ℕ → ℝ) (n : ℕ) : ℝ :=
  Nat.strongRecOn (motive := fun _ => ℝ) n (fun d previous =>
    if d = 0 then 1 else
      -((d - 1).factorial : ℝ) * ∑ j : Fin d,
        previous j.val j.isLt * q (d - j.val) / (j.val.factorial : ℝ))

@[simp] theorem newtonY_zero (q : ℕ → ℝ) : newtonY q 0 = 1 := by
  rw [newtonY, Nat.strongRecOn_eq]
  simp

/-- The recursion at every positive order, with precisely the signs and
factorials in the source definition. -/
theorem newtonY_rec (q : ℕ → ℝ) {d : ℕ} (hd : 0 < d) :
    newtonY q d = -((d - 1).factorial : ℝ) *
      ∑ j : Fin d, newtonY q j.val * q (d - j.val) / (j.val.factorial : ℝ) := by
  rw [newtonY, Nat.strongRecOn_eq]
  simp only [ite_eq_right hd.ne']
  rfl

/-- Successor-order form of the signed factorial recursion. -/
theorem newtonY_succ (q : ℕ → ℝ) (d : ℕ) :
    newtonY q (d+1) = -(d.factorial : ℝ) *
      ∑ j : Fin (d+1), newtonY q j.val * q (d+1-j.val) / (j.val.factorial : ℝ) := by
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using newtonY_rec q (Nat.succ_pos d)

/-- Elementary symmetric functions of a finite real row, including order zero
and orders beyond the dimension. -/
def rowElementary {N : ℕ} (x : Fin N → ℝ) (d : ℕ) : ℝ :=
  ∑ J ∈ (Finset.univ : Finset (Fin N)).powersetCard d, ∏ j ∈ J, x j

/-- Finite-row power sums. The zero-order value is harmless: the Newton
recursion only uses strictly positive power-sum orders. -/
def rowPowerSum {N : ℕ} (x : Fin N → ℝ) (d : ℕ) : ℝ := ∑ j, x j ^ d

@[simp] theorem rowElementary_zero {N : ℕ} (x : Fin N → ℝ) : rowElementary x 0 = 1 := by
  simp [rowElementary]

theorem rowElementary_eq_zero_of_dimension_lt {N d : ℕ} (x : Fin N → ℝ) (h : N < d) :
    rowElementary x d = 0 := by
  unfold rowElementary
  rw [Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.sum_empty]

private theorem eval_esymm {N : ℕ} (x : Fin N → ℝ) (d : ℕ) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin N) ℝ d) = rowElementary x d := by
  simp only [MvPolynomial.esymm, MvPolynomial.eval_sum, MvPolynomial.eval_prod,
    MvPolynomial.eval_X, rowElementary]

private theorem eval_psum {N : ℕ} (x : Fin N → ℝ) (d : ℕ) :
    MvPolynomial.eval x (MvPolynomial.psum (Fin N) ℝ d) = rowPowerSum x d := by
  simp only [MvPolynomial.psum, MvPolynomial.eval_sum, MvPolynomial.eval_pow,
    MvPolynomial.eval_X, rowPowerSum]

private theorem sum_antidiagonal_lt_eq_sum_fin (d : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ a ∈ (Finset.antidiagonal d).filter (fun a => a.1 < d), f a.1 a.2) =
      ∑ j : Fin d, f j.val (d - j.val) := by
  apply Eq.trans (b := ∑ j ∈ Finset.range d, f j (d - j)) ?_
    (Fin.sum_univ_eq_sum_range (fun j => f j (d - j)) d).symm
  apply Finset.sum_bij (fun a _ => a.1)
  · intro a ha
    exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
  · intro a ha b hb he
    have hab := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
    have hbb := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hb).1
    apply Prod.ext he
    omega
  · intro j hj
    refine ⟨(j, d - j), ?_, rfl⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_antidiagonal.mpr (Nat.add_sub_of_le (Finset.mem_range.mp hj).le),
      Finset.mem_range.mp hj⟩
  · intro a ha
    have hab := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
    congr 1
    omega

/-- Mathlib's Newton identity evaluated at a real row. It has no restriction
on the order relative to the dimension. -/
theorem rowElementary_newton {N : ℕ} (x : Fin N → ℝ) (d : ℕ) :
    (d : ℝ) * rowElementary x d = (-1 : ℝ) ^ (d + 1) *
      ∑ j : Fin d, (-1 : ℝ) ^ j.val * rowElementary x j.val * rowPowerSum x (d - j.val) := by
  have h := congrArg (MvPolynomial.eval x) (MvPolynomial.mul_esymm_eq_sum (Fin N) ℝ d)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, MvPolynomial.eval_sum,
    eval_esymm, eval_psum] at h
  rw [sum_antidiagonal_lt_eq_sum_fin d
    (fun i j => (-1 : ℝ)^i * rowElementary x i * rowPowerSum x j)] at h
  exact h

/-- The Newton recursion is exactly the signed factorial elementary polynomial
of a finite row, in every dimension and at every order. -/
theorem newtonY_rowPowerSum {N : ℕ} (x : Fin N → ℝ) (d : ℕ) :
    newtonY (rowPowerSum x) d = (-1 : ℝ)^d * (d.factorial : ℝ) * rowElementary x d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 0
    · subst d
      simp
    have hdpos : 0 < d := Nat.pos_of_ne_zero hd
    rw [newtonY_rec _ hdpos]
    have hsum :
        (∑ j : Fin d, newtonY (rowPowerSum x) j.val * rowPowerSum x (d-j.val) /
          (j.val.factorial : ℝ)) =
        ∑ j : Fin d, (-1 : ℝ)^j.val * rowElementary x j.val * rowPowerSum x (d-j.val) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [ih j.val j.isLt]
      have hfac : (j.val.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j.val
      field_simp
    rw [hsum]
    have hNewton := rowElementary_newton x d
    have hsign : (-1 : ℝ)^(d+1) * (-1 : ℝ)^(d+1) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      norm_num
    have hsolve :
        (∑ j : Fin d, (-1 : ℝ)^j.val * rowElementary x j.val * rowPowerSum x (d-j.val)) =
        (-1 : ℝ)^(d+1) * (d : ℝ) * rowElementary x d := by
      calc
        _ = ((-1 : ℝ)^(d+1) * (-1 : ℝ)^(d+1)) *
            ∑ j : Fin d, (-1 : ℝ)^j.val * rowElementary x j.val * rowPowerSum x (d-j.val) := by
          rw [hsign, one_mul]
        _ = _ := by rw [mul_assoc, ← hNewton]; ring
    have hfac : (d.factorial : ℝ) = (d : ℝ) * ((d-1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred hd).symm
    rw [hsolve, hfac, pow_succ]
    ring

/-- Only power sums of orders 1 through d enter the dth Newton polynomial. -/
theorem newtonY_congr_upto {q q' : ℕ → ℝ} (d : ℕ)
    (h : ∀ j, 1 ≤ j → j ≤ d → q j = q' j) : newtonY q d = newtonY q' d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 0
    · subst d
      simp
    rw [newtonY_rec _ (Nat.pos_of_ne_zero hd), newtonY_rec _ (Nat.pos_of_ne_zero hd)]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [ih j.val j.isLt (fun n hn hn' => h n hn (hn'.trans j.isLt.le)),
      h (d-j.val) (by omega) (Nat.sub_le _ _)]

/-- Each order of the Newton recursion is a continuous polynomial in finitely
many power sums. -/
theorem continuous_newtonY (d : ℕ) : Continuous (fun q : ℕ → ℝ => newtonY q d) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 0
    · subst d
      simpa only [newtonY_zero] using (continuous_const : Continuous (fun _ : ℕ → ℝ => (1 : ℝ)))
    have heq : (fun q : ℕ → ℝ => newtonY q d) =
        (fun q => -((d-1).factorial : ℝ) *
          ∑ j : Fin d, newtonY q j.val * q (d-j.val) / (j.val.factorial : ℝ)) :=
      funext (fun q => newtonY_rec q (Nat.pos_of_ne_zero hd))
    rw [heq]
    apply continuous_const.mul
    apply continuous_finsetSum
    intro j _
    exact ((ih j.val j.isLt).mul (continuous_apply (d-j.val))).div_const _

/-- Convergence of the finitely many required power sums implies convergence
of the Newton polynomial; no assumptions on higher orders are needed. -/
theorem tendsto_newtonY {α : Type*} {F : Filter α} {q : α → ℕ → ℝ} {Q : ℕ → ℝ}
    (d : ℕ) (hq : ∀ j, 1 ≤ j → j ≤ d → Tendsto (fun a => q a j) F (𝓝 (Q j))) :
    Tendsto (fun a => newtonY (q a) d) F (𝓝 (newtonY Q d)) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases hd : d = 0
    · subst d
      simpa only [newtonY_zero] using (tendsto_const_nhds : Tendsto (fun _ : α => (1 : ℝ)) F (𝓝 1))
    have hsum : Tendsto
        (fun a => ∑ j : Fin d, newtonY (q a) j.val * q a (d-j.val) / (j.val.factorial : ℝ)) F
        (𝓝 (∑ j : Fin d, newtonY Q j.val * Q (d-j.val) / (j.val.factorial : ℝ))) := by
      apply tendsto_finsetSum
      intro j _
      exact ((ih j.val j.isLt (fun n hn hn' => hq n hn (hn'.trans j.isLt.le))).mul
        (hq (d-j.val) (by omega) (Nat.sub_le _ _))).div_const _
    simpa only [newtonY_rec _ (Nat.pos_of_ne_zero hd)] using
      (tendsto_const_nhds.mul hsum : Tendsto
        (fun a => -((d-1).factorial : ℝ) *
          ∑ j : Fin d, newtonY (q a) j.val * q a (d-j.val) / (j.val.factorial : ℝ)) F
        (𝓝 (-((d-1).factorial : ℝ) *
          ∑ j : Fin d, newtonY Q j.val * Q (d-j.val) / (j.val.factorial : ℝ))))

/-- Homogeneity of the elementary functions, valid also at divisor zero. -/
theorem rowElementary_div {N : ℕ} (x : Fin N → ℝ) (c : ℝ) (d : ℕ) :
    rowElementary (fun i => x i / c) d = rowElementary x d / c^d := by
  unfold rowElementary
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro J hJ
  rw [Finset.prod_div_distrib, Finset.prod_const, (Finset.mem_powersetCard.mp hJ).2]

/-- The power sums of a spectral row divided by its dimension. -/
def normalizedRowPowerSum {N : ℕ} (x : Fin N → ℝ) (d : ℕ) : ℝ :=
  rowPowerSum (fun i => x i / (N : ℝ)) d

/-- The normalization identified with the source's Y-polynomial. -/
def normalizedRowY {N : ℕ} (x : Fin N → ℝ) (d : ℕ) : ℝ :=
  (-1 : ℝ)^d * (d.factorial : ℝ) / (N : ℝ)^d * rowElementary x d

/-- Newton's finite-row identity after dividing every row entry by N. -/
theorem newtonY_normalizedRowPowerSum {N : ℕ} (x : Fin N → ℝ) (d : ℕ) :
    newtonY (normalizedRowPowerSum x) d = normalizedRowY x d := by
  change newtonY (rowPowerSum (fun i => x i / (N : ℝ))) d = _
  rw [newtonY_rowPowerSum, rowElementary_div]
  unfold normalizedRowY
  ring

@[simp] theorem normalizedRowY_zero {N : ℕ} (x : Fin N → ℝ) : normalizedRowY x 0 = 1 := by
  simp [normalizedRowY]

theorem normalizedRowY_eq_zero_of_dimension_lt {N d : ℕ} (x : Fin N → ℝ) (h : N < d) :
    normalizedRowY x d = 0 := by
  rw [normalizedRowY, rowElementary_eq_zero_of_dimension_lt x h, mul_zero]

/-- The dimension-zero row gives zero at every positive Newton order. -/
theorem newtonY_empty_row (x : Fin 0 → ℝ) {d : ℕ} (hd : 0 < d) :
    newtonY (rowPowerSum x) d = 0 := by
  rw [newtonY_rowPowerSum, rowElementary_eq_zero_of_dimension_lt x hd, mul_zero]

/-- Pointwise-order convergence for rows whose dimensions vary. Only the first
d normalized power sums are required at order d. -/
theorem tendsto_normalizedRowY {x : (N : ℕ) → Fin N → ℝ} {Q : ℕ → ℝ} (d : ℕ)
    (hq : ∀ j, 1 ≤ j → j ≤ d →
      Tendsto (fun N => normalizedRowPowerSum (x N) j) atTop (𝓝 (Q j))) :
    Tendsto (fun N => normalizedRowY (x N) d) atTop (𝓝 (newtonY Q d)) := by
  simpa only [newtonY_normalizedRowPowerSum] using
    (tendsto_newtonY d hq : Tendsto (fun N => newtonY (normalizedRowPowerSum (x N)) d)
      atTop (𝓝 (newtonY Q d)))

/-- Embed a vector of the power sums q₁,...,q_D in a sequence. Unused
coordinates, including order zero, are assigned zero. -/
def powerSumsFromVector {D : ℕ} (q : Fin D → ℝ) (n : ℕ) : ℝ :=
  if h : 0 < n ∧ n ≤ D then q ⟨n-1, by omega⟩ else 0

/-- The finite-dimensional Newton map, retaining y₀ through y_D. -/
def newtonYVector (D : ℕ) (q : Fin D → ℝ) : Fin (D+1) → ℝ :=
  fun i => newtonY (powerSumsFromVector q) i.val

@[simp] theorem powerSumsFromVector_apply_succ {D : ℕ} (q : Fin D → ℝ) (i : Fin D) :
    powerSumsFromVector q (i.val+1) = q i := by
  unfold powerSumsFromVector
  rw [dite_eq_left (show 0 < i.val+1 ∧ i.val+1 ≤ D by omega)]
  congr 1

/-- The vector map agrees with the sequence recursion at every retained order. -/
theorem newtonYVector_eq_newtonY (D : ℕ) (q : ℕ → ℝ) (i : Fin (D+1)) :
    newtonYVector D (fun j => q (j.val+1)) i = newtonY q i.val := by
  apply newtonY_congr_upto
  intro n hn hni
  unfold powerSumsFromVector
  rw [dite_eq_left (show 0 < n ∧ n ≤ D by omega)]
  simp only [Nat.sub_add_cancel hn]

/-- Continuity of the finite Newton map for every parameter length, including zero. -/
theorem continuous_newtonYVector (D : ℕ) : Continuous (newtonYVector D) := by
  apply continuous_pi
  intro i
  apply (continuous_newtonY i.val).comp
  apply continuous_pi
  intro n
  by_cases hn : 0 < n ∧ n ≤ D
  · have heq : (fun q : Fin D → ℝ => powerSumsFromVector q n) =
        (fun q => q ⟨n-1, by omega⟩) := funext (fun q => dite_eq_left hn)
    rw [heq]
    exact continuous_apply _
  · have heq : (fun q : Fin D → ℝ => powerSumsFromVector q n) =
        (fun _ => (0 : ℝ)) := funext (fun q => dite_eq_right hn)
    rw [heq]
    exact continuous_const

/-- Coordinatewise convergence of a finite power-sum vector passes through Newton. -/
theorem tendsto_newtonYVector {α : Type*} {F : Filter α} {D : ℕ}
    {q : α → Fin D → ℝ} {Q : Fin D → ℝ}
    (hq : ∀ i, Tendsto (fun a => q a i) F (𝓝 (Q i))) :
    Tendsto (fun a => newtonYVector D (q a)) F (𝓝 (newtonYVector D Q)) :=
  (continuous_newtonYVector D).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hq)

/-- A finite vector of normalized row coefficients is the Newton map of the
corresponding normalized row power-sum vector. -/
theorem newtonYVector_normalizedRowPowerSum {N : ℕ} (D : ℕ) (x : Fin N → ℝ) :
    newtonYVector D (fun j => normalizedRowPowerSum x (j.val+1)) =
      (fun i : Fin (D+1) => normalizedRowY x i.val) := by
  funext i
  rw [newtonYVector_eq_newtonY, newtonY_normalizedRowPowerSum]

/-- Finite-dimensional convergence for normalized rows of varying dimension. -/
theorem tendsto_normalizedRowY_vector {x : (N : ℕ) → Fin N → ℝ} {D : ℕ}
    {Q : Fin D → ℝ}
    (hq : ∀ j, Tendsto (fun N => normalizedRowPowerSum (x N) (j.val+1)) atTop (𝓝 (Q j))) :
    Tendsto (fun N => (fun i : Fin (D+1) => normalizedRowY (x N) i.val)) atTop
      (𝓝 (newtonYVector D Q)) := by
  simpa only [newtonYVector_normalizedRowPowerSum] using tendsto_newtonYVector hq

end
end ExchangeableArrays

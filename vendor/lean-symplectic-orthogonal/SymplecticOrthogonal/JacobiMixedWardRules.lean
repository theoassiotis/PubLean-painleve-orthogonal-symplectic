module

public import SymplecticOrthogonal.JacobiMixedPolynomialInduction
public import SymplecticOrthogonal.LaplaceJets
import SymplecticOrthogonal.JacobiGeneralLaplaceRecurrences
import all SymplecticOrthogonal.JacobiLowOrderLaplaceRecurrences
import Batteries.Tactic.OpenPrivate

/-! The arbitrary-product Jacobi Ward identity gives the mixed-moment
recurrences directly by integration. This checks the rank and time
normalisations separately from the shifted-Hankel proof. -/

open Filter MeasureTheory Set
open scoped BigOperators

open private exp_neg_mul_pow_bound from SymplecticOrthogonal.JacobiLowOrderLaplaceRecurrences

@[expose] public noncomputable section

namespace SymplecticOrthogonal

open JacobiMixedPolynomialInduction

def jacobiListProduct {N : ℕ} (q : List ℕ) (x : Fin N → ℝ) : ℝ :=
  (q.map fun j => finitePowerSum j x).prod

def jacobiDampedListProduct {N : ℕ} (s : ℝ) (q : List ℕ) (x : Fin N → ℝ) : ℝ :=
  Real.exp (-s * finitePowerSum 1 x) * jacobiListProduct q x

def jacobiUnscaledListMoment (N : ℕ) (a b s : ℝ) (q : List ℕ) : ℝ :=
  ∫ x, jacobiDampedListProduct s q x ∂jacobiLaw N a b

def jacobiNormalizedListMoment : MomentFamily :=
  fun N a b q t => jacobiUnscaledListMoment N a b (t / (N : ℝ)^2) q /
    ((N : ℝ)^2) ^ q.length

@[simp] theorem jacobiListProduct_nil {N : ℕ} (x : Fin N → ℝ) :
    jacobiListProduct [] x = 1 := rfl

@[simp] theorem jacobiListProduct_cons {N : ℕ} (q : List ℕ) (j : ℕ) (x : Fin N → ℝ) :
    jacobiListProduct (j :: q) x = finitePowerSum j x * jacobiListProduct q x := rfl

theorem jacobiListProduct_eq_finprod {N : ℕ} (q : List ℕ) (x : Fin N → ℝ) :
    jacobiListProduct q x = ∏ j : Fin q.length, finitePowerSum q[j.val] x := by
  rw [← List.prod_ofFn, List.ofFn_getElem_eq_map q (fun j => finitePowerSum j x)]
  rfl

theorem measurable_jacobiListProduct {N : ℕ} (q : List ℕ) :
    Measurable (@jacobiListProduct N q) := by
  induction q with
  | nil => exact measurable_const
  | cons j q ih => exact (measurable_finitePowerSum N j).mul ih

private theorem jacobiListProduct_nonneg_le {N : ℕ} (q : List ℕ) (hq : Positive q)
    {x : Fin N → ℝ} (hx : ∀ j, 0 < x j) :
    0 ≤ jacobiListProduct q x ∧ jacobiListProduct q x ≤ finitePowerSum 1 x ^ weight q := by
  induction q with
  | nil => simp [weight]
  | cons j q ih =>
    obtain ⟨hj, hq⟩ := positive_cons.mp hq
    obtain ⟨hq₀, hq₁⟩ := ih hq
    have hj₀ := nonneg_finitePowerSum j x fun k => (hx k).le
    have hj₁ : finitePowerSum j x ≤ finitePowerSum 1 x ^ j := by
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact finitePowerSum_le_first_pow x hx k
    rw [jacobiListProduct_cons, weight_cons, pow_add]
    exact ⟨mul_nonneg hj₀ hq₀, mul_le_mul hj₁ hq₁ hq₀
      (pow_nonneg (nonneg_finitePowerSum 1 x fun k => (hx k).le) _)⟩

theorem integrable_jacobiDampedListProduct {N : ℕ} {a b s : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hs : 0 < s) (q : List ℕ) (hq : Positive q) :
    Integrable (jacobiDampedListProduct (N := N) s q) (jacobiLaw N a b) := by
  let _ := jacobi_isProbability N a b ha hb
  have hMeas : Measurable (jacobiDampedListProduct (N := N) s q) :=
    (((measurable_finitePowerSum N 1).const_mul (-s)).exp).mul (measurable_jacobiListProduct q)
  apply (integrable_const (((weight q).factorial : ℝ) / s ^ weight q)).mono' hMeas.aestronglyMeasurable
  filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
  obtain ⟨h₀, h₁⟩ := jacobiListProduct_nonneg_le q hq hx.2
  rw [jacobiDampedListProduct, Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) h₀)]
  exact (mul_le_mul_of_nonneg_left h₁ (Real.exp_nonneg _)).trans
    (exp_neg_mul_pow_bound _ (nonneg_finitePowerSum 1 x fun k => (hx.2 k).le) hs)

theorem jacobiNormalizedListMoment_perm : PermutationInvariant jacobiNormalizedListMoment := by
  intro N a b q r h
  have hp (x : Fin N → ℝ) : jacobiListProduct q x = jacobiListProduct r x :=
    (h.map (fun j => finitePowerSum j x)).prod_eq
  funext t
  simp_rw [jacobiNormalizedListMoment, jacobiUnscaledListMoment, jacobiDampedListProduct, hp,
    h.length_eq]

theorem jacobiNormalizedListMoment_allOnes :
    AllOnesRule jacobiNormalizedListMoment (fun N a b m t => iteratedDeriv m (jacobiLaplace N a b) t) := by
  intro m N a b t _ hb ha ht
  dsimp only
  rw [iteratedDeriv_jacobiLaplace N m ha hb ht]
  have hsign : (-1 : ℝ)^m * (-1)^m = 1 := by rw [← mul_pow]; norm_num
  rw [← mul_assoc, hsign, one_mul]
  unfold jacobiNormalizedListMoment jacobiUnscaledListMoment jacobiDampedListProduct jacobiListProduct
  simp only [List.length_replicate, List.map_replicate, List.prod_replicate,
    scaledJacobiPowerSum_eq, mul_one, div_pow, ← mul_div_assoc, integral_div]
  apply congrArg (fun r : ℝ => r / ((N : ℝ)^2)^m)
  apply integral_congr_ae
  filter_upwards with x
  congr 2
  ring

private theorem finitePowerSum_pos {N : ℕ} (hN : 0 < N) (j : ℕ) {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) : 0 < finitePowerSum j x := by
  unfold finitePowerSum
  exact Finset.sum_pos (fun i _ => pow_pos (inv_pos.mpr (hx i)) _)
    ⟨⟨0, hN⟩, Finset.mem_univ _⟩

private theorem jacobiListProduct_eraseIdx {N : ℕ} (hN : 0 < N) (q : List ℕ) (j : Fin q.length)
    {x : Fin N → ℝ} (hx : ∀ i, 0 < x i) :
    (∏ i ∈ Finset.univ.erase j, finitePowerSum q[i.val] x) =
      jacobiListProduct (q.eraseIdx j.val) x := by
  apply mul_left_cancel₀ (finitePowerSum_pos hN q[j.val] hx).ne'
  rw [Finset.mul_prod_erase Finset.univ (fun i : Fin q.length => finitePowerSum q[i.val] x)
      (Finset.mem_univ j), ← jacobiListProduct_eq_finprod,
    ← jacobiListProduct_cons]
  exact ((List.getElem_cons_eraseIdx_perm j.isLt).map (fun k => finitePowerSum k x)).prod_eq.symm

private def joins (d : ℕ) (q : List ℕ) (f : List ℕ → ℝ) : ℝ :=
  ∑ j : Fin q.length, (q[j.val] : ℝ) *
    (f ((q[j.val] + d + 1) :: q.eraseIdx j.val) - f ((q[j.val] + d) :: q.eraseIdx j.val))

private def splits (d : ℕ) (q : List ℕ) (f : List ℕ → ℝ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 d, f (i :: (d+1-i) :: q)) -
  (∑ i ∈ Finset.Icc 1 (d-1), f (i :: (d-i) :: q))

private theorem scalar_joins (c : ℝ) (d : ℕ) (q : List ℕ) (f : List ℕ → ℝ) :
    c * joins d q f = joins d q (fun r => c * f r) := by
  unfold joins
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem integrable_joins {N : ℕ} {a b s : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hs : 0 < s) (d : ℕ) (q : List ℕ) (hq : Positive q) :
    Integrable (fun x => joins d q (fun r => jacobiDampedListProduct s r x)) (jacobiLaw N a b) := by
  apply integrable_finsetSum
  intro j _
  have hp := List.getElem_cons_eraseIdx_perm j.isLt
  obtain ⟨hj, hrest⟩ := positive_cons.mp ((positive_perm hp).mpr hq)
  exact ((integrable_jacobiDampedListProduct ha hb hs _ (positive_cons.mpr ⟨by omega, hrest⟩)).sub
    (integrable_jacobiDampedListProduct ha hb hs _ (positive_cons.mpr ⟨by omega, hrest⟩))).const_mul _

private theorem integral_joins {N : ℕ} {a b s : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hs : 0 < s) (d : ℕ) (q : List ℕ) (hq : Positive q) :
    (∫ x, joins d q (fun r => jacobiDampedListProduct s r x) ∂jacobiLaw N a b) =
      joins d q (jacobiUnscaledListMoment N a b s) := by
  simp only [joins, show ∀ j : Fin q.length, q[j.val] + d + 1 = q[j.val] + (d+1) from
    fun _ => Nat.add_assoc _ _ _]
  have h (j : Fin q.length) (l : ℕ) :
      Integrable (jacobiDampedListProduct s ((q[j.val] + l) :: q.eraseIdx j.val)) (jacobiLaw N a b) := by
    obtain ⟨hj, hrest⟩ := positive_cons.mp
      ((positive_perm (List.getElem_cons_eraseIdx_perm j.isLt)).mpr hq)
    exact integrable_jacobiDampedListProduct ha hb hs _ (positive_cons.mpr ⟨by omega, hrest⟩)
  have hI (j : Fin q.length) : Integrable (fun x => (q[j.val] : ℝ) *
      (jacobiDampedListProduct s ((q[j.val] + (d+1)) :: q.eraseIdx j.val) x -
        jacobiDampedListProduct s ((q[j.val] + d) :: q.eraseIdx j.val) x)) (jacobiLaw N a b) :=
    ((h j (d+1)).sub (h j d)).const_mul _
  rw [integral_finsetSum _ fun j _ => hI j]
  apply Finset.sum_congr rfl
  intro j _
  simp only [integral_const_mul, jacobiUnscaledListMoment]
  rw [integral_sub (h j (d+1)) (h j d)]

private theorem integrable_split_term {N : ℕ} {a b s : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hs : 0 < s) (q : List ℕ) (hq : Positive q)
    {i k : ℕ} (hi : 0 < i) (hik : i < k) :
    Integrable (jacobiDampedListProduct s (i :: (k-i) :: q)) (jacobiLaw N a b) :=
  integrable_jacobiDampedListProduct ha hb hs _ (positive_cons.mpr
    ⟨hi, positive_cons.mpr ⟨by omega, hq⟩⟩)

private theorem integrable_splits {N : ℕ} {a b s : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hs : 0 < s) (d : ℕ) (q : List ℕ) (hq : Positive q) :
    Integrable (fun x => splits d q (fun r => jacobiDampedListProduct s r x)) (jacobiLaw N a b) := by
  apply Integrable.sub
  all_goals
    apply integrable_finsetSum
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
    exact integrable_split_term ha hb hs q hq (by omega) (by omega)

private theorem integral_splits {N : ℕ} {a b s : ℝ}
    (ha : -1 < a) (hb : -1 < b) (hs : 0 < s) (d : ℕ) (q : List ℕ) (hq : Positive q) :
    (∫ x, splits d q (fun r => jacobiDampedListProduct s r x) ∂jacobiLaw N a b) =
      splits d q (jacobiUnscaledListMoment N a b s) := by
  have h {k : ℕ} (m : ℕ) (hk : 0 < m → m < k) :
      (∫ x, ∑ i ∈ Finset.Icc 1 m, jacobiDampedListProduct s (i :: (k-i) :: q) x
        ∂jacobiLaw N a b) =
        ∑ i ∈ Finset.Icc 1 m, jacobiUnscaledListMoment N a b s (i :: (k-i) :: q) := by
    apply integral_finsetSum
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
    exact integrable_split_term ha hb hs q hq (by omega) (by omega)
  unfold splits
  rw [integral_sub, h d (by omega), h (d-1) (by omega)]
  all_goals
    apply integrable_finsetSum
    intro i hi
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
    exact integrable_split_term ha hb hs q hq (by omega) (by omega)

private theorem sum_succ_range_to_Icc (f : ℕ → ℝ) (d : ℕ) :
    (∑ i ∈ Finset.range d, f (i+1)) = ∑ i ∈ Finset.Icc 1 d, f i := by
  apply Finset.sum_bij (fun i _ => i+1)
  · intro i hi
    have := Finset.mem_range.mp hi
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intros
    omega
  · intro i hi
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Icc.mp hi
    exact ⟨i-1, Finset.mem_range.mpr (by omega), by omega⟩
  · intros
    rfl

private theorem wardList_integral_zero (N : ℕ) (a : ℝ) {b s : ℝ} (hN : 0 < N)
    (hb : -1 < b) (hs : 0 < s) (q : List ℕ) (d : ℕ) :
    (∫ x, Real.exp (-s * finitePowerSum 1 x) * (jacobiListProduct q x * jacobiPowerWard a b s d x) -
      joins d q (fun r => jacobiDampedListProduct s r x) ∂jacobiLaw N a b) = 0 := by
  rw [← integral_jacobiPowerWard_prod a hb hs (fun j : Fin q.length => q[j.val]) d]
  apply integral_congr_ae
  filter_upwards [ae_jacobiLaw_strictMono_pos N a b] with x hx
  simp only [jacobiDampedListProduct]
  rw [← scalar_joins, jacobiListProduct_eq_finprod q x, mul_sub]
  congr 1
  simp only [joins, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [jacobiListProduct_cons, jacobiListProduct_cons, jacobiListProduct_eraseIdx hN q j hx.2,
    Nat.add_assoc q[j.val] d 1]
  ring

/-- The order-two recurrence before rescaling the Laplace time and the
number of insertions. -/
theorem jacobiUnscaledListMoment_secondOrder (N : ℕ) (a : ℝ) {b s : ℝ}
    (hN : 0 < N) (ha : -1 < a) (hb : -1 < b) (hs : 0 < s) (q : List ℕ) (hq : Positive q) :
    let U := jacobiUnscaledListMoment N a b s
    s * U (2 :: q) =
      (N : ℝ) * (a + b + N) * U q + (s-a) * U (1 :: q) +
      ∑ j : Fin q.length, (q[j.val] : ℝ) *
        (U ((q[j.val] + 1) :: q.eraseIdx j.val) - U (q[j.val] :: q.eraseIdx j.val)) := by
  let D := fun r => jacobiDampedListProduct (N := N) s r
  have hD (r : List ℕ) (hr : Positive r) : Integrable (D r) (jacobiLaw N a b) :=
    integrable_jacobiDampedListProduct ha hb hs r hr
  have hJ := integrable_joins (N := N) ha hb hs 0 q hq
  have h₁ := (hD (1 :: q) (positive_cons.mpr ⟨by decide, hq⟩)).const_mul (s-a)
  have h₂ := (hD (2 :: q) (positive_cons.mpr ⟨by decide, hq⟩)).const_mul s
  have h₀ := (hD q hq).const_mul ((N : ℝ) * (a+b+N))
  have heq :
      (∫ x, s * D (2 :: q) x -
        ((N : ℝ) * (a+b+N) * D q x + (s-a) * D (1 :: q) x +
          joins 0 q (fun r => D r x)) ∂jacobiLaw N a b) = 0 := by
    refine (integral_congr_ae (ae_of_all _ ?_)).trans (wardList_integral_zero N a hN hb hs q 0)
    intro x
    rw [jacobiPowerWard_zero]
    simp only [D, jacobiDampedListProduct, jacobiListProduct_cons]
    ring
  have hDiff := integral_sub h₂ ((h₀.add h₁).add hJ)
  have hAdd := integral_add (h₀.add h₁) hJ
  simp only [D, Pi.add_apply] at hDiff hAdd
  simp only [D] at heq
  rw [hDiff, hAdd, integral_add h₀ h₁, integral_joins ha hb hs 0 q hq] at heq
  simp only [integral_const_mul, D] at heq
  exact sub_eq_zero.mp heq

private theorem jacobiDampedListProduct_splits {N : ℕ} (s : ℝ) (q : List ℕ)
    (x : Fin N → ℝ) (d : ℕ) :
    let p := fun j => finitePowerSum j x
    jacobiDampedListProduct s q x *
      ((∑ i ∈ Finset.range d, p (i+1) * p (d-i)) -
       (∑ i ∈ Finset.range (d-1), p (i+1) * p (d-1-i))) =
      splits d q (fun r => jacobiDampedListProduct s r x) := by
  dsimp only
  let p := fun j => finitePowerSum j x
  have h₁ : (∑ i ∈ Finset.range d, p (i+1) * p (d-i)) =
      ∑ i ∈ Finset.Icc 1 d, p i * p (d+1-i) := by
    rw [← sum_succ_range_to_Icc _ d]
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    omega
  have h₂ : (∑ i ∈ Finset.range (d-1), p (i+1) * p (d-1-i)) =
      ∑ i ∈ Finset.Icc 1 (d-1), p i * p (d-i) := by
    rw [← sum_succ_range_to_Icc _ (d-1)]
    apply Finset.sum_congr rfl
    intro i _
    congr 2
    omega
  dsimp only [p] at h₁ h₂
  rw [h₁, h₂]
  simp only [splits, mul_sub, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    simp only [jacobiDampedListProduct, jacobiListProduct_cons] <;> ring

/-- The higher distinguished-order recurrence before normalisation. -/
theorem jacobiUnscaledListMoment_higherOrder (N : ℕ) (a : ℝ) {b s : ℝ}
    (hN : 0 < N) (ha : -1 < a) (hb : -1 < b) (hs : 0 < s)
    (d : ℕ) (hd : 0 < d) (q : List ℕ) (hq : Positive q) :
    let U := jacobiUnscaledListMoment N a b s
    s * U ((d+2) :: q) =
      (a+b) * U (d :: q) + (s-a) * U ((d+1) :: q) +
      ((∑ i ∈ Finset.Icc 1 d, U (i :: (d+1-i) :: q)) -
        (∑ i ∈ Finset.Icc 1 (d-1), U (i :: (d-i) :: q))) +
      ∑ j : Fin q.length, (q[j.val] : ℝ) *
        (U ((q[j.val] + d + 1) :: q.eraseIdx j.val) - U ((q[j.val] + d) :: q.eraseIdx j.val)) := by
  let D := fun r => jacobiDampedListProduct (N := N) s r
  have hD (r : ℕ) (hr : 0 < r) : Integrable (D (r :: q)) (jacobiLaw N a b) :=
    integrable_jacobiDampedListProduct ha hb hs _ (positive_cons.mpr ⟨hr, hq⟩)
  have hJ := integrable_joins (N := N) ha hb hs d q hq
  have hS := integrable_splits (N := N) ha hb hs d q hq
  have h₀ := (hD d hd).const_mul (a+b)
  have h₁ := (hD (d+1) (by omega)).const_mul (s-a)
  have h₂ := (hD (d+2) (by omega)).const_mul s
  have heq :
      (∫ x, s * D ((d+2) :: q) x -
        ((a+b) * D (d :: q) x + (s-a) * D ((d+1) :: q) x +
          splits d q (fun r => D r x) + joins d q (fun r => D r x)) ∂jacobiLaw N a b) = 0 := by
    refine (integral_congr_ae (ae_of_all _ ?_)).trans (wardList_integral_zero N a hN hb hs q d)
    intro x
    have hSp := jacobiDampedListProduct_splits s q x d
    obtain ⟨k, rfl⟩ : ∃ k, d = k+1 := ⟨d-1, by omega⟩
    rw [jacobiPowerWard_succ]
    simp only [Nat.add_sub_cancel] at hSp
    rw [← hSp]
    simp only [D, jacobiDampedListProduct, jacobiListProduct_cons]
    ring
  have hDiff := integral_sub h₂ (((h₀.add h₁).add hS).add hJ)
  have hAdd₁ := integral_add ((h₀.add h₁).add hS) hJ
  have hAdd₂ := integral_add (h₀.add h₁) hS
  simp only [D, Pi.add_apply] at hDiff hAdd₁ hAdd₂
  simp only [D] at heq
  rw [hDiff, hAdd₁, hAdd₂, integral_add h₀ h₁,
    integral_joins ha hb hs d q hq, integral_splits ha hb hs d q hq] at heq
  simp only [integral_const_mul, D] at heq
  exact sub_eq_zero.mp heq

end SymplecticOrthogonal

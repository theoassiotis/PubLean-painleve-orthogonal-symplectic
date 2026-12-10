module

public import SineBetaBKT.FangSelbergAlgebra
public import SineBetaBKT.FangSelbergRecurrence

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators

namespace SineBetaBKT.Fang
open Selberg

/-- The sum of centered coordinate flux divergences before division by the
binomial multiplicity. -/
def centeredDivergencePolynomial {n : ℕ} (m r : ℕ) (x : ℝ) (z : Fin n → ℝ) : ℂ :=
  ∑ i, ((((-2/(m : ℝ))*z i*omittedElementary (r-1) z i : ℝ) : ℂ) +
    Complex.I*(x : ℂ)*(((1/4-z i^2)*omittedElementary (r-1) z i : ℝ) : ℂ) +
    ((((2/(m : ℝ))*(1/4-z i^2)*omittedElementary (r-1) z i)*
      (∑ j ∈ Finset.univ.erase i, 1/(z i-z j)) : ℝ) : ℂ))

def centeredDivergence (m r : ℕ) (x : ℝ) (u : EvenCoordinates m) : ℂ :=
  centeredDivergencePolynomial m r x (fun i => u i-1/2)

lemma sum_erase_comm {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α → ℝ) :
    (∑ i ∈ s, ∑ j ∈ s.erase i, f i j) = ∑ j ∈ s, ∑ i ∈ s.erase j, f i j := by
  simp_rw [← Finset.filter_ne', Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  simp only [ne_comm]

/-- Pairing the two orientations of each rational drift term. -/
lemma sum_rational_drift_eq_pairs {α : Type*} [LinearOrder α]
    (s : Finset α) (f z : α → ℝ) :
    (∑ i ∈ s, f i * ∑ j ∈ s.erase i, 1/(z i-z j)) =
      ∑ i ∈ s, ∑ j ∈ s with i < j, (f i-f j)/(z i-z j) := by
  have hswap : (∑ i ∈ s, ∑ j ∈ s.erase i, f j/(z i-z j)) =
      -(∑ i ∈ s, ∑ j ∈ s.erase i, f i/(z i-z j)) := by
    rw [sum_erase_comm]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [show z j-z i = -(z i-z j) by ring, div_neg]
  have hsymm : ∀ i j, (f i-f j)/(z i-z j) = (f j-f i)/(z j-z i) := by
    intro i j
    rw [show f j-f i = -(f i-f j) by ring,
      show z j-z i = -(z i-z j) by ring, neg_div_neg_eq]
  have hh := sum_erase_symmetric_eq_twice s
    (fun i j => (f i-f j)/(z i-z j)) hsymm
  simp_rw [sub_div, Finset.sum_sub_distrib] at hh
  rw [hswap] at hh
  have hleft : (∑ i ∈ s, f i * ∑ j ∈ s.erase i, 1/(z i-z j)) =
      ∑ i ∈ s, ∑ j ∈ s.erase i, f i/(z i-z j) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    simp only [mul_one_div]
  rw [hleft]
  simp_rw [sub_div, Finset.sum_sub_distrib]
  linarith

lemma sum_centeredPairDrift_succ {n : ℕ} (r : ℕ) (z : Fin n → ℝ)
    (hz : Function.Injective z) :
    (∑ i, ((1/4-z i^2)*omittedElementary (r+1) z i) *
      ∑ j ∈ Finset.univ.erase i, 1/(z i-z j)) =
      -((r : ℝ)+2)*(2*n-r-3)/2*elementary (r+2) z -
        ((n : ℝ)-r)*((n : ℝ)-r-1)/8*elementary r z := by
  rw [sum_rational_drift_eq_pairs]
  have hh : (∑ i, ∑ j ∈ Finset.univ with i < j,
      (((1/4-z i^2)*omittedElementary (r+1) z i -
        (1/4-z j^2)*omittedElementary (r+1) z j)/(z i-z j))) =
      ∑ i, ∑ j ∈ Finset.univ with i < j,
        (-(z i+z j)*twiceOmittedElementary (r+1) z i j -
          (1/4+z i*z j)*twiceOmittedElementary r z i j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    have hij := (Finset.mem_filter.mp hj).2.ne
    exact centered_pair_quotient_succ r z i j hij (fun h => hij (hz h))
  rw [hh, sum_pairs_centeredInteraction_succ_succ]

lemma sum_centeredPairDrift_one {n : ℕ} (z : Fin n → ℝ) (hz : Function.Injective z) :
    (∑ i, ((1/4-z i^2)*omittedElementary 0 z i) *
      ∑ j ∈ Finset.univ.erase i, 1/(z i-z j)) =
      -((n : ℝ)-1)*elementary 1 z := by
  rw [sum_rational_drift_eq_pairs]
  have hh : (∑ i, ∑ j ∈ Finset.univ with i < j,
      (((1/4-z i^2)*omittedElementary 0 z i -
        (1/4-z j^2)*omittedElementary 0 z j)/(z i-z j))) =
      ∑ i, ∑ j ∈ Finset.univ with i < j,
        -(z i+z j)*twiceOmittedElementary 0 z i j := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j hj
    have hij := (Finset.mem_filter.mp hj).2.ne
    exact centered_pair_quotient_one z i j (fun h => hij (hz h))
  rw [hh, sum_pairs_centeredInteraction_one]

lemma centeredDivergencePolynomial_eq_sums {n : ℕ} (m r : ℕ) (x : ℝ) (z : Fin n → ℝ) :
    centeredDivergencePolynomial m r x z =
      (((-2/(m : ℝ))*(∑ i, z i*omittedElementary (r-1) z i) +
        (2/(m : ℝ))*(∑ i, ((1/4-z i^2)*omittedElementary (r-1) z i)*
          ∑ j ∈ Finset.univ.erase i, 1/(z i-z j)) : ℝ) : ℂ) +
      Complex.I*(x : ℂ)*((∑ i, (1/4-z i^2)*omittedElementary (r-1) z i : ℝ) : ℂ) := by
  unfold centeredDivergencePolynomial
  push_cast
  simp only [Finset.mul_sum, Finset.sum_add_distrib]
  simp only [mul_assoc]
  ring

lemma centeredDivergencePolynomial_succ_succ (m r : ℕ) (x : ℝ)
    (z : Fin (2*m) → ℝ) (hz : Function.Injective z) :
    centeredDivergencePolynomial m (r+2) x z =
      ((diagonal m ((m : ℝ)+1) (r+2)*elementary (r+2) z -
        (2*(m : ℝ)-r)*(2*(m : ℝ)-r-1)/(4*(m : ℝ))*elementary r z : ℝ) : ℂ) +
      Complex.I*(x : ℂ)*(((2*(m : ℝ)-r-1)/4*elementary (r+1) z -
        elementary 1 z*elementary (r+2) z + ((r : ℝ)+3)*elementary (r+3) z : ℝ) : ℂ) := by
  rw [centeredDivergencePolynomial_eq_sums]
  simp only [show r+2-1 = r+1 by omega]
  rw [sum_mul_omittedElementary, sum_centeredPairDrift_succ r z hz,
    sum_centeredDiffusion_omittedElementary]
  unfold diagonal
  push_cast
  ring

lemma centeredDivergencePolynomial_one (m : ℕ) (x : ℝ)
    (z : Fin (2*m) → ℝ) (hz : Function.Injective z) :
    centeredDivergencePolynomial m 1 x z =
      ((diagonal m ((m : ℝ)+1) 1*elementary 1 z : ℝ) : ℂ) +
      Complex.I*(x : ℂ)*((((2*m : ℕ) : ℝ)/4*elementary 0 z -
        elementary 1 z*elementary 1 z + 2*elementary 2 z : ℝ) : ℂ) := by
  rw [centeredDivergencePolynomial_eq_sums]
  simp only [Nat.sub_self]
  rw [sum_mul_omittedElementary, sum_centeredPairDrift_one z hz,
    sum_centeredDiffusion_omittedElementary]
  unfold diagonal
  push_cast
  ring

lemma choose_succ_mul_cast {n r : ℕ} (hr : r ≤ n) :
    ((n.choose (r+1) : ℕ) : ℝ)*((r : ℝ)+1) =
      (n.choose r : ℝ)*((n : ℝ)-r) := by
  have hh := congrArg (fun k : ℕ => (k : ℝ)) (Nat.choose_succ_right_eq n r)
  simpa [Nat.cast_sub hr] using hh

lemma choose_pos_cast {n r : ℕ} (hr : r ≤ n) : (0 : ℝ) < n.choose r :=
  Nat.cast_pos.mpr (Nat.choose_pos hr)

/-- Removing one binomial normalization from the lower neighbor. -/
lemma choose_mul_pred_normalized {n r : ℕ} (hr : r+1 ≤ n) (a : ℝ) :
    (n.choose (r+1) : ℝ)*((r : ℝ)+1)*(a/(n.choose r : ℝ)) =
      ((n : ℝ)-r)*a := by
  rw [choose_succ_mul_cast (by omega)]
  field_simp [(choose_pos_cast (by omega : r ≤ n)).ne']

/-- Removing one binomial normalization from the upper neighbor, including
the terminal degree where that elementary symmetric polynomial vanishes. -/
lemma choose_mul_succ_normalized {n r : ℕ} (hr : r ≤ n) (z : Fin n → ℝ) :
    (n.choose r : ℝ)*((n : ℝ)-r)*(elementary (r+1) z/(n.choose (r+1) : ℝ)) =
      ((r : ℝ)+1)*elementary (r+1) z := by
  by_cases hlt : r < n
  · rw [← choose_succ_mul_cast hr]
    field_simp [(choose_pos_cast (by omega : r+1 ≤ n)).ne']
  · have he : n < r+1 := by omega
    rw [elementary_eq_zero_of_lt he]
    simp

/-- Removing two binomial normalizations from the lower neighbor. -/
lemma choose_mul_pred_two_normalized {n r : ℕ} (hr : r+2 ≤ n) (a : ℝ) :
    (n.choose (r+2) : ℝ)*((r : ℝ)+2)*((r : ℝ)+1)*(a/(n.choose r : ℝ)) =
      ((n : ℝ)-r-1)*((n : ℝ)-r)*a := by
  have h1 := choose_succ_mul_cast (by omega : r+1 ≤ n)
  have h0 := choose_succ_mul_cast (by omega : r ≤ n)
  have hh : (n.choose (r+2) : ℝ)*((r : ℝ)+2)*((r : ℝ)+1) =
      ((n : ℝ)-r-1)*(n.choose r : ℝ)*((n : ℝ)-r) := by
    calc
      _ = (n.choose (r+1) : ℝ)*((n : ℝ)-r-1)*((r : ℝ)+1) := by
        have hh1 : (n.choose (r+2) : ℝ)*((r : ℝ)+2) =
            (n.choose (r+1) : ℝ)*((n : ℝ)-r-1) := by push_cast at h1; nlinarith [h1]
        rw [hh1]
      _ = ((n : ℝ)-r-1)*((n.choose (r+1) : ℝ)*((r : ℝ)+1)) := by ring
      _ = _ := by rw [h0]; ring
  rw [hh]
  field_simp [(choose_pos_cast (by omega : r ≤ n)).ne']

lemma choose_mul_centeredElementary {m r : ℕ} (hr : r ≤ 2*m) (u : EvenCoordinates m) :
    ((2*m).choose r : ℝ)*centeredElementary m r u =
      elementary r (fun i => u i-1/2) := by
  unfold centeredElementary
  exact mul_div_cancel₀ _ (choose_pos_cast hr).ne'

lemma choose_mul_centeredElementary_pred {m r : ℕ} (hr : r+1 ≤ 2*m)
    (u : EvenCoordinates m) :
    ((2*m).choose (r+1) : ℝ)*((r : ℝ)+1)*centeredElementary m r u =
      (2*(m : ℝ)-r)*elementary r (fun i => u i-1/2) := by
  simpa [centeredElementary] using choose_mul_pred_normalized hr
    (elementary r (fun i => u i-1/2))

lemma choose_mul_centeredElementary_succ {m r : ℕ} (hr : r ≤ 2*m)
    (u : EvenCoordinates m) :
    ((2*m).choose r : ℝ)*(2*(m : ℝ)-r)*centeredElementary m (r+1) u =
      ((r : ℝ)+1)*elementary (r+1) (fun i => u i-1/2) := by
  simpa [centeredElementary] using choose_mul_succ_normalized hr (fun i => u i-1/2)

lemma choose_mul_centeredElementary_pred_two {m r : ℕ} (hr : r+2 ≤ 2*m)
    (u : EvenCoordinates m) :
    ((2*m).choose (r+2) : ℝ)*((r : ℝ)+2)*((r : ℝ)+1)*centeredElementary m r u =
      (2*(m : ℝ)-r-1)*(2*(m : ℝ)-r)*elementary r (fun i => u i-1/2) := by
  simpa [centeredElementary] using choose_mul_pred_two_normalized hr
    (elementary r (fun i => u i-1/2))

lemma choose_mul_centered_diffusion {m r : ℕ} (hr : r+1 ≤ 2*m)
    (u : EvenCoordinates m) :
    ((2*m).choose (r+1) : ℝ) *
      (((r : ℝ)+1)/4*centeredElementary m r u +
        (2*(m : ℝ)-((r : ℝ)+1))*centeredElementary m (r+2) u -
        centeredStatistic m u*centeredElementary m (r+1) u) =
      (2*(m : ℝ)-r)/4*elementary r (fun i => u i-1/2) -
        elementary 1 (fun i => u i-1/2)*elementary (r+1) (fun i => u i-1/2) +
        ((r : ℝ)+2)*elementary (r+2) (fun i => u i-1/2) := by
  have h0 := choose_mul_centeredElementary hr u
  have hp := choose_mul_centeredElementary_pred hr u
  have hs := choose_mul_centeredElementary_succ hr u
  have he1 : elementary 1 (fun i => u i-1/2) = centeredStatistic m u := by
    rw [elementary_one, sum_centeredCoordinates]
  have hs' : ((2*m).choose (r+1) : ℝ)*(2*(m : ℝ)-((r : ℝ)+1))*
      centeredElementary m (r+2) u =
      ((r : ℝ)+2)*elementary (r+2) (fun i => u i-1/2) := by
    convert hs using 1 <;> push_cast <;> ring
  calc
    _ = (1/4)*(((2*m).choose (r+1) : ℝ)*((r : ℝ)+1)*centeredElementary m r u) +
        (((2*m).choose (r+1) : ℝ)*(2*(m : ℝ)-((r : ℝ)+1))*centeredElementary m (r+2) u) -
        centeredStatistic m u*(((2*m).choose (r+1) : ℝ)*centeredElementary m (r+1) u) := by ring
    _ = _ := by rw [hp, hs', h0, he1]; ring

lemma choose_mul_centered_diagonal_lower {m r : ℕ} (hr : r+2 ≤ 2*m)
    (u : EvenCoordinates m) :
    ((2*m).choose (r+2) : ℝ) *
      (diagonal m ((m : ℝ)+1) (r+2)*centeredElementary m (r+2) u +
        lower m (r+2)*centeredElementary m r u) =
      diagonal m ((m : ℝ)+1) (r+2)*elementary (r+2) (fun i => u i-1/2) -
        (2*(m : ℝ)-r)*(2*(m : ℝ)-r-1)/(4*(m : ℝ))*
          elementary r (fun i => u i-1/2) := by
  have h0 := choose_mul_centeredElementary hr u
  have hp := choose_mul_centeredElementary_pred_two hr u
  unfold lower
  push_cast
  calc
    _ = diagonal m ((m : ℝ)+1) (r+2) *
        (((2*m).choose (r+2) : ℝ)*centeredElementary m (r+2) u) -
        (1/(4*(m : ℝ)))*(((2*m).choose (r+2) : ℝ)*((r : ℝ)+2)*((r : ℝ)+1)*
          centeredElementary m r u) := by ring
    _ = _ := by rw [h0, hp]; ring

lemma centeredDivergence_eq_choose_mul_generator_succ_succ {m r : ℕ}
    (hr : r+2 ≤ 2*m) (x : ℝ) (u : EvenCoordinates m)
    (hz : Function.Injective (fun i => u i-1/2)) :
    centeredDivergence m (r+2) x u =
      ((2*m).choose (r+2) : ℂ)*centeredGenerator m (r+2) x u := by
  have hp := congrArg (fun a : ℝ => (a : ℂ)) (choose_mul_centered_diagonal_lower hr u)
  have hd := congrArg (fun a : ℝ => (a : ℂ)) (choose_mul_centered_diffusion hr u)
  unfold centeredDivergence
  rw [centeredDivergencePolynomial_succ_succ m r x _ hz]
  unfold centeredGenerator
  simp only [show r+2-2 = r by omega, show r+2-1 = r+1 by omega]
  push_cast at hp hd ⊢
  linear_combination -hp - Complex.I*(x : ℂ)*hd

lemma centeredDivergence_eq_choose_mul_generator_one {m : ℕ}
    (hm : 0 < m) (x : ℝ) (u : EvenCoordinates m)
    (hz : Function.Injective (fun i => u i-1/2)) :
    centeredDivergence m 1 x u = ((2*m).choose 1 : ℂ)*centeredGenerator m 1 x u := by
  have hr : 1 ≤ 2*m := by omega
  have hdiag : ((2*m).choose 1 : ℝ) *
      (diagonal m ((m : ℝ)+1) 1*centeredElementary m 1 u +
        lower m 1*centeredElementary m 0 u) =
      diagonal m ((m : ℝ)+1) 1*elementary 1 (fun i => u i-1/2) := by
    simp only [lower, Nat.cast_one, sub_self, mul_zero, zero_div, zero_mul, add_zero]
    rw [mul_left_comm, choose_mul_centeredElementary hr u]
  have hp := congrArg (fun a : ℝ => (a : ℂ)) hdiag
  have hd := congrArg (fun a : ℝ => (a : ℂ)) (choose_mul_centered_diffusion (r := 0) hr u)
  unfold centeredDivergence
  rw [centeredDivergencePolynomial_one m x _ hz]
  unfold centeredGenerator
  norm_num only [Nat.reduceSub, Nat.cast_one, Nat.cast_zero, zero_add] at hd ⊢
  push_cast at hp hd ⊢
  linear_combination -hp - Complex.I*(x : ℂ)*hd

/-- The exact pointwise normalized bridge from coordinate flux divergences
to Fang's centered generator. Degree one is treated without a negative-degree
symmetric polynomial. -/
theorem centeredDivergence_eq_choose_mul_generator {m r : ℕ}
    (hm : 0 < m) (hr0 : 1 ≤ r) (hr : r ≤ 2*m) (x : ℝ) (u : EvenCoordinates m)
    (hz : Function.Injective (fun i => u i-1/2)) :
    centeredDivergence m r x u = ((2*m).choose r : ℂ)*centeredGenerator m r x u := by
  rcases r with _ | _ | r
  · omega
  · exact centeredDivergence_eq_choose_mul_generator_one hm x u hz
  · exact centeredDivergence_eq_choose_mul_generator_succ_succ hr x u hz

end SineBetaBKT.Fang

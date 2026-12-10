module
public import SineBetaBKT.FangKrawtchoukCoefficients
/-! The first Krawtchouk row is the exact integer-coupling Fourier series. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators ComplexConjugate
namespace SineBetaBKT.Fang.Krawtchouk
open SineBetaBKT.Fourier

/-- Correspondence with the signed integer-mode weights in Fang (28). -/
theorem weight_eq_source (m j : ℕ) : weight m j =
    (-1:ℂ)^((j:ℤ)-(m:ℤ))*(Nat.choose (2*m) j:ℂ)/(Nat.choose (2*m) m:ℂ) := by
  have hs : (-1:ℂ)^((j:ℤ)-(m:ℤ)) = (-1:ℂ)^(m+j) := by
    rw [zpow_sub₀ (by norm_num),zpow_natCast,zpow_natCast,div_eq_mul_inv,← inv_pow]
    have hi : (-1:ℂ)⁻¹ = (-1:ℂ) := by norm_num
    rw [hi,pow_add]
    ring
  rw [hs]
  rfl

theorem leadingConstant_ne_zero (m : ℕ) : leadingConstant m ≠ 0 := by
  unfold leadingConstant
  apply div_ne_zero (pow_ne_zero _ (by norm_num))
  exact_mod_cast (Nat.choose_pos (by omega : m ≤ 2*m)).ne'

@[simp] theorem weight_center (m : ℕ) : weight m m = 1 := by
  have hc : (Nat.choose (2*m) m:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : m ≤ 2*m)).ne'
  simp [weight,← two_mul,pow_mul,hc]

/-- The positive columns have exactly the Pochhammer weights. -/
theorem weight_positive (m n : ℕ) (hn : n ≤ m) :
    weight m (m+n) = (fourierWeight (m:ℝ) n:ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hw := weight_succ m (m+n) (by omega)
    have hi := ih (by omega)
    rw [hi] at hw
    rw [show m+(n+1) = m+n+1 by omega]
    rw [fourierWeight_succ]
    have hN : ((2*m-(m+n):ℕ):ℂ) = (m:ℂ)-(n:ℂ) := by rw [Nat.cast_sub (by omega : m+n ≤ 2*m)];push_cast;ring
    rw [hN] at hw
    push_cast at hw ⊢
    have hd : (n:ℂ)+1+(m:ℂ) ≠ 0 := by
      have hp : (0:ℝ) < (n:ℝ)+1+(m:ℝ) := by positivity
      exact_mod_cast hp.ne'
    field_simp
    linear_combination hw

/-- Reflection of the finite column weights. -/
theorem weight_symmetric (m j : ℕ) (hj : j ≤ 2*m) : weight m (2*m-j) = weight m j := by
  have hs : (-1:ℂ)^(m+(2*m-j)) = (-1:ℂ)^(m+j) := by
    calc
      (-1:ℂ)^(m+(2*m-j)) = (-1:ℂ)^((m+(2*m-j))%2) := neg_one_pow_eq_pow_mod_two _
      _ = (-1:ℂ)^((m+j)%2) := by congr 1; omega
      _ = (-1:ℂ)^(m+j) := (neg_one_pow_eq_pow_mod_two _).symm
  simp only [weight,Nat.choose_symm hj,hs]

/-- Pair a finite symmetric interval about its central column. -/
theorem sum_centered (m : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ Finset.range (2*m+1), f j) = f m+
      ∑ n ∈ Finset.range m, (f (m+(n+1))+f (m-(n+1))) := by
  rw [show 2*m+1 = m+(m+1) by omega,Finset.sum_range_add,Finset.sum_range_succ']
  have hl : (∑ j ∈ Finset.range m, f j) = ∑ j ∈ Finset.range m, f (m-(j+1)) := by
    rw [← Finset.sum_range_reflect f m]
    apply Finset.sum_congr rfl
    intro j hj
    congr 1
    omega
  rw [hl,Finset.sum_add_distrib]
  simp only [Nat.add_zero]
  abel

/-- Integer coupling makes the infinite source series a finite sum. -/
theorem fourierSeries_nat (m : ℕ) (u : Modes) :
    fourierSeries (m:ℝ) u = 2*∑ n ∈ Finset.range m,
      fourierWeight (m:ℝ) (n+1)*(u (↑(n+1):ℤ)).re := by
  unfold fourierSeries
  rw [tsum_eq_sum (s := Finset.range m)]
  intro n hn
  rw [fourierWeight_eq_zero_of_nat_lt m (n+1) (by have hnm : m ≤ n := Nat.le_of_not_gt (fun h => hn (Finset.mem_range.2 h));omega),zero_mul]

/-- Exact first-row matching for conjugate-symmetric unweighted modes. -/
theorem transform_zero_fourier (m : ℕ) (u : Modes) (hu0 : u 0 = 1)
    (hu : ∀ n : ℕ, 0 < n → n ≤ m → u (-(n:ℤ)) = conj (u (n:ℤ))) :
    transform m u 0 = (1+fourierSeries (m:ℝ) u:ℝ) := by
  unfold transform
  simp only [S_zero]
  rw [sum_centered]
  have hz : weight m m*u ((m:ℤ)-(m:ℤ)) = 1 := by simp [hu0]
  rw [hz,fourierSeries_nat]
  have hp (n : ℕ) (hn : n < m) :
      weight m (m+(n+1))*u (((m+(n+1):ℕ):ℤ)-(m:ℤ)) +
        weight m (m-(n+1))*u (((m-(n+1):ℕ):ℤ)-(m:ℤ)) =
      ((2*fourierWeight (m:ℝ) (n+1)*(u (↑(n+1):ℤ)).re:ℝ):ℂ) := by
    have hn1 : n+1 ≤ m := by omega
    have hs := weight_symmetric m (m+(n+1)) (by omega)
    rw [show 2*m-(m+(n+1)) = m-(n+1) by omega] at hs
    rw [hs,weight_positive m (n+1) hn1]
    rw [Nat.cast_sub hn1]
    push_cast
    rw [show (m:ℤ)+((n:ℤ)+1)-(m:ℤ) = (n:ℤ)+1 by ring,
      show (m:ℤ)-((n:ℤ)+1)-(m:ℤ) = -((n:ℤ)+1) by ring]
    have hU : u (-((n:ℤ)+1)) = conj (u ((n:ℤ)+1)) := by
      simpa only [Nat.cast_add,Nat.cast_one] using hu (n+1) (by omega) hn1
    rw [hU]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]; ring
  rw [show (∑ n ∈ Finset.range m, _) = ∑ n ∈ Finset.range m,
      ((2*fourierWeight (m:ℝ) (n+1)*(u (↑(n+1):ℤ)).re:ℝ):ℂ) from
    Finset.sum_congr rfl fun n hn => hp n (Finset.mem_range.1 hn)]
  push_cast
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n hn
  ring

end SineBetaBKT.Fang.Krawtchouk

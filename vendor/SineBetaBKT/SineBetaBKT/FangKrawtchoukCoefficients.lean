module

public import SineBetaBKT.FangKrawtchoukGenerating

/-! Coefficient extraction for Fang's Krawtchouk generating identities. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Polynomial
open scoped BigOperators
namespace SineBetaBKT.Fang.Krawtchouk

theorem coeff_theta (f : ℂ[X]) (r : ℕ) : (theta f).coeff r = (r:ℂ)*f.coeff r := by
  cases r with
  | zero => simp [theta]
  | succ r => simp only [theta,coeff_X_mul,coeff_derivative]; push_cast; ring

theorem coeff_spectral (N r : ℕ) (f : ℂ[X]) :
    (spectral N f).coeff r = ((r:ℂ)*((r:ℂ)+1-(N:ℂ))-(N:ℂ))*f.coeff r -
      if 2 ≤ r then (((N:ℂ)-((r-2:ℕ):ℂ))*((N:ℂ)-((r-2:ℕ):ℂ)-1)/4)*f.coeff (r-2) else 0 := by
  simp only [spectral,mul_assoc,coeff_sub,coeff_add,coeff_C_mul,coeff_theta,coeff_X_pow_mul']
  split_ifs with hr
  · ring
  · ring

/-- Adjacent binomial ratios with no division by a weight. -/
theorem weight_succ (m j : ℕ) (_hj : j ≤ 2*m) :
    (j+1:ℂ)*weight m (j+1) = -((2*m-j:ℕ):ℂ)*weight m j := by
  have hc : (Nat.choose (2*m) (j+1):ℂ)*((j:ℂ)+1) =
      (Nat.choose (2*m) j:ℂ)*((2*m-j:ℕ):ℂ) := by
    exact_mod_cast Nat.choose_succ_right_eq (2*m) j
  unfold weight
  rw [show m+(j+1) = (m+j)+1 by omega,pow_succ]
  linear_combination -((-1:ℂ)^(m+j)/(Nat.choose (2*m) m:ℂ))*hc

/-- A cast form of the adjacent choose identity. -/
theorem choose_ratio (N r : ℕ) (hr : r ≤ N) :
    (Nat.choose N (r+1):ℂ)*((r:ℂ)+1) =
      (Nat.choose N r:ℂ)*((N:ℂ)-(r:ℂ)) := by
  have h := Nat.choose_succ_right_eq N r
  exact_mod_cast h

/-- The two-step normalization needed for the second subdiagonal. -/
theorem choose_ratio_two (N r : ℕ) (hr : r+2 ≤ N) :
    (Nat.choose N (r+2):ℂ)*((r:ℂ)+2)*((r:ℂ)+1) =
      (Nat.choose N r:ℂ)*((N:ℂ)-(r:ℂ))*((N:ℂ)-(r:ℂ)-1) := by
  have h0 := choose_ratio N r (by omega)
  have h1 := choose_ratio N (r+1) (by omega)
  push_cast at h1
  linear_combination ((r:ℂ)+1)*h1 + ((N:ℂ)-(r:ℂ)-1)*h0

theorem natDegree_polynomial (m j : ℕ) (hj : j ≤ 2*m) : (polynomial m j).natDegree ≤ 2*m := by
  have hp : plus.natDegree ≤ 1 := by
    exact (natDegree_add_le _ _).trans (max_le (by simp) (by simp))
  have hm : minus.natDegree ≤ 1 := by
    exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  exact natDegree_mul_le.trans ((add_le_add
    (natDegree_pow_le.trans (Nat.mul_le_mul_left j hp))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left (2*m-j) hm))).trans (by omega))

/-- Exact generating identity (30), including its binomial normalization. -/
theorem generating_identity (m j : ℕ) (hj : j ≤ 2*m) :
    polynomial m j = ∑ r ∈ Finset.range (2*m+1),
      C ((Nat.choose (2*m) r:ℂ)*P m r j)*X^r := by
  rw [as_sum_range_C_mul_X_pow' (polynomial m j) ((natDegree_polynomial m j hj).trans_lt (Nat.lt_succ_self _))]
  apply Finset.sum_congr rfl
  intro r hr
  have hc : (Nat.choose (2*m) r:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by have := Finset.mem_range.1 hr;omega : r ≤ 2*m)).ne'
  unfold P
  congr 2
  field_simp

theorem coeff_polynomial_above (m j r : ℕ) (hj : j ≤ 2*m) (hr : 2*m < r) :
    (polynomial m j).coeff r = 0 := coeff_eq_zero_of_natDegree_lt ((natDegree_polynomial m j hj).trans_lt hr)

theorem P_above (m r j : ℕ) (hr : 2*m < r) : P m r j = 0 := by
  simp [P,Nat.choose_eq_zero_of_lt hr]

theorem coeff_X_sq_derivative (f : ℂ[X]) (r : ℕ) :
    (X^2*derivative f).coeff (r+1) = (r:ℂ)*f.coeff r := by
  rw [show X^2*derivative f = X*(theta f) by unfold theta;ring,coeff_X_mul,coeff_theta]

/-- The two coefficient forms of the first-order generating identity. -/
theorem polynomial_first_coeff (m j : ℕ) (hj : j ≤ 2*m) :
    (polynomial m j).coeff 1 = ((j:ℂ)-(m:ℂ))*(polynomial m j).coeff 0 ∧
    ∀ r : ℕ, ((r:ℂ)+2)*(polynomial m j).coeff (r+2) =
      ((j:ℂ)-(m:ℂ))*(polynomial m j).coeff (r+1)-
        (((2*m:ℕ):ℂ)-(r:ℂ))/4*(polynomial m j).coeff r := by
  have h := basis_differential j (2*m-j)
  rw [plus_mul_minus] at h
  have hk : ((j:ℂ)-((2*m-j:ℕ):ℂ))/2 = (j:ℂ)-(m:ℂ) := by rw [Nat.cast_sub hj];push_cast;ring
  have hN : (j:ℂ)+((2*m-j:ℕ):ℂ) = ((2*m:ℕ):ℂ) := by rw [← Nat.cast_add]; congr 1;omega
  rw [hk,hN] at h
  change (1-C (1/4)*X^2)*derivative (polynomial m j) =
    (C ((j:ℂ)-(m:ℂ))-C (((2*m:ℕ):ℂ)/4)*X)*polynomial m j at h
  rw [sub_mul,one_mul,sub_mul,mul_assoc,mul_assoc] at h
  constructor
  · have hc := congrArg (fun f : ℂ[X] => f.coeff 0) h
    simp only [coeff_sub,coeff_C_mul,coeff_X_pow_mul',coeff_derivative,coeff_X_mul_zero] at hc
    simpa using hc
  · intro r
    have hc := congrArg (fun f : ℂ[X] => f.coeff (r+1)) h
    simp only [coeff_sub,coeff_C_mul,coeff_X_mul,coeff_X_sq_derivative,coeff_derivative] at hc
    push_cast at hc ⊢
    linear_combination hc

/-- Extracting coefficients and the binomial normalization gives exactly the
second subdiagonal in (37), including r=0 and r=1. -/
theorem normalized_spectral_coeff (N r : ℕ) (hr : r ≤ N) (f : ℂ[X]) :
    (spectral N f).coeff r/(Nat.choose N r:ℂ) =
      ((r:ℂ)*((r:ℂ)+1-(N:ℂ))-(N:ℂ))*(f.coeff r/(Nat.choose N r:ℂ))-
      (r:ℂ)*((r:ℂ)-1)/4*(f.coeff (r-2)/(Nat.choose N (r-2):ℂ)) := by
  rcases r with _ | (_ | r)
  · simp [coeff_spectral]
  · simp [coeff_spectral]; ring
  · have h0 : (Nat.choose N (r+2):ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
    have h1 : (Nat.choose N r:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : r ≤ N)).ne'
    have hc := choose_ratio_two N r hr
    rw [coeff_spectral]
    simp only [show 2 ≤ r+1+1 by omega,ite_eq_left,show r+1+1-2 = r by omega]
    push_cast
    field_simp
    linear_combination (f.coeff r)*hc

/-- Reindex the left neighboring generating polynomial, with the zero boundary
factor retained. -/
theorem polynomial_lower_shift (m j : ℕ) (hj : j ≤ 2*m) :
    C (j:ℂ)*basis (j-1) (2*m-j+1) = C (j:ℂ)*polynomial m (j-1) := by
  cases j with
  | zero => simp
  | succ j =>
    have he : 2*m-(j+1)+1 = 2*m-j := by omega
    simp only [Nat.succ_sub_one,he,polynomial]

/-- The upper shift is valid at the right boundary as well. -/
theorem polynomial_upper_shift (m j : ℕ) :
    basis (j+1) (2*m-j-1) = polynomial m (j+1) := by
  unfold polynomial
  congr 1

/-- Polynomial version of (37) in the finite column encoding j=k+m. -/
theorem polynomial_spectral (m j : ℕ) (hj : j ≤ 2*m) :
    C ((j:ℂ)*((j:ℂ)-(m:ℂ)-1))*polynomial m (j-1)-
      C (2*((j:ℂ)-(m:ℂ))^2)*polynomial m j-
      C (((2*m:ℕ):ℂ)-(j:ℂ))*C ((j:ℂ)-(m:ℂ)+1)*polynomial m (j+1) =
      spectral (2*m) (polynomial m j) := by
  have h := basis_spectral j (2*m-j)
  have hNat : j+(2*m-j) = 2*m := by omega
  have hk : ((j:ℂ)-((2*m-j:ℕ):ℂ))/2 = (j:ℂ)-(m:ℂ) := by rw [Nat.cast_sub hj]; push_cast; ring
  rw [hNat,hk] at h
  rw [show C ((j:ℂ)*((j:ℂ)-(m:ℂ)-1)) = C ((j:ℂ)-(m:ℂ)-1)*C (j:ℂ) by rw [← C_mul];congr 1;ring,
    mul_assoc,polynomial_lower_shift m j hj,← mul_assoc,← C_mul] at h
  rw [polynomial_upper_shift] at h
  change _ = spectral (2*m) (polynomial m j) at h
  rw [Nat.cast_sub hj] at h
  apply Polynomial.funext
  intro z
  have he := congrArg (eval z) h
  simp only [polynomial,basis,Nat.cast_mul,Nat.cast_ofNat,eval_mul,eval_sub,eval_C] at he ⊢
  linear_combination he

/-- Fang (37) for the actual normalized coefficient polynomials. -/
theorem P_spectral (m r j : ℕ) (hr : r ≤ 2*m) (hj : j ≤ 2*m) :
    (j:ℂ)*((j:ℂ)-(m:ℂ)-1)*P m r (j-1)-
      2*((j:ℂ)-(m:ℂ))^2*P m r j-
      (((2*m:ℕ):ℂ)-(j:ℂ))*((j:ℂ)-(m:ℂ)+1)*P m r (j+1) =
      ((r:ℂ)*((r:ℂ)+1-((2*m:ℕ):ℂ))-((2*m:ℕ):ℂ))*P m r j-
        (r:ℂ)*((r:ℂ)-1)/4*P m (r-2) j := by
  have h := congrArg (fun f : ℂ[X] => f.coeff r/(Nat.choose (2*m) r:ℂ)) (polynomial_spectral m j hj)
  rw [normalized_spectral_coeff _ _ hr] at h
  simp only [mul_assoc,coeff_sub,coeff_C_mul] at h
  unfold P
  convert h using 1; ring

/-- The adjacent coefficient normalization, including the top row where the
next coefficient vanishes by degree. -/
theorem normalized_next_coeff (N r : ℕ) (hr : r ≤ N) (f : ℂ[X]) (hf : f.natDegree ≤ N) :
    ((N:ℂ)-(r:ℂ))*(f.coeff (r+1)/(Nat.choose N (r+1):ℂ)) =
      ((r:ℂ)+1)*f.coeff (r+1)/(Nat.choose N r:ℂ) := by
  by_cases he : r = N
  · subst r
    rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt (Nat.lt_succ_self N))]
    simp
  · have hc := choose_ratio N r hr
    have hn : r+1 ≤ N := by omega
    have h0 : (Nat.choose N r:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
    have h1 : (Nat.choose N (r+1):ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hn).ne'
    field_simp
    linear_combination -(f.coeff (r+1))*hc

/-- The preceding coefficient normalization. -/
theorem normalized_prev_coeff (N r : ℕ) (hr : r+1 ≤ N) (f : ℂ[X]) :
    ((r:ℂ)+1)*(f.coeff r/(Nat.choose N r:ℂ)) =
      ((N:ℂ)-(r:ℂ))*f.coeff r/(Nat.choose N (r+1):ℂ) := by
  have hc := choose_ratio N r (by omega)
  have h0 : (Nat.choose N r:ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos (by omega : r ≤ N)).ne'
  have h1 : (Nat.choose N (r+1):ℂ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hr).ne'
  field_simp
  linear_combination (f.coeff r)*hc

/-- Fang (31), including the top and bottom boundaries. -/
theorem P_index (m r j : ℕ) (hr : r ≤ 2*m) (hj : j ≤ 2*m) :
    (((2*m:ℕ):ℂ)-(r:ℂ))*P m (r+1) j =
      ((j:ℂ)-(m:ℂ))*P m r j-(r:ℂ)/4*P m (r-1) j := by
  have hd := polynomial_first_coeff m j hj
  have hdegree := natDegree_polynomial m j hj
  unfold P
  rw [normalized_next_coeff _ _ hr _ hdegree]
  cases r with
  | zero =>
    simp only [Nat.cast_zero,zero_div,zero_mul,sub_zero,zero_add,one_mul,Nat.choose_zero_right,Nat.cast_one,div_one]
    exact hd.1
  | succ r =>
    have hp := normalized_prev_coeff (2*m) r hr (polynomial m j)
    simp only [Nat.add_sub_cancel] at hp ⊢
    rw [show ((r+1:ℕ):ℂ)/4*((polynomial m j).coeff r/(Nat.choose (2*m) r:ℂ)) =
      (((2*m:ℕ):ℂ)-(r:ℂ))*(polynomial m j).coeff r/(4*(Nat.choose (2*m) (r+1):ℂ)) by
        push_cast at hp ⊢;linear_combination hp/4]
    have he := hd.2 r
    push_cast at he ⊢
    linear_combination he/(Nat.choose (2*m) (r+1):ℂ)

end SineBetaBKT.Fang.Krawtchouk

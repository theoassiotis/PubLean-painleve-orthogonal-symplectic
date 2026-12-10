module
public import SineBetaBKT.FangKrawtchoukCoefficients
/-! The exact finite Krawtchouk intertwining identities. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Topology
open Filter
namespace SineBetaBKT.Fang.Krawtchouk

def finiteTransform (m : ℕ) (v : ℕ → ℂ) (r : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (2*m+1), S m r j*v j

def mode (m j : ℕ) : ℂ := (j:ℂ)-(m:ℂ)

def constantRow (m : ℕ) (v : ℕ → ℂ) (j : ℕ) : ℂ :=
  mode m j*(j:ℂ)/(m:ℂ)*v (j-1) - 2*(mode m j)^2/(m:ℂ)*v j +
    mode m j*((j:ℂ)-((2*m:ℕ):ℂ))/(m:ℂ)*v (j+1)

/-- A boundary-aware finite shift identity. -/
theorem sum_shift (N : ℕ) (f g : ℕ → ℂ) (hf : f 0 = 0) (hg : g N = 0)
    (hstep : ∀ j, j < N → f (j+1) = g j) :
    (∑ j ∈ Finset.range (N+1), f j) = ∑ j ∈ Finset.range (N+1), g j := by
  rw [Finset.sum_range_succ',Finset.sum_range_succ,hf,hg,add_zero,add_zero]
  exact Finset.sum_congr rfl fun j hj => hstep j (Finset.mem_range.1 hj)

/-- The first conjugation SK₀=-XS, without division by any matrix. -/
theorem transform_index (m r : ℕ) (hr : r ≤ 2*m) (v : ℕ → ℂ) :
    finiteTransform m (fun j => mode m j*v j) r =
      (r:ℂ)/4*finiteTransform m v (r-1)+
        (((2*m:ℕ):ℂ)-(r:ℂ))*finiteTransform m v (r+1) := by
  unfold finiteTransform S
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have h := P_index m r j hr (by have := Finset.mem_range.1 hj;omega)
  dsimp only [mode]
  linear_combination -(weight m j*v j)*h

/-- The downshift in the unweighted hierarchy becomes the upper Krawtchouk shift. -/
theorem transform_down (m r : ℕ) (v : ℕ → ℂ) :
    (∑ j ∈ Finset.range (2*m+1), S m r j*(mode m j*(j:ℂ)/(m:ℂ)*v (j-1))) =
      ∑ j ∈ Finset.range (2*m+1), weight m j/(m:ℂ)*
        (-((((2*m:ℕ):ℂ)-(j:ℂ))*((j:ℂ)-(m:ℂ)+1)*P m r (j+1)))*v j := by
  apply sum_shift
  · simp [S,mode]
  · simp
  · intro j hj
    have hw := weight_succ m j (by omega)
    simp only [S,mode,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    rw [Nat.cast_sub (by omega : j ≤ 2*m)] at hw
    push_cast at hw ⊢
    linear_combination (((j:ℂ)-(m:ℂ)+1)*P m r (j+1)*v j/(m:ℂ))*hw

/-- The upshift in the hierarchy becomes the lower Krawtchouk shift. -/
theorem transform_up (m r : ℕ) (v : ℕ → ℂ) :
    (∑ j ∈ Finset.range (2*m+1), S m r j*(mode m j*((j:ℂ)-((2*m:ℕ):ℂ))/(m:ℂ)*v (j+1))) =
      ∑ j ∈ Finset.range (2*m+1), weight m j/(m:ℂ)*
        ((j:ℂ)*((j:ℂ)-(m:ℂ)-1)*P m r (j-1))*v j := by
  symm
  apply sum_shift
  · simp
  · simp [mode]
  · intro j hj
    have hw := weight_succ m j (by omega)
    simp only [S,mode,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    rw [Nat.cast_sub (by omega : j ≤ 2*m)] at hw
    push_cast at hw ⊢
    linear_combination (((j:ℂ)-(m:ℂ))*P m r j*v (j+1)/(m:ℂ))*hw

/-- The second conjugation SC=(Y^(-(m+1))-2I)S. -/
theorem transform_constant (m r : ℕ) (hm : 0 < m) (hr : r ≤ 2*m) (v : ℕ → ℂ) :
    finiteTransform m (constantRow m v) r =
      ((Fang.diagonal m (-((m:ℝ)+1)) r-2:ℝ):ℂ)*finiteTransform m v r+
        (Fang.lower m r:ℂ)*finiteTransform m v (r-2) := by
  have hE : finiteTransform m (constantRow m v) r =
      (∑ j ∈ Finset.range (2*m+1), S m r j*(mode m j*(j:ℂ)/(m:ℂ)*v (j-1))) -
      (∑ j ∈ Finset.range (2*m+1), S m r j*(2*(mode m j)^2/(m:ℂ)*v j)) +
      (∑ j ∈ Finset.range (2*m+1), S m r j*(mode m j*((j:ℂ)-((2*m:ℕ):ℂ))/(m:ℂ)*v (j+1))) := by
    rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    unfold finiteTransform
    apply Finset.sum_congr rfl
    intro j hj
    unfold constantRow
    ring
  rw [hE,transform_down,transform_up]
  unfold finiteTransform S
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  rw [← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have h := P_spectral m r j hr (by have := Finset.mem_range.1 hj;omega)
  simp only [mode,Fang.diagonal,Fang.lower,Complex.ofReal_sub,Complex.ofReal_div,
    Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_natCast,Complex.ofReal_neg,
    Complex.ofReal_one,Complex.ofReal_ofNat]
  push_cast at h ⊢
  have hmc : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp
  linear_combination 4*(weight m j*v j)*h

end SineBetaBKT.Fang.Krawtchouk

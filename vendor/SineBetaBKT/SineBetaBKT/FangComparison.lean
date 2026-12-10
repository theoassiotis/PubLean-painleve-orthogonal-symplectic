module

public import SineBetaBKT.FangEntranceUniqueness
public import SineBetaBKT.FangNormalization

/-! Comparison of the two regular solutions in Fang's real
positive-axis system. The two source constructions feed this
interface with their exact first coordinates and entrance values. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter
open scoped Topology

namespace SineBetaBKT.Fang

theorem HasTraceODE.const_mul {m : ℕ} {η c : ℝ} {K : ℝ → ℕ → ℂ}
    (h : HasTraceODE m η c K) (a : ℂ) :
    HasTraceODE m η c (fun x r => a*K x r) := by
  intro x hx r hr
  convert (h x hx r hr).const_mul a using 1
  unfold traceRow
  ring

theorem HasTraceEntrance.const_mul {m : ℕ} {K : ℝ → ℕ → ℂ} {v : ℕ → ℂ}
    (h : HasTraceEntrance m K v) (a : ℂ) :
    HasTraceEntrance m (fun x r => a*K x r) (fun r => a*v r) :=
  fun r hr => (h r hr).const_mul a

/-- With the normalized phase entrance, the phase observable is
the first coordinate of the reflected Selberg trace times its
source prefactor. -/
theorem trace_first_eq_selbergProfile_of_entrances {m : ℕ} (hm : 0 < m)
    {L K : ℝ → ℕ → ℂ} {v : ℕ → ℂ}
    (hL : HasTraceODE m (-((m:ℝ)+1)) 2 L)
    (hLe : HasTraceEntrance m L (lastVector m ((-1:ℂ)^m/((2*m).choose m:ℂ))))
    (hK : HasTraceODE m ((m:ℝ)+1) 0 K)
    (hKe : HasTraceEntrance m K v) (hK₀ : v 0 = 1)
    (hFirst : ∀ x, K x 0 = Selberg.centeredFourier m x) :
    ∀ x : ℝ, 0 < x → (L x 0).re = Selberg.evenProfile m x := by
  let a := (Selberg.profileCoefficient m:ℂ)
  have hO := (reflectTrace_hasTraceODE hm hK).const_mul a
  have hE := (reflectTrace_hasTraceEntrance hKe hK₀).const_mul a
  have he : (fun r => a*lastVector m (selbergEntranceConstant m) r) =
      lastVector m ((-1:ℂ)^m/((2*m).choose m:ℂ)) := by
    funext r
    by_cases h : r = 2*m
    · simpa only [lastVector,h,ite_true,a] using profileCoefficient_mul_selbergEntranceConstant hm
    · simp [lastVector,h]
  rw [he] at hE
  intro x hx
  have hEq := shiftedTrace_unique hm hL hO hLe hE x hx 0 (Nat.zero_le _)
  change L x 0 = a*reflectTrace m K x 0 at hEq
  rw [hEq,reflectTrace_first,hFirst]
  simp only [Selberg.evenProfile,a,← Complex.ofReal_pow,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  ring

end SineBetaBKT.Fang

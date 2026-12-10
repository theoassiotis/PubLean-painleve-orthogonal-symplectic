module

public import SineBetaBKT.FangSystem
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A positive-axis uniqueness proof for the regular entrance of the
shifted Fang system. The constant matrix is lower triangular with
nonpositive diagonal. An integrating factor treats a single row,
and the first-order coupling then gives a contraction near zero. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter Finset
open scoped BigOperators Topology

namespace SineBetaBKT.Fang

private theorem ofReal_nonzero {x : ℝ} (hx : 0 < x) : (x:ℂ) ≠ 0 := by
  exact_mod_cast hx.ne'

private theorem norm_le_of_damped_row {f load : ℝ → ℂ} {α B b : ℝ}
    (hα : 0 ≤ α) (hB : 0 ≤ B)
    (hzero : Tendsto f (𝓝[>] (0:ℝ)) (𝓝 0))
    (hrow : ∀ t ∈ Ioc 0 b, HasDerivAt f (-(α:ℂ)/(t:ℂ)*f t+load t) t)
    (hload : ∀ t ∈ Ioc 0 b, ‖load t‖ ≤ B)
    {x : ℝ} (hx : x ∈ Ioc 0 b) :
    ‖f x‖ ≤ x*B := by
  let G (t : ℝ) := (t^α:ℝ) • f t
  have hG (t : ℝ) (ht : t ∈ Ioc 0 b) :
      HasDerivAt G ((t^α:ℝ) • load t) t := by
    have hp := Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.1.ne')
    convert hp.smul (hrow t ht) using 1
    change ((t^α:ℝ):ℂ)*load t =
      ((t^α:ℝ):ℂ)*(-(α:ℂ)/(t:ℂ)*f t+load t)+
        ((α*t^(α-1):ℝ):ℂ)*f t
    rw [Real.rpow_sub_one ht.1.ne',Complex.ofReal_mul,Complex.ofReal_div]
    ring
  have hGzero : Tendsto G (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [G,smul_zero] using
      ((Real.continuousAt_rpow_const 0 α (Or.inr hα)).tendsto.mono_left nhdsWithin_le_nhds).smul hzero
  have hnear : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), s ∈ Ioc 0 x := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hx.1).filter_mono nhdsWithin_le_nhds] with s hs hlt
    exact ⟨hs,hlt.le⟩
  have hdiff : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), ‖G x-G s‖ ≤ x^α*B*x := by
    filter_upwards [hnear] with s hs
    have hsub (t : ℝ) (ht : t ∈ Icc s x) : t ∈ Ioc 0 b :=
      ⟨hs.1.trans_le ht.1,ht.2.trans hx.2⟩
    have hbound (t : ℝ) (ht : t ∈ Icc s x) : ‖(t^α:ℝ) • load t‖ ≤ x^α*B := by
      have ht' := hsub t ht
      rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg ht'.1.le _)]
      exact mul_le_mul (Real.rpow_le_rpow ht'.1.le ht.2 hα) (hload t ht') (norm_nonneg _)
        (Real.rpow_nonneg hx.1.le _)
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun t ht => (hG t (hsub t ht)).hasDerivWithinAt)
      (fun t ht => hbound t (Ico_subset_Icc_self ht)) x ⟨hs.2,le_rfl⟩
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith [hs.1])
      (mul_nonneg (Real.rpow_nonneg hx.1.le _) hB))
  have hlim : Tendsto (fun s => ‖G x-G s‖) (𝓝[>] (0:ℝ)) (𝓝 ‖G x‖) := by
    simpa only [sub_zero] using (tendsto_const_nhds.sub hGzero).norm
  have hf := le_of_tendsto hlim hdiff
  change ‖(x^α:ℝ) • f x‖ ≤ _ at hf
  rw [norm_smul,Real.norm_of_nonneg (Real.rpow_nonneg hx.1.le _),mul_assoc,mul_comm B x] at hf
  exact le_of_mul_le_mul_left hf (Real.rpow_pos_of_pos hx.1 _)

private def adjacentRow (m : ℕ) (v : ℕ → ℂ) (r : ℕ) : ℂ :=
  Complex.I*((r:ℂ)/4*v (r-1)+(((2*m:ℕ):ℂ)-(r:ℂ))*v (r+1))

private theorem adjacentRow_bound {m : ℕ} {v : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ j ≤ 2*m, ‖v j‖ ≤ B) {r : ℕ} (hr : r ≤ 2*m) :
    ‖adjacentRow m v r‖ ≤ ((2*m:ℕ):ℝ)*B := by
  have hR : (r:ℝ) ≤ ((2*m:ℕ):ℝ) := by exact_mod_cast hr
  have hsub : 0 ≤ ((2*m:ℕ):ℝ)-(r:ℝ) := sub_nonneg.mpr hR
  have hprev : ‖v (r-1)‖ ≤ B := hv (r-1) (by omega)
  have hupper : ‖(((2*m:ℕ):ℂ)-(r:ℂ))*v (r+1)‖ ≤
      (((2*m:ℕ):ℝ)-(r:ℝ))*B := by
    by_cases ht : r+1 ≤ 2*m
    · rw [norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_natCast,
        ← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg hsub]
      exact mul_le_mul_of_nonneg_left (hv (r+1) ht) hsub
    · have he : r = 2*m := by omega
      simp [he]
  have hlower : ‖(r:ℂ)/4*v (r-1)‖ ≤ (r:ℝ)/4*B := by
    rw [norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_ofNat,
      ← Complex.ofReal_div,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hprev (by positivity)
  unfold adjacentRow
  rw [norm_mul,Complex.norm_I,one_mul]
  refine (norm_add_le _ _).trans ((add_le_add hlower hupper).trans ?_)
  nlinarith [mul_nonneg (show 0 ≤ (r:ℝ) by positivity) hB]

private theorem diagonal_sub_two_eq {m : ℕ} (hm : 0 < m) (r : ℕ) :
    diagonal m (-((m:ℝ)+1)) r-2 = ((r:ℝ)-((2*m:ℕ):ℝ))*((r:ℝ)+1)/(m:ℝ) := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hm
  unfold diagonal
  push_cast
  field_simp
  ring

private theorem diagonal_sub_two_nonpos {m : ℕ} (hm : 0 < m) {r : ℕ} (hr : r ≤ 2*m) :
    diagonal m (-((m:ℝ)+1)) r-2 ≤ 0 := by
  rw [diagonal_sub_two_eq hm]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast hr)) (by positivity)

private def rowLoad (m : ℕ) (x : ℝ) (v : ℕ → ℂ) (r : ℕ) : ℂ :=
  (lower m r:ℂ)/(x:ℂ)*v (r-2)+adjacentRow m v r

private theorem traceRow_over_eq {m : ℕ} {η c x : ℝ} (hx : 0 < x) (v : ℕ → ℂ) (r : ℕ) :
    traceRow m η c x v r/(x:ℂ) =
      ((diagonal m η r-c:ℝ):ℂ)/(x:ℂ)*v r+rowLoad m x v r := by
  unfold traceRow rowLoad adjacentRow
  field_simp [ofReal_nonzero hx]
  ring

private def rowBound (m : ℕ) : ℕ → ℝ
  | 0 => ((2*m:ℕ):ℝ)
  | 1 => ((2*m:ℕ):ℝ)
  | r+2 => |lower m (r+2)| * rowBound m r+((2*m:ℕ):ℝ)

private theorem rowBound_nonneg (m r : ℕ) : 0 ≤ rowBound m r := by
  induction r using Nat.strong_induction_on with
  | h r IH =>
    obtain _ | _ | r := r
    · simp [rowBound]
    · simp [rowBound]
    · rw [rowBound]
      exact add_nonneg (mul_nonneg (abs_nonneg _) (IH r (by omega))) (by positivity)

private theorem norm_le_rowBound {m : ℕ} (hm : 0 < m) {D : ℝ → ℕ → ℂ}
    (hD : HasTraceODE m (-((m:ℝ)+1)) 2 D) (hzero : HasTraceEntrance m D (fun _ => 0))
    {B b : ℝ} (hB : 0 ≤ B) (hcap : ∀ t ∈ Ioc 0 b, ∀ r ≤ 2*m, ‖D t r‖ ≤ B)
    (r : ℕ) (hr : r ≤ 2*m) (x : ℝ) (hx : x ∈ Ioc 0 b) :
    ‖D x r‖ ≤ x*(rowBound m r*B) := by
  induction r using Nat.strong_induction_on generalizing x with
  | h r IH =>
    have hδα : 0 ≤ 2-diagonal m (-((m:ℝ)+1)) r := by
      linarith [diagonal_sub_two_nonpos hm hr]
    have hrow (t : ℝ) (ht : t ∈ Ioc 0 b) :
        HasDerivAt (fun s => D s r)
          (-((2-diagonal m (-((m:ℝ)+1)) r:ℝ):ℂ)/(t:ℂ)*D t r+rowLoad m t (D t) r) t := by
      have hd := hD t ht.1 r hr
      rw [traceRow_over_eq ht.1] at hd
      convert hd using 1
      push_cast
      ring
    refine norm_le_of_damped_row hδα (mul_nonneg (rowBound_nonneg m r) hB) (hzero r hr) hrow ?_ hx
    intro t ht
    have hupper := adjacentRow_bound hB (hcap t ht) hr
    obtain _ | _ | r := r
    · simpa only [rowLoad,lower, Nat.cast_zero,neg_zero,zero_mul,zero_div,
        Complex.ofReal_zero,zero_add,rowBound] using hupper
    · simpa only [rowLoad,lower, Nat.cast_one,sub_self,mul_zero,neg_zero,zero_div,
        Complex.ofReal_zero,zero_mul,zero_add,rowBound] using hupper
    · have hprev := IH r (by omega) (by omega) t ht
      have hl :
          ‖(lower m (r+2):ℂ)/(t:ℂ)*D t ((r+2)-2)‖ ≤
            |lower m (r+2)| * (rowBound m r*B) := by
        rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ht.1.le,
          show r+2-2=r by omega]
        have hn : 0 ≤ |lower m (r+2)| / t := div_nonneg (abs_nonneg _) ht.1.le
        refine (mul_le_mul_of_nonneg_left hprev hn).trans_eq ?_
        field_simp [ht.1.ne']
      unfold rowLoad
      refine (norm_add_le _ _).trans ((add_le_add hl hupper).trans_eq ?_)
      rw [rowBound]
      ring

private theorem exists_eq_zero_near_entrance {m : ℕ} (hm : 0 < m) {D : ℝ → ℕ → ℂ}
    (hD : HasTraceODE m (-((m:ℝ)+1)) 2 D) (hzero : HasTraceEntrance m D (fun _ => 0)) :
    ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Set.Ioc 0 b, ∀ r ≤ 2*m, D t r = 0 := by
  have hnear : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), ∀ r ∈ range (2*m+1), ‖D t r‖ < 1 := by
    apply (eventually_all_finset _).2
    intro r hr
    have ht : Tendsto (fun t => ‖D t r‖) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa only [norm_zero] using (hzero r (by have := mem_range.mp hr; omega)).norm
    exact ht.eventually (eventually_lt_nhds zero_lt_one)
  obtain ⟨δ,hδ,hδcap⟩ := Metric.mem_nhdsWithin_iff.1 hnear
  let C := 1+∑ r ∈ range (2*m+1), rowBound m r
  have hC : 0 < C :=
    add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun r _ => rowBound_nonneg _ _)
  have hCcap (r : ℕ) (hr : r ≤ 2*m) : rowBound m r ≤ C := by
    have h := single_le_sum (f := rowBound m) (s := range (2*m+1))
      (fun j _ => rowBound_nonneg m j) (mem_range.mpr (by omega : r < 2*m+1))
    dsimp only [C]
    linarith
  let b := min (δ/2) (1/(2*C))
  have hb : 0 < b := lt_min (by positivity) (by positivity)
  have hbδ : b < δ := (min_le_left _ _).trans_lt (by linarith)
  have hbC : b*C < 1 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (δ/2) (1/(2*C))) hC.le
    have hc : (1/(2*C))*C = (1:ℝ)/2 := by field_simp [hC.ne']
    change b*C ≤ _ at h
    rw [hc] at h
    linarith
  let S := {z : ℝ | z=0 ∨ ∃ t ∈ Ioc 0 b, ∃ r ≤ 2*m, z=‖D t r‖}
  have hS0 : 0 ∈ S := Or.inl rfl
  have hSbdd : BddAbove S := by
    refine ⟨1,?_⟩
    rintro z (rfl | ⟨t,ht,r,hr,rfl⟩)
    · exact zero_le_one
    have hOpen : t ∈ Metric.ball (0:ℝ) δ ∩ Ioi 0 := by
      refine ⟨?_,ht.1⟩
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos ht.1]
      exact ht.2.trans_lt hbδ
    exact (hδcap hOpen r (mem_range.mpr (by omega))).le
  let B := sSup S
  have hB : 0 ≤ B := le_csSup hSbdd hS0
  have hcap (t : ℝ) (ht : t ∈ Ioc 0 b) (r : ℕ) (hr : r ≤ 2*m) :
      ‖D t r‖ ≤ B := le_csSup hSbdd (Or.inr ⟨t,ht,r,hr,rfl⟩)
  have hcontraction : B ≤ (b*C)*B := by
    apply csSup_le ⟨0,hS0⟩
    rintro z (rfl | ⟨t,ht,r,hr,rfl⟩)
    · exact mul_nonneg (mul_nonneg hb.le hC.le) hB
    calc
      _ ≤ t*(rowBound m r*B) := norm_le_rowBound hm hD hzero hB hcap r hr t ht
      _ ≤ b*(C*B) := mul_le_mul ht.2 (mul_le_mul_of_nonneg_right (hCcap r hr) hB)
        (mul_nonneg (rowBound_nonneg m r) hB) hb.le
      _ = _ := by ring
  have hBzero : B = 0 := by
    apply le_antisymm _ hB
    by_contra! hp
    have hlt := mul_lt_mul_of_pos_right hbC hp
    rw [one_mul] at hlt
    exact (not_lt_of_ge hcontraction) hlt
  refine ⟨b,hb,fun t ht r hr => norm_le_zero_iff.mp ?_⟩
  simpa only [hBzero] using hcap t ht r hr

private theorem eq_zero_from_positive_time {m : ℕ} {D : ℝ → ℕ → ℂ}
    (hD : HasTraceODE m (-((m:ℝ)+1)) 2 D)
    {b : ℝ} (hb : 0 < b) (hzero : ∀ r ≤ 2*m, D b r = 0)
    {x : ℝ} (hx : b ≤ x) (r : ℕ) (hr : r ≤ 2*m) :
    D x r = 0 := by
  let f (t : ℝ) (i : Fin (2*m+1)) := D t i
  let f' (t : ℝ) (i : Fin (2*m+1)) :=
    traceRow m (-((m:ℝ)+1)) 2 t (D t) i/(t:ℂ)
  have hd (t : ℝ) (ht : 0 < t) : HasDerivAt f (f' t) t := by
    apply hasDerivAt_pi.2
    intro i
    exact hD t ht i (by have := i.isLt; omega)
  have hcont : ContinuousOn f (Icc b x) := fun t ht =>
    (hd t (hb.trans_le ht.1)).continuousAt.continuousWithinAt
  have hf0 : f b = 0 := by
    funext i
    exact hzero i (by have := i.isLt; omega)
  let C (i : ℕ) := |diagonal m (-((m:ℝ)+1)) i-2| + |lower m i|
  have hC (i : ℕ) : 0 ≤ C i := add_nonneg (abs_nonneg _) (abs_nonneg _)
  let T := ∑ i ∈ range (2*m+1), C i
  have hT : 0 ≤ T := sum_nonneg fun i _ => hC i
  let K := T/b+((2*m:ℕ):ℝ)
  have hK : 0 ≤ K := add_nonneg (div_nonneg hT hb.le) (by positivity)
  have hn (t : ℝ) (ht : t ∈ Ico b x) : ‖f' t‖ ≤ K*‖f t‖ := by
    have ht0 := hb.trans_le ht.1
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg hK (norm_nonneg _))]
    intro i
    have hi : (i:ℕ) ≤ 2*m := by have := i.isLt; omega
    have hDcap (j : ℕ) (hj : j ≤ 2*m) : ‖D t j‖ ≤ ‖f t‖ :=
      norm_le_pi_norm (f t) ⟨j,by omega⟩
    change ‖traceRow m (-((m:ℝ)+1)) 2 t (D t) i/(t:ℂ)‖ ≤ _
    rw [traceRow_over_eq ht0, rowLoad]
    have hmain (a : ℝ) (j : ℕ) (hj : j ≤ 2*m) :
        ‖(a:ℂ)/(t:ℂ)*D t j‖ ≤ (|a|/b)*‖f t‖ := by
      rw [norm_mul,norm_div,Complex.norm_real,Complex.norm_real,Real.norm_of_nonneg ht0.le]
      exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg _) hb ht.1) (hDcap j hj)
        (norm_nonneg _) (div_nonneg (abs_nonneg _) hb.le)
    have hsum : (|diagonal m (-((m:ℝ)+1)) i-2| / b)*‖f t‖ +
        (|lower m i| / b)*‖f t‖+((2*m:ℕ):ℝ)*‖f t‖ ≤ K*‖f t‖ := by
      have hCi : C i ≤ T := single_le_sum (f := C) (s := range (2*m+1))
        (fun j _ => hC j) (mem_range.mpr i.isLt)
      calc
        _ = (C i/b+((2*m:ℕ):ℝ))*‖f t‖ := by unfold C; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (add_le_add_left (div_le_div_of_nonneg_right hCi hb.le) _) (norm_nonneg _)
    refine (norm_add_le _ _).trans ((add_le_add (hmain _ _ hi)
      ((norm_add_le _ _).trans (add_le_add (hmain _ _ (by omega))
        (adjacentRow_bound (norm_nonneg _) hDcap hi)))).trans ?_)
    exact le_trans (by rw [add_assoc]) hsum
  have hz := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    hcont (fun t ht => (hd t (hb.trans_le ht.1)).hasDerivWithinAt) hf0 hn x ⟨hx,le_rfl⟩
  exact congrFun hz ⟨r,by omega⟩

/-- The exponent-two branch in the source is determined by its regular
entrance on the positive real axis. This version needs only the right limits. -/
theorem shiftedTrace_unique {m : ℕ} (hm : 0 < m) {K L : ℝ → ℕ → ℂ} {v : ℕ → ℂ}
    (hK : HasTraceODE m (-((m:ℝ)+1)) 2 K) (hL : HasTraceODE m (-((m:ℝ)+1)) 2 L)
    (hKe : HasTraceEntrance m K v) (hLe : HasTraceEntrance m L v) :
    ∀ x : ℝ, 0 < x → ∀ r : ℕ, r ≤ 2*m → K x r = L x r := by
  let D (x : ℝ) (r : ℕ) := K x r-L x r
  have hD : HasTraceODE m (-((m:ℝ)+1)) 2 D := by
    intro x hx r hr
    convert (hK x hx r hr).fun_sub (hL x hx r hr) using 1
    simp only [D,traceRow]
    ring
  have hDe : HasTraceEntrance m D (fun _ => 0) := by
    intro r hr
    simpa only [D,sub_self] using (hKe r hr).sub (hLe r hr)
  obtain ⟨b,hb,hlocal⟩ := exists_eq_zero_near_entrance hm hD hDe
  intro x hx r hr
  apply sub_eq_zero.mp
  by_cases hxb : x ≤ b
  · exact hlocal x ⟨hx,hxb⟩ r hr
  · exact eq_zero_from_positive_time hD hb (hlocal b ⟨hb,le_rfl⟩) (le_of_not_ge hxb) r hr

end SineBetaBKT.Fang

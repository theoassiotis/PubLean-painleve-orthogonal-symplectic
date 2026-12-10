module
public import SineBetaBKT.FangKrawtchoukTransform
public import SineBetaBKT.FangKrawtchoukFourier
/-! Fang's closed transformed equation from the checked unweighted hierarchy. -/
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped BigOperators Topology ComplexConjugate
open Filter
namespace SineBetaBKT.Fang.Krawtchouk
open SineBetaBKT.Fourier

def transformed (m : ℕ) (q : ℝ → Modes) (x : ℝ) (r : ℕ) : ℂ := transform m (q x) r

theorem finiteTransform_modes (m : ℕ) (u : Modes) (r : ℕ) :
    finiteTransform m (fun j => u ((j:ℤ)-(m:ℤ))) r = transform m u r := rfl

/-- Exact closure at the integer coupling, including the omitted boundary rows. -/
theorem momentSlope_closed (m j : ℕ) (x : ℝ) (u : Modes) :
    momentSlope (m:ℝ) x u ((j:ℤ)-(m:ℤ)) =
      Complex.I*mode m j*u ((j:ℤ)-(m:ℤ))+
        (x:ℂ)⁻¹*constantRow m (fun l => u ((l:ℤ)-(m:ℤ))) j := by
  change Complex.I*((((j:ℤ)-(m:ℤ):ℤ):ℂ)*u ((j:ℤ)-(m:ℤ)))+
    (x:ℂ)⁻¹*(-(decay (m:ℝ):ℂ)*(((j:ℤ)-(m:ℤ):ℤ):ℂ)^2*u ((j:ℤ)-(m:ℤ))+
      Fourier.lower (m:ℝ) ((j:ℤ)-(m:ℤ))*u (((j:ℤ)-(m:ℤ))-1)+
      Fourier.upper (m:ℝ) ((j:ℤ)-(m:ℤ))*u (((j:ℤ)-(m:ℤ))+1)) = _
  dsimp only [Fourier.lower,Fourier.upper,decay,constantRow,mode]
  have hn : ((j+1:ℕ):ℤ)-(m:ℤ) = ((j:ℤ)-(m:ℤ))+1 := by push_cast;ring
  by_cases hj : j = 0
  · subst j
    push_cast
    ring_nf
  · have hp : ((j-1:ℕ):ℤ)-(m:ℤ) = ((j:ℤ)-(m:ℤ))-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ j)]
      push_cast
      ring
    rw [hp,hn]
    push_cast
    ring

/-- The transformed actual hierarchy satisfies Fang (39) before multiplication
by x², namely the shifted parameter system in (34). -/
theorem hasTraceODE_of_momentHierarchy {m : ℕ} (hm : 0 < m) {q : ℝ → Modes}
    (hq : HasMomentHierarchy (m:ℝ) q) :
    HasTraceODE m (-((m:ℝ)+1)) 2 (transformed m q) := by
  intro x hx r hr
  have hd := HasDerivAt.fun_sum (u := Finset.range (2*m+1))
    (fun j hj => (hq x hx ((j:ℤ)-(m:ℤ))).const_mul (S m r j))
  change HasDerivAt (fun t => transformed m q t r)
    (∑ j ∈ Finset.range (2*m+1), S m r j*momentSlope (m:ℝ) x (q x) ((j:ℤ)-(m:ℤ))) x at hd
  have hderiv : (∑ j ∈ Finset.range (2*m+1), S m r j*momentSlope (m:ℝ) x (q x) ((j:ℤ)-(m:ℤ))) =
      traceRow m (-((m:ℝ)+1)) 2 x (transformed m q x) r/(x:ℂ) := by
    simp_rw [momentSlope_closed]
    have he : (∑ j ∈ Finset.range (2*m+1), S m r j*
        (Complex.I*mode m j*q x ((j:ℤ)-(m:ℤ))+(x:ℂ)⁻¹*constantRow m (fun l => q x ((l:ℤ)-(m:ℤ))) j)) =
        Complex.I*finiteTransform m (fun j => mode m j*q x ((j:ℤ)-(m:ℤ))) r+
          (x:ℂ)⁻¹*finiteTransform m (constantRow m (fun l => q x ((l:ℤ)-(m:ℤ)))) r := by
      unfold finiteTransform
      rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    rw [he,transform_index m r hr,transform_constant m r hm hr]
    simp_rw [finiteTransform_modes]
    change Complex.I*((r:ℂ)/4*transform m (q x) (r-1)+
      (((2*m:ℕ):ℂ)-(r:ℂ))*transform m (q x) (r+1))+
      (x:ℂ)⁻¹*(((Fang.diagonal m (-((m:ℝ)+1)) r-2:ℝ):ℂ)*transform m (q x) r+
        (Fang.lower m r:ℂ)*transform m (q x) (r-2)) = _
    unfold traceRow transformed
    have hxc : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    field_simp
    ring
  rw [hderiv] at hd
  exact hd

/-- Only a coordinatewise right entrance is needed for the leading vector. -/
theorem hasTraceEntrance_of_momentEntrance (m : ℕ) {q : ℝ → Modes}
    (hq : ∀ k : ℤ, Tendsto (fun x => q x k) (𝓝[>] (0:ℝ)) (𝓝 1)) :
    HasTraceEntrance m (transformed m q) (lastVector m (leadingConstant m)) := by
  intro r hr
  have hh : Tendsto (fun x => transformed m q x r) (𝓝[>] (0:ℝ))
      (𝓝 (transform m (fun _ => 1) r)) := by
    change Tendsto (fun x => ∑ j ∈ Finset.range (2*m+1), S m r j*q x ((j:ℤ)-(m:ℤ))) _
      (𝓝 (∑ j ∈ Finset.range (2*m+1), S m r j*1))
    apply tendsto_finsetSum
    intro j hj
    exact tendsto_const_nhds.mul (hq ((j:ℤ)-(m:ℤ)))
  rw [transform_one m r hr] at hh
  exact hh

/-- The first transformed row is the finite Qu–Valkó Fourier combination. -/
theorem transformed_firstRow (m : ℕ) (q : ℝ → Modes) (x : ℝ) (hq0 : q x 0 = 1)
    (hqconj : ∀ n : ℕ, 0 < n → n ≤ m → q x (-(n:ℤ)) = conj (q x (n:ℤ))) :
    transformed m q x 0 = ((1+fourierSeries (m:ℝ) (q x):ℝ):ℂ) :=
  transform_zero_fourier m (q x) hq0 hqconj

/-- Fang's M=x²SQ. -/
def scaled (m : ℕ) (q : ℝ → Modes) (x : ℝ) (r : ℕ) : ℂ := (x:ℂ)^2*transformed m q x r

/-- The x² gauge removes the shift, giving exactly Fang (39). -/
theorem hasTraceODE_scaled {m : ℕ} (hm : 0 < m) {q : ℝ → Modes}
    (hq : HasMomentHierarchy (m:ℝ) q) :
    HasTraceODE m (-((m:ℝ)+1)) 0 (scaled m q) := by
  have hL := hasTraceODE_of_momentHierarchy hm hq
  intro x hx r hr
  have hp : HasDerivAt (fun t : ℝ => (t:ℂ)^2) (2*(x:ℂ)) x := by
    convert ((hasDerivAt_id x).ofReal_comp.pow 2) using 1
    · funext t; rfl
    · simp
  have h := hp.mul (hL x hx r hr)
  change HasDerivAt (fun t => scaled m q t r)
    ((2*(x:ℂ))*transformed m q x r+(x:ℂ)^2*(traceRow m (-((m:ℝ)+1)) 2 x (transformed m q x) r/(x:ℂ))) x at h
  convert h using 1
  unfold traceRow scaled
  have hxc : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  push_cast
  field_simp
  ring

/-- Exact normalized leading vector, requiring only the right entrance. The
stronger O(x³) remainder in Fang (41) would additionally use regularity at zero. -/
theorem scaled_leading_limit (m : ℕ) {q : ℝ → Modes}
    (hq : ∀ k : ℤ, Tendsto (fun x => q x k) (𝓝[>] (0:ℝ)) (𝓝 1))
    (r : ℕ) (hr : r ≤ 2*m) :
    Tendsto (fun x => scaled m q x r/(x:ℂ)^2) (𝓝[>] (0:ℝ))
      (𝓝 (lastVector m (leadingConstant m) r)) := by
  have h := hasTraceEntrance_of_momentEntrance m hq r hr
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  unfold scaled
  have hxc : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (show 0 < x from hx).ne'
  field_simp

theorem scaled_firstRow (m : ℕ) (q : ℝ → Modes) (x : ℝ) (hq0 : q x 0 = 1)
    (hqconj : ∀ n : ℕ, 0 < n → n ≤ m → q x (-(n:ℤ)) = conj (q x (n:ℤ))) :
    scaled m q x 0 = (x:ℂ)^2*((1+fourierSeries (m:ℝ) (q x):ℝ):ℂ) := by
  unfold scaled
  rw [transformed_firstRow m q x hq0 hqconj]

end SineBetaBKT.Fang.Krawtchouk

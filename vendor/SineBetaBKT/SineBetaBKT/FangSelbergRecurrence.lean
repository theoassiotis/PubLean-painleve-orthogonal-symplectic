module

public import SineBetaBKT.FangSelbergTrace

/-! A receiving bridge from the explicit summed centered Selberg
integration-by-parts identity to Fang's differential system (52).
The analytic integration-by-parts identity is kept as a named premise here. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory
open scoped BigOperators Topology
namespace SineBetaBKT.Fang
open Selberg

/-- The normalized polynomial obtained by expanding and symmetrizing the
centered divergence sum in Fang §5. No parameter derivatives occur here. -/
def centeredGenerator (m r : ℕ) (x : ℝ) (u : EvenCoordinates m) : ℂ :=
  (diagonal m ((m : ℝ)+1) r : ℂ)*(centeredElementary m r u : ℂ) +
    (lower m r : ℂ)*(centeredElementary m (r-2) u : ℂ) +
    Complex.I*(x : ℂ)*(((r : ℂ)/4)*(centeredElementary m (r-1) u : ℂ) +
      (((2*m : ℕ) : ℂ)-(r : ℂ))*(centeredElementary m (r+1) u : ℂ) -
      (centeredStatistic m u : ℂ)*(centeredElementary m r u : ℂ))

def centeredGeneratorKernel (m r : ℕ) (x : ℝ) (u : EvenCoordinates m) : ℂ :=
  Complex.exp (Complex.I*(x : ℂ)*(centeredStatistic m u : ℂ)) *
    centeredGenerator m r x u*(evenWeight m u : ℂ)

/-- The remaining integration-by-parts assertion is an explicit integral
of a known polynomial against the actual Selberg weight, rather than a
hypothesis asserting a differential equation for an abstract vector. -/
def HasCenteredSelbergIBP (m : ℕ) : Prop :=
  ∀ x : ℝ, 0 < x → ∀ r : ℕ, 1 ≤ r → r ≤ 2*m →
    (∫ u, centeredGeneratorKernel m r x u ∂productVolume m)=0

lemma centeredGeneratorKernel_eq_row (m r : ℕ) (x : ℝ) (u : EvenCoordinates m) :
    centeredGeneratorKernel m r x u =
      traceRow m ((m : ℝ)+1) 0 x (fun j => traceKernel m j (x : ℂ) u) r -
        (x : ℂ)*traceKernelDeriv m r (x : ℂ) u := by
  unfold centeredGeneratorKernel centeredGenerator traceRow traceKernelDeriv traceKernel
  simp only [sub_zero]
  ring

lemma integrable_traceRow {m : ℕ} (hm : 0 < m) (r : ℕ) (x : ℝ) :
    Integrable (fun u => traceRow m ((m : ℝ)+1) 0 x
      (fun j => traceKernel m j (x : ℂ) u) r) (productVolume m) := by
  unfold traceRow
  exact (((integrable_traceKernel hm r (x : ℂ)).const_mul _).add
    ((integrable_traceKernel hm (r-2) (x : ℂ)).const_mul _)).add
      ((((integrable_traceKernel hm (r-1) (x : ℂ)).const_mul _).add
        ((integrable_traceKernel hm (r+1) (x : ℂ)).const_mul _)).const_mul _)

lemma integral_traceRow {m : ℕ} (hm : 0 < m) (r : ℕ) (x : ℝ) :
    (∫ u, traceRow m ((m : ℝ)+1) 0 x (fun j => traceKernel m j (x : ℂ) u) r ∂productVolume m) =
      traceRow m ((m : ℝ)+1) 0 x
        (fun j => ∫ u, traceKernel m j (x : ℂ) u ∂productVolume m) r := by
  have h0 : Integrable (fun u => ((diagonal m ((m : ℝ)+1) r-0 : ℝ) : ℂ)*
      traceKernel m r (x : ℂ) u) (productVolume m) :=
    (integrable_traceKernel hm r (x : ℂ)).const_mul _
  have h2 : Integrable (fun u => (lower m r : ℂ)*traceKernel m (r-2) (x : ℂ) u) (productVolume m) :=
    (integrable_traceKernel hm (r-2) (x : ℂ)).const_mul _
  have h1 : Integrable (fun u => ((r : ℂ)/4)*traceKernel m (r-1) (x : ℂ) u) (productVolume m) :=
    (integrable_traceKernel hm (r-1) (x : ℂ)).const_mul _
  have h3 : Integrable (fun u => (((2*m : ℕ) : ℂ)-(r : ℂ))*traceKernel m (r+1) (x : ℂ) u) (productVolume m) :=
    (integrable_traceKernel hm (r+1) (x : ℂ)).const_mul _
  unfold traceRow
  dsimp only
  have he0 := integral_add h0 h2
  have he1 := integral_add h1 h3
  have he := integral_add (h0.add h2) ((h1.add h3).const_mul (Complex.I*(x : ℂ)))
  simp only [Pi.add_apply] at he0 he1 he
  rw [he,he0]
  simp_rw [integral_const_mul]
  rw [he1]
  simp_rw [integral_const_mul]

lemma traceRow_div (m : ℕ) (η c x : ℝ) (v : ℕ → ℂ) (z : ℂ) (r : ℕ) :
    traceRow m η c x (fun j => v j/z) r = traceRow m η c x v r/z := by
  unfold traceRow
  ring

/-- The explicit actual-weight IBP identity suffices for the source centered
trace ODE. Row zero is proved directly from E₁=Σzᵢ. -/
theorem hasTraceODE_selbergTrace_of_ibp {m : ℕ} (hm : 0 < m) (hIBP : HasCenteredSelbergIBP m) :
    HasTraceODE m ((m : ℝ)+1) 0 (selbergTrace m) := by
  intro x hx r hr
  by_cases hzero : r=0
  · subst r
    convert hasDerivAt_selbergTrace_zero hm x using 1
    norm_num [traceRow,diagonal,lower]
    field_simp [Complex.ofReal_ne_zero.mpr hx.ne']
  · have hh := hIBP x hx r (by omega) hr
    simp_rw [centeredGeneratorKernel_eq_row] at hh
    rw [integral_sub (integrable_traceRow hm r x)
      ((integrable_traceKernelDeriv hm r (x : ℂ)).const_mul _),integral_traceRow hm,
      integral_const_mul] at hh
    have hrow : traceRow m ((m : ℝ)+1) 0 x (selbergTrace m x) r =
        (x : ℂ)*((∫ u, traceKernelDeriv m r (x : ℂ) u ∂productVolume m)/(normalization m : ℂ)) := by
      change traceRow m ((m : ℝ)+1) 0 x
        (fun j => (∫ u, traceKernel m j (x : ℂ) u ∂productVolume m)/(normalization m : ℂ)) r = _
      rw [traceRow_div,sub_eq_zero.mp hh]
      ring
    rw [hrow,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hx.ne')]
    exact hasDerivAt_selbergTrace hm r x

end SineBetaBKT.Fang

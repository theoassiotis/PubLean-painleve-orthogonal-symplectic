module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-! The finite trace system in Fang, arXiv:2609.17596v1, equations
(23)–(25). Coordinates outside the active range have zero coefficients
in every active equation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace SineBetaBKT.Fang

/-- The diagonal of Fang's matrix (Y^{(\eta)}). -/
def diagonal (m : ℕ) (η : ℝ) (r : ℕ) : ℝ :=
  -(r:ℝ)/(m:ℝ)*(η+3*(m:ℝ)-(r:ℝ))

/-- The second subdiagonal of Fang's matrix (Y^{(\eta)}). -/
def lower (m r : ℕ) : ℝ := -(r:ℝ)*((r:ℝ)-1)/(4*(m:ℝ))

/-- The row of (Y^{(\eta)}-cI-\mathrm{i}xX). -/
def traceRow (m : ℕ) (η c x : ℝ) (v : ℕ → ℂ) (r : ℕ) : ℂ :=
  ((diagonal m η r-c:ℝ):ℂ)*v r + (lower m r:ℂ)*v (r-2) +
    Complex.I*(x:ℂ)*(((r:ℕ):ℂ)/4*v (r-1) + (((2*m:ℕ):ℂ)-(r:ℂ))*v (r+1))

/-- The positive real differential system. The shift removes an
explicit power of the independent variable from the source solution. -/
def HasTraceODE (m : ℕ) (η c : ℝ) (K : ℝ → ℕ → ℂ) : Prop :=
  ∀ x : ℝ, 0 < x → ∀ r : ℕ, r ≤ 2*m →
    HasDerivAt (fun t => K t r) (traceRow m η c x (K x) r/(x:ℂ)) x

/-- Values of the regular solution at the right-hand entrance. -/
def HasTraceEntrance (m : ℕ) (K : ℝ → ℕ → ℂ) (v : ℕ → ℂ) : Prop :=
  ∀ r : ℕ, r ≤ 2*m → Tendsto (fun x => K x r) (𝓝[>] (0:ℝ)) (𝓝 (v r))

/-- The last coordinate, extended by zero away from the active index. -/
def lastVector (m : ℕ) (b : ℂ) (r : ℕ) : ℂ := if r = 2*m then b else 0

end SineBetaBKT.Fang

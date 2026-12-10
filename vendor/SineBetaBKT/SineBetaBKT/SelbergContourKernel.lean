module

public import SineBetaBKT.SelbergContourPath
public import SineBetaBKT.SelbergEvenProfile
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! The symmetric Selberg integrand on the contour homotopy.
Ordering each difference by the two real parameters fixes its
principal branch. The cube and its product measure stay fixed. -/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Filter Finset MeasureTheory
open scoped BigOperators Topology

namespace SineBetaBKT.Selberg.Contour

def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => p.1 < p.2)

theorem mem_orderedPairs {n : ℕ} {p : Fin n × Fin n} :
    p ∈ orderedPairs n ↔ p.1 < p.2 := by simp [orderedPairs]

def contourEndpointFactor (m : ℕ) (s t : ℝ) : ℂ :=
  contourPoint s t^(betaExponent m:ℂ)*(1-contourPoint s t)^(betaExponent m:ℂ)

def contourGapFactor (m : ℕ) (s t u : ℝ) : ℂ :=
  gap s t u^(differenceExponent m:ℂ)

/-- The centered integrand before including the complex tangent factors. -/
def contourWeight (m : ℕ) (s x : ℝ) (t : EvenCoordinates m) : ℂ :=
  Complex.exp (Complex.I*(x:ℂ)*((∑ j, contourPoint s (t j))-(m:ℂ))) *
    (∏ j, contourEndpointFactor m s (t j)) *
    (∏ p ∈ orderedPairs (2*m), contourGapFactor m s (t p.1) (t p.2))

def contourIntegrand (m : ℕ) (s x : ℝ) (t : EvenCoordinates m) : ℂ :=
  contourWeight m s x t*∏ j, contourTangent s (t j)

def contourIntegral (m : ℕ) (s x : ℝ) : ℂ :=
  ∫ t in openUnitCube m, contourIntegrand m s x t ∂productVolume m

/-- The logarithmic derivative in one complex coordinate, away from
the endpoints and the pair collisions. -/
def contourCoordinateRate (m : ℕ) (s x : ℝ) (t : EvenCoordinates m) (i : Fin (2*m)) : ℂ :=
  Complex.I*(x:ℂ) +
    (betaExponent m:ℂ)*((contourPoint s (t i))⁻¹-(1-contourPoint s (t i))⁻¹) +
    (differenceExponent m:ℂ)*
      ∑ j ∈ Finset.univ.erase i, (contourPoint s (t i)-contourPoint s (t j))⁻¹

/-- The flux in a single real parameter. The tangent of that same
coordinate is excluded, so the flux is continuous across the
piecewise linear bends. -/
def contourFlux (m : ℕ) (s x : ℝ) (t : EvenCoordinates m) (i : Fin (2*m)) : ℂ :=
  contourWeight m s x t*contourVelocity (t i)*
    ∏ j ∈ Finset.univ.erase i, contourTangent s (t j)

def contourFluxDerivative (m : ℕ) (s x : ℝ) (t : EvenCoordinates m) (i : Fin (2*m)) : ℂ :=
  contourWeight m s x t *
    (rectangleSlope (t i)-1+contourVelocity (t i)*contourTangent s (t i)*contourCoordinateRate m s x t i)*
    ∏ j ∈ Finset.univ.erase i, contourTangent s (t j)

def contourShapeDerivative (m : ℕ) (s x : ℝ) (t : EvenCoordinates m) : ℂ :=
  ∑ i, contourFluxDerivative m s x t i

end SineBetaBKT.Selberg.Contour

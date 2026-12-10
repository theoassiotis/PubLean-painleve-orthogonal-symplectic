import PainleveOrthogonalSymplectic.JacobiPhysicalCircleDensity
import PainleveOrthogonalSymplectic.JacobiPhysicalContourChoice

/-! The actual matching-circle values on both circles, with flags chosen by
the physical model sectors. -/

open Complex Filter Set
open scoped Topology Matrix Matrix.Norms.Operator

noncomputable section
namespace PainleveOrthogonalSymplectic

def jacobiMatchingCircleUpperFlag (N : ℕ) (q : Fin 2) (z : ℂ) : Bool := by
  classical
  exact if q = 0 then decide (z ∈ jacobiLeftLensUpperSector N)
    else decide (z ∈ jacobiRightUpperModelSector N)

def jacobiMatchingCircleLowerFlag (N : ℕ) (q : Fin 2) (z : ℂ) : Bool := by
  classical
  exact if q = 0 then decide (z ∈ jacobiLeftLensLowerSector N)
    else decide (z ∈ jacobiRightLowerModelSector N)

def jacobiMatchingCircleLocal (a b : ℝ) (N : ℕ) (Ψ : ℂ → RHMatrix) (q : Fin 2) :
    ℂ → RHMatrix :=
  if q = 0 then jacobiLocalParametrix N a b Ψ else jacobiRightLocalParametrix a b N

def jacobiMatchingCircleMinus {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) (Ψ : ℂ → RHMatrix) (q : Fin 2) (z : ℂ) : RHMatrix :=
  jacobiPhysicalCircleMinus ha hb ht n (jacobiMatchingCircleUpperFlag (n+1) q z)
    (jacobiMatchingCircleLowerFlag (n+1) q z) (jacobiMatchingCircleLocal a b (n+1) Ψ q) z

def jacobiMatchingCirclePlus {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) (q : Fin 2) (z : ℂ) : RHMatrix :=
  jacobiPhysicalCirclePlus ha hb ht n (jacobiMatchingCircleUpperFlag (n+1) q z)
    (jacobiMatchingCircleLowerFlag (n+1) q z) z

def jacobiMatchingCircleDensity {a b t : ℝ} (ha : -1 < a) (hb : -1 < b) (ht : 0 ≤ t)
    (n : ℕ) (Ψ : ℂ → RHMatrix) (q : Fin 2) (z : ℂ) : RHMatrix :=
  jacobiPhysicalCircleDensity ha hb ht n (jacobiMatchingCircleUpperFlag (n+1) q z)
    (jacobiMatchingCircleLowerFlag (n+1) q z) (jacobiMatchingCircleLocal a b (n+1) Ψ q) z


end PainleveOrthogonalSymplectic

module

public import SymplecticOrthogonal.Ensembles
public import SymplecticOrthogonal.PainleveAlgebra
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The mixed Laplace moments and the Painlevé representations of Section 4. -/

open Filter MeasureTheory Set
open scoped BigOperators Topology

@[expose] public section

namespace SymplecticOrthogonal

noncomputable section

/-- The `i`th slot is the exponent of the power sum of degree `i+2`. -/
def insertionWeight {k : ℕ} (n : Fin k → ℕ) : ℕ :=
  ∑ i, (i.val + 2) * n i

def derivativeBound {k : ℕ} (n : Fin k → ℕ) : ℕ :=
  ∑ i, (i.val + 1) * n i

def jacobiLaplace (N : ℕ) (a b t : ℝ) : ℝ :=
  ∫ x, Real.exp (-t * scaledJacobiPowerSum 1 x) ∂jacobiLaw N a b

def jacobiMixedIntegrand {N k : ℕ} (n : Fin k → ℕ) (t : ℝ) (x : Fin N → ℝ) : ℝ :=
  Real.exp (-t * scaledJacobiPowerSum 1 x) * ∏ i, finitePowerSum (i.val + 2) x ^ n i

def jacobiMixed {k : ℕ} (N : ℕ) (a b : ℝ) (n : Fin k → ℕ) (t : ℝ) : ℝ :=
  (∫ x, jacobiMixedIntegrand n t x ∂jacobiLaw N a b) /
    (N : ℝ) ^ (2 * ∑ i, n i)

def besselLaplace (ν : ProbabilityMeasure InverseWishart.Omega) (t : ℝ) : ℝ :=
  ∫ ω, Real.exp (-t * besselPowerSum 1 ω) ∂ν.toMeasure

def besselMixedIntegrand {k : ℕ} (n : Fin k → ℕ) (t : ℝ) (ω : InverseWishart.Omega) : ℝ :=
  Real.exp (-t * besselPowerSum 1 ω) * ∏ i, besselPowerSum (i.val + 2) ω ^ n i

def besselMixed {k : ℕ} (ν : ProbabilityMeasure InverseWishart.Omega) (n : Fin k → ℕ)
    (t : ℝ) : ℝ :=
  ∫ ω, besselMixedIntegrand n t ω ∂ν.toMeasure

/-- The entry in (32) multiplied by `Γ(b+1)`, in its one-dimensional integral form. -/
def jacobiHankelEntry (N : ℕ) (a b : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1,
    Real.rpow x (a + 2 * (N : ℝ) - 2 - j) * Real.rpow (1 - x) b * Real.exp (-t / x)

def jacobiShiftedHankel (N : ℕ) (a b t : ℝ) (shift : Fin N → ℕ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin N => jacobiHankelEntry N a b (i.val + j.val + shift j) t)

def jacobiMixedHankel {k : ℕ} (N : ℕ) (a b t : ℝ) (n : Fin k → ℕ) : ℝ := by
  classical
  let layouts := (Finset.univ : Finset ((i : Fin k) → Fin N → Fin (n i + 1))).filter
    fun l => ∀ i, (∑ j, (l i j).val) = n i
  exact ∑ l ∈ layouts,
    (∏ i, ((n i).factorial : ℝ) / ∏ j, ((l i j).val.factorial : ℝ)) *
      jacobiShiftedHankel N a b t (fun j => ∑ i, (i.val + 2) * (l i j).val)

/-- Proposition 4.1 in unscaled time. The gamma factors cancel between the
multinomial sum and the unshifted zero-time determinant. -/
def Proposition4_1 : Prop :=
  ∀ (N k : ℕ) (a b : ℝ) (n : Fin k → ℕ),
    0 < N → -1 < b → (insertionWeight n : ℝ) - 1 < a →
    0 < jacobiShiftedHankel N a b 0 (fun _ => 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      let f := fun x : Fin N → ℝ =>
        Real.exp (-t * finitePowerSum 1 x) * ∏ i, finitePowerSum (i.val + 2) x ^ n i
      Integrable f (jacobiLaw N a b) ∧
      (∫ x, f x ∂jacobiLaw N a b) =
        jacobiMixedHankel N a b t n / jacobiShiftedHankel N a b 0 (fun _ => 0)

/-- The coefficient polynomial here is the entire `t^(m-1) P_m(t)` in the paper. -/
def laplaceRepresentation (W D : ℕ) (A : Fin (D + 1) → Polynomial ℝ)
    (F : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ m, (A m).eval t * iteratedDeriv m.val F t) / t ^ (W - 1)

def ExtendsFromPositive (R F : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < t → R t = F t) ∧ Tendsto R (𝓝[>] 0) (𝓝 (F 0))

/-- Proposition 4.2, with the time derivatives from the right at zero. -/
def Proposition4_2 : Prop :=
  ∀ (a : ℝ) (νMinus ν νPlus : ProbabilityMeasure InverseWishart.Omega),
    1 < a → IsBesselLaw (a - 2) νMinus → IsBesselLaw a ν → IsBesselLaw (a + 2) νPlus →
    ∀ t : ℝ, 0 ≤ t →
      let F := besselLaplace ν
      besselLaplace νMinus t * besselLaplace νPlus t =
        a ^ 2 * (a ^ 2 - 1) * (iteratedDerivWithin 2 F (Ici 0) t * F t -
          (derivWithin F (Ici 0) t) ^ 2)

/-- Coefficients ordered by powers of `t`, then powers of `N`, then the parameters `a,b`. -/
abbrev JacobiCoefficient := Polynomial (Polynomial (MvPolynomial (Fin 2) ℝ))

def evalJacobiCoefficient (N : ℕ) (a b : ℝ) (P : JacobiCoefficient) : Polynomial ℝ :=
  P.map ((MvPolynomial.eval (fun i : Fin 2 => if i.val = 0 then a else b)).comp
    (Polynomial.evalRingHom (N : MvPolynomial (Fin 2) ℝ)))

/-- Theorem 1.9, with coefficients uniform in `N,a,b` and the quotient
interpreted by its right limit at zero. -/
def Theorem1_9 : Prop :=
  ∀ (k : ℕ) (n : Fin k → ℕ), 0 < ∑ i, n i →
    let W := insertionWeight n
    let D := derivativeBound n
    ∃ A : Fin (D + 1) → JacobiCoefficient,
      (∀ m, (A m).natDegree ≤ W - 1 ∧
        (∀ j, ((A m).coeff j).natDegree ≤ 2 * D) ∧
        (∀ j l, (((A m).coeff j).coeff l).totalDegree ≤ D) ∧
        (1 ≤ m.val → Polynomial.X ^ (m.val - 1) ∣ A m)) ∧
      ∀ (N : ℕ) (a b : ℝ), 0 < N → -1 < b → (W : ℝ) - 1 < a →
        (∀ t : ℝ, 0 ≤ t → Integrable (jacobiMixedIntegrand n t) (jacobiLaw N a b)) ∧
        ExtendsFromPositive
          (laplaceRepresentation W D (fun m => evalJacobiCoefficient N a b (A m))
            (jacobiLaplace N a b))
          (jacobiMixed N a b n)

/-- Theorem 1.6, with coefficients uniform in `a` and the quotient
interpreted by its right limit at zero. -/
def Theorem1_6 : Prop :=
  ∀ (k : ℕ) (n : Fin k → ℕ), 0 < ∑ i, n i →
    let W := insertionWeight n
    let D := derivativeBound n
    ∃ A : Fin (D + 1) → Polynomial (Polynomial ℝ),
      (∀ m, (A m).natDegree ≤ D - 1 ∧ (∀ j, ((A m).coeff j).natDegree ≤ D) ∧
        (1 ≤ m.val → Polynomial.X ^ (m.val - 1) ∣ A m)) ∧
      ∀ (a : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega),
        (W : ℝ) - 1 < a → IsBesselLaw a ν →
        (∀ t : ℝ, 0 ≤ t → Integrable (besselMixedIntegrand n t) ν.toMeasure) ∧
        ExtendsFromPositive
          (laplaceRepresentation W D (fun m => (A m).map (Polynomial.evalRingHom a))
            (besselLaplace ν))
          (besselMixed ν n)

def jacobiSigma (N : ℕ) (a b : ℝ) (t : ℝ) : ℝ :=
  t * deriv (fun u =>
    Real.log (∫ x, Real.exp (-u * finitePowerSum 1 x) ∂jacobiLaw N a b)) t

def besselSigma (ν : ProbabilityMeasure InverseWishart.Omega) (t : ℝ) : ℝ :=
  t * derivWithin (fun u => Real.log (besselLaplace ν u)) (Ici 0) t

/-- The finite Jacobi sigma equation (8) is written in unscaled time. -/
def JacobiPainleveV : Prop :=
  ∀ (N : ℕ) (a b t : ℝ), 0 < N → 0 < a → -1 < b → 0 < t →
    let σ := jacobiSigma N a b
    let p := deriv σ t
    let q := iteratedDeriv 2 σ t
    (t * q) ^ 2 = jacobiSigmaRhs (N : ℝ) a b t (σ t) p

/-- The limiting sigma equation (5) and its right endpoint data. -/
def BesselPainleveIII : Prop :=
  ∀ (a : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega), -1 < a → IsBesselLaw a ν →
    let τ := besselSigma ν
    (∀ t : ℝ, 0 < t →
      (t * iteratedDeriv 2 τ t) ^ 2 + 4 * deriv τ t ^ 2 * (t * deriv τ t - τ t) -
        (a * deriv τ t + 1) ^ 2 = 0) ∧
    (0 < a → ContinuousWithinAt τ (Ici 0) 0 ∧ τ 0 = 0) ∧
    (1 < a → HasDerivWithinAt τ (-1 / a) (Ici 0) 0)

/-- The two explicit identities in Corollary 1.7, including their right limits. -/
def Corollary1_7 : Prop :=
  ∀ (a : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega), IsBesselLaw a ν →
    let F := besselLaplace ν
    (1 < a → ExtendsFromPositive (fun t => (a * deriv F t + F t) / t)
      (besselMixed ν (fun _ : Fin 1 => 1))) ∧
    (3 < a → ExtendsFromPositive (fun t =>
      ((a ^ 2 + 2) * t * iteratedDeriv 2 F t + (-3 * a ^ 2 + 2 * a * t) * deriv F t +
        (t - 3 * a) * F t) / t ^ 3)
      (besselMixed ν (fun _ : Fin 1 => 2)))

def besselElementaryLaplaceIntegrand {m : ℕ} (h : Fin m → ℕ) (t : ℝ)
    (ω : InverseWishart.Omega) : ℝ :=
  Real.exp (-t * besselPowerSum 1 ω) * besselElementaryMoment h ω

/-- The proposed endpoint evaluation for Corollary 1.12. Newton's identities
and the positive-time recurrence determine the coefficient polynomials.
The right limit is taken after combining all terms. -/
def ElementaryLaplaceRepresentation : Prop :=
  ∀ (m : ℕ) (h : Fin m → ℕ),
    let W := elementaryWeight h
    ∃ A : Fin (W + 1) → Polynomial (Polynomial ℝ),
      ∀ (a : ℝ) (ν : ProbabilityMeasure InverseWishart.Omega),
        0 < a → (∑ j, (h j : ℝ)) < a + 1 → IsBesselLaw a ν →
        (∀ t : ℝ, 0 ≤ t → Integrable (besselElementaryLaplaceIntegrand h t) ν.toMeasure) ∧
        ExtendsFromPositive
          (laplaceRepresentation W W (fun j => (A j).map (Polynomial.evalRingHom a))
            (besselLaplace ν))
          (fun t => ∫ ω, besselElementaryLaplaceIntegrand h t ω ∂ν.toMeasure)

end

end SymplecticOrthogonal

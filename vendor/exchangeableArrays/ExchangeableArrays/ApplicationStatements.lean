import ExchangeableArrays.MatrixStatements
import JointMoments.BarnesAsymptotic
import JointMoments.ConfigurationLimit
import JointMoments.Finite





 

open Filter MeasureTheory Polynomial Set
open scoped BigOperators Topology

namespace ExchangeableArrays.Proposal

noncomputable section

/-- The Hua–Pickrell configuration for the proposed corrected (1/π) kernel of
Definition 1.2. The imported law includes the almost-sure interpretation of q₁. -/
abbrev pointLaw (s : ℝ) (hs : 0 ≤ s) :
    ProbabilityMeasure JointMoments.Configuration :=
  JointMoments.huaPickrellConfiguration s (by linarith)

/-- Definition 1.3. Higher power sums run over points of the configuration. -/
def q (n : ℕ) (C : JointMoments.Configuration) : ℝ :=
  match n with
  | 0 => 0
  | 1 => C.principalValue
  | m + 2 => ∑' x : C.points, (x.val : ℝ) ^ (m + 2)

/-- The principal value exists almost surely and the higher series converge absolutely. -/
def HuaPickrellPowerSumsExist : Prop :=
  ∀ (s : ℝ) (hs : 0 ≤ s),
    ∀ᵐ C ∂(pointLaw s hs).toMeasure,
      Tendsto C.cutoffSum atTop (𝓝 (q 1 C)) ∧
      ∀ n : ℕ, 2 ≤ n → Summable (fun x : C.points => |(x.val : ℝ) ^ n|)

/-- Signed, factorial-scaled elementary symmetric polynomials from (6). -/
def Y (n : ℕ) (C : JointMoments.Configuration) : ℝ :=
  Nat.strongRecOn (motive := fun _ => ℝ) n (fun d previous =>
    if d = 0 then 1 else
      -((d - 1).factorial : ℝ) * ∑ j : Fin d,
        previous j.val j.isLt * q (d - j.val) C / (j.val.factorial : ℝ))

def v {N : ℕ} (A : JointMoments.UnitaryMatrix N) (t : ℝ) : ℂ :=
  (1 - Complex.exp (-Complex.I * (t : ℂ)) • (A : Matrix (Fin N) (Fin N) ℂ)).det

abbrev z {N : ℕ} (A : JointMoments.UnitaryMatrix N) : ℝ → ℝ :=
  JointMoments.unitaryModifiedCharacteristic A

def haarZMoment {k : ℕ} (N : ℕ) (n : Fin k → ℕ) (h : Fin k → ℝ) : ℝ :=
  ∫ A, ∏ j, |iteratedDeriv (n j) (z A) 0| ^ (2 * h j) ∂JointMoments.unitaryHaar N

def haarVMoment {k : ℕ} (N : ℕ) (n : Fin k → ℕ) (h : Fin k → ℝ) : ℝ :=
  ∫ A, ∏ j, ‖iteratedDeriv (n j) (v A) 0‖ ^ (2 * h j) ∂JointMoments.unitaryHaar N

def twistedY (n : ℕ) (C : JointMoments.Configuration) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), (-Complex.I) ^ m * (n.choose m : ℂ) * (Y (n - m) C : ℂ)

def Theorem1_4 : Prop :=
  ∀ (k : ℕ) (n : Fin k → ℕ) (h : Fin k → ℝ), StrictAnti n → (∀ j, 0 ≤ h j) →
    ∀ hs : 0 < ∑ j, h j,
      let s := ∑ j, h j
      let w := 2 * ∑ j, h j * (n j : ℝ)
      let a := (JointMoments.barnesG (s + 1)) ^ 2 / JointMoments.barnesG (2 * s + 1) *
        (2 : ℝ) ^ (-w)
      let μ := (pointLaw s hs.le).toMeasure
      (∀ N, Integrable (fun A => ∏ j, |iteratedDeriv (n j) (z A) 0| ^ (2 * h j))
          (JointMoments.unitaryHaar N)) ∧
      (∀ N, Integrable (fun A => ∏ j, ‖iteratedDeriv (n j) (v A) 0‖ ^ (2 * h j))
          (JointMoments.unitaryHaar N)) ∧
      Integrable (fun C => ∏ j, |Y (n j) C| ^ (2 * h j)) μ ∧
      Integrable (fun C => ∏ j, ‖twistedY (n j) C‖ ^ (2 * h j)) μ ∧
      Tendsto (fun N : ℕ => haarZMoment N n h / (N : ℝ) ^ (s ^ (2 : ℕ) + w)) atTop
        (𝓝 (a * ∫ C, ∏ j, |Y (n j) C| ^ (2 * h j) ∂μ)) ∧
      Tendsto (fun N : ℕ => haarVMoment N n h / (N : ℝ) ^ (s ^ (2 : ℕ) + w)) atTop
        (𝓝 (a * ∫ C, ∏ j, ‖twistedY (n j) C‖ ^ (2 * h j) ∂μ))

def elementary {N : ℕ} (d : ℕ) (x : JointMoments.Row N) : ℝ :=
  ∑ J ∈ Finset.univ.powersetCard d, ∏ j ∈ J, x j

/-- Numerator of (9), holomorphically continued in s. The base of cpow is positive. -/
def weight (N : ℕ) (s : ℂ) (x : JointMoments.Row N) : ℂ :=
  (CauchyMoments.eigenvalueVandermonde x : ℂ) ^ 2 *
    ∏ j, ((1 + (x j) ^ (2 : ℕ) : ℝ) : ℂ) ^ (-(N : ℂ) - s)

/-- The exact labelled normalization in (9), extended in s by the Gamma product. -/
def normalizer (N : ℕ) (s : ℂ) : ℂ :=
  (N.factorial : ℂ) * (Real.pi : ℂ) ^ N * (2 : ℂ) ^ (-(N : ℂ) * ((N : ℂ) + 2 * s - 1)) *
    ∏ j ∈ Finset.range N, (j.factorial : ℂ) * Complex.Gamma (2 * s + (N : ℂ) - (j : ℂ)) /
      Complex.Gamma (s + (N : ℂ) - (j : ℂ)) ^ 2

/-- The complex normalization used in the finite expectations of (15). -/
def FiniteNormalization : Prop :=
  ∀ (N : ℕ) (s : ℂ), -(1 / 2 : ℝ) < s.re →
    Integrable (weight N s) ∧ (∫ x, weight N s x) = normalizer N s ∧ normalizer N s ≠ 0

def finiteExpectation (N : ℕ) (s : ℂ) (f : JointMoments.Row N → ℂ) : ℂ :=
  (∫ x, f x * weight N s x) / normalizer N s

/-- The real, labelled law from (9), including the one-point dimension-zero law. -/
def finiteLaw (N : ℕ) (s : ℝ) : Measure (JointMoments.Row N) :=
  Measure.withDensity volume (fun x => ENNReal.ofReal ((weight N (s : ℂ) x).re /
    (normalizer N (s : ℂ)).re))

def signedMoment {k : ℕ} (n r : Fin k → ℕ) (s : ℝ) (hs : 0 ≤ s) : ℝ :=
  ∫ C, ∏ j, Y (n j) C ^ r j ∂(pointLaw s hs).toMeasure

def Theorem1_5 : Prop :=
  ∀ (k : ℕ) (n r : Fin k → ℕ), 0 < k → StrictAnti n → (∀ j, 0 < r j) →
    let R : ℕ := ∑ j, r j
    let L : ℕ := ∑ j, r j * n j
    (∀ (s : ℝ) (_hs : ((R : ℝ) - 1) / 2 < s) (hs0 : 0 ≤ s),
      (∀ N, Integrable (fun x => ∏ j, elementary (n j) x ^ r j) (finiteLaw N s)) ∧
      Integrable (fun C => ∏ j, Y (n j) C ^ r j) (pointLaw s hs0).toMeasure ∧
      signedMoment n r s hs0 =
        (∏ j, ((n j).factorial : ℝ) ^ r j) / (L.factorial : ℝ) *
          ∑ N ∈ Finset.range (L + 1), (-1 : ℝ) ^ N * (L.choose N : ℝ) *
            (∫ x, ∏ j, elementary (n j) x ^ r j ∂finiteLaw N s)) ∧
    (∃ P Q : ℝ[X], ∀ (s : ℝ) (_hs : ((R : ℝ) - 1) / 2 < s) (hs0 : 0 ≤ s),
      Q.eval s ≠ 0 ∧ signedMoment n r s hs0 = P.eval s / Q.eval s)

def order {l : ℕ} (j : Fin l) : ℕ := j.val + 2

def totalMultiplicity {l : ℕ} (n : Fin l → ℕ) : ℕ := ∑ j, n j

def weightedDegree {l : ℕ} (n : Fin l → ℕ) : ℕ := ∑ j, order j * n j

def maxDeriv {l : ℕ} (n : Fin l → ℕ) : ℕ := ∑ j, (order j - 1) * n j

def fourierPhase (t y : ℝ) : ℂ := Complex.exp (-Complex.I * (t : ℂ) * (y : ℂ))

def finitePhi (N : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  finiteExpectation N s (fun x => fourierPhase t (JointMoments.normalizedTrace x))

def shiftedObservable {l : ℕ} (n : Fin l → ℕ) {N : ℕ}
    (t : ℝ) (x : JointMoments.Row N) : ℂ :=
  fourierPhase t (JointMoments.normalizedTrace x) *
    ∏ j, (∑ i : Fin N, ((x i : ℂ) - Complex.I) ^ order j) ^ n j

def shiftedFiniteMoment {l : ℕ} (n : Fin l → ℕ) (N : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  (-2 * Complex.I)⁻¹ ^ weightedDegree n / (N : ℂ) ^ totalMultiplicity n *
    finiteExpectation N s (shiftedObservable n t)

def limitPhi (s : ℝ) (hs : 0 ≤ s) (t : ℝ) : ℂ :=
  ∫ C, fourierPhase t (q 1 C) ∂(pointLaw s hs).toMeasure

def limitObservable {l : ℕ} (n : Fin l → ℕ) (t : ℝ)
    (C : JointMoments.Configuration) : ℂ :=
  fourierPhase t (q 1 C) * ∏ j, ((q (order j) C : ℝ) : ℂ) ^ n j

def limitingMoment {l : ℕ} (n : Fin l → ℕ)
    (s : ℝ) (hs : 0 ≤ s) (t : ℝ) : ℂ :=
  (-2 * Complex.I)⁻¹ ^ weightedDegree n *
    ∫ C, limitObservable n t C ∂(pointLaw s hs).toMeasure

/-- The regular numerator coefficients include the t^(m-1) factors of (15) and (16). -/
def differentialQuotient (W D : ℕ) (p : Fin (D + 1) → ℝ → ℂ)
    (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  (∑ m, p m t * iteratedDeriv m.val F t) / (t : ℂ) ^ (W - 1)

/-- The positive-axis expression represents the moment and extends to its value at zero. -/
def RepresentsFromRight (f g : ℝ → ℂ) : Prop :=
  (∀ t : ℝ, 0 < t → g t = f t) ∧
    Tendsto g (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (f 0))

/-- The polynomial tower orders the variables from the outside as t, s, N. -/
abbrev FiniteCoefficients := Polynomial (Polynomial (Polynomial ℂ))

def evalFiniteCoefficients (P : FiniteCoefficients) (N : ℕ) (s : ℂ) (t : ℝ) : ℂ :=
  P.eval₂ (Polynomial.eval₂RingHom (Polynomial.evalRingHom (N : ℂ)) s) (t : ℂ)

/-- Theorem 1.9. A single polynomial family works at every rank and parameter. -/
def Theorem1_9 : Prop :=
  ∀ (k : ℕ) (n : Fin (k - 1) → ℕ), 2 ≤ k → 0 < totalMultiplicity n →
    let W := weightedDegree n
    let D := maxDeriv n
    ∃ P : Fin (D + 1) → FiniteCoefficients,
      (∀ m, (P m).natDegree ≤ W - 1) ∧
      (∀ m a, ((P m).coeff a).natDegree ≤ D) ∧
      (∀ m a b, (((P m).coeff a).coeff b).natDegree ≤ D) ∧
      ∀ (N : ℕ) (s : ℂ), 0 < N → ((W : ℝ) - 1) / 2 < s.re →
        (∀ t, Integrable (fun x => shiftedObservable n t x * weight N s x)) ∧
        RepresentsFromRight (shiftedFiniteMoment n N s)
          (differentialQuotient W D (fun m => evalFiniteCoefficients (P m) N s) (finitePhi N s))

/-- Theorem 1.11. The limiting numerator has the sharper t-degree bound. -/
def Theorem1_11 : Prop :=
  ∀ (k : ℕ) (n : Fin (k - 1) → ℕ), 2 ≤ k → 0 < totalMultiplicity n →
    let W := weightedDegree n
    let D := maxDeriv n
    ∃ P : Fin (D + 1) → Polynomial (Polynomial ℂ),
      (∀ m, (P m).natDegree ≤ D - 1) ∧
      (∀ m a, ((P m).coeff a).natDegree ≤ D) ∧
      ∀ (s : ℝ) (_ : ((W : ℝ) - 1) / 2 < s) (hs : 0 ≤ s),
        (∀ t, Integrable (limitObservable n t) (pointLaw s hs).toMeasure) ∧
        RepresentsFromRight (limitingMoment n s hs)
          (differentialQuotient W D
            (fun m t => (P m).eval₂ (Polynomial.evalRingHom (s : ℂ)) (t : ℂ)) (limitPhi s hs))

end

end ExchangeableArrays.Proposal

import DistinguishedPainleve.Moments

open Filter MeasureTheory Set
open scoped Topology

namespace DistinguishedPainleve

noncomputable section

/-- Equation (30) with the proposed Lebesgue normalization and its diagonal extension. -/
def sineKernel (x y : ℝ) : ℝ :=
  if x = y then 1 / Real.pi else Real.sin (x - y) / (Real.pi * (x - y))

/-- The reciprocal change of variables uses positive Jacobian factors.
The two sign factors cancel in each factorial determinant. -/
def SineKernelReciprocalGauge : Prop :=
  ∀ x y : ℝ, x ≠ 0 → y ≠ 0 →
    JointMoments.huaPickrellKernel 0 (x⁻¹) (y⁻¹) / (|x| * |y|) =
      Real.sign x * sineKernel x y * Real.sign y

/-- A sine configuration is represented by its reciprocal points.
On bounded intervals its ordered factorial statistic is a finite sum. -/
def sineFactorialStatistic (C : JointMoments.Configuration) (k : ℕ)
    (R : ℝ) (hR : 0 < R) (f : JointMoments.Row k → ℝ) : ℝ :=
  C.factorialStatistic k R⁻¹ (inv_pos.mpr hR) (fun z => f (fun j => (z j)⁻¹))

def IsSinePointLaw (μ : ProbabilityMeasure JointMoments.Configuration) : Prop :=
  ∀ (k : ℕ) (R : ℝ) (hR : 0 < R) (f : JointMoments.Row k → ℝ),
    0 < k → Measurable f → (∀ z, 0 ≤ f z) → (∃ M : ℝ, ∀ z, f z ≤ M) →
    (∀ z, (¬ ∀ j, |z j| < R) → f z = 0) →
      Integrable (fun C => sineFactorialStatistic C k R hR f) μ.toMeasure ∧
      Integrable (fun z => f z * (Matrix.of fun i j => sineKernel (z i) (z j)).det) ∧
      (∫ C, sineFactorialStatistic C k R hR f ∂μ.toMeasure) =
        ∫ z, f z * (Matrix.of fun i j => sineKernel (z i) (z j)).det

/-- Corollary 1.8, (31). On the reciprocal configuration, the inverse-point
sum truncated by `|y| < (m+1)^2` is exactly `C.cutoffSum m`. -/
def Corollary1_8 : Prop :=
  (∃! μ : ProbabilityMeasure JointMoments.Configuration, IsSinePointLaw μ) ∧
  ∀ μ : ProbabilityMeasure JointMoments.Configuration, IsSinePointLaw μ →
    (∀ᵐ C ∂μ.toMeasure, Tendsto C.cutoffSum atTop (𝓝 C.principalValue)) ∧
    HasDensity (μ.map JointMoments.Configuration.principalValue).toMeasure cauchyDensity

end

end DistinguishedPainleve

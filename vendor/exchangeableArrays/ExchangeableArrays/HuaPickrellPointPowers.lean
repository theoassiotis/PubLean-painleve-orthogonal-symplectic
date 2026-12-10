import JointMoments.ConfigurationFromISDE
import OrbitalBeta.Foundations.OVPowerSums
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Identification of the boundary power sums with the simple configuration. -/

noncomputable section
open Filter MeasureTheory Set
open OrbitalBeta.Draft OrbitalBeta.Foundations
open scoped Topology

namespace ExchangeableArrays

/-- The higher power sum in Definition 1.3. -/
def configurationPowerSum (C : JointMoments.Configuration) (n : ℕ) : ℝ :=
  ∑' x : C.points, (x.val : ℝ) ^ n

private def nonzeroSignedPointEquiv (ω : Omega) (hω : JointMoments.SignedPointsSimple ω) :
    {i : ℕ ⊕ ℕ // ISDE.huaPickrellSignedPoint ω i ≠ 0} ≃
      (JointMoments.rawISDEConfiguration ω).points := by
  let f (i : {i : ℕ ⊕ ℕ // ISDE.huaPickrellSignedPoint ω i ≠ 0}) :
      (JointMoments.rawISDEConfiguration ω).points :=
    ⟨ISDE.huaPickrellSignedPoint ω i.val, ⟨⟨i.val, rfl⟩, i.property⟩⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro i j he
    exact Subtype.ext (hω _ _ i.property (congrArg Subtype.val he))
  · rintro ⟨x, ⟨⟨i, rfl⟩, hi⟩⟩
    exact ⟨⟨i, hi⟩, rfl⟩

private theorem summable_huaPickrellSignedPoint_abs_pow (ω : Omega) {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun i => |ISDE.huaPickrellSignedPoint ω i ^ n|) := by
  apply Summable.sum
  · simpa [Function.comp_def, ISDE.huaPickrellSignedPoint, abs_pow, abs_of_nonneg (ω.plus_nonneg _)] using
      summable_alphaPlus_pow ω hn
  · simpa [Function.comp_def, ISDE.huaPickrellSignedPoint, abs_pow, abs_of_nonneg (ω.minus_nonneg _)] using
      summable_alphaMinus_pow ω hn

theorem summable_configurationFromISDE_power (ω : Omega) {n : ℕ} (hn : 2 ≤ n) :
    Summable (fun x : (JointMoments.configurationFromISDE ω).points => |(x.val : ℝ) ^ n|) := by
  classical
  by_cases hω : JointMoments.SignedPointsSimple ω
  · rw [JointMoments.configurationFromISDE_eq_raw hω]
    exact (nonzeroSignedPointEquiv ω hω).summable_iff.mp
      ((summable_huaPickrellSignedPoint_abs_pow ω hn).subtype _)
  · have h : JointMoments.configurationFromISDE ω = JointMoments.emptyConfiguration := by
      simp [JointMoments.configurationFromISDE, hω]
    rw [h]
    change Summable (fun x : (∅ : Set ℝ) => |(x.val : ℝ) ^ n|)
    exact (hasSum_fintype _).summable

theorem configurationPowerSum_eq_signedPoint {ω : Omega} (hω : JointMoments.SignedPointsSimple ω)
    {n : ℕ} (hn : 0 < n) :
    configurationPowerSum (JointMoments.configurationFromISDE ω) n =
      ∑' i, ISDE.huaPickrellSignedPoint ω i ^ n := by
  rw [JointMoments.configurationFromISDE_eq_raw hω, configurationPowerSum]
  let e := nonzeroSignedPointEquiv ω hω
  calc
    _ = ∑' i : {i : ℕ ⊕ ℕ // ISDE.huaPickrellSignedPoint ω i ≠ 0},
        ISDE.huaPickrellSignedPoint ω i.val ^ n :=
      (e.tsum_eq (fun x => (x.val : ℝ) ^ n)).symm
    _ = _ := by
      let S : Set (ℕ ⊕ ℕ) := {i | ISDE.huaPickrellSignedPoint ω i ≠ 0}
      change (∑' i : S, ISDE.huaPickrellSignedPoint ω i.val ^ n) = _
      calc
        _ = ∑' i, S.indicator (fun k => ISDE.huaPickrellSignedPoint ω k ^ n) i :=
          tsum_subtype S (fun k => ISDE.huaPickrellSignedPoint ω k ^ n)
        _ = _ := by
          apply tsum_congr
          intro i
          by_cases hi : ISDE.huaPickrellSignedPoint ω i = 0
          · simp [S, hi, hn.ne']
          · simp [S, hi]

/-- At order two the O–V power sum includes the Gaussian remainder. Its
vanishing identifies that order with the literal configuration series. -/
theorem configurationPowerSum_eq_boundaryPowerSum {ω : Omega}
    (hω : JointMoments.SignedPointsSimple ω) (hγ : ω.gamma2 = 0) {n : ℕ} (hn : 2 ≤ n) :
    configurationPowerSum (JointMoments.configurationFromISDE ω) n = boundaryPowerSum ω n := by
  rw [configurationPowerSum_eq_signedPoint hω (by omega)]
  have hsum := (summable_huaPickrellSignedPoint_abs_pow ω hn).of_abs
  rw [Summable.tsum_sum (hsum.comp_injective Sum.inl_injective)
    (hsum.comp_injective Sum.inr_injective)]
  by_cases h : n = 2
  · subst n
    simp [ISDE.huaPickrellSignedPoint, Omega.delta, hγ]
  · simp [ISDE.huaPickrellSignedPoint, boundaryPowerSum, h, show n ≠ 1 by omega]

end ExchangeableArrays

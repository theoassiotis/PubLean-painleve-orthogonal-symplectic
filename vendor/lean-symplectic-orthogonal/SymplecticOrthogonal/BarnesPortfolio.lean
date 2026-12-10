import SymplecticOrthogonal.JacobiPureAsymptotics
import JointMoments.BarnesAsymptotic

/-! The unitary Barnes limit at the exact `lean-joint-moments` revision
resolved in the manifest. The legacy import is confined to this adapter. -/

open Filter
open scoped Topology

namespace SymplecticOrthogonal

theorem unitaryPureBarnesLimit : UnitaryPureBarnesLimit := by
  intro s hs
  have hN (N : ℕ) : unitaryPureGammaProduct N s = JointMoments.finiteGammaProduct N s := by
    rw [unitaryPureGammaProduct_eq_gammaProduct N hs, JointMoments.finiteGammaProduct_eq]
  simpa only [hN, unitaryPureBarnesConstant, barnesG, JointMoments.barnesConstant,
    JointMoments.barnesG, JointMoments.logBarnesGOneAdd] using
    JointMoments.tendsto_finiteGammaProduct_normalized (s := s) (by linarith)

/-- The even orthogonal pure torus asymptotic, including the endpoint `s = 0`. -/
theorem tendsto_soTorusPureMoment {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun N : ℕ => soTorusPureMoment N s / (N : ℝ) ^ (s * (s - 1) / 2))
      atTop (𝓝 (soBarnesConstant s)) :=
  tendsto_soTorusPureMoment_of_unitaryBarnes unitaryPureBarnesLimit hs

/-- The symplectic pure torus asymptotic, including the endpoint `s = 0`. -/
theorem tendsto_uspTorusPureMoment {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun N : ℕ => uspTorusPureMoment N s / (N : ℝ) ^ (s * (s + 1) / 2))
      atTop (𝓝 (uspBarnesConstant s)) :=
  tendsto_uspTorusPureMoment_of_unitaryBarnes unitaryPureBarnesLimit hs

end SymplecticOrthogonal

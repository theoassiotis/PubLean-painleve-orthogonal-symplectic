module

public import SymplecticOrthogonal.JacobiPowerSumAssembly
import all InverseWishart.InfiniteParticles
import InverseWishart.LaguerreHardEdge
import InverseWishart.BesselDiagonalMass
import Batteries.Tactic.OpenPrivate





 

open MeasureTheory

open private inverseBesselKernel_symm_of_hardEdge
  inverseBesselKernel_diag_nonneg_of_hardEdge unbounded_inverseBessel_weighted_mean
  from InverseWishart.InfiniteParticles

@[expose] public noncomputable section

namespace SymplecticOrthogonal

/-- Every Bessel representative has infinitely many positive native coordinates. -/
theorem ae_alphaPlus_pos_of_isBesselLaw {a : ℝ} (ha : -1 < a)
    {ν : ProbabilityMeasure InverseWishart.Omega} (hν : IsBesselLaw a ν) :
    ∀ᵐ ω ∂ν.toMeasure, ∀ i, 0 < InverseWishart.alphaPlus ω i := by
  exact InverseWishart.ae_alphaPlus_pos_of_unbounded_mean hν
    (inverseBesselKernel_symm_of_hardEdge InverseWishart.laguerreHardEdgeLimit a ha)
    (inverseBesselKernel_diag_nonneg_of_hardEdge InverseWishart.laguerreHardEdgeLimit a ha)
    (unbounded_inverseBessel_weighted_mean ha InverseWishart.besselDiagonalMassDiverges
      InverseWishart.laguerreHardEdgeLimit hν)

/-- Proposition 2.5 needs no Bessel-law uniqueness input. Strict positive support
follows directly from the determinantal law used in its hypotheses. -/
theorem proposition2_5_of_hardEdge_and_moment_inputs (hprop : Proposition2_1)
    (hedge : JacobiOrderedHardEdge) (hmean : JacobiFirstInverseMean)
    (huniform : JacobiUniformInverseMean) (hbesselMean : BesselFirstInverseMean) : Proposition2_5 :=
  proposition2_5_of_inputs_with_support hprop hedge hmean huniform
    (fun a ν ha hν => ae_besselPoint_strictMono_pos hν
      (ae_alphaPlus_pos_of_isBesselLaw (by linarith) hν)) hbesselMean

end SymplecticOrthogonal

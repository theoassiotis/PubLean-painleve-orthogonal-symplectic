module

public import SymplecticOrthogonal.BesselKernelFirstMean
public import SymplecticOrthogonal.BesselSupport
public import SymplecticOrthogonal.JacobiFirstMean
public import SymplecticOrthogonal.JacobiHardEdge
public import SymplecticOrthogonal.Proposition2_1

/-! Proposition 2.5, the Jacobi application of inverse power-sum convergence. -/

public section

namespace SymplecticOrthogonal

/-- Proposition 2.5 from ordered Jacobi hard-edge convergence and the Bessel first moment. -/
theorem proposition2_5_of_hardEdge_and_besselMean
    (hedge : JacobiOrderedHardEdge) (hmean : BesselFirstInverseMean) : Proposition2_5 :=
  proposition2_5_of_hardEdge_and_moment_inputs proposition2_1 hedge jacobi_firstInverseMean
    jacobi_uniformInverseMean hmean

/-- The remaining Bessel mean input can be given as a one-dimensional kernel integral. -/
theorem proposition2_5_of_hardEdge_and_kernelMean
    (hedge : JacobiOrderedHardEdge) (hmean : BesselKernelFirstMean) : Proposition2_5 :=
  proposition2_5_of_hardEdge_and_besselMean hedge (bessel_firstInverseMean_of_kernel hmean)

/-- The remaining input to Proposition 2.5 is ordered Jacobi hard-edge convergence. -/
theorem proposition2_5_of_hardEdge (hedge : JacobiOrderedHardEdge) : Proposition2_5 :=
  proposition2_5_of_hardEdge_and_besselMean hedge bessel_firstInverseMean

/-- Joint convergence of scaled Jacobi inverse power sums and their moments. -/
theorem proposition2_5 : Proposition2_5 :=
  proposition2_5_of_hardEdge jacobiOrderedHardEdge

end SymplecticOrthogonal

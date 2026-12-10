import ISDE.InverseWishartBoundaryFactorialTests
import ISDE.InverseWishartFactorialMeasures
import SymplecticOrthogonal.Ensembles

/-! Existence in Definition 1.2 from the pinned ISDE coherent boundary.
The two legacy inputs are the compact factorial tests and their upgrade
to the determinantal specification on `InverseWishart.Omega`. -/

namespace SymplecticOrthogonal

/-- The paper's Bessel law has a representative for all (a>-1). -/
theorem bessel_lawExists : BesselLawExists := by
  intro a ha
  let η : OV.Ensembles.ILParameter := ⟨a, ha⟩
  refine ⟨ISDE.nativeInverseWishartBoundaryCoordinates η, ?_⟩
  exact ISDE.hasDeterminantalPositiveSpectrum_of_compactTests a ha _
    (fun _ _ hφ hs => ISDE.nativeInverseWishartBoundary_factorialTest η hφ hs)

end SymplecticOrthogonal

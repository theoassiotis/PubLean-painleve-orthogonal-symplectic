import SymplecticOrthogonal.BesselExistence
import SymplecticOrthogonal.BesselSmallMoments
import SymplecticOrthogonal.Corollary1_8

/-! Corollary 1.8 after the normalized Haar characteristic-product identities. -/

namespace SymplecticOrthogonal

/-- Both Haar ratios of Corollary 1.8, using the Bessel law and the finite
inverse-Laguerre evaluations of its elementary moments. -/
theorem corollary1_8_of_characteristicProducts
    (hU : USpCharacteristicProductTests) (hO : SOCharacteristicProductTests) : Corollary1_8 :=
  corollary1_8_of_inputs hU hO bessel_lawExists fun _ _ ha hν =>
    ⟨bessel_elementaryMoment_one ha hν,
      bessel_elementaryMoment_two ha hν,
      bessel_elementaryMoment_one_sq ha hν,
      bessel_elementaryMoment_one_mul_two ha hν,
      bessel_elementaryMoment_two_sq ha hν⟩

end SymplecticOrthogonal

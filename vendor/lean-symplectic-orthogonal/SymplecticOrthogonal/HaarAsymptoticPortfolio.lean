import SymplecticOrthogonal.BarnesPortfolio
import SymplecticOrthogonal.OrthogonalIntegerMoments

/-! The normalized Haar characteristic-product tests are the input to
the group steps of the principal angular asymptotics. -/

namespace SymplecticOrthogonal

theorem theorem1_3_USp_of_haar_tests (hTests : USpCharacteristicProductTests) : Theorem1_3_USp :=
  theorem1_3_USp_of_characteristicProducts hTests unitaryPureBarnesLimit

theorem theorem1_3_SO_of_haar_tests (hTests : SOCharacteristicProductTests) : Theorem1_3_SO :=
  theorem1_3_SO_of_characteristicProducts hTests unitaryPureBarnesLimit

theorem corollary1_10_of_haar_tests (hTests : SOCharacteristicProductTests) : Corollary1_10 :=
  corollary1_10_of_characteristicProducts hTests unitaryPureBarnesLimit

end SymplecticOrthogonal

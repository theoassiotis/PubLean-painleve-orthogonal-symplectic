import SymplecticOrthogonal.HaarUSpPortfolio
import SymplecticOrthogonal.HaarSOPortfolio
import SymplecticOrthogonal.HaarAsymptoticPortfolio
import SymplecticOrthogonal.Corollary1_8Portfolio
import SymplecticOrthogonal.PolynomialDerivativeAsymptotics

/-! Apply the checked normalized Haar product tests to the group moments. -/

namespace SymplecticOrthogonal

theorem theorem1_3_USp : Theorem1_3_USp :=
  theorem1_3_USp_of_haar_tests usp_characteristicProductTests

theorem theorem1_3_SO : Theorem1_3_SO :=
  theorem1_3_SO_of_haar_tests so_characteristicProductTests

theorem corollary1_8 : Corollary1_8 :=
  corollary1_8_of_characteristicProducts usp_characteristicProductTests so_characteristicProductTests

theorem corollary1_10 : Corollary1_10 :=
  corollary1_10_of_haar_tests so_characteristicProductTests

theorem corollary1_12 : Corollary1_12 :=
  corollary1_12_of_characteristicProducts usp_characteristicProductTests so_characteristicProductTests

end SymplecticOrthogonal

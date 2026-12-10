import JointMoments.BarnesAsymptotic
import JointMoments.PaperFinite

namespace JointMoments

/-- Theorem 2.4 of arXiv:2005.13961v2, for the actual one-point Haar moment. -/
theorem theorem2_4 : BarnesNormalization :=
  barnesNormalization_of_jointMoment_eq_finiteGammaProduct
    (fun s hs N hN => jointMoment_zero_eq_finiteGammaProduct N s hN hs)

end JointMoments

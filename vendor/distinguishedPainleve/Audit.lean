import DistinguishedPainleve
import JointMoments.FiniteCharacteristicHankel
import JointMoments.PaperTheorem1_2
import InverseWishart.MainReduction
import CauchyMoments.InverseGammaIntegral
import CauchyMoments.QuadraticBeta

open DistinguishedPainleve

#check Theorem1_2
#check Theorem1_4
#check Theorem1_5
#check Corollary1_8
#check Theorem3_1

#print axioms Theorem1_2
#print axioms Theorem1_4
#print axioms Theorem1_5
#print axioms Corollary1_8
#print axioms Theorem3_1

#print axioms xLaw_configuration_spec
#print axioms tendsto_finiteTrace
#print axioms phi_eq_charFun
#print axioms phi_zero
#print axioms norm_finitePhi_le_one
#print axioms phi_even
#print axioms phi_im_eq_zero
#print axioms tendsto_finitePhi
#print axioms finitePainleve_rescale_polynomial
#print axioms finiteBessel_rescale_polynomial
#print axioms besselPainleve_shift_polynomial
#print axioms laguerreHardEdge
#print axioms inverseLaguerreHardEdge
#print axioms inverseLaguerre_smallParticles

#print axioms JointMoments.huaPickrellFiniteLaw
#print axioms JointMoments.huaPickrellKernel_eq_qiu
#print axioms JointMoments.theorem2_2
#print axioms JointMoments.proposition2_7
#print axioms JointMoments.normalizedTrace_moment_limit
#print axioms JointMoments.normalizedTrace_uniform_tails
#print axioms JointMoments.normalizedTraceCharacteristic_eq_hankel_ratio
#print axioms JointMoments.sigmaPainleveIII_of_scaled_limit
#print axioms InverseWishart.laguerreEigenvalueLaw_map_reciprocalReverse
#print axioms InverseWishart.inverseWishart_recovered_law
#print axioms CauchyMoments.integral_quadraticBeta
#print axioms CauchyMoments.integral_inverseGamma

-- Section 2 actual inputs and exact reductions.
example : WinnEntry := winnEntry
example : Proposition2_2 := proposition2_2
example : FiniteIntegralRepresentation := finiteIntegralRepresentation
example : Proposition2_4 := proposition2_4
example : ActualDeformedLaguerreSigmaDerivative := actualDeformedLaguerreSigmaDerivative
example : ActualDeformedLaguerreLadderSumRule → Theorem1_2 := theorem1_2_of_actual_sumRule
example : ActualDeformedLaguerreSecondCompatibility → Theorem1_2 := theorem1_2_of_secondCompatibility
example : ActualDeformedLaguerreSecondCompatibility := actualDeformedLaguerreSecondCompatibility
example : Proposition2_3 := proposition2_3
example : Proposition2_1 := proposition2_1
example : Theorem1_2 := theorem1_2
example : Theorem1_4 := theorem1_4
example : Theorem1_5 := theorem1_5
example : Corollary1_8 := corollary1_8
example : Proposition2_6 := proposition2_6
example : LaguerreInverseMeanLimit := laguerreInverseMeanLimit
example : Proposition3_3 := proposition3_3
example : Proposition3_2 := proposition3_2
example : Theorem3_1 := theorem3_1

#print axioms winnEntry
#print axioms proposition2_2
#print axioms finiteIntegralRepresentation
#print axioms integral_laguerreRealIntegrand_zero
#print axioms integral_laguerreRealIntegrand_eq_hankel
#print axioms rightHalfPlane_normalFamily
#print axioms proposition2_4
#print axioms phi_real_pos
#print axioms tendsto_iteratedDeriv_finiteTau_of_ne_zero
#print axioms tendsto_iteratedDeriv_finitePhi_of_moment
#print axioms tendsto_iteratedDeriv_finiteTau_of_moment
#print axioms tau_continuousAt_zero
#print axioms tau_hasDerivAt_zero
#print axioms proposition2_1_of_proposition2_3
#print axioms theorem1_2_of_proposition2_3
#print axioms analyticOnNhd_iteratedDeriv_deformedLaguerreComplexHankel
#print axioms deformedLaguerreHankel_pos
#print axioms proposition2_3_of_positiveAlpha
#print axioms deformedLaguerrePolynomial_recurrence
#print axioms deformedLaguerre_christoffelDarboux
#print axioms deformedLaguerrePairing_spatial_deriv
#print axioms deformedLaguerreAuxiliaryA_eq
#print axioms deformedLaguerreAuxiliaryB_eq
#print axioms orthogonalLadder_sumRule
#print axioms deformedLaguerre_sigma_of_ladder
#print axioms deformedLaguerreSigma_eq_sum_R
#print axioms hasDerivAt_deformedLaguerreBeta
#print axioms deformedLaguerreRecurrenceAlpha_eq
#print axioms hasDerivAt_deformedLaguerreSubleadingCoeff
#print axioms actualDeformedLaguerreSigmaDerivative
#print axioms theorem1_2_of_actual_sumRule
#print axioms deformedLaguerre_firstCompatibility_zero
#print axioms deformedLaguerre_firstCompatibility
#print axioms actualDeformedLaguerreLadderSumRule_of_secondCompatibility
#print axioms theorem1_2_of_secondCompatibility
#print axioms actualDeformedLaguerreSecondCompatibility
#print axioms proposition2_3
#print axioms proposition2_1
#print axioms theorem1_2
#print axioms finiteTraceLaw_zero_parameter_eq_xLaw
#print axioms xLaw_zero_hasDensity
#print axioms complexJointMoment_zero
#print axioms finiteJointMoment_zero_eq_normalizedTraceMoment
#print axioms theorem1_4

-- Reciprocal point-process transport and the exact cutoff in (31).
#print axioms sineKernelReciprocalGauge
#print axioms IsSinePointLaw.isHuaPickrellPointLaw
#print axioms isSinePointLaw_of_isHuaPickrellPointLaw_zero
#print axioms mem_sinePointsInWindow
#print axioms sum_sinePointsInWindow_inv_eq_cutoffSum
#print axioms corollary1_8

-- Integer characteristic function and density, (60)–(67).
#print axioms deformedLaguerreHankel_eq_confluent
#print axioms eval_monicLaguerrePolynomial_eq_classical
#print axioms taylor_classicalLaguerre
#print axioms det_laguerreClassicalConfluentMatrix
#print axioms det_laguerrePaperMatrix_eq_difference
#print axioms finitePhi_eq_laguerrePaperMatrix_ratio
#print axioms tendsto_scaledLaguerreDifference_det
#print axioms det_modifiedBesselSeries_zero
#print axioms proposition2_6
#print axioms tendsto_deriv_log_finitePhi_integer
#print axioms integral_integer_phi_halfLine_eq_square
#print axioms modifiedBesselDet_eq_tsum_densityCoefficient
#print axioms two_mul_integer_phi_halfLine_of_proposition2_6
#print axioms integer_density
#print axioms densitySeries_uniform_bound
#print axioms analyticOnNhd_complexJointMoment_of_bounded_density
#print axioms complexMomentFormula_of_bounded_density
#print axioms summable_momentSeriesTerm
#print axioms analyticOnNhd_momentNumerator

-- Bessel law and analytic limit, (81)–(93).
#print axioms exists_besselInversePointLaw
#print axioms isInverseBesselAt_eight_of_isBesselInversePointLaw
#print axioms isBesselInversePointLaw_orderedLaw_eq
#print axioms ae_summable_alphaPlus_of_isBesselInversePointLaw
#print axioms integral_four_besselPointSum_eq_besselBoundary
#print axioms laguerreInverseMeanLimit
#print axioms integral_laguerreEigenvalueLaw_prod_eq_hankel
#print axioms proposition3_3
#print axioms tendsto_iteratedDeriv_scaledLogDerivative
#print axioms tendsto_iteratedDeriv_finiteBesselXi
#print axioms analyticAt_besselSigma
#print axioms besselPainleveIII_of_proposition3_2

-- The complete moment formulas and the printed finite normalization.
#print axioms finitePhi_eq_laguerrePaperMatrix_gamma
#print axioms scaled_modifiedBesselSeries_le_exp
#print axioms cos_mul_factorial_mul_integral_mellinResolventTerm
#print axioms summable_integral_norm_densityMellinTerm
#print axioms momentCosine_mul_complexJointMoment_of_proposition2_6
#print axioms integer_complexMomentFormula
#print axioms integer_density_and_complexMomentFormula
#print axioms densitySeries_one
#print axioms densitySeries_two
#print axioms momentNumerator_one
#print axioms momentNumerator_two
#print axioms theorem1_5

-- The singular Laguerre equation, exchangeable moments and right endpoint.
#print axioms finiteBesselLaplace_eq_singularLaguerreHankel
#print axioms proposition3_2
#print axioms inverseLaguerreDiagonalLaw_map_swap
#print axioms inverseLaguerreDiagonalLaw_map_eval_eq_inverseGammaDensity
#print axioms inverseLaguerreDiagonalLaw_map_sum_eq_laguerre
#print axioms inverseLaguerre_one_absRpow_moment
#print axioms finiteLaguerreInverseMean_rpow_bound
#print axioms finiteLaguerreInverseMean_rpow_uniform_tails
#print axioms tendsto_finiteLaguerreInverseMean_rpow
#print axioms integral_finiteLaguerreInverseMean
#print axioms integral_four_besselPointSum_eq_one_div_of_limit
#print axioms integrable_finiteLaguerreInverseMean_sq
#print axioms integrable_four_besselPointSum
#print axioms tendsto_iteratedDeriv_finiteBesselLaplace
#print axioms finiteLaguerreInverseMean_measure_lt_one_pos
#print axioms finiteBesselLaplace_lower_exp
#print axioms besselLaplace_lower_exp
#print axioms nonnegativeLaplace_scaledLogDerivative_endpoint
#print axioms besselSigma_endpoint_of_integrable
#print axioms besselSigma_continuousWithinAt_zero
#print axioms besselSigma_hasDerivWithinAt_zero
#print axioms finiteBesselXi_continuousWithinAt_zero
#print axioms finiteBesselXi_hasDerivWithinAt_zero
#print axioms tendsto_finiteBesselXi_of_nonneg
#print axioms tendsto_derivWithin_finiteBesselXi_of_nonneg
#print axioms theorem3_1

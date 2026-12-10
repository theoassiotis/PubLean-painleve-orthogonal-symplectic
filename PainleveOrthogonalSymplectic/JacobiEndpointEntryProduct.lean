module

public import PainleveOrthogonalSymplectic.RHModelEntryJets
import Mathlib.Tactic

/-! The algebra of the finite Jacobi endpoint product in (169)–(170). -/

open scoped Matrix Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

@[expose] public noncomputable section

namespace PainleveOrthogonalSymplectic

/-- The inner block of the endpoint prefactor, with its lower-right entry left arbitrary. -/
def jacobiEndpointInnerBlock (c : ℂ) : RHMatrix := !![0, 1; -1, c]

/-- The rotation immediately to the left of the parity factor in (164). -/
def jacobiEndpointRotation : RHMatrix :=
  (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) • (!![1, -Complex.I; -Complex.I, 1] : RHMatrix)

private theorem sqrt_two_sq : (((Real.sqrt 2 : ℝ) : ℂ)) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem rotation_scalar_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = 2⁻¹ := by
  rw [inv_pow, sqrt_two_sq]

/-- The part of the endpoint prefactor which remains bounded when the degree varies. -/
def jacobiEndpointFixedPrefactor (d c : ℂ) : RHMatrix :=
  rhDiagonal d d⁻¹ * jacobiEndpointRotation * jacobiEndpointInnerBlock c

/-- The square-root scaling in (164), including the parity factor. -/
def jacobiEndpointRightScalar (N : ℕ) : ℂ :=
  (-1 : ℂ)^N * (Real.sqrt (2 * (N : ℝ)) : ℝ)

theorem jacobiEndpointRightScalar_sq (N : ℕ) :
    jacobiEndpointRightScalar N ^ 2 = 2 * (N : ℂ) := by
  have hleft : ((-1 : ℂ)^N) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hright : ((Real.sqrt (2 * (N : ℝ)) : ℝ) : ℂ) ^ 2 = 2 * (N : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0 ≤ 2 * (N : ℝ))
  rw [jacobiEndpointRightScalar, mul_pow, hleft, hright, one_mul]

/-- Full endpoint prefactor, with the parity factor moved to the right diagonal. -/
def jacobiEndpointPrefactor (N : ℕ) (d c : ℂ) : RHMatrix :=
  jacobiEndpointFixedPrefactor d c *
    rhDiagonal (jacobiEndpointRightScalar N) (jacobiEndpointRightScalar N)⁻¹

/-- The corrected prefactor at the hard-edge endpoint in (164). -/
def jacobiEndpointPrefactorAtZero (N : ℕ) (a b : ℝ) : RHMatrix :=
  jacobiEndpointPrefactor N (((2 : ℝ) ^ (-(a + b)) : ℝ) : ℂ) (Complex.I * (a + b))

theorem jacobiEndpointPrefactor_eq_original_order (N : ℕ) (d c : ℂ) :
    jacobiEndpointPrefactor N d c =
      rhDiagonal d d⁻¹ * jacobiEndpointRotation *
        rhDiagonal ((-1 : ℂ)^N) ((-1 : ℂ)^N) * jacobiEndpointInnerBlock c *
        rhDiagonal ((Real.sqrt (2 * (N : ℝ)) : ℝ) : ℂ)
          (((Real.sqrt (2 * (N : ℝ)) : ℝ) : ℂ)⁻¹) := by
  have hp : (((-1 : ℂ)^N)⁻¹) = (-1 : ℂ)^N := by
    rw [← inv_pow, inv_neg, inv_one]
  have hscalar : rhDiagonal ((-1 : ℂ)^N) ((-1 : ℂ)^N) =
      ((-1 : ℂ)^N) • (1 : RHMatrix) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rhDiagonal, Matrix.one_fin_two]
  rw [jacobiEndpointPrefactor, jacobiEndpointFixedPrefactor,
    jacobiEndpointRightScalar, mul_inv, hp, ← rhDiagonal_mul_diagonal, hscalar]
  simp only [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul]

/-- The leading upper off-diagonal entry becomes the negative lower one for every inner block. -/
theorem jacobiEndpointInnerBlock_mul_upper_adjugate (c : ℂ) :
    jacobiEndpointInnerBlock c * (!![0, 1; 0, 0] : RHMatrix) *
      (jacobiEndpointInnerBlock c).adjugate = - (!![0, 0; 1, 0] : RHMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiEndpointInnerBlock, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- The traceless time-residue entries in the conventions of (90). -/
def jacobiEndpointResidue (q v u : ℂ) : RHMatrix :=
  !![q, -Complex.I * v; Complex.I * u, -q]

theorem jacobiEndpointResidue_of_sigma3 (Q : RHMatrix) :
    let D := rhSigma3Conjugate Q
    D = jacobiEndpointResidue (rhModelQ D) (rhModelV D) (rhModelT D) := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · simp [jacobiEndpointResidue, rhModelV, ← mul_assoc]
  · simp [jacobiEndpointResidue, rhModelT, ← mul_assoc]
  · rw [rhSigma3Conjugate_entries]
    rfl

private theorem jacobiEndpointResidue_scale {s : ℂ} (hs : s ≠ 0) (q v u : ℂ) :
    rhDiagonal s s⁻¹ * jacobiEndpointResidue q v u * (rhDiagonal s s⁻¹).adjugate =
      jacobiEndpointResidue q (s^2 * v) ((s^2)⁻¹ * u) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rhDiagonal, jacobiEndpointResidue, Matrix.adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two] <;> field_simp

/-- Exact square-root conjugation of the residue, with (2N) in the upper entry. -/
theorem jacobiEndpointPrefactor_conjugate {N : ℕ} (hN : 0 < N) (d c q v u : ℂ) :
    let F := jacobiEndpointFixedPrefactor d c
    jacobiEndpointPrefactor N d c * jacobiEndpointResidue q v u *
      (jacobiEndpointPrefactor N d c).adjugate =
        F * jacobiEndpointResidue q ((2 * (N : ℂ)) * v) ((2 * (N : ℂ))⁻¹ * u) *
          F.adjugate := by
  have hs : jacobiEndpointRightScalar N ≠ 0 := by
    apply pow_ne_zero_iff (by decide : 2 ≠ 0) |>.mp
    rw [jacobiEndpointRightScalar_sq]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hN.ne')
  have h (F L D : RHMatrix) :
      F * L * D * (L.adjugate * F.adjugate) = F * (L * D * L.adjugate) * F.adjugate := by
    noncomm_ring
  dsimp only
  rw [jacobiEndpointPrefactor, Matrix.adjugate_mul_distrib, h,
    jacobiEndpointResidue_scale hs, jacobiEndpointRightScalar_sq]

private theorem jacobiEndpointRotation_inner_conjugate_zero_zero (c q v u : ℂ) :
    let F := jacobiEndpointRotation * jacobiEndpointInnerBlock c
    (F * jacobiEndpointResidue q v u * F.adjugate) 0 0 =
      v / 2 + Complex.I * c * q + (1 + c^2) * u / 2 := by
  dsimp only
  rw [jacobiEndpointRotation]
  simp [jacobiEndpointInnerBlock, jacobiEndpointResidue, Matrix.adjugate_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, smul_eq_mul]
  linear_combination (v + 2 * Complex.I * c * q + (1 + c^2) * u) * rotation_scalar_sq +
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹)^2 *
      (-u * c^2 + Complex.I * c * u - q - u - v) * Complex.I_mul_I

/-- Exact main entry of the conjugated residue, before the small-norm correction. -/
theorem jacobiEndpointPrefactor_conjugate_zero_zero {N : ℕ} (hN : 0 < N)
    {d : ℂ} (hd : d ≠ 0) (c q v u : ℂ) :
    (jacobiEndpointPrefactor N d c * jacobiEndpointResidue q v u *
      (jacobiEndpointPrefactor N d c).adjugate) 0 0 =
        (N : ℂ) * v + Complex.I * c * q + (1 + c^2) * u / (4 * (N : ℂ)) := by
  rw [jacobiEndpointPrefactor_conjugate hN]
  unfold jacobiEndpointFixedPrefactor
  rw [Matrix.mul_assoc (rhDiagonal d d⁻¹), Matrix.adjugate_mul_distrib]
  have h (F D : RHMatrix) :
      (rhDiagonal d d⁻¹ * F) * D * (F.adjugate * (rhDiagonal d d⁻¹).adjugate) =
        rhDiagonal d d⁻¹ * (F * D * F.adjugate) * (rhDiagonal d d⁻¹).adjugate := by
    noncomm_ring
  rw [h, diagonal_conjugate_apply_zero_zero _ (mul_inv_cancel₀ hd),
    jacobiEndpointRotation_inner_conjugate_zero_zero]
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp
  ring

private theorem norm_le_of_row_sum (M : RHMatrix) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ i : Fin 2, ‖M i 0‖ + ‖M i 1‖ ≤ r) : ‖M‖ ≤ r := by
  have hnn : ‖M‖₊ ≤ ⟨r, hr⟩ := by
    rw [Matrix.linfty_opNNNorm_def]
    apply Finset.sup_le
    intro i _
    rw [Fin.sum_univ_two]
    exact_mod_cast h i
  exact_mod_cast hnn

private theorem norm_rhAdjugate_le (M : RHMatrix) : ‖M.adjugate‖ ≤ 2 * ‖M‖ := by
  apply norm_le_of_row_sum _ (by positivity)
  intro i
  fin_cases i
  · simpa [Matrix.adjugate_fin_two, two_mul] using add_le_add (norm_rhEntry_le M 1 1)
      (norm_rhEntry_le M 0 1)
  · simpa [Matrix.adjugate_fin_two, two_mul] using add_le_add (norm_rhEntry_le M 1 0)
      (norm_rhEntry_le M 0 0)

private theorem adjugate_one_add_rhMatrix (A : RHMatrix) :
    (1 + A).adjugate = 1 + A.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.one_fin_two]

private theorem norm_jacobiEndpointResidue_le (q v u : ℂ) :
    ‖jacobiEndpointResidue q v u‖ ≤ ‖q‖ + ‖v‖ + ‖u‖ := by
  apply norm_le_of_row_sum _ (by positivity)
  intro i
  fin_cases i <;> simp [jacobiEndpointResidue]
  all_goals linarith [norm_nonneg q, norm_nonneg v, norm_nonneg u]

/-- Conjugating the endpoint residue costs (2N) in the upper entry and (1/(2N))
in the lower entry. The coefficient outside these terms is independent of (N). -/
theorem norm_jacobiEndpointPrefactor_conjugate_le {N : ℕ} (hN : 0 < N)
    (d c q v u : ℂ) :
    let F := jacobiEndpointFixedPrefactor d c
    ‖jacobiEndpointPrefactor N d c * jacobiEndpointResidue q v u *
      (jacobiEndpointPrefactor N d c).adjugate‖ ≤
        (‖F‖ * ‖F.adjugate‖) * (‖q‖ + 2 * (N : ℝ) * ‖v‖ + ‖u‖ / (2 * (N : ℝ))) := by
  dsimp only
  rw [jacobiEndpointPrefactor_conjugate hN]
  let F := jacobiEndpointFixedPrefactor d c
  let D := jacobiEndpointResidue q ((2 * (N : ℂ)) * v) ((2 * (N : ℂ))⁻¹ * u)
  change ‖F * D * F.adjugate‖ ≤ _
  have hD : ‖D‖ ≤ ‖q‖ + 2 * (N : ℝ) * ‖v‖ + ‖u‖ / (2 * (N : ℝ)) := by
    dsimp [D]
    simpa only [norm_mul, norm_inv, Complex.norm_natCast,
      show ‖(2 : ℂ)‖ = 2 by norm_num, div_eq_mul_inv, mul_comm ‖u‖] using
      norm_jacobiEndpointResidue_le q ((2 * (N : ℂ)) * v) ((2 * (N : ℂ))⁻¹ * u)
  calc
    _ ≤ (‖F‖ * ‖D‖) * ‖F.adjugate‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ = (‖F‖ * ‖F.adjugate‖) * ‖D‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hD (by positivity)

/-- The linear and quadratic error terms in conjugation by the final ratio matrix.
The adjugate formulation applies to every error matrix (R). -/
theorem norm_rhConjugate_sub_le (R M : RHMatrix) :
    ‖R * M * R.adjugate - M‖ ≤
      (3 * ‖R - 1‖ + 2 * ‖R - 1‖^2) * ‖M‖ := by
  let A : RHMatrix := R - 1
  have hR : R = 1 + A := by dsimp [A]; abel
  have hA : (1 + A).adjugate = 1 + A.adjugate := adjugate_one_add_rhMatrix A
  have hsplit : R * M * R.adjugate - M =
      (A * M + M * A.adjugate) + A * M * A.adjugate := by
    rw [hR, hA]
    noncomm_ring
  change ‖R * M * R.adjugate - M‖ ≤ (3 * ‖A‖ + 2 * ‖A‖^2) * ‖M‖
  rw [hsplit]
  have h₁ : ‖A * M‖ ≤ ‖A‖ * ‖M‖ := norm_mul_le _ _
  have h₂ : ‖M * A.adjugate‖ ≤ ‖M‖ * (2 * ‖A‖) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_rhAdjugate_le _) (norm_nonneg _))
  have h₃ : ‖A * M * A.adjugate‖ ≤ (‖A‖ * ‖M‖) * (2 * ‖A‖) := by
    exact (norm_mul_le _ _).trans (mul_le_mul h₁ (norm_rhAdjugate_le _) (norm_nonneg _) (by positivity))
  calc
    _ ≤ (‖A * M‖ + ‖M * A.adjugate‖) + ‖A * M * A.adjugate‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ (‖A‖ * ‖M‖ + ‖M‖ * (2 * ‖A‖)) + (‖A‖ * ‖M‖) * (2 * ‖A‖) :=
      add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring

/-- Endpoint entry-product transport with the two actual left scaling entries and
an arbitrary nonzero regularized right scalar from (167). -/
theorem jacobiEndpoint_entryProduct_eq (Y R Q : RHMatrix) (hY : Y.det = 1)
    (N : ℕ) (d c : ℂ) {g : ℂ} (hg : g ≠ 0)
    (hfactor : Y = rhDiagonal ((4 : ℂ)^N)⁻¹ ((4 : ℂ)^N) *
      R * jacobiEndpointPrefactor N d c * Q * rhDiagonal g g⁻¹) :
    let D := rhSigma3Conjugate Q
    let F := jacobiEndpointPrefactor N d c
    Y 0 1 * Y 1 0 = ((R * (F * D * F.adjugate) * R.adjugate) 0 0 - 1) / 2 :=
  rh_entryProduct_transport Y R _ Q _ hY
    (inv_mul_cancel₀ (pow_ne_zero _ (by norm_num))) (mul_inv_cancel₀ hg) hfactor rfl

/-- Exact unperturbed endpoint entry product. The coefficient of (v') is (N/2)
for every complex value of the inner block entry (c). -/
theorem jacobiEndpoint_entryProduct_unperturbed (Y Q : RHMatrix) (hY : Y.det = 1)
    {N : ℕ} (hN : 0 < N) {d c g : ℂ} (hd : d ≠ 0) (hg : g ≠ 0)
    (hfactor : Y = rhDiagonal ((4 : ℂ)^N)⁻¹ ((4 : ℂ)^N) *
      1 * jacobiEndpointPrefactor N d c * Q * rhDiagonal g g⁻¹) :
    let D := rhSigma3Conjugate Q
    let q := rhModelQ D
    let v := rhModelV D
    let u := rhModelT D
    Y 0 1 * Y 1 0 = (N : ℂ) * v / 2 +
      (Complex.I * c * q + (1 + c^2) * u / (4 * (N : ℂ)) - 1) / 2 := by
  dsimp only
  rw [jacobiEndpoint_entryProduct_eq Y 1 Q hY N d c hg hfactor,
    Matrix.adjugate_one, Matrix.one_mul, Matrix.mul_one]
  let F := jacobiEndpointPrefactor N d c
  let D := rhSigma3Conjugate Q
  have h : (F * D * F.adjugate) 0 0 =
      (N : ℂ) * rhModelV D + Complex.I * c * rhModelQ D +
        (1 + c^2) * rhModelT D / (4 * (N : ℂ)) :=
    (congrArg (fun M : RHMatrix => (F * M * F.adjugate) 0 0)
      (jacobiEndpointResidue_of_sigma3 Q)).trans
      (jacobiEndpointPrefactor_conjugate_zero_zero hN hd c _ _ _)
  change ((F * D * F.adjugate) 0 0 - 1) / 2 = _
  rw [h]
  ring

/-- Exact separation of the residual term in (169) into an unperturbed scalar
and the constant, linear and quadratic matrix contributions displayed in (170). -/
theorem jacobiEndpoint_entryProduct_sub_eq (Y R Q : RHMatrix) (hY : Y.det = 1)
    {N : ℕ} (hN : 0 < N) {d c g : ℂ} (hd : d ≠ 0) (hg : g ≠ 0)
    (hfactor : Y = rhDiagonal ((4 : ℂ)^N)⁻¹ ((4 : ℂ)^N) *
      R * jacobiEndpointPrefactor N d c * Q * rhDiagonal g g⁻¹) :
    let D := rhSigma3Conjugate Q
    let F := jacobiEndpointPrefactor N d c
    let M := F * D * F.adjugate
    let q := rhModelQ D
    let v := rhModelV D
    let u := rhModelT D
    Y 0 1 * Y 1 0 - (N : ℂ) * v / 2 =
      (Complex.I * c * q + (1 + c^2) * u / (4 * (N : ℂ)) - 1) / 2 +
        (R * M * R.adjugate - M) 0 0 / 2 := by
  dsimp only
  rw [jacobiEndpoint_entryProduct_eq Y R Q hY N d c hg hfactor, Matrix.sub_apply]
  let F := jacobiEndpointPrefactor N d c
  let D := rhSigma3Conjugate Q
  change _ = _ + ((R * (F * D * F.adjugate) * R.adjugate) 0 0 - (F * D * F.adjugate) 0 0) / 2
  have h : (F * D * F.adjugate) 0 0 =
      (N : ℂ) * rhModelV D + Complex.I * c * rhModelQ D +
        (1 + c^2) * rhModelT D / (4 * (N : ℂ)) :=
    (congrArg (fun M : RHMatrix => (F * M * F.adjugate) 0 0)
      (jacobiEndpointResidue_of_sigma3 Q)).trans
      (jacobiEndpointPrefactor_conjugate_zero_zero hN hd c _ _ _)
  rw [h]
  ring

private theorem norm_jacobiEndpoint_unperturbed_error_le (N : ℕ) (c q u : ℂ) :
    ‖(Complex.I * c * q + (1 + c^2) * u / (4 * (N : ℂ)) - 1) / 2‖ ≤
      (1 + ‖c‖ * ‖q‖ + ‖1 + c^2‖ * ‖u‖ / (4 * (N : ℝ))) / 2 := by
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  apply div_le_div_of_nonneg_right _ (by norm_num : (0 : ℝ) ≤ 2)
  calc
    _ ≤ ‖Complex.I * c * q + (1 + c^2) * u / (4 * (N : ℂ))‖ + ‖(1 : ℂ)‖ :=
      norm_sub_le _ _
    _ ≤ (‖Complex.I * c * q‖ + ‖(1 + c^2) * u / (4 * (N : ℂ))‖) + ‖(1 : ℂ)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ = _ := by
      simp only [norm_div, norm_mul, Complex.norm_I, Complex.norm_natCast, norm_one,
        one_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
      ring

/-- Quantitative form of (170) obtained from an arbitrary complex (c) in the
endpoint block. The estimate needs only the determinant-one FIK transport and
the conjugation representation of its model time residue. -/
theorem norm_jacobiEndpoint_entryProduct_sub_le (Y R Q : RHMatrix) (hY : Y.det = 1)
    {N : ℕ} (hN : 0 < N) {d c g : ℂ} (hd : d ≠ 0) (hg : g ≠ 0)
    (hfactor : Y = rhDiagonal ((4 : ℂ)^N)⁻¹ ((4 : ℂ)^N) *
      R * jacobiEndpointPrefactor N d c * Q * rhDiagonal g g⁻¹) :
    let D := rhSigma3Conjugate Q
    let q := rhModelQ D
    let v := rhModelV D
    let u := rhModelT D
    let F := jacobiEndpointFixedPrefactor d c
    let r := ‖R - 1‖
    ‖Y 0 1 * Y 1 0 - (N : ℂ) * v / 2‖ ≤
      (1 + ‖c‖ * ‖q‖ + ‖1 + c^2‖ * ‖u‖ / (4 * (N : ℝ))) / 2 +
        (((3 * r + 2 * r^2) / 2) * (‖F‖ * ‖F.adjugate‖)) *
          (‖q‖ + 2 * (N : ℝ) * ‖v‖ + ‖u‖ / (2 * (N : ℝ))) := by
  dsimp only
  rw [jacobiEndpoint_entryProduct_sub_eq Y R Q hY hN hd hg hfactor]
  let D := rhSigma3Conjugate Q
  let q := rhModelQ D
  let v := rhModelV D
  let u := rhModelT D
  let F := jacobiEndpointFixedPrefactor d c
  let P := jacobiEndpointPrefactor N d c
  let M := P * D * P.adjugate
  let r := ‖R - 1‖
  let L := ‖q‖ + 2 * (N : ℝ) * ‖v‖ + ‖u‖ / (2 * (N : ℝ))
  have hM : ‖M‖ ≤ (‖F‖ * ‖F.adjugate‖) * L := by
    change ‖P * D * P.adjugate‖ ≤ _
    rw [show P * D * P.adjugate = P * jacobiEndpointResidue q v u * P.adjugate from
      congrArg (fun A : RHMatrix => P * A * P.adjugate) (jacobiEndpointResidue_of_sigma3 Q)]
    exact norm_jacobiEndpointPrefactor_conjugate_le hN d c q v u
  have hR : ‖(R * M * R.adjugate - M) 0 0 / 2‖ ≤
      (((3 * r + 2 * r^2) / 2) * (‖F‖ * ‖F.adjugate‖)) * L := by
    rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    calc
      _ ≤ ‖R * M * R.adjugate - M‖ / 2 :=
        div_le_div_of_nonneg_right (norm_rhEntry_le _ 0 0) (by norm_num)
      _ ≤ ((3 * r + 2 * r^2) * ‖M‖) / 2 :=
        div_le_div_of_nonneg_right (norm_rhConjugate_sub_le R M) (by norm_num)
      _ ≤ ((3 * r + 2 * r^2) * ((‖F‖ * ‖F.adjugate‖) * L)) / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity)) (by norm_num)
      _ = _ := by ring
  exact (norm_add_le _ _).trans (add_le_add (norm_jacobiEndpoint_unperturbed_error_le N c q u) hR)

/-- The literal nonzero right scalar in (167), regularized at (w=0). -/
def jacobiEndpointGaugeAtZero (N : ℕ) (a t : ℝ) : ℂ :=
  -Complex.I * (((2 * (N : ℝ)) ^ a * Real.exp (t / 6) : ℝ) : ℂ)

theorem jacobiEndpointGaugeAtZero_ne_zero {N : ℕ} (hN : 0 < N) (a t : ℝ) :
    jacobiEndpointGaugeAtZero N a t ≠ 0 := by
  have hN' : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (by positivity))

/-- Real coefficient (a+b) in (164), with the corrected imaginary factor.
The family assumptions encode precisely the actual endpoint factorization (167)
and the derivative residue furnished by Lemma 4.1. -/
theorem norm_jacobiEndpoint_entryProductAtZero_sub_le
    (Y R Q : RHMatrix) (hY : Y.det = 1) {N : ℕ} (hN : 0 < N)
    (a b t : ℝ) {C : ℝ → RHMatrix}
    (hC : HasDerivAt C (rhSigma3Conjugate Q) (2 * (N : ℝ)^2 * t))
    (hfactor : Y = rhDiagonal ((4 : ℂ)^N)⁻¹ ((4 : ℂ)^N) *
      R * jacobiEndpointPrefactorAtZero N a b * Q *
        rhDiagonal (jacobiEndpointGaugeAtZero N a t) (jacobiEndpointGaugeAtZero N a t)⁻¹) :
    let x := 2 * (N : ℝ)^2 * t
    let q := deriv (fun y => rhModelQ (C y)) x
    let v := deriv (fun y => rhModelV (C y)) x
    let u := deriv (fun y => rhModelT (C y)) x
    let F := jacobiEndpointFixedPrefactor (((2 : ℝ) ^ (-(a + b)) : ℝ) : ℂ)
      (Complex.I * (a + b))
    let r := ‖R - 1‖
    ‖Y 0 1 * Y 1 0 - (N : ℂ) * v / 2‖ ≤
      (1 + |a + b| * ‖q‖ + |1 - (a + b)^2| * ‖u‖ / (4 * (N : ℝ))) / 2 +
        (((3 * r + 2 * r^2) / 2) * (‖F‖ * ‖F.adjugate‖)) *
          (‖q‖ + 2 * (N : ℝ) * ‖v‖ + ‖u‖ / (2 * (N : ℝ))) := by
  dsimp only
  let x := 2 * (N : ℝ)^2 * t
  let D := rhSigma3Conjugate Q
  have hq := (rhModelQCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hC
  have hv := (rhModelVCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hC
  have hu := (rhModelTCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hC
  change HasDerivAt (fun y => rhModelQ (C y)) (rhModelQ D) x at hq
  change HasDerivAt (fun y => rhModelV (C y)) (rhModelV D) x at hv
  change HasDerivAt (fun y => rhModelT (C y)) (rhModelT D) x at hu
  rw [hq.deriv, hv.deriv, hu.deriv]
  have hd : (((2 : ℝ) ^ (-(a + b)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have h := norm_jacobiEndpoint_entryProduct_sub_le Y R Q hY hN hd
    (jacobiEndpointGaugeAtZero_ne_zero hN a t) hfactor
  dsimp only at h
  have hc : ‖Complex.I * ((a : ℂ) + (b : ℂ))‖ = |a + b| := by
    rw [norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
  have hc₂ : ‖1 + (Complex.I * ((a : ℂ) + (b : ℂ)))^2‖ = |1 - (a + b)^2| := by
    rw [mul_pow, Complex.I_sq, neg_one_mul, ← sub_eq_add_neg, ← Complex.ofReal_add,
      ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  simpa only [hc, hc₂] using h

end PainleveOrthogonalSymplectic

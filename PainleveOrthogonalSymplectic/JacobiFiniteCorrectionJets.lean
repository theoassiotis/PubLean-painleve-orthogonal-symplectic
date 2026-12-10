import PainleveOrthogonalSymplectic.JacobiEndpointEntryProduct
import Batteries.Tactic.OpenPrivate
import PainleveOrthogonalSymplectic.JacobiLeftMatchingJets
import PainleveOrthogonalSymplectic.RHModelLaxTime
import PainleveOrthogonalSymplectic.RHModelRealSymmetry
import PainleveOrthogonalSymplectic.FiniteRHSigmaCorrection
import PainleveOrthogonalSymplectic.FiniteJacobiEndpointJets
import Mathlib.Tactic

/-! Differentiated finite-rank endpoint transport. Actual finite-contour error
jets and the exact endpoint factorization are explicit premises throughout. -/

open Filter Set Complex
open scoped Topology ContDiff Matrix Matrix.Norms.Operator
noncomputable section
namespace PainleveOrthogonalSymplectic
set_option backward.isDefEq.respectTransparency false

private theorem norm_rhAdjugate_le (A : RHMatrix) : ‖A.adjugate‖ ≤ 2*‖A‖ := by
  have h : ∀ i j, ‖A.adjugate i j‖ ≤ ‖A‖ := by
    intro i j
    rw [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · simpa using norm_rhEntry_le A 1 1
    · simpa using norm_rhEntry_le A 0 1
    · simpa using norm_rhEntry_le A 1 0
    · simpa using norm_rhEntry_le A 0 0
  rw [Matrix.linfty_opNorm_def]
  change ((↑(Finset.univ.sup (fun i => ∑ j, ‖A.adjugate i j‖₊)) : ℝ)) ≤ ((↑(2*‖A‖₊) : ℝ))
  apply NNReal.coe_le_coe.mpr
  apply Finset.sup_le
  intro i _
  calc
    (∑ j : Fin 2, ‖A.adjugate i j‖₊) ≤ ∑ _j : Fin 2, ‖A‖₊ :=
      Finset.sum_le_sum fun j _ => NNReal.coe_le_coe.mp (h i j)
    _ = _ := by simp [two_mul]

private theorem adjugate_one_add_rhMatrix (A : RHMatrix) :
    (1+A).adjugate = 1+A.adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, Matrix.one_fin_two]

/-- The Leibniz estimate with arbitrary shifts of the two rho hierarchies,
retaining both independent uniform scales. -/
theorem exists_iteratedDeriv_matrix_mul_shifted_rho_bound_uniform
    {ι : Type*} {a : ℝ} {s : Set ℝ} {A B : ι → ℝ → RHMatrix}
    {ε η : ι → ℝ} (hε : ∀ i, 0 ≤ ε i) (hη : ∀ i, 0 ≤ η i)
    (ha : -1 < a) (hs : ∀ x ∈ s, 0 < x ∧ x ≤ 1) (p q : ℕ)
    (hA : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (A i) x)
    (hB : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (B i) x)
    (hAB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (A i) x‖ ≤ C * rho a (k+p) x * ε i)
    (hBB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (B i) x‖ ≤ C * rho a (k+q) x * η i) :
    ∀ n : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv n (fun y => A i y * B i y) x‖ ≤
        C * rho a (n+p+q) x * (ε i * η i) := by
  choose U hUpos hUB using hAB
  choose V hVpos hVB using hBB
  intro n
  let P : ℝ := 3 + 1/(a+1)
  have hPpos : 0 < P := by
    dsimp [P]
    have ha1 : 0 < a+1 := by linarith
    positivity
  let S : ℝ := ∑ k ∈ Finset.range (n+1), (n.choose k : ℝ)*U k*V (n-k)*P
  have hS : 0 ≤ S := Finset.sum_nonneg fun k hk =>
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hUpos _).le) (hVpos _).le) hPpos.le
  refine ⟨S+1, by positivity, fun i x hx => ?_⟩
  have hx0 := (hs x hx).1
  have hx1 := (hs x hx).2
  rw [iteratedDeriv_fun_mul ((hA i x hx).of_le (by simp)) ((hB i x hx).of_le (by simp))]
  apply (norm_sum_le _ _).trans
  have hsum : (∑ k ∈ Finset.range (n+1),
      ‖n.choose k • (iteratedDeriv k (A i) x * iteratedDeriv (n-k) (B i) x)‖) ≤
      S * rho a (n+p+q) x * (ε i*η i) := by
    dsimp only [S]
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k hk
    have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
    have hidx : (k+p)+(n-k+q) = n+p+q := by omega
    calc
      _ ≤ (n.choose k : ℝ) * (‖iteratedDeriv k (A i) x‖ * ‖iteratedDeriv (n-k) (B i) x‖) :=
        norm_nsmul_le.trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _))
      _ ≤ (n.choose k : ℝ) * ((U k*rho a (k+p) x*ε i) * (V (n-k)*rho a (n-k+q) x*η i)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        exact mul_le_mul (hUB k i x hx) (hVB (n-k) i x hx) (norm_nonneg _) (mul_nonneg (mul_nonneg (hUpos _).le (rho_nonneg a (k+p) hx0.le)) (hε i))
      _ = ((n.choose k : ℝ)*U k*V (n-k)) *
          (rho a (k+p) x*rho a (n-k+q) x) * (ε i*η i) := by ring
      _ ≤ _ := by
        have hp := rho_mul_le ha (k+p) (n-k+q) hx0 hx1
        rw [hidx] at hp
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hUpos _).le) (hVpos _).le))
          (mul_nonneg (hε i) (hη i))).trans_eq (by dsimp [P]; ring)
  have hsum' := hsum.trans (by
    nlinarith [mul_nonneg (rho_nonneg a (n+p+q) hx0.le) (mul_nonneg (hε i) (hη i))] :
    S * rho a (n+p+q) x * (ε i*η i) ≤ (S+1) * rho a (n+p+q) x * (ε i*η i))
  simpa only [nsmul_eq_mul, mul_assoc] using hsum'

/-- Adjugation is a bounded linear operation specifically in matrix size two. -/
def rhAdjugateTwoCLM : RHMatrix →L[ℂ] RHMatrix :=
  LinearMap.mkContinuous
    { toFun := Matrix.adjugate
      map_add' := by
        intro A B
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two, add_comm]
      map_smul' := by
        intro c A
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] }
    2 (fun A => norm_rhAdjugate_le A)

@[simp] theorem rhAdjugateTwoCLM_apply (A : RHMatrix) : rhAdjugateTwoCLM A = A.adjugate := rfl

private theorem iteratedDeriv_finiteCLM_comp
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F)
    {f : ℝ → E} {n : ℕ} {x : ℝ} (hf : ContDiffAt ℝ n f x) :
    iteratedDeriv n (fun y => L (f y)) x = L (iteratedDeriv n f x) := by
  change iteratedDeriv n (L ∘ f) x = _
  simp only [iteratedDeriv_eq_iteratedFDeriv, L.iteratedFDeriv_comp_left hf le_rfl,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]

/-- Uniform linear transport retains an arbitrary shifted rho hierarchy. -/
theorem exists_iteratedDeriv_uniform_clm_shifted_rho_bound
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a : ℝ} {s : Set ℝ} {f : ι → ℝ → E} {ε : ι → ℝ}
    (hε : ∀ i, 0 ≤ ε i) (hs : ∀ x ∈ s, 0 ≤ x) (p : ℕ)
    (L : ι → E →L[ℝ] F) {D : ℝ} (hD : 0 ≤ D)
    (hL : ∀ i A, ‖L i A‖ ≤ D*‖A‖)
    (hf : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (f i) x)
    (hfB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (f i) x‖ ≤ C*rho a (k+p) x*ε i) :
    ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => L i (f i y)) x‖ ≤ C*rho a (k+p) x*ε i := by
  intro k
  obtain ⟨C,hC,hCB⟩ := hfB k
  refine ⟨D*C+1, by positivity, fun i x hx => ?_⟩
  rw [iteratedDeriv_finiteCLM_comp _ ((hf i x hx).of_le (by simp))]
  calc
    _ ≤ D * ‖iteratedDeriv k (f i) x‖ := hL i _
    _ ≤ D*(C*rho a (k+p) x*ε i) := mul_le_mul_of_nonneg_left (hCB i x hx) hD
    _ ≤ _ := by nlinarith [mul_nonneg (rho_nonneg a (k+p) (hs x hx)) (hε i)]

/-- All differentiated linear and quadratic conjugation errors retain the
small scale of `R-I`, even when the middle family has the shifted `ρ_(k+1)`
majorant. No finite-contour estimate is asserted here. -/
theorem exists_iteratedDeriv_conjugation_error_shifted_rho_bound
    {ι : Type*} {a : ℝ} {s : Set ℝ} {R M : ι → ℝ → RHMatrix} {ε : ι → ℝ}
    (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ 1)
    (ha : -1 < a) (hs : ∀ x ∈ s, 0 < x ∧ x ≤ 1)
    (hR : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (R i) x)
    (hM : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (M i) x)
    (hRB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => R i y-1) x‖ ≤ C*rho a k x*ε i)
    (hMB : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (M i) x‖ ≤ C*rho a (k+1) x) :
    ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => R i y*M i y*(R i y).adjugate-M i y) x‖ ≤
        C*rho a (k+1) x*ε i := by
  let A (i : ι) (x : ℝ) := R i x-1
  let B (i : ι) (x : ℝ) := (A i x).adjugate
  have hA (i : ι) (x : ℝ) (hx : x ∈ s) : ContDiffAt ℝ ∞ (A i) x :=
    (hR i x hx).sub contDiffAt_const
  have hB (i : ι) (x : ℝ) (hx : x ∈ s) : ContDiffAt ℝ ∞ (B i) x :=
    (rhAdjugateTwoCLM.restrictScalars ℝ).contDiff.contDiffAt.comp x (hA i x hx)
  have hBB := exists_iteratedDeriv_uniform_clm_shifted_rho_bound
    (fun i => (hε i).1) (fun x hx => (hs x hx).1.le) 0
    (fun _ => rhAdjugateTwoCLM.restrictScalars ℝ) (D := 2) (by norm_num)
    (fun _ A => norm_rhAdjugate_le A) hA (by simpa only [Nat.add_zero] using hRB)
  have hMB' : ∀ k : ℕ, ∃ C > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (M i) x‖ ≤ C*rho a (k+1) x*(1:ℝ) := by simpa only [mul_one] using hMB
  have hAM := exists_iteratedDeriv_matrix_mul_shifted_rho_bound_uniform
    (fun i => (hε i).1) (fun _ => zero_le_one) ha hs 0 1 hA hM
    (by simpa only [Nat.add_zero] using hRB) hMB'
  have hMBA := exists_iteratedDeriv_matrix_mul_shifted_rho_bound_uniform
    (fun _ => zero_le_one) (fun i => (hε i).1) ha hs 1 0 hM hB hMB' hBB
  have hAMB := exists_iteratedDeriv_matrix_mul_shifted_rho_bound_uniform
    (fun i => (hε i).1) (fun i => (hε i).1) ha hs 1 0
    (fun i x hx => (hA i x hx).mul (hM i x hx)) hB
    (by simpa only [Nat.add_zero, mul_one] using hAM) hBB
  intro k
  obtain ⟨U,hU,hUB⟩ := hAM k
  obtain ⟨V,hV,hVB⟩ := hMBA k
  obtain ⟨W,hW,hWB⟩ := hAMB k
  refine ⟨U+V+W, by positivity, fun i x hx => ?_⟩
  have heq : (fun y => R i y*M i y*(R i y).adjugate-M i y) =
      (fun y => (A i y*M i y + M i y*B i y) + (A i y*M i y)*B i y) := by
    funext y
    have hRA : R i y = 1+A i y := by dsimp [A]; abel
    rw [hRA, adjugate_one_add_rhMatrix]
    change (1+A i y)*M i y*(1+B i y)-M i y = _
    noncomm_ring
  rw [heq, iteratedDeriv_fun_add
    (((hA i x hx).mul (hM i x hx)).add ((hM i x hx).mul (hB i x hx)) |>.of_le (by simp))
    (((hA i x hx).mul (hM i x hx)).mul (hB i x hx) |>.of_le (by simp)),
    iteratedDeriv_fun_add (((hA i x hx).mul (hM i x hx)).of_le (by simp))
      (((hM i x hx).mul (hB i x hx)).of_le (by simp))]
  have hu := hUB i x hx
  have hv := hVB i x hx
  have hw := hWB i x hx
  simp only [Nat.add_zero, mul_one, one_mul] at hu hv hw
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hu hv) hw).trans (by
      nlinarith [mul_nonneg (rho_nonneg a (k+1) (hs x hx).1.le)
        (mul_nonneg (hε i).1 (sub_nonneg.mpr (hε i).2))]))

/-- The traceless projection with the model's three named entries. -/
def jacobiEndpointResidueCLM : RHMatrix →L[ℂ] RHMatrix :=
  (rhEntryCLM 0 0).smulRight (!![1,0;0,-1] : RHMatrix) +
  (rhEntryCLM 0 1).smulRight (!![0,1;0,0] : RHMatrix) +
  (rhEntryCLM 1 0).smulRight (!![0,0;1,0] : RHMatrix)

@[simp] theorem jacobiEndpointResidueCLM_apply (D : RHMatrix) :
    jacobiEndpointResidueCLM D = jacobiEndpointResidue (rhModelQ D) (rhModelV D) (rhModelT D) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jacobiEndpointResidueCLM, jacobiEndpointResidue, rhModelQ, rhModelV, rhModelT,
      ContinuousLinearMap.smulRight_apply, rhEntryCLM, smul_eq_mul, ← mul_assoc]

/-- Divide the conjugated time-residue by exactly one power of the rank. -/
def jacobiEndpointNormalizedResidueCLM (N : ℕ) (d c : ℂ) : RHMatrix →L[ℂ] RHMatrix :=
  (N : ℂ)⁻¹ •
    ((((ContinuousLinearMap.mul ℂ RHMatrix).flip (jacobiEndpointPrefactor N d c).adjugate).comp
      (ContinuousLinearMap.mul ℂ RHMatrix (jacobiEndpointPrefactor N d c))).comp
        jacobiEndpointResidueCLM)

@[simp] theorem jacobiEndpointNormalizedResidueCLM_apply (N : ℕ) (d c : ℂ) (D : RHMatrix) :
    jacobiEndpointNormalizedResidueCLM N d c D = (N : ℂ)⁻¹ •
      (jacobiEndpointPrefactor N d c *
        jacobiEndpointResidue (rhModelQ D) (rhModelV D) (rhModelT D) *
        (jacobiEndpointPrefactor N d c).adjugate) := by
  simp only [jacobiEndpointNormalizedResidueCLM, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    ContinuousLinearMap.flip_apply, jacobiEndpointResidueCLM_apply]

/-- The normalized residue operator is uniformly bounded in every positive rank. -/
theorem norm_jacobiEndpointNormalizedResidueCLM_apply_le {N : ℕ} (hN : 0 < N)
    (d c : ℂ) (D : RHMatrix) :
    ‖jacobiEndpointNormalizedResidueCLM N d c D‖ ≤
      (4*‖jacobiEndpointFixedPrefactor d c‖*‖(jacobiEndpointFixedPrefactor d c).adjugate‖)*‖D‖ := by
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  rw [jacobiEndpointNormalizedResidueCLM_apply, norm_smul, norm_inv, Complex.norm_natCast]
  have hq : ‖rhModelQ D‖ ≤ ‖D‖ := norm_rhEntry_le D 0 0
  have hv : ‖rhModelV D‖ ≤ ‖D‖ := by simpa [rhModelV] using norm_rhEntry_le D 0 1
  have hu : ‖rhModelT D‖ ≤ ‖D‖ := by simpa [rhModelT] using norm_rhEntry_le D 1 0
  have hInv : 1/(2*(N : ℝ)) ≤ 1 := by apply (div_le_iff₀ (by positivity)).mpr; linarith
  have ht : ‖rhModelQ D‖ + 2*(N : ℝ)*‖rhModelV D‖ + ‖rhModelT D‖/(2*(N : ℝ)) ≤
      4*(N : ℝ)*‖D‖ := by
    have hut : ‖rhModelT D‖/(2*(N : ℝ)) ≤ ‖D‖ :=
      (div_le_div_of_nonneg_right hu (by positivity)).trans (div_le_self (norm_nonneg D) (by linarith))
    nlinarith [norm_nonneg D, mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*(N : ℝ)), mul_nonneg (sub_nonneg.mpr hN1) (norm_nonneg D)]
  calc
    _ ≤ (N : ℝ)⁻¹ * ((‖jacobiEndpointFixedPrefactor d c‖*‖(jacobiEndpointFixedPrefactor d c).adjugate‖)*
        (‖rhModelQ D‖+2*(N : ℝ)*‖rhModelV D‖+‖rhModelT D‖/(2*(N : ℝ)))) :=
      mul_le_mul_of_nonneg_left (norm_jacobiEndpointPrefactor_conjugate_le hN d c _ _ _) (by positivity)
    _ ≤ (N : ℝ)⁻¹ * ((‖jacobiEndpointFixedPrefactor d c‖*‖(jacobiEndpointFixedPrefactor d c).adjugate‖)*
        (4*(N : ℝ)*‖D‖)) := by gcongr
    _ = _ := by field_simp

/-- Every jet of the rank-normalized conjugated coefficient derivative has a
uniform `ρ_(k+1)` bound. The projection/matching analysis is not a premise. -/
theorem exists_iteratedDeriv_normalized_endpoint_residue_rho_bound
    {ι : Type*} (N : ι → ℕ) (hN : ∀ i, 0 < N i) (d c : ℂ)
    {a : ℝ} {s : Set ℝ} {C : ℝ → RHMatrix}
    (hs : ∀ x ∈ s, 0 ≤ x)
    (hC : ∀ x ∈ s, ContDiffAt ℝ ∞ C x)
    (hCB : ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ s,
      ‖iteratedDeriv k C x‖ ≤ K*rho a k x) :
    ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => jacobiEndpointNormalizedResidueCLM (N i) d c (deriv C y)) x‖ ≤
        K*rho a (k+1) x := by
  have hf (i : ι) (x : ℝ) (hx : x ∈ s) : ContDiffAt ℝ ∞ (deriv C) x :=
    (hC x hx).derivWithin (by simp)
  have hfB : ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ i : ι, ∀ x ∈ s,
      ‖iteratedDeriv k (deriv C) x‖ ≤ K*rho a (k+1) x*(1:ℝ) := by
    intro k
    obtain ⟨K,hK,hKB⟩ := hCB (k+1)
    refine ⟨K,hK,fun i x hx => ?_⟩
    rw [← iteratedDeriv_succ']
    simpa only [mul_one] using hKB x hx
  have h := exists_iteratedDeriv_uniform_clm_shifted_rho_bound (fun _ : ι => zero_le_one)
    hs 1 (fun i => (jacobiEndpointNormalizedResidueCLM (N i) d c).restrictScalars ℝ)
    (D := 4*‖jacobiEndpointFixedPrefactor d c‖*‖(jacobiEndpointFixedPrefactor d c).adjugate‖)
    (by positivity) (fun i D => norm_jacobiEndpointNormalizedResidueCLM_apply_le (hN i) d c D)
    hf hfB
  simpa only [mul_one, ContinuousLinearMap.coe_restrictScalars'] using h

/-- The normalized endpoint middle matrix and its error have all-order bounds
at the required shifted index, conditional on the actual finite `R-I` jets. -/
theorem exists_iteratedDeriv_normalized_endpoint_conjugation_error_rho_bound
    {ι : Type*} (N : ι → ℕ) (hN : ∀ i, 0 < N i) (d c : ℂ)
    {a : ℝ} {s : Set ℝ} {C : ℝ → RHMatrix} {R : ι → ℝ → RHMatrix}
    (ha : -1 < a) (hs : ∀ x ∈ s, 0 < x ∧ x ≤ 1)
    (hC : ∀ x ∈ s, ContDiffAt ℝ ∞ C x)
    (hCB : ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k C x‖ ≤ K*rho a k x)
    (hR : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (R i) x)
    (hRB : ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => R i y-1) x‖ ≤ K*rho a k x/(N i : ℝ)) :
    let M := fun i y => jacobiEndpointNormalizedResidueCLM (N i) d c (deriv C y)
    ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => R i y*M i y*(R i y).adjugate-M i y) x‖ ≤
        K*rho a (k+1) x/(N i : ℝ) := by
  dsimp only
  have hε (i : ι) : 0 ≤ (N i : ℝ)⁻¹ ∧ (N i : ℝ)⁻¹ ≤ 1 := by
    have hn : 1 ≤ (N i : ℝ) := by exact_mod_cast hN i
    exact ⟨by positivity, inv_le_one_of_one_le₀ hn⟩
  have hM (i : ι) (x : ℝ) (hx : x ∈ s) :
      ContDiffAt ℝ ∞ (fun y => jacobiEndpointNormalizedResidueCLM (N i) d c (deriv C y)) x :=
    ((jacobiEndpointNormalizedResidueCLM (N i) d c).restrictScalars ℝ).contDiff.contDiffAt.comp x
      ((hC x hx).derivWithin (by simp))
  have hMB := exists_iteratedDeriv_normalized_endpoint_residue_rho_bound N hN d c
    (fun x hx => (hs x hx).1.le) hC hCB
  have h := exists_iteratedDeriv_conjugation_error_shifted_rho_bound hε ha hs hR hM
    (by simpa only [div_eq_mul_inv] using hRB) hMB
  simpa only [div_eq_mul_inv] using h

/-- The bounded unperturbed endpoint contribution in (170). -/
def jacobiEndpointLowerErrorCLM (N : ℕ) (c : ℂ) : RHMatrix →L[ℂ] ℂ :=
  (I*c/2) • rhModelQCLM + ((1+c^2)/(8*(N : ℂ))) • rhModelTCLM

@[simp] theorem jacobiEndpointLowerErrorCLM_apply (N : ℕ) (c : ℂ) (D : RHMatrix) :
    jacobiEndpointLowerErrorCLM N c D =
      (I*c*rhModelQ D + (1+c^2)*rhModelT D/(4*(N : ℂ)))/2 := by
  simp only [jacobiEndpointLowerErrorCLM, add_apply, smul_apply,
    rhModelQCLM_apply, rhModelTCLM_apply, smul_eq_mul]
  ring

theorem norm_jacobiEndpointLowerErrorCLM_apply_le {N : ℕ} (hN : 0 < N) (c : ℂ) (D : RHMatrix) :
    ‖jacobiEndpointLowerErrorCLM N c D‖ ≤ (‖c‖/2 + ‖1+c^2‖/8)*‖D‖ := by
  have hn : 1 ≤ (N : ℝ) := by exact_mod_cast hN
  have hNr : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hq : ‖rhModelQ D‖ ≤ ‖D‖ := norm_rhEntry_le D 0 0
  have hu : ‖rhModelT D‖ ≤ ‖D‖ := by simpa [rhModelT] using norm_rhEntry_le D 1 0
  change ‖(I*c/2)*rhModelQ D + ((1+c^2)/(8*(N : ℂ)))*rhModelT D‖ ≤ _
  apply (norm_add_le _ _).trans
  simp only [norm_mul, norm_div, norm_I, one_mul, Complex.norm_natCast, Complex.norm_ofNat]
  have hden : ‖1+c^2‖/(8*(N : ℝ)) ≤ ‖1+c^2‖/8 :=
    div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) (by nlinarith)
  calc
    _ ≤ (‖c‖/2)*‖D‖ + (‖1+c^2‖/8)*‖D‖ := by gcongr
    _ = _ := by ring

/-- Differentiated (170) from its exact normalized endpoint identity. This
form isolates the algebra from the later identification of the actual FIK
endpoint factorization. The conclusion is uniform in every supplied rank. -/
theorem exists_iteratedDeriv_endpoint_error_rho_bound_of_normalized_identity
    {ι : Type*} (N : ι → ℕ) (hN : ∀ i, 0 < N i) (d c : ℂ)
    {a : ℝ} {s : Set ℝ} {C : ℝ → RHMatrix} {R : ι → ℝ → RHMatrix}
    {f : ι → ℝ → ℂ}
    (ha : -1 < a) (hsOpen : IsOpen s) (hs : ∀ x ∈ s, 0 < x ∧ x ≤ 1)
    (hC : ∀ x ∈ s, ContDiffAt ℝ ∞ C x)
    (hCB : ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k C x‖ ≤ K*rho a k x)
    (hR : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (R i) x)
    (hRB : ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => R i y-1) x‖ ≤ K*rho a k x/(N i : ℝ))
    (hId : ∀ i, ∀ x ∈ s,
      let M := jacobiEndpointNormalizedResidueCLM (N i) d c (deriv C x)
      f i x = jacobiEndpointLowerErrorCLM (N i) c (deriv C x) - 1/2 +
        ((N i : ℂ)/2)*(R i x*M*(R i x).adjugate-M) 0 0) :
    ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (f i) x‖ ≤ K*rho a (k+1) x := by
  let M (i : ι) (y : ℝ) : RHMatrix := jacobiEndpointNormalizedResidueCLM (N i) d c (deriv C y)
  let H (i : ι) (y : ℝ) : RHMatrix := R i y*M i y*(R i y).adjugate-M i y
  let G (i : ι) (y : ℝ) := jacobiEndpointLowerErrorCLM (N i) c (deriv C y) - 1/2
  have hD (x : ℝ) (hx : x ∈ s) : ContDiffAt ℝ ∞ (deriv C) x := (hC x hx).derivWithin (by simp)
  have hM (i : ι) (x : ℝ) (hx : x ∈ s) : ContDiffAt ℝ ∞ (M i) x :=
    ((jacobiEndpointNormalizedResidueCLM (N i) d c).restrictScalars ℝ).contDiff.contDiffAt.comp x (hD x hx)
  have hH (i : ι) (x : ℝ) (hx : x ∈ s) : ContDiffAt ℝ ∞ (H i) x :=
    (((hR i x hx).mul (hM i x hx)).mul
      ((rhAdjugateTwoCLM.restrictScalars ℝ).contDiff.contDiffAt.comp x (hR i x hx))).sub (hM i x hx)
  have hL (i : ι) (x : ℝ) (hx : x ∈ s) :
      ContDiffAt ℝ ∞ (fun y => jacobiEndpointLowerErrorCLM (N i) c (deriv C y)) x :=
    ((jacobiEndpointLowerErrorCLM (N i) c).restrictScalars ℝ).contDiff.contDiffAt.comp x (hD x hx)
  have hG (i : ι) (x : ℝ) (hx : x ∈ s) : ContDiffAt ℝ ∞ (G i) x := (hL i x hx).sub contDiffAt_const
  have hDB : ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ i : ι, ∀ x ∈ s,
      ‖iteratedDeriv k (deriv C) x‖ ≤ K*rho a (k+1) x*(1:ℝ) := by
    intro k
    obtain ⟨K,hK,hKB⟩ := hCB (k+1)
    refine ⟨K,hK,fun _ x hx => ?_⟩
    rw [← iteratedDeriv_succ']
    simpa only [mul_one] using hKB x hx
  have hLB := exists_iteratedDeriv_uniform_clm_shifted_rho_bound (fun _ : ι => zero_le_one)
    (fun x hx => (hs x hx).1.le) 1
    (fun i => (jacobiEndpointLowerErrorCLM (N i) c).restrictScalars ℝ)
    (D := ‖c‖/2+‖1+c^2‖/8) (by positivity)
    (fun i D => norm_jacobiEndpointLowerErrorCLM_apply_le (hN i) c D)
    (fun _ => hD) hDB
  have hHB := exists_iteratedDeriv_normalized_endpoint_conjugation_error_rho_bound N hN d c ha hs hC hCB hR hRB
  intro k
  obtain ⟨A,hA,hAB⟩ := hLB k
  obtain ⟨B,hB,hBB⟩ := hHB k
  refine ⟨A+1+B, by positivity, fun i x hx => ?_⟩
  have hρ := rho_nonneg a (k+1) (hs x hx).1.le
  have hNr : 0 < (N i : ℝ) := Nat.cast_pos.mpr (hN i)
  have hEq : f i =ᶠ[𝓝 x] (fun y => G i y + ((N i : ℂ)/2)*(H i y) 0 0) :=
    eventually_of_mem (hsOpen.mem_nhds hx) (fun y hy => hId i y hy)
  have hEntry : ContDiffAt ℝ ∞ (fun y => (H i y) 0 0) x := by
    have hh := ((rhEntryCLM 0 0).restrictScalars ℝ).contDiff.contDiffAt.comp x (hH i x hx)
    change ContDiffAt ℝ ∞ (fun y => (H i y) 0 0) x at hh
    exact hh
  rw [hEq.iteratedDeriv_eq k, iteratedDeriv_fun_add ((hG i x hx).of_le (by simp))
    ((contDiffAt_const.mul hEntry).of_le (by simp))]
  have hGB : ‖iteratedDeriv k (G i) x‖ ≤ (A+1)*rho a (k+1) x := by
    change ‖iteratedDeriv k (fun y => jacobiEndpointLowerErrorCLM (N i) c (deriv C y)-1/2) x‖ ≤ _
    rw [iteratedDeriv_fun_sub ((hL i x hx).of_le (by simp)) contDiffAt_const]
    have hcst : ‖iteratedDeriv k (fun _ : ℝ => (1/2:ℂ)) x‖ ≤ rho a (k+1) x := by
      by_cases hk : k=0
      · subst k
        simp only [iteratedDeriv_zero]
        norm_num only [norm_div, norm_one, Complex.norm_ofNat]
        linarith [rho_one_le a 1 (hs x hx).1.le]
      · simp only [iteratedDeriv_const, hk, ite_false, norm_zero]
        exact hρ
    have hb := hAB i x hx
    simp only [mul_one, ContinuousLinearMap.coe_restrictScalars'] at hb
    exact (norm_sub_le _ _).trans ((add_le_add hb hcst).trans_eq (by ring))
  have hHBentry : ‖iteratedDeriv k (fun y => (H i y) 0 0) x‖ ≤ B*rho a (k+1) x/(N i : ℝ) := by
    have he := iteratedDeriv_finiteCLM_comp (n := k) ((rhEntryCLM 0 0).restrictScalars ℝ) ((hH i x hx).of_le (by simp))
    change iteratedDeriv k (fun y => (H i y) 0 0) x = (iteratedDeriv k (H i) x) 0 0 at he
    rw [he]
    exact (norm_rhEntry_le _ 0 0).trans (hBB i x hx)
  have hScaled : ‖iteratedDeriv k (fun y => ((N i : ℂ)/2)*(H i y) 0 0) x‖ ≤ B*rho a (k+1) x := by
    rw [iteratedDeriv_const_mul_field, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat]
    calc
      _ ≤ ((N i : ℝ)/2) * (B*rho a (k+1) x/(N i : ℝ)) := mul_le_mul_of_nonneg_left hHBentry (by positivity)
      _ ≤ _ := by field_simp; nlinarith
  exact (norm_add_le _ _).trans ((add_le_add hGB hScaled).trans_eq (by ring))

/-- Exact normalized version of (170), obtained directly from the actual
endpoint factorization and the identified model derivative residue. -/
theorem jacobiEndpoint_entryProduct_sub_eq_normalized
    (Y R Q D : RHMatrix) (hY : Y.det=1) {N : ℕ} (hN : 0 < N)
    {d c g : ℂ} (hd : d≠0) (hg : g≠0) (hD : D=rhSigma3Conjugate Q)
    (hfactor : Y = rhDiagonal ((4:ℂ)^N)⁻¹ ((4:ℂ)^N) * R *
      jacobiEndpointPrefactor N d c * Q * rhDiagonal g g⁻¹) :
    let M := jacobiEndpointNormalizedResidueCLM N d c D
    Y 0 1*Y 1 0-(N:ℂ)*rhModelV D/2 =
      jacobiEndpointLowerErrorCLM N c D-1/2 +
        ((N:ℂ)/2)*(R*M*R.adjugate-M) 0 0 := by
  dsimp only
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hResidue : jacobiEndpointResidue (rhModelQ D) (rhModelV D) (rhModelT D) = D := by
    rw [hD]
    exact (jacobiEndpointResidue_of_sigma3 Q).symm
  rw [jacobiEndpointNormalizedResidueCLM_apply, hResidue]
  have hNorm (M : RHMatrix) : ((N:ℂ)/2)*
      (R*((N:ℂ)⁻¹ • M)*R.adjugate-(N:ℂ)⁻¹ • M) 0 0 =
      (R*M*R.adjugate-M) 0 0/2 := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, Matrix.smul_apply, smul_eq_mul]
    field_simp
  rw [hNorm, jacobiEndpointLowerErrorCLM_apply]
  have h := jacobiEndpoint_entryProduct_sub_eq Y R Q hY hN hd hg hfactor
  dsimp only at h
  rw [← hD] at h
  rw [h]
  ring

/-- All-order quantitative endpoint-product bridge from the supplied actual
factorization (167) and the supplied finite error jets. The endpoint factors
`Y,Q,g` need no differentiability assumption: exact algebra transfers the
smooth coefficient/error representation locally before taking derivatives. -/
theorem exists_iteratedDeriv_jacobiEndpoint_entryProduct_error_rho_bound
    {ι : Type*} (N : ι → ℕ) (hN : ∀ i, 0 < N i) {d : ℂ} (hd : d≠0) (c : ℂ)
    {a : ℝ} {s : Set ℝ} {C : ℝ → RHMatrix}
    {Y R Q : ι → ℝ → RHMatrix} {g : ι → ℝ → ℂ}
    (ha : -1 < a) (hsOpen : IsOpen s) (hs : ∀ x ∈ s, 0 < x ∧ x ≤ 1)
    (hC : ∀ x ∈ s, ContDiffAt ℝ ∞ C x)
    (hCB : ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ x ∈ s, ‖iteratedDeriv k C x‖ ≤ K*rho a k x)
    (hR : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (R i) x)
    (hRB : ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => R i y-1) x‖ ≤ K*rho a k x/(N i : ℝ))
    (hY : ∀ i, ∀ x ∈ s, (Y i x).det=1)
    (hg : ∀ i, ∀ x ∈ s, g i x≠0)
    (hD : ∀ i, ∀ x ∈ s, deriv C x = rhSigma3Conjugate (Q i x))
    (hfactor : ∀ i, ∀ x ∈ s,
      Y i x = rhDiagonal ((4:ℂ)^(N i))⁻¹ ((4:ℂ)^(N i)) * R i x *
        jacobiEndpointPrefactor (N i) d c * Q i x * rhDiagonal (g i x) (g i x)⁻¹) :
    ∀ k : ℕ, ∃ K > (0 : ℝ), ∀ i, ∀ x ∈ s,
      ‖iteratedDeriv k (fun y => Y i y 0 1*Y i y 1 0-
        (N i : ℂ)*rhModelV (deriv C y)/2) x‖ ≤ K*rho a (k+1) x := by
  apply exists_iteratedDeriv_endpoint_error_rho_bound_of_normalized_identity N hN d c ha hsOpen hs hC hCB hR hRB
  intro i x hx
  exact jacobiEndpoint_entryProduct_sub_eq_normalized (Y i x) (R i x) (Q i x) (deriv C x)
    (hY i x hx) (hN i) hd (hg i x hx) (hD i x hx) (hfactor i x hx)

/-- Exact (172) in terms of the finite endpoint-product error. The centered
model derivative is an explicit premise, so this algebraic identity can be
used with any identified model sigma function. -/
theorem finiteJacobiRHSigmaCorrection_eq_endpoint_error
    {σ : ℝ → ℝ} {a b x : ℝ} (ha : -1 < a) (hb : -1 < b) (hx : 0 < x)
    (n : ℕ) (v : ℂ)
    (hCentered : ((deriv (fun y => σ y+y) x : ℝ) : ℂ) = -v/2) :
    let N : ℕ := n+1
    let t : ℝ := x/(2*(N : ℝ)^2)
    let ht : (0:ℝ) ≤ t := by dsimp [t]; positivity
    let e := jacobiFIKMatrix ha hb ht n 0 0 1*jacobiFIKMatrix ha hb ht n 0 1 0-(N : ℂ)*v/2
    (finiteJacobiRHSigmaCorrection σ N a b x : ℂ) =
      -((2*(N : ℂ)+(a : ℂ)+(b : ℂ))/(2*(N : ℂ)^2))*e -
        ((a : ℂ)+(b : ℂ))/(4*(N : ℂ))*v - 1/(2*(N : ℂ)) := by
  dsimp only
  rw [finiteJacobiRHSigmaCorrection_eq_fik ha hb hx n, hCentered]
  have hn : ((n+1 : ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  push_cast
  field_simp
  ring

/-- The exact centered model-sigma derivative for any actual coefficient
family; real symmetry removes any unproved reality premise. -/
theorem deriv_centered_rhModelSigmaValue_complex {a : ℝ} (ha : -1 < a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x > (0 : ℝ), ModelRH a x (Ψ x) (C x))
    {x : ℝ} (hx : 0 < x) :
    ((deriv (fun y => rhModelSigmaValue a y (C y)+y) x : ℝ) : ℂ) =
      -rhModelV (deriv C x)/2 := by
  let σ (y : ℝ) := rhModelSigmaValue a y (C y)
  have hσ : IsModelSigma a σ := isModelSigma_of_modelCoefficients (fun y hy => ⟨Ψ y,hModel y hy⟩)
  have hS := ((hσ.analyticOnNhd ha x hx).add analyticAt_id).differentiableAt.hasDerivAt
  change HasDerivAt (fun y => σ y+y) (deriv (fun y => σ y+y) x) x at hS
  have hCast := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hS
  have hC := ((contDiffAt_modelRH_coefficient ha hModel hx).differentiableAt (by simp)).hasDerivAt
  have hV := (rhModelVCLM.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt x hC
  have hRight := ((hV.neg).div_const (2:ℂ)).add_const ((1-4*(a:ℂ)^2)/16)
  have hEq : (fun y => ((σ y+y : ℝ):ℂ)) =ᶠ[𝓝 x]
      (fun y => -rhModelV (C y)/2 + (1-4*(a:ℂ)^2)/16) := by
    filter_upwards [eventually_gt_nhds hx] with y hy
    have hs := (hModel y hy).sigmaValue_eq
    change (σ y : ℂ) = _ at hs
    push_cast
    rw [hs]
    simp only [rhModelV]
    ring
  have hRight' := hRight.congr_of_eventuallyEq hEq
  change HasDerivAt (fun y => ((σ y+y : ℝ):ℂ)) (-rhModelV (deriv C x)/2) x at hRight'
  simpa only [Complex.ofRealCLM_apply, σ, Pi.add_apply, id_eq] using hCast.unique hRight'

/-- Quantitative (172): endpoint-product error jets of size `ρ_(k+1)` and
model residue jets of that size give correction jets of size `ρ_(k+1)/N`.
The exact finite FIK product identity is supplied explicitly. -/
theorem exists_iteratedDeriv_finiteJacobiRHSigmaCorrection_bound_of_endpoint_error
    {ι : Type*} (n : ι → ℕ) {a b : ℝ} (ha : -1<a) (hb : -1<b)
    {σ : ℝ → ℝ} (hσ : IsModelSigma a σ) {s : Set ℝ} (hsOpen : IsOpen s)
    (hs : ∀ x ∈ s, 0<x) {v : ℝ → ℂ} {e : ι → ℝ → ℂ}
    (hv : ∀ x ∈ s, ContDiffAt ℝ ∞ v x)
    (he : ∀ i, ∀ x ∈ s, ContDiffAt ℝ ∞ (e i) x)
    (hvB : ∀ k : ℕ, ∃ K>(0:ℝ), ∀ x ∈ s, ‖iteratedDeriv k v x‖ ≤ K*rho a (k+1) x)
    (heB : ∀ k : ℕ, ∃ K>(0:ℝ), ∀ i, ∀ x ∈ s, ‖iteratedDeriv k (e i) x‖ ≤ K*rho a (k+1) x)
    (hCentered : ∀ x ∈ s, ((deriv (fun y => σ y+y) x : ℝ):ℂ) = -v x/2)
    (hProduct : ∀ i x (hx : x ∈ s),
      let N : ℕ := n i+1
      let t : ℝ := x/(2*(N:ℝ)^2)
      let ht : (0:ℝ)≤t := by dsimp [t]; exact div_nonneg (hs x hx).le (by positivity)
      jacobiFIKMatrix ha hb ht (n i) 0 0 1*jacobiFIKMatrix ha hb ht (n i) 0 1 0-
        (N:ℂ)*v x/2 = e i x) :
    ∀ k : ℕ, ∃ K>(0:ℝ), ∀ i, ∀ x ∈ s,
      |iteratedDeriv k (finiteJacobiRHSigmaCorrection σ (n i+1) a b) x| ≤
        K*rho a (k+1) x/((n i+1:ℕ):ℝ) := by
  let N (i : ι) : ℕ := n i+1
  let A (i : ι) : ℂ := (2*(N i:ℂ)+(a:ℂ)+(b:ℂ))/(2*(N i:ℂ)^2)
  let B (i : ι) : ℂ := ((a:ℂ)+(b:ℂ))/(4*(N i:ℂ))
  let D (i : ι) : ℂ := 1/(2*(N i:ℂ))
  let P : ℝ := 2+|a+b|
  have hP : 0<P := by dsimp [P]; positivity
  have hCoeff (i : ι) : ‖A i‖ ≤ P/(N i:ℝ) ∧ ‖B i‖ ≤ P/(N i:ℝ) ∧ ‖D i‖ ≤ 1/(N i:ℝ) := by
    have hn : 1≤(N i:ℝ) := by dsimp [N]; exact_mod_cast Nat.succ_pos (n i)
    have hn0 : 0<(N i:ℝ) := by linarith
    have hnum : ‖2*(N i:ℂ)+(a:ℂ)+(b:ℂ)‖ ≤ 2*(N i:ℝ)+|a+b| := by
      calc
        _ = ‖2*(N i:ℂ)+((a+b:ℝ):ℂ)‖ := by push_cast; rw [add_assoc]
        _ ≤ ‖2*(N i:ℂ)‖+‖((a+b:ℝ):ℂ)‖ := norm_add_le _ _
        _ = _ := by
          simp only [norm_mul, Complex.norm_ofNat, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    have hab : ‖(a:ℂ)+(b:ℂ)‖ = |a+b| := by rw [← Complex.ofReal_add, Complex.norm_real, Real.norm_eq_abs]
    refine ⟨?_,?_,?_⟩
    · dsimp [A,P]
      rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_ofNat]
      apply (div_le_div_of_nonneg_right hnum (by positivity)).trans
      apply (div_le_div_iff₀ (by positivity) hn0).mpr
      nlinarith [mul_nonneg (abs_nonneg (a+b)) (sub_nonneg.mpr hn)]
    · dsimp [B,P]
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_ofNat, hab]
      apply (div_le_div_iff₀ (by positivity) hn0).mpr
      nlinarith [abs_nonneg (a+b)]
    · dsimp [D]
      rw [norm_div, norm_one, norm_mul, Complex.norm_natCast, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_left zero_le_one hn0 (by linarith)
  have hId (i : ι) (x : ℝ) (hx : x∈s) :
      (finiteJacobiRHSigmaCorrection σ (N i) a b x:ℂ) = -A i*e i x-B i*v x-D i := by
    have h := finiteJacobiRHSigmaCorrection_eq_endpoint_error ha hb (hs x hx) (n i) (v x) (hCentered x hx)
    dsimp only at h
    rw [hProduct i x hx] at h
    exact h
  intro k
  obtain ⟨U,hU,hUB⟩ := heB k
  obtain ⟨V,hV,hVB⟩ := hvB k
  refine ⟨P*U+P*V+1, by positivity, fun i x hx => ?_⟩
  have hρ := rho_nonneg a (k+1) (hs x hx).le
  have hn : 0<(N i:ℝ) := by dsimp [N]; exact_mod_cast Nat.succ_pos (n i)
  have hF : ContDiffAt ℝ ∞ (finiteJacobiRHSigmaCorrection σ (N i) a b) x :=
    (analyticAt_finiteJacobiRHSigmaCorrection (N i) ha hb (hs x hx) (hσ.analyticOnNhd ha x (hs x hx))).contDiffAt
  have hCast := iteratedDeriv_finiteCLM_comp (n := k) Complex.ofRealCLM (hF.of_le (by simp))
  change iteratedDeriv k (fun y => (finiteJacobiRHSigmaCorrection σ (N i) a b y:ℂ)) x =
    ((iteratedDeriv k (finiteJacobiRHSigmaCorrection σ (N i) a b) x:ℝ):ℂ) at hCast
  have hEq : (fun y => (finiteJacobiRHSigmaCorrection σ (N i) a b y:ℂ)) =ᶠ[𝓝 x]
      (fun y => -A i*e i y-B i*v y-D i) :=
    eventually_of_mem (hsOpen.mem_nhds hx) (fun y hy => hId i y hy)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← hCast, hEq.iteratedDeriv_eq k]
  have hAe : ContDiffAt ℝ ∞ (fun y => -A i*e i y) x := contDiffAt_const.mul (he i x hx)
  have hBv : ContDiffAt ℝ ∞ (fun y => B i*v y) x := contDiffAt_const.mul (hv x hx)
  rw [iteratedDeriv_fun_sub ((hAe.sub hBv).of_le (by simp)) contDiffAt_const,
    iteratedDeriv_fun_sub (hAe.of_le (by simp)) (hBv.of_le (by simp)),
    iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
  have hD : ‖iteratedDeriv k (fun _ : ℝ => D i) x‖ ≤ rho a (k+1) x/(N i:ℝ) := by
    by_cases hk : k=0
    · subst k
      simp only [iteratedDeriv_zero]
      exact (hCoeff i).2.2.trans (div_le_div_of_nonneg_right (rho_one_le a 1 (hs x hx).le) hn.le)
    · simp only [iteratedDeriv_const, hk, ite_false, norm_zero]
      positivity
  calc
    _ ≤ ‖-A i*iteratedDeriv k (e i) x‖ + ‖B i*iteratedDeriv k v x‖ + ‖iteratedDeriv k (fun _ : ℝ => D i) x‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (P/(N i:ℝ))*(U*rho a (k+1) x)+(P/(N i:ℝ))*(V*rho a (k+1) x)+rho a (k+1) x/(N i:ℝ) := by
      apply add_le_add _ hD
      apply add_le_add
      · rw [norm_mul,norm_neg]
        exact mul_le_mul (hCoeff i).1 (hUB i x hx) (norm_nonneg _) (by positivity)
      · rw [norm_mul]
        exact mul_le_mul (hCoeff i).2.1 (hVB x hx) (norm_nonneg _) (by positivity)
    _ = _ := by dsimp [N]; ring

/-- Exact endpoint factorization makes the endpoint-product error smooth,
without imposing differentiability on its individual `Y` or `Q` factors. -/
theorem contDiffAt_jacobiEndpoint_entryProduct_error_of_factorization
    {s : Set ℝ} (hsOpen : IsOpen s) {C : ℝ → RHMatrix}
    {Y R Q : ℝ → RHMatrix} {g : ℝ → ℂ} {N : ℕ} (hN : 0<N)
    {d c : ℂ} (hd : d≠0)
    (hC : ∀ x ∈ s, ContDiffAt ℝ ∞ C x)
    (hR : ∀ x ∈ s, ContDiffAt ℝ ∞ R x)
    (hY : ∀ x ∈ s, (Y x).det=1) (hg : ∀ x ∈ s, g x≠0)
    (hD : ∀ x ∈ s, deriv C x=rhSigma3Conjugate (Q x))
    (hfactor : ∀ x ∈ s, Y x = rhDiagonal ((4:ℂ)^N)⁻¹ ((4:ℂ)^N) * R x *
      jacobiEndpointPrefactor N d c * Q x * rhDiagonal (g x) (g x)⁻¹)
    {x : ℝ} (hx : x∈s) :
    ContDiffAt ℝ ∞ (fun y => Y y 0 1*Y y 1 0-(N:ℂ)*rhModelV (deriv C y)/2) x := by
  let M (y : ℝ) : RHMatrix := jacobiEndpointNormalizedResidueCLM N d c (deriv C y)
  let H (y : ℝ) : RHMatrix := R y*M y*(R y).adjugate-M y
  have hDC : ContDiffAt ℝ ∞ (deriv C) x := (hC x hx).derivWithin (by simp)
  have hM : ContDiffAt ℝ ∞ M x :=
    ((jacobiEndpointNormalizedResidueCLM N d c).restrictScalars ℝ).contDiff.contDiffAt.comp x hDC
  have hH : ContDiffAt ℝ ∞ H x :=
    (((hR x hx).mul hM).mul ((rhAdjugateTwoCLM.restrictScalars ℝ).contDiff.contDiffAt.comp x (hR x hx))).sub hM
  have hE : ContDiffAt ℝ ∞ (fun y => (H y) 0 0) x := by
    have hh := ((rhEntryCLM 0 0).restrictScalars ℝ).contDiff.contDiffAt.comp x hH
    exact hh
  have hL := ((jacobiEndpointLowerErrorCLM N c).restrictScalars ℝ).contDiff.contDiffAt.comp x hDC
  have hEq : (fun y => Y y 0 1*Y y 1 0-(N:ℂ)*rhModelV (deriv C y)/2) =ᶠ[𝓝 x]
      (fun y => jacobiEndpointLowerErrorCLM N c (deriv C y)-1/2+((N:ℂ)/2)*(H y) 0 0) :=
    eventually_of_mem (hsOpen.mem_nhds hx) (fun y hy =>
      jacobiEndpoint_entryProduct_sub_eq_normalized (Y y) (R y) (Q y) (deriv C y)
        (hY y hy) hN hd (hg y hy) (hD y hy) (hfactor y hy))
  have hScaled : ContDiffAt ℝ ∞ (fun y => ((N:ℂ)/2)*(H y) 0 0) x := contDiffAt_const.mul hE
  exact ((hL.sub contDiffAt_const).add hScaled).congr_of_eventuallyEq hEq

/-- The actual finite correction has all-order `ρ_(k+1)/N` bounds from (167)
and the actual finite error jets. The small interval is furnished solely by
the actual model coefficient estimates, before `b` or the rank family is
chosen. No finite-contour error estimate is claimed by this receiver. -/
theorem modelRH_finiteCorrection_jets_of_endpoint_factorization
    {ι : Type*} {a : ℝ} (ha : -1<a)
    {Ψ : ℝ → ℂ → RHMatrix} {C : ℝ → RHMatrix}
    (hModel : ∀ x>(0:ℝ), ModelRH a x (Ψ x) (C x)) :
    ∃ ε>(0:ℝ), ε≤1 ∧ ∀ (b : ℝ) (hb : -1<b), ∀ n : ι → ℕ,
      ∀ s : Set ℝ, IsOpen s → s ⊆ Ioo (0:ℝ) ε →
      ∀ Y R Q : ι → ℝ → RHMatrix, ∀ g : ι → ℝ → ℂ,
      (∀ i x (hx : 0<x),
        let t : ℝ := x/(2*((n i+1:ℕ):ℝ)^2)
        let ht : (0:ℝ)≤t := by dsimp [t]; positivity
        Y i x = jacobiFIKMatrix ha hb ht (n i) 0) →
      (∀ i, ∀ x∈s, g i x≠0) →
      (∀ i, ∀ x∈s, deriv C x=rhSigma3Conjugate (Q i x)) →
      (∀ i, ∀ x∈s, Y i x =
        rhDiagonal ((4:ℂ)^(n i+1))⁻¹ ((4:ℂ)^(n i+1)) * R i x *
          jacobiEndpointPrefactorAtZero (n i+1) a b * Q i x * rhDiagonal (g i x) (g i x)⁻¹) →
      (∀ i, ∀ x∈s, ContDiffAt ℝ ∞ (R i) x) →
      (∀ k : ℕ, ∃ K>(0:ℝ), ∀ i, ∀ x∈s,
        ‖iteratedDeriv k (fun y => R i y-1) x‖ ≤ K*rho a k x/((n i+1:ℕ):ℝ)) →
      ∀ k : ℕ, ∃ K>(0:ℝ), ∀ i, ∀ x∈s,
        |iteratedDeriv k (finiteJacobiRHSigmaCorrection
          (fun y => rhModelSigmaValue a y (C y)) (n i+1) a b) x| ≤
          K*rho a (k+1) x/((n i+1:ℕ):ℝ) := by
  obtain ⟨ε,hε,hε1,hSmooth,_,hCB⟩ := modelRH_coefficient_higher_derivatives_uniform
    (ι := Unit) ha zero_lt_one (C := fun _ => C) (fun _ x hx => ⟨Ψ x,hModel x hx.1⟩)
  refine ⟨ε,hε,hε1,fun b hb n s hsOpen hsSub Y R Q g hYFIK hg hD hfactor hR hRB => ?_⟩
  let N (i : ι) : ℕ := n i+1
  let d : ℂ := (((2:ℝ)^(-(a+b)) : ℝ):ℂ)
  let c : ℂ := I*(a+b)
  let v (y : ℝ) : ℂ := rhModelV (deriv C y)
  let e (i : ι) (y : ℝ) : ℂ := Y i y 0 1*Y i y 1 0-(N i:ℂ)*v y/2
  have hN (i : ι) : 0<N i := Nat.succ_pos _
  have hd : d≠0 := Complex.ofReal_ne_zero.mpr (by dsimp [d]; positivity)
  have hs (x : ℝ) (hx : x∈s) : 0<x ∧ x≤1 :=
    ⟨(hsSub hx).1, (hsSub hx).2.le.trans hε1⟩
  have hC (x : ℝ) (hx : x∈s) : ContDiffAt ℝ ∞ C x :=
    (hSmooth ()).contDiffAt (isOpen_Ioo.mem_nhds (hsSub hx))
  have hCB' : ∀ k : ℕ, ∃ K>(0:ℝ), ∀ x∈s, ‖iteratedDeriv k C x‖ ≤ K*rho a k x := by
    intro k
    obtain ⟨K,hK,hKB⟩ := hCB k
    exact ⟨K,hK,fun x hx => hKB () x (hsSub hx)⟩
  have hY (i : ι) (x : ℝ) (hx : x∈s) : (Y i x).det=1 := by
    rw [hYFIK i x (hs x hx).1]
    exact det_jacobiFIKMatrix_zero ha hb (div_pos (hs x hx).1 (by positivity)) (n i)
  have hfactor' (i : ι) (x : ℝ) (hx : x∈s) : Y i x =
      rhDiagonal ((4:ℂ)^(N i))⁻¹ ((4:ℂ)^(N i)) * R i x *
        jacobiEndpointPrefactor (N i) d c * Q i x * rhDiagonal (g i x) (g i x)⁻¹ := hfactor i x hx
  have hv (x : ℝ) (hx : x∈s) : ContDiffAt ℝ ∞ v x :=
    (rhModelVCLM.restrictScalars ℝ).contDiff.contDiffAt.comp x ((hC x hx).derivWithin (by simp))
  have he (i : ι) (x : ℝ) (hx : x∈s) : ContDiffAt ℝ ∞ (e i) x :=
    contDiffAt_jacobiEndpoint_entryProduct_error_of_factorization hsOpen (hN i) hd
      hC (hR i) (hY i) (hg i) (hD i) (hfactor' i) hx
  have heB := exists_iteratedDeriv_jacobiEndpoint_entryProduct_error_rho_bound N hN hd c
    ha hsOpen hs hC hCB' hR hRB hY hg hD hfactor'
  have hvB : ∀ k : ℕ, ∃ K>(0:ℝ), ∀ x∈s, ‖iteratedDeriv k v x‖ ≤ K*rho a (k+1) x := by
    intro k
    obtain ⟨K,hK,hKB⟩ := hCB' (k+1)
    refine ⟨K,hK,fun x hx => ?_⟩
    change ‖iteratedDeriv k (fun y => rhModelV (deriv C y)) x‖ ≤ _
    have hDC : ContDiffAt ℝ ∞ (deriv C) x := (hC x hx).derivWithin (by simp)
    rw [iteratedDeriv_rhModelV (hDC.of_le (by simp)), ← iteratedDeriv_succ']
    exact (norm_rhModelV_le _).trans (hKB x hx)
  apply exists_iteratedDeriv_finiteJacobiRHSigmaCorrection_bound_of_endpoint_error n ha hb
    (isModelSigma_of_modelCoefficients (fun y hy => ⟨Ψ y,hModel y hy⟩)) hsOpen
    (fun x hx => (hs x hx).1) hv he hvB heB
    (fun x hx => deriv_centered_rhModelSigmaValue_complex ha hModel (hs x hx).1)
  intro i x hx
  dsimp only
  rw [← hYFIK i x (hs x hx).1]

/-- Large-rank correction estimates with thresholds depending on `b,j` still
imply the unchanged Proposition 1.8. The finitely many omitted positive ranks
are absorbed by the checked fixed-rank endpoint estimates, leaving `N₀=1`.
The time windows retain their required dependence only on `a,j`. -/
theorem proposition1_8_of_large_rank_finiteCorrection_bounds {σ : ℝ → ℝ → ℝ}
    (hModel : ∀ a>(-1:ℝ), IsModelSigma a (σ a))
    (hBound : ∀ a>(-1:ℝ), ∃ δ : ℕ → ℝ, (∀ j, δ j∈Ioo (0:ℝ) 1) ∧
      ∀ b>(-1:ℝ), ∀ j : ℕ, ∃ M : ℕ, ∃ K>(0:ℝ), ∀ N≥M, ∀ x∈Ioc (0:ℝ) (δ j),
        |iteratedDeriv j (finiteJacobiRHSigmaCorrection (σ a) N a b) x| ≤
          K*rho a (j+1) x/(N:ℝ)) : Proposition1_8 σ := by
  apply proposition1_8_of_finiteJacobiRHSigmaCorrection_bounds hModel
  intro a ha
  obtain ⟨δ,hδ,hB⟩ := hBound a ha
  refine ⟨1, by decide, δ, hδ, fun b hb j => ?_⟩
  obtain ⟨M,K,hK,hKB⟩ := hB b hb j
  apply extend_fixedJacobiCorrection_bound_to_ranks ha hb (hModel a ha) j (M := max M 1) (by decide : 0<1)
  refine ⟨K,hK,fun N hN x hx => ?_⟩
  have hNp : 0<N := lt_of_lt_of_le (by decide : 0<1) ((le_max_right M 1).trans hN)
  have hNr : 0<(N:ℝ) := Nat.cast_pos.mpr hNp
  have hρ := rho_nonneg a (j+1) hx.1.le
  have h := hKB N ((le_max_left M 1).trans hN) x hx
  have hbase : 0≤K*(rho a (j+1) x/(N:ℝ)) := by positivity
  change |iteratedDeriv j (finiteJacobiRHSigmaCorrection (σ a) N a b) x| ≤ _
  exact h.trans (by
    rw [mul_div_assoc]
    exact le_mul_of_one_le_right hbase (le_add_of_nonneg_right (by positivity)))

end PainleveOrthogonalSymplectic

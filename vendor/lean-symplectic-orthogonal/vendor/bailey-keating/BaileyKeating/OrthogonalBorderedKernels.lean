import BaileyKeating.OrthogonalAlternantKernels

/-! # Bordered cosine determinants before interval expansion -/

noncomputable section
namespace BaileyKeating.TypeD
open Matrix Finset
open TypeC (bordered bordered_last bordered_castSucc)
variable {K : Type*} [Field K] {m : ℕ}

def kernelMatrix (a : Fin (m+1) → ℕ) (z : Kˣ) (x : Fin m → Kˣ) : Matrix (Fin (m+1)) (Fin (m+1)) K :=
  bordered (fun i j => outerKernel (a i) z (x j)) (fun i => (z : K)+(z : K)^(1-2*(a i : ℤ)))

theorem kernelMatrix_det (a : Fin (m+1) → ℕ) (z : Kˣ) (x : Fin m → Kˣ) :
    (bordered (fun i j => powerSum (a i) (x j)) (fun i => powerSum (a i) z)).det =
      (∏ j, (TypeC.spectralCoordinate x j-TypeC.spectralCoordinate (fun _ : Fin 1 => z) 0)) *
        (∏ i, (z : K)^((a i : ℤ)-1)) * (kernelMatrix a z x).det := by
  let r (i : Fin (m+1)) : K := (z : K)^((a i : ℤ)-1)
  let c : Fin (m+1) → K := Fin.snoc (fun j => TypeC.spectralCoordinate x j-
    TypeC.spectralCoordinate (fun _ : Fin 1 => z) 0) 1
  let B : Matrix (Fin (m+1)) (Fin (m+1)) K := .of fun i j => r i*kernelMatrix a z x i j
  let C : Matrix (Fin (m+1)) (Fin (m+1)) K := .of fun i j => c j*B i j
  have hr (i : Fin (m+1)) : r i*((z : K)+(z : K)^(1-2*(a i : ℤ)))=powerSum (a i) z := by
    dsimp [r]
    rw [mul_add]
    have h1 : (z : K)^((a i : ℤ)-1)*(z : K)=(z : K)^(a i : ℤ) := by
      calc
        _ = (z : K)^((a i : ℤ)-1)*(z : K)^(1 : ℤ) := by rw [zpow_one]
        _ = _ := by rw [← zpow_add₀ (Units.ne_zero z),sub_add_cancel]
    rw [h1,← zpow_add₀ (Units.ne_zero z),show (a i : ℤ)-1+(1-2*(a i : ℤ))=-(a i : ℤ) by omega]
    simp only [powerSum,zpow_natCast,zpow_neg,inv_pow]
  have he : (bordered (fun i j => powerSum (a i) (x j)) (fun i => powerSum (a i) z)).det=C.det := by
    apply TypeC.det_eq_of_column_add_const (Fin.snoc (fun _ => (1 : K)) 0) (Fin.last m)
    · exact Fin.snoc_last _ _
    · intro i j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [bordered_last,C,B,c,of_apply,Fin.snoc_last,kernelMatrix,zero_mul,add_zero,one_mul]
        exact (hr i).symm
      · simp only [bordered_castSucc,C,B,c,of_apply,Fin.snoc_castSucc,kernelMatrix,
          bordered_last,Fin.snoc_last,one_mul]
        change powerSum (a i) (x j)=
          (TypeC.spectralCoordinate x j-TypeC.spectralCoordinate (fun _ : Fin 1 => z) 0)*
            (r i*outerKernel (a i) z (x j))+r i*((z : K)+(z : K)^(1-2*(a i : ℤ)))
        rw [hr]
        dsimp only [r,TypeC.spectralCoordinate]
        rw [outerKernel_normalized]
        ring
  rw [he,show C.det=(∏ j,c j)*B.det from Matrix.det_mul_row _ _,
    show B.det=(∏ i,r i)*(kernelMatrix a z x).det from Matrix.det_mul_column _ _]
  simp only [c,Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,mul_one]
  dsimp only [r]
  ring

omit [Field K] in
theorem updateCol_bordered (A : Fin (m+1) → Fin m → K) (u v : Fin (m+1) → K) :
    (bordered A u).updateCol (Fin.last m) v=bordered A v := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp only [Matrix.updateCol_self,bordered_last]
  · rw [Matrix.updateCol_ne (Fin.castSucc_ne_last j)]
    simp only [bordered_castSucc]

theorem bordered_last_add (A : Fin (m+1) → Fin m → K) (u v : Fin (m+1) → K) :
    (bordered A (u+v)).det=(bordered A u).det+(bordered A v).det := by
  have h := Matrix.det_updateCol_add (bordered A u) (Fin.last m) u v
  simpa only [updateCol_bordered] using h

theorem bordered_last_smul (A : Fin (m+1) → Fin m → K) (s : K) (u : Fin (m+1) → K) :
    (bordered A (s • u)).det=s*(bordered A u).det := by
  have h := Matrix.det_updateCol_smul (bordered A u) (Fin.last m) s u
  simpa only [updateCol_bordered] using h

theorem kernelMatrix_det_split (a : Fin (m+1) → ℕ) (z : Kˣ) (x : Fin m → Kˣ) :
    (kernelMatrix a z x).det=
      (2*(z : K))*(bordered (fun i j => outerKernel (a i) z (x j)) (fun _ => 1)).det-
        ((z : K)-(z : K)⁻¹)*(bordered (fun i j => outerKernel (a i) z (x j))
          (fun i => TypeC.geometricKernel (a i) z)).det := by
  have hv : (fun i : Fin (m+1) => (z : K)+(z : K)^(1-2*(a i : ℤ))) =
      (2*(z : K)) • (fun _ => (1 : K)) +
        (-((z : K)-(z : K)⁻¹)) • (fun i => TypeC.geometricKernel (a i) z) := by
    funext i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_one,neg_mul]
    rw [geometricKernel_boundary]
    ring
  unfold kernelMatrix
  rw [hv,bordered_last_add,bordered_last_smul,bordered_last_smul,neg_mul,sub_eq_add_neg]
  ring

end BaileyKeating.TypeD

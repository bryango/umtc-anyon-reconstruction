module

public import UMTC.SlideForm.Shear
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Integral change of basis for a handle slide

The rows refer to the original components and the columns to the
components after the slide. The change of charges and its inverse are
integral even when the two component sets have different names.
-/

@[expose] public section

noncomputable section

namespace UMTC.SlideForm

open scoped Classical

variable {A I J : Type} [Fintype I] [Fintype J]
    (a : A) (src : I ≃ Option A) (tgt : J ≃ Option A)

/-- The integral shear with rows and columns indexed by the two closures. -/
def slideMatrix : Matrix I J ℤ :=
  LinearMap.toMatrix' (change (R := ℤ) a src tgt).toLinearMap

/-- The inverse shear subtracts the charge of the sliding strand. -/
def slideMatrixInv : Matrix J I ℤ :=
  LinearMap.toMatrix' (change (R := ℤ) a src tgt).symm.toLinearMap

omit [Fintype I] in
theorem slideMatrix_mulVecLin :
    (slideMatrix a src tgt).mulVecLin = (change (R := ℤ) a src tgt).toLinearMap :=
  LinearMap.mulVecLin_toMatrix' _

omit [Fintype J] in
theorem slideMatrixInv_mulVecLin :
    (slideMatrixInv a src tgt).mulVecLin = (change (R := ℤ) a src tgt).symm.toLinearMap :=
  LinearMap.mulVecLin_toMatrix' _

theorem slideMatrix_mul_inv [DecidableEq I] :
    slideMatrix a src tgt * slideMatrixInv a src tgt = 1 := by
  apply Matrix.mulVecLin_injective
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, slideMatrix_mulVecLin,
    slideMatrixInv_mulVecLin, LinearEquiv.comp_symm]

theorem slideMatrix_inv_mul [DecidableEq J] :
    slideMatrixInv a src tgt * slideMatrix a src tgt = 1 := by
  apply Matrix.mulVecLin_injective
  rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_one, slideMatrix_mulVecLin,
    slideMatrixInv_mulVecLin, LinearEquiv.symm_comp]

omit [Fintype I] in
/-- The shear has the same coefficients after extending scalars. -/
theorem slideMatrix_map {R : Type} [CommRing R] :
    (slideMatrix a src tgt).map (Int.cast : ℤ → R) =
      LinearMap.toMatrix' (change (R := R) a src tgt).toLinearMap := by
  ext i j
  simp only [slideMatrix, Matrix.map_apply, LinearMap.toMatrix'_apply, LinearEquiv.coe_toLinearMap,
    change_apply, Function.comp_apply]
  cases src i <;> simp [shear_none, shear_some, Pi.single_apply]

omit [Fintype I] in
/-- Multiplication on real charges is exactly the linear substitution for the slide. -/
theorem slideMatrix_mulVec (x : J → ℝ) :
    ((slideMatrix a src tgt).map Int.cast).mulVec x = change a src tgt x := by
  rw [slideMatrix_map, LinearMap.toMatrix'_mulVec]
  rfl

end UMTC.SlideForm

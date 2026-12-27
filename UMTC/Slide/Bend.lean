module

public import UMTC.Slide.Basic

/-!
# Bending a splitting across a cap

The two rotations are the inverse and forward maps of the tensor adjunction.
Composition with a fixed cap and tensoring with a fixed strand are complex-linear.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Model

namespace UMTC.Slide

variable {C : UMTC.Category} {V J B : Obj C}

@[simp] theorem rotate_unrotate (h : dual V ⊗ J ⟶ B) :
    rotate (unrotate (V := V) h) = h := by
  let _ := dualPair V
  exact (tensorLeftHomEquiv J V (dual V) B).symm_apply_apply h

@[simp] theorem unrotate_rotate (v : J ⟶ V ⊗ B) :
    unrotate (V := V) (rotate v) = v := by
  let _ := dualPair V
  exact (tensorLeftHomEquiv J V (dual V) B).apply_symm_apply v

/-- Rotate the first output of a splitting, extended linearly over all splittings. -/
def rotate_linear : (J ⟶ V ⊗ B) →ₗ[ℂ] (dual V ⊗ J ⟶ B) where
  toFun := rotate
  map_add' v w := by
    rw [rotate, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp]
    rfl
  map_smul' z v := by
    rw [rotate, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp]
    rfl

@[simp] theorem rotate_linear_apply (v : J ⟶ V ⊗ B) :
    rotate_linear v = rotate v := rfl

end UMTC.Slide

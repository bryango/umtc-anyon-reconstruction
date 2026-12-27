module

public import UMTC.Ambient.Frame

/-!
# Resolutions of the identity in a frame

Orthogonality and completeness hold both for the tensor product of the realized
objects and for the realization of their tensor product.
-/

public section

open CategoryTheory MonoidalCategory MonoidalPreadditive TauCeti
open UMTC.Model

namespace UMTC.Ambient.Frame

universe u v

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [MonoidalCategory A] [DaggerCategory A]
  (R : Frame C A)

theorem image_resolution (X : Obj C) :
    (∑ x, dagger (R.F.map (incl X x)) ≫ R.F.map (incl X x)) = 𝟙 (R.F.obj X) := by
  simp only [← R.F.map_dagger, ← R.F.map_comp, ← R.F.map_sum, resolution, R.F.map_id]

theorem image_ext (X : Obj C) {Z : A} {f g : R.F.obj X ⟶ Z}
    (h : ∀ x, R.F.map (incl X x) ≫ f = R.F.map (incl X x) ≫ g) : f = g := by
  rw [← CategoryTheory.Category.id_comp f, ← CategoryTheory.Category.id_comp g,
    ← R.image_resolution X]
  simp only [Preadditive.sum_comp, CategoryTheory.Category.assoc, h]

theorem target_self (X Y : Obj C) (x : X.ι) (y : Y.ι) :
    R.target X Y x y ≫ dagger (R.target X Y x y) = 𝟙 _ := by
  rw [target, ← R.F.map_dagger, ← R.F.map_comp, dagger_tensorHom,
    tensorHom_comp_tensorHom, incl_self, incl_self, id_tensorHom_id, R.F.map_id]

theorem target_orthogonal {X Y : Obj C} {x x' : X.ι} {y y' : Y.ι}
    (h : x ≠ x' ∨ y ≠ y') :
    R.target X Y x y ≫ dagger (R.target X Y x' y') = 0 := by
  rw [target, target, ← R.F.map_dagger, ← R.F.map_comp, dagger_tensorHom,
    tensorHom_comp_tensorHom]
  rcases h with hx | hy
  · rw [incl_orthogonal hx, zero_tensor, R.F.map_zero]
  · rw [incl_orthogonal hy, tensor_zero, R.F.map_zero]

theorem target_resolution (X Y : Obj C) :
    (∑ x, ∑ y, dagger (R.target X Y x y) ≫ R.target X Y x y) = 𝟙 (R.F.obj (X ⊗ Y)) := by
  simp only [target, ← R.F.map_dagger, ← R.F.map_comp, ← R.F.map_sum, dagger_tensorHom,
    tensorHom_comp_tensorHom, ← tensor_sum, ← sum_tensor, resolution, id_tensorHom_id, R.F.map_id]

theorem target_ext (X Y : Obj C) {Z : A} {f g : R.F.obj (X ⊗ Y) ⟶ Z}
    (h : ∀ x y, R.target X Y x y ≫ f = R.target X Y x y ≫ g) : f = g := by
  rw [← CategoryTheory.Category.id_comp f, ← CategoryTheory.Category.id_comp g,
    ← R.target_resolution X Y]
  simp only [Preadditive.sum_comp, CategoryTheory.Category.assoc, h]

variable [DaggerMonoidalCategory A]

theorem source_self (X Y : Obj C) (x : X.ι) (y : Y.ι) :
    R.source X Y x y ≫ dagger (R.source X Y x y) = 𝟙 _ := by
  rw [source, dagger_tensorHom, tensorHom_comp_tensorHom, ← R.F.map_dagger,
    ← R.F.map_dagger, ← R.F.map_comp, ← R.F.map_comp, incl_self, incl_self,
    R.F.map_id, R.F.map_id, id_tensorHom_id]

variable [MonoidalPreadditive A]

theorem source_orthogonal {X Y : Obj C} {x x' : X.ι} {y y' : Y.ι}
    (h : x ≠ x' ∨ y ≠ y') :
    R.source X Y x y ≫ dagger (R.source X Y x' y') = 0 := by
  rw [source, source, dagger_tensorHom, tensorHom_comp_tensorHom, ← R.F.map_dagger,
    ← R.F.map_dagger, ← R.F.map_comp, ← R.F.map_comp]
  rcases h with hx | hy
  · rw [incl_orthogonal hx, R.F.map_zero, zero_tensor]
  · rw [incl_orthogonal hy, R.F.map_zero, tensor_zero]

theorem source_resolution (X Y : Obj C) :
    (∑ x, ∑ y, dagger (R.source X Y x y) ≫ R.source X Y x y) =
      𝟙 (R.F.obj X ⊗ R.F.obj Y) := by
  simp only [source, dagger_tensorHom, tensorHom_comp_tensorHom, ← tensor_sum,
    ← sum_tensor, R.image_resolution, id_tensorHom_id]

theorem source_ext (X Y : Obj C) {Z : A} {f g : R.F.obj X ⊗ R.F.obj Y ⟶ Z}
    (h : ∀ x y, R.source X Y x y ≫ f = R.source X Y x y ≫ g) : f = g := by
  rw [← CategoryTheory.Category.id_comp f, ← CategoryTheory.Category.id_comp g,
    ← R.source_resolution X Y]
  simp only [Preadditive.sum_comp, CategoryTheory.Category.assoc, h]

end UMTC.Ambient.Frame

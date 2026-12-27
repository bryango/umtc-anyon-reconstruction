module

public import UMTC.Ambient.Resolution

/-!
# Extensionality in the realized category

The projections onto the realized pair summands distinguish incoming maps.
For a triple tensor product, the inclusions of the three external summands
distinguish outgoing maps.
-/

public section

open CategoryTheory MonoidalCategory MonoidalPreadditive TauCeti
open UMTC.Model

namespace UMTC.Ambient.Frame

universe u v

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [MonoidalCategory A] [DaggerCategory A]
  (R : Frame C A)

theorem target_post_ext (X Y : Obj C) {Z : A} {f g : Z ⟶ R.F.obj (X ⊗ Y)}
    (h : ∀ x y, f ≫ dagger (R.target X Y x y) = g ≫ dagger (R.target X Y x y)) :
    f = g := by
  rw [← CategoryTheory.Category.comp_id f, ← CategoryTheory.Category.comp_id g,
    ← R.target_resolution X Y]
  simp only [Preadditive.comp_sum, ← CategoryTheory.Category.assoc, h]

variable [DaggerMonoidalCategory A] [MonoidalPreadditive A]

theorem triple_resolution (X Y Z : Obj C) :
    (∑ x, ∑ y, ∑ z,
      dagger (R.source X Y x y ⊗ₘ R.F.map (incl Z z)) ≫
        (R.source X Y x y ⊗ₘ R.F.map (incl Z z))) =
      𝟙 ((R.F.obj X ⊗ R.F.obj Y) ⊗ R.F.obj Z) := by
  simp only [dagger_tensorHom, tensorHom_comp_tensorHom, ← tensor_sum,
    ← sum_tensor, R.image_resolution, R.source_resolution, id_tensorHom_id]

theorem triple_ext (X Y Z : Obj C) {W : A}
    {f g : (R.F.obj X ⊗ R.F.obj Y) ⊗ R.F.obj Z ⟶ W}
    (h : ∀ x y z, (R.source X Y x y ⊗ₘ R.F.map (incl Z z)) ≫ f =
      (R.source X Y x y ⊗ₘ R.F.map (incl Z z)) ≫ g) : f = g := by
  rw [← CategoryTheory.Category.id_comp f, ← CategoryTheory.Category.id_comp g,
    ← R.triple_resolution X Y Z]
  simp only [Preadditive.sum_comp, CategoryTheory.Category.assoc, h]

end UMTC.Ambient.Frame

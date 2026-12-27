module

public import TauCeti.CategoryTheory.Dagger.Monoidal
public import TauCeti.CategoryTheory.Dagger.Functor

/-!
# Unitary structure on an inverse functor

The counit identifies each arrow in the target with the image of the
corresponding arrow of the inverse functor. If these identifications
are unitary, taking the dagger commutes with the inverse functor.
The same argument applies to the monoidal comparison maps.
-/

public section

open CategoryTheory TauCeti
open CategoryTheory.Functor CategoryTheory.Functor.Monoidal
open scoped MonoidalCategory

namespace UMTC.Ambient

universe u₁ v₁ u₂ v₂

variable {A : Type u₁} {B : Type u₂}
  [CategoryTheory.Category.{v₁} A] [CategoryTheory.Category.{v₂} B]
  [DaggerCategory A] [DaggerCategory B]

theorem inverse_preservesDagger (e : A ≌ B) [e.functor.PreservesDagger]
    (h : ∀ Y, IsUnitary (e.counit.app Y)) : e.inverse.PreservesDagger := by
  have express {X Y : B} (f : X ⟶ Y) :
      e.functor.map (e.inverse.map f) = e.counit.app X ≫ f ≫ dagger (e.counit.app Y) := by
    have hn : e.functor.map (e.inverse.map f) ≫ e.counit.app Y = e.counit.app X ≫ f :=
      e.counit.naturality f
    rw [← Category.assoc, ← hn, Category.assoc, (h Y).hom_dagger_id]
    exact (Category.comp_id _).symm
  constructor
  intro X Y f
  apply e.functor.map_injective
  rw [e.functor.map_dagger, express, express, dagger_comp, dagger_comp, dagger_dagger, Category.assoc]

private theorem cancel_unitary {X Y Z : B} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsUnitary g) (k : IsUnitary (f ≫ g)) : IsUnitary f := by
  simpa only [Category.assoc, h.hom_dagger_id, Category.comp_id] using k.comp h.dagger

variable [MonoidalCategory A] [MonoidalCategory B] [DaggerMonoidalCategory B]

theorem inverse_unitary (e : A ≌ B) [e.functor.Monoidal] [e.inverse.Monoidal]
    [e.IsMonoidal] [e.functor.PreservesDagger] [e.functor.IsUnitaryMonoidal]
    (h : ∀ Y, IsUnitary (e.counit.app Y)) : e.inverse.IsUnitaryMonoidal := by
  constructor
  · apply (e.functor.isUnitary_map_iff _).mp
    apply cancel_unitary (h (𝟙_ B))
    rw [e.functor_map_ε_inverse_comp_counit_app, ← dagger_ε]
    exact (isUnitary_ε e.functor).dagger
  · intro X Y
    apply (e.functor.isUnitary_map_iff _).mp
    apply cancel_unitary (h (X ⊗ Y))
    rw [e.functor_map_μ_inverse_comp_counit_app_tensor, ← dagger_μ]
    exact (isUnitary_μ e.functor _ _).dagger.comp ((h X).tensorHom (h Y))

end UMTC.Ambient

module

public import UMTC.Ambient.Unitary
import UMTC.Ambient.Ext

/-!
# Naturality of the tensorator

Between simple objects, naturality follows from linearity and Schur's lemma.
For general objects we compress the two sides to pairs of simple summands.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Ambient.Frame

universe u v

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [MonoidalCategory A] [DaggerCategory A]
  [MonoidalPreadditive A] [MonoidalLinear ℂ A] (R : Frame C A)

/-- A linear functor acts on every map between simples as on its scalar coefficient. -/
theorem μ_natural {a b a' b' : C.Label} (f : simple C a ⟶ simple C a')
    (g : simple C b ⟶ simple C b') :
    (R.F.map f ⊗ₘ R.F.map g) ≫ R.μ a' b' = R.μ a b ≫ R.F.map (f ⊗ₘ g) := by
  by_cases ha : a = a'
  · subst a'
    by_cases hb : b = b'
    · subst b'
      rw [simple_scalar f, simple_scalar g]
      simp [tensorHom_def, Linear.smul_comp, Linear.comp_smul]
      erw [R.F.map_id, Category.comp_id]
    · rw [simple_zero hb g]
      simp
  · rw [simple_zero ha f]
    simp

variable [DaggerMonoidalCategory A]

/-- Naturality on arbitrary finite direct sums of simple objects. -/
@[reassoc] theorem J_natural {X Y X' Y' : Obj C} (f : X ⟶ X') (g : Y ⟶ Y') :
    (R.F.map f ⊗ₘ R.F.map g) ≫ R.J X' Y' = R.J X Y ≫ R.F.map (f ⊗ₘ g) := by
  apply R.source_ext X Y
  intro x y
  rw [R.source_J_assoc]
  apply R.target_post_ext X' Y'
  intro x' y'
  rw [Category.assoc, Category.assoc, R.J_dagger_target]
  have h := R.μ_natural (incl X x ≫ f ≫ dagger (incl X' x'))
    (incl Y y ≫ g ≫ dagger (incl Y' y'))
  simpa only [source, target, ← Functor.map_dagger, dagger_tensorHom,
    ← Functor.map_comp, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom_assoc,
    Category.assoc] using h

end UMTC.Ambient.Frame

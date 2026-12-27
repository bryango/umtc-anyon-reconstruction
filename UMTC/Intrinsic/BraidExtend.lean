module

public import UMTC.Intrinsic.BraidLast

/-!
# Transport of operators on the strands of a braid

An intertwining comparison extends to another tensor factor.
A unitary comparison also intertwines the adjoint operators.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open CategoryTheory.Functor.LaxMonoidal

namespace UMTC.Ambient.RibbonEquivalence

universe u₁ v₁ u₂ v₂

variable {A : Type u₁} {B : Type u₂}
    [CategoryTheory.Category.{v₁} A] [CategoryTheory.Category.{v₂} B]
    [Preadditive A] [Preadditive B] [Linear ℂ A] [Linear ℂ B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory A] [BraidedCategory B]
    [DaggerCategory A] [DaggerCategory B] [DaggerMonoidalCategory A] [DaggerMonoidalCategory B]
    [BalancedCategory A] [BalancedCategory B]
    (E : RibbonEquivalence A B) {X : A} {Z : B} {u : Z ⟶ E.F.obj X}

theorem extend_unitary (hu : IsUnitary u) (Y : A) : IsUnitary (E.extend u Y) :=
  (hu.whiskerRight (E.F.obj Y)).comp (E.F.isUnitary_μ X Y)

theorem extend_intertwine {f : X ⟶ X} {g : Z ⟶ Z}
    (h : g ≫ u = u ≫ E.F.map f) {Y : A} (t : Y ⟶ Y) :
    (g ⊗ₘ E.F.map t) ≫ E.extend u Y = E.extend u Y ≫ E.F.map (f ⊗ₘ t) := by
  rw [extend, tensorHom_comp_whiskerRight_assoc, h, CategoryTheory.Category.assoc,
    ← μ_natural, whiskerRight_comp_tensorHom_assoc]

theorem dagger_intertwine {f : X ⟶ X} {g : Z ⟶ Z}
    (hu : IsUnitary u) (h : g ≫ u = u ≫ E.F.map f) :
    dagger g ≫ u = u ≫ E.F.map (dagger f) := by
  have hd := congrArg dagger h
  rw [dagger_comp, dagger_comp] at hd
  rw [E.F.map_dagger, ← hu.hom_dagger_id_assoc (dagger g ≫ u),
    ← CategoryTheory.Category.assoc (dagger u), hd, CategoryTheory.Category.assoc,
    hu.dagger_hom_id, CategoryTheory.Category.comp_id]

end UMTC.Ambient.RibbonEquivalence

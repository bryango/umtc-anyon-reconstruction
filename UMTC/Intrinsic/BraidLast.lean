module

public import UMTC.Ambient.Equivalence

/-!
# A crossing on the last two strands

An arbitrary comparison on the initial strands extends by the tensorator.
The last crossing commutes with this extension by naturality of the associator
and the braided functor axioms.
-/

@[expose] public section

noncomputable section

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
    (E : RibbonEquivalence A B) {X : A} {Z : B} (u : Z ⟶ E.F.obj X) (Y : A)

/-- Extend the comparison by one strand on the right. -/
def extend : Z ⊗ E.F.obj Y ⟶ E.F.obj (X ⊗ Y) :=
  u ▷ E.F.obj Y ≫ μ E.F X Y

/-- Cross the final pair before or after applying the comparison. -/
theorem extend_crossing :
    ((α_ Z (E.F.obj Y) (E.F.obj Y)).hom ≫
      Z ◁ (β_ (E.F.obj Y) (E.F.obj Y)).hom ≫ (α_ Z (E.F.obj Y) (E.F.obj Y)).inv) ≫
      E.extend (E.extend u Y) Y =
    E.extend (E.extend u Y) Y ≫ E.F.map
      ((α_ X Y Y).hom ≫ X ◁ (β_ Y Y).hom ≫ (α_ X Y Y).inv) := by
  simp only [extend, Functor.map_comp, comp_whiskerRight, CategoryTheory.Category.assoc]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc,
    ← associator_naturality_left_assoc, ← associativity_inv, associativity_assoc,
    ← whiskerLeft_comp_assoc, ← Functor.LaxBraided.braided,
    whiskerLeft_comp_assoc, μ_natural_right_assoc]

end UMTC.Ambient.RibbonEquivalence

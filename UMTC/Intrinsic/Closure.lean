module

public import UMTC.Ambient.Equivalence
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

/-!
# Closing the right tensor factor in a ribbon category

The opening morphism uses the chosen right dual.
The closing cap is expressed by evaluation, braiding and a positive twist.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti Functor.LaxMonoidal

namespace UMTC.Closure

universe u₁ u₂ v₁ v₂

variable {A : Type u₁} [CategoryTheory.Category.{v₁} A] [MonoidalCategory A] [RigidCategory A]
  {B : Type u₂} [CategoryTheory.Category.{v₂} B] [MonoidalCategory B] [RigidCategory B]

def openLeg (X Y : A) : X ⟶ (X ⊗ Y) ⊗ (Yᘁ) :=
  (ρ_ X).inv ≫ X ◁ (η_ Y (Yᘁ)) ≫ (α_ X Y (Yᘁ)).inv

/-- Identify the tensor factors and the chosen dual after applying the functor. -/
def frame (F : A ⥤ B) [F.Monoidal] (X Y : A) :
    (F.obj X ⊗ F.obj Y) ⊗ ((F.obj Y)ᘁ) ⟶ F.obj ((X ⊗ Y) ⊗ (Yᘁ)) :=
  (F.obj X ⊗ F.obj Y) ◁ (F.mapRightDualIso Y).inv ≫
    (μ F X Y) ▷ F.obj (Yᘁ) ≫ μ F (X ⊗ Y) (Yᘁ)

variable [BraidedCategory A] [BalancedCategory A]

def closeLeg (X Y : A) : (X ⊗ Y) ⊗ (Yᘁ) ⟶ X :=
  (α_ X Y (Yᘁ)).hom ≫ X ◁
    (BalancedCategory.twist.hom.app Y ▷ (Yᘁ) ≫ (β_ Y (Yᘁ)).hom ≫ ε_ Y (Yᘁ)) ≫ (ρ_ X).hom

/-- Ribbon partial trace on the last strand. -/
def partialTrace (X Y : A) (f : X ⊗ Y ⟶ X ⊗ Y) : X ⟶ X :=
  openLeg X Y ≫ f ▷ (Yᘁ) ≫ closeLeg X Y

end UMTC.Closure

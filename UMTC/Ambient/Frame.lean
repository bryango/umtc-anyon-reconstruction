module

public import UMTC.Ambient.Equivalence
public import UMTC.Model.Linear
public import UMTC.Model.Summands
public import UMTC.Model.Ribbon

/-!
# Orthonormal coordinates in a semisimple category

A frame chooses the additive realization of the simple objects and their sums,
the unit isomorphism, and a basis of splittings for each pair of simples.
Only the additive equivalence is given at this stage.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Ambient

universe u v

structure Frame (C : UMTC.Category) (A : Type u)
    [CategoryTheory.Category.{v} A] [Preadditive A] [Linear ℂ A]
    [MonoidalCategory A] [DaggerCategory A] where
  F : Obj C ⥤ A
  [equiv : F.IsEquivalence]
  [additive : F.Additive]
  [linear : F.Linear ℂ]
  [preservesDagger : F.PreservesDagger]
  onto : ∀ Y, ∃ X, ∃ i : F.obj X ≅ Y, IsUnitary i.hom
  ε : 𝟙_ A ⟶ F.obj (unitObj C)
  ε_unitary : IsUnitary ε
  μ : ∀ a b : C.Label, F.obj (simple C a) ⊗ F.obj (simple C b) ⟶
    F.obj (tensor (simple C a) (simple C b))
  μ_unitary : ∀ a b, IsUnitary (μ a b)

attribute [instance] Frame.equiv Frame.additive Frame.linear Frame.preservesDagger

namespace Frame

variable {C : UMTC.Category} {A : Type u} [CategoryTheory.Category.{v} A]
  [Preadditive A] [Linear ℂ A] [MonoidalCategory A] [DaggerCategory A]
  (R : Frame C A)

/-- Inclusion of a pair of external summands into the product in A. -/
def source (X Y : Obj C) (x : X.ι) (y : Y.ι) :=
  R.F.map (incl X x) ⊗ₘ R.F.map (incl Y y)

/-- Inclusion of the same pair into the realized tensor decomposition. -/
def target (X Y : Obj C) (x : X.ι) (y : Y.ι) :=
  R.F.map (incl X x ⊗ₘ incl Y y)

/-- The extension of the simple fusion bases by orthogonal sums. -/
def J (X Y : Obj C) : R.F.obj X ⊗ R.F.obj Y ⟶ R.F.obj (tensor X Y) :=
  ∑ x, ∑ y, dagger (R.source X Y x y) ≫ R.μ (X.grade x) (Y.grade y) ≫ R.target X Y x y

variable [BraidedCategory A] [BalancedCategory A]

/-- F, R, unit and twist coordinates, tested only on simple labels. -/
structure Laws : Prop where
  assoc : ∀ a b c : C.Label,
    let X := simple C a
    let Y := simple C b
    let Z := simple C c
    R.μ a b ▷ R.F.obj Z ≫ R.J (X ⊗ Y) Z ≫ R.F.map (α_ X Y Z).hom =
      (α_ (R.F.obj X) (R.F.obj Y) (R.F.obj Z)).hom ≫
        R.F.obj X ◁ R.μ b c ≫ R.J X (Y ⊗ Z)
  braid : ∀ a b : C.Label,
    R.μ a b ≫ R.F.map (β_ (simple C a) (simple C b)).hom =
      (β_ (R.F.obj (simple C a)) (R.F.obj (simple C b))).hom ≫ R.μ b a
  left : ∀ a : C.Label,
    R.ε ▷ R.F.obj (simple C a) ≫ R.μ C.unit a ≫ R.F.map (λ_ (simple C a)).hom =
      (λ_ (R.F.obj (simple C a))).hom
  right : ∀ a : C.Label,
    R.F.obj (simple C a) ◁ R.ε ≫ R.μ a C.unit ≫ R.F.map (ρ_ (simple C a)).hom =
      (ρ_ (R.F.obj (simple C a))).hom
  twist : ∀ a : C.Label,
    R.F.map (twistMap (simple C a)) = BalancedCategory.twist.hom.app (R.F.obj (simple C a))

end Frame

end UMTC.Ambient

module

public import TauCeti.CategoryTheory.Monoidal.Braided.Ribbon
public import TauCeti.CategoryTheory.Dagger.Monoidal
public import TauCeti.CategoryTheory.Dagger.Functor
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Basic.Complex.BigOperators

/-!
# Unitary ribbon equivalence of arbitrary linear ribbon categories

Only the balanced braided structure is required to state twist preservation.
An equivalence of rigid categories already preserves duals.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

namespace UMTC.Ambient

universe u₁ v₁ u₂ v₂

/-- A strong braided equivalence with unitary structural maps, preserving
the dagger and the specified twists. -/
structure RibbonEquivalence (A : Type u₁) (B : Type u₂)
    [CategoryTheory.Category.{v₁} A] [CategoryTheory.Category.{v₂} B]
    [Preadditive A] [Preadditive B] [Linear ℂ A] [Linear ℂ B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory A] [BraidedCategory B]
    [DaggerCategory A] [DaggerCategory B] [DaggerMonoidalCategory A] [DaggerMonoidalCategory B]
    [BalancedCategory A] [BalancedCategory B] where
  F : A ⥤ B
  [equiv : F.IsEquivalence]
  [additive : F.Additive]
  [linear : F.Linear ℂ]
  [preservesDagger : F.PreservesDagger]
  [braided : F.Braided]
  [unitary : F.IsUnitaryMonoidal]
  twist : ∀ X, F.map (BalancedCategory.twist.hom.app X) =
    BalancedCategory.twist.hom.app (F.obj X)

attribute [instance] RibbonEquivalence.equiv RibbonEquivalence.additive
  RibbonEquivalence.linear RibbonEquivalence.preservesDagger
  RibbonEquivalence.braided RibbonEquivalence.unitary

end UMTC.Ambient

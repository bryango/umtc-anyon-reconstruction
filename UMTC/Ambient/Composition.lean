module

public import UMTC.Ambient.Equivalence

/-!
# Composition of unitary ribbon equivalences
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti

namespace UMTC.Ambient.RibbonEquivalence

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {A : Type u₁} {B : Type u₂} {D : Type u₃}
  [CategoryTheory.Category.{v₁} A] [CategoryTheory.Category.{v₂} B] [CategoryTheory.Category.{v₃} D]
  [Preadditive A] [Preadditive B] [Preadditive D]
  [Linear ℂ A] [Linear ℂ B] [Linear ℂ D]
  [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory D]
  [BraidedCategory A] [BraidedCategory B] [BraidedCategory D]
  [DaggerCategory A] [DaggerCategory B] [DaggerCategory D]
  [DaggerMonoidalCategory A] [DaggerMonoidalCategory B] [DaggerMonoidalCategory D]
  [BalancedCategory A] [BalancedCategory B] [BalancedCategory D]

/-- Apply the two equivalences in succession. -/
def comp (E : RibbonEquivalence A B) (F : RibbonEquivalence B D) : RibbonEquivalence A D where
  F := E.F ⋙ F.F
  twist X := (congrArg F.F.map (E.twist X)).trans (F.twist (E.F.obj X))

end UMTC.Ambient.RibbonEquivalence

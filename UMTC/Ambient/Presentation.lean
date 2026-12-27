module

public import UMTC.Ambient.SumsEquivalence
public import UMTC.Ambient.SumsLinear
public import UMTC.Ambient.Frame

/-!
# Fusion bases in a unitary modular tensor category

A presentation records orthogonal decompositions into simple objects and
unitary choices of fusion bases. Its coordinates are the associativity,
braiding, unit and twist diagrams on these simple objects.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC

universe u v

namespace Ambient

/-- The unit and the decomposition of each product of two simples. -/
structure Bases (C : UMTC.Category) (A : Type u)
    [CategoryTheory.Category.{v} A] [Preadditive A] [Linear ℂ A]
    [MonoidalCategory A] [DaggerCategory A] extends Sums C A where
  ε : 𝟙_ A ⟶ T (unitObj C)
  ε_unitary : IsUnitary ε
  μ : ∀ a b : C.Label, T (simple C a) ⊗ T (simple C b) ⟶
    T (tensor (simple C a) (simple C b))
  μ_unitary : ∀ a b, IsUnitary (μ a b)

/-- Schur's lemma and the resolutions of the identity give the additive functor. -/
def Bases.frame {C : UMTC.Category} {A : Type u}
    [CategoryTheory.Category.{v} A] [Preadditive A] [Linear ℂ A] [MonoidalCategory A]
    [DaggerCategory A] [DaggerPreadditive A] [DaggerLinear ℂ A] (P : Bases C A) : Frame C A where
  F := P.toSums.functor
  onto := P.onto
  ε := P.ε
  ε_unitary := P.ε_unitary
  μ := P.μ
  μ_unitary := P.μ_unitary

end Ambient

/-- A unitary modular tensor category equipped with orthonormal fusion coordinates.
The carrier and morphisms may live in arbitrary universes. -/
structure PresentedCategory where
  Carrier : Type u
  [category : CategoryTheory.Category.{v} Carrier]
  [preadditive : Preadditive Carrier]
  [linear : Linear ℂ Carrier]
  [monoidal : MonoidalCategory Carrier]
  [monoidalPreadditive : MonoidalPreadditive Carrier]
  [monoidalLinear : MonoidalLinear ℂ Carrier]
  [daggerCategory : DaggerCategory Carrier]
  [daggerPreadditive : DaggerPreadditive Carrier]
  [daggerLinear : DaggerLinear ℂ Carrier]
  [daggerMonoidal : DaggerMonoidalCategory Carrier]
  [braided : BraidedCategory Carrier]
  [rigid : RigidCategory Carrier]
  [balanced : BalancedCategory Carrier]
  [ribbon : RibbonCategory Carrier]
  system : UMTC.Category
  bases : Ambient.Bases system Carrier
  laws : bases.frame.Laws

attribute [instance] PresentedCategory.category PresentedCategory.preadditive
  PresentedCategory.linear PresentedCategory.monoidal PresentedCategory.monoidalPreadditive
  PresentedCategory.monoidalLinear PresentedCategory.daggerCategory PresentedCategory.daggerPreadditive
  PresentedCategory.daggerLinear PresentedCategory.daggerMonoidal PresentedCategory.braided
  PresentedCategory.rigid PresentedCategory.balanced PresentedCategory.ribbon

end UMTC

module

public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic
public import TauCeti.CategoryTheory.Dagger.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.Basic.Complex.BigOperators

/-!
# A semisimple unitary ribbon category in orthogonal sums

The list of simples is finite. We choose a realization of each orthogonal
sum and a unitary identification of the tensor unit with a simple label.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation

universe u v

/-- A linear dagger ribbon category with finite orthogonal decompositions. -/
structure Semisimple where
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
  braid_unitary : ∀ X Y : Carrier, IsUnitary (β_ X Y).hom
  twist_unitary : ∀ X : Carrier, IsUnitary (BalancedCategory.twist.hom.app X)
  Label : Type
  [labels : Fintype Label]
  unit : Label
  T : ∀ (ι : Type) [Fintype ι], (ι → Label) → Carrier

attribute [instance] Semisimple.category Semisimple.preadditive Semisimple.linear Semisimple.monoidal
  Semisimple.monoidalPreadditive Semisimple.monoidalLinear Semisimple.daggerCategory
  Semisimple.daggerPreadditive Semisimple.daggerLinear Semisimple.daggerMonoidal
  Semisimple.braided Semisimple.rigid Semisimple.balanced Semisimple.ribbon
  Semisimple.labels

namespace Semisimple

variable (A : Semisimple)

abbrev S (a : A.Label) := A.T Unit (fun _ => a)

/-- The chosen direct sums are mutually orthogonal and exhaust the category. -/
structure Sums where
  schur : ∀ a (f : A.S a ⟶ A.S a), ∃! z : ℂ, f = z • 𝟙 _
  disjoint : ∀ {a b}, a ≠ b → ∀ f : A.S a ⟶ A.S b, f = 0
  incl : ∀ {ι : Type} [Fintype ι] (x : ι → A.Label) (i : ι), A.S (x i) ⟶ A.T ι x
  isometry : ∀ {ι : Type} [Fintype ι] (x : ι → A.Label) i, incl x i ≫ dagger (incl x i) = 𝟙 _
  orthogonal : ∀ {ι : Type} [Fintype ι] {x : ι → A.Label} {i j}, i ≠ j →
    incl x i ≫ dagger (incl x j) = 0
  resolution : ∀ {ι : Type} [Fintype ι] (x : ι → A.Label), ∑ i, dagger (incl x i) ≫ incl x i = 𝟙 _
  singleton : ∀ a, incl (fun _ : Unit => a) () = 𝟙 _
  onto : ∀ Y, ∃ (ι : Type) (_ : Fintype ι) (x : ι → A.Label), ∃ i : A.T ι x ≅ Y, IsUnitary i.hom
  ε : 𝟙_ A.Carrier ⟶ A.S A.unit
  ε_unitary : IsUnitary ε

end Semisimple

end UMTC.Foundation

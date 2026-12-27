module

public import UMTC.Foundation.Basic

/-!
# Unitary modular categories with chosen simple decompositions

Finite semisimplicity is given by an exhaustive list of pairwise disjoint
simple objects and orthogonal direct sums. The trivalent splittings are
orthonormal decompositions of the tensor products of pairs of simples.
No change-of-basis matrices are part of the specification.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation

universe u v

/-- A linear dagger ribbon category with finite orthogonal decompositions. -/
structure Raw where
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
  Index : Type
  [labels : Fintype Label]
  [indices : Fintype Index]
  unit : Label
  ch : Index → Channel Label
  T : ∀ (ι : Type) [Fintype ι], (ι → Label) → Carrier

attribute [instance] Raw.category Raw.preadditive Raw.linear Raw.monoidal
  Raw.monoidalPreadditive Raw.monoidalLinear Raw.daggerCategory
  Raw.daggerPreadditive Raw.daggerLinear Raw.daggerMonoidal
  Raw.braided Raw.rigid Raw.balanced Raw.ribbon
  Raw.labels Raw.indices

namespace Raw

variable (A : Raw)

abbrev S (a : A.Label) := A.T Unit (fun _ => a)
abbrev G := A.T A.Label id
abbrev a (i : A.Index) := (A.ch i).1
abbrev b (i : A.Index) := (A.ch i).2.1
abbrev c (i : A.Index) := (A.ch i).2.2

/-- Orthonormal sums, fusion splittings and the unit morphism.
For a fixed pair of inputs invalid indices give zero splittings. -/
structure Basis where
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
  v : ∀ a b c : A.Label, A.Index → (A.S c ⟶ A.S a ⊗ A.S b)
  support : ∀ {a b c i}, v a b c i ≠ 0 → A.ch i = (a,b,c)
  vv : ∀ a b c i j, v a b c i ≫ dagger (v a b c j) =
    (if A.ch i = (a,b,c) then Tensor.delta i j else 0) • 𝟙 _
  full : ∀ a b, (∑ i, dagger (v a b (A.c i) i) ≫ v a b (A.c i) i) = 𝟙 _
  left : A.Label → A.Index
  right : A.Label → A.Index
  left_ch : ∀ a, A.ch (left a) = (A.unit, a, a)
  right_ch : ∀ a, A.ch (right a) = (a, A.unit, a)
  left_v : ∀ a, v A.unit a a (left a) = (λ_ (A.S a)).inv ≫ ε ▷ A.S a
  right_v : ∀ a, v a A.unit a (right a) = (ρ_ (A.S a)).inv ≫ A.S a ◁ ε

namespace Basis

variable {A : Raw} (B : A.Basis)

abbrev j (a : A.Label) : A.S a ⟶ A.G := B.incl id a

def P (a : A.Label) : A.G ⟶ A.G := dagger (B.j a) ≫ B.j a

def V (i : A.Index) : A.G ⟶ A.G ⊗ A.G :=
  dagger (B.j (A.c i)) ≫ B.v (A.a i) (A.b i) (A.c i) i ≫ (B.j (A.a i) ⊗ₘ B.j (A.b i))

def fusion : Fusion where
  Carrier := A.Carrier
  Label := A.Label
  Index := A.Index
  nonempty := ⟨B.left A.unit⟩
  unit := A.unit
  ch := A.ch
  G := A.G
  P := B.P
  V := B.V

def u : 𝟙_ A.Carrier ⟶ A.G := B.ε ≫ B.j A.unit

end Basis

end Raw

end UMTC.Foundation

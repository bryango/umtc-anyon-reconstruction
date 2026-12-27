module

public import UMTC.Ambient.Presentation
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic

/-!
# The generator and its fusion vertices

Let G be the sum of the simple representatives. A trivalent splitting
between simple objects extends by zero to a morphism from G to G ⊗ G.
The external projections record the three incident labels of every splitting.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation

universe u v

structure Fusion where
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
  Label : Type
  Index : Type
  [labels : Fintype Label]
  [indices : Fintype Index]
  [nonempty : Nonempty Index]
  unit : Label
  ch : Index → Channel Label
  G : Carrier
  P : Label → (G ⟶ G)
  V : Index → (G ⟶ G ⊗ G)

attribute [instance] Fusion.category Fusion.preadditive Fusion.linear Fusion.monoidal
  Fusion.monoidalPreadditive Fusion.monoidalLinear Fusion.daggerCategory
  Fusion.daggerPreadditive Fusion.daggerLinear Fusion.daggerMonoidal
  Fusion.braided Fusion.rigid Fusion.balanced Fusion.ribbon
  Fusion.labels Fusion.indices Fusion.nonempty

namespace Fusion

variable (C : Fusion)

abbrev a (i : C.Index) := (C.ch i).1
abbrev b (i : C.Index) := (C.ch i).2.1
abbrev c (i : C.Index) := (C.ch i).2.2

def L (i j : C.Index) : C.G ⟶ (C.G ⊗ C.G) ⊗ C.G := C.V j ≫ C.V i ▷ C.G
def R (i j : C.Index) : C.G ⟶ C.G ⊗ (C.G ⊗ C.G) := C.V j ≫ C.G ◁ C.V i

structure Orthogonal : Prop where
  P_ne : ∀ a, C.P a ≠ 0
  P_dagger : ∀ a, dagger (C.P a) = C.P a
  PP : ∀ a b, C.P a ≫ C.P b = Tensor.delta a b • C.P a
  sumP : (∑ a, C.P a) = 𝟙 _
  schur : ∀ a b (f : C.G ⟶ C.G), ∃ z : ℂ,
    C.P a ≫ f ≫ C.P b = z • C.P a ∧ (z ≠ 0 → a = b)
  VV : ∀ i j, C.V i ≫ dagger (C.V j) = Tensor.delta i j • C.P (C.c i)
  sumV : (∑ i, dagger (C.V i) ≫ C.V i) = 𝟙 _
  VP₁ : ∀ i a, C.V i ≫ C.P a ▷ C.G = Tensor.delta (C.a i) a • C.V i
  VP₂ : ∀ i a, C.V i ≫ C.G ◁ C.P a = Tensor.delta (C.b i) a • C.V i
  PV : ∀ a i, C.P a ≫ C.V i = Tensor.delta a (C.c i) • C.V i
  unitary_braid : IsUnitary (β_ C.G C.G).hom

abbrev FM := C.Index → C.Index → C.Index → C.Index → ℂ
abbrev RM := C.Index → C.Index → ℂ

def FEntries (f : C.FM) : Prop :=
  ∀ i j k l, C.L i j ≫ (α_ C.G C.G C.G).hom ≫ dagger (C.R k l) = f i j k l • C.P (C.c j)

def REntries (r : C.RM) : Prop :=
  ∀ i j, C.V i ≫ (β_ C.G C.G).hom ≫ dagger (C.V j) = r i j • C.P (C.c i)

def FSupports (f : C.FM) : Prop :=
  ∀ {i j k l}, f i j k l ≠ 0 → C.c i = C.a j ∧ C.c k = C.b l ∧
    C.a i = C.a l ∧ C.b i = C.a k ∧ C.b j = C.b k ∧ C.c j = C.c l

def RSupports (r : C.RM) : Prop :=
  ∀ {i j}, r i j ≠ 0 → C.a i = C.b j ∧ C.b i = C.a j ∧ C.c i = C.c j

def FExpands (f : C.FM) : Prop :=
  ∀ i j, C.L i j ≫ (α_ C.G C.G C.G).hom = ∑ k, ∑ l, f i j k l • C.R k l

def RExpands (r : C.RM) : Prop :=
  ∀ i, C.V i ≫ (β_ C.G C.G).hom = ∑ j, r i j • C.V j

def RInvExpands (r : C.RM) : Prop :=
  ∀ i, C.V i ≫ (β_ C.G C.G).inv = ∑ j, star (r j i) • C.V j

end Fusion

end UMTC.Foundation

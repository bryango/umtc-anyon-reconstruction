module

public import UMTC.Circuit.Basic
public import UMTC.Braid.Comb

/-!
# The Kirby sum of a parenthesized braid

Close the braid with one color per cycle of its strand permutation.
The local meridians have already been summed in the evaluation of the gates.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Classical

namespace UMTC.Circuit

variable {A : Type}

namespace Tree

abbrev full (C : UMTC.Category) (X : Tree A) :=
  X.obj (fun _ => Model.generator C)

def color (C : UMTC.Category) :
    (X : Tree A) → (X.Port → C.Label) → (X.full C ⟶ X.full C)
  | .empty, _ => 𝟙 _
  | .leaf _, x => Model.central (Model.generator C) (fun a => Tensor.delta a (x ()))
  | .pair X Y, x => color C X (x ∘ Sum.inl) ⊗ₘ color C Y (x ∘ Sum.inr)

end Tree

namespace Gate

variable {X : Tree A} (g : Gate X X)

abbrev Cycle := Quotient (Equiv.Perm.SameCycle.setoid g.perm)

instance : Fintype g.Cycle := Fintype.ofFinite _

def cycle (p : X.Port) : g.Cycle := Quotient.mk _ p

def raw (C : UMTC.Category) : ℂ :=
  ∑ x : g.Cycle → C.Label, (∏ k, C.d (x k) / C.D) *
    Model.qtrace (X.color C (x ∘ g.cycle) ≫ g.eval (fun _ => Model.generator C))

end Gate

end UMTC.Circuit

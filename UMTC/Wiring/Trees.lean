module

public import UMTC.Wiring.Flat
public import UMTC.Circuit.State
public import UMTC.Surgery.Network

/-!
# Trees of ordered cables

An outer tree records a parenthesization of a tensor product of cables.
Substituting a strand expression at each leaf gives the underlying strands.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Circuit

namespace UMTC.Wiring

variable {K B : Type}

def leaves : Circuit.Tree K → List K
  | .empty => []
  | .leaf k => [k]
  | .pair X Y => leaves X ++ leaves Y

def joined {C : UMTC.Category} (τ : K → Circuit.Tree B) (S : B → Model.Obj C)
    (x : ∀ k, 𝟙_ (Model.Obj C) ⟶ (τ k).obj S) :
    (X : Circuit.Tree K) → (𝟙_ (Model.Obj C) ⟶ (flat τ X).obj S)
  | .empty => 𝟙 _
  | .leaf k => x k
  | .pair X Y => Circuit.join (joined τ S x X) (joined τ S x Y)

/-- Tensor in order, starting with the zeroth block. -/
def bundle : {n : ℕ} → (Fin n → Circuit.Tree K) → Circuit.Tree K
  | 0, _ => .empty
  | n+1, W => .pair (W 0) (bundle (n := n) (fun i => W i.succ))

end UMTC.Wiring

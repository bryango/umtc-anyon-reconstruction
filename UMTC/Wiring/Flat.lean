module

public import UMTC.Circuit.Basic

/-!
# Substitution of ordered cables

Replace each leaf by a tensor word, keeping the parenthesization of
the outer tree.
-/

@[expose] public section

noncomputable section

open UMTC.Circuit

namespace UMTC.Wiring

variable {K B : Type}

def flat (τ : K → Circuit.Tree B) : Circuit.Tree K → Circuit.Tree B
  | .empty => .empty
  | .leaf k => τ k
  | .pair X Y => .pair (flat τ X) (flat τ Y)

end UMTC.Wiring

module

public import UMTC.Wiring.Trees
public import UMTC.Surgery.Diagrams

/-!
# Ordered vacuum cables

A triple carries its three labels and the index of the matched vertices.
An auxiliary dual pair needs only its charge. Formal dual strand names
allow a single circuit to be evaluated for arbitrary label assignments.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Circuit UMTC.Model

namespace UMTC.Wiring

inductive Tag (A I : Type) where
  | triple (t : Channel A) (i : I)
  | aux (a : A)

variable {A I : Type}

/-- Expand one cable to its ordered upward strands. -/
def cable : Tag A I → Circuit.Tree (A ⊕ A)
  | .triple (a,b,c) _ => T (.leaf (.inl a)) (.leaf (.inl b)) (.leaf (.inr c))
  | .aux a => U (.leaf (.inr a)) (.leaf (.inl a))

def read (C : UMTC.Category) (ρ : A → C.Label) : A ⊕ A → Obj C :=
  Sum.elim (simple C ∘ ρ) (Model.dual ∘ simple C ∘ ρ)

def state (C : UMTC.Category) (ρ : A → C.Label) (v : I → C.Index) :
    (k : Tag A I) → (𝟙_ (Obj C) ⟶ (cable k).obj (read C ρ))
  | .triple (a,b,c) i => bent C (ρ a) (ρ b) (ρ c) (v i)
  | .aux a => dagger (cap (simple C (ρ a)))

abbrev wave (C : UMTC.Category) (ρ : A → C.Label) (v : I → C.Index)
    (X : Circuit.Tree (Tag A I)) :=
  joined cable (read C ρ) (state C ρ v) X

def charge : Tag A I → A
  | .triple t _ => t.2.2
  | .aux a => a

/-- The product of the normalizations of all vacuum projectors. -/
def scale (C : UMTC.Category) (ρ : A → C.Label) : Circuit.Tree (Tag A I) → ℂ
  | .empty => 1
  | .leaf k => C.D / C.d (ρ (charge k))
  | .pair X Y => scale C ρ X * scale C ρ Y

end UMTC.Wiring

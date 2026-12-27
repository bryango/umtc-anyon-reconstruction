module

public import UMTC.Circuit.Basic

/-!
# Tensor products of states

Joining two states uses the canonical identification of the tensor unit
with its tensor square.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace UMTC.Circuit

universe u v

/-- Join two vacuum states. -/
def join {M : Type u} [CategoryTheory.Category.{v} M] [MonoidalCategory M]
    {X Y : M} (x : 𝟙_ M ⟶ X) (y : 𝟙_ M ⟶ Y) : 𝟙_ M ⟶ X ⊗ Y :=
  (λ_ (𝟙_ M)).inv ≫ (x ⊗ₘ y)

variable {A : Type}

/-- The three ordered strands at a bent vertex. -/
abbrev T (a b c' : Tree A) := (a.pair b).pair c'

/-- A dual strand and its original strand. -/
abbrev U (e' e : Tree A) := e'.pair e

end UMTC.Circuit

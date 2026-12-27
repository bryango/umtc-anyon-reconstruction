module

public import UMTC.Foundation.Category
public import UMTC.Foundation.Raw

/-!
# Adjoining indices for a finite family of splittings
-/

@[expose] public section

noncomputable section

namespace UMTC.Foundation.Semisimple

variable (A : Semisimple)

/-- Add labels for the chosen trivalent splittings. -/
abbrev raw (I : Type) [Fintype I] (ch : I → Channel A.Label) : Raw where
  Carrier := A.Carrier
  braid_unitary := A.braid_unitary
  twist_unitary := A.twist_unitary
  Label := A.Label
  Index := I
  unit := A.unit
  ch := ch
  T := @A.T

end UMTC.Foundation.Semisimple

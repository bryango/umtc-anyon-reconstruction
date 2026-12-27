module

public import UMTC.Circuit.State

/-!
# Exposing the internal edge of a fusion tree

Group a dual pair together and slide it past the spectator strands.
The exposed pair will be closed by the evaluation morphism.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Circuit

namespace UMTC.Recouple

variable {A : Type}

/-- Pull the middle two strands, as a block, to the right. -/
def pull (h e' e k : Circuit.Tree A) :
    Gate ((h.pair e').pair (e.pair k)) ((h.pair k).pair (U e' e)) :=
  .seq (.assoc h e' (e.pair k)) <|
  .seq (.par (.id h) (.unassoc e' e k)) <|
  .seq (.par (.id h) (.over (U e' e) k)) (.unassoc h k (U e' e))

end UMTC.Recouple

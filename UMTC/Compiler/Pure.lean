module

public import UMTC.Circuit.Basic

/-!
# Ordinary parenthesized braids

A pure expression uses only identity, structural isomorphisms, braidings,
and their horizontal and vertical composites.
-/

@[expose] public section

namespace UMTC.Circuit.Gate

variable {A : Type}

def Pure : {X Y : Tree A} → Gate X Y → Prop
  | _, _, .seq f g => f.Pure ∧ g.Pure
  | _, _, .par f g => f.Pure ∧ g.Pure
  | _, _, .meridian _ => False
  | _, _, .id _ => True
  | _, _, .assoc .. => True
  | _, _, .unassoc .. => True
  | _, _, .left _ => True
  | _, _, .right _ => True
  | _, _, .unleft _ => True
  | _, _, .unright _ => True
  | _, _, .over .. => True
  | _, _, .under .. => True

end UMTC.Circuit.Gate

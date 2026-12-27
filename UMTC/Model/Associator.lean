module

public import UMTC.Model.Tensor
public import UMTC.Presentation.Reciprocity

/-!
# Reassociation of orthogonal sums

The three external summands are fixed throughout the move.
The two internal splitting indices transform by the associator matrix.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category}

def assocMap (X Y Z : Obj C) : tensor (tensor X Y) Z ⟶ tensor X (tensor Y Z) :=
  mkHom (fun (p : Pair (tensor X Y) Z) (q : Pair X (tensor Y Z)) =>
    if p.x.x = q.x ∧ p.x.y = q.y.x ∧ p.y = q.y.y then C.f p.x.i p.i q.y.i q.i else 0)
    (fun p q h => by
      split at h
      · obtain ⟨_, _, _, _, _, _, _, hj, _, hq⟩ := C.f_support h
        rw [Pair.grade, Pair.grade, hj, hq]
      · contradiction)

@[simp] theorem entry_assocMap (X Y Z : Obj C)
    (p : Pair (tensor X Y) Z) (q : Pair X (tensor Y Z)) :
    entry (assocMap X Y Z) p q =
      if p.x.x = q.x ∧ p.x.y = q.y.x ∧ p.y = q.y.y then C.f p.x.i p.i q.y.i q.i else 0 := rfl

end UMTC.Model

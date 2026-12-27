module

public import UMTC.Wiring.Tags

/-!
# The two boundaries of each elementary block

An associator uses the dual pair of the opposite intermediate channel
at each end. Reflection interchanges its two boundaries.
-/

@[expose] public section

noncomputable section

open UMTC.Circuit

namespace UMTC.Wiring

variable {A I : Type}

def sourceShape : (t : Block A) → (Fin t.arity → I) → Circuit.Tree (Tag A I)
  | .metric a b c, i | .braid a b c, i => .leaf (.triple (a,b,c) (i (0 : Fin 1)))
  | .assoc a b c d e f, i =>
    .pair (.pair (.leaf (.triple (a,b,e) (i (0 : Fin 2)))) (.leaf (.triple (e,c,d) (i (1 : Fin 2)))))
      (.leaf (.aux f))

def targetShape : (t : Block A) → (Fin t.arity → I) → Circuit.Tree (Tag A I)
  | .metric a b c, i => .leaf (.triple (a,b,c) (i (0 : Fin 1)))
  | .braid a b c, i => .leaf (.triple (b,a,c) (i (0 : Fin 1)))
  | .assoc a b c d e f, i =>
    .pair (.pair (.leaf (.triple (b,c,f) (i (0 : Fin 2)))) (.leaf (.triple (a,f,d) (i (1 : Fin 2)))))
      (.leaf (.aux e))

def front : (t : Block.Signed A) → (Fin ((Block.sig A).signed.pos t) → I) → Circuit.Tree (Tag A I)
  | (t, false), i => sourceShape t i
  | (t, true), i => targetShape t i

def back : (t : Block.Signed A) → (Fin ((Block.sig A).signed.neg t) → I) → Circuit.Tree (Tag A I)
  | (t, false), i => targetShape t i
  | (t, true), i => sourceShape t i

variable (N : Network A)

def input (k : Fin N.size) : Circuit.Tree (Tag A (Out N.word)) :=
  front (N.word k) (fun i => ⟨k, i⟩)

def output (k : Fin N.size) : Circuit.Tree (Tag A (Out N.word)) :=
  back (N.word k) (fun j => N.pair.symm ⟨k, j⟩)

abbrev inputs := bundle (input N)
abbrev outputs := bundle (output N)

end UMTC.Wiring

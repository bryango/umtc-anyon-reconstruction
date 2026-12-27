module

public import UMTC.Circuit.Basic

/-!
# The two strands at a sliding band

The first strand has a fixed color. The second strand is the distinguished
cable. An arbitrary tensor word follows these two strands.
-/

@[expose] public section

namespace UMTC.Slide

variable {A : Type}

abbrev boundary (a : A) (X : Circuit.Tree (Option A)) : Circuit.Tree (Option A) :=
  .pair (.pair (.leaf (.some a)) (.leaf none)) X

def first (a : A) (X : Circuit.Tree (Option A)) : (boundary a X).Port :=
  .inl (.inl ())

def second (a : A) (X : Circuit.Tree (Option A)) : (boundary a X).Port :=
  .inl (.inr ())

end UMTC.Slide

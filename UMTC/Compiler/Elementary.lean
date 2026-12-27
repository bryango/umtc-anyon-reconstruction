module

public import UMTC.Compiler.Pure

/-!
# Parenthesized braids with elementary crossings

Each crossing joins two individual strands. The structural isomorphisms
allow these strands to be brought together before applying the crossing.
-/

@[expose] public section

namespace UMTC.Circuit.Gate

variable {A : Type}

/-- An expression built from structural isomorphisms and adjacent crossings. -/
inductive Elementary : {X Y : Tree A} → Gate X Y → Prop where
  | id (X) : Elementary (.id X)
  | seq {X Y Z} {f : Gate X Y} {g : Gate Y Z} (hf : Elementary f) (hg : Elementary g) :
      Elementary (.seq f g)
  | par {X Y X' Y'} {f : Gate X Y} {g : Gate X' Y'} (hf : Elementary f) (hg : Elementary g) :
      Elementary (.par f g)
  | assoc (X Y Z) : Elementary (.assoc X Y Z)
  | unassoc (X Y Z) : Elementary (.unassoc X Y Z)
  | left (X) : Elementary (.left X)
  | unleft (X) : Elementary (.unleft X)
  | right (X) : Elementary (.right X)
  | unright (X) : Elementary (.unright X)
  | over (a b : A) : Elementary (.over (.leaf a) (.leaf b))
  | under (a b : A) : Elementary (.under (.leaf a) (.leaf b))

end UMTC.Circuit.Gate

module

public import UMTC.Model.Ribbon
public import UMTC.Ambient.Equivalence

/-!
# Unitary ribbon equivalence in categorical language

The functor may act arbitrarily on the chosen presentations of objects.
Its structural maps are unitary, and it preserves the dagger and twist.
-/

@[expose] public section

noncomputable section

namespace UMTC.Model

/-- A unitary ribbon equivalence of the two additive models. -/
abbrev RibbonEquivalence (C B : UMTC.Category) :=
  UMTC.Ambient.RibbonEquivalence (Obj C) (Obj B)

end UMTC.Model

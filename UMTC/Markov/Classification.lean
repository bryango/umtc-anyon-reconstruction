module

public import UMTC.Markov.RT
public import UMTC.RT.Reconstruction

/-!
# Reconstruction from the RT surgery weight on framed Markov classes
-/

public section

namespace UMTC.Markov

/-- Evaluating the RT weight on framed braid closures modulo Markov moves
determines the unitary ribbon category. -/
theorem classification (C D : UnitaryModularCategory) :
    (∀ L : Link, partition C L = partition D L) ↔
    Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) :=
  (forall_partition_iff C D).trans (C.classification D)

end UMTC.Markov

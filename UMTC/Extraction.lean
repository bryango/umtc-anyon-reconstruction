module

public import UMTC.Model.Equivalence
public import UMTC.Model.Functor
import UMTC.Extraction.Alignment
import UMTC.Extraction.Transport
import UMTC.Extraction.Vertices
import UMTC.Extraction.Gauge

/-!
# Intrinsic and coordinate ribbon equivalences

Each change of fusion bases gives a unitary ribbon equivalence of the additive
models. Conversely, an arbitrary such equivalence induces a bijection of simple
objects and unitary maps on all fusion spaces.
-/

@[expose] public section

noncomputable section

namespace UMTC

variable {C B : Category}

/-- Realize the coordinate equivalence as a functor on finite direct sums. -/
def Category.Equivalence.ribbonFunctor (E : C.Equivalence B) :
    Model.RibbonEquivalence C B where
  F := Model.relabel E
  twist := Model.relabel_twist E

/-- Extract fusion coordinates from an arbitrary unitary ribbon equivalence. -/
theorem Model.RibbonEquivalence.coordinates (E : Model.RibbonEquivalence C B) :
    Nonempty (C.Equivalence B) :=
  E.alignment.comparison.vertices.equivalence

theorem coordinates_iff (C B : Category) :
    Nonempty (C.Equivalence B) ↔ Nonempty (Model.RibbonEquivalence C B) :=
  ⟨fun ⟨E⟩ => ⟨E.ribbonFunctor⟩, fun ⟨E⟩ => E.coordinates⟩

end UMTC

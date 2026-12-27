module

public import UMTC.Ambient.Presentation
public import UMTC.Model.Equivalence
public import UMTC.Ambient.Realization

/-!
# Independence of the chosen orthonormal coordinates

Composing with the two realization functors and their unitary inverses
transfers ribbon equivalences between models and the given categories.
-/

@[expose] public section

noncomputable section

namespace UMTC.PresentedCategory

variable (C : PresentedCategory) (D : PresentedCategory)

/-- Comparison with the category of finite sums in the given fusion coordinates. -/
def realization : Ambient.RibbonEquivalence (Model.Obj C.system) C.Carrier :=
  C.bases.frame.equivalence C.laws

theorem inverse : Nonempty (Ambient.RibbonEquivalence C.Carrier (Model.Obj C.system)) :=
  C.bases.frame.reverse C.laws

/-- All unitary ribbon equivalences are allowed on each side. -/
theorem equivalence_iff :
    Nonempty (Model.RibbonEquivalence C.system D.system) ↔
    Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) := by
  constructor
  · rintro ⟨E⟩
    obtain ⟨F⟩ := C.inverse
    exact ⟨(F.comp E).comp D.realization⟩
  · rintro ⟨E⟩
    obtain ⟨G⟩ := D.inverse
    exact ⟨(C.realization.comp E).comp G⟩

end UMTC.PresentedCategory

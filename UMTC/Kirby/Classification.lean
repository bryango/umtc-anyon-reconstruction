module

public import UMTC.Kirby.Invariant
public import UMTC.RT.Canonical

/-!
# Classification by the surgery partition function

The diagram statement is unconditional. To obtain the manifold statement,
one uses coverage and completeness of the diagram moves.
-/

public section

namespace UMTC.Kirby

variable (C : UnitaryModularCategory) (D : UnitaryModularCategory)

theorem classification :
    (∀ x : SurgeryClass, partition C x = partition D x) ↔
    Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) := by
  rw [← C.classification D]
  exact ⟨fun h b => h (ofBraid b), fun h x => Quotient.inductionOn x h⟩

/-- Ordinary surgery presents the partition function on oriented classes. -/
theorem formula (cover : BraidPresentation) (h : Complete) :
    RTFormula C (C.Z cover) :=
  (independence C h).formula cover

theorem manifolds (cover : BraidPresentation) (h : Complete) :
    (∀ M : ClosedThreeManifold.{0}, C.Z cover M.toClass = D.Z cover M.toClass) ↔
    Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier) :=
  rt_reconstruction cover (formula C cover h) (formula D cover h)

end UMTC.Kirby

module

public import UMTC.Presentation.Category

/-!
# Unitary ribbon equivalences in fusion bases

The entries of the tensorator act on splittings.
The same unitary scalar identifies the unit constraints on both sides.
-/

@[expose] public section

noncomputable section

namespace UMTC

/-- Matrix coefficients with the row indexed in the target basis. -/
def RibbonEquiv.entry {C B : Data} (E : RibbonEquiv C B) (i : B.Index) (j : C.Index) : ℂ :=
  E.U (E.basis.symm i) j

/-- A unitary ribbon equivalence in coordinates.
The tensorator on each unit channel has the same phase `scalar`.
The map from the target unit to the image of the source unit has the inverse phase. -/
structure Category.Equivalence (C B : Category) extends RibbonEquiv C.toData B.toData where
  dual : ∀ a, label (C.duality.dual a) = B.duality.dual (label a)
  scalar : ℂ
  norm : scalar * star scalar = 1
  left : ∀ a, toRibbonEquiv.entry (B.duality.left (label a)) (C.duality.left a) = scalar
  right : ∀ a, toRibbonEquiv.entry (B.duality.right (label a)) (C.duality.right a) = scalar

namespace Category.Equivalence

variable {C B : Category} (E : C.Equivalence B)

/-- The structural map from the target unit to the image of the source unit. -/
def unitMap : ℂ := E.scalar⁻¹

theorem unitMap_unitary : E.unitMap * star E.unitMap = 1 := by
  rw [unitMap, star_inv₀, ← mul_inv, E.norm, inv_one]

theorem unitMap_left (a : C.Label) :
    E.unitMap * E.toRibbonEquiv.entry (B.duality.left (E.label a)) (C.duality.left a) = 1 := by
  rw [E.left, unitMap, inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one E.norm)]

theorem unitMap_right (a : C.Label) :
    E.unitMap * E.toRibbonEquiv.entry (B.duality.right (E.label a)) (C.duality.right a) = 1 := by
  rw [E.right, unitMap, inv_mul_cancel₀ (left_ne_zero_of_mul_eq_one E.norm)]

end Category.Equivalence

end UMTC

module

public import UMTC.Calculus.RibbonTracePartial
public import UMTC.Calculus.RibbonTraceSpin
public import UMTC.Calculus.RibbonTraceSlide
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Ribbon.Basic

/-!
# The canonical ribbon trace

Closing a leg of the self-braiding gives the twist by the spin–statistics
relation. Sliding the cup through that crossing identifies its adjoint
with the cap preceded by the twist and the braiding.
Hence the dimension-weighted trace is the ribbon trace.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.Model

variable {C : UMTC.Category}

/-- The spin–statistics relation with the first strand left open. -/
theorem partialTrace_spin (X : Obj C) :
    partialTrace X X (β_ X X).hom = twistMap X := by
  apply qtrace_ext
  intro g
  rw [← qtrace_partialTrace_comp]
  exact trace_braid_spin X g

/-- The adjoint cup is the closing morphism defined by the ribbon structure. -/
theorem dagger_cup_eq_ribbon_cap (X : Obj C) :
    dagger (cup X) = twistMap X ▷ dual X ≫ (β_ X (dual X)).hom ≫ cap X := by
  let _ := dualPair X
  apply ribbon_cap_of_spin X (dual X) (twistMap X) (dagger (cup X))
  have h := partialTrace_spin X
  simp only [partialTrace, insertCup, dagger_comp, dagger_associator_inv,
    dagger_whiskerLeft, dagger_rightUnitor_inv, Category.assoc] at h
  exact h

/-- The trace of a ribbon endomorphism closed using a positive twist. -/
theorem qtrace_ribbon {X : Obj C} (f : X ⟶ X) :
    qtrace f = entry (cup X ≫ (f ≫ twistMap X) ▷ dual X ≫ (β_ X (dual X)).hom ≫ cap X)
      () () := by
  rw [qtrace_cup, dagger_cup_eq_ribbon_cap, comp_whiskerRight, Category.assoc]
  rfl

/-- The same ribbon closure on the final leg of a tensor product. -/
theorem partialTrace_ribbon (X Y : Obj C) (f : X ⊗ Y ⟶ X ⊗ Y) :
    partialTrace X Y f = (ρ_ X).inv ≫ X ◁ cup Y ≫ (α_ X Y (dual Y)).inv ≫
      f ▷ dual Y ≫ (α_ X Y (dual Y)).hom ≫
      X ◁ (twistMap Y ▷ dual Y ≫ (β_ Y (dual Y)).hom ≫ cap Y) ≫ (ρ_ X).hom := by
  simp only [partialTrace, insertCup, dagger_comp, dagger_associator_inv,
    dagger_whiskerLeft, dagger_rightUnitor_inv, Category.assoc, dagger_cup_eq_ribbon_cap]

/-- The meridian is the closure of the double braiding on its simple leg. -/
theorem encircle_eq_partialTrace (X : Obj C) (s : C.Label) :
    encircle X s = partialTrace X (simple C s)
      ((β_ X (simple C s)).hom ≫ (β_ (simple C s) X).hom) := by
  apply qtrace_ext
  intro g
  rw [← qtrace_partialTrace_comp, ← encircle_trace s g]
  change qtrace (simple C s ◁ g ≫ (β_ (simple C s) X).hom ≫ (β_ X (simple C s)).hom) = _
  rw [← Category.assoc, BraidedCategory.braiding_naturality_right, Category.assoc,
    qtrace_cyclic (β_ (simple C s) X).hom, Category.assoc]

section

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

/-- In the canonical pivotal structure, the categorical trace has scalar `qtrace f`. -/
theorem qtrace_eq_trace {X : Obj C} (f : X ⟶ X) :
    qtrace f = entry (TauCeti.trace f) () () := by
  rw [TauCeti.trace_eq_rightTrace, rightTrace_pivotalOfBalanced, qtrace_ribbon,
    comp_whiskerRight, Category.assoc]
  rfl

/-- As an endomorphism of the unit, the trace multiplies by the same scalar. -/
theorem ribbon_trace_eq_smul {X : Obj C} (f : X ⟶ X) :
    TauCeti.trace f = qtrace f • 𝟙 (unitObj C) := by
  apply hom_ext
  intro x y
  have hx : x = () := Subsingleton.elim (α := Unit) _ _
  have hy : y = () := Subsingleton.elim (α := Unit) _ _
  rw [hx, hy]
  erw [entry_smul, entry_unit_id, mul_one]
  exact (qtrace_eq_trace f).symm

end

end UMTC.Model

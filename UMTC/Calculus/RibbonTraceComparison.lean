module

public import UMTC.Calculus.RibbonTracePairing
public import UMTC.Calculus.RibbonTraceDual
public import UMTC.Calculus.RibbonTraceCriterion

/-!
# Standard duality and unitarity of the comparison

If the cup and cap each have squared norm equal to the quantum dimension,
the canonical comparison with the chosen dual is unitary. This gives a
basis-independent expression for the quantum trace with either cup.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.Model

variable {C : UMTC.Category} {X Y : Obj C}

private theorem comparison_cup_trace (p : ExactPairing X Y) :
    let e := rightDualIso (dualPair X) p
    qtrace (e.hom ≫ dagger e.hom) =
      entry (pairCup p ≫ dagger (pairCup p)) () () := by
  intro e
  rw [cup_trace_dual X]
  have h : pairCup (dualPair X) ≫ X ◁ (e.hom ≫ dagger e.hom) ≫
      dagger (pairCup (dualPair X)) = pairCup p ≫ dagger (pairCup p) := by
    rw [← comparison_cup (dualPair X) p, dagger_comp, dagger_whiskerLeft,
      whiskerLeft_comp, Category.assoc, Category.assoc]
  exact congrArg (fun f : unitObj C ⟶ unitObj C => entry f () ()) h

private theorem comparison_cap_trace (p : ExactPairing X Y) :
    let e := rightDualIso (dualPair X) p
    qtrace (dagger e.inv ≫ e.inv) =
      entry (dagger (pairCap p) ≫ pairCap p) () () := by
  intro e
  rw [cap_trace_dual X]
  have h : dagger (pairCap (dualPair X)) ≫ (dagger e.inv ≫ e.inv) ▷ X ≫
      pairCap (dualPair X) = dagger (pairCap p) ≫ pairCap p := by
    rw [← comparison_cap (dualPair X) p, dagger_comp, dagger_whiskerRight,
      comp_whiskerRight, Category.assoc, Category.assoc]
  exact congrArg (fun f : unitObj C ⟶ unitObj C => entry f () ()) h

/-- The duality isomorphism between two standard solutions of the conjugate equations. -/
theorem comparison_unitary (p : ExactPairing X Y)
    (hc : pairCup p ≫ dagger (pairCup p) = qtrace (𝟙 X) • 𝟙 (unitObj C))
    (hd : dagger (pairCap p) ≫ pairCap p = qtrace (𝟙 X) • 𝟙 (unitObj C)) :
    IsUnitary (rightDualIso (dualPair X) p).hom := by
  apply trace_unitary_of_norms
  · rw [comparison_cup_trace, hc, qtrace_dual_id]
    erw [entry_smul, entry_unit_id, mul_one]
  · rw [comparison_cap_trace, hd, qtrace_dual_id]
    erw [entry_smul, entry_unit_id, mul_one]

theorem qtrace_pair (p : ExactPairing X Y) (h : IsUnitary (rightDualIso (dualPair X) p).hom)
    (f : X ⟶ X) :
    qtrace f = entry (pairCup p ≫ f ▷ Y ≫ dagger (pairCup p)) () () := by
  rw [qtrace_cup]
  exact congrArg (fun g : unitObj C ⟶ unitObj C => entry g () ())
    (compare_close (dualPair X) p h f)

end UMTC.Model

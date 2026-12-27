module

public import UMTC.Foundation.Semisimple
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

/-!
# The common splitting of the two unit channels

Naturality transports the equality of the unitors on the tensor unit
to the chosen simple representative of the unit.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.Foundation.Semisimple.Sums

variable {C : Semisimple} (E : C.Sums)

theorem unit_square :
    (λ_ (C.S C.unit)).inv ≫ E.ε ▷ C.S C.unit =
      (ρ_ (C.S C.unit)).inv ≫ C.S C.unit ◁ E.ε := by
  apply (cancel_epi E.ε_unitary.toIso.hom).mp
  rw [E.ε_unitary.toIso_hom]
  rw [leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
    unitors_inv_equal, whisker_exchange]

end UMTC.Foundation.Semisimple.Sums

module

public import UMTC.Model.Tensorator
public import UMTC.Model.Braid
import UMTC.Presentation.Intertwiner

/-!
# Preservation of the braiding

On any pair of external summands the braided functor diagram reduces
to the intertwining equation for the R-matrices.
-/

public section

open CategoryTheory
open scoped Classical

namespace UMTC.Model

variable {C B : UMTC.Category} (E : C.Equivalence B)

private theorem braid_entry (i : B.Index) (j : C.Index) :
    (∑ k, E.toRibbonEquiv.entry i k * C.r k j) =
      ∑ k, B.r i k * E.toRibbonEquiv.entry k j := by
  have h := congrFun (congrFun E.toRibbonEquiv.braid_intertwines ![i]) ![j]
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← (Equiv.funUnique (Fin 1) C.Index).symm.sum_comp,
    ← (Equiv.funUnique (Fin 1) B.Index).symm.sum_comp] at h
  have e (I : Type) (k : I) : (Equiv.funUnique (Fin 1) I).symm k = ![k] := by
    funext a
    rw [Subsingleton.elim a 0]
    rfl
  simpa [e, RibbonEquiv.pathMatrix, Data.r] using h

/-- The tensorator commutes with the braiding on arbitrary finite sums. -/
theorem tensorator_braid (X Y : Obj C) :
    tensorator E X Y ≫ (relabel E).map (braidMap X Y) =
      braidMap ((relabel E).obj X) ((relabel E).obj Y) ≫ tensorator E Y X := by
  apply hom_ext
  intro p q
  rw [entry_comp, entry_comp]
  erw [tensorator_row E (X := X) (Y := Y) p
      (fun x y i => if x = q.y ∧ y = q.x then C.r i q.i else 0),
    tensorator_col E (X := Y) (Y := X) q
      (fun y x i => if p.x = x ∧ p.y = y then B.r p.i i else 0)]
  simp only [mul_ite, ite_mul, mul_zero, zero_mul, ← Finset.ite_sum_zero, braid_entry E]
  rfl

end UMTC.Model

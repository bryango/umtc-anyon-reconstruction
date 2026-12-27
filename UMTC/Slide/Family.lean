module

public import UMTC.Slide.Weighted

/-!
# The local Kirby handle slide

Cut two components along a band. The second component can be colored by
any object B. Sliding the first component over it means replacing B by
the parallel cable V ⊗ B, joining the two copies of V by a crossing and
compensating that crossing by a negative framing twist.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Slide

variable {C : UMTC.Category} {V X Y : Obj C}

/-- Close a fixed tangle after inserting a variable endomorphism. -/
def evaluate (g : X ⟶ X) : (X ⟶ X) →ₗ[ℂ] ℂ where
  toFun f := tr X (g ≫ f)
  map_add' f h := by rw [Preadditive.comp_add, map_add]
  map_smul' z f := by rw [Linear.comp_smul, map_smul]; rfl

/-- One compensating inverse twist restores the old framed value. -/
theorem compensate (a : C.Label) {x y : ℂ} (h : y = C.twist a * x) :
    x = C.twist a ^ (-1 : ℤ) * y := by
  rw [h, zpow_neg_one, inv_mul_cancel_left₀ (C.coherent.modular.twist_ne a)]

namespace Family

private theorem transport (F : Family V) {B J : Obj C} (h : J ⟶ B)
    (Q : V ⊗ B ⟶ V ⊗ B) :
    qtrace (V ◁ (dagger h ≫ h) ≫ F.act B ≫ Q) =
      qtrace (F.act J ≫ V ◁ h ≫ Q ≫ V ◁ dagger h) := by
  rw [whiskerLeft_comp, CategoryTheory.Category.assoc, reassoc_of% F.natural h, qtrace_cyclic]
  simp only [CategoryTheory.Category.assoc]

variable {a : C.Label} (F : Family (simple C a))

/-- A parallel copy with the positive joining crossing contributes one twist. -/
theorem crossing :
    (∑ i, C.d i / C.D *
      qtrace (F.act (simple C a ⊗ simple C i) ≫ cross (simple C a) (simple C i))) =
    C.twist a * ∑ j, C.d j / C.D * qtrace (F.act (simple C j)) := by
  have h (j : C.Label) : evaluate (F.act (simple C j)) (𝟙 _) = qtrace (F.act (simple C j)) := by
    change qtrace (_ ≫ 𝟙 _) = _
    rw [CategoryTheory.Category.comp_id]
  simp_rw [← h]
  apply weighted (L := fun j => evaluate (F.act (simple C j)))
  intro i
  let g := F.act (simple C a ⊗ simple C i) ≫ cross (simple C a) (simple C i)
  have he := congrArg (fun h => qtrace (simple C a ◁ h ≫ g)) (resolution C a i)
  simp only [whiskerLeft_id, CategoryTheory.Category.id_comp,
    whiskerLeft_sum, Preadditive.sum_comp, tr_sum] at he
  refine he.symm.trans (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_)
  exact F.transport (splitMap C a i j k) _

/-- Handle-slide invariance of the normalized Kirby sum for any natural cable tangle. -/
theorem slide :
    (∑ j, C.d j / C.D * qtrace (F.act (simple C j))) =
      C.twist a ^ (-1 : ℤ) * ∑ i, C.d i / C.D *
        qtrace (F.act (simple C a ⊗ simple C i) ≫ cross (simple C a) (simple C i)) :=
  compensate _ F.crossing

end Family

end UMTC.Slide

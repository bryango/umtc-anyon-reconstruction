module

public import UMTC.Model.Dual

/-!
# Bending a leg

The coevaluation is nondegenerate. Reading one summand of the bent
diagram recovers a matrix entry up to a positive scalar.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category} {X Y : Obj C}

def bentPoint (x : X.ι) (y : Y.ι) (h : (dual X).grade x = Y.grade y) : Pair X Y :=
  ⟨x, y, C.duality.cup (X.grade x), by rw [C.coherent.cup],
    by rw [C.coherent.cup]; exact h⟩

theorem entry_bend (f : dual X ⟶ Y) (x : X.ι) (y : Y.ι)
    (h : (dual X).grade x = Y.grade y) :
    entry (cup X ≫ X ◁ f) () (bentPoint x y h) =
      rootDim C (X.grade x) * entry f x y := by
  change entry (cup X ≫ tensorMap (𝟙 X) f) () (bentPoint x y h) = _
  rw [entry_comp (cup X) (tensorMap (𝟙 X) f) () (bentPoint x y h), Finset.sum_eq_single (cupPoint X x)]
  · rw [entry_cupPoint X () x, entry_tensorMap, entry_id]
    simp only [cupPoint, bentPoint, ite_true, one_mul]
  · intro p _ hp
    by_cases hx : p.x = x
    · have he : p ≠ cupPoint X p.x := by rwa [hx]
      rw [entry_cup X () p, ite_eq_right he, zero_mul]
    · rw [entry_tensorMap, entry_id]
      have hy : p.x ≠ (bentPoint x y h).x := hx
      rw [ite_eq_right hy, zero_mul, ite_self, mul_zero]
  · simp

theorem cup_injective (X Y : Obj C) :
    Function.Injective (fun f : dual X ⟶ Y => cup X ≫ X ◁ f) := by
  intro f g h
  apply hom_ext
  intro x y
  by_cases he : (dual X).grade x = Y.grade y
  · apply mul_left_cancel₀ (rootDim_ne C (X.grade x))
    rw [← entry_bend f x y he, ← entry_bend g x y he]
    exact congrArg (fun t : unitObj C ⟶ tensor X Y =>
      entry t () (bentPoint (X := X) (Y := Y) x y he)) h
  · rw [entry_eq_zero f he, entry_eq_zero g he]

end UMTC.Model

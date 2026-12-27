module

public import UMTC.Model.Dual
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The first zigzag identity

For a fixed pair of external summands there is at most one nonzero intermediate
path. On a diagonal summand the cup, the vacuum matrix entry of the associator
and the cap have product one.
-/

public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical MonoidalCategory

namespace UMTC.Model

variable {C : UMTC.Category} {X : Obj C}

private def cupLeg (p : Pair (unitObj C) X) (x : X.ι) :
    Pair (tensor X (dual X)) X :=
  ⟨cupPoint X x, p.y, p.i, by rw [p.left, Pair.grade, cupPoint, C.coherent.cup]; rfl,
    p.right⟩

private def capLeg (q : Pair X (unitObj C)) (x : X.ι) :
    Pair X (tensor (dual X) X) :=
  ⟨q.x, capPoint X x, q.i, q.left,
    by rw [q.right, Pair.grade, capPoint, C.coherent.cup]; rfl⟩

private theorem snake_path (p : Pair (unitObj C) X) (q : Pair X (unitObj C))
    (s : Pair (tensor X (dual X)) X) (t : Pair X (tensor (dual X) X))
    (hs : entry (tensorMap (cup X) (𝟙 X)) p s ≠ 0)
    (hst : entry (assocMap X (dual X) X) s t ≠ 0)
    (ht : entry (tensorMap (𝟙 X) (cap X)) t q ≠ 0) :
    (s, t) = (cupLeg p q.x, capLeg q p.y) := by
  rw [entry_tensorMap, entry_id, entry_cup] at hs
  rw [entry_tensorMap, entry_id, entry_cap] at ht
  rw [entry_assocMap] at hst
  split at hst
  · rename_i he
    split_ifs at hs with hi hc hy <;> simp at hs
    split_ifs at ht with hj hx hd <;> simp at ht
    exact Prod.ext
      (Pair.ext (hc.trans (congrArg (cupPoint X) (he.1.trans hx))) hy.symm hi.symm)
      (Pair.ext hx (hd.trans (congrArg (capPoint X) (hy.trans he.2.2).symm)) hj)
  · contradiction

private theorem snake_value (p : Pair (unitObj C) X) (q : Pair X (unitObj C)) :
    entry (tensorMap (cup X) (𝟙 X)) p (cupLeg p q.x) *
      (entry (assocMap X (dual X) X) (cupLeg p q.x) (capLeg q p.y) *
        entry (tensorMap (𝟙 X) (cap X)) (capLeg q p.y) q) =
    if p.y = q.x then 1 else 0 := by
  rw [entry_tensorMap, entry_assocMap, entry_tensorMap, entry_id, entry_id]
  simp only [cupLeg, capLeg, entry_cupPoint, entry_capPoint, ite_true, mul_one, one_mul]
  simp only [cupPoint, capPoint, true_and, and_true]
  by_cases h : p.y = q.x
  · rw [p.i_left, q.i_right]
    simpa [h, ← mul_assoc, overlap] using snake_coeff C (X.grade q.x)
  · simp [h, Ne.symm h]

/-- The zigzag on the original object, with both unit constraints visible. -/
theorem first_snake (X : Obj C) :
    cup X ▷ X ≫ (α_ X (dual X) X).hom ≫ X ◁ cap X = (λ_ X).hom ≫ (ρ_ X).inv := by
  change tensorMap (cup X) (𝟙 X) ≫ assocMap X (dual X) X ≫ tensorMap (𝟙 X) (cap X) =
    leftMap X ≫ dagger (rightMap X)
  apply hom_ext
  intro p q
  rw [entry_comp, entry_comp (leftMap X)]
  simp only [entry_comp, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', Fintype.sum_eq_single (cupLeg p q.x, capLeg q p.y)]
  · rw [snake_value]
    simp [apply_ite star, eq_comm]
  · rintro ⟨s, t⟩ h
    by_contra he
    obtain ⟨hs, he'⟩ := mul_ne_zero_iff.mp he
    obtain ⟨hst, ht⟩ := mul_ne_zero_iff.mp he'
    exact h (snake_path p q s t hs hst ht)

end UMTC.Model

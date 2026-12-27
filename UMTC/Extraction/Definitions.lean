module

public import UMTC.Model.Equivalence

/-!
# Reading fusion coordinates from a unitary ribbon equivalence

First identify the simple summands of the image of each object.
In these coordinates the tensorator is a natural family of unitary matrices.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C B : UMTC.Category}

@[simp] theorem entry_regrade (e : C.Label ≃ B.Label) {X Y : Obj C}
    (f : X ⟶ Y) (x : X.ι) (y : Y.ι) :
    entry ((regrade e).map f) x y = entry f x y := rfl

@[simp] theorem grade_regrade (e : C.Label ≃ B.Label) (X : Obj C) (x : X.ι) :
    ((regrade e).obj X).grade x = e (X.grade x) := rfl

/-- A basis of the image of each orthogonal sum, natural in its morphisms. -/
structure Alignment (E : RibbonEquivalence C B) where
  label : C.Label ≃ B.Label
  η : regrade label ≅ E.F
  unitary : ∀ X, IsUnitary (η.hom.app X)

/-- The tensorator after the choice of these bases. -/
structure Comparison (C B : UMTC.Category) where
  label : C.Label ≃ B.Label
  unit : label C.unit = B.unit
  twist : ∀ a, C.twist a = B.twist (label a)
  J : ∀ X Y : Obj C, tensor ((regrade label).obj X) ((regrade label).obj Y) ⟶
    (regrade label).obj (tensor X Y)
  unitary : ∀ X Y, IsUnitary (J X Y)
  natural : ∀ {X Y X' Y' : Obj C} (f : X ⟶ X') (g : Y ⟶ Y'),
    tensorMap ((regrade label).map f) ((regrade label).map g) ≫ J X' Y' =
      J X Y ≫ (regrade label).map (tensorMap f g)
  assoc : ∀ X Y Z : Obj C,
    tensorMap (J X Y) (𝟙 ((regrade label).obj Z)) ≫ J (tensor X Y) Z ≫
        (regrade label).map (assocMap X Y Z) =
      assocMap ((regrade label).obj X) ((regrade label).obj Y) ((regrade label).obj Z) ≫
        tensorMap (𝟙 ((regrade label).obj X)) (J Y Z) ≫ J X (tensor Y Z)
  braid : ∀ X Y : Obj C, J X Y ≫ (regrade label).map (braidMap X Y) =
    braidMap ((regrade label).obj X) ((regrade label).obj Y) ≫ J Y X

/-- Matrix entries of a natural tensorator, in a basis of each channel. -/
structure VertexChange (A : Comparison C B) where
  U : B.Index → C.Index → ℂ
  respects : ∀ i j, U i j ≠ 0 → B.channel i = Channel.map A.label (C.channel j)
  rows : ∀ i k, (∑ j, U i j * star (U k j)) = Tensor.delta i k
  cols : ∀ j l, (∑ i, U i j * star (U i l)) = Tensor.delta j l
  entry_J : ∀ {X Y : Obj C}
    (p : Pair ((regrade A.label).obj X) ((regrade A.label).obj Y)) (q : Pair X Y),
    entry (A.J X Y) p q =
      if p.x = q.x ∧ p.y = q.y then U p.i q.i else 0

end UMTC.Model

module

public import UMTC.Compiler.Shape

/-!
# Color projections commute with reassociation

Each strand of the left comb receives its simple-object projector.
Reassociating the comb into the tensor word places these same projectors
on the leaves in their original order.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace UMTC.Circuit.Tree

variable {A : Type}

private theorem pair_step {C : UMTC.Category} {P Q U V W : Model.Obj C}
    (a : P ⟶ Q ⊗ W) (b : Q ⟶ U ⊗ V)
    (p : P ⟶ P) (q : Q ⟶ Q) (u : U ⟶ U) (v : V ⟶ V) (w : W ⟶ W)
    (ha : p ≫ a = a ≫ (q ⊗ₘ w)) (hb : q ≫ b = b ≫ (u ⊗ₘ v)) :
    p ≫ a ≫ b ▷ W ≫ (α_ U V W).hom =
      (a ≫ b ▷ W ≫ (α_ U V W).hom) ≫ (u ⊗ₘ v ⊗ₘ w) := by
  rw [← CategoryTheory.Category.assoc, ha, CategoryTheory.Category.assoc,
    tensorHom_comp_whiskerRight_assoc, hb, ← whiskerRight_comp_tensorHom,
    CategoryTheory.Category.assoc, associator_naturality,
    CategoryTheory.Category.assoc, CategoryTheory.Category.assoc]

/-- Separate the initial comb of n strands from the remaining tensor word. -/
theorem attach_color (X : Tree A) (C : UMTC.Category) (n : ℕ)
    (x : Fin (X.width n) → C.Label) :
    Model.colorMap C (X.width n) x ≫ (X.attach C n).hom =
      (X.attach C n).hom ≫
        (Model.colorMap C n (fun i => x (X.flat n (.inl i))) ⊗ₘ
          X.color C (fun p => x (X.flat n (.inr p)))) := by
  induction X generalizing n with
  | empty =>
    exact rightUnitor_inv_naturality (Model.colorMap C n x)
  | leaf a =>
    erw [attach_leaf, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
    have h : (fun i : Fin n => x ((leaf a).flat n (.inl i))) = Fin.init x := by
      funext i
      rw [flat_leaf_inl]
      rfl
    erw [h, color, flat_leaf_inr]
    rfl
  | pair X Y ihx ihy =>
    exact pair_step (Y.attach C (X.width n)).hom (X.attach C n).hom
      _ _ _ _ _ (ihy (X.width n) x) (ihx n (fun i => x (Y.flat (X.width n) (.inl i))))

/-- The leaf order gives exactly the color projection on the left comb. -/
theorem collapse_color (X : Tree A) (C : UMTC.Category) (x : Fin (X.width 0) → C.Label) :
    Model.colorMap C (X.width 0) x ≫ (X.collapse C).hom =
      (X.collapse C).hom ≫ X.color C (x ∘ X.order) := by
  erw [collapse, Iso.trans_hom, ← CategoryTheory.Category.assoc, X.attach_color,
    CategoryTheory.Category.assoc, CategoryTheory.Category.assoc]
  exact congrArg ((X.attach C 0).hom ≫ ·) (leftUnitor_naturality (X.color C (x ∘ X.order)))

end UMTC.Circuit.Tree

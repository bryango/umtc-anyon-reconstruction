module

public import UMTC.Circuit.Naturality

/-!
# Endomorphisms on selected strands

Place a coupon on the strands bearing a distinguished name.
The tensor product retains the parentheses of the boundary tree.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Model UMTC.Circuit
open scoped Classical

namespace UMTC.Slide

variable {C : UMTC.Category} {A : Type} (S : A → Obj C) (b : A) (e : S b ⟶ S b)
  {X Y : Circuit.Tree A}

/-- Apply the given endomorphism at the chosen name, and the identity elsewhere. -/
def mark (a : A) : S a ⟶ S a :=
  if h : b = a then h ▸ e else 𝟙 _

@[simp] theorem mark_self : mark S b e b = e := by
  simp [mark]

theorem mark_ne {a : A} (h : a ≠ b) : mark S b e a = 𝟙 _ := by
  simp [mark, h.symm]

/-- Insert a coupon on a family of ports with the specified name. -/
def selected : (X : Circuit.Tree A) → (X.Port → Prop) → (X.obj S ⟶ X.obj S)
  | .empty, _ => 𝟙 _
  | .leaf a, P => if P () then mark S b e a else 𝟙 _
  | .pair X Y, P => selected X (P ∘ Sum.inl) ⊗ₘ selected Y (P ∘ Sum.inr)

/-- Insert the coupon at one port. -/
def ins (p : X.Port) : X.obj S ⟶ X.obj S :=
  selected S b e X (fun i => i = p)

/-- Insert the coupon on every strand with name b. -/
def tensorAll (X : Circuit.Tree A) : X.obj S ⟶ X.obj S :=
  selected S b e X (fun _ => True)

theorem selected_none (X : Circuit.Tree A) (P : X.Port → Prop) (hp : ∀ p, ¬P p) :
    selected S b e X P = 𝟙 _ := by
  induction X with
  | empty => rfl
  | leaf a => erw [selected, ite_eq_right (hp ())]
  | pair X Y ih jh =>
    erw [selected, ih _ (fun p => hp (.inl p)), jh _ (fun p => hp (.inr p)), id_tensorHom_id]
    rfl

@[simp] theorem ins_leaf (a : A) (p : (Circuit.Tree.leaf a).Port) :
    ins S b e (X := .leaf a) p = mark S b e a := by
  cases p
  erw [ins, selected, ite_eq_left rfl]

@[simp] theorem ins_inl (p : X.Port) :
    ins S b e (X := .pair X Y) (.inl p) = ins S b e p ⊗ₘ 𝟙 (Y.obj S) := by
  erw [ins, selected, selected_none S b e Y _ (fun _ h => by cases h)]
  congr 1
  unfold ins
  congr 1
  funext i
  exact Sum.inl.injEq _ _

@[simp] theorem ins_inr (p : Y.Port) :
    ins S b e (X := .pair X Y) (.inr p) = 𝟙 (X.obj S) ⊗ₘ ins S b e p := by
  erw [ins, selected, selected_none S b e X _ (fun _ h => by cases h)]
  congr 1
  unfold ins
  congr 1
  funext i
  exact Sum.inr.injEq _ _

@[simp] theorem tensorAll_empty : tensorAll S b e .empty = 𝟙 _ := rfl

@[simp] theorem tensorAll_leaf (a : A) : tensorAll S b e (.leaf a) = mark S b e a := by
  erw [tensorAll, selected, ite_eq_left trivial]

@[simp] theorem tensorAll_pair (X Y : Circuit.Tree A) :
    tensorAll S b e (.pair X Y) = tensorAll S b e X ⊗ₘ tensorAll S b e Y := rfl

end UMTC.Slide

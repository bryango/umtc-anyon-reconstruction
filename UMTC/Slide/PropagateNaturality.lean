module

public import UMTC.Slide.PropagateBasic

/-!
# Naturality with independently chosen coupons

A selection of input strands can be transported to the corresponding
output strands. Idempotence turns composition of selections into their union.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Model UMTC.Circuit
open scoped Classical

namespace UMTC.Slide

variable {C : UMTC.Category} {A : Type} (S : A → Obj C) (b : A) (e : S b ⟶ S b)
  {X Y : Circuit.Tree A}

theorem selected_congr (X : Circuit.Tree A) (P R : X.Port → Prop)
    (h : ∀ p, X.name p = b → (P p ↔ R p)) :
    selected S b e X P = selected S b e X R := by
  induction X with
  | empty => rfl
  | leaf a =>
    by_cases ha : a = b
    · erw [selected, selected, propext (h () ha)]
    · erw [selected, selected, mark_ne S b e ha, ite_self, ite_self]
  | pair X Y ih jh =>
    erw [selected, selected, ih _ _ (fun i => h (.inl i)), jh _ _ (fun i => h (.inr i))]
    rfl

theorem selected_comp (he : e ≫ e = e) (X : Circuit.Tree A) (P R : X.Port → Prop) :
    selected S b e X P ≫ selected S b e X R = selected S b e X (fun p => P p ∨ R p) := by
  induction X with
  | empty => exact CategoryTheory.Category.id_comp _
  | leaf a =>
    have h : mark S b e a ≫ mark S b e a = mark S b e a := by
      by_cases ha : a = b
      · subst a
        rw [mark_self, he]
      · rw [mark_ne S b e ha, CategoryTheory.Category.id_comp]
    erw [selected, selected, selected]
    by_cases hp : P ()
    · erw [ite_eq_left hp, ite_eq_left (Or.inl hp)]
      by_cases hr : R ()
      · erw [ite_eq_left hr, h]
      · erw [ite_eq_right hr, CategoryTheory.Category.comp_id]
    · erw [ite_eq_right hp, CategoryTheory.Category.id_comp]
      exact congrArg (fun p => if p then mark S b e a else 𝟙 _) (propext (or_iff_right hp).symm)
  | pair X Y ih jh =>
    erw [selected, selected, tensorHom_comp_tensorHom, ih, jh]
    rfl

theorem selected_eval (g : Gate X Y) (P : X.Port → Prop) (R : Y.Port → Prop)
    (h : ∀ p, P p ↔ R (g.perm p)) :
    selected S b e X P ≫ g.eval S = g.eval S ≫ selected S b e Y R := by
  induction g with
  | id =>
    erw [Gate.eval, CategoryTheory.Category.comp_id, CategoryTheory.Category.id_comp]
    exact selected_congr S b e _ _ _ fun i _ => h i
  | seq f g ih jh =>
    erw [Gate.eval, ← CategoryTheory.Category.assoc,
      ih P (R ∘ g.perm) h, CategoryTheory.Category.assoc, jh _ R (fun i => Iff.rfl),
      CategoryTheory.Category.assoc]
  | par f g ih jh =>
    erw [Gate.eval, selected, selected, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ih _ (R ∘ Sum.inl) (fun p => h (.inl p)), jh _ (R ∘ Sum.inr) (fun p => h (.inr p))]
  | meridian X =>
    erw [Gate.eval, kirbyMap_natural]
    exact congrArg (_ ≫ ·) (selected_congr S b e _ _ _ fun i _ => h i)
  | _ =>
    have hv := funext fun p => propext (h p)
    subst P
    simp only [selected, Gate.eval, id_tensorHom, tensorHom_id]
    first
    | exact associator_naturality _ _ _
    | exact associator_inv_naturality _ _ _
    | exact leftUnitor_naturality _
    | exact leftUnitor_inv_naturality _
    | exact rightUnitor_naturality _
    | exact rightUnitor_inv_naturality _
    | exact BraidedCategory.braiding_naturality _ _
    | exact BraidedCategory.braiding_inv_naturality _ _

theorem ins_eval (g : Gate X Y) (p : X.Port) :
    ins S b e p ≫ g.eval S = g.eval S ≫ ins S b e (g.perm p) :=
  selected_eval S b e g _ _ fun _ => g.perm.injective.eq_iff.symm

end UMTC.Slide

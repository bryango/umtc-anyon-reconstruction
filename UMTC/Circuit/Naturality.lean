module

public import UMTC.Circuit.Color
public import UMTC.Calculus.Trace

/-!
# Evaluating a named coloring

Strand names are constant along the braid. Naturality slides the inclusion
of each chosen simple summand through all the gates. Closing with these
projections therefore evaluates the same word directly on the simples.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model
open scoped Classical

namespace UMTC

theorem Model.kirbyMap_natural {C : UMTC.Category} {X Y : Obj C} (f : X ⟶ Y) :
    f ≫ kirbyMap Y = kirbyMap X ≫ f := by
  rw [kirbyMap_eq, kirbyMap_eq, Linear.smul_comp, Linear.comp_smul]
  congr 1
  apply hom_ext
  intro x y
  simp only [entry_comp, vacuum, entry_central, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases h : entry f x y = 0
  · simp [h]
  · simp [support h]

namespace Circuit

variable {A : Type} (C : UMTC.Category) (ρ : A → C.Label)

namespace Tree

def emb : (X : Tree A) → (X.obj (fun a => simple C (ρ a)) ⟶ X.full C)
  | .empty => 𝟙 _
  | .leaf a => incl (generator C) (ρ a)
  | .pair X Y => emb X ⊗ₘ emb Y

theorem emb_self (X : Tree A) :
    X.emb C ρ ≫ dagger (X.emb C ρ) = 𝟙 _ := by
  induction X with
  | empty => erw [emb, dagger_id, CategoryTheory.Category.id_comp]
  | leaf => exact incl_self _ _
  | pair X Y ih jh =>
    erw [emb, dagger_tensorHom, tensorHom_comp_tensorHom, ih, jh, id_tensorHom_id]
    rfl

theorem emb_color (X : Tree A) :
    dagger (X.emb C ρ) ≫ X.emb C ρ = X.color C (ρ ∘ X.name) := by
  induction X with
  | empty =>
    erw [emb, dagger_id, CategoryTheory.Category.id_comp, color]
    rfl
  | leaf => exact incl_color _ _
  | pair X Y ih jh =>
    erw [emb, dagger_tensorHom, tensorHom_comp_tensorHom, ih, jh]
    rfl

end Tree

namespace Gate

theorem name_perm {X Y : Tree A} (g : Gate X Y) (i : X.Port) :
    Y.name (g.perm i) = X.name i := by
  induction g with
  | id | meridian => rfl
  | seq _ _ ih jh => exact (jh _).trans (ih _)
  | par _ _ ih jh =>
    cases i with
    | inl i => exact ih _
    | inr i => exact jh _
  | assoc => rcases i with ((i | j) | k) <;> rfl
  | unassoc => rcases i with (i | (j | k)) <;> rfl
  | left => rcases i with (i | j); · cases i
            rfl
  | right => rcases i with (i | j); · rfl
             cases j
  | unleft | unright => rfl
  | over | under => cases i <;> rfl

theorem emb_eval {X Y : Tree A} (g : Gate X Y) :
    X.emb C ρ ≫ g.eval (fun _ => generator C) =
      g.eval (fun a => simple C (ρ a)) ≫ Y.emb C ρ := by
  induction g with
  | id => rw [eval, eval, CategoryTheory.Category.id_comp, CategoryTheory.Category.comp_id]
  | seq f g ih jh =>
    rw [eval, eval, ← CategoryTheory.Category.assoc, ih, CategoryTheory.Category.assoc, jh,
      CategoryTheory.Category.assoc]
  | par f g ih jh =>
    erw [eval, eval, Tree.emb, Tree.emb, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      ih, jh]
  | assoc => exact associator_naturality _ _ _
  | unassoc => exact associator_inv_naturality _ _ _
  | left X =>
    erw [eval, eval, Tree.emb, Tree.emb, id_tensorHom]
    exact leftUnitor_naturality (X.emb C ρ)
  | unleft X =>
    erw [eval, eval, Tree.emb, Tree.emb, id_tensorHom]
    exact leftUnitor_inv_naturality (X.emb C ρ)
  | right X =>
    erw [eval, eval, Tree.emb, Tree.emb, tensorHom_id]
    exact rightUnitor_naturality (X.emb C ρ)
  | unright X =>
    erw [eval, eval, Tree.emb, Tree.emb, tensorHom_id]
    exact rightUnitor_inv_naturality (X.emb C ρ)
  | over => exact BraidedCategory.braiding_naturality _ _
  | under => exact BraidedCategory.braiding_inv_naturality _ _
  | meridian => exact kirbyMap_natural _

theorem qtrace_color {X : Tree A} (g : Gate X X) :
    qtrace (X.color C (ρ ∘ X.name) ≫ g.eval (fun _ => generator C)) =
      qtrace (g.eval (fun a => simple C (ρ a))) := by
  rw [← X.emb_color C ρ, CategoryTheory.Category.assoc, emb_eval,
    qtrace_cyclic, CategoryTheory.Category.assoc, Tree.emb_self, CategoryTheory.Category.comp_id]

end Gate

end Circuit

end UMTC

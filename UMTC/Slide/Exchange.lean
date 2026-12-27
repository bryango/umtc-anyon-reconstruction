module

public import UMTC.Slide.Boundary
public import UMTC.Slide.Orbit
public import UMTC.Slide.Color
public import UMTC.Slide.Basic

/-!
# Band sum with a parallel strand

Replace the distinguished component by the parallel cable, then join
its extra strand to the sliding component by one positive crossing.
The other strand of the cable retains its component.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open UMTC.Model UMTC.Circuit
open UMTC.Wiring (flat)

namespace UMTC.Slide

variable {A : Type} {C : UMTC.Category}

theorem exchange_none (a : A) (X : Circuit.Tree (Option A))
    (p : (flat (replacement a) (boundary a X)).Port)
    (h : (flat (replacement a) (boundary a X)).name p = none) :
    (exchange a X).perm p = p := by
  rcases p with ((p | (p | p)) | p)
  · exact (Option.some_ne_none a h).elim
  · exact (Option.some_ne_none a h).elim
  · rfl
  · rfl

private theorem exchange_eval (S : A → Obj C) (B : Obj C) (a : A)
    (X : Circuit.Tree (Option A)) :
    let T := fun x => (replacement a x).obj (color S B)
    let e := flatIso (replacement a) (color S B) (boundary a X)
    (exchange a X).eval (color S B) ≫ e.hom =
      e.hom ≫ cross (S a) B ▷ X.obj T := by
  intro T e
  let V := S a
  let U := (flat (replacement a) X).obj (color S B)
  let m := (flatIso (replacement a) (color S B) X).hom
  change (cross V B ⊗ₘ 𝟙 U) ≫ ((𝟙 V ⊗ₘ 𝟙 (V ⊗ B)) ⊗ₘ m) =
    ((𝟙 V ⊗ₘ 𝟙 (V ⊗ B)) ⊗ₘ m) ≫ (cross V B ⊗ₘ 𝟙 (X.obj T))
  rw [id_tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    CategoryTheory.Category.id_comp, CategoryTheory.Category.id_comp,
    CategoryTheory.Category.comp_id, CategoryTheory.Category.comp_id]

private theorem qtrace_iso {X Y : Obj C} (e : X ≅ Y) (m : X ⟶ X) (n : Y ⟶ Y)
    (h : m ≫ e.hom = e.hom ≫ n) : qtrace m = qtrace n := by
  have he : m = e.hom ≫ n ≫ e.inv := by
    rw [← CategoryTheory.Category.assoc, ← h, CategoryTheory.Category.assoc,
      Iso.hom_inv_id, CategoryTheory.Category.comp_id]
  rw [he, qtrace_cyclic e.hom, CategoryTheory.Category.assoc, Iso.inv_hom_id,
    CategoryTheory.Category.comp_id]

private theorem change_colors {S T : Option A → Obj C} (a : A) {X : Circuit.Tree (Option A)}
    (g : Gate (boundary a X) (boundary a X)) (h : S = T)
    (c : S (.some a) ⊗ S none ⟶ S (.some a) ⊗ S none)
    (d : T (.some a) ⊗ T none ⟶ T (.some a) ⊗ T none) (hc : HEq c d) :
    qtrace (g.eval S ≫ c ▷ X.obj S) = qtrace (g.eval T ≫ d ▷ X.obj T) := by
  subst T
  rw [eq_of_heq hc]

/-- The slid braid is evaluated by coloring the old component by a tensor
product and closing the two copies of the first strand through a crossing. -/
theorem slid_eval (S : A → Obj C) (B : Obj C) (a : A)
    {X : Circuit.Tree (Option A)} (g : Gate (boundary a X) (boundary a X)) :
    qtrace ((slid a g).eval (color S B)) =
      qtrace (g.eval (color S (S a ⊗ B)) ≫ cross (S a) B ▷ X.obj (color S (S a ⊗ B))) := by
  have hc : color S (S a ⊗ B) = fun x => (replacement a x).obj (color S B) := by
    funext x
    cases x <;> rfl
  refine Eq.trans ?_ (change_colors a g hc.symm (cross (S a) B) (cross (S a) B) HEq.rfl)
  apply qtrace_iso (flatIso (replacement a) (color S B) (boundary a X))
  erw [slid, Gate.eval, CategoryTheory.Category.assoc, exchange_eval,
    ← CategoryTheory.Category.assoc, cable_eval, CategoryTheory.Category.assoc]
  rfl

end UMTC.Slide

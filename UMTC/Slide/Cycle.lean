module

public import UMTC.Slide.Color
public import UMTC.Slide.Boundary
public import UMTC.Slide.Propagate
public import UMTC.Slide.Support
public import UMTC.Model.Linear

/-!
# Changing a cable on a closed component

A projector inserted on a single strand propagates over the entire Kirby
component. The remaining tangle is natural in all occurrences of its color.
Compressing along a splitting then changes the color of that component
and leaves only a local coupon on the pair of strands at the band.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Circuit UMTC.Model

namespace UMTC.Slide

variable {A : Type} {C : UMTC.Category} {B J : Obj C}

private theorem scalar_projection {j : C.Label} (v : simple C j ⟶ B)
    (hv : v ≫ dagger v ≫ v = v) (hne : v ≠ 0) : v ≫ dagger v = 𝟙 _ := by
  let z := entry (v ≫ dagger v) default default
  have he : v ≫ dagger v = z • 𝟙 _ := simple_scalar _
  rw [← CategoryTheory.Category.assoc, he, Linear.smul_comp, CategoryTheory.Category.id_comp] at hv
  have h : (z - 1) • v = 0 := by rw [sub_smul, one_smul, hv, sub_self]
  rw [he, sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right hne), one_smul]

variable (S : A → Obj C) (a : A) {X : Circuit.Tree (Option A)}
  (g : Gate (boundary a X) (boundary a X))

private theorem commute (e : B ⟶ B) (Q : S a ⊗ B ⟶ S a ⊗ B)
    (p : (boundary a X).Port) (hp : (boundary a X).name p = none) (hne : p ≠ second a X) :
    ins (color S B) none e p ≫ Q ▷ X.obj (color S B) =
      Q ▷ X.obj (color S B) ≫ ins (color S B) none e p := by
  rcases p with ((_|_) | p)
  · exact (Option.some_ne_none a hp).elim
  · exact (hne rfl).elim
  · erw [ins_inr]
    exact whisker_exchange _ _

private theorem project (e : B ⟶ B) (he : e ≫ e = e) (Q : S a ⊗ B ⟶ S a ⊗ B)
    (horbit : ∀ p, (boundary a X).name p = none →
      Equiv.Perm.SameCycle g.perm (second a X) p) :
    qtrace ((S a ◁ e) ▷ X.obj (color S B) ≫ g.eval (color S B) ≫ Q ▷ X.obj (color S B)) =
      qtrace (mapColor S e (boundary a X) ≫ g.eval (color S B) ≫ Q ▷ X.obj (color S B)) := by
  have h := propagate (color S B) none e g (second a X) rfl horbit he
    (Q ▷ X.obj (color S B)) (commute S a e Q)
  erw [second, ins_inl, ins_inr, ins_leaf, mark_self] at h
  rw [mapColor_all]
  exact h

private theorem compress (h : J ⟶ B) (hh : h ≫ dagger h = 𝟙 _)
    (Q : S a ⊗ B ⟶ S a ⊗ B) :
    mapColor S h (boundary a X) ≫ Q ▷ X.obj (color S B) ≫ mapColor S (dagger h) (boundary a X) =
      (S a ◁ h ≫ Q ≫ S a ◁ dagger h) ▷ X.obj (color S J) := by
  change (S a ◁ h ⊗ₘ mapColor S h X) ≫ Q ▷ _ ≫ (S a ◁ dagger h ⊗ₘ mapColor S (dagger h) X) = _
  rw [whiskerRight_comp_tensorHom, tensorHom_comp_tensorHom, ← mapColor_comp,
    hh, mapColor_id, tensorHom_id]

/-- A single marked strand suffices even when a cable runs through many strands of the braid. -/
theorem change_cable {j : C.Label} (h : simple C j ⟶ B) (hh : h ≫ dagger h ≫ h = h)
    (Q : S a ⊗ B ⟶ S a ⊗ B)
    (horbit : ∀ p, (boundary a X).name p = none →
      Equiv.Perm.SameCycle g.perm (second a X) p) :
    qtrace ((S a ◁ (dagger h ≫ h)) ▷ X.obj (color S B) ≫ g.eval (color S B) ≫
      Q ▷ X.obj (color S B)) =
    qtrace (g.eval (color S (simple C j)) ≫
      (S a ◁ h ≫ Q ≫ S a ◁ dagger h) ▷ X.obj (color S (simple C j))) := by
  by_cases hz : h = 0
  · subst h
    erw [Limits.comp_zero, MonoidalPreadditive.whiskerLeft_zero,
      MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp, MonoidalPreadditive.whiskerLeft_zero,
      Limits.zero_comp, MonoidalPreadditive.zero_whiskerRight, Limits.comp_zero]
    simp only [qtrace, entry_zero, mul_zero, Finset.sum_const_zero]
  have he : (dagger h ≫ h) ≫ dagger h ≫ h = dagger h ≫ h := by
    rw [CategoryTheory.Category.assoc, hh]
  erw [project S a g _ he Q horbit, mapColor_comp, CategoryTheory.Category.assoc,
    reassoc_of% mapColor_eval S h g, qtrace_cyclic, CategoryTheory.Category.assoc,
    CategoryTheory.Category.assoc, compress S a h (scalar_projection h hh hz)]

end UMTC.Slide

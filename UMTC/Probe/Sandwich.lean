module

public import UMTC.Probe.Pair

/-!
# Equality of two labels detected by adjacent vacuum probes

On a pair of dual strands, the overlapping vacuum test on a third strand
returns the original pair projector times a scalar. The two zigzags
leave only the normalization of the Kirby color.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category}

private theorem cup_cap_sandwich (X : Obj C) :
    rankOne (cup X) ▷ X ≫
      ((α_ X (dual X) X).hom ≫ X ◁ (cap X ≫ dagger (cap X)) ≫ (α_ X (dual X) X).inv) ≫
      rankOne (cup X) ▷ X = rankOne (cup X) ▷ X := by
  have he := congrArg dagger (first_snake X)
  simp only [dagger_comp, dagger_whiskerLeft, dagger_whiskerRight, dagger_associator_hom,
    dagger_leftUnitor_hom, dagger_rightUnitor_inv, Category.assoc] at he
  simp only [rankOne, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% (first_snake X), reassoc_of% he, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]

/-- Three consecutive meridians on strands 12, 23, 12. The first and last
copies of the projector allow a single pair to be reused for another test. -/
theorem kirby_sandwich (C : UMTC.Category) (a b z : C.Label) :
    kirbyMap (simple C a ⊗ simple C b) ▷ simple C z ≫
      ((α_ (simple C a) (simple C b) (simple C z)).hom ≫
        simple C a ◁ kirbyMap (simple C b ⊗ simple C z) ≫
        (α_ (simple C a) (simple C b) (simple C z)).inv) ≫
      kirbyMap (simple C a ⊗ simple C b) ▷ simple C z =
      (if a = z then (C.D / C.d a)^2 else 0) •
        kirbyMap (simple C a ⊗ simple C b) ▷ simple C z := by
  by_cases hb : b = C.duality.dual a
  · subst b
    by_cases hz : a = z
    · subst z
      rw [ite_eq_left rfl]
      let X := simple C a
      change kirbyMap (two C a a) ▷ X ≫
        ((α_ X (dual X) X).hom ≫ X ◁ kirbyMap (dual X ⊗ X) ≫ (α_ X (dual X) X).inv) ≫
        kirbyMap (two C a a) ▷ X = (C.D / C.d a)^2 • kirbyMap (two C a a) ▷ X
      rw [kirby_pair, kirby_pair_cap C a]
      simp only [MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
        Linear.smul_comp, Linear.comp_smul, sq, mul_smul]
      erw [cup_cap_sandwich X]
    · have hz' : z ≠ C.duality.dual (C.duality.dual a) := by
        rw [C.coherent.ribbon.dual_dual]
        exact Ne.symm hz
      rw [ite_eq_right hz, kirby_pair_zero _ _ _ hz']
      simp
  · rw [kirby_pair_zero _ _ _ hb]
    simp

end UMTC.Model

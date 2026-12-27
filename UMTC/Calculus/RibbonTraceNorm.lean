module

public import UMTC.Calculus.RibbonTracePairing
public import UMTC.Calculus.RibbonTraceDual

/-!
# Norms of nested cups and caps

The standard cup and cap both have squared norm equal to the quantum dimension.
For the tensor product duality, closing the inner pair first multiplies the
outer norm by the dimension of the inner object.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category}

private theorem left_scalar (X Y : Obj C) (a : ℂ) :
    X ◁ (a • 𝟙 Y) = a • 𝟙 (X ⊗ Y) := by
  change tensorMap (𝟙 X) (a • 𝟙 Y) = a • 𝟙 (tensor X Y)
  rw [← tensorMap_id]
  apply hom_ext
  intro p q
  rw [entry_tensorMap, entry_smul, entry_smul, entry_tensorMap]
  split <;> simp

private theorem right_scalar (X Y : Obj C) (a : ℂ) :
    (a • 𝟙 X) ▷ Y = a • 𝟙 (X ⊗ Y) := by
  change tensorMap (a • 𝟙 X) (𝟙 Y) = a • 𝟙 (tensor X Y)
  rw [← tensorMap_id]
  apply hom_ext
  intro p q
  rw [entry_tensorMap, entry_smul, entry_smul, entry_tensorMap]
  split <;> simp

theorem cup_norm (X : Obj C) :
    cup X ≫ dagger (cup X) = qtrace (𝟙 X) • 𝟙 (unitObj C) := by
  have h := qtrace_cup (𝟙 X)
  rw [tensorMap_id, Category.id_comp] at h
  apply hom_ext
  intro x y
  rw [entry_smul, entry_unit_id, mul_one, Subsingleton.elim x (), Subsingleton.elim y ()]
  exact h.symm

theorem cap_norm (X : Obj C) :
    dagger (cap X) ≫ cap X = qtrace (𝟙 X) • 𝟙 (unitObj C) := by
  have h := qtrace_cap (𝟙 X)
  rw [tensorMap_id, Category.id_comp] at h
  apply hom_ext
  intro x y
  rw [entry_smul, entry_unit_id, mul_one, Subsingleton.elim x (), Subsingleton.elim y ()]
  exact h.symm

theorem insertCup_norm (X Y : Obj C) :
    insertCup X (cup Y) ≫ dagger (insertCup X (cup Y)) = qtrace (𝟙 Y) • 𝟙 X := by
  simp only [insertCup, dagger_comp, dagger_associator_inv, dagger_whiskerLeft,
    dagger_rightUnitor_inv, Category.assoc, Iso.inv_hom_id_assoc]
  erw [← Category.assoc (X ◁ _), ← whiskerLeft_comp, cup_norm,
    left_scalar, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]

theorem removeCap_norm (X Y : Obj C) :
    dagger (removeCap Y (cap X)) ≫ removeCap Y (cap X) = qtrace (𝟙 X) • 𝟙 Y := by
  simp only [removeCap, dagger_comp, dagger_associator_inv, dagger_whiskerRight,
    dagger_leftUnitor_hom, Category.assoc, Iso.hom_inv_id_assoc]
  erw [← Category.assoc (_ ▷ Y), ← comp_whiskerRight, cap_norm,
    right_scalar, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]

theorem nested_cup_norm (X Y : Obj C) :
    pairCup (nested (dualPair X) (dualPair Y)) ≫
      dagger (pairCup (nested (dualPair X) (dualPair Y))) =
      qtrace (𝟙 (tensor X Y)) • 𝟙 (unitObj C) := by
  rw [nested_cup, qtrace_tensor_id]
  simp only [dagger_comp, dagger_associator_hom, dagger_whiskerRight,
    Category.assoc, Iso.hom_inv_id_assoc]
  erw [← Category.assoc (_ ▷ dual X), ← comp_whiskerRight]
  change cup X ≫ (insertCup X (cup Y) ≫ dagger (insertCup X (cup Y))) ▷ dual X ≫
    dagger (cup X) = _
  erw [insertCup_norm, right_scalar, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    cup_norm, smul_smul, mul_comm]

theorem nested_cap_norm (X Y : Obj C) :
    dagger (pairCap (nested (dualPair X) (dualPair Y))) ≫
      pairCap (nested (dualPair X) (dualPair Y)) =
      qtrace (𝟙 (tensor X Y)) • 𝟙 (unitObj C) := by
  rw [nested_cap, qtrace_tensor_id]
  simp only [dagger_comp, dagger_associator_hom, dagger_whiskerLeft,
    Category.assoc, Iso.inv_hom_id_assoc]
  erw [← Category.assoc (dual Y ◁ _), ← whiskerLeft_comp]
  change dagger (cap Y) ≫ dual Y ◁ (dagger (removeCap Y (cap X)) ≫ removeCap Y (cap X)) ≫
    cap Y = _
  erw [removeCap_norm, left_scalar, Linear.smul_comp, Category.id_comp, Linear.comp_smul,
    cap_norm, smul_smul]

end UMTC.Model

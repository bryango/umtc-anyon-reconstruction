module

public import UMTC.Wiring.Shapes
public import UMTC.Probe.Pair
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Vacuum projectors on a tree of cables

A meridian surrounds each cable separately. The product of the
resulting rank-one operators is the rank-one operator of the joined state.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Circuit UMTC.Model

namespace UMTC.Wiring

variable {A I : Type} {C : UMTC.Category}

/-- Insert one Kirby meridian around each cable. -/
def project : (X : Circuit.Tree (Tag A I)) → Gate (flat cable X) (flat cable X)
  | .empty => .id .empty
  | .leaf k => .meridian (cable k)
  | .pair X Y => .par (project X) (project Y)

theorem rankOne_join {X Y : Obj C} (x : 𝟙_ (Obj C) ⟶ X) (y : 𝟙_ (Obj C) ⟶ Y) :
    rankOne (Circuit.join x y) = rankOne x ⊗ₘ rankOne y := by
  unfold rankOne Circuit.join
  erw [dagger_comp, dagger_leftUnitor_inv, dagger_tensorHom, CategoryTheory.Category.assoc,
    Iso.hom_inv_id_assoc, tensorHom_comp_tensorHom]

theorem scaled_tensor {X Y : Obj C} (a b : ℂ) (f : X ⟶ X) (g : Y ⟶ Y) :
    (a • f) ⊗ₘ (b • g) = (a * b) • (f ⊗ₘ g) := by
  rw [tensorHom_def, tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, mul_smul]

theorem tensor_rank_sums {X Y : Obj C} {J K : Type} [Fintype J] [Fintype K]
    (a b : ℂ) (u : J → (𝟙_ (Obj C) ⟶ X)) (v : K → (𝟙_ (Obj C) ⟶ Y)) :
    (a • ∑ j, rankOne (u j)) ⊗ₘ (b • ∑ k, rankOne (v k)) =
      (a * b) • ∑ p : J × K, rankOne (Circuit.join (u p.1) (v p.2)) := by
  rw [scaled_tensor, Fintype.sum_prod_type, sum_tensor]
  simp only [tensor_sum, rankOne_join]

end UMTC.Wiring

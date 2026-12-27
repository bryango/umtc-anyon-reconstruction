module

public import UMTC.Foundation.Basic
import Mathlib.Algebra.Module.Torsion.Free

/-!
# The triangle on the generator

The left and right vacuum splittings insert the chosen unit vector.
The triangle axiom identifies the two trees with a vacuum in the middle.
Taking their inner product cancels this unit vector.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.Foundation.Fusion

variable (C : Fusion)

/-- The change of fusion tree with the unit in the middle is the identity matrix. -/
theorem triangle (h : C.Orthogonal) (f : C.FM) (hf : C.FEntries f)
    (u : 𝟙_ C.Carrier ⟶ C.G) (left right : C.Label → C.Index)
    (hl : ∀ a, C.V (left a) = C.P a ≫ (λ_ C.G).inv ≫ u ▷ C.G)
    (hr : ∀ a, C.V (right a) = C.P a ≫ (ρ_ C.G).inv ≫ C.G ◁ u)
    (hu : u ≫ dagger u = 𝟙 _) (i j : C.Index) :
    f (right (C.a i)) i (left (C.b i)) j = Tensor.delta i j := by
  let w := (λ_ C.G).inv ≫ u ▷ C.G
  have hL : C.L (right (C.a i)) i ≫ (α_ C.G C.G C.G).hom = C.V i ≫ C.G ◁ w := by
    rw [L, hr, comp_whiskerRight, ← Category.assoc, h.VP₁, Tensor.delta, ite_eq_left rfl,
      one_smul, comp_whiskerRight, Category.assoc, Category.assoc, associator_naturality_middle,
      triangle_assoc_comp_right_inv_assoc, ← whiskerLeft_comp]
  have hR : C.R (left (C.b i)) j = C.V j ≫ C.G ◁ C.P (C.b i) ≫ C.G ◁ w := by
    rw [R, hl, whiskerLeft_comp]
  have hw : w ≫ dagger w = 𝟙 _ := by
    dsimp only [w]
    rw [dagger_comp, dagger_whiskerRight, dagger_leftUnitor_inv, Category.assoc,
      ← Category.assoc (u ▷ C.G), ← comp_whiskerRight, hu, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id]
  apply smul_left_injective ℂ (h.P_ne (C.c i))
  dsimp only
  rw [← hf, ← Category.assoc, hL, hR, dagger_comp, dagger_comp, dagger_whiskerLeft,
    dagger_whiskerLeft, h.P_dagger, Category.assoc, Category.assoc,
    ← Category.assoc (C.G ◁ w), ← whiskerLeft_comp, hw, whiskerLeft_id, Category.id_comp,
    ← Category.assoc, h.VP₂, Tensor.delta, ite_eq_left rfl, one_smul, h.VV]

end UMTC.Foundation.Fusion

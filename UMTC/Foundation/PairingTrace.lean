module

public import UMTC.Foundation.Rigidity
public import TauCeti.CategoryTheory.Monoidal.Rigid.Mate

/-!
# Ribbon trace for a chosen exact pairing

Changing the dual by its canonical isomorphism preserves the closed loop.
Scaling a coevaluation and its evaluation by reciprocal factors
preserves both zigzag identities.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory MonoidalLinear BraidedCategory TauCeti

namespace UMTC.Foundation

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

variable {A : Raw} {X Y : A.Carrier}

/-- The ribbon trace can be computed with any specified right dual. -/
theorem pairing_trace (p : ExactPairing X Y) :
    TauCeti.trace (𝟙 X) = p.coevaluation' ≫
      (BalancedCategory.twist.hom.app X ▷ Y ≫ (β_ X Y).hom) ≫ p.evaluation' := by
  let q : ExactPairing X Xᘁ := (RightRigidCategory.rightDual X).exact
  let _ := p
  have h₁ := ExactPairing.coevaluation_comp_whiskerLeft_rightDualIso_hom p q
  have h₂ := ExactPairing.rightDualIso_hom_whiskerRight_evaluation p q
  rw [TauCeti.trace_eq_rightTrace, rightTrace_pivotalOfBalanced, id_whiskerRight,
    Category.id_comp, ← h₁, Category.assoc, whisker_exchange_assoc]
  erw [braiding_naturality_right_assoc, h₂]
  rw [Category.assoc]
  rfl

/-- The scalar ambiguity in the two duality morphisms. -/
@[instance_reducible] def rescalePairing (p : ExactPairing X Y) (z : ℂ) (hz : z ≠ 0) : ExactPairing X Y where
  coevaluation' := z • p.coevaluation'
  evaluation' := z⁻¹ • p.evaluation'
  coevaluation_evaluation' := by
    rw [whiskerLeft_smul, smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
      Linear.comp_smul, smul_smul, mul_inv_cancel₀ hz, one_smul, p.coevaluation_evaluation']
  evaluation_coevaluation' := by
    rw [smul_whiskerRight, whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
      Linear.comp_smul, smul_smul, mul_inv_cancel₀ hz, one_smul, p.evaluation_coevaluation']

end UMTC.Foundation

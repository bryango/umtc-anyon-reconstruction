module

public import UMTC.Foundation.Rigidity
import UMTC.Foundation.Simple
import TauCeti.CategoryTheory.Monoidal.Rigid.Preadditive

/-!
# Twist eigenvalues of simple objects

The twist is a unitary natural automorphism. Its eigenvalue is trivial
on the unit, and ribbon duality transports it to the chosen simple dual.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.Foundation.Raw.Basis.Duality.Modular

variable {A : Raw} {B : A.Basis} {D : B.Duality} (M : D.Modular)

theorem twist_unitary (a : A.Label) : M.twist a * star (M.twist a) = 1 := by
  have h := (A.twist_unitary (A.S a)).hom_dagger_id
  rw [M.twist_hom, dagger_smul, dagger_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, smul_smul] at h
  exact smul_left_injective ℂ (B.id_ne a) (h.trans (one_smul ℂ _).symm)

theorem twist_ne (a : A.Label) : M.twist a ≠ 0 :=
  left_ne_zero_of_mul_eq_one (M.twist_unitary a)

theorem twist_unit : M.twist A.unit = 1 := by
  have h := BalancedCategory.twist.hom.naturality B.ε
  simp only [Functor.id_obj, Functor.id_map, M.twist_hom, BalancedCategory.twist_hom_app_unit,
    Linear.comp_smul, Category.comp_id, Category.id_comp] at h
  have ht := congrArg (dagger B.ε ≫ ·) h
  rw [Linear.comp_smul, B.ε_unitary.dagger_hom_id] at ht
  exact smul_left_injective ℂ (B.id_ne _) (ht.trans (one_smul ℂ _).symm)

theorem twist_dual (a : A.Label) : M.twist (D.dual a) = M.twist a := by
  let e : A.S (D.dual a) ≅ (A.S a)ᘁ :=
    rightDualIso (D.pairing a) (RightRigidCategory.rightDual _).exact
  have h := BalancedCategory.twist.hom.naturality e.hom
  simp only [Functor.id_obj, Functor.id_map, RibbonCategory.twist_rightDual, M.twist_hom, rightAdjointMate_smul,
    rightAdjointMate_id, Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id] at h
  have ht := congrArg (· ≫ e.inv) h.symm
  rw [Linear.smul_comp, Linear.smul_comp, e.hom_inv_id] at ht
  exact smul_left_injective ℂ (B.id_ne _) ht

end UMTC.Foundation.Raw.Basis.Duality.Modular

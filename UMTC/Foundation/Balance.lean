module

public import UMTC.Foundation.Twist
import UMTC.Foundation.Orthogonal
import UMTC.Foundation.Moves

/-!
# The balancing relation in the fusion basis

On the generator, the twist acts diagonally on every simple summand.
Naturality on an extended splitting compares the twist of its output
with the two input twists followed by the double braiding.
-/

public section

open CategoryTheory MonoidalCategory TauCeti

namespace UMTC.Foundation.Raw.Basis.Duality.Modular

variable {A : Raw} {B : A.Basis} {D : B.Duality} (M : D.Modular)

private theorem j_twist (a : A.Label) :
    B.j a ≫ BalancedCategory.twist.hom.app A.G = M.twist a • B.j a := by
  have h := BalancedCategory.twist.hom.naturality (B.j a)
  simpa only [Functor.id_obj, Functor.id_map, M.twist_hom,
    Linear.smul_comp, Category.id_comp] using h

private theorem twist_j (a : A.Label) :
    BalancedCategory.twist.hom.app A.G ≫ dagger (B.j a) = M.twist a • dagger (B.j a) := by
  have h := BalancedCategory.twist.hom.naturality (dagger (B.j a))
  simpa only [Functor.id_obj, Functor.id_map, M.twist_hom,
    Linear.comp_smul, Category.comp_id] using h.symm

private theorem V_twist (i : A.Index) :
    B.V i ≫ (BalancedCategory.twist.hom.app A.G ⊗ₘ BalancedCategory.twist.hom.app A.G) =
      (M.twist (A.a i) * M.twist (A.b i)) • B.V i := by
  rw [V, Category.assoc, Category.assoc, tensorHom_comp_tensorHom, M.j_twist, M.j_twist]
  simp only [tensorHom_def, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.smul_comp, Linear.comp_smul, smul_smul, Functor.id_obj, mul_comm (M.twist (A.b i))]

private theorem V_balance (i : A.Index) :
    (M.twist (A.a i) * M.twist (A.b i)) •
      (B.V i ≫ (β_ A.G A.G).hom ≫ (β_ A.G A.G).hom) = M.twist (A.c i) • B.V i := by
  have h := BalancedCategory.twist.hom.naturality (B.V i)
  simp only [Functor.id_map, Functor.id_obj, BalancedCategory.twist_tensor] at h
  rw [← Category.assoc, M.V_twist, Linear.smul_comp] at h
  refine h.trans ?_
  rw [V, ← Category.assoc, M.twist_j, Linear.smul_comp]

private theorem double_braid {r : B.fusion.RM}
    (hr : B.fusion.REntries r) (ht : B.fusion.RSupports r) (i j : A.Index) :
    (B.V i ≫ (β_ A.G A.G).hom ≫ (β_ A.G A.G).hom) ≫ dagger (B.V j) =
      (∑ k, r i k * r k j) • B.P (A.c i) := by
  have h : B.V i ≫ (β_ A.G A.G).hom = ∑ k, r i k • B.V k := B.orth.rExpands hr ht i
  rw [← Category.assoc, h, Finset.sum_smul]
  simp only [Preadditive.sum_comp, Linear.smul_comp, Category.assoc]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : B.V k ≫ (β_ A.G A.G).hom ≫ dagger (B.V j) = r k j • B.P (A.c k) := hr k j
  rw [hk, smul_smul]
  by_cases hz : r i k = 0
  · rw [hz, zero_mul, zero_smul, zero_smul]
  · rw [show A.c i = A.c k from (ht hz).2.2]

/-- In each channel double braiding is the ratio of the output and input twists. -/
theorem balance {r : B.fusion.RM} (hr : B.fusion.REntries r) (ht : B.fusion.RSupports r)
    (i j : A.Index) :
    (∑ k, r i k * r k j) * (M.twist (A.a i) * M.twist (A.b i)) =
      Tensor.delta i j * M.twist (A.c i) := by
  apply smul_left_injective ℂ (B.P_ne (A.c i))
  have h := congrArg (· ≫ dagger (B.V j)) (M.V_balance i)
  rw [Linear.smul_comp, Linear.smul_comp, double_braid hr ht, B.VV,
    smul_smul, smul_smul, mul_comm (M.twist (A.a i) * _), mul_comm (M.twist (A.c i))] at h
  exact h

end UMTC.Foundation.Raw.Basis.Duality.Modular

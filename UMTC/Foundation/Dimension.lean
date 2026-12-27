module

public import UMTC.Foundation.TraceSum
public import UMTC.Foundation.Normalization
public import UMTC.Foundation.Twist
import Mathlib.Algebra.BigOperators.Ring.Finset
import UMTC.Foundation.Unitors

/-!
# Dimensions and the Hopf pairing

Taking the trace of the identity in a fusion basis counts each summand
with its quantum dimension. Taking the trace of the twist weights the
same sum by the twists of the summands. Balancing identifies the latter
trace with the Hopf pairing times the two input twists.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Raw.Basis.Duality

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

variable {A : Raw} {B : A.Basis} (D : B.Duality)

theorem quantum_dim (a : A.Label) : quantumDim (A.S a) = D.d a • 𝟙 (𝟙_ A.Carrier) :=
  (TauCeti.trace_id _).symm.trans (D.dim_trace a)

theorem unit_dim : D.d A.unit = 1 := by
  apply smul_left_injective ℂ B.unit_id_ne
  change D.d A.unit • 𝟙 (𝟙_ A.Carrier) = (1 : ℂ) • 𝟙 (𝟙_ A.Carrier)
  let e : A.S A.unit ≅ 𝟙_ A.Carrier :=
    ⟨dagger B.ε, B.ε, B.ε_unitary.dagger_hom_id, B.ε_unitary.hom_dagger_id⟩
  rw [← D.quantum_dim, quantumDim_congr e, quantumDim_unit, one_smul]

theorem dual_dim (a : A.Label) : D.d (D.dual a) = D.d a := by
  let e : A.S (D.dual a) ≅ (A.S a)ᘁ :=
    rightDualIso (D.pairing a) (RightRigidCategory.rightDual _).exact
  apply smul_left_injective ℂ B.unit_id_ne
  dsimp only
  rw [← D.quantum_dim, ← D.quantum_dim, quantumDim_congr e, quantumDim_rightDual]

theorem sum_channels (a b : A.Label) (u : A.Label → ℂ) :
    (∑ c, (Fintype.card {i : A.Index // A.ch i = (a,b,c)} : ℂ) * u c) =
      ∑ i, if A.a i = a ∧ A.b i = b then u (A.c i) else 0 := by
  have hc (c : A.Label) : (Fintype.card {i : A.Index // A.ch i = (a,b,c)} : ℂ) =
      ∑ i, if A.ch i = (a,b,c) then (1 : ℂ) else 0 := by
    rw [Fintype.card_subtype, Finset.sum_boole]
  simp_rw [hc, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single (A.c i)]
  · simp [Prod.ext_iff, Raw.a, Raw.b, Raw.c]
  · intro c h
    rw [ite_eq_right (fun he => h (congrArg (·.2.2) he).symm), zero_mul]

theorem tensor_dim (a b : A.Label) :
    (∑ c, (Fintype.card {i : A.Index // A.ch i = (a,b,c)} : ℂ) * D.d c) =
      D.d a * D.d b := by
  have ht := D.trace_of_coeff a b (𝟙 _) (fun _ => 1) (by
    intro i ha hb
    have hi : A.ch i = (a,b,A.c i) := Prod.ext ha (Prod.ext hb rfl)
    rw [CategoryTheory.Category.id_comp, B.vv, ite_eq_left hi, Tensor.delta, ite_eq_left rfl])
  simp only [one_mul, TauCeti.trace_id, quantumDim_tensor, D.quantum_dim,
    Linear.smul_comp, CategoryTheory.Category.id_comp, smul_smul] at ht
  rw [sum_channels]
  exact smul_left_injective ℂ B.unit_id_ne ht.symm

namespace Modular

variable {D : B.Duality} (M : D.Modular)

theorem hopf_eq (a b : A.Label) :
    M.hopf a b = (∑ c, (Fintype.card {i : A.Index // A.ch i = (a,b,c)} : ℂ) *
      D.d c * M.twist c) / (D.totalC * M.twist a * M.twist b) := by
  have ht := D.trace_of_coeff a b (BalancedCategory.twist.hom.app (A.S a ⊗ A.S b))
    (fun i => M.twist (A.c i)) (by
      intro i ha hb
      have hi : A.ch i = (a,b,A.c i) := Prod.ext ha (Prod.ext hb rfl)
      have hn := BalancedCategory.twist.hom.naturality (B.v a b (A.c i) i)
      simp only [Functor.id_map, M.twist_hom, Linear.smul_comp,
        CategoryTheory.Category.id_comp] at hn
      rw [← CategoryTheory.Category.assoc, hn, Linear.smul_comp, B.vv, ite_eq_left hi,
        Tensor.delta, ite_eq_left rfl, one_smul])
  rw [BalancedCategory.twist_tensor, M.twist_hom, M.twist_hom, tensorHom_def,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    id_whiskerRight, whiskerLeft_id, CategoryTheory.Category.id_comp, Linear.smul_comp,
    Linear.smul_comp, CategoryTheory.Category.id_comp, TauCeti.trace_smul, TauCeti.trace_smul,
    M.hopf_trace, smul_smul, smul_smul] at ht
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero D.total_ne (M.twist_ne a)) (M.twist_ne b))).mpr
  calc
    _ = M.twist a * M.twist b * (D.totalC * M.hopf a b) := by ac_rfl
    _ = ∑ i, if A.a i = a ∧ A.b i = b then M.twist (A.c i) * D.d (A.c i) else 0 :=
      smul_left_injective ℂ B.unit_id_ne ht
    _ = _ := by
      simp_rw [mul_assoc, mul_comm (D.d _) (M.twist _)]
      exact (sum_channels a b (fun c => M.twist c * D.d c)).symm

/-- The normalized Hopf link with the unit is the normalized quantum dimension. -/
theorem vacuum (a : A.Label) : M.hopf a A.unit = D.d a / D.totalC := by
  rw [M.hopf_eq, M.twist_unit, mul_one]
  simp only [B.right_mult, apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_one, Nat.cast_zero,
    ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq]
  exact mul_div_mul_right _ _ (M.twist_ne a)

end Modular

end UMTC.Foundation.Raw.Basis.Duality

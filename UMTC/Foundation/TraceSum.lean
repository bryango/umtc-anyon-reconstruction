module

public import UMTC.Foundation.Rigidity
public import UMTC.Foundation.Simple

/-!
# Ribbon traces in a fusion basis

Resolve the identity of a pair of simple objects by its chosen splittings.
Cyclicity gives the trace as the sum of the diagonal coefficients, each
weighted by the quantum dimension of the corresponding simple summand.
-/

public section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Raw.Basis

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

variable {A : Raw} (B : A.Basis)

include B in
theorem unit_id_ne : 𝟙 (𝟙_ A.Carrier) ≠ 0 := by
  intro h
  apply B.id_ne A.unit
  rw [← B.ε_unitary.dagger_hom_id, ← CategoryTheory.Category.id_comp B.ε, h,
    Limits.zero_comp, Limits.comp_zero]

theorem trace_sum (a b : A.Label) (f : A.S a ⊗ A.S b ⟶ A.S a ⊗ A.S b) :
    TauCeti.trace f = ∑ i, TauCeti.trace
      (B.v a b (A.c i) i ≫ f ≫ dagger (B.v a b (A.c i) i)) := by
  conv_lhs =>
    rw [← CategoryTheory.Category.id_comp f, ← B.full a b, Preadditive.sum_comp,
      TauCeti.trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [CategoryTheory.Category.assoc, TauCeti.trace_comm, CategoryTheory.Category.assoc]

namespace Duality

variable {B : A.Basis} (D : B.Duality)

theorem trace_of_coeff (a b : A.Label) (f : A.S a ⊗ A.S b ⟶ A.S a ⊗ A.S b)
    (w : A.Index → ℂ) (hw : ∀ i, A.a i = a → A.b i = b →
      B.v a b (A.c i) i ≫ f ≫ dagger (B.v a b (A.c i) i) = w i • 𝟙 _) :
    TauCeti.trace f =
      (∑ i, if A.a i = a ∧ A.b i = b then w i * D.d (A.c i) else 0) • 𝟙 (𝟙_ A.Carrier) := by
  rw [B.trace_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : A.a i = a ∧ A.b i = b
  · rw [ite_eq_left h, hw i h.1 h.2, TauCeti.trace_smul, D.dim_trace, smul_smul]
  · have hv : B.v a b (A.c i) i = 0 := by
      by_contra hn
      exact h ⟨congrArg Prod.fst (B.support hn), congrArg (·.2.1) (B.support hn)⟩
    rw [ite_eq_right h, hv, Limits.zero_comp, TauCeti.trace_zero, zero_smul]

end Duality

end UMTC.Foundation.Raw.Basis

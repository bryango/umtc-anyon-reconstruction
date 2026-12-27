module

public import UMTC.Foundation.Dimension
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fusion of a strand of the Hopf link

Resolve one of the two components into its simple summands.
Naturality slides the splittings through the two crossings,
and cyclicity of the trace cancels each splitting with its adjoint.
-/

public section

open CategoryTheory MonoidalCategory MonoidalPreadditive BraidedCategory TauCeti
open scoped Classical

namespace UMTC.Foundation.Raw.Basis.Duality

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

variable {A : Raw} {B : A.Basis} (D : B.Duality)
    (S : A.Label → A.Label → ℂ)
    (hS : ∀ a b, TauCeti.trace ((β_ (A.S a) (A.S b)).hom ≫ (β_ (A.S b) (A.S a)).hom) =
      (D.totalC * S a b) • 𝟙 (𝟙_ A.Carrier))

private theorem trace_split (X : A.Carrier) (i j : A.Label)
    (f : X ⊗ (A.S i ⊗ A.S j) ⟶ X ⊗ (A.S i ⊗ A.S j)) (B : A.Basis) :
    TauCeti.trace f = ∑ l, TauCeti.trace
      (X ◁ B.v i j (A.c l) l ≫ f ≫ X ◁ dagger (B.v i j (A.c l) l)) := by
  conv_lhs =>
    rw [← CategoryTheory.Category.id_comp f, ← whiskerLeft_id,
      ← B.full i j, whiskerLeft_sum, Preadditive.sum_comp, TauCeti.trace_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [whiskerLeft_comp, CategoryTheory.Category.assoc, TauCeti.trace_comm,
    CategoryTheory.Category.assoc]

include hS in
theorem trace_fusion (x i j : A.Label) :
    TauCeti.trace ((β_ (A.S x) (A.S i ⊗ A.S j)).hom ≫ (β_ (A.S i ⊗ A.S j) (A.S x)).hom) =
      (D.totalC * ∑ k, (Fintype.card {l : A.Index // A.ch l = (i,j,k)} : ℂ) * S x k) •
        𝟙 (𝟙_ A.Carrier) := by
  rw [trace_split (A.S x) i j _ B, sum_channels i j (S x), Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : A.a l = i ∧ A.b l = j
  · have he : A.ch l = (i,j,A.c l) := Prod.ext h.1 (Prod.ext h.2 rfl)
    rw [ite_eq_left h, CategoryTheory.Category.assoc (β_ _ _).hom,
      braiding_naturality_right_assoc, braiding_naturality_left_assoc,
      ← whiskerLeft_comp, B.vv, ite_eq_left he, Tensor.delta, ite_eq_left rfl, one_smul,
      whiskerLeft_id, CategoryTheory.Category.comp_id, hS]
  · have hz : B.v i j (A.c l) l = 0 := by
      by_contra hn
      exact h ⟨congrArg Prod.fst (B.support hn), congrArg (·.2.1) (B.support hn)⟩
    rw [hz, whiskerLeft_zero, Limits.zero_comp, TauCeti.trace_zero, ite_eq_right h, mul_zero, zero_smul]

end UMTC.Foundation.Raw.Basis.Duality

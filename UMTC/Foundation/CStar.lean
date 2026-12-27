module

public import UMTC.Foundation.Decompositions
public import TauCeti.Analysis.CStarAlgebra.Category.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Dagger positivity in a C*-category

If an arrow has simple source, the C*-category factorization of its
modulus square reduces to a norm square of a complex scalar.
-/

public section

open CategoryTheory TauCeti

namespace UMTC.Foundation

universe u v

/-- C*-positivity on endomorphisms implies positivity on all simple Hom spaces. -/
theorem PositiveOnSimples.ofCStarCategory (C : Type u) [CategoryTheory.Category.{v} C]
    [Preadditive C] [Limits.HasKernels C] [Linear ℂ C]
    [DaggerCategory C] [DaggerPreadditive C] [DaggerLinear ℂ C]
    [∀ X Y : C, Norm (X ⟶ Y)] [CStarCategory C]
    [∀ X Y : C, FiniteDimensional ℂ (X ⟶ Y)] : PositiveOnSimples C := by
  intro S _ X f hf
  obtain ⟨g, hg⟩ := CStarCategory.exists_self_comp_dagger_eq f
  obtain ⟨z, rfl⟩ := endomorphism_simple_eq_smul_id ℂ g
  have hn : z ≠ 0 := by
    intro hz
    apply hf
    exact CStarCategory.self_comp_dagger_eq_zero.mp (by rw [hg, hz, zero_smul, Limits.zero_comp])
  refine ⟨Complex.normSq z, Complex.normSq_pos.mpr hn, ?_⟩
  rw [hg, dagger_smul, dagger_id, Linear.smul_comp, CategoryTheory.Category.id_comp,
    smul_smul, Complex.star_def, Complex.mul_conj]

end UMTC.Foundation

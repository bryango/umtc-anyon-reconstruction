module

public import UMTC.Foundation.Eigenvalues
public import UMTC.Foundation.HopfNorm
public import UMTC.Foundation.Standard
import UMTC.Foundation.TraceFusion
import UMTC.Foundation.CharacterOrthogonal
import UMTC.Foundation.Rank
import UMTC.Foundation.Monodromy
import UMTC.Foundation.FusionBases
import UMTC.Foundation.NormalizeDual
import TauCeti.CategoryTheory.Monoidal.Pivotal.Braided

/-!
# Nondegeneracy implies unitarity of the normalized Hopf matrix

The two evaluations of a loop about a tensor product give the fusion
eigenvalue equation. Frobenius reciprocity makes the eigenvectors for
distinct characters orthogonal. Symmetry and the vacuum column then
fix all norms.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.Foundation

attribute [local instance] pivotalOfBalanced sphericalCategory_pivotalOfBalanced

namespace Raw.Basis.Duality

variable {A : Raw} {B : A.Basis} (D : B.Duality) (S : A.Label → A.Label → ℂ)
  (hS : D.IsHopf S)

include hS

/-- Each column diagonalizes all fusion matrices. -/
theorem hopf_eigen (i j x : A.Label) :
    (∑ k, (Fintype.card {t : A.Index // A.ch t = (i,j,k)} : ℂ) * S k x) =
      S i x / S A.unit x * S j x := by
  have hm := trace_monodromy_tensor (A.S x) (A.S j) (A.S i) _ (D.meridian_scalar S hS x i)
  have hs : TauCeti.trace ((β_ (A.S x) (A.S j ⊗ A.S i)).hom ≫
      (β_ (A.S j ⊗ A.S i) (A.S x)).hom) =
      TauCeti.trace ((β_ (A.S x) (A.S i ⊗ A.S j)).hom ≫
        (β_ (A.S i ⊗ A.S j) (A.S x)).hom) := by
    rw [trace_eq_leftTrace, trace_eq_leftTrace]
    exact Iso.leftTrace_braiding_comp_braiding_congr (Iso.refl _) (β_ (A.S i) (A.S j))
  rw [hs, D.trace_fusion S hS, hS x j, smul_smul] at hm
  have h := smul_left_injective ℂ B.unit_id_ne hm
  apply mul_left_cancel₀ D.total_ne
  simp only [D.hopf_symm S hS _ x, h, mul_left_comm D.totalC]

/-- For a normalized Hopf matrix, injectivity is equivalent to unitarity. -/
theorem hopf_unitary_iff :
    Function.Injective (Matrix.of S).mulVec ↔
      ∀ x y, ∑ s, S s x * star (S s y) = Tensor.delta x y := by
  refine ⟨fun hinj => ?_, injective_of_columns S⟩
  apply normalized_columns S A.unit (D.hopf_symm S hS) (D.hopf_ne S hS) (D.hopf_norm S hS)
  exact character_orthogonal
    (fun i j k => Fintype.card {t : A.Index // A.ch t = (i,j,k)})
    D.dual S (fun i x => S i x / S A.unit x) D.reciprocity (D.hopf_eigen S hS)
    (fun x => ⟨A.unit, D.hopf_ne S hS x⟩) (characters_separate S A.unit (D.hopf_ne S hS) hinj)

end Raw.Basis.Duality

namespace Semisimple.Sums

variable {A : Semisimple} (E : A.Sums)
  (dim : A.Label → ℝ) (hd : ∀ a, 0 < dim a)
  (htrace : ∀ a, TauCeti.trace (𝟙 (A.S a)) = (dim a : ℂ) • 𝟙 (𝟙_ A.Carrier))
  (S : A.Label → A.Label → ℂ)
  (hS : ∀ a b, TauCeti.trace ((β_ (A.S a) (A.S b)).hom ≫ (β_ (A.S b) (A.S a)).hom) =
    ((Real.sqrt (∑ i, dim i ^ 2) : ℂ) * S a b) • 𝟙 (𝟙_ A.Carrier))

include E hd htrace hS in
/-- The normalized Hopf pairing is unitary whenever it is nondegenerate. -/
theorem hopf_unitary_iff :
    Function.Injective (Matrix.of S).mulVec ↔
      ∀ x y, ∑ s, S s x * star (S s y) = Tensor.delta x y := by
  obtain ⟨D, he⟩ := E.fusionBasis.duality_of_positive dim hd htrace
  apply D.hopf_unitary_iff S
  intro a b
  unfold Raw.Basis.Duality.totalC Raw.Basis.Duality.total
  rw [he]
  exact hS a b

/-- Construct the category directly from a nonsingular Hopf pairing. -/
def ofInjective (hinj : Function.Injective (Matrix.of S).mulVec) :
    UnitaryModularCategory where
  A := A
  sums := E
  dim := dim
  dim_pos := hd
  dim_trace := htrace
  hopf := S
  hopf_trace := hS
  columns := (E.hopf_unitary_iff dim hd htrace S hS).mp hinj

end Semisimple.Sums

end UMTC.Foundation

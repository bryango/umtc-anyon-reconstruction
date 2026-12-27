module

public import UMTC.Braid.Invariance
public import UMTC.Presentation.Equivalence
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import UMTC.Braid.Composition
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Tensorator coherence in fusion paths

Rows of a path operator index its source and columns its target.
The change of basis on a fusion tree is a product of the changes at its vertices.
We use the same ambient matrix for both binary trees on three leaves.
Its restrictions to the two trees give the two sides of the associativity diagram.
-/

@[expose] public section

noncomputable section

namespace UMTC

open scoped Classical Matrix

variable {C B : Data} {n : ℕ}

/-- The matrix of the tensorator on a tree with `n` vertices. -/
def RibbonEquiv.pathMatrix (E : RibbonEquiv C B) (n : ℕ) :
    Matrix (Fin n → B.Index) (Fin n → C.Index) ℂ :=
  Matrix.of fun i j => ∏ k, E.entry (i k) (j k)

theorem Kernel.Matches.conjugation {E : RibbonEquiv C B} {x : Kernel C.Index n}
    {y : Kernel B.Index n} (h : Matches E x y) :
    E.pathMatrix n * Matrix.of x * (E.pathMatrix n)ᴴ = Matrix.of y := by
  ext i j
  have he := congrFun (congrFun h (E.basis.symm ∘ i)) (E.basis.symm ∘ j)
  simp only [← Function.comp_assoc, Equiv.self_comp_symm, Function.id_comp] at he
  rw [Matrix.of_apply, ← he]
  simp only [RibbonEquiv.pathMatrix, RibbonEquiv.entry, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Tensor.move, Finset.sum_mul,
    star_prod, Function.comp_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

namespace RibbonEquiv

variable (E : RibbonEquiv C B)

theorem pathMatrix_mul_conjTranspose (n : ℕ) :
    E.pathMatrix n * (E.pathMatrix n)ᴴ = 1 := by
  have hid (I : Type) : Matrix.of (Kernel.ident I n) = 1 := by
    ext i j
    simp [Kernel.ident, Tensor.delta, Matrix.one_apply]
  simpa only [hid, Matrix.mul_one] using (Kernel.matches_ident E n).conjugation

theorem conjTranspose_mul_pathMatrix (n : ℕ) :
    (E.pathMatrix n)ᴴ * E.pathMatrix n = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) E.basis)).mpr
    (E.pathMatrix_mul_conjTranspose n)

end RibbonEquiv

theorem Kernel.Matches.intertwines {E : RibbonEquiv C B} {x : Kernel C.Index n}
    {y : Kernel B.Index n} (h : Matches E x y) :
    E.pathMatrix n * Matrix.of x = Matrix.of y * E.pathMatrix n := by
  rw [← h.conjugation, Matrix.mul_assoc, E.conjTranspose_mul_pathMatrix, Matrix.mul_one]

namespace RibbonEquiv

variable (E : RibbonEquiv C B)

/-- The tensorator commutes with reassociation of three simple objects. -/
theorem assoc_intertwines :
    E.pathMatrix 2 * Matrix.of C.assocOp = Matrix.of B.assocOp * E.pathMatrix 2 :=
  E.assocOp_matches.intertwines

/-- The tensorator commutes with braiding of two simple objects. -/
theorem braid_intertwines :
    E.pathMatrix 1 * Matrix.of C.braidOp = Matrix.of B.braidOp * E.pathMatrix 1 :=
  E.braidOp_matches.intertwines

end RibbonEquiv

end UMTC

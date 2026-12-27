module

public import UMTC.Extraction.Definitions
import UMTC.Tensor.Unitary
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# From coherence equations to a tensor change of basis

The matrix on a path with n vertices is the product of n local matrices.
The coherence diagrams intertwine the two path operators.
Multiplying on the right by the adjoint gives precisely the action on tensors.
-/

@[expose] public section

noncomputable section

open scoped Classical Matrix

namespace UMTC.Model.VertexChange

variable {C B : UMTC.Category} {A : Comparison C B} (V : VertexChange A)
  {n : ℕ}

def mat (n : ℕ) : Matrix (Fin n → B.Index) (Fin n → C.Index) ℂ :=
  Matrix.of fun i j => ∏ k, V.U (i k) (j k)

theorem mat_orthogonal (n : ℕ) : V.mat n * (V.mat n)ᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  suffices h : (∑ k, V.mat n i k * (V.mat n)ᴴ k j) = Tensor.delta i j by
    by_cases he : i = j <;> simpa [Tensor.delta, he] using h
  rw [← Tensor.prod_delta]
  simp_rw [← V.rows]
  rw [Fintype.prod_sum]
  simp only [mat, Matrix.of_apply, Matrix.conjTranspose_apply, star_prod,
    Finset.prod_mul_distrib]

/-- Matrix equations on complete fusion paths. -/
def Commutes (x : Kernel C.Index n) (y : Kernel B.Index n) : Prop :=
  V.mat n * Matrix.of x = Matrix.of y * V.mat n

theorem conjugate {x : Kernel C.Index n} {y : Kernel B.Index n}
    (h : V.Commutes x y) (i j : Fin n → B.Index) :
    (∑ k, ∑ l, x k l * (∏ u, V.U (i u) (k u)) * ∏ v, star (V.U (j v) (l v))) = y i j := by
  have he : V.mat n * Matrix.of x * (V.mat n)ᴴ = Matrix.of y := by
    rw [show V.mat n * Matrix.of x = _ from h, Matrix.mul_assoc,
      mat_orthogonal, Matrix.mul_one]
  have hm := congrFun (congrFun he i) j
  simp only [mat, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul, star_prod] at hm
  rw [← hm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ac_rfl

theorem identity_commutes (n : ℕ) :
    V.Commutes (Kernel.ident C.Index n) (Kernel.ident B.Index n) := by
  have hid (I : Type) : Matrix.of (Kernel.ident I n) = 1 := by
    ext i j
    simp [Kernel.ident, Tensor.delta, Matrix.one_apply]
  rw [Commutes, hid, hid, Matrix.mul_one, Matrix.one_mul]

theorem braid_commutes
    (h : ∀ (i : B.Index) (j : C.Index), (∑ k, V.U i k * C.r k j) =
      ∑ k, B.r i k * V.U k j) : V.Commutes C.braidOp B.braidOp := by
  unfold Commutes
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← (Equiv.funUnique (Fin 1) C.Index).symm.sum_comp,
    ← (Equiv.funUnique (Fin 1) B.Index).symm.sum_comp]
  have e (I : Type) (f : Fin 1 → I) : f = ![f 0] := by
    funext a
    rw [Subsingleton.elim a 0]
    rfl
  have he (I : Type) (k : I) : (Equiv.funUnique (Fin 1) I).symm k = ![k] := by
    funext a
    rw [Subsingleton.elim a 0]
    rfl
  rw [e _ i, e _ j]
  simpa only [Data.r, he, mat, Matrix.of_apply, Fin.prod_univ_one, Matrix.cons_val_zero]
    using h (i 0) (j 0)

theorem assoc_commutes
    (h : ∀ (i j : B.Index) (k l : C.Index),
      (∑ a, ∑ b, V.U i a * V.U j b * C.f a b k l) =
      ∑ a, ∑ b, B.f i j a b * (V.U a k * V.U b l)) :
    V.Commutes C.assocOp B.assocOp := by
  unfold Commutes
  ext i j
  have e (I : Type) (f : Fin 2 → I) : f = ![f 0, f 1] := by
    funext a
    refine Fin.cases ?_ (fun b => ?_) a
    · rfl
    rw [Subsingleton.elim b 0]
    rfl
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← (finTwoArrowEquiv C.Index).symm.sum_comp, ← (finTwoArrowEquiv B.Index).symm.sum_comp,
    Fintype.sum_prod_type, Fintype.sum_prod_type, e _ i, e _ j]
  simp only [mat, Matrix.of_apply, Fin.prod_univ_two]
  exact h (i 0) (i 1) (j 0) (j 1)

end UMTC.Model.VertexChange

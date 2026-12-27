module

public import UMTC.Braid.Kernel
import UMTC.Tensor.Unitary
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Changes of fusion bases on a product of paths

The tensor product of the basis changes acts by unitary conjugation.
Composition, adjoint and trace therefore commute with relabeling.
-/

public section

noncomputable section

namespace UMTC.Kernel

open scoped Classical Matrix

variable {C B : Data} {n : ℕ} {E : RibbonEquiv C B}
  {x y : Kernel C.Index n} {x' y' : Kernel B.Index n}

private def change (E : RibbonEquiv C B) (n : ℕ) :
    Matrix (Fin n → C.Index) (Fin n → C.Index) ℂ :=
  Matrix.of fun i j => ∏ k, E.U (i k) (j k)

private def pull (E : RibbonEquiv C B) (x' : Kernel B.Index n) :
    Matrix (Fin n → C.Index) (Fin n → C.Index) ℂ :=
  Matrix.of fun i j => x' (E.basis ∘ i) (E.basis ∘ j)

private theorem change_isometry (E : RibbonEquiv C B) (n : ℕ) :
    (change E n)ᴴ * change E n = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hd : (if i = j then (1 : ℂ) else 0) = ∏ k, Tensor.delta (j k) (i k) := by
    rw [Tensor.prod_delta]; simp [Tensor.delta, eq_comm]
  rw [hd]
  simp_rw [← E.unitary.2]
  rw [Fintype.prod_sum]
  simp only [change, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod,
    Finset.prod_mul_distrib, mul_comm]

private theorem matches_iff :
    Matches E x x' ↔ change E n * Matrix.of x * (change E n)ᴴ = pull E x' := by
  have h : change E n * Matrix.of x * (change E n)ᴴ = Matrix.of (Tensor.move E.U x) := by
    ext i j
    simp only [change, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Tensor.move, Finset.sum_mul, star_prod]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => by ac_rfl
  rw [h, pull, Equiv.apply_eq_iff_eq]
  rfl

theorem matches_ident (E : RibbonEquiv C B) (n : ℕ) :
    Matches E (ident C.Index n) (ident B.Index n) := by
  have h : Matrix.of (ident C.Index n) = 1 := by
    ext i j
    simp [ident, Tensor.delta, Matrix.one_apply]
  have h' : pull E (ident B.Index n) = 1 := by
    ext i j
    have he : E.basis ∘ i = E.basis ∘ j ↔ i = j :=
      (Equiv.arrowCongr (Equiv.refl (Fin n)) E.basis).injective.eq_iff
    simp only [pull, Matrix.of_apply, ident, Tensor.delta, he, Matrix.one_apply]
  rw [matches_iff, h, h', Matrix.mul_one]
  exact mul_eq_one_comm.mp (change_isometry E n)

theorem Matches.comp (hx : Matches E x x') (hy : Matches E y y') :
    Matches E (Kernel.comp x y) (Kernel.comp x' y') := by
  have h : pull E (Kernel.comp x' y') = pull E x' * pull E y' := by
    ext i j
    rw [Matrix.mul_apply]
    symm
    exact Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) E.basis) _ _ fun _ => rfl
  have hxy : Matrix.of (Kernel.comp x y) = Matrix.of x * Matrix.of y := rfl
  rw [matches_iff, hxy, h, ← matches_iff.mp hx, ← matches_iff.mp hy]
  simp only [← Matrix.mul_assoc]
  rw [Matrix.mul_assoc _ (change E n)ᴴ _, change_isometry, Matrix.mul_one]

theorem Matches.adj (hx : Matches E x x') :
    Matches E (Tensor.adj x) (Tensor.adj x') := by
  unfold Matches at *
  rw [Tensor.move_adj, hx]
  rfl

theorem Matches.tr (hx : Matches E x x') : tr x = Kernel.tr x' := by
  have h : (pull E x').trace = Kernel.tr x' :=
    Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin n)) E.basis) _ _ fun _ => rfl
  rw [← h, ← matches_iff.mp hx, Matrix.trace_mul_cycle, change_isometry, Matrix.one_mul]
  rfl

end UMTC.Kernel

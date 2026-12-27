module

public import UMTC.Tensor.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Changes of basis for mixed tensors

The tensor with one positive and one negative port represents the inner product.
Preserving this tensor characterizes unitary matrices.
-/

public section

namespace UMTC.Tensor

open scoped Classical

variable {I : Type} {p q : ℕ}

theorem prod_delta {A : Type} [Fintype A] (a b : A → I) :
    (∏ u, delta (a u) (b u)) = delta a b := by
  simp only [delta, Fintype.prod_boole, funext_iff]

@[simp] theorem star_delta (a b : I) : star (delta a b) = delta a b := by
  simp [delta, apply_ite star]

variable [Fintype I]

theorem move_delta (x : Tensor I p q) : move (delta : I → I → ℂ) x = x := by
  funext a b
  simp only [move, star_delta, prod_delta]
  simp [delta, mul_ite]

theorem move_adj (U : I → I → ℂ) (x : Tensor I p q) :
    move U (adj x) = adj (move U x) := by
  funext a b
  simp only [move, adj, star_sum, star_mul, star_prod, star_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

theorem move_smul (c : ℂ) (U : I → I → ℂ) (x : Tensor I p q)
    (a : Fin p → I) (b : Fin q → I) :
    move (fun i j => c * U i j) x a b = (c ^ p * star c ^ q) * move U x a b := by
  simp only [move, star_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ac_rfl

theorem move_sum {K : Type} [Fintype K] (U : I → I → ℂ) (x : K → Tensor I p q) :
    move U (∑ k, x k) = ∑ k, move U (x k) := by
  funext a b
  simp only [move, Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun k i => ∑ j, x k i j * (∏ u, U (a u) (i u)) *
    ∏ v, star (U (b v) (j v)))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem move_one_apply (U : I → I → ℂ) (a b : Fin 1 → I) :
    move U (one I) a b = ∑ i, U (a 0) i * star (U (b 0) i) := by
  unfold move one
  rw [← (Equiv.funUnique (Fin 1) I).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (Equiv.funUnique (Fin 1) I).symm.sum_comp]
  rw [Fintype.sum_eq_single i]
  · simp [Equiv.funUnique, Equiv.piUnique, delta]
  · intro j hj
    simp [Equiv.funUnique, Equiv.piUnique, delta, Ne.symm hj]

theorem isUnitary_of_move_one {U : I → I → ℂ} (h : move U (one I) = one I) :
    IsUnitary U := by
  have rows : ∀ a b, ∑ i, U a i * star (U b i) = delta a b := by
    intro a b
    rw [← move_one_apply U (fun _ => a) (fun _ => b), h]
    rfl
  refine ⟨rows, ?_⟩
  let A : Matrix I I ℂ := Matrix.of U
  let B : Matrix I I ℂ := Matrix.of fun i j => star (U j i)
  have hab : A * B = 1 := by
    ext a b
    simpa only [Matrix.mul_apply, A, B, Matrix.of_apply, Matrix.one_apply, delta]
      using rows a b
  have hba : B * A = 1 := mul_eq_one_comm.mp hab
  intro i j
  simpa only [Matrix.mul_apply, A, B, Matrix.of_apply, Matrix.one_apply, delta,
    mul_comm, eq_comm] using congrArg (fun M : Matrix I I ℂ => M j i) hba

theorem move_one_of_isUnitary {U : I → I → ℂ} (h : IsUnitary U) :
    move U (one I) = one I := by
  funext a b
  exact (move_one_apply U a b).trans (h.1 (a 0) (b 0))

end UMTC.Tensor

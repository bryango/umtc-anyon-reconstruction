module

public import UMTC.Presentation.Reciprocity
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators

/-!
# The framing anomaly is a phase

On the positive dimension vector, the operator T S T acts by the anomaly.
Its unitarity therefore fixes the modulus, leaving the phase unrestricted.
-/

public section

namespace UMTC

open scoped Classical

/-- Orthogonality of the columns of the Hopf matrix gives Parseval's identity. -/
theorem Data.Modular.parseval {C : Data} (h : C.Modular) (v : C.Label → ℂ) :
    (∑ i, (∑ j, C.S i j * v j) * star (∑ k, C.S i k * v k)) =
      ∑ j, v j * star (v j) := by
  simp only [star_sum, star_mul', Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  calc
    _ = ∑ k, (∑ i, C.S i j * star (C.S i k)) * (v j * star (v k)) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => mul_mul_mul_comm _ _ _ _
    _ = v j * star (v j) := by
      simp_rw [h.columns]
      simp [Tensor.delta, ite_mul]

namespace Category

variable (C : Category)

/-- The dimension vector is an eigenvector of T S T. -/
theorem twist_S_twist_dim (i : C.Label) :
    (∑ j, C.S i j * (C.d j * C.twist j)) * C.twist i = C.anomaly * C.d i := by
  have ht (a : C.Label) : C.twist a ≠ 0 :=
    left_ne_zero_of_mul_eq_one (C.coherent.ribbon.twist_unitary a)
  apply mul_right_cancel₀ C.D_ne
  rw [mul_assoc, Finset.sum_mul]
  calc
    _ = ∑ j, (∑ k, (C.mult (i, j, k) : ℂ) * C.d k * C.twist k) * C.d j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      have hn := mul_ne_zero (mul_ne_zero C.D_ne (ht i)) (ht j)
      rw [← div_mul_cancel₀ (∑ k, (C.mult (i, j, k) : ℂ) * C.d k * C.twist k) hn, Data.S]
      ac_rfl
    _ = ∑ k, (∑ j, (C.mult (i, j, k) : ℂ) * C.d j) * (C.d k * C.twist k) := by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ac_rfl
    _ = (∑ k, C.d k ^ 2 * C.twist k) * C.d i := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [C.weighted_mult, sq]
      ac_rfl
    _ = C.anomaly * C.d i * C.D := by
      rw [mul_right_comm C.anomaly, Data.anomaly, div_mul_cancel₀ _ C.D_ne]

/-- The normalized Gauss sum is unitary, without a choice of its phase. -/
theorem anomaly_unitary : C.anomaly * star C.anomaly = 1 := by
  have ht (z : ℂ) (i : C.Label) :
      z * C.twist i * star (z * C.twist i) = z * star z := by
    rw [star_mul', mul_mul_mul_comm, C.coherent.ribbon.twist_unitary, mul_one]
  have hd (i : C.Label) : star (C.d i) = C.d i := by simp [Data.d, Complex.star_def]
  apply mul_right_cancel₀ (pow_ne_zero 2 C.D_ne)
  rw [one_mul]
  calc
    _ = ∑ i, C.anomaly * C.d i * star (C.anomaly * C.d i) := by
      rw [← C.sum_d_sq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_mul', hd, sq, mul_mul_mul_comm]
    _ = ∑ i, (∑ j, C.S i j * (C.d j * C.twist j)) *
        star (∑ j, C.S i j * (C.d j * C.twist j)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← C.twist_S_twist_dim, ht]
    _ = ∑ j, C.d j * C.twist j * star (C.d j * C.twist j) :=
      C.coherent.modular.parseval (fun j => C.d j * C.twist j)
    _ = C.D ^ 2 := by
      simp_rw [ht, hd, ← sq]
      exact C.sum_d_sq

theorem anomaly_ne : C.anomaly ≠ 0 :=
  left_ne_zero_of_mul_eq_one C.anomaly_unitary

theorem gauss_sum_ne_zero : (∑ i, C.d i ^ 2 * C.twist i) ≠ 0 :=
  fun he => Category.anomaly_ne C (by rw [Data.anomaly, he, zero_div])

end Category

end UMTC

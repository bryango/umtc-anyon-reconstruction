module

public import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Star.BigOperators

/-!
# Orthogonality of the fusion characters

Frobenius reciprocity makes the fusion matrix of the dual label the adjoint
of the original matrix. The same identity on a single nonzero eigenvector
gives conjugate eigenvalues. Distinct characters then have orthogonal columns.
-/

public section

namespace UMTC.Foundation

variable {I : Type} [Fintype I] (N : I → I → I → ℕ) (dual : I → I) (S χ : I → I → ℂ)
  (hrec : ∀ i j k, N i j k = N (dual i) k j)
  (he : ∀ i j x, (∑ k, (N i j k : ℂ) * S k x) = χ i x * S j x)
  (hn : ∀ x, ∃ i, S i x ≠ 0)

include hrec he in
private theorem character_pairing (i x y : I) :
    χ i x * (∑ s, S s x * star (S s y)) =
      star (χ (dual i) y) * (∑ s, S s x * star (S s y)) := by
  calc
    _ = ∑ j, ∑ k, (N i j k : ℂ) * S k x * star (S j y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul, he, mul_assoc]
    _ = ∑ k, S k x * star (∑ j, (N (dual i) k j : ℂ) * S j y) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hrec i j k, star_mul', star_natCast, mul_comm _ (S k x), mul_assoc]
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [he, star_mul', mul_left_comm]

include hrec he hn in
/-- Conjugating a fusion character agrees with evaluating it on the dual label. -/
theorem character_dual (i y : I) : χ i y = star (χ (dual i) y) := by
  apply mul_right_cancel₀ _ (character_pairing N dual S χ hrec he i y y)
  obtain ⟨j, hj⟩ := hn y
  simp only [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum]
  exact Complex.ofReal_ne_zero.mpr (Finset.sum_pos' (fun k _ => Complex.normSq_nonneg (S k y))
    ⟨j, Finset.mem_univ _, Complex.normSq_pos.mpr hj⟩).ne'

include hrec he hn in
/-- The columns of a simultaneous eigenbasis for distinct fusion characters are orthogonal. -/
theorem character_orthogonal
    (hsep : ∀ x y, (∀ i, χ i x = χ i y) → x = y)
    (x y : I) (hxy : x ≠ y) : ∑ s, S s x * star (S s y) = 0 := by
  by_contra h
  apply hxy
  apply hsep x y
  intro i
  exact (mul_right_cancel₀ h (character_pairing N dual S χ hrec he i x y)).trans
    (character_dual N dual S χ hrec he hn i y).symm

end UMTC.Foundation

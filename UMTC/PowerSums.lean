module

public import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Extrapolating a finite power sum

When all bases are nonzero the first n positive powers determine
the constant moment of a sum of n exponentials.
The factors need not have finite order or be distinct.
-/

public section

namespace UMTC

open scoped Classical

private theorem sum_zero_of_positive_powers {A : Type} (x : A → ℂ) (hx : ∀ i, x i ≠ 0)
    (s : Finset A) (u : A → ℂ)
    (h : ∀ p : ℕ, 0 < p → p ≤ s.card → ∑ i ∈ s, u i * x i ^ p = 0) :
    ∑ i ∈ s, u i = 0 := by
  induction s using Finset.induction_on generalizing u with
  | empty => simp
  | @insert i s hi ih =>
    have hs := Finset.card_insert_of_notMem hi
    have step (p : ℕ) (hp : 0 < p) (hp' : p ≤ s.card) :
        ∑ j ∈ s, u j * (x j - x i) * x j ^ p = 0 := by
      have expand (j : A) :
          u j * (x j - x i) * x j ^ p =
            u j * x j ^ (p+1) - u j * x j ^ p * x i := by
        rw [pow_succ]
        ring
      calc
        _ = ∑ j ∈ insert i s, u j * (x j - x i) * x j ^ p := by
          rw [Finset.sum_insert hi]; simp
        _ = 0 := by
          simp only [expand, Finset.sum_sub_distrib, ← Finset.sum_mul]
          rw [h (p+1) (by omega) (by omega), h p hp (by omega)]
          simp
    have he := ih (fun j => u j * (x j - x i)) step
    have hz : ∑ j ∈ insert i s, u j * (x j - x i) = 0 := by
      rw [Finset.sum_insert hi, he]
      simp
    have h1 := h 1 one_pos (by omega)
    simp only [pow_one] at h1
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h1, zero_sub,
      neg_eq_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_right (hx i)

/-- Matching positive powers suffice to recover the missing zeroth power. -/
theorem sum_eq_of_positive_powers {A B : Type} [Fintype A] [Fintype B]
    (x : A → ℂ) (y : B → ℂ) (hx : ∀ i, x i ≠ 0) (hy : ∀ j, y j ≠ 0)
    (u : A → ℂ) (v : B → ℂ)
    (h : ∀ p : ℕ, 0 < p → p ≤ Fintype.card A + Fintype.card B →
      (∑ i, u i * x i ^ p) = ∑ j, v j * y j ^ p) :
    ∑ i, u i = ∑ j, v j := by
  have hn : ∀ i, Sum.elim x y i ≠ 0 := by
    rintro (i | j)
    · exact hx i
    · exact hy j
  have he := sum_zero_of_positive_powers (Sum.elim x y) hn Finset.univ
    (Sum.elim u (fun j => -v j))
  simp only [Finset.card_univ, Fintype.card_sum, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, neg_mul, Finset.sum_neg_distrib,
    ← sub_eq_add_neg, sub_eq_zero] at he
  exact he h

end UMTC

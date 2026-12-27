module

public import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Joining two cycles by a crossing

Interchanging the targets of two strands in different components joins
those components and preserves every existing connection.
-/

public section

namespace UMTC.Slide

variable {ι : Type} [Finite ι]

/-- Follow the first cycle up to the strand entering x. After the crossing,
that strand runs to y. All earlier connections remain available. -/
theorem merge_cycles (σ φ : Equiv.Perm ι) (x y : ι) (h : ¬σ.SameCycle x y)
    (hx : ∀ p, σ p = x → φ p = y) (hy : ∀ p, σ p = y → φ p = x)
    (ho : ∀ p, σ p ≠ x → σ p ≠ y → φ p = σ p) :
    φ.SameCycle x y ∧ ∀ p q, σ.SameCycle p q → φ.SameCycle p q := by
  have reaches : ∀ n : ℕ, ∀ p, σ.SameCycle x p → (σ ^ n) (σ p) = x → φ.SameCycle p y := by
    intro n
    induction n with
    | zero =>
      intro p _ hp
      rw [← hx p hp]
      exact Equiv.Perm.SameCycle.rfl.apply_right
    | succ n ih =>
      intro p hp he
      by_cases e : σ p = x
      · rw [← hx p e]
        exact Equiv.Perm.SameCycle.rfl.apply_right
      have ey : σ p ≠ y := by
        rintro rfl
        exact h hp.apply_right
      rw [pow_succ, Equiv.Perm.mul_apply] at he
      apply Equiv.Perm.SameCycle.of_apply_left
      rw [ho p e ey]
      exact ih _ hp.apply_right he
  obtain ⟨n,hn⟩ := (Equiv.Perm.SameCycle.refl σ x).apply_left.exists_nat_pow_eq
  have merged := reaches n x .rfl hn
  have step (p : ι) : φ.SameCycle p (σ p) := by
    apply Equiv.Perm.SameCycle.of_apply_left
    by_cases e : σ p = x
    · rw [e, hx p e]
      exact merged.symm
    by_cases d : σ p = y
    · rw [d, hy p d]
      exact merged
    rw [ho p e d]
  refine ⟨merged, ?_⟩
  intro p q hpq
  obtain ⟨m,rfl⟩ := hpq.exists_nat_pow_eq
  clear hpq
  induction m with
  | zero => exact .rfl
  | succ m ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact ih.trans (step _)

end UMTC.Slide

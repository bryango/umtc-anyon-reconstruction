module

public import UMTC.Surgery.Moments
public import UMTC.Presentation.Category
import UMTC.Presentation.Normalization
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Summing dual pairs of labels

A duality test on each pair restricts the two independent assignments to
the graph of the duality involution. The two base-circle weights and the
test together give the positive factor `D * d i ^ 2` at each label.
-/

public section

noncomputable section

namespace UMTC

open scoped Classical

variable (C : UMTC.Category) {A : Type} [Fintype A]

private theorem Category.dual_pair_weight (i : C.Label) :
    (C.d i / C.D * C.d i) * (C.d i / C.D * C.d i) *
      (C.D * (C.D / C.d i) ^ 2) = C.D * C.d i ^ 2 := by
  have hc : C.d i / C.D * (C.D / C.d i) = 1 :=
    (div_mul_div_cancel₀ C.D_ne).trans (div_self (C.d_ne i))
  calc
    _ = (C.d i / C.D * (C.D / C.d i)) ^ 2 * (C.D * C.d i ^ 2) := by
      simp only [sq]
      ac_rfl
    _ = _ := by rw [hc, one_pow, one_mul]

/-- Sum over the original labels after imposing one duality test per pair. -/
theorem Category.sum_dual_weights (G : (A ⊕ A → C.Label) → ℂ) :
    (∑ ρ : A ⊕ A → C.Label, (C.weight ρ : ℂ) *
      ((∏ a : A, if ρ (.inr a) = C.duality.dual (ρ (.inl a))
        then C.D * (C.D / C.d (ρ (.inl a))) ^ 2 else 0) * G ρ)) =
    ∑ σ : A → C.Label, (∏ a : A, C.D * C.d (σ a) ^ 2) *
      G (Sum.elim σ (C.duality.dual ∘ σ)) := by
  let assign (σ : A → C.Label) := Sum.elim σ (C.duality.dual ∘ σ)
  have hinj : Function.Injective assign :=
    fun _ _ h => funext fun a => congrFun h (.inl a)
  symm
  refine Fintype.sum_of_injective assign hinj _ _ ?_ ?_
  · intro ρ hρ
    apply mul_eq_zero_of_right
    apply mul_eq_zero_of_left
    by_contra h
    refine hρ ⟨ρ ∘ Sum.inl, ?_⟩
    funext x
    cases x with
    | inl => rfl
    | inr a =>
      symm
      by_contra ha
      apply h
      apply Finset.prod_eq_zero (Finset.mem_univ a)
      exact ite_eq_right ha
  · intro σ
    have hw (ρ : A ⊕ A → C.Label) :
        (C.weight ρ : ℂ) = ∏ a, C.d (ρ a) / C.D * C.d (ρ a) := by
      simp only [Data.weight, Data.d, Data.D, Complex.ofReal_prod, Complex.ofReal_mul,
        Complex.ofReal_div]
    rw [hw, Fintype.prod_sum_type, ← mul_assoc]
    simp only [assign, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, ite_true,
      C.coherent.ribbon.dual_dim, ← Finset.prod_mul_distrib, C.dual_pair_weight]

end UMTC

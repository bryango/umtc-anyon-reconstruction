module

public import UMTC.Detection.Matching
public import UMTC.Detection.Elements
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Simple data from upward braid closures

The one-strand meridian singles out the unit. On three strands the
vacuum rank is a fusion multiplicity with the last strand dualized.
The ribbon trace of one crossing gives the twist.
-/

public section

namespace UMTC.Circuit.Test.Matching

open scoped Classical

variable {C B : UMTC.Category}

section

variable {ρ : C.Label → B.Label} (h : Matching C B ρ)

include h

/-- The matched colors exhaust the sum of all squared quantum dimensions.
Strict positivity rules out a missing color. -/
theorem surjective : Function.Surjective ρ := by
  intro b
  by_contra hn
  have hf : b ∉ Finset.univ.image ρ := by
    exact fun hb => hn (by obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hb; exact ⟨a,rfl⟩)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun a => B.dim a ^ 2)
    (Finset.subset_univ (insert b (Finset.univ.image ρ))) (fun a _ _ => sq_nonneg _)
  have he : C.total = B.total := Complex.ofReal_injective h.total
  rw [Finset.sum_insert hf, Finset.sum_image h.injective.injOn] at hle
  simp only [← h.dim, C.total_sq, he, B.total_sq] at hle
  exact (not_lt_of_ge hle) (lt_add_of_pos_left _ (pow_pos (B.dim_pos b) 2))

theorem bijective : Function.Bijective ρ := ⟨h.injective, h.surjective⟩

theorem unit : ρ C.unit = B.unit := by
  have hm := h.value (vacuum C.unit)
  rw [value_vacuum, value_vacuum, id_eq, Tensor.delta, ite_eq_left rfl,
    mul_one, Tensor.delta] at hm
  by_contra hne
  rw [ite_eq_right (Ne.symm hne), mul_zero] at hm
  exact C.D_ne hm

theorem twist (a : C.Label) : C.twist a = B.twist (ρ a) := by
  have hm := h.value (selfCross a)
  rw [value_selfCross, value_selfCross, id_eq, h.d] at hm
  exact mul_left_cancel₀ (B.d_ne _) hm

theorem mult (a b c : C.Label) : C.mult (a,b,c) = B.mult (ρ a,ρ b,ρ c) := by
  have hm := h.value (triple a b (C.duality.dual c))
  rw [value_triple, value_triple, id_eq, id_eq, id_eq, h.dual,
    C.coherent.ribbon.dual_dual, B.coherent.ribbon.dual_dual, h.total] at hm
  exact Nat.cast_injective (R := ℂ) (mul_left_cancel₀ B.D_ne hm)

end

private theorem index_sum (C : UMTC.Category) :
    Fintype.card C.Index = ∑ t, C.mult t := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv C.channel), Fintype.card_sigma]
  rfl

theorem index_card {ρ : C.Label ≃ B.Label} (h : Matching C B ρ) :
    Fintype.card C.Index = Fintype.card B.Index := by
  rw [index_sum, index_sum]
  refine Fintype.sum_equiv (ρ.prodCongr (ρ.prodCongr ρ)) _ _ ?_
  rintro ⟨a,b,c⟩
  exact h.mult a b c

end UMTC.Circuit.Test.Matching

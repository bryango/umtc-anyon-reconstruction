module

public import UMTC.Surgery.Diagrams
import UMTC.Tensor.Invariance
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Evaluation after cutting surgery meridians

Each local spherical trace introduces an output dimension.
Each tube contributes the reciprocal dimension from the bent basis
and one total dimension from its Kirby meridian.
The same formula applies to a tube encircling two strands of a band.
-/

@[expose] public section

noncomputable section

namespace UMTC

open scoped Classical

namespace Network

variable {A : Type} (N : Network A) (C : Data) (ρ : A → C.Label)

def factor : ℂ :=
  (∏ k, C.d (ρ (N.word k).1.output)) *
  ∏ p : Wiring.Out N.word, C.tube (ρ (Wiring.src N.word p).2.2)

theorem factor_ne (h : C.Modular) : N.factor C ρ ≠ 0 :=
  mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun _ _ => C.d_ne _)
    (Finset.prod_ne_zero_iff.mpr fun _ _ => C.tube_ne h _)

theorem close_eq : N.close C ρ = N.factor C ρ * N.contraction C ρ := by
  unfold close graph factor contraction
  rw [Signature.contract_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr (by ext; simp) fun v _ => ?_
  rw [Finset.prod_mul_distrib]
  unfold Signature.coeff
  ac_rfl

end Network

namespace Piece

variable {A : Type} (C : Data) (ρ : A → C.Label) (h : C.Modular)

include h

theorem bands_ne (l : List A) : bands C ρ l ≠ 0 := by
  induction l with
  | nil => simp [bands]
  | cons a l ih => exact mul_ne_zero (C.tube_ne h (ρ a)) ih

theorem vacuum_value (a : A) :
    value C ρ (.vacuum a) = if C.unit = ρ a then C.D else 0 := by
  rw [value, C.encircled_eq h]
  split <;> simp

theorem cylinder_value (a b : A) :
    value C ρ (.cylinder a b) = if ρ a = ρ b then C.D else 0 := by
  rw [value, C.encircled_eq h, h.left_unit]
  by_cases he : ρ a = ρ b <;> simp [he, Ne.symm]

theorem pants_value (a b c : A) :
    value C ρ (.pants a b c) = C.D * (C.mult (ρ a, ρ b, ρ c) : ℂ) := by
  rw [value, C.encircled_eq h]
  simp [h.left_unit, mul_ite]

theorem cylinder_self (a : A) :
    observe C ρ (.cylinder a a) = C.D * ((C.D / C.d (ρ a)) ^ 2) := by
  simp [observe, cylinder_value C ρ h, bands, marks, C.tube_eq h, sq]

end Piece

end UMTC

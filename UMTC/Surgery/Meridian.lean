module

public import UMTC.Presentation.Normalization
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The Kirby meridian

In the normalization used here the Kirby color is
the sum of the simple objects weighted by their quantum dimensions.
A surgery component also contributes one inverse total dimension.
After this normalization a meridian around a cable acts as the total
dimension times the orthogonal projection onto the vacuum channel.
-/

@[expose] public section

noncomputable section

namespace UMTC

open scoped Classical

namespace Data

variable (C : Data)

/-- Normalized Hopf pairing, evaluated by the balancing equation. -/
def S (a b : C.Label) : ℂ :=
  (∑ c, (C.mult (a, b, c) : ℂ) * C.d c * C.twist c) /
    (C.D * C.twist a * C.twist b)

/-- Modularity and the tensor unit in a basis of simple objects. -/
structure Modular : Prop where
  vacuum : ∀ a, C.S a C.unit = C.d a / C.D
  columns : ∀ x y, ∑ s, C.S s x * star (C.S s y) = Tensor.delta x y
  unit_dim : C.d C.unit = 1
  left_unit : ∀ a b, C.mult (C.unit, a, b) = if a = b then 1 else 0

theorem Modular.twist_ne {C : Data} (h : C.Modular) (a : C.Label) : C.twist a ≠ 0 := by
  intro hz
  apply div_ne_zero (C.d_ne a) C.D_ne
  rw [← h.vacuum, S, hz, mul_zero, zero_mul, div_zero]

/-- A meridian with simple color `s` around a strand of total charge `x`. -/
def loop (s x : C.Label) : ℂ := C.D * C.S s x / C.d x

/-- Sum over the color of one surgery meridian. -/
def kirby (x : C.Label) : ℂ := ∑ s, C.d s / C.D * C.loop s x

theorem kirby_eq (h : C.Modular) (x : C.Label) :
    C.kirby x = if x = C.unit then C.D else 0 := by
  calc
    _ = C.D / C.d x * ∑ s, C.S s x * star (C.S s C.unit) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [h.vacuum]
      have hr : star (C.d s / C.D) = C.d s / C.D := by
        simp [d, D, Complex.star_def]
      rw [hr, loop]
      ring
    _ = _ := by
      rw [h.columns]
      by_cases hx : x = C.unit <;> simp [Tensor.delta, hx, h.unit_dim]

/-- The rest of the diagram may depend arbitrarily on the intermediate charge. -/
theorem cut (h : C.Modular) (f : C.Label → ℂ) :
    (∑ x, C.kirby x * f x) = C.D * f C.unit := by
  simp [C.kirby_eq h, ite_mul]

/-- A closed cable with `m x` copies of each charge `x`. -/
def encircled (m : C.Label → ℕ) : ℂ :=
  ∑ x, C.kirby x * ((m x : ℂ) * C.d x)

theorem encircled_eq (h : C.Modular) (m : C.Label → ℕ) :
    C.encircled m = C.D * (m C.unit : ℂ) := by
  rw [encircled, C.cut h, h.unit_dim, mul_one]

/-- A meridian on a tube with bent output `c`.
The coevaluation used to bend the trivalent vertex has norm squared `d c`. -/
def tube (c : C.Label) : ℂ := C.kirby C.unit / C.d c

theorem tube_eq (h : C.Modular) (c : C.Label) : C.tube c = C.D / C.d c := by
  simp [tube, C.kirby_eq h]

theorem tube_ne (h : C.Modular) (c : C.Label) : C.tube c ≠ 0 := by
  rw [C.tube_eq h]
  exact div_ne_zero C.D_ne (C.d_ne c)

end Data

end UMTC

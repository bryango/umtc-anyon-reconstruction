module

public import UMTC.Braid.Definitions
public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.FunProp

/-!
# An elementary geometric braid

A crossing interchanges the horizontal positions of two neighbors.
The signed displacement in the second coordinate separates the two
strands, growing linearly up to the midpoint and then decreasing.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.Artin

variable {n : ℕ}

/-- Standard positions of the strands on a horizontal line. -/
def base (i : Fin n) : ℝ × ℝ := (i.val, 0)

/-- Piecewise linear strands of a signed Artin generator. -/
def cross (g : Crossing n) (i : Fin n) (t : unitInterval) : ℝ × ℝ :=
  ((i.val : ℝ) + (t : ℝ) * ((g.swap i).val - (i.val : ℝ)),
    (if g.inverse then (-1 : ℝ) else 1) * ((g.swap i).val - (i.val : ℝ)) *
      min (t : ℝ) (1 - (t : ℝ)))

theorem cross_continuous (g : Crossing n) (i : Fin n) : Continuous (cross g i) := by
  unfold cross
  fun_prop

@[simp] theorem cross_start (g : Crossing n) (i : Fin n) : cross g i 0 = base i := by
  simp [cross, base]

@[simp] theorem cross_finish (g : Crossing n) (i : Fin n) : cross g i 1 = base (g.swap i) := by
  simp [cross, base]

theorem base_injective : Function.Injective (base (n := n)) := by
  intro i j h
  exact Fin.ext (Nat.cast_injective (R := ℝ) (congrArg Prod.fst h))

/-- In the open interval the second coordinate determines the displacement.
Subtracting its horizontal contribution then recovers the starting point. -/
theorem cross_injective (g : Crossing n) (t : unitInterval) :
    Function.Injective (fun i => cross g i t) := by
  rcases t.property.1.eq_or_lt with h | h
  · have hz : t = 0 := Subtype.ext h.symm
    simpa only [hz, cross_start] using (base_injective (n := n))
  rcases t.property.2.eq_or_lt with k | k
  · have ho : t = 1 := Subtype.ext k
    simpa only [ho, cross_finish, Function.comp_def] using (base_injective.comp g.swap.injective)
  have ht : 0 < min (t : ℝ) (1 - (t : ℝ)) := lt_min h (sub_pos.mpr k)
  have hs : (if g.inverse then (-1 : ℝ) else 1) ≠ 0 := by split <;> simp
  intro i j hij
  obtain ⟨hx, hy⟩ := Prod.mk.inj hij
  have hd := mul_left_cancel₀ hs (mul_right_cancel₀ ht.ne' hy)
  rw [hd] at hx
  exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel hx))

end UMTC.Embedding.Artin

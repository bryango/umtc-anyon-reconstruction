module

public import UMTC.Topology.BasicInputs
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Algebra.Group.ZPow

/-!
# A circle map with a real lift has zero winding

Two lifts along the universal cover differ by a constant.
A periodic lift thus forces the linear lift to be periodic as well.
-/

public section

namespace UMTC.Topology

open UMTC.Embedding

/-- Multiplication by an integer on the circle has a real lift only in degree zero. -/
theorem multiple_lift_zero (n : ℤ) (g : Loop → ℝ) (hg : Continuous g)
    (he : ∀ t : Loop, (g t : Loop) = n • t) : n = 0 := by
  let d (x : ℝ) := g (x : Loop) - n • x
  have hd : Continuous d :=
    (hg.comp (AddCircle.continuous_mk' (1 : ℝ))).sub (continuous_zsmul n)
  have hz (x : ℝ) : (d x : Loop) = 0 := by
    dsimp only [d]
    rw [AddCircle.coe_sub, he, AddCircle.coe_zsmul, sub_self]
  have h := (AddCircle.isCoveringMap_coe (1 : ℝ)).const_of_comp hd
    (fun x y => (hz x).trans (hz y).symm) 1 0
  dsimp only [d] at h
  rw [AddCircle.coe_period, AddCircle.coe_zero, smul_zero, sub_zero,
    sub_eq_self, zsmul_eq_mul, mul_one] at h
  exact Int.cast_eq_zero.mp h

end UMTC.Topology

module

public import UMTC.Circuit.Test
public import UMTC.Presentation.Normalization
import UMTC.Probe.Pair
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Two strands detect the duality involution

For two upward strands the meridian sees a vacuum summand exactly on dual
pairs. The weights of the two separate cycles together with the two probes
then measure the inverse square of the dimension.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace UMTC.Circuit.Test

variable {A : Type}

def dualTest (a b : A) : Test A :=
  ⟨.pair (.leaf a) (.leaf b), .meridian _⟩

variable (C : UMTC.Category) (ρ : A → C.Label)

theorem value_dualTest (a b : A) :
    (dualTest a b).value C ρ =
      if ρ b = C.duality.dual (ρ a) then C.D else 0 :=
  Model.qtrace_kirby_pair C (ρ a) (ρ b)

private theorem cycleWeight_dualTest (a b : A) :
    (dualTest a b).cycleWeight C ρ = C.d (ρ a) / C.D * (C.d (ρ b) / C.D) := by
  let t := dualTest a b
  unfold cycleWeight
  erw [prodCycles_refl t.gate.perm rfl (fun i => C.d i / C.D) (ρ ∘ t.tree.name)]
  change (∏ p : Unit ⊕ Unit, C.d (ρ (t.tree.name p)) / C.D) = _
  rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_unique]
  rfl

private theorem probeWeight_dualTest (a b : A) :
    (dualTest a b).probeWeight C ρ =
      (C.D / C.d (ρ a)) ^ 2 * (C.D / C.d (ρ b)) ^ 2 := by
  change (∏ p : Unit ⊕ Unit, (C.D / C.d (ρ ((dualTest a b).tree.name p))) ^ 2) = _
  rw [Fintype.prod_sum_type, Fintype.prod_unique, Fintype.prod_unique]
  rfl

theorem observe_dualTest (a b : A) :
    (dualTest a b).observe C ρ =
      if ρ b = C.duality.dual (ρ a) then C.D * (C.D / C.d (ρ a)) ^ 2 else 0 := by
  rw [observe, cycleWeight_dualTest, probeWeight_dualTest, value_dualTest]
  split
  · rename_i h
    rw [h, C.coherent.ribbon.dual_dim]
    set u := C.d (ρ a) / C.D
    set v := C.D / C.d (ρ a)
    have hcancel : u * v = 1 := by
      exact (div_mul_div_cancel₀ C.D_ne).trans (div_self (C.d_ne _))
    calc
      _ = (u * v) ^ 2 * (C.D * v ^ 2) := by simp only [sq]; ac_rfl
      _ = _ := by rw [hcancel, one_pow, one_mul]
  · rw [mul_zero, mul_zero]

end UMTC.Circuit.Test

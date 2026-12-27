module

public import UMTC.Braid.Spine
import UMTC.Presentation.Projections
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The weighted trace on the comb

The channel projectors annihilate every incompatible path.
A compatible path determines its intermediate outputs uniquely,
leaving one quantum dimension for the output of the whole tree.
-/

public section

open scoped Classical

namespace UMTC.Model

/-- The projection onto the paths of a given color and intermediate sequence is diagonal. -/
theorem path_value (C : UMTC.Category) {n : ℕ} (x s : Fin n → C.Label) (i j : Fin n → C.Index) :
    C.path x s i j =
      if Valid C i ∧ (fun k => (C.channel (i k)).2.2) = s ∧
        (fun k => (C.channel (i k)).2.1) = x ∧ i = j then 1 else 0 := by
  simp only [Data.path, Data.tensors_metric, id_eq, Data.projection, Tensor.delta,
    ← ite_and, Fintype.prod_boole]
  refine ite_congr (propext ?_) (fun _ => rfl) (fun _ => rfl)
  constructor
  · intro h
    have hs : (fun k => (C.channel (i k)).2.2) = s :=
      funext fun k => congrArg (·.2.2) (h k).1
    refine ⟨?_, hs, funext fun k => congrArg (·.2.1) (h k).1, funext fun k => (h k).2⟩
    subst s
    exact fun k => congrArg Prod.fst (h k).1
  · rintro ⟨hv, rfl, rfl, rfl⟩ k
    exact ⟨Prod.ext (hv k) rfl, rfl⟩

/-- Sum over the basis of the comb, once for each admissible fusion path. -/
theorem braidTrace_spine (C : UMTC.Category) {n : ℕ} (w : List (Crossing n)) (x : Fin n → C.Label) :
    C.braidTrace w x = ∑ p : (comb C n).ι, C.d ((comb C n).grade p) *
      (Tensor.delta (fun k => (C.channel (spine C n p k)).2.1) x *
        C.wordOp w (spine C n p) (spine C n p)) := by
  simp only [Data.braidTrace, Kernel.tr, Kernel.comp, Finset.mul_sum]
  rw [Finset.sum_comm]
  symm
  refine Fintype.sum_of_injective (spine C n) (spine_injective C n) _ _ ?_ ?_
  · intro i hi
    have hu : ¬ Valid C i := mt (valid_iff C i).mp hi
    simp [path_value, hu]
  · intro p
    have hp : Valid C (spine C n p) := (valid_iff C _).mpr ⟨p, rfl⟩
    rw [Fintype.sum_eq_single (fun k => (C.channel (spine C n p k)).2.2)]
    · rw [Fintype.sum_eq_single (spine C n p)]
      · simp [path_value, hp, spine_weight, Tensor.delta]
      · intro j hj
        simp [path_value, Ne.symm hj]
    · intro s hs
      simp [path_value, Ne.symm hs]

end UMTC.Model

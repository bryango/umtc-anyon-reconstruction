module

public import UMTC.Braid.Definitions
public import UMTC.Surgery.Meridian
import UMTC.Presentation.Projections
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Empty surgery and the framed unknot

These special cases of the braid trace determine the two normalization constants
used for all other links.
-/

public section

noncomputable section

namespace UMTC.Data

open scoped Classical

variable (C : Data)

private theorem trace_nil {n : ℕ} (x : Fin n → C.Label) :
    C.braidTrace [] x = ∑ s, C.traceWeight s * ∑ i, C.path x s i i := by
  simp [braidTrace, wordOp, Kernel.tr, Kernel.comp, Kernel.ident, Tensor.delta, mul_ite]

theorem braidSum_empty : C.braidSum .empty = C.sphere := by
  have : IsEmpty (Crossing.Cycle (n := 0) []) := by
    unfold Crossing.Cycle
    infer_instance
  unfold FramedBraid.empty
  simp [braidSum,
    trace_nil, path, traceWeight, sphere]

private theorem one_path (x s : C.Label) :
    (∑ i, C.path (n := 1) (fun _ => x) (fun _ => s) i i) =
      (C.mult (C.unit, x, s) : ℂ) := by
  rw [← (Equiv.funUnique (Fin 1) C.Index).symm.sum_comp]
  simp [path, C.tensors_metric, projection,
    Tensor.delta, Equiv.funUnique, Equiv.piUnique, mult, Fintype.card_subtype, Finset.sum_boole]

theorem braidTrace_unknot (h : C.Modular) (x : C.Label) :
    C.braidTrace (n := 1) [] (fun _ => x) = C.d x := by
  rw [C.trace_nil, ← (Equiv.funUnique (Fin 1) C.Label).symm.sum_comp]
  change (∑ s, C.traceWeight (n := 1) (fun _ => s) *
    ∑ i, C.path (n := 1) (fun _ => x) (fun _ => s) i i) = _
  simp [C.one_path, h.left_unit, traceWeight, mul_ite]

private abbrev oneCycle : Unique (Crossing.Cycle (n := 1) []) where
  default := Crossing.cycle [] 0
  uniq c := by
    obtain ⟨i, rfl⟩ := Quotient.exists_rep c
    have : i = (0 : Fin 1) := Subsingleton.elim _ _
    subst i
    rfl

theorem lens_eq_braidSum (h : C.Modular) (p : ℕ) :
    C.lens p = C.anomaly⁻¹ * C.braidSum (.unknot p) := by
  let _ := oneCycle
  unfold FramedBraid.unknot
  simp only [lens, braidSum, Fintype.card_unique, zpow_natCast,
    Fintype.prod_unique, ← mul_assoc]
  rw [← (Equiv.funUnique (Crossing.Cycle (n := 1) []) C.Label).symm.sum_comp]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = (C.d x * C.twist x ^ p) * C.braidTrace (n := 1) [] (fun _ => x)
  rw [C.braidTrace_unknot h]
  ring

end UMTC.Data

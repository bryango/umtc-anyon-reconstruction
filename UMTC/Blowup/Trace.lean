module

public import UMTC.Compiler.Word
import UMTC.Probe.Trace

/-!
# Trace of an added straight strand

The extra strand closes to a separate simple circle.
Its trace contributes exactly the quantum dimension of its color.
-/

public section

open CategoryTheory MonoidalCategory
open scoped Classical

namespace UMTC.Model

private theorem qtrace_color (C : UMTC.Category) (s : C.Label) :
    qtrace (central (generator C) (fun a => Tensor.delta a s)) = C.d s := by
  simp only [qtrace, entry_central, ite_true]
  change (∑ a : C.Label, C.d a * Tensor.delta a s) = _
  simp [Tensor.delta, mul_ite]

/-- Closing a braid extended by a straight strand multiplies its value by the
quantum dimension of the last color. -/
theorem closedBraid_extend (C : UMTC.Category) {n : ℕ} (w : List (Crossing n))
    (x : Fin (n+1) → C.Label) :
    closedBraid C (w.map Compiler.Word.extend) x =
      closedBraid C w (Fin.init x) * C.d (x (Fin.last n)) := by
  change qtrace ((colorMap C n (Fin.init x) ⊗ₘ
    central (generator C) (fun a => Tensor.delta a (x (Fin.last n)))) ≫
      (Compiler.Word.mk w).snoc.eval C) = _
  rw [Compiler.Word.eval_snoc, ← tensorHom_id, tensorHom_comp_tensorHom,
    CategoryTheory.Category.comp_id, qtrace_tensor, qtrace_color]
  rfl

end UMTC.Model

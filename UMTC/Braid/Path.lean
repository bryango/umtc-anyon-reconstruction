module

public import UMTC.Braid.Definitions
import UMTC.Presentation.Transport
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fusion paths under relabeling
-/

public section

noncomputable section

namespace UMTC

open scoped Classical

namespace Kernel

variable {I : Type} [Fintype I] {n : ℕ}

private theorem move_single (U : I → I → ℂ) (q : Kernel I 1) (a b : I) :
    Tensor.move U q (fun _ => a) (fun _ => b) =
      ∑ i, ∑ j, q (fun _ => i) (fun _ => j) * U a i * star (U b j) := by
  unfold Tensor.move
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) I) _ _ fun i => ?_
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) I) _ _ fun j => ?_
  have eq (u : Fin 1 → I) : (fun _ : Fin 1 => Equiv.funUnique (Fin 1) I u) = u := by
    funext a
    change u default = u a
    rw [Subsingleton.elim default a]
  rw [eq i, eq j]
  simp [Equiv.funUnique, Equiv.piUnique]

private def layer (qs : Fin n → Kernel I 1) : Kernel I n :=
  fun i j => ∏ k, qs k (fun _ => i k) (fun _ => j k)

private theorem move_layer (U : I → I → ℂ) (qs : Fin n → Kernel I 1) :
    Tensor.move U (layer qs) = layer (fun k => Tensor.move U (qs k)) := by
  funext a b
  simp only [layer, move_single, Fintype.prod_sum, Finset.prod_mul_distrib]
  rfl

end Kernel

namespace RibbonEquiv

variable {C B : Data} (E : RibbonEquiv C B) {n : ℕ}

theorem path_matches (x s : Fin n → C.Label) :
    Kernel.Matches E (C.path x s) (B.path (E.label ∘ x) (E.label ∘ s)) := by
  let qs (k : Fin n) : Kernel C.Index 1 :=
    C.tensors id (.metric (if h : k.val = 0 then C.unit else s ⟨k.val - 1, by omega⟩)
      (x k) (s k))
  change Tensor.move E.U (Kernel.layer qs) = _
  rw [Kernel.move_layer]
  funext i j
  refine Finset.prod_congr rfl fun k _ => ?_
  have metric (a : C.Label) (b : B.Label) (h : E.label a = b) :
      Kernel.Matches E (C.tensors id (.metric a (x k) (s k)) : Kernel C.Index 1)
        (B.tensors id (.metric b (E.label (x k)) (E.label (s k)))) := by
    subst b
    exact E.intertwines (.metric a (x k) (s k))
  let a := if h : k.val = 0 then C.unit else s ⟨k.val - 1, by omega⟩
  let b := if h : k.val = 0 then B.unit else E.label (s ⟨k.val - 1, by omega⟩)
  have hab : E.label a = b := by
    unfold a b
    split
    · exact E.unit
    · rfl
  exact congrFun (congrFun (metric a b hab) (fun _ => i k)) (fun _ => j k)

end RibbonEquiv

end UMTC

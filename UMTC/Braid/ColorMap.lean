module

public import UMTC.Braid.Comb
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Projecting the incoming colors of a braid

Each vertex of the comb records the color of one incoming strand as its second input.
The product of the strand projections selects precisely the paths with that color word.
-/

public section

open CategoryTheory
open scoped Classical

namespace UMTC.Model

variable (C : UMTC.Category) {n : ℕ}

private theorem delta_snoc (s : Fin n → C.Index) (i : C.Index) (x : Fin (n + 1) → C.Label) :
    Tensor.delta (fun k => (C.channel (Fin.snoc (α := fun _ => C.Index) s i k)).2.1) x =
      Tensor.delta (fun k => (C.channel (s k)).2.1) (Fin.init x) *
      Tensor.delta (C.channel i).2.1 (x (Fin.last n)) := by
  simp only [Tensor.delta, funext_iff, Fin.forall_fin_succ', Fin.snoc_castSucc,
    Fin.snoc_last, Fin.init, ite_and, ite_mul, zero_mul, one_mul]

theorem entry_colorMap (x : Fin n → C.Label) (p q : (comb C n).ι) :
    entry (colorMap C n x) p q =
      if p = q then Tensor.delta (fun k => (C.channel (spine C n p k)).2.1) x else 0 := by
  induction n with
  | zero =>
    rw [colorMap, entry_id]
    simp [Tensor.delta, funext_iff]
  | succ n ih =>
    change Pair (comb C n) (generator C) at p q
    erw [colorMap, entry_tensorMap, ih, entry_central, ← p.right, spine, delta_snoc]
    by_cases h : p = q
    · subst q
      erw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left rfl]
    · erw [ite_eq_right h]
      split_ifs <;> try simp only [zero_mul, mul_zero]
      exact (h (Pair.ext (by assumption) (by assumption) (by assumption))).elim

theorem trace_colorMap (x : Fin n → C.Label) (m : comb C n ⟶ comb C n) :
    qtrace (colorMap C n x ≫ m) =
      ∑ p, C.d ((comb C n).grade p) *
        (Tensor.delta (fun k => (C.channel (spine C n p k)).2.1) x * entry m p p) := by
  simp only [qtrace, entry_comp, entry_colorMap, ite_mul, zero_mul, Fintype.sum_ite_eq]

end UMTC.Model

module

public import UMTC.Braid.Comb
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Calculus of operators on the left comb

Realization respects the identity, composition and adjoining a final strand.
The last operation leaves the additional splitting index unchanged.
-/

public section

open CategoryTheory
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category} {n : ℕ}
    {m m' : comb C n ⟶ comb C n} {K K' : Kernel C.Index n}

theorem realizes_id (C : UMTC.Category) (n : ℕ) :
    Realizes C (𝟙 (comb C n)) (Kernel.ident C.Index n) := by
  intro p f
  simp only [Kernel.ident, Tensor.delta, entry_id, ite_mul, one_mul, zero_mul,
    Fintype.sum_ite_eq]

/-- Successive operators are composed by summing over the intermediate path. -/
theorem Realizes.comp (h : Realizes C m K) (h' : Realizes C m' K') :
    Realizes C (m ≫ m') (Kernel.comp K K') := by
  intro p f
  simp only [Kernel.comp, entry_comp, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  rw [h p (fun i => ∑ j, K' i j * f j)]
  exact Finset.sum_congr rfl fun q _ => congrArg (entry m p q * ·) (h' q f)

/-- A spectator on the right extends the comb by a single vertex. -/
theorem Realizes.spectator (h : Realizes C m K) :
    Realizes C (n := n+1) (tensorMap m (𝟙 (generator C)))
      (fun i j => K (Fin.init i) (Fin.init j) *
        Tensor.delta (i (Fin.last n)) (j (Fin.last n))) := by
  intro p f
  change Pair (comb C n) (generator C) at p
  refine Eq.trans ?_ (tensorMap_id_row m p (fun x _ i => f (Fin.snoc (spine C n x) i))).symm
  rw [← (Fin.snocEquiv (n := n) (fun _ => C.Index)).sum_comp, Fintype.sum_prod_type]
  simp only [spine, Fin.snocEquiv_apply, Fin.snoc_last, Fin.init_snoc, Tensor.delta,
    mul_ite, mul_zero, mul_one, ite_mul, zero_mul, ← Finset.ite_sum_zero, Fintype.sum_ite_eq]
  exact h p.x (fun j => f (Fin.snoc j p.i))

end UMTC.Model

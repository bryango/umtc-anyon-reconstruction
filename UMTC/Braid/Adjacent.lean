module

public import UMTC.Braid.Comb
import UMTC.Model.AssocUnitary
import UMTC.Model.Braid
import UMTC.Tensor.Unitary
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The local braid operator

Reassociate the last two strands, braid them, and apply the inverse
associator. Each step preserves the summand of the preceding tensor product.
The kernels act on all pairs of vertex indices, including the zero entries
on incompatible paths.
-/

public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category}

namespace Adjacent

variable {X S T W : Obj C}

private def left (X : Obj C)
    (p : Pair (tensor X (generator C)) (generator C)) : X.ι × (Fin 2 → C.Index) :=
  (p.x.x, ![p.x.i, p.i])

private def right (X : Obj C)
    (p : Pair X (tensor (generator C) (generator C))) : X.ι × (Fin 2 → C.Index) :=
  (p.x, ![p.y.i, p.i])

/-- A kernel acts by the same rows as the categorical map in the two trees. -/
private def Acts (s : S.ι → X.ι × (Fin 2 → C.Index)) (t : T.ι → X.ι × (Fin 2 → C.Index))
    (m : S ⟶ T) (K : Kernel C.Index 2) : Prop :=
  ∀ p (f : X.ι → (Fin 2 → C.Index) → ℂ),
    (∑ j, K (s p).2 j * f (s p).1 j) = ∑ q, entry m p q * f (t q).1 (t q).2

private theorem row_comp {I J : Type} [Fintype I] [Fintype J]
    (a : I → ℂ) (b : I → J → ℂ) (f : J → ℂ) :
    (∑ j, (∑ i, a i * b i j) * f j) = ∑ i, a i * ∑ j, b i j * f j := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

private theorem Acts.comp {s : S.ι → X.ι × (Fin 2 → C.Index)}
    {t : T.ι → X.ι × (Fin 2 → C.Index)} {w : W.ι → X.ι × (Fin 2 → C.Index)}
    {m : S ⟶ T} {n : T ⟶ W} {K L : Kernel C.Index 2}
    (hm : Acts s t m K) (hn : Acts t w n L) :
    Acts s w (m ≫ n) (Kernel.comp K L) := by
  intro p f
  simp only [Kernel.comp, entry_comp]
  rw [row_comp, row_comp]
  refine (hm p (fun x i => ∑ j, L i j * f x j)).trans ?_
  exact Finset.sum_congr rfl fun q _ => congrArg (entry m p q * ·) (hn q f)

private theorem sum_two {I : Type} [Fintype I] (f : (Fin 2 → I) → ℂ) :
    (∑ t, f t) = ∑ i, ∑ j, f ![i,j] := by
  rw [← (finTwoArrowEquiv I).symm.sum_comp, Fintype.sum_prod_type]
  rfl

private theorem forward (X : Obj C) :
    Acts (left X) (right X) (assocMap X (generator C) (generator C)) C.assocOp := by
  intro p f
  rw [sum_two]
  exact (assocMap_row_sum p (fun x _ _ i j => f x ![i,j])).symm

private theorem backward (X : Obj C) :
    Acts (right X) (left X) (dagger (assocMap X (generator C) (generator C)))
      (Tensor.adj C.assocOp) := by
  intro p f
  rw [sum_two]
  have h := congrArg star (assocMap_col_sum p (fun x _ _ i j => star (f x ![i,j]))).symm
  simp only [star_sum, star_mul', star_star] at h
  exact h

private theorem tensor_row {Y : Obj C} (m : Y ⟶ Y) (p : Pair X Y)
    (g : X.ι → Y.ι → C.Index → ℂ) :
    (∑ q : Pair X Y, entry (tensorMap (𝟙 X) m) p q * g q.x q.y q.i) =
      ∑ y, entry m p.y y * g p.x y p.i := by
  let k := fun x y i =>
    (if p.i = i then entry (𝟙 X) p.x x * entry m p.y y else 0) * g x y i
  change (∑ q : Pair X Y, k q.x q.y q.i) = _
  rw [pair_sum k]
  · simp only [k, entry_id, ite_mul, zero_mul, one_mul,
      ← Finset.ite_sum_zero, Fintype.sum_ite_eq]
  · intro x y i h
    have ht := left_ne_zero_of_mul h
    split at ht
    · rename_i hi
      subst i
      exact ⟨p.left.trans (support (left_ne_zero_of_mul ht)),
        p.right.trans (support (right_ne_zero_of_mul ht))⟩
    · contradiction

private theorem middle (X : Obj C)
    (m : tensor (generator C) (generator C) ⟶ tensor (generator C) (generator C))
    (K : Kernel C.Index 2) (r : C.Index → C.Index → ℂ)
    (hk : ∀ i j k l, K ![i,j] ![k,l] = r i k * Tensor.delta j l)
    (hm : ∀ (p : Pair (generator C) (generator C)) (g : C.Index → ℂ),
      (∑ i, r p.i i * g i) = ∑ q : Pair (generator C) (generator C), entry m p q * g q.i) :
    Acts (right X) (right X) (tensorMap (𝟙 X) m) K := by
  intro p f
  rw [sum_two]
  refine Eq.trans ?_ (tensor_row m p (fun x q i => f x ![q.i,i])).symm
  refine Eq.trans ?_ (hm p.y (fun k => f p.x ![k,p.i]))
  simp only [right, hk, Tensor.delta, mul_ite, mul_one, mul_zero, ite_mul,
    zero_mul, Fintype.sum_ite_eq]

private theorem prod_entry (i j k l : C.Index) :
    Kernel.prod C.braidOp (Kernel.ident C.Index 1) ![i,j] ![k,l] =
      C.r i k * Tensor.delta j l := by
  have e (u v : C.Index) : ![u,v] ∘ Fin.castAdd 1 = ![u] :=
    funext (Fin.forall_fin_one.mpr rfl)
  unfold Kernel.prod Kernel.ident
  rw [e, e]
  simp only [Tensor.delta, funext_iff, Fin.forall_fin_one]
  rfl

private theorem positive (X : Obj C) :
    Acts (right X) (right X)
      (tensorMap (𝟙 X) (braidMap (generator C) (generator C)))
      (Kernel.prod C.braidOp (Kernel.ident C.Index 1)) := by
  apply middle X _ _ C.r prod_entry
  intro p g
  exact (braidMap_sum_left p (fun _ _ i => g i)).symm

private theorem negative (X : Obj C) :
    Acts (right X) (right X)
      (dagger (tensorMap (𝟙 X) (braidMap (generator C) (generator C))))
      (Tensor.adj (Kernel.prod C.braidOp (Kernel.ident C.Index 1))) := by
  rw [tensorMap_dagger, dagger_id]
  apply middle X _ _ (fun i j => star (C.r j i))
  · intro i j k l
    rw [Tensor.adj, prod_entry, star_mul', Tensor.star_delta]
    simp only [Tensor.delta, eq_comm]
  · intro p g
    have h := congrArg star (braidMap_sum_right p (fun _ _ i => star (g i))).symm
    simp only [star_sum, star_mul, star_star] at h
    exact h

private theorem adj_comp {I : Type} [Fintype I] (m n : Kernel I 2) :
    Tensor.adj (Kernel.comp m n) = Kernel.comp (Tensor.adj n) (Tensor.adj m) := by
  funext i j
  simp only [Tensor.adj, Kernel.comp, star_sum, star_mul]

private theorem adj_adj {I : Type} (m : Kernel I 2) : Tensor.adj (Tensor.adj m) = m := by
  funext i j
  simp only [Tensor.adj, star_star]

end Adjacent

open Adjacent

/-- A signed adjacent crossing on the left comb acts by the corresponding
recoupling kernel, with the preceding summand kept fixed. -/
theorem signedBraid_row (X : Obj C) (neg : Bool)
    (p : Pair (tensor X (generator C)) (generator C)) (f : X.ι → C.Index → C.Index → ℂ) :
    (∑ t : Fin 2 → C.Index, (if neg then Tensor.adj C.adjacentOp else C.adjacentOp)
      ![p.x.i,p.i] t * f p.x.x (t 0) (t 1)) =
    ∑ q : Pair (tensor X (generator C)) (generator C),
      entry (signedBraid X neg) p q * f q.x.x q.x.i q.i := by
  cases neg
  · simp only [signedBraid, lastBraid, Bool.false_eq_true, ite_false,
      ← CategoryTheory.Category.assoc]
    exact (((forward X).comp (positive X)).comp (backward X)) p (fun x t => f x (t 0) (t 1))
  · simp only [signedBraid, lastBraid, ite_true, dagger_comp, dagger_dagger,
      CategoryTheory.Category.assoc, Data.adjacentOp, adj_comp, adj_adj]
    exact ((forward X).comp ((negative X).comp (backward X))) p (fun x t => f x (t 0) (t 1))

end UMTC.Model

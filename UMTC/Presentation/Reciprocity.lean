module

public import UMTC.Presentation.Category
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fusion multiplicities and duality

The two fusion trees with prescribed boundary labels have the same dimension.
To see this, sum the squared matrix entries of the associator over that block
first by rows and then by columns. Taking the tensor unit as output gives
Frobenius reciprocity.
-/

public section

namespace UMTC

open scoped Classical

namespace Data

variable (C : Data)

/-- Every nonzero entry of the associator preserves all four boundary labels. -/
theorem f_support {i j p q : C.Index} (h : C.f i j p q ≠ 0) :
    ∃ a b c d e t : C.Label,
      C.channel i = (a, b, e) ∧ C.channel j = (e, c, d) ∧
      C.channel p = (b, c, t) ∧ C.channel q = (a, t, d) := by
  have eval (s : (Fin 6 → C.Label) → (Fin 2 → C.Index) → (Fin 2 → C.Index) → ℂ) :
      (∑ x, s x) ![i, j] ![p, q] = ∑ x, s x ![i, j] ![p, q] := by
    simp only [Finset.sum_apply]
  have hs : C.f i j p q = ∑ x : Fin 6 → C.Label,
      C.tensors id (.assoc (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) ![i, j] ![p, q] :=
    eval (fun x => C.tensors id (.assoc (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)))
  rw [hs] at h
  obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  unfold tensors at hx
  split at hx
  · rename_i hc
    refine ⟨x 0, x 1, x 2, x 3, x 4, x 5, ?_, ?_, ?_, ?_⟩
    · exact hc.1 (0 : Fin 2)
    · exact hc.1 (1 : Fin 2)
    · exact hc.2 (0 : Fin 2)
    · exact hc.2 (1 : Fin 2)
  · exact (hx rfl).elim

private theorem mult_as_sum (t : Channel C.Label) :
    (C.mult t : ℂ) = ∑ i, if C.channel i = t then (1 : ℂ) else 0 := by
  rw [mult, Fintype.card_subtype, Finset.sum_boole]

private def tree (a b : C.Label) (r : C.Label → Channel C.Label)
    (x : C.Index × C.Index) : Prop :=
  let e := (C.channel x.1).2.2
  C.channel x.1 = (a, b, e) ∧ C.channel x.2 = r e

private theorem tree_count (a b : C.Label) (r : C.Label → Channel C.Label) :
    (∑ e, (C.mult (a, b, e) : ℂ) * C.mult (r e)) =
      ∑ x : C.Index × C.Index, if C.tree a b r x then (1 : ℂ) else 0 := by
  calc
    _ = ∑ e, ∑ x : C.Index × C.Index,
        if C.channel x.1 = (a, b, e) ∧ C.channel x.2 = r e then (1 : ℂ) else 0 := by
      simp_rw [mult_as_sum, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum,
        ite_mul, one_mul, zero_mul, ite_and]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Fintype.sum_eq_single (C.channel x.1).2.2]
      · simp only [tree]
        congr 1
      · intro e he
        apply ite_eq_right
        intro h
        exact he (congrArg (·.2.2) h.1).symm

/-- Unitary recoupling identifies the two dimensions of a three-fold fusion space. -/
theorem UnitaryMoves.mult_assoc {C : Data} (h : C.UnitaryMoves) (a b c d : C.Label) :
    (∑ e, C.mult (a, b, e) * C.mult (e, c, d)) =
      ∑ t, C.mult (b, c, t) * C.mult (a, t, d) := by
  apply Nat.cast_injective (R := ℂ)
  simp only [Nat.cast_sum, Nat.cast_mul]
  rw [C.tree_count a b (fun e => (e, c, d)), C.tree_count b c (fun t => (a, t, d))]
  let L := C.tree a b (fun e => (e, c, d))
  let R := C.tree b c (fun t => (a, t, d))
  let w (x y : C.Index × C.Index) :=
    C.f x.1 x.2 y.1 y.2 * star (C.f x.1 x.2 y.1 y.2)
  have block (x y : C.Index × C.Index) :
      (if L x then w x y else 0) = (if R y then w x y else 0) := by
    by_cases hxy : C.f x.1 x.2 y.1 y.2 = 0
    · simp [w, hxy]
    obtain ⟨u, v, z, f, e, t, hx, hx', hy, hy'⟩ := C.f_support hxy
    have hlr : L x ↔ R y := by
      simp only [L, R, tree, hx, hx', hy, hy', Prod.mk.injEq]
      tauto
    rw [hlr]
  calc
    _ = ∑ x, ∑ y, if L x then w x y else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.ite_sum_zero]
      by_cases hx : L x
      · have hl : C.leftTree x.1 x.2 := by rw [leftTree, hx.2]
        rw [ite_eq_left hx, ite_eq_left hx, Fintype.sum_prod_type]
        simpa only [hl, Tensor.delta, ite_true, one_mul, w] using
          (h.assoc_rows x.1 x.2 x.1 x.2).symm
      · rw [ite_eq_right hx, ite_eq_right hx]
    _ = ∑ y, ∑ x, if R y then w x y else 0 := by
      simp_rw [block]
      rw [Finset.sum_comm]
    _ = _ := by
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← Finset.ite_sum_zero]
      by_cases hy : R y
      · have hr : C.rightTree y.1 y.2 := by rw [rightTree, hy.2]
        rw [ite_eq_left hy, ite_eq_left hy, Fintype.sum_prod_type]
        simpa only [hr, Tensor.delta, ite_true, one_mul, w] using
          h.assoc_cols y.1 y.2 y.1 y.2
      · rw [ite_eq_right hy, ite_eq_right hy]

end Data

namespace Category

variable (C : Category)

/-- Rotate a trivalent vertex by moving its output to the first input. -/
theorem reciprocity (i j k : C.Label) :
    C.mult (i, j, k) = C.mult (C.duality.dual k, i, C.duality.dual j) := by
  have h := C.coherent.moves.mult_assoc (C.duality.dual k) i j C.unit
  have hd (e : C.Label) : j = C.duality.dual e ↔ e = C.duality.dual j := by
    constructor
    · intro h
      rw [h, C.coherent.ribbon.dual_dual]
    · intro h
      rw [h, C.coherent.ribbon.dual_dual]
  simpa only [C.coherent.rigid, C.coherent.ribbon.dual_dual, hd, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using h.symm

/-- The dimension vector is also an eigenvector for the transposed fusion matrices. -/
theorem weighted_mult (i k : C.Label) :
    (∑ j, (C.mult (i, j, k) : ℂ) * C.d j) = C.d i * C.d k := by
  let e : C.Label ≃ C.Label :=
    ⟨C.duality.dual, C.duality.dual, C.coherent.ribbon.dual_dual, C.coherent.ribbon.dual_dual⟩
  calc
    _ = ∑ t, (C.mult (C.duality.dual k, i, t) : ℂ) * C.d t := by
      refine Fintype.sum_equiv e _ _ fun j => ?_
      rw [C.reciprocity i j k, show e j = C.duality.dual j from rfl, C.coherent.ribbon.dual_dim]
    _ = _ := by rw [C.coherent.ribbon.tensor_dim, C.coherent.ribbon.dual_dim, mul_comm]

end Category

end UMTC

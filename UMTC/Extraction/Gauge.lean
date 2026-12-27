module

public import UMTC.Extraction.Matrix
public import UMTC.Extraction.Restriction
import UMTC.Extraction.Associativity
import UMTC.Extraction.Braiding
import UMTC.Extraction.Dimension
import UMTC.Presentation.Unit
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin

/-!
# Recovering a change of fusion bases

The elementary operators on the full spaces of paths intertwine by coherence.
Since the comparison matrices preserve each channel, the same is true
of every block. This recovers the coordinate notion of ribbon equivalence.
-/

public section

open scoped Classical

namespace UMTC.Model.VertexChange

variable {C B : UMTC.Category} {A : Comparison C B} (V : VertexChange A)

theorem commutes_whole (t : Block C.Label) :
    V.Commutes (C.whole t) (B.whole t) := by
  cases t with
  | metric => exact V.identity_commutes 1
  | braid => exact V.braid_commutes V.braid_entries
  | assoc => exact V.assoc_commutes V.assoc_entries

private theorem same_channel {i : B.Index} {j : C.Index} (h : V.U i j ≠ 0)
    (c : Channel C.Label) :
    C.channel j = Channel.map id c ↔ B.channel i = Channel.map A.label c := by
  rw [V.respects i j h]
  have hi : Function.Injective (Channel.map A.label) :=
    (A.label.prodCongr (A.label.prodCongr A.label)).injective
  rw [hi.eq_iff]
  rfl

theorem transports (t : Block C.Label) (i j : Fin t.arity → B.Index) :
    (∑ a, ∑ b, C.tensors id t a b * (∏ u, V.U (i u) (a u)) *
      ∏ v, star (V.U (j v) (b v))) = B.tensors A.label t i j := by
  rw [B.tensors_whole, ← V.conjugate (V.commutes_whole t) i j]
  simp only [Finset.ite_sum_zero]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  erw [C.tensors_whole id t a b]
  by_cases hp : ∀ u, V.U (i u) (a u) ≠ 0
  · by_cases hn : ∀ v, V.U (j v) (b v) ≠ 0
    · simp only [fun u => V.same_channel (hp u), fun v => V.same_channel (hn v),
        ite_mul, zero_mul]
    · obtain ⟨v, hv⟩ := not_forall.mp hn
      have hz : (∏ w, star (V.U (j w) (b w))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ v) (by rw [not_not.mp hv, star_zero])
      simp only [hz, mul_zero, ite_self]
  · obtain ⟨u, hu⟩ := not_forall.mp hp
    have hz : (∏ w, V.U (i w) (a w)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ u) (not_not.mp hu)
    simp only [hz, mul_zero, zero_mul, ite_self]

include V in
theorem equivalence : Nonempty (C.Equivalence B) := by
  let e := Fintype.equivOfCardEq V.card
  apply Category.equivalence_of_gauge
  refine ⟨A.label, A.unit, V.dim, A.twist, e, (fun i => V.U (e i)), ?_, ?_, ?_⟩
  · constructor
    · intro i j
      simpa only [Tensor.delta, e.injective.eq_iff] using V.rows (e i) (e j)
    · intro i j
      exact (e.sum_comp (fun k => V.U k i * star (V.U k j))).trans (V.cols i j)
  · exact fun i j => V.respects (e i) j
  · intro t
    funext i j
    exact V.transports t (e ∘ i) (e ∘ j)

end UMTC.Model.VertexChange

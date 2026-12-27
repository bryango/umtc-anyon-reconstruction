module

public import UMTC.Presentation.Data
public import UMTC.Tensor.Unitary
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The orthogonal decomposition into fusion spaces

A metric block is the projection onto a single space of trivalent vertices.
These projections resolve the identity on the direct sum of the fusion spaces.
A linear change of coordinates taking all the projections to their counterparts
is therefore unitary and preserves the fusion channels.
-/

public section

namespace UMTC.Data

open scoped Classical

variable (C B : Data)

theorem tensors_metric {A : Type} (ρ : A → C.Label) (a b c : A) :
    C.tensors ρ (.metric a b c) = C.projection (ρ a, ρ b, ρ c) := by
  funext i j
  change (if (∀ k : Fin 1, C.channel (i k) = (ρ a, ρ b, ρ c)) ∧
        (∀ k : Fin 1, C.channel (j k) = (ρ a, ρ b, ρ c))
      then C.projection (ρ a, ρ b, ρ c) i j else 0) = _
  by_cases h : i (0 : Fin 1) = j (0 : Fin 1)
  · simp [Fin.forall_fin_one, projection, h]
    exact fun hn hp => (hn hp).elim
  · simp [projection, Tensor.delta, h]

theorem sum_projection : ∑ t, C.projection t = Tensor.one C.Index := by
  funext i j
  simp [Finset.sum_apply, projection, Tensor.one]

private theorem sum_reindexed_projection (e : C.Label ≃ B.Label) (f : C.Index ≃ B.Index) :
    (∑ t : Channel C.Label, fun i j : Fin 1 → C.Index =>
      B.projection (Channel.map e t) (f ∘ i) (f ∘ j)) = Tensor.one C.Index := by
  let g := e.prodCongr (e.prodCongr e)
  funext i j
  simp only [Finset.sum_apply]
  change (∑ t, B.projection (g t) (f ∘ i) (f ∘ j)) = _
  rw [g.sum_comp (fun t => B.projection t (f ∘ i) (f ∘ j))]
  simp [projection, Tensor.one, Tensor.delta]

private theorem move_projection (U : C.Index → C.Index → ℂ) (t : Channel C.Label)
    (a b : C.Index) :
    Tensor.move U (C.projection t) (fun _ => a) (fun _ => b) =
      ∑ i, (if C.channel i = t then U a i else 0) * star (U b i) := by
  unfold Tensor.move projection
  rw [← (Equiv.funUnique (Fin 1) C.Index).symm.sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [← (Equiv.funUnique (Fin 1) C.Index).symm.sum_comp, Fintype.sum_eq_single i]
  · simp [Equiv.funUnique, Equiv.piUnique, Tensor.delta, ite_mul]
  · intro j hj
    simp [Equiv.funUnique, Equiv.piUnique, Tensor.delta, Ne.symm hj]

private theorem move_projection_mul {U : C.Index → C.Index → ℂ} (hU : Tensor.IsUnitary U)
    (t : Channel C.Label) (a i : C.Index) :
    (∑ b, Tensor.move U (C.projection t) (fun _ => a) (fun _ => b) * U b i) =
      if C.channel i = t then U a i else 0 := by
  simp_rw [C.move_projection, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, mul_comm (star _) (U _ _), ← Finset.mul_sum, hU.2]
  simp [Tensor.delta, mul_ite]

theorem unitary_and_respects (e : C.Label ≃ B.Label) (f : C.Index ≃ B.Index)
    {U : C.Index → C.Index → ℂ}
    (h : ∀ t : Channel C.Label, Tensor.move U (C.projection t) =
      fun i j => B.projection (Channel.map e t) (f ∘ i) (f ∘ j)) :
    Tensor.IsUnitary U ∧
      ∀ i j, U i j ≠ 0 → B.channel (f i) = Channel.map e (C.channel j) := by
  have hU : Tensor.IsUnitary U := by
    apply Tensor.isUnitary_of_move_one
    conv_lhs => rw [← C.sum_projection, Tensor.move_sum]
    simp_rw [h]
    exact C.sum_reindexed_projection B e f
  refine ⟨hU, fun i j hij => ?_⟩
  by_contra hne
  have hmul := C.move_projection_mul hU (C.channel j) i j
  simp [h, projection, hne] at hmul
  exact hij hmul.symm

end UMTC.Data

module

public import UMTC.Markov.Sum
public import UMTC.Surgery.Signature
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Signature after changing the braid presentation

The component bijection identifies the real vector spaces of weights.
The change in blackboard writhe cancels the opposite change in additional
framing. This identifies the two linking forms, including their null spaces.
-/

public section

noncomputable section

namespace UMTC.Markov

variable {A B : Type}

private theorem transport_positive (E : (A → ℝ) ≃ₗ[ℝ] (B → ℝ))
    (q : (A → ℝ) → ℝ) (r : (B → ℝ) → ℝ) (h : ∀ x, r (E x) = q x) (k : ℕ)
    (hk : ∃ V : Submodule ℝ (A → ℝ), Module.finrank ℝ V = k ∧
      ∀ x ∈ V, True ∧ (x ≠ 0 → 0 < q x)) :
    ∃ W : Submodule ℝ (B → ℝ), Module.finrank ℝ W = k ∧
      ∀ y ∈ W, True ∧ (y ≠ 0 → 0 < r y) := by
  obtain ⟨V, rfl, hv⟩ := hk
  refine ⟨V.map E.toLinearMap,
    (V.equivMapOfInjective E.toLinearMap E.injective).finrank_eq.symm, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  change True ∧ (E x ≠ 0 → 0 < r (E x))
  rw [h, ne_eq, E.map_eq_zero_iff]
  exact hv x hx

/-- Linear changes of coordinates preserve both indices of the linking form. -/
theorem index_transport (E : (A → ℝ) ≃ₗ[ℝ] (B → ℝ))
    (q : (A → ℝ) → ℝ) (r : (B → ℝ) → ℝ) (h : ∀ x, r (E x) = q x) :
    Linking.index (fun _ => True) r = Linking.index (fun _ => True) q := by
  unfold Linking.index
  refine congrArg sSup (Set.ext fun k => ⟨?_, transport_positive E q r h k⟩)
  exact transport_positive E.symm r q (fun y => by rw [← h, E.apply_symm_apply]) k

/-- An identification of components that preserves the real linking form. -/
@[expose] def PreservesForm (b d : FramedBraid)
    (e : Crossing.Cycle b.word ≃ Crossing.Cycle d.word) : Prop :=
  ∀ x : Crossing.Cycle d.word → ℝ, b.form (x ∘ e) = d.form x

namespace PreservesForm

variable {b d r : FramedBraid} {e : Crossing.Cycle b.word ≃ Crossing.Cycle d.word}

theorem symm (h : PreservesForm b d e) : PreservesForm d b e.symm := by
  intro x
  rw [← h]
  simp [Function.comp_def]

theorem trans {g : Crossing.Cycle d.word ≃ Crossing.Cycle r.word}
    (h : PreservesForm b d e) (k : PreservesForm d r g) : PreservesForm b r (e.trans g) :=
  fun x => (h (x ∘ g)).trans (k x)

/-- The signature is invariant under the given component identification. -/
theorem signature_eq (h : PreservesForm b d e) : b.signature = d.signature := by
  let E := LinearEquiv.funCongrLeft ℝ ℝ e
  unfold FramedBraid.signature Linking.signature
  erw [index_transport E d.form b.form h,
    index_transport E (fun x => -d.form x) (fun y => -b.form y) (fun x => congrArg Neg.neg (h x))]

end PreservesForm

variable {m n : ℕ} (u : List (Crossing m)) (w : List (Crossing n))
  (e : Crossing.Cycle u ≃ Crossing.Cycle w) (framing shift : Crossing.Cycle w → ℤ)

/-- A component bijection identifying the two linking forms preserves the signature. -/
theorem signature_transport
    (h : ∀ x : Crossing.Cycle w → ℝ,
      (transport u w e framing shift).form (x ∘ e) = (FramedBraid.mk n w framing).form x) :
    (transport u w e framing shift).signature = (FramedBraid.mk n w framing).signature :=
  PreservesForm.signature_eq (e := e) h

/-- Subtracting the change in blackboard writhe restores the total framing. -/
theorem form_of_writhe
    (h : ∀ x : Crossing.Cycle w → ℝ, Crossing.writhe u ((x ∘ e) ∘ Crossing.cycle u) =
      Crossing.writhe w (x ∘ Crossing.cycle w) + ∑ k, (shift k : ℝ) * x k ^ 2) :
    PreservesForm (transport u w e framing shift) ⟨n,w,framing⟩ e := by
  intro x
  change Crossing.writhe u ((x ∘ e) ∘ Crossing.cycle u) +
    (∑ k, ((framing (e k) - shift (e k) : ℤ) : ℝ) * x (e k) ^ 2) =
    Crossing.writhe w (x ∘ Crossing.cycle w) + ∑ k, (framing k : ℝ) * x k ^ 2
  rw [h, e.sum_comp (fun k => ((framing k - shift k : ℤ) : ℝ) * x k ^ 2)]
  simp only [Int.cast_sub, sub_mul, Finset.sum_sub_distrib, add_assoc, add_sub_cancel]

/-- Comparing the two writhes suffices for the signature correction. -/
theorem signature_of_writhe
    (h : ∀ x : Crossing.Cycle w → ℝ, Crossing.writhe u ((x ∘ e) ∘ Crossing.cycle u) =
      Crossing.writhe w (x ∘ Crossing.cycle w) + ∑ k, (shift k : ℝ) * x k ^ 2) :
    (transport u w e framing shift).signature = (FramedBraid.mk n w framing).signature :=
  (form_of_writhe u w e framing shift h).signature_eq

end UMTC.Markov

module

public import UMTC.Surgery.Network
import UMTC.Tensor.Invariance
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# Matching the channels of a wiring

In a nonzero summand every wire carries a single basis index,
so the three labels on its two ends must agree.
Consequently the physical networks exhaust the contractions needed for reconstruction.
-/

public section

namespace UMTC.Wiring

open scoped Classical

variable {A : Type} {n : ℕ} (C : Data) (ρ : A → C.Label)

private theorem support (t : Block A)
    (i : Fin t.arity → C.Index) (j : Fin t.arity → C.Index)
    (h : C.tensors ρ t i j ≠ 0) :
    (∀ k, C.channel (i k) = Channel.map ρ (t.positive k)) ∧
    (∀ k, C.channel (j k) = Channel.map ρ (t.negative k)) := by
  unfold Data.tensors at h
  split at h
  · assumption
  · contradiction

private theorem support_signed (t : Block.Signed A)
    (i : Fin ((Block.sig A).signed.pos t) → C.Index)
    (j : Fin ((Block.sig A).signed.neg t) → C.Index)
    (h : (Block.sig A).double (C.tensors ρ) t i j ≠ 0) :
    (∀ k, C.channel (i k) = Channel.map ρ (Block.source t k)) ∧
    (∀ k, C.channel (j k) = Channel.map ρ (Block.target t k)) := by
  rcases t with ⟨t, _ | _⟩
  · exact support C ρ t i j h
  · change star (C.tensors ρ t j i) ≠ 0 at h
    exact (support C ρ t j i (by simpa using h)).symm

theorem incompatible_zero (hρ : Function.Injective ρ)
    (w : Fin n → Block.Signed A) (e : Out w ≃ In w) (h : ¬Compatible w e) :
    (Block.sig A).signed.contract ((Block.sig A).double (C.tensors ρ)) w e = 0 := by
  rw [Signature.contract_eq_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra hne
  apply h
  have hslot (k : Fin n) := support_signed C ρ (w k) (fun a => i ⟨k, a⟩)
    (fun b => i (e.symm ⟨k, b⟩)) (by
      intro hz
      exact hne (Finset.prod_eq_zero (Finset.mem_univ k) hz))
  have hsrc (p : Out w) : C.channel (i p) = Channel.map ρ (src w p) :=
    (hslot p.1).1 p.2
  have htgt (p : In w) : C.channel (i (e.symm p)) = Channel.map ρ (tgt w p) :=
    (hslot p.1).2 p.2
  intro p
  have h' := htgt (e p)
  rw [e.symm_apply_apply, hsrc] at h'
  exact Prod.ext (hρ (congrArg Prod.fst h'))
    (Prod.ext (hρ (congrArg (fun t => t.2.1) h')) (hρ (congrArg (fun t => t.2.2) h')))

theorem sameContractions_of_networks {C B : Data} (e : C.Label ≃ B.Label)
    (h : ∀ N : Network C.Label, N.contraction C id = N.contraction B e) :
    (Block.sig C.Label).signed.SameContractions
      ((Block.sig C.Label).double (C.tensors id)) ((Block.sig C.Label).double (B.tensors e)) := by
  intro n w g
  by_cases hw : Compatible w g
  · exact h ⟨n, w, g, hw⟩
  · rw [incompatible_zero C id Function.injective_id w g hw,
      incompatible_zero B e e.injective w g hw]

end UMTC.Wiring

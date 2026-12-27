module

public import UMTC.RT.ObservationMap
public import UMTC.RT.Contractions

/-!
# A marked surgery for any complete contraction in the original category

The same framed link works in all categories. The trace in the link value
is taken on the tensor of the specified simple objects, whereas the
right-hand side uses their fusion coordinates.
-/

public section

namespace UMTC

/-- The formula on actual simple objects of the input category. -/
theorem contraction_surgery {A : Type} {n : ℕ}
    (w : Fin n → Block.Signed A) (p : Wiring.Out w ≃ Wiring.In w) :
    ∃ (L : MarkedLink (A ⊕ A)) (W : ∀ C : Category, (A → C.Label) → ℂ),
      Nonempty L.braid.Surgery ∧
      (∀ k, L.link.framing k = L.braid.blackboard k) ∧
      (∀ C ρ, W C ρ ≠ 0) ∧
      (∀ {C B : Category} {ρ : A → C.Label} {σ : A → B.Label},
        C.D = B.D → (∀ a, C.d (ρ a) = B.d (σ a)) → W C ρ = W B σ) ∧
      ∀ (C : UnitaryModularCategory) (ρ : A → C.Label),
        C.linkValue L (Sum.elim ρ (C.presentation.system.duality.dual ∘ ρ)) =
          W C.presentation.system ρ * (Block.sig A).signed.contract
            ((Block.sig A).double (C.presentation.system.tensors ρ)) w p := by
  obtain ⟨L, W, hs, hf, hn, hw, h⟩ := contraction_link w p
  refine ⟨L, W, hs, hf, hn, hw, fun C ρ => ?_⟩
  rw [C.linkValue_eq]
  exact h C.presentation.system ρ

end UMTC

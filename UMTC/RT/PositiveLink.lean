module

public import UMTC.RT.MarkedLink
public import UMTC.RT.Realization
public import UMTC.Detection.LinkUniversal

/-!
# A marked link with positive contraction factor

The projector factors, output dimensions and equality tests contribute
only positive real scalars. The same embedded link and its smooth surgery
work for every assignment of the names, including repeated colors.
-/

@[expose] public section

noncomputable section

namespace UMTC

variable {A : Type} {n : ℕ} (w : Fin n → Block.Signed A) (p : Wiring.Out w ≃ Wiring.In w)

/-- A uniform realization on oriented components, with the second copy
of the names labeling the dual strands. -/
structure ContractionLink where
  link : MarkedLink (A ⊕ A)
  scale : ∀ C : Category, (A → C.Label) → ℝ
  blackboard : ∀ k, link.link.framing k = link.braid.blackboard k
  positive : ∀ C ρ, 0 < scale C ρ
  scale_eq : ∀ {C B : Category} {ρ : A → C.Label} {σ : A → B.Label},
    C.D = B.D → (∀ a, C.d (ρ a) = B.d (σ a)) → scale C ρ = scale B σ
  evaluate : ∀ (C : Category) (ρ : A → C.Label),
    link.value C (Sum.elim ρ (C.duality.dual ∘ ρ)) =
      (scale C ρ : ℂ) * (Block.sig A).signed.contract ((Block.sig A).double (C.tensors ρ)) w p

/-- Choose the marked link before the category and the assignment. -/
def positive_contraction_link : ContractionLink w p := Classical.choice (by
  obtain ⟨b, m, W, hb, hpos, hw, h⟩ := Wiring.realize_positive w p
  refine ⟨⟨⟨b, m⟩, W, ?_, hpos, hw, ?_⟩⟩
  · intro k
    change b.link.framing k = b.blackboard k
    erw [b.link_framing, hb, add_zero]
  · intro C ρ
    rw [MarkedLink.value_eq]
    exact h C ρ)

end UMTC

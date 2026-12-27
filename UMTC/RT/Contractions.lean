module

public import UMTC.RT.PositiveLink
public import UMTC.Detection.Marked

/-!
# Every contraction is realized by an embedded marked link

The marking is on the components of the geometric closure. The link is
independent of the category and its frame. Summed auxiliary components
are exactly the ordinary zero-extra-twist strands of the compiled braid.
-/

public section

open UMTC.Circuit

namespace UMTC

/-- Realization of a complete contraction by a single ordinary framed link.
The additional names are for dual strands. The proportionality factor is
nonzero and depends only on the indicated dimensions. -/
theorem contraction_link {A : Type} {n : ℕ}
    (w : Fin n → Block.Signed A) (p : Wiring.Out w ≃ Wiring.In w) :
    ∃ (L : MarkedLink (A ⊕ A)) (W : ∀ C : Category, (A → C.Label) → ℂ),
      Nonempty L.braid.Surgery ∧
      (∀ k, L.link.framing k = L.braid.blackboard k) ∧
      (∀ C ρ, W C ρ ≠ 0) ∧
      (∀ {C B : Category} {ρ : A → C.Label} {σ : A → B.Label},
        C.D = B.D → (∀ a, C.d (ρ a) = B.d (σ a)) → W C ρ = W B σ) ∧
      ∀ (C : Category) (ρ : A → C.Label),
        L.value C (Sum.elim ρ (C.duality.dual ∘ ρ)) =
          W C ρ * (Block.sig A).signed.contract ((Block.sig A).double (C.tensors ρ)) w p := by
  let R := positive_contraction_link w p
  exact ⟨R.link, fun C ρ => R.scale C ρ, ⟨R.link.braid.surgery⟩, R.blackboard,
    fun C ρ => Complex.ofReal_ne_zero.mpr (R.positive C ρ).ne',
    fun hD hd => congrArg Complex.ofReal (R.scale_eq hD hd), R.evaluate⟩

namespace Circuit.Test.Matching

variable {C B : Category} {e : C.Label ≃ B.Label} (h : Matching C B e)
include h

theorem links {A : Type} (L : MarkedLink A) (ρ : A → C.Label) :
    L.value C ρ = L.value B (e ∘ ρ) := by
  rw [L.value_eq, L.value_eq]
  exact h.marked L.braid L.mark ρ

/-- Equality on marked embedded links fixes every closed contraction,
including those pairing distinct fusion channels. -/
theorem contractions :
    (Block.sig C.Label).signed.SameContractions
      ((Block.sig C.Label).double (C.tensors id)) ((Block.sig C.Label).double (B.tensors e)) := by
  intro n w p
  obtain ⟨L, W, _, _, hne, hw, hL⟩ := contraction_link w p
  have hd : e ∘ Sum.elim id (C.duality.dual ∘ id) =
      Sum.elim e (B.duality.dual ∘ e) := by
    funext a
    cases a with
    | inl => rfl
    | inr a => exact h.dual a
  have hm := h.links L (Sum.elim id (C.duality.dual ∘ id))
  rw [hd, hL C id, hL B e,
    hw (ρ := id) (σ := e) h.total h.d] at hm
  exact mul_left_cancel₀ (hne B e) hm

end Circuit.Test.Matching

end UMTC

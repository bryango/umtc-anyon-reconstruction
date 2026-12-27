module

public import UMTC.Surgery.Network

/-!
# Names forced equal by a wiring

Two formal names are equivalent when every assignment respecting the
channels identifies them. Choose a representative of each class. Replacing
all names by their representatives makes the wiring compatible and leaves
every consistent coloring unchanged.
-/

public section

namespace UMTC.Wiring

variable {A : Type} {n : ℕ} (w : Fin n → Block.Signed A) (p : Out w ≃ In w)

/-- A simultaneous substitution for all the equality constraints of the diagram. -/
theorem representatives :
    ∃ r : A → A,
      (∀ i, Channel.map r (src w i) = Channel.map r (tgt w (p i))) ∧
      ∀ (B : Type) (ρ : A → B),
        (∀ i, Channel.map ρ (src w i) = Channel.map ρ (tgt w (p i))) → ρ ∘ r = ρ := by
  let s : Setoid A := {
    r := fun a b => ∀ (B : Type) (ρ : A → B),
      (∀ i, Channel.map ρ (src w i) = Channel.map ρ (tgt w (p i))) → ρ a = ρ b
    iseqv := {
      refl := fun _ _ _ _ => rfl
      symm := fun h B ρ hc => (h B ρ hc).symm
      trans := fun h k B ρ hc => (h B ρ hc).trans (k B ρ hc) } }
  let r := fun a => (Quotient.mk s a).out
  have reduce {a b : A} (h : s.r a b) : r a = r b :=
    congrArg Quotient.out (Quotient.sound h)
  refine ⟨r, ?_, ?_⟩
  · intro i
    refine Prod.ext (reduce ?_) (Prod.ext (reduce ?_) (reduce ?_))
    · exact fun _ _ hc => congrArg Prod.fst (hc i)
    · exact fun _ _ hc => congrArg (fun t => t.2.1) (hc i)
    · exact fun _ _ hc => congrArg (fun t => t.2.2) (hc i)
  · intro B ρ hc
    funext a
    have h : s.r (r a) a := Quotient.exact (Quotient.out_eq (Quotient.mk s a))
    exact h B ρ hc

end UMTC.Wiring

module

public import UMTC.Circuit.Raw

/-!
# A left comb of named strands

Starting at the tensor unit, append one strand for each name.
Forgetting the names gives the ordinary left comb used in the braid trace.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace UMTC.Detection

variable {A : Type}

/-- A left-associated tensor word with the given names from left to right. -/
def named : {n : ℕ} → (Fin n → A) → Circuit.Tree A
  | 0, _ => .empty
  | n+1, x => .pair (named (Fin.init x)) (.leaf (x (Fin.last n)))

/-- The canonical identification of the underlying left comb. -/
def iso (C : UMTC.Category) : {n : ℕ} → (x : Fin n → A) →
    (named x).full C ≅ Model.comb C n
  | 0, _ => Iso.refl _
  | _+1, x => whiskerRightIso (iso C (Fin.init x)) (Model.generator C)

/-- The color assigned to a leaf is the color of its name. -/
theorem color_iso (C : UMTC.Category) (ρ : A → C.Label) {n : ℕ} (x : Fin n → A) :
    (named x).color C (ρ ∘ (named x).name) ≫ (iso C x).hom =
      (iso C x).hom ≫ Model.colorMap C n (ρ ∘ x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let q := Model.central (Model.generator C) (fun a => Tensor.delta a (ρ (x (Fin.last n))))
    have h := congrArg (fun f : (named (Fin.init x)).full C ⟶ Model.comb C n => f ⊗ₘ q)
      (ih (Fin.init x))
    rw [← tensorHom_comp_whiskerRight, ← whiskerRight_comp_tensorHom] at h
    exact h

end UMTC.Detection

module

public import UMTC.SlideForm.Shear
public import UMTC.Slide.Exchange
public import UMTC.ArtinWord.Writhe

/-!
# Weighted writhe of a parallel cable

At a block crossing, the sum of the charges on a cable plays the role
of the charge of the original strand. The crossing that joins the
parallel copy to the sliding component adds its squared charge.
-/

@[expose] public section

noncomputable section

open UMTC.Circuit UMTC.SlideForm
open UMTC.Wiring (flat)

namespace UMTC.Slide

variable {A B : Type} {X Y Z : Circuit.Tree A}

/-- Charges assigned by name pass unchanged through the diagram. -/
theorem writhe_seq_named (f : Gate X Y) (g : Gate Y Z) (x : A → ℝ) :
    (f.seq g).writhe (x ∘ X.name) = f.writhe (x ∘ X.name) + g.writhe (x ∘ Y.name) := by
  have h : (x ∘ X.name) ∘ f.perm.symm = x ∘ Y.name := by
    funext i
    simp only [Function.comp_apply, ← f.name_perm (f.perm.symm i), Equiv.apply_symm_apply]
  rw [Gate.writhe, h]

/-- Total charge on each bundle. -/
def cableCharge (τ : A → Circuit.Tree B) (x : B → ℝ) (a : A) : ℝ :=
  ∑ i : (τ a).Port, x ((τ a).name i)

theorem cableCharge_sum (τ : A → Circuit.Tree B) (x : B → ℝ) (X : Circuit.Tree A) :
    (∑ i : (flat τ X).Port, x ((flat τ X).name i)) =
      ∑ i : X.Port, cableCharge τ x (X.name i) := by
  rw [← (flatPort τ X).sum_comp, Fintype.sum_sigma]
  simp only [flatPort_name, cableCharge]

/-- Replacing strands by parallel cables substitutes their total charges
into the weighted writhe. -/
theorem writhe_cable (τ : A → Circuit.Tree B) (g : Gate X Y) (x : B → ℝ) :
    (cable τ g).writhe (x ∘ (flat τ X).name) =
      g.writhe (cableCharge τ x ∘ X.name) := by
  induction g with
  | seq f g ih jh =>
    rw [cable, writhe_seq_named, writhe_seq_named, ih, jh]
  | par f g ih jh => exact congrArg₂ (· + ·) ih jh
  | over X Y =>
    exact congrArg₂ (· * ·) (cableCharge_sum τ x X) (cableCharge_sum τ x Y)
  | under X Y =>
    exact congrArg Neg.neg (congrArg₂ (· * ·) (cableCharge_sum τ x X) (cableCharge_sum τ x Y))
  | _ => rfl

variable (a : A)

theorem cableCharge_replacement (x : Option A → ℝ) :
    cableCharge (replacement a) x = shear a x := by
  funext i
  cases i with
  | none =>
    change (∑ j : Unit ⊕ Unit, x (Sum.elim (fun _ => some a) (fun _ => none) j)) = _
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
    rfl
  | some b =>
    change (∑ _ : Unit, x (some b)) = _
    rw [Fintype.sum_unique]
    rfl

theorem writhe_exchange (X : Circuit.Tree (Option A)) (x : Option A → ℝ) :
    (exchange a X).writhe (x ∘ (flat (replacement a) (boundary a X)).name) = x (some a) ^ 2 := by
  change (0 + ((∑ _ : Unit, x (some a)) * (∑ _ : Unit, x (some a)) + 0 + 0)) + 0 = _
  rw [Fintype.sum_unique, sq, zero_add, add_zero, add_zero, add_zero]

/-- The joining crossing contributes precisely one positive twist. -/
theorem writhe_slid {X : Circuit.Tree (Option A)} (g : Gate (boundary a X) (boundary a X))
    (x : Option A → ℝ) :
    (slid a g).writhe (x ∘ (flat (replacement a) (boundary a X)).name) =
      g.writhe (shear a x ∘ (boundary a X).name) + x (some a) ^ 2 := by
  rw [slid, writhe_seq_named, writhe_cable, cableCharge_replacement, writhe_exchange]

end UMTC.Slide

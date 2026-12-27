module

public import UMTC.BraidColor.Permutation
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braid operators on arbitrary objects

The permutation transports objects along the strands. Labeling the
components of the closure gives the same objects at both ends, hence
an endomorphism of their left-associated tensor product.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory

namespace UMTC.RibbonWord

universe u v

variable (C : Type u) [CategoryTheory.Category.{v} C] [MonoidalCategory C]

/-- Tensor the strands from left to right, starting at the tensor unit. -/
def comb : (n : ℕ) → (Fin n → C) → C
  | 0, _ => 𝟙_ C
  | n + 1, x => comb n (Fin.init x) ⊗ x (Fin.last n)

variable [BraidedCategory C] {n : ℕ}

/-- Cross the last two strands, using the inverse braiding for a negative crossing. -/
def last (X A B : C) (neg : Bool) : (X ⊗ A) ⊗ B ⟶ (X ⊗ B) ⊗ A :=
  (α_ X A B).hom ≫ X ◁ (if neg then (β_ B A).inv else (β_ A B).hom) ≫ (α_ X B A).inv

/-- A crossing with `l` strands to the left and `r` strands to the right. -/
def surrounded (l : ℕ) (neg : Bool) :
    (r : ℕ) → (x y : Fin (l + 2 + r) → C) → Crossing.Tracks l r neg x y →
      (comb C (l + 2 + r) x ⟶ comb C (l + 2 + r) y)
  | 0, x, _, h =>
    last C (comb C l (Fin.init (Fin.init x)))
      (Fin.init x (Fin.last l)) (x (Fin.last (l + 1))) neg ≫
      ((eqToHom (congrArg (comb C l) h.prefix.symm) ⊗ₘ eqToHom h.penultimate.symm) ⊗ₘ
        eqToHom h.final.symm)
  | r + 1, x, y, h =>
    surrounded l neg r (Fin.init x) (Fin.init y) h.init ⊗ₘ eqToHom h.last.symm

/-- The Artin generator on the given objects. -/
def artin (g : Crossing n) (x y : Fin n → C)
    (h : ∀ i, y (g.swap i) = x i) : comb C n x ⟶ comb C n y := by
  rcases g with ⟨l,r,rfl,b⟩
  exact surrounded C l b r x y h

/-- Compose in list order, pulling the output objects back through each suffix. -/
def word : (w : List (Crossing n)) → (x y : Fin n → C) →
    (∀ i, y (Crossing.permutation w i) = x i) → (comb C n x ⟶ comb C n y)
  | [], _, _, h => eqToHom (congrArg (comb C n) (funext h).symm)
  | g :: w, x, y, h =>
    artin C g x (y ∘ Crossing.permutation w) h ≫
      word w (y ∘ Crossing.permutation w) y (fun _ => rfl)

/-- The endomorphism whose ribbon trace evaluates the colored closure. -/
def closure (w : List (Crossing n)) (x : Crossing.Cycle w → C) :
    comb C n (x ∘ Crossing.cycle w) ⟶ comb C n (x ∘ Crossing.cycle w) :=
  word C w (x ∘ Crossing.cycle w) (x ∘ Crossing.cycle w)
    (fun i => congrArg x (Crossing.cycle_permutation w i))

end UMTC.RibbonWord

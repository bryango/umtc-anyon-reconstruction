module

public import UMTC.BraidColor.Crossing
public import UMTC.BraidColor.Permutation

/-!
# The ribbon trace of a colored braid

Colors follow the strands through the crossings. A coloring of the
components of the closure makes the composite an endomorphism of the
tensor product of simple objects. Its ribbon trace gives the link
evaluation with the framing of the braid diagram. The surgery sum adds
the prescribed extra twists and the Kirby weights.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.UnitaryModularCategory

variable (C : UnitaryModularCategory) {n : ℕ}

/-- Cross the pair of adjacent strands following `l` spectators.
Each of the `r` remaining strands carries the identity morphism. -/
def coloredSurrounded (l : ℕ) (neg : Bool) :
    (r : ℕ) → (x y : Fin (l + 2 + r) → C.Label) → Crossing.Tracks l r neg x y →
      (C.coloredComb (l + 2 + r) x ⟶ C.coloredComb (l + 2 + r) y)
  | 0, x, _, h =>
    C.coloredLast (C.coloredComb l (Fin.init (Fin.init x)))
      (C.strand (Fin.init x (Fin.last l))) (C.strand (x (Fin.last (l + 1)))) neg ≫
      ((eqToHom (congrArg (C.coloredComb l) h.prefix.symm) ⊗ₘ
        eqToHom (congrArg C.strand h.penultimate.symm)) ⊗ₘ
        eqToHom (congrArg C.strand h.final.symm))
  | r + 1, x, y, h =>
    coloredSurrounded l neg r (Fin.init x) (Fin.init y) h.init ⊗ₘ
      eqToHom (congrArg C.strand h.last.symm)

/-- An Artin generator with the given input and output colors. -/
def coloredArtin (g : Crossing n) (x y : Fin n → C.Label)
    (h : ∀ i, y (g.swap i) = x i) : C.coloredComb n x ⟶ C.coloredComb n y := by
  rcases g with ⟨l,r,rfl,b⟩
  exact C.coloredSurrounded l b r x y h

/-- Compose in list order, pulling the final colors back through each suffix. -/
def coloredWord : (w : List (Crossing n)) → (x y : Fin n → C.Label) →
    (∀ i, y (Crossing.permutation w i) = x i) → (C.coloredComb n x ⟶ C.coloredComb n y)
  | [], _, _, h => eqToHom (congrArg (C.coloredComb n) (funext h).symm)
  | g :: w, x, y, h =>
    C.coloredArtin g x (y ∘ Crossing.permutation w) h ≫
      coloredWord w (y ∘ Crossing.permutation w) y (fun _ => rfl)

/-- The ribbon trace of the endomorphism with the given component colors. -/
def coloredTrace (w : List (Crossing n)) (x : Crossing.Cycle w → C.Label) : ℂ :=
  C.qtrace (C.coloredWord w (x ∘ Crossing.cycle w) (x ∘ Crossing.cycle w)
    (fun i => congrArg x (Crossing.cycle_permutation w i)))

/-- The normalized Kirby sum before the surgery signature correction. -/
def coloredSurgery (b : FramedBraid) : ℂ :=
  (C.D ^ (Fintype.card (Crossing.Cycle b.word) + 1))⁻¹ *
    ∑ x : Crossing.Cycle b.word → C.Label,
      (∏ k, C.d (x k) * C.twist (x k) ^ b.framing k) * C.coloredTrace b.word x

end UMTC.UnitaryModularCategory

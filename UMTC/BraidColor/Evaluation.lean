module

public import UMTC.BraidColor.Statement
public import UMTC.BraidColor.Retract
import UMTC.BraidColor.LastNatural

/-!
# Evaluation of the colored closure

Naturality of braiding and reassociation intertwines each colored
crossing with the crossing on the sum of all simple objects.
For a coloring of the closure the two endpoints have the same inclusion.
Cyclicity of the ribbon trace then replaces the input projector by the
trace on the colored tensor product itself.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open scoped Classical

namespace UMTC.UnitaryModularCategory

variable (C : UnitaryModularCategory) {n : ℕ}

private theorem eqToHom_incl {a b : C.Label} (h : a = b) :
    eqToHom (congrArg C.strand h) ≫ C.sums.incl id b = C.sums.incl id a := by
  subst b
  exact CategoryTheory.Category.id_comp _

private theorem eqToHom_coloredIncl {x y : Fin n → C.Label} (h : x = y) :
    eqToHom (congrArg (C.coloredComb n) h) ≫ C.coloredIncl n y = C.coloredIncl n x := by
  subst y
  exact CategoryTheory.Category.id_comp _

theorem coloredSurrounded_intertwine (l : ℕ) (neg : Bool) (r : ℕ)
    (x y : Fin (l + 2 + r) → C.Label) (h : Crossing.Tracks l r neg x y) :
    C.coloredIncl _ x ≫ C.braidSurrounded l neg r =
      C.coloredSurrounded l neg r x y h ≫ C.coloredIncl _ y := by
  induction r with
  | zero =>
    erw [coloredSurrounded, braidSurrounded, coloredIncl, coloredIncl, coloredIncl, coloredIncl,
      CategoryTheory.Category.assoc, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      C.eqToHom_coloredIncl h.prefix.symm, C.eqToHom_incl h.penultimate.symm,
      C.eqToHom_incl h.final.symm]
    exact C.coloredLast_natural _ _ _ neg
  | succ r ih =>
    erw [coloredSurrounded, braidSurrounded, coloredIncl, coloredIncl,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ih _ _ h.init,
      C.eqToHom_incl h.last.symm, CategoryTheory.Category.comp_id]
    rfl

theorem coloredArtin_intertwine (g : Crossing n) (x y : Fin n → C.Label)
    (h : ∀ i, y (g.swap i) = x i) :
    C.coloredIncl n x ≫ C.braidArtin g = C.coloredArtin g x y h ≫ C.coloredIncl n y := by
  rcases g with ⟨l,r,rfl,b⟩
  exact C.coloredSurrounded_intertwine l b r x y h

/-- The colored braid occupies the summand indexed by its strand colors. -/
theorem coloredWord_intertwine (w : List (Crossing n)) (x y : Fin n → C.Label)
    (h : ∀ i, y (Crossing.permutation w i) = x i) :
    C.coloredIncl n x ≫ C.braidWord w = C.coloredWord w x y h ≫ C.coloredIncl n y := by
  induction w generalizing x y with
  | nil =>
    rw [braidWord, CategoryTheory.Category.comp_id]
    exact (C.eqToHom_coloredIncl (funext (show ∀ i, y i = x i from h)).symm).symm
  | cons g w ih =>
    rw [braidWord, coloredWord, ← CategoryTheory.Category.assoc,
      C.coloredArtin_intertwine g x (y ∘ Crossing.permutation w) h,
      CategoryTheory.Category.assoc, ih (y ∘ Crossing.permutation w) y (fun _ => rfl),
      CategoryTheory.Category.assoc]

/-- For strand colors fixed by the permutation, the braid preserves their summand. -/
theorem closedBraid_eq_qtrace_coloredWord (w : List (Crossing n)) (x : Fin n → C.Label)
    (h : ∀ i, x (Crossing.permutation w i) = x i) :
    C.closedBraid w x = C.qtrace (C.coloredWord w x x h) :=
  C.closedBraid_of_intertwine w x _ (C.coloredWord_intertwine w x x h)

/-- The trace with input projectors equals the ordinary colored ribbon trace. -/
theorem closedBraid_eq_coloredTrace (w : List (Crossing n))
    (x : Crossing.Cycle w → C.Label) :
    C.closedBraid w (x ∘ Crossing.cycle w) = C.coloredTrace w x :=
  C.closedBraid_eq_qtrace_coloredWord w _ (fun i => congrArg x (Crossing.cycle_permutation w i))

/-- The two formulas for the surgery sum agree before the signature correction. -/
theorem surgeryBraid_eq_coloredSurgery (b : FramedBraid) :
    C.surgeryBraid b = C.coloredSurgery b := by
  simp only [surgeryBraid, coloredSurgery, C.closedBraid_eq_coloredTrace]

end UMTC.UnitaryModularCategory

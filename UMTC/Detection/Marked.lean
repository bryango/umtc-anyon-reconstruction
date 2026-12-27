module

public import UMTC.Detection.Recover
public import UMTC.Circuit.Marked
import UMTC.Detection.Lift
import UMTC.Circuit.Naturality

/-!
# Recovering every marked braid closure

A name on each cycle of an Artin word lifts it to a closed test. Naturality
allows the projection onto those names to pass through the entire word.
Thus one common relabeling identifies all colored braid closures, including
closures with independent Kirby sums on any subset of the components.
-/

public section

open CategoryTheory
open scoped Classical

namespace UMTC.Circuit.Test

open Detection

variable {A : Type} {n : ℕ}

/-- A test representing one Artin word with prescribed names on its components. -/
theorem ofWord (w : List (Crossing n)) (x : Crossing.Cycle w → A) :
    ∃ t : Test A, ∀ (C : UMTC.Category) (ρ : A → C.Label),
      t.value C ρ = Model.closedBraid C w ((ρ ∘ x) ∘ Crossing.cycle w) := by
  let y := x ∘ Crossing.cycle w
  obtain ⟨g,hg⟩ := Lift.closed w x
  refine ⟨⟨named y,g⟩, fun C ρ => ?_⟩
  let j := iso C y
  let f := (named y).color C (ρ ∘ (named y).name) ≫ g.eval (fun _ => Model.generator C)
  let h := Model.colorMap C n (ρ ∘ y) ≫ Model.braidMapWord C w
  have he : f ≫ j.hom = j.hom ≫ h := by
    unfold f h j
    rw [CategoryTheory.Category.assoc, hg, ← CategoryTheory.Category.assoc, color_iso,
      CategoryTheory.Category.assoc]
  change Model.qtrace (g.eval (fun a => Model.simple C (ρ a))) = Model.qtrace h
  rw [← g.qtrace_color C ρ]
  calc
    _ = Model.qtrace ((f ≫ j.hom) ≫ j.inv) := by
      rw [CategoryTheory.Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.comp_id]
    _ = _ := by rw [Model.qtrace_cyclic, he, Iso.inv_hom_id_assoc]

namespace Matching

variable {C B : UMTC.Category}

/-- One matching assignment compares every fixed-color braid closure. -/
theorem closedBraid {ρ : C.Label → B.Label} (h : Matching C B ρ)
    (w : List (Crossing n)) (x : Crossing.Cycle w → C.Label) :
    Model.closedBraid C w (x ∘ Crossing.cycle w) =
      Model.closedBraid B w ((ρ ∘ x) ∘ Crossing.cycle w) := by
  obtain ⟨t,ht⟩ := ofWord w x
  exact (ht C id).symm.trans ((h.value t).trans (ht B ρ))

variable {e : C.Label ≃ B.Label} (h : Matching C B e)

include h

theorem markWeight_eq (ρ : A → C.Label) (m : Option A) (i : C.Label) :
    markWeight C ρ m i = markWeight B (e ∘ ρ) m (e i) := by
  cases m with
  | none => rw [markWeight, markWeight, h.d, h.total]
  | some a =>
    by_cases he : i = ρ a
    · erw [markWeight, markWeight, ite_eq_left he, ite_eq_left (congrArg e he)]
    · erw [markWeight, markWeight, ite_eq_right he, ite_eq_right (e.injective.ne he)]

/-- A single equivalence simultaneously identifies all marked link evaluations. -/
theorem marked (b : FramedBraid) (m : Crossing.Cycle b.word → Option A)
    (ρ : A → C.Label) :
    b.marked C m ρ = b.marked B m (e ∘ ρ) := by
  unfold FramedBraid.marked
  refine Fintype.sum_equiv ((Equiv.refl _).arrowCongr e) _ _ fun x => ?_
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => ?_) (h.closedBraid b.word x)
  rw [h.markWeight_eq, h.twist]
  rfl

end Matching

end UMTC.Circuit.Test

module

public import UMTC.Probe.Sum
public import UMTC.Circuit.Test

/-!
# One vacuum pair per name

A newly adjoined pair has a fresh name relative to the unprocessed tests.
It is consequently invisible to all of them, so the single-pair formula
can be iterated without moving an operator past a projection.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace UMTC.Circuit

variable {A : Type} {X : Tree A}

namespace Tree

/-- Sum the color of each base pair, leaving the original strands unsummed. -/
def filters (X : Tree A) (C : UMTC.Category) (s : Finset A) (x : X.Port → C.Label) : ℂ :=
  ∏ a ∈ s, ∑ u, C.d u ^ 2 / C.D * X.probeWeight C a u x

theorem filters_base (X : Tree A) (C : UMTC.Category) (s : Finset A)
    {a : A} (ha : a ∉ s) (b : (base a).Port → C.Label) (x : X.Port → C.Label) :
    ((base a).pair X).filters C s (Sum.elim b x) = X.filters C s x := by
  refine Finset.prod_congr rfl fun i hi => Finset.sum_congr rfl fun u _ => ?_
  have h : a ≠ i := by rintro rfl; exact ha hi
  have hb : (base a).probeWeight C i u b = 1 := by
    apply Finset.prod_eq_one
    rintro (_|_) _
    · exact ite_eq_right h
    · exact ite_eq_right h
  erw [probeWeight_pair, show (Sum.elim b x) ∘ Sum.inl = b from rfl, hb, one_mul]
  rfl

end Tree

namespace Gate

theorem functional_sum (g : Gate X X) (C : UMTC.Category) {I : Type} [Fintype I]
    (w : I → ℂ) (h : I → (X.Port → C.Label) → ℂ) :
    (∑ i, w i * g.functional C (h i)) =
    g.functional C (fun x => ∑ i, w i * h i x) := by
  simp only [functional, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => ?_
  ac_rfl

/-- Testing any finite set can be implemented by an ordinary expression
independent of the category in which it will be evaluated. -/
theorem withProbes (s : Finset A) (g : Gate X X) :
    ∃ (Y : Tree A) (u : Gate Y Y), ∀ C : UMTC.Category,
      u.raw C = g.functional C (X.filters C s) := by
  induction s using Finset.induction_on generalizing X with
  | empty =>
    refine ⟨X, g, fun C => ?_⟩
    rw [← g.functional_one]
    apply congrArg (g.functional C)
    funext x
    simp [Tree.filters]
  | @insert a s ha ih =>
    obtain ⟨Y, u, hu⟩ := ih (g.withProbe a)
    refine ⟨Y, u, fun C => ?_⟩
    rw [hu, functional_withProbe, functional_sum]
    apply congrArg (g.functional C)
    funext x
    simp only [Tree.filters_base X C s ha]
    unfold Tree.filters
    rw [Finset.prod_insert ha, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by ac_rfl

end Gate

end UMTC.Circuit

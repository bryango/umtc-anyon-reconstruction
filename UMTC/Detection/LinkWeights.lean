module

public import UMTC.Detection.LinkPartial
public import UMTC.Detection.LinkStatement
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Probe factors on the actual components of a link

Testing one input strand gives a nonzero factor exactly when it is
unnamed or has the prescribed color. Every component has at least one
input strand, so this detects precisely all the marked component colors.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace UMTC.MarkedLink

variable {A : Type} (L : MarkedLink A) (C : UMTC.Category) (ρ : A → C.Label)

/-- The probe on a single strand, including its color constraint. -/
def test : Option A → C.Label → ℂ
  | none, _ => 1
  | some a, i => if ρ a = i then (C.D / C.d (ρ a)) ^ 2 else 0

theorem partialSelect_eq [Fintype A] (t : Circuit.Test (Option A)) (x : t.tree.Port → C.Label) :
    t.partialSelect C ρ x = ∏ p, test C ρ (t.tree.name p) (x p) := by
  unfold Circuit.Test.partialSelect Circuit.Tree.probeWeight
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun p _ => ?_
  cases t.tree.name p with
  | none => simp [test]
  | some a =>
    simp only [Option.some.injEq, test]
    rw [Finset.prod_ite_eq, ite_eq_left (Finset.mem_univ _)]

/-- Assign one simple color to each embedded component and check its mark. -/
def accepts (x : L.link.Component → C.Label) : Prop :=
  ∀ (k : L.link.Component) (a : A), L.mark k = some a → x k = ρ a

theorem local_weight (x : L.link.Component → C.Label) (hx : L.accepts C ρ x)
    (k : L.link.Component) :
    namedWeight C ρ (L.mark k) * Circuit.markWeight C ρ (L.mark k) (x k) =
      C.d (x k) / C.D := by
  cases h : L.mark k with
  | none => rw [namedWeight, one_mul, Circuit.markWeight]
  | some a => rw [namedWeight, Circuit.markWeight, hx k a h, ite_eq_left rfl, mul_one]

theorem local_test (x : L.link.Component → C.Label) (hx : L.accepts C ρ x)
    (k : L.link.Component) :
    test C ρ (L.mark k) (x k) = testWeight C ρ (L.mark k) := by
  cases h : L.mark k with
  | none => rfl
  | some a => rw [test, hx k a h, ite_eq_left rfl, testWeight]

/-- All unnamed components retain their independent Kirby weights. -/
theorem test_weights (x : L.link.Component → C.Label) :
    (∏ k, C.d (x k) / C.D) *
      (∏ i, test C ρ (L.mark (Crossing.cycle L.braid.word i))
        (x (Crossing.cycle L.braid.word i))) =
    L.cycleFactor C ρ * (L.strandFactor C ρ *
      ∏ k, Circuit.markWeight C ρ (L.mark k) (x k)) := by
  by_cases hx : L.accepts C ρ x
  · rw [mul_left_comm (L.cycleFactor C ρ), mul_comm (L.strandFactor C ρ),
      cycleFactor, ← Finset.prod_mul_distrib]
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun k _ => (L.local_weight C ρ x hx k).symm) ?_
    exact Finset.prod_congr rfl fun i _ => L.local_test C ρ x hx (Crossing.cycle L.braid.word i)
  · unfold accepts at hx
    push Not at hx
    obtain ⟨k, a, hk, hne⟩ := hx
    obtain ⟨i, hi⟩ : ∃ i, Crossing.cycle L.braid.word i = k := Quotient.exists_rep k
    have hm : (∏ k, Circuit.markWeight C ρ (L.mark k) (x k)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ k)
      rw [hk, Circuit.markWeight, ite_eq_right hne]
    rw [hm, mul_zero, mul_zero]
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
    rw [hi, hk, test, ite_eq_right hne.symm]

end UMTC.MarkedLink

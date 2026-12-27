module

public import UMTC.RT.ProbeSurgery
import UMTC.Interpolation.Evaluation
import Mathlib.Data.Fintype.BigOperators

/-!
# Extracting a specified contraction from finitely many surgeries

Fix an assignment of the names in a category of rank r. On the finite
space of assignments, a polynomial in the observations projects onto
the fiber of that assignment. Use a basis of monomials to write this
projector with at most r ^ |A| terms. The probes and coefficients work
for all contractions at once, irrespective of their size.
-/

@[expose] public section

noncomputable section

namespace UMTC

open scoped Classical

namespace DualProbe

variable {A : Type} [Fintype A] (C : UnitaryModularCategory) (ρ : A → C.Label)

/-- A single set of coefficients extracts the weighted value of any
blackboard-framed link. Each summand uses just one unmarked manifold. -/
theorem extract :
    ∃ (m : ℕ) (l : Fin m → List (DualProbe A)) (c : Fin m → ℂ),
      m ≤ Fintype.card C.Label ^ Fintype.card A ∧
      (∀ i, (l i).length < Fintype.card C.Label ^ Fintype.card A) ∧
      ∀ P : DualProbe A, ∀ Z : OrientedThreeManifold.{0} → ℂ, RTFormula C Z →
        weight C ρ * value C ρ P =
          ∑ i, c i * measured (l i ++ [P]) C Z := by
  obtain ⟨p, hp, he⟩ := MarkedLink.positive_dual_weight (A := A) C
  obtain ⟨m, l, c, hm, hl, h⟩ := short_evaluation p hp (value C) ρ
  rw [Fintype.card_fun] at hm hl
  refine ⟨m, l, fun i => weight C ρ * c i, hm, hl, fun P Z hZ => ?_⟩
  rw [h P, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [measured_eq _ C Z hZ, mul_assoc]
  simp only [he, weight, List.map_append, List.prod_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]

variable {n : ℕ} (w : Fin n → Block.Signed A) (p : Wiring.Out w ≃ Wiring.In w)

/-- The probe for a word and pairing is chosen before the category. -/
def contraction : DualProbe A :=
  ⟨(positive_contraction_link w p).link, (positive_contraction_link w p).blackboard⟩

abbrev factor := (positive_contraction_link w p).factor w p

theorem weighted_contraction :
    weight C ρ * value C ρ (contraction w p) =
      (factor w p C.presentation.system ρ : ℂ) * (Block.sig A).signed.contract
        ((Block.sig A).double (C.presentation.system.tensors ρ)) w p := by
  refine ((contraction w p).val.scaled_observation C ρ).trans ?_
  unfold factor ContractionLink.factor contraction
  rw [Complex.ofReal_mul, mul_assoc]
  exact congrArg (_ * ·)
    ((positive_contraction_link w p).evaluate C.presentation.system ρ)

end DualProbe

open DualProbe in
/-- For any fixed coloring, the same lists of probes and coefficients
recover every complete contraction from ordinary surgery evaluations.
The positive factor is determined by the quantum dimensions. -/
theorem extract_contractions {A : Type} [Fintype A] (C : UnitaryModularCategory)
    (ρ : A → C.Label) :
    ∃ (m : ℕ) (l : Fin m → List (DualProbe A)) (c : Fin m → ℂ),
      m ≤ Fintype.card C.Label ^ Fintype.card A ∧
      (∀ i, (l i).length < Fintype.card C.Label ^ Fintype.card A) ∧
      ∀ {n : ℕ} (w : Fin n → Block.Signed A) (p : Wiring.Out w ≃ Wiring.In w)
        (Z : OrientedThreeManifold.{0} → ℂ), RTFormula C Z →
        (factor w p C.presentation.system ρ : ℂ) * (Block.sig A).signed.contract
          ((Block.sig A).double (C.presentation.system.tensors ρ)) w p =
            ∑ i, c i * measured (l i ++ [contraction w p]) C Z := by
  obtain ⟨m, l, c, hm, hl, h⟩ := extract C ρ
  exact ⟨m, l, c, hm, hl, fun w p Z hZ =>
    (weighted_contraction C ρ w p).symm.trans (h (contraction w p) Z hZ)⟩

end UMTC

module

public import UMTC.Wiring.Input
public import UMTC.Wiring.Weight
public import UMTC.Circuit.Reverse
import UMTC.Calculus.Trace
import UMTC.Tensor.Invariance

/-!
# Taking the trace after matching the cables

The reflected permutation returns each cable to its original place.
Cyclicity turns a rank-one summand into a matrix coefficient, so summing
over the projections on the incoming cables produces the contraction.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Circuit UMTC.Model
open scoped Classical

namespace UMTC.Wiring

variable {A : Type} {C : UMTC.Category}

private theorem trace_linear {I : Type} [Fintype I] {X : Obj C}
    (z : ℂ) (f : I → (X ⟶ X)) (g : X ⟶ X) :
    qtrace ((z • ∑ i, f i) ≫ g) = z * ∑ i, qtrace (f i ≫ g) := by
  simp only [Linear.smul_comp, Preadditive.sum_comp, qtrace, entry_smul, entry_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private theorem trace_rank {X Y : Obj C} {x : 𝟙_ (Obj C) ⟶ X} {y : 𝟙_ (Obj C) ⟶ Y}
    {g p : X ⟶ Y} {z : ℂ} (hx : x ≫ p = y) (hz : x ≫ g ≫ dagger y = z • 𝟙 (unitObj C)) :
    qtrace (rankOne x ≫ g ≫ dagger p) = z := by
  subst y
  rw [dagger_comp] at hz
  rw [rankOne, CategoryTheory.Category.assoc, qtrace_cyclic]
  simp only [CategoryTheory.Category.assoc]
  rw [hz]
  change qtrace (z • 𝟙 (simple C C.unit)) = z
  erw [qtrace_simple, entry_smul, entry_id, ite_eq_left rfl, mul_one, C.coherent.modular.unit_dim,
    one_mul]

/-- Closing the product of projections, elementary gates and reflected permutation. -/
theorem closure (N : Network A)
    (g p : Gate (flat cable (inputs N)) (flat cable (outputs N))) (C : UMTC.Category)
    (ρ : A → C.Label)
    (hg : ∀ v : Out N.word → C.Index,
        wave C ρ v (inputs N) ≫ g.eval (read C ρ) ≫ dagger (wave C ρ v (outputs N)) =
          (∏ k, N.graph C.toData ρ v k) • 𝟙 (unitObj C))
    (hp : ∀ v : Out N.word → C.Index,
        wave C ρ v (inputs N) ≫ p.eval (read C ρ) = wave C ρ v (outputs N)) :
    qtrace (((project (inputs N)).seq (g.seq p.reverse)).eval (read C ρ)) =
      N.weight C ρ * N.contraction C.toData ρ := by
  rw [Gate.eval, Gate.eval, Gate.eval_reverse, project_inputs, trace_linear, Network.weight,
    Network.contraction, Signature.contract_eq_sum, mul_assoc]
  apply congrArg (scale C ρ (inputs N) * ·)
  rw [Finset.mul_sum]
  refine Finset.sum_congr (by ext; simp) fun v _ => ?_
  refine (trace_rank (hp v) (hg v)).trans ?_
  rw [Signature.coeff, ← Finset.prod_mul_distrib]
  rfl

end UMTC.Wiring

module

public import UMTC.Slide.Resolution
public import UMTC.Probe.Trace
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Summing over a parallel Kirby cable

For each fixed simple cable B, a linear functional evaluates the remainder
of the diagram after inserting an endomorphism on the two exposed strands.
The crossing sum removes the parallel copy, leaving a single twist phase.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Slide

variable {C : UMTC.Category}

/-- The ribbon trace as a linear functional. -/
def tr (X : Obj C) : (X ⟶ X) →ₗ[ℂ] ℂ where
  toFun := qtrace
  map_add' f g := by simp only [qtrace, entry_add, mul_add, Finset.sum_add_distrib]
  map_smul' z f := qtrace_smul z f

theorem tr_sum {X : Obj C} {ι : Type} [Fintype ι] (f : ι → (X ⟶ X)) :
    qtrace (∑ i, f i) = ∑ i, qtrace (f i) := map_sum (tr X) _ _

/-- Resolve the identity on the cabled component at its distinguished strand. -/
theorem trace_resolve (a i : C.Label) (W : Obj C)
    (g : (simple C a ⊗ (simple C a ⊗ simple C i)) ⊗ W ⟶
      (simple C a ⊗ (simple C a ⊗ simple C i)) ⊗ W) :
    qtrace g =
      ∑ j, ∑ k, qtrace ((simple C a ◁
        (dagger (splitMap C a i j k) ≫ splitMap C a i j k)) ▷ W ≫ g) := by
  have h := congrArg (fun f => qtrace ((simple C a ◁ f) ▷ W ≫ g)) (resolution C a i)
  simpa only [whiskerLeft_id, id_whiskerRight, CategoryTheory.Category.id_comp,
    whiskerLeft_sum, sum_whiskerRight,
    Preadditive.sum_comp, tr_sum] using h.symm

/-- The cable crossing sandwiched between a splitting and its adjoint. -/
def compressed (C : UMTC.Category) (a i j : C.Label) (k : C.Index) :
    simple C a ⊗ simple C j ⟶ simple C a ⊗ simple C j :=
  simple C a ◁ splitMap C a i j k ≫ cross (simple C a) (simple C i) ≫
    simple C a ◁ dagger (splitMap C a i j k)

/-- The relation between the two closures with the crossing kept in the diagram.
One inverse twist on the sliding component restores its prescribed framing. -/
theorem weighted (a : C.Label) (z : C.Label → ℂ)
    (L : ∀ j : C.Label, (simple C a ⊗ simple C j ⟶ simple C a ⊗ simple C j) →ₗ[ℂ] ℂ)
    (h : ∀ i, z i = ∑ j, ∑ k, L j (compressed C a i j k)) :
    (∑ i, C.d i / C.D * z i) =
      C.twist a * ∑ j, C.d j / C.D * L j (𝟙 _) := by
  simp_rw [h, div_mul_eq_mul_div, div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← mul_assoc]
  apply congrArg (· * C.D⁻¹)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc := congrArg (L j) (crossing_scalar C a j)
  simp only [map_sum, map_smul, smul_eq_mul] at hc
  unfold compressed
  rw [hc]
  ac_rfl

end UMTC.Slide

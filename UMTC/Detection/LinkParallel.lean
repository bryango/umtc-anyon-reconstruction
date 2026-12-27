module

public import UMTC.Detection.LinkPartial
public import UMTC.Circuit.Parallel
import UMTC.Calculus.Elementary
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Products of partially marked closures

The input colors of disjoint braid closures are independent before testing.
At a fixed assignment of the marked colors the strand tests factor,
so all unnamed components retain their own Kirby sums.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Classical
open UMTC.Model

namespace UMTC.Circuit.Test

variable {A : Type} [Fintype A] (s t : Test (Option A)) (C : UMTC.Category) (ρ : A → C.Label)

theorem partialSelect_par (x : s.tree.Port → C.Label) (y : t.tree.Port → C.Label) :
    (s.par t).partialSelect C ρ (Sum.elim x y) =
      s.partialSelect C ρ x * t.partialSelect C ρ y := by
  unfold partialSelect
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun a _ =>
    Tree.probeWeight_pair s.tree t.tree C (some a) (ρ a) (Sum.elim x y)

private def term (x : s.tree.Port → C.Label) : ℂ :=
  s.partialSelect C ρ x * qtrace (s.tree.color C x ≫ s.gate.eval (fun _ => generator C))

private theorem term_par (x : s.tree.Port → C.Label) (y : t.tree.Port → C.Label) :
    (s.par t).term C ρ (Sum.elim x y) = s.term C ρ x * t.term C ρ y := by
  unfold term
  rw [partialSelect_par, mul_mul_mul_comm (s.partialSelect C ρ x)
    (qtrace _) (t.partialSelect C ρ y)]
  refine congrArg (fun z : ℂ => (s.partialSelect C ρ x * t.partialSelect C ρ y) * z) ?_
  change qtrace ((s.tree.color C x ⊗ₘ t.tree.color C y) ≫
    (s.gate.eval (fun _ => generator C) ⊗ₘ t.gate.eval (fun _ => generator C))) = _
  rw [tensorHom_comp_tensorHom, qtrace_tensor]

theorem partialObserve_empty :
    (empty : Test (Option A)).partialObserve C ρ = 1 := by
  let z : Test (Option A) := empty
  let _ : IsEmpty z.gate.Cycle := ⟨fun c => Empty.elim c.out⟩
  let _ : IsEmpty z.tree.Port := inferInstanceAs (IsEmpty Empty)
  change z.partialObserve C ρ = _
  rw [partialObserve, Gate.functional, Fintype.sum_unique, Fintype.prod_empty, one_mul]
  have hs (x : z.tree.Port → C.Label) : z.partialSelect C ρ x = 1 := by
    unfold partialSelect
    refine Finset.prod_eq_one fun a _ => ?_
    exact Fintype.prod_empty _
  rw [hs, one_mul]
  change qtrace (𝟙 (simple C C.unit) ≫ 𝟙 _) = _
  rw [CategoryTheory.Category.id_comp, qtrace_id_simple, C.coherent.modular.unit_dim]

theorem partialObserve_par :
    (s.par t).partialObserve C ρ = s.partialObserve C ρ * t.partialObserve C ρ := by
  refine (@sumCycles s.tree.Port t.tree.Port C.Label _ _ s.gate.perm t.gate.perm
    (s.par t).gate.perm s.gate.instFintypeCycle t.gate.instFintypeCycle
      (s.par t).gate.instFintypeCycle _ rfl (fun i => C.d i / C.D) ((s.par t).term C ρ)).trans ?_
  unfold partialObserve Gate.functional
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [term_par]
  unfold term
  simp only [Function.comp_def, Gate.cycle]
  ac_rfl

theorem partialObserve_parallel (l : List (Test (Option A))) (C : UMTC.Category)
    (ρ : A → C.Label) :
    (parallel l).partialObserve C ρ = (l.map (fun t => t.partialObserve C ρ)).prod := by
  induction l with
  | nil => exact partialObserve_empty C ρ
  | cons s l ih => rw [parallel, partialObserve_par, ih, List.map_cons, List.prod_cons]

end UMTC.Circuit.Test

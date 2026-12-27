module

public import UMTC.Ambient.Presentation
public import UMTC.Calculus.Definitions

/-!
# Color projections on the generating object

Each input color selects its simple summand of the orthogonal sum.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.PresentedCategory

variable (C : PresentedCategory)

/-- The orthogonal sum of the simple labels, each taken once. -/
def braidGenerator : C.Carrier := C.bases.T (Model.generator C.system)

/-- Project the generating object onto the summand of color `a`. -/
def braidProjection (a : C.system.Label) : C.braidGenerator ⟶ C.braidGenerator :=
  TauCeti.dagger (C.bases.incl (Model.generator C.system) a) ≫
    C.bases.incl (Model.generator C.system) a

/-- In orthonormal coordinates this projection is a diagonal matrix. -/
theorem braidProjection_eq (a : C.system.Label) :
    C.braidProjection a = C.bases.toSums.functor.map
      (Model.central (Model.generator C.system) (fun b => Tensor.delta b a)) := by
  change _ = C.bases.toSums.map _
  unfold Ambient.Sums.map
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single a]
    · simp [Tensor.delta, Model.generator]
      rfl
    · intro y _ hy
      simp [Model.entry_central, Ne.symm hy]
    · simp
  · intro x _ hx
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [Model.entry_central, Tensor.delta, Model.generator, hx]
  · simp

end UMTC.PresentedCategory

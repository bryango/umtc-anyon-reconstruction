module

public import UMTC.Calculus.ExtensionPieces
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A multilinear extension of the separated diagrams

Extract the diagonal coefficients along the cup and bent splittings at
each connecting port. Close each remaining port by the quantum trace.
Contraction against the values of the separated graphs gives a concrete
extension on the entire space of coupons. The exterior of a geometric
link can have further contributions away from the separated inputs.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace UMTC

namespace BandLink

variable (L : BandLink) (C : UMTC.Category) (ρ : L.Var → C.Label)

/-- The value of the separated graphs apart from the local trace cables. -/
def coefficient (v : L.Choices C) : ℂ :=
  (∏ a, Model.qtrace (𝟙 (Model.simple C (ρ a)))) *
    ∏ j : L.Ball, (L.pieces.get j).coefficient C ρ (fun k => v (.inr ⟨j,k⟩))

/-- A finite sum of products of linear functionals, one for each port. -/
def extension : MultilinearMap (RingHom.id ℂ) (L.Slots C ρ) ℂ :=
  ∑ v : L.Choices C, (MultilinearMap.mkPiRing ℂ L.Port (L.coefficient C ρ v)).compLinearMap
    (fun k => (L.cable k).functional C ρ (v k))

theorem extension_apply (f : ∀ k, L.Slots C ρ k) :
    L.extension C ρ f = ∑ v : L.Choices C,
      (∏ k, (L.cable k).functional C ρ (v k) (f k)) * L.coefficient C ρ v := by
  simp only [extension, sum_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiRing_apply, smul_eq_mul]

/-- At separated inputs only the matching tuple of diagonal indices can contribute. -/
theorem extension_separate (u : L.Decorations C ρ) :
    L.extension C ρ (L.insert C ρ u) = L.separated C ρ u := by
  let v : L.Choices C := fun k => (L.cable k).index C ρ (u k)
  rw [extension_apply, Finset.sum_eq_single v]
  · rw [Fintype.prod_sum_type, Fintype.prod_sigma]
    have hb : (∏ k : L.BasePort,
        (L.cable (.inl k)).functional C ρ (v (.inl k)) (L.insert C ρ u (.inl k))) = 1 :=
      Finset.prod_eq_one fun k _ => Cable.functional_band C ρ _ (u (.inl k))
    rw [hb, one_mul, coefficient, separated, mul_left_comm, ← Finset.prod_mul_distrib]
    refine congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
    exact (L.pieces.get j).coefficient_separate C ρ (fun k => u (.inr ⟨j,k⟩))
  · intro w _ hw
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hw
    have hz := (L.cable k).functional_off C ρ (w k) (u k) hk
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ k) hz) _
  · simp

end BandLink

namespace LinkExterior

/-- The coordinate extension witnesses consistency of the gluing rule for every category. -/
def diagonal (C : UMTC.Category) : LinkExterior C where
  form L := L.extension C
  separate L := L.extension_separate C

end LinkExterior

theorem LinkExterior.exists (C : UMTC.Category) : Nonempty (LinkExterior C) :=
  ⟨LinkExterior.diagonal C⟩

end UMTC

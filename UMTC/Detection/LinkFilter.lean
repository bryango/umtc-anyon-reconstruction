module

public import UMTC.Detection.LinkPartial
public import UMTC.Probe.Iterate
public import UMTC.Surgery.Moments
import UMTC.Probe.Moments

/-!
# Probes on the named components

A probe selects all occurrences of one name. The list of probes is the
image of the name set under `some`, leaving every unnamed component free
to carry its own Kirby color.
-/

public section

open scoped Classical

namespace UMTC.Circuit.Test

variable {A : Type} [Fintype A] (t : Test (Option A))

/-- At fixed strand colors, expand the independent colors of the probes. -/
theorem partial_filters (C : UMTC.Category) (x : t.tree.Port → C.Label) :
    t.tree.filters C (Finset.univ.image some) x =
      ∑ ρ : A → C.Label, (C.weight ρ : ℂ) * t.partialSelect C ρ x := by
  rw [Tree.filters, Finset.prod_image (fun _ _ _ _ h => Option.some.inj h), Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.prod_mul_distrib, partialSelect, Data.weight, Complex.ofReal_prod]
  refine congrArg (· * _) (Finset.prod_congr rfl fun a _ => ?_)
  simp only [sq, Data.d, Data.D, Complex.ofReal_mul, Complex.ofReal_div, div_mul_eq_mul_div]

/-- One ordinary framed braid computes the moment in every category. -/
theorem partial_moment :
    ∃ b : FramedBraid, ∀ C : UMTC.Category, C.toData.braidSum b = C.D⁻¹ *
      ∑ ρ : A → C.Label, (C.weight ρ : ℂ) * t.partialObserve C ρ := by
  obtain ⟨_, u, hu⟩ := t.gate.withProbes (Finset.univ.image some)
  obtain ⟨b, hb⟩ := u.compile
  refine ⟨b, fun C => ?_⟩
  rw [hb, hu]
  unfold partialObserve
  rw [Gate.functional_sum, funext (t.partial_filters C)]

end UMTC.Circuit.Test

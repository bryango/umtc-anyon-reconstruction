module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# A dimension bound for interpolation

Choose a basis from the given family of functions. Every function in
its span is a linear combination of at most as many members as there
are points in the domain.
-/

public section

namespace UMTC

theorem short_linear_combination {X T : Type} [Fintype X] (v : T → X → ℂ)
    (x : X → ℂ) (h : x ∈ Submodule.span ℂ (Set.range v)) :
    ∃ (n : ℕ) (t : Fin n → T) (c : Fin n → ℂ),
      n ≤ Fintype.card X ∧ x = ∑ i, c i • v (t i) := by
  obtain ⟨b,hb,hs,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ (Set.range v)
  rw [← hs] at h
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp h
  refine ⟨_, fun i => Classical.choose (hb i), c, ?_, ?_⟩
  · exact (Submodule.span ℂ (Set.range v)).finrank_le.trans_eq (Module.finrank_pi ℂ)
  · exact hc.symm.trans (Finset.sum_congr rfl fun i _ =>
      congrArg (c i • ·) (Classical.choose_spec (hb i)).symm)

end UMTC

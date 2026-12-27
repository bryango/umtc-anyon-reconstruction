module

public import UMTC.Probe.Select
public import UMTC.Circuit.Parallel
public import UMTC.Detection.Recover
import UMTC.FiniteMoments
import UMTC.Clear.Elimination
import UMTC.Compiler.Compile

/-!
# Mixed moments as ordinary closed braid evaluations

Parallel placement multiplies the observables at one assignment.
One vacuum pair for every name makes the assignment common to all factors.
All meridians are then replaced by additional upward braid strands.
-/

public section

namespace UMTC.Circuit

open scoped Classical

variable {A : Type} [Nonempty A]

theorem Gate.compile {X : Tree A} (g : Gate X X) :
    ∃ b : FramedBraid, ∀ C : UMTC.Category, C.toData.braidSum b = C.D⁻¹ * g.raw C := by
  obtain ⟨Y, u, hu, he⟩ := g.clear
  obtain ⟨b, hb⟩ := hu.compile
  exact ⟨b, fun C => (hb C).trans (congrArg (C.D⁻¹ * ·) (he C))⟩

variable [Fintype A]

theorem Test.realize_moment (l : List (Test A)) :
    ∃ b : FramedBraid, ∀ C : UMTC.Category,
      C.toData.braidSum b = C.D⁻¹ *
        ∑ ρ : A → C.Label, (C.weight ρ : ℂ) * (l.map (fun t => t.observe C ρ)).prod := by
  let t := Test.parallel l
  obtain ⟨Y, u, hu⟩ := t.gate.withProbes Finset.univ
  obtain ⟨b, hb⟩ := u.compile
  refine ⟨b, fun C => ?_⟩
  rw [hb, hu, t.functional_filters]
  simp only [t, Test.observe_parallel]

variable {C B : UMTC.Category}

/-- Equality of the ordinary framed braid surgery sums gives a single
bijection matching all named braids at once. -/
theorem matching_of_braidSum (hD : C.D = B.D)
    (h : ∀ b, C.toData.braidSum b = B.toData.braidSum b) :
    ∃ e : C.Label ≃ B.Label, Test.Matching C B e := by
  let _ : Nonempty C.Label := ⟨C.unit⟩
  have hm (l : List (Test C.Label)) :
      (∑ ρ : C.Label → C.Label, (C.weight ρ : ℂ) * (l.map (fun t => t.observe C ρ)).prod) =
      ∑ ρ : C.Label → B.Label, (B.weight ρ : ℂ) * (l.map (fun t => t.observe B ρ)).prod := by
    obtain ⟨b, hb⟩ := Test.realize_moment l
    have hx := h b
    rw [hb, hb, hD] at hx
    exact mul_left_cancel₀ (inv_ne_zero B.D_ne) hx
  obtain ⟨f, hf⟩ := finite_moment_match C.toData.weight B.toData.weight
    C.toData.weight_pos B.toData.weight_pos (fun ρ (t : Test C.Label) => t.observe C ρ)
    (fun ρ (t : Test C.Label) => t.observe B ρ) hm id
  have hmatch : Test.Matching C B f := ⟨hD, hf⟩
  exact ⟨Equiv.ofBijective f hmatch.bijective, hmatch⟩

end UMTC.Circuit

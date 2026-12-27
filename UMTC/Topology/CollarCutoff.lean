module

public import UMTC.Topology.BasicInputs
import Mathlib.Topology.UrysohnsLemma

/-!
# A uniform cutoff on a compact collar

Compactness supplies a common neighborhood of time zero for every
point of the collar base. Urysohn's lemma gives the cutoff in time.
-/

public section

namespace UMTC.Topology

open UMTC.Embedding

/-- A cutoff equal to one on the base and vanishing outside the given
open neighborhood, depending only on the collar parameter. -/
theorem collar_cutoff {A : Type} [TopologicalSpace A] [CompactSpace A]
    (U : Set (A × Time)) (hu : IsOpen U) (h0 : ∀ a : A, (a, 0) ∈ U) :
    ∃ ρ : Time → Time, Continuous ρ ∧ ρ 0 = 1 ∧
      ∀ (a : A) (t : Time), ρ t ≠ 0 → (a,t) ∈ U := by
  have h : (Set.univ : Set A) ×ˢ {(0 : Time)} ⊆ U := by
    rintro ⟨a, t⟩ ⟨_, ht⟩
    change t = 0 at ht
    exact ht.symm ▸ h0 a
  obtain ⟨V, W, _, hw, hv, hw₀, hvw⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hu h
  obtain ⟨f, hf₀, hf₁, hf⟩ := exists_continuous_zero_one_of_isClosed
    hw.isClosed_compl isClosed_singleton (disjoint_compl_left.mono_right hw₀)
  refine ⟨fun t => ⟨f t, hf t⟩, f.continuous.subtype_mk hf,
    Subtype.ext (hf₁ (Set.mem_singleton _)), fun a t ht => ?_⟩
  apply hvw
  exact ⟨hv (Set.mem_univ a), by_contra fun hw' => ht (Subtype.ext (hf₀ hw'))⟩

end UMTC.Topology

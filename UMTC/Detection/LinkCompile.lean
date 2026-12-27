module

public import UMTC.Detection.LinkAugmented
public import UMTC.Compiler.Marked

/-!
# Compiling the marked observations

The strand enumeration gives a bijection on components of the closure.
Use the latter for the Kirby factors and the former for the individual
probe factors. Extra components without names retain their Kirby sum.
-/

public section

namespace UMTC.Circuit.Gate

variable {A : Type} {X : Tree A} {g : Gate X X}

/-- A single geometric braid closure with blackboard framing preserves
the weighted marked observation for every category and every assignment. -/
theorem Pure.compile_augmented (h : g.Pure) (m : g.Cycle → Option A) :
    ∃ L : MarkedLink A, (∀ k, L.link.framing k = L.braid.blackboard k) ∧
      ∀ (C : UMTC.Category) (ρ : A → C.Label), L.observe C ρ = g.augmented m C ρ := by
  obtain ⟨w, hp, he⟩ := h.as_word
  let b : FramedBraid := ⟨_, w, fun _ => 0⟩
  let e := g.cycleEquiv w hp
  let L : MarkedLink A := ⟨b, m ∘ e.symm⟩
  refine ⟨L, fun k => ?_, fun C ρ => ?_⟩
  · change b.link.framing k = b.blackboard k
    erw [b.link_framing, show b.framing k = 0 from rfl, add_zero]
  · rw [MarkedLink.observe, augmented, L.value_eq]
    refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ ?_)
    · change (∏ k : Crossing.Cycle w, MarkedLink.namedWeight C ρ (m (e.symm k))) = _
      exact e.symm.prod_comp (fun k => MarkedLink.namedWeight C ρ (m k))
    · change (∏ i : Fin (X.width 0),
        MarkedLink.testWeight C ρ (m (e.symm (Crossing.cycle w i)))) = _
      rw [← X.order.prod_comp]
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← g.cycleEquiv_apply w hp p]
      rw [e.symm_apply_apply]
    · change (FramedBraid.mk _ w (fun _ => 0)).marked C (m ∘ e.symm) ρ = _
      simp only [FramedBraid.marked, zpow_zero, mul_one]
      exact g.weighted_closure w hp he C (fun k => markWeight C ρ (m k))

end UMTC.Circuit.Gate

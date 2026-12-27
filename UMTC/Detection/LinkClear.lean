module

public import UMTC.Detection.LinkAugmented

/-!
# Opening a meridian preserves the probe weights

An opened meridian adds one cycle and one input position.
Both carry the empty marking, so their two additional factors equal one.
-/

public section

namespace UMTC.Clear.Step

open UMTC.Circuit

variable {A : Type} {X : Circuit.Tree A} {a : A} {f : Gate X X}
  {u : Gate (X.pair (.leaf a)) (X.pair (.leaf a))}

/-- The original cycles retain their probe and Kirby weights. -/
theorem augmented (h : Step f u) (m : f.Cycle → Option A)
    (C : UMTC.Category) (ρ : A → C.Label) :
    u.augmented (h.extendMark m) C ρ = f.augmented m C ρ := by
  rw [Gate.augmented, Gate.augmented, h.marked]
  refine congrArg₂ (· * ·) ?_ (congrArg₂ (· * ·) ?_ rfl)
  · let e : u.Cycle ≃ f.Cycle ⊕ Unit := extraCycle f.perm u.perm h.perm
    change (∏ c : u.Cycle, MarkedLink.namedWeight C ρ (Sum.elim m (fun _ => none) (e c))) = _
    rw [← e.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
    simp only [e.apply_symm_apply, Sum.elim_inl, Sum.elim_inr, MarkedLink.namedWeight, mul_one]
  · change (∏ p : X.Port ⊕ Unit, MarkedLink.testWeight C ρ (h.extendMark m (u.cycle p))) = _
    rw [Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
    change (∏ p, MarkedLink.testWeight C ρ (m (f.cycle p))) * 1 = _
    rw [mul_one]

end UMTC.Clear.Step

namespace UMTC.Circuit.Gate

/-- A meridian-free expression computes the same augmented marked evaluation
for every category and every assignment of the named colors. -/
theorem clear_augmented {A : Type} [Nonempty A] {X : Tree A} (g : Gate X X)
    (m : g.Cycle → Option A) :
    ∃ (Y : Tree A) (u : Gate Y Y) (mark : u.Cycle → Option A), u.Pure ∧
      ∀ (C : UMTC.Category) (ρ : A → C.Label),
        u.augmented mark C ρ = g.augmented m C ρ := by
  obtain ⟨a⟩ := ‹Nonempty A›
  induction hc : Clear.count g using Nat.strong_induction_on generalizing X with
  | ind n ih =>
    rcases Clear.open_or_pure a g with hg | ⟨v, hv⟩
    · exact ⟨X, g, m, hg, fun _ _ => rfl⟩
    · have hlt : Clear.count v < n := by have := hv.drop; omega
      obtain ⟨Y, u, mark, hu, h⟩ := ih _ hlt v (hv.extendMark m) rfl
      exact ⟨Y, u, mark, hu, fun C ρ => (h C ρ).trans (hv.augmented m C ρ)⟩

end UMTC.Circuit.Gate

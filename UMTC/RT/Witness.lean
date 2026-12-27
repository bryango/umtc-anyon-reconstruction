module

public import UMTC.RT.Normalization

/-!
# A separating surgery for inequivalent categories

The empty braid and a bounded list of positive surgeries determine the
normalizations. With both fixed, one joint moment distinguishes the theories.
The diagram and its smooth filling are chosen before the partition functions.
-/

public section

namespace UMTC.UnitaryModularCategory

variable (C : UnitaryModularCategory) (D : UnitaryModularCategory)

/-- The three families of ordinary unmarked diagrams used in reconstruction. -/
@[expose] def ReconstructionBraid (b : FramedBraid) : Prop :=
  b = .empty ∨
  (∃ p : ℕ, 0 < p ∧ p ≤ Fintype.card C.Label + Fintype.card D.Label ∧ b = .unknot p) ∨
  ∃ (l : List (MarkedLink C.Label))
    (h : ∀ L ∈ l, ∀ k, L.link.framing k = L.braid.blackboard k),
    l.length < Fintype.card C.Label ^ Fintype.card C.Label +
      Fintype.card D.Label ^ Fintype.card C.Label ∧
    b = MarkedLink.momentBraid l h

/-- Some diagram in these families has distinct signature-corrected sums. -/
theorem separating_braid (hne : ¬ Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier)) :
    ∃ b, C.ReconstructionBraid D b ∧ C.braidRT b ≠ D.braidRT b := by
  by_contra hn
  have he (b : FramedBraid) (hb : C.ReconstructionBraid D b) : C.braidRT b = D.braidRT b :=
    Classical.byContradiction fun h => hn ⟨b, hb, h⟩
  have hd : C.D = D.D :=
    inv_injective (C.empty_value.symm.trans ((he .empty (.inl rfl)).trans D.empty_value))
  have hz := C.anomaly_of_positive_surgeries D fun p hp hle =>
    he (.unknot p) (.inr (.inl ⟨p, hp, hle, rfl⟩))
  apply hne
  apply C.equivalence_of_short_moments D hd
  intro l hnlen hl
  have hm := he (MarkedLink.momentBraid l hl) (.inr (.inr ⟨l, hl, hnlen, rfl⟩))
  rw [braidRT, braidRT, MarkedLink.momentBraid_eval, MarkedLink.momentBraid_eval, hd, hz] at hm
  exact mul_left_cancel₀ (inv_ne_zero D.total_ne_zero)
    (mul_left_cancel₀ (inv_ne_zero (zpow_ne_zero _ D.anomaly_ne_zero)) hm)

/-- One smooth connected oriented filling separates every pair of partition
functions satisfying the two ordinary surgery formulas. -/
theorem separating_surgery (hne : ¬ Nonempty (Ambient.RibbonEquivalence C.Carrier D.Carrier)) :
    ∃ (b : FramedBraid) (s : b.Surgery), C.ReconstructionBraid D b ∧
      C.braidRT b ≠ D.braidRT b ∧
      ∀ ZC ZD : OrientedThreeManifold.{0} → ℂ, RTFormula C ZC → RTFormula D ZD →
        ZC (b.surgeryClass s.smoothing) ≠ ZD (b.surgeryClass s.smoothing) := by
  obtain ⟨b, hb, he⟩ := C.separating_braid D hne
  refine ⟨b, b.surgery, hb, he, ?_⟩
  intro ZC ZD hC hD
  rw [hC, hD]
  exact he

end UMTC.UnitaryModularCategory

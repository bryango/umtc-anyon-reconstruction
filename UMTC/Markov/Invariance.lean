module

public import UMTC.Markov.Moves

/-!
# Invariance under framed Markov moves

The uncorrected sum and the linking form are invariant under a finite
sequence of framed Markov moves.
-/

@[expose] public section

noncomputable section

namespace UMTC.Markov

variable {b d : FramedBraid}

/-- The uncorrected sum is unchanged, including under both signs of stabilization. -/
theorem braidSum_eq (C : UMTC.Category) (h : Equivalent b d) :
    C.toData.braidSum b = C.toData.braidSum d := by
  induction h with
  | rel _ _ h =>
    cases h with
    | artin h f => exact braidSum_artin C h f
    | rotation u v f => exact braidSum_rotate C u v f
    | conjugation w u f => exact braidSum_conjugate C w u f
    | stabilization w f neg => exact braidSum_stabilize C w f neg
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jh => exact ih.trans jh

/-- A sequence of moves identifies the components and their real linking forms. -/
theorem form_eq (h : Equivalent b d) :
    ∃ e : Crossing.Cycle b.word ≃ Crossing.Cycle d.word, PreservesForm b d e := by
  induction h with
  | rel _ _ h =>
    cases h with
    | artin h f => exact ⟨_, form_artin h f⟩
    | rotation u v f => exact ⟨_, form_rotate u v f⟩
    | conjugation w u f => exact ⟨_, form_conjugate w u f⟩
    | stabilization w f neg => exact ⟨_, form_stabilize w f neg⟩
  | refl => exact ⟨Equiv.refl _, fun _ => rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨_, he⟩ := ih
    exact ⟨_, he.symm⟩
  | trans _ _ _ _ _ ih jh =>
    obtain ⟨_, he⟩ := ih
    obtain ⟨_, hg⟩ := jh
    exact ⟨_, he.trans hg⟩

/-- The change in blackboard writhe is compensated by the framing. -/
theorem signature_eq (h : Equivalent b d) : b.signature = d.signature :=
  (form_eq h).choose_spec.signature_eq

/-- The sum and its signature exponent are separately invariant. -/
theorem invariant (C : UMTC.Category) (h : Equivalent b d) :
    C.toData.braidSum b = C.toData.braidSum d ∧ b.signature = d.signature :=
  ⟨braidSum_eq C h, signature_eq h⟩

/-- Framed braid closures modulo the stated moves. -/
abbrev Link := Quotient (Relation.EqvGen.setoid Move)

/-- The Markov class of an ordinary framed braid. -/
def closure (b : FramedBraid) : Link := Quotient.mk _ b

theorem closure_eq_iff : closure b = closure d ↔ Equivalent b d := by
  unfold closure
  exact ⟨Quotient.exact, fun h => Quotient.sound h⟩

end UMTC.Markov

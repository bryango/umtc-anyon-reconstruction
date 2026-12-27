module

public import UMTC.Surgery.Colors
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.FinCases

/-!
# Oriented components of a tube diagram

The first two ribbons of a tube point towards the splitting,
and the third points towards the merging.
Each local graph edge has one strand ending on it and one strand starting on it.
Following the edge to the latter strand defines a permutation.
Its cycles are exactly the components used in the band construction.
-/

@[expose] public section

noncomputable section

namespace UMTC.Network

variable {A : Type} (N : Network A)

/-- Select the start (`false`) or finish (`true`) of a strand.
The resulting side is `false` at the splitting and `true` at the merging. -/
def side (leg : Fin 3) (finish : Bool) : Bool :=
  if leg = 2 then finish else !finish

/-- The local edge incident to the chosen leg of a vertex. -/
def incident (t : Block.Signed A) (finish : Bool) (s : Fin t.1.arity × Fin 3) : ℕ :=
  t.1.edge (if side s.2 finish then !t.2 else t.2) s.1.val s.2

theorem incident_lt (t : Block.Signed A) (finish : Bool) :
    ∀ s, incident t finish s < t.1.arity * 3 := by
  rcases t with ⟨t, h⟩
  cases t <;> cases h <;> cases finish <;>
    dsimp +instances only [incident, Block.arity, Block.edge] <;> decide

theorem incident_injective (t : Block.Signed A) (finish : Bool) :
    Function.Injective (incident t finish) := by
  rcases t with ⟨t, h⟩
  cases t <;> cases h <;> cases finish <;>
    dsimp +instances only [Function.Injective, incident, Block.arity, Block.edge] <;> decide

/-- Each local graph edge occurs once in either orientation of the endpoint list. -/
def localEdges (t : Block.Signed A) (finish : Bool) :
    Fin t.1.arity × Fin 3 ≃ Fin (t.1.arity * 3) :=
  Equiv.ofBijective (fun s => ⟨incident t finish s, incident_lt t finish s⟩) <| by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun _ _ h => incident_injective t finish (congrArg Fin.val h), by simp⟩

/-- Identify a tube by the trivalent vertex at one of its ends. -/
def vertex (atMerging : Bool) :
    Wiring.Out N.word ≃ (k : Fin N.size) × Fin (N.word k).1.arity :=
  if atMerging then
    N.pair.trans (Equiv.sigmaCongrRight fun k =>
      finCongr (by simp [Signature.signed, Block.sig]))
  else
    Equiv.sigmaCongrRight fun k =>
      finCongr (by simp [Signature.signed, Block.sig])

/-- Edges are numbered separately within each elementary graph. -/
abbrev Edge := (k : Fin N.size) × Fin ((N.word k).1.arity * 3)

/-- Starting and terminal endpoints are both in bijection with the graph edges. -/
def ends (finish : Bool) : N.Strand ≃ N.Edge :=
  (Equiv.prodComm _ _).trans <|
    (Equiv.prodShear (Equiv.refl _) (fun r => N.vertex (side r finish))).trans <|
    (Equiv.prodComm _ _).trans <|
    (Equiv.sigmaProdDistrib _ _).trans <|
    Equiv.sigmaCongrRight fun k => localEdges (N.word k) finish

theorem endpoint_ends (s : N.Strand) (finish : Bool) :
    N.endpoint s (side s.2 finish) = ((N.ends finish s).1, (N.ends finish s).2.val) := by
  rcases s with ⟨p, r⟩
  fin_cases r <;> cases finish <;> rfl

/-- Follow a strand to its terminal edge and leave on the unique strand starting there. -/
def follow : Equiv.Perm N.Strand :=
  (N.ends true).trans (N.ends false).symm

theorem follow_eq_iff (s t : N.Strand) :
    N.follow s = t ↔ N.ends true s = N.ends false t := by
  change (N.ends false).symm (N.ends true s) = t ↔ _
  rw [Equiv.symm_apply_eq]

private theorem side_twice (r : Fin 3) (i : Bool) : side r (side r i) = i := by
  by_cases h : r = 2 <;> simp [side, h]

private theorem equal_edges (e f : N.Edge) :
    (e.1, e.2.val) = (f.1, f.2.val) → e = f := by
  rcases e with ⟨i, u⟩
  rcases f with ⟨j, v⟩
  simp only [Prod.mk.injEq]
  rintro ⟨rfl, h⟩
  rw [Fin.ext h]

theorem adjacent_iff (s t : N.Strand) :
    N.Adjacent s t ↔ s = t ∨ N.follow s = t ∨ N.follow t = s := by
  rw [N.follow_eq_iff, N.follow_eq_iff]
  constructor
  · rintro ⟨i, j, h⟩
    rw [← side_twice s.2 i, ← side_twice t.2 j, N.endpoint_ends, N.endpoint_ends] at h
    have he := N.equal_edges _ _ h
    cases h₁ : side s.2 i <;> cases h₂ : side t.2 j <;> rw [h₁, h₂] at he
    · exact .inl ((N.ends false).injective he)
    · exact .inr (.inr he.symm)
    · exact .inr (.inl he)
    · exact .inl ((N.ends true).injective he)
  · rintro (rfl | h | h)
    · exact ⟨false, false, rfl⟩
    · exact ⟨side s.2 true, side t.2 false, by rw [N.endpoint_ends, N.endpoint_ends, h]⟩
    · exact ⟨side s.2 false, side t.2 true, by rw [N.endpoint_ends, N.endpoint_ends, h]⟩

theorem color_follow (s : N.Strand) : N.color (N.follow s) = N.color s :=
  N.color_adjacent ((N.adjacent_iff ..).mpr (.inr (.inr rfl)))

theorem component_eq_iff (s t : N.Strand) :
    Quot.mk N.Adjacent s = Quot.mk N.Adjacent t ↔ N.follow.SameCycle s t := by
  constructor
  · let F : N.Component → Quotient (Equiv.Perm.SameCycle.setoid N.follow) :=
      Quot.lift (Quotient.mk _) (by
        intro x y h
        apply Quotient.sound
        change N.follow.SameCycle x y
        rcases (N.adjacent_iff x y).mp h with rfl | rfl | rfl
        · exact .rfl
        · exact Equiv.Perm.SameCycle.rfl.apply_right
        · exact Equiv.Perm.SameCycle.rfl.apply_left)
    exact fun h => Quotient.exact (congrArg F h)
  · intro h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact ih.trans (Quot.sound ((N.adjacent_iff ..).mpr (.inr (.inl rfl))))

/-- Components used for banding are precisely the oriented cycles. -/
def componentEquiv : N.Component ≃ Quotient (Equiv.Perm.SameCycle.setoid N.follow) where
  toFun := Quot.lift (Quotient.mk _) fun s t h =>
    Quotient.sound ((N.component_eq_iff s t).mp (Quot.sound h))
  invFun := Quotient.lift (Quot.mk _) fun s t h => (N.component_eq_iff s t).mpr h
  left_inv x := Quot.inductionOn x fun _ => rfl
  right_inv x := Quotient.inductionOn x fun _ => rfl

end UMTC.Network

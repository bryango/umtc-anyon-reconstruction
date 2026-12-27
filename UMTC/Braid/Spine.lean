module

public import UMTC.Braid.Comb

/-!
# Basis of the left comb

The first splitting has the tensor unit as its left input.
Every later splitting takes the output of its predecessor.
These conditions describe exactly the paths in the basis of the comb.
-/

@[expose] public section

noncomputable section

namespace UMTC.Model

variable (C : UMTC.Category)

/-- The allowed paths in the ambient set of all strings of fusion indices. -/
def Valid {n : ℕ} (i : Fin n → C.Index) : Prop :=
  ∀ k, (C.channel (i k)).1 =
    if h : k.val = 0 then C.unit else (C.channel (i ⟨k.val - 1, by omega⟩)).2.2

private theorem spine_succ {n : ℕ} (p : Pair (comb C n) (generator C)) :
    spine C (n+1) p = Fin.snoc (α := fun _ => C.Index) (spine C n p.x) p.i := rfl

theorem spine_injective (n : ℕ) : Function.Injective (spine C n) := by
  induction n with
  | zero =>
    intro p q _
    exact Subsingleton.elim (α := (unitObj C).ι) p q
  | succ n ih =>
    intro p q he
    change Pair (comb C n) (generator C) at p q
    rw [spine_succ, spine_succ, Fin.snoc_inj] at he
    apply Pair.ext (ih he.1) _ he.2
    exact p.right.symm.trans ((congrArg (fun i => (C.channel i).2.1) he.2).trans q.right)

/-- Final charge of a string, with the empty string representing the unit. -/
private def output {n : ℕ} (i : Fin n → C.Index) : C.Label :=
  if h : n = 0 then C.unit else (C.channel (i ⟨n - 1, by omega⟩)).2.2

private theorem spine_output {n : ℕ} (p : (comb C n).ι) :
    output C (spine C n p) = (comb C n).grade p := by
  cases n with
  | zero => rfl
  | succ n =>
    change Pair (comb C n) (generator C) at p
    rw [output, dite_eq_right (Nat.succ_ne_zero n), spine_succ]
    change (C.channel (Fin.snoc (α := fun _ => C.Index) (spine C n p.x) p.i
      (Fin.last n))).2.2 = (C.channel p.i).2.2
    rw [Fin.snoc_last]

private theorem valid_succ {n : ℕ} (i : Fin (n+1) → C.Index) :
    Valid C i ↔ Valid C (Fin.init i) ∧ (C.channel (i (Fin.last n))).1 = output C (Fin.init i) := by
  constructor
  · intro h
    exact ⟨fun k => h k.castSucc, h (Fin.last n)⟩
  · rintro ⟨h,hl⟩ k
    cases k using Fin.lastCases with
    | last => exact hl
    | cast k => exact h k

theorem valid_iff {n : ℕ} (i : Fin n → C.Index) :
    Valid C i ↔ i ∈ Set.range (spine C n) := by
  induction n with
  | zero =>
    constructor
    · intro _
      exact ⟨(), funext fun k => Fin.elim0 k⟩
    · exact fun _ k => Fin.elim0 k
  | succ n ih =>
    rw [valid_succ, ih]
    constructor
    · rintro ⟨⟨p,hp⟩,hl⟩
      rw [← hp, spine_output] at hl
      let j := i (Fin.last n)
      let q : Pair (comb C n) (generator C) := ⟨p, (C.channel j).2.1, j, hl, rfl⟩
      refine ⟨q, ?_⟩
      change Fin.snoc (α := fun _ => C.Index) (spine C n p) (i (Fin.last n)) = i
      rw [hp, Fin.snoc_init_self]
    · rintro ⟨p,rfl⟩
      change Pair (comb C n) (generator C) at p
      rw [spine_succ, Fin.init_snoc, Fin.snoc_last, spine_output]
      exact ⟨⟨p.x, rfl⟩, p.left⟩

/-- The last charge gives the categorical trace weight, including the empty comb. -/
theorem spine_weight {n : ℕ} (p : (comb C n).ι) :
    C.traceWeight (fun k => (C.channel (spine C n p k)).2.2) = C.d ((comb C n).grade p) := by
  rw [← spine_output, Data.traceWeight, output]
  by_cases h : n = 0
  · rw [dite_eq_left h, C.coherent.modular.unit_dim, dite_eq_right (by omega)]
  · rw [dite_eq_right h, dite_eq_left (by omega)]

end UMTC.Model

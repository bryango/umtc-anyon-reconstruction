module

public import UMTC.Circuit.Basic

/-!
# Reusing a test pair across a tensor word

The probe begins with one projection of the base pair onto the vacuum.
Each matching name then adds two meridians. The probe leaves all strands
in their original positions.
-/

@[expose] public section

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Classical

namespace UMTC.Circuit.Tree

variable {A : Type}

/-- The two strands of a base probe have independent colors. -/
abbrev base (a : A) : Tree A := (leaf a).pair (leaf a)

/-- A local test, after the initial projection onto the vacuum of the base. -/
def step (a z : A) : Gate ((base a).pair (leaf z)) ((base a).pair (leaf z)) :=
  let x := leaf a
  let y := leaf z
  let inner := ((Gate.assoc x x y).seq ((Gate.id x).par (.meridian (x.pair y)))).seq
    (.unassoc x x y)
  inner.seq ((Gate.meridian (base a)).par (.id y))

/-- Test the left subtree while the right one is a spectator. -/
def first {B X : Tree A} (Y : Tree A) (p : Gate (B.pair X) (B.pair X)) :
    Gate (B.pair (X.pair Y)) (B.pair (X.pair Y)) :=
  (Gate.unassoc B X Y).seq ((p.par (.id Y)).seq (.assoc B X Y))

/-- Bring the right subtree to the probe, then undo the exchange. -/
def second {B Y : Tree A} (X : Tree A) (p : Gate (B.pair Y) (B.pair Y)) :
    Gate (B.pair (X.pair Y)) (B.pair (X.pair Y)) :=
  ((Gate.id B).par (.over X Y)).seq ((first X p).seq ((Gate.id B).par (.under Y X)))

/-- Traverse the leaves with the given name, restoring the base after each step. -/
def walk (a : A) : (X : Tree A) → Gate ((base a).pair X) ((base a).pair X)
  | .empty => .id _
  | .leaf z => if z = a then step a z else .id _
  | .pair X Y => (first Y (walk a X)).seq (second X (walk a Y))

/-- Initial vacuum projection followed by the tests of the chosen leaves. -/
def probe (X : Tree A) (a : A) : Gate ((base a).pair X) ((base a).pair X) :=
  ((Gate.meridian (base a)).par (.id X)).seq (X.walk a)

theorem step_perm (a z : A) : (step a z).perm = Equiv.refl _ := by
  apply Equiv.ext
  rintro ((i|i)|i) <;> rfl

theorem first_perm {B X : Tree A} (Y : Tree A) (p : Gate (B.pair X) (B.pair X))
    (h : p.perm = Equiv.refl _) : (first Y p).perm = Equiv.refl _ := by
  simp only [first, Gate.perm, h]
  apply Equiv.ext
  rintro (i|i|i) <;> rfl

theorem second_perm {B Y : Tree A} (X : Tree A) (p : Gate (B.pair Y) (B.pair Y))
    (h : p.perm = Equiv.refl _) : (second X p).perm = Equiv.refl _ := by
  simp only [second, Gate.perm, first_perm X p h]
  apply Equiv.ext
  rintro (i|i|i) <;> rfl

theorem walk_perm (X : Tree A) (a : A) : (X.walk a).perm = Equiv.refl _ := by
  induction X with
  | empty => rfl
  | leaf z =>
    rw [walk]
    split
    · exact step_perm _ _
    · rfl
  | pair X Y ih jh =>
    rw [walk, Gate.perm, first_perm _ _ ih, second_perm _ _ jh]
    rfl

theorem probe_perm (X : Tree A) (a : A) : (X.probe a).perm = Equiv.refl _ := by
  simp only [probe, Gate.perm, walk_perm]
  apply Equiv.ext
  rintro (i|i) <;> rfl

/-- The scalar obtained by testing every occurrence of the name on this word. -/
def probeWeight (X : Tree A) (C : UMTC.Category) (a : A) (u : C.Label)
    (x : X.Port → C.Label) : ℂ :=
  ∏ p, if X.name p = a then (if u = x p then (C.D / C.d u)^2 else 0) else 1

theorem probeWeight_pair (X Y : Tree A) (C : UMTC.Category) (a : A) (u : C.Label)
    (x : (X.pair Y).Port → C.Label) :
    (X.pair Y).probeWeight C a u x =
      X.probeWeight C a u (x ∘ Sum.inl) * Y.probeWeight C a u (x ∘ Sum.inr) := by
  unfold probeWeight
  exact Fintype.prod_sum_type (fun p : X.Port ⊕ Y.Port =>
    if (X.pair Y).name p = a then (if u = x p then (C.D / C.d u)^2 else 0) else 1)

end UMTC.Circuit.Tree

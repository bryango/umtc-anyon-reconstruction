module

public import UMTC.Calculus.Exterior
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-!
# Marked components and band positions

Each attachment of a band uses one marked component in one piece.
The position of the mark distinguishes components even if their labels agree.
-/

public section

noncomputable section

open scoped Classical

namespace UMTC

namespace Piece

variable {A : Type}

/-- The oriented circles of a piece before attaching the bands.
Meridians do not receive marks. -/
@[expose] def Component : Piece A → Type
  | .vacuum _ | .twist _ => Unit
  | .cylinder .. => Fin 2
  | .pants .. => Fin 3
  | .network N => N.Component

instance componentFintype (p : Piece A) : Fintype p.Component := by
  cases p <;> simp only [Component] <;> infer_instance

@[expose] def color : (p : Piece A) → p.Component → A
  | .vacuum a, _ | .twist a, _ => a
  | .cylinder a b, i => ![a,b] i
  | .pants a b c, i => ![a,b,c] i
  | .network N, i => N.componentColor i

/-- The mark list enumerates the actual components of the diagram. -/
@[expose] def markEquiv : (p : Piece A) → Fin p.marks.length ≃ p.Component
  | .vacuum _ | .twist _ => finOneEquiv
  | .cylinder .. => Equiv.refl (Fin 2)
  | .pants .. => Equiv.refl (Fin 3)
  | .network N =>
    let s := (Finset.univ : Finset N.Component)
    (finCongr (List.length_map (f := N.componentColor) (as := s.toList))).trans
      (List.Nodup.getEquivOfForallMemList s.toList s.nodup_toList
        (fun i : N.Component => Finset.mem_toList.mpr (Finset.mem_univ i)))

theorem mark_color (p : Piece A) (i : Fin p.marks.length) :
    p.color (p.markEquiv i) = p.marks.get i := by
  cases p with
  | vacuum a | twist a => change Fin 1 at i; fin_cases i; rfl
  | cylinder a b => change Fin 2 at i; fin_cases i <;> rfl
  | pants a b c => change Fin 3 at i; fin_cases i <;> rfl
  | network N =>
    rcases i with ⟨i, hi⟩
    simp only [marks, List.get_eq_getElem, List.getElem_map]
    rfl

end Piece

namespace BandLink

private def headTail {n : ℕ} (f : Fin (n+1) → Type) :
    (Σ i, f i) ≃ (f 0 ⊕ Σ i : Fin n, f i.succ) where
  toFun p := Fin.cases (motive := fun i => f i → _) Sum.inl (fun i x => .inr ⟨i,x⟩) p.1 p.2
  invFun
    | .inl x => ⟨0,x⟩
    | .inr ⟨i,x⟩ => ⟨i.succ,x⟩
  left_inv := by
    rintro ⟨i,x⟩
    induction i using Fin.cases with
    | zero => rfl
    | succ i => simp
  right_inv := by
    rintro (x | ⟨i,x⟩)
    · rfl
    · simp

variable {A : Type}

private def appendIndex (l r : List A) :
    Fin l.length ⊕ Fin r.length ≃ Fin (l ++ r).length :=
  finSumFinEquiv.trans (finCongr List.length_append.symm)

private theorem append_left (l r : List A) (i : Fin l.length) :
    (l ++ r).get (appendIndex l r (.inl i)) = l.get i := by
  simp only [List.get_eq_getElem]
  exact List.getElem_append_left i.isLt

private theorem append_right (l r : List A) (i : Fin r.length) :
    (l ++ r).get (appendIndex l r (.inr i)) = r.get i := by
  simp only [List.get_eq_getElem, appendIndex, Equiv.trans_apply, finSumFinEquiv_apply_right,
    finCongr_apply, Fin.val_cast, Fin.val_natAdd]
  rw [List.getElem_append_right (Nat.le_add_right _ _)]
  simp

private def markIndex : (l : List (Piece A)) →
    (Σ j : Fin l.length, (l.get j).Component) ≃ Fin (l.flatMap Piece.marks).length
  | [] => {
    toFun := fun i => Fin.elim0 i.1
    invFun := fun i => Fin.elim0 i
    left_inv := fun i => Fin.elim0 i.1
    right_inv := fun i => Fin.elim0 i
  }
  | p :: l =>
    (headTail (n := l.length) (fun j => ((p :: l).get j).Component)).trans
      ((Equiv.sumCongr p.markEquiv.symm (markIndex l)).trans
        (appendIndex p.marks (l.flatMap Piece.marks)))

private theorem markIndex_color (l : List (Piece A))
    (i : Σ j : Fin l.length, (l.get j).Component) :
    (l.flatMap Piece.marks).get (markIndex l i) = (l.get i.1).color i.2 := by
  induction l with
  | nil => exact Fin.elim0 i.1
  | cons p l ih =>
    rcases i with ⟨j,x⟩
    change Fin (l.length+1) at j
    induction j using Fin.cases with
    | zero =>
      change (p.marks ++ l.flatMap Piece.marks).get
        (appendIndex _ _ (.inl (p.markEquiv.symm x))) = p.color x
      rw [append_left, ← p.mark_color]
      exact congrArg p.color (p.markEquiv.apply_symm_apply x)
    | succ j =>
      simp only [markIndex, headTail]
      exact (append_right p.marks (l.flatMap Piece.marks) _).trans (ih ⟨j,x⟩)

/-- Every marked component receives exactly one band. -/
def markEquiv (L : BandLink) : L.BasePort ≃ (Σ j : L.Ball, (L.pieces.get j).Component) :=
  (markIndex L.pieces).symm

theorem mark_color (L : BandLink) (i : L.BasePort) :
    (L.pieces.get (L.markEquiv i).1).color (L.markEquiv i).2 =
      (L.pieces.flatMap Piece.marks).get i := by
  rw [← markIndex_color L.pieces (L.markEquiv i)]
  simp only [markEquiv, Equiv.apply_symm_apply]

end BandLink

end UMTC

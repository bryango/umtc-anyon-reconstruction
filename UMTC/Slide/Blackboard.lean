module

public import UMTC.Markov.Invariance

/-!
# Absorbing extra twists into a braid diagram

Conjugate a strand of the chosen component to the last position and add
a crossing of the appropriate sign by Markov stabilization. This replaces
one unit of extra framing by a unit of self-writhe. Repeating the process
gives a blackboard representative with one new strand per unit of twist.
-/

public section

noncomputable section

open scoped Classical
open UMTC.Compiler UMTC.Crossing

namespace UMTC.Markov

variable {n : ℕ}

/-- Conjugating by this word puts the chosen strand at the last position. -/
theorem exists_perm_last (i : Fin (n+1)) :
    ∃ u : List (Crossing (n+1)), permutation u (Fin.last n) = i := by
  induction n with
  | zero => exact ⟨[], Fin.ext (by omega)⟩
  | succ n ih =>
    cases i using Fin.lastCases with
    | last => exact ⟨[], rfl⟩
    | cast i =>
      obtain ⟨u, hu⟩ := ih i
      refine ⟨⟨n, 0, rfl, false⟩ :: u.map Word.extend, ?_⟩
      change (Word.mk u).snoc.perm ((Word.last n false).perm (Fin.last (n+1))) = i.castSucc
      rw [Word.perm_last_last, Word.perm_snoc_castSucc, ← hu]
      rfl

private def twists (b : FramedBraid) : ℕ := ∑ k, (b.framing k).natAbs

private theorem twists_conjugate (w u : List (Crossing n)) (f : Crossing.Cycle w → ℤ) :
    twists (conjugate w u f) = twists ⟨n,w,f⟩ := by
  change (∑ k, (f (conjugatedCycles w u k) - (0 : Crossing.Cycle w → ℤ)
    (conjugatedCycles w u k)).natAbs) = ∑ k, (f k).natAbs
  simp only [Pi.zero_apply, sub_zero]
  exact (conjugatedCycles w u).sum_comp (fun k => (f k).natAbs)

private theorem twists_stabilize (w : List (Crossing (n+1))) (f : Crossing.Cycle w → ℤ)
    (h : f (cycle w (Fin.last n)) ≠ 0) :
    ∃ neg, twists (stabilize w f neg) + 1 = twists ⟨n+1,w,f⟩ := by
  let k := cycle w (Fin.last n)
  let neg := decide (f k < 0)
  refine ⟨neg, ?_⟩
  change (∑ j, (f (stabilizedCycles w neg j) - shift w neg
    (stabilizedCycles w neg j)).natAbs) + 1 = ∑ j, (f j).natAbs
  rw [(stabilizedCycles w neg).sum_comp (fun j => (f j - shift w neg j).natAbs)]
  have hone : (1 : ℕ) = ∑ j, if j = k then 1 else 0 := by simp
  refine (congrArg (_ + ·) hone).trans ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (f j - if j = k then sign neg else 0).natAbs + (if j = k then 1 else 0) = _
  by_cases hj : j = k
  · subst j
    change f k ≠ 0 at h
    simp only [ite_true, sign, neg, decide_eq_true_eq]
    split <;> omega
  · simp [hj]

private theorem reduce (b : FramedBraid) (h : b.framing ≠ 0) :
    ∃ d : FramedBraid, Equivalent b d ∧ d.strands = b.strands + 1 ∧
      twists d + 1 = twists b := by
  obtain ⟨m,w,f⟩ := b
  obtain ⟨k,hk⟩ := Function.ne_iff.mp h
  change f k ≠ 0 at hk
  cases m with
  | zero => exact Fin.elim0 k.out
  | succ n =>
    obtain ⟨u, hu⟩ := exists_perm_last k.out
    let w' := conjugateWord w u
    let f' := (conjugate w u f).framing
    have hn : f' (cycle w' (Fin.last n)) ≠ 0 := by
      change f (conjugatedCycles w u (cycle (conjugateWord w u) (Fin.last n))) - 0 ≠ 0
      rw [conjugatedCycles_apply, hu, sub_zero]
      exact (show cycle w k.out = k from Quotient.out_eq _).symm ▸ hk
    obtain ⟨neg, hneg⟩ := twists_stabilize w' f' hn
    refine ⟨stabilize w' f' neg, ?_, rfl, hneg.trans (twists_conjugate w u f)⟩
    exact .symm _ _ (.trans _ _ _ (.rel _ _ (.stabilization w' f' neg))
      (.rel _ _ (.conjugation w u f)))

/-- Every framed braid is Markov equivalent to a braid whose entire framing
comes from the diagram. The number of added strands is explicit. -/
theorem exists_blackboard (b : FramedBraid) :
    ∃ d : FramedBraid, Equivalent b d ∧ d.framing = 0 ∧
      d.strands = b.strands + ∑ k, (b.framing k).natAbs := by
  change ∃ d : FramedBraid, Equivalent b d ∧ d.framing = 0 ∧
    d.strands = b.strands + twists b
  by_cases h : b.framing = 0
  · exact ⟨b, .refl _, h, by simp [twists, h]⟩
  obtain ⟨d, hd, hs, ht⟩ := reduce b h
  have hlt : twists d < twists b := by omega
  obtain ⟨e, he, hf, he'⟩ := exists_blackboard d
  change e.strands = d.strands + twists d at he'
  exact ⟨e, .trans _ _ _ hd he, hf, by omega⟩
termination_by twists b

end UMTC.Markov

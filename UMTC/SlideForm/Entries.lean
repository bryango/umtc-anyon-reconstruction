module

public import UMTC.SlideForm.Congruence
import Mathlib.Tactic.Ring

/-!
# Effect of a slide on individual linking numbers

The band sum adds the target row to the sliding row, and the target
column to the sliding column. In particular the new absolute framing
contains twice the old mutual linking number with positive sign.
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace UMTC.SlideForm

variable {I J A : Type} [Fintype I] [Fintype J]
    (a : A) (src : I ≃ Option A) (tgt : J ≃ Option A)

omit [Fintype I] in
/-- Only the column for the sliding component acquires a second unit entry. -/
theorem slideMatrix_entry (i : I) (c : Option A) :
    slideMatrix a src tgt i (tgt.symm c) =
      (if i = src.symm c then 1 else 0) +
        (if c = some a then if i = src.symm none then 1 else 0 else 0) := by
  obtain ⟨b,rfl⟩ := src.symm.surjective i
  cases b <;> simp [slideMatrix, LinearMap.toMatrix'_apply, change_apply,
    shear_none, shear_some, Pi.single_apply, add_comm, eq_comm]

private theorem pull (x : I → ℤ) (c : Option A) :
    (∑ i, slideMatrix a src tgt i (tgt.symm c) * x i) =
      x (src.symm c) + (if c = some a then x (src.symm none) else 0) := by
  by_cases h : c = some a <;>
    simp [slideMatrix_entry, add_mul, Finset.sum_add_distrib, h]

/-- Simultaneous row and column addition in the two cycle bases. -/
theorem congr_entry (M : Matrix I I ℤ) (c d : Option A) :
    let P := slideMatrix a src tgt
    let m := fun i j => M (src.symm i) (src.symm j)
    (P.transpose * M * P) (tgt.symm c) (tgt.symm d) =
      m c d + (if c = some a then m none d else 0) +
        (if d = some a then m c none + (if c = some a then m none none else 0) else 0) := by
  intro P m
  rw [Matrix.mul_apply]
  conv_lhs => enter [2, i]; rw [mul_comm]
  rw [pull a src tgt (fun i => (P.transpose * M) (tgt.symm c) i) d]
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  erw [pull a src tgt (fun i => M i (src.symm d)) c,
    pull a src tgt (fun i => M i (src.symm none)) c]

end UMTC.SlideForm

open UMTC.Circuit UMTC.SlideForm

namespace UMTC.Slide

/-- The framing of the band sum, its linking with every other component,
and the unaffected submatrix in the two explicit Artin closures. -/
theorem entries_slide_pure {A : Type} (a : A) {X : Circuit.Tree (Option A)}
    (g : Gate (boundary a X) (boundary a X)) (hg : g.Pure) (h : Names g) (t : ℤ) :
    let b := hg.artinFramed (first a X) t
    let d := (slid_pure a hg).artinFramed (sliding a X) (t - 1)
    let c := (hg.artinNames h).symm
    let e := ((slid_pure a hg).artinNames (slid_names a g h)).symm
    d.link.framing (e (some a)) =
      b.link.framing (c (some a)) + 2 * b.linkingMatrix (c (some a)) (c none) +
        b.link.framing (c none) ∧
    (∀ i, i ≠ some a → d.linkingMatrix (e (some a)) (e i) =
      b.linkingMatrix (c (some a)) (c i) + b.linkingMatrix (c none) (c i)) ∧
    (∀ i j, i ≠ some a → j ≠ some a →
      d.linkingMatrix (e i) (e j) = b.linkingMatrix (c i) (c j)) := by
  intro b d c e
  have entries (i j : Option A) := (congrArg
    (fun M : Matrix (Crossing.Cycle d.word) (Crossing.Cycle d.word) ℤ => M (e i) (e j))
    (linkingMatrix_slide_pure a g hg h t).2.2).trans
      (congr_entry a (hg.artinNames h) ((slid_pure a hg).artinNames (slid_names a g h))
        b.linkingMatrix i j)
  refine ⟨?_, fun i hi => ?_, fun i j hi hj => ?_⟩
  · erw [← d.linkingMatrix_diag, ← b.linkingMatrix_diag, ← b.linkingMatrix_diag]
    have symm : b.linkingMatrix (c none) (c (some a)) =
        b.linkingMatrix (c (some a)) (c none) :=
      b.linkingMatrix_symmetric.apply _ _
    refine (entries (some a) (some a)).trans ?_
    simp only [ite_true]
    erw [symm]
    ring
  · simpa only [ite_true, ite_eq_right hi, add_zero] using entries (some a) i
  · simpa only [ite_eq_right hi, ite_eq_right hj, add_zero] using entries i j

end UMTC.Slide

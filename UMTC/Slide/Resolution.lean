module

public import UMTC.Slide.Bend
public import UMTC.Slide.Bubble
public import UMTC.Slide.Isometry
public import UMTC.Slide.Support
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The weighted resolution for a handle slide

The trace pairing identifies the two orientations of a trivalent vertex
isometrically. A sum over the simple endpoint of its rotated leg therefore
resolves the identity, with the quantum dimensions as weights.
-/

public section

noncomputable section

open CategoryTheory MonoidalCategory TauCeti
open UMTC.Model

namespace UMTC.Slide

variable (C : UMTC.Category)

private theorem rotated_sum (a i j : C.Label)
    (u : dual (simple C a) ⊗ simple C j ⟶ simple C i) :
    (∑ k, C.d i • (rotate (splitMap C a i j k) ≫ dagger (rotate (splitMap C a i j k)))) ≫ u =
      C.d j • u := by
  let v := unrotate (V := simple C a) u
  have hu : rotate v = u := rotate_unrotate u
  have h := congrArg (rotate_linear (V := simple C a) (J := simple C j) (B := simple C i))
    (reconstruct C a i j v)
  simp only [map_sum, map_smul, rotate_linear_apply, hu] at h
  rw [← h, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Linear.smul_comp, CategoryTheory.Category.assoc, ← Linear.comp_smul,
    qtrace_as_scalar, ← hu, rotate_trace, Linear.comp_smul, CategoryTheory.Category.comp_id]

/-- The second leg can be any simple summand of the rotated channel. -/
theorem rotated_resolution (a j : C.Label) :
    ∑ i, ∑ k, C.d i • (rotate (splitMap C a i j k) ≫ dagger (rotate (splitMap C a i j k))) =
      C.d j • 𝟙 (dual (simple C a) ⊗ simple C j) := by
  apply simple_test
  intro i u
  rw [Preadditive.sum_comp, Linear.smul_comp, CategoryTheory.Category.id_comp,
    Fintype.sum_eq_single i]
  · exact rotated_sum C a i j u
  · intro b hb
    rw [Preadditive.sum_comp]
    apply Finset.sum_eq_zero
    intro k _
    rw [Linear.smul_comp, CategoryTheory.Category.assoc,
      simple_zero hb (dagger (rotate (splitMap C a b j k)) ≫ u),
      Limits.comp_zero, smul_zero]

/-- Sum over the simple color of the parallel cable and all trivalent splittings.
The only residue of the joining crossing is the framing twist of a. -/
theorem crossing_sum (a j : C.Label) :
    ∑ i, ∑ k, C.d i • (simple C a ◁ splitMap C a i j k ≫ cross (simple C a) (simple C i) ≫
      simple C a ◁ dagger (splitMap C a i j k)) =
      C.d j • (twistMap (simple C a) ▷ simple C j) := by
  have h := congrArg (lift (simple C a) (simple C j)) (rotated_resolution C a j)
  simp only [map_sum, map_smul, lift_id] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  apply congrArg (C.d i • ·)
  simpa only [unrotate_rotate] using bubble (V := simple C a) (rotate (splitMap C a i j k))

/-- The framed version of the weighted crossing sum. -/
theorem crossing_scalar (a j : C.Label) :
    ∑ i, ∑ k, C.d i • (simple C a ◁ splitMap C a i j k ≫ cross (simple C a) (simple C i) ≫
      simple C a ◁ dagger (splitMap C a i j k)) =
      (C.d j * C.twist a) • 𝟙 (simple C a ⊗ simple C j) := by
  have ht : twistMap (simple C a) = C.twist a • 𝟙 (simple C a) := by
    apply simple_ext
    rw [entry_twistMap, entry_smul, entry_id, ite_eq_left rfl, ite_eq_left rfl, mul_one]
    rfl
  rw [crossing_sum, ht, MonoidalLinear.smul_whiskerRight, id_whiskerRight, mul_smul]

end UMTC.Slide

module

public import UMTC.Blowup.Basic
public import UMTC.Blowup.GeometryStrands
public import UMTC.Blowup.GeometryCycles
import Mathlib.Tactic.Linarith

/-!
# The split unknot in the embedded surgery link

After adding a straight strand, each old component keeps its position
and orientation. The new component is a round circle in the horizontal
plane. A sphere centered at the origin separates it from the old link.
-/

@[expose] public section

noncomputable section

namespace UMTC.FramedBraid

open UMTC.Blowup UMTC.Compiler UMTC.Embedding

variable (b : FramedBraid) (p : ℤ)

/-- The new parametrization of each old component differs only by rotation. -/
theorem addUnknot_circle_rotation (c : Crossing.Cycle b.word) :
    ∃ a : Loop, ∀ θ, (b.addUnknot p).link.circle ((components b.word).symm (.inl c)) (θ + a) =
      b.link.circle c θ := by
  let d := (components b.word).symm (.inl c)
  refine circle_rotation b.braid (b.addUnknot p).braid Fin.castSucc (Fin.castSucc_injective _)
    (fun i => (Word.perm_snoc_castSucc (.mk b.word) i).symm)
    (strand3_castSucc b.word) c d ?_
  let c₀ : Cycles.Component (Crossing.permutation b.word) := c
  exact (components b.word).eq_symm_apply.mpr
    ((components_castSucc b.word c₀.out).trans (congrArg Sum.inl (Quotient.out_eq c₀)))

/-- Equality of the old component loci in three-space. -/
theorem addUnknot_circle_old (c : Crossing.Cycle b.word) :
    Set.range ((b.addUnknot p).link.circle ((components b.word).symm (.inl c))) =
      Set.range (b.link.circle c) := by
  obtain ⟨a, ha⟩ := b.addUnknot_circle_rotation p c
  ext x
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨θ - a, by rw [← ha, sub_add_cancel]⟩
  · rintro ⟨θ, rfl⟩
    exact ⟨θ + a, ha θ⟩

/-- The new component travels once around a round circle with positive orientation. -/
theorem addUnknot_circle_new :
    (b.addUnknot p).link.circle ((components b.word).symm (.inr ())) =
      roundCircle b.strands := by
  have hc : (components b.word).symm (.inr ()) =
      Crossing.cycle (b.word.map Word.extend) (Fin.last b.strands) :=
    ((components b.word).symm_apply_eq.mpr (components_last b.word).symm)
  rw [hc]
  funext θ
  obtain ⟨t, rfl⟩ := wrap_surjective θ
  exact (circle_fixed (b.addUnknot p).braid (Fin.last b.strands)
    (Word.perm_snoc_last (.mk b.word)) t).trans (strand3_last b.word t)

/-- Every point of the closed braid lies in a ball of radius `3 exp(n) / 4`. -/
theorem link_inside (c : Crossing.Cycle b.word) (θ : Loop) :
    radiusSq (b.link.circle c θ) < (3 * Real.exp b.strands / 4) ^ 2 := by
  obtain ⟨i, t, rfl⟩ := (cycleIndex (Crossing.permutation b.word)).param_surjective c θ
  have h : b.link.circle c (wrap (slot i t)) =
      b.braid.strand3 ((cycleIndex (Crossing.permutation b.word)).edge ⟨c,i⟩) t :=
    b.braid.closure_edge c i t
  rw [h]
  exact strand3_inside b.word _ _

/-- In the extended link a Euclidean sphere separates the new component
from every old component. This includes the empty initial braid. -/
theorem addUnknot_split :
    ∃ r : ℝ, 0 < r ∧
      (∀ (c : Crossing.Cycle b.word) (θ : Loop),
        radiusSq ((b.addUnknot p).link.circle ((components b.word).symm (.inl c)) θ) < r ^ 2) ∧
      (∀ θ : Loop, r ^ 2 <
        radiusSq ((b.addUnknot p).link.circle ((components b.word).symm (.inr ())) θ)) := by
  refine ⟨3 * Real.exp b.strands / 4, by positivity, ?_, ?_⟩
  · intro c θ
    obtain ⟨a, ha⟩ := b.addUnknot_circle_rotation p c
    simpa only [← ha, sub_add_cancel] using b.link_inside c (θ - a)
  · intro θ
    rw [b.addUnknot_circle_new p, radiusSq_roundCircle]
    nlinarith [sq_pos_of_pos (Real.exp_pos (b.strands : ℝ))]

end UMTC.FramedBraid

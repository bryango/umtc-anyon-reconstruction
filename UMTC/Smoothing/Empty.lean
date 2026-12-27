module

public import UMTC.Filling.Empty
public import UMTC.Smoothing.Sphere
public import UMTC.Smoothing.Pullback

/-!
# Oriented smoothing of empty surgery

The untouched chart covers the complement of one point.
Pull back the second sphere chart to cover that point.
The first chart agrees with the Cartesian coordinates of the sphere,
so the transition maps are the oriented inversions already computed.
-/

@[expose] public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Filling UMTC.Embedding Set

section EmptyLink

variable {L : OrientedLink} [IsEmpty L.Component] (T : L.Tubes) (k : L.Component → ℤ)

theorem empty_fixed_source :
    (T.fixedChart k).source = T.emptyHomeomorph k ⁻¹' finiteChart.source := by
  rw [T.fixedChart_source, finiteChart_source]
  ext p
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.val, (T.emptyHomeomorph_apply k (T.outsidePoint x)).symm⟩
  · rintro ⟨x, hx⟩
    obtain ⟨y, hy⟩ := T.emptyHomeomorph_finite k x
    exact ⟨y, (T.emptyHomeomorph k).injective (hy.trans hx)⟩

theorem empty_fixed_eq :
    EqOn (T.fixedChart k) (finiteChart ∘ T.emptyHomeomorph k) (T.fixedChart k).source := by
  rw [T.fixedChart_source]
  rintro _ ⟨x, rfl⟩
  have hx : T.emptyHomeomorph k (T.untouched k x) = OnePoint.some x.val :=
    T.emptyHomeomorph_apply k (T.outsidePoint x)
  rw [T.fixedChart_apply, Function.comp_apply, hx, finiteChart_apply]

/-- In the absence of components the two sphere charts suffice. -/
theorem empty_link_smoothing : Nonempty (T.Smooth k) := by
  let i := (T.emptyHomeomorph k).transOpenPartialHomeomorph infinityChart
  have hi : Compatible (T.fixedChart k) i := by
    have h : Compatible finiteChart infinityChart :=
      charts_compatible _ (by simp) _ (by simp)
    refine h.pullback (T.emptyHomeomorph k) ?_ (empty_fixed_eq T k) ?_ ?_
    · intro p hp
      exact show p ∈ T.emptyHomeomorph k ⁻¹' finiteChart.source from empty_fixed_source T k ▸ hp
    · exact fun _ hp => hp
    · exact fun _ _ => rfl
  apply smooth_of_cover T k {T.fixedChart k, i}
  · intro p
    rcases charts_cover (T.emptyHomeomorph k p) with h | h
    · exact ⟨_, mem_insert _ _, by rw [empty_fixed_source]; exact h⟩
    · exact ⟨i, by simp, h⟩
  · intro e he f hf
    simp only [mem_insert_iff, mem_singleton_iff] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl
    · exact Compatible.refl _
    · exact hi
    · exact hi.symm
    · exact Compatible.refl _
  · exact mem_insert _ _

end EmptyLink

theorem empty_smoothing : Nonempty FramedBraid.empty.Smoothing :=
  empty_link_smoothing FramedBraid.empty.tubes 0

end UMTC.Smoothing

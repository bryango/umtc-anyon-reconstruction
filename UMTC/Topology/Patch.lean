module

public import UMTC.Topology.Statement

/-!
# A common oriented patch of two fillings

A finite family of closed tubes is compact. Far enough from both
families and the support of the exterior homeomorphism, the two
Cartesian charts agree pointwise after gluing.
-/

public section

namespace UMTC.Topology

open UMTC.Geometry UMTC.Embedding

variable {L K : OrientedLink} {T : L.Tubes} {S : K.Tubes}
  {m : L.Component → ℤ} {k : K.Component → ℤ}

private theorem outside_overlap (T : L.Tubes) (S : K.Tubes)
    {B : Set Point} (hB : IsCompact B) :
    {x : T.outside | x.val ∈ S.outside ∧ x.val ∉ B}.Nonempty := by
  have hT := isCompact_iUnion fun c => isCompact_range (T.embedding c).continuous
  have hS := isCompact_iUnion fun c => isCompact_range (S.embedding c).continuous
  obtain ⟨p,hp⟩ := Set.nonempty_compl.mpr (hT.union (hS.union hB)).ne_univ
  exact ⟨⟨p, fun h => hp (.inl h)⟩, fun h => hp (.inr (.inl h)), fun h => hp (.inr (.inr h))⟩

/-- The induced homeomorphism agrees in the two positive Cartesian charts
on a nonempty open subset of the untouched exterior. -/
theorem filled_patch (s : T.Smooth m) (t : S.Smooth k) (f : T.Exterior ≃ₜ S.Exterior)
    (g : T.Filled m ≃ₜ S.Filled k) (h : FixedNearInfinity T S f)
    (hg : ∀ x, g (T.includeExterior m x) = S.includeExterior k (f x)) :
    CommonPatch s.manifold t.manifold g := by
  obtain ⟨B,hB,hf⟩ := h
  let V := {x : T.outside | x.val ∈ S.outside ∧ x.val ∉ B}
  have hV : IsOpen V :=
    (S.outside_open.inter hB.isClosed.isOpen_compl).preimage continuous_subtypeVal
  have map (x : T.outside) (hx : x ∈ V) :
      g (T.untouched m x) = S.untouched k ⟨x.val,hx.1⟩ := by
    rw [OrientedLink.Tubes.untouched, hg]
    exact congrArg (S.includeExterior k) (Subtype.ext (hf _ x.val rfl hx.2))
  refine ⟨T.fixedChart m, s.standard, S.fixedChart k, t.standard, T.untouched m '' V,
    (T.untouched_embedding m).isOpenMap _ hV, (outside_overlap T S hB).image _, ?_, ?_, ?_⟩
  · rw [T.fixedChart_source]
    exact Set.image_subset_range _ _
  · rw [S.fixedChart_source]
    rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨⟨x.val,hx.1⟩,(map x hx).symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (congrArg (S.fixedChart k) (map x hx)).trans
      ((S.fixedChart_apply k _).trans (T.fixedChart_apply m x).symm)

end UMTC.Topology

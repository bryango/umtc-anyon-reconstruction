module

public import UMTC.Filling.Atlas

/-!
# Extending changes of tube coordinates

A homeomorphism of a closed subspace that fixes its frontier extends
by the identity. Apply this to the disjoint union of the solid tori.
The extension preserves the chart away from all tubes and fixes infinity.
-/

@[expose] public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Filling UMTC.Embedding Set Topology

section Closed

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {e : X → Y} (he : IsClosedEmbedding e) (f : X ≃ₜ X)

include he in
private theorem extension_continuous
    (supp : ∀ x, f x ≠ x → e x ∈ interior (range e)) :
    Continuous (Function.extend e (e ∘ f) id) := by
  let g := Function.extend e (e ∘ f) id
  have hg : ∀ x, g (e x) = e (f x) := he.injective.extend_apply _ _
  have hfix : ∀ y ∉ interior (range e), g y = y := by
    intro y hy
    by_cases h : y ∈ range e
    · obtain ⟨x, rfl⟩ := h
      rw [hg, show f x = x from by_contra fun hn => hy (supp x hn)]
    · exact Function.extend_apply' _ _ _ h
  refine continuous_iff_isClosed.mpr fun s hs => ?_
  have hpre : g ⁻¹' s = e '' ((e ∘ f) ⁻¹' s) ∪ ((interior (range e))ᶜ ∩ s) := by
    ext y
    constructor
    · intro hy
      change g y ∈ s at hy
      by_cases h : y ∈ interior (range e)
      · obtain ⟨x, rfl⟩ := interior_subset h
        rw [hg] at hy
        exact Or.inl ⟨x, hy, rfl⟩
      · exact Or.inr ⟨h, hfix y h ▸ hy⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨ho, hy⟩)
      · exact show g (e x) ∈ s by rw [hg]; exact hx
      · exact show g y ∈ s by rw [hfix y ho]; exact hy
  rw [hpre]
  exact (he.isClosedMap _ (hs.preimage (he.continuous.comp f.continuous))).union
    (isOpen_interior.isClosed_compl.inter hs)

include he in
private theorem extension_leftInverse :
    Function.LeftInverse (Function.extend e (e ∘ f.symm) id) (Function.extend e (e ∘ f) id) := by
  intro y
  by_cases h : y ∈ range e
  · obtain ⟨x, rfl⟩ := h
    simp only [he.injective.extend_apply, Function.comp_apply, Homeomorph.symm_apply_apply]
  · rw [Function.extend_apply' _ _ _ h, id_eq, Function.extend_apply' _ _ _ h]
    rfl

include he in
theorem extend_closed (supp : ∀ x, f x ≠ x → e x ∈ interior (range e)) :
    ∃ H : Y ≃ₜ Y, (∀ x, H (e x) = e (f x)) ∧ ∀ y ∉ range e, H y = y := by
  have hs : ∀ x, f.symm x ≠ x → e x ∈ interior (range e) := fun x h =>
    supp x (fun heq => h ((congrArg f.symm heq.symm).trans (f.symm_apply_apply x)))
  let H : Y ≃ₜ Y :=
    { toFun := Function.extend e (e ∘ f) id
      invFun := Function.extend e (e ∘ f.symm) id
      left_inv := extension_leftInverse he f
      right_inv := extension_leftInverse he f.symm
      continuous_toFun := extension_continuous he f supp
      continuous_invFun := extension_continuous he f.symm hs }
  exact ⟨H, he.injective.extend_apply _ _, fun _ h => Function.extend_apply' _ _ _ h⟩

end Closed

variable {L : OrientedLink} (T : L.Tubes)
    (F : L.Component → (Loop × RoundDisk ≃ₜ Loop × RoundDisk))

private def tubesMap (p : L.Plugs) : Sphere3 :=
  OnePoint.some (T.coord p.1 p.2)

private theorem tubesMap_embedding : IsClosedEmbedding (tubesMap T) := by
  have hc : Continuous (tubesMap T) :=
    continuous_sigma_iff.mpr fun c => OnePoint.continuous_coe.comp (T.embedding c).continuous
  apply hc.isClosedEmbedding
  rintro ⟨c, x⟩ ⟨d, y⟩ h
  have he : T.coord c x = T.coord d y := OnePoint.coe_injective h
  have hcd : c = d := by
    by_contra hne
    exact disjoint_left.mp (T.disjoint hne) ⟨x, he⟩ (mem_range_self y)
  subst d
  exact congrArg (Sigma.mk c) ((T.embedding c).injective he)

private def tubeChanges : L.Plugs ≃ₜ L.Plugs where
  toEquiv := Equiv.sigmaCongrRight fun c => (F c).toEquiv
  continuous_toFun := continuous_sigma_iff.mpr fun c => continuous_sigmaMk.comp (F c).continuous
  continuous_invFun := continuous_sigma_iff.mpr fun c => continuous_sigmaMk.comp (F c).symm.continuous

/-- Simultaneous extension only requires each moved point to lie in the
interior of its own tube. -/
theorem extend_tubes_of_interior
    (supp : ∀ c x, F c x ≠ x → T.coord c x ∈ interior (range (T.coord c))) :
    ∃ H : Sphere3 ≃ₜ Sphere3,
      (∀ c x, H (OnePoint.some (T.coord c x)) = OnePoint.some (T.coord c (F c x))) ∧
      (∀ x : T.outside, H (OnePoint.some x.val) = OnePoint.some x.val) ∧
      H OnePoint.infty = OnePoint.infty := by
  have hs : ∀ p, tubeChanges F p ≠ p → tubesMap T p ∈ interior (range (tubesMap T)) := by
    rintro ⟨c, x⟩ h
    have hx := supp c x fun he => h (congrArg (Sigma.mk c) he)
    refine mem_interior.mpr ⟨OnePoint.some '' interior (range (T.coord c)),
      ?_, OnePoint.isOpenMap_coe _ isOpen_interior, mem_image_of_mem _ hx⟩
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨y, rfl⟩ := interior_subset hp
    exact ⟨⟨c, y⟩, rfl⟩
  obtain ⟨H, hm, hfix⟩ := extend_closed (tubesMap_embedding T) (tubeChanges F) hs
  refine ⟨H, fun c x => hm ⟨c, x⟩, fun x => hfix _ ?_, hfix _ ?_⟩
  · rintro ⟨⟨c, y⟩, he⟩
    exact x.property (mem_iUnion.mpr ⟨c, y, OnePoint.coe_injective he⟩)
  · rintro ⟨⟨c, y⟩, he⟩
    exact OnePoint.coe_ne_infty (T.coord c y) he

/-- Extend changes supported on closed subsets of the tube interiors. -/
theorem extend_tubes
    (supp : ∀ c, ∃ S : Set (Loop × RoundDisk), IsClosed S ∧
      (∀ x, F c x ≠ x → x ∈ S) ∧ ∀ x ∈ S, T.coord c x ∈ interior (range (T.coord c))) :
    ∃ H : Sphere3 ≃ₜ Sphere3,
      (∀ c x, H (OnePoint.some (T.coord c x)) = OnePoint.some (T.coord c (F c x))) ∧
      (∀ x : T.outside, H (OnePoint.some x.val) = OnePoint.some x.val) ∧
      H OnePoint.infty = OnePoint.infty := by
  refine extend_tubes_of_interior T F fun c x hx => ?_
  obtain ⟨S, _, hs, hi⟩ := supp c
  exact hi x (hs x hx)

end UMTC.Smoothing

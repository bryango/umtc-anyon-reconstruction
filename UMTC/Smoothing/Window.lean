module

public import UMTC.Filling.Atlas

/-!
# A neighborhood of each attaching torus

The signed collar coordinate increases from the exterior into the plug.
On the exterior side we trim the chart to the part of the transverse disk
where the correction of the core acts by translation.
-/

@[expose] public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Filling UMTC.Embedding UMTC.Filling.Gluing
open Set Topology

/-- The image of an open set contains a neighborhood of each of its points
that lies in the interior of the full image. -/
private theorem mem_image_interior {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsEmbedding f) {s : Set X} (hs : IsOpen s) {x : X}
    (hx : x ∈ s) (hi : f x ∈ interior (range f)) : f x ∈ interior (f '' s) := by
  obtain ⟨U, hU, h⟩ := hf.toIsInducing.image_eq_isOpen_inter_range hs
  have hm := mem_image_of_mem f hx
  rw [h] at hm
  rw [h, interior_inter, hU.interior_eq]
  exact ⟨hm.1, hi⟩

variable {L : OrientedLink} (T : L.Tubes)

/-- The closed collar of a single gluing torus, in the incoming coordinates. -/
def seamMap (c : L.Component) (p : (Loop × Loop) × SignedTime) : T.Filled 0 :=
  (T.filling 0).collar (T.outerCollar 0) L.innerCollar (⟨c, p.1⟩, p.2)

private theorem collar_closed :
    IsClosedEmbedding ((T.filling 0).collar (T.outerCollar 0) L.innerCollar) :=
  (T.filling 0).collar_embedding _ _ (T.outerCollar_embedding 0) L.innerCollar_embedding
    (T.outerCollar_zero 0) L.innerCollar_zero

private theorem component_open (c : L.Component) :
    IsOpenEmbedding (fun p : (Loop × Loop) × SignedTime =>
      ((⟨c, p.1⟩ : L.Tori), p.2)) :=
  (IsOpenEmbedding.sigmaMk (σ := fun _ : L.Component => Loop × Loop)).prodMap IsOpenEmbedding.id

theorem seamMap_embedding (c : L.Component) : IsClosedEmbedding (seamMap T c) :=
  ((collar_closed T).continuous.comp (component_open c).continuous).isClosedEmbedding
    ((collar_closed T).injective.comp (component_open c).injective)

theorem seamMap_middle (c : L.Component) (x : Loop × Loop) :
    seamMap T c (x, middle) = T.includeExterior 0 (T.attach 0 ⟨c, x⟩) :=
  (T.filling 0).collar_middle _ _ (T.outerCollar_zero 0) ⟨c, x⟩

theorem seamMap_interior (c : L.Component) (x : Loop × Loop) :
    seamMap T c (x, middle) ∈ interior (range (seamMap T c)) := by
  let j : (Loop × Loop) × SignedTime → L.Tori × SignedTime :=
    fun p => (⟨c, p.1⟩, p.2)
  let f := (T.filling 0).collar (T.outerCollar 0) L.innerCollar
  change f (j (x, middle)) ∈ interior (range (f ∘ j))
  rw [range_comp]
  refine mem_image_interior (collar_closed T).toIsEmbedding (component_open c).isOpen_range
    (mem_range_self (x, middle)) ?_
  change seamMap T c (x, middle) ∈ interior (range f)
  rw [seamMap_middle]
  exact (T.filling 0).collar_interior _ _ (T.outerCollar_zero 0) L.innerCollar_zero
    (T.outerCollar_thick 0) L.innerCollar_thick ⟨c, x⟩

variable (a : L.Component → ℝ)

/-- A trimmed open parameter set for the chart spanning a seam. -/
def window (c : L.Component) : Set ((Loop × Loop) × SignedTime) :=
  {p | p.2.val ∈ Ioo (-1 : ℝ) 1 ∧ T.radius c - (1 - T.radius c) * p.2.val < a c ∧
    seamMap T c p ∈ interior (range (seamMap T c))}

theorem window_open (c : L.Component) : IsOpen (window T a c) := by
  have ht : Continuous (fun p : (Loop × Loop) × SignedTime => p.2.val) :=
    continuous_subtypeVal.comp continuous_snd
  exact (isOpen_Ioo.preimage ht).inter
    ((isOpen_lt (continuous_const.sub (continuous_const.mul ht)) continuous_const).inter
      (isOpen_interior.preimage (seamMap_embedding T c).continuous))

theorem window_middle (ha : ∀ c, T.radius c < a c) (c : L.Component) (x : Loop × Loop) :
    (x, middle) ∈ window T a c := by
  refine ⟨⟨neg_lt_zero.mpr zero_lt_one, zero_lt_one⟩, ?_, seamMap_interior T c x⟩
  simpa only [middle, mul_zero, sub_zero] using ha c

/-- On the trimmed window the collar is an open embedding. -/
theorem seamMap_open (c : L.Component) :
    IsOpenEmbedding ((window T a c).domRestrict (seamMap T c)) := by
  refine ⟨(seamMap_embedding T c).toIsEmbedding.comp IsEmbedding.subtypeVal, ?_⟩
  rw [range_domRestrict, isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  exact mem_interior_iff_mem_nhds.mp
    (mem_image_interior (seamMap_embedding T c).toIsEmbedding (window_open T a c) hx hx.2.2)

end UMTC.Smoothing

module

public import UMTC.Smoothing.Window
public import UMTC.Smoothing.Plug

/-!
# A chart spanning an attaching torus

The two sides of a collar share the incoming longitudinal and meridional
coordinates. The signed depth gives the remaining real coordinate, which
is converted to the radius used by the plug chart.
-/

@[expose] public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Filling UMTC.Embedding UMTC.Filling.Gluing
open Set Topology

private theorem parameter_open {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : X × ℝ → Y)
    (hg : IsOpenEmbedding (fun q : X × ↥(Ioo (-1 : ℝ) 1) => g (q.1, q.2.val)))
    (U : Set (X × SignedTime))
    (ho : IsOpen U) (hu : ∀ p ∈ U, p.2.val ∈ Ioo (-1 : ℝ) 1) :
    IsOpenEmbedding (fun p : U => g (p.val.1, p.val.2.val)) := by
  let j : U → X × ↥(Ioo (-1 : ℝ) 1) := fun p => (p.val.1, ⟨p.val.2.val, hu _ p.property⟩)
  have hi : IsOpenEmbedding (Set.inclusion (Ioo_subset_Icc_self (a := (-1 : ℝ)) (b := 1))) :=
    IsOpenEmbedding.inclusion _ (isOpen_Ioo.preimage continuous_subtypeVal)
  exact hg.comp (IsOpenEmbedding.of_comp j (IsOpenEmbedding.id.prodMap hi)
    ho.isOpenEmbedding_subtypeVal)

variable {L : OrientedLink} (T : L.Tubes) (a : L.Component → ℝ)

/-- The model coordinates on the open parameter set. -/
theorem windowPoint_open (c : L.Component) :
    IsOpenEmbedding (fun p : window T a c => signedPoint (p.val.1, p.val.2.val)) :=
  parameter_open signedPoint signedPoint_open (window T a c) (window_open T a c) (fun _ h => h.1)

variable (ha : ∀ c, T.radius c < a c)

/-- A single chart covering the entire seam of one component. -/
def seamChart (c : L.Component) : OpenPartialHomeomorph (T.Filled 0) Model3 :=
  letI : Nonempty (window T a c) := ⟨⟨(0, middle), window_middle T a ha c 0⟩⟩
  ((windowPoint_open T a c).toOpenPartialHomeomorph _).liftOpenEmbedding (seamMap_open T a c)

theorem seamChart_source (c : L.Component) :
    (seamChart T a ha c).source = seamMap T c '' window T a c := by
  simp only [seamChart, OpenPartialHomeomorph.liftOpenEmbedding_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_source, image_univ, range_domRestrict]

theorem seamChart_apply (c : L.Component) (p : (Loop × Loop) × SignedTime)
    (hp : p ∈ window T a c) :
    seamChart T a ha c (seamMap T c p) = signedPoint (p.1, p.2.val) := by
  let : Nonempty (window T a c) := ⟨⟨p, hp⟩⟩
  exact OpenPartialHomeomorph.liftOpenEmbedding_apply (x := ⟨p, hp⟩)
    ((windowPoint_open T a c).toOpenPartialHomeomorph _) (seamMap_open T a c)

theorem seamChart_symm_apply (c : L.Component) (p : (Loop × Loop) × SignedTime)
    (hp : p ∈ window T a c) :
    (seamChart T a ha c).symm (signedPoint (p.1, p.2.val)) = seamMap T c p := by
  rw [← seamChart_apply T a ha c p hp]
  apply (seamChart T a ha c).left_inv
  rw [seamChart_source]
  exact mem_image_of_mem _ hp

theorem seamChart_middle (c : L.Component) (x : Loop × Loop) :
    T.includeExterior 0 (T.attach 0 ⟨c, x⟩) ∈ (seamChart T a ha c).source := by
  rw [seamChart_source, ← seamMap_middle]
  exact mem_image_of_mem _ (window_middle T a ha c x)

end UMTC.Smoothing

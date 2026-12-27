module

public import UMTC.Filling.Dehn

/-!
# Relabeling the boundary tori and the incoming solid tori

A bijection of link components permutes the summands on either side
of the rim inclusion, fixing the coordinates within each summand.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.OrientedLink

open Geometry

variable {L K : OrientedLink} (e : L.Component ≃ K.Component)

/-- Relabel a disjoint union with one copy of the space per component. -/
def relabelCopies (X : Type) [TopologicalSpace X] :
    (Σ _ : L.Component, X) ≃ₜ (Σ _ : K.Component, X) where
  toFun p := ⟨e p.1, p.2⟩
  invFun p := ⟨e.symm p.1, p.2⟩
  left_inv := by rintro ⟨c,x⟩; simp
  right_inv := by rintro ⟨c,x⟩; simp
  continuous_toFun := continuous_sigma_iff.mpr fun c =>
    continuous_sigmaMk (σ := fun _ : K.Component => X) (i := e c)
  continuous_invFun := continuous_sigma_iff.mpr fun c =>
    continuous_sigmaMk (σ := fun _ : L.Component => X) (i := e.symm c)

/-- Keep both longitude and meridian coordinates on each boundary torus. -/
def torusEquiv : L.Tori ≃ₜ K.Tori := relabelCopies e (Loop × Loop)

/-- Keep the longitude and disk coordinates on each filling solid torus. -/
def plugsEquiv : L.Plugs ≃ₜ K.Plugs := relabelCopies e (Loop × RoundDisk)

@[simp] theorem torusEquiv_apply (p : L.Tori) :
    torusEquiv e p = ⟨e p.1, p.2⟩ := rfl

@[simp] theorem plugsEquiv_apply (p : L.Plugs) :
    plugsEquiv e p = ⟨e p.1, p.2⟩ := rfl

theorem rimMap_natural (p : L.Tori) :
    plugsEquiv e (L.rimMap p) = K.rimMap (torusEquiv e p) := rfl

end UMTC.Embedding.OrientedLink

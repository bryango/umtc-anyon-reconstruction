module

public import UMTC.Topology.BasicInputs
public import UMTC.Topology.Gluing
public import UMTC.Topology.Patch
import Mathlib.Topology.Algebra.Group.ZPow

/-!
# Filling after a signed change of meridional coordinate

A sign in the meridional coordinate of the exterior changes the
longitude of the incoming solid torus by the same sign. Its transverse
disk remains fixed. The original exterior map therefore extends over the
filling, preserving the common oriented patch near infinity.
-/

@[expose] public section

noncomputable section

namespace UMTC.Topology

open UMTC.Embedding UMTC.Filling

variable {L K : OrientedLink} {T : L.Tubes} {S : K.Tubes}
    (e : L.Component ≃ K.Component) (f : T.Exterior ≃ₜ S.Exterior)
    (k : K.Component → ℤ) (ε : L.Component → ℤ) (hε : ∀ c, ε c * ε c = 1)

/-- Change the incoming longitude on each copy, keeping the second coordinate. -/
def signedCopies (X : Type) [TopologicalSpace X] :
    (Σ _ : L.Component, Loop × X) ≃ₜ (Σ _ : K.Component, Loop × X) where
  toFun p := ⟨e p.1, ε p.1 • p.2.1, p.2.2⟩
  invFun p := ⟨e.symm p.1, ε (e.symm p.1) • p.2.1, p.2.2⟩
  left_inv := by
    rintro ⟨c,x,y⟩
    simp [← mul_smul, hε]
  right_inv := by
    rintro ⟨c,x,y⟩
    simp [← mul_smul, hε]
  continuous_toFun := continuous_sigma_iff.mpr fun c =>
    (continuous_sigmaMk (σ := fun _ : K.Component => Loop × X) (i := e c)).comp
      (((continuous_zsmul (ε c)).comp continuous_fst).prodMk continuous_snd)
  continuous_invFun := continuous_sigma_iff.mpr fun c =>
    (continuous_sigmaMk (σ := fun _ : L.Component => Loop × X) (i := e.symm c)).comp
      (((continuous_zsmul (ε (e.symm c))).comp continuous_fst).prodMk continuous_snd)

theorem signed_rim (p : L.Tori) :
    signedCopies e ε hε RoundDisk (L.rimMap p) = K.rimMap (signedCopies e ε hε Loop p) :=
  rfl

variable (hf : ∀ c (x : Torus), f (T.site c x) =
    S.site (e c) (shear (k (e c)) (ε c) (hε c) x))

include hf in
theorem signed_attach (p : L.Tori) :
    f (T.attach 0 p) = S.attach k (signedCopies e ε hε Loop p) := by
  rcases p with ⟨c,x,y⟩
  change f (T.site c (slope 0 (x,y))) = S.site (e c) (slope (k (e c)) (ε c • x,y))
  rw [hf, slope_zero, shear_apply, slope_apply]
  simp only [smul_neg, sub_eq_add_neg]

def signedFillCongr : T.Filled 0 ≃ₜ S.Filled k :=
  (T.filling 0).congr (S.filling k) (signedCopies e ε hε Loop) f
    (signedCopies e ε hε RoundDisk) (signed_attach e f k ε hε hf) (signed_rim e ε hε)

theorem signedFillCongr_exterior (x : T.Exterior) :
    signedFillCongr e f k ε hε hf (T.includeExterior 0 x) = S.includeExterior k (f x) := rfl

theorem signedFillCongr_plug (c : L.Component) (x : Loop × RoundDisk) :
    signedFillCongr e f k ε hε hf (T.plug 0 c x) = S.plug k (e c) (ε c • x.1, x.2) := rfl

include hf in
theorem signed_fillings (moise : MoiseUniqueness) (h : FixedNearInfinity T S f)
    (s : T.Smooth 0) (t : S.Smooth k) : s.manifold.OrientedDiffeomorphic t.manifold :=
  moise s.manifold t.manifold (signedFillCongr e f k ε hε hf)
    (filled_patch s t f _ h (signedFillCongr_exterior e f k ε hε hf))

end UMTC.Topology

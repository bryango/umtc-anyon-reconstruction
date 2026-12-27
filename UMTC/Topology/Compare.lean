module

public import UMTC.Topology.Gluing
public import UMTC.Topology.Relabel
public import UMTC.Topology.Patch
import Mathlib.Tactic.Abel

/-!
# Comparing integral fillings

A change of product longitude by a meridional shear can be absorbed in
the integer filling coefficient. The resulting homeomorphism agrees with
the original exterior map and preserves the longitudinal and transverse
coordinates of each incoming solid torus.
-/

@[expose] public section

noncomputable section

namespace UMTC.Topology

open UMTC.Embedding UMTC.Embedding.OrientedLink UMTC.Filling

variable {L K : OrientedLink} {T : L.Tubes} {S : K.Tubes}
    {m : L.Component → ℤ} {k : K.Component → ℤ}
    (e : L.Component ≃ K.Component) (f : T.Exterior ≃ₜ S.Exterior)
    (hf : ∀ (c : L.Component) (x : Loop × Loop),
      f (T.site c x) = S.site (e c) (x.1,x.2 + (k (e c) - m c) • x.1))

include hf in
/-- The meridional shear turns the first slope into the second. -/
theorem attach_natural (p : L.Tori) :
    f (T.attach m p) = S.attach k (torusEquiv e p) := by
  rcases p with ⟨c,x,y⟩
  change f (T.site c (slope (m c) (x,y))) = S.site (e c) (slope (k (e c)) (x,y))
  rw [hf, slope_apply, slope_apply, sub_smul]
  simp only
  exact congrArg (fun u => S.site (e c) (y,u)) (by abel)

/-- The induced homeomorphism between the two filled spaces. -/
def fillCongr : T.Filled m ≃ₜ S.Filled k :=
  (T.filling m).congr (S.filling k) (torusEquiv e) f (plugsEquiv e)
    (attach_natural e f hf) (rimMap_natural e)

theorem fillCongr_exterior (x : T.Exterior) :
    fillCongr e f hf (T.includeExterior m x) = S.includeExterior k (f x) := rfl

theorem fillCongr_plug (c : L.Component) (x : Loop × RoundDisk) :
    fillCongr e f hf (T.plug m c x) = S.plug k (e c) x := rfl

include hf in
/-- The oriented comparison applies to every pair of relative smoothings. -/
theorem oriented_fillings (moise : MoiseUniqueness) (h : FixedNearInfinity T S f)
    (s : T.Smooth m) (t : S.Smooth k) : s.manifold.OrientedDiffeomorphic t.manifold :=
  moise s.manifold t.manifold (fillCongr e f hf)
    (filled_patch s t f (fillCongr e f hf) h (fillCongr_exterior e f hf))

end UMTC.Topology

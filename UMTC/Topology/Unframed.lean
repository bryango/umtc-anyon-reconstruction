module

public import UMTC.Topology.BasicInputs
public import UMTC.RT.Statement
import UMTC.Topology.Boundary
import UMTC.Topology.Collar
import UMTC.Topology.Reframe
import UMTC.Topology.Signed
import UMTC.Topology.Torus
import UMTC.Topology.Transport
import UMTC.Smoothing.Realization
import Mathlib.Tactic.Abel

/-!
# From unframed braiding to oriented surgery presentations

Identify the two open regular neighborhoods of the core as sets.
Radial contraction implies that the boundary map preserves the longitude
projection up to homotopy. The circle lifts give the other two coefficients
of the boundary action, including its possible sign. A collar isotopy
then realizes the change of coordinates pointwise.

The required extra twists on the braid are determined only at the end,
after choosing all of the ambient homeomorphisms.
-/

public section

namespace UMTC.Topology

open UMTC.Embedding UMTC.Filling

variable {L K J : OrientedLink} {T : L.Tubes} {S : K.Tubes} {R : J.Tubes}

theorem FixedNearInfinity.trans {f : T.Exterior ≃ₜ S.Exterior}
    {g : S.Exterior ≃ₜ R.Exterior} (hf : FixedNearInfinity T S f)
    (hg : FixedNearInfinity S R g) : FixedNearInfinity T R (f.trans g) := by
  obtain ⟨B, hB, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨B ∪ D, hB.union hD, fun x p hx hp => ?_⟩
  have h := hf x p hx (fun h => hp (Or.inl h))
  exact (hg (f x) p (h.trans hx) (fun h => hp (Or.inr h))).trans h

/-- Straighten the boundary action of an ambient change of regular neighborhoods.
The sign accounts for the choices of orientation of the normal disks. -/
theorem straighten_boundary (iso : TorusIsotopy) (T : L.Tubes) (S : K.Tubes)
    (e : L.Component ≃ K.Component) (F : Geometry.Point ≃ₜ Geometry.Point)
    (hF : CompactMotion F) (hc : ∀ c t, F (L.circle c t) = K.circle (e c) t)
    (ht : ∀ c, F '' T.inside c = S.inside (e c)) :
    ∃ (f : T.Exterior ≃ₜ S.Exterior) (m ε : L.Component → ℤ)
      (hε : ∀ c, ε c * ε c = 1), FixedNearInfinity T S f ∧
      ∀ c x, f (T.site c x) = S.site (e c) (shear (m c) (ε c) (hε c) x) := by
  obtain ⟨f, φ, hf, hb, hp⟩ := boundary_maps T S e F hF hc ht
  choose m ε hε hh using fun c => shear_homotopy (φ c) (hp c)
  let ψ := fun c => shear (m c) (ε c) (hε c)
  have hi (c) : Isotopic (φ c) (ψ c) := iso _ _ (hh c)
  obtain ⟨g, hg, he⟩ := boundary_isotopy S (φ ∘ e.symm) (ψ ∘ e.symm)
    (fun c => hi (e.symm c))
  refine ⟨f.trans g, m, ε, hε, hf.trans hg, fun c x => ?_⟩
  rw [Homeomorph.trans_apply, hb]
  simpa only [Function.comp_apply, Equiv.symm_apply_apply, ψ] using he (e c) x

private theorem twist_adjustment (x y : Loop) (m ε k : ℤ) (hε : ε * ε = 1) :
    m • x + ε • (y + (ε * (k - m)) • x) = k • x + ε • y := by
  rw [smul_add, ← mul_smul, ← mul_assoc, hε, one_mul, sub_smul]
  abel

/-- Correct the longitude by twisting the page disk. In the signed
coordinates the required number of twists is ε(k − m). -/
theorem adjust_framing {n : ℕ} (w : List (Crossing n))
    (e : Crossing.Cycle w ≃ K.Component)
    (f : (FramedBraid.mk n w 0).tubes.Exterior ≃ₜ S.Exterior)
    (m ε : Crossing.Cycle w → ℤ) (hε : ∀ c, ε c * ε c = 1)
    (hf : FixedNearInfinity (FramedBraid.mk n w 0).tubes S f)
    (hb : ∀ c x, f ((FramedBraid.mk n w 0).tubes.site c x) =
      S.site (e c) (shear (m c) (ε c) (hε c) x)) (k : K.Component → ℤ) :
    ∃ (q : Crossing.Cycle w → ℤ) (g : (FramedBraid.mk n w q).tubes.Exterior ≃ₜ S.Exterior),
      FixedNearInfinity (FramedBraid.mk n w q).tubes S g ∧
      ∀ c x, g ((FramedBraid.mk n w q).tubes.site c x) =
        S.site (e c) (shear (k (e c)) (ε c) (hε c) x) := by
  let q := fun c => ε c * (k (e c) - m c)
  obtain ⟨a, ha, hr⟩ := braid_reframe w q
  refine ⟨q, a.trans f, ha.trans hf, fun c x => ?_⟩
  erw [Homeomorph.trans_apply, hr c x, hb c, shear_apply, shear_apply]
  refine congrArg (S.site (e c)) (Prod.ext rfl ?_)
  exact twist_adjustment x.1 x.2 (m c) (ε c) (k (e c)) (hε c)

/-- The geometric braiding input concerns the core circles alone.
The same braid word works for every choice of integral surgery coefficients. -/
theorem Alexander.presentations (alex : Alexander) (tubes : TubularUniqueness)
    (iso : TorusIsotopy) (moise : MoiseUniqueness) (hT : SmoothPositive T) :
    ∃ (n : ℕ) (w : List (Crossing n)), ∀ k : L.Component → ℤ,
      ∃ q : Crossing.Cycle w → ℤ, ∀ (s : T.Smooth k) (t : (FramedBraid.mk n w q).Smoothing),
        t.manifold.OrientedDiffeomorphic s.manifold := by
  obtain ⟨n, w, e, f, hf, hc⟩ := alex L T hT
  let b := FramedBraid.mk n w 0
  obtain ⟨F, hF, hcore, ht⟩ := tubes.transport b.tubes T e f hf hc
  obtain ⟨g, m, ε, hε, hg, hb⟩ := straighten_boundary iso b.tubes T e F hF hcore ht
  refine ⟨n, w, fun k => ?_⟩
  obtain ⟨q, a, ha, he⟩ := adjust_framing w e g m ε hε hg hb k
  exact ⟨q, fun s t => signed_fillings e a k ε hε he moise ha t s⟩

/-- Presentation by framed braid surgery from unframed Alexander,
regular neighborhoods, homotopy-to-isotopy on a torus and smoothing. -/
theorem braidPresentation_of_unframed (lw : LickorishWallace) (alex : Alexander)
    (tubes : TubularUniqueness) (iso : TorusIsotopy) (moise : MoiseUniqueness) :
    BraidPresentation := by
  intro M
  obtain ⟨L, T, hT, k, s, hs⟩ := lw M
  obtain ⟨n, w, h⟩ := alex.presentations tubes iso moise hT
  obtain ⟨q, hq⟩ := h k
  let b := FramedBraid.mk n w q
  let t := relativeSmoothing.choose b
  exact ⟨b, t, (hq s t).trans hs⟩

end UMTC.Topology

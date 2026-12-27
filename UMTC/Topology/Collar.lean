module

public import UMTC.Topology.CollarCutoff
public import UMTC.Topology.CollarFamily
import UMTC.Smoothing.Extension

/-!
# Extending boundary isotopies across an exterior collar

The collar has a compact base. One cutoff in its radial parameter therefore
suffices for every boundary component. Running the isotopies at this time
gives a homeomorphism which fixes the frontier of the collar and hence
extends by the identity across the rest of the exterior.
-/

public section

noncomputable section

namespace UMTC.Topology

open UMTC.Embedding UMTC.Filling

variable {L : OrientedLink} (T : L.Tubes)

/-- Run each isotopy in the attaching coordinates and fix every point
outside the collar. -/
theorem collar_isotopy (k : L.Component → ℤ) (F : L.Component → Time → Torus ≃ₜ Torus)
    (hF : ∀ c, Continuous (fun p : Time × Torus => F c p.1 p.2))
    (h0 : ∀ c x, F c 0 x = x) :
    ∃ H : T.Exterior ≃ₜ T.Exterior,
      (∀ y ∉ Set.range (T.outerCollar k), H y = y) ∧
      ∀ c x, H (T.attach k ⟨c,x⟩) = T.attach k ⟨c,F c 1 x⟩ := by
  let U := T.outerCollar k ⁻¹' interior (Set.range (T.outerCollar k))
  have hu : IsOpen U := isOpen_interior.preimage (T.outerCollar_continuous k)
  have hbase (a : L.Tori) : (a, (0 : Time)) ∈ U := by
    change T.outerCollar k (a, 0) ∈ interior (Set.range (T.outerCollar k))
    rw [T.outerCollar_zero]
    exact T.outerCollar_thick k a
  obtain ⟨ρ, hρ, hρ₀, hρU⟩ := collar_cutoff U hu hbase
  obtain ⟨G, hG⟩ := collar_family (L := L) (fun c t => F c (ρ t))
    (fun c => (hF c).comp ((hρ.comp continuous_fst).prodMk continuous_snd))
  have hs : ∀ p, G p ≠ p → T.outerCollar k p ∈ interior (Set.range (T.outerCollar k)) := by
    rintro ⟨⟨c,x⟩,t⟩ h
    apply hρU ⟨c,x⟩ t
    intro he
    apply h
    rw [hG, he, h0]
  obtain ⟨H, hm, hfix⟩ := Smoothing.extend_closed (T.outerCollar_embedding k) G hs
  refine ⟨H, hfix, fun c x => ?_⟩
  simpa only [hG, hρ₀, T.outerCollar_zero] using hm (⟨c,x⟩,0)

/-- A homeomorphism supported in the collar fixes a neighborhood of infinity,
since the union of the original tubes is compact in the three-space chart. -/
theorem fixedNearInfinity_of_collar (k : L.Component → ℤ) (H : T.Exterior ≃ₜ T.Exterior)
    (h : ∀ y ∉ Set.range (T.outerCollar k), H y = y) : FixedNearInfinity T T H := by
  refine ⟨⋃ c, Set.range (T.coord c), isCompact_iUnion fun c =>
    isCompact_range (T.embedding c).continuous, fun x p hx hp => ?_⟩
  refine congrArg Subtype.val (h x ?_)
  rw [T.outerCollar_range]
  intro hx'
  obtain ⟨c,q,hq,he⟩ := Set.mem_iUnion.mp hx'
  have hqp : q = p := OnePoint.coe_injective (he.trans hx)
  exact hp (Set.mem_iUnion.mpr ⟨c, hqp ▸ hq⟩)

/-- Isotopic parametrizations of the boundary tori differ by a homeomorphism
of the exterior supported in the original closed tubes. -/
theorem boundary_isotopy (φ ψ : L.Component → Torus ≃ₜ Torus)
    (h : ∀ c, Isotopic (φ c) (ψ c)) :
    ∃ H : T.Exterior ≃ₜ T.Exterior, FixedNearInfinity T T H ∧
      ∀ c x, H (T.site c (φ c x)) = T.site c (ψ c x) := by
  unfold Isotopic at h
  choose F hF hφ hψ using h
  let s := slope 0
  let G (c : L.Component) (t : Time) :=
    ((s.trans (φ c).symm).trans (F c t)).trans s.symm
  have hG (c : L.Component) : Continuous (fun p : Time × Torus => G c p.1 p.2) :=
    s.symm.continuous.comp ((hF c).comp (continuous_fst.prodMk
      ((s.trans (φ c).symm).continuous.comp continuous_snd)))
  have h0 (c : L.Component) (x : Torus) : G c 0 x = x := by
    simp only [G, Homeomorph.trans_apply, hφ, Homeomorph.apply_symm_apply,
      Homeomorph.symm_apply_apply]
  obtain ⟨H, hfix, hm⟩ := collar_isotopy T 0 G hG h0
  refine ⟨H, fixedNearInfinity_of_collar T 0 H hfix, fun c x => ?_⟩
  have ht := hm c (s.symm (φ c x))
  change H (T.site c (s (s.symm (φ c x)))) = T.site c (s (G c 1 (s.symm (φ c x)))) at ht
  simpa only [G, Homeomorph.trans_apply, hψ, Homeomorph.apply_symm_apply,
    Homeomorph.symm_apply_apply] using ht

end UMTC.Topology

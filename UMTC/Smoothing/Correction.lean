module

public import UMTC.Smoothing.Approximation
public import UMTC.Smoothing.Margin
public import UMTC.Smoothing.Transport
public import UMTC.Smoothing.Extension

/-!
# Straightening the braid centers near the surgery tori

Choose a smooth periodic approximation to the center of each component.
A small translation in the rotating disk coordinates makes this the exact
center on a neighborhood of the surgery torus. The translations taper to
zero inside the original tubes and extend simultaneously to the sphere.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.Braid

open UMTC.Filling UMTC.Smoothing
open scoped ContDiff

variable {ι : Type} {σ : Equiv.Perm ι} [Fintype ι] (B : Braid σ)
    (k : Cycles.Component σ → ℤ)

private theorem correction_component (c : Cycles.Component σ) :
    ∃ (F : Loop × RoundDisk ≃ₜ Loop × RoundDisk) (a : ℝ) (g : Loop → Plane),
      (B.neighborhood k).radius c < a ∧ a < 1 ∧
      ContDiff ℝ ∞ (fun x : ℝ => g (x : Loop)) ∧
      (∀ x, F x ≠ x → (B.neighborhood k).coord c x ∈
        interior (Set.range ((B.neighborhood k).coord c))) ∧
      ∀ (θ : Loop) (z : RoundDisk), ‖z.val‖ ≤ a →
        (B.neighborhood k).coord c (F (θ,z)) = torus (((cycleIndex σ).length c) • θ)
          (g θ + B.radius • page (rotateDisk (k c) θ z).val) := by
  obtain ⟨b,hrb,hb,hinside⟩ := (B.neighborhood k).radius_margin c
  obtain ⟨a,hra,hab⟩ := exists_between hrb
  have ha := ((B.neighborhood k).radius_pos c).trans hra
  have hd := half_pos (sub_pos.mpr hab)
  obtain ⟨g,hg,hs,hg'⟩ := B.approximate c (half_pos (mul_pos B.radius_pos hd))
  let v := fun θ => diskShift B.radius (k c) θ (g θ - B.center c θ)
  have hc : Continuous v := diskShift_continuous _ _ (hg.sub (B.center_continuous c))
  have hv (θ : Loop) : ‖v θ‖ < (b - a) / 2 := by
    apply diskShift_small B.radius_pos
    rw [← dist_eq_norm]
    exact hg' θ
  obtain ⟨F,hin,hout⟩ := transport a b ha hab hb v hc hv
  refine ⟨F,a,g,hra,hab.trans hb,hs,?_,?_⟩
  · exact fun x h => hinside x (le_of_not_ge fun hle => h (hout x hle))
  · intro θ z hz
    obtain ⟨hθ,hz'⟩ := hin (θ,z) hz
    let w := (F (θ,z)).2
    have he : F (θ,z) = (θ,w) := Prod.ext hθ rfl
    rw [he]
    change B.solid c (θ,pageDisk (rotateDisk (k c) θ w)) = _
    rw [B.solid_center]
    exact congrArg _ (diskShift_apply B.radius_pos (k c) θ (B.center c θ) (g θ) z w hz')

/-- The new coordinates have smooth centers on disks strictly larger than
the cutting disks. The sphere homeomorphism fixes the untouched chart and
the point at infinity. -/
theorem correction :
    ∃ (H : Sphere3 ≃ₜ Sphere3) (a : Cycles.Component σ → ℝ)
      (g : Cycles.Component σ → Loop → Plane),
      (∀ c, (B.neighborhood k).radius c < a c) ∧ (∀ c, a c < 1) ∧
      (∀ c, ContDiff ℝ ∞ (fun x : ℝ => g c (x : Loop))) ∧
      (∀ x : (B.neighborhood k).outside, H (OnePoint.some x.val) = OnePoint.some x.val) ∧
      H OnePoint.infty = OnePoint.infty ∧
      ∀ c (θ : Loop) (z : RoundDisk), ‖z.val‖ ≤ a c →
        H (OnePoint.some ((B.neighborhood k).coord c (θ,z))) =
          OnePoint.some (torus (((cycleIndex σ).length c) • θ)
            (g c θ + B.radius • page (rotateDisk (k c) θ z).val)) := by
  choose F a g ha ha' hs hinside he using B.correction_component k
  obtain ⟨H,hH,hfix,hinfty⟩ := extend_tubes_of_interior (B.neighborhood k) F hinside
  refine ⟨H,a,g,ha,ha',hs,hfix,hinfty,?_⟩
  intro c θ z hz
  exact (hH c (θ,z)).trans (congrArg OnePoint.some (he c θ z hz))

end UMTC.Embedding.Braid

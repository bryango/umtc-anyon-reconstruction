module

public import UMTC.Filling.Boundary
public import UMTC.Filling.Slope

/-!
# Attaching slopes in the page framing

Along a braid component, the integer twist of the transverse disk adds to
the relative filling coefficient. The incoming meridian therefore winds
once along the core and k + d times around it in the page framing.
The incoming longitude follows the negative meridian.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.Braid

variable {ι : Type} {σ : Equiv.Perm ι} [Fintype ι] (B : Braid σ)
    (k : Cycles.Component σ → ℤ)

private theorem rotate_meridian {L : OrientedLink} (T : L.Tubes)
    (c : L.Component) (m : ℤ) (θ φ : Loop) :
    rotateDisk m θ (T.meridian c φ) =
      rotateDisk 0 θ (T.meridian c (m • θ + φ)) := by
  have h : loopHomeomorphCircle (m • θ + φ) =
      loopHomeomorphCircle θ ^ m * loopHomeomorphCircle φ := by
    simp only [loopHomeomorphCircle, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_add, AddCircle.toCircle_zsmul]
  apply Subtype.ext
  simp only [rotateDisk, OrientedLink.Tubes.meridian, h, zpow_zero, Circle.coe_one,
    one_mul, Circle.coe_mul, mul_smul_comm]

/-- The full attaching map expressed in the positive transverse frame. -/
theorem boundary_slope (c : Cycles.Component σ) (d : ℤ) (x : Loop × Loop) :
    (B.neighborhood k).boundary c (Filling.slope d x) =
      B.solid c (x.2, pageDisk (rotateDisk 0 x.2
        ((B.neighborhood k).meridian c ((k c + d) • x.2 - x.1)))) := by
  change B.solid c (x.2, pageDisk (rotateDisk (k c) x.2
    ((B.neighborhood k).meridian c (d • x.2 - x.1)))) = _
  rw [rotate_meridian (B.neighborhood k) c (k c) x.2, add_smul, add_sub_assoc]

theorem boundary_meridian (c : Cycles.Component σ) (d : ℤ) (t : Loop) :
    (B.neighborhood k).boundary c (Filling.slope d (0, t)) =
      B.solid c (t, pageDisk (rotateDisk 0 t
        ((B.neighborhood k).meridian c ((k c + d) • t)))) := by
  simpa only [sub_zero] using B.boundary_slope k c d (0, t)

theorem boundary_longitude (c : Cycles.Component σ) (d : ℤ) (t : Loop) :
    (B.neighborhood k).boundary c (Filling.slope d (t, 0)) =
      B.solid c (0, pageDisk (rotateDisk 0 0
        ((B.neighborhood k).meridian c (-t)))) := by
  simpa only [smul_zero, zero_sub] using B.boundary_slope k c d (t, 0)

end UMTC.Embedding.Braid

module

public import UMTC.Embedding.Circle
public import UMTC.Geometry.Tube
import Mathlib.Topology.Algebra.Group.ZPow

/-!
# Integral twists of the transverse disk

The framing with integer k rotates the round disk through k full turns
as the oriented parameter goes once around a component.
The round disk fits inside the square cross-section of the product tube.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding

open UMTC.Geometry

abbrev RoundDisk := ↥(Metric.closedBall (0 : ℂ) 1)

def roundOrigin : RoundDisk := ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- The transverse coordinates after applying the indicated twist. -/
def rotateDisk (k : ℤ) (θ : Loop) (z : RoundDisk) : Disk :=
  let w := (↑(loopHomeomorphCircle θ ^ k) : ℂ) * z.val
  ⟨(w.re, w.im), by
    have hw : ‖w‖ ≤ 1 := by
      unfold w
      rw [norm_mul, Circle.norm_coe, one_mul]
      simpa only [Metric.mem_closedBall, dist_zero_right] using z.property
    rw [Metric.mem_closedBall, dist_zero_right, norm_prod_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs]
    exact ⟨(Complex.abs_re_le_norm _).trans hw, (Complex.abs_im_le_norm _).trans hw⟩⟩

theorem rotateDisk_continuous (k : ℤ) :
    Continuous (fun x : Loop × RoundDisk => rotateDisk k x.1 x.2) := by
  have hcoe : Continuous ((↑) : Circle → ℂ) := continuous_subtypeVal
  have hpow : Continuous (fun x : Loop × RoundDisk => loopHomeomorphCircle x.1 ^ k) :=
    (continuous_zpow k).comp (loopHomeomorphCircle.continuous.comp continuous_fst)
  have hw := (hcoe.comp hpow).mul (continuous_subtypeVal.comp
    (continuous_snd : Continuous (Prod.snd : Loop × RoundDisk → RoundDisk)))
  exact ((Complex.continuous_re.comp hw).prodMk (Complex.continuous_im.comp hw)).subtype_mk _

theorem rotateDisk_injective (k : ℤ) (θ : Loop) : Function.Injective (rotateDisk k θ) := by
  intro z z' h
  apply Subtype.ext
  apply mul_left_cancel₀ (Circle.coe_ne_zero (loopHomeomorphCircle θ ^ k))
  exact Complex.ext (congrArg (fun p : Disk => p.val.1) h) (congrArg (fun p : Disk => p.val.2) h)

/-- The twisted solid torus embeds in the original product neighborhood. -/
theorem rotateDisk_embedding (k : ℤ) :
    Topology.IsClosedEmbedding (fun x : Loop × RoundDisk => (x.1, rotateDisk k x.1 x.2)) := by
  refine (continuous_fst.prodMk (rotateDisk_continuous k)).isClosedEmbedding ?_
  rintro ⟨θ, z⟩ ⟨θ', z'⟩ h
  obtain ⟨rfl, hz⟩ := Prod.mk.inj h
  exact Prod.ext rfl (rotateDisk_injective k θ hz)

@[simp] theorem rotateDisk_origin (k : ℤ) (θ : Loop) :
    rotateDisk k θ roundOrigin = origin := by
  apply Subtype.ext
  simp [rotateDisk, roundOrigin, origin]

/-- Every rotated disk contains the concentric square of half the side length. -/
theorem rotateDisk_small (k : ℤ) (θ : Loop) (v : Plane) (hv : ‖v‖ ≤ 1 / 2) :
    ∃ z : RoundDisk, (rotateDisk k θ z).val = v := by
  let w : ℂ := ⟨v.1, v.2⟩
  let a := loopHomeomorphCircle θ ^ k
  rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at hv
  have hw : ‖w‖ ≤ 1 :=
    (Complex.norm_le_abs_re_add_abs_im w).trans ((add_le_add hv.1 hv.2).trans_eq (add_halves _))
  have hz : w / (a : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_div, Circle.norm_coe, div_one]
    exact hw
  refine ⟨⟨_, hz⟩, ?_⟩
  change (((a : ℂ) * (w / a)).re, ((a : ℂ) * (w / a)).im) = v
  rw [mul_div_cancel₀ w a.coe_ne_zero]

/-- At time t the rotation angle is k times the angle around the circle. -/
theorem rotateDisk_wrap (k : ℤ) (t : Time) (z : RoundDisk) :
    (rotateDisk k (wrap t) z).val =
      let w := (↑(Circle.exp (k * (2 * Real.pi * t.val))) : ℂ) * z.val
      (w.re, w.im) := by
  simp only [rotateDisk, loopHomeomorphCircle_wrap, Circle.exp_intCast_mul]

end UMTC.Embedding

module

public import UMTC.Smoothing.Jacobian
public import UMTC.Smoothing.Plug
public import UMTC.Smoothing.Window

/-!
# Real coordinates on the two sides of the attaching torus

The first two real parameters count turns on the incoming torus. The
third is signed depth. On the exterior side the new transverse angle
is the old longitude with sign reversed plus the prescribed twist.
-/

@[expose] public section

noncomputable section

namespace UMTC.Smoothing

open UMTC.Filling UMTC.Embedding UMTC.Geometry UMTC.Embedding.OrientedLink.Tubes
open UMTC.Filling.Gluing

/-- Reduce both angles modulo one and restrict the depth to the closed collar. -/
def liftAngles (x : Model3) : (Loop × Loop) × SignedTime :=
  (((x 0 : Loop), (x 1 : Loop)), ⟨max (-1) (min 1 (x 2)), le_max_left _ _,
    max_le ((neg_nonpos.mpr zero_le_one).trans zero_le_one) (min_le_left _ _)⟩)

theorem liftAngles_continuous : Continuous liftAngles := by
  have h (i : Fin 3) : Continuous (fun x : Model3 => x i) := (EuclideanSpace.proj i).continuous
  have ha (i : Fin 3) : Continuous (fun x : Model3 => (x i : Loop)) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp (h i)
  exact ((ha 0).prodMk (ha 1)).prodMk
    ((continuous_const.max (continuous_const.min (h 2))).subtype_mk _)

theorem liftAngles_depth (x : Model3) (hx : x 2 ∈ Set.Ioo (-1 : ℝ) 1) :
    (liftAngles x).2.val = x 2 := by
  simp only [liftAngles, min_eq_right hx.2.le, max_eq_right hx.1.le]

theorem liftAngles_surjective (p : (Loop × Loop) × SignedTime) :
    ∃ x, liftAngles x = p ∧ x 2 = p.2.val := by
  obtain ⟨⟨a,b⟩,d⟩ := p
  obtain ⟨t, rfl⟩ := wrap_surjective a
  obtain ⟨u, rfl⟩ := wrap_surjective b
  refine ⟨cartesian ![t.val,u.val,d.val], Prod.ext rfl (Subtype.ext ?_), rfl⟩
  change max (-1) (min 1 d.val) = d.val
  rw [min_eq_right d.property.2, max_eq_right d.property.1]

private theorem polar_pair (r a : ℝ) :
    let z := r • (loopHomeomorphCircle (a : Loop) : ℂ)
    (z.re,z.im) = polarOffset r a := by
  simp only [polarOffset, loopHomeomorphCircle, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.smul_re, Complex.smul_im,
    smul_eq_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem liftAngles_plug (x : Model3) (hx : x 2 ∈ Set.Ioo (-1 : ℝ) 1) :
    signedPoint ((liftAngles x).1,(liftAngles x).2.val) = plugProbe x := by
  rw [liftAngles_depth x hx]
  change tubePoint (x 0 : Loop) ((1 - x 2 / 2) • (loopHomeomorphCircle (x 1 : Loop) : ℂ)) = _
  rw [tubePoint, polar_pair]
  rfl

private theorem twisted_angle (a b : ℝ) (k : ℤ) :
    loopHomeomorphCircle (b : Loop) ^ k * loopHomeomorphCircle (-(a : Loop)) =
      loopHomeomorphCircle (((k : ℝ) * b - a : ℝ) : Loop) := by
  simp only [loopHomeomorphCircle, AddCircle.homeomorphCircle_apply]
  rw [← AddCircle.toCircle_zsmul, ← AddCircle.toCircle_add, ← AddCircle.coe_zsmul,
    zsmul_eq_mul, AddCircle.coe_sub, sub_eq_add_neg]

private theorem rotated_polar {L : OrientedLink} (T : L.Tubes) (c : L.Component)
    (a b : ℝ) (t : Time) (k : ℤ) :
    (rotateDisk k (b : Loop) (T.outerDisk c (-(a : Loop), t))).val =
      polarOffset (T.outerRadius c t) ((k : ℝ) * b - a) := by
  simp only [rotateDisk, outerDisk, mul_smul_comm, ← Circle.coe_mul, twisted_angle]
  exact polar_pair _ _

private theorem page_offset (v w : Plane) (R : ℝ) :
    page (page v + R • w) = v + R • page w := by
  ext <;> simp [page, add_comm]

/-- The exterior chart is the twisted tube map expressed in real angles. -/
theorem liftAngles_exterior {L : OrientedLink} (T : L.Tubes) (c : L.Component)
    (n : ℕ) (k : ℤ) (R : ℝ) (g : Loop → Plane) (x : Model3)
    (hx : x 2 ∈ Set.Ioo (-1 : ℝ) 0) :
    let p := liftAngles x
    let z := T.outerDisk c (-p.1.1, depth p.2)
    cartesian (torus (n • p.1.2) (g p.1.2 + R • page (rotateDisk k p.1.2 z).val)) =
      exteriorProbe n k (T.radius c) R (fun t : ℝ => g (t : Loop)) x := by
  have hd : T.outerRadius c (depth (liftAngles x).2) =
      T.radius c - (1 - T.radius c) * x 2 := by
    simp only [outerRadius, depth, liftAngles_depth x ⟨hx.1, hx.2.trans zero_lt_one⟩,
      abs_of_neg hx.2, mul_neg, sub_eq_add_neg]
  change cartesian (torus (n • (x 1 : Loop))
    (g (x 1 : Loop) + R • page (rotateDisk k (x 1 : Loop)
      (T.outerDisk c (-(x 0 : Loop), depth (liftAngles x).2))).val)) = _
  rw [rotated_polar, hd, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← page_offset]
  rfl

end UMTC.Smoothing

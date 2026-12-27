module

public import UMTC.Embedding.Circle
public import UMTC.Embedding.Twist
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Group.ZPow

/-!
# Integral Dehn filling

The two circle coordinates are the longitude and the meridian.
The meridian of the incoming solid torus is attached along λ + k μ,
and its longitude runs along −μ. We record the action on every integer
winding curve, both in these coordinates and in oriented boundary bases.
-/

@[expose] public section

noncomputable section

namespace UMTC.Filling

open UMTC.Embedding

/-- The gluing homeomorphism from the incoming torus to the exterior boundary. -/
def slope (k : ℤ) : Loop × Loop ≃ₜ Loop × Loop where
  toFun x := (x.2, k • x.2 - x.1)
  invFun y := (k • y.1 - y.2, y.1)
  left_inv _ := Prod.ext (sub_sub_cancel _ _) rfl
  right_inv _ := Prod.ext rfl (sub_sub_cancel _ _)
  continuous_toFun := continuous_snd.prodMk
    (((continuous_zsmul k).comp continuous_snd).sub continuous_fst)
  continuous_invFun := (((continuous_zsmul k).comp continuous_fst).sub
    continuous_snd).prodMk continuous_fst

theorem slope_apply (k : ℤ) (x : Loop × Loop) :
    slope k x = (x.2, k • x.2 - x.1) := rfl

theorem slope_meridian (k : ℤ) (t : Loop) :
    slope k (0, t) = (t, k • t) := by
  simp [slope_apply]

theorem slope_longitude (k : ℤ) (t : Loop) :
    slope k (t, 0) = (0, -t) := by
  simp [slope_apply]

theorem slope_zero (x : Loop × Loop) : slope 0 x = (x.2, -x.1) := by
  simp [slope_apply]

@[simp] theorem slope_origin (k : ℤ) : slope k 0 = 0 := by
  simp [slope_apply]

/-- The curve with the prescribed pair of integer winding numbers. -/
def winding (v : Fin 2 → ℤ) (t : Loop) : Loop × Loop := (v 0 • t, v 1 • t)

theorem winding_continuous (v : Fin 2 → ℤ) : Continuous (winding v) :=
  (continuous_zsmul (v 0)).prodMk (continuous_zsmul (v 1))

/-- On the universal cover the lifted path is the straight segment from 0 to v. -/
theorem winding_wrap (v : Fin 2 → ℤ) (t : Time) :
    winding v (wrap t) = (↑((v 0 : ℝ) * t.val), ↑((v 1 : ℝ) * t.val)) := by
  simp only [winding, wrap, ← zsmul_eq_mul, AddCircle.coe_zsmul]

/-- Both coordinate pairs are in longitude, meridian order. -/
def coordinateMatrix (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, k]

theorem slope_winding (k : ℤ) (v : Fin 2 → ℤ) (t : Loop) :
    slope k (winding v t) = winding ((coordinateMatrix k).mulVec v) t := by
  simp [slope_apply, winding, coordinateMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, mul_smul, add_smul, sub_eq_add_neg, add_comm]

theorem coordinateMatrix_det (k : ℤ) : (coordinateMatrix k).det = 1 := by
  simp [coordinateMatrix, Matrix.det_fin_two_of]

/-- With the outward normal first, the incoming boundary has ordered basis
(meridian, longitude), while the exterior boundary has (longitude, meridian). -/
def boundaryMatrix (k : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; k, -1]

theorem slope_boundary_winding (k : ℤ) (v : Fin 2 → ℤ) (t : Loop) :
    slope k (winding v t).swap = winding ((boundaryMatrix k).mulVec v) t := by
  simp [slope_apply, winding, boundaryMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, mul_smul, add_smul, sub_eq_add_neg]

theorem boundaryMatrix_det (k : ℤ) : (boundaryMatrix k).det = -1 := by
  simp [boundaryMatrix, Matrix.det_fin_two_of]

/-- The boundary torus of the product neighborhood. -/
def rim (x : Loop × Loop) : Loop × RoundDisk :=
  (x.1, ⟨(loopHomeomorphCircle x.2 : ℂ),
    Metric.sphere_subset_closedBall (loopHomeomorphCircle x.2).property⟩)

theorem rim_embedding : Topology.IsClosedEmbedding rim := by
  have hc : Continuous ((↑) : Circle → ℂ) := continuous_subtypeVal
  have hr : Continuous rim := continuous_fst.prodMk
    ((hc.comp (loopHomeomorphCircle.continuous.comp continuous_snd)).subtype_mk _)
  refine hr.isClosedEmbedding ?_
  intro x y h
  refine Prod.ext (congrArg (fun p : Loop × RoundDisk => p.1) h)
    (loopHomeomorphCircle.injective ?_)
  exact Circle.ext (congrArg (fun p : Loop × RoundDisk => p.2.val) h)

theorem mem_range_rim (x : Loop × RoundDisk) :
    x ∈ Set.range rim ↔ ‖x.2.val‖ = 1 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact Circle.norm_coe _
  · intro hx
    let z : Circle := ⟨x.2.val, by
      change x.2.val ∈ Metric.sphere (0 : ℂ) 1
      rw [Metric.mem_sphere, dist_zero_right]
      exact hx⟩
    refine ⟨(x.1, loopHomeomorphCircle.symm z), Prod.ext rfl (Subtype.ext ?_)⟩
    exact congrArg (fun w : Circle => (w : ℂ)) (loopHomeomorphCircle.apply_symm_apply z)

theorem rim_range : Set.range rim = {x : Loop × RoundDisk | ‖x.2.val‖ = 1} :=
  Set.ext mem_range_rim

/-- The boundary in the product tube with the specified framing. -/
def framedRim (m : ℤ) (x : Loop × Loop) : Loop × Geometry.Disk :=
  (x.1, rotateDisk m x.1 (rim x).2)

theorem framedRim_embedding (m : ℤ) : Topology.IsClosedEmbedding (framedRim m) :=
  (rotateDisk_embedding m).comp rim_embedding

/-- A twist of the product framing adds to the relative filling coefficient. -/
theorem framedRim_slope (m k : ℤ) (x : Loop × Loop) :
    framedRim m (slope k x) = framedRim 0 (slope (m + k) x) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  simp [framedRim, rotateDisk, rim, slope_apply, loopHomeomorphCircle,
    AddCircle.homeomorphCircle_apply, sub_eq_add_neg, add_smul, AddCircle.toCircle_add,
    AddCircle.toCircle_zsmul, mul_assoc]

end UMTC.Filling

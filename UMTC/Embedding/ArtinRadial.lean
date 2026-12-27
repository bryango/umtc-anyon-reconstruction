module

public import UMTC.Embedding.ArtinFraming
public import UMTC.Embedding.ArtinSign
import Mathlib.Tactic.Linarith

/-!
# Radial parallels of a closed braid

An increase in log radius keeps both the page and the height fixed.
Along a closed braid this is a parallel copy in the projection plane.
For a sufficiently small displacement it is the constant positive real
section of the untwisted transverse disk.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding

open UMTC.Geometry

namespace Braid

/-- The outward unit offset in a transverse disk. -/
def outward : Disk := ⟨(1,0), by simp [Metric.mem_closedBall, Prod.norm_def]⟩

variable {ι : Type} {σ : Equiv.Perm ι} (B : Braid σ)

def radial (δ : ℝ) : Braid σ := B.parallel δ outward

theorem radial_strand (δ : ℝ) (i : ι) (t : Time) :
    (B.radial δ).strand i t = ((B.strand i t).1 + δ, (B.strand i t).2) := by
  simp [radial, parallel, outward, Prod.ext_iff]

theorem radial_shadow (δ : ℝ) (i : ι) (t : Time) :
    Artin.shadow ((B.radial δ).strand3 i t) = Artin.polar ((B.strand i t).1 + δ) t.val := by
  rw [strand3, Artin.shadow_polar, radial_strand]

variable [Fintype ι]

theorem radial_solid (r : ℝ) (hr : |r| ≤ 1) (c : Cycles.Component σ) (θ : Loop) :
    (B.radial (B.radius * r)).closure.circle c θ =
      B.solid c (θ, ⟨(r,0), by simp [Metric.mem_closedBall, Prod.norm_def, hr]⟩) := by
  have h : B.radial (B.radius * r) =
      B.parallel B.radius ⟨(r,0), by simp [Metric.mem_closedBall, Prod.norm_def, hr]⟩ := by
    unfold radial parallel
    congr 1
    funext i t
    simp [outward]
  rw [h]
  rfl

theorem radial_disjoint (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1) (c d : Cycles.Component σ) :
    Disjoint (Set.range (B.closure.circle c))
      (Set.range ((B.radial (B.radius * r)).closure.circle d)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t,rfl⟩ ⟨u,h⟩
  rw [B.radial_solid r (by rwa [abs_of_pos hr]), ← B.solid_core] at h
  exact hr.ne' (congrArg (fun z : Disk => z.val.1) (B.solid_offset_eq h))

end Braid

namespace Artin

variable {n : ℕ}

/-- Two standard sites at distance one bound any common clearance radius. -/
theorem radius_lt_one (w : List (Crossing n)) (h : 2 ≤ n) : (realize w).radius < 1 := by
  by_contra! hr
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  let B := realize w
  have hpos : 0 < B.radius := B.radius_pos
  have hinv : |B.radius⁻¹| ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr hpos)]
    exact inv_le_one_of_one_le₀ hr
  let z : Disk := ⟨(B.radius⁻¹,0), by simp [Metric.mem_closedBall, Prod.norm_def, ← abs_inv, hinv]⟩
  have he : B.strand i 0 + B.radius • z.val =
      B.strand j 0 + B.radius • origin.val := by
    change word w i 0 + B.radius • z.val = word w j 0 + B.radius • origin.val
    rw [word_start, word_start]
    simp [base, z, origin, i, j, mul_inv_cancel₀ hpos.ne']
  have hij : i = j := (B.clearance.choose_spec.2 0 i j z origin he).1
  exact Nat.zero_ne_one (congrArg Fin.val hij)

end Artin

end UMTC.Embedding

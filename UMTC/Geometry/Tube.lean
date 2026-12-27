module

public import UMTC.Geometry.Routing
public import UMTC.Geometry.Frame
public import UMTC.Geometry.Thin
public import UMTC.Geometry.TubePath
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Product tubes along routed arcs

In a suitable transverse direction each point of the two-segment core
is parametrized by the value of one linear functional. Translating a fixed
small disk along this core embeds a solid cylinder. Different strands of a
cable can therefore be placed at fixed transverse coordinates throughout.
-/

@[expose] public section

noncomputable section

namespace UMTC.Geometry

open Metric

def origin : Disk := ⟨0, Metric.mem_closedBall_self zero_le_one⟩

/-- The interval parameter is the first coefficient plus twice the second. -/
private theorem length_identity (t : ℝ) :
    min t (2 - t) + 2 * max (t - 1) 0 = t := by
  rcases le_total t 1 with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith)]; ring
  · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring

private def tubeMap (e : Edge) (w d : Point) (c : ℝ) (p : Length × Disk) :=
  center e w p.1 + offset ((2 : ℝ) • (w - e.1) - (e.2 - e.1)) d c p.2

private theorem tubeMap_injective (e : Edge) (w d : Point) {c : ℝ} (hc : 0 < c)
    (frame : ∀ α β γ : ℝ,
      α • (w - e.1) + β • (e.2 - e.1) + γ • d = 0 → α = 0 ∧ β = 0 ∧ γ = 0) :
    Function.Injective (tubeMap e w d c) := by
  rintro ⟨t, z⟩ ⟨t', z'⟩ h
  let x := (t : ℝ)
  let y := (t' : ℝ)
  let α := min x (2-x) - min y (2-y) + 2*c*(z.val.1 - z'.val.1)
  let β := max (x-1) 0 - max (y-1) 0 - c*(z.val.1 - z'.val.1)
  let γ := c*(z.val.2 - z'.val.2)
  have eq : α • (w - e.1) + β • (e.2 - e.1) + γ • d = 0 := by
    rw [← sub_eq_zero.mpr h]
    simp only [tubeMap, center, offset, α, β, γ, x, y]
    module
  obtain ⟨h₁,h₂,h₃⟩ := frame α β γ eq
  dsimp only [α, β] at h₁ h₂
  have hxy : x = y := by
    linear_combination -length_identity x + length_identity y + h₁ + 2 * h₂
  have ht : t = t' := Subtype.ext hxy
  rw [hxy, sub_self, zero_sub, neg_eq_zero] at h₂
  have hx := sub_eq_zero.mp ((mul_eq_zero.mp h₂).resolve_left hc.ne')
  have hy := sub_eq_zero.mp ((mul_eq_zero.mp h₃).resolve_left hc.ne')
  exact Prod.ext ht (Subtype.ext (Prod.ext hx hy))

structure Tube (e : Edge) (w : Point) where
  coord : Length × Disk → Point
  embedded : Topology.IsClosedEmbedding coord
  axis : ∀ t, coord (t, origin) = center e w t

theorem tube_exists (e : Edge) (w : Point) (hne : e.1 ≠ e.2) (hw : w ∉ plane e.1 e.2 e.1)
    {r : ℝ} (hr : 0 < r) :
    ∃ T : Tube e w, ∀ p, dist (T.coord p) (center e w p.1) ≤ r := by
  obtain ⟨d, hd⟩ := exists_frame e w hne hw
  let u := (2 : ℝ) • (w - e.1) - (e.2 - e.1)
  obtain ⟨c, hc, hb⟩ := thin_offset u d hr
  have hcont : Continuous (tubeMap e w d c) :=
    ((center_continuous e w).comp continuous_fst).add
      ((offset_continuous u d c).comp continuous_snd)
  refine ⟨⟨tubeMap e w d c, hcont.isClosedEmbedding (tubeMap_injective e w d hc hd), ?_⟩, ?_⟩
  · intro t
    simp [tubeMap, offset, origin]
  · rintro ⟨t,z⟩
    change dist (center e w t + offset u d c z) (center e w t) ≤ r
    rw [dist_eq_norm, add_sub_cancel_left]
    exact hb z

namespace Tube

variable {e : Edge} {w : Point} (T : Tube e w)

theorem inside {r : ℝ} (h : ∀ p, dist (T.coord p) (center e w p.1) ≤ r) :
    Set.range T.coord ⊆ cthickening r (arc e w) := by
  rintro _ ⟨p,rfl⟩
  rw [← center_range]
  exact mem_cthickening_of_dist_le _ _ r _ (Set.mem_range_self p.1) (h p)

def strand (z : Disk) (t : Length) : Point := T.coord (t,z)

theorem strand_embedding (z : Disk) : Topology.IsClosedEmbedding (T.strand z) := by
  have h : Continuous (T.strand z) :=
    T.embedded.continuous.comp (continuous_id.prodMk continuous_const)
  exact h.isClosedEmbedding fun _ _ he => (Prod.mk.inj (T.embedded.injective he)).1

theorem strand_disjoint {z z' : Disk} (h : z ≠ z') :
    Disjoint (Set.range (T.strand z)) (Set.range (T.strand z')) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨t,rfl⟩ ⟨t',h'⟩
  exact h (Prod.mk.inj (T.embedded.injective h'.symm)).2

end Tube

end UMTC.Geometry

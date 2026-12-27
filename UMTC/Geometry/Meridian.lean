module

public import UMTC.Geometry.Tube
public import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Meridian disks in a product tube

The section at the middle of the tube meets every product strand once.
The boundary of this section is a square in the transverse coordinates.
It gives a closed meridian around any collection of interior strands.
-/

@[expose] public section

noncomputable section

namespace UMTC.Geometry

open Metric

/-- The boundary of the transverse disk in the product norm. -/
abbrev Rim := ↥(sphere (0 : ℝ × ℝ) 1)

def rimPoint (z : Rim) : Disk := ⟨z.val, sphere_subset_closedBall z.property⟩

theorem rimPoint_norm (z : Rim) : ‖(rimPoint z).val‖ = 1 := by
  simpa only [rimPoint, dist_zero_right] using mem_sphere.mp z.property

/-- Midpoint of the interval parameter for the core. -/
def midway : Length := ⟨1, by constructor <;> norm_num⟩

/-- Three transverse locations for a cable, in their product order. -/
def triplePoint (i : Fin 3) : Disk :=
  ⟨(((i.val : ℝ) - 1) / 2, 0), by
    rw [mem_closedBall, dist_zero_right, norm_prod_le_iff]
    fin_cases i <;> norm_num [Real.norm_eq_abs]⟩

theorem triplePoint_interior (i : Fin 3) : ‖(triplePoint i).val‖ < 1 := by
  fin_cases i <;> norm_num [triplePoint, Prod.norm_def, Real.norm_eq_abs]

theorem triplePoint_injective : Function.Injective triplePoint := by
  intro i j h
  have he : ((i.val : ℝ) - 1) / 2 = ((j.val : ℝ) - 1) / 2 :=
    congrArg (fun z : Disk => z.val.1) h
  have he' : (i.val : ℝ) = j.val := by linarith
  exact Fin.ext (Nat.cast_injective (R := ℝ) he')

namespace Tube

variable {e : Edge} {w : Point} (T : Tube e w)

def sectionDisk (z : Disk) := T.coord (midway, z)

def meridian (z : Rim) := T.sectionDisk (rimPoint z)

theorem sectionDisk_embedding : Topology.IsClosedEmbedding T.sectionDisk := by
  have h : Continuous T.sectionDisk :=
    T.embedded.continuous.comp (continuous_const.prodMk continuous_id)
  exact h.isClosedEmbedding fun _ _ he => (Prod.mk.inj (T.embedded.injective he)).2

theorem meridian_embedding : Topology.IsClosedEmbedding T.meridian := by
  have h : Continuous rimPoint :=
    continuous_subtypeVal.subtype_mk (fun z => sphere_subset_closedBall z.property)
  exact (T.sectionDisk_embedding.continuous.comp h).isClosedEmbedding fun _ _ he =>
    Subtype.ext (congrArg (fun z : Disk => z.val) (T.sectionDisk_embedding.injective he))

theorem meridian_range : Set.range T.meridian =
    T.sectionDisk '' {z : Disk | ‖z.val‖ = 1} := by
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨rimPoint z, rimPoint_norm z, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨⟨z.val, by rw [mem_sphere, dist_zero_right]; exact hz⟩, rfl⟩

/-- A point of a strand is on the transverse section precisely at the midpoint. -/
theorem strand_on_section (z : Disk) (t : Length) :
    T.strand z t ∈ Set.range T.sectionDisk ↔ t = midway := by
  constructor
  · rintro ⟨y, hy⟩
    exact (Prod.mk.inj (T.embedded.injective hy.symm)).1
  · rintro rfl
    exact ⟨z, rfl⟩

theorem section_inter_strand (z : Disk) :
    Set.range T.sectionDisk ∩ Set.range (T.strand z) = {T.sectionDisk z} := by
  ext p
  constructor
  · rintro ⟨hp, t, rfl⟩
    rw [(T.strand_on_section z t).mp hp]
    rfl
  · rintro rfl
    exact ⟨⟨z, rfl⟩, ⟨midway, rfl⟩⟩

theorem meridian_disjoint {z : Disk} (hz : ‖z.val‖ < 1) :
    Disjoint (Set.range T.meridian) (Set.range (T.strand z)) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨y, rfl⟩ ⟨t, ht⟩
  have he : z = rimPoint y := (Prod.mk.inj (T.embedded.injective ht)).2
  exact hz.ne (he ▸ rimPoint_norm y)

/-- A three-strand cable with the same transverse coordinates throughout. -/
def tripleStrand (i : Fin 3) := T.strand (triplePoint i)

theorem tripleStrand_embedding (i : Fin 3) : Topology.IsClosedEmbedding (T.tripleStrand i) :=
  T.strand_embedding _

theorem tripleStrand_disjoint :
    Pairwise fun i j => Disjoint (Set.range (T.tripleStrand i)) (Set.range (T.tripleStrand j)) :=
  fun _ _ hij => T.strand_disjoint (triplePoint_injective.ne hij)

theorem meridian_disjoint_triple (i : Fin 3) :
    Disjoint (Set.range T.meridian) (Set.range (T.tripleStrand i)) :=
  T.meridian_disjoint (triplePoint_interior i)

/-- Each distinct transverse coordinate contributes one intersection point.
This applies to the two sides of a band and to the three strands at a vertex. -/
theorem section_intersection_count {n : ℕ} (z : Fin n → Disk) (hz : Function.Injective z) :
    (Set.range T.sectionDisk ∩ ⋃ i, Set.range (T.strand (z i))).ncard = n := by
  rw [Set.inter_iUnion]
  simp_rw [T.section_inter_strand]
  rw [Set.iUnion_singleton_eq_range]
  exact (Set.ncard_range_of_injective
    (T.sectionDisk_embedding.injective.comp hz)).trans (Nat.card_fin n)

theorem triple_intersection_count :
    (Set.range T.sectionDisk ∩ ⋃ i, Set.range (T.tripleStrand i)).ncard = 3 :=
  T.section_intersection_count triplePoint triplePoint_injective

end Tube

end UMTC.Geometry

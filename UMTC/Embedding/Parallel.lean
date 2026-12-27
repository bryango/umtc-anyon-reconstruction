module

public import UMTC.Embedding.BraidLink
public import UMTC.Embedding.Clearance
public import UMTC.Geometry.Tube

/-!
# Parallel copies of a closed braid

The same small transverse disk can be transported along every strand.
The endpoint permutation also glues these disks. This gives one embedded
solid torus per component, and different solid tori are disjoint.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.Braid

open Geometry

variable {ι : Type} {σ : Equiv.Perm ι} (B : Braid σ)

/-- Translate every page of a braid by the same vector. -/
def parallel (r : ℝ) (z : Disk) : Braid σ where
  strand i t := B.strand i t + r • z.val
  continuous i := (B.continuous i).add continuous_const
  ends i := congrArg (· + r • z.val) (B.ends i)
  injective t _ _ h := B.injective t (add_right_cancel h)

theorem parallel_origin (r : ℝ) : B.parallel r origin = B := by
  cases B
  simp [parallel, origin]

variable [Fintype ι]

/-- A common positive radius for all strands. -/
def radius : ℝ := B.clearance.choose

theorem radius_pos : 0 < B.radius := B.clearance.choose_spec.1

theorem parallel_intersection {t u : Time} {i j : ι} {z w : Disk}
    (h : (B.parallel B.radius z).strand3 i t = (B.parallel B.radius w).strand3 j u) :
    z = w := by
  have h' : (wrap t, B.strand i t + B.radius • z.val) =
      (wrap u, B.strand j u + B.radius • w.val) := torus_injective h
  obtain ⟨ha,hp⟩ := Prod.mk.inj h'
  have sep := B.clearance.choose_spec.2
  rcases (wrap_eq_iff t u).mp ha with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (sep _ _ _ _ _ hp).2
  · rw [B.ends] at hp
    exact (sep _ _ _ _ _ hp).2
  · rw [B.ends] at hp
    exact (sep _ _ _ _ _ hp).2

/-- Vary the point in a transverse disk and the position around a component. -/
def solid (c : Cycles.Component σ) (x : Loop × Disk) : Point :=
  (B.parallel B.radius x.2).closure.circle c x.1

theorem solid_edge (c : Cycles.Component σ) (i : Fin ((cycleIndex σ).length c))
    (t : Time) (z : Disk) :
    B.solid c (wrap (slot i t),z) =
      torus (wrap t) (B.strand ((cycleIndex σ).edge ⟨c,i⟩) t + B.radius • z.val) :=
  (B.parallel B.radius z).closure_edge c i t

theorem solid_core (c : Cycles.Component σ) (θ : Loop) :
    B.solid c (θ,origin) = B.closure.circle c θ := by
  change (B.parallel B.radius origin).closure.circle c θ = _
  rw [B.parallel_origin]

private theorem disk_quotient (c : Cycles.Component σ) :
    Topology.IsQuotientMap (fun x : Fin ((cycleIndex σ).length c) × Time × Disk =>
      (wrap (slot x.1 x.2.1), x.2.2)) := by
  apply Topology.IsQuotientMap.of_surjective_continuous
  · rintro ⟨θ,z⟩
    obtain ⟨i,t,h⟩ := (cycleIndex σ).param_surjective c θ
    exact ⟨(i,t,z), Prod.ext h rfl⟩
  · exact continuous_prod_of_discrete_left.mpr fun i =>
      (wrap_continuous.comp ((slot_continuous i).comp continuous_fst)).prodMk continuous_snd

theorem solid_continuous (c : Cycles.Component σ) : Continuous (B.solid c) := by
  apply (disk_quotient c).continuous_iff.mpr
  apply continuous_prod_of_discrete_left.mpr
  intro i
  change Continuous (fun x : Time × Disk => B.solid c (wrap (slot i x.1), x.2))
  simp_rw [B.solid_edge]
  have hr : Continuous (fun _ : Time × Disk => B.radius) := continuous_const
  exact torus_continuous.comp ((wrap_continuous.comp continuous_fst).prodMk
    (((B.continuous ((cycleIndex σ).edge ⟨c,i⟩)).comp continuous_fst).add
      (hr.smul (continuous_subtypeVal.comp continuous_snd))))

theorem solid_offset_eq {a b : Cycles.Component σ} {x y : Loop × Disk}
    (h : B.solid a x = B.solid b y) : x.2 = y.2 := by
  obtain ⟨θ,z⟩ := x
  obtain ⟨φ,w⟩ := y
  obtain ⟨i,t,rfl⟩ := (cycleIndex σ).param_surjective a θ
  obtain ⟨j,u,rfl⟩ := (cycleIndex σ).param_surjective b φ
  rw [B.solid_edge, B.solid_edge] at h
  exact B.parallel_intersection (i := (cycleIndex σ).edge ⟨a,i⟩)
    (j := (cycleIndex σ).edge ⟨b,j⟩) (t := t) (u := u) h

theorem solid_embedding (c : Cycles.Component σ) : Topology.IsClosedEmbedding (B.solid c) := by
  apply (B.solid_continuous c).isClosedEmbedding
  rintro ⟨θ,z⟩ ⟨φ,w⟩ h
  have hz : z = w := B.solid_offset_eq h
  subst w
  exact Prod.ext (((B.parallel B.radius z).closure.embedding c).injective h) rfl

theorem solid_disjoint :
    Pairwise fun a b => Disjoint (Set.range (B.solid a)) (Set.range (B.solid b)) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro _ ⟨⟨θ,z⟩,rfl⟩ ⟨⟨φ,w⟩,h⟩
  have hz : w = z := B.solid_offset_eq h
  subst w
  exact Set.disjoint_left.mp ((B.parallel B.radius z).closure.disjoint hab)
    ⟨θ,rfl⟩ ⟨φ,h⟩

end UMTC.Embedding.Braid

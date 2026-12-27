module

public import UMTC.Embedding.BraidLink
import Mathlib.Topology.Maps.Proper.Basic

/-!
# Open neighborhoods of a closed braid

The endpoint permutation preserves the configuration of points on the
common page at times zero and one. The open transverse disks therefore
agree across the seam. Their complements descend to a closed set because
identifying the two endpoints of the time interval is a proper map.
-/

public section

namespace UMTC.Embedding.Braid

open UMTC.Geometry

variable {ι : Type} {σ : Equiv.Perm ι} (B : Braid σ)

theorem strand_of_wrap_eq {t u : Time} (h : wrap t = wrap u) (i : ι) :
    ∃ j : ι, B.strand i t = B.strand j u := by
  rcases (wrap_eq_iff t u).mp h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨i, rfl⟩
  · exact ⟨σ.symm i, by rw [B.ends, σ.apply_symm_apply]⟩
  · exact ⟨σ i, B.ends i⟩

/-- The union of all open transverse disks is open in three-space. -/
theorem isOpen_pages (r : ℝ) :
    IsOpen {x : Point | ∃ (i : ι) (t : Time) (p : Plane),
      x = torus (wrap t) p ∧ dist p (B.strand i t) < r} := by
  let bad : Set (Time × Plane) := ⋂ i : ι, {q | r ≤ dist q.2 (B.strand i q.1)}
  have hbad : IsClosed bad := isClosed_iInter fun i =>
    isClosed_le continuous_const (continuous_snd.dist ((B.continuous i).comp continuous_fst))
  have hclosed := wrap_continuous.isProperMap.universally_closed Plane bad hbad
  have hopen := torus_isOpenEmbedding.isOpenMap _ hclosed.isOpen_compl
  convert hopen using 1
  ext x
  constructor
  · rintro ⟨i, t, p, rfl, hp⟩
    refine ⟨(wrap t, p), ?_, rfl⟩
    rintro ⟨⟨u, q⟩, hu, he⟩
    obtain ⟨hθ, hq⟩ := Prod.mk.inj he
    change q = p at hq
    subst q
    obtain ⟨j, hj⟩ := B.strand_of_wrap_eq hθ.symm i
    rw [hj] at hp
    exact hp.not_ge (Set.mem_iInter.mp hu j)
  · rintro ⟨⟨θ, p⟩, h, rfl⟩
    obtain ⟨t, rfl⟩ := wrap_surjective θ
    have hex : ∃ i, dist p (B.strand i t) < r := by
      by_contra hnone
      exact h ⟨(t, p), Set.mem_iInter.mpr fun i =>
        le_of_not_gt (fun hi => hnone ⟨i, hi⟩), rfl⟩
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, t, p, rfl, hi⟩

/-- Every component of the closure lies in this open neighborhood. -/
theorem open_pages [Fintype ι] {r : ℝ} (hr : 0 < r) :
    ∃ U : Set Point, IsOpen U ∧ (∀ c, Set.range (B.closure.circle c) ⊆ U) ∧
      ∀ x ∈ U, ∃ (i : ι) (t : Time) (p : Plane),
        x = torus (wrap t) p ∧ dist p (B.strand i t) < r := by
  refine ⟨_, B.isOpen_pages r, ?_, fun _ hx => hx⟩
  intro c x hx
  have h : x ∈ ⋃ i, Set.range (B.strand3 i) := by
    rw [← B.closure_range]
    exact Set.mem_iUnion.mpr ⟨c, hx⟩
  obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.mp h
  exact ⟨i, t, B.strand i t, rfl, by rwa [dist_self]⟩

end UMTC.Embedding.Braid

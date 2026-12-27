module

public import UMTC.Embedding.ArtinEvents
public import UMTC.Embedding.BraidLink

/-!
# Projection of the closed braid in three-space

The projection onto the plane perpendicular to the braid axis is polar.
The angular coordinate detects time modulo the endpoints, and the radius
detects the horizontal position. The third coordinate records the height.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.Artin

open Geometry

/-- Projection along the braid axis. -/
def shadow (p : Point) : ℝ × ℝ := (p 0, p 1)

theorem shadow_torus_iff (a b : Loop) (p q : Plane) :
    shadow (torus a p) = shadow (torus b q) ↔ a = b ∧ p.1 = q.1 := by
  constructor
  · intro h
    have he : torus a (p.1,0) = torus b (q.1,0) := by
      obtain ⟨h₀,h₁⟩ := Prod.mk.inj h
      change ![(torus a p) 0, (torus a p) 1, (0 : ℝ)] =
        ![(torus b q) 0, (torus b q) 1, (0 : ℝ)]
      rw [h₀,h₁]
    have hp : (a, p.1, (0 : ℝ)) = (b, q.1, (0 : ℝ)) := torus_injective he
    exact ⟨(Prod.mk.inj hp).1, (Prod.mk.inj (Prod.mk.inj hp).2).1⟩
  · rintro ⟨rfl,h⟩
    exact congrArg (fun r => shadow (torus a (r, 0))) h

variable {n : ℕ}

/-- Apart from the two descriptions of a common endpoint, the double
points of the projection of the closed braid are the prescribed crossings. -/
theorem shadow_eq_iff (w : List (Crossing n)) (i j : Fin n) (t u : Time) :
    shadow ((realize w).strand3 i t) = shadow ((realize w).strand3 j u) ↔
      (i = j ∧ t = u) ∨
      (Crossing.permutation w i = j ∧ t = 1 ∧ u = 0) ∨
      (Crossing.permutation w j = i ∧ u = 1 ∧ t = 0) ∨
      (t = u ∧ ∃! k, t = eventTime w k ∧
        (i = fromLeft w k ∧ j = fromRight w k ∨ i = fromRight w k ∧ j = fromLeft w k)) := by
  change shadow (torus (wrap t) (word w i t)) = shadow (torus (wrap u) (word w j u)) ↔ _
  rw [shadow_torus_iff, wrap_eq_iff]
  constructor
  · rintro ⟨(rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩), hp⟩
    · by_cases h : i = j
      · exact .inl ⟨h,rfl⟩
      · exact .inr (.inr (.inr ⟨rfl,(word_projection w i j t h).mp hp⟩))
    · rw [word_start, word_finish] at hp
      exact .inr (.inr (.inl ⟨Fin.ext (Nat.cast_injective (R := ℝ) hp.symm),rfl,rfl⟩))
    · rw [word_finish, word_start] at hp
      exact .inr (.inl ⟨Fin.ext (Nat.cast_injective (R := ℝ) hp),rfl,rfl⟩)
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,k,⟨rfl,h⟩,_⟩)
    · exact ⟨.inl rfl,rfl⟩
    · exact ⟨.inr (.inr ⟨rfl,rfl⟩), by rw [word_start, word_finish]⟩
    · exact ⟨.inr (.inl ⟨rfl,rfl⟩), by rw [word_start, word_finish]⟩
    · refine ⟨.inl rfl,?_⟩
      rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact event_projected w k
      · exact (event_projected w k).symm

/-- At a crossing the strand moving outwards in the annular projection
is above the other strand precisely for a positive generator. -/
def crossingSign (w : List (Crossing n)) (k : Fin w.length) : ℤ :=
  if 0 < (realize w).strand3 (fromLeft w k) (eventTime w k) 2 -
    (realize w).strand3 (fromRight w k) (eventTime w k) 2 then 1 else -1

theorem crossingSign_eq (w : List (Crossing n)) (k : Fin w.length) :
    crossingSign w k = if (w.get k).inverse then -1 else 1 := by
  unfold crossingSign
  change (if 0 < height w k then (1 : ℤ) else -1) = _
  rw [height_eq]
  split <;> norm_num

end UMTC.Embedding.Artin

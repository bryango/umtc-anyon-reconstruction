module

public import UMTC.Embedding.BraidLink
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Orientation under inclusion of braids

The cyclic enumeration used to parametrize a closed braid chooses a
starting edge on each component. Including one braid in another can
change that choice. The resulting parametrizations differ by rotations
of the source circles.
-/

@[expose] public section

noncomputable section

namespace UMTC.Blowup

open Function UMTC.Embedding

private theorem slot_rotate {n m : ℕ} (i : Fin n) (j : Fin m) (k : ℕ)
    (hm : n = m) (hj : j.val = (i.val + k) % m) (t : Time) :
    wrap (slot i t) + ((k / (m : ℝ) : ℝ) : Loop) = wrap (slot j t) := by
  subst n
  have hm : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr j.pos).ne'
  let q := (i.val + k) / m
  have h : (j.val : ℝ) + m * (q : ℝ) = i.val + (k : ℝ) := by
    exact_mod_cast (show j.val + m * q = i.val + k by rw [hj]; exact Nat.mod_add_div _ _)
  have hq : ((q : ℝ) : Loop) = 0 :=
    (AddCircle.coe_eq_zero_iff _).mpr ⟨q, by simp⟩
  change (((i.val + t.val) / m : ℝ) : Loop) + _ = (((j.val + t.val) / m : ℝ) : Loop)
  rw [← AddCircle.coe_add, show ((i.val : ℝ) + t.val) / m + k / m =
      ((j.val : ℝ) + t.val) / m + q by field_simp; linarith,
    AddCircle.coe_add, hq, add_zero]

variable {ι κ : Type} [Fintype ι] [Fintype κ] {σ : Equiv.Perm ι} {τ : Equiv.Perm κ}

private theorem circle_edge (B : Braid σ) (c : Cycles.Component σ)
    (i : Fin (minimalPeriod σ c.out)) (t : Time) :
    B.closure.circle c (wrap (slot i t)) = B.strand3 (σ^[i.val] c.out) t :=
  B.closure_edge c i t

/-- On a component consisting of one edge, the local and global time agree. -/
theorem circle_fixed (B : Braid σ) (i : ι) (hi : σ i = i) (t : Time) :
    B.closure.circle (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i) (wrap t) =
      B.strand3 i t := by
  let c : Cycles.Component σ := Quotient.mk _ i
  have h : σ.SameCycle i c.out := Quotient.exact (Quotient.out_eq c).symm
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow, iterate_fixed hi] at hk
  have hc : minimalPeriod σ c.out = 1 := by
    rw [← hk, minimalPeriod_eq_one_iff_isFixedPt]
    exact hi
  let j : Fin (minimalPeriod σ c.out) := ⟨0, Cycles.positive σ c⟩
  have ht : slot j t = t := by
    apply Subtype.ext
    change ((0 : ℕ) + (t.val : ℝ)) / ↑(minimalPeriod σ c.out) = t.val
    simp [hc]
  have he := circle_edge B c j t
  rw [ht] at he
  exact he.trans (congrArg (fun x => B.strand3 x t) hk.symm)

/-- Including oriented strands preserves their closed components up to
rotation of the parameter on the circle. -/
theorem circle_rotation (B : Braid σ) (B' : Braid τ) (f : ι → κ)
    (hf : Injective f) (hs : Semiconj f σ τ)
    (hB : ∀ i t, B'.strand3 (f i) t = B.strand3 i t)
    (c : Cycles.Component σ) (d : Cycles.Component τ)
    (hd : Quotient.mk (Equiv.Perm.SameCycle.setoid τ) (f c.out) = d) :
    ∃ a : Loop, ∀ θ, B'.closure.circle d (θ + a) = B.closure.circle c θ := by
  have h : τ.SameCycle d.out (f c.out) := Quotient.exact ((Quotient.out_eq d).trans hd.symm)
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  rw [Equiv.Perm.coe_pow] at hk
  have hm : minimalPeriod σ c.out = minimalPeriod τ d.out := by
    have hp : d.out ∈ periodicPts τ :=
      minimalPeriod_pos_iff_mem_periodicPts.mp (Cycles.positive τ d)
    rw [← minimalPeriod_apply_iterate hp k, hk, minimalPeriod_eq_minimalPeriod_iff]
    intro l
    change σ^[l] c.out = c.out ↔ τ^[l] (f c.out) = f c.out
    rw [← hs.iterate_right l c.out, hf.eq_iff]
  refine ⟨((k / (minimalPeriod τ d.out : ℝ) : ℝ) : Loop), fun θ => ?_⟩
  obtain ⟨i, t, rfl⟩ := (cycleIndex σ).param_surjective c θ
  let j : Fin (minimalPeriod τ d.out) :=
    ⟨(i.val + k) % minimalPeriod τ d.out, Nat.mod_lt _ (Cycles.positive τ d)⟩
  have hj : τ^[j.val] d.out = f (σ^[i.val] c.out) := by
    change τ^[(i.val + k) % minimalPeriod τ d.out] d.out = _
    rw [iterate_mod_minimalPeriod_eq, iterate_add_apply, hk, hs.iterate_right]
  rw [slot_rotate i j k hm rfl t, circle_edge B' d j, hj, hB]
  exact (circle_edge B c i t).symm

end UMTC.Blowup

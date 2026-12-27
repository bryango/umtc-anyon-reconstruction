module

public import UMTC.Embedding.ArtinPush
public import UMTC.Embedding.ArtinRadial
import Mathlib.Tactic.Ring

/-!
# Overcrossings between a closed braid and its radial parallel

Each letter contributes exactly one overcrossing of an original strand
with a shifted strand. Its sign is computed by differentiating the two
projected paths in local time at the shifted crossing.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.Artin

variable {n : ℕ} (δ : Offset) (w : List (Crossing n))

/-- The original strand is directly above the parallel copy. -/
def Raised (i j : Fin n) (t u : Time) : Prop :=
  let x := (realize w).strand3 i t
  let y := ((realize w).radial δ.val).strand3 j u
  shadow x = shadow y ∧ y 2 < x 2

theorem raised_iff (i j : Fin n) (t u : Time) :
    Raised δ w i j t u ↔ t = u ∧
      ∃! k, t = passTime δ w k ∧ i = above w k ∧ j = below w k := by
  simp only [Raised, Braid.strand3, shadow_torus_iff, Braid.radial_strand, wrap_eq_iff]
  change ((t = u ∨ t = 0 ∧ u = 1 ∨ t = 1 ∧ u = 0) ∧
    (word w i t).1 = (word w j u).1 + δ.val) ∧ (word w j u).2 < (word w i t).2 ↔ _
  rw [← word_offset]
  constructor
  · rintro ⟨⟨(rfl|⟨rfl,rfl⟩|⟨rfl,rfl⟩),h⟩,hp⟩
    · exact ⟨rfl,h,hp⟩
    · simp [base] at hp
    · simp [base] at hp
  · rintro ⟨rfl,h,hp⟩
    exact ⟨⟨.inl rfl,h⟩,hp⟩

/-- The set of projected overcrossings of the original braid with its parallel copy. -/
abbrev Pass := {p : Fin n × Fin n × Time × Time // Raised δ w p.1 p.2.1 p.2.2.1 p.2.2.2}

def passAt (k : Fin w.length) : Pass δ w :=
  ⟨(above w k, below w k, passTime δ w k, passTime δ w k),
    (raised_iff δ w _ _ _ _).mpr ⟨rfl,(word_offset δ w _ _ _).mp
      (passTime_crossing δ w k)⟩⟩

def passEquiv : Fin w.length ≃ Pass δ w :=
  Equiv.ofBijective (passAt δ w) (by
    constructor
    · intro i j h
      exact (passTime_strictMono δ w).injective (congrArg (fun p : Pass δ w => p.val.2.2.1) h)
    · rintro ⟨⟨i,j,t,u⟩,h⟩
      obtain ⟨rfl,k,⟨rfl,rfl,rfl⟩,_⟩ := (raised_iff δ w i j t u).mp h
      exact ⟨k,rfl⟩)

instance : Fintype (Pass δ w) := Fintype.ofEquiv _ (passEquiv δ w)

def upperSpeed (k : Fin w.length) : ℝ := if (w.get k).inverse then -1 else 1

/-- A projected branch with radial speed u, parametrized from the double point. -/
def passBranch (k : Fin w.length) (u s : ℝ) : Plane :=
  polar ((w.get k).left + (1 + δ.val)/2 + u * s) ((passTime δ w k).val + speed w k * s)

private theorem pass_affine (k : Fin w.length) (s : Time) :
    (window w k s).val =
      (passTime δ w k).val + speed w k * (s.val - (offsetTime δ (w.get k)).val) := by
  rw [passTime, window_affine, window_affine]
  ring

theorem pass_upper (k : Fin w.length) (s : Time) :
    shadow ((realize w).strand3 (above w k) (window w k s)) =
      passBranch δ w k (upperSpeed w k) (s.val - (offsetTime δ (w.get k)).val) := by
  change shadow (torus (wrap _) (word w _ _)) = _
  rw [shadow_polar, above, word_window, pass_affine δ, passBranch]
  refine congrArg (fun r => polar r _) ?_
  simp only [high, upperSpeed, offsetTime]
  split
  · rw [cross_right]; ring
  · rw [cross_left]; ring

theorem pass_lower (k : Fin w.length) (s : Time) :
    shadow (((realize w).radial δ.val).strand3 (below w k) (window w k s)) =
      passBranch δ w k (-upperSpeed w k) (s.val - (offsetTime δ (w.get k)).val) := by
  rw [Braid.radial_shadow]
  change polar ((word w _ _).1 + δ.val) _ = _
  rw [below, word_window, pass_affine δ, passBranch]
  refine congrArg (fun r => polar r _) ?_
  simp only [low, upperSpeed, offsetTime]
  split
  · rw [cross_left]; ring
  · rw [cross_right]; ring

theorem pass_deriv (k : Fin w.length) (u : ℝ) :
    deriv (passBranch δ w k u) 0 =
      velocity ((w.get k).left + (1 + δ.val)/2) (passTime δ w k).val u (speed w k) :=
  (polar_deriv _ _ _ _).deriv

def passArea (k : Fin w.length) : ℝ :=
  area (deriv (passBranch δ w k (upperSpeed w k)) 0)
    (deriv (passBranch δ w k (-upperSpeed w k)) 0)

theorem passArea_sign (k : Fin w.length) :
    0 < (crossingSign w k : ℝ) * passArea δ w k := by
  have hp : 0 < 2 * Real.pi * Real.exp ((w.get k).left + (1 + δ.val)/2) ^ 2 :=
    mul_pos (mul_pos zero_lt_two Real.pi_pos) (pow_pos (Real.exp_pos _) _)
  have hv := speed_pos w k
  simp only [passArea, pass_deriv, area_velocity, upperSpeed, crossingSign_eq]
  split
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, mul_one, neg_neg, ← mul_neg, neg_sub]
    exact mul_pos hp (by linarith)
  · simp only [Int.cast_one, one_mul, mul_neg, mul_one, sub_neg_eq_add]
    exact mul_pos hp (add_pos hv hv)

/-- Standard determinant convention, with the upper branch first. -/
def passSign (p : Pass δ w) : ℤ :=
  if 0 < passArea δ w ((passEquiv δ w).symm p) then 1 else -1

theorem passSign_eq (k : Fin w.length) :
    passSign δ w (passEquiv δ w k) = crossingSign w k := by
  rw [passSign, Equiv.symm_apply_apply]
  have h := passArea_sign δ w k
  rw [crossingSign_eq] at h ⊢
  cases e : (w.get k).inverse <;> rw [e] at h <;> simp at h ⊢ <;> linarith

end UMTC.Embedding.Artin

module

public import UMTC.Embedding.ArtinShadow
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Orientation of the crossings in the Cartesian projection

Each letter has two projected arcs with opposite radial speeds and the
same positive angular speed. In the standard orientation of three-space
the crossing sign is the sign of the planar determinant with the
overpassing velocity first. An outward radial push is transverse to
every smooth piece with increasing angle.
-/

@[expose] public section

noncomputable section

namespace UMTC.Embedding.Artin

open Real

/-- Cartesian projection in logarithmic polar coordinates, with angle in turns. -/
def polar (r t : ℝ) : Plane := (exp r * cos (2 * π * t), exp r * sin (2 * π * t))

theorem shadow_polar (p : Plane) (t : Time) :
    shadow (torus (wrap t) p) = polar p.1 t.val := by
  simp only [shadow, torus, polar, loopHomeomorphCircle_wrap, Circle.coe_exp,
    Complex.smul_re, Complex.smul_im, smul_eq_mul,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  rfl

/-- Velocity at log radius r and turn t for radial and angular speeds u and v. -/
def velocity (r t u v : ℝ) : Plane :=
  (exp r * (u * cos (2 * π * t) - 2 * π * v * sin (2 * π * t)),
   exp r * (u * sin (2 * π * t) + 2 * π * v * cos (2 * π * t)))

theorem polar_deriv (r t u v : ℝ) :
    HasDerivAt (fun s => polar (r + u * s) (t + v * s)) (velocity r t u v) 0 := by
  have hr := (((hasDerivAt_id' (0 : ℝ)).const_mul u).const_add r).exp
  have ht := (((hasDerivAt_id' (0 : ℝ)).const_mul v).const_add t).const_mul (2 * π)
  convert (hr.mul ht.cos).prodMk (hr.mul ht.sin) using 1
  · rfl
  · apply Prod.ext <;> simp [velocity] <;> ring

def area (p q : Plane) : ℝ := p.1 * q.2 - p.2 * q.1

theorem area_velocity (r t u v u' v' : ℝ) :
    area (velocity r t u v) (velocity r t u' v') =
      2 * π * exp r ^ 2 * (u * v' - v * u') := by
  unfold area velocity
  calc
    _ = 2 * π * exp r ^ 2 * (u * v' - v * u') *
      (sin (2 * π * t) ^ 2 + cos (2 * π * t) ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

/-- The page direction of increasing log radius is a transverse vector
in the projection plane, for every radial speed of the strand. -/
theorem radial_transverse (r t u v : ℝ) (hv : 0 < v) :
    0 < area (velocity r t 1 0) (velocity r t u v) := by
  rw [area_velocity, one_mul, zero_mul, sub_zero]
  exact mul_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) (pow_pos (exp_pos r) _)) hv

variable {n : ℕ}

def speed (w : List (Crossing n)) (k : Fin w.length) : ℝ :=
  (window w k 1).val - (window w k 0).val

theorem speed_pos (w : List (Crossing n)) (k : Fin w.length) : 0 < speed w k :=
  sub_pos.mpr (window_strictMono w k (show (0 : Time) < 1 by exact zero_lt_one))

theorem window_affine (w : List (Crossing n)) (k : Fin w.length) (s : Time) :
    (window w k s).val = (eventTime w k).val + speed w k * (s.val - 1/2) := by
  unfold eventTime speed
  induction w with
  | nil => exact Fin.elim0 k
  | cons g w ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [window_zero, first_val, midpoint]
      change s.val / 2 = 1 / 2 / 2 + (1 / 2 - 0 / 2) * (s.val - 1 / 2)
      ring
    · simp only [window_succ, last_val]
      rw [ih j]
      ring

/-- Smooth extension in local time about the crossing, with the crossing at zero. -/
def branch (w : List (Crossing n)) (k : Fin w.length) (u s : ℝ) : Plane :=
  polar ((w.get k).left + 1/2 + u * s) ((eventTime w k).val + speed w k * s)

theorem branch_left (w : List (Crossing n)) (k : Fin w.length) (s : Time) :
    shadow ((realize w).strand3 (fromLeft w k) (window w k s)) =
      branch w k 1 (s.val - 1/2) := by
  change shadow (torus (wrap _) (word w _ _)) = _
  rw [shadow_polar, fromLeft, word_window, cross_left, window_affine, branch]
  exact congrArg (fun r => polar r _) (by ring)

theorem branch_right (w : List (Crossing n)) (k : Fin w.length) (s : Time) :
    shadow ((realize w).strand3 (fromRight w k) (window w k s)) =
      branch w k (-1) (s.val - 1/2) := by
  change shadow (torus (wrap _) (word w _ _)) = _
  rw [shadow_polar, fromRight, word_window, cross_right, window_affine, branch]
  exact congrArg (fun r => polar r _) (by ring)

theorem branch_deriv (w : List (Crossing n)) (k : Fin w.length) (u : ℝ) :
    deriv (branch w k u) 0 =
      velocity ((w.get k).left + 1/2) (eventTime w k).val u (speed w k) :=
  (polar_deriv _ _ _ _).deriv

/-- Cartesian determinant of the projected tangents in over, under order. -/
def orientedArea (w : List (Crossing n)) (k : Fin w.length) : ℝ :=
  if 0 < height w k then area (deriv (branch w k 1) 0) (deriv (branch w k (-1)) 0)
  else area (deriv (branch w k (-1)) 0) (deriv (branch w k 1) 0)

theorem orientedArea_sign (w : List (Crossing n)) (k : Fin w.length) :
    0 < (crossingSign w k : ℝ) * orientedArea w k := by
  have hp : 0 < 2 * π * exp ((w.get k).left + 1/2) ^ 2 :=
    mul_pos (mul_pos zero_lt_two Real.pi_pos) (pow_pos (exp_pos _) _)
  have hv := speed_pos w k
  change 0 < (((if 0 < height w k then 1 else -1) : ℤ) : ℝ) * _
  simp only [orientedArea, branch_deriv, area_velocity]
  split
  · simp only [Int.cast_one, one_mul, mul_neg, mul_one, sub_neg_eq_add]
    exact mul_pos hp (add_pos hv hv)
  · simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, mul_one, ← mul_neg, neg_sub]
    exact mul_pos hp (by linarith)

end UMTC.Embedding.Artin

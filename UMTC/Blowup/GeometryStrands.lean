module

public import UMTC.Embedding.Artin
public import UMTC.Compiler.Word
import UMTC.Embedding.ArtinOffset
import Mathlib.Tactic.Linarith

/-!
# The geometry of a straight strand added on the right

In the solid torus coordinates the new strand has constant log-radius
`n` and height zero. The old strands retain their parametrizations.
Their log-radii are at most `n - 1` and their heights are bounded by
one half. Thus a Euclidean sphere of radius `3 exp(n) / 4` separates
the new circle from the old braid closure.
-/

@[expose] public section

noncomputable section

namespace UMTC.Blowup

open UMTC.Compiler UMTC.Embedding UMTC.Embedding.Artin UMTC.Geometry

variable {n : ℕ}

private theorem swap_castSucc (g : Crossing n) (i : Fin n) :
    (Word.extend g).swap i.castSucc = (g.swap i).castSucc :=
  Word.perm_snoc_castSucc (.mk [g]) i

private theorem swap_last (g : Crossing n) :
    (Word.extend g).swap (Fin.last n) = Fin.last n :=
  Word.perm_snoc_last (.mk [g])

theorem word_castSucc (w : List (Crossing n)) (i : Fin n) (t : Time) :
    word (w.map Word.extend) i.castSucc t = word w i t := by
  induction w generalizing i t with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons]
    rcases first_or_last t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [word_first, word_first, cross, swap_castSucc]
      rfl
    · rw [word_last, word_last, swap_castSucc, ih]

theorem word_last_fixed (w : List (Crossing n)) (t : Time) :
    word (w.map Word.extend) (Fin.last n) t = ((n : ℝ), 0) := by
  induction w generalizing t with
  | nil => rfl
  | cons g w ih =>
    rw [List.map_cons]
    rcases first_or_last t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [word_first, cross, swap_last]
      simp
    · rw [word_last, swap_last, ih]

theorem strand3_castSucc (w : List (Crossing n)) (i : Fin n) (t : Time) :
    (realize (w.map Word.extend)).strand3 i.castSucc t = (realize w).strand3 i t :=
  congrArg (torus (wrap t)) (word_castSucc w i t)

/-- The new circle in the horizontal plane, with the positive angular orientation. -/
def roundCircle (n : ℕ) (θ : Loop) : Point := torus θ ((n : ℝ), 0)

theorem strand3_last (w : List (Crossing n)) (t : Time) :
    (realize (w.map Word.extend)).strand3 (Fin.last n) t = roundCircle n (wrap t) :=
  congrArg (torus (wrap t)) (word_last_fixed w t)

theorem roundCircle_wrap (n : ℕ) (t : Time) :
    roundCircle n (wrap t) =
      ![Real.exp n * Real.cos (2 * Real.pi * t.val),
        Real.exp n * Real.sin (2 * Real.pi * t.val), 0] := by
  simp [roundCircle, torus, loopHomeomorphCircle_wrap, Circle.coe_exp, Complex.exp_re,
    Complex.exp_im]

private theorem cross_logRadius (g : Crossing n) (i : Fin n) (t : Time) :
    (cross g i t).1 + 1 ≤ n := by
  have hi := position_bound i
  have hj := position_bound (g.swap i)
  unfold cross
  dsimp
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr t.property.2),
    mul_nonneg (sub_nonneg.mpr hj) t.property.1]

private theorem cross_height (g : Crossing n) (i : Fin n) (t : Time) :
    |(cross g i t).2| ≤ 1 / 2 := by
  have h : |min t.val (1 - t.val)| ≤ 1 / 2 := by
    have ht := t.property
    rw [abs_of_nonneg (le_min ht.1 (sub_nonneg.mpr ht.2))]
    rw [min_le_iff]
    rcases le_total t.val (1 / 2) with h|h
    · exact .inl h
    · exact .inr (by linarith)
  by_cases hh : i = high g
  · rw [hh, cross_high]
    exact h
  by_cases hl : i = low g
  · rw [hl, cross_low, abs_neg]
    exact h
  have hi : i ≠ left g ∧ i ≠ right g := by
    cases hg : g.inverse <;> simp [hg, high, low] at hh hl <;> exact ⟨by assumption, by assumption⟩
  rw [cross_fixed g i t hi.1 hi.2]
  norm_num [base]

theorem word_bounds (w : List (Crossing n)) (i : Fin n) (t : Time) :
    (word w i t).1 + 1 ≤ n ∧ |(word w i t).2| ≤ 1 / 2 := by
  induction w generalizing i t with
  | nil =>
    constructor
    · exact position_bound i
    · norm_num [word, base]
  | cons g w ih =>
    rcases first_or_last t with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · rw [word_first]
      exact ⟨cross_logRadius g i s, cross_height g i s⟩
    · rw [word_last]
      exact ih _ _

/-- Squared Euclidean distance from the origin in the three-space chart. -/
def radiusSq (x : Point) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

theorem radiusSq_torus (θ : Loop) (p : Plane) :
    radiusSq (torus θ p) = Real.exp p.1 ^ 2 + p.2 ^ 2 := by
  let z := Real.exp p.1 • (loopHomeomorphCircle θ : ℂ)
  change z.re ^ 2 + z.im ^ 2 + p.2 ^ 2 = _
  rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
  simp [z]

theorem radiusSq_roundCircle (n : ℕ) (θ : Loop) :
    radiusSq (roundCircle n θ) = Real.exp n ^ 2 := by
  simp [roundCircle, radiusSq_torus]

theorem strand3_inside (w : List (Crossing n)) (i : Fin n) (t : Time) :
    radiusSq ((realize w).strand3 i t) < (3 * Real.exp n / 4) ^ 2 := by
  change radiusSq (torus (wrap t) (word w i t)) < _
  rw [radiusSq_torus]
  obtain ⟨hr, hz⟩ := word_bounds w i t
  have h : 2 * Real.exp (word w i t).1 ≤ Real.exp n := by
    calc
      _ ≤ Real.exp 1 * Real.exp (word w i t).1 :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le
      _ = Real.exp ((word w i t).1 + 1) := by rw [add_comm, Real.exp_add]
      _ ≤ Real.exp n := Real.exp_le_exp.mpr hr
  have h₁ := pow_le_pow_left₀ (by positivity) h 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at h₂
  nlinarith [Real.one_le_exp (Nat.cast_nonneg n)]

end UMTC.Blowup

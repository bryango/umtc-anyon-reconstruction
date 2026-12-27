module

public import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith

/-!
# Equal subintervals for the edges of a cycle

The local parameter of the i-th edge runs from zero to one.
Its image in the full time interval has length one over the number of edges.
Only consecutive subintervals meet, at the common endpoint.
-/

@[expose] public section

noncomputable section

open scoped unitInterval

namespace UMTC.Embedding

variable {n : ℕ}

theorem position_bound (i : Fin n) : (i.val : ℝ) + 1 ≤ n := by
  exact_mod_cast Nat.succ_le_of_lt i.isLt

private theorem size_positive (i : Fin n) : (0 : ℝ) < n := by
  exact_mod_cast i.pos

/-- Time on the whole cycle as a function of time on a single edge. -/
def slot (i : Fin n) (t : I) : I :=
  ⟨((i.val : ℝ) + t.val) / n, unitInterval.div_mem
    (add_nonneg (Nat.cast_nonneg _) t.property.1) (Nat.cast_nonneg _)
    ((add_le_add_right t.property.2 _).trans (position_bound i))⟩

theorem slot_continuous (i : Fin n) : Continuous (slot i) := by
  unfold slot
  simp only [div_eq_mul_inv]
  exact ((continuous_const.add continuous_subtypeVal).mul continuous_const).subtype_mk _

theorem slot_eq_zero (i : Fin n) (t : I) :
    slot i t = 0 ↔ i.val = 0 ∧ t = 0 := by
  rw [Subtype.ext_iff]
  change ((i.val : ℝ) + t.val) / n = 0 ↔ _
  rw [div_eq_iff (size_positive i).ne', zero_mul]
  constructor
  · intro h
    have hi : (i.val : ℝ) = 0 := by linarith [Nat.cast_nonneg (α := ℝ) i.val, t.property.1]
    exact ⟨by exact_mod_cast hi, Subtype.ext (by change t.val = 0; linarith)⟩
  · rintro ⟨hi, rfl⟩
    simp [hi]

theorem slot_eq_one (i : Fin n) (t : I) :
    slot i t = 1 ↔ i.val + 1 = n ∧ t = 1 := by
  rw [Subtype.ext_iff]
  change ((i.val : ℝ) + t.val) / n = 1 ↔ _
  rw [div_eq_iff (size_positive i).ne', one_mul]
  constructor
  · intro h
    have hi : (i.val : ℝ) + 1 = n := by linarith [position_bound i, t.property.2]
    exact ⟨by exact_mod_cast hi, Subtype.ext (by change t.val = 1; linarith)⟩
  · rintro ⟨hi, rfl⟩
    change (i.val : ℝ) + 1 = n
    exact_mod_cast hi

theorem slot_surjective (hn : 0 < n) :
    ∀ u : I, ∃ (i : Fin n) (t : I), slot i t = u := by
  intro u
  rcases u.property.2.eq_or_lt with h | h
  · refine ⟨⟨n - 1, by omega⟩, 1, ?_⟩
    rw [show u = 1 from Subtype.ext h, slot_eq_one]
    exact ⟨Nat.sub_add_cancel hn, rfl⟩
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    let x := u.val * n
    have hx : 0 ≤ x := mul_nonneg u.property.1 hn'.le
    have hx' : x < n := mul_lt_of_lt_one_left hn' h
    refine ⟨⟨⌊x⌋₊, (Nat.floor_lt hx).mpr hx'⟩,
      ⟨x - ⌊x⌋₊, sub_nonneg.mpr (Nat.floor_le hx), by linarith [Nat.lt_floor_add_one x]⟩, ?_⟩
    apply Subtype.ext
    change ((⌊x⌋₊ : ℝ) + (x - ⌊x⌋₊)) / n = u.val
    rw [add_sub_cancel, div_eq_iff hn'.ne']

/-- Gluing the copies of the unit interval along their common endpoints. -/
theorem slot_isQuotientMap (hn : 0 < n) :
    Topology.IsQuotientMap (fun p : Fin n × I => slot p.1 p.2) := by
  refine .of_surjective_continuous ?_ (continuous_prod_of_discrete_left.mpr slot_continuous)
  intro u
  obtain ⟨i, t, h⟩ := slot_surjective hn u
  exact ⟨(i, t), h⟩

private theorem adjacent {i j : Fin n} {t u : I} (h : i.val < j.val)
    (he : (i.val : ℝ) + t.val = j.val + u.val) :
    i.val + 1 = j.val ∧ t = 1 ∧ u = 0 := by
  have hle : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
  have hpos : (i.val : ℝ) + 1 = j.val := by linarith [t.property.2, u.property.1]
  refine ⟨by exact_mod_cast hpos, Subtype.ext ?_, Subtype.ext ?_⟩
  · change t.val = 1
    linarith [t.property.2, u.property.1]
  · change u.val = 0
    linarith [t.property.2, u.property.1]

theorem slot_eq_iff (i j : Fin n) (t u : I) :
    slot i t = slot j u ↔ (i = j ∧ t = u) ∨
      (i.val + 1 = j.val ∧ t = 1 ∧ u = 0) ∨
      (j.val + 1 = i.val ∧ u = 1 ∧ t = 0) := by
  rw [Subtype.ext_iff]
  change ((i.val : ℝ) + t.val) / n = (j.val + u.val) / n ↔ _
  rw [div_left_inj₀ (size_positive i).ne']
  constructor
  · intro h
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact Or.inr (Or.inl (adjacent hij h))
    · exact Or.inl ⟨Fin.ext hij, Subtype.ext (add_left_cancel (by rwa [hij] at h))⟩
    · exact Or.inr (Or.inr (adjacent hij h.symm))
  · rintro (⟨rfl, rfl⟩ | ⟨h, rfl, rfl⟩ | ⟨h, rfl, rfl⟩)
    · rfl
    · simp [← h]
    · simp [← h]

end UMTC.Embedding

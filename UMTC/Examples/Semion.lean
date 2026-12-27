module

public import UMTC.Presentation.Category
public import UMTC.Surgery.Lens
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.BigOperators

/-!
# The semion

The nontrivial object squares to the tensor unit and has twist `i`.
Its self-braiding gives the same phase,
while the associator of three nontrivial objects is `-1`.
-/

@[expose] public section

noncomputable section

namespace UMTC.Examples
namespace Semion

open scoped Classical

/-- A trivalent vertex is determined by its two inputs. -/
abbrev Vertex := Bool × Bool

def spin (a : Bool) : ℂ := if a then Complex.I else 1

def phase (a b c : Bool) : ℂ := if a && b && c then -1 else 1

abbrev data : Data where
  Label := Bool
  Index := Vertex
  labels := inferInstance
  indices := inferInstance
  nonempty := inferInstance
  unit := false
  channel i := (i.1, i.2, i.1 ^^ i.2)
  dim _ := 1
  dim_pos _ := one_pos
  total := Real.sqrt 2
  total_pos := Real.sqrt_pos.2 (by norm_num)
  total_sq := by rw [Fintype.sum_bool, Real.sq_sqrt (by norm_num)]; norm_num
  twist := spin
  R a b _ _ _ := spin (a && b)
  F a b c _ _ _ _ _ := phase a b c

def duality : data.Duality where
  dual := id
  left a := (false, a)
  right a := (a, false)
  cup a := (a, a)

private theorem mult_sum (C : Data) (t : Channel C.Label) :
    C.mult t = ∑ i : C.Index, if C.channel i = t then 1 else 0 := by
  rw [Data.mult, Fintype.card_subtype, Finset.sum_boole, Nat.cast_id]

theorem multiplicity (a b c : Bool) :
    data.mult (a, b, c) = if (a ^^ b) = c then 1 else 0 := by
  rw [mult_sum, Fintype.sum_eq_single (a, b)]
  · simp [data]
  · rintro ⟨x, y⟩ h
    split
    · rename_i he
      change (x, y, x ^^ y) = (a, b, c) at he
      simp only [Prod.mk.injEq] at he
      exact (h (Prod.ext he.1 he.2.1)).elim
    · rfl

private theorem coeff_sum {X I : Type} [Fintype X] (t : X → I → I → ℂ) (a b : I) :
    (∑ x, t x) a b = ∑ x, t x a b := by
  simp only [Finset.sum_apply]

private theorem r_sum (C : Data) (i j : C.Index) :
    C.r i j = ∑ x : Fin 3 → C.Label,
      C.tensors id (.braid (x 0) (x 1) (x 2)) ![i] ![j] := by
  exact coeff_sum (I := Fin 1 → C.Index) (fun x : Fin 3 → C.Label =>
    C.tensors id (.braid (x 0) (x 1) (x 2))) ![i] ![j]

private theorem f_sum (C : Data) (i j k l : C.Index) :
    C.f i j k l = ∑ x : Fin 6 → C.Label,
      C.tensors id (.assoc (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) ![i, j] ![k, l] := by
  exact coeff_sum (I := Fin 2 → C.Index) (fun x : Fin 6 → C.Label =>
    C.tensors id (.assoc (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))) ![i, j] ![k, l]

/-- Braiding exchanges the two inputs. Only the pair of semions acquires a phase. -/
theorem r_entry (i j : Vertex) :
    data.r i j = if j = i.swap then spin (i.1 && i.2) else 0 := by
  rw [r_sum]
  let x : Fin 3 → Bool := ![i.1, i.2, i.1 ^^ i.2]
  rw [Fintype.sum_eq_single x]
  · obtain ⟨a, b⟩ := i
    obtain ⟨c, d⟩ := j
    simp [Data.tensors, x, Data.raw, Block.positive, Block.negative, Channel.map,
      Block.sig, Block.arity, data, Prod.swap]
    by_cases h : c = b ∧ d = a
    · obtain ⟨rfl, rfl⟩ := h
      simp [Bool.xor_comm]
    · simp [h]
      grind
  · intro y hy
    unfold Data.tensors
    split
    · rename_i h
      apply (hy ?_).elim
      have e := h.1 ⟨0, by simp [Block.sig, Block.arity]⟩
      change (i.1, i.2, i.1 ^^ i.2) = (y 0, y 1, y 2) at e
      funext k
      fin_cases k
      · exact (congrArg Prod.fst e).symm
      · exact (congrArg (·.2.1) e).symm
      · exact (congrArg (·.2.2) e).symm
    · rfl

/-- For a composable pair of vertices, the two target vertices are forced by fusion.
This collapses the sums over intermediate paths in the coherence equations. -/
theorem f_entry (i j k l : Vertex) :
    data.f i j k l = if (i.1 ^^ i.2) = j.1 then
      if k = (i.2, j.2) then
        if l = (i.1, i.2 ^^ j.2) then phase i.1 i.2 j.2 else 0
      else 0
    else 0 := by
  rw [f_sum]
  let x : Fin 6 → Bool :=
    ![i.1, i.2, j.2, j.1 ^^ j.2, i.1 ^^ i.2, i.2 ^^ j.2]
  rw [Fintype.sum_eq_single x]
  · obtain ⟨a, b⟩ := i
    obtain ⟨c, d⟩ := j
    obtain ⟨e, f⟩ := k
    obtain ⟨g, h⟩ := l
    simp [Data.tensors, x, Data.raw, Block.positive, Block.negative, Channel.map,
      Block.sig, Block.arity, data, Fin.forall_fin_two]
    have hxor := Bool.xor_assoc a b d
    split_ifs <;> grind
  · intro y hy
    unfold Data.tensors
    split
    · rename_i h
      apply (hy ?_).elim
      have e := h.1 ⟨0, by simp [Block.sig, Block.arity]⟩
      have e' := h.1 ⟨1, by simp [Block.sig, Block.arity]⟩
      have k' := h.2 ⟨0, by simp [Block.sig, Block.arity]⟩
      change (i.1, i.2, i.1 ^^ i.2) = (y 0, y 1, y 4) at e
      change (j.1, j.2, j.1 ^^ j.2) = (y 4, y 2, y 3) at e'
      change (k.1, k.2, k.1 ^^ k.2) = (y 1, y 2, y 5) at k'
      funext r
      fin_cases r
      · exact (congrArg Prod.fst e).symm
      · exact (congrArg (·.2.1) e).symm
      · exact (congrArg (·.2.1) e').symm
      · exact (congrArg (·.2.2) e').symm
      · exact (congrArg (·.2.2) e).symm
      · simp only [Prod.mk.injEq] at e e' k'
        change y 5 = (i.2 ^^ j.2)
        rw [e.2.1, e'.2.1, ← k'.1, ← k'.2.1, k'.2.2]
    · rfl

private theorem f_col (i j k l : Vertex) :
    data.f i j k l = if (k.1 ^^ k.2) = l.2 then
      if i = (l.1, k.1) then
        if j = (l.1 ^^ k.1, k.2) then phase l.1 k.1 k.2 else 0
      else 0
    else 0 := by
  rw [f_entry]
  obtain ⟨a, b⟩ := i
  obtain ⟨c, d⟩ := j
  obtain ⟨e, f⟩ := k
  obtain ⟨g, h⟩ := l
  simp only [Prod.mk.injEq]
  split_ifs <;> grind

private theorem sum_f (i j : Vertex) (g : Vertex → Vertex → ℂ) :
    (∑ p : Vertex, ∑ q : Vertex, data.f i j p q * g p q) =
    if (i.1 ^^ i.2) = j.1 then
      phase i.1 i.2 j.2 * g (i.2, j.2) (i.1, i.2 ^^ j.2)
    else 0 := by
  by_cases h : (i.1 ^^ i.2) = j.1
  · rw [Fintype.sum_eq_single (i.2, j.2)]
    · simp [f_entry, h, ite_mul]
    · intro p hp
      simp [f_entry, hp]
  · simp [f_entry, h]

private theorem sum_col (i j : Vertex) (g : Vertex → Vertex → ℂ) :
    (∑ p : Vertex, ∑ q : Vertex, data.f p q i j * g p q) =
    if (i.1 ^^ i.2) = j.2 then
      phase j.1 i.1 i.2 * g (j.1, i.1) (j.1 ^^ i.1, i.2)
    else 0 := by
  by_cases h : (i.1 ^^ i.2) = j.2
  · rw [Fintype.sum_eq_single (j.1, i.1)]
    · simp [f_col, h, ite_mul]
    · intro p hp
      simp [f_col, hp]
  · simp [f_col, h]

private theorem phase_unit (a b c : Bool) : phase a b c * star (phase a b c) = 1 := by
  unfold phase
  split <;> simp

private theorem spin_unit (a : Bool) : spin a * star (spin a) = 1 := by
  cases a <;> simp [spin, Complex.star_def]

private theorem r_symm (i j : Vertex) : data.r i j = data.r j i := by
  obtain ⟨a, b⟩ := i
  obtain ⟨c, d⟩ := j
  simp only [r_entry, Prod.swap, Prod.mk.injEq]
  have h := Bool.and_comm a b
  split_ifs <;> grind

private theorem braid_rows (i j : Vertex) :
    (∑ p : Vertex, data.r i p * star (data.r j p)) = Tensor.delta i j := by
  rw [Fintype.sum_eq_single i.swap]
  · by_cases he : i = j
    · subst j
      simpa [r_entry, Tensor.delta] using spin_unit (i.1 && i.2)
    · simp [r_entry, Tensor.delta, he]
  · intro p hp
    simp [r_entry, hp]

theorem moves : data.UnitaryMoves where
  braid := by
    refine ⟨braid_rows, ?_⟩
    intro i j
    exact (Finset.sum_congr rfl fun p _ =>
      congrArg₂ (· * ·) (r_symm p i) (congrArg star (r_symm p j))).trans (braid_rows i j)
  assoc_rows := by
    rintro ⟨a, b⟩ ⟨c, d⟩ k l
    rw [sum_f _ _ (fun p q => star (data.f k l p q))]
    have htree : data.leftTree (a, b) (c, d) ↔ (a ^^ b) = c := Iff.rfl
    simp only [htree]
    by_cases hc : (a ^^ b) = c
    · subst c
      rw [ite_eq_left rfl, ite_eq_left rfl, f_col]
      simp only [Tensor.delta, ↓reduceIte]
      have h := phase_unit a b d
      split_ifs <;> grind
    · simp [hc]
  assoc_cols := by
    rintro ⟨a, b⟩ ⟨c, d⟩ k l
    rw [sum_col _ _ (fun p q => star (data.f p q k l))]
    have htree : data.rightTree (a, b) (c, d) ↔ (a ^^ b) = d := Iff.rfl
    simp only [htree]
    by_cases hd : (a ^^ b) = d
    · subst d
      rw [ite_eq_left rfl, ite_eq_left rfl, f_entry]
      simp only [Tensor.delta, ↓reduceIte]
      have h := phase_unit c a b
      split_ifs <;> grind
    · simp [hd]

private theorem sum_f_last (i j k : Vertex) (g : Vertex → ℂ) :
    (∑ l : Vertex, data.f i j k l * g l) =
    if (i.1 ^^ i.2) = j.1 then
      if k = (i.2, j.2) then phase i.1 i.2 j.2 * g (i.1, i.2 ^^ j.2)
      else 0
    else 0 := by
  rw [Fintype.sum_eq_single (i.1, i.2 ^^ j.2)]
  · simp [f_entry, ite_mul]
  · intro l hl
    simp [f_entry, hl]

private theorem sum_f_third (i j l : Vertex) (g : Vertex → ℂ) :
    (∑ k : Vertex, data.f i j k l * g k) =
    if (i.1 ^^ i.2) = j.1 then
      if l = (i.1, i.2 ^^ j.2) then phase i.1 i.2 j.2 * g (i.2, j.2)
      else 0
    else 0 := by
  rw [Fintype.sum_eq_single (i.2, j.2)]
  · simp [f_entry, ite_mul]
  · intro k hk
    simp [f_entry, hk]

private theorem sum_r (i : Vertex) (g : Vertex → ℂ) :
    (∑ u : Vertex, data.r i u * g u) = spin (i.1 && i.2) * g i.swap := by
  simp [r_entry, ite_mul]

private theorem cocycle (a b c d : Bool) :
    phase (a ^^ b) c d * phase a b (c ^^ d) =
      phase a b c * (phase a (b ^^ c) d * phase b c d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [phase]

/-- On an admissible path the pentagon reduces to the scalar cocycle identity. -/
theorem pentagon : data.Pentagon := by
  rintro ⟨a, b⟩ ⟨ab, c⟩ ⟨abc, d⟩ r s t
  rw [sum_f_last _ _ _ (fun u => data.f (a, b) u s t)]
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [sum_f _ _ (fun p q => ∑ v, data.f q (abc, d) v t * data.f p v r s)]
  simp_rw [sum_f_third _ _ _ (fun v => data.f _ v r s)]
  by_cases h : (a ^^ b) = ab
  · subst ab
    simp only [f_entry, Bool.xor_assoc]
    have he := cocycle a b c d
    split_ifs <;> grind
  · simp [f_entry, h]

private theorem hex_phase (a b c : Bool) :
    phase a b c * (spin (a && (b ^^ c)) * phase b c a) =
      spin (a && b) * (phase b a c * spin (a && c)) := by
  cases a <;> cases b <;> cases c <;> simp [phase, spin]

theorem hexagon : data.Hexagon data.r := by
  rintro ⟨a, b⟩ ⟨ab, c⟩ r s
  simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [sum_f _ _ (fun p q => ∑ u, data.r q u * data.f p u r s)]
  simp_rw [sum_r _ (fun u => data.f _ u r s)]
  rw [sum_r _ (fun v => ∑ w, data.f v (ab, c) w s * data.r w r)]
  rw [sum_f_third _ _ _ (fun w => data.r w r)]
  have he := hex_phase a b c
  simp only [f_entry, r_entry, Prod.swap]
  have hab := Bool.xor_comm a b
  have hac := Bool.xor_comm a c
  split_ifs <;> grind

private theorem star_f (i j k l : Vertex) : star (data.f i j k l) = data.f i j k l := by
  rw [f_entry]
  unfold phase
  split_ifs <;> simp

theorem hexagon_inv : data.Hexagon (fun i j => star (data.r j i)) := by
  have hb : (fun i j : Vertex => star (data.r j i)) = (fun i j : Vertex => star (data.r i j)) := by
    funext i j
    rw [r_symm]
  rw [hb]
  intro i j r s
  have h := congrArg star (hexagon i j r s)
  simp only [star_sum, star_mul', star_f] at h
  exact h

private theorem d_one (a : Bool) : data.d a = 1 := by
  simp [Data.d]

private theorem twist (a : Bool) : data.twist a = spin a := rfl

private theorem D_sq : data.D ^ 2 = 2 := by
  rw [← data.sum_d_sq, Fintype.sum_bool]
  norm_num [d_one]

/-- The normalized Hopf pairing is the two-dimensional Hadamard matrix. -/
theorem S_entry (a b : Bool) :
    data.S a b = if a && b then -data.D⁻¹ else data.D⁻¹ := by
  rw [Data.S, Fintype.sum_bool, multiplicity, multiplicity]
  cases a <;> cases b <;> simp [d_one, spin]
  <;> field_simp [data.D_ne, Complex.I_ne_zero]
  ring_nf
  exact Complex.I_sq

theorem modular : data.Modular where
  vacuum := by
    intro a
    rw [S_entry, d_one]
    change (if a && false then _ else _) = _
    simp
  columns := by
    have hstar : star data.D = data.D := by simp [Data.D, Complex.star_def]
    rintro (_ | _) (_ | _)
    all_goals
      rw [Fintype.sum_bool]
      simp only [S_entry, Tensor.delta, Bool.true_and, Bool.false_and, ↓reduceIte,
        Bool.false_eq_true, Bool.true_eq_false, star_neg, star_inv₀, hstar]
      field_simp [data.D_ne]
      simp [D_sq, one_add_one_eq_two]
  unit_dim := d_one false
  left_unit := by
    intro a b
    rw [multiplicity]
    change (if (false ^^ a) = b then 1 else 0) = _
    simp

theorem ribbon : data.RibbonLaws duality where
  dual_dual _ := rfl
  dual_dim _ := rfl
  tensor_dim := by
    intro a b
    rw [Fintype.sum_bool, multiplicity, multiplicity]
    cases a <;> cases b <;> simp [d_one]
  twist_unit := rfl
  twist_dual _ := rfl
  twist_unitary := spin_unit
  balance := by
    rintro ⟨a, b⟩ j
    rw [sum_r _ (fun k => data.r k j)]
    change spin (a && b) * data.r (b, a) j * (spin a * spin b) =
      Tensor.delta (a, b) j * spin (a ^^ b)
    rw [r_entry]
    by_cases he : j = (a, b)
    · subst j
      cases a <;> cases b <;> simp [spin, Tensor.delta, Prod.swap]
    · simp [he, Ne.symm he, Tensor.delta, Prod.swap]
  spin := by
    intro a
    rw [Fintype.sum_eq_single (a, a)]
    · rw [r_entry, d_one, d_one, twist]
      simp [Prod.swap, data]
    · rintro ⟨x, y⟩ h
      split
      · rename_i he
        exact (h (Prod.ext he.1 he.2)).elim
      · rfl

theorem coherent : data.Coherence duality where
  modular := modular
  moves := moves
  ribbon := ribbon
  right_unit := by
    intro a b
    rw [multiplicity]
    change (if (a ^^ false) = b then 1 else 0) = _
    simp
  rigid := by
    rintro (_ | _) (_ | _) <;> rw [multiplicity] <;> simp [duality, data]
  left := by intro a; simp [duality, data]
  right := by intro a; simp [duality, data]
  cup := by intro a; simp [duality, data]
  triangle := by
    rintro a b ⟨x, y⟩ j hx hy
    change x = a at hx
    change y = b at hy
    subst x y
    rw [f_entry]
    change (if (a ^^ false) = a then
      if (false, b) = (false, b) then
        if j = (a, false ^^ b) then phase a false b else 0
      else 0
    else 0) = Tensor.delta (a, b) j
    simp [phase, Tensor.delta, eq_comm]
  snake := by
    intro a
    change data.f (a, a) (false, a) (a, a) (a, false) *
      star (data.f (a, a) (false, a) (a, a) (a, false)) * data.d a ^ 2 = 1
    cases a <;> simp [f_entry, d_one, phase]
  pentagon := pentagon
  hexagon := hexagon
  hexagon_inv := hexagon_inv

end Semion

/-- The unitary pointed category with two simple objects and nontrivial twist `i`. -/
def semion : Category := ⟨Semion.data, Semion.duality, Semion.coherent⟩

/-- The multiplicative central charge of the semion theory. -/
theorem semion_anomaly :
    semion.toData.anomaly = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  change Semion.data.anomaly = _
  rw [Data.anomaly, Fintype.sum_bool]
  simp [Semion.spin, Data.d, Data.D, add_comm]

theorem semion_anomaly_ne_one : semion.toData.anomaly ≠ 1 := by
  intro h
  change Semion.data.anomaly = 1 at h
  rw [Data.anomaly, div_eq_iff Semion.data.D_ne, one_mul, Fintype.sum_bool] at h
  have e := congrArg Complex.im h
  simp [Semion.spin, Data.d, Data.D] at e

/-- Positive four-surgery on the unknot detects the semion framing anomaly. -/
theorem semion_lens_four :
    semion.partition (.braid (.unknot 4)) = ((1 + Complex.I) / (Real.sqrt 2 : ℂ))⁻¹ := by
  rw [← semion_anomaly]
  apply semion.partition_of_period (by decide)
  change ∀ i : Bool, Semion.spin i ^ 4 = 1
  rintro (_ | _) <;> simp [Semion.spin, Complex.I_pow_four]

end UMTC.Examples

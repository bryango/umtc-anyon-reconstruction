module

public import UMTC.Calculus.Definitions
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Kirby projection on two and three strands

A fusion tree with final input dual to c and output the unit must end
in the unique cup of c. Bending a splitting thus gives one vacuum
basis vector with norm the square root of the dimension of c.
-/

@[expose] public section

noncomputable section

open CategoryTheory TauCeti
open scoped Classical

namespace UMTC.Model

variable {C : UMTC.Category} {X : Obj C}

/-- The last vertex of a vacuum path is fixed by rigidity. -/
theorem Pair.vacuum_iff_cup {c : C.Label} (p : Pair X (dual (simple C c))) :
    (tensor X (dual (simple C c))).grade p = C.unit ↔ p.i = C.duality.cup c := by
  rw [Pair.grade]
  constructor
  · intro h
    have hp : 0 < C.mult (X.grade p.x, C.duality.dual c, C.unit) :=
      Fintype.card_pos_iff.mpr ⟨p.i, Prod.ext p.left (Prod.ext p.right h)⟩
    rw [C.coherent.rigid] at hp
    have hx : c = X.grade p.x := by
      split at hp
      · rename_i he
        simpa only [C.coherent.ribbon.dual_dual] using congrArg C.duality.dual he
      · exact (Nat.lt_irrefl _ hp).elim
    have hs : Subsingleton {i : C.Index // C.channel i = (c, C.duality.dual c, C.unit)} :=
      Fintype.card_le_one_iff_subsingleton.mp (by
        change C.mult (c, C.duality.dual c, C.unit) ≤ 1
        rw [C.coherent.rigid, ite_eq_left rfl])
    exact congrArg Subtype.val
      (hs.elim ⟨p.i, Prod.ext (p.left.trans hx.symm) (Prod.ext p.right h)⟩
        ⟨C.duality.cup c, C.coherent.cup c⟩)
  · intro h
    rw [h, C.coherent.cup]

theorem entry_rankOne (w : unitObj C ⟶ X) (p q : X.ι) :
    entry (rankOne w) p q = star (entry w () p) * entry w () q := by
  rw [rankOne, entry_comp]
  change (∑ i : Unit, entry (dagger w) p i * entry w i q) = _
  rw [Fintype.sum_unique]
  rfl

theorem star_rootDim_mul (C : UMTC.Category) (c : C.Label) :
    star (rootDim C c) * rootDim C c = C.d c := by
  have hr : star (rootDim C c) = rootDim C c := by simp [rootDim, Complex.star_def]
  rw [hr, ← sq, rootDim_sq]

theorem entry_cup_simple {c : C.Label} (p : (two C c c).ι) :
    entry (cup (simple C c)) () p =
      if p.i = C.duality.cup c then rootDim C c else 0 := by
  have he : p = cupPoint (simple C c) p.x ↔ p.i = C.duality.cup c :=
    ⟨fun e => congrArg Pair.i e, fun e => Pair.ext rfl (Subsingleton.elim (α := Unit) _ _) e⟩
  rw [entry_cup (simple C c) () p, he]
  rfl

/-- The two-strand projector, in the unnormalized cup basis. -/
theorem kirby_pair (C : UMTC.Category) (a : C.Label) :
    kirbyMap (two C a a) = (C.D / C.d a) • rankOne (cup (simple C a)) := by
  rw [kirbyMap_eq]
  apply hom_ext
  intro p q
  rw [entry_smul, entry_smul, entry_rankOne, entry_cup_simple, entry_cup_simple,
    vacuum, entry_central, Pair.vacuum_iff_cup]
  by_cases hp : p.i = C.duality.cup a
  · have he : p = q ↔ q.i = C.duality.cup a :=
      ⟨fun h => h ▸ hp, fun h => Pair.ext (Subsingleton.elim (α := Unit) _ _)
        (Subsingleton.elim (α := Unit) _ _) (hp.trans h.symm)⟩
    rw [he, ite_eq_left hp, ite_eq_left hp]
    split
    · rw [star_rootDim_mul, div_mul_cancel₀ _ (C.d_ne _), mul_one]
    · simp
  · simp [hp]

/-- Matrix entries of a splitting after bending its output with the standard cup. -/
theorem entry_bent {a b c : C.Label} (i : C.Index) (p : (three C a b c).ι) :
    entry (bent C a b c i) () p =
      if p.i = C.duality.cup c ∧ p.x.i = i then rootDim C c else 0 := by
  rw [bent, entry_comp (cup (simple C c)) (tensorMap (splitMap C a b c i)
      (𝟙 (dual (simple C c)))) () p, Finset.sum_eq_single (cupPoint (simple C c) ())]
  · rw [entry_cupPoint (simple C c) () (), entry_tensorMap, entry_splitMap, entry_id]
    have hy : (cupPoint (simple C c) ()).y = p.y := Subsingleton.elim (α := Unit) _ _
    rw [ite_eq_left hy]
    change rootDim C c * (if C.duality.cup c = p.i then
      (if p.x.i = i ∧ (C.channel i).2.2 = c then 1 else 0) * 1 else 0) = _
    by_cases hp : p.i = C.duality.cup c
    · have hx : (C.channel p.x.i).2.2 = c := by
        change (tensor (simple C a) (simple C b)).grade p.x = c
        rw [← p.left, hp, C.coherent.cup]
      by_cases hi : p.x.i = i
      · subst i
        simp [hp, hx]
      · simp [hp, hi]
    · simp [hp, Ne.symm hp]
  · intro q _ hq
    have hx : q.x = () := Subsingleton.elim (α := Unit) _ _
    rw [entry_cup (simple C c) () q, hx, ite_eq_right hq, zero_mul]
  · simp

/-- The three-strand projector, in the basis of bent splittings. -/
theorem kirby_triple (C : UMTC.Category) (a b c : C.Label) :
    kirbyMap (three C a b c) =
      (C.D / C.d c) • ∑ i : C.Index, rankOne (bent C a b c i) := by
  rw [kirbyMap_eq]
  apply hom_ext
  intro p q
  rw [entry_smul, entry_smul, entry_sum, vacuum, entry_central, Pair.vacuum_iff_cup,
    Finset.sum_eq_single p.x.i]
  · rw [entry_rankOne, entry_bent, entry_bent]
    by_cases hp : p.i = C.duality.cup c
    · have he : p = q ↔ q.i = C.duality.cup c ∧ q.x.i = p.x.i := by
        constructor
        · rintro rfl
          exact ⟨hp, rfl⟩
        · rintro ⟨hq, hi⟩
          exact Pair.ext (Pair.ext (Subsingleton.elim (α := Unit) _ _)
            (Subsingleton.elim (α := Unit) _ _) hi.symm)
            (Subsingleton.elim (α := Unit) _ _) (hp.trans hq.symm)
      simp only [he, hp, ite_true, and_self]
      split
      · rw [star_rootDim_mul, div_mul_cancel₀ _ (C.d_ne _), mul_one]
      · simp
    · simp [hp]
  · intro i _ hi
    rw [entry_rankOne, entry_bent, ite_eq_right (fun h => hi h.2.symm), star_zero, zero_mul]
  · simp

/-- The squared norm of the coevaluation is the quantum dimension. -/
theorem cup_gram (C : UMTC.Category) (a : C.Label) :
    cup (simple C a) ≫ dagger (cup (simple C a)) = C.d a • 𝟙 (unitObj C) := by
  apply hom_ext
  intro p q
  rw [entry_comp, entry_smul, entry_id, ite_eq_left (Subsingleton.elim p q), mul_one,
    Finset.sum_eq_single (cupPoint (simple C a) ())]
  · erw [entry_dagger, entry_cupPoint, mul_comm, star_rootDim_mul]
    rfl
  · intro k _ hk
    have hx : k.x = () := Subsingleton.elim (α := Unit) _ _
    rw [entry_cup, hx, ite_eq_right hk, zero_mul]
  · simp

/-- Standard cups multiply the Gram matrix of the splittings by the output dimension. -/
theorem bent_gram {a b c : C.Label} {i : C.Index} (hi : C.channel i = (a, b, c))
    (j : C.Index) :
    bent C a b c i ≫ dagger (bent C a b c j) = (C.d c * Tensor.delta i j) • 𝟙 (unitObj C) := by
  let t : Pair (simple C a) (simple C b) :=
    ⟨(), (), i, by rw [hi]; rfl, by rw [hi]; rfl⟩
  let v : (three C a b c).ι :=
    ⟨t, (), C.duality.cup c, by rw [C.coherent.cup, Pair.grade]; exact (congrArg (fun u => u.2.2) hi).symm,
      by rw [C.coherent.cup]; rfl⟩
  apply hom_ext
  intro p q
  rw [entry_smul, entry_id, ite_eq_left (Subsingleton.elim p q), mul_one]
  have hp : p = () := Subsingleton.elim (α := Unit) _ _
  have hq : q = () := Subsingleton.elim (α := Unit) _ _
  subst p q
  rw [entry_comp (bent C a b c i) (dagger (bent C a b c j)) () (),
    Finset.sum_eq_single v]
  · erw [entry_dagger, entry_bent, entry_bent]
    change (if C.duality.cup c = C.duality.cup c ∧ i = i then rootDim C c else 0) *
      star (if C.duality.cup c = C.duality.cup c ∧ i = j then rootDim C c else 0) = _
    simp only [Tensor.delta, true_and, ite_true]
    split
    · rw [mul_comm, star_rootDim_mul, mul_one]
    · simp
  · intro k _ hk
    rw [entry_bent]
    have hn : ¬ (k.i = C.duality.cup c ∧ k.x.i = i) := by
      intro h
      exact hk (Pair.ext (Pair.ext (Subsingleton.elim (α := Unit) _ _)
        (Subsingleton.elim (α := Unit) _ _) h.2)
        (Subsingleton.elim (α := Unit) _ _) h.1)
    rw [ite_eq_right hn, zero_mul]
  · simp

end UMTC.Model
